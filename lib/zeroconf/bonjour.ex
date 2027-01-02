defmodule Zeroconf.Bonjour do
  @moduledoc """
  macOS `mDNSResponder` Unix domain socket backend for `Zeroconf`,
  communicating directly with `/var/run/mDNSResponder` using Erlang's
  `:socket`.

  Implements `@behaviour Zeroconf.Backend`, including the optional
  `c:Zeroconf.Backend.reconfirm_record/2` callback over a synchronous one-shot
  socket.

  ## Backend Options (`:backend_opts`)

    * `:path` — Unix domain socket path (defaults to `DNSSD_UDS_PATH` or
      `"/var/run/mDNSResponder"`).
    * `:transport` — module implementing `Zeroconf.Bonjour.Transport` (defaults
      to `Zeroconf.Bonjour.Transport.Socket`).
    * `:transport_opts` — keyword options forwarded to `transport.connect/1`.
    * `:connect_timeout` — initial handshake timeout in milliseconds (default
      `5_000`).
    * `:register_timeout` — timeout awaiting `reg_service_reply` /
      `reg_record_reply` in milliseconds (default `4_000`, leaving a 1s grace
      margin below `Zeroconf.Server`'s default `5_000` ms call timeout).
    * `:reconfirm_timeout` — timeout awaiting the 4-byte `mStatus` sync ack on
      one-shot `reconfirm_record` sockets in milliseconds (default `4_000`,
      leaving a 1s grace margin below `Zeroconf.Server`'s default `5_000` ms
      call timeout).

  Unknown or duplicate keys in `:backend_opts` fail initialization with
  `{:error, %Zeroconf.Error{reason: :invalid_option}}`.

  ## Asynchronous Record & Service Updates

  `update_record/4` and `update_service_txt/3` send `update_record_request`
  frames with `IPC_FLAGS_NOERRSD` over the shared `mDNSResponder` connection.
  Returning `:ok` guarantees only that the update was locally validated,
  encoded, and written to the `mDNSResponder` Unix domain socket—not that the
  daemon has accepted or applied it.

  Because `mDNSResponder` sends no reply when an `IPC_FLAGS_NOERRSD` update
  succeeds, any daemon rejection arrives asynchronously as
  `{ref, {:error, %Zeroconf.Error{}}}` to the handle's `:owner`
  process while keeping the underlying registration active. All records
  published through `Zeroconf.Bonjour` (`register_record/3`,
  `register_alias/4`) are standalone `reg_record` handles, for which
  `Zeroconf.Bonjour.Machine.Mux` assigns a single stable per-record update
  `client_context` on the first update and reuses it across subsequent updates
  until cancellation, fatal registration error, or disconnect. This bounds
  bookkeeping for successful updates to O(1) per active updated record (at most
  one routing entry per record) while ensuring delayed or out-of-order
  asynchronous errors from back-to-back updates remain observable and are never
  routed to another owner. (For low-level service-attached auxiliary records
  created directly via `Zeroconf.Bonjour.Server.add_record/5`, see
  `Zeroconf.Bonjour.Server.add_record/5` and
  `Zeroconf.Bonjour.Server.update_record/4`.)
  """

  @behaviour Zeroconf.Backend

  use Zeroconf.Bonjour.Boundary,
    top_level?: true,
    deps: [
      Zeroconf.Bonjour.Wire,
      Zeroconf.Bonjour.Machine,
      Zeroconf.Bonjour.Transport,
      Zeroconf.Bonjour.Server,
      Zeroconf.Bonjour.Transport.Socket
    ],
    exports: :all

  import Bitwise, only: [band: 2, bor: 2, bsr: 2]

  alias Zeroconf.Bonjour.Server
  alias Zeroconf.Bonjour.Transport.Socket
  alias Zeroconf.Bonjour.Wire.Frame
  alias Zeroconf.Codec.{DnsName, Rdata, Txt}
  alias Zeroconf.{Error, Instance, Options, Record, Service}

  @default_connect_timeout 5_000
  @default_register_timeout 4_000
  @default_reconfirm_timeout 4_000
  @default_resolve_timeout 5_000
  @default_watch_timeout 5_000
  @resolve_more_coming_grace_ms 100
  @resolve_deadline_margin_ms 40
  @default_ttl 120
  @max_txt_history 64
  @max_u32 0xFFFF_FFFF
  @zero_context <<0, 0, 0, 0, 0, 0, 0, 0>>
  @service_types_regtype "_services._dns-sd._udp"
  @init_opt_keys [
    :path,
    :transport,
    :transport_opts,
    :connect_timeout,
    :register_timeout,
    :reconfirm_timeout
  ]

  @type service_handle :: %{
          service: Service.t(),
          base_txt: Service.txt(),
          txt_history: [Service.txt()],
          overflow_count: non_neg_integer()
        }

  @type handle_kind ::
          {:service, service_handle()}
          | :record
          | :browse_services
          | :browse_service_types
          | :browse_domains
          | :watch_record
          | {:watch_host, :any | :inet | :inet6}

  @type pending_entry ::
          %{
            kind: :register_service,
            opts: keyword(),
            timer_ref: reference() | nil
          }
          | %{
              kind: :register_record,
              timer_ref: reference() | nil
            }
          | %{
              kind: :resolve_service,
              instance: Instance.t(),
              deadline: integer() | :infinity,
              latest: map() | nil,
              grace_timer: reference() | nil,
              grace_timer_id: reference() | nil
            }
          | %{
              kind: :resolve_address
            }

  @type t :: %__MODULE__{
          server: pid(),
          server_mon: reference(),
          transport: module(),
          transport_opts: keyword(),
          connect_timeout: timeout(),
          register_timeout: timeout(),
          reconfirm_timeout: timeout(),
          handles: %{optional(reference()) => handle_kind()},
          pending: %{optional(reference()) => pending_entry()}
        }

  defstruct [
    :server,
    :server_mon,
    :transport,
    transport_opts: [],
    connect_timeout: @default_connect_timeout,
    register_timeout: @default_register_timeout,
    reconfirm_timeout: @default_reconfirm_timeout,
    handles: %{},
    pending: %{}
  ]

  # ---------------------------------------------------------------------------
  # Zeroconf.Backend callbacks
  # ---------------------------------------------------------------------------

  @impl Zeroconf.Backend
  def init(opts) do
    case parse_init_opts(opts) do
      {:ok, parsed} -> start_and_connect(parsed)
      {:error, %Error{} = err} -> {:error, err}
    end
  end

  defp parse_init_opts(opts) do
    with :ok <- validate_keyword(opts, :opts),
         {:ok, map} <- collect_init_opts(opts, %{}),
         {:ok, transport} <- validate_transport(Map.get(map, :transport, Socket)),
         {:ok, base_transport_opts} <-
           validate_transport_opts(Map.get(map, :transport_opts, [])),
         {:ok, path} <- validate_optional_path(Map.fetch(map, :path)),
         {:ok, connect_timeout} <-
           validate_timeout(
             Map.get(map, :connect_timeout, @default_connect_timeout),
             :connect_timeout
           ),
         {:ok, register_timeout} <-
           validate_timeout(
             Map.get(map, :register_timeout, @default_register_timeout),
             :register_timeout
           ),
         {:ok, reconfirm_timeout} <-
           validate_timeout(
             Map.get(map, :reconfirm_timeout, @default_reconfirm_timeout),
             :reconfirm_timeout
           ) do
      transport_opts =
        base_transport_opts
        |> maybe_put_new(:path, path)
        |> Keyword.put_new(:connect_timeout, connect_timeout)

      {:ok,
       %{
         transport: transport,
         transport_opts: transport_opts,
         connect_timeout: connect_timeout,
         register_timeout: register_timeout,
         reconfirm_timeout: reconfirm_timeout
       }}
    end
  end

  defp start_and_connect(parsed) do
    case Server.start_link(
           transport: parsed.transport,
           transport_opts: parsed.transport_opts,
           notify: self()
         ) do
      {:ok, server} ->
        mon = Process.monitor(server)

        case safe_connect(server, parsed.connect_timeout) do
          :ok ->
            {:ok,
             %__MODULE__{
               server: server,
               server_mon: mon,
               transport: parsed.transport,
               transport_opts: parsed.transport_opts,
               connect_timeout: parsed.connect_timeout,
               register_timeout: parsed.register_timeout,
               reconfirm_timeout: parsed.reconfirm_timeout,
               handles: %{}
             }}

          {:error, reason} ->
            cleanup_failed_server(server, mon)
            {:error, init_connect_error(reason)}
        end

      {:error, reason} ->
        {:error, Error.new(:invalid_option, reason)}
    end
  end

  defp init_connect_error({:invalid_option, detail}), do: Error.new(:invalid_option, detail)
  defp init_connect_error(:timeout), do: Error.new(:timeout, :connect)
  defp init_connect_error(reason), do: Error.new(:disconnected, reason)

  @impl Zeroconf.Backend
  def register_service(opts, %__MODULE__{} = state) do
    name = Keyword.fetch!(opts, :name)
    type = Keyword.fetch!(opts, :type)
    port = Keyword.fetch!(opts, :port)
    txt = Keyword.get(opts, :txt, [])
    subtypes = Keyword.get(opts, :subtypes, [])
    domain = Keyword.get(opts, :domain, "local")
    host = Keyword.get(opts, :host, nil)
    interface_index = Keyword.get(opts, :interface_index, 0)
    auto_rename = Keyword.get(opts, :auto_rename, false)

    case Txt.encode(txt) do
      {:ok, txt_wire} ->
        params = %{
          flags: if(auto_rename, do: 0, else: Frame.flag_no_auto_rename()),
          interface_index: interface_index,
          name: name,
          regtype: build_regtype(type, subtypes),
          domain: domain,
          host: host || "",
          port: port,
          txt_record: txt_wire
        }

        open_and_await_service(params, opts, state)

      {:error, %Error{} = err} ->
        {:error, err, state}
    end
  end

  defp open_and_await_service(params, opts, state) do
    deadline = register_deadline(opts, state.register_timeout)

    case safe_call(fn ->
           Server.open(state.server, {:reg_service, params}, [], remaining_ms(deadline))
         end) do
      {:ok, ref} ->
        timer_ref = start_pending_timer(ref, remaining_ms(deadline))
        entry = %{kind: :register_service, opts: opts, timer_ref: timer_ref}
        {:pending, ref, %{state | pending: Map.put(state.pending, ref, entry)}}

      {:error, :timeout} ->
        {:error, Error.new(:timeout, :register_service), state}

      {:error, reason} ->
        {:error, to_publish_error(reason), state}
    end
  end

  @doc """
  Updates the default TXT record of a registered service handle.

  Returns `{:ok, state}` once the `update_record_request` frame has been
  encoded and written to `mDNSResponder`. Successful updates receive no daemon
  reply; daemon rejections arrive asynchronously as
  `{ref, {:error, %Zeroconf.Error{}}}` to the handle owner.

  To keep subsequent `{:service_renamed, %Zeroconf.Service{}}` snapshots
  accurate after asynchronous rejections, `Zeroconf.Bonjour` tracks a bounded
  LIFO history of recent TXT updates against the original registered TXT. This
  LIFO rollback is a best-effort heuristic: because `mDNSResponder`'s
  `IPC_FLAGS_NOERRSD` `TXT_RECORD_INDEX` updates carry no positive
  acknowledgement and no per-update identifier in `async_error_op`, exact
  attribution across overlapping pipelined updates is not available on the
  wire.
  """
  @impl Zeroconf.Backend
  def update_service_txt(handle, txt, %__MODULE__{} = state) do
    case Map.fetch(state.handles, handle) do
      {:ok, {:service, service_entry}} ->
        encode_and_update_service_txt(handle, service_entry, txt, state)

      {:ok, _other_kind} ->
        {:error, Error.new(:invalid_state, :not_a_service), state}

      :error ->
        {:error, Error.new(:not_found, handle), state}
    end
  end

  defp encode_and_update_service_txt(handle, service_entry, txt, state) do
    case Txt.encode(txt) do
      {:ok, txt_wire} -> send_service_txt_update(handle, service_entry, txt, txt_wire, state)
      {:error, %Error{} = err} -> {:error, err, state}
    end
  end

  defp send_service_txt_update(handle, service_entry, txt, txt_wire, state) do
    case safe_call(fn -> Server.update_service_txt(state.server, handle, txt_wire, 0) end) do
      :ok ->
        updated_entry = push_service_txt(service_entry, txt)
        {:ok, %{state | handles: Map.put(state.handles, handle, {:service, updated_entry})}}

      {:error, reason} ->
        {:error, to_error(reason), state}
    end
  end

  @impl Zeroconf.Backend
  def register_alias(hostname, ip, opts, %__MODULE__{} = state) do
    interface_index = Keyword.get(opts, :interface_index, 0)
    ttl = Keyword.get(opts, :ttl, @default_ttl)
    shared = Keyword.get(opts, :shared, false)

    with :ok <- Options.validate_publish_ttl(ttl),
         {:ok, rr_type_atom, rdata} <- Rdata.encode_ip(ip),
         {:ok, rr_type} <- encode_rr_type(rr_type_atom) do
      params = %{
        flags: record_scope_flag(shared),
        interface_index: interface_index,
        fullname: hostname,
        rr_type: rr_type,
        rr_class: Frame.class_in(),
        rdata: rdata,
        ttl: ttl
      }

      do_register_record(params, opts, state)
    else
      {:error, %Error{} = err} ->
        {:error, err, state}
    end
  end

  @impl Zeroconf.Backend
  def register_record(%Record{} = record, opts, %__MODULE__{} = state) do
    shared = Keyword.get(opts, :shared, false)

    with :ok <- Options.validate_publish_ttl(record.ttl),
         {:ok, rr_type} <- encode_rr_type(record.type),
         {:ok, rr_class} <- encode_rr_class(record.class) do
      params = %{
        flags: record_register_flags(record.name, shared),
        interface_index: record.interface_index,
        fullname: record.name,
        rr_type: rr_type,
        rr_class: rr_class,
        rdata: record.rdata,
        ttl: record.ttl
      }

      do_register_record(params, opts, state)
    else
      {:error, %Error{} = err} ->
        {:error, err, state}
    end
  end

  @doc """
  Updates `rdata` and `:ttl` for a registered record handle.

  Returns `{:ok, state}` once the `update_record_request` frame has been
  encoded and written to `mDNSResponder`, not after daemon confirmation.
  Successful updates receive no daemon reply; daemon rejections arrive
  asynchronously as `{ref, {:error, %Zeroconf.Error{}}}` to the
  handle owner via a stable per-record update context bounded to O(1)
  bookkeeping per active updated record.
  """
  @impl Zeroconf.Backend
  def update_record(handle, rdata, opts, %__MODULE__{} = state) do
    case Map.fetch(state.handles, handle) do
      {:ok, :record} ->
        send_record_update(handle, rdata, opts, state)

      {:ok, _other_kind} ->
        {:error, Error.new(:invalid_state, :not_a_record), state}

      :error ->
        {:error, Error.new(:not_found, handle), state}
    end
  end

  defp send_record_update(handle, rdata, opts, state) do
    ttl = Keyword.get(opts, :ttl, @default_ttl)

    with :ok <- Options.validate_publish_ttl(ttl),
         params = %{flags: 0, rdata: rdata, ttl: ttl},
         :ok <- safe_call(fn -> Server.update_record(state.server, handle, params) end) do
      {:ok, state}
    else
      {:error, reason} -> {:error, to_error(reason), state}
    end
  end

  @impl Zeroconf.Backend
  def browse_services(type, opts, %__MODULE__{} = state) do
    with :ok <- validate_keyword(opts, :opts),
         :ok <- Options.validate_browse_service_type(type),
         {:ok, subtype} <- validate_optional_browse_subtype(type, opts) do
      domain = Keyword.get(opts, :domain, "local")
      interface_index = Keyword.get(opts, :interface_index, 0)
      subtypes = if is_nil(subtype), do: [], else: [subtype]

      req =
        {:browse,
         %{
           flags: 0,
           interface_index: interface_index,
           regtype: build_regtype(type, subtypes),
           domain: domain
         }}

      open_watch(req, :browse_services, opts, state)
    else
      {:error, %Error{} = err} ->
        {:error, err, state}
    end
  end

  @impl Zeroconf.Backend
  def browse_service_types(opts, %__MODULE__{} = state) do
    domain = Keyword.get(opts, :domain, "local")
    interface_index = Keyword.get(opts, :interface_index, 0)

    req =
      {:browse,
       %{
         flags: 0,
         interface_index: interface_index,
         regtype: @service_types_regtype,
         domain: domain
       }}

    open_watch(req, :browse_service_types, opts, state)
  end

  @impl Zeroconf.Backend
  def browse_domains(opts, %__MODULE__{} = state) do
    domain_type = Keyword.get(opts, :type, :browse)
    interface_index = Keyword.get(opts, :interface_index, 0)

    flags =
      case domain_type do
        :browse -> Frame.flag_browse_domains()
        :register -> Frame.flag_registration_domains()
      end

    req = {:enumeration, %{flags: flags, interface_index: interface_index}}
    open_watch(req, :browse_domains, opts, state)
  end

  @impl Zeroconf.Backend
  def watch_record(name, rr_type, opts, %__MODULE__{} = state) do
    rr_class = Keyword.get(opts, :class, :in)
    interface_index = Keyword.get(opts, :interface_index, 0)

    with {:ok, rr_type_code} <- encode_rr_type(rr_type),
         {:ok, rr_class_code} <- encode_rr_class(rr_class) do
      req =
        {:query,
         %{
           flags: 0,
           interface_index: interface_index,
           name: name,
           rr_type: rr_type_code,
           rr_class: rr_class_code
         }}

      open_watch(req, :watch_record, opts, state)
    else
      {:error, %Error{} = err} ->
        {:error, err, state}
    end
  end

  @impl Zeroconf.Backend
  def watch_host(hostname, opts, %__MODULE__{} = state) do
    family = Keyword.get(opts, :family, :any)
    interface_index = Keyword.get(opts, :interface_index, 0)

    req =
      {:addrinfo,
       %{
         flags: 0,
         interface_index: interface_index,
         protocol: family_to_protocol(family),
         hostname: hostname
       }}

    open_watch(req, {:watch_host, family}, opts, state)
  end

  @impl Zeroconf.Backend
  def resolve_service_meta(%Instance{} = instance, opts, %__MODULE__{} = state) do
    timeout = Keyword.get(opts, :timeout, @default_resolve_timeout)
    deadline = deadline_from_opts(opts, timeout)

    req =
      {:resolve,
       %{
         flags: 0,
         interface_index: instance.interface_index,
         name: instance.name,
         regtype: trim_trailing_dot(instance.type),
         domain: instance.domain
       }}

    case safe_call(fn -> Server.open(state.server, req, [], remaining_ms(deadline)) end) do
      {:ok, ref} ->
        entry = %{
          kind: :resolve_service,
          instance: instance,
          deadline: deadline,
          latest: nil,
          grace_timer: nil,
          grace_timer_id: nil
        }

        {:pending, ref, %{state | pending: Map.put(state.pending, ref, entry)}}

      {:error, :timeout} ->
        {:error, Error.new(:timeout, :resolve_service), state}

      {:error, reason} ->
        {:error, to_error(reason), state}
    end
  end

  @impl Zeroconf.Backend
  def resolve_address(ip, opts, %__MODULE__{} = state) do
    timeout = Keyword.get(opts, :timeout, @default_resolve_timeout)
    deadline = deadline_from_opts(opts, timeout)
    interface_index = Keyword.get(opts, :interface_index, 0)

    case ip_to_arpa(ip) do
      {:ok, arpa_name} ->
        flags = reverse_query_flags(ip)
        open_pending_ptr(arpa_name, flags, interface_index, deadline, state)

      {:error, %Error{} = err} ->
        {:error, err, state}
    end
  end

  defp open_pending_ptr(arpa_name, flags, interface_index, deadline, state) do
    req =
      {:query,
       %{
         flags: flags,
         interface_index: interface_index,
         name: arpa_name,
         rr_type: Frame.type_ptr(),
         rr_class: Frame.class_in()
       }}

    case safe_call(fn -> Server.open(state.server, req, [], remaining_ms(deadline)) end) do
      {:ok, ref} ->
        entry = %{kind: :resolve_address}
        {:pending, ref, %{state | pending: Map.put(state.pending, ref, entry)}}

      {:error, :timeout} ->
        {:error, Error.new(:timeout, :resolve_address), state}

      {:error, reason} ->
        {:error, to_error(reason), state}
    end
  end

  @impl Zeroconf.Backend
  def reconfirm_record(%Record{} = record, %__MODULE__{} = state) do
    with :ok <- Options.validate_observed_ttl(record.ttl),
         {:ok, rr_type} <- encode_rr_type(record.type),
         {:ok, rr_class} <- encode_rr_class(record.class),
         params = %{
           flags: 0,
           interface_index: record.interface_index,
           fullname: record.name,
           rr_type: rr_type,
           rr_class: rr_class,
           rdata: record.rdata
         },
         {:ok, frame} <- Frame.encode_request({:reconfirm_record, params}, @zero_context, 0, 0) do
      send_oneshot_reconfirm(frame, state)
    else
      {:error, reason} ->
        {:error, to_error(reason), state}
    end
  end

  @impl Zeroconf.Backend
  def cancel(handle, %__MODULE__{} = state) do
    safe_cancel(state.server, handle)
    {:ok, %{state | handles: Map.delete(state.handles, handle)}}
  end

  @impl Zeroconf.Backend
  def cancel_pending(ref, %__MODULE__{} = state) do
    case Map.pop(state.pending, ref) do
      {nil, _pending} ->
        {:retired, state}

      {entry, next_pending} ->
        cancel_pending_timers(entry)
        safe_cancel_async(state.server, ref)
        {:retired, %{state | pending: next_pending}}
    end
  end

  @impl Zeroconf.Backend
  def handle_info({:bonjour_pending_timeout, ref}, %__MODULE__{} = state) do
    case Map.pop(state.pending, ref) do
      {%{kind: kind}, next_pending} when kind in [:register_service, :register_record] ->
        safe_cancel_async(state.server, ref)

        {:ok, [{:pending_reply, ref, {:error, Error.new(:timeout, kind)}}],
         %{state | pending: next_pending}}

      _other ->
        {:ok, [], state}
    end
  end

  def handle_info({:bonjour_resolve_grace_tick, ref, timer_id}, %__MODULE__{} = state) do
    case Map.fetch(state.pending, ref) do
      {:ok, %{kind: :resolve_service, latest: reply, grace_timer_id: ^timer_id} = entry}
      when not is_nil(reply) ->
        Server.sync_notify(state.server, self(), {:bonjour_resolve_grace, ref, timer_id})
        updated = %{entry | grace_timer: nil}
        {:ok, [], %{state | pending: Map.put(state.pending, ref, updated)}}

      _other ->
        {:ok, [], state}
    end
  end

  def handle_info({:bonjour_resolve_grace, ref, timer_id}, %__MODULE__{} = state) do
    case Map.fetch(state.pending, ref) do
      {:ok,
       %{kind: :resolve_service, instance: instance, latest: reply, grace_timer_id: ^timer_id}}
      when not is_nil(reply) ->
        safe_cancel_async(state.server, ref)
        result = build_resolved_service(instance, reply)

        {:ok, [{:pending_reply, ref, result}], %{state | pending: Map.delete(state.pending, ref)}}

      _other ->
        {:ok, [], state}
    end
  end

  def handle_info({:bonjour, ref, payload}, %__MODULE__{} = state) do
    case Map.fetch(state.pending, ref) do
      {:ok, entry} ->
        handle_pending_bonjour(ref, entry, payload, state)

      :error ->
        handle_active_bonjour(ref, payload, state)
    end
  end

  def handle_info({:bonjour_closed, server, reason}, %__MODULE__{server: server} = state) do
    disconnect_stop(reason, state)
  end

  def handle_info(
        {:DOWN, mon, :process, server, reason},
        %__MODULE__{server: server, server_mon: mon} = state
      ) do
    disconnect_stop(reason, state)
  end

  def handle_info({:EXIT, server, reason}, %__MODULE__{server: server} = state) do
    disconnect_stop(reason, state)
  end

  def handle_info(_msg, %__MODULE__{} = state) do
    {:ok, [], state}
  end

  @impl Zeroconf.Backend
  def terminate(_reason, %__MODULE__{server: server, server_mon: mon, pending: pending}) do
    cancel_all_pending_timers(pending)

    if is_reference(mon) do
      Process.demonitor(mon, [:flush])
    end

    if is_pid(server) do
      try do
        Server.stop(server)
      catch
        :exit, _reason -> :ok
      end
    end

    :ok
  end

  # ---------------------------------------------------------------------------
  # Pending request & one-shot helpers
  # ---------------------------------------------------------------------------

  defp open_watch(req, kind, opts, state) do
    deadline = deadline_from_opts(opts, @default_watch_timeout)

    case safe_call(fn -> Server.open(state.server, req, [], remaining_ms(deadline)) end) do
      {:ok, ref} ->
        {:ok, ref, %{state | handles: Map.put(state.handles, ref, kind)}}

      {:error, :timeout} ->
        {:error, Error.new(:timeout, watch_op_name(kind)), state}

      {:error, reason} ->
        {:error, to_error(reason), state}
    end
  end

  defp watch_op_name({:watch_host, _family}), do: :watch_host
  defp watch_op_name(kind), do: kind

  defp do_register_record(params, opts, state) do
    deadline = register_deadline(opts, state.register_timeout)

    case safe_call(fn ->
           Server.register_record(state.server, params, [], remaining_ms(deadline))
         end) do
      {:ok, ref} ->
        timer_ref = start_pending_timer(ref, remaining_ms(deadline))
        entry = %{kind: :register_record, timer_ref: timer_ref}
        {:pending, ref, %{state | pending: Map.put(state.pending, ref, entry)}}

      {:error, :timeout} ->
        {:error, Error.new(:timeout, :register_record), state}

      {:error, reason} ->
        {:error, to_publish_error(reason), state}
    end
  end

  defp handle_active_bonjour(ref, {:terminal_error, reason}, state) do
    case Map.pop(state.handles, ref) do
      {nil, _handles} ->
        {:ok, [], state}

      {_kind, next_handles} ->
        event = {:terminal_event, ref, {:error, to_error(reason)}}
        {:ok, [event], %{state | handles: next_handles}}
    end
  end

  defp handle_active_bonjour(ref, {:error, :closed}, state) do
    case Map.pop(state.handles, ref) do
      {nil, _handles} ->
        {:ok, [], state}

      {_kind, next_handles} ->
        event = {:terminal_event, ref, {:error, Error.new(:disconnected, :closed)}}
        {:ok, [event], %{state | handles: next_handles}}
    end
  end

  defp handle_active_bonjour(ref, {:reg_service_reply, %{error: 0} = reply}, state) do
    case Map.fetch(state.handles, ref) do
      {:ok, {:service, service_entry}} ->
        handle_service_rename_reply(ref, service_entry, reply, state)

      _other ->
        {:ok, [], state}
    end
  end

  defp handle_active_bonjour(ref, {:error, reason}, state) do
    case Map.fetch(state.handles, ref) do
      {:ok, {:service, service_entry}} ->
        # LIFO rollback is a best-effort heuristic: mDNSResponder's
        # IPC_FLAGS_NOERRSD update_record_request for TXT_RECORD_INDEX carries
        # no positive acknowledgement and no per-update ID in async_error_op
        # (client_context = service_ctx, reg_index = 0), so exact attribution
        # across overlapping pipelined updates is not available on the wire.
        rolled_back = pop_service_txt(service_entry)
        next_state = %{state | handles: Map.put(state.handles, ref, {:service, rolled_back})}
        {:ok, [{:event, ref, {:error, to_error(reason)}}], next_state}

      {:ok, kind} ->
        events = translate_event(ref, kind, {:error, reason})
        {:ok, events, state}

      :error ->
        {:ok, [], state}
    end
  end

  defp handle_active_bonjour(ref, payload, state) do
    case Map.fetch(state.handles, ref) do
      {:ok, kind} ->
        events = translate_event(ref, kind, payload)
        {:ok, events, state}

      :error ->
        {:ok, [], state}
    end
  end

  defp handle_service_rename_reply(ref, %{service: %Service{} = service} = entry, reply, state) do
    if add_flag?(reply.flags) do
      # mDNSResponder sets interfaceIndex = 0 in reg_service_reply_op even
      # when the registration was scoped to a specific interface.
      confirmed_ifi =
        if reply.interface_index == 0, do: service.interface_index, else: reply.interface_index

      updated_service = %{
        service
        | name: reply.name,
          type: trim_trailing_dot(reply.regtype),
          domain: trim_trailing_dot(reply.domain),
          interface_index: confirmed_ifi
      }

      if service_identity_changed?(service, updated_service) do
        next_entry = %{entry | service: updated_service}
        next_state = %{state | handles: Map.put(state.handles, ref, {:service, next_entry})}
        {:ok, [{:event, ref, {:service_renamed, updated_service}}], next_state}
      else
        {:ok, [], state}
      end
    else
      {:ok, [], state}
    end
  end

  defp push_service_txt(
         %{service: service, txt_history: history, overflow_count: overflow} = entry,
         txt
       ) do
    {next_history, next_overflow} = trim_txt_history([txt | history], overflow, @max_txt_history)

    %{
      entry
      | service: %{service | txt: txt},
        txt_history: next_history,
        overflow_count: next_overflow
    }
  end

  defp trim_txt_history(history, overflow, max_len) do
    if length(history) > max_len do
      {Enum.take(history, max_len), overflow + 1}
    else
      {history, overflow}
    end
  end

  defp pop_service_txt(
         %{service: service, base_txt: base_txt, txt_history: [_rejected | rest]} = entry
       ) do
    effective_txt =
      case rest do
        [prev_txt | _] -> prev_txt
        [] -> base_txt
      end

    %{entry | service: %{service | txt: effective_txt}, txt_history: rest}
  end

  defp pop_service_txt(
         %{service: service, base_txt: base_txt, txt_history: [], overflow_count: overflow} =
           entry
       )
       when overflow > 0 do
    %{entry | service: %{service | txt: base_txt}, overflow_count: overflow - 1}
  end

  defp pop_service_txt(%{txt_history: [], overflow_count: 0} = entry), do: entry

  defp service_identity_changed?(%Service{} = old_svc, %Service{} = new_svc) do
    new_svc.name != old_svc.name or
      new_svc.domain != old_svc.domain or
      new_svc.type != old_svc.type
  end

  defp handle_pending_bonjour(
         ref,
         %{kind: :register_service, opts: opts, timer_ref: timer_ref},
         {:reg_service_reply, reply},
         state
       ) do
    cancel_timer_safe(timer_ref)
    requested_ifi = Keyword.get(opts, :interface_index, 0)

    # mDNSResponder sets interfaceIndex = 0 in reg_service_reply_op even
    # when the registration was scoped to a specific interface.
    confirmed_ifi =
      if reply.interface_index == 0, do: requested_ifi, else: reply.interface_index

    service = %Service{
      name: reply.name,
      type: trim_trailing_dot(reply.regtype),
      domain: trim_trailing_dot(reply.domain),
      subtypes: Keyword.get(opts, :subtypes, []),
      host: normalize_optional_host(Keyword.get(opts, :host, nil)),
      port: Keyword.fetch!(opts, :port),
      txt: Keyword.get(opts, :txt, []),
      addresses: [],
      interface_index: confirmed_ifi
    }

    service_entry = %{
      service: service,
      base_txt: service.txt,
      txt_history: [],
      overflow_count: 0
    }

    next_state = %{
      state
      | pending: Map.delete(state.pending, ref),
        handles: Map.put(state.handles, ref, {:service, service_entry})
    }

    {:ok, [{:pending_reply, ref, {:service_registered, ref, service}}], next_state}
  end

  defp handle_pending_bonjour(
         ref,
         %{kind: :register_service, timer_ref: timer_ref},
         {err_tag, reason},
         state
       )
       when err_tag in [:error, :terminal_error] do
    cancel_timer_safe(timer_ref)
    next_state = %{state | pending: Map.delete(state.pending, ref)}
    {:ok, [{:pending_reply, ref, {:error, to_publish_error(reason)}}], next_state}
  end

  defp handle_pending_bonjour(
         ref,
         %{kind: :register_record, timer_ref: timer_ref},
         {:reg_record_reply, %{error: 0}},
         state
       ) do
    cancel_timer_safe(timer_ref)

    next_state = %{
      state
      | pending: Map.delete(state.pending, ref),
        handles: Map.put(state.handles, ref, :record)
    }

    {:ok, [{:pending_reply, ref, {:handle, ref}}], next_state}
  end

  defp handle_pending_bonjour(
         ref,
         %{kind: :register_record, timer_ref: timer_ref},
         {err_tag, reason},
         state
       )
       when err_tag in [:error, :terminal_error] do
    cancel_timer_safe(timer_ref)
    next_state = %{state | pending: Map.delete(state.pending, ref)}
    {:ok, [{:pending_reply, ref, {:error, to_publish_error(reason)}}], next_state}
  end

  defp handle_pending_bonjour(
         ref,
         %{kind: :resolve_service, instance: instance, grace_timer: old_timer} = entry,
         {:resolve_reply, reply},
         state
       ) do
    cancel_timer_safe(old_timer)

    if more_coming?(reply.flags) do
      schedule_resolve_grace(ref, entry, reply, state)
    else
      complete_resolve_service(ref, instance, reply, state)
    end
  end

  defp handle_pending_bonjour(
         ref,
         %{kind: :resolve_service, latest: latest, grace_timer: grace_timer},
         {err_tag, reason},
         state
       )
       when err_tag in [:error, :terminal_error] and (is_nil(latest) or reason == :closed) do
    cancel_timer_safe(grace_timer)
    if err_tag == :error, do: safe_cancel_async(state.server, ref)

    {:ok, [{:pending_reply, ref, {:error, to_error(reason)}}],
     %{state | pending: Map.delete(state.pending, ref)}}
  end

  defp handle_pending_bonjour(
         ref,
         %{kind: :resolve_service, instance: instance, latest: latest, grace_timer: grace_timer},
         {err_tag, _reason},
         state
       )
       when err_tag in [:error, :terminal_error] do
    cancel_timer_safe(grace_timer)
    if err_tag == :error, do: safe_cancel_async(state.server, ref)
    result = build_resolved_service(instance, latest)
    {:ok, [{:pending_reply, ref, result}], %{state | pending: Map.delete(state.pending, ref)}}
  end

  defp handle_pending_bonjour(
         ref,
         %{kind: :resolve_address},
         {:query_reply, %{flags: flags, rr_type: 12, rdata: rdata}},
         state
       ) do
    if add_flag?(flags) do
      safe_cancel_async(state.server, ref)

      result =
        case decode_wire_domain_name(rdata) do
          {:ok, hostname} -> {:value, hostname}
          {:error, %Error{} = err} -> {:error, err}
        end

      {:ok, [{:pending_reply, ref, result}], %{state | pending: Map.delete(state.pending, ref)}}
    else
      {:ok, [], state}
    end
  end

  defp handle_pending_bonjour(
         _ref,
         %{kind: :resolve_address},
         {:query_reply, _other},
         state
       ) do
    {:ok, [], state}
  end

  defp handle_pending_bonjour(
         ref,
         %{kind: :resolve_address},
         {err_tag, reason},
         state
       )
       when err_tag in [:error, :terminal_error] do
    if err_tag == :error, do: safe_cancel_async(state.server, ref)

    {:ok, [{:pending_reply, ref, {:error, to_error(reason)}}],
     %{state | pending: Map.delete(state.pending, ref)}}
  end

  defp handle_pending_bonjour(_ref, _entry, _other, state) do
    {:ok, [], state}
  end

  defp schedule_resolve_grace(ref, %{deadline: deadline} = entry, reply, state) do
    grace_ms = resolve_grace_ms(deadline)
    grace_timer_id = make_ref()
    grace_msg = {:bonjour_resolve_grace, ref, grace_timer_id}

    new_timer =
      if grace_ms == 0 do
        Server.sync_notify(state.server, self(), grace_msg)
        nil
      else
        Process.send_after(self(), {:bonjour_resolve_grace_tick, ref, grace_timer_id}, grace_ms)
      end

    updated_entry = %{
      entry
      | latest: reply,
        grace_timer: new_timer,
        grace_timer_id: grace_timer_id
    }

    {:ok, [], %{state | pending: Map.put(state.pending, ref, updated_entry)}}
  end

  defp complete_resolve_service(ref, instance, reply, state) do
    safe_cancel_async(state.server, ref)
    result = build_resolved_service(instance, reply)
    {:ok, [{:pending_reply, ref, result}], %{state | pending: Map.delete(state.pending, ref)}}
  end

  defp build_resolved_service(instance, reply) do
    case Txt.decode(reply.txt_record) do
      {:ok, txt} ->
        service = %Service{
          name: instance.name,
          type: trim_trailing_dot(instance.type),
          domain: trim_trailing_dot(instance.domain),
          subtypes: [],
          host: normalize_optional_host(reply.target),
          port: reply.port,
          txt: txt,
          addresses: [],
          interface_index: reply.interface_index
        }

        {:value, service}

      {:error, %Error{} = err} ->
        {:error, err}
    end
  end

  defp resolve_grace_ms(:infinity), do: @resolve_more_coming_grace_ms

  defp resolve_grace_ms(deadline) do
    remaining = remaining_ms(deadline)
    budget = max(remaining - @resolve_deadline_margin_ms, 0)
    min(budget, @resolve_more_coming_grace_ms)
  end

  defp start_pending_timer(_ref, :infinity), do: nil

  defp start_pending_timer(ref, ms) when is_integer(ms) and ms >= 0 do
    Process.send_after(self(), {:bonjour_pending_timeout, ref}, ms)
  end

  defp cancel_pending_timers(%{timer_ref: timer_ref}), do: cancel_timer_safe(timer_ref)
  defp cancel_pending_timers(%{grace_timer: grace_timer}), do: cancel_timer_safe(grace_timer)
  defp cancel_pending_timers(_entry), do: :ok

  defp cancel_all_pending_timers(pending) do
    Enum.each(pending, fn {_ref, entry} -> cancel_pending_timers(entry) end)
  end

  defp cancel_timer_safe(nil), do: :ok

  defp cancel_timer_safe(timer_ref) do
    _ = Process.cancel_timer(timer_ref, info: false)
    :ok
  end

  defp send_oneshot_reconfirm(frame, %__MODULE__{} = state) do
    transport = state.transport
    deadline = deadline_for(state.reconfirm_timeout)
    connect_opts = Keyword.put(state.transport_opts, :connect_timeout, remaining_ms(deadline))

    case transport.connect(connect_opts) do
      {:ok, sock} ->
        send_and_recv_reconfirm(transport, sock, frame, deadline, state)

      {:error, :timeout} ->
        {:error, Error.new(:timeout, :reconfirm_record), state}

      {:error, {:invalid_option, detail}} ->
        {:error, Error.new(:invalid_option, detail), state}

      {:error, reason} ->
        {:error, Error.new(:disconnected, reason), state}
    end
  end

  defp send_and_recv_reconfirm(transport, sock, frame, deadline, state) do
    with :ok <- transport.send(sock, frame),
         {:ok, <<status::signed-big-32>>} <- recv_exact(transport, sock, 4, deadline, <<>>) do
      if status == 0 do
        {:ok, state}
      else
        {:error, to_error(Frame.error_reason(status)), state}
      end
    else
      {:error, reason} -> {:error, to_error(reason), state}
    end
  after
    :ok = transport.close(sock)
  end

  defp recv_exact(_transport, _sock, 0, _deadline, acc), do: {:ok, acc}

  defp recv_exact(transport, sock, needed, deadline, acc) do
    case transport.recv(sock, needed, remaining_ms(deadline)) do
      {:ok, chunk} when is_binary(chunk) and byte_size(chunk) > 0 ->
        next_acc = <<acc::binary, chunk::binary>>

        if byte_size(chunk) >= needed do
          <<exact::binary-size(byte_size(acc) + needed), _rest::binary>> = next_acc
          {:ok, exact}
        else
          recv_exact(transport, sock, needed - byte_size(chunk), deadline, next_acc)
        end

      {:ok, <<>>} ->
        {:error, :closed}

      {:error, reason} ->
        {:error, reason}
    end
  end

  # ---------------------------------------------------------------------------
  # Event translation
  # ---------------------------------------------------------------------------

  defp translate_event(ref, _kind, {:error, reason}) do
    [{:event, ref, {:error, to_error(reason)}}]
  end

  defp translate_event(ref, :browse_services, {:browse_reply, reply}) do
    instance = %Instance{
      name: reply.name,
      type: normalize_browse_regtype(reply.regtype),
      domain: trim_trailing_dot(reply.domain),
      interface_index: reply.interface_index
    }

    event =
      if add_flag?(reply.flags),
        do: {:service_added, instance},
        else: {:service_removed, instance}

    [{:event, ref, event}]
  end

  defp translate_event(ref, :browse_service_types, {:browse_reply, reply}) do
    {svc_type, svc_domain} = parse_service_type_reply(reply.name, reply.regtype, reply.domain)

    event =
      if add_flag?(reply.flags),
        do: {:service_type_added, svc_type, svc_domain, reply.interface_index},
        else: {:service_type_removed, svc_type, svc_domain, reply.interface_index}

    [{:event, ref, event}]
  end

  defp translate_event(ref, :browse_domains, {:enumeration_reply, reply}) do
    domain = trim_trailing_dot(reply.domain)

    event =
      if add_flag?(reply.flags),
        do: {:domain_added, domain, reply.interface_index},
        else: {:domain_removed, domain, reply.interface_index}

    [{:event, ref, event}]
  end

  defp translate_event(ref, :watch_record, {:query_reply, reply}) do
    with {:ok, rr_type} <- Record.code_to_rr_type(reply.rr_type),
         {:ok, rr_class} <- Record.code_to_rr_class(reply.rr_class) do
      record = %Record{
        name: trim_trailing_dot(reply.name),
        type: rr_type,
        class: rr_class,
        rdata: reply.rdata,
        ttl: reply.ttl,
        interface_index: reply.interface_index
      }

      event =
        if add_flag?(reply.flags),
          do: {:record_added, record},
          else: {:record_removed, record}

      maybe_with_all_for_now(ref, event, reply.flags)
    else
      :error -> []
    end
  end

  defp translate_event(ref, {:watch_host, family}, {:addrinfo, reply}) do
    if matches_family?(reply.address, family) do
      event =
        if add_flag?(reply.flags),
          do: {:address_added, reply.address, reply.interface_index},
          else: {:address_removed, reply.address, reply.interface_index}

      maybe_with_all_for_now(ref, event, reply.flags)
    else
      []
    end
  end

  defp translate_event(_ref, _kind, _payload), do: []

  defp maybe_with_all_for_now(ref, event, flags) do
    if more_coming?(flags) do
      [{:event, ref, event}]
    else
      [{:event, ref, event}, {:event, ref, :all_for_now}]
    end
  end

  defp disconnect_stop(reason, %__MODULE__{handles: handles, pending: pending} = state) do
    cancel_all_pending_timers(pending)
    err = Error.new(:disconnected, reason)

    events =
      handles
      |> Map.keys()
      |> Enum.map(&{:terminal_event, &1, {:error, err}})

    {:stop, {:disconnected, reason}, events, %{state | handles: %{}, pending: %{}}}
  end

  # ---------------------------------------------------------------------------
  # Init option validation helpers
  # ---------------------------------------------------------------------------

  defp validate_keyword(opts, key) do
    if Keyword.keyword?(opts), do: :ok, else: {:error, Error.new(:invalid_option, {key, opts})}
  end

  defp collect_init_opts([], acc), do: {:ok, acc}

  defp collect_init_opts([{key, val} | rest], acc) do
    cond do
      key not in @init_opt_keys ->
        {:error, Error.new(:invalid_option, {:unknown_option, key})}

      Map.has_key?(acc, key) ->
        {:error, Error.new(:invalid_option, {:duplicate_option, key})}

      true ->
        collect_init_opts(rest, Map.put(acc, key, val))
    end
  end

  defp validate_transport(mod) when is_atom(mod) and not is_nil(mod) and not is_boolean(mod),
    do: {:ok, mod}

  defp validate_transport(other), do: {:error, Error.new(:invalid_option, {:transport, other})}

  defp validate_transport_opts(opts) do
    if Keyword.keyword?(opts),
      do: {:ok, opts},
      else: {:error, Error.new(:invalid_option, {:transport_opts, opts})}
  end

  defp validate_optional_path(:error), do: {:ok, nil}
  defp validate_optional_path({:ok, nil}), do: {:ok, nil}

  defp validate_optional_path({:ok, path}) when is_binary(path) and byte_size(path) > 0 do
    if Frame.nul_free?(path),
      do: {:ok, path},
      else: {:error, Error.new(:invalid_option, {:path, path})}
  end

  defp validate_optional_path({:ok, other}) do
    {:error, Error.new(:invalid_option, {:path, other})}
  end

  defp validate_timeout(:infinity, _key), do: {:ok, :infinity}

  defp validate_timeout(ms, _key) when is_integer(ms) and ms >= 0 and ms <= @max_u32,
    do: {:ok, ms}

  defp validate_timeout(other, key), do: {:error, Error.new(:invalid_option, {key, other})}

  defp maybe_put_new(opts, _key, nil), do: opts
  defp maybe_put_new(opts, key, value), do: Keyword.put_new(opts, key, value)

  # ---------------------------------------------------------------------------
  # DNS / wire conversion helpers
  # ---------------------------------------------------------------------------

  defp validate_optional_browse_subtype(type, opts) do
    case Keyword.fetch(opts, :subtype) do
      :error ->
        {:ok, nil}

      {:ok, subtype} ->
        with :ok <- Options.validate_subtype(subtype),
             :ok <- Options.validate_browse_service_subtype_pair(type, subtype: subtype) do
          {:ok, subtype}
        end
    end
  end

  defp normalize_browse_regtype(regtype) when is_binary(regtype) do
    [base_type | _] = String.split(regtype, ",", parts: 2)
    trim_trailing_dot(base_type)
  end

  defp build_regtype(type, []), do: trim_trailing_dot(type)

  defp build_regtype(type, subtypes) do
    base = trim_trailing_dot(type)
    Enum.join([base | Enum.map(subtypes, &trim_trailing_dot/1)], ",")
  end

  defp parse_service_type_reply(name, regtype, domain) do
    clean_name = trim_trailing_dot(name)
    clean_regtype = trim_trailing_dot(regtype)
    clean_domain = trim_trailing_dot(domain)

    case String.split(clean_regtype, ".", parts: 2) do
      [proto, rest_domain] when rest_domain != "" ->
        full_domain =
          if clean_domain == "", do: rest_domain, else: rest_domain <> "." <> clean_domain

        {clean_name <> "." <> proto, full_domain}

      [proto] ->
        {clean_name <> "." <> proto, clean_domain}
    end
  end

  # Per RFC 6762 Section 3, loopback (`127.0.0.0/8`, `::1`) and link-local
  # (`169.254.0.0/16`, `fe80::/10`) reverse zones are already resolved locally
  # or over mDNS by `mDNSResponder` with `flags = 0` (and `fe80::1` on `lo0`
  # requires `flags = 0`). Non-link-local addresses such as RFC 1918 LAN IPs
  # (`192.168.x.x`, `10.x.x.x`, `172.16-31.x.x`) route to unicast DNS unless
  # `kDNSServiceFlagsForceMulticast` (`0x400`) is set.
  defp reverse_query_flags({127, _, _, _}), do: 0
  defp reverse_query_flags({169, 254, _, _}), do: 0
  defp reverse_query_flags({0, 0, 0, 0, 0, 0, 0, 1}), do: 0
  defp reverse_query_flags({h1, _, _, _, _, _, _, _}) when h1 in 0xFE80..0xFEBF, do: 0
  defp reverse_query_flags(_ip), do: Frame.flag_force_multicast()

  defp ip_to_arpa({a, b, c, d})
       when a in 0..255 and b in 0..255 and c in 0..255 and d in 0..255 do
    {:ok, "#{d}.#{c}.#{b}.#{a}.in-addr.arpa."}
  end

  defp ip_to_arpa({h1, h2, h3, h4, h5, h6, h7, h8})
       when h1 in 0..0xFFFF and h2 in 0..0xFFFF and h3 in 0..0xFFFF and h4 in 0..0xFFFF and
              h5 in 0..0xFFFF and h6 in 0..0xFFFF and h7 in 0..0xFFFF and h8 in 0..0xFFFF do
    nibbles =
      [h1, h2, h3, h4, h5, h6, h7, h8]
      |> Enum.flat_map(&u16_to_hex_nibbles/1)
      |> Enum.reverse()
      |> Enum.join(".")

    {:ok, nibbles <> ".ip6.arpa."}
  end

  defp ip_to_arpa(_other), do: {:error, Error.new(:invalid_rdata, :invalid_ip)}

  defp u16_to_hex_nibbles(val) do
    [
      hex_nibble(band(bsr(val, 12), 0xF)),
      hex_nibble(band(bsr(val, 8), 0xF)),
      hex_nibble(band(bsr(val, 4), 0xF)),
      hex_nibble(band(val, 0xF))
    ]
  end

  defp hex_nibble(n) when n < 10, do: <<?0 + n>>
  defp hex_nibble(n), do: <<?a + n - 10>>

  @doc false
  @spec decode_wire_domain_name(binary()) :: {:ok, String.t()} | {:error, Error.t()}
  def decode_wire_domain_name(bin) when is_binary(bin) do
    case parse_wire_labels(bin, []) do
      {:ok, []} -> {:error, Error.new(:invalid_dns_name, :empty_name)}
      {:ok, labels} -> DnsName.join(labels)
      {:error, reason} -> {:error, Error.new(:invalid_dns_name, reason)}
    end
  end

  def decode_wire_domain_name(_other), do: {:error, Error.new(:invalid_dns_name, :invalid_input)}

  defp parse_wire_labels(<<0>>, acc), do: {:ok, :lists.reverse(acc)}
  defp parse_wire_labels(<<0, _trailing::binary>>, _acc), do: {:error, :trailing_bytes}

  defp parse_wire_labels(<<len, rest::binary>>, acc)
       when len >= 1 and len <= 63 and byte_size(rest) >= len do
    <<label::binary-size(len), tail::binary>> = rest
    parse_wire_labels(tail, [label | acc])
  end

  defp parse_wire_labels(_other, _acc), do: {:error, :invalid_wire_domain_name}

  defp record_scope_flag(true), do: Frame.flag_shared()
  defp record_scope_flag(false), do: Frame.flag_unique()

  # Mirror `reverse_query_flags/1`: non-loopback, non-link-local `.in-addr.arpa`
  # and `.ip6.arpa` records require `kDNSServiceFlagsForceMulticast` so
  # `mDNSResponder` publishes them over mDNS instead of attempting unicast DDNS.
  defp record_register_flags(fullname, shared) do
    base = record_scope_flag(shared)

    if non_link_local_reverse_zone?(fullname) do
      bor(base, Frame.flag_force_multicast())
    else
      base
    end
  end

  defp non_link_local_reverse_zone?(name) when is_binary(name) do
    normalized = name |> trim_trailing_dot() |> String.downcase()

    cond do
      String.ends_with?(normalized, ".in-addr.arpa") ->
        not (String.ends_with?(normalized, ".127.in-addr.arpa") or
               String.ends_with?(normalized, ".254.169.in-addr.arpa"))

      String.ends_with?(normalized, ".ip6.arpa") ->
        not (normalized ==
               "1.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.ip6.arpa" or
               String.ends_with?(normalized, ".8.e.f.ip6.arpa") or
               String.ends_with?(normalized, ".9.e.f.ip6.arpa") or
               String.ends_with?(normalized, ".a.e.f.ip6.arpa") or
               String.ends_with?(normalized, ".b.e.f.ip6.arpa"))

      true ->
        false
    end
  end

  defp family_to_protocol(:inet), do: Frame.protocol_ipv4()
  defp family_to_protocol(:inet6), do: Frame.protocol_ipv6()
  defp family_to_protocol(:any), do: bor(Frame.protocol_ipv4(), Frame.protocol_ipv6())

  defp matches_family?({_, _, _, _}, :inet), do: true
  defp matches_family?({_, _, _, _, _, _, _, _}, :inet6), do: true
  defp matches_family?({_, _, _, _}, :any), do: true
  defp matches_family?({_, _, _, _, _, _, _, _}, :any), do: true
  defp matches_family?(_ip, _family), do: false

  defp encode_rr_type(rr_type) do
    case Record.rr_type_to_code(rr_type) do
      {:ok, code} -> {:ok, code}
      :error -> {:error, Error.new(:invalid_option, {:type, rr_type})}
    end
  end

  defp encode_rr_class(rr_class) do
    case Record.rr_class_to_code(rr_class) do
      {:ok, code} -> {:ok, code}
      :error -> {:error, Error.new(:invalid_option, {:class, rr_class})}
    end
  end

  defp add_flag?(flags), do: band(flags, Frame.flag_add()) != 0
  defp more_coming?(flags), do: band(flags, Frame.flag_more_coming()) != 0

  defp normalize_optional_host(nil), do: nil

  defp normalize_optional_host(host) when is_binary(host) do
    case trim_trailing_dot(host) do
      "" -> nil
      trimmed -> trimmed
    end
  end

  # Strips at most one unescaped trailing root dot (preceded by an even number
  # of backslashes), preserving escaped trailing dots such as `foo\.`.
  defp trim_trailing_dot(str) when is_binary(str) do
    size = byte_size(str)

    if size > 0 and :binary.at(str, size - 1) == ?. and
         rem(count_trailing_backslashes(str, size - 2, 0), 2) == 0 do
      binary_part(str, 0, size - 1)
    else
      str
    end
  end

  defp count_trailing_backslashes(_bin, idx, acc) when idx < 0, do: acc

  defp count_trailing_backslashes(bin, idx, acc) do
    if :binary.at(bin, idx) == ?\\ do
      count_trailing_backslashes(bin, idx - 1, acc + 1)
    else
      acc
    end
  end

  defp to_publish_error(:collision), do: :collision
  defp to_publish_error(reason), do: to_error(reason)

  defp to_error(%Error{} = err), do: err
  defp to_error(:closed), do: Error.new(:disconnected, :closed)
  defp to_error(:not_connected), do: Error.new(:disconnected, :not_connected)
  defp to_error(:timeout), do: Error.new(:timeout)
  defp to_error(:collision), do: Error.new(:collision)
  defp to_error(:unsupported), do: Error.new(:unsupported)
  defp to_error(:not_found), do: Error.new(:not_found)
  defp to_error({:invalid_option, detail}), do: Error.new(:invalid_option, detail)
  defp to_error(:invalid_escape), do: Error.new(:invalid_dns_name, :invalid_escape)
  defp to_error(:embedded_nul), do: Error.new(:invalid_dns_name, :embedded_nul)
  defp to_error(:txt_too_large), do: Error.new(:invalid_txt, :txt_too_large)
  defp to_error(:rdata_too_large), do: Error.new(:invalid_rdata, :rdata_too_large)
  defp to_error(:bad_reference), do: Error.new(:invalid_state, :bad_reference)
  defp to_error(:invalid_state), do: Error.new(:invalid_state)
  defp to_error(reason), do: Error.new(:daemon_error, reason)

  defp safe_connect(server, timeout) do
    Server.connect(server, timeout)
  catch
    :exit, {:timeout, _} -> {:error, :timeout}
    :exit, reason -> {:error, reason}
  end

  defp safe_call(fun) do
    fun.()
  catch
    :exit, {:timeout, _} -> {:error, :timeout}
    :exit, reason -> {:error, reason}
  end

  defp safe_cancel(server, ref) do
    Server.cancel(server, ref)
    :ok
  catch
    :exit, _reason -> :ok
  end

  defp safe_cancel_async(server, ref) do
    Server.cancel_async(server, ref)
  end

  defp cleanup_failed_server(server, mon) do
    Process.demonitor(mon, [:flush])

    try do
      Server.stop(server)
    catch
      :exit, _reason -> :ok
    end

    receive do
      {:EXIT, ^server, _reason} -> :ok
    after
      0 -> :ok
    end
  end

  defp deadline_from_opts(opts, fallback_timeout) do
    case Keyword.get(opts, :deadline) do
      :infinity -> :infinity
      ms when is_integer(ms) -> ms
      _other -> deadline_for(fallback_timeout)
    end
  end

  defp register_deadline(opts, register_timeout) do
    earlier_deadline(
      Keyword.get(opts, :deadline, :infinity),
      deadline_for(register_timeout)
    )
  end

  defp earlier_deadline(:infinity, b), do: b
  defp earlier_deadline(a, :infinity), do: a
  defp earlier_deadline(a, b) when is_integer(a) and is_integer(b), do: min(a, b)
  defp earlier_deadline(_other, b), do: b

  defp deadline_for(:infinity), do: :infinity

  defp deadline_for(ms) when is_integer(ms) and ms >= 0 do
    System.monotonic_time(:millisecond) + ms
  end

  defp remaining_ms(:infinity), do: :infinity

  defp remaining_ms(deadline) do
    max(deadline - System.monotonic_time(:millisecond), 0)
  end
end
