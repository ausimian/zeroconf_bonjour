defmodule Zeroconf.Bonjour.Contract.FakeDaemon do
  @moduledoc """
  Lightweight in-process fake `mDNSResponder` daemon driving
  `Zeroconf.Bonjour.Test.FakeTransport` for the shared Zeroconf contract suite.

  Decodes real client IPC frames via `Deframer` and `Frame`, encodes real
  daemon replies (and fault injections) over `FakeTransport`, and tracks active
  daemon-side operations and registered records for resource leak assertions.
  """

  use GenServer

  import Bitwise, only: [band: 2, bor: 2]

  alias Zeroconf.Bonjour.Test.FakeTransport
  alias Zeroconf.Bonjour.Wire.{Deframer, Frame, Header}
  alias Zeroconf.Codec.{Rdata, Txt}
  alias Zeroconf.{Instance, Record}

  @err_unknown -65_537

  # ---------------------------------------------------------------------------
  # Client API
  # ---------------------------------------------------------------------------

  def start_link(opts \\ []) do
    GenServer.start_link(__MODULE__, opts)
  end

  def transport(daemon), do: GenServer.call(daemon, :transport)
  def active_count(daemon), do: GenServer.call(daemon, :active_count)
  def main_conn_id(daemon), do: GenServer.call(daemon, :main_conn_id)
  def put_script(daemon, key, value), do: GenServer.call(daemon, {:put_script, key, value})

  def push_event(daemon, ctx_token, event) do
    GenServer.call(daemon, {:push_event, ctx_token, event})
  end

  def push_subtype_event(daemon, ctx_token, direction, subtype, inst) do
    GenServer.call(daemon, {:push_subtype_event, ctx_token, direction, subtype, inst})
  end

  def push_error(daemon, ctx_token, reason) do
    GenServer.call(daemon, {:push_error, ctx_token, reason})
  end

  def inject_service_late_collision(daemon, ctx_token, auto_rename) do
    GenServer.call(daemon, {:inject_service_late_collision, ctx_token, auto_rename})
  end

  def release_stalled_lookup(daemon, stall_token, response) do
    GenServer.call(daemon, {:release_stalled_lookup, stall_token, response})
  end

  def release_stalled_registration(daemon, stall_token) do
    GenServer.call(daemon, {:release_stalled_registration, stall_token})
  end

  def disconnect(daemon, reason), do: GenServer.call(daemon, {:disconnect, reason})

  # ---------------------------------------------------------------------------
  # GenServer callbacks
  # ---------------------------------------------------------------------------

  @impl GenServer
  def init(opts) do
    {:ok, transport} = FakeTransport.start_link(notify: self())

    {:ok,
     %{
       transport: transport,
       auto_establish: Keyword.get(opts, :auto_establish, true),
       main_conn_id: nil,
       deframers: %{},
       active_ops: %{},
       active_records: %{},
       record_ctx_to_index: %{},
       service_meta: %{},
       scripts: %{}
     }}
  end

  @impl GenServer
  def handle_call(:transport, _from, state) do
    {:reply, state.transport, state}
  end

  def handle_call(:active_count, _from, state) do
    {:reply, map_size(state.active_ops) + map_size(state.active_records), state}
  end

  def handle_call(:main_conn_id, _from, state) do
    {:reply, state.main_conn_id, state}
  end

  def handle_call({:put_script, key, value}, _from, state) do
    {:reply, :ok, %{state | scripts: Map.put(state.scripts, key, value)}}
  end

  def handle_call({:push_event, {:conn, conn_id, client_context}, event}, _from, state) do
    if is_integer(conn_id) and conn_id == state.main_conn_id do
      {:ok, wire} = encode_discovery_reply(client_context, event)
      _ = FakeTransport.peer_send(state.transport, conn_id, wire)
    end

    {:reply, :ok, state}
  end

  def handle_call({:push_event, client_context, event}, _from, state) do
    conn_id = state.main_conn_id

    if is_integer(conn_id) do
      {:ok, wire} = encode_discovery_reply(client_context, event)
      _ = FakeTransport.peer_send(state.transport, conn_id, wire)
    end

    {:reply, :ok, state}
  end

  def handle_call({:push_subtype_event, client_context, direction, subtype, inst}, _from, state) do
    conn_id = state.main_conn_id

    if is_integer(conn_id) do
      flags = if direction == :added, do: Frame.flag_add(), else: 0
      wire_regtype = "#{trim_dot(inst.type)},#{subtype}."

      {:ok, wire} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: flags,
             interface_index: inst.interface_index,
             error: 0,
             name: inst.name,
             regtype: wire_regtype,
             domain: ensure_dot(inst.domain)
           }},
          client_context
        )

      _ = FakeTransport.peer_send(state.transport, conn_id, wire)
    end

    {:reply, :ok, state}
  end

  def handle_call({:push_error, client_context, reason}, _from, state) do
    conn_id = state.main_conn_id

    if is_integer(conn_id) do
      err_code = if reason == :collision, do: Frame.err_name_conflict(), else: @err_unknown

      case Map.get(state.active_ops, client_context) do
        %{kind: :reg_service} ->
          send_reg_service_error(state.transport, conn_id, client_context, err_code)

        _other ->
          send_async_error(state.transport, conn_id, client_context, err_code)
      end
    end

    # Terminal error on reg_record removes the record in Mux without a cancel frame.
    next_state = delete_record_by_ctx(state, client_context)
    {:reply, :ok, next_state}
  end

  def handle_call({:inject_service_late_collision, client_context, true}, _from, state) do
    conn_id = state.main_conn_id

    next_state =
      case Map.fetch(state.service_meta, client_context) do
        {:ok, meta} when is_integer(conn_id) ->
          next_seq = meta.rename_seq + 1
          renamed = "#{meta.base_name} (#{next_seq})"

          send_reg_service_ok(
            state.transport,
            conn_id,
            client_context,
            renamed,
            meta.regtype,
            meta.domain
          )

          %{
            state
            | service_meta:
                Map.put(state.service_meta, client_context, %{meta | rename_seq: next_seq})
          }

        _other ->
          state
      end

    {:reply, :ok, next_state}
  end

  def handle_call({:inject_service_late_collision, client_context, false}, _from, state) do
    conn_id = state.main_conn_id

    if is_integer(conn_id) do
      send_reg_service_error(state.transport, conn_id, client_context, Frame.err_name_conflict())
    end

    {:reply, :ok, state}
  end

  def handle_call(
        {:release_stalled_lookup, {:bonjour_stall, conn_id, ctx, req}, response},
        _from,
        state
      ) do
    if active_main_conn?(state, conn_id) do
      send_resolve_response(state.transport, conn_id, ctx, req, {:ok, response})
    end

    {:reply, :ok, state}
  end

  def handle_call(
        {:release_stalled_registration, {:bonjour_reg_stall, conn_id, ctx, req}},
        _from,
        state
      ) do
    next_state =
      if active_main_conn?(state, conn_id) do
        base_type = req.regtype |> String.split(",", parts: 2) |> hd() |> ensure_dot()
        domain = ensure_dot(req.domain)
        send_reg_service_ok(state.transport, conn_id, ctx, req.name, base_type, domain)
        maybe_put_active_service_meta(state, ctx, req.name, base_type, domain)
      else
        state
      end

    {:reply, :ok, next_state}
  end

  def handle_call({:disconnect, reason}, _from, state) do
    old_conn_id = state.main_conn_id

    if is_integer(old_conn_id) do
      if reason == :closed do
        FakeTransport.peer_close(state.transport, old_conn_id)
      else
        FakeTransport.peer_error(state.transport, old_conn_id, reason)
      end
    end

    next =
      %{
        state
        | main_conn_id: nil,
          active_ops: %{},
          active_records: %{},
          record_ctx_to_index: %{},
          service_meta: %{}
      }
      |> drop_conn_scripts(old_conn_id)

    {:reply, :ok, next}
  end

  @impl GenServer
  def handle_info({:fake_transport_connected, conn_id}, state) do
    deframers = Map.put(state.deframers, conn_id, Deframer.new(expect_sync_ack: false))
    {:noreply, %{state | deframers: deframers}}
  end

  def handle_info({:fake_transport_closed, conn_id}, state) do
    next =
      state
      |> drop_conn_ops(conn_id)
      |> drop_conn_scripts(conn_id)
      |> Map.update!(:deframers, &Map.delete(&1, conn_id))
      |> maybe_clear_main_conn(conn_id)

    {:noreply, next}
  end

  def handle_info({:fake_transport_sent, conn_id, chunk}, state) do
    deframer = Map.get(state.deframers, conn_id, Deframer.new(expect_sync_ack: false))

    case Deframer.feed(deframer, chunk) do
      {:ok, events, next_deframer} ->
        base = %{state | deframers: Map.put(state.deframers, conn_id, next_deframer)}
        next_state = Enum.reduce(events, base, &handle_raw_event(conn_id, &1, &2))
        {:noreply, next_state}

      {:error, _prefix, _reason} ->
        {:noreply, state}
    end
  end

  def handle_info(_msg, state), do: {:noreply, state}

  @impl GenServer
  def terminate(_reason, %{transport: transport}) do
    if Process.alive?(transport), do: GenServer.stop(transport, :normal, 2_000)
    :ok
  catch
    :exit, _ -> :ok
  end

  # ---------------------------------------------------------------------------
  # Frame handling
  # ---------------------------------------------------------------------------

  defp handle_raw_event(conn_id, {:frame, %Header{} = hdr, payload}, state) do
    case Frame.decode_request(hdr, payload) do
      {:ok, req} -> dispatch_request(conn_id, hdr, req, state)
      {:error, _reason} -> state
    end
  end

  defp handle_raw_event(_conn_id, _other, state), do: state

  defp dispatch_request(conn_id, _hdr, :connection, state) do
    :ok = FakeTransport.peer_send(state.transport, conn_id, <<0, 0, 0, 0>>)
    %{state | main_conn_id: conn_id}
  end

  defp dispatch_request(conn_id, _hdr, {:reconfirm_record, _params}, state) do
    :ok = FakeTransport.peer_send(state.transport, conn_id, <<0, 0, 0, 0>>)
    state
  end

  defp dispatch_request(conn_id, %Header{client_context: ctx}, {:reg_service, req}, state) do
    state = put_op(state, ctx, conn_id, :reg_service)

    if state.auto_establish do
      reply_reg_service(conn_id, ctx, req, state)
    else
      state
    end
  end

  defp dispatch_request(
         conn_id,
         %Header{client_context: ctx, reg_index: reg_index},
         {:reg_record, req},
         state
       ) do
    state = put_record(state, reg_index, ctx, conn_id)

    if state.auto_establish do
      reply_reg_record(conn_id, ctx, reg_index, req, state)
    else
      state
    end
  end

  defp dispatch_request(
         conn_id,
         %Header{client_context: update_ctx, reg_index: reg_index},
         {:update_record, _req},
         state
       ) do
    case pop_script(state, {:update_record_error, conn_id, reg_index}) do
      {{:ok, _reason}, next_state} ->
        send_async_error(state.transport, conn_id, update_ctx, @err_unknown)
        next_state

      {:default, next_state} ->
        next_state
    end
  end

  defp dispatch_request(_conn_id, %Header{reg_index: reg_index}, {:remove_record, _req}, state) do
    delete_record(state, reg_index)
  end

  defp dispatch_request(_conn_id, %Header{client_context: ctx}, :cancel, state) do
    state
    |> delete_op(ctx)
    |> delete_record_by_ctx(ctx)
  end

  defp dispatch_request(conn_id, %Header{client_context: ctx}, {:browse, _req}, state) do
    put_op(state, ctx, conn_id, :browse)
  end

  defp dispatch_request(conn_id, %Header{client_context: ctx}, {:enumeration, _req}, state) do
    put_op(state, ctx, conn_id, :enumeration)
  end

  defp dispatch_request(conn_id, %Header{client_context: ctx}, {:resolve, req}, state) do
    state = put_op(state, ctx, conn_id, :resolve)
    {script, next_state} = pop_resolve_service_script(state, req)

    case script do
      {:ok, {:stall, notify_pid}} ->
        send(notify_pid, {:stalled_lookup, {:bonjour_stall, conn_id, ctx, req}})

      other ->
        send_resolve_response(state.transport, conn_id, ctx, req, other)
    end

    next_state
  end

  defp dispatch_request(conn_id, %Header{client_context: ctx}, {:addrinfo, req}, state) do
    state = put_op(state, ctx, conn_id, :addrinfo)
    host = trim_dot(req.hostname)
    {script, next_state} = pop_script(state, {:resolve_host, host})
    send_addrinfo_events(state.transport, conn_id, ctx, host, script)
    next_state
  end

  defp dispatch_request(conn_id, %Header{client_context: ctx}, {:query, req}, state) do
    state = put_op(state, ctx, conn_id, :query)
    handle_query(conn_id, ctx, req, state)
  end

  defp dispatch_request(_conn_id, _hdr, _other, state), do: state

  defp pop_resolve_service_script(state, req) do
    norm_type = trim_dot(req.regtype)
    norm_domain = normalize_domain(req.domain)
    req_if = req.interface_index

    case pop_script(state, {:resolve_service, req.name, norm_type, norm_domain, req_if}) do
      {{:ok, _} = hit, next_state} ->
        {hit, next_state}

      {:default, next_state} when req_if != 0 ->
        pop_script(next_state, {:resolve_service, req.name, norm_type, norm_domain, 0})

      {:default, next_state} ->
        {:default, next_state}
    end
  end

  # ---------------------------------------------------------------------------
  # Request reply helpers
  # ---------------------------------------------------------------------------

  defp reply_reg_service(conn_id, ctx, req, state) do
    case pop_script(state, {:stall_register_service, req.name}) do
      {{:ok, notify_pid}, next_state} ->
        send(notify_pid, {:stalled_registration, {:bonjour_reg_stall, conn_id, ctx, req}})
        next_state

      {:default, next_state} ->
        reply_reg_service_immediate(conn_id, ctx, req, next_state)
    end
  end

  defp reply_reg_service_immediate(conn_id, ctx, req, state) do
    {collision, next_state} = pop_script(state, {:service_collision, req.name})
    no_auto_rename? = band(req.flags, Frame.flag_no_auto_rename()) != 0
    base_type = req.regtype |> String.split(",", parts: 2) |> hd() |> ensure_dot()
    domain = ensure_dot(req.domain)

    case {collision, no_auto_rename?} do
      {{:ok, true}, true} ->
        send_async_error(state.transport, conn_id, ctx, Frame.err_name_conflict())
        next_state

      {{:ok, true}, false} ->
        renamed = "#{req.name} (2)"
        send_reg_service_ok(state.transport, conn_id, ctx, renamed, base_type, domain)
        put_service_meta(next_state, ctx, req.name, base_type, domain, 2)

      _other ->
        send_reg_service_ok(state.transport, conn_id, ctx, req.name, base_type, domain)
        put_service_meta(next_state, ctx, req.name, base_type, domain, 1)
    end
  end

  defp maybe_put_active_service_meta(state, ctx, name, base_type, domain) do
    if Map.has_key?(state.active_ops, ctx) do
      put_service_meta(state, ctx, name, base_type, domain, 1)
    else
      state
    end
  end

  defp put_service_meta(state, ctx, base_name, regtype, domain, seq) do
    meta = %{base_name: base_name, regtype: regtype, domain: domain, rename_seq: seq}
    %{state | service_meta: Map.put(state.service_meta, ctx, meta)}
  end

  defp send_reg_service_error(transport, conn_id, ctx, err_code) do
    {:ok, wire} =
      Frame.encode_reply(
        {:reg_service_reply,
         %{
           flags: 0,
           interface_index: 0,
           error: err_code,
           name: "",
           regtype: "",
           domain: ""
         }},
        ctx
      )

    _ = FakeTransport.peer_send(transport, conn_id, wire)
    :ok
  end

  defp send_reg_service_ok(transport, conn_id, ctx, name, regtype, domain) do
    {:ok, wire} =
      Frame.encode_reply(
        {:reg_service_reply,
         %{
           flags: Frame.flag_add(),
           interface_index: 0,
           error: 0,
           name: name,
           regtype: regtype,
           domain: domain
         }},
        ctx
      )

    _ = FakeTransport.peer_send(transport, conn_id, wire)
    :ok
  end

  defp reply_reg_record(conn_id, ctx, reg_index, req, state) do
    name = trim_dot(req.fullname)
    {collision, next_state} = pop_script(state, {:record_collision, name})
    unique? = band(req.flags, Frame.flag_unique()) != 0

    case {collision, unique?} do
      {{:ok, true}, true} ->
        send_async_error(state.transport, conn_id, ctx, Frame.err_name_conflict())
        delete_record(next_state, reg_index)

      _other ->
        {:ok, wire} =
          Frame.encode_reply(
            {:reg_record_reply, %{flags: 0, interface_index: req.interface_index, error: 0}},
            ctx
          )

        :ok = FakeTransport.peer_send(state.transport, conn_id, wire)
        next_state
    end
  end

  defp send_resolve_response(transport, conn_id, ctx, req, {:ok, {:ok, spec}}) do
    {:ok, txt_wire} = Txt.encode(spec.txt)
    ifi = Map.get(spec, :interface_index, req.interface_index)

    {:ok, wire} =
      Frame.encode_reply(
        {:resolve_reply,
         %{
           flags: 0,
           interface_index: ifi,
           error: 0,
           fullname: "#{req.name}.#{trim_dot(req.regtype)}.#{trim_dot(req.domain)}.",
           target: ensure_dot(spec.host),
           port: spec.port,
           txt_record: txt_wire
         }},
        ctx
      )

    _ = FakeTransport.peer_send(transport, conn_id, wire)
    :ok
  end

  defp send_resolve_response(transport, conn_id, ctx, _req, {:ok, {:error, _reason}}) do
    send_async_error(transport, conn_id, ctx, @err_unknown)
  end

  defp send_resolve_response(_transport, _conn_id, _ctx, _req, _other), do: :ok

  defp send_addrinfo_events(transport, conn_id, ctx, host, {:ok, events}) when is_list(events) do
    wire =
      Enum.map_join(events, "", fn
        {:address_added, ip, ifi} ->
          encode_addrinfo_frame(
            ctx,
            host,
            ip,
            ifi,
            bor(Frame.flag_add(), Frame.flag_more_coming()),
            120
          )

        {:address_removed, ip, ifi} ->
          encode_addrinfo_frame(ctx, host, ip, ifi, Frame.flag_more_coming(), 0)

        {:error, reason} ->
          {:ok, frame} =
            Frame.encode_reply(
              {:async_error, %{flags: 0, interface_index: 0, error: error_code(reason)}},
              ctx
            )

          frame
      end)

    if wire != "", do: :ok = FakeTransport.peer_send(transport, conn_id, wire)
  end

  defp send_addrinfo_events(_transport, _conn_id, _ctx, _host, _other), do: :ok

  defp encode_addrinfo_frame(ctx, host, ip, ifi, flags, ttl) do
    {:ok, rr_atom, rdata} = Rdata.encode_ip(ip)
    rr_type = if rr_atom == :a, do: Frame.type_a(), else: Frame.type_aaaa()

    {:ok, frame} =
      Frame.encode_reply(
        {:addrinfo_reply,
         %{
           flags: flags,
           interface_index: ifi,
           error: 0,
           hostname: ensure_dot(host),
           rr_type: rr_type,
           rr_class: Frame.class_in(),
           rdata: rdata,
           ttl: ttl
         }},
        ctx
      )

    frame
  end

  defp handle_query(conn_id, ctx, %{rr_type: 12, name: name} = req, state) do
    case parse_arpa_ip(name) do
      {:ok, ip} ->
        case pop_script(state, {:resolve_address, ip}) do
          {:default, next_state} ->
            handle_regular_query(conn_id, ctx, req, next_state)

          {script, next_state} ->
            send_ptr_response(state.transport, conn_id, ctx, req, script)
            next_state
        end

      :error ->
        handle_regular_query(conn_id, ctx, req, state)
    end
  end

  defp handle_query(conn_id, ctx, req, state) do
    handle_regular_query(conn_id, ctx, req, state)
  end

  defp handle_regular_query(conn_id, ctx, req, state) do
    clean_name = trim_dot(req.name)
    {script, next_state} = pop_script(state, {:query_record, clean_name, req.rr_type})

    case script do
      {:ok, events} when is_list(events) ->
        send_query_events(state.transport, conn_id, ctx, events)

      _other ->
        :ok
    end

    next_state
  end

  defp send_ptr_response(transport, conn_id, ctx, req, {:ok, {:ok, hostname}}) do
    send_ptr_hostname(transport, conn_id, ctx, req, hostname)
  end

  defp send_ptr_response(
         transport,
         conn_id,
         ctx,
         req,
         {:ok, {:conflict, multicast_host, unicast_host}}
       ) do
    force_multicast? = band(req.flags, Frame.flag_force_multicast()) != 0
    chosen = if force_multicast?, do: multicast_host, else: unicast_host
    send_ptr_hostname(transport, conn_id, ctx, req, chosen)
  end

  defp send_ptr_response(transport, conn_id, ctx, _req, {:ok, {:error, _reason}}) do
    send_async_error(transport, conn_id, ctx, @err_unknown)
  end

  defp send_ptr_response(_transport, _conn_id, _ctx, _req, _other), do: :ok

  defp send_ptr_hostname(transport, conn_id, ctx, req, hostname) do
    rdata = encode_wire_name(hostname)

    {:ok, wire} =
      Frame.encode_reply(
        {:query_reply,
         %{
           flags: Frame.flag_add(),
           interface_index: req.interface_index,
           error: 0,
           name: ensure_dot(req.name),
           rr_type: Frame.type_ptr(),
           rr_class: Frame.class_in(),
           rdata: rdata,
           ttl: 120
         }},
        ctx
      )

    :ok = FakeTransport.peer_send(transport, conn_id, wire)
  end

  defp send_query_events(transport, conn_id, ctx, events) do
    wire =
      Enum.map_join(events, "", fn event ->
        {:ok, frame} = encode_discovery_reply(ctx, event)
        frame
      end)

    if wire != "", do: :ok = FakeTransport.peer_send(transport, conn_id, wire)
  end

  defp send_async_error(transport, conn_id, ctx, code) do
    {:ok, wire} =
      Frame.encode_reply({:async_error, %{flags: 0, interface_index: 0, error: code}}, ctx)

    _ = FakeTransport.peer_send(transport, conn_id, wire)
    :ok
  end

  # ---------------------------------------------------------------------------
  # Discovery reply encoding (flags leave MoreComing=0 to also exercise batch suppression)
  # ---------------------------------------------------------------------------

  defp encode_discovery_reply(ctx, {:service_added, %Instance{} = inst}) do
    Frame.encode_reply(
      {:browse_reply,
       %{
         flags: Frame.flag_add(),
         interface_index: inst.interface_index,
         error: 0,
         name: inst.name,
         regtype: ensure_dot(inst.type),
         domain: ensure_dot(inst.domain)
       }},
      ctx
    )
  end

  defp encode_discovery_reply(ctx, {:service_removed, %Instance{} = inst}) do
    Frame.encode_reply(
      {:browse_reply,
       %{
         flags: 0,
         interface_index: inst.interface_index,
         error: 0,
         name: inst.name,
         regtype: ensure_dot(inst.type),
         domain: ensure_dot(inst.domain)
       }},
      ctx
    )
  end

  defp encode_discovery_reply(ctx, {:service_type_added, type, domain, ifi}) do
    encode_service_type_reply(ctx, Frame.flag_add(), type, domain, ifi)
  end

  defp encode_discovery_reply(ctx, {:service_type_removed, type, domain, ifi}) do
    encode_service_type_reply(ctx, 0, type, domain, ifi)
  end

  defp encode_discovery_reply(ctx, {:domain_added, domain, ifi}) do
    Frame.encode_reply(
      {:enumeration_reply,
       %{
         flags: Frame.flag_add(),
         interface_index: ifi,
         error: 0,
         domain: ensure_dot(domain)
       }},
      ctx
    )
  end

  defp encode_discovery_reply(ctx, {:domain_removed, domain, ifi}) do
    Frame.encode_reply(
      {:enumeration_reply,
       %{
         flags: 0,
         interface_index: ifi,
         error: 0,
         domain: ensure_dot(domain)
       }},
      ctx
    )
  end

  defp encode_discovery_reply(ctx, {:record_added, %Record{} = rec}) do
    encode_record_reply(ctx, Frame.flag_add(), rec)
  end

  defp encode_discovery_reply(ctx, {:record_removed, %Record{} = rec}) do
    encode_record_reply(ctx, 0, rec)
  end

  defp encode_discovery_reply(ctx, {:error, reason}) do
    Frame.encode_reply(
      {:async_error, %{flags: 0, interface_index: 0, error: error_code(reason)}},
      ctx
    )
  end

  defp error_code(:collision), do: Frame.err_name_conflict()
  defp error_code(_reason), do: @err_unknown

  defp encode_service_type_reply(ctx, flags, type, domain, ifi) do
    [svc_name, proto] = String.split(trim_dot(type), ".", parts: 2)

    Frame.encode_reply(
      {:browse_reply,
       %{
         flags: flags,
         interface_index: ifi,
         error: 0,
         name: svc_name,
         regtype: "#{proto}.",
         domain: ensure_dot(domain)
       }},
      ctx
    )
  end

  defp encode_record_reply(ctx, flags, %Record{} = rec) do
    {:ok, rr_type} = Record.rr_type_to_code(rec.type)
    {:ok, rr_class} = Record.rr_class_to_code(rec.class)

    Frame.encode_reply(
      {:query_reply,
       %{
         flags: flags,
         interface_index: rec.interface_index,
         error: 0,
         name: ensure_dot(rec.name),
         rr_type: rr_type,
         rr_class: rr_class,
         rdata: rec.rdata,
         ttl: rec.ttl || 0
       }},
      ctx
    )
  end

  # ---------------------------------------------------------------------------
  # State tracking & DNS helpers
  # ---------------------------------------------------------------------------

  defp put_op(state, ctx, conn_id, kind) do
    %{state | active_ops: Map.put(state.active_ops, ctx, %{conn_id: conn_id, kind: kind})}
  end

  defp delete_op(state, ctx) do
    %{
      state
      | active_ops: Map.delete(state.active_ops, ctx),
        service_meta: Map.delete(state.service_meta, ctx)
    }
  end

  defp put_record(state, reg_index, ctx, conn_id) do
    %{
      state
      | active_records: Map.put(state.active_records, reg_index, %{conn_id: conn_id, ctx: ctx}),
        record_ctx_to_index: Map.put(state.record_ctx_to_index, ctx, reg_index)
    }
  end

  defp delete_record(state, reg_index) do
    case Map.pop(state.active_records, reg_index) do
      {nil, _} ->
        state

      {%{ctx: ctx}, next_records} ->
        %{
          state
          | active_records: next_records,
            record_ctx_to_index: Map.delete(state.record_ctx_to_index, ctx)
        }
    end
  end

  defp delete_record_by_ctx(state, ctx) do
    case Map.pop(state.record_ctx_to_index, ctx) do
      {nil, _} ->
        state

      {reg_index, next_map} ->
        %{
          state
          | active_records: Map.delete(state.active_records, reg_index),
            record_ctx_to_index: next_map
        }
    end
  end

  defp drop_conn_ops(state, conn_id) do
    next_ops =
      state.active_ops
      |> Enum.reject(fn {_ctx, entry} -> entry.conn_id == conn_id end)
      |> Map.new()

    next_records =
      state.active_records
      |> Enum.reject(fn {_idx, entry} -> entry.conn_id == conn_id end)
      |> Map.new()

    next_ctx_map = Map.new(next_records, fn {idx, %{ctx: ctx}} -> {ctx, idx} end)
    next_meta = Map.take(state.service_meta, Map.keys(next_ops))

    %{
      state
      | active_ops: next_ops,
        active_records: next_records,
        record_ctx_to_index: next_ctx_map,
        service_meta: next_meta
    }
  end

  defp pop_script(state, key) do
    case Map.pop(state.scripts, key) do
      {nil, next_scripts} -> {:default, %{state | scripts: next_scripts}}
      {value, next_scripts} -> {{:ok, value}, %{state | scripts: next_scripts}}
    end
  end

  defp parse_arpa_ip(name) do
    lower = name |> trim_dot() |> String.downcase()

    cond do
      String.ends_with?(lower, ".in-addr.arpa") ->
        parse_ipv4_arpa(String.trim_trailing(lower, ".in-addr.arpa"))

      String.ends_with?(lower, ".ip6.arpa") ->
        parse_ipv6_arpa(String.trim_trailing(lower, ".ip6.arpa"))

      true ->
        :error
    end
  end

  defp active_main_conn?(state, conn_id) do
    is_integer(conn_id) and conn_id == state.main_conn_id and
      Map.has_key?(state.deframers, conn_id)
  end

  defp drop_conn_scripts(state, nil), do: state

  defp drop_conn_scripts(state, conn_id) do
    next_scripts =
      Map.reject(state.scripts, fn
        {{:update_record_error, ^conn_id, _reg_index}, _val} -> true
        _other -> false
      end)

    %{state | scripts: next_scripts}
  end

  defp maybe_clear_main_conn(%{main_conn_id: conn_id} = state, conn_id),
    do: %{state | main_conn_id: nil}

  defp maybe_clear_main_conn(state, _conn_id), do: state

  defp parse_ipv4_arpa(prefix) do
    case prefix |> String.split(".") |> Enum.reverse() |> Enum.map(&Integer.parse/1) do
      [{a, ""}, {b, ""}, {c, ""}, {d, ""}]
      when a in 0..255 and b in 0..255 and c in 0..255 and d in 0..255 ->
        {:ok, {a, b, c, d}}

      _other ->
        :error
    end
  end

  defp parse_ipv6_arpa(prefix) do
    nibbles = prefix |> String.split(".") |> Enum.reverse()

    if length(nibbles) == 32 and Enum.all?(nibbles, &hex_nibble?/1) do
      words =
        nibbles
        |> Enum.chunk_every(4)
        |> Enum.map(fn chunk -> chunk |> Enum.join() |> String.to_integer(16) end)

      {:ok, List.to_tuple(words)}
    else
      :error
    end
  end

  defp hex_nibble?(<<c>>) when c in ?0..?9 or c in ?a..?f or c in ?A..?F, do: true
  defp hex_nibble?(_other), do: false

  defp normalize_domain(nil), do: "local"
  defp normalize_domain(""), do: "local"
  defp normalize_domain(domain), do: trim_dot(domain)

  defp encode_wire_name(hostname) do
    hostname
    |> trim_dot()
    |> String.split(".")
    |> Enum.map_join("", fn label -> <<byte_size(label), label::binary>> end)
    |> Kernel.<>(<<0>>)
  end

  defp trim_dot(str), do: String.trim_trailing(str, ".")

  defp ensure_dot(str) do
    if String.ends_with?(str, "."), do: str, else: str <> "."
  end
end
