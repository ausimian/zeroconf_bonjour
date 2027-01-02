defmodule Zeroconf.Bonjour.Server do
  @moduledoc """
  Layer 2 OTP `GenServer` driving `Zeroconf.Bonjour.Machine.Mux`,
  `Zeroconf.Bonjour.Wire.Frame`, and `Zeroconf.Bonjour.Wire.Deframer` over an
  injected `Zeroconf.Bonjour.Transport`.

  Each server owns a single `mDNSResponder` UDS connection:

    * Call `connect/2` after `start_link/1` to open the transport, send
      `connection_request`, and await the 4-byte `mStatus` sync ack.
    * Or call `reconfirm/3` on an `:idle` server to perform a one-shot
      `reconfirm_record_request` and await its 4-byte `mStatus` sync ack.
    * Once connected, subordinate requests (`open/4`, `register_record/4`,
      `add_record/5`, `update_service_txt/5`, `update_record/4`, `cancel/3`)
      use `IPC_FLAGS_NOERRSD` (requiring no `SCM_RIGHTS`) and route replies and
      recoverable errors to each operation's watcher process as
      `{:bonjour, ref, event}`, and permanent handle failures (where the
      operation has been removed from the multiplexer and watcher table,
      including daemon disconnect) as `{:bonjour, ref, {:terminal_error, reason}}`.
    * On daemon EOF, transport error, or handshake timeout, all pending sync
      callers and active watchers are released deterministically, the socket is
      closed, and an optional `:notify` process receives
      `{:bonjour_closed, server_pid, reason}`.
  """

  use GenServer

  use Zeroconf.Bonjour.Boundary,
    top_level?: true,
    deps: [Zeroconf.Bonjour.Wire, Zeroconf.Bonjour.Machine, Zeroconf.Bonjour.Transport],
    exports: :all

  alias Zeroconf.Bonjour.Machine.Mux
  alias Zeroconf.Bonjour.Transport
  alias Zeroconf.Bonjour.Wire.{Deframer, Frame, Header}

  @default_call_timeout 5_000
  @call_timeout_grace 1_000
  @default_max_payload_size 16 * 1024 * 1024
  @max_drain_reads 16

  @type handshake_timer :: {reference(), reference()} | nil

  @type t :: %__MODULE__{
          transport: module(),
          transport_opts: keyword(),
          socket: Transport.socket() | nil,
          select_ref: Transport.select_ref() | nil,
          handshake_timer: handshake_timer(),
          mux: Mux.t(),
          deframer: Deframer.t(),
          watchers: %{optional(term()) => pid()},
          notify: pid() | nil,
          closed_reason: term()
        }

  defstruct [
    :transport,
    transport_opts: [],
    socket: nil,
    select_ref: nil,
    handshake_timer: nil,
    mux: %Mux{},
    deframer: %Deframer{},
    watchers: %{},
    notify: nil,
    closed_reason: nil
  ]

  # ---------------------------------------------------------------------------
  # Client API
  # ---------------------------------------------------------------------------

  @doc """
  Starts an idle `Zeroconf.Bonjour.Server` process.

  ## Options

    * `:transport` (required) — module implementing `Zeroconf.Bonjour.Transport`.
    * `:transport_opts` (optional, default `[]`) — keyword options forwarded to
      `transport.connect/1`.
    * `:notify` (optional, default `nil`) — process notified with
      `{:bonjour_closed, pid, reason}` when the underlying connection closes.
    * `:max_payload_size` (optional, default `16 MiB`) — maximum accepted
      `ipc_msg_hdr.datalen`.
    * `:name` (optional) — `GenServer` registration name.
  """
  @spec start_link(keyword()) :: GenServer.on_start()
  def start_link(opts) do
    case validate_keyword_list(opts) do
      :ok ->
        case get_opt(opts, :name, nil) do
          nil -> GenServer.start_link(__MODULE__, opts)
          name -> GenServer.start_link(__MODULE__, opts, name: name)
        end

      {:error, reason} ->
        {:error, reason}
    end
  end

  @doc """
  Connects to `mDNSResponder`, sends `connection_request`, and awaits the
  initial 4-byte `mStatus` sync ack within `timeout` milliseconds (or
  `:infinity`).
  """
  @spec connect(GenServer.server(), timeout()) :: :ok | {:error, term()}
  def connect(server, timeout \\ @default_call_timeout) do
    if valid_timeout?(timeout) do
      GenServer.call(server, {:connect, timeout}, add_timeout_grace(timeout))
    else
      {:error, {:invalid_option, {:timeout, timeout}}}
    end
  end

  @doc """
  Connects a fresh `:idle` server for a one-shot `reconfirm_record_request`,
  awaits the 4-byte `mStatus` sync ack within `timeout` milliseconds (or
  `:infinity`), and closes the socket.
  """
  @spec reconfirm(GenServer.server(), map(), timeout()) :: :ok | {:error, term()}
  def reconfirm(server, params, timeout \\ @default_call_timeout) when is_map(params) do
    if valid_timeout?(timeout) do
      GenServer.call(server, {:reconfirm, params, timeout}, add_timeout_grace(timeout))
    else
      {:error, {:invalid_option, {:timeout, timeout}}}
    end
  end

  @doc """
  Opens a multiplexed subordinate operation (`:reg_service`, `:browse`,
  `:resolve`, `:addrinfo`, `:query`, or `:enumeration`) on a connected server.

  Replies and recoverable errors for the operation are delivered to `:owner`
  (defaulting to the caller) as `{:bonjour, ref, event}`. Terminal errors that
  permanently retire the operation (including fatal daemon errors and
  disconnect) are delivered as `{:bonjour, ref, {:terminal_error, reason}}`.
  """
  @spec open(GenServer.server(), Frame.request(), keyword(), timeout()) ::
          {:ok, reference()} | {:error, term()}
  def open(server, request, opts \\ [], call_timeout \\ @default_call_timeout)
      when is_list(opts) do
    ref = make_ref()
    call_with_timeout_cancel(server, ref, {:open, ref, request, opts}, call_timeout)
  end

  @doc """
  Registers a standalone DNS record (`reg_record_request`) on a connected
  server, enforcing local `Unique` RRSet uniqueness across active claims.
  """
  @spec register_record(GenServer.server(), map(), keyword(), timeout()) ::
          {:ok, reference()} | {:error, term()}
  def register_record(server, params, opts \\ [], call_timeout \\ @default_call_timeout)
      when is_map(params) and is_list(opts) do
    ref = make_ref()
    call_with_timeout_cancel(server, ref, {:register_record, ref, params, opts}, call_timeout)
  end

  @doc """
  Adds an auxiliary record (`add_record_request`) attached to a confirmed
  registered service reference.

  Returns `{:error, :invalid_state}` if the parent service has not yet received
  a successful `reg_service_reply`.

  Because `mDNSResponder` requires the parent service's `client_context` for
  all subordinate `add_record`, `update_record`, and `remove_record` requests
  and leaves `reg_index = 0` in `async_error_op` replies, an auxiliary record
  shares its parent service's daemon error channel and must share the parent
  service's `:owner` process. Attempting to attach a child record with a
  different `:owner` (including calling from another process without specifying
  the parent service's `:owner`) returns `{:error, :owner_mismatch}`.
  """
  @spec add_record(GenServer.server(), reference(), map(), keyword(), timeout()) ::
          {:ok, reference()} | {:error, term()}
  def add_record(server, service_ref, params, opts \\ [], call_timeout \\ @default_call_timeout)
      when is_map(params) and is_list(opts) do
    rec_ref = make_ref()

    call_with_timeout_cancel(
      server,
      rec_ref,
      {:add_record, service_ref, rec_ref, params, opts},
      call_timeout
    )
  end

  @doc """
  Updates the default TXT record (`TXT_RECORD_INDEX`) of a confirmed registered
  service.

  Returns `{:error, :invalid_state}` if the service has not yet received a
  successful `reg_service_reply`.

  Returning `:ok` guarantees only that the `update_record_request` frame (with
  `IPC_FLAGS_NOERRSD`) was encoded and written to the `mDNSResponder` socket,
  not that the daemon accepted or applied the update. `mDNSResponder` sends no
  reply on success; asynchronous daemon rejections arrive at the service's
  watcher as `{:bonjour, service_ref, {:error, reason}}` while keeping the
  service registration active.
  """
  @spec update_service_txt(
          GenServer.server(),
          reference(),
          binary(),
          non_neg_integer(),
          timeout()
        ) :: :ok | {:error, term()}
  def update_service_txt(
        server,
        service_ref,
        txt_record,
        ttl \\ 0,
        call_timeout \\ @default_call_timeout
      )
      when is_binary(txt_record) and is_integer(ttl) do
    GenServer.call(server, {:update_service_txt, service_ref, txt_record, ttl}, call_timeout)
  end

  @doc """
  Updates `rdata` and `ttl` for a registered record (`reg_record` or
  `add_record`).

  Returning `:ok` guarantees only that the `update_record_request` frame (with
  `IPC_FLAGS_NOERRSD`) was encoded and written to the `mDNSResponder` socket,
  not that the daemon accepted or applied the update. `mDNSResponder` sends no
  reply on success; asynchronous daemon rejections arrive at the owner process
  without tearing down the underlying registration:

    * For standalone `reg_record` handles, `Zeroconf.Bonjour.Machine.Mux`
      allocates one stable per-record update `client_context` on the first
      update and reuses it across subsequent updates until cancellation, fatal
      registration error, or disconnect. This bounds update-routing state to
      O(1) per active updated record, delivers all delayed or reordered errors
      as `{:bonjour, rec_ref, {:error, reason}}`, and drops late errors after
      cancellation or disconnect.
    * For service-attached `add_record` handles (which share the parent
      service's `client_context` and `:owner`, enforced by `add_record/5`),
      `Zeroconf.Bonjour.Machine.Mux` only keeps single-target attribution while
      an exact, bounded count (up to 64) of mutations from the clean (`nil`)
      state is tracked—so `last_mutation` can return to `nil` only when zero
      unconfirmed mutations remain. Because `mDNSResponder` sends no success
      acks and omits `reg_index` in `async_error_op` replies, any subsequent
      mutation on a non-`nil` service state that switches targets, updates a
      child after `add_record/5`, removes a child, or exceeds the 64-mutation
      exact-count cap transitions the service permanently to `:ambiguous`,
      routing all subsequent daemon errors to
      `{:bonjour, service_ref, {:error, reason}}` on the same owner without
      removing or invalidating any child record.
  """
  @spec update_record(GenServer.server(), reference(), map(), timeout()) ::
          :ok | {:error, term()}
  def update_record(server, rec_ref, params, call_timeout \\ @default_call_timeout)
      when is_map(params) do
    GenServer.call(server, {:update_record, rec_ref, params}, call_timeout)
  end

  @doc """
  Cancels an active operation or removes an active registered record.

  Idempotent: cancelling an unknown, already-cancelled, or closed reference
  returns `:ok` without failing.
  """
  @spec cancel(GenServer.server(), term(), timeout()) :: :ok
  def cancel(server, ref, call_timeout \\ @default_call_timeout) do
    GenServer.call(server, {:cancel, ref}, call_timeout)
  end

  @doc """
  Asynchronously cancels an active operation or removes an active registered
  record without blocking the caller.
  """
  @spec cancel_async(GenServer.server(), term()) :: :ok
  def cancel_async(server, ref) do
    GenServer.cast(server, {:cancel, ref})
  end

  @doc """
  Asynchronously sends `message` to `recipient` from the server process,
  ordering it strictly after all frames dispatched by the current read turn.
  """
  @spec sync_notify(GenServer.server(), pid(), term()) :: :ok
  def sync_notify(server, recipient, message) when is_pid(recipient) do
    GenServer.cast(server, {:sync_notify, recipient, message})
  end

  @doc """
  Stops the server cleanly, closing any open transport socket.
  """
  @spec stop(GenServer.server(), timeout()) :: :ok
  def stop(server, call_timeout \\ @default_call_timeout) do
    GenServer.call(server, :stop, call_timeout)
  end

  defp call_with_timeout_cancel(server, ref, message, call_timeout) do
    GenServer.call(server, message, call_timeout)
  catch
    :exit, {:timeout, _} = reason ->
      GenServer.cast(server, {:cancel, ref})
      exit(reason)
  end

  # ---------------------------------------------------------------------------
  # GenServer callbacks
  # ---------------------------------------------------------------------------

  @impl GenServer
  def init(opts) do
    case validate_keyword_list(opts) do
      :ok -> init_with_opts(opts)
      {:error, reason} -> {:stop, reason}
    end
  end

  defp init_with_opts(opts) do
    transport = get_opt(opts, :transport, nil)
    transport_opts = get_opt(opts, :transport_opts, [])
    notify = get_opt(opts, :notify, nil)
    max_payload = get_opt(opts, :max_payload_size, @default_max_payload_size)

    cond do
      not is_atom(transport) or transport == nil ->
        {:stop, {:invalid_option, {:transport, transport}}}

      validate_keyword_list(transport_opts) != :ok ->
        {:stop, {:invalid_option, {:transport_opts, transport_opts}}}

      notify != nil and not is_pid(notify) ->
        {:stop, {:invalid_option, {:notify, notify}}}

      not is_integer(max_payload) or max_payload < 0 ->
        {:stop, {:invalid_option, {:max_payload_size, max_payload}}}

      true ->
        {:ok,
         %__MODULE__{
           transport: transport,
           transport_opts: transport_opts,
           socket: nil,
           select_ref: nil,
           handshake_timer: nil,
           mux: Mux.new(),
           deframer: Deframer.new(:sync_ack, max_payload),
           watchers: %{},
           notify: notify,
           closed_reason: nil
         }}
    end
  end

  @impl GenServer
  def handle_call({:connect, timeout}, from, %__MODULE__{mux: %Mux{phase: :idle}} = state) do
    if valid_timeout?(timeout) do
      start_sync_handshake(state, from, {:start_connection, from}, timeout)
    else
      {:reply, {:error, {:invalid_option, {:timeout, timeout}}}, state}
    end
  end

  def handle_call({:connect, timeout}, from, state) do
    if valid_timeout?(timeout) do
      {next_mux, actions} = Mux.step(state.mux, {:start_connection, from})
      next_state = execute_actions(%{state | mux: next_mux}, actions)
      {:noreply, next_state}
    else
      {:reply, {:error, {:invalid_option, {:timeout, timeout}}}, state}
    end
  end

  def handle_call(
        {:reconfirm, params, timeout},
        from,
        %__MODULE__{mux: %Mux{phase: :idle}} = state
      )
      when is_map(params) do
    if valid_timeout?(timeout) do
      start_sync_handshake(state, from, {:start_reconfirm, from, params}, timeout)
    else
      {:reply, {:error, {:invalid_option, {:timeout, timeout}}}, state}
    end
  end

  def handle_call({:reconfirm, params, timeout}, from, state) when is_map(params) do
    if valid_timeout?(timeout) do
      {next_mux, actions} = Mux.step(state.mux, {:start_reconfirm, from, params})
      next_state = execute_actions(%{state | mux: next_mux}, actions)
      {:noreply, next_state}
    else
      {:reply, {:error, {:invalid_option, {:timeout, timeout}}}, state}
    end
  end

  def handle_call({:open, ref, req, opts}, {caller_pid, _tag}, state) when is_list(opts) do
    case resolve_owner(opts, caller_pid) do
      {:ok, owner} -> dispatch_open_op(state, ref, owner, {:open, ref, req})
      {:error, reason} -> {:reply, {:error, reason}, state}
    end
  end

  def handle_call({:register_record, ref, params, opts}, {caller_pid, _tag}, state)
      when is_map(params) and is_list(opts) do
    case resolve_owner(opts, caller_pid) do
      {:ok, owner} -> dispatch_open_op(state, ref, owner, {:register_record, ref, params})
      {:error, reason} -> {:reply, {:error, reason}, state}
    end
  end

  def handle_call({:add_record, service_ref, rec_ref, params, opts}, {caller_pid, _tag}, state)
      when is_map(params) and is_list(opts) do
    case resolve_owner(opts, caller_pid) do
      {:ok, owner} ->
        case check_service_owner(state, service_ref, owner) do
          :ok ->
            dispatch_open_op(state, rec_ref, owner, {:add_record, service_ref, rec_ref, params})

          {:error, reason} ->
            {:reply, {:error, reason}, state}
        end

      {:error, reason} ->
        {:reply, {:error, reason}, state}
    end
  end

  def handle_call({:update_service_txt, service_ref, txt_record, ttl}, _from, state) do
    dispatch_mutation(state, {:update_service_txt, service_ref, txt_record, ttl})
  end

  def handle_call({:update_record, rec_ref, params}, _from, state) when is_map(params) do
    dispatch_mutation(state, {:update_record, rec_ref, params})
  end

  def handle_call({:cancel, ref}, _from, state) do
    {:reply, :ok, perform_cancel(state, ref)}
  end

  def handle_call(:stop, _from, state) do
    closed_state = state |> cancel_handshake_timer() |> close_socket()
    {:stop, :normal, :ok, closed_state}
  end

  def handle_call(request, _from, state) do
    {:reply, {:error, {:invalid_request, request}}, state}
  end

  @impl GenServer
  def handle_cast({:cancel, ref}, state) do
    {:noreply, perform_cancel(state, ref)}
  end

  def handle_cast({:sync_notify, recipient, message}, state) when is_pid(recipient) do
    Kernel.send(recipient, message)
    {:noreply, state}
  end

  def handle_cast(_msg, state) do
    {:noreply, state}
  end

  @impl GenServer
  def handle_info(_msg, %__MODULE__{mux: %Mux{phase: :closed}} = state) do
    {:noreply, state}
  end

  def handle_info(
        {:handshake_timeout, token},
        %__MODULE__{handshake_timer: {_tref, token}} = state
      ) do
    {:noreply, handle_handshake_timeout(%{state | handshake_timer: nil})}
  end

  def handle_info({:handshake_timeout, _stale_token}, state) do
    {:noreply, state}
  end

  def handle_info(:bonjour_poll_recv, %__MODULE__{socket: nil} = state) do
    {:noreply, state}
  end

  def handle_info(:bonjour_poll_recv, state) do
    {:noreply, drain_recv(state, @max_drain_reads)}
  end

  def handle_info(_msg, %__MODULE__{socket: nil} = state) do
    {:noreply, state}
  end

  def handle_info(msg, state) do
    case state.transport.handle_msg(msg, state.socket) do
      {:select_ready, select_ref} ->
        if state.select_ref === select_ref or state.select_ref == nil do
          next_state = %{state | select_ref: nil}
          {:noreply, drain_recv(next_state, @max_drain_reads)}
        else
          {:noreply, state}
        end

      {:data, chunk} ->
        next_state = process_chunk(state, chunk)
        {:noreply, maybe_arm_recv(next_state)}

      :closed ->
        {:noreply, handle_disconnect(state, :closed)}

      {:error, reason} ->
        {:noreply, handle_disconnect(state, reason)}

      :ignore ->
        {:noreply, state}
    end
  end

  @impl GenServer
  def terminate(_reason, state) do
    _ = state |> cancel_handshake_timer() |> close_socket()
    :ok
  end

  # ---------------------------------------------------------------------------
  # Handshake & request dispatch helpers
  # ---------------------------------------------------------------------------

  defp start_sync_handshake(state, from, mux_event, timeout) do
    case Mux.step(state.mux, mux_event) do
      {next_mux, [{:send, frame}]} ->
        connect_and_send_handshake(state, next_mux, from, frame, timeout)

      {next_mux, actions} ->
        next_state = execute_actions(%{state | mux: next_mux}, actions)
        {:noreply, next_state}
    end
  end

  defp connect_and_send_handshake(state, next_mux, from, frame, timeout) do
    connect_opts = connect_opts_with_timeout(state.transport_opts, timeout)

    case state.transport.connect(connect_opts) do
      {:ok, sock} ->
        connected_state = %{state | socket: sock, mux: next_mux}
        send_handshake_frame(connected_state, sock, from, frame, timeout)

      {:error, reason} ->
        closed_mux = %{state.mux | phase: :closed, pending_sync_ack: nil}
        closed_state = %{state | mux: closed_mux, closed_reason: reason}
        notify_closed(closed_state.notify, reason)
        {:reply, {:error, reason}, closed_state}
    end
  end

  defp send_handshake_frame(connected_state, sock, from, frame, timeout) do
    case connected_state.transport.send(sock, frame) do
      :ok ->
        after_drain = drain_recv(connected_state, @max_drain_reads)
        {:noreply, maybe_arm_handshake_timer(after_drain, timeout)}

      {:error, reason} ->
        {:noreply, fail_sync_handshake(connected_state, from, reason)}
    end
  end

  defp maybe_arm_handshake_timer(%__MODULE__{mux: %Mux{pending_sync_ack: nil}} = state, _timeout),
    do: state

  defp maybe_arm_handshake_timer(state, :infinity), do: state

  defp maybe_arm_handshake_timer(state, timeout) when is_integer(timeout) and timeout >= 0 do
    token = make_ref()
    tref = Process.send_after(self(), {:handshake_timeout, token}, timeout)
    %{state | handshake_timer: {tref, token}}
  end

  defp handle_handshake_timeout(%__MODULE__{mux: %Mux{pending_sync_ack: {_kind, from}}} = state) do
    fail_sync_handshake(state, from, :timeout)
  end

  defp handle_handshake_timeout(state), do: state

  defp cancel_handshake_timer(%__MODULE__{handshake_timer: nil} = state), do: state

  defp cancel_handshake_timer(%__MODULE__{handshake_timer: {tref, _token}} = state) do
    _ = Process.cancel_timer(tref, info: false)
    %{state | handshake_timer: nil}
  end

  defp fail_sync_handshake(state, from, reason) do
    state = cancel_handshake_timer(state)
    closed_mux = %{state.mux | phase: :closed, pending_sync_ack: nil}
    closed_state = close_socket(%{state | mux: closed_mux, closed_reason: reason})
    GenServer.reply(from, {:error, reason})
    notify_closed(closed_state.notify, reason)
    closed_state
  end

  defp dispatch_open_op(state, ref, owner, mux_event) do
    case Mux.step(state.mux, mux_event) do
      {next_mux, [{:send, frame}]} ->
        case send_frame(state, frame) do
          :ok ->
            watchers = Map.put(state.watchers, ref, owner)
            {:reply, {:ok, ref}, %{state | mux: next_mux, watchers: watchers}}

          {:error, reason} ->
            {:reply, {:error, reason}, handle_disconnect(state, reason)}
        end

      {_same_mux, [{:deliver, ^ref, {:error, reason}}]} ->
        {:reply, {:error, reason}, state}
    end
  end

  defp dispatch_mutation(state, mux_event) do
    case Mux.step(state.mux, mux_event) do
      {next_mux, [{:send, frame}]} ->
        case send_frame(state, frame) do
          :ok ->
            {:reply, :ok, %{state | mux: next_mux}}

          {:error, reason} ->
            {:reply, {:error, reason}, handle_disconnect(state, reason)}
        end

      {_same_mux, [{:deliver, _ref, {:error, reason}}]} ->
        {:reply, {:error, reason}, state}
    end
  end

  defp perform_cancel(state, ref) do
    children = service_children(state.mux, ref)
    {next_mux, actions} = Mux.step(state.mux, {:cancel, ref})

    watchers =
      state.watchers
      |> Map.delete(ref)
      |> delete_child_watchers(children)

    next_state = %{state | mux: next_mux, watchers: watchers}

    case actions do
      [{:send, frame}] ->
        case send_frame(next_state, frame) do
          :ok -> next_state
          {:error, reason} -> handle_disconnect(next_state, reason)
        end

      [] ->
        next_state
    end
  end

  # ---------------------------------------------------------------------------
  # Socket draining, deframing, and Mux action execution
  # ---------------------------------------------------------------------------

  defp maybe_arm_recv(%__MODULE__{mux: %Mux{phase: :closed}} = state), do: state
  defp maybe_arm_recv(%__MODULE__{socket: nil} = state), do: state

  defp maybe_arm_recv(%__MODULE__{select_ref: nil} = state),
    do: drain_recv(state, @max_drain_reads)

  defp maybe_arm_recv(state), do: state

  defp drain_recv(%__MODULE__{mux: %Mux{phase: :closed}} = state, _remaining), do: state
  defp drain_recv(%__MODULE__{socket: nil} = state, _remaining), do: state

  defp drain_recv(state, 0) do
    Kernel.send(self(), :bonjour_poll_recv)
    %{state | select_ref: nil}
  end

  defp drain_recv(state, remaining) do
    case state.transport.recv_async(state.socket) do
      {:ok, chunk} ->
        next_state = process_chunk(state, chunk)
        drain_recv(next_state, remaining - 1)

      {:select, select_ref} ->
        %{state | select_ref: select_ref}

      {:error, :closed} ->
        handle_disconnect(state, :closed)

      {:error, reason} ->
        handle_disconnect(state, reason)
    end
  end

  defp process_chunk(%__MODULE__{mux: %Mux{phase: :closed}} = state, _chunk), do: state

  defp process_chunk(state, chunk) do
    case Deframer.feed_decoded(state.deframer, chunk) do
      {:ok, events, next_deframer} ->
        dispatch_events(%{state | deframer: next_deframer}, events)

      {:error, prefix_events, reason} ->
        after_prefix = dispatch_events(state, prefix_events)
        handle_disconnect(after_prefix, {:framing_error, reason})
    end
  end

  defp dispatch_events(state, []), do: state
  defp dispatch_events(%__MODULE__{mux: %Mux{phase: :closed}} = state, _events), do: state

  defp dispatch_events(state, [event | rest]) do
    {ctx, children} = children_for_event(state.mux, event)
    {next_mux, actions} = Mux.step(state.mux, event)

    next_state =
      %{state | mux: next_mux}
      |> maybe_clear_handshake_timer(next_mux)
      |> execute_actions(actions)
      |> prune_dropped_children(ctx, children)

    dispatch_events(next_state, rest)
  end

  defp maybe_clear_handshake_timer(state, %Mux{pending_sync_ack: nil}) do
    cancel_handshake_timer(state)
  end

  defp maybe_clear_handshake_timer(state, _mux), do: state

  defp children_for_event(%Mux{operations: ops}, {:reply, %Header{client_context: ctx}, _reply}) do
    case Map.fetch(ops, ctx) do
      {:ok, %{children: children}} -> {ctx, children}
      :error -> {nil, []}
    end
  end

  defp children_for_event(_mux, _event), do: {nil, []}

  defp prune_dropped_children(state, _ctx, []), do: state

  defp prune_dropped_children(state, ctx, children) do
    if Map.has_key?(state.mux.operations, ctx) do
      state
    else
      %{state | watchers: delete_child_watchers(state.watchers, children)}
    end
  end

  defp execute_actions(state, []), do: state

  defp execute_actions(state, [{:reply, caller, reply} | rest]) do
    GenServer.reply(caller, reply)
    execute_actions(state, rest)
  end

  defp execute_actions(state, [{:deliver, ref, payload} | rest]) do
    next_state = deliver_event(state, ref, payload)
    execute_actions(next_state, rest)
  end

  defp execute_actions(state, [{:send, frame} | rest]) do
    case send_frame(state, frame) do
      :ok ->
        execute_actions(state, rest)

      {:error, reason} ->
        # Flush any remaining deliveries before tearing down on write failure.
        after_rest = flush_deliveries_and_replies(state, rest)
        handle_disconnect(after_rest, reason)
    end
  end

  defp execute_actions(state, [:close | rest]) do
    closed_state = state |> cancel_handshake_timer() |> close_socket()
    execute_actions(closed_state, rest)
  end

  defp flush_deliveries_and_replies(state, []), do: state

  defp flush_deliveries_and_replies(state, [{:reply, caller, reply} | rest]) do
    GenServer.reply(caller, reply)
    flush_deliveries_and_replies(state, rest)
  end

  defp flush_deliveries_and_replies(state, [{:deliver, ref, payload} | rest]) do
    next_state = deliver_event(state, ref, payload)
    flush_deliveries_and_replies(next_state, rest)
  end

  defp flush_deliveries_and_replies(state, [_other | rest]) do
    flush_deliveries_and_replies(state, rest)
  end

  defp deliver_event(state, ref, payload) do
    active? = Map.has_key?(state.mux.refs, ref)
    event = maybe_mark_terminal(payload, active?)

    case Map.fetch(state.watchers, ref) do
      {:ok, pid} ->
        Kernel.send(pid, {:bonjour, ref, event})

      :error ->
        :ok
    end

    if active? do
      state
    else
      %{state | watchers: Map.delete(state.watchers, ref)}
    end
  end

  defp maybe_mark_terminal({:error, reason}, false), do: {:terminal_error, reason}
  defp maybe_mark_terminal(payload, _active?), do: payload

  defp handle_disconnect(%__MODULE__{mux: %Mux{phase: :closed}} = state, _reason) do
    state |> cancel_handshake_timer() |> close_socket()
  end

  defp handle_disconnect(state, reason) do
    state = cancel_handshake_timer(state)
    {closed_mux, actions} = Mux.step(state.mux, :eof)
    after_actions = execute_eof_actions(%{state | mux: closed_mux}, actions)
    closed_state = close_socket(%{after_actions | watchers: %{}, closed_reason: reason})
    notify_closed(closed_state.notify, reason)
    closed_state
  end

  defp execute_eof_actions(state, []), do: state

  defp execute_eof_actions(state, [{:reply, caller, reply} | rest]) do
    GenServer.reply(caller, reply)
    execute_eof_actions(state, rest)
  end

  defp execute_eof_actions(state, [{:deliver, ref, payload} | rest]) do
    event = maybe_mark_terminal(payload, false)

    case Map.fetch(state.watchers, ref) do
      {:ok, pid} -> Kernel.send(pid, {:bonjour, ref, event})
      :error -> :ok
    end

    execute_eof_actions(state, rest)
  end

  defp execute_eof_actions(state, [_other | rest]) do
    execute_eof_actions(state, rest)
  end

  defp send_frame(%__MODULE__{socket: nil}, _frame), do: {:error, :closed}

  defp send_frame(%__MODULE__{transport: transport, socket: sock}, frame) do
    transport.send(sock, frame)
  end

  defp close_socket(%__MODULE__{socket: nil} = state) do
    %{state | select_ref: nil}
  end

  defp close_socket(%__MODULE__{transport: transport, socket: sock} = state) do
    :ok = transport.close(sock)
    %{state | socket: nil, select_ref: nil}
  end

  defp notify_closed(nil, _reason), do: :ok

  defp notify_closed(pid, reason) when is_pid(pid) do
    Kernel.send(pid, {:bonjour_closed, self(), reason})
    :ok
  end

  defp service_children(%Mux{refs: refs, operations: operations}, ref) do
    case Map.fetch(refs, ref) do
      {:ok, {:op, ctx}} ->
        case Map.fetch(operations, ctx) do
          {:ok, %{children: children}} -> children
          :error -> []
        end

      _other ->
        []
    end
  end

  defp delete_child_watchers(watchers, []), do: watchers

  defp delete_child_watchers(watchers, [{_reg_index, child_ref} | rest]) do
    delete_child_watchers(Map.delete(watchers, child_ref), rest)
  end

  defp check_service_owner(
         %__MODULE__{mux: %Mux{phase: :connected} = mux} = state,
         service_ref,
         owner
       ) do
    with {:ok, {:op, ctx}} <- Map.fetch(mux.refs, service_ref),
         {:ok, %{kind: :reg_service, registered?: true}} <- Map.fetch(mux.operations, ctx),
         {:ok, service_owner} <- Map.fetch(state.watchers, service_ref) do
      if service_owner === owner, do: :ok, else: {:error, :owner_mismatch}
    else
      _other -> :ok
    end
  end

  defp check_service_owner(_state, _service_ref, _owner), do: :ok

  # ---------------------------------------------------------------------------
  # Plain-recursion option helpers (Lynx-friendly; no Keyword/Enum dispatch)
  # ---------------------------------------------------------------------------

  defp valid_timeout?(:infinity), do: true
  defp valid_timeout?(ms) when is_integer(ms) and ms >= 0, do: true
  defp valid_timeout?(_other), do: false

  defp add_timeout_grace(:infinity), do: :infinity
  defp add_timeout_grace(ms) when is_integer(ms) and ms >= 0, do: ms + @call_timeout_grace

  defp connect_opts_with_timeout(opts, :infinity), do: opts
  defp connect_opts_with_timeout(opts, timeout), do: put_opt(opts, :connect_timeout, timeout)

  defp put_opt([], key, val), do: [{key, val}]
  defp put_opt([{key, _old} | rest], key, val), do: [{key, val} | rest]
  defp put_opt([head | rest], key, val), do: [head | put_opt(rest, key, val)]

  defp resolve_owner(opts, caller_pid) do
    case validate_keyword_list(opts) do
      :ok ->
        owner = get_opt(opts, :owner, caller_pid)
        if is_pid(owner), do: {:ok, owner}, else: {:error, {:invalid_option, {:owner, owner}}}

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp validate_keyword_list(opts), do: do_validate_keyword_list(opts, opts)

  defp do_validate_keyword_list([], _orig), do: :ok

  defp do_validate_keyword_list([{key, _val} | rest], orig) when is_atom(key) do
    do_validate_keyword_list(rest, orig)
  end

  defp do_validate_keyword_list(_invalid, orig) do
    {:error, {:invalid_option, {:opts, orig}}}
  end

  defp get_opt([], _key, default), do: default
  defp get_opt([{key, val} | _rest], key, _default), do: val
  defp get_opt([_other | rest], key, default), do: get_opt(rest, key, default)
end
