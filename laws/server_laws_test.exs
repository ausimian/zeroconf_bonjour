defmodule Zeroconf.Bonjour.ServerLawTransport do
  @moduledoc false
  @behaviour Zeroconf.Bonjour.Transport

  import Kernel, except: [send: 2]

  use Lynx.Recorder
  use GenServer

  alias Zeroconf.Bonjour.Wire.Header

  # ---------------------------------------------------------------------------
  # Zeroconf.Bonjour.Transport callbacks (registered via `dynamic`)
  # ---------------------------------------------------------------------------

  @impl Zeroconf.Bonjour.Transport
  def connect(opts) do
    endpoint = get_opt(opts, :endpoint, nil)
    GenServer.call(endpoint, {:connect, self()}, :infinity)
  end

  @impl Zeroconf.Bonjour.Transport
  def send(endpoint, data) do
    GenServer.call(endpoint, {:send, data}, :infinity)
  end

  @impl Zeroconf.Bonjour.Transport
  def recv(endpoint, length, _timeout) do
    GenServer.call(endpoint, {:recv, length}, :infinity)
  end

  @impl Zeroconf.Bonjour.Transport
  def recv_async(endpoint) do
    GenServer.call(endpoint, {:recv_async, self()}, :infinity)
  end

  @impl Zeroconf.Bonjour.Transport
  def handle_msg({:law_transport, :select, select_ref}, _sock) do
    {:select_ready, select_ref}
  end

  def handle_msg({:law_transport, :closed}, _sock) do
    :closed
  end

  def handle_msg(_msg, _sock) do
    :ignore
  end

  @impl Zeroconf.Bonjour.Transport
  def close(endpoint) do
    GenServer.call(endpoint, :close, :infinity)
  end

  # ---------------------------------------------------------------------------
  # Peer control helpers
  # ---------------------------------------------------------------------------

  def peer_recv(endpoint) do
    GenServer.call(endpoint, :peer_recv, :infinity)
  end

  def peer_send(endpoint, data) do
    GenServer.call(endpoint, {:peer_send, data}, :infinity)
  end

  def peer_close(endpoint) do
    GenServer.call(endpoint, :peer_close, :infinity)
  end

  # ---------------------------------------------------------------------------
  # GenServer implementation (plain recursion; Lynx-friendly)
  # ---------------------------------------------------------------------------

  @impl GenServer
  def init(opts) do
    auto_ack? = get_opt(opts, :auto_ack?, false)

    {:ok,
     %{
       auto_ack?: auto_ack?,
       owner: nil,
       connected?: false,
       closed?: false,
       peer_closed?: false,
       inbox: <<>>,
       outbox: [],
       select_ref: nil,
       peer_waiters: [],
       seen_contexts: [],
       seen_reg_indices: [],
       open_count: 0,
       cancel_count: 0,
       context_collision?: false,
       reg_index_collision?: false
     }}
  end

  @impl GenServer
  def handle_call({:connect, owner}, _from, state) do
    {:reply, {:ok, self()}, %{state | owner: owner, connected?: true, closed?: false}}
  end

  def handle_call({:send, data}, _from, state) do
    if state.closed? or state.peer_closed? do
      {:reply, {:error, :closed}, state}
    else
      handle_outbound(state, data)
    end
  end

  def handle_call({:recv, length}, _from, state) do
    if byte_size(state.inbox) >= length do
      <<chunk::binary-size(length), rest::binary>> = state.inbox
      {:reply, {:ok, chunk}, %{state | inbox: rest}}
    else
      {:reply, {:error, :closed}, state}
    end
  end

  def handle_call({:recv_async, owner}, _from, state) do
    cond do
      state.closed? ->
        {:reply, {:error, :closed}, state}

      byte_size(state.inbox) > 0 ->
        {:reply, {:ok, state.inbox}, %{state | owner: owner, inbox: <<>>, select_ref: nil}}

      state.peer_closed? ->
        {:reply, {:error, :closed}, %{state | owner: owner, select_ref: nil}}

      true ->
        ref = make_ref()
        {:reply, {:select, ref}, %{state | owner: owner, select_ref: ref}}
    end
  end

  def handle_call(:close, _from, state) do
    reply_all_closed(state.peer_waiters)
    {:reply, :ok, %{state | closed?: true, select_ref: nil, peer_waiters: []}}
  end

  def handle_call(:peer_recv, from, state) do
    case state.outbox do
      [frame | rest] ->
        {:reply, {:ok, frame}, %{state | outbox: rest}}

      [] ->
        if state.closed? do
          {:reply, {:error, :closed}, state}
        else
          {:noreply, %{state | peer_waiters: append(state.peer_waiters, from)}}
        end
    end
  end

  def handle_call({:peer_send, data}, _from, state) do
    if state.closed? do
      {:reply, :ok, state}
    else
      next_inbox = <<state.inbox::binary, data::binary>>
      next_state = wake_select(%{state | inbox: next_inbox})
      {:reply, :ok, next_state}
    end
  end

  def handle_call(:peer_close, _from, state) do
    next_state = wake_select(%{state | peer_closed?: true})
    {:reply, :ok, next_state}
  end

  defp handle_outbound(state, data) do
    case Header.take(data) do
      {:ok, %Header{op: 1}, _rest} when state.auto_ack? ->
        next_inbox = <<state.inbox::binary, 0, 0, 0, 0>>
        {:reply, :ok, %{state | inbox: next_inbox}}

      {:ok, %Header{op: op, client_context: ctx, reg_index: reg_idx}, _rest} ->
        tracked = track_op(state, op, ctx, reg_idx)
        deliver_to_peer(tracked, data)

      _other ->
        deliver_to_peer(state, data)
    end
  end

  defp deliver_to_peer(state, data) do
    case state.peer_waiters do
      [from | rest] ->
        GenServer.reply(from, {:ok, data})
        {:reply, :ok, %{state | peer_waiters: rest}}

      [] ->
        {:reply, :ok, %{state | outbox: append(state.outbox, data)}}
    end
  end

  defp wake_select(%{select_ref: nil} = state), do: state

  defp wake_select(%{select_ref: ref, owner: owner} = state) do
    Kernel.send(owner, {:law_transport, :select, ref})
    %{state | select_ref: nil}
  end

  defp track_op(state, op, ctx, reg_idx) when op == 2 do
    ctx_dup? = mem?(state.seen_contexts, ctx)
    idx_bad? = reg_idx == Header.txt_record_index() or mem?(state.seen_reg_indices, reg_idx)

    %{
      state
      | seen_contexts: [ctx | state.seen_contexts],
        seen_reg_indices: [reg_idx | state.seen_reg_indices],
        open_count: state.open_count + 1,
        context_collision?: state.context_collision? or ctx_dup?,
        reg_index_collision?: state.reg_index_collision? or idx_bad?
    }
  end

  defp track_op(state, op, ctx, _reg_idx) when op in [4, 5, 6, 7, 8, 15] do
    ctx_dup? = mem?(state.seen_contexts, ctx)

    %{
      state
      | seen_contexts: [ctx | state.seen_contexts],
        open_count: state.open_count + 1,
        context_collision?: state.context_collision? or ctx_dup?
    }
  end

  defp track_op(state, op, _ctx, _reg_idx) when op in [3, 63] do
    %{state | cancel_count: state.cancel_count + 1}
  end

  defp track_op(state, _op, _ctx, _reg_idx), do: state

  defp reply_all_closed([]), do: :ok

  defp reply_all_closed([from | rest]) do
    GenServer.reply(from, {:error, :closed})
    reply_all_closed(rest)
  end

  defp append([], item), do: [item]
  defp append([h | t], item), do: [h | append(t, item)]

  defp mem?([], _target), do: false
  defp mem?([head | _rest], target) when head === target, do: true
  defp mem?([_head | rest], target), do: mem?(rest, target)

  defp get_opt([], _key, default), do: default
  defp get_opt([{key, val} | _rest], key, _default), do: val
  defp get_opt([_other | rest], key, default), do: get_opt(rest, key, default)
end

defmodule Zeroconf.Bonjour.ServerLawLauncher do
  @moduledoc false
  use Lynx.Recorder
  use GenServer

  alias Zeroconf.Bonjour.{Server, ServerLawTransport}

  @impl GenServer
  def init(opts) do
    Process.flag(:trap_exit, true)
    expected = get_opt(opts, :expected_clients, 0)

    {:ok,
     %{
       server: nil,
       expected_clients: expected,
       done_clients: 0,
       abnormal_exit?: false,
       closed_notified?: false
     }}
  end

  def ensure_server(launcher, transport) do
    GenServer.call(launcher, {:ensure_server, transport, false}, :infinity)
  end

  def ensure_connected_server(launcher, transport) do
    GenServer.call(launcher, {:ensure_server, transport, true}, :infinity)
  end

  def client_done(launcher) do
    GenServer.call(launcher, :client_done, :infinity)
  end

  @impl GenServer
  def handle_call({:ensure_server, transport, connect?}, _from, %{server: nil} = state) do
    {:ok, pid} =
      GenServer.start_link(
        Server,
        transport: ServerLawTransport,
        transport_opts: [endpoint: transport],
        notify: self()
      )

    if connect? do
      :ok = Server.connect(pid, :infinity)
    end

    {:reply, {:ok, pid}, %{state | server: pid}}
  end

  def handle_call({:ensure_server, _transport, _connect?}, _from, %{server: pid} = state) do
    {:reply, {:ok, pid}, state}
  end

  def handle_call(:client_done, _from, state) do
    next_done = state.done_clients + 1

    next_server =
      if state.server != nil and state.expected_clients > 0 and
           next_done >= state.expected_clients do
        :ok = Server.stop(state.server, :infinity)
        nil
      else
        state.server
      end

    {:reply, :ok, %{state | done_clients: next_done, server: next_server}}
  end

  @impl GenServer
  def handle_info({:bonjour_closed, _pid, _reason}, state) do
    {:noreply, %{state | closed_notified?: true}}
  end

  def handle_info({:EXIT, _pid, :normal}, state) do
    {:noreply, state}
  end

  def handle_info({:EXIT, _pid, _reason}, state) do
    {:noreply, %{state | abnormal_exit?: true}}
  end

  def handle_info(_other, state) do
    {:noreply, state}
  end

  defp get_opt([], _key, default), do: default
  defp get_opt([{key, val} | _rest], key, _default), do: val
  defp get_opt([_other | rest], key, default), do: get_opt(rest, key, default)
end

defmodule Zeroconf.Bonjour.ServerLawHandshakeClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Zeroconf.Bonjour.{Server, ServerLawLauncher}

  @impl Lynx.Client
  def init(%{transport: transport, launcher: launcher}, _arg) do
    {:ok, server} = ServerLawLauncher.ensure_server(launcher, transport)
    %{server: server, outcome: :none}
  end

  @impl Lynx.Client
  def turn(%{server: server} = state) do
    outcome =
      case Server.connect(server, :infinity) do
        :ok ->
          {:error, :invalid_state} = Server.connect(server, :infinity)
          :ok = Server.stop(server, :infinity)
          :ok

        {:error, :bad_param} ->
          {:error, :closed} = Server.connect(server, :infinity)
          :ok = Server.stop(server, :infinity)
          :ok

        {:error, :closed} ->
          {:error, :closed} = Server.connect(server, :infinity)
          :ok = Server.stop(server, :infinity)
          :ok
      end

    {:stop, :normal, %{state | outcome: outcome}}
  end
end

defmodule Zeroconf.Bonjour.ServerLawHandshakePeer do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Zeroconf.Bonjour.ServerLawTransport
  alias Zeroconf.Bonjour.Wire.{Frame, Header}

  @impl Lynx.Client
  def init(%{transport: transport}, _arg) do
    %{transport: transport, outcome: :none}
  end

  @impl Lynx.Client
  def turn(%{transport: transport} = state) do
    {:ok, wire} = ServerLawTransport.peer_recv(transport)
    {:ok, %Header{op: 1, ipc_flags: 0, datalen: 0}, :connection} = Frame.decode_frame(wire)

    choices do
      :ack_ok_split ->
        :ok = ServerLawTransport.peer_send(transport, <<0, 0>>)
        :ok = ServerLawTransport.peer_send(transport, <<0, 0>>)
        {:stop, :normal, %{state | outcome: :ok}}

      :ack_error ->
        err = Frame.err_bad_param()
        :ok = ServerLawTransport.peer_send(transport, <<err::signed-big-32>>)
        {:stop, :normal, %{state | outcome: :ok}}

      :eof_before_ack ->
        :ok = ServerLawTransport.peer_close(transport)
        {:stop, :normal, %{state | outcome: :ok}}
    end
  end
end

defmodule Zeroconf.Bonjour.ServerLawIsolationClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Zeroconf.Bonjour.{Server, ServerLawLauncher}
  alias Zeroconf.Bonjour.Wire.Frame

  @shared_rec %{
    flags: Frame.flag_shared(),
    interface_index: 0,
    fullname: "shared.local.",
    rr_type: 1,
    rr_class: 1,
    rdata: <<10, 0, 0, 1>>,
    ttl: 120
  }

  @impl Lynx.Client
  def init(%{transport: transport, launcher: launcher}, _arg) do
    {:ok, server} = ServerLawLauncher.ensure_connected_server(launcher, transport)
    %{launcher: launcher, server: server, outcome: :none}
  end

  @impl Lynx.Client
  def turn(%{launcher: launcher, server: server} = state) do
    {:ok, ref} = Server.register_record(server, @shared_rec, [], :infinity)
    :ok = Server.cancel(server, ref, :infinity)
    # Idempotent duplicate cancel must not emit a second remove_record frame.
    :ok = Server.cancel(server, ref, :infinity)
    :ok = ServerLawLauncher.client_done(launcher)
    {:stop, :normal, %{state | outcome: :ok}}
  end
end

defmodule Zeroconf.Bonjour.ServerLawAddrinfoClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Zeroconf.Bonjour.{Server, ServerLawLauncher, ServerLawTransport}
  alias Zeroconf.Bonjour.Wire.{Frame, Header}

  @ai_req {:addrinfo, %{flags: 0, interface_index: 4, protocol: 3, hostname: "host.local."}}

  @impl Lynx.Client
  def init(%{transport: transport, launcher: launcher}, _arg) do
    {:ok, server} = ServerLawLauncher.ensure_connected_server(launcher, transport)
    %{transport: transport, server: server, outcome: :none}
  end

  @impl Lynx.Client
  def turn(%{transport: transport, server: server} = state) do
    {:ok, ref} = Server.open(server, @ai_req, [], :infinity)
    {:ok, ai_wire} = ServerLawTransport.peer_recv(transport)
    {:ok, %Header{op: 15, ipc_flags: 4, client_context: ctx}, _} = Frame.decode_frame(ai_wire)

    {:ok, cname_frame} =
      Frame.encode_reply(
        {:addrinfo_reply,
         %{
           flags: Frame.flag_add(),
           interface_index: 4,
           error: 0,
           hostname: "host.local.",
           rr_type: Frame.type_cname(),
           rr_class: 1,
           rdata: <<4, "real", 5, "local", 0>>,
           ttl: 120
         }},
        ctx
      )

    {:ok, nosuch_frame} =
      Frame.encode_reply(
        {:addrinfo_reply,
         %{
           flags: 0,
           interface_index: 4,
           error: Frame.err_no_such_record(),
           hostname: "host.local.",
           rr_type: Frame.type_aaaa(),
           rr_class: 1,
           rdata: <<>>,
           ttl: 0
         }},
        ctx
      )

    {:ok, valid_a_frame} =
      Frame.encode_reply(
        {:addrinfo_reply,
         %{
           flags: Frame.flag_add(),
           interface_index: 4,
           error: 0,
           hostname: "host.local.",
           rr_type: Frame.type_a(),
           rr_class: 1,
           rdata: <<10, 0, 1, 2>>,
           ttl: 120
         }},
        ctx
      )

    # Deliver CNAME, per-family NoSuchRecord, and valid A record together.
    :ok =
      ServerLawTransport.peer_send(
        transport,
        <<cname_frame::binary, nosuch_frame::binary, valid_a_frame::binary>>
      )

    # Only the valid A record may arrive; CNAME and NoSuchRecord are filtered out.
    receive do
      {:bonjour, ^ref, {:addrinfo, %{address: {10, 0, 1, 2}, interface_index: 4}}} -> :ok
    end

    # Cancel cleanly and verify duplicate cancel is idempotent.
    :ok = Server.cancel(server, ref, :infinity)
    :ok = Server.cancel(server, ref, :infinity)
    {:ok, cancel_wire} = ServerLawTransport.peer_recv(transport)
    {:ok, %Header{op: 63, client_context: ^ctx}, :cancel} = Frame.decode_frame(cancel_wire)

    # Send a late reply after cancel and enforce a FIFO barrier before asserting mailbox emptiness.
    :ok = ServerLawTransport.peer_send(transport, valid_a_frame)
    :ok = Server.cancel(server, :fifo_barrier, :infinity)

    outcome =
      receive do
        {:bonjour, ^ref, _late} -> :failed
      after
        0 -> :ok
      end

    :ok = Server.stop(server, :infinity)
    {:stop, :normal, %{state | outcome: outcome}}
  end
end

defmodule Zeroconf.Bonjour.ServerLawUniqueCollisionClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Zeroconf.Bonjour.{Server, ServerLawLauncher}
  alias Zeroconf.Bonjour.Wire.Frame

  @unique_rec %{
    flags: Frame.flag_unique(),
    interface_index: 4,
    fullname: "Alias.local.",
    rr_type: 1,
    rr_class: 1,
    rdata: <<192, 168, 1, 50>>,
    ttl: 120
  }

  @escaped_dup %{
    flags: Frame.flag_unique(),
    interface_index: 4,
    fullname: "\\097lias.local.",
    rr_type: 1,
    rr_class: 1,
    rdata: <<192, 168, 1, 51>>,
    ttl: 120
  }

  @impl Lynx.Client
  def init(%{transport: transport, launcher: launcher}, _arg) do
    {:ok, server} = ServerLawLauncher.ensure_connected_server(launcher, transport)
    %{server: server, outcome: :none}
  end

  @impl Lynx.Client
  def turn(%{server: server} = state) do
    {:ok, r1} = Server.register_record(server, @unique_rec, [], :infinity)
    # Local Unique RRSet collision rejects immediately without sending a frame.
    {:error, :collision} = Server.register_record(server, @escaped_dup, [], :infinity)
    :ok = Server.cancel(server, r1, :infinity)
    # After cancel releases the claim, re-registering succeeds with a new reg_index.
    {:ok, r2} = Server.register_record(server, @unique_rec, [], :infinity)
    :ok = Server.cancel(server, r2, :infinity)
    :ok = Server.stop(server, :infinity)
    {:stop, :normal, %{state | outcome: :ok}}
  end
end

defmodule Zeroconf.Bonjour.ServerLawHandshakeTimeoutClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Zeroconf.Bonjour.{Server, ServerLawLauncher}

  @impl Lynx.Client
  def init(%{transport: transport, launcher: launcher}, _arg) do
    {:ok, server} = ServerLawLauncher.ensure_server(launcher, transport)
    %{server: server, outcome: :none}
  end

  @impl Lynx.Client
  def turn(%{server: server} = state) do
    # Peer accepts the connection and stalls without sending the 4-byte sync ack.
    # Call with `:infinity` on the client side so Lynx isolates the server-side
    # `handshake_timer` firing (Lynx models finite call timeouts abstractly
    # without wall-clock ordering). The server-side timer must release the caller
    # with `{:error, :timeout}`, close the socket, and notify `:notify`.
    {:error, :timeout} = GenServer.call(server, {:connect, 50}, :infinity)
    {:error, :closed} = Server.connect(server, :infinity)
    :ok = Server.stop(server, :infinity)
    {:stop, :normal, %{state | outcome: :ok}}
  end
end

defmodule Zeroconf.Bonjour.ServerLawEofWatcher do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Zeroconf.Bonjour.{Server, ServerLawLauncher}

  @browse_req {:browse, %{flags: 0, interface_index: 0, regtype: "_http._tcp", domain: "local"}}

  @impl Lynx.Client
  def init(%{transport: transport, launcher: launcher}, _arg) do
    {:ok, server} = ServerLawLauncher.ensure_connected_server(launcher, transport)
    %{launcher: launcher, server: server, outcome: :none}
  end

  @impl Lynx.Client
  def turn(%{launcher: launcher, server: server} = state) do
    case Server.open(server, @browse_req, [], :infinity) do
      {:ok, ref} ->
        receive do
          {:bonjour, ^ref, {:terminal_error, :closed}} -> :ok
        end

        # Post-EOF open must return {:error, :closed} immediately without hanging.
        {:error, :closed} = Server.open(server, @browse_req, [], :infinity)
        :ok = ServerLawLauncher.client_done(launcher)
        {:stop, :normal, %{state | outcome: :ok}}

      {:error, :closed} ->
        :ok = ServerLawLauncher.client_done(launcher)
        {:stop, :normal, %{state | outcome: :ok}}
    end
  end
end

defmodule Zeroconf.Bonjour.ServerLawEofPeer do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Zeroconf.Bonjour.ServerLawTransport

  @impl Lynx.Client
  def init(%{transport: transport}, _arg) do
    %{transport: transport, outcome: :none}
  end

  @impl Lynx.Client
  def turn(%{transport: transport} = state) do
    # Wait until at least one watcher has opened an active operation, then drop
    # the daemon connection to exercise EOF fan-out across active and racing callers.
    {:ok, _open_wire} = ServerLawTransport.peer_recv(transport)
    :ok = ServerLawTransport.peer_close(transport)
    {:stop, :normal, %{state | outcome: :ok}}
  end
end

defmodule Zeroconf.Bonjour.ServerLawUpdateErrorsClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Zeroconf.Bonjour.{Server, ServerLawLauncher, ServerLawTransport}
  alias Zeroconf.Bonjour.Wire.{Frame, Header}

  @rec1 %{
    flags: Frame.flag_unique(),
    interface_index: 4,
    fullname: "u1.local.",
    rr_type: 1,
    rr_class: 1,
    rdata: <<10, 0, 1, 1>>,
    ttl: 120
  }

  @rec2 %{
    flags: Frame.flag_shared(),
    interface_index: 4,
    fullname: "u2.local.",
    rr_type: 1,
    rr_class: 1,
    rdata: <<10, 0, 2, 1>>,
    ttl: 120
  }

  @upd1 %{flags: 0, rdata: <<10, 0, 1, 2>>, ttl: 60}
  @upd2 %{flags: 0, rdata: <<10, 0, 1, 3>>, ttl: 90}

  @impl Lynx.Client
  def init(%{transport: transport, launcher: launcher}, _arg) do
    {:ok, server} = ServerLawLauncher.ensure_connected_server(launcher, transport)
    %{transport: transport, server: server, outcome: :none}
  end

  @impl Lynx.Client
  def turn(%{transport: transport, server: server} = state) do
    {:ok, r1} = Server.register_record(server, @rec1, [], :infinity)
    {:ok, _reg1_wire} = ServerLawTransport.peer_recv(transport)

    {:ok, r2} = Server.register_record(server, @rec2, [], :infinity)
    {:ok, _reg2_wire} = ServerLawTransport.peer_recv(transport)

    # Two back-to-back updates on r1 plus one update on independent ref r2.
    :ok = Server.update_record(server, r1, @upd1, :infinity)
    {:ok, u1a_wire} = ServerLawTransport.peer_recv(transport)
    {:ok, %Header{op: 11, client_context: u1a_ctx}, _} = Frame.decode_frame(u1a_wire)

    :ok = Server.update_record(server, r1, @upd2, :infinity)
    {:ok, u1b_wire} = ServerLawTransport.peer_recv(transport)
    {:ok, %Header{op: 11, client_context: u1b_ctx}, _} = Frame.decode_frame(u1b_wire)

    :ok = Server.update_record(server, r2, @upd1, :infinity)
    {:ok, u2_wire} = ServerLawTransport.peer_recv(transport)
    {:ok, %Header{op: 11, client_context: u2_ctx}, _} = Frame.decode_frame(u2_wire)

    {:ok, e_r1_2} =
      Frame.encode_reply(
        {:async_error, %{flags: 0, interface_index: 0, error: -65_539}},
        u1b_ctx
      )

    {:ok, e_r1_1} =
      Frame.encode_reply(
        {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
        u1a_ctx
      )

    {:ok, e_r2} =
      Frame.encode_reply(
        {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_policy_denied()}},
        u2_ctx
      )

    # Deliver reversed errors for r1 plus independent error for r2 and check strict order.
    :ok =
      ServerLawTransport.peer_send(transport, <<e_r1_2::binary, e_r1_1::binary, e_r2::binary>>)

    first_r1 =
      receive do
        {:bonjour, ^r1, {:error, reason}} -> reason
      end

    second_r1 =
      receive do
        {:bonjour, ^r1, {:error, reason}} -> reason
      end

    r2_reason =
      receive do
        {:bonjour, ^r2, {:error, reason}} -> reason
      end

    # Cancel r1, then inject a late error on u1a_ctx; FIFO barrier ensures r1 receives nothing.
    :ok = Server.cancel(server, r1, :infinity)
    :ok = ServerLawTransport.peer_send(transport, e_r1_1)
    :ok = Server.cancel(server, :fifo_barrier, :infinity)

    late_ok =
      receive do
        {:bonjour, ^r1, _late} -> false
      after
        0 -> true
      end

    :ok = Server.cancel(server, r2, :infinity)
    :ok = Server.stop(server, :infinity)

    order_ok =
      first_r1 === :no_memory and second_r1 === :bad_param and r2_reason === :policy_denied

    outcome = if order_ok and late_ok and u1a_ctx !== u2_ctx, do: :ok, else: :failed
    {:stop, :normal, %{state | outcome: outcome}}
  end
end

defmodule Zeroconf.Bonjour.ServerLawServiceChildUpdatesClient do
  @moduledoc false
  use Lynx.Recorder
  use Lynx.Client

  alias Zeroconf.Bonjour.{Server, ServerLawLauncher, ServerLawTransport}
  alias Zeroconf.Bonjour.Wire.{Frame, Header}

  @svc_req {:reg_service,
            %{
              flags: Frame.flag_no_auto_rename(),
              interface_index: 0,
              name: "App",
              regtype: "_http._tcp",
              domain: "local",
              host: "",
              port: 4000,
              txt_record: <<>>
            }}

  @child_params %{flags: 0, rr_type: 16, rdata: <<1, "x">>, ttl: 60}
  @upd1 %{flags: 0, rdata: <<1, "y">>, ttl: 60}
  @upd2 %{flags: 0, rdata: <<1, "z">>, ttl: 90}

  @impl Lynx.Client
  def init(%{transport: transport, launcher: launcher}, _arg) do
    {:ok, server} = ServerLawLauncher.ensure_connected_server(launcher, transport)
    %{transport: transport, launcher: launcher, server: server, outcome: :none}
  end

  @impl Lynx.Client
  def turn(%{transport: transport, launcher: launcher, server: server} = state) do
    {:ok, svc_ref} = Server.open(server, @svc_req, [], :infinity)
    {:ok, svc_wire} = ServerLawTransport.peer_recv(transport)
    {:ok, %Header{op: 5, client_context: svc_ctx}, _} = Frame.decode_frame(svc_wire)

    # Pre-confirmation service mutations must be rejected with :invalid_state without sending.
    {:error, :invalid_state} =
      Server.update_service_txt(server, svc_ref, <<1, "x">>, 0, :infinity)

    {:error, :invalid_state} = Server.add_record(server, svc_ref, @child_params, [], :infinity)

    # Confirm registration via reg_service_reply(error: 0).
    {:ok, svc_ok} =
      Frame.encode_reply(
        {:reg_service_reply,
         %{
           flags: Frame.flag_add(),
           interface_index: 0,
           error: 0,
           name: "App",
           regtype: "_http._tcp.",
           domain: "local."
         }},
        svc_ctx
      )

    :ok = ServerLawTransport.peer_send(transport, svc_ok)

    receive do
      {:bonjour, ^svc_ref, {:reg_service_reply, %{error: 0}}} -> :ok
    end

    # Mismatched owner (launcher != self()) must be rejected with :owner_mismatch without sending.
    {:error, :owner_mismatch} =
      Server.add_record(server, svc_ref, @child_params, [owner: launcher], :infinity)

    # Matching owner succeeds.
    {:ok, child_ref} = Server.add_record(server, svc_ref, @child_params, [], :infinity)

    # Two consecutive child updates after add_record transition to :ambiguous and deliver both
    # errors in strict arrival order on svc_ref (same owner) without removing child_ref.
    :ok = Server.update_record(server, child_ref, @upd1, :infinity)
    :ok = Server.update_record(server, child_ref, @upd2, :infinity)

    {:ok, e1} =
      Frame.encode_reply(
        {:async_error, %{flags: 0, interface_index: 0, error: -65_539}},
        svc_ctx
      )

    {:ok, e2} =
      Frame.encode_reply(
        {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
        svc_ctx
      )

    :ok = ServerLawTransport.peer_send(transport, <<e1::binary, e2::binary>>)

    first =
      receive do
        {:bonjour, ^svc_ref, {:error, reason}} -> reason
      end

    second =
      receive do
        {:bonjour, ^svc_ref, {:error, reason}} -> reason
      end

    # Cancel child, inject late error on svc_ctx; FIFO barrier ensures child_ref receives nothing
    # while svc_ref (same owner) observes the late service-context error.
    :ok = Server.cancel(server, child_ref, :infinity)
    :ok = ServerLawTransport.peer_send(transport, e2)
    :ok = Server.cancel(server, :fifo_barrier, :infinity)

    late_svc =
      receive do
        {:bonjour, ^svc_ref, {:error, reason}} -> reason
      end

    late_child_ok =
      receive do
        {:bonjour, ^child_ref, _late} -> false
      after
        0 -> true
      end

    :ok = Server.cancel(server, svc_ref, :infinity)
    :ok = Server.stop(server, :infinity)

    outcome =
      if first === :no_memory and second === :bad_param and late_svc === :bad_param and
           late_child_ok,
         do: :ok,
         else: :failed

    {:stop, :normal, %{state | outcome: outcome}}
  end
end

defmodule Zeroconf.Bonjour.ServerLawsTest do
  use ExUnit.Case, async: false
  use Lynx.Case

  @moduletag timeout: 300_000

  alias Zeroconf.Bonjour.{
    Server,
    ServerLawAddrinfoClient,
    ServerLawEofPeer,
    ServerLawEofWatcher,
    ServerLawHandshakeClient,
    ServerLawHandshakePeer,
    ServerLawHandshakeTimeoutClient,
    ServerLawIsolationClient,
    ServerLawLauncher,
    ServerLawServiceChildUpdatesClient,
    ServerLawTransport,
    ServerLawUniqueCollisionClient,
    ServerLawUpdateErrorsClient
  }

  alias Zeroconf.Bonjour.Machine.Mux

  @doc false
  def all_outcomes_ok?([]), do: true
  def all_outcomes_ok?([%{state: %{outcome: :ok}} | rest]), do: all_outcomes_ok?(rest)
  def all_outcomes_ok?(_other), do: false

  @doc false
  def transport_closed_after_open?([%{state: %{closed?: true, open_count: oc}}]) when oc >= 1,
    do: true

  def transport_closed_after_open?(_other), do: false

  laws "Server" do
    postlude "postlude/server"

    termination_suffix &Zeroconf.Bonjour.Wire.Frame.nul_free?/1, ~LEAN"partial_fixpoint"
    termination_suffix &Zeroconf.Bonjour.Wire.Frame.find_nul/2, ~LEAN"partial_fixpoint"
    termination_suffix &Zeroconf.Bonjour.Wire.Frame.do_split_fullname/3, ~LEAN"partial_fixpoint"
    termination_suffix &Zeroconf.Bonjour.Wire.Deframer.drain/4, ~LEAN"partial_fixpoint"
    termination_suffix &Zeroconf.Bonjour.Wire.Deframer.decode_events/2, ~LEAN"partial_fixpoint"
    termination_suffix &Zeroconf.Bonjour.Machine.Mux.downcase_labels/1, ~LEAN"partial_fixpoint"
    termination_suffix &Zeroconf.Bonjour.Machine.Mux.ascii_downcase/2, ~LEAN"partial_fixpoint"

    termination_suffix &Zeroconf.Bonjour.Machine.Mux.has_unique_conflict?/6,
                       ~LEAN"partial_fixpoint"

    termination_suffix &Zeroconf.Bonjour.Machine.Mux.remove_claim/2, ~LEAN"partial_fixpoint"
    termination_suffix &Zeroconf.Bonjour.Machine.Mux.delete_first/2, ~LEAN"partial_fixpoint"
    termination_suffix &Zeroconf.Bonjour.Machine.Mux.delete_child/2, ~LEAN"partial_fixpoint"

    termination_suffix &Zeroconf.Bonjour.Machine.Mux.collect_eof_deliveries/3,
                       ~LEAN"partial_fixpoint"

    termination_suffix &Zeroconf.Bonjour.Machine.Mux.drop_children/3, ~LEAN"partial_fixpoint"

    dynamic &ServerLawTransport.connect/1
    dynamic &ServerLawTransport.send/2
    dynamic &ServerLawTransport.recv/3
    dynamic &ServerLawTransport.recv_async/1
    dynamic &ServerLawTransport.handle_msg/2
    dynamic &ServerLawTransport.close/1

    # Universally quantified Lean-kernel theorem (no `trust: :native`):
    # Once a Server transitions to `:closed`, `handle_info(msg, state)` ignores
    # every incoming message with zero transport calls and exact state preservation.
    law closed_server_ignores_all_messages_without_side_effects(
          transport,
          transport_opts,
          socket,
          select_ref,
          handshake_timer,
          deframer,
          watchers,
          notify,
          closed_reason,
          pending_sync_ack,
          next_context_id,
          next_reg_index,
          operations,
          op_order,
          refs,
          records,
          claims,
          pending_updates,
          msg
        ),
        ensures:
          (
            mux = %Mux{
              phase: :closed,
              pending_sync_ack: pending_sync_ack,
              next_context_id: next_context_id,
              next_reg_index: next_reg_index,
              operations: operations,
              op_order: op_order,
              refs: refs,
              records: records,
              claims: claims,
              pending_updates: pending_updates
            }

            state = %Server{
              transport: transport,
              transport_opts: transport_opts,
              socket: socket,
              select_ref: select_ref,
              handshake_timer: handshake_timer,
              mux: mux,
              deframer: deframer,
              watchers: watchers,
              notify: notify,
              closed_reason: closed_reason
            }

            Server.handle_info(msg, state) === {:noreply, state}
          ),
        proof: ~LEAN"""
        exact ServerProofs.closed_server_ignores_all_messages_law
          transport transport_opts socket select_ref handshake_timer deframer watchers notify closed_reason
          pending_sync_ack next_context_id next_reg_index operations op_order refs records
          claims pending_updates msg
        """

    # Server-side handshake timeout: when a peer stalls before sending the 4-byte
    # mStatus sync ack, the server-side timer expires cleanly, replies
    # {:error, :timeout} before the caller's GenServer.call grace expires, closes
    # the socket, notifies :notify, and transitions to :closed.
    server_law server_handshake_timeout_closes_socket_and_releases_caller,
      servers: [
        transport: {ServerLawTransport, [auto_ack?: false]},
        launcher: {ServerLawLauncher, []}
      ],
      clients: [
        client: {ServerLawHandshakeTimeoutClient, nil}
      ],
      bound: [turns: 1, instances: 1],
      invariants: [
        launcher: not state.abnormal_exit?
      ],
      ensures:
        all_outcomes_ok?(clients.client) and
          match?([%{state: %{closed_notified?: true, abnormal_exit?: false}}], servers.launcher) and
          match?([%{state: %{closed?: true}}], servers.transport),
      trust: :native,
      proof: ~LEAN"""
      bonjour_server_check
      """

    # Handshake & 4-byte sync ack handling across split success ack, non-zero
    # error ack, and premature EOF before ack. Proves connect/2 never hangs and
    # always closes the socket cleanly on error or stop.
    server_law server_handshake_sync_ack_and_eof,
      servers: [
        transport: {ServerLawTransport, [auto_ack?: false]},
        launcher: {ServerLawLauncher, []}
      ],
      clients: [
        client: {ServerLawHandshakeClient, nil},
        peer: {ServerLawHandshakePeer, nil}
      ],
      bound: [turns: 1, instances: 1],
      invariants: [
        launcher: not state.abnormal_exit?
      ],
      ensures:
        all_outcomes_ok?(clients.client) and
          all_outcomes_ok?(clients.peer) and
          match?([%{state: %{closed?: true}}], servers.transport),
      trust: :native,
      proof: ~LEAN"""
      bonjour_server_check
      """

    # Concurrent shared-connection record registrations across two clients
    # never collide on 8-byte client_context or 32-bit reg_index (nor
    # TXT_RECORD_INDEX), and duplicate cancels remain idempotent.
    server_law server_concurrent_context_and_reg_index_isolation,
      servers: [
        transport: {ServerLawTransport, [auto_ack?: true]},
        launcher: {ServerLawLauncher, [expected_clients: 2]}
      ],
      clients: [
        c1: {ServerLawIsolationClient, nil},
        c2: {ServerLawIsolationClient, nil}
      ],
      bound: [turns: 1, instances: 1],
      invariants: [
        launcher: not state.abnormal_exit?,
        transport: not state.context_collision? and not state.reg_index_collision?
      ],
      ensures:
        all_outcomes_ok?(clients.c1) and
          all_outcomes_ok?(clients.c2) and
          match?(
            [
              %{
                state: %{
                  open_count: 2,
                  cancel_count: 2,
                  closed?: true,
                  context_collision?: false,
                  reg_index_collision?: false
                }
              }
            ],
            servers.transport
          ),
      trust: :native,
      proof: ~LEAN"""
      bonjour_server_check
      """

    # addrinfo filtering & clean cancel: non-A/AAAA (CNAME) and per-family
    # NoSuchRecord replies are filtered without aborting resolution; valid A
    # record arrives cleanly; cancel is idempotent and suppresses late replies
    # (verified with a synchronous FIFO barrier).
    server_law server_addrinfo_filtering_and_clean_cancel,
      servers: [
        transport: {ServerLawTransport, [auto_ack?: true]},
        launcher: {ServerLawLauncher, []}
      ],
      clients: [
        client: {ServerLawAddrinfoClient, nil}
      ],
      bound: [turns: 1, instances: 1],
      invariants: [
        launcher: not state.abnormal_exit?,
        transport: not state.context_collision?
      ],
      ensures:
        all_outcomes_ok?(clients.client) and
          match?([%{state: %{open_count: 1, cancel_count: 1, closed?: true}}], servers.transport),
      trust: :native,
      proof: ~LEAN"""
      bonjour_server_check
      """

    # Local Unique RRSet collision enforcement & release on cancel: a second
    # Unique registration matching an active claim (case-insensitive / DNS-escaped)
    # rejects immediately with {:error, :collision} without emitting a wire frame,
    # and succeeds cleanly after cancel releases the claim.
    server_law server_unique_record_collision_and_release,
      servers: [
        transport: {ServerLawTransport, [auto_ack?: true]},
        launcher: {ServerLawLauncher, []}
      ],
      clients: [
        client: {ServerLawUniqueCollisionClient, nil}
      ],
      bound: [turns: 1, instances: 1],
      invariants: [
        launcher: not state.abnormal_exit?,
        transport: not state.context_collision? and not state.reg_index_collision?
      ],
      ensures:
        all_outcomes_ok?(clients.client) and
          match?(
            [
              %{
                state: %{
                  open_count: 2,
                  cancel_count: 2,
                  closed?: true,
                  context_collision?: false,
                  reg_index_collision?: false
                }
              }
            ],
            servers.transport
          ),
      trust: :native,
      proof: ~LEAN"""
      bonjour_server_check
      """

    # Daemon EOF fan-out across two concurrent watchers: once an operation is
    # open, daemon EOF releases every active watcher with
    # {:bonjour, ref, {:terminal_error, :closed}} and any racing opener with
    # {:error, :closed}, with zero hung callers and :notify informed.
    server_law server_eof_fanout_releases_watchers_without_hangs,
      servers: [
        transport: {ServerLawTransport, [auto_ack?: true]},
        launcher: {ServerLawLauncher, [expected_clients: 2]}
      ],
      clients: [
        w1: {ServerLawEofWatcher, nil},
        w2: {ServerLawEofWatcher, nil},
        peer: {ServerLawEofPeer, nil}
      ],
      bound: [turns: 1, instances: 1],
      invariants: [
        launcher: not state.abnormal_exit?
      ],
      ensures:
        all_outcomes_ok?(clients.w1) and
          all_outcomes_ok?(clients.w2) and
          all_outcomes_ok?(clients.peer) and
          match?([%{state: %{closed_notified?: true, abnormal_exit?: false}}], servers.launcher) and
          transport_closed_after_open?(servers.transport),
      trust: :native,
      proof: ~LEAN"""
      bonjour_server_check
      """

    # Back-to-back record updates preserve delayed/reversed-order async errors,
    # isolate independent refs, and drop late update errors after cancellation.
    server_law server_record_update_delayed_errors_and_cancel_isolation,
      servers: [
        transport: {ServerLawTransport, [auto_ack?: true]},
        launcher: {ServerLawLauncher, []}
      ],
      clients: [
        client: {ServerLawUpdateErrorsClient, nil}
      ],
      bound: [turns: 1, instances: 1],
      invariants: [
        launcher: not state.abnormal_exit?,
        transport: not state.context_collision? and not state.reg_index_collision?
      ],
      ensures:
        all_outcomes_ok?(clients.client) and
          match?(
            [
              %{
                state: %{
                  open_count: 2,
                  cancel_count: 2,
                  closed?: true,
                  context_collision?: false,
                  reg_index_collision?: false
                }
              }
            ],
            servers.transport
          ),
      trust: :native,
      proof: ~LEAN"""
      bonjour_server_check
      """

    # Service-attached add_record enforces same-owner policy (:owner_mismatch on
    # differing owner with zero wire traffic), preserves consecutive child update
    # errors in strict arrival order, and drops late child errors on cancel.
    server_law server_add_record_enforces_same_owner_and_preserves_child_errors,
      servers: [
        transport: {ServerLawTransport, [auto_ack?: true]},
        launcher: {ServerLawLauncher, []}
      ],
      clients: [
        client: {ServerLawServiceChildUpdatesClient, nil}
      ],
      bound: [turns: 1, instances: 1],
      invariants: [
        launcher: not state.abnormal_exit?,
        transport: not state.context_collision? and not state.reg_index_collision?
      ],
      ensures:
        all_outcomes_ok?(clients.client) and
          match?(
            [
              %{
                state: %{
                  open_count: 1,
                  cancel_count: 2,
                  closed?: true,
                  context_collision?: false,
                  reg_index_collision?: false
                }
              }
            ],
            servers.transport
          ),
      trust: :native,
      proof: ~LEAN"""
      bonjour_server_check
      """
  end
end
