defmodule Zeroconf.Bonjour.Test.FakeTransport do
  @moduledoc false

  @behaviour Zeroconf.Bonjour.Transport

  import Kernel, except: [send: 2]

  use GenServer

  @type socket :: %{endpoint: pid(), id: pos_integer()}

  # ---------------------------------------------------------------------------
  # Test endpoint control API
  # ---------------------------------------------------------------------------

  @spec start_link(keyword()) :: GenServer.on_start()
  def start_link(opts \\ []) when is_list(opts) do
    GenServer.start_link(__MODULE__, opts)
  end

  @spec peer_recv(pid(), pos_integer(), timeout()) :: {:ok, binary()} | {:error, term()}
  def peer_recv(endpoint, conn_id \\ 1, timeout \\ 2_000) do
    GenServer.call(endpoint, {:peer_recv, conn_id, timeout}, call_timeout(timeout))
  end

  @spec peer_recv_any(pid(), timeout()) :: {:ok, pos_integer(), binary()} | {:error, term()}
  def peer_recv_any(endpoint, timeout \\ 2_000) do
    GenServer.call(endpoint, {:peer_recv_any, timeout}, call_timeout(timeout))
  end

  @spec peer_send(pid(), pos_integer(), binary()) :: :ok | {:error, term()}
  def peer_send(endpoint, conn_id \\ 1, data) when is_binary(data) do
    GenServer.call(endpoint, {:peer_send, conn_id, data})
  end

  @spec peer_push_data(pid(), pos_integer(), binary()) :: :ok | {:error, term()}
  def peer_push_data(endpoint, conn_id \\ 1, data) when is_binary(data) do
    GenServer.call(endpoint, {:peer_push_data, conn_id, data})
  end

  @spec peer_close(pid(), pos_integer()) :: :ok
  def peer_close(endpoint, conn_id \\ 1) do
    GenServer.call(endpoint, {:peer_close, conn_id})
  end

  @spec peer_error(pid(), pos_integer(), term()) :: :ok
  def peer_error(endpoint, conn_id \\ 1, reason) do
    GenServer.call(endpoint, {:peer_error, conn_id, reason})
  end

  @spec set_connect_result(pid(), :ok | {:error, term()}) :: :ok
  def set_connect_result(endpoint, result) do
    GenServer.call(endpoint, {:set_connect_result, result})
  end

  @spec set_send_result(pid(), :ok | {:error, term()}) :: :ok
  def set_send_result(endpoint, result) do
    GenServer.call(endpoint, {:set_send_result, result})
  end

  @spec set_send_delay(pid(), non_neg_integer()) :: :ok
  def set_send_delay(endpoint, ms) when is_integer(ms) and ms >= 0 do
    GenServer.call(endpoint, {:set_send_delay, ms})
  end

  @spec connect_opts_history(pid()) :: [keyword()]
  def connect_opts_history(endpoint) do
    GenServer.call(endpoint, :connect_opts_history)
  end

  @spec conn_closed?(pid(), pos_integer()) :: boolean()
  def conn_closed?(endpoint, conn_id \\ 1) do
    GenServer.call(endpoint, {:conn_closed?, conn_id})
  end

  # ---------------------------------------------------------------------------
  # Zeroconf.Bonjour.Transport callbacks
  # ---------------------------------------------------------------------------

  @impl Zeroconf.Bonjour.Transport
  def connect(opts) when is_list(opts) do
    endpoint = Keyword.fetch!(opts, :endpoint)
    GenServer.call(endpoint, {:connect, self(), opts})
  catch
    :exit, _reason -> {:error, :closed}
  end

  @impl Zeroconf.Bonjour.Transport
  def send(%{endpoint: endpoint, id: id}, data) when is_binary(data) do
    GenServer.call(endpoint, {:send, id, data})
  catch
    :exit, _reason -> {:error, :closed}
  end

  @impl Zeroconf.Bonjour.Transport
  def recv(%{endpoint: endpoint, id: id}, length, timeout)
      when is_integer(length) and length >= 0 do
    GenServer.call(endpoint, {:recv, id, length, timeout}, call_timeout(timeout))
  catch
    :exit, _reason -> {:error, :closed}
  end

  @impl Zeroconf.Bonjour.Transport
  def recv_async(%{endpoint: endpoint, id: id}) do
    GenServer.call(endpoint, {:recv_async, id, self()})
  catch
    :exit, _reason -> {:error, :closed}
  end

  @impl Zeroconf.Bonjour.Transport
  def handle_msg({:fake_transport, id, :select, select_ref}, %{id: id}) do
    {:select_ready, select_ref}
  end

  def handle_msg({:fake_transport, id, :data, chunk}, %{id: id}) do
    {:data, chunk}
  end

  def handle_msg({:fake_transport, id, :closed}, %{id: id}) do
    :closed
  end

  def handle_msg({:fake_transport, id, :error, reason}, %{id: id}) do
    {:error, reason}
  end

  def handle_msg(_msg, _sock) do
    :ignore
  end

  @impl Zeroconf.Bonjour.Transport
  def close(%{endpoint: endpoint, id: id}) do
    GenServer.call(endpoint, {:close, id})
  catch
    :exit, _reason -> :ok
  end

  # ---------------------------------------------------------------------------
  # GenServer implementation
  # ---------------------------------------------------------------------------

  @impl GenServer
  def init(opts) do
    {:ok,
     %{
       next_id: 1,
       conns: %{},
       connect_result: Keyword.get(opts, :connect_result, :ok),
       send_result: Keyword.get(opts, :send_result, :ok),
       send_delay: Keyword.get(opts, :send_delay, 0),
       connect_opts_history: [],
       notify: Keyword.get(opts, :notify, nil),
       any_peer_waiters: [],
       pending_peer_waiters: %{}
     }}
  end

  @impl GenServer
  def handle_call({:connect, owner, opts}, _from, state) do
    state = %{state | connect_opts_history: state.connect_opts_history ++ [opts]}

    case state.connect_result do
      :ok ->
        id = state.next_id

        {waiters, next_pending} = Map.pop(state.pending_peer_waiters, id, [])

        conn = %{
          id: id,
          owner: owner,
          inbox: <<>>,
          outbox: [],
          select_ref: nil,
          recv_waiter: nil,
          peer_waiters: waiters,
          closed?: false,
          peer_closed?: false,
          peer_error: nil
        }

        maybe_notify(state.notify, {:fake_transport_connected, id})

        next_state = %{
          state
          | next_id: id + 1,
            conns: Map.put(state.conns, id, conn),
            pending_peer_waiters: next_pending
        }

        {:reply, {:ok, %{endpoint: self(), id: id}}, next_state}

      {:error, reason} ->
        {:reply, {:error, reason}, state}
    end
  end

  def handle_call({:send, id, data}, _from, state) do
    case {state.send_result, Map.fetch(state.conns, id)} do
      {{:error, reason}, _} ->
        {:reply, {:error, reason}, state}

      {:ok, {:ok, %{closed?: true}}} ->
        {:reply, {:error, :closed}, state}

      {:ok, {:ok, %{peer_closed?: true}}} ->
        {:reply, {:error, :closed}, state}

      {:ok, {:ok, %{peer_error: err}}} when err != nil ->
        {:reply, {:error, err}, state}

      {:ok, {:ok, conn}} ->
        if state.send_delay > 0, do: Process.sleep(state.send_delay)
        maybe_notify(state.notify, {:fake_transport_sent, id, data})
        {next_conn, next_any} = deliver_outbound(conn, data, state.any_peer_waiters)

        {:reply, :ok,
         %{state | conns: Map.put(state.conns, id, next_conn), any_peer_waiters: next_any}}

      {:ok, :error} ->
        {:reply, {:error, :closed}, state}
    end
  end

  def handle_call({:recv, id, length, timeout}, from, state) do
    case Map.fetch(state.conns, id) do
      {:ok, conn} ->
        handle_sync_recv(conn, length, timeout, from, state)

      :error ->
        {:reply, {:error, :closed}, state}
    end
  end

  def handle_call({:recv_async, id, owner}, _from, state) do
    case Map.fetch(state.conns, id) do
      {:ok, conn} ->
        {reply, next_conn} = handle_async_recv(%{conn | owner: owner})
        {:reply, reply, %{state | conns: Map.put(state.conns, id, next_conn)}}

      :error ->
        {:reply, {:error, :closed}, state}
    end
  end

  def handle_call({:close, id}, _from, state) do
    case Map.fetch(state.conns, id) do
      {:ok, conn} ->
        closed_conn = close_conn(conn)
        maybe_notify(state.notify, {:fake_transport_closed, id})
        {:reply, :ok, %{state | conns: Map.put(state.conns, id, closed_conn)}}

      :error ->
        {:reply, :ok, state}
    end
  end

  def handle_call({:peer_recv, id, timeout}, from, state) do
    case Map.fetch(state.conns, id) do
      {:ok, %{outbox: [msg | rest]} = conn} ->
        {:reply, {:ok, msg}, %{state | conns: Map.put(state.conns, id, %{conn | outbox: rest})}}

      {:ok, %{closed?: true}} ->
        {:reply, {:error, :closed}, state}

      {:ok, conn} ->
        timer = start_timeout(timeout, {:peer_recv_timeout, id, from})
        waiters = conn.peer_waiters ++ [{from, timer}]
        {:noreply, %{state | conns: Map.put(state.conns, id, %{conn | peer_waiters: waiters})}}

      :error ->
        timer = start_timeout(timeout, {:peer_recv_timeout, id, from})
        existing = Map.get(state.pending_peer_waiters, id, [])
        next_pending = Map.put(state.pending_peer_waiters, id, existing ++ [{from, timer}])
        {:noreply, %{state | pending_peer_waiters: next_pending}}
    end
  end

  def handle_call({:peer_recv_any, timeout}, from, state) do
    case pop_any_outbox(state.conns) do
      {:ok, id, msg, next_conns} ->
        {:reply, {:ok, id, msg}, %{state | conns: next_conns}}

      :empty ->
        timer = start_timeout(timeout, {:peer_recv_any_timeout, from})
        {:noreply, %{state | any_peer_waiters: state.any_peer_waiters ++ [{from, timer}]}}
    end
  end

  def handle_call({:peer_send, id, data}, _from, state) do
    case Map.fetch(state.conns, id) do
      {:ok, %{closed?: true}} ->
        {:reply, {:error, :closed}, state}

      {:ok, conn} ->
        next_conn = push_inbox(conn, data)
        {:reply, :ok, %{state | conns: Map.put(state.conns, id, next_conn)}}

      :error ->
        {:reply, {:error, :not_found}, state}
    end
  end

  def handle_call({:peer_push_data, id, data}, _from, state) do
    case Map.fetch(state.conns, id) do
      {:ok, %{closed?: true}} ->
        {:reply, {:error, :closed}, state}

      {:ok, conn} ->
        Kernel.send(conn.owner, {:fake_transport, id, :data, data})
        {:reply, :ok, state}

      :error ->
        {:reply, {:error, :not_found}, state}
    end
  end

  def handle_call({:peer_close, id}, _from, state) do
    case Map.fetch(state.conns, id) do
      {:ok, conn} ->
        next_conn = mark_peer_closed(conn)
        {:reply, :ok, %{state | conns: Map.put(state.conns, id, next_conn)}}

      :error ->
        {:reply, :ok, state}
    end
  end

  def handle_call({:peer_error, id, reason}, _from, state) do
    case Map.fetch(state.conns, id) do
      {:ok, conn} ->
        next_conn = mark_peer_error(conn, reason)
        {:reply, :ok, %{state | conns: Map.put(state.conns, id, next_conn)}}

      :error ->
        {:reply, :ok, state}
    end
  end

  def handle_call({:set_connect_result, result}, _from, state) do
    {:reply, :ok, %{state | connect_result: result}}
  end

  def handle_call({:set_send_result, result}, _from, state) do
    {:reply, :ok, %{state | send_result: result}}
  end

  def handle_call({:set_send_delay, ms}, _from, state) do
    {:reply, :ok, %{state | send_delay: ms}}
  end

  def handle_call(:connect_opts_history, _from, state) do
    {:reply, state.connect_opts_history, state}
  end

  def handle_call({:conn_closed?, id}, _from, state) do
    closed? =
      case Map.fetch(state.conns, id) do
        {:ok, %{closed?: val}} -> val
        :error -> true
      end

    {:reply, closed?, state}
  end

  @impl GenServer
  def handle_info({:recv_timeout, id, from}, state) do
    case Map.fetch(state.conns, id) do
      {:ok, %{recv_waiter: {^from, _length, _timer}} = conn} ->
        GenServer.reply(from, {:error, :timeout})
        {:noreply, %{state | conns: Map.put(state.conns, id, %{conn | recv_waiter: nil})}}

      _other ->
        {:noreply, state}
    end
  end

  def handle_info({:peer_recv_timeout, id, from}, state) do
    case Map.fetch(state.conns, id) do
      {:ok, conn} ->
        {found?, rest} = remove_waiter(conn.peer_waiters, from)
        if found?, do: GenServer.reply(from, {:error, :timeout})
        {:noreply, %{state | conns: Map.put(state.conns, id, %{conn | peer_waiters: rest})}}

      :error ->
        existing = Map.get(state.pending_peer_waiters, id, [])
        {found?, rest} = remove_waiter(existing, from)
        if found?, do: GenServer.reply(from, {:error, :timeout})

        next_pending =
          if rest == [],
            do: Map.delete(state.pending_peer_waiters, id),
            else: Map.put(state.pending_peer_waiters, id, rest)

        {:noreply, %{state | pending_peer_waiters: next_pending}}
    end
  end

  def handle_info({:peer_recv_any_timeout, from}, state) do
    {found?, rest} = remove_waiter(state.any_peer_waiters, from)
    if found?, do: GenServer.reply(from, {:error, :timeout})
    {:noreply, %{state | any_peer_waiters: rest}}
  end

  def handle_info(_msg, state) do
    {:noreply, state}
  end

  # ---------------------------------------------------------------------------
  # Internal helpers
  # ---------------------------------------------------------------------------

  defp deliver_outbound(%{peer_waiters: [{from, timer} | rest]} = conn, data, any_waiters) do
    cancel_timeout(timer)
    GenServer.reply(from, {:ok, data})
    {%{conn | peer_waiters: rest}, any_waiters}
  end

  defp deliver_outbound(conn, data, [{from, timer} | rest_any]) do
    cancel_timeout(timer)
    GenServer.reply(from, {:ok, conn.id, data})
    {conn, rest_any}
  end

  defp deliver_outbound(conn, data, []) do
    {%{conn | outbox: conn.outbox ++ [data]}, []}
  end

  defp handle_sync_recv(%{closed?: true}, _length, _timeout, _from, state) do
    {:reply, {:error, :closed}, state}
  end

  defp handle_sync_recv(conn, length, timeout, from, state) do
    case take_inbox(conn.inbox, length) do
      {:ok, chunk, rest} ->
        next_conn = %{conn | inbox: rest}
        {:reply, {:ok, chunk}, %{state | conns: Map.put(state.conns, conn.id, next_conn)}}

      :more ->
        cond do
          conn.peer_error != nil ->
            {:reply, {:error, conn.peer_error}, state}

          conn.peer_closed? ->
            {:reply, {:error, :closed}, state}

          true ->
            timer = start_timeout(timeout, {:recv_timeout, conn.id, from})
            next_conn = %{conn | recv_waiter: {from, length, timer}}
            {:noreply, %{state | conns: Map.put(state.conns, conn.id, next_conn)}}
        end
    end
  end

  defp handle_async_recv(%{closed?: true} = conn), do: {{:error, :closed}, conn}

  defp handle_async_recv(%{inbox: inbox} = conn) when byte_size(inbox) > 0 do
    {{:ok, inbox}, %{conn | inbox: <<>>, select_ref: nil}}
  end

  defp handle_async_recv(%{peer_error: reason} = conn) when reason != nil do
    {{:error, reason}, %{conn | select_ref: nil}}
  end

  defp handle_async_recv(%{peer_closed?: true} = conn) do
    {{:error, :closed}, %{conn | select_ref: nil}}
  end

  defp handle_async_recv(conn) do
    ref = make_ref()
    {{:select, ref}, %{conn | select_ref: ref}}
  end

  defp push_inbox(conn, data) do
    combined = <<conn.inbox::binary, data::binary>>
    conn = %{conn | inbox: combined}

    case conn.recv_waiter do
      {from, length, timer} ->
        case take_inbox(conn.inbox, length) do
          {:ok, chunk, rest} ->
            cancel_timeout(timer)
            GenServer.reply(from, {:ok, chunk})
            %{conn | inbox: rest, recv_waiter: nil}

          :more ->
            conn
        end

      nil ->
        wake_select(conn)
    end
  end

  defp mark_peer_closed(conn) do
    conn = %{conn | peer_closed?: true}
    conn = fail_recv_waiter(conn, :closed)
    wake_select(conn)
  end

  defp mark_peer_error(conn, reason) do
    conn = %{conn | peer_error: reason}
    conn = fail_recv_waiter(conn, reason)
    wake_select(conn)
  end

  defp close_conn(conn) do
    conn = %{conn | closed?: true, select_ref: nil}
    conn = fail_recv_waiter(conn, :closed)

    Enum.each(conn.peer_waiters, fn {from, timer} ->
      cancel_timeout(timer)
      GenServer.reply(from, {:error, :closed})
    end)

    %{conn | peer_waiters: []}
  end

  defp fail_recv_waiter(%{recv_waiter: {from, _len, timer}} = conn, reason) do
    cancel_timeout(timer)
    GenServer.reply(from, {:error, reason})
    %{conn | recv_waiter: nil}
  end

  defp fail_recv_waiter(conn, _reason), do: conn

  defp wake_select(%{select_ref: nil} = conn), do: conn

  defp wake_select(%{select_ref: ref, owner: owner, id: id} = conn) do
    Kernel.send(owner, {:fake_transport, id, :select, ref})
    %{conn | select_ref: nil}
  end

  defp take_inbox(<<>>, _length), do: :more
  defp take_inbox(inbox, 0), do: {:ok, inbox, <<>>}

  defp take_inbox(inbox, length) when byte_size(inbox) >= length do
    <<chunk::binary-size(length), rest::binary>> = inbox
    {:ok, chunk, rest}
  end

  defp take_inbox(_inbox, _length), do: :more

  defp pop_any_outbox(conns) do
    conns
    |> Enum.sort_by(fn {id, _conn} -> id end)
    |> Enum.find_value(:empty, fn
      {id, %{outbox: [msg | rest]} = conn} ->
        {:ok, id, msg, Map.put(conns, id, %{conn | outbox: rest})}

      _other ->
        nil
    end)
  end

  defp remove_waiter(waiters, target_from) do
    case Enum.split_with(waiters, fn {from, _timer} -> from == target_from end) do
      {[], _rest} -> {false, waiters}
      {_matched, rest} -> {true, rest}
    end
  end

  defp maybe_notify(nil, _msg), do: :ok
  defp maybe_notify(pid, msg) when is_pid(pid), do: Kernel.send(pid, msg)

  defp start_timeout(:infinity, _msg), do: nil
  defp start_timeout(ms, msg), do: Process.send_after(self(), msg, ms)

  defp cancel_timeout(nil), do: :ok
  defp cancel_timeout(ref), do: Process.cancel_timer(ref)

  defp call_timeout(:infinity), do: :infinity
  defp call_timeout(ms) when is_integer(ms), do: ms + 1_000
end
