defmodule Zeroconf.Bonjour.Transport.SocketTest do
  use ExUnit.Case, async: false

  alias Zeroconf.Bonjour.Transport.Socket

  describe "resolve_path/1 and option validation" do
    test "prefers explicit :path option over DNSSD_UDS_PATH and default" do
      prev = System.get_env("DNSSD_UDS_PATH")

      try do
        System.put_env("DNSSD_UDS_PATH", "/tmp/from-env.sock")
        assert Socket.resolve_path(path: "/tmp/explicit.sock") == {:ok, "/tmp/explicit.sock"}
        assert Socket.resolve_path(path: nil) == {:ok, "/tmp/from-env.sock"}
        assert Socket.resolve_path([]) == {:ok, "/tmp/from-env.sock"}

        System.delete_env("DNSSD_UDS_PATH")
        assert Socket.resolve_path([]) == {:ok, "/var/run/mDNSResponder"}
      after
        if prev,
          do: System.put_env("DNSSD_UDS_PATH", prev),
          else: System.delete_env("DNSSD_UDS_PATH")
      end
    end

    test "rejects invalid :path, :connect_timeout, and non-keyword opts without falling back" do
      assert {:error, {:invalid_option, {:path, ""}}} = Socket.resolve_path(path: "")
      assert {:error, {:invalid_option, {:path, 123}}} = Socket.resolve_path(path: 123)

      assert {:error, {:invalid_option, {:path, "bad\0path"}}} =
               Socket.resolve_path(path: "bad\0path")

      assert {:error, {:invalid_option, {:opts, :not_a_list}}} = Socket.resolve_path(:not_a_list)

      assert {:error, {:invalid_option, {:path, ""}}} = Socket.connect(path: "")
      assert {:error, {:invalid_option, {:path, 123}}} = Socket.connect(path: 123)

      assert {:error, {:invalid_option, {:connect_timeout, -1}}} =
               Socket.connect(path: "/tmp/x.sock", connect_timeout: -1)

      assert {:error, {:invalid_option, {:connect_timeout, :bad}}} =
               Socket.connect(path: "/tmp/x.sock", connect_timeout: :bad)
    end
  end

  describe "Unix domain socket I/O" do
    test "connect, send, recv, recv_async/select, handle_msg, and EOF over a local UDS" do
      path =
        Path.join(
          System.tmp_dir!(),
          "zc_bonjour_sock_#{System.unique_integer([:positive])}.sock"
        )

      File.rm(path)
      {:ok, listen_sock} = :socket.open(:local, :stream, :default)

      try do
        :ok = :socket.bind(listen_sock, %{family: :local, path: path})
        :ok = :socket.listen(listen_sock)

        parent = self()

        peer =
          spawn_link(fn ->
            {:ok, peer_sock} = :socket.accept(listen_sock, 2_000)
            send(parent, {:peer_accepted, peer_sock})

            receive do
              :stop -> :socket.close(peer_sock)
            end
          end)

        {:ok, client_sock} = Socket.connect(path: path, connect_timeout: 2_000)
        assert_receive {:peer_accepted, peer_sock}, 2_000

        # Empty send is a no-op; non-empty send delivers bytes to peer.
        assert :ok = Socket.send(client_sock, <<>>)
        assert :ok = Socket.send(client_sock, "hello")
        assert {:ok, "hello"} = :socket.recv(peer_sock, 5, 2_000)

        # Synchronous recv reads exact length (one-shot sync ack path).
        :ok = :socket.send(peer_sock, <<0, 0, 0, 0>>)
        assert {:ok, <<0, 0, 0, 0>>} = Socket.recv(client_sock, 4, 2_000)

        # Non-blocking recv_async arms select, then wakes via handle_msg.
        assert {:select, select_ref} = Socket.recv_async(client_sock)
        :ok = :socket.send(peer_sock, "frame-bytes")

        assert_receive msg, 2_000
        assert {:select_ready, ^select_ref} = Socket.handle_msg(msg, client_sock)
        assert {:ok, "frame-bytes"} = Socket.recv_async(client_sock)

        # Unrelated messages are ignored.
        assert :ignore = Socket.handle_msg(:unrelated, client_sock)

        assert :closed =
                 Socket.handle_msg(
                   {:"$socket", client_sock, :abort, {make_ref(), :closed}},
                   client_sock
                 )

        assert {:error, :econnreset} =
                 Socket.handle_msg(
                   {:"$socket", client_sock, :abort, {make_ref(), :econnreset}},
                   client_sock
                 )

        # Closing peer causes recv_async to observe :closed.
        send(peer, :stop)
        assert wait_for_closed(client_sock, 20) == {:error, :closed}

        # Closing client socket is idempotent.
        assert :ok = Socket.close(client_sock)
        assert :ok = Socket.close(client_sock)
      after
        _ = :socket.close(listen_sock)
        File.rm(path)
      end
    end

    test "returns {:error, reason} when socket path does not exist" do
      missing =
        Path.join(
          System.tmp_dir!(),
          "zc_bonjour_missing_#{System.unique_integer([:positive])}.sock"
        )

      assert {:error, reason} = Socket.connect(path: missing, connect_timeout: 1_000)
      assert reason in [:enoent, :econnrefused]
    end
  end

  defp wait_for_closed(_sock, 0), do: :timeout

  defp wait_for_closed(sock, attempts) do
    case Socket.recv_async(sock) do
      {:error, :closed} ->
        {:error, :closed}

      {:select, ref} ->
        receive do
          {:"$socket", ^sock, :select, ^ref} -> wait_for_closed(sock, attempts - 1)
          {:"$socket", ^sock, :abort, {^ref, :closed}} -> {:error, :closed}
        after
          100 -> wait_for_closed(sock, attempts - 1)
        end

      other ->
        other
    end
  end
end
