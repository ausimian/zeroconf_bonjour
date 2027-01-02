defmodule Zeroconf.Bonjour.ServerTest do
  use ExUnit.Case, async: true

  alias Zeroconf.Bonjour.Server
  alias Zeroconf.Bonjour.Test.FakeTransport
  alias Zeroconf.Bonjour.Wire.{Frame, Header}

  defp start_connected_server(opts \\ []) do
    {:ok, transport} = FakeTransport.start_link()
    notify = Keyword.get(opts, :notify, self())

    {:ok, server} =
      Server.start_link(
        transport: FakeTransport,
        transport_opts: [endpoint: transport],
        notify: notify
      )

    connect_task = Task.async(fn -> Server.connect(server, 2_000) end)
    {:ok, wire} = FakeTransport.peer_recv(transport, 1, 2_000)
    {:ok, %Header{op: 1, ipc_flags: 0, datalen: 0}, :connection} = Frame.decode_frame(wire)
    :ok = FakeTransport.peer_send(transport, 1, <<0, 0, 0, 0>>)
    :ok = Task.await(connect_task, 2_000)

    {server, transport}
  end

  describe "handshake and sync ack" do
    test "handles split 4-byte sync ack and transitions to connected" do
      {:ok, transport} = FakeTransport.start_link()

      {:ok, server} =
        Server.start_link(transport: FakeTransport, transport_opts: [endpoint: transport])

      task = Task.async(fn -> Server.connect(server, 2_000) end)
      assert {:ok, wire} = FakeTransport.peer_recv(transport, 1)
      assert {:ok, %Header{op: 1, ipc_flags: 0}, :connection} = Frame.decode_frame(wire)

      # Deliver 4-byte sync ack split across two reads.
      :ok = FakeTransport.peer_send(transport, 1, <<0, 0>>)
      :ok = FakeTransport.peer_send(transport, 1, <<0, 0>>)
      assert :ok = Task.await(task, 2_000)

      # Second connect call fails with :invalid_state.
      assert {:error, :invalid_state} = Server.connect(server)
      assert :ok = Server.stop(server)
      assert FakeTransport.conn_closed?(transport, 1)
    end

    test "returns mapped error and closes socket on non-zero sync ack" do
      {:ok, transport} = FakeTransport.start_link()

      {:ok, server} =
        Server.start_link(transport: FakeTransport, transport_opts: [endpoint: transport])

      task = Task.async(fn -> Server.connect(server, 2_000) end)
      assert {:ok, _wire} = FakeTransport.peer_recv(transport, 1)

      # kDNSServiceErr_ServiceNotRunning (-65563)
      err = -65_563
      :ok = FakeTransport.peer_send(transport, 1, <<err::signed-big-32>>)
      assert {:error, :service_not_running} = Task.await(task, 2_000)
      assert FakeTransport.conn_closed?(transport, 1)

      # Subsequent connect sees :closed.
      assert {:error, :closed} = Server.connect(server)
    end

    test "returns error when transport connect fails or EOF arrives before sync ack" do
      {:ok, failing_transport} = FakeTransport.start_link(connect_result: {:error, :enoent})

      {:ok, server1} =
        Server.start_link(
          transport: FakeTransport,
          transport_opts: [endpoint: failing_transport],
          notify: self()
        )

      assert {:error, :enoent} = Server.connect(server1)
      assert_receive {:bonjour_closed, ^server1, :enoent}

      {:ok, eof_transport} = FakeTransport.start_link()

      {:ok, server2} =
        Server.start_link(
          transport: FakeTransport,
          transport_opts: [endpoint: eof_transport],
          notify: self()
        )

      task = Task.async(fn -> Server.connect(server2, 2_000) end)
      assert {:ok, _wire} = FakeTransport.peer_recv(eof_transport, 1)
      :ok = FakeTransport.peer_close(eof_transport, 1)
      assert {:error, :closed} = Task.await(task, 2_000)
      assert_receive {:bonjour_closed, ^server2, :closed}
    end

    test "supports one-shot reconfirm handshake on an idle server" do
      {:ok, transport} = FakeTransport.start_link()

      {:ok, server} =
        Server.start_link(transport: FakeTransport, transport_opts: [endpoint: transport])

      params = %{
        flags: 0,
        interface_index: 4,
        fullname: "host.local.",
        rr_type: 1,
        rr_class: 1,
        rdata: <<192, 168, 1, 10>>
      }

      task = Task.async(fn -> Server.reconfirm(server, params, 2_000) end)
      assert {:ok, wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 9, ipc_flags: 0}, {:reconfirm_record, decoded}} =
               Frame.decode_frame(wire)

      assert decoded.fullname == "host.local."
      :ok = FakeTransport.peer_send(transport, 1, <<0, 0, 0, 0>>)
      assert :ok = Task.await(task, 2_000)
      assert FakeTransport.conn_closed?(transport, 1)
    end

    test "times out stalled connect and reconfirm handshakes server-side and closes socket cleanly" do
      {:ok, t1} = FakeTransport.start_link()

      {:ok, s1} =
        Server.start_link(
          transport: FakeTransport,
          transport_opts: [endpoint: t1],
          notify: self()
        )

      # Peer never replies with 4-byte sync ack -> server-side timer fires before caller grace expires.
      assert {:error, :timeout} = Server.connect(s1, 40)
      assert_receive {:bonjour_closed, ^s1, :timeout}, 1_000
      assert FakeTransport.conn_closed?(t1, 1)
      assert [opts] = FakeTransport.connect_opts_history(t1)
      assert Keyword.get(opts, :connect_timeout) == 40
      assert {:error, :closed} = Server.connect(s1, 40)

      # Stalled reconfirm handshake also times out cleanly without leaking the socket.
      {:ok, t2} = FakeTransport.start_link()

      {:ok, s2} =
        Server.start_link(
          transport: FakeTransport,
          transport_opts: [endpoint: t2],
          notify: self()
        )

      params = %{
        flags: 0,
        interface_index: 0,
        fullname: "host.local.",
        rr_type: 1,
        rr_class: 1,
        rdata: <<127, 0, 0, 1>>
      }

      assert {:error, :timeout} = Server.reconfirm(s2, params, 40)
      assert_receive {:bonjour_closed, ^s2, :timeout}, 1_000
      assert FakeTransport.conn_closed?(t2, 1)

      # Invalid timeouts are rejected cleanly without calling the server.
      assert {:error, {:invalid_option, {:timeout, -1}}} = Server.connect(s1, -1)
      assert {:error, {:invalid_option, {:timeout, :bad}}} = Server.reconfirm(s2, params, :bad)
    end

    test "cleans up late-opened Unique record claim via FIFO cast cancel when caller call times out" do
      {server, transport} = start_connected_server()

      rec_params = %{
        flags: Frame.flag_unique(),
        interface_index: 4,
        fullname: "timeout-claim.local.",
        rr_type: 1,
        rr_class: 1,
        rdata: <<192, 168, 1, 77>>,
        ttl: 120
      }

      # Slow transport.send so Server.register_record's GenServer.call times out
      # while the server is still opening the record.
      :ok = FakeTransport.set_send_delay(transport, 80)

      assert {:timeout, _} = catch_exit(Server.register_record(server, rec_params, [], 20))

      # First frame is reg_record; the FIFO cast({:cancel, ref}) must immediately
      # follow with remove_record so the Unique claim does not leak.
      assert {:ok, reg_wire} = FakeTransport.peer_recv(transport, 1, 2_000)

      assert {:ok, %Header{op: 2, reg_index: reg_idx}, {:reg_record, _}} =
               Frame.decode_frame(reg_wire)

      assert {:ok, rem_wire} = FakeTransport.peer_recv(transport, 1, 2_000)

      assert {:ok, %Header{op: 3, reg_index: ^reg_idx}, {:remove_record, _}} =
               Frame.decode_frame(rem_wire)

      # Reset delay and confirm the same Unique record can now be registered without collision.
      :ok = FakeTransport.set_send_delay(transport, 0)
      assert {:ok, ref2} = Server.register_record(server, rec_params)
      assert :ok = Server.cancel(server, ref2)
    end
  end

  describe "multiplexed operations, deframing, and async errors" do
    test "routes split frames with trailing TLVs and isolates concurrent operations" do
      {server, transport} = start_connected_server()

      {:ok, ref1} =
        Server.open(
          server,
          {:browse, %{flags: 0, interface_index: 0, regtype: "_http._tcp", domain: "local"}}
        )

      {:ok, wire1} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{op: 6, ipc_flags: 4, client_context: ctx1}, {:browse, req1}} =
        Frame.decode_frame(wire1)

      assert Bitwise.band(req1.flags, Frame.flag_share_connection()) != 0

      {:ok, ref2} =
        Server.open(
          server,
          {:browse, %{flags: 0, interface_index: 0, regtype: "_ssh._tcp", domain: "local"}}
        )

      {:ok, wire2} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, ipc_flags: 4, client_context: ctx2}, _} = Frame.decode_frame(wire2)
      assert ctx1 != ctx2

      reply1 =
        {:browse_reply,
         %{
           flags: Frame.flag_add(),
           interface_index: 4,
           error: 0,
           name: "Web",
           regtype: "_http._tcp.",
           domain: "local."
         }}

      reply2 =
        {:browse_reply,
         %{
           flags: Frame.flag_add(),
           interface_index: 4,
           error: 0,
           name: "Box",
           regtype: "_ssh._tcp.",
           domain: "local."
         }}

      {:ok, f1} =
        Frame.encode_reply(reply1, ctx1, 0, Header.ipc_flag_trailing_tlvs(), <<1, 2, 3, 4>>)

      {:ok, f2} = Frame.encode_reply(reply2, ctx2, 0, 0, <<>>)

      # Split across chunks and coalesce boundary.
      combined = f1 <> f2
      <<part1::binary-size(19), part2::binary-size(25), part3::binary>> = combined
      :ok = FakeTransport.peer_send(transport, 1, part1)
      :ok = FakeTransport.peer_send(transport, 1, part2)
      :ok = FakeTransport.peer_send(transport, 1, part3)

      assert_receive {:bonjour, ^ref1, ^reply1}
      assert_receive {:bonjour, ^ref2, ^reply2}

      # async_error on ref1 cancels ref1 only; ref2 stays healthy.
      {:ok, err_frame} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
          ctx1,
          0,
          0
        )

      :ok = FakeTransport.peer_send(transport, 1, err_frame)
      assert_receive {:bonjour, ^ref1, {:terminal_error, :bad_param}}

      # Server sends cancel_request for ctx1 automatically.
      assert {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx1}, :cancel} =
               Frame.decode_frame(cancel_wire)

      # Sibling ref2 still receives replies.
      {:ok, f2_again} = Frame.encode_reply(reply2, ctx2)
      :ok = FakeTransport.peer_send(transport, 1, f2_again)
      assert_receive {:bonjour, ^ref2, ^reply2}

      # Clean idempotent cancel for ref2.
      assert :ok = Server.cancel(server, ref2)
      assert {:ok, cancel2_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx2}, :cancel} =
               Frame.decode_frame(cancel2_wire)

      assert :ok = Server.cancel(server, ref2)
    end

    test "enforces local Unique record collisions and supports update_record & cancel" do
      {server, transport} = start_connected_server()

      rec_params = %{
        flags: Frame.flag_unique(),
        interface_index: 4,
        fullname: "Alias.local.",
        rr_type: 1,
        rr_class: 1,
        rdata: <<192, 168, 1, 50>>,
        ttl: 120
      }

      {:ok, rec_ref} = Server.register_record(server, rec_params)
      {:ok, reg_wire} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{op: 2, reg_index: reg_idx, client_context: ctx}, _} =
        Frame.decode_frame(reg_wire)

      assert reg_idx == 0

      # Local collision on case-insensitive / escaped equivalent name rejects immediately.
      assert {:error, :collision} =
               Server.register_record(server, %{rec_params | fullname: "\\097lias.local."})

      # Acknowledge registration and update record.
      {:ok, ack} =
        Frame.encode_reply({:reg_record_reply, %{flags: 0, interface_index: 4, error: 0}}, ctx)

      :ok = FakeTransport.peer_send(transport, 1, ack)
      assert_receive {:bonjour, ^rec_ref, {:reg_record_reply, %{error: 0}}}

      assert :ok =
               Server.update_record(server, rec_ref, %{flags: 0, rdata: <<10, 0, 0, 5>>, ttl: 60})

      {:ok, upd_wire} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{op: 11, reg_index: ^reg_idx}, {:update_record, upd}} =
        Frame.decode_frame(upd_wire)

      assert upd.rdata == <<10, 0, 0, 5>>

      # Cancel sends remove_record and releases local claim.
      assert :ok = Server.cancel(server, rec_ref)
      {:ok, rem_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 3, reg_index: ^reg_idx}, {:remove_record, _}} =
               Frame.decode_frame(rem_wire)

      assert {:ok, rec_ref2} = Server.register_record(server, rec_params)
      {:ok, reg_wire2} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 2, reg_index: reg_idx2}, _} = Frame.decode_frame(reg_wire2)
      assert reg_idx2 == 1
      assert :ok = Server.cancel(server, rec_ref2)
    end

    test "preserves delayed and reversed-order async errors across back-to-back record updates" do
      {server, transport} = start_connected_server()

      rec_params = %{
        flags: Frame.flag_unique(),
        interface_index: 4,
        fullname: "updates.local.",
        rr_type: 1,
        rr_class: 1,
        rdata: <<192, 168, 1, 50>>,
        ttl: 120
      }

      {:ok, rec_ref} = Server.register_record(server, rec_params)
      {:ok, reg_wire} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{op: 2, reg_index: reg_idx, client_context: reg_ctx}, _} =
        Frame.decode_frame(reg_wire)

      {:ok, ack} =
        Frame.encode_reply(
          {:reg_record_reply, %{flags: 0, interface_index: 4, error: 0}},
          reg_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, ack)
      assert_receive {:bonjour, ^rec_ref, {:reg_record_reply, %{error: 0}}}

      # Two back-to-back updates both return :ok once written to the transport.
      assert :ok =
               Server.update_record(server, rec_ref, %{flags: 0, rdata: <<10, 0, 0, 1>>, ttl: 60})

      assert :ok =
               Server.update_record(server, rec_ref, %{flags: 0, rdata: <<10, 0, 0, 2>>, ttl: 90})

      {:ok, upd1_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, upd2_wire} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{op: 11, reg_index: ^reg_idx, client_context: ctx1}, _} =
        Frame.decode_frame(upd1_wire)

      {:ok, %Header{op: 11, reg_index: ^reg_idx, client_context: ctx2}, _} =
        Frame.decode_frame(upd2_wire)

      # Deliver async errors in reversed order (second update's error first, then first update's).
      {:ok, err2} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: -65_539}},
          ctx2
        )

      {:ok, err1} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
          ctx1
        )

      :ok = FakeTransport.peer_send(transport, 1, err2 <> err1)

      assert_receive {:bonjour, ^rec_ref, {:error, first}}
      assert_receive {:bonjour, ^rec_ref, {:error, second}}
      assert [first, second] == [:no_memory, :bad_param]

      # Record stays active and accepts further updates cleanly.
      assert :ok =
               Server.update_record(server, rec_ref, %{flags: 0, rdata: <<10, 0, 0, 3>>, ttl: 120})

      assert {:ok, _upd3_wire} = FakeTransport.peer_recv(transport, 1)
      assert :ok = Server.cancel(server, rec_ref)
    end

    test "isolates update errors across independent owners, cancellation, and disconnect" do
      {server, transport} = start_connected_server()
      parent = self()

      owner1 =
        spawn_link(fn ->
          forward_bonjour_loop(parent, :owner1)
        end)

      owner2 =
        spawn_link(fn ->
          forward_bonjour_loop(parent, :owner2)
        end)

      rec1_params = %{
        flags: Frame.flag_unique(),
        interface_index: 4,
        fullname: "owner1.local.",
        rr_type: 1,
        rr_class: 1,
        rdata: <<10, 0, 1, 1>>,
        ttl: 120
      }

      rec2_params = %{rec1_params | fullname: "owner2.local.", rdata: <<10, 0, 2, 1>>}

      {:ok, ref1} = Server.register_record(server, rec1_params, owner: owner1)
      {:ok, _reg1_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, ref2} = Server.register_record(server, rec2_params, owner: owner2)
      {:ok, _reg2_wire} = FakeTransport.peer_recv(transport, 1)

      # Interleaved updates on independent refs.
      assert :ok =
               Server.update_record(server, ref1, %{flags: 0, rdata: <<10, 0, 1, 2>>, ttl: 60})

      assert :ok =
               Server.update_record(server, ref2, %{flags: 0, rdata: <<10, 0, 2, 2>>, ttl: 60})

      assert :ok =
               Server.update_record(server, ref1, %{flags: 0, rdata: <<10, 0, 1, 3>>, ttl: 60})

      {:ok, u1a_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, u2a_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, u1b_wire} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{client_context: ctx1a}, _} = Frame.decode_frame(u1a_wire)
      {:ok, %Header{client_context: ctx2a}, _} = Frame.decode_frame(u2a_wire)
      {:ok, %Header{client_context: ctx1b}, _} = Frame.decode_frame(u1b_wire)

      assert ctx1a != ctx2a
      assert ctx1b != ctx2a

      # Reversed & interleaved error delivery: each owner receives only its own ref's errors.
      {:ok, e2} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
          ctx2a
        )

      {:ok, e1b} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: -65_539}},
          ctx1b
        )

      {:ok, e1a} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: -65_543}},
          ctx1a
        )

      :ok = FakeTransport.peer_send(transport, 1, e2 <> e1b <> e1a)

      assert_receive {:forwarded, :owner2, {:bonjour, ^ref2, {:error, :bad_param}}}
      assert_receive {:forwarded, :owner1, {:bonjour, ^ref1, {:error, first_o1}}}
      assert_receive {:forwarded, :owner1, {:bonjour, ^ref1, {:error, second_o1}}}
      assert [first_o1, second_o1] == [:no_memory, :bad_flags]
      refute_receive {:forwarded, :owner1, {:bonjour, ^ref2, _}}, 50
      refute_receive {:forwarded, :owner2, {:bonjour, ^ref1, _}}, 50

      # Cancel ref1, then send a late error on ref1's update context: neither owner receives it.
      assert :ok = Server.cancel(server, ref1)
      {:ok, _rem1} = FakeTransport.peer_recv(transport, 1)

      {:ok, late_e1} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
          ctx1a
        )

      :ok = FakeTransport.peer_send(transport, 1, late_e1)
      # Synchronize via ref2 error to ensure late_e1 was processed.
      :ok = FakeTransport.peer_send(transport, 1, e2)

      assert_receive {:forwarded, :owner2, {:bonjour, ^ref2, {:error, :bad_param}}}
      refute_receive {:forwarded, :owner1, _}, 50
      refute_receive {:forwarded, :owner2, {:bonjour, ^ref1, _}}, 50

      # Disconnect notifies only remaining active owner2 and rejects subsequent updates.
      :ok = FakeTransport.peer_close(transport, 1)
      assert_receive {:forwarded, :owner2, {:bonjour, ^ref2, {:terminal_error, :closed}}}
      assert_receive {:bonjour_closed, ^server, :closed}
      refute_receive {:forwarded, :owner1, _}, 50

      assert {:error, :closed} =
               Server.update_record(server, ref2, %{flags: 0, rdata: <<10, 0, 2, 9>>, ttl: 60})
    end

    test "supports service TXT updates and add_record child lifecycle" do
      {server, transport} = start_connected_server()

      svc_req =
        {:reg_service,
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

      {:ok, svc_ref} = Server.open(server, svc_req)
      {:ok, svc_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 5, client_context: svc_ctx}, _} = Frame.decode_frame(svc_wire)

      {:ok, svc_reply} =
        Frame.encode_reply(
          {:reg_service_reply,
           %{
             flags: 2,
             interface_index: 0,
             error: 0,
             name: "App",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          svc_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, svc_reply)
      assert_receive {:bonjour, ^svc_ref, {:reg_service_reply, %{name: "App"}}}

      # Add child record first (uncontended mutation) and verify async_error rolls back child_ref.
      {:ok, child_ref} =
        Server.add_record(server, svc_ref, %{flags: 0, rr_type: 16, rdata: <<1, "x">>, ttl: 60})

      {:ok, add_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 10, client_context: ^svc_ctx}, {:add_record, _}} =
               Frame.decode_frame(add_wire)

      {:ok, err_frame} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
          svc_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, err_frame)
      assert_receive {:bonjour, ^child_ref, {:terminal_error, :bad_param}}

      # Update default TXT uses TXT_RECORD_INDEX (0xFFFF_FFFF).
      assert :ok = Server.update_service_txt(server, svc_ref, <<3, "a=1">>, 0)
      {:ok, txt_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 11, client_context: ^svc_ctx, reg_index: 0xFFFF_FFFF},
              {:update_record, %{rdata: <<3, "a=1">>}}} = Frame.decode_frame(txt_wire)

      assert :ok = Server.cancel(server, svc_ref)
    end

    test "add_record enforces parent service owner and preserves child update errors without cross-owner leakage" do
      {server, transport} = start_connected_server()
      parent = self()

      owner_a = spawn_link(fn -> forward_bonjour_loop(parent, :owner_a) end)
      owner_b = spawn_link(fn -> forward_bonjour_loop(parent, :owner_b) end)

      svc_req =
        {:reg_service,
         %{
           flags: Frame.flag_no_auto_rename(),
           interface_index: 0,
           name: "OwnedApp",
           regtype: "_http._tcp",
           domain: "local",
           host: "",
           port: 4000,
           txt_record: <<>>
         }}

      {:ok, svc_ref} = Server.open(server, svc_req, owner: owner_a)
      {:ok, svc_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 5, client_context: svc_ctx}, _} = Frame.decode_frame(svc_wire)

      {:ok, svc_reply} =
        Frame.encode_reply(
          {:reg_service_reply,
           %{
             flags: 2,
             interface_index: 0,
             error: 0,
             name: "OwnedApp",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          svc_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, svc_reply)
      assert_receive {:forwarded, :owner_a, {:bonjour, ^svc_ref, {:reg_service_reply, _}}}

      child_params = %{flags: 0, rr_type: 16, rdata: <<1, "x">>, ttl: 60}

      # Rejects mismatched explicit :owner and mismatched implicit caller without emitting a frame.
      assert {:error, :owner_mismatch} =
               Server.add_record(server, svc_ref, child_params, owner: owner_b)

      assert {:error, :owner_mismatch} = Server.add_record(server, svc_ref, child_params)

      # Non-service ref still returns :bad_reference rather than :owner_mismatch.
      assert {:error, :bad_reference} =
               Server.add_record(server, make_ref(), child_params, owner: owner_b)

      # Explicit matching :owner succeeds and shares owner_a.
      assert {:ok, child_ref} = Server.add_record(server, svc_ref, child_params, owner: owner_a)
      {:ok, add_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 10, client_context: ^svc_ctx, reg_index: child_idx},
              {:add_record, _}} = Frame.decode_frame(add_wire)

      # Two consecutive child updates after add_record transition to :ambiguous and deliver both
      # errors in strict arrival order on svc_ref (still owned by owner_a, never owner_b).
      assert :ok =
               Server.update_record(server, child_ref, %{flags: 0, rdata: <<1, "y">>, ttl: 60})

      assert :ok =
               Server.update_record(server, child_ref, %{flags: 0, rdata: <<1, "z">>, ttl: 90})

      {:ok, u1_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, u2_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 11, client_context: ^svc_ctx, reg_index: ^child_idx}, _} =
               Frame.decode_frame(u1_wire)

      assert {:ok, %Header{op: 11, client_context: ^svc_ctx, reg_index: ^child_idx}, _} =
               Frame.decode_frame(u2_wire)

      {:ok, e_mem} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: -65_539}},
          svc_ctx
        )

      {:ok, e_param} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
          svc_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, e_mem <> e_param)

      assert_receive {:forwarded, :owner_a, {:bonjour, ^svc_ref, {:error, first_err}}}
      assert_receive {:forwarded, :owner_a, {:bonjour, ^svc_ref, {:error, second_err}}}
      assert [first_err, second_err] == [:no_memory, :bad_param]

      # Interleaved service TXT update + child update + child cancel never leak to owner_b.
      assert :ok =
               Server.update_record(server, child_ref, %{flags: 0, rdata: <<1, "w">>, ttl: 60})

      assert :ok = Server.update_service_txt(server, svc_ref, <<3, "k=v">>, 0)
      {:ok, _u3_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, _txt_wire} = FakeTransport.peer_recv(transport, 1)

      :ok = FakeTransport.peer_send(transport, 1, e_param <> e_mem)

      assert_receive {:forwarded, :owner_a, {:bonjour, ^svc_ref, {:error, txt_first}}}
      assert_receive {:forwarded, :owner_a, {:bonjour, ^svc_ref, {:error, txt_second}}}
      assert [txt_first, txt_second] == [:bad_param, :no_memory]

      # Once ambiguous, cancelling child routes late service-context errors only to owner_a
      # (parent service), never to child_ref or owner_b.
      assert :ok = Server.cancel(server, child_ref)
      {:ok, _rem_wire} = FakeTransport.peer_recv(transport, 1)
      :ok = FakeTransport.peer_send(transport, 1, e_param <> e_mem)

      assert_receive {:forwarded, :owner_a, {:bonjour, ^svc_ref, {:error, post_first}}}
      assert_receive {:forwarded, :owner_a, {:bonjour, ^svc_ref, {:error, post_second}}}
      assert [post_first, post_second] == [:bad_param, :no_memory]
      refute_receive {:forwarded, :owner_a, {:bonjour, ^child_ref, _}}, 50
      refute_receive {:forwarded, :owner_b, _}, 50

      assert :ok = Server.cancel(server, svc_ref)
    end

    test "interleaved service child updates and additions route ambiguous errors to parent without removing new child" do
      {server, transport} = start_connected_server()

      svc_req =
        {:reg_service,
         %{
           flags: Frame.flag_no_auto_rename(),
           interface_index: 0,
           name: "MultiChild",
           regtype: "_http._tcp",
           domain: "local",
           host: "",
           port: 4000,
           txt_record: <<>>
         }}

      {:ok, svc_ref} = Server.open(server, svc_req)
      {:ok, svc_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 5, client_context: svc_ctx}, _} = Frame.decode_frame(svc_wire)

      {:ok, svc_reply} =
        Frame.encode_reply(
          {:reg_service_reply,
           %{
             flags: 2,
             interface_index: 0,
             error: 0,
             name: "MultiChild",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          svc_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, svc_reply)
      assert_receive {:bonjour, ^svc_ref, {:reg_service_reply, _}}

      # Add child A, update A twice, then add child B before A's error arrives.
      {:ok, child_a} =
        Server.add_record(server, svc_ref, %{flags: 0, rr_type: 16, rdata: <<1, "a">>, ttl: 60})

      {:ok, _} = FakeTransport.peer_recv(transport, 1)

      assert :ok =
               Server.update_record(server, child_a, %{flags: 0, rdata: <<2, "a1">>, ttl: 60})

      assert :ok =
               Server.update_record(server, child_a, %{flags: 0, rdata: <<2, "a2">>, ttl: 60})

      {:ok, _} = FakeTransport.peer_recv(transport, 1)
      {:ok, _} = FakeTransport.peer_recv(transport, 1)

      {:ok, child_b} =
        Server.add_record(server, svc_ref, %{flags: 0, rr_type: 16, rdata: <<1, "b">>, ttl: 60})

      {:ok, _} = FakeTransport.peer_recv(transport, 1)

      {:ok, e_param} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
          svc_ctx
        )

      {:ok, e_mem} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: -65_539}},
          svc_ctx
        )

      # Delayed error from A must route to svc_ref and MUST NOT remove child_b.
      :ok = FakeTransport.peer_send(transport, 1, e_param)
      assert_receive {:bonjour, ^svc_ref, {:error, :bad_param}}
      refute_receive {:bonjour, ^child_b, _}, 50

      # Updating child B twice succeeds (not :bad_reference); delayed errors route to svc_ref, not child_b.
      assert :ok =
               Server.update_record(server, child_b, %{flags: 0, rdata: <<2, "b1">>, ttl: 60})

      assert :ok =
               Server.update_record(server, child_b, %{flags: 0, rdata: <<2, "b2">>, ttl: 60})

      {:ok, _} = FakeTransport.peer_recv(transport, 1)
      {:ok, _} = FakeTransport.peer_recv(transport, 1)

      :ok = FakeTransport.peer_send(transport, 1, e_mem <> e_param)

      assert_receive {:bonjour, ^svc_ref, {:error, first}}
      assert_receive {:bonjour, ^svc_ref, {:error, second}}
      assert [first, second] == [:no_memory, :bad_param]
      refute_receive {:bonjour, ^child_b, _}, 50
      refute_receive {:bonjour, ^child_a, _}, 50

      assert :ok = Server.cancel(server, svc_ref)
    end

    test "delayed errors after TXT bursts, add+update, and >64 child updates never roll back a new child" do
      start_registered_service = fn name ->
        {server, transport} = start_connected_server()

        svc_req =
          {:reg_service,
           %{
             flags: Frame.flag_no_auto_rename(),
             interface_index: 0,
             name: name,
             regtype: "_http._tcp",
             domain: "local",
             host: "",
             port: 4000,
             txt_record: <<>>
           }}

        {:ok, svc_ref} = Server.open(server, svc_req)
        {:ok, svc_wire} = FakeTransport.peer_recv(transport, 1)
        {:ok, %Header{op: 5, client_context: svc_ctx}, _} = Frame.decode_frame(svc_wire)

        {:ok, svc_reply} =
          Frame.encode_reply(
            {:reg_service_reply,
             %{
               flags: 2,
               interface_index: 0,
               error: 0,
               name: name,
               regtype: "_http._tcp.",
               domain: "local."
             }},
            svc_ctx
          )

        :ok = FakeTransport.peer_send(transport, 1, svc_reply)
        assert_receive {:bonjour, ^svc_ref, {:reg_service_reply, _}}

        {:ok, err_frame} =
          Frame.encode_reply(
            {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
            svc_ctx
          )

        {server, transport, svc_ref, err_frame}
      end

      child_params = %{flags: 0, rr_type: 16, rdata: <<1, "b">>, ttl: 60}

      # 1. update_service_txt x2 -> 1 error -> add_record(B) -> 2nd error => B stays valid & updatable.
      {s1, t1, svc1, e1} = start_registered_service.("TxtBurst")
      assert :ok = Server.update_service_txt(s1, svc1, <<1, "1">>, 0)
      assert :ok = Server.update_service_txt(s1, svc1, <<1, "2">>, 0)
      {:ok, _} = FakeTransport.peer_recv(t1, 1)
      {:ok, _} = FakeTransport.peer_recv(t1, 1)

      :ok = FakeTransport.peer_send(t1, 1, e1)
      assert_receive {:bonjour, ^svc1, {:error, :bad_param}}

      {:ok, b1} = Server.add_record(s1, svc1, child_params)
      {:ok, _} = FakeTransport.peer_recv(t1, 1)

      :ok = FakeTransport.peer_send(t1, 1, e1)
      assert_receive {:bonjour, ^svc1, {:error, :bad_param}}
      refute_receive {:bonjour, ^b1, _}, 50

      assert :ok = Server.update_record(s1, b1, %{flags: 0, rdata: <<1, "x">>, ttl: 60})
      {:ok, _} = FakeTransport.peer_recv(t1, 1)
      assert :ok = Server.stop(s1)

      # 2. add_record(A) -> update_record(A) -> 1 error -> add_record(B) -> 2nd error => B stays valid & updatable.
      {s2, t2, svc2, e2} = start_registered_service.("AddUpd")
      {:ok, a2} = Server.add_record(s2, svc2, child_params)
      {:ok, _} = FakeTransport.peer_recv(t2, 1)

      assert :ok = Server.update_record(s2, a2, %{flags: 0, rdata: <<1, "a">>, ttl: 60})
      {:ok, _} = FakeTransport.peer_recv(t2, 1)

      :ok = FakeTransport.peer_send(t2, 1, e2)
      assert_receive {:bonjour, ^svc2, {:error, :bad_param}}

      {:ok, b2} = Server.add_record(s2, svc2, child_params)
      {:ok, _} = FakeTransport.peer_recv(t2, 1)

      :ok = FakeTransport.peer_send(t2, 1, e2)
      assert_receive {:bonjour, ^svc2, {:error, :bad_param}}
      refute_receive {:bonjour, ^b2, _}, 50

      assert :ok = Server.update_record(s2, b2, %{flags: 0, rdata: <<1, "y">>, ttl: 60})
      {:ok, _} = FakeTransport.peer_recv(t2, 1)
      assert :ok = Server.stop(s2)

      # 3. update_record(A) x65 -> 64 errors -> add_record(B) -> 65th error => B stays valid & updatable.
      {s3, t3, svc3, e3} = start_registered_service.("Upd65")
      {:ok, a3} = Server.add_record(s3, svc3, child_params)
      {:ok, _} = FakeTransport.peer_recv(t3, 1)

      for i <- 1..65 do
        assert :ok = Server.update_record(s3, a3, %{flags: 0, rdata: <<1, i>>, ttl: 60})
        {:ok, _} = FakeTransport.peer_recv(t3, 1)
      end

      for _ <- 1..64 do
        :ok = FakeTransport.peer_send(t3, 1, e3)
        assert_receive {:bonjour, ^svc3, {:error, :bad_param}}
      end

      {:ok, b3} = Server.add_record(s3, svc3, child_params)
      {:ok, _} = FakeTransport.peer_recv(t3, 1)

      :ok = FakeTransport.peer_send(t3, 1, e3)
      assert_receive {:bonjour, ^svc3, {:error, :bad_param}}
      refute_receive {:bonjour, ^b3, _}, 50

      assert :ok = Server.update_record(s3, b3, %{flags: 0, rdata: <<1, "z">>, ttl: 60})
      {:ok, _} = FakeTransport.peer_recv(t3, 1)
      assert :ok = Server.stop(s3)
    end

    test "rejects pre-registration service mutations and cleanly cancels unconfirmed service on initial collision" do
      {server, transport} = start_connected_server()

      svc_req =
        {:reg_service,
         %{
           flags: Frame.flag_no_auto_rename(),
           interface_index: 0,
           name: "PreReg",
           regtype: "_http._tcp",
           domain: "local",
           host: "",
           port: 4000,
           txt_record: <<>>
         }}

      {:ok, svc_ref} = Server.open(server, svc_req)
      {:ok, svc_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 5, client_context: svc_ctx}, _} = Frame.decode_frame(svc_wire)

      child_params = %{flags: 0, rr_type: 16, rdata: <<1, "b">>, ttl: 60}

      # Before reg_service_reply arrives, TXT updates and add_record fail with :invalid_state.
      assert {:error, :invalid_state} = Server.update_service_txt(server, svc_ref, <<1, "1">>, 0)
      assert {:error, :invalid_state} = Server.add_record(server, svc_ref, child_params)

      # Initial registration collision cancels and removes the service cleanly.
      {:ok, conflict_frame} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_name_conflict()}},
          svc_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, conflict_frame)
      assert_receive {:bonjour, ^svc_ref, {:terminal_error, :collision}}

      assert {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^svc_ctx}, :cancel} =
               Frame.decode_frame(cancel_wire)

      # Subsequent add_record on the removed service returns :bad_reference.
      assert {:error, :bad_reference} = Server.add_record(server, svc_ref, child_params)
      assert :ok = Server.stop(server)
    end

    test "filters non-A/AAAA and per-family NoSuchRecord addrinfo replies" do
      {server, transport} = start_connected_server()

      {:ok, ai_ref} =
        Server.open(
          server,
          {:addrinfo, %{flags: 0, interface_index: 0, protocol: 3, hostname: "host.local."}}
        )

      {:ok, wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 15, client_context: ctx}, _} = Frame.decode_frame(wire)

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

      {:ok, v4_frame} =
        Frame.encode_reply(
          {:addrinfo_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             hostname: "host.local.",
             rr_type: Frame.type_a(),
             rr_class: 1,
             rdata: <<192, 168, 1, 20>>,
             ttl: 120
           }},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, cname_frame <> nosuch_frame <> v4_frame)

      assert_receive {:bonjour, ^ai_ref,
                      {:addrinfo,
                       %{address: {192, 168, 1, 20}, interface_index: 4, hostname: "host.local."}}}

      refute_receive {:bonjour, ^ai_ref, _}, 50
    end
  end

  describe "EOF fan-out and framing errors" do
    test "daemon EOF fans out {:error, :closed} to all active watchers and notifies owner" do
      {server, transport} = start_connected_server(notify: self())

      {:ok, r1} =
        Server.open(
          server,
          {:browse, %{flags: 0, interface_index: 0, regtype: "_http._tcp", domain: "local"}}
        )

      {:ok, _} = FakeTransport.peer_recv(transport, 1)

      {:ok, r2} =
        Server.open(
          server,
          {:addrinfo, %{flags: 0, interface_index: 0, protocol: 3, hostname: "host.local."}}
        )

      {:ok, _} = FakeTransport.peer_recv(transport, 1)

      :ok = FakeTransport.peer_close(transport, 1)

      assert_receive {:bonjour, ^r1, {:terminal_error, :closed}}
      assert_receive {:bonjour, ^r2, {:terminal_error, :closed}}
      assert_receive {:bonjour_closed, ^server, :closed}

      # New operations are rejected cleanly without hanging.
      assert {:error, :closed} =
               Server.open(
                 server,
                 {:browse,
                  %{flags: 0, interface_index: 0, regtype: "_http._tcp", domain: "local"}}
               )
    end

    test "framing error tears down connection and releases watchers" do
      {server, transport} = start_connected_server(notify: self())

      {:ok, r1} =
        Server.open(
          server,
          {:browse, %{flags: 0, interface_index: 0, regtype: "_http._tcp", domain: "local"}}
        )

      {:ok, _} = FakeTransport.peer_recv(transport, 1)

      # Version 99 invalid header triggers deframer error.
      {:ok, bad_hdr} = Header.encode(%Header{version: 99, datalen: 0, ipc_flags: 0, op: 66})
      :ok = FakeTransport.peer_push_data(transport, 1, bad_hdr)

      assert_receive {:bonjour, ^r1, {:terminal_error, :closed}}
      assert_receive {:bonjour_closed, ^server, {:framing_error, {:invalid_version, 99}}}
      assert FakeTransport.conn_closed?(transport, 1)
    end
  end

  defp forward_bonjour_loop(parent, tag) do
    receive do
      {:bonjour, _ref, _event} = msg ->
        send(parent, {:forwarded, tag, msg})
        forward_bonjour_loop(parent, tag)
    end
  end
end
