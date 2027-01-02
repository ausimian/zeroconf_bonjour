defmodule Zeroconf.BonjourTest do
  use ExUnit.Case, async: true

  alias Zeroconf.Bonjour.Test.{FakeTransport, LayerDependencies}
  alias Zeroconf.Bonjour.Wire.{Frame, Header}
  alias Zeroconf.{Error, Instance, Record, Service}

  @external_resource Boundary.Mix.manifest_path("boundary_references")
  @external_resource Boundary.Mix.manifest_path("boundary_modules")
  @external_resource Path.join(Mix.Project.manifest_path(), "compile.elixir")

  defp start_zeroconf_bonjour(extra_opts \\ []) do
    {:ok, transport} = FakeTransport.start_link()

    backend_opts =
      Keyword.merge(
        [
          transport: FakeTransport,
          transport_opts: [endpoint: transport],
          connect_timeout: 2_000,
          register_timeout: 2_000,
          reconfirm_timeout: 2_000
        ],
        extra_opts
      )

    handshake_task =
      Task.async(fn ->
        {:ok, conn_wire} = FakeTransport.peer_recv(transport, 1, 2_000)
        {:ok, %Header{op: 1, ipc_flags: 0}, :connection} = Frame.decode_frame(conn_wire)
        :ok = FakeTransport.peer_send(transport, 1, <<0, 0, 0, 0>>)
      end)

    {:ok, zc} = Zeroconf.start_link(backend: Zeroconf.Bonjour, backend_opts: backend_opts)
    :ok = Task.await(handshake_task, 2_000)
    {zc, transport}
  end

  test "loads root module and satisfies layer boundaries" do
    assert Code.ensure_loaded?(Zeroconf.Bonjour)
    assert :ok == LayerDependencies.check_architecture()
  end

  describe "publishing (services, TXT updates, aliases, records)" do
    test "register_service defaults to NoAutoRename, supports subtypes, empty TXT <<0>>, and TXT update" do
      {zc, transport} = start_zeroconf_bonjour()
      owner = self()

      reg_task =
        Task.async(fn ->
          Zeroconf.register_service(zc,
            name: "My App",
            type: "_http._tcp",
            port: 4000,
            txt: [],
            subtypes: ["_admin", "_v2"],
            domain: "local",
            interface_index: 4,
            owner: owner
          )
        end)

      {:ok, reg_wire} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{op: 5, ipc_flags: 4, client_context: ctx}, {:reg_service, req}} =
        Frame.decode_frame(reg_wire)

      assert Bitwise.band(req.flags, Frame.flag_no_auto_rename()) != 0
      assert Bitwise.band(req.flags, Frame.flag_share_connection()) != 0
      assert req.name == "My App"
      assert req.regtype == "_http._tcp,_admin,_v2"
      assert req.port == 4000
      assert req.txt_record == <<0>>
      assert req.interface_index == 4

      {:ok, reply_wire} =
        Frame.encode_reply(
          {:reg_service_reply,
           %{
             flags: Frame.flag_add(),
             # Live mDNSResponder writes interfaceIndex = 0 in reg_service_reply_op
             # regardless of the interface_index requested in reg_service_request.
             interface_index: 0,
             error: 0,
             name: "My App",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, reply_wire)

      assert {:ok, ref, %Service{} = svc} = Task.await(reg_task, 2_000)
      assert svc.name == "My App"
      assert svc.type == "_http._tcp"
      assert svc.domain == "local"
      assert svc.subtypes == ["_admin", "_v2"]
      assert svc.host == nil
      assert svc.port == 4000
      assert svc.txt == []
      assert svc.interface_index == 4

      # Update TXT in place via TXT_RECORD_INDEX.
      assert :ok = Zeroconf.update_service_txt(zc, ref, [{"ver", "2"}, "tls"])
      {:ok, upd_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 11, client_context: ^ctx, reg_index: 0xFFFF_FFFF},
              {:update_record, %{rdata: <<5, "ver=2", 3, "tls">>}}} = Frame.decode_frame(upd_wire)

      # Cancel sends cancel_request and is idempotent.
      assert :ok = Zeroconf.cancel(zc, ref)
      {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx}, :cancel} =
               Frame.decode_frame(cancel_wire)

      assert {:error, :not_found} = Zeroconf.cancel(zc, ref)
    end

    test "register_service returns :collision on NoAutoRename conflict and supports auto_rename: true" do
      {zc, transport} = start_zeroconf_bonjour()

      # Default auto_rename: false collides via async_error -65548.
      t1 =
        Task.async(fn ->
          Zeroconf.register_service(zc, name: "Dup", type: "_http._tcp", port: 8080)
        end)

      {:ok, wire1} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{op: 5, client_context: ctx1}, {:reg_service, req1}} =
        Frame.decode_frame(wire1)

      assert Bitwise.band(req1.flags, Frame.flag_no_auto_rename()) != 0

      {:ok, conflict} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_name_conflict()}},
          ctx1
        )

      :ok = FakeTransport.peer_send(transport, 1, conflict)
      assert {:error, :collision} = Task.await(t1, 2_000)

      # Drain automatic cancel frame sent by Mux.
      {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx1}, :cancel} =
               Frame.decode_frame(cancel_wire)

      # auto_rename: true clears NoAutoRename and accepts daemon-assigned name.
      t2 =
        Task.async(fn ->
          Zeroconf.register_service(zc,
            name: "Dup",
            type: "_http._tcp",
            port: 8080,
            auto_rename: true
          )
        end)

      {:ok, wire2} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{op: 5, client_context: ctx2}, {:reg_service, req2}} =
        Frame.decode_frame(wire2)

      assert Bitwise.band(req2.flags, Frame.flag_no_auto_rename()) == 0

      {:ok, renamed} =
        Frame.encode_reply(
          {:reg_service_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 0,
             error: 0,
             name: "Dup (2)",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx2
        )

      :ok = FakeTransport.peer_send(transport, 1, renamed)
      assert {:ok, _ref, %Service{name: "Dup (2)"}} = Task.await(t2, 2_000)
    end

    test "late post-establishment rename with auto_rename: true emits :service_renamed and keeps ref usable" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server
      owner = self()

      reg_task =
        Task.async(fn ->
          Zeroconf.register_service(zc,
            name: "Svc",
            type: "_http._tcp",
            port: 4000,
            txt: [{"ver", "1"}],
            subtypes: ["_admin", "_v2"],
            domain: "local",
            host: "myhost.local.",
            interface_index: 4,
            auto_rename: true,
            owner: owner
          )
        end)

      {:ok, reg_wire} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{op: 5, client_context: ctx}, {:reg_service, req}} =
        Frame.decode_frame(reg_wire)

      assert Bitwise.band(req.flags, Frame.flag_no_auto_rename()) == 0

      {:ok, initial_ok} =
        Frame.encode_reply(
          {:reg_service_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 0,
             error: 0,
             name: "Svc",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, initial_ok)

      assert {:ok, ref,
              %Service{
                name: "Svc",
                type: "_http._tcp",
                domain: "local",
                port: 4000,
                txt: [{"ver", "1"}],
                subtypes: ["_admin", "_v2"],
                host: "myhost.local",
                interface_index: 4
              }} = Task.await(reg_task, 2_000)

      # Update TXT before a late rename so the renamed event reflects the latest TXT.
      assert :ok = Zeroconf.update_service_txt(zc, ref, [{"ver", "2"}, "tls"])
      {:ok, upd_wire1} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 11, client_context: ^ctx, reg_index: 0xFFFF_FFFF},
              {:update_record, %{rdata: <<5, "ver=2", 3, "tls">>}}} =
               Frame.decode_frame(upd_wire1)

      # Duplicate confirmation with the exact same identity does not emit :service_renamed.
      :ok = FakeTransport.peer_send(transport, 1, initial_ok)
      refute_receive {^ref, _}, 50

      # Deregistration notice (flags: 0) before the new add does not emit :service_renamed.
      {:ok, remove_old} =
        Frame.encode_reply(
          {:reg_service_reply,
           %{
             flags: 0,
             interface_index: 0,
             error: 0,
             name: "Svc",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, remove_old)
      refute_receive {^ref, _}, 50

      # Subsequent confirmed add with new name emits {:service_renamed, updated_service}.
      {:ok, rename1} =
        Frame.encode_reply(
          {:reg_service_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 0,
             error: 0,
             name: "Svc (2)",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, rename1)

      assert_receive {^ref,
                      {:service_renamed,
                       %Service{
                         name: "Svc (2)",
                         type: "_http._tcp",
                         domain: "local",
                         port: 4000,
                         txt: [{"ver", "2"}, "tls"],
                         subtypes: ["_admin", "_v2"],
                         host: "myhost.local",
                         interface_index: 4
                       }}},
                     2_000

      # Duplicate confirmation for the new name is also suppressed.
      :ok = FakeTransport.peer_send(transport, 1, rename1)
      refute_receive {^ref, _}, 50

      # Original ref remains usable for TXT updates and subsequent late renames.
      assert :ok = Zeroconf.update_service_txt(zc, ref, [{"ver", "3"}])
      {:ok, upd_wire2} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 11, client_context: ^ctx, reg_index: 0xFFFF_FFFF},
              {:update_record, %{rdata: <<5, "ver=3">>}}} = Frame.decode_frame(upd_wire2)

      {:ok, remove_v2} =
        Frame.encode_reply(
          {:reg_service_reply,
           %{
             flags: 0,
             interface_index: 0,
             error: 0,
             name: "Svc (2)",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx
        )

      {:ok, rename2} =
        Frame.encode_reply(
          {:reg_service_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 0,
             error: 0,
             name: "Svc (3)",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, remove_v2 <> rename2)

      assert_receive {^ref,
                      {:service_renamed,
                       %Service{
                         name: "Svc (3)",
                         type: "_http._tcp",
                         domain: "local",
                         port: 4000,
                         txt: [{"ver", "3"}],
                         subtypes: ["_admin", "_v2"],
                         host: "myhost.local",
                         interface_index: 4
                       }}},
                     2_000

      refute_receive {^ref, _}, 50

      # Original ref remains cleanly cancellable.
      assert :ok = Zeroconf.cancel(zc, ref)
      {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx}, :cancel} =
               Frame.decode_frame(cancel_wire)

      assert {:error, :not_found} = Zeroconf.cancel(zc, ref)
      assert_all_layers_clean!(zc, bonjour_server, owner)
    end

    test "rejected TXT update rolls back snapshot for subsequent :service_renamed" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server
      owner = self()

      register_auto_rename = fn name, initial_txt ->
        task =
          Task.async(fn ->
            Zeroconf.register_service(zc,
              name: name,
              type: "_http._tcp",
              port: 4000,
              txt: initial_txt,
              auto_rename: true,
              owner: owner
            )
          end)

        {:ok, reg_wire} = FakeTransport.peer_recv(transport, 1)
        {:ok, %Header{op: 5, client_context: ctx}, _} = Frame.decode_frame(reg_wire)

        {:ok, ok_reply} =
          Frame.encode_reply(
            {:reg_service_reply,
             %{
               flags: Frame.flag_add(),
               interface_index: 0,
               error: 0,
               name: name,
               regtype: "_http._tcp.",
               domain: "local."
             }},
            ctx
          )

        :ok = FakeTransport.peer_send(transport, 1, ok_reply)
        {:ok, ref, %Service{name: ^name, txt: ^initial_txt}} = Task.await(task, 2_000)
        {ref, ctx}
      end

      send_txt_rejection = fn ctx ->
        {:ok, err_wire} =
          Frame.encode_reply(
            {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
            ctx
          )

        :ok = FakeTransport.peer_send(transport, 1, err_wire)
      end

      send_rename = fn ctx, new_name ->
        {:ok, rename_wire} =
          Frame.encode_reply(
            {:reg_service_reply,
             %{
               flags: Frame.flag_add(),
               interface_index: 0,
               error: 0,
               name: new_name,
               regtype: "_http._tcp.",
               domain: "local."
             }},
            ctx
          )

        :ok = FakeTransport.peer_send(transport, 1, rename_wire)
      end

      # 1. Single rejected TXT update rolls back to base registered TXT (ver=1).
      {ref1, ctx1} = register_auto_rename.("Rollback1", [{"ver", "1"}])
      assert :ok = Zeroconf.update_service_txt(zc, ref1, [{"ver", "bad"}])
      {:ok, _upd} = FakeTransport.peer_recv(transport, 1)

      send_txt_rejection.(ctx1)

      assert_receive {^ref1, {:error, %Error{reason: :daemon_error, detail: :bad_param}}},
                     2_000

      send_rename.(ctx1, "Rollback1 (2)")

      assert_receive {^ref1,
                      {:service_renamed, %Service{name: "Rollback1 (2)", txt: [{"ver", "1"}]}}},
                     2_000

      assert :ok = Zeroconf.cancel(zc, ref1)
      {:ok, _cancel1} = FakeTransport.peer_recv(transport, 1)

      # 2. Sequential rejection then newer update preserves the newer update (ver=2).
      {ref2, ctx2} = register_auto_rename.("Rollback2", [{"ver", "1"}])
      assert :ok = Zeroconf.update_service_txt(zc, ref2, [{"ver", "bad"}])
      {:ok, _upd} = FakeTransport.peer_recv(transport, 1)

      send_txt_rejection.(ctx2)

      assert_receive {^ref2, {:error, %Error{reason: :daemon_error, detail: :bad_param}}},
                     2_000

      assert :ok = Zeroconf.update_service_txt(zc, ref2, [{"ver", "2"}])
      {:ok, _upd} = FakeTransport.peer_recv(transport, 1)

      send_rename.(ctx2, "Rollback2 (2)")

      assert_receive {^ref2,
                      {:service_renamed, %Service{name: "Rollback2 (2)", txt: [{"ver", "2"}]}}},
                     2_000

      assert :ok = Zeroconf.cancel(zc, ref2)
      {:ok, _cancel2} = FakeTransport.peer_recv(transport, 1)

      # 3. Prior accepted update (silent) then newer rejected update restores prior accepted TXT (ver=2).
      {ref3, ctx3} = register_auto_rename.("Rollback3", [{"ver", "1"}])
      assert :ok = Zeroconf.update_service_txt(zc, ref3, [{"ver", "2"}])
      {:ok, _upd} = FakeTransport.peer_recv(transport, 1)

      assert :ok = Zeroconf.update_service_txt(zc, ref3, [{"ver", "bad"}])
      {:ok, _upd} = FakeTransport.peer_recv(transport, 1)

      send_txt_rejection.(ctx3)

      assert_receive {^ref3, {:error, %Error{reason: :daemon_error, detail: :bad_param}}},
                     2_000

      send_rename.(ctx3, "Rollback3 (2)")

      assert_receive {^ref3,
                      {:service_renamed, %Service{name: "Rollback3 (2)", txt: [{"ver", "2"}]}}},
                     2_000

      assert :ok = Zeroconf.cancel(zc, ref3)
      {:ok, _cancel3} = FakeTransport.peer_recv(transport, 1)

      # 4. History stays bounded at 64 entries without overwriting base_txt; 1 rejection restores ver=64.
      {ref4, ctx4} = register_auto_rename.("RollbackBound", [{"ver", "0"}])

      for i <- 1..65 do
        assert :ok = Zeroconf.update_service_txt(zc, ref4, [{"ver", Integer.to_string(i)}])
        {:ok, _upd} = FakeTransport.peer_recv(transport, 1)
      end

      [{:service, entry4}] = Map.values(:sys.get_state(zc).backend_state.handles)
      assert length(entry4.txt_history) == 64
      assert entry4.overflow_count == 1
      assert entry4.base_txt == [{"ver", "0"}]

      send_txt_rejection.(ctx4)

      assert_receive {^ref4, {:error, %Error{reason: :daemon_error, detail: :bad_param}}},
                     2_000

      send_rename.(ctx4, "RollbackBound (2)")

      assert_receive {^ref4,
                      {:service_renamed,
                       %Service{name: "RollbackBound (2)", txt: [{"ver", "64"}]}}},
                     2_000

      assert :ok = Zeroconf.cancel(zc, ref4)
      {:ok, _cancel4} = FakeTransport.peer_recv(transport, 1)

      # 5. If 65 updates all fail after overflow, base_txt (ver=0) is restored rather than an evicted update.
      {ref5, ctx5} = register_auto_rename.("RollbackAll65", [{"ver", "0"}])

      for i <- 1..65 do
        assert :ok = Zeroconf.update_service_txt(zc, ref5, [{"ver", "bad-#{i}"}])
        {:ok, _upd} = FakeTransport.peer_recv(transport, 1)
      end

      [{:service, entry5_before}] = Map.values(:sys.get_state(zc).backend_state.handles)
      assert length(entry5_before.txt_history) == 64
      assert entry5_before.overflow_count == 1
      assert entry5_before.base_txt == [{"ver", "0"}]

      for _ <- 1..65 do
        send_txt_rejection.(ctx5)

        assert_receive {^ref5, {:error, %Error{reason: :daemon_error, detail: :bad_param}}},
                       2_000
      end

      [{:service, entry5_after}] = Map.values(:sys.get_state(zc).backend_state.handles)
      assert entry5_after.txt_history == []
      assert entry5_after.overflow_count == 0
      assert entry5_after.base_txt == [{"ver", "0"}]

      send_rename.(ctx5, "RollbackAll65 (2)")

      assert_receive {^ref5,
                      {:service_renamed, %Service{name: "RollbackAll65 (2)", txt: [{"ver", "0"}]}}},
                     2_000

      assert :ok = Zeroconf.cancel(zc, ref5)
      {:ok, _cancel5} = FakeTransport.peer_recv(transport, 1)
      assert_all_layers_clean!(zc, bonjour_server, owner)
    end

    test "late post-establishment collision retires active service handle and releases owner monitor" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server
      parent = self()
      owner = spawn_link(fn -> forward_zeroconf_loop(parent, :late_conflict_owner) end)

      reg_task =
        Task.async(fn ->
          Zeroconf.register_service(zc,
            name: "NoRenameSvc",
            type: "_http._tcp",
            port: 4000,
            owner: owner
          )
        end)

      {:ok, reg_wire} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{op: 5, client_context: ctx}, {:reg_service, req}} =
        Frame.decode_frame(reg_wire)

      assert Bitwise.band(req.flags, Frame.flag_no_auto_rename()) != 0

      {:ok, initial_ok} =
        Frame.encode_reply(
          {:reg_service_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 0,
             error: 0,
             name: "NoRenameSvc",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, initial_ok)
      assert {:ok, ref, %Service{name: "NoRenameSvc"}} = Task.await(reg_task, 2_000)
      assert owner_monitored?(zc, owner)

      {:ok, conflict} =
        Frame.encode_reply(
          {:reg_service_reply,
           %{
             flags: 0,
             interface_index: 0,
             error: Frame.err_name_conflict(),
             name: "NoRenameSvc",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, conflict)
      {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx}, :cancel} =
               Frame.decode_frame(cancel_wire)

      assert_receive {:forwarded, :late_conflict_owner,
                      {^ref, {:error, %Error{reason: :collision}}}},
                     2_000

      assert {:error, :not_found} = Zeroconf.cancel(zc, ref)
      assert {:error, :not_found} = Zeroconf.update_service_txt(zc, ref, [{"k", "v"}])
      assert_all_layers_clean!(zc, bonjour_server, owner)
    end

    test "register_alias publishes A/AAAA via reg_record, enforces local Unique collision, and supports update_record" do
      {zc, transport} = start_zeroconf_bonjour()
      owner = self()

      t1 =
        Task.async(fn ->
          Zeroconf.register_alias(zc, "myalias.local", {192, 168, 1, 50},
            interface_index: 4,
            ttl: 120,
            owner: owner
          )
        end)

      {:ok, wire1} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{op: 2, reg_index: idx1, client_context: ctx1}, {:reg_record, rec1}} =
        Frame.decode_frame(wire1)

      assert Bitwise.band(rec1.flags, Frame.flag_unique()) != 0
      assert rec1.fullname == "myalias.local"
      assert rec1.rr_type == 1
      assert rec1.rr_class == 1
      assert rec1.rdata == <<192, 168, 1, 50>>
      assert rec1.ttl == 120
      assert rec1.interface_index == 4

      {:ok, ack1} =
        Frame.encode_reply({:reg_record_reply, %{flags: 0, interface_index: 4, error: 0}}, ctx1)

      :ok = FakeTransport.peer_send(transport, 1, ack1)
      assert {:ok, ref1} = Task.await(t1, 2_000)

      # Local Unique RRSet collision rejects immediately without sending another wire frame.
      assert {:error, :collision} =
               Zeroconf.register_alias(zc, "MYALIAS.local.", {192, 168, 1, 51},
                 interface_index: 4
               )

      # IPv6 AAAA alias for same hostname does not collide with A record.
      t2 =
        Task.async(fn ->
          Zeroconf.register_alias(zc, "myalias.local", {0xFE80, 0, 0, 0, 0, 0, 0, 1},
            interface_index: 4,
            shared: true,
            owner: owner
          )
        end)

      {:ok, wire2} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 2, client_context: ctx2}, {:reg_record, rec2}} = Frame.decode_frame(wire2)
      assert Bitwise.band(rec2.flags, Frame.flag_shared()) != 0
      assert rec2.rr_type == 28
      assert byte_size(rec2.rdata) == 16

      {:ok, ack2} =
        Frame.encode_reply({:reg_record_reply, %{flags: 0, interface_index: 4, error: 0}}, ctx2)

      :ok = FakeTransport.peer_send(transport, 1, ack2)
      assert {:ok, ref2} = Task.await(t2, 2_000)

      # Update first record's rdata and TTL.
      assert :ok = Zeroconf.update_record(zc, ref1, <<192, 168, 1, 99>>, ttl: 60)
      {:ok, upd_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 11, reg_index: ^idx1},
              {:update_record, %{rdata: <<192, 168, 1, 99>>, ttl: 60}}} =
               Frame.decode_frame(upd_wire)

      assert :ok = Zeroconf.cancel(zc, ref1)
      assert {:ok, rem_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 3, reg_index: ^idx1}, {:remove_record, _}} =
               Frame.decode_frame(rem_wire)

      assert :ok = Zeroconf.cancel(zc, ref2)
    end

    test "register_record publishes arbitrary DNS records" do
      {zc, transport} = start_zeroconf_bonjour()

      record = %Record{
        name: "custom.local",
        type: :txt,
        rdata: <<3, "a=1">>,
        ttl: 90,
        interface_index: 2
      }

      task = Task.async(fn -> Zeroconf.register_record(zc, record) end)
      {:ok, wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 2, client_context: ctx}, {:reg_record, req}} = Frame.decode_frame(wire)
      assert req.rr_type == 16
      assert req.rdata == <<3, "a=1">>
      assert req.ttl == 90

      {:ok, ack} =
        Frame.encode_reply({:reg_record_reply, %{flags: 0, interface_index: 2, error: 0}}, ctx)

      :ok = FakeTransport.peer_send(transport, 1, ack)
      assert {:ok, _ref} = Task.await(task, 2_000)
    end

    test "back-to-back update_record preserves delayed and reversed-order async errors" do
      {zc, transport} = start_zeroconf_bonjour()
      owner = self()

      rec = %Record{
        name: "upd-errors.local",
        type: :txt,
        rdata: <<3, "v=0">>,
        ttl: 120,
        interface_index: 4
      }

      reg_task = Task.async(fn -> Zeroconf.register_record(zc, rec, owner: owner) end)
      {:ok, reg_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 2, client_context: reg_ctx}, _} = Frame.decode_frame(reg_wire)

      {:ok, ack} =
        Frame.encode_reply(
          {:reg_record_reply, %{flags: 0, interface_index: 4, error: 0}},
          reg_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, ack)
      assert {:ok, ref} = Task.await(reg_task, 2_000)

      # Two back-to-back updates both return :ok once written to mDNSResponder.
      assert :ok = Zeroconf.update_record(zc, ref, <<3, "v=1">>, ttl: 60)
      assert :ok = Zeroconf.update_record(zc, ref, <<3, "v=2">>, ttl: 90)

      {:ok, wire1} = FakeTransport.peer_recv(transport, 1)
      {:ok, wire2} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{op: 11, client_context: ctx1}, _} = Frame.decode_frame(wire1)
      {:ok, %Header{op: 11, client_context: ctx2}, _} = Frame.decode_frame(wire2)

      # Send async errors in reversed order: second update's error first, then first update's.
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

      assert_receive {^ref, {:error, %Error{reason: :daemon_error, detail: first_detail}}},
                     2_000

      assert_receive {^ref, {:error, %Error{reason: :daemon_error, detail: second_detail}}},
                     2_000

      assert [first_detail, second_detail] == [:no_memory, :bad_param]

      assert :ok = Zeroconf.cancel(zc, ref)
    end

    @tag capture_log: true
    test "update_record isolates errors across independent owners, cancellation, and disconnect" do
      Process.flag(:trap_exit, true)
      {zc, transport} = start_zeroconf_bonjour()
      parent = self()

      owner1 =
        spawn_link(fn ->
          forward_zeroconf_loop(parent, :owner1)
        end)

      owner2 =
        spawn_link(fn ->
          forward_zeroconf_loop(parent, :owner2)
        end)

      reg1_task =
        Task.async(fn ->
          Zeroconf.register_alias(zc, "upd-o1.local", {10, 0, 1, 1},
            interface_index: 4,
            owner: owner1
          )
        end)

      {:ok, reg1_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 2, client_context: reg1_ctx}, _} = Frame.decode_frame(reg1_wire)

      {:ok, ack1} =
        Frame.encode_reply(
          {:reg_record_reply, %{flags: 0, interface_index: 4, error: 0}},
          reg1_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, ack1)
      assert {:ok, ref1} = Task.await(reg1_task, 2_000)

      reg2_task =
        Task.async(fn ->
          Zeroconf.register_alias(zc, "upd-o2.local", {10, 0, 2, 1},
            interface_index: 4,
            owner: owner2
          )
        end)

      {:ok, reg2_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 2, client_context: reg2_ctx}, _} = Frame.decode_frame(reg2_wire)

      {:ok, ack2} =
        Frame.encode_reply(
          {:reg_record_reply, %{flags: 0, interface_index: 4, error: 0}},
          reg2_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, ack2)
      assert {:ok, ref2} = Task.await(reg2_task, 2_000)

      # Interleaved updates across ref1 and ref2.
      assert :ok = Zeroconf.update_record(zc, ref1, <<10, 0, 1, 2>>, ttl: 60)
      assert :ok = Zeroconf.update_record(zc, ref2, <<10, 0, 2, 2>>, ttl: 60)
      assert :ok = Zeroconf.update_record(zc, ref1, <<10, 0, 1, 3>>, ttl: 60)

      {:ok, u1a_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, u2a_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, u1b_wire} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{client_context: ctx1a}, _} = Frame.decode_frame(u1a_wire)
      {:ok, %Header{client_context: ctx2a}, _} = Frame.decode_frame(u2a_wire)
      {:ok, %Header{client_context: ctx1b}, _} = Frame.decode_frame(u1b_wire)

      # Deliver ref2 error, then ref1's second and first update errors.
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

      assert_receive {:forwarded, :owner2,
                      {^ref2, {:error, %Error{reason: :daemon_error, detail: :bad_param}}}},
                     2_000

      assert_receive {:forwarded, :owner1,
                      {^ref1, {:error, %Error{reason: :daemon_error, detail: first_o1_detail}}}},
                     2_000

      assert_receive {:forwarded, :owner1,
                      {^ref1, {:error, %Error{reason: :daemon_error, detail: second_o1_detail}}}},
                     2_000

      assert [first_o1_detail, second_o1_detail] == [:no_memory, :bad_flags]

      refute_receive {:forwarded, :owner1, {^ref2, _}}, 50
      refute_receive {:forwarded, :owner2, {^ref1, _}}, 50

      # Cancel ref1, then deliver a late error for ref1's update context: never routed.
      assert :ok = Zeroconf.cancel(zc, ref1)
      {:ok, _rem1} = FakeTransport.peer_recv(transport, 1)

      {:ok, late_e1} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
          ctx1a
        )

      :ok = FakeTransport.peer_send(transport, 1, late_e1 <> e2)

      assert_receive {:forwarded, :owner2,
                      {^ref2, {:error, %Error{reason: :daemon_error, detail: :bad_param}}}},
                     2_000

      refute_receive {:forwarded, :owner1, _}, 50
      refute_receive {:forwarded, :owner2, {^ref1, _}}, 50

      # Disconnect delivers :disconnected only to active owner2, never to cancelled owner1.
      zc_mon = Process.monitor(zc)
      :ok = FakeTransport.peer_close(transport, 1)

      assert_receive {:forwarded, :owner2, {^ref2, {:error, %Error{reason: :disconnected}}}},
                     2_000

      assert_receive {:DOWN, ^zc_mon, :process, ^zc, {:disconnected, :closed}}, 2_000
      refute_receive {:forwarded, :owner1, _}, 50
    end

    test "register_record sets ForceMulticast on non-link-local reverse arpa zones" do
      {zc, transport} = start_zeroconf_bonjour()
      ptr_rdata = <<4, "host", 5, "local", 0>>

      cases = [
        {"42.2.0.192.in-addr.arpa", true},
        {"42.1.254.169.in-addr.arpa", false},
        {"1.0.0.127.in-addr.arpa", false},
        {"1.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.8.b.d.0.1.0.0.2.ip6.arpa", true},
        {"1.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.8.e.f.ip6.arpa", false},
        {"custom.local", false}
      ]

      owner = self()

      for {name, expect_force_multicast?} <- cases do
        record = %Record{name: name, type: :ptr, rdata: ptr_rdata, ttl: 120}

        task =
          Task.async(fn -> Zeroconf.register_record(zc, record, shared: true, owner: owner) end)

        {:ok, wire} = FakeTransport.peer_recv(transport, 1)
        {:ok, %Header{op: 2, client_context: ctx}, {:reg_record, req}} = Frame.decode_frame(wire)

        assert Bitwise.band(req.flags, Frame.flag_shared()) != 0
        has_force_multicast? = Bitwise.band(req.flags, Frame.flag_force_multicast()) != 0

        assert has_force_multicast? == expect_force_multicast?,
               "expected ForceMulticast=#{expect_force_multicast?} for #{name}, got flags=#{req.flags}"

        {:ok, ack} =
          Frame.encode_reply({:reg_record_reply, %{flags: 0, interface_index: 0, error: 0}}, ctx)

        :ok = FakeTransport.peer_send(transport, 1, ack)
        assert {:ok, ref} = Task.await(task, 2_000)
        assert :ok = Zeroconf.cancel(zc, ref)
        {:ok, _remove_wire} = FakeTransport.peer_recv(transport, 1)
      end
    end
  end

  describe "browsing & watching" do
    test "browse_services delivers added and removed events without batch markers" do
      {zc, transport} = start_zeroconf_bonjour()

      assert {:ok, ref} =
               Zeroconf.browse_services(zc, "_http._tcp", domain: "local", into: self())

      {:ok, wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx}, {:browse, req}} = Frame.decode_frame(wire)
      assert req.regtype == "_http._tcp"
      assert req.domain == "local"

      # First reply has MoreComing set; second clears MoreComing.
      {:ok, add1} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Bitwise.bor(Frame.flag_add(), Frame.flag_more_coming()),
             interface_index: 4,
             error: 0,
             name: "Alpha",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx
        )

      {:ok, rem1} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: 0,
             interface_index: 4,
             error: 0,
             name: "Beta",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, add1 <> rem1)

      assert_receive {^ref,
                      {:service_added,
                       %Instance{
                         name: "Alpha",
                         type: "_http._tcp",
                         domain: "local",
                         interface_index: 4
                       }}}

      assert_receive {^ref,
                      {:service_removed,
                       %Instance{
                         name: "Beta",
                         type: "_http._tcp",
                         domain: "local",
                         interface_index: 4
                       }}}

      refute_receive {^ref, :all_for_now}, 30
      refute_receive {^ref, :done}, 0
    end

    test "browse_service_types uses _services._dns-sd._udp and parses both macOS reply shapes" do
      {zc, transport} = start_zeroconf_bonjour()

      assert {:ok, ref} = Zeroconf.browse_service_types(zc, domain: "local", into: self())
      {:ok, wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx}, {:browse, req}} = Frame.decode_frame(wire)
      assert req.regtype == "_services._dns-sd._udp"

      # Shape 1: Apple mDNSResponder layout (name="_http", regtype="_tcp.local.", domain=".").
      {:ok, r1} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Bitwise.bor(Frame.flag_add(), Frame.flag_more_coming()),
             interface_index: 4,
             error: 0,
             name: "_http",
             regtype: "_tcp.local.",
             domain: "."
           }},
          ctx
        )

      # Shape 2: split regtype + domain layout (name="_ssh", regtype="_tcp.", domain="local.").
      {:ok, r2} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: 0,
             interface_index: 4,
             error: 0,
             name: "_ssh",
             regtype: "_tcp.",
             domain: "local."
           }},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, r1 <> r2)

      assert_receive {^ref, {:service_type_added, "_http._tcp", "local", 4}}
      assert_receive {^ref, {:service_type_removed, "_ssh._tcp", "local", 4}}
      refute_receive {^ref, :all_for_now}, 30
    end

    test "browse_domains uses enumeration flags and translates domain events" do
      {zc, transport} = start_zeroconf_bonjour()

      assert {:ok, ref} = Zeroconf.browse_domains(zc, type: :register, into: self())
      {:ok, wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 4, client_context: ctx}, {:enumeration, req}} = Frame.decode_frame(wire)
      assert Bitwise.band(req.flags, Frame.flag_registration_domains()) != 0

      {:ok, dom} =
        Frame.encode_reply(
          {:enumeration_reply,
           %{flags: Frame.flag_add(), interface_index: 0, error: 0, domain: "local."}},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, dom)
      assert_receive {^ref, {:domain_added, "local", 0}}
      refute_receive {^ref, :all_for_now}, 30
    end

    test "delivers interleaved {ref, event} messages for concurrent subscriptions in one process" do
      {zc, transport} = start_zeroconf_bonjour()

      assert {:ok, ref1} =
               Zeroconf.browse_services(zc, "_http._tcp", domain: "local", into: self())

      {:ok, wire1} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx1}, {:browse, _}} = Frame.decode_frame(wire1)

      assert {:ok, ref2} =
               Zeroconf.browse_services(zc, "_ssh._tcp", domain: "local", into: self())

      {:ok, wire2} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx2}, {:browse, _}} = Frame.decode_frame(wire2)

      {:ok, http1} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Bitwise.bor(Frame.flag_add(), Frame.flag_more_coming()),
             interface_index: 4,
             error: 0,
             name: "Web1",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx1
        )

      {:ok, ssh1} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "Shell1",
             regtype: "_ssh._tcp.",
             domain: "local."
           }},
          ctx2
        )

      {:ok, http2} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "Web2",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx1
        )

      :ok = FakeTransport.peer_send(transport, 1, http1 <> ssh1 <> http2)

      events =
        for _ <- 1..3 do
          receive do
            {ref, event} when ref in [ref1, ref2] -> {ref, event}
          after
            500 -> flunk("Timed out waiting for interleaved subscription event")
          end
        end

      assert [
               {^ref1, {:service_added, %Instance{name: "Web1", type: "_http._tcp"}}},
               {^ref2, {:service_added, %Instance{name: "Shell1", type: "_ssh._tcp"}}},
               {^ref1, {:service_added, %Instance{name: "Web2", type: "_http._tcp"}}}
             ] = events

      refute_receive {^ref1, _}, 30
      refute_receive {^ref2, _}, 0

      legacy_tag = :zeroconf
      refute_receive {^legacy_tag, _, _}, 30

      # Cancel ref1 only; ref2 continues receiving events while late ref1 replies are dropped.
      assert :ok = Zeroconf.cancel(zc, ref1)
      {:ok, cancel1} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx1}, :cancel} =
               Frame.decode_frame(cancel1)

      {:ok, http3} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "Web3",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx1
        )

      {:ok, ssh2} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: 0,
             interface_index: 4,
             error: 0,
             name: "Shell1",
             regtype: "_ssh._tcp.",
             domain: "local."
           }},
          ctx2
        )

      :ok = FakeTransport.peer_send(transport, 1, http3 <> ssh2)

      assert_receive {^ref2, {:service_removed, %Instance{name: "Shell1", type: "_ssh._tcp"}}}
      refute_receive {^ref2, _}, 30
      refute_receive {^ref1, _}, 0
      refute_receive {^legacy_tag, _, _}, 0

      assert :ok = Zeroconf.cancel(zc, ref2)
      {:ok, cancel2} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx2}, :cancel} =
               Frame.decode_frame(cancel2)
    end
  end

  describe "resolution, querying, and reconfirm_record" do
    test "resolve_service resolves SRV+TXT and streams filtered IP addresses" do
      {zc, transport} = start_zeroconf_bonjour()
      inst = %Instance{name: "Printer", type: "_ipp._tcp", domain: "local", interface_index: 4}

      resolve_task = Task.async(fn -> Zeroconf.resolve_service(zc, inst, timeout: 2_000) end)

      {:ok, res_wire} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{op: 7, client_context: res_ctx}, {:resolve, req}} =
        Frame.decode_frame(res_wire)

      assert req.name == "Printer"
      assert req.regtype == "_ipp._tcp"
      assert req.domain == "local"

      {:ok, res_reply} =
        Frame.encode_reply(
          {:resolve_reply,
           %{
             flags: 0,
             interface_index: 4,
             error: 0,
             fullname: "Printer._ipp._tcp.local.",
             target: "printer.local.",
             port: 631,
             txt_record: <<7, "rp=auto", 5, "color">>
           }},
          res_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, res_reply)
      assert {:ok, %Service{} = svc} = Task.await(resolve_task, 2_000)
      assert svc.host == "printer.local"
      assert svc.port == 631
      assert svc.txt == [{"rp", "auto"}, "color"]

      # Resolve cancel frame is sent immediately once SRV/TXT arrives.
      {:ok, cancel_res} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^res_ctx}, :cancel} =
               Frame.decode_frame(cancel_res)

      # Enumerating addresses triggers addrinfo and cancels right after Enum.take(1).
      addr_task = Task.async(fn -> Enum.take(svc.addresses, 1) end)
      {:ok, ai_wire} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{op: 15, client_context: ai_ctx}, {:addrinfo, ai_req}} =
        Frame.decode_frame(ai_wire)

      assert ai_req.hostname == "printer.local"
      assert ai_req.protocol == 3

      # Send CNAME + NoSuchRecord (both filtered) + valid A record.
      {:ok, f_cname} =
        Frame.encode_reply(
          {:addrinfo_reply,
           %{
             flags: 2,
             interface_index: 4,
             error: 0,
             hostname: "printer.local.",
             rr_type: 5,
             rr_class: 1,
             rdata: <<1, "x", 0>>,
             ttl: 60
           }},
          ai_ctx
        )

      {:ok, f_nosuch} =
        Frame.encode_reply(
          {:addrinfo_reply,
           %{
             flags: 0,
             interface_index: 4,
             error: Frame.err_no_such_record(),
             hostname: "printer.local.",
             rr_type: 28,
             rr_class: 1,
             rdata: <<>>,
             ttl: 0
           }},
          ai_ctx
        )

      {:ok, f_a} =
        Frame.encode_reply(
          {:addrinfo_reply,
           %{
             flags: 2,
             interface_index: 4,
             error: 0,
             hostname: "printer.local.",
             rr_type: 1,
             rr_class: 1,
             rdata: <<10, 0, 1, 7>>,
             ttl: 120
           }},
          ai_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, f_cname <> f_nosuch <> f_a)
      assert [{10, 0, 1, 7}] == Task.await(addr_task, 2_000)

      {:ok, cancel_ai} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ai_ctx}, :cancel} =
               Frame.decode_frame(cancel_ai)
    end

    test "resolve_service drains MoreComing resolve_reply bursts and returns the latest TXT" do
      {zc, transport} = start_zeroconf_bonjour()
      inst = %Instance{name: "Printer", type: "_ipp._tcp", domain: "local", interface_index: 4}

      resolve_task = Task.async(fn -> Zeroconf.resolve_service(zc, inst, timeout: 2_000) end)

      {:ok, res_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 7, client_context: res_ctx}, {:resolve, _}} = Frame.decode_frame(res_wire)

      {:ok, stale_reply} =
        Frame.encode_reply(
          {:resolve_reply,
           %{
             flags: Frame.flag_more_coming(),
             interface_index: 4,
             error: 0,
             fullname: "Printer._ipp._tcp.local.",
             target: "printer.local.",
             port: 631,
             txt_record: <<5, "ver=1">>
           }},
          res_ctx
        )

      {:ok, fresh_reply} =
        Frame.encode_reply(
          {:resolve_reply,
           %{
             flags: 0,
             interface_index: 4,
             error: 0,
             fullname: "Printer._ipp._tcp.local.",
             target: "printer.local.",
             port: 631,
             txt_record: <<5, "ver=2">>
           }},
          res_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, stale_reply <> fresh_reply)
      assert {:ok, %Service{txt: [{"ver", "2"}], port: 631}} = Task.await(resolve_task, 2_000)

      {:ok, cancel_res} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^res_ctx}, :cancel} =
               Frame.decode_frame(cancel_res)
    end

    test "resolve_service finishes via the 100ms MoreComing grace timeout when no follow-up arrives" do
      {zc, transport} = start_zeroconf_bonjour()
      inst = %Instance{name: "Printer", type: "_ipp._tcp", domain: "local", interface_index: 4}

      started_ms = System.monotonic_time(:millisecond)
      resolve_task = Task.async(fn -> Zeroconf.resolve_service(zc, inst, timeout: 2_000) end)

      {:ok, res_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 7, client_context: res_ctx}, {:resolve, _}} = Frame.decode_frame(res_wire)

      {:ok, only_reply} =
        Frame.encode_reply(
          {:resolve_reply,
           %{
             flags: Frame.flag_more_coming(),
             interface_index: 4,
             error: 0,
             fullname: "Printer._ipp._tcp.local.",
             target: "printer.local.",
             port: 631,
             txt_record: <<5, "ver=1">>
           }},
          res_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, only_reply)

      assert {:ok, %Service{txt: [{"ver", "1"}], port: 631, interface_index: 4}} =
               Task.await(resolve_task, 2_000)

      elapsed_ms = System.monotonic_time(:millisecond) - started_ms
      assert elapsed_ms < 1_000

      {:ok, cancel_res} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^res_ctx}, :cancel} =
               Frame.decode_frame(cancel_res)
    end

    test "resolve_service preserves a buffered MoreComing reply when a later frame carries a non-disconnect error" do
      {zc, transport} = start_zeroconf_bonjour()
      inst = %Instance{name: "Printer", type: "_ipp._tcp", domain: "local", interface_index: 0}

      resolve_task = Task.async(fn -> Zeroconf.resolve_service(zc, inst, timeout: 2_000) end)

      {:ok, res_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 7, client_context: res_ctx}, {:resolve, _}} = Frame.decode_frame(res_wire)

      {:ok, valid_reply} =
        Frame.encode_reply(
          {:resolve_reply,
           %{
             flags: Frame.flag_more_coming(),
             interface_index: 4,
             error: 0,
             fullname: "Printer._ipp._tcp.local.",
             target: "printer.local.",
             port: 631,
             txt_record: <<5, "ver=1">>
           }},
          res_ctx
        )

      {:ok, err_reply} =
        Frame.encode_reply(
          {:resolve_reply,
           %{
             flags: 0,
             interface_index: 5,
             error: Frame.err_no_such_record(),
             fullname: "Printer._ipp._tcp.local.",
             target: "",
             port: 0,
             txt_record: <<>>
           }},
          res_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, valid_reply <> err_reply)

      assert {:ok, %Service{txt: [{"ver", "1"}], port: 631, interface_index: 4}} =
               Task.await(resolve_task, 2_000)

      {:ok, cancel_res} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^res_ctx}, :cancel} =
               Frame.decode_frame(cancel_res)
    end

    @tag capture_log: true
    test "resolve_service returns :disconnected on daemon EOF even after buffering a MoreComing reply" do
      Process.flag(:trap_exit, true)
      {zc, transport} = start_zeroconf_bonjour()
      inst = %Instance{name: "Printer", type: "_ipp._tcp", domain: "local", interface_index: 4}

      resolve_task = Task.async(fn -> Zeroconf.resolve_service(zc, inst, timeout: 2_000) end)

      {:ok, res_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 7, client_context: res_ctx}, {:resolve, _}} = Frame.decode_frame(res_wire)

      {:ok, valid_reply} =
        Frame.encode_reply(
          {:resolve_reply,
           %{
             flags: Frame.flag_more_coming(),
             interface_index: 4,
             error: 0,
             fullname: "Printer._ipp._tcp.local.",
             target: "printer.local.",
             port: 631,
             txt_record: <<5, "ver=1">>
           }},
          res_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, valid_reply)
      :ok = FakeTransport.peer_close(transport, 1)

      assert {:error, %Error{reason: :disconnected, detail: :closed}} =
               Task.await(resolve_task, 2_000)
    end

    test "query_record streams deduplicated records and cancels on halt" do
      {zc, transport} = start_zeroconf_bonjour()

      q_task =
        Task.async(fn ->
          Zeroconf.query_record(zc, "box.local", :txt, timeout: 2_000) |> Enum.take(1)
        end)

      {:ok, q_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 8, client_context: q_ctx}, {:query, q_req}} = Frame.decode_frame(q_wire)
      assert q_req.name == "box.local"
      assert q_req.rr_type == 16

      {:ok, reply} =
        Frame.encode_reply(
          {:query_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "box.local.",
             rr_type: 16,
             rr_class: 1,
             rdata: <<4, "k=v1">>,
             ttl: 120
           }},
          q_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, reply)

      assert [
               %Record{
                 name: "box.local",
                 type: :txt,
                 class: :in,
                 rdata: <<4, "k=v1">>,
                 ttl: 120,
                 interface_index: 4
               }
             ] =
               Task.await(q_task, 2_000)

      {:ok, cancel_q} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^q_ctx}, :cancel} =
               Frame.decode_frame(cancel_q)
    end

    test "resolve_address queries .in-addr.arpa. and .ip6.arpa. PTR records and decodes wire hostname" do
      {zc, transport} = start_zeroconf_bonjour()

      # IPv4 reverse lookup
      v4_task =
        Task.async(fn -> Zeroconf.resolve_address(zc, {192, 168, 1, 50}, timeout: 2_000) end)

      {:ok, w4} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 8, client_context: ctx4}, {:query, q4}} = Frame.decode_frame(w4)
      assert q4.name == "50.1.168.192.in-addr.arpa."
      assert q4.rr_type == 12
      assert q4.rr_class == 1
      assert Bitwise.band(q4.flags, Frame.flag_force_multicast()) != 0

      # Ignore non-Add reply first, then deliver Add PTR reply.
      {:ok, rem_ptr} =
        Frame.encode_reply(
          {:query_reply,
           %{
             flags: 0,
             interface_index: 0,
             error: 0,
             name: q4.name,
             rr_type: 12,
             rr_class: 1,
             rdata: <<3, "old", 5, "local", 0>>,
             ttl: 0
           }},
          ctx4
        )

      {:ok, add_ptr} =
        Frame.encode_reply(
          {:query_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: q4.name,
             rr_type: 12,
             rr_class: 1,
             rdata: <<7, "myalias", 5, "local", 0>>,
             ttl: 120
           }},
          ctx4
        )

      :ok = FakeTransport.peer_send(transport, 1, rem_ptr <> add_ptr)
      assert {:ok, "myalias.local"} = Task.await(v4_task, 2_000)
      {:ok, _cancel4} = FakeTransport.peer_recv(transport, 1)

      # IPv6 reverse lookup
      v6_task =
        Task.async(fn ->
          Zeroconf.resolve_address(zc, {0xFE80, 0, 0, 0, 0, 0, 0, 1}, timeout: 2_000)
        end)

      {:ok, w6} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 8, client_context: ctx6}, {:query, q6}} = Frame.decode_frame(w6)

      assert q6.name ==
               "1.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.0.8.e.f.ip6.arpa."

      assert Bitwise.band(q6.flags, Frame.flag_force_multicast()) == 0

      {:ok, add_ptr6} =
        Frame.encode_reply(
          {:query_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: q6.name,
             rr_type: 12,
             rr_class: 1,
             rdata: <<5, "ipv6h", 5, "local", 0>>,
             ttl: 120
           }},
          ctx6
        )

      :ok = FakeTransport.peer_send(transport, 1, add_ptr6)
      assert {:ok, "ipv6h.local"} = Task.await(v6_task, 2_000)
      {:ok, _cancel6} = FakeTransport.peer_recv(transport, 1)
    end

    test "resolve_address sets ForceMulticast only outside loopback and link-local CIDR boundaries" do
      {zc, transport} = start_zeroconf_bonjour()

      cases = [
        {{127, 0, 0, 1}, false},
        {{127, 255, 255, 254}, false},
        {{169, 254, 1, 2}, false},
        {{169, 253, 1, 2}, true},
        {{192, 0, 2, 42}, true},
        {{0, 0, 0, 0, 0, 0, 0, 1}, false},
        {{0xFE80, 0, 0, 0, 0, 0, 0, 1}, false},
        {{0xFEBF, 0xFFFF, 0, 0, 0, 0, 0, 1}, false},
        {{0xFEC0, 0, 0, 0, 0, 0, 0, 1}, true},
        {{0x2001, 0x0DB8, 0, 0, 0, 0, 0, 1}, true}
      ]

      for {ip, expect_force_multicast?} <- cases do
        task = Task.async(fn -> Zeroconf.resolve_address(zc, ip, timeout: 2_000) end)

        {:ok, wire} = FakeTransport.peer_recv(transport, 1)
        {:ok, %Header{op: 8, client_context: ctx}, {:query, q}} = Frame.decode_frame(wire)

        has_force_multicast? = Bitwise.band(q.flags, Frame.flag_force_multicast()) != 0

        assert has_force_multicast? == expect_force_multicast?,
               "expected ForceMulticast=#{expect_force_multicast?} for #{inspect(ip)}, got flags=#{q.flags}"

        {:ok, add_ptr} =
          Frame.encode_reply(
            {:query_reply,
             %{
               flags: Frame.flag_add(),
               interface_index: 4,
               error: 0,
               name: q.name,
               rr_type: 12,
               rr_class: 1,
               rdata: <<4, "host", 5, "local", 0>>,
               ttl: 120
             }},
            ctx
          )

        :ok = FakeTransport.peer_send(transport, 1, add_ptr)
        assert {:ok, "host.local"} = Task.await(task, 2_000)

        {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

        assert {:ok, %Header{op: 63, client_context: ^ctx}, :cancel} =
                 Frame.decode_frame(cancel_wire)
      end
    end

    test "reconfirm_record uses one-shot socket with 4-byte sync ack" do
      {zc, transport} = start_zeroconf_bonjour()

      rec = %Record{
        name: "stale.local",
        type: :a,
        class: :in,
        rdata: <<192, 168, 1, 9>>,
        interface_index: 4
      }

      # Success (sync ack = 0) on connection #2.
      ok_task = Task.async(fn -> Zeroconf.reconfirm_record(zc, rec) end)
      {:ok, 2, wire_ok} = FakeTransport.peer_recv_any(transport, 2_000)

      assert {:ok, %Header{op: 9, ipc_flags: 0}, {:reconfirm_record, decoded}} =
               Frame.decode_frame(wire_ok)

      assert decoded.fullname == "stale.local"
      assert decoded.rr_type == 1
      assert decoded.rdata == <<192, 168, 1, 9>>

      # Deliver 4-byte sync ack fragmented into 2+2 bytes.
      :ok = FakeTransport.peer_send(transport, 2, <<0, 0>>)
      :ok = FakeTransport.peer_send(transport, 2, <<0, 0>>)
      assert :ok = Task.await(ok_task, 2_000)
      assert FakeTransport.conn_closed?(transport, 2)

      # Non-zero status returns %Zeroconf.Error{} on connection #3.
      err_task = Task.async(fn -> Zeroconf.reconfirm_record(zc, rec) end)
      {:ok, 3, _wire_err} = FakeTransport.peer_recv_any(transport, 2_000)
      code = Frame.err_bad_param()
      :ok = FakeTransport.peer_send(transport, 3, <<code::signed-big-32>>)

      assert {:error, %Error{reason: :daemon_error, detail: :bad_param}} =
               Task.await(err_task, 2_000)

      assert FakeTransport.conn_closed?(transport, 3)
    end
  end

  describe "owner crash & fatal daemon disconnect recovery" do
    test "owner exit automatically cancels underlying Bonjour browse" do
      {zc, transport} = start_zeroconf_bonjour()

      owner =
        spawn(fn ->
          {:ok, _ref} = Zeroconf.browse_services(zc, "_http._tcp", into: self())
          receive do: (:stop -> :ok)
        end)

      {:ok, browse_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx}, _} = Frame.decode_frame(browse_wire)

      Process.exit(owner, :kill)

      {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx}, :cancel} =
               Frame.decode_frame(cancel_wire)
    end

    @tag capture_log: true
    test "daemon EOF flushes :disconnected error to active watchers and stops Zeroconf.Server for clean supervisor restart" do
      {:ok, transport} = FakeTransport.start_link()
      Process.flag(:trap_exit, true)

      backend_opts = [
        transport: FakeTransport,
        transport_opts: [endpoint: transport],
        connect_timeout: 2_000
      ]

      # Start Zeroconf under a Supervisor so we verify clean restart after disconnect.
      handshake_task =
        Task.async(fn ->
          {:ok, 1, _conn1} = FakeTransport.peer_recv_any(transport, 2_000)
          :ok = FakeTransport.peer_send(transport, 1, <<0, 0, 0, 0>>)
        end)

      {:ok, sup} =
        Supervisor.start_link(
          [
            {Zeroconf,
             name: :bonjour_restart_test, backend: Zeroconf.Bonjour, backend_opts: backend_opts}
          ],
          strategy: :one_for_one
        )

      :ok = Task.await(handshake_task, 2_000)

      pid1 = Process.whereis(:bonjour_restart_test)
      assert is_pid(pid1)
      mon1 = Process.monitor(pid1)

      {:ok, browse_ref} =
        Zeroconf.browse_services(:bonjour_restart_test, "_http._tcp", into: self())

      {:ok, _browse_wire} = FakeTransport.peer_recv(transport, 1)

      # Simulate fatal mDNSResponder disconnect.
      :ok = FakeTransport.peer_close(transport, 1)

      # Active watcher receives exactly one :disconnected error event.
      assert_receive {^browse_ref, {:error, %Error{reason: :disconnected}}}, 2_000
      refute_receive {^browse_ref, {:error, _}}, 50

      # First Zeroconf.Server incarnation stops with {:disconnected, :closed}.
      assert_receive {:DOWN, ^mon1, :process, ^pid1, {:disconnected, :closed}}, 2_000

      # Supervisor automatically restarts Zeroconf.Server, which opens connection #2.
      {:ok, 2, conn2} = FakeTransport.peer_recv_any(transport, 2_000)
      assert {:ok, %Header{op: 1}, :connection} = Frame.decode_frame(conn2)
      :ok = FakeTransport.peer_send(transport, 2, <<0, 0, 0, 0>>)

      pid2 = wait_for_restarted(:bonjour_restart_test, pid1, 40)
      assert is_pid(pid2)
      assert pid2 != pid1

      # New incarnation is live and serves new operations.
      assert {:ok, ref2} =
               Zeroconf.browse_services(:bonjour_restart_test, "_ssh._tcp", into: self())

      assert {:ok, _wire2} = FakeTransport.peer_recv(transport, 2)
      assert :ok = Zeroconf.cancel(:bonjour_restart_test, ref2)

      Supervisor.stop(sup)
    end

    test "returns {:error, %Error{reason: :disconnected}} when initial connect fails" do
      {:ok, transport} = FakeTransport.start_link(connect_result: {:error, :enoent})
      Process.flag(:trap_exit, true)

      assert {:error, %Error{reason: :disconnected, detail: :enoent}} =
               Zeroconf.start_link(
                 backend: Zeroconf.Bonjour,
                 backend_opts: [
                   transport: FakeTransport,
                   transport_opts: [endpoint: transport],
                   connect_timeout: 500
                 ]
               )
    end

    test "resolve_host filters by family and returns empty stream on timeout" do
      {zc, transport} = start_zeroconf_bonjour()

      # Request IPv6-only addresses for host.local.
      task =
        Task.async(fn ->
          Zeroconf.resolve_host(zc, "dual.local", family: :inet6, timeout: 2_000) |> Enum.take(1)
        end)

      {:ok, ai_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 15, client_context: ctx}, {:addrinfo, req}} = Frame.decode_frame(ai_wire)
      assert req.protocol == Frame.protocol_ipv6()

      # Deliver an IPv4 reply (must be filtered out) followed by an IPv6 reply.
      {:ok, f4} =
        Frame.encode_reply(
          {:addrinfo_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             hostname: "dual.local.",
             rr_type: 1,
             rr_class: 1,
             rdata: <<10, 0, 0, 1>>,
             ttl: 120
           }},
          ctx
        )

      {:ok, f6} =
        Frame.encode_reply(
          {:addrinfo_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             hostname: "dual.local.",
             rr_type: 28,
             rr_class: 1,
             rdata: <<0xFE, 0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7>>,
             ttl: 120
           }},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, f4 <> f6)
      assert [{0xFE80, 0, 0, 0, 0, 0, 0, 7}] == Task.await(task, 2_000)
      {:ok, _cancel} = FakeTransport.peer_recv(transport, 1)

      # Timeout with no answers yields [] cleanly.
      timeout_task =
        Task.async(fn ->
          Zeroconf.resolve_host(zc, "quiet.local", timeout: 50) |> Enum.to_list()
        end)

      {:ok, _q_wire} = FakeTransport.peer_recv(transport, 1)
      assert [] == Task.await(timeout_task, 2_000)
      {:ok, _q_cancel} = FakeTransport.peer_recv(transport, 1)
    end
  end

  describe "validation, edge cases, and error classification" do
    test "init/1 validates backend_opts and forwards connect_timeout into transport_opts" do
      assert {:error, %Error{reason: :invalid_option, detail: {:opts, :bad}}} =
               Zeroconf.Bonjour.init(:bad)

      assert {:error, %Error{reason: :invalid_option, detail: {:transport, nil}}} =
               Zeroconf.Bonjour.init(transport: nil)

      assert {:error, %Error{reason: :invalid_option, detail: {:transport_opts, :bad}}} =
               Zeroconf.Bonjour.init(transport: FakeTransport, transport_opts: :bad)

      assert {:error, %Error{reason: :invalid_option, detail: {:path, ""}}} =
               Zeroconf.Bonjour.init(transport: FakeTransport, path: "")

      assert {:error, %Error{reason: :invalid_option, detail: {:path, 123}}} =
               Zeroconf.Bonjour.init(transport: FakeTransport, path: 123)

      assert {:error, %Error{reason: :invalid_option, detail: {:path, "bad\0sock"}}} =
               Zeroconf.Bonjour.init(transport: FakeTransport, path: "bad\0sock")

      assert {:error, %Error{reason: :invalid_option, detail: {:connect_timeout, -1}}} =
               Zeroconf.Bonjour.init(transport: FakeTransport, connect_timeout: -1)

      assert {:error, %Error{reason: :invalid_option, detail: {:register_timeout, :bad}}} =
               Zeroconf.Bonjour.init(transport: FakeTransport, register_timeout: :bad)

      assert {:error, %Error{reason: :invalid_option, detail: {:reconfirm_timeout, -5}}} =
               Zeroconf.Bonjour.init(transport: FakeTransport, reconfirm_timeout: -5)

      # Valid connect_timeout is forwarded to transport.connect/1 and reconfirm uses bounded connect_timeout.
      {zc, transport} = start_zeroconf_bonjour(connect_timeout: 1_234, reconfirm_timeout: 150)

      assert [conn1_opts] = FakeTransport.connect_opts_history(transport)
      assert Keyword.get(conn1_opts, :connect_timeout) == 1_234

      rec = %Record{name: "stale.local", type: :a, rdata: <<10, 0, 0, 1>>}
      reconf_task = Task.async(fn -> Zeroconf.reconfirm_record(zc, rec) end)
      {:ok, 2, _wire} = FakeTransport.peer_recv_any(transport, 2_000)
      :ok = FakeTransport.peer_send(transport, 2, <<0, 0, 0, 0>>)
      assert :ok = Task.await(reconf_task, 2_000)

      assert [_conn1_opts, conn2_opts] = FakeTransport.connect_opts_history(transport)
      reconf_ct = Keyword.get(conn2_opts, :connect_timeout)
      assert is_integer(reconf_ct) and reconf_ct >= 0 and reconf_ct <= 150
    end

    test "stalled register_service and reconfirm_record return {:error, %Error{reason: :timeout}} before Zeroconf.Server timeout" do
      {zc, transport} = start_zeroconf_bonjour(register_timeout: 60, reconfirm_timeout: 60)

      # Stalled register_service returns structured timeout error and cancels cleanly.
      assert {:error, %Error{reason: :timeout, detail: :register_service}} =
               Zeroconf.register_service(zc, name: "Slow", type: "_http._tcp", port: 4000)

      assert {:ok, _reg_wire} = FakeTransport.peer_recv(transport, 1)
      assert {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)
      assert {:ok, %Header{op: 63}, :cancel} = Frame.decode_frame(cancel_wire)

      # Stalled reconfirm_record returns structured timeout error and closes one-shot socket.
      rec = %Record{name: "slow.local", type: :a, rdata: <<10, 0, 0, 2>>}
      assert {:error, %Error{reason: :timeout}} = Zeroconf.reconfirm_record(zc, rec)
      assert FakeTransport.conn_closed?(transport, 2)
    end

    test "normalizes empty host/target to nil and preserves escaped trailing dots" do
      {zc, transport} = start_zeroconf_bonjour()
      owner = self()

      # register_service with host: "" normalizes to host: nil
      reg_task =
        Task.async(fn ->
          Zeroconf.register_service(zc,
            name: "EmptyHost",
            type: "_http._tcp",
            port: 4000,
            host: "",
            owner: owner
          )
        end)

      {:ok, reg_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 5, client_context: ctx1}, _} = Frame.decode_frame(reg_wire)

      {:ok, reg_reply} =
        Frame.encode_reply(
          {:reg_service_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 0,
             error: 0,
             name: "EmptyHost",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx1
        )

      :ok = FakeTransport.peer_send(transport, 1, reg_reply)
      assert {:ok, _ref, %Service{host: nil}} = Task.await(reg_task, 2_000)

      # resolve_service with target "." normalizes to host: nil, and escaped trailing dot in domain is preserved
      inst = %Instance{name: "Esc", type: "_http._tcp", domain: "foo\\..", interface_index: 0}
      res_task = Task.async(fn -> Zeroconf.resolve_service(zc, inst, timeout: 2_000) end)

      {:ok, res_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 7, client_context: ctx2}, _} = Frame.decode_frame(res_wire)

      {:ok, res_reply} =
        Frame.encode_reply(
          {:resolve_reply,
           %{
             flags: 0,
             interface_index: 0,
             error: 0,
             fullname: "Esc._http._tcp.foo\\..",
             target: ".",
             port: 4000,
             txt_record: <<0>>
           }},
          ctx2
        )

      :ok = FakeTransport.peer_send(transport, 1, res_reply)
      assert {:ok, %Service{host: nil, domain: "foo\\."}} = Task.await(res_task, 2_000)
      {:ok, _cancel_res} = FakeTransport.peer_recv(transport, 1)

      # browse_domains preserves escaped trailing dots (`foo\..` -> `foo\.`, `foo\.` -> `foo\.`, `foo\\.` -> `foo\\`)
      {:ok, dom_ref} = Zeroconf.browse_domains(zc, into: self())
      {:ok, dom_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 4, client_context: dom_ctx}, _} = Frame.decode_frame(dom_wire)

      {:ok, d1} =
        Frame.encode_reply(
          {:enumeration_reply,
           %{flags: Frame.flag_add(), interface_index: 0, error: 0, domain: "foo\\.."}},
          dom_ctx
        )

      {:ok, d2} =
        Frame.encode_reply(
          {:enumeration_reply,
           %{flags: Frame.flag_add(), interface_index: 0, error: 0, domain: "foo\\."}},
          dom_ctx
        )

      {:ok, d3} =
        Frame.encode_reply(
          {:enumeration_reply,
           %{flags: Frame.flag_add(), interface_index: 0, error: 0, domain: "foo\\\\."}},
          dom_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, d1 <> d2 <> d3)
      assert_receive {^dom_ref, {:domain_added, "foo\\.", 0}}
      assert_receive {^dom_ref, {:domain_added, "foo\\.", 0}}
      assert_receive {^dom_ref, {:domain_added, "foo\\\\", 0}}
    end

    test "rejects out-of-range IPv6 tuples, mismatched handle kinds, and classifies local validation errors" do
      {:ok, transport} = FakeTransport.start_link()

      handshake =
        Task.async(fn ->
          {:ok, _wire} = FakeTransport.peer_recv(transport, 1, 2_000)
          :ok = FakeTransport.peer_send(transport, 1, <<0, 0, 0, 0>>)
        end)

      {:ok, state} =
        Zeroconf.Bonjour.init(
          transport: FakeTransport,
          transport_opts: [endpoint: transport],
          connect_timeout: 2_000
        )

      :ok = Task.await(handshake, 2_000)

      # Direct resolve_address with out-of-range or non-integer IPv6 tuple returns :invalid_rdata
      assert {:error, %Error{reason: :invalid_rdata, detail: :invalid_ip}, _} =
               Zeroconf.Bonjour.resolve_address({0x1_0000, 0, 0, 0, 0, 0, 0, 1}, [], state)

      assert {:error, %Error{reason: :invalid_rdata, detail: :invalid_ip}, _} =
               Zeroconf.Bonjour.resolve_address({-1, 0, 0, 0, 0, 0, 0, 1}, [], state)

      assert {:error, %Error{reason: :invalid_rdata, detail: :invalid_ip}, _} =
               Zeroconf.Bonjour.resolve_address({:bad, 0, 0, 0, 0, 0, 0, 1}, [], state)

      # Handle-kind mismatch returns :invalid_state, unknown handle returns :not_found
      {:ok, browse_handle, state} = Zeroconf.Bonjour.browse_services("_http._tcp", [], state)
      {:ok, _wire} = FakeTransport.peer_recv(transport, 1)

      assert {:error, %Error{reason: :invalid_state, detail: :not_a_service}, ^state} =
               Zeroconf.Bonjour.update_service_txt(browse_handle, ["k=v"], state)

      assert {:error, %Error{reason: :invalid_state, detail: :not_a_record}, ^state} =
               Zeroconf.Bonjour.update_record(browse_handle, <<1, 2, 3, 4>>, [], state)

      unknown_ref = make_ref()

      assert {:error, %Error{reason: :not_found}, ^state} =
               Zeroconf.Bonjour.update_service_txt(unknown_ref, ["k=v"], state)

      assert {:error, %Error{reason: :not_found}, ^state} =
               Zeroconf.Bonjour.update_record(unknown_ref, <<1, 2, 3, 4>>, [], state)

      # Local encoding/validation errors map to structured reasons rather than :daemon_error
      assert {:error, %Error{reason: :invalid_dns_name, detail: :embedded_nul}, ^state} =
               Zeroconf.Bonjour.browse_services("_http._tcp", [domain: "local\0"], state)

      assert {:error, %Error{reason: :invalid_dns_name, detail: :invalid_escape}, ^state} =
               Zeroconf.Bonjour.register_alias("bad\\9.local", {10, 0, 0, 1}, [], state)

      big_rec = %Record{
        name: "big.local",
        type: :txt,
        rdata: :binary.copy(<<1>>, 70_000)
      }

      assert {:error, %Error{reason: :invalid_rdata, detail: :rdata_too_large}, ^state} =
               Zeroconf.Bonjour.reconfirm_record(big_rec, state)

      :ok = Zeroconf.Bonjour.terminate(:normal, state)
    end
  end

  describe "option validation and portable input ranges (C15)" do
    test "rejects unknown and duplicate backend_opts in Zeroconf.start_link/1 and Bonjour.init/1 without connecting" do
      Process.flag(:trap_exit, true)
      {:ok, transport} = FakeTransport.start_link()

      assert {:error, %Error{reason: :invalid_option, detail: {:unknown_option, :bogus_opt}}} =
               Zeroconf.start_link(
                 backend: Zeroconf.Bonjour,
                 backend_opts: [
                   transport: FakeTransport,
                   transport_opts: [endpoint: transport],
                   bogus_opt: true
                 ]
               )

      assert {:error,
              %Error{reason: :invalid_option, detail: {:duplicate_option, :connect_timeout}}} =
               Zeroconf.start_link(
                 backend: Zeroconf.Bonjour,
                 backend_opts: [
                   transport: FakeTransport,
                   transport_opts: [endpoint: transport],
                   connect_timeout: 500,
                   connect_timeout: 1_000
                 ]
               )

      assert {:error,
              %Error{reason: :invalid_option, detail: {:unknown_option, :conenct_timeout}}} =
               Zeroconf.Bonjour.init(conenct_timeout: 500)

      assert {:error, %Error{reason: :invalid_option, detail: {:duplicate_option, :path}}} =
               Zeroconf.Bonjour.init(path: "/tmp/a", path: "/tmp/b")

      assert {:error, %Error{reason: :invalid_option, detail: {:transport, true}}} =
               Zeroconf.Bonjour.init(transport: true)

      assert {:error, %Error{reason: :invalid_option, detail: {:connect_timeout, 0x1_0000_0000}}} =
               Zeroconf.Bonjour.init(connect_timeout: 0x1_0000_0000)

      assert FakeTransport.connect_opts_history(transport) == []
    end

    test "rejects misspelled, unknown, and duplicate public options before sending wire frames" do
      {zc, transport} = start_zeroconf_bonjour()

      assert {:error, %Error{reason: :invalid_option, detail: {:unknown_option, :interfce_index}}} =
               Zeroconf.register_service(zc,
                 name: "Bad Ifi",
                 type: "_http._tcp",
                 port: 4000,
                 interfce_index: 4
               )

      assert {:error, %Error{reason: :invalid_option, detail: {:unknown_option, :subtype}}} =
               Zeroconf.register_service(zc,
                 name: "Bad Subtype",
                 type: "_http._tcp",
                 port: 4000,
                 subtype: "_admin"
               )

      assert_raise Error, fn ->
        Zeroconf.browse_services(zc, "_http._tcp", ownr: self())
      end

      assert {:error, %Error{reason: :invalid_option, detail: {:unknown_option, :ownr}}} =
               Zeroconf.browse_services(zc, "_http._tcp", ownr: self(), into: self())

      assert_raise Error, fn ->
        Zeroconf.browse_services(zc, "_http._tcp", domain: "local", domain: "corp")
      end

      assert {:error, %Error{reason: :invalid_option, detail: {:duplicate_option, :domain}}} =
               Zeroconf.browse_services(zc, "_http._tcp",
                 domain: "local",
                 domain: "corp",
                 into: self()
               )

      assert {:error, %Error{reason: :invalid_option, detail: {:unknown_option, :interfce_index}}} =
               Zeroconf.register_alias(zc, "bad-opt.local", {10, 0, 0, 1}, interfce_index: 4)

      assert {:error, %Error{reason: :invalid_option, detail: {:duplicate_option, :ttl}}} =
               Zeroconf.register_alias(zc, "dup-ttl.local", {10, 0, 0, 1}, ttl: 60, ttl: 120)

      assert_raise Error, fn ->
        Zeroconf.watch_record(zc, "bad-watch.local", :txt, ownr: self())
      end

      assert {:error, %Error{reason: :invalid_option, detail: {:unknown_option, :ownr}}} =
               Zeroconf.watch_record(zc, "bad-watch.local", :txt, ownr: self(), into: self())

      assert {:error, %Error{reason: :invalid_option, detail: {:unknown_option, :interfce_index}}} =
               Zeroconf.resolve_address(zc, {127, 0, 0, 1}, interfce_index: 4)

      assert_raise Error, fn ->
        Zeroconf.resolve_host(zc, "bad-host.local", interfce_index: 4)
      end

      assert_raise Error, fn ->
        Zeroconf.query_record(zc, "bad-query.local", :txt, class: :in, class: :in)
      end

      assert {:error, :timeout} = FakeTransport.peer_recv(transport, 1, 30)
    end

    test "rejects out-of-range publication TTL, oversized rdata, and invalid rr_type/rr_class before wire traffic" do
      {zc, transport} = start_zeroconf_bonjour()
      owner = self()
      oversized = :binary.copy(<<1>>, 65_536)

      # Register one valid record so we can also exercise update_record validation.
      valid_rec = %Record{name: "valid.local", type: :txt, rdata: <<3, "v=1">>, ttl: 120}
      reg_task = Task.async(fn -> Zeroconf.register_record(zc, valid_rec, owner: owner) end)
      {:ok, reg_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 2, client_context: reg_ctx}, _} = Frame.decode_frame(reg_wire)

      {:ok, ack} =
        Frame.encode_reply(
          {:reg_record_reply, %{flags: 0, interface_index: 0, error: 0}},
          reg_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, ack)
      assert {:ok, ref} = Task.await(reg_task, 2_000)

      # Publication TTL range (1..0xFFFF_FFFF) on register_alias, register_record, and update_record.
      for bad_ttl <- [0, -1, 0x1_0000_0000] do
        assert {:error, %Error{reason: :invalid_option, detail: {:ttl, ^bad_ttl}}} =
                 Zeroconf.register_alias(zc, "bad-ttl.local", {10, 0, 0, 2}, ttl: bad_ttl)

        assert {:error, %Error{reason: :invalid_option, detail: {:ttl, ^bad_ttl}}} =
                 Zeroconf.register_record(zc, %{valid_rec | name: "bad-rec.local", ttl: bad_ttl})

        assert {:error, %Error{reason: :invalid_option, detail: {:ttl, ^bad_ttl}}} =
                 Zeroconf.update_record(zc, ref, <<3, "v=2">>, ttl: bad_ttl)
      end

      assert {:error, %Error{reason: :invalid_option, detail: {:ttl, nil}}} =
               Zeroconf.register_record(zc, %{valid_rec | name: "nil-ttl.local", ttl: nil})

      # Oversized rdata (> 65_535 bytes).
      assert {:error, %Error{reason: :invalid_option, detail: {:rdata, :too_long}}} =
               Zeroconf.register_record(zc, %{valid_rec | name: "big.local", rdata: oversized})

      assert {:error, %Error{reason: :invalid_option, detail: {:rdata, :too_long}}} =
               Zeroconf.update_record(zc, ref, oversized, ttl: 60)

      assert {:error, %Error{reason: :invalid_option, detail: {:rdata, :too_long}}} =
               Zeroconf.reconfirm_record(zc, %{valid_rec | rdata: oversized, ttl: nil})

      # Invalid rr_type: 0 and rr_class: 0.
      assert {:error, %Error{reason: :invalid_option, detail: {:type, 0}}} =
               Zeroconf.register_record(zc, %{valid_rec | name: "bad-type.local", type: 0})

      assert {:error, %Error{reason: :invalid_option, detail: {:class, 0}}} =
               Zeroconf.register_record(zc, %{valid_rec | name: "bad-class.local", class: 0})

      assert_raise Error, fn ->
        Zeroconf.watch_record(zc, "bad-watch.local", 0)
      end

      assert {:error, %Error{reason: :invalid_option, detail: {:type, 0}}} =
               Zeroconf.watch_record(zc, "bad-watch.local", 0, into: self())

      assert_raise Error, fn ->
        Zeroconf.watch_record(zc, "bad-watch.local", :txt, class: 0)
      end

      assert {:error, %Error{reason: :invalid_option, detail: {:class, 0}}} =
               Zeroconf.watch_record(zc, "bad-watch.local", :txt, class: 0, into: self())

      assert {:error, %Error{reason: :invalid_option, detail: {:type, 0}}} =
               Zeroconf.reconfirm_record(zc, %{valid_rec | type: 0, ttl: nil})

      assert {:error, %Error{reason: :invalid_option, detail: {:class, 0}}} =
               Zeroconf.reconfirm_record(zc, %{valid_rec | class: 0, ttl: nil})

      # Direct backend callbacks also guard publication TTL and RR type/class before wire traffic.
      state = :sys.get_state(zc).backend_state
      [backend_ref] = Map.keys(state.handles)

      assert {:error, %Error{reason: :invalid_option, detail: {:ttl, 0}}, ^state} =
               Zeroconf.Bonjour.register_alias("direct.local", {10, 0, 0, 3}, [ttl: 0], state)

      assert {:error, %Error{reason: :invalid_option, detail: {:ttl, 0x1_0000_0000}}, ^state} =
               Zeroconf.Bonjour.register_record(%{valid_rec | ttl: 0x1_0000_0000}, [], state)

      assert {:error, %Error{reason: :invalid_option, detail: {:ttl, 0}}, ^state} =
               Zeroconf.Bonjour.update_record(backend_ref, <<3, "v=2">>, [ttl: 0], state)

      assert {:error, %Error{reason: :invalid_option, detail: {:type, 0}}, ^state} =
               Zeroconf.Bonjour.watch_record("direct.local", 0, [], state)

      assert {:error, %Error{reason: :invalid_option, detail: {:class, 0}}, ^state} =
               Zeroconf.Bonjour.reconfirm_record(%{valid_rec | class: 0, ttl: nil}, state)

      for bad_observed_ttl <- [-1, 0x1_0000_0000] do
        assert {:error, %Error{reason: :invalid_option, detail: {:ttl, ^bad_observed_ttl}},
                ^state} =
                 Zeroconf.Bonjour.reconfirm_record(%{valid_rec | ttl: bad_observed_ttl}, state)
      end

      # Zero wire frames sent on the shared connection and zero one-shot reconfirm sockets opened.
      assert {:error, :timeout} = FakeTransport.peer_recv(transport, 1, 30)
      assert length(FakeTransport.connect_opts_history(transport)) == 1

      assert :ok = Zeroconf.cancel(zc, ref)
    end

    test "reconfirm_record accepts observed %Record{ttl: nil} and watch_record uses Record RR helpers" do
      {zc, transport} = start_zeroconf_bonjour()

      observed_nil_ttl = %Record{
        name: "observed.local",
        type: :a,
        class: :in,
        rdata: <<192, 168, 1, 10>>,
        ttl: nil,
        interface_index: 4
      }

      reconf_task = Task.async(fn -> Zeroconf.reconfirm_record(zc, observed_nil_ttl) end)
      {:ok, 2, reconf_wire} = FakeTransport.peer_recv_any(transport, 2_000)

      assert {:ok, %Header{op: 9, ipc_flags: 0}, {:reconfirm_record, decoded}} =
               Frame.decode_frame(reconf_wire)

      assert decoded.fullname == "observed.local"
      assert decoded.rr_type == 1
      assert decoded.rr_class == 1
      assert decoded.rdata == <<192, 168, 1, 10>>
      assert decoded.interface_index == 4

      :ok = FakeTransport.peer_send(transport, 2, <<0, 0, 0, 0>>)
      assert :ok = Task.await(reconf_task, 2_000)
      assert FakeTransport.conn_closed?(transport, 2)

      # Watch custom numeric RR type (99) and class (3), and observe a goodbye reply with ttl: 0.
      assert {:ok, watch_ref} =
               Zeroconf.watch_record(zc, "custom.local", 99, class: 3, into: self())

      {:ok, watch_wire} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{op: 8, client_context: watch_ctx}, {:query, q}} =
        Frame.decode_frame(watch_wire)

      assert q.rr_type == 99
      assert q.rr_class == 3

      # Malformed replies with rr_type: 0 or rr_class: 0 are dropped while valid numeric codes pass.
      {:ok, bad_type_wire} =
        Frame.encode_reply(
          {:query_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "custom.local.",
             rr_type: 0,
             rr_class: 3,
             rdata: <<1, 2, 3>>,
             ttl: 60
           }},
          watch_ctx
        )

      {:ok, bad_class_wire} =
        Frame.encode_reply(
          {:query_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "custom.local.",
             rr_type: 99,
             rr_class: 0,
             rdata: <<1, 2, 3>>,
             ttl: 60
           }},
          watch_ctx
        )

      {:ok, goodbye_wire} =
        Frame.encode_reply(
          {:query_reply,
           %{
             flags: 0,
             interface_index: 4,
             error: 0,
             name: "custom.local.",
             rr_type: 99,
             rr_class: 3,
             rdata: <<1, 2, 3>>,
             ttl: 0
           }},
          watch_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, bad_type_wire <> bad_class_wire <> goodbye_wire)

      assert_receive {^watch_ref,
                      {:record_removed,
                       %Record{
                         name: "custom.local",
                         type: 99,
                         class: 3,
                         rdata: <<1, 2, 3>>,
                         ttl: 0,
                         interface_index: 4
                       }}},
                     2_000

      refute_receive {^watch_ref, _}, 30
      assert :ok = Zeroconf.cancel(zc, watch_ref)
    end
  end

  describe "non-blocking pending requests (C8)" do
    test "stalled infinite reverse lookup never blocks browse, events, cancel, or owner-death cleanup" do
      {zc, transport} = start_zeroconf_bonjour()
      parent = self()

      # 1. Start a browser in process A.
      owner_a =
        spawn(fn ->
          {:ok, ref} = Zeroconf.browse_services(zc, "_http._tcp", domain: "local", into: self())
          send(parent, {:browse_a_started, ref})

          receive do
            {^ref, event} -> send(parent, {:browse_a_event, event})
          end

          receive do
            :exit -> :ok
          end
        end)

      assert_receive {:browse_a_started, _ref_a}
      {:ok, wire_a} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx_a}, {:browse, _}} = Frame.decode_frame(wire_a)

      # 2. Start an unanswered reverse lookup with timeout: :infinity in process B.
      caller_b =
        spawn(fn ->
          send(parent, :lookup_b_starting)
          res = Zeroconf.resolve_address(zc, {192, 168, 1, 50}, timeout: :infinity)
          send(parent, {:lookup_b_result, res})
        end)

      assert_receive :lookup_b_starting
      {:ok, wire_b} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 8, client_context: ctx_b}, {:query, _}} = Frame.decode_frame(wire_b)

      # 3. While B is stalled indefinitely, a third owner can browse, receive events, and cancel.
      assert {:ok, ref_c} =
               Zeroconf.browse_services(zc, "_ssh._tcp", domain: "local", into: self())

      {:ok, wire_c} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx_c}, {:browse, _}} = Frame.decode_frame(wire_c)

      {:ok, ssh_reply} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "Box",
             regtype: "_ssh._tcp.",
             domain: "local."
           }},
          ctx_c
        )

      :ok = FakeTransport.peer_send(transport, 1, ssh_reply)

      assert_receive {^ref_c, {:service_added, %Instance{name: "Box", type: "_ssh._tcp"}}}

      assert :ok = Zeroconf.cancel(zc, ref_c)
      {:ok, cancel_c} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx_c}, :cancel} =
               Frame.decode_frame(cancel_c)

      # Process A also receives events while B is stalled.
      {:ok, http_reply} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "Web",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx_a
        )

      :ok = FakeTransport.peer_send(transport, 1, http_reply)
      assert_receive {:browse_a_event, {:service_added, %Instance{name: "Web"}}}

      # 4. Exit both B and A; both pending lookup and browse cancel promptly.
      Process.exit(caller_b, :kill)
      Process.exit(owner_a, :kill)

      {:ok, cancel_1} = FakeTransport.peer_recv(transport, 1)
      {:ok, cancel_2} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 63, client_context: c1}, :cancel} = Frame.decode_frame(cancel_1)
      {:ok, %Header{op: 63, client_context: c2}, :cancel} = Frame.decode_frame(cancel_2)
      assert MapSet.new([c1, c2]) == MapSet.new([ctx_a, ctx_b])

      # Late PTR reply for dead caller B is harmless.
      {:ok, late_ptr} =
        Frame.encode_reply(
          {:query_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "50.1.168.192.in-addr.arpa.",
             rr_type: 12,
             rr_class: 1,
             rdata: <<4, "late", 5, "local", 0>>,
             ttl: 120
           }},
          ctx_b
        )

      :ok = FakeTransport.peer_send(transport, 1, late_ptr)

      # 5. A third call completes immediately without timing out.
      assert {:ok, ref_after} = Zeroconf.browse_services(zc, "_ipp._tcp", into: self())
      {:ok, wire_after} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6}, {:browse, _}} = Frame.decode_frame(wire_after)
      assert :ok = Zeroconf.cancel(zc, ref_after)
      {:ok, _cancel_after} = FakeTransport.peer_recv(transport, 1)

      state = :sys.get_state(zc)
      assert state.pending == %{}
      assert state.backend_state.pending == %{}
    end

    test "concurrent pending lookups and registrations complete out of order" do
      {zc, transport} = start_zeroconf_bonjour()
      owner = self()

      t_addr1 =
        Task.async(fn -> Zeroconf.resolve_address(zc, {192, 168, 1, 10}, timeout: 2_000) end)

      {:ok, w1} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 8, client_context: ctx1}, {:query, _}} = Frame.decode_frame(w1)

      t_addr2 =
        Task.async(fn -> Zeroconf.resolve_address(zc, {192, 168, 1, 20}, timeout: 2_000) end)

      {:ok, w2} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 8, client_context: ctx2}, {:query, _}} = Frame.decode_frame(w2)

      t_reg =
        Task.async(fn ->
          Zeroconf.register_service(zc,
            name: "Concurrent",
            type: "_http._tcp",
            port: 4000,
            owner: owner
          )
        end)

      {:ok, w3} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 5, client_context: ctx3}, {:reg_service, _}} = Frame.decode_frame(w3)

      # Complete in reverse order: reg -> addr2 -> addr1.
      {:ok, reg_reply} =
        Frame.encode_reply(
          {:reg_service_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 0,
             error: 0,
             name: "Concurrent",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx3
        )

      :ok = FakeTransport.peer_send(transport, 1, reg_reply)
      assert {:ok, svc_ref, %Service{name: "Concurrent"}} = Task.await(t_reg, 2_000)

      {:ok, ptr2} =
        Frame.encode_reply(
          {:query_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 0,
             error: 0,
             name: "20.1.168.192.in-addr.arpa.",
             rr_type: 12,
             rr_class: 1,
             rdata: <<3, "two", 5, "local", 0>>,
             ttl: 120
           }},
          ctx2
        )

      :ok = FakeTransport.peer_send(transport, 1, ptr2)
      assert {:ok, "two.local"} = Task.await(t_addr2, 2_000)
      {:ok, cancel2} = FakeTransport.peer_recv(transport, 1)
      assert {:ok, %Header{op: 63, client_context: ^ctx2}, :cancel} = Frame.decode_frame(cancel2)

      {:ok, ptr1} =
        Frame.encode_reply(
          {:query_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 0,
             error: 0,
             name: "10.1.168.192.in-addr.arpa.",
             rr_type: 12,
             rr_class: 1,
             rdata: <<3, "one", 5, "local", 0>>,
             ttl: 120
           }},
          ctx1
        )

      :ok = FakeTransport.peer_send(transport, 1, ptr1)
      assert {:ok, "one.local"} = Task.await(t_addr1, 2_000)
      {:ok, cancel1} = FakeTransport.peer_recv(transport, 1)
      assert {:ok, %Header{op: 63, client_context: ^ctx1}, :cancel} = Frame.decode_frame(cancel1)

      assert :ok = Zeroconf.cancel(zc, svc_ref)
      {:ok, _cancel3} = FakeTransport.peer_recv(transport, 1)
    end

    test "finite resolve timeout cancels on wire and ignores late reply" do
      {zc, transport} = start_zeroconf_bonjour()

      assert {:error, %Error{reason: :timeout, detail: :resolve_address}} =
               Zeroconf.resolve_address(zc, {192, 168, 1, 77}, timeout: 40)

      {:ok, wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 8, client_context: ctx}, {:query, _}} = Frame.decode_frame(wire)
      {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx}, :cancel} =
               Frame.decode_frame(cancel_wire)

      # Late reply after timeout is ignored harmlessly.
      {:ok, late} =
        Frame.encode_reply(
          {:query_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 0,
             error: 0,
             name: "77.1.168.192.in-addr.arpa.",
             rr_type: 12,
             rr_class: 1,
             rdata: <<4, "late", 5, "local", 0>>,
             ttl: 120
           }},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, late)
      assert :sys.get_state(zc).pending == %{}
      assert :sys.get_state(zc).backend_state.pending == %{}
    end

    @tag capture_log: true
    test "daemon disconnect retires all pending requests once with :disconnected" do
      Process.flag(:trap_exit, true)
      {zc, transport} = start_zeroconf_bonjour()
      mon = Process.monitor(zc)

      t_addr =
        Task.async(fn -> Zeroconf.resolve_address(zc, {192, 168, 1, 50}, timeout: :infinity) end)

      {:ok, _w1} = FakeTransport.peer_recv(transport, 1)

      t_reg =
        Task.async(fn ->
          Zeroconf.register_service(zc, name: "Drop", type: "_http._tcp", port: 4000)
        end)

      {:ok, _w2} = FakeTransport.peer_recv(transport, 1)

      t_alias =
        Task.async(fn ->
          Zeroconf.register_alias(zc, "drop.local", {192, 168, 1, 50})
        end)

      {:ok, _w3} = FakeTransport.peer_recv(transport, 1)

      :ok = FakeTransport.peer_close(transport, 1)

      assert {:error, %Error{reason: :disconnected, detail: :closed}} = Task.await(t_addr, 2_000)
      assert {:error, %Error{reason: :disconnected, detail: :closed}} = Task.await(t_reg, 2_000)
      assert {:error, %Error{reason: :disconnected, detail: :closed}} = Task.await(t_alias, 2_000)
      assert_receive {:DOWN, ^mon, :process, ^zc, {:disconnected, :closed}}
    end

    test "stale MoreComing grace timer cannot prematurely complete a newer resolve reply" do
      {zc, transport} = start_zeroconf_bonjour()
      inst = %Instance{name: "Printer", type: "_ipp._tcp", domain: "local", interface_index: 4}

      resolve_task = Task.async(fn -> Zeroconf.resolve_service(zc, inst, timeout: 2_000) end)

      {:ok, res_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 7, client_context: res_ctx}, {:resolve, _}} = Frame.decode_frame(res_wire)

      # Deliver first MoreComing reply so Bonjour arms grace timer #1.
      {:ok, reply1} =
        Frame.encode_reply(
          {:resolve_reply,
           %{
             flags: Frame.flag_more_coming(),
             interface_index: 4,
             error: 0,
             fullname: "Printer._ipp._tcp.local.",
             target: "printer.local.",
             port: 631,
             txt_record: <<5, "ver=1">>
           }},
          res_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, reply1)

      # Wait for Bonjour to record grace_timer_id #1.
      [{pending_ref, %{grace_timer_id: stale_timer_id}}] =
        wait_for_pending_grace(zc, 40)

      assert is_reference(stale_timer_id)

      # Deliver second MoreComing reply so grace timer #2 supersedes #1.
      {:ok, reply2} =
        Frame.encode_reply(
          {:resolve_reply,
           %{
             flags: Frame.flag_more_coming(),
             interface_index: 4,
             error: 0,
             fullname: "Printer._ipp._tcp.local.",
             target: "printer.local.",
             port: 631,
             txt_record: <<5, "ver=2">>
           }},
          res_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, reply2)
      wait_for_new_grace_id(zc, pending_ref, stale_timer_id, 40)

      # Inject stale tick and barrier messages from reply1; both MUST be ignored.
      send(zc, {:bonjour_resolve_grace_tick, pending_ref, stale_timer_id})
      send(zc, {:bonjour_resolve_grace, pending_ref, stale_timer_id})
      assert Map.has_key?(:sys.get_state(zc).backend_state.pending, pending_ref)

      # Deliver the final reply (flags: 0) and confirm ver=3 wins.
      {:ok, reply3} =
        Frame.encode_reply(
          {:resolve_reply,
           %{
             flags: 0,
             interface_index: 4,
             error: 0,
             fullname: "Printer._ipp._tcp.local.",
             target: "printer.local.",
             port: 631,
             txt_record: <<5, "ver=3">>
           }},
          res_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, reply3)
      assert {:ok, %Service{txt: [{"ver", "3"}], port: 631}} = Task.await(resolve_task, 2_000)

      {:ok, cancel_res} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^res_ctx}, :cancel} =
               Frame.decode_frame(cancel_res)
    end

    test "short resolve_service deadlines clamp MoreComing grace timer and preserve interleaved same-read bursts" do
      inst = %Instance{name: "Short", type: "_ipp._tcp", domain: "local", interface_index: 4}
      test_pid = self()

      reply1 = %{
        flags: Frame.flag_more_coming(),
        interface_index: 4,
        error: 0,
        fullname: "Short._ipp._tcp.local.",
        target: "short.local.",
        port: 631,
        txt_record: <<5, "ver=1">>
      }

      reply2 = %{reply1 | flags: 0, txt_record: <<5, "ver=2">>}

      # 1. Deterministic callback-level test: now + 10 ms yields 0 ms grace and uses
      # Server.sync_notify/3 (no timer), ordering completion strictly after Bonjour.Server
      # finishes dispatching the current read so reply2 supersedes ver=1.
      ref1 = make_ref()
      now = System.monotonic_time(:millisecond)

      state1 = %Zeroconf.Bonjour{
        server: test_pid,
        pending: %{
          ref1 => %{
            kind: :resolve_service,
            instance: inst,
            deadline: now + 10,
            latest: nil,
            grace_timer: nil,
            grace_timer_id: nil
          }
        }
      }

      assert {:ok, [], state1_after_first} =
               Zeroconf.Bonjour.handle_info({:bonjour, ref1, {:resolve_reply, reply1}}, state1)

      assert %{grace_timer: nil, grace_timer_id: tid1} = state1_after_first.pending[ref1]
      assert is_reference(tid1)

      assert_receive {:"$gen_cast",
                      {:sync_notify, ^test_pid, {:bonjour_resolve_grace, ^ref1, ^tid1}}}

      # Second frame in the same burst arrives before the sync_notify message -> ver=2 wins.
      assert {:ok, [{:pending_reply, ^ref1, {:value, %Service{txt: [{"ver", "2"}], port: 631}}}],
              state1_done} =
               Zeroconf.Bonjour.handle_info(
                 {:bonjour, ref1, {:resolve_reply, reply2}},
                 state1_after_first
               )

      assert state1_done.pending == %{}
      assert_receive {:"$gen_cast", {:cancel, ^ref1}}

      assert {:ok, [], ^state1_done} =
               Zeroconf.Bonjour.handle_info({:bonjour_resolve_grace, ref1, tid1}, state1_done)

      # 2. Deterministic callback-level test: now + 80 ms clamps grace wait below 100 ms (~40 ms),
      # and firing that timer completes with the buffered MoreComing service.
      ref2 = make_ref()

      state2 = %Zeroconf.Bonjour{
        server: test_pid,
        pending: %{
          ref2 => %{
            kind: :resolve_service,
            instance: inst,
            deadline: System.monotonic_time(:millisecond) + 80,
            latest: nil,
            grace_timer: nil,
            grace_timer_id: nil
          }
        }
      }

      assert {:ok, [], state2_after} =
               Zeroconf.Bonjour.handle_info({:bonjour, ref2, {:resolve_reply, reply1}}, state2)

      assert %{grace_timer: t2, grace_timer_id: tid2} = state2_after.pending[ref2]
      remaining_timer = Process.read_timer(t2)
      assert remaining_timer == false or remaining_timer <= 45

      # Stale tick is ignored; matching tick routes through Server.sync_notify/3 before completing.
      assert {:ok, [], ^state2_after} =
               Zeroconf.Bonjour.handle_info(
                 {:bonjour_resolve_grace_tick, ref2, make_ref()},
                 state2_after
               )

      assert {:ok, [], state2_after_tick} =
               Zeroconf.Bonjour.handle_info(
                 {:bonjour_resolve_grace_tick, ref2, tid2},
                 state2_after
               )

      assert %{grace_timer: nil, grace_timer_id: ^tid2} = state2_after_tick.pending[ref2]

      assert_receive {:"$gen_cast",
                      {:sync_notify, ^test_pid, {:bonjour_resolve_grace, ^ref2, ^tid2}}}

      assert {:ok, [{:pending_reply, ^ref2, {:value, %Service{txt: [{"ver", "1"}], port: 631}}}],
              state2_done} =
               Zeroconf.Bonjour.handle_info(
                 {:bonjour_resolve_grace, ref2, tid2},
                 state2_after_tick
               )

      assert state2_done.pending == %{}
      assert_receive {:"$gen_cast", {:cancel, ^ref2}}

      # 3. End-to-end interleaved-burst regression: single transport read containing
      # ver=1 (MoreComing), 600 interleaved browse frames, and final ver=2 under both
      # grace_ms == 0 (now + 10) and grace_ms > 0 (now + 43 -> 3 ms tick firing mid-burst)
      # ALWAYS returns ver=2 because both paths go through Server.sync_notify/3.
      {zc, transport} = start_zeroconf_bonjour()

      {:ok, browse_ref} = Zeroconf.browse_services(zc, "_http._tcp", into: self())
      {:ok, browse_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: browse_ctx}, _} = Frame.decode_frame(browse_wire)

      {:ok, browse_frame} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Bitwise.bor(Frame.flag_add(), Frame.flag_more_coming()),
             interface_index: 4,
             error: 0,
             name: "Noise",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          browse_ctx
        )

      noise_frames = :binary.copy(browse_frame, 600)

      for remaining_budget_ms <- [10, 43] do
        task = Task.async(fn -> Zeroconf.resolve_service(zc, inst, timeout: 2_000) end)

        {:ok, res_wire} = FakeTransport.peer_recv(transport, 1)

        {:ok, %Header{op: 7, client_context: res_ctx}, {:resolve, _}} =
          Frame.decode_frame(res_wire)

        # Tighten Bonjour's resolve deadline so resolve_grace_ms/1 returns 0 (for 10 ms)
        # or 3 ms (for 43 ms) deterministically without risking core's 2_000 ms call deadline.
        :sys.replace_state(zc, fn st ->
          [{pending_ref, entry}] = Map.to_list(st.backend_state.pending)

          tight_entry = %{
            entry
            | deadline: System.monotonic_time(:millisecond) + remaining_budget_ms
          }

          %{st | backend_state: %{st.backend_state | pending: %{pending_ref => tight_entry}}}
        end)

        {:ok, f1} = Frame.encode_reply({:resolve_reply, reply1}, res_ctx)
        {:ok, f2} = Frame.encode_reply({:resolve_reply, reply2}, res_ctx)

        interleaved = IO.iodata_to_binary([f1, noise_frames, f2])
        :ok = FakeTransport.peer_send(transport, 1, interleaved)

        assert {:ok, %Service{txt: [{"ver", "2"}], port: 631, interface_index: 4}} =
                 Task.await(task, 2_000)

        {:ok, cancel_res} = FakeTransport.peer_recv(transport, 1)

        assert {:ok, %Header{op: 63, client_context: ^res_ctx}, :cancel} =
                 Frame.decode_frame(cancel_res)
      end

      assert :ok = Zeroconf.cancel(zc, browse_ref)
      {:ok, _cancel_browse} = FakeTransport.peer_recv(transport, 1)
    end

    test "queued resolve_service honors core's pre-queue deadline for MoreComing grace timer" do
      {zc, transport} = start_zeroconf_bonjour()
      inst = %Instance{name: "Queued", type: "_ipp._tcp", domain: "local", interface_index: 4}

      # Suspend Zeroconf.Server for 150 ms while a 1_000 ms resolve_service call sits queued,
      # then verify Bonjour recorded core's pre-queue deadline rather than a post-resume deadline.
      :sys.suspend(zc)
      t0 = System.monotonic_time(:millisecond)
      task = Task.async(fn -> Zeroconf.resolve_service(zc, inst, timeout: 1_000) end)
      wait_for_queued_message(zc, 500)
      t_queued = System.monotonic_time(:millisecond)
      Process.sleep(150)
      t_resume = System.monotonic_time(:millisecond)
      :sys.resume(zc)

      {:ok, res_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 7, client_context: ctx}, {:resolve, _}} = Frame.decode_frame(res_wire)

      [{_pending_ref, entry}] = Map.to_list(:sys.get_state(zc).backend_state.pending)
      assert entry.deadline >= t0 + 1_000 - 20
      assert entry.deadline <= t_queued + 1_000 + 20
      assert entry.deadline < t_resume + 1_000 - 100

      {:ok, reply} =
        Frame.encode_reply(
          {:resolve_reply,
           %{
             flags: Frame.flag_more_coming(),
             interface_index: 4,
             error: 0,
             fullname: "Queued._ipp._tcp.local.",
             target: "queued.local.",
             port: 631,
             txt_record: <<5, "ver=1">>
           }},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, reply)

      assert {:ok, %Service{txt: [{"ver", "1"}], port: 631, interface_index: 4}} =
               Task.await(task, 2_000)

      {:ok, cancel_res} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx}, :cancel} =
               Frame.decode_frame(cancel_res)
    end

    test "delayed Bonjour.Server honors short open timeout, non-blocking cancel_pending, and combined register_timeout" do
      {zc, transport} = start_zeroconf_bonjour(register_timeout: 80)
      bonjour_server = :sys.get_state(zc).backend_state.server

      # 1. Suspended Bonjour.Server bounds resolve_address open call to caller's short timeout.
      :sys.suspend(bonjour_server)
      t0 = System.monotonic_time(:millisecond)

      assert {:error, %Error{reason: :timeout, detail: :resolve_address}} =
               Zeroconf.resolve_address(zc, {192, 168, 1, 55}, timeout: 40)

      assert System.monotonic_time(:millisecond) - t0 < 400
      :sys.resume(bonjour_server)
      # Drain open+cancel cast pair that queued while suspended.
      {:ok, open_w} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 8, client_context: open_ctx}, _} = Frame.decode_frame(open_w)
      {:ok, cancel_w} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^open_ctx}, :cancel} =
               Frame.decode_frame(cancel_w)

      # 2. Cancelling a pending lookup while Bonjour.Server is suspended does NOT block Zeroconf.Server.
      caller =
        spawn(fn -> Zeroconf.resolve_address(zc, {192, 168, 1, 56}, timeout: :infinity) end)

      {:ok, w2} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 8, client_context: ctx2}, _} = Frame.decode_frame(w2)

      :sys.suspend(bonjour_server)
      Process.exit(caller, :kill)

      # Zeroconf.Server retires the pending entry immediately without blocking on suspended Bonjour.Server.
      wait_for_empty_pending(zc, 40)
      :sys.resume(bonjour_server)

      {:ok, cancel_w2} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx2}, :cancel} =
               Frame.decode_frame(cancel_w2)

      # 3. Registration timeout includes open delay (suspended > register_timeout).
      :sys.suspend(bonjour_server)
      t1 = System.monotonic_time(:millisecond)

      assert {:error, %Error{reason: :timeout, detail: :register_service}} =
               Zeroconf.register_service(zc, name: "DelayedReg", type: "_http._tcp", port: 4000)

      assert System.monotonic_time(:millisecond) - t1 < 400
      :sys.resume(bonjour_server)

      {:ok, reg_w} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 5, client_context: reg_ctx}, _} = Frame.decode_frame(reg_w)
      {:ok, reg_cancel} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^reg_ctx}, :cancel} =
               Frame.decode_frame(reg_cancel)
    end
  end

  describe "terminal handle retirement and owner monitor cleanup (C11)" do
    test "repeated terminal failures under a single long-lived owner leave zero stale handles or monitors" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server
      parent = self()
      owner = spawn_link(fn -> forward_zeroconf_loop(parent, :owner) end)

      # 1. Repeated failed browse_services (async_error bad_param).
      for _ <- 1..3 do
        assert {:ok, ref} =
                 Zeroconf.browse_services(zc, "_http._tcp", domain: "bad..domain", into: owner)

        {:ok, wire} = FakeTransport.peer_recv(transport, 1)
        {:ok, %Header{op: 6, client_context: ctx}, _} = Frame.decode_frame(wire)
        assert owner_monitored?(zc, owner)

        {:ok, err_wire} =
          Frame.encode_reply(
            {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
            ctx
          )

        :ok = FakeTransport.peer_send(transport, 1, err_wire)

        # Mux emits a single wire cancel when terminating the browse.
        {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

        assert {:ok, %Header{op: 63, client_context: ^ctx}, :cancel} =
                 Frame.decode_frame(cancel_wire)

        assert_receive {:forwarded, :owner,
                        {^ref, {:error, %Error{reason: :daemon_error, detail: :bad_param}}}},
                       2_000

        # Late duplicate error for the retired context is ignored.
        :ok = FakeTransport.peer_send(transport, 1, err_wire)

        # Public cancel returns :not_found and emits no wire cancel.
        assert {:error, :not_found} = Zeroconf.cancel(zc, ref)
        assert {:error, :timeout} = FakeTransport.peer_recv(transport, 1, 30)
        refute_receive {:forwarded, :owner, {^ref, _}}, 30
        assert_all_layers_clean!(zc, bonjour_server, owner)
      end

      # 2. Failed watch_record (async_error bad_param).
      assert {:ok, wr_ref} = Zeroconf.watch_record(zc, "bad.local", :txt, into: owner)
      {:ok, wr_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 8, client_context: wr_ctx}, _} = Frame.decode_frame(wr_wire)
      assert owner_monitored?(zc, owner)

      {:ok, wr_err} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
          wr_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, wr_err)
      {:ok, wr_cancel} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^wr_ctx}, :cancel} =
               Frame.decode_frame(wr_cancel)

      assert_receive {:forwarded, :owner,
                      {^wr_ref, {:error, %Error{reason: :daemon_error, detail: :bad_param}}}},
                     2_000

      assert {:error, :not_found} = Zeroconf.cancel(zc, wr_ref)
      assert {:error, :timeout} = FakeTransport.peer_recv(transport, 1, 30)
      assert_all_layers_clean!(zc, bonjour_server, owner)

      # 3. Failed watch_host (async_error bad_param).
      assert {:ok, wh_ref} = Zeroconf.Server.watch_host(zc, "bad.local", owner: owner)
      {:ok, wh_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 15, client_context: wh_ctx}, _} = Frame.decode_frame(wh_wire)
      assert owner_monitored?(zc, owner)

      {:ok, wh_err} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
          wh_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, wh_err)
      {:ok, wh_cancel} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^wh_ctx}, :cancel} =
               Frame.decode_frame(wh_cancel)

      assert_receive {:forwarded, :owner,
                      {^wh_ref, {:error, %Error{reason: :daemon_error, detail: :bad_param}}}},
                     2_000

      assert {:error, :not_found} = Zeroconf.cancel(zc, wh_ref)
      assert {:error, :timeout} = FakeTransport.peer_recv(transport, 1, 30)
      assert_all_layers_clean!(zc, bonjour_server, owner)

      # 4. Late fatal conflict on an active registered service (reg_service_reply error).
      svc_task =
        Task.async(fn ->
          Zeroconf.register_service(zc,
            name: "LateConflict",
            type: "_http._tcp",
            port: 4000,
            owner: owner
          )
        end)

      {:ok, svc_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 5, client_context: svc_ctx}, _} = Frame.decode_frame(svc_wire)

      {:ok, svc_ok} =
        Frame.encode_reply(
          {:reg_service_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 0,
             error: 0,
             name: "LateConflict",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          svc_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, svc_ok)
      assert {:ok, svc_ref, %Service{}} = Task.await(svc_task, 2_000)
      assert owner_monitored?(zc, owner)

      {:ok, svc_conflict} =
        Frame.encode_reply(
          {:reg_service_reply,
           %{
             flags: 0,
             interface_index: 0,
             error: Frame.err_name_conflict(),
             name: "LateConflict",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          svc_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, svc_conflict)
      {:ok, svc_cancel} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^svc_ctx}, :cancel} =
               Frame.decode_frame(svc_cancel)

      assert_receive {:forwarded, :owner, {^svc_ref, {:error, %Error{reason: :collision}}}},
                     2_000

      assert {:error, :not_found} = Zeroconf.cancel(zc, svc_ref)
      assert {:error, :not_found} = Zeroconf.update_service_txt(zc, svc_ref, [{"k", "v"}])
      assert {:error, :timeout} = FakeTransport.peer_recv(transport, 1, 30)
      assert_all_layers_clean!(zc, bonjour_server, owner)

      # 5. Late fatal error on an active registered record (async_error on reg context).
      rec_task =
        Task.async(fn ->
          Zeroconf.register_alias(zc, "late-rec.local", {10, 0, 5, 1},
            interface_index: 4,
            owner: owner
          )
        end)

      {:ok, rec_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 2, client_context: rec_ctx}, _} = Frame.decode_frame(rec_wire)

      {:ok, rec_ok} =
        Frame.encode_reply(
          {:reg_record_reply, %{flags: 0, interface_index: 4, error: 0}},
          rec_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, rec_ok)
      assert {:ok, rec_ref} = Task.await(rec_task, 2_000)
      assert owner_monitored?(zc, owner)

      # Populate update_context too to confirm fatal retirement purges pending_updates.
      assert :ok = Zeroconf.update_record(zc, rec_ref, <<10, 0, 5, 2>>, ttl: 60)
      {:ok, _upd_wire} = FakeTransport.peer_recv(transport, 1)

      {:ok, rec_conflict} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_name_conflict()}},
          rec_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, rec_conflict)

      assert_receive {:forwarded, :owner, {^rec_ref, {:error, %Error{reason: :collision}}}},
                     2_000

      assert {:error, :not_found} = Zeroconf.cancel(zc, rec_ref)
      assert {:error, :not_found} = Zeroconf.update_record(zc, rec_ref, <<10, 0, 5, 3>>)
      assert {:error, :timeout} = FakeTransport.peer_recv(transport, 1, 30)
      assert_all_layers_clean!(zc, bonjour_server, owner)
    end

    test "shared owner with surviving handle and terminally failing handle keeps surviving handle and monitor intact" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server
      parent = self()
      owner = spawn(fn -> forward_zeroconf_loop(parent, :shared) end)

      assert {:ok, ref_ok} = Zeroconf.browse_services(zc, "_http._tcp", into: owner)
      {:ok, wire_ok} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx_ok}, _} = Frame.decode_frame(wire_ok)

      assert {:ok, ref_fail} =
               Zeroconf.browse_services(zc, "_http._tcp", domain: "bad..domain", into: owner)

      {:ok, wire_fail} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx_fail}, _} = Frame.decode_frame(wire_fail)

      # Terminally fail only ref_fail.
      {:ok, err_fail} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
          ctx_fail
        )

      :ok = FakeTransport.peer_send(transport, 1, err_fail)
      {:ok, cancel_fail} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx_fail}, :cancel} =
               Frame.decode_frame(cancel_fail)

      assert_receive {:forwarded, :shared,
                      {^ref_fail, {:error, %Error{reason: :daemon_error, detail: :bad_param}}}},
                     2_000

      assert {:error, :not_found} = Zeroconf.cancel(zc, ref_fail)
      assert {:error, :timeout} = FakeTransport.peer_recv(transport, 1, 30)

      # Surviving handle ref_ok and shared owner monitor remain intact.
      zc_state = :sys.get_state(zc)
      srv_state = :sys.get_state(bonjour_server)
      assert Map.has_key?(zc_state.registry.refs, ref_ok)
      refute Map.has_key?(zc_state.registry.refs, ref_fail)
      assert map_size(zc_state.backend_state.handles) == 1
      assert map_size(srv_state.watchers) == 1
      assert map_size(srv_state.mux.operations) == 1
      assert owner_monitored?(zc, owner)

      # Surviving handle continues receiving browse replies normally.
      {:ok, reply_ok} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "StillAlive",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx_ok
        )

      :ok = FakeTransport.peer_send(transport, 1, reply_ok)

      assert_receive {:forwarded, :shared,
                      {^ref_ok, {:service_added, %Instance{name: "StillAlive"}}}},
                     2_000

      # Killing the shared owner still triggers automatic cancellation of ref_ok via the retained monitor.
      Process.exit(owner, :kill)
      {:ok, cancel_ok} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx_ok}, :cancel} =
               Frame.decode_frame(cancel_ok)

      assert_all_layers_clean!(zc, bonjour_server, owner)
    end

    @tag capture_log: true
    test "fatal daemon disconnect retires all active handles via :terminal_event and releases owner monitors" do
      Process.flag(:trap_exit, true)

      # 1. Callback-level check: disconnect_stop/2 emits :terminal_event for every active handle.
      fake_srv = self()
      fake_mon = make_ref()
      h1 = make_ref()
      h2 = make_ref()

      callback_state = %Zeroconf.Bonjour{
        server: fake_srv,
        server_mon: fake_mon,
        handles: %{
          h1 => :browse_services,
          h2 =>
            {:service,
             %{
               service: %Service{name: "Svc", type: "_http._tcp", port: 80},
               base_txt: [],
               txt_history: [],
               overflow_count: 0
             }}
        },
        pending: %{}
      }

      assert {:stop, {:disconnected, :closed}, closed_events,
              %Zeroconf.Bonjour{handles: %{}, pending: %{}}} =
               Zeroconf.Bonjour.handle_info({:bonjour_closed, fake_srv, :closed}, callback_state)

      assert MapSet.new(closed_events) ==
               MapSet.new([
                 {:terminal_event, h1, {:error, Error.new(:disconnected, :closed)}},
                 {:terminal_event, h2, {:error, Error.new(:disconnected, :closed)}}
               ])

      assert {:stop, {:disconnected, :killed}, down_events,
              %Zeroconf.Bonjour{handles: %{}, pending: %{}}} =
               Zeroconf.Bonjour.handle_info(
                 {:DOWN, fake_mon, :process, fake_srv, :killed},
                 callback_state
               )

      assert MapSet.new(down_events) ==
               MapSet.new([
                 {:terminal_event, h1, {:error, Error.new(:disconnected, :killed)}},
                 {:terminal_event, h2, {:error, Error.new(:disconnected, :killed)}}
               ])

      # 2. Mid-disconnect {:terminal_error, :closed} retires handles and releases owner monitors immediately.
      {zc0, transport0} = start_zeroconf_bonjour()
      bonjour_server0 = :sys.get_state(zc0).backend_state.server
      parent = self()
      owner0 = spawn_link(fn -> forward_zeroconf_loop(parent, :owner0) end)

      assert {:ok, ref0} = Zeroconf.browse_services(zc0, "_http._tcp", into: owner0)
      {:ok, _w0} = FakeTransport.peer_recv(transport0, 1)
      assert owner_monitored?(zc0, owner0)

      [backend_ref0] = Map.keys(:sys.get_state(zc0).backend_state.handles)
      send(zc0, {:bonjour, backend_ref0, {:terminal_error, :closed}})

      assert_receive {:forwarded, :owner0,
                      {^ref0, {:error, %Error{reason: :disconnected, detail: :closed}}}},
                     2_000

      assert {:error, :not_found} = Zeroconf.cancel(zc0, ref0)
      refute owner_monitored?(zc0, owner0)
      assert :sys.get_state(zc0).registry.refs == %{}
      assert :sys.get_state(zc0).registry.backend_refs == %{}
      assert :sys.get_state(zc0).registry.monitors == %{}
      assert :sys.get_state(zc0).registry.owners == %{}
      assert :sys.get_state(zc0).backend_state.handles == %{}
      assert Process.info(zc0, :monitors) == {:monitors, [{:process, bonjour_server0}]}
      GenServer.stop(zc0)

      # 3. End-to-end peer_close retires all active handles across owners once and stops Zeroconf.Server.
      {zc1, transport1} = start_zeroconf_bonjour()
      zc1_mon = Process.monitor(zc1)
      owner1 = spawn_link(fn -> forward_zeroconf_loop(parent, :owner1) end)
      owner2 = spawn_link(fn -> forward_zeroconf_loop(parent, :owner2) end)

      assert {:ok, b1} = Zeroconf.browse_services(zc1, "_http._tcp", into: owner1)
      {:ok, _} = FakeTransport.peer_recv(transport1, 1)
      assert {:ok, b2} = Zeroconf.watch_record(zc1, "x.local", :txt, into: owner2)
      {:ok, _} = FakeTransport.peer_recv(transport1, 1)

      :ok = FakeTransport.peer_close(transport1, 1)

      assert_receive {:forwarded, :owner1,
                      {^b1, {:error, %Error{reason: :disconnected, detail: :closed}}}},
                     2_000

      assert_receive {:forwarded, :owner2,
                      {^b2, {:error, %Error{reason: :disconnected, detail: :closed}}}},
                     2_000

      assert_receive {:DOWN, ^zc1_mon, :process, ^zc1, {:disconnected, :closed}}, 2_000
      refute_receive {:forwarded, :owner1, {^b1, _}}, 30
      refute_receive {:forwarded, :owner2, {^b2, _}}, 30

      # 4. Sudden Bonjour.Server exit exercises disconnect_stop/2 with non-empty handles end-to-end.
      {zc2, transport2} = start_zeroconf_bonjour()
      bonjour_server2 = :sys.get_state(zc2).backend_state.server
      zc2_mon = Process.monitor(zc2)
      owner3 = spawn_link(fn -> forward_zeroconf_loop(parent, :owner3) end)

      assert {:ok, b3} = Zeroconf.browse_services(zc2, "_ssh._tcp", into: owner3)
      {:ok, _} = FakeTransport.peer_recv(transport2, 1)
      assert {:ok, w3} = Zeroconf.Server.watch_host(zc2, "box.local", owner: owner3)
      {:ok, _} = FakeTransport.peer_recv(transport2, 1)

      Process.exit(bonjour_server2, :kill)

      assert_receive {:forwarded, :owner3,
                      {^b3, {:error, %Error{reason: :disconnected, detail: :killed}}}},
                     2_000

      assert_receive {:forwarded, :owner3,
                      {^w3, {:error, %Error{reason: :disconnected, detail: :killed}}}},
                     2_000

      assert_receive {:DOWN, ^zc2_mon, :process, ^zc2, {:disconnected, :killed}}, 2_000
      refute_receive {:forwarded, :owner3, _}, 30
    end

    test "recoverable update_record and update_service_txt async errors keep handles active, updatable, and cancellable" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server
      parent = self()
      owner = spawn_link(fn -> forward_zeroconf_loop(parent, :b8_owner) end)

      # Register a service and a standalone record under owner.
      svc_task =
        Task.async(fn ->
          Zeroconf.register_service(zc,
            name: "RecoverableSvc",
            type: "_http._tcp",
            port: 4000,
            owner: owner
          )
        end)

      {:ok, svc_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 5, client_context: svc_ctx}, _} = Frame.decode_frame(svc_wire)

      {:ok, svc_ok} =
        Frame.encode_reply(
          {:reg_service_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 0,
             error: 0,
             name: "RecoverableSvc",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          svc_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, svc_ok)
      assert {:ok, svc_ref, %Service{}} = Task.await(svc_task, 2_000)

      rec_task =
        Task.async(fn ->
          Zeroconf.register_alias(zc, "recoverable.local", {10, 0, 9, 1},
            interface_index: 4,
            owner: owner
          )
        end)

      {:ok, rec_wire} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{op: 2, reg_index: rec_idx, client_context: rec_ctx}, _} =
        Frame.decode_frame(rec_wire)

      {:ok, rec_ok} =
        Frame.encode_reply(
          {:reg_record_reply, %{flags: 0, interface_index: 4, error: 0}},
          rec_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, rec_ok)
      assert {:ok, rec_ref} = Task.await(rec_task, 2_000)

      # Trigger async errors on both update_service_txt and update_record.
      assert :ok = Zeroconf.update_service_txt(zc, svc_ref, [{"ver", "bad"}])
      {:ok, txt_wire1} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 11, client_context: ^svc_ctx, reg_index: 0xFFFF_FFFF}, _} =
               Frame.decode_frame(txt_wire1)

      assert :ok = Zeroconf.update_record(zc, rec_ref, <<10, 0, 9, 2>>, ttl: 60)
      {:ok, upd_wire1} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 11, client_context: upd_ctx, reg_index: ^rec_idx}, _} =
               Frame.decode_frame(upd_wire1)

      {:ok, svc_err} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
          svc_ctx
        )

      {:ok, rec_err} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: -65_539}},
          upd_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, svc_err <> rec_err)

      assert_receive {:forwarded, :b8_owner,
                      {^svc_ref, {:error, %Error{reason: :daemon_error, detail: :bad_param}}}},
                     2_000

      assert_receive {:forwarded, :b8_owner,
                      {^rec_ref, {:error, %Error{reason: :daemon_error, detail: :no_memory}}}},
                     2_000

      # Both handles and the owner monitor remain active across all layers.
      zc_state = :sys.get_state(zc)
      srv_state = :sys.get_state(bonjour_server)
      assert Map.has_key?(zc_state.registry.refs, svc_ref)
      assert Map.has_key?(zc_state.registry.refs, rec_ref)
      assert map_size(zc_state.backend_state.handles) == 2
      assert map_size(srv_state.watchers) == 2
      assert map_size(srv_state.mux.operations) == 2
      assert owner_monitored?(zc, owner)

      # Both handles remain usable for subsequent updates.
      assert :ok = Zeroconf.update_service_txt(zc, svc_ref, [{"ver", "2"}])
      {:ok, txt_wire2} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 11, client_context: ^svc_ctx, reg_index: 0xFFFF_FFFF},
              {:update_record, %{rdata: <<5, "ver=2">>}}} = Frame.decode_frame(txt_wire2)

      assert :ok = Zeroconf.update_record(zc, rec_ref, <<10, 0, 9, 3>>, ttl: 120)
      {:ok, upd_wire2} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 11, client_context: ^upd_ctx, reg_index: ^rec_idx},
              {:update_record, %{rdata: <<10, 0, 9, 3>>, ttl: 120}}} =
               Frame.decode_frame(upd_wire2)

      # Both handles remain cleanly cancellable.
      assert :ok = Zeroconf.cancel(zc, svc_ref)
      {:ok, svc_cancel} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^svc_ctx}, :cancel} =
               Frame.decode_frame(svc_cancel)

      assert :ok = Zeroconf.cancel(zc, rec_ref)
      {:ok, rec_remove} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 3, reg_index: ^rec_idx}, {:remove_record, _}} =
               Frame.decode_frame(rec_remove)

      assert_all_layers_clean!(zc, bonjour_server, owner)
    end
  end

  describe "lazy discovery streams and into: pid opt-in (C19)" do
    defmodule BrowseCollector do
      @moduledoc false
      use GenServer

      def start_link(opts), do: GenServer.start_link(__MODULE__, opts)
      def events(pid), do: GenServer.call(pid, :events)
      def ref(pid), do: GenServer.call(pid, :ref)

      @impl true
      def init(opts) do
        zc = Keyword.fetch!(opts, :zc)
        type = Keyword.fetch!(opts, :type)
        parent = Keyword.fetch!(opts, :parent)
        {:ok, ref} = Zeroconf.browse_services(zc, type, domain: "local", into: self())
        {:ok, %{zc: zc, ref: ref, parent: parent, events: []}}
      end

      @impl true
      def handle_call(:events, _from, state) do
        {:reply, Enum.reverse(state.events), state}
      end

      def handle_call(:ref, _from, state) do
        {:reply, state.ref, state}
      end

      @impl true
      def handle_info({ref, event}, %{ref: ref} = state) do
        send(state.parent, {:collector_event, ref, event})
        {:noreply, %{state | events: [event | state.events]}}
      end
    end

    test "discovery streams are lazy and send zero wire frames until enumerated" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server

      svc_stream = Zeroconf.browse_services(zc, "_http._tcp", domain: "local")
      types_stream = Zeroconf.browse_service_types(zc, domain: "local")
      domains_stream = Zeroconf.browse_domains(zc, type: :browse)
      record_stream = Zeroconf.watch_record(zc, "box.local", :txt)

      for stream <- [svc_stream, types_stream, domains_stream, record_stream] do
        assert Enumerable.impl_for(stream) != nil
      end

      assert {:error, :timeout} = FakeTransport.peer_recv(transport, 1, 30)
      assert :sys.get_state(zc).backend_state.handles == %{}
      assert :sys.get_state(bonjour_server).mux.operations == %{}

      # Enumerating each stream opens its wire op and cancels cleanly after Enum.take(1).
      t_types = Task.async(fn -> Enum.take(types_stream, 1) end)
      {:ok, types_wire} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{op: 6, client_context: types_ctx}, {:browse, _}} =
        Frame.decode_frame(types_wire)

      {:ok, types_reply} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "_http",
             regtype: "_tcp.local.",
             domain: "."
           }},
          types_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, types_reply)
      assert [{:service_type_added, "_http._tcp", "local", 4}] == Task.await(t_types, 2_000)

      {:ok, types_cancel} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^types_ctx}, :cancel} =
               Frame.decode_frame(types_cancel)

      t_dom = Task.async(fn -> Enum.take(domains_stream, 1) end)
      {:ok, dom_wire} = FakeTransport.peer_recv(transport, 1)

      {:ok, %Header{op: 4, client_context: dom_ctx}, {:enumeration, _}} =
        Frame.decode_frame(dom_wire)

      {:ok, dom_reply} =
        Frame.encode_reply(
          {:enumeration_reply,
           %{flags: Frame.flag_add(), interface_index: 0, error: 0, domain: "local."}},
          dom_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, dom_reply)
      assert [{:domain_added, "local", 0}] == Task.await(t_dom, 2_000)

      {:ok, dom_cancel} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^dom_ctx}, :cancel} =
               Frame.decode_frame(dom_cancel)

      t_rec = Task.async(fn -> Enum.take(record_stream, 1) end)
      {:ok, rec_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 8, client_context: rec_ctx}, {:query, _}} = Frame.decode_frame(rec_wire)

      {:ok, rec_reply} =
        Frame.encode_reply(
          {:query_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "box.local.",
             rr_type: 16,
             rr_class: 1,
             rdata: <<3, "a=1">>,
             ttl: 120
           }},
          rec_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, rec_reply)

      assert [{:record_added, %Record{name: "box.local", type: :txt, rdata: <<3, "a=1">>}}] =
               Task.await(t_rec, 2_000)

      {:ok, rec_cancel} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^rec_ctx}, :cancel} =
               Frame.decode_frame(rec_cancel)
    end

    test "browse_services stream continues across batch boundaries without :all_for_now, cancels on Enum.take/2, and supports re-enumeration" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server

      stream = Zeroconf.browse_services(zc, "_http._tcp", domain: "local")
      assert {:error, :timeout} = FakeTransport.peer_recv(transport, 1, 30)

      # First enumeration: take 2 payloads across a MoreComing=0 batch boundary.
      t1 = Task.async(fn -> Enum.take(stream, 2) end)
      {:ok, wire1} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx1}, {:browse, _}} = Frame.decode_frame(wire1)

      {:ok, r1} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "First",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx1
        )

      {:ok, r2} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "Second",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx1
        )

      :ok = FakeTransport.peer_send(transport, 1, r1 <> r2)

      assert [
               {:service_added, %Instance{name: "First", type: "_http._tcp", domain: "local"}},
               {:service_added, %Instance{name: "Second", type: "_http._tcp", domain: "local"}}
             ] = Task.await(t1, 2_000)

      {:ok, cancel1} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx1}, :cancel} =
               Frame.decode_frame(cancel1)

      assert :sys.get_state(zc).backend_state.handles == %{}
      assert :sys.get_state(bonjour_server).mux.operations == %{}

      # Re-enumerating the same stream opens a fresh independent wire operation.
      t2 = Task.async(fn -> Enum.take(stream, 1) end)
      {:ok, wire2} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx2}, {:browse, _}} = Frame.decode_frame(wire2)
      assert ctx2 != ctx1

      {:ok, r3} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "Third",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx2
        )

      :ok = FakeTransport.peer_send(transport, 1, r3)

      assert [{:service_added, %Instance{name: "Third", type: "_http._tcp", domain: "local"}}] =
               Task.await(t2, 2_000)

      {:ok, cancel2} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx2}, :cancel} =
               Frame.decode_frame(cancel2)

      assert :sys.get_state(zc).backend_state.handles == %{}
      assert :sys.get_state(bonjour_server).mux.operations == %{}
    end

    test "daemon async_error during stream enumeration raises %Zeroconf.Error{} and cleans up" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server

      stream = Zeroconf.browse_services(zc, "_http._tcp", domain: "bad..domain")

      task =
        Task.async(fn ->
          try do
            Enum.take(stream, 1)
            :unexpected_ok
          rescue
            e in Error -> {:raised, e}
          end
        end)

      {:ok, wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx}, _} = Frame.decode_frame(wire)

      {:ok, err_wire} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, err_wire)

      {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx}, :cancel} =
               Frame.decode_frame(cancel_wire)

      assert {:raised, %Error{reason: :daemon_error, detail: :bad_param}} =
               Task.await(task, 2_000)

      assert :sys.get_state(zc).backend_state.handles == %{}
      assert :sys.get_state(bonjour_server).mux.operations == %{}
    end

    @tag capture_log: true
    test "daemon disconnect during stream enumeration raises %Zeroconf.Error{reason: :disconnected}" do
      Process.flag(:trap_exit, true)
      {zc, transport} = start_zeroconf_bonjour()
      zc_mon = Process.monitor(zc)

      stream = Zeroconf.browse_services(zc, "_http._tcp", domain: "local")

      task =
        Task.async(fn ->
          try do
            Enum.take(stream, 3)
            :unexpected_ok
          rescue
            e in Error -> {:raised, e}
          end
        end)

      {:ok, wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx}, _} = Frame.decode_frame(wire)

      {:ok, reply} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Bitwise.bor(Frame.flag_add(), Frame.flag_more_coming()),
             interface_index: 4,
             error: 0,
             name: "BeforeDrop",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, reply)
      :ok = FakeTransport.peer_close(transport, 1)

      assert {:raised, %Error{reason: :disconnected}} = Task.await(task, 2_000)
      assert_receive {:DOWN, ^zc_mon, :process, ^zc, {:disconnected, :closed}}, 2_000
    end

    test "into: pid subscribes immediately with caller != pid, cleans up on recipient death, and works in a GenServer" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server
      parent = self()

      # 1. caller != pid recipient ownership and death cleanup on wire.
      recipient = spawn(fn -> forward_zeroconf_loop(parent, :recipient) end)

      assert {:ok, ref} =
               Zeroconf.browse_services(zc, "_http._tcp", domain: "local", into: recipient)

      {:ok, wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx}, _} = Frame.decode_frame(wire)

      assert owner_monitored?(zc, recipient)
      refute owner_monitored?(zc, self())

      {:ok, reply} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "ToRecipient",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, reply)

      assert_receive {:forwarded, :recipient,
                      {^ref, {:service_added, %Instance{name: "ToRecipient"}}}},
                     2_000

      refute_receive {:forwarded, :recipient, {^ref, _}}, 30
      refute_receive {^ref, _}, 0

      Process.exit(recipient, :kill)
      {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx}, :cancel} =
               Frame.decode_frame(cancel_wire)

      assert_all_layers_clean!(zc, bonjour_server, recipient)

      # 2. GenServer usage with into: self() receives events via handle_info and cleans up on stop.
      {:ok, collector} = BrowseCollector.start_link(zc: zc, type: "_ssh._tcp", parent: parent)
      gs_ref = BrowseCollector.ref(collector)
      {:ok, gs_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: gs_ctx}, _} = Frame.decode_frame(gs_wire)

      {:ok, gs_reply} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "FromGenServer",
             regtype: "_ssh._tcp.",
             domain: "local."
           }},
          gs_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, gs_reply)

      assert_receive {:collector_event, ^gs_ref,
                      {:service_added, %Instance{name: "FromGenServer"}}},
                     2_000

      refute_receive {:collector_event, ^gs_ref, _}, 30

      assert [
               {:service_added, %Instance{name: "FromGenServer", type: "_ssh._tcp"}}
             ] = BrowseCollector.events(collector)

      :ok = GenServer.stop(collector)
      {:ok, gs_cancel} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^gs_ctx}, :cancel} =
               Frame.decode_frame(gs_cancel)

      assert_all_layers_clean!(zc, bonjour_server, collector)
    end

    test "rejects :owner on discovery without sending wire frames while keeping :owner on publishing" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server
      parent = self()

      # Stream mode raises %Error{reason: :invalid_option, detail: {:unknown_option, :owner}}.
      for fun <- [
            fn -> Zeroconf.browse_services(zc, "_http._tcp", owner: self()) end,
            fn -> Zeroconf.browse_service_types(zc, owner: self()) end,
            fn -> Zeroconf.browse_domains(zc, owner: self()) end,
            fn -> Zeroconf.watch_record(zc, "box.local", :txt, owner: self()) end
          ] do
        err = assert_raise Error, fun
        assert err.reason == :invalid_option
        assert err.detail == {:unknown_option, :owner}
      end

      # Message mode (with into: pid) returns an :invalid_option error tuple.
      assert {:error, %Error{reason: :invalid_option, detail: {:unknown_option, :owner}}} =
               Zeroconf.browse_services(zc, "_http._tcp", into: self(), owner: self())

      assert {:error, %Error{reason: :invalid_option, detail: {:unknown_option, :owner}}} =
               Zeroconf.browse_service_types(zc, into: self(), owner: self())

      assert {:error, %Error{reason: :invalid_option, detail: {:unknown_option, :owner}}} =
               Zeroconf.browse_domains(zc, into: self(), owner: self())

      assert {:error, %Error{reason: :invalid_option, detail: {:unknown_option, :owner}}} =
               Zeroconf.watch_record(zc, "box.local", :txt, into: self(), owner: self())

      assert {:error, :timeout} = FakeTransport.peer_recv(transport, 1, 30)

      # Publishing still accepts :owner and monitors that owner process.
      pub_owner = spawn(fn -> forward_zeroconf_loop(parent, :pub_owner) end)

      reg_task =
        Task.async(fn ->
          Zeroconf.register_service(zc,
            name: "PubOwner",
            type: "_http._tcp",
            port: 4000,
            owner: pub_owner
          )
        end)

      {:ok, reg_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 5, client_context: reg_ctx}, _} = Frame.decode_frame(reg_wire)

      {:ok, reg_reply} =
        Frame.encode_reply(
          {:reg_service_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 0,
             error: 0,
             name: "PubOwner",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          reg_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, reg_reply)
      assert {:ok, _reg_ref, %Service{name: "PubOwner"}} = Task.await(reg_task, 2_000)
      assert owner_monitored?(zc, pub_owner)

      Process.exit(pub_owner, :kill)
      {:ok, reg_cancel} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^reg_ctx}, :cancel} =
               Frame.decode_frame(reg_cancel)

      assert_all_layers_clean!(zc, bonjour_server, pub_owner)
    end
  end

  describe "bounded continuous discovery timeouts and batch-marker removal (C21)" do
    test "supports timeout: 0, finite timeout, and timeout: :infinity across continuous discovery streams" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server

      # 1. timeout: 0 yields [] immediately without sending any wire frames.
      zero_streams = [
        Zeroconf.browse_services(zc, "_http._tcp", domain: "local", timeout: 0),
        Zeroconf.browse_service_types(zc, domain: "local", timeout: 0),
        Zeroconf.browse_domains(zc, type: :browse, timeout: 0),
        Zeroconf.watch_record(zc, "box.local", :txt, timeout: 0)
      ]

      for stream <- zero_streams do
        assert [] == Enum.to_list(stream)
      end

      assert {:error, :timeout} = FakeTransport.peer_recv(transport, 1, 30)
      assert :sys.get_state(zc).backend_state.handles == %{}
      assert :sys.get_state(bonjour_server).mux.operations == %{}

      # 2. Finite timeout delivers pre-expiry events, ends normally without sentinel, and cancels wire op.
      finite_cases = [
        {
          fn -> Zeroconf.browse_services(zc, "_http._tcp", domain: "local", timeout: 80) end,
          6,
          fn ctx ->
            Frame.encode_reply(
              {:browse_reply,
               %{
                 flags: Frame.flag_add(),
                 interface_index: 4,
                 error: 0,
                 name: "BoundedWeb",
                 regtype: "_http._tcp.",
                 domain: "local."
               }},
              ctx
            )
          end,
          {:service_added,
           %Instance{
             name: "BoundedWeb",
             type: "_http._tcp",
             domain: "local",
             interface_index: 4
           }}
        },
        {
          fn -> Zeroconf.browse_service_types(zc, domain: "local", timeout: 80) end,
          6,
          fn ctx ->
            Frame.encode_reply(
              {:browse_reply,
               %{
                 flags: Frame.flag_add(),
                 interface_index: 4,
                 error: 0,
                 name: "_http",
                 regtype: "_tcp.local.",
                 domain: "."
               }},
              ctx
            )
          end,
          {:service_type_added, "_http._tcp", "local", 4}
        },
        {
          fn -> Zeroconf.browse_domains(zc, type: :browse, timeout: 80) end,
          4,
          fn ctx ->
            Frame.encode_reply(
              {:enumeration_reply,
               %{flags: Frame.flag_add(), interface_index: 0, error: 0, domain: "local."}},
              ctx
            )
          end,
          {:domain_added, "local", 0}
        },
        {
          fn -> Zeroconf.watch_record(zc, "box.local", :txt, timeout: 80) end,
          8,
          fn ctx ->
            Frame.encode_reply(
              {:query_reply,
               %{
                 flags: Frame.flag_add(),
                 interface_index: 4,
                 error: 0,
                 name: "box.local.",
                 rr_type: 16,
                 rr_class: 1,
                 rdata: <<3, "k=v">>,
                 ttl: 120
               }},
              ctx
            )
          end,
          {:record_added,
           %Record{
             name: "box.local",
             type: :txt,
             class: :in,
             rdata: <<3, "k=v">>,
             ttl: 120,
             interface_index: 4
           }}
        }
      ]

      for {stream_fun, expected_op, reply_builder, expected_event} <- finite_cases do
        task = Task.async(fn -> Enum.to_list(stream_fun.()) end)

        {:ok, open_wire} = FakeTransport.peer_recv(transport, 1)
        {:ok, %Header{op: ^expected_op, client_context: ctx}, _} = Frame.decode_frame(open_wire)

        {:ok, reply_wire} = reply_builder.(ctx)
        :ok = FakeTransport.peer_send(transport, 1, reply_wire)

        assert [^expected_event] = Task.await(task, 2_000)

        {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

        assert {:ok, %Header{op: 63, client_context: ^ctx}, :cancel} =
                 Frame.decode_frame(cancel_wire)

        assert :sys.get_state(zc).backend_state.handles == %{}
        assert :sys.get_state(bonjour_server).mux.operations == %{}
      end

      # 3. timeout: :infinity stays open past a quiet window until consumer halts.
      inf_task =
        Task.async(fn ->
          zc
          |> Zeroconf.browse_services("_http._tcp", domain: "local", timeout: :infinity)
          |> Enum.take(1)
        end)

      {:ok, inf_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: inf_ctx}, {:browse, _}} = Frame.decode_frame(inf_wire)

      Process.sleep(60)
      assert {:error, :timeout} = FakeTransport.peer_recv(transport, 1, 20)

      {:ok, late_reply} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "InfiniteWeb",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          inf_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, late_reply)
      assert [{:service_added, %Instance{name: "InfiniteWeb"}}] = Task.await(inf_task, 2_000)

      {:ok, inf_cancel} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^inf_ctx}, :cancel} =
               Frame.decode_frame(inf_cancel)

      assert :sys.get_state(zc).backend_state.handles == %{}
      assert :sys.get_state(bonjour_server).mux.operations == %{}
    end

    test "supports timeout: 0, finite timeout, and timeout: :infinity in into: pid mode across all discovery functions" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server

      # 1. timeout: 0 fails immediately with :timeout and sends no wire frames.
      assert {:error, %Error{reason: :timeout, detail: :browse_services}} =
               Zeroconf.browse_services(zc, "_http._tcp", into: self(), timeout: 0)

      assert {:error, %Error{reason: :timeout, detail: :browse_service_types}} =
               Zeroconf.browse_service_types(zc, into: self(), timeout: 0)

      assert {:error, %Error{reason: :timeout, detail: :browse_domains}} =
               Zeroconf.browse_domains(zc, into: self(), timeout: 0)

      assert {:error, %Error{reason: :timeout, detail: :watch_record}} =
               Zeroconf.watch_record(zc, "box.local", :txt, into: self(), timeout: 0)

      assert {:error, :timeout} = FakeTransport.peer_recv(transport, 1, 30)
      assert_all_layers_clean!(zc, bonjour_server, self())

      # 2. Finite timeout delivers pre-expiry events, then emits one {ref, :timeout} and cancels wire op.
      into_cases = [
        {
          fn -> Zeroconf.browse_services(zc, "_http._tcp", into: self(), timeout: 80) end,
          6,
          fn ctx ->
            Frame.encode_reply(
              {:browse_reply,
               %{
                 flags: Frame.flag_add(),
                 interface_index: 4,
                 error: 0,
                 name: "MsgWeb",
                 regtype: "_http._tcp.",
                 domain: "local."
               }},
              ctx
            )
          end,
          {:service_added,
           %Instance{name: "MsgWeb", type: "_http._tcp", domain: "local", interface_index: 4}}
        },
        {
          fn -> Zeroconf.browse_service_types(zc, into: self(), timeout: 80) end,
          6,
          fn ctx ->
            Frame.encode_reply(
              {:browse_reply,
               %{
                 flags: Frame.flag_add(),
                 interface_index: 4,
                 error: 0,
                 name: "_ssh",
                 regtype: "_tcp.local.",
                 domain: "."
               }},
              ctx
            )
          end,
          {:service_type_added, "_ssh._tcp", "local", 4}
        },
        {
          fn -> Zeroconf.browse_domains(zc, into: self(), timeout: 80) end,
          4,
          fn ctx ->
            Frame.encode_reply(
              {:enumeration_reply,
               %{flags: Frame.flag_add(), interface_index: 0, error: 0, domain: "local."}},
              ctx
            )
          end,
          {:domain_added, "local", 0}
        },
        {
          fn -> Zeroconf.watch_record(zc, "box.local", :txt, into: self(), timeout: 80) end,
          8,
          fn ctx ->
            Frame.encode_reply(
              {:query_reply,
               %{
                 flags: Frame.flag_add(),
                 interface_index: 4,
                 error: 0,
                 name: "box.local.",
                 rr_type: 16,
                 rr_class: 1,
                 rdata: <<3, "a=1">>,
                 ttl: 120
               }},
              ctx
            )
          end,
          {:record_added,
           %Record{
             name: "box.local",
             type: :txt,
             class: :in,
             rdata: <<3, "a=1">>,
             ttl: 120,
             interface_index: 4
           }}
        }
      ]

      for {open_fun, expected_op, reply_builder, expected_event} <- into_cases do
        assert {:ok, ref} = open_fun.()
        {:ok, open_wire} = FakeTransport.peer_recv(transport, 1)
        {:ok, %Header{op: ^expected_op, client_context: ctx}, _} = Frame.decode_frame(open_wire)

        {:ok, reply_wire} = reply_builder.(ctx)
        :ok = FakeTransport.peer_send(transport, 1, reply_wire)

        assert_receive {^ref, ^expected_event}, 2_000
        assert_receive {^ref, :timeout}, 2_000

        {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

        assert {:ok, %Header{op: 63, client_context: ^ctx}, :cancel} =
                 Frame.decode_frame(cancel_wire)

        assert {:error, :not_found} = Zeroconf.cancel(zc, ref)
        refute_receive {^ref, _}, 40
        assert_all_layers_clean!(zc, bonjour_server, self())
      end

      # 3. timeout: :infinity does not expire on its own and remains active until cancel/2.
      assert {:ok, inf_ref} =
               Zeroconf.browse_services(zc, "_http._tcp", into: self(), timeout: :infinity)

      {:ok, inf_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: inf_ctx}, {:browse, _}} = Frame.decode_frame(inf_wire)

      refute_receive {^inf_ref, :timeout}, 60
      assert :ok = Zeroconf.cancel(zc, inf_ref)

      {:ok, inf_cancel} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^inf_ctx}, :cancel} =
               Frame.decode_frame(inf_cancel)

      assert_all_layers_clean!(zc, bonjour_server, self())
    end

    test "multi-batch replies omit :all_for_now and :done on continuous discovery while preserving internal markers for finite queries" do
      {zc, transport} = start_zeroconf_bonjour()

      # 1. Multi-batch browse_services in stream mode (MoreComing clear between batches).
      browse_task =
        Task.async(fn ->
          zc
          |> Zeroconf.browse_services("_http._tcp", domain: "local", timeout: 120)
          |> Enum.to_list()
        end)

      {:ok, browse_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: b_ctx}, _} = Frame.decode_frame(browse_wire)

      {:ok, b1} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Bitwise.bor(Frame.flag_add(), Frame.flag_more_coming()),
             interface_index: 4,
             error: 0,
             name: "Batch1A",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          b_ctx
        )

      {:ok, b2} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "Batch1B",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          b_ctx
        )

      {:ok, b3} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "Batch2A",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          b_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, b1 <> b2)
      Process.sleep(20)
      :ok = FakeTransport.peer_send(transport, 1, b3)

      browse_events = Task.await(browse_task, 2_000)

      assert [
               {:service_added, %Instance{name: "Batch1A"}},
               {:service_added, %Instance{name: "Batch1B"}},
               {:service_added, %Instance{name: "Batch2A"}}
             ] = browse_events

      refute :all_for_now in browse_events
      refute :done in browse_events
      {:ok, _cancel} = FakeTransport.peer_recv(transport, 1)

      # 2. Multi-batch watch_record in into: pid mode: backend still emits :all_for_now internally,
      #    but public continuous watch_record suppresses it and keeps delivering later batches.
      assert {:ok, w_ref} = Zeroconf.watch_record(zc, "multi.local", :txt, into: self())
      {:ok, w_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 8, client_context: w_ctx}, _} = Frame.decode_frame(w_wire)

      {:ok, q1} =
        Frame.encode_reply(
          {:query_reply,
           %{
             flags: Bitwise.bor(Frame.flag_add(), Frame.flag_more_coming()),
             interface_index: 4,
             error: 0,
             name: "multi.local.",
             rr_type: 16,
             rr_class: 1,
             rdata: <<3, "v=1">>,
             ttl: 120
           }},
          w_ctx
        )

      {:ok, q2} =
        Frame.encode_reply(
          {:query_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "multi.local.",
             rr_type: 16,
             rr_class: 1,
             rdata: <<3, "v=2">>,
             ttl: 120
           }},
          w_ctx
        )

      {:ok, q3} =
        Frame.encode_reply(
          {:query_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "multi.local.",
             rr_type: 16,
             rr_class: 1,
             rdata: <<3, "v=3">>,
             ttl: 120
           }},
          w_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, q1 <> q2)
      assert_receive {^w_ref, {:record_added, %Record{rdata: <<3, "v=1">>}}}, 2_000
      assert_receive {^w_ref, {:record_added, %Record{rdata: <<3, "v=2">>}}}, 2_000
      refute_receive {^w_ref, :all_for_now}, 30
      refute_receive {^w_ref, :done}, 0

      :ok = FakeTransport.peer_send(transport, 1, q3)
      assert_receive {^w_ref, {:record_added, %Record{rdata: <<3, "v=3">>}}}, 2_000
      refute_receive {^w_ref, _}, 30

      assert :ok = Zeroconf.cancel(zc, w_ref)
      {:ok, _w_cancel} = FakeTransport.peer_recv(transport, 1)

      # 3. Internal backend :all_for_now emission remains intact for :watch_record and :watch_host.
      fake_handle = make_ref()
      watch_rec_state = %Zeroconf.Bonjour{handles: %{fake_handle => :watch_record}}

      {:ok, rec_events, _} =
        Zeroconf.Bonjour.handle_info(
          {:bonjour, fake_handle,
           {:query_reply,
            %{
              flags: Frame.flag_add(),
              interface_index: 4,
              error: 0,
              name: "finite.local.",
              rr_type: 16,
              rr_class: 1,
              rdata: <<3, "a=1">>,
              ttl: 120
            }}},
          watch_rec_state
        )

      assert [
               {:event, ^fake_handle, {:record_added, %Record{}}},
               {:event, ^fake_handle, :all_for_now}
             ] =
               rec_events

      watch_host_state = %Zeroconf.Bonjour{handles: %{fake_handle => {:watch_host, :any}}}

      {:ok, host_events, _} =
        Zeroconf.Bonjour.handle_info(
          {:bonjour, fake_handle,
           {:addrinfo,
            %{
              flags: Frame.flag_add(),
              interface_index: 4,
              error: 0,
              hostname: "host.local.",
              address: {192, 168, 1, 10},
              ttl: 120
            }}},
          watch_host_state
        )

      assert [
               {:event, ^fake_handle, {:address_added, {192, 168, 1, 10}, 4}},
               {:event, ^fake_handle, :all_for_now}
             ] = host_events
    end

    test "slow or paused stream consumer releases Bonjour wire watch promptly on finite deadline expiry" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server
      parent = self()

      task =
        Task.async(fn ->
          zc
          |> Zeroconf.browse_services("_http._tcp", domain: "local", timeout: 100)
          |> Stream.each(fn event ->
            send(parent, {:consumed, event})
            # Stay paused well past the 100 ms deadline before pulling again.
            receive do
              :resume_consumer -> :ok
            end
          end)
          |> Enum.to_list()
        end)

      {:ok, open_wire} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx}, {:browse, _}} = Frame.decode_frame(open_wire)

      {:ok, r1} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "EarlyService",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, r1)
      assert_receive {:consumed, {:service_added, %Instance{name: "EarlyService"}}}, 2_000

      # While the consumer is still paused, the wire watch cancels promptly at the 100 ms deadline.
      {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1, 400)

      assert {:ok, %Header{op: 63, client_context: ^ctx}, :cancel} =
               Frame.decode_frame(cancel_wire)

      assert :sys.get_state(zc).backend_state.handles == %{}
      assert :sys.get_state(bonjour_server).mux.operations == %{}

      send(task.pid, :resume_consumer)
      assert [{:service_added, %Instance{name: "EarlyService"}}] = Task.await(task, 2_000)
    end

    test "open_watch propagates finite setup deadline to Bonjour.Server when backend server is stalled" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server

      :sys.suspend(bonjour_server)

      try do
        t0 = System.monotonic_time(:millisecond)

        assert {:error, %Error{reason: :timeout, detail: :browse_services}} =
                 Zeroconf.browse_services(zc, "_http._tcp", into: self(), timeout: 80)

        elapsed_into = System.monotonic_time(:millisecond) - t0
        assert elapsed_into < 500

        t1 = System.monotonic_time(:millisecond)

        assert [] ==
                 zc
                 |> Zeroconf.watch_record("stalled.local", :txt, timeout: 80)
                 |> Enum.to_list()

        elapsed_stream = System.monotonic_time(:millisecond) - t1
        assert elapsed_stream < 500
      after
        :sys.resume(bonjour_server)
      end

      # Drain any open+cancel pairs flushed after resume and verify no watch leaks.
      drain_peer_frames(transport)
      assert :sys.get_state(zc).backend_state.handles == %{}
      assert :sys.get_state(bonjour_server).mux.operations == %{}
      assert :sys.get_state(bonjour_server).watchers == %{}
    end

    test "explicit cancel, owner death, and terminal error prevent any later {ref, :timeout}" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server
      parent = self()

      # 1. Explicit cancel/2 suppresses timer.
      assert {:ok, cancel_ref} =
               Zeroconf.browse_services(zc, "_http._tcp", into: self(), timeout: 80)

      {:ok, wire1} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx1}, _} = Frame.decode_frame(wire1)

      assert :ok = Zeroconf.cancel(zc, cancel_ref)
      {:ok, c1} = FakeTransport.peer_recv(transport, 1)
      assert {:ok, %Header{op: 63, client_context: ^ctx1}, :cancel} = Frame.decode_frame(c1)

      # 2. Owner death suppresses timer.
      owner = spawn(fn -> forward_zeroconf_loop(parent, :dying_owner) end)

      assert {:ok, death_ref} =
               Zeroconf.browse_services(zc, "_ssh._tcp", into: owner, timeout: 80)

      {:ok, wire2} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx2}, _} = Frame.decode_frame(wire2)

      Process.exit(owner, :kill)
      {:ok, c2} = FakeTransport.peer_recv(transport, 1)
      assert {:ok, %Header{op: 63, client_context: ^ctx2}, :cancel} = Frame.decode_frame(c2)

      # 3. Terminal daemon error suppresses timer.
      assert {:ok, err_ref} =
               Zeroconf.browse_services(zc, "_http._tcp",
                 domain: "bad..domain",
                 into: self(),
                 timeout: 80
               )

      {:ok, wire3} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx3}, _} = Frame.decode_frame(wire3)

      {:ok, err_wire} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}},
          ctx3
        )

      :ok = FakeTransport.peer_send(transport, 1, err_wire)

      assert_receive {^err_ref, {:error, %Error{reason: :daemon_error, detail: :bad_param}}},
                     2_000

      {:ok, c3} = FakeTransport.peer_recv(transport, 1)
      assert {:ok, %Header{op: 63, client_context: ^ctx3}, :cancel} = Frame.decode_frame(c3)

      # Wait past all three 80 ms deadlines and confirm zero :timeout messages ever arrive.
      Process.sleep(130)
      refute_receive {^cancel_ref, :timeout}, 0
      refute_receive {:forwarded, :dying_owner, {^death_ref, :timeout}}, 0
      refute_receive {^err_ref, :timeout}, 0
      assert_all_layers_clean!(zc, bonjour_server, self())
    end

    test "independent refs with different deadlines in one process expire independently" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server

      assert {:ok, ref_short} =
               Zeroconf.browse_services(zc, "_http._tcp", into: self(), timeout: 80)

      {:ok, w1} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx_short}, _} = Frame.decode_frame(w1)

      assert {:ok, ref_long} =
               Zeroconf.browse_services(zc, "_ssh._tcp", into: self(), timeout: 240)

      {:ok, w2} = FakeTransport.peer_recv(transport, 1)
      {:ok, %Header{op: 6, client_context: ctx_long}, _} = Frame.decode_frame(w2)

      # Earlier deadline fires first and cancels only ctx_short.
      assert_receive {^ref_short, :timeout}, 2_000
      {:ok, cancel_short} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx_short}, :cancel} =
               Frame.decode_frame(cancel_short)

      refute_receive {^ref_long, :timeout}, 0
      assert owner_monitored?(zc, self())

      # Longer-lived ref still receives events after the shorter ref has expired.
      {:ok, ssh_reply} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "LongLived",
             regtype: "_ssh._tcp.",
             domain: "local."
           }},
          ctx_long
        )

      :ok = FakeTransport.peer_send(transport, 1, ssh_reply)
      assert_receive {^ref_long, {:service_added, %Instance{name: "LongLived"}}}, 2_000

      # Longer deadline then expires cleanly on its own.
      assert_receive {^ref_long, :timeout}, 2_000
      {:ok, cancel_long} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx_long}, :cancel} =
               Frame.decode_frame(cancel_long)

      assert {:error, :not_found} = Zeroconf.cancel(zc, ref_short)
      assert {:error, :not_found} = Zeroconf.cancel(zc, ref_long)
      refute_receive {^ref_short, _}, 40
      refute_receive {^ref_long, _}, 0
      assert_all_layers_clean!(zc, bonjour_server, self())
    end
  end

  describe "portable subtype browsing (C12)" do
    test "encodes Bonjour regtype with ,subtype in into: pid mode, normalizes Instance.type, and supports resolve_service + cancel" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server

      # Without :subtype, regtype omits any comma suffix.
      assert {:ok, plain_ref} =
               Zeroconf.browse_services(zc, "_zctest._tcp.", domain: "local", into: self())

      {:ok, plain_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 6, client_context: plain_ctx},
              {:browse, %{regtype: "_zctest._tcp", domain: "local"}}} =
               Frame.decode_frame(plain_wire)

      assert :ok = Zeroconf.cancel(zc, plain_ref)
      {:ok, plain_cancel} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^plain_ctx}, :cancel} =
               Frame.decode_frame(plain_cancel)

      # With :subtype (and trailing dot on base type), regtype encodes as "<base>,<subtype>".
      assert {:ok, ref} =
               Zeroconf.browse_services(zc, "_zctest._tcp.",
                 subtype: "_admin",
                 domain: "local",
                 into: self()
               )

      {:ok, wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 6, client_context: ctx},
              {:browse, %{regtype: "_zctest._tcp,_admin", domain: "local"}}} =
               Frame.decode_frame(wire)

      # Reply carrying canonical base regtype with trailing dot normalizes to "_zctest._tcp".
      {:ok, reply1} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "Admin Svc",
             regtype: "_zctest._tcp.",
             domain: "local."
           }},
          ctx
        )

      # Defensively strips ",_subtype" if echoed in browse_reply.regtype.
      {:ok, reply2} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "Echoed Svc",
             regtype: "_zctest._tcp,_admin",
             domain: "local."
           }},
          ctx
        )

      {:ok, reply3} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: 0,
             interface_index: 4,
             error: 0,
             name: "Echoed Dot Svc",
             regtype: "_zctest._tcp.,_admin",
             domain: "local."
           }},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, reply1 <> reply2 <> reply3)

      assert_receive {^ref,
                      {:service_added,
                       %Instance{
                         name: "Admin Svc",
                         type: "_zctest._tcp",
                         domain: "local",
                         interface_index: 4
                       } = inst1}},
                     2_000

      assert_receive {^ref,
                      {:service_added,
                       %Instance{
                         name: "Echoed Svc",
                         type: "_zctest._tcp",
                         domain: "local",
                         interface_index: 4
                       }}},
                     2_000

      assert_receive {^ref,
                      {:service_removed,
                       %Instance{
                         name: "Echoed Dot Svc",
                         type: "_zctest._tcp",
                         domain: "local",
                         interface_index: 4
                       }}},
                     2_000

      # Returned Instance works directly with Zeroconf.resolve_service/3 using base regtype.
      resolve_task =
        Task.async(fn ->
          Zeroconf.resolve_service(zc, inst1, timeout: 2_000)
        end)

      {:ok, res_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 7, client_context: res_ctx},
              {:resolve,
               %{
                 name: "Admin Svc",
                 regtype: "_zctest._tcp",
                 domain: "local",
                 interface_index: 4
               }}} = Frame.decode_frame(res_wire)

      {:ok, res_reply} =
        Frame.encode_reply(
          {:resolve_reply,
           %{
             flags: 0,
             interface_index: 4,
             error: 0,
             fullname: "Admin\\032Svc._zctest._tcp.local.",
             target: "admin-host.local.",
             port: 41_900,
             txt_record: <<6, "role=a">>
           }},
          res_ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, res_reply)

      {:ok, res_cancel} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^res_ctx}, :cancel} =
               Frame.decode_frame(res_cancel)

      assert {:ok,
              %Service{
                name: "Admin Svc",
                type: "_zctest._tcp",
                domain: "local",
                host: "admin-host.local",
                port: 41_900,
                txt: [{"role", "a"}]
              }} = Task.await(resolve_task, 2_000)

      assert :ok = Zeroconf.cancel(zc, ref)
      {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx}, :cancel} =
               Frame.decode_frame(cancel_wire)

      assert {:error, :not_found} = Zeroconf.cancel(zc, ref)
      assert_all_layers_clean!(zc, bonjour_server, self())
    end

    test "supports portable :subtype in default lazy stream mode" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server

      stream = Zeroconf.browse_services(zc, "_zctest._tcp", subtype: "_admin", domain: "local")
      assert Enumerable.impl_for(stream) != nil
      # Lazy stream sends no wire frame before enumeration begins.
      assert {:error, :timeout} = FakeTransport.peer_recv(transport, 1, 30)

      task = Task.async(fn -> Enum.take(stream, 2) end)

      {:ok, wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 6, client_context: ctx},
              {:browse, %{regtype: "_zctest._tcp,_admin", domain: "local"}}} =
               Frame.decode_frame(wire)

      {:ok, add1} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "Stream Admin 1",
             regtype: "_zctest._tcp.",
             domain: "local."
           }},
          ctx
        )

      {:ok, add2} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "Stream Admin 2",
             regtype: "_zctest._tcp,_admin",
             domain: "local."
           }},
          ctx
        )

      :ok = FakeTransport.peer_send(transport, 1, add1 <> add2)

      assert [
               {:service_added,
                %Instance{name: "Stream Admin 1", type: "_zctest._tcp", domain: "local"}},
               {:service_added,
                %Instance{name: "Stream Admin 2", type: "_zctest._tcp", domain: "local"}}
             ] = Task.await(task, 2_000)

      {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx}, :cancel} =
               Frame.decode_frame(cancel_wire)

      assert_all_layers_clean!(zc, bonjour_server, self())
    end

    test "isolates subtype-filtered browser from unfiltered and other-subtype siblings in into: pid mode" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server

      assert {:ok, admin_ref} =
               Zeroconf.browse_services(zc, "_zctest._tcp",
                 subtype: "_admin",
                 domain: "local",
                 into: self()
               )

      {:ok, admin_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 6, client_context: ctx_admin},
              {:browse, %{regtype: "_zctest._tcp,_admin", domain: "local"}}} =
               Frame.decode_frame(admin_wire)

      assert {:ok, other_ref} =
               Zeroconf.browse_services(zc, "_zctest._tcp",
                 subtype: "_other",
                 domain: "local",
                 into: self()
               )

      {:ok, other_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 6, client_context: ctx_other},
              {:browse, %{regtype: "_zctest._tcp,_other", domain: "local"}}} =
               Frame.decode_frame(other_wire)

      assert {:ok, all_ref} =
               Zeroconf.browse_services(zc, "_zctest._tcp", domain: "local", into: self())

      {:ok, all_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 6, client_context: ctx_all},
              {:browse, %{regtype: "_zctest._tcp", domain: "local"}}} =
               Frame.decode_frame(all_wire)

      assert MapSet.size(MapSet.new([ctx_admin, ctx_other, ctx_all])) == 3

      encode_add = fn name, ctx ->
        {:ok, frame} =
          Frame.encode_reply(
            {:browse_reply,
             %{
               flags: Frame.flag_add(),
               interface_index: 4,
               error: 0,
               name: name,
               regtype: "_zctest._tcp.",
               domain: "local."
             }},
            ctx
          )

        frame
      end

      payload =
        encode_add.("Admin Svc", ctx_admin) <>
          encode_add.("Admin Svc", ctx_all) <>
          encode_add.("Plain Svc", ctx_all) <>
          encode_add.("Other Svc", ctx_other) <>
          encode_add.("Other Svc", ctx_all)

      :ok = FakeTransport.peer_send(transport, 1, payload)

      assert_receive {^admin_ref,
                      {:service_added,
                       %Instance{
                         name: "Admin Svc",
                         type: "_zctest._tcp",
                         domain: "local",
                         interface_index: 4
                       }}},
                     2_000

      assert_receive {^other_ref,
                      {:service_added,
                       %Instance{
                         name: "Other Svc",
                         type: "_zctest._tcp",
                         domain: "local",
                         interface_index: 4
                       }}},
                     2_000

      assert_receive {^all_ref,
                      {:service_added,
                       %Instance{name: "Admin Svc", type: "_zctest._tcp", domain: "local"}}},
                     2_000

      assert_receive {^all_ref,
                      {:service_added,
                       %Instance{name: "Plain Svc", type: "_zctest._tcp", domain: "local"}}},
                     2_000

      assert_receive {^all_ref,
                      {:service_added,
                       %Instance{name: "Other Svc", type: "_zctest._tcp", domain: "local"}}},
                     2_000

      refute_receive {^admin_ref, _}, 40
      refute_receive {^other_ref, _}, 0
      refute_receive {^all_ref, _}, 0

      assert :ok = Zeroconf.cancel(zc, admin_ref)
      assert :ok = Zeroconf.cancel(zc, other_ref)
      assert :ok = Zeroconf.cancel(zc, all_ref)

      cancelled_contexts =
        for _ <- 1..3 do
          {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

          assert {:ok, %Header{op: 63, client_context: c_ctx}, :cancel} =
                   Frame.decode_frame(cancel_wire)

          c_ctx
        end

      assert MapSet.new(cancelled_contexts) == MapSet.new([ctx_admin, ctx_other, ctx_all])
      assert_all_layers_clean!(zc, bonjour_server, self())
    end

    test "isolates subtype-filtered browser from unfiltered and other-subtype siblings in lazy stream mode" do
      {zc, transport} = start_zeroconf_bonjour()
      bonjour_server = :sys.get_state(zc).backend_state.server

      admin_stream =
        Zeroconf.browse_services(zc, "_zctest._tcp",
          subtype: "_admin",
          domain: "local",
          timeout: 300
        )

      other_stream =
        Zeroconf.browse_services(zc, "_zctest._tcp",
          subtype: "_other",
          domain: "local",
          timeout: 300
        )

      all_stream = Zeroconf.browse_services(zc, "_zctest._tcp", domain: "local", timeout: 300)

      admin_task = Task.async(fn -> Enum.to_list(admin_stream) end)
      {:ok, admin_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 6, client_context: ctx_admin},
              {:browse, %{regtype: "_zctest._tcp,_admin", domain: "local"}}} =
               Frame.decode_frame(admin_wire)

      other_task = Task.async(fn -> Enum.to_list(other_stream) end)
      {:ok, other_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 6, client_context: ctx_other},
              {:browse, %{regtype: "_zctest._tcp,_other", domain: "local"}}} =
               Frame.decode_frame(other_wire)

      all_task = Task.async(fn -> Enum.to_list(all_stream) end)
      {:ok, all_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 6, client_context: ctx_all},
              {:browse, %{regtype: "_zctest._tcp", domain: "local"}}} =
               Frame.decode_frame(all_wire)

      assert MapSet.size(MapSet.new([ctx_admin, ctx_other, ctx_all])) == 3

      encode_add = fn name, ctx ->
        {:ok, frame} =
          Frame.encode_reply(
            {:browse_reply,
             %{
               flags: Frame.flag_add(),
               interface_index: 4,
               error: 0,
               name: name,
               regtype: "_zctest._tcp.",
               domain: "local."
             }},
            ctx
          )

        frame
      end

      payload =
        encode_add.("Admin Svc", ctx_admin) <>
          encode_add.("Admin Svc", ctx_all) <>
          encode_add.("Plain Svc", ctx_all) <>
          encode_add.("Other Svc", ctx_other) <>
          encode_add.("Other Svc", ctx_all)

      :ok = FakeTransport.peer_send(transport, 1, payload)

      assert [
               {:service_added,
                %Instance{
                  name: "Admin Svc",
                  type: "_zctest._tcp",
                  domain: "local",
                  interface_index: 4
                }}
             ] = Task.await(admin_task, 2_000)

      assert [
               {:service_added,
                %Instance{
                  name: "Other Svc",
                  type: "_zctest._tcp",
                  domain: "local",
                  interface_index: 4
                }}
             ] = Task.await(other_task, 2_000)

      assert [
               {:service_added,
                %Instance{
                  name: "Admin Svc",
                  type: "_zctest._tcp",
                  domain: "local",
                  interface_index: 4
                }},
               {:service_added,
                %Instance{
                  name: "Plain Svc",
                  type: "_zctest._tcp",
                  domain: "local",
                  interface_index: 4
                }},
               {:service_added,
                %Instance{
                  name: "Other Svc",
                  type: "_zctest._tcp",
                  domain: "local",
                  interface_index: 4
                }}
             ] = Task.await(all_task, 2_000)

      cancelled_contexts =
        for _ <- 1..3 do
          {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

          assert {:ok, %Header{op: 63, client_context: c_ctx}, :cancel} =
                   Frame.decode_frame(cancel_wire)

          c_ctx
        end

      assert MapSet.new(cancelled_contexts) == MapSet.new([ctx_admin, ctx_other, ctx_all])
      assert_all_layers_clean!(zc, bonjour_server, self())
    end

    test "rejects invalid :subtype, embedded native subtypes in type, and reserved _services._dns-sd._udp before sending any wire frame" do
      {zc, transport} = start_zeroconf_bonjour()

      invalid_subtypes = [
        "admin",
        "_a",
        "_admin.",
        "_admin,",
        "_admin\\",
        "_admin test",
        "_admin\0",
        "_" <> String.duplicate("a", 63),
        nil,
        :admin
      ]

      for bad_subtype <- invalid_subtypes do
        assert {:error, %Error{reason: :invalid_option, detail: {:subtype, ^bad_subtype}}} =
                 Zeroconf.browse_services(zc, "_zctest._tcp",
                   subtype: bad_subtype,
                   into: self()
                 )

        assert_raise Error, fn ->
          Zeroconf.browse_services(zc, "_zctest._tcp", subtype: bad_subtype)
        end
      end

      invalid_types = [
        "_admin._sub._zctest._tcp",
        "_zctest._tcp,_admin",
        "_zctest._tcp,_sub1,_sub2",
        "_onlyone",
        ""
      ]

      for bad_type <- invalid_types do
        assert {:error, %Error{reason: :invalid_option, detail: {:type, ^bad_type}}} =
                 Zeroconf.browse_services(zc, bad_type, into: self())

        assert_raise Error, fn ->
          Zeroconf.browse_services(zc, bad_type)
        end
      end

      reserved_pairs = [
        {"_dns-sd._udp", "_services"},
        {"_dns-sd._udp.", "_services"},
        {"_DNS-SD._UDP", "_SERVICES"},
        {"_DNS-SD._UDP.", "_Services"}
      ]

      for {reserved_type, reserved_subtype} <- reserved_pairs do
        assert {:error, %Error{reason: :invalid_option, detail: {:subtype, ^reserved_subtype}}} =
                 Zeroconf.browse_services(zc, reserved_type,
                   subtype: reserved_subtype,
                   into: self()
                 )

        assert_raise Error, fn ->
          Zeroconf.browse_services(zc, reserved_type, subtype: reserved_subtype)
        end
      end

      # Zero wire frames were written for any rejected request.
      assert {:error, :timeout} = FakeTransport.peer_recv(transport, 1, 40)
    end

    test "direct Zeroconf.Bonjour.browse_services/3 validates type and :subtype before sending any wire frame" do
      {:ok, transport} = FakeTransport.start_link()

      handshake =
        Task.async(fn ->
          {:ok, conn_wire} = FakeTransport.peer_recv(transport, 1, 2_000)
          {:ok, %Header{op: 1}, :connection} = Frame.decode_frame(conn_wire)
          :ok = FakeTransport.peer_send(transport, 1, <<0, 0, 0, 0>>)
        end)

      {:ok, state} =
        Zeroconf.Bonjour.init(
          transport: FakeTransport,
          transport_opts: [endpoint: transport],
          connect_timeout: 2_000
        )

      :ok = Task.await(handshake, 2_000)

      # Valid direct call with :subtype encodes "<base>,<subtype>".
      assert {:ok, ref, state} =
               Zeroconf.Bonjour.browse_services(
                 "_zctest._tcp.",
                 [subtype: "_admin", domain: "local"],
                 state
               )

      {:ok, wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 6, client_context: ctx},
              {:browse, %{regtype: "_zctest._tcp,_admin", domain: "local"}}} =
               Frame.decode_frame(wire)

      assert {:ok, state} = Zeroconf.Bonjour.cancel(ref, state)
      {:ok, cancel_wire} = FakeTransport.peer_recv(transport, 1)

      assert {:ok, %Header{op: 63, client_context: ^ctx}, :cancel} =
               Frame.decode_frame(cancel_wire)

      # Invalid direct calls fail locally without sending any wire frame.
      assert {:error, %Error{reason: :invalid_option, detail: {:subtype, "admin"}}, ^state} =
               Zeroconf.Bonjour.browse_services("_zctest._tcp", [subtype: "admin"], state)

      assert {:error, %Error{reason: :invalid_option, detail: {:subtype, "_a"}}, ^state} =
               Zeroconf.Bonjour.browse_services("_zctest._tcp", [subtype: "_a"], state)

      assert {:error, %Error{reason: :invalid_option, detail: {:subtype, "_admin."}}, ^state} =
               Zeroconf.Bonjour.browse_services("_zctest._tcp", [subtype: "_admin."], state)

      assert {:error, %Error{reason: :invalid_option, detail: {:subtype, "_admin,"}}, ^state} =
               Zeroconf.Bonjour.browse_services("_zctest._tcp", [subtype: "_admin,"], state)

      assert {:error, %Error{reason: :invalid_option, detail: {:subtype, "_admin\\"}}, ^state} =
               Zeroconf.Bonjour.browse_services("_zctest._tcp", [subtype: "_admin\\"], state)

      assert {:error,
              %Error{reason: :invalid_option, detail: {:type, "_admin._sub._zctest._tcp"}},
              ^state} =
               Zeroconf.Bonjour.browse_services("_admin._sub._zctest._tcp", [], state)

      assert {:error, %Error{reason: :invalid_option, detail: {:type, "_zctest._tcp,_admin"}},
              ^state} =
               Zeroconf.Bonjour.browse_services("_zctest._tcp,_admin", [], state)

      assert {:error, %Error{reason: :invalid_option, detail: {:subtype, "_services"}}, ^state} =
               Zeroconf.Bonjour.browse_services("_dns-sd._udp.", [subtype: "_services"], state)

      assert {:error, %Error{reason: :invalid_option, detail: {:opts, :not_a_list}}, ^state} =
               Zeroconf.Bonjour.browse_services("_zctest._tcp", :not_a_list, state)

      assert {:error, :timeout} = FakeTransport.peer_recv(transport, 1, 40)

      :ok = Zeroconf.Bonjour.terminate(:normal, state)
    end
  end

  defp drain_peer_frames(transport) do
    case FakeTransport.peer_recv(transport, 1, 30) do
      {:ok, _frame} -> drain_peer_frames(transport)
      {:error, :timeout} -> :ok
    end
  end

  defp owner_monitored?(zc, owner) do
    {:monitors, monitors} = Process.info(zc, :monitors)
    {:process, owner} in monitors
  end

  defp assert_all_layers_clean!(zc, bonjour_server, owner) do
    zc_state = :sys.get_state(zc)
    srv_state = :sys.get_state(bonjour_server)

    assert zc_state.registry.refs == %{}
    assert zc_state.registry.backend_refs == %{}
    assert zc_state.registry.monitors == %{}
    assert zc_state.registry.owners == %{}
    assert zc_state.backend_state.handles == %{}
    assert srv_state.watchers == %{}
    assert srv_state.mux.operations == %{}
    assert srv_state.mux.op_order == []
    assert srv_state.mux.refs == %{}
    assert srv_state.mux.records == %{}
    assert srv_state.mux.claims == []
    assert srv_state.mux.pending_updates == %{}
    refute owner_monitored?(zc, owner)
    assert Process.info(zc, :monitors) == {:monitors, [{:process, bonjour_server}]}
  end

  defp wait_for_pending_grace(_zc, 0), do: flunk("grace timer id never recorded")

  defp wait_for_pending_grace(zc, attempts) do
    case Map.to_list(:sys.get_state(zc).backend_state.pending) do
      [{_ref, %{grace_timer_id: id}}] = entries when is_reference(id) ->
        entries

      _other ->
        Process.sleep(5)
        wait_for_pending_grace(zc, attempts - 1)
    end
  end

  defp wait_for_new_grace_id(_zc, _ref, _old_id, 0),
    do: flunk("new grace timer id never recorded")

  defp wait_for_new_grace_id(zc, ref, old_id, attempts) do
    case Map.fetch(:sys.get_state(zc).backend_state.pending, ref) do
      {:ok, %{grace_timer_id: new_id}} when is_reference(new_id) and new_id != old_id ->
        :ok

      _other ->
        Process.sleep(5)
        wait_for_new_grace_id(zc, ref, old_id, attempts - 1)
    end
  end

  defp wait_for_queued_message(_pid, 0), do: flunk("request never queued in server mailbox")

  defp wait_for_queued_message(pid, attempts) do
    case Process.info(pid, :message_queue_len) do
      {:message_queue_len, n} when n > 0 ->
        :ok

      _other ->
        Process.sleep(5)
        wait_for_queued_message(pid, attempts - 1)
    end
  end

  defp wait_for_empty_pending(_zc, 0),
    do: flunk("pending map did not drain while server suspended")

  defp wait_for_empty_pending(zc, attempts) do
    state = :sys.get_state(zc)

    if state.pending == %{} and state.backend_state.pending == %{} do
      :ok
    else
      Process.sleep(5)
      wait_for_empty_pending(zc, attempts - 1)
    end
  end

  defp wait_for_restarted(_name, _old_pid, 0), do: nil

  defp wait_for_restarted(name, old_pid, attempts) do
    case Process.whereis(name) do
      pid when is_pid(pid) and pid != old_pid ->
        pid

      _other ->
        Process.sleep(10)
        wait_for_restarted(name, old_pid, attempts - 1)
    end
  end

  defp forward_zeroconf_loop(parent, tag) do
    receive do
      {ref, _event} = msg when is_reference(ref) ->
        send(parent, {:forwarded, tag, msg})
        forward_zeroconf_loop(parent, tag)
    end
  end
end
