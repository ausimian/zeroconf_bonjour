Code.require_file("../../contract/loader.exs", __DIR__)

defmodule Zeroconf.Bonjour.ContractTest do
  use ExUnit.Case, async: true

  use Zeroconf.Contract.FakeSuite, fixture: Zeroconf.Bonjour.Contract.FakeFixture

  alias Zeroconf.Bonjour.Contract.{FakeFixture, LiveFixture}
  alias Zeroconf.Contract.Helpers
  alias Zeroconf.{Error, Instance, Record}

  describe "Bonjour contract fixture regressions" do
    test "FakeDaemon handles {:address_removed, ip, ifi} and query_record {:error, reason} cleanly" do
      {:ok, ctx} = FakeFixture.start_server([])
      on_exit(fn -> FakeFixture.stop_server(ctx) end)

      :ok =
        FakeFixture.script_resolve_host(ctx, "flapping.local", [
          {:address_added, {192, 0, 2, 11}, 2},
          {:address_removed, {192, 0, 2, 11}, 2}
        ])

      assert [{192, 0, 2, 11}] =
               ctx.zc
               |> Zeroconf.resolve_host("flapping.local", family: :inet, timeout: 80)
               |> Enum.to_list()

      assert Process.alive?(ctx.daemon)

      :ok = FakeFixture.script_query_record(ctx, "broken.local", :txt, [{:error, :daemon_error}])

      assert [] =
               ctx.zc
               |> Zeroconf.query_record("broken.local", :txt, timeout: 80)
               |> Enum.to_list()

      assert Process.alive?(ctx.daemon)
      Helpers.assert_clean_state(FakeFixture, ctx)
    end

    test "standalone registered records count as 1 handle in both FakeFixture and LiveFixture" do
      {:ok, ctx} = FakeFixture.start_server([])
      on_exit(fn -> FakeFixture.stop_server(ctx) end)

      assert {:ok, alias_ref} =
               Zeroconf.register_alias(ctx.zc, "one-alias.local", {192, 0, 2, 50})

      assert %{backend_handles: 1, daemon_handles: 1, pending_ops: 0} =
               FakeFixture.resource_counts(ctx)

      assert LiveFixture.live_handle_count(ctx.zc) == 1
      assert :ok = Zeroconf.cancel(ctx.zc, alias_ref)

      rec = %Record{name: "one-rec.local", type: :txt, class: :in, rdata: <<3, "k=v">>, ttl: 120}
      assert {:ok, rec_ref} = Zeroconf.register_record(ctx.zc, rec)

      assert %{backend_handles: 1, daemon_handles: 1, pending_ops: 0} =
               FakeFixture.resource_counts(ctx)

      assert LiveFixture.live_handle_count(ctx.zc) == 1
      assert :ok = Zeroconf.cancel(ctx.zc, rec_ref)

      Helpers.assert_clean_state(FakeFixture, ctx)
    end

    test "watch_record suppresses internal :all_for_now generated when MoreComing clears" do
      {:ok, ctx} = FakeFixture.start_server([])
      on_exit(fn -> FakeFixture.stop_server(ctx) end)

      rec = %Record{
        name: "marker.local",
        type: :txt,
        class: :in,
        rdata: <<3, "v=1">>,
        ttl: 120,
        interface_index: 2
      }

      # 1. into: pid mode: FakeDaemon encodes query_reply with MoreComing=0, so
      #    Zeroconf.Bonjour emits internal :all_for_now which Zeroconf.Server suppresses.
      assert {:ok, ref} = Zeroconf.watch_record(ctx.zc, "marker.local", :txt, into: self())
      :ok = FakeFixture.emit_event(ctx, ref, {:record_added, rec})

      assert_receive {^ref, {:record_added, ^rec}}, 1_000
      refute_receive {^ref, :all_for_now}, 80
      refute_receive {^ref, :done}, 40
      assert :ok = Zeroconf.cancel(ctx.zc, ref)

      # 2. Lazy stream mode with finite timeout omits :all_for_now and :done as well.
      :ok = FakeFixture.script_query_record(ctx, "marker.local", :txt, [{:record_added, rec}])

      events =
        ctx.zc
        |> Zeroconf.watch_record("marker.local", :txt, timeout: 80)
        |> Enum.to_list()

      assert events == [{:record_added, rec}]
      refute :all_for_now in events
      refute :done in events
      Helpers.assert_clean_state(FakeFixture, ctx)
    end

    test "supervised startup failure stops FakeDaemon and unwraps error, while valid overrides succeed" do
      {:links, links_before} = Process.info(self(), :links)

      assert {:error, %Error{reason: :invalid_option, detail: {:unknown_option, :unknown_opt}}} =
               FakeFixture.start_server(supervised: true, extra_backend_opts: [unknown_opt: true])

      {:links, links_after} = Process.info(self(), :links)
      assert MapSet.new(links_after) == MapSet.new(links_before)

      assert {:ok, ctx} =
               FakeFixture.start_server(
                 supervised: true,
                 extra_backend_opts: [connect_timeout: 500]
               )

      on_exit(fn -> FakeFixture.stop_server(ctx) end)
      assert is_pid(ctx.supervisor)
      assert Process.alive?(ctx.zc)
      Helpers.assert_clean_state(FakeFixture, ctx)
    end

    test "script_query_record for reverse *.in-addr.arpa PTR works when no resolve_address script exists" do
      {:ok, ctx} = FakeFixture.start_server([])
      on_exit(fn -> FakeFixture.stop_server(ctx) end)

      ptr_rdata = <<4, "host", 5, "local", 0>>

      rec = %Record{
        name: "7.2.0.192.in-addr.arpa",
        type: :ptr,
        class: :in,
        rdata: ptr_rdata,
        ttl: 120,
        interface_index: 2
      }

      :ok =
        FakeFixture.script_query_record(ctx, "7.2.0.192.in-addr.arpa", :ptr, [
          {:record_added, rec}
        ])

      assert [^rec] =
               ctx.zc
               |> Zeroconf.query_record("7.2.0.192.in-addr.arpa", :ptr, timeout: 200)
               |> Enum.take(1)

      Helpers.assert_clean_state(FakeFixture, ctx)
    end

    @tag :capture_log
    test "captured events from before disconnect do not reach unrelated subscribers after restart" do
      {:ok, ctx} = FakeFixture.start_server(supervised: true)
      on_exit(fn -> FakeFixture.stop_server(ctx) end)

      assert {:ok, old_ref} = Zeroconf.browse_services(ctx.zc, "_http._tcp", into: self())
      old_token = FakeFixture.capture_handle(ctx, old_ref)

      :ok = FakeFixture.disconnect(ctx, :connection_lost)
      assert_receive {^old_ref, {:error, %Error{reason: :disconnected}}}, 1_000

      Helpers.wait_until(fn ->
        case Supervisor.which_children(ctx.supervisor) do
          [{_, pid, :worker, _}] when is_pid(pid) and pid != ctx.zc -> Process.alive?(pid)
          _other -> false
        end
      end)

      [{_, new_zc, :worker, _}] = Supervisor.which_children(ctx.supervisor)
      assert {:ok, new_ref} = Zeroconf.browse_services(new_zc, "_http._tcp", into: self())

      ghost = %Instance{
        name: "StaleConn",
        type: "_http._tcp",
        domain: "local",
        interface_index: 2
      }

      :ok = FakeFixture.emit_event(ctx, old_token, {:service_added, ghost})

      refute_receive {^new_ref, _}, 80
      assert :ok = Zeroconf.cancel(new_zc, new_ref)
      Helpers.assert_clean_state(FakeFixture, %{ctx | zc: new_zc})
    end

    @tag :capture_log
    test "releasing a stalled registration after disconnect does not crash FakeDaemon" do
      {:ok, ctx} = FakeFixture.start_server(supervised: true)
      on_exit(fn -> FakeFixture.stop_server(ctx) end)

      :ok = FakeFixture.script_stalled_register_service(ctx, "DiscReg", self())

      caller =
        spawn(fn ->
          Zeroconf.register_service(ctx.zc, name: "DiscReg", type: "_http._tcp", port: 4125)
        end)

      mon = Process.monitor(caller)
      assert_receive {:stalled_registration, stall_token}, 2_000

      :ok = FakeFixture.disconnect(ctx, :connection_lost)
      assert_receive {:DOWN, ^mon, :process, ^caller, _}, 2_000

      Helpers.wait_until(fn ->
        case Supervisor.which_children(ctx.supervisor) do
          [{_, pid, :worker, _}] when is_pid(pid) and pid != ctx.zc -> Process.alive?(pid)
          _other -> false
        end
      end)

      [{_, new_zc, :worker, _}] = Supervisor.which_children(ctx.supervisor)
      assert :ok = FakeFixture.release_stalled_registration(ctx, stall_token)
      assert Process.alive?(ctx.daemon)
      assert Process.alive?(new_zc)
      Helpers.assert_clean_state(FakeFixture, %{ctx | zc: new_zc})
    end

    test "service resolution scripts isolate identically named instances across interfaces and domains" do
      {:ok, ctx} = FakeFixture.start_server([])
      on_exit(fn -> FakeFixture.stop_server(ctx) end)

      inst_if2 = %Instance{name: "Same", type: "_http._tcp", domain: "local", interface_index: 2}
      inst_if5 = %Instance{name: "Same", type: "_http._tcp", domain: "local", interface_index: 5}

      inst_corp = %Instance{
        name: "Same",
        type: "_http._tcp",
        domain: "corp.local",
        interface_index: 2
      }

      :ok =
        FakeFixture.script_resolve_service(
          ctx,
          inst_if2,
          {:ok, %{host: "if2.local", port: 8002, txt: [], interface_index: 2}}
        )

      :ok =
        FakeFixture.script_resolve_service(
          ctx,
          inst_if5,
          {:ok, %{host: "if5.local", port: 8005, txt: [], interface_index: 5}}
        )

      assert {:error, %Error{reason: :timeout}} =
               Zeroconf.resolve_service(ctx.zc, inst_corp, timeout: 40)

      assert {:ok, %Zeroconf.Service{host: "if2.local", port: 8002, interface_index: 2}} =
               Zeroconf.resolve_service(ctx.zc, inst_if2, timeout: 500)

      assert {:ok, %Zeroconf.Service{host: "if5.local", port: 8005, interface_index: 5}} =
               Zeroconf.resolve_service(ctx.zc, inst_if5, timeout: 500)

      Helpers.assert_clean_state(FakeFixture, ctx)
    end

    test "unsupervised startup failure returns {:error, %Error{}} to a default trap_exit: false caller" do
      parent = self()

      worker =
        spawn(fn ->
          {:links, links_before} = Process.info(self(), :links)
          result = FakeFixture.start_server(extra_backend_opts: [unknown_opt: true])
          {:links, links_after} = Process.info(self(), :links)
          send(parent, {:start_result, result, links_before, links_after})
        end)

      mon = Process.monitor(worker)

      assert_receive {:start_result,
                      {:error,
                       %Error{reason: :invalid_option, detail: {:unknown_option, :unknown_opt}}},
                      links_before, links_after},
                     2_000

      assert MapSet.new(links_after) == MapSet.new(links_before)
      assert_receive {:DOWN, ^mon, :process, ^worker, :normal}, 1_000
    end

    test "malformed 32-label *.ip6.arpa PTR query falls back cleanly without crashing FakeDaemon" do
      {:ok, ctx} = FakeFixture.start_server([])
      on_exit(fn -> FakeFixture.stop_server(ctx) end)

      bad_ip6_name = String.duplicate("z.", 32) <> "ip6.arpa"
      ptr_rdata = <<3, "bad", 5, "local", 0>>

      rec = %Record{
        name: bad_ip6_name,
        type: :ptr,
        class: :in,
        rdata: ptr_rdata,
        ttl: 120,
        interface_index: 2
      }

      :ok = FakeFixture.script_query_record(ctx, bad_ip6_name, :ptr, [{:record_added, rec}])

      assert [^rec] =
               ctx.zc
               |> Zeroconf.query_record(bad_ip6_name, :ptr, timeout: 200)
               |> Enum.take(1)

      assert Process.alive?(ctx.daemon)
      Helpers.assert_clean_state(FakeFixture, ctx)
    end

    @tag :capture_log
    test "update_record error scripts are scoped to connection and do not leak across restart" do
      {:ok, ctx} = FakeFixture.start_server(supervised: true)
      on_exit(fn -> FakeFixture.stop_server(ctx) end)

      rec1 = %Record{name: "r1.local", type: :txt, class: :in, rdata: <<3, "a=1">>, ttl: 120}
      assert {:ok, ref1} = Zeroconf.register_record(ctx.zc, rec1)
      :ok = FakeFixture.script_update_record_error(ctx, ref1, :daemon_error)

      :ok = FakeFixture.disconnect(ctx, :connection_lost)
      assert_receive {^ref1, {:error, %Error{reason: :disconnected}}}, 1_000

      Helpers.wait_until(fn ->
        case Supervisor.which_children(ctx.supervisor) do
          [{_, pid, :worker, _}] when is_pid(pid) and pid != ctx.zc -> Process.alive?(pid)
          _other -> false
        end
      end)

      [{_, new_zc, :worker, _}] = Supervisor.which_children(ctx.supervisor)
      rec2 = %Record{name: "r2.local", type: :txt, class: :in, rdata: <<3, "b=1">>, ttl: 120}
      assert {:ok, ref2} = Zeroconf.register_record(new_zc, rec2)
      assert :ok = Zeroconf.update_record(new_zc, ref2, <<3, "b=2">>)
      refute_receive {^ref2, {:error, _}}, 80
      assert :ok = Zeroconf.cancel(new_zc, ref2)
      Helpers.assert_clean_state(FakeFixture, %{ctx | zc: new_zc})
    end

    @tag :capture_log
    test "stalled registration and lookup releases after disconnect are dropped even if server is suspended" do
      Process.flag(:trap_exit, true)

      # 1. Stalled registration released after disconnect while Bonjour.Server is suspended.
      {:ok, ctx1} = FakeFixture.start_server([])
      on_exit(fn -> FakeFixture.stop_server(ctx1) end)

      :ok = FakeFixture.script_stalled_register_service(ctx1, "SuspReg", self())

      reg_task =
        Task.async(fn ->
          Zeroconf.register_service(ctx1.zc, name: "SuspReg", type: "_http._tcp", port: 4130)
        end)

      assert_receive {:stalled_registration, reg_token}, 2_000
      %{backend_state: %{server: bonjour_server1}} = :sys.get_state(ctx1.zc)

      :sys.suspend(bonjour_server1)
      :ok = FakeFixture.disconnect(ctx1, :connection_lost)
      :ok = FakeFixture.release_stalled_registration(ctx1, reg_token)
      :sys.resume(bonjour_server1)

      assert {:error, %Error{reason: :disconnected}} = Task.await(reg_task, 2_000)
      assert_receive {:EXIT, pid1, {:disconnected, :connection_lost}} when pid1 == ctx1.zc, 1_000

      # 2. Stalled lookup released after disconnect while Bonjour.Server is suspended.
      {:ok, ctx2} = FakeFixture.start_server([])
      on_exit(fn -> FakeFixture.stop_server(ctx2) end)

      inst = %Instance{name: "SuspLkp", type: "_http._tcp", domain: "local", interface_index: 2}
      :ok = FakeFixture.script_stalled_resolve_service(ctx2, inst, self())

      lkp_task =
        Task.async(fn ->
          Zeroconf.resolve_service(ctx2.zc, inst, timeout: 2_000)
        end)

      assert_receive {:stalled_lookup, lkp_token}, 2_000
      %{backend_state: %{server: bonjour_server2}} = :sys.get_state(ctx2.zc)

      :sys.suspend(bonjour_server2)
      :ok = FakeFixture.disconnect(ctx2, :connection_lost)

      :ok =
        FakeFixture.release_stalled_lookup(
          ctx2,
          lkp_token,
          {:ok, %{host: "late.local", port: 8080, txt: [], interface_index: 2}}
        )

      :sys.resume(bonjour_server2)

      assert {:error, %Error{reason: :disconnected}} = Task.await(lkp_task, 2_000)
      assert_receive {:EXIT, pid2, {:disconnected, :connection_lost}} when pid2 == ctx2.zc, 1_000
    end

    test "released stalled registration supports subsequent auto_rename late collision" do
      {:ok, ctx} = FakeFixture.start_server([])
      on_exit(fn -> FakeFixture.stop_server(ctx) end)

      :ok = FakeFixture.script_stalled_register_service(ctx, "StalledAuto", self())

      parent = self()

      reg_task =
        Task.async(fn ->
          Zeroconf.register_service(ctx.zc,
            name: "StalledAuto",
            type: "_http._tcp",
            port: 4135,
            auto_rename: true,
            owner: parent
          )
        end)

      assert_receive {:stalled_registration, stall_token}, 2_000
      :ok = FakeFixture.release_stalled_registration(ctx, stall_token)

      assert {:ok, ref, %Zeroconf.Service{name: "StalledAuto"}} = Task.await(reg_task, 2_000)
      :ok = FakeFixture.inject_service_late_collision(ctx, ref, true)

      assert_receive {^ref, {:service_renamed, %Zeroconf.Service{name: "StalledAuto (2)"}}}, 1_000
      assert :ok = Zeroconf.cancel(ctx.zc, ref)
      Helpers.assert_clean_state(FakeFixture, ctx)
    end

    test "releasing an abandoned stalled registration does not recreate service_meta" do
      {:ok, ctx} = FakeFixture.start_server([])
      on_exit(fn -> FakeFixture.stop_server(ctx) end)

      :ok = FakeFixture.script_stalled_register_service(ctx, "AbandonedMeta", self())

      caller =
        spawn(fn ->
          Zeroconf.register_service(ctx.zc,
            name: "AbandonedMeta",
            type: "_http._tcp",
            port: 4136
          )
        end)

      mon = Process.monitor(caller)
      assert_receive {:stalled_registration, stall_token}, 2_000

      Process.exit(caller, :kill)
      assert_receive {:DOWN, ^mon, :process, ^caller, :killed}, 1_000

      Helpers.wait_until(fn ->
        Helpers.registry_stats(ctx.zc).pending == 0 and
          FakeFixture.resource_counts(ctx).daemon_handles == 0
      end)

      :ok = FakeFixture.release_stalled_registration(ctx, stall_token)
      _ = :sys.get_state(ctx.zc)
      assert :sys.get_state(ctx.daemon).service_meta == %{}
      Helpers.assert_clean_state(FakeFixture, ctx)
    end
  end
end
