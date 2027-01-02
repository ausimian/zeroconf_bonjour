Code.require_file("../../contract/loader.exs", __DIR__)

defmodule Zeroconf.Bonjour.ContractTest do
  use ExUnit.Case, async: true

  use Zeroconf.Contract.FakeSuite, fixture: Zeroconf.Bonjour.Contract.FakeFixture

  alias Zeroconf.Bonjour.Contract.{FakeFixture, LiveFixture}
  alias Zeroconf.Contract.Helpers
  alias Zeroconf.{Error, Record}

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
  end
end
