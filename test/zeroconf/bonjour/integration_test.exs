defmodule Zeroconf.Bonjour.IntegrationTest do
  use ExUnit.Case, async: false

  @moduletag :bonjour

  alias Zeroconf.Codec.Txt
  alias Zeroconf.{Instance, Record, Service}

  @event_timeout 5_000

  describe "live macOS mDNSResponder integration" do
    test "auto-detects Zeroconf.Bonjour on macOS, registers, browses, resolves with lazy addresses, and cancels cleanly" do
      # Omit :backend to exercise macOS {:unix, :darwin} OS auto-detection.
      zc = start_supervised!(Zeroconf)
      token = unique_token()
      svc_name = "ZCB Auto #{token}"
      svc_type = "_zcb#{token}._tcp"
      txt = [{"ver", "1"}, "tls"]

      assert {:ok, reg_ref, %Service{} = registered} =
               Zeroconf.register_service(zc,
                 name: svc_name,
                 type: svc_type,
                 port: 41_234,
                 txt: txt,
                 subtypes: ["_admin"],
                 domain: "local"
               )

      assert registered.name == svc_name
      assert registered.type == svc_type
      assert registered.domain == "local"
      assert registered.port == 41_234
      assert registered.txt == txt
      assert registered.subtypes == ["_admin"]

      assert {:ok, browse_ref} =
               Zeroconf.browse_services(zc, svc_type, domain: "local", into: self())

      instance =
        await_event!(browse_ref, fn
          {:service_added, %Instance{name: ^svc_name, type: ^svc_type, domain: "local"} = inst} ->
            {:match, inst}

          _other ->
            :continue
        end)

      assert {:ok, %Service{} = resolved} =
               Zeroconf.resolve_service(zc, instance, timeout: @event_timeout)

      assert resolved.name == svc_name
      assert resolved.type == svc_type
      assert resolved.domain == "local"
      assert resolved.port == 41_234
      assert resolved.txt == txt
      assert is_binary(resolved.host) and String.ends_with?(resolved.host, ".local")

      ips = Enum.take(resolved.addresses, 1)
      assert [ip] = ips
      assert valid_ip_address?(ip)

      assert :ok = Zeroconf.cancel(zc, reg_ref)
      assert {:error, :not_found} = Zeroconf.cancel(zc, reg_ref)

      assert :removed ==
               await_event!(browse_ref, fn
                 {:service_removed, %Instance{name: ^svc_name, type: ^svc_type}} ->
                   {:match, :removed}

                 _other ->
                   :continue
               end)

      assert :ok = Zeroconf.cancel(zc, browse_ref)
    end

    test "updates service TXT records in-place and observes updates via watch_record and resolve_service" do
      zc = start_supervised!({Zeroconf, backend: Zeroconf.Bonjour})
      token = unique_token()
      svc_name = "ZCB TXT #{token}"
      svc_type = "_zcb#{token}._tcp"
      fullname = "#{svc_name}.#{svc_type}.local"
      initial_txt = [{"ver", "1"}, "init"]
      updated_txt = [{"ver", "2"}, "updated", {"mode", "live"}]

      assert {:ok, reg_ref, %Service{}} =
               Zeroconf.register_service(zc,
                 name: svc_name,
                 type: svc_type,
                 port: 41_235,
                 txt: initial_txt
               )

      assert {:ok, watch_ref} = Zeroconf.watch_record(zc, fullname, :txt, into: self())

      assert :initial_seen ==
               await_event!(watch_ref, fn
                 {:record_added, %Record{type: :txt, rdata: rdata}} ->
                   if Txt.decode(rdata) == {:ok, initial_txt},
                     do: {:match, :initial_seen},
                     else: :continue

                 _other ->
                   :continue
               end)

      assert :ok = Zeroconf.update_service_txt(zc, reg_ref, updated_txt)

      assert :updated_seen ==
               await_event!(watch_ref, fn
                 {:record_added, %Record{type: :txt, rdata: rdata}} ->
                   if Txt.decode(rdata) == {:ok, updated_txt},
                     do: {:match, :updated_seen},
                     else: :continue

                 _other ->
                   :continue
               end)

      instance = %Instance{name: svc_name, type: svc_type, domain: "local", interface_index: 0}

      assert {:ok, %Service{txt: ^updated_txt, port: 41_235}} =
               Zeroconf.resolve_service(zc, instance, timeout: @event_timeout)

      assert :ok = Zeroconf.cancel(zc, watch_ref)
      assert :ok = Zeroconf.cancel(zc, reg_ref)
    end

    test "registers .local IPv4 and IPv6 host aliases and resolves them via resolve_host" do
      zc = start_supervised!({Zeroconf, backend: Zeroconf.Bonjour})
      token = unique_token()
      v4_host = "zcb-v4-#{token}.local"
      v6_host = "zcb-v6-#{token}.local"
      ipv4 = {192, 0, 2, 42}
      ipv6 = {0xFE80, 0, 0, 0, 0, 0, 0, 0x42}

      assert {:ok, v4_ref} = Zeroconf.register_alias(zc, v4_host, ipv4, ttl: 120)
      assert {:ok, v6_ref} = Zeroconf.register_alias(zc, v6_host, ipv6, ttl: 120)

      # Local Unique collision on the same hostname + RR type is rejected.
      assert {:error, :collision} =
               Zeroconf.register_alias(zc, String.upcase(v4_host), {192, 0, 2, 43}, ttl: 120)

      assert [^ipv4] =
               zc
               |> Zeroconf.resolve_host(v4_host, family: :inet, timeout: @event_timeout)
               |> Enum.take(1)

      assert [^ipv6] =
               zc
               |> Zeroconf.resolve_host(v6_host, family: :inet6, timeout: @event_timeout)
               |> Enum.take(1)

      assert :ok = Zeroconf.cancel(zc, v4_ref)
      assert :ok = Zeroconf.cancel(zc, v6_ref)
    end

    test "handles service name collisions: auto_rename: false returns :collision and auto_rename: true renames" do
      zc1 = start_supervised!({Zeroconf, backend: Zeroconf.Bonjour}, id: :zc_collision_1)
      zc2 = start_supervised!({Zeroconf, backend: Zeroconf.Bonjour}, id: :zc_collision_2)
      token = unique_token()
      svc_name = "ZCB Collide #{token}"
      svc_type = "_zcb#{token}._tcp"

      assert {:ok, ref1, %Service{name: ^svc_name}} =
               Zeroconf.register_service(zc1,
                 name: svc_name,
                 type: svc_type,
                 port: 41_236
               )

      # Per RFC 6762 Section 8.2 simultaneous-probe tiebreaking, register the
      # contending service with a strictly lower port so zc1 deterministically
      # wins and zc2 loses: auto_rename: false returns :collision while
      # auto_rename: true renames to a distinct name.
      assert {:error, :collision} =
               Zeroconf.register_service(zc2,
                 name: svc_name,
                 type: svc_type,
                 port: 41_235
               )

      assert {:ok, ref2, %Service{name: renamed}} =
               Zeroconf.register_service(zc2,
                 name: svc_name,
                 type: svc_type,
                 port: 41_235,
                 auto_rename: true
               )

      assert renamed != svc_name
      assert String.starts_with?(renamed, svc_name)

      assert :ok = Zeroconf.cancel(zc2, ref2)
      assert :ok = Zeroconf.cancel(zc1, ref1)
    end

    test "browses service types and browse/registration domains" do
      zc = start_supervised!({Zeroconf, backend: Zeroconf.Bonjour})
      token = unique_token()
      svc_name = "ZCB Type #{token}"
      svc_type = "_zcb#{token}._tcp"

      assert {:ok, reg_ref, %Service{}} =
               Zeroconf.register_service(zc,
                 name: svc_name,
                 type: svc_type,
                 port: 41_238
               )

      assert {:ok, types_ref} = Zeroconf.browse_service_types(zc, domain: "local", into: self())

      assert :found_type ==
               await_event!(types_ref, fn
                 {:service_type_added, ^svc_type, "local", _ifi} -> {:match, :found_type}
                 _other -> :continue
               end)

      assert {:ok, browse_dom_ref} = Zeroconf.browse_domains(zc, type: :browse, into: self())

      assert :found_local ==
               await_event!(browse_dom_ref, fn
                 {:domain_added, "local", _ifi} -> {:match, :found_local}
                 _other -> :continue
               end)

      assert {:ok, reg_dom_ref} = Zeroconf.browse_domains(zc, type: :register, into: self())

      assert :found_local ==
               await_event!(reg_dom_ref, fn
                 {:domain_added, "local", _ifi} -> {:match, :found_local}
                 _other -> :continue
               end)

      assert :ok = Zeroconf.cancel(zc, reg_dom_ref)
      assert :ok = Zeroconf.cancel(zc, browse_dom_ref)
      assert :ok = Zeroconf.cancel(zc, types_ref)
      assert :ok = Zeroconf.cancel(zc, reg_ref)
    end

    test "manages raw DNS record lifecycle: register_record, query_record, watch_record, and update_record" do
      zc = start_supervised!({Zeroconf, backend: Zeroconf.Bonjour})
      token = unique_token()
      rec_name = "zcb-rec-#{token}.local"
      {:ok, rdata1} = Txt.encode([{"step", "one"}])
      {:ok, rdata2} = Txt.encode([{"step", "two"}, "updated"])

      record = %Record{
        name: rec_name,
        type: :txt,
        class: :in,
        rdata: rdata1,
        ttl: 120,
        interface_index: 0
      }

      assert {:ok, rec_ref} = Zeroconf.register_record(zc, record)

      assert [%Record{name: ^rec_name, type: :txt, class: :in, rdata: ^rdata1}] =
               zc
               |> Zeroconf.query_record(rec_name, :txt, timeout: @event_timeout)
               |> Enum.take(1)

      assert {:ok, watch_ref} = Zeroconf.watch_record(zc, rec_name, :txt, into: self())

      assert :v1_seen ==
               await_event!(watch_ref, fn
                 {:record_added, %Record{name: ^rec_name, type: :txt, rdata: ^rdata1}} ->
                   {:match, :v1_seen}

                 _other ->
                   :continue
               end)

      assert :ok = Zeroconf.update_record(zc, rec_ref, rdata2, ttl: 60)

      assert :v2_seen ==
               await_event!(watch_ref, fn
                 {:record_added, %Record{name: ^rec_name, type: :txt, rdata: ^rdata2}} ->
                   {:match, :v2_seen}

                 _other ->
                   :continue
               end)

      assert %Record{name: ^rec_name, type: :txt, rdata: ^rdata2} =
               zc
               |> Zeroconf.query_record(rec_name, :txt, timeout: @event_timeout)
               |> Enum.find(&(&1.rdata == rdata2))

      assert :ok = Zeroconf.cancel(zc, watch_ref)
      assert :ok = Zeroconf.cancel(zc, rec_ref)
    end

    test "performs reverse address lookup (resolve_address) for loopback, ForceMulticast PTR, and live host addresses" do
      zc = start_supervised!({Zeroconf, backend: Zeroconf.Bonjour})
      token = unique_token()
      svc_name = "ZCB Rev #{token}"
      svc_type = "_zcb#{token}._tcp"

      # Loopback IPv4 reverse lookup is always live on macOS (even on isolated CI runners).
      assert {:ok, loopback_name} =
               Zeroconf.resolve_address(zc, {127, 0, 0, 1}, timeout: @event_timeout)

      assert is_binary(loopback_name) and byte_size(loopback_name) > 0

      # Deterministically exercise kDNSServiceFlagsForceMulticast against live mDNSResponder
      # using an RFC 5737 TEST-NET-1 PTR record regardless of host NIC configuration.
      octet = :rand.uniform(250) + 1
      test_net_ip = {192, 0, 2, octet}
      arpa_name = "#{octet}.2.0.192.in-addr.arpa"
      ptr_label = "zcb-ptr-#{token}"
      ptr_target = "#{ptr_label}.local"
      ptr_rdata = <<byte_size(ptr_label), ptr_label::binary, 5, "local", 0>>

      ptr_record = %Record{
        name: arpa_name,
        type: :ptr,
        class: :in,
        rdata: ptr_rdata,
        ttl: 120,
        interface_index: 0
      }

      assert {:ok, ptr_ref} = Zeroconf.register_record(zc, ptr_record, shared: true)

      assert {:ok, resolved_ptr} =
               Zeroconf.resolve_address(zc, test_net_ip, timeout: @event_timeout)

      assert String.downcase(resolved_ptr) == String.downcase(ptr_target)
      assert :ok = Zeroconf.cancel(zc, ptr_ref)

      assert {:ok, reg_ref, %Service{}} =
               Zeroconf.register_service(zc,
                 name: svc_name,
                 type: svc_type,
                 port: 41_239
               )

      instance = %Instance{name: svc_name, type: svc_type, domain: "local", interface_index: 0}

      assert {:ok, %Service{host: host}} =
               Zeroconf.resolve_service(zc, instance, timeout: @event_timeout)

      ips =
        zc
        |> Zeroconf.resolve_host(host, family: :inet, interface_index: 0, timeout: 1_000)
        |> Enum.take(2)

      assert Enum.all?(ips, &valid_ip_address?/1)

      # If a non-loopback IPv4 address is active on this host, verify its reverse PTR too.
      case Enum.find(ips, &(&1 != {127, 0, 0, 1})) do
        nil ->
          :ok

        lan_ip ->
          assert {:ok, reversed} = Zeroconf.resolve_address(zc, lan_ip, timeout: @event_timeout)
          assert is_binary(reversed) and byte_size(reversed) > 0

          if String.ends_with?(String.downcase(reversed), ".local") do
            assert String.downcase(reversed) == String.downcase(host)
          end
      end

      assert :ok = Zeroconf.cancel(zc, reg_ref)
    end

    test "reconfirm_record returns :ok against live mDNSResponder" do
      zc = start_supervised!({Zeroconf, backend: Zeroconf.Bonjour})
      token = unique_token()
      rec_name = "zcb-reconf-#{token}.local"
      {:ok, rdata} = Txt.encode([{"k", "v"}])

      record = %Record{
        name: rec_name,
        type: :txt,
        class: :in,
        rdata: rdata,
        ttl: 120,
        interface_index: 0
      }

      assert {:ok, rec_ref} = Zeroconf.register_record(zc, record)

      assert [queried] =
               zc
               |> Zeroconf.query_record(rec_name, :txt, timeout: @event_timeout)
               |> Enum.take(1)

      assert :ok = Zeroconf.reconfirm_record(zc, queried)
      assert :ok = Zeroconf.cancel(zc, rec_ref)
    end

    test "owner crash automatically cancels registration in live mDNSResponder" do
      zc = start_supervised!({Zeroconf, backend: Zeroconf.Bonjour})
      token = unique_token()
      svc_name = "ZCB Crash #{token}"
      svc_type = "_zcb#{token}._tcp"

      assert {:ok, browse_ref} =
               Zeroconf.browse_services(zc, svc_type, domain: "local", into: self())

      parent = self()

      owner =
        spawn(fn ->
          {:ok, _reg_ref, %Service{}} =
            Zeroconf.register_service(zc,
              name: svc_name,
              type: svc_type,
              port: 41_240
            )

          send(parent, :registered)
          receive do: (:hold -> :ok)
        end)

      on_exit(fn -> Process.exit(owner, :kill) end)

      assert_receive :registered, @event_timeout

      assert :added ==
               await_event!(browse_ref, fn
                 {:service_added, %Instance{name: ^svc_name, type: ^svc_type}} ->
                   {:match, :added}

                 _other ->
                   :continue
               end)

      Process.exit(owner, :kill)

      assert :removed ==
               await_event!(browse_ref, fn
                 {:service_removed, %Instance{name: ^svc_name, type: ^svc_type}} ->
                   {:match, :removed}

                 _other ->
                   :continue
               end)

      # After owner crash cleanup, re-registering the same name with auto_rename: false succeeds.
      assert {:ok, reg_ref2, %Service{name: ^svc_name}} =
               Zeroconf.register_service(zc,
                 name: svc_name,
                 type: svc_type,
                 port: 41_241
               )

      assert :ok = Zeroconf.cancel(zc, reg_ref2)
      assert :ok = Zeroconf.cancel(zc, browse_ref)
    end

    test "retires handle and releases owner monitor on live mDNSResponder terminal browse error" do
      zc = start_supervised!({Zeroconf, backend: Zeroconf.Bonjour})
      bonjour_server = :sys.get_state(zc).backend_state.server
      parent = self()

      owner =
        spawn_link(fn ->
          receive do
            {ref, event} when is_reference(ref) -> send(parent, {:owner_event, ref, event})
          end

          receive do: (:stop -> :ok)
        end)

      on_exit(fn -> if Process.alive?(owner), do: send(owner, :stop) end)

      # Malformed domains (empty label) are rejected asynchronously by
      # mDNSResponder with kDNSServiceErr_BadParam (-65540).
      assert {:ok, ref} =
               Zeroconf.browse_services(zc, "_http._tcp", domain: "bad..domain", into: owner)

      assert_receive {:owner_event, ^ref,
                      {:error, %Zeroconf.Error{reason: :daemon_error, detail: :bad_param}}},
                     @event_timeout

      assert {:error, :not_found} = Zeroconf.cancel(zc, ref)

      zc_state = :sys.get_state(zc)
      srv_state = :sys.get_state(bonjour_server)
      assert zc_state.registry.refs == %{}
      assert zc_state.registry.backend_refs == %{}
      assert zc_state.registry.monitors == %{}
      assert zc_state.registry.owners == %{}
      assert zc_state.backend_state.handles == %{}
      assert srv_state.watchers == %{}
      assert srv_state.mux.operations == %{}
      assert Process.info(zc, :monitors) == {:monitors, [{:process, bonjour_server}]}
    end

    test "browses live mDNSResponder services via lazy stream and into: pid subscription" do
      zc = start_supervised!({Zeroconf, backend: Zeroconf.Bonjour})
      bonjour_server = :sys.get_state(zc).backend_state.server
      token = unique_token()
      svc_name = "ZCB Stream #{token}"
      svc_type = "_zcb#{token}._tcp"

      assert {:ok, reg_ref, %Service{}} =
               Zeroconf.register_service(zc,
                 name: svc_name,
                 type: svc_type,
                 port: 41_242,
                 domain: "local"
               )

      # Creating the stream does not open a browse handle on Bonjour until enumerated.
      stream = Zeroconf.browse_services(zc, svc_type, domain: "local")
      assert Enumerable.impl_for(stream) != nil
      assert map_size(:sys.get_state(zc).backend_state.handles) == 1
      assert map_size(:sys.get_state(bonjour_server).mux.operations) == 1

      # First enumeration via Enum.take/2 discovers the service and cleans up the browse handle.
      first_events =
        stream
        |> Stream.filter(fn
          {:service_added, %Instance{name: ^svc_name, type: ^svc_type, domain: "local"}} -> true
          _other -> false
        end)
        |> Enum.take(1)

      assert [{:service_added, %Instance{name: ^svc_name, type: ^svc_type, domain: "local"}}] =
               first_events

      assert map_size(:sys.get_state(zc).backend_state.handles) == 1
      assert map_size(:sys.get_state(bonjour_server).mux.operations) == 1

      # Direct Enum.take/2 on a re-enumerated stream also discovers events and cleans up cleanly.
      second_events = Enum.take(stream, 1)

      assert [{:service_added, %Instance{type: ^svc_type}}] = second_events

      assert map_size(:sys.get_state(zc).backend_state.handles) == 1
      assert map_size(:sys.get_state(bonjour_server).mux.operations) == 1

      # Opt-in into: pid delivers {ref, event} directly to a distinct recipient process.
      parent = self()

      recipient =
        spawn_link(fn ->
          receive_loop = fn loop ->
            receive do
              :stop ->
                :ok

              {ref, event} when is_reference(ref) ->
                send(parent, {:recipient_event, ref, event})
                loop.(loop)
            end
          end

          receive_loop.(receive_loop)
        end)

      on_exit(fn -> if Process.alive?(recipient), do: send(recipient, :stop) end)

      assert {:ok, browse_ref} =
               Zeroconf.browse_services(zc, svc_type, domain: "local", into: recipient)

      assert :found ==
               await_recipient_event!(browse_ref, fn
                 {:service_added, %Instance{name: ^svc_name, type: ^svc_type, domain: "local"}} ->
                   {:match, :found}

                 _other ->
                   :continue
               end)

      assert :ok = Zeroconf.cancel(zc, browse_ref)
      assert :ok = Zeroconf.cancel(zc, reg_ref)
    end

    test "bounds live mDNSResponder browse_services with timeout in stream and into: pid modes without batch markers" do
      zc = start_supervised!({Zeroconf, backend: Zeroconf.Bonjour})
      bonjour_server = :sys.get_state(zc).backend_state.server
      token = unique_token()
      svc_name = "ZCB Timeout #{token}"
      svc_type = "_zcb#{token}._tcp"

      assert {:ok, reg_ref, %Service{}} =
               Zeroconf.register_service(zc,
                 name: svc_name,
                 type: svc_type,
                 port: 41_243,
                 domain: "local"
               )

      # 1. Zero-timeout lazy stream returns [] without leaking handles.
      assert [] ==
               zc
               |> Zeroconf.browse_services(svc_type, domain: "local", timeout: 0)
               |> Enum.to_list()

      assert map_size(:sys.get_state(zc).backend_state.handles) == 1
      assert map_size(:sys.get_state(bonjour_server).mux.operations) == 1

      # 2. Finite-timeout lazy stream discovers the live service, omits :all_for_now/:done/:timeout,
      #    and tears down the Bonjour browse handle cleanly on expiry.
      stream_events =
        zc
        |> Zeroconf.browse_services(svc_type, domain: "local", timeout: 600)
        |> Enum.to_list()

      assert Enum.any?(stream_events, fn
               {:service_added, %Instance{name: ^svc_name, type: ^svc_type, domain: "local"}} ->
                 true

               _other ->
                 false
             end)

      refute :all_for_now in stream_events
      refute :done in stream_events
      refute :timeout in stream_events
      assert map_size(:sys.get_state(zc).backend_state.handles) == 1
      assert map_size(:sys.get_state(bonjour_server).mux.operations) == 1

      # 3. Finite-timeout into: pid delivers the live service without batch markers, emits one
      #    {ref, :timeout}, retires the ref, and tears down the Bonjour wire operation cleanly.
      assert {:ok, browse_ref} =
               Zeroconf.browse_services(zc, svc_type,
                 domain: "local",
                 into: self(),
                 timeout: 600
               )

      into_events = collect_events_until_timeout!(browse_ref, [], @event_timeout)

      assert Enum.any?(into_events, fn
               {:service_added, %Instance{name: ^svc_name, type: ^svc_type, domain: "local"}} ->
                 true

               _other ->
                 false
             end)

      refute :all_for_now in into_events
      refute :done in into_events
      assert {:error, :not_found} = Zeroconf.cancel(zc, browse_ref)
      refute_receive {^browse_ref, _}, 50

      assert map_size(:sys.get_state(zc).backend_state.handles) == 1
      assert map_size(:sys.get_state(bonjour_server).mux.operations) == 1
      assert map_size(:sys.get_state(bonjour_server).watchers) == 1

      assert :ok = Zeroconf.cancel(zc, reg_ref)
      assert :sys.get_state(zc).backend_state.handles == %{}
      assert :sys.get_state(bonjour_server).mux.operations == %{}
      assert :sys.get_state(bonjour_server).watchers == %{}
    end

    test "filters live mDNSResponder browse_services by portable :subtype, reports base Instance.type, and supports resolve_service + cancel" do
      zc = start_supervised!({Zeroconf, backend: Zeroconf.Bonjour})
      bonjour_server = :sys.get_state(zc).backend_state.server
      token = unique_token()
      base_type = "_zcb#{token}._tcp"
      svc_admin = "ZCB Sub Admin #{token}"
      svc_plain = "ZCB Sub Plain #{token}"
      svc_other = "ZCB Sub Other #{token}"
      admin_txt = [{"role", "admin"}]

      assert {:ok, reg_admin, %Service{type: ^base_type, subtypes: ["_admin"]}} =
               Zeroconf.register_service(zc,
                 name: svc_admin,
                 type: base_type,
                 port: 41_244,
                 txt: admin_txt,
                 subtypes: ["_admin"],
                 domain: "local"
               )

      assert {:ok, reg_plain, %Service{type: ^base_type, subtypes: []}} =
               Zeroconf.register_service(zc,
                 name: svc_plain,
                 type: base_type,
                 port: 41_245,
                 domain: "local"
               )

      assert {:ok, reg_other, %Service{type: ^base_type, subtypes: ["_other"]}} =
               Zeroconf.register_service(zc,
                 name: svc_other,
                 type: base_type,
                 port: 41_246,
                 subtypes: ["_other"],
                 domain: "local"
               )

      # 1. Lazy stream mode with portable subtype: "_admin" finds Service A and excludes B & C.
      stream_events =
        zc
        |> Zeroconf.browse_services(base_type,
          subtype: "_admin",
          domain: "local",
          timeout: 1_200
        )
        |> Enum.to_list()

      added_instances =
        for {:service_added, %Instance{} = inst} <- stream_events, do: inst

      assert Enum.any?(added_instances, fn inst ->
               inst.name == svc_admin and inst.type == base_type and inst.domain == "local"
             end)

      refute Enum.any?(added_instances, &(&1.name == svc_plain))
      refute Enum.any?(added_instances, &(&1.name == svc_other))
      assert Enum.all?(added_instances, &(&1.type == base_type))

      # 2. into: self() mode with portable subtype: "_admin" finds Service A, resolves it,
      #    observes removal on deregistration, and cancels cleanly.
      assert {:ok, browse_ref} =
               Zeroconf.browse_services(zc, base_type,
                 subtype: "_admin",
                 domain: "local",
                 into: self()
               )

      instance =
        await_event!(browse_ref, fn
          {:service_added, %Instance{name: ^svc_admin, type: ^base_type, domain: "local"} = inst} ->
            {:match, inst}

          {:service_added, %Instance{name: ^svc_plain}} ->
            flunk("subtype browse unexpectedly matched service without subtype")

          {:service_added, %Instance{name: ^svc_other}} ->
            flunk("subtype browse unexpectedly matched service with different subtype")

          _other ->
            :continue
        end)

      assert instance.type == base_type

      # Give mDNSResponder a brief window to confirm no stray events arrive for B or C.
      refute_receive {^browse_ref, {:service_added, %Instance{name: ^svc_plain}}}, 250
      refute_receive {^browse_ref, {:service_added, %Instance{name: ^svc_other}}}, 0

      assert {:ok, %Service{} = resolved} =
               Zeroconf.resolve_service(zc, instance, timeout: @event_timeout)

      assert resolved.name == svc_admin
      assert resolved.type == base_type
      assert resolved.domain == "local"
      assert resolved.port == 41_244
      assert resolved.txt == admin_txt
      assert is_binary(resolved.host) and String.ends_with?(resolved.host, ".local")

      assert :ok = Zeroconf.cancel(zc, reg_admin)

      assert :removed ==
               await_event!(browse_ref, fn
                 {:service_removed, %Instance{name: ^svc_admin, type: ^base_type}} ->
                   {:match, :removed}

                 _other ->
                   :continue
               end)

      assert :ok = Zeroconf.cancel(zc, browse_ref)
      assert {:error, :not_found} = Zeroconf.cancel(zc, browse_ref)
      assert :ok = Zeroconf.cancel(zc, reg_plain)
      assert :ok = Zeroconf.cancel(zc, reg_other)

      assert :sys.get_state(zc).backend_state.handles == %{}
      assert :sys.get_state(bonjour_server).mux.operations == %{}
      assert :sys.get_state(bonjour_server).watchers == %{}
    end
  end

  defp collect_events_until_timeout!(ref, acc, timeout) do
    receive do
      {^ref, :timeout} ->
        Enum.reverse(acc)

      {^ref, event} ->
        collect_events_until_timeout!(ref, [event | acc], timeout)
    after
      timeout ->
        flunk("Timed out waiting for {#{inspect(ref)}, :timeout}")
    end
  end

  defp unique_token do
    :crypto.strong_rand_bytes(3) |> Base.encode16(case: :lower)
  end

  defp valid_ip_address?({a, b, c, d})
       when a in 0..255 and b in 0..255 and c in 0..255 and d in 0..255,
       do: true

  defp valid_ip_address?({h1, h2, h3, h4, h5, h6, h7, h8})
       when h1 in 0..0xFFFF and h2 in 0..0xFFFF and h3 in 0..0xFFFF and h4 in 0..0xFFFF and
              h5 in 0..0xFFFF and h6 in 0..0xFFFF and h7 in 0..0xFFFF and h8 in 0..0xFFFF,
       do: true

  defp valid_ip_address?(_other), do: false

  defp await_event!(ref, matcher, timeout \\ @event_timeout) do
    deadline = System.monotonic_time(:millisecond) + timeout
    do_await_event!(ref, matcher, deadline)
  end

  defp do_await_event!(ref, matcher, deadline) do
    remaining = max(deadline - System.monotonic_time(:millisecond), 0)

    receive do
      {^ref, event} ->
        case matcher.(event) do
          {:match, value} -> value
          :continue -> do_await_event!(ref, matcher, deadline)
        end
    after
      remaining ->
        flunk("Timed out waiting for matching {#{inspect(ref)}, ...} event")
    end
  end

  defp await_recipient_event!(ref, matcher, timeout \\ @event_timeout) do
    deadline = System.monotonic_time(:millisecond) + timeout
    do_await_recipient_event!(ref, matcher, deadline)
  end

  defp do_await_recipient_event!(ref, matcher, deadline) do
    remaining = max(deadline - System.monotonic_time(:millisecond), 0)

    receive do
      {:recipient_event, ^ref, event} ->
        case matcher.(event) do
          {:match, value} -> value
          :continue -> do_await_recipient_event!(ref, matcher, deadline)
        end
    after
      remaining ->
        flunk("Timed out waiting for matching {:recipient_event, #{inspect(ref)}, ...} event")
    end
  end
end
