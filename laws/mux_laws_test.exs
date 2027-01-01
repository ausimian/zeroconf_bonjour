defmodule Zeroconf.Bonjour.MuxLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @moduletag timeout: 120_000

  alias Zeroconf.Bonjour.Machine.Mux
  alias Zeroconf.Bonjour.Wire.{Frame, Header}

  laws "Machine.Mux" do
    postlude "postlude/mux"
    termination_suffix &Zeroconf.Bonjour.Wire.Frame.nul_free?/1, ~LEAN"partial_fixpoint"
    termination_suffix &Zeroconf.Bonjour.Wire.Frame.do_split_fullname/3, ~LEAN"partial_fixpoint"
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

    law concurrent_ops_never_collide_on_context_or_reg_index(id, idx),
      requires:
        is_integer(id) and id >= 1 and id + 3 <= 0xFFFF_FFFF_FFFF_FFFF and
          is_integer(idx) and idx >= 0 and idx + 1 < 0xFFFF_FFFF,
      ensures:
        (
          m0 = %Mux{phase: :connected, next_context_id: id, next_reg_index: idx}

          browse =
            {:browse, %{flags: 0, interface_index: 0, regtype: "_http._tcp", domain: "local"}}

          rec = %{
            flags: Frame.flag_shared(),
            interface_index: 0,
            fullname: "shared.local.",
            rr_type: 1,
            rr_class: 1,
            rdata: <<10, 0, 0, 1>>,
            ttl: 120
          }

          {m1, [{:send, f1}]} = Mux.step(m0, {:open, :b1, browse})
          {m2, [{:send, f2}]} = Mux.step(m1, {:open, :b2, browse})
          {m3, [{:send, f3}]} = Mux.step(m2, {:register_record, :r1, rec})

          {%Mux{next_context_id: next_cid, next_reg_index: next_ridx}, [{:send, f4}]} =
            Mux.step(m3, {:register_record, :r2, rec})

          {:ok, %Header{client_context: c1}, _} = Header.take(f1)
          {:ok, %Header{client_context: c2}, _} = Header.take(f2)
          {:ok, %Header{client_context: c3, reg_index: r3}, _} = Header.take(f3)
          {:ok, %Header{client_context: c4, reg_index: r4}, _} = Header.take(f4)

          c1 !== c2 and
            c1 !== c3 and
            c1 !== c4 and
            c2 !== c3 and
            c2 !== c4 and
            c3 !== c4 and
            r3 === idx and
            r4 === idx + 1 and
            r3 !== r4 and
            r3 !== Header.txt_record_index() and
            r4 !== Header.txt_record_index() and
            next_cid === id + 4 and
            next_ridx === idx + 2
        ),
      proof: ~LEAN"""
      exact MuxProofs.concurrent_ops_never_collide_on_context_or_reg_index id idx requires
      """

    law unique_record_collision_and_release(ifi),
      requires: is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF,
      ensures:
        (
          m0 = %Mux{phase: :connected}

          rec = %{
            flags: Frame.flag_unique(),
            interface_index: ifi,
            fullname: "alias.local.",
            rr_type: 1,
            rr_class: 1,
            rdata: <<192, 168, 1, 50>>,
            ttl: 120
          }

          escaped_rec = %{rec | fullname: "\\097lias.local."}

          {m1, [{:send, _}]} = Mux.step(m0, {:register_record, :r1, rec})
          {m2, collision_actions} = Mux.step(m1, {:register_record, :r2, escaped_rec})
          {%Mux{claims: m3_claims} = m3, [{:send, _rem}]} = Mux.step(m2, {:cancel, :r1})
          {_m4, r3_actions} = Mux.step(m3, {:register_record, :r3, rec})

          m2 === m1 and
            collision_actions === [{:deliver, :r2, {:error, :collision}}] and
            m3_claims === [] and
            match?([{:send, _}], r3_actions)
        ),
      proof: ~LEAN"""
      exact MuxProofs.unique_record_collision_and_release ifi requires
      """

    law async_error_correlates_by_context_and_keeps_siblings_alive(err_code),
      requires: is_integer(err_code) and err_code !== 0,
      ensures:
        (
          m0 = %Mux{phase: :connected}

          rec = %{
            flags: Frame.flag_unique(),
            interface_index: 0,
            fullname: "dup.local.",
            rr_type: 1,
            rr_class: 1,
            rdata: <<10, 0, 0, 1>>,
            ttl: 60
          }

          browse =
            {:browse, %{flags: 0, interface_index: 0, regtype: "_http._tcp", domain: "local"}}

          {m1, [{:send, f1}]} = Mux.step(m0, {:register_record, :r1, rec})
          {m2, [{:send, f2}]} = Mux.step(m1, {:open, :b1, browse})
          {:ok, %Header{client_context: c1}, _} = Header.take(f1)
          {:ok, %Header{client_context: c2}, _} = Header.take(f2)

          err_hdr = %Header{op: 73, client_context: c1, reg_index: 0}
          err_reply = {:async_error, %{flags: 0, interface_index: 0, error: err_code}}

          {%Mux{phase: m3_phase, claims: m3_claims} = m3, err_actions} =
            Mux.step(m2, {:reply, err_hdr, err_reply})

          browse_reply =
            {:browse_reply,
             %{
               flags: 2,
               interface_index: 0,
               error: 0,
               name: "Svc",
               regtype: "_http._tcp.",
               domain: "local."
             }}

          {m4, sibling_actions} =
            Mux.step(m3, {:reply, %Header{op: 66, client_context: c2}, browse_reply})

          {%Mux{operations: m5_ops}, b_err_actions} =
            Mux.step(m4, {:reply, %Header{op: 73, client_context: c2, reg_index: 0}, err_reply})

          b_cancel_ok =
            case b_err_actions do
              [{:send, cancel_f}, {:deliver, :b1, {:error, reason}}] ->
                case Header.take(cancel_f) do
                  {:ok, %Header{op: 63, client_context: cancel_ctx, datalen: 0}, <<>>} ->
                    cancel_ctx === c2 and reason === Frame.error_reason(err_code)

                  _ ->
                    false
                end

              _ ->
                false
            end

          m3_phase === :connected and
            m3_claims === [] and
            err_actions === [{:deliver, :r1, {:error, Frame.error_reason(err_code)}}] and
            m4 === m3 and
            sibling_actions === [{:deliver, :b1, browse_reply}] and
            m5_ops === %{} and
            b_cancel_ok
        ),
      proof: ~LEAN"""
      exact MuxProofs.async_error_correlates_by_context_and_keeps_siblings_alive err_code requires
      """

    law service_mutation_error_and_child_cancel_safety(err_code),
      requires: is_integer(err_code) and err_code !== 0,
      ensures:
        (
          m0 = %Mux{phase: :connected}

          svc =
            {:reg_service,
             %{
               flags: 0,
               interface_index: 0,
               name: "App",
               regtype: "_http._tcp",
               domain: "local",
               host: "",
               port: 4000,
               txt_record: <<>>
             }}

          {m1, [{:send, s_frame}]} = Mux.step(m0, {:open, :svc1, svc})
          {:ok, %Header{client_context: sc}, _} = Header.take(s_frame)

          svc_ok =
            {:reg_service_reply,
             %{
               flags: 2,
               interface_index: 0,
               error: 0,
               name: "App",
               regtype: "_http._tcp.",
               domain: "local."
             }}

          {m2, [{:deliver, :svc1, ^svc_ok}]} =
            Mux.step(m1, {:reply, %Header{op: 65, client_context: sc}, svc_ok})

          add_params = %{flags: 0, rr_type: 16, rdata: <<1, "x">>, ttl: 60}
          {m3, [{:send, _}]} = Mux.step(m2, {:add_record, :svc1, :c1, add_params})

          err_hdr = %Header{op: 73, client_context: sc, reg_index: 0}
          err_reply = {:async_error, %{flags: 0, interface_index: 0, error: err_code}}

          {%Mux{records: m4_recs, refs: m4_refs} = m4, add_err_actions} =
            Mux.step(m3, {:reply, err_hdr, err_reply})

          # Second child added, cancelled, ref reused for browse, then service cancelled
          {m5, [{:send, _}]} = Mux.step(m4, {:add_record, :svc1, :c2, add_params})
          {m6, [{:send, _}]} = Mux.step(m5, {:cancel, :c2})

          browse =
            {:browse, %{flags: 0, interface_index: 0, regtype: "_http._tcp", domain: "local"}}

          {m7, [{:send, _}]} = Mux.step(m6, {:open, :c2, browse})
          {%Mux{refs: m8_refs}, [{:send, _}]} = Mux.step(m7, {:cancel, :svc1})

          add_err_actions === [{:deliver, :c1, {:error, Frame.error_reason(err_code)}}] and
            m4_recs === %{} and
            Map.has_key?(m4_refs, :svc1) and
            not Map.has_key?(m4_refs, :c1) and
            Map.has_key?(m8_refs, :c2)
        ),
      proof: ~LEAN"""
      exact MuxProofs.service_mutation_error_and_child_cancel_safety err_code requires
      """

    law addrinfo_filters_non_a_aaaa_and_no_such_record(rr_type, flags, ifi, rdata, ttl),
      requires:
        is_integer(rr_type) and rr_type !== 1 and rr_type !== 28 and
          is_integer(flags) and is_integer(ifi) and is_binary(rdata) and is_integer(ttl),
      ensures:
        (
          m0 = %Mux{phase: :connected}

          {m1, [{:send, f1}]} =
            Mux.step(
              m0,
              {:open, :ai,
               {:addrinfo, %{flags: 0, interface_index: 0, protocol: 3, hostname: "host.local."}}}
            )

          {:ok, %Header{client_context: c1}, _} = Header.take(f1)
          reply_hdr = %Header{op: 72, client_context: c1}

          non_addr =
            {:addrinfo_reply,
             %{
               flags: flags,
               interface_index: ifi,
               error: 0,
               hostname: "host.local.",
               rr_type: rr_type,
               rr_class: 1,
               rdata: rdata,
               ttl: ttl
             }}

          missing_aaaa =
            {:addrinfo_reply,
             %{
               flags: 0,
               interface_index: ifi,
               error: Frame.err_no_such_record(),
               hostname: "host.local.",
               rr_type: 28,
               rr_class: 1,
               rdata: <<>>,
               ttl: 0
             }}

          policy_denied =
            {:addrinfo_reply,
             %{
               flags: 0,
               interface_index: 0,
               error: Frame.err_policy_denied(),
               hostname: "host.local.",
               rr_type: 0,
               rr_class: 0,
               rdata: <<>>,
               ttl: 0
             }}

          valid_a =
            {:addrinfo_reply,
             %{
               flags: 2,
               interface_index: 4,
               error: 0,
               hostname: "host.local.",
               rr_type: 1,
               rr_class: 1,
               rdata: <<10, 0, 1, 2>>,
               ttl: 120
             }}

          {m2, a1} = Mux.step(m1, {:reply, reply_hdr, non_addr})
          {m3, a2} = Mux.step(m2, {:reply, reply_hdr, missing_aaaa})
          {m3b, a_pd} = Mux.step(m3, {:reply, reply_hdr, policy_denied})
          {m4, a3} = Mux.step(m3b, {:reply, reply_hdr, valid_a})

          m2 === m1 and a1 === [] and
            m3 === m1 and a2 === [] and
            m3b === m1 and a_pd === [{:deliver, :ai, {:error, :policy_denied}}] and
            m4 === m1 and
            a3 === [
              {:deliver, :ai,
               {:addrinfo,
                %{
                  flags: 2,
                  interface_index: 4,
                  hostname: "host.local.",
                  address: {10, 0, 1, 2},
                  ttl: 120
                }}}
            ]
        ),
      proof: ~LEAN"""
      exact MuxProofs.addrinfo_filters_non_a_aaaa_and_no_such_record rr_type flags ifi rdata ttl requires
      """

    law eof_fanout_releases_pending_sync_and_active_watchers(caller),
      ensures:
        (
          {connecting, _} = Mux.step(Mux.new(), {:start_connection, caller})

          {%Mux{phase: cc_phase, pending_sync_ack: cc_pending}, conn_eof_actions} =
            Mux.step(connecting, :eof)

          {m0, _} = Mux.step(connecting, {:sync_ack, 0})

          browse =
            {:browse, %{flags: 0, interface_index: 0, regtype: "_http._tcp", domain: "local"}}

          {m1, _} = Mux.step(m0, {:open, :w1, browse})
          {m2, _} = Mux.step(m1, {:open, :w2, browse})

          {%Mux{
             phase: ca_phase,
             operations: ca_ops,
             op_order: ca_order,
             refs: ca_refs,
             records: ca_recs,
             claims: ca_claims,
             pending_updates: ca_updates
           } = closed_active, active_eof_actions} = Mux.step(m2, :eof)

          {still_closed, idempotent_actions} = Mux.step(closed_active, :eof)
          {after_open, rejected_actions} = Mux.step(closed_active, {:open, :w3, browse})

          cc_phase === :closed and
            cc_pending === nil and
            conn_eof_actions === [{:reply, caller, {:error, :closed}}] and
            ca_phase === :closed and
            ca_ops === %{} and
            ca_order === [] and
            ca_refs === %{} and
            ca_recs === %{} and
            ca_claims === [] and
            ca_updates === %{} and
            active_eof_actions === [
              {:deliver, :w1, {:error, :closed}},
              {:deliver, :w2, {:error, :closed}}
            ] and
            still_closed === closed_active and
            idempotent_actions === [] and
            after_open === closed_active and
            rejected_actions === [{:deliver, :w3, {:error, :closed}}]
        ),
      proof: ~LEAN"""
      exact MuxProofs.eof_fanout_releases_pending_sync_and_active_watchers caller
      """

    law record_update_preserves_delayed_errors_and_isolates_cancel(err1, err2),
      requires: is_integer(err1) and err1 !== 0 and is_integer(err2) and err2 !== 0,
      ensures:
        (
          m0 = %Mux{phase: :connected}

          rec1 = %{
            flags: Frame.flag_unique(),
            interface_index: 0,
            fullname: "dup.local.",
            rr_type: 1,
            rr_class: 1,
            rdata: <<10, 0, 0, 1>>,
            ttl: 60
          }

          rec2 = %{
            flags: Frame.flag_shared(),
            interface_index: 0,
            fullname: "shared.local.",
            rr_type: 1,
            rr_class: 1,
            rdata: <<10, 0, 0, 1>>,
            ttl: 120
          }

          upd1 = %{flags: 0, rdata: <<10, 0, 0, 2>>, ttl: 60}
          upd2 = %{flags: 0, rdata: <<10, 0, 0, 3>>, ttl: 90}

          {m1, [{:send, f_r1}]} = Mux.step(m0, {:register_record, :r1, rec1})
          {m2, [{:send, f_r2}]} = Mux.step(m1, {:register_record, :r2, rec2})
          {:ok, %Header{client_context: rc1}, _} = Header.take(f_r1)
          {:ok, %Header{client_context: rc2}, _} = Header.take(f_r2)

          {%Mux{next_context_id: nc_after_u1} = m3, [{:send, f_u1a}]} =
            Mux.step(m2, {:update_record, :r1, upd1})

          {%Mux{next_context_id: nc_after_u2} = m4, [{:send, f_u1b}]} =
            Mux.step(m3, {:update_record, :r1, upd2})

          {m5, [{:send, f_u2}]} = Mux.step(m4, {:update_record, :r2, upd1})

          {:ok, %Header{client_context: u1a}, _} = Header.take(f_u1a)
          {:ok, %Header{client_context: u1b}, _} = Header.take(f_u1b)
          {:ok, %Header{client_context: u2}, _} = Header.take(f_u2)

          e2_reply = {:async_error, %{flags: 0, interface_index: 0, error: err2}}
          e1_reply = {:async_error, %{flags: 0, interface_index: 0, error: err1}}

          # Reversed error order for :r1 (update 2's error first, update 1's error second)
          {m6, a_r1_e2} =
            Mux.step(m5, {:reply, %Header{op: 73, client_context: u1b, reg_index: 0}, e2_reply})

          {m7, a_r1_e1} =
            Mux.step(m6, {:reply, %Header{op: 73, client_context: u1a, reg_index: 0}, e1_reply})

          # Independent ref :r2 receives its own error
          {m8, a_r2_e1} =
            Mux.step(m7, {:reply, %Header{op: 73, client_context: u2, reg_index: 0}, e1_reply})

          # Cancel :r1 -> late error for u1a is silently dropped; :r2 remains active until EOF
          {m9, [{:send, _rem1}]} = Mux.step(m8, {:cancel, :r1})

          {m10, a_late_r1} =
            Mux.step(m9, {:reply, %Header{op: 73, client_context: u1a, reg_index: 0}, e1_reply})

          {%Mux{phase: closed_phase, pending_updates: closed_updates} = m11, a_eof} =
            Mux.step(m10, :eof)

          {m12, a_post_eof} =
            Mux.step(m11, {:reply, %Header{op: 73, client_context: u2, reg_index: 0}, e1_reply})

          u1a === u1b and
            u1a !== rc1 and
            u1a !== rc2 and
            u2 !== u1a and
            u2 !== rc1 and
            u2 !== rc2 and
            nc_after_u2 === nc_after_u1 and
            m6 === m5 and
            a_r1_e2 === [{:deliver, :r1, {:error, Frame.error_reason(err2)}}] and
            m7 === m5 and
            a_r1_e1 === [{:deliver, :r1, {:error, Frame.error_reason(err1)}}] and
            m8 === m5 and
            a_r2_e1 === [{:deliver, :r2, {:error, Frame.error_reason(err1)}}] and
            m10 === m9 and
            a_late_r1 === [] and
            closed_phase === :closed and
            closed_updates === %{} and
            a_eof === [{:deliver, :r2, {:error, :closed}}] and
            m12 === m11 and
            a_post_eof === []
        ),
      proof: ~LEAN"""
      exact MuxProofs.record_update_preserves_delayed_errors_and_isolates_cancel err1 err2 requires
      """
  end
end
