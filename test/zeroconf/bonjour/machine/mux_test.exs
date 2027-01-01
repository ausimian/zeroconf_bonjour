defmodule Zeroconf.Bonjour.Machine.MuxTest do
  use ExUnit.Case, async: true

  import Bitwise, only: [band: 2]

  alias Zeroconf.Bonjour.Machine.Mux
  alias Zeroconf.Bonjour.Wire.{Frame, Header}

  defp connected_mux do
    {m1, [{:send, _conn_frame}]} = Mux.step(Mux.new(), {:start_connection, :init_caller})
    {m2, [{:reply, :init_caller, :ok}]} = Mux.step(m1, {:sync_ack, 0})
    m2
  end

  describe "sync ack lifecycle (connection_request and one-shot reconfirm_record)" do
    test "connects on sync_ack 0 and closes on non-zero sync_ack" do
      {m1, [{:send, frame}]} = Mux.step(Mux.new(), {:start_connection, :caller1})
      assert m1.phase == :connecting

      assert {:ok, %Header{op: 1, ipc_flags: 0, datalen: 0}, :connection} =
               Frame.decode_frame(frame)

      {m2, actions} = Mux.step(m1, {:sync_ack, 0})
      assert m2.phase == :connected
      assert actions == [{:reply, :caller1, :ok}]

      {m_err, err_actions} = Mux.step(m1, {:sync_ack, -65_563})
      assert m_err.phase == :closed
      assert err_actions == [{:reply, :caller1, {:error, :service_not_running}}, :close]
    end

    test "one-shot reconfirm_record tracks sync_ack without IPC_FLAGS_NOERRSD and closes" do
      params = %{
        flags: 0,
        interface_index: 4,
        fullname: "host.local.",
        rr_type: Frame.type_a(),
        rr_class: Frame.class_in(),
        rdata: <<192, 168, 1, 50>>
      }

      {m1, [{:send, frame}]} = Mux.step(Mux.new(), {:start_reconfirm, :caller, params})
      assert m1.phase == :reconfirming

      assert {:ok, %Header{op: 9, ipc_flags: 0}, {:reconfirm_record, ^params}} =
               Frame.decode_frame(frame)

      {m2, actions} = Mux.step(m1, {:sync_ack, 0})
      assert m2.phase == :closed
      assert actions == [{:reply, :caller, :ok}, :close]
    end
  end

  describe "client_context and reg_index allocation" do
    test "allocates distinct client_context and reg_index across concurrent operations" do
      m0 = connected_mux()

      browse = {:browse, %{flags: 0, interface_index: 0, regtype: "_http._tcp", domain: "local"}}
      {m1, [{:send, f1}]} = Mux.step(m0, {:open, :ref1, browse})
      {m2, [{:send, f2}]} = Mux.step(m1, {:open, :ref2, browse})

      rec = %{
        flags: Frame.flag_shared(),
        interface_index: 0,
        fullname: "shared.local.",
        rr_type: Frame.type_a(),
        rr_class: Frame.class_in(),
        rdata: <<10, 0, 0, 1>>,
        ttl: 120
      }

      {m3, [{:send, f3}]} = Mux.step(m2, {:register_record, :rec1, rec})
      {_m4, [{:send, f4}]} = Mux.step(m3, {:register_record, :rec2, rec})

      {:ok, h1, {:browse, b1}} = Frame.decode_frame(f1)
      {:ok, h2, _} = Frame.decode_frame(f2)
      {:ok, h3, _} = Frame.decode_frame(f3)
      {:ok, h4, _} = Frame.decode_frame(f4)

      # All subordinate requests set ShareConnection + IPC_FLAGS_NOERRSD
      assert band(b1.flags, Frame.flag_share_connection()) != 0
      assert h1.ipc_flags == Header.ipc_flag_noerrsd()
      assert h3.ipc_flags == Header.ipc_flag_noerrsd()

      # All client_contexts are unique 8-byte non-zero tokens
      contexts = [h1.client_context, h2.client_context, h3.client_context, h4.client_context]
      assert length(Enum.uniq(contexts)) == 4
      refute <<0::64>> in contexts

      # reg_index values are unique and never collide with TXT_RECORD_INDEX
      assert h3.reg_index == 0
      assert h4.reg_index == 1
      refute h3.reg_index == Header.txt_record_index()
      refute h4.reg_index == Header.txt_record_index()
    end
  end

  describe "local Unique record RRSet uniqueness enforcement" do
    test "rejects duplicate Unique record on same shared connection with :collision and frees on cancel" do
      m0 = connected_mux()

      unique_rec = %{
        flags: Frame.flag_unique(),
        interface_index: 4,
        fullname: "MyAlias.local.",
        rr_type: Frame.type_a(),
        rr_class: Frame.class_in(),
        rdata: <<192, 168, 1, 50>>,
        ttl: 120
      }

      {m1, [{:send, _}]} = Mux.step(m0, {:register_record, :r1, unique_rec})

      # Case-insensitive & trailing-dot-insensitive collision on same interface
      dup_rec = %{unique_rec | fullname: "myalias.local"}
      {m2, actions} = Mux.step(m1, {:register_record, :r2, dup_rec})
      assert m2 == m1
      assert actions == [{:deliver, :r2, {:error, :collision}}]

      # Escaped equivalent presentation names collide locally (`\097` == `a`)
      escaped_dup = %{unique_rec | fullname: "\\097lias.local."}

      {m_esc, esc_actions} =
        Mux.step(m1, {:register_record, :r_esc, %{escaped_dup | fullname: "m\\121alias.local."}})

      assert m_esc == m1
      assert esc_actions == [{:deliver, :r_esc, {:error, :collision}}]

      # Trailing escaped dot is preserved and does not match unescaped trailing dot
      assert {:ok, ["foo."]} = Mux.normalize_dns_name("foo\\.")
      assert {:ok, ["foo"]} = Mux.normalize_dns_name("foo.")
      assert {:error, :invalid_escape} = Mux.normalize_dns_name("bad\\12a.local.")

      # Invalid escape in fullname is rejected cleanly
      {m_bad, bad_actions} =
        Mux.step(m1, {:register_record, :r_bad, %{unique_rec | fullname: "bad\\12a.local."}})

      assert m_bad == m1
      assert bad_actions == [{:deliver, :r_bad, {:error, :invalid_escape}}]

      # Interface 0 (all interfaces) overlaps specific interface 4
      any_if_rec = %{unique_rec | interface_index: 0}
      {m2b, actions_b} = Mux.step(m1, {:register_record, :r2b, any_if_rec})
      assert m2b == m1
      assert actions_b == [{:deliver, :r2b, {:error, :collision}}]

      # Different interface index (5 != 4) is allowed
      other_if_rec = %{unique_rec | interface_index: 5}
      {m3, [{:send, _}]} = Mux.step(m1, {:register_record, :r3, other_if_rec})

      # Cancelling :r1 emits remove_record with zero client_context and frees the Unique claim
      {m4, [{:send, rem_frame}]} = Mux.step(m3, {:cancel, :r1})
      {:ok, rem_hdr, {:remove_record, %{flags: 0}}} = Frame.decode_frame(rem_frame)
      assert rem_hdr.client_context == <<0::64>>
      assert rem_hdr.reg_index == 0
      assert rem_hdr.ipc_flags == Header.ipc_flag_noerrsd()

      # Now re-registering :r4 on interface 4 succeeds
      {_m5, [{:send, _}]} = Mux.step(m4, {:register_record, :r4, dup_rec})
    end

    test "rejects Shared record colliding with existing Unique record, and rejects bad scope flags" do
      m0 = connected_mux()

      unique_rec = %{
        flags: Frame.flag_unique(),
        interface_index: 0,
        fullname: "host.local.",
        rr_type: Frame.type_a(),
        rr_class: Frame.class_in(),
        rdata: <<10, 0, 0, 1>>,
        ttl: 120
      }

      {m1, [{:send, _}]} = Mux.step(m0, {:register_record, :r1, unique_rec})

      shared_rec = %{unique_rec | flags: Frame.flag_shared()}

      assert {^m1, [{:deliver, :r2, {:error, :collision}}]} =
               Mux.step(m1, {:register_record, :r2, shared_rec})

      bad_flags_rec = %{unique_rec | flags: 0}

      assert {^m1, [{:deliver, :r3, {:error, :bad_flags}}]} =
               Mux.step(m1, {:register_record, :r3, bad_flags_rec})
    end
  end

  describe "async_error_op (op = 73) correlation" do
    test "correlates by client_context even with reg_index == 0 and releases Unique claim while keeping connection healthy" do
      m0 = connected_mux()

      unique_rec = %{
        flags: Frame.flag_unique(),
        interface_index: 4,
        fullname: "conflict.local.",
        rr_type: Frame.type_a(),
        rr_class: Frame.class_in(),
        rdata: <<10, 0, 0, 9>>,
        ttl: 120
      }

      {m1, [{:send, reg_frame}]} = Mux.step(m0, {:register_record, :r1, unique_rec})
      {:ok, reg_hdr, _} = Frame.decode_frame(reg_frame)

      {m2, [{:send, browse_frame}]} =
        Mux.step(
          m1,
          {:open, :b1,
           {:browse, %{flags: 0, interface_index: 0, regtype: "_http._tcp", domain: "local"}}}
        )

      {:ok, browse_hdr, _} = Frame.decode_frame(browse_frame)

      # Daemon sends async_error_op with reg_index == 0 and r1's client_context
      err_hdr = %Header{op: 73, client_context: reg_hdr.client_context, reg_index: 0}

      err_reply =
        {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_name_conflict()}}

      {m3, actions} = Mux.step(m2, {:reply, err_hdr, err_reply})
      assert m3.phase == :connected
      assert actions == [{:deliver, :r1, {:error, :collision}}]
      assert m3.claims == []

      # Sibling browse op :b1 is still alive and receives replies
      browse_reply =
        {:browse_reply,
         %{
           flags: 2,
           interface_index: 4,
           error: 0,
           name: "Web",
           regtype: "_http._tcp.",
           domain: "local."
         }}

      assert {^m3, [{:deliver, :b1, ^browse_reply}]} =
               Mux.step(
                 m3,
                 {:reply, %Header{op: 66, client_context: browse_hdr.client_context},
                  browse_reply}
               )

      # Because :r1's claim was released, registering conflict.local. again is allowed
      {_m4, [{:send, _}]} = Mux.step(m3, {:register_record, :r2, unique_rec})
    end

    test "sends :cancel for failed subordinate ops (async_error and reg_service_reply error)" do
      m0 = connected_mux()

      browse = {:browse, %{flags: 0, interface_index: 0, regtype: "_http._tcp", domain: "local"}}
      {m1, [{:send, b_frame}]} = Mux.step(m0, {:open, :b1, browse})
      {:ok, b_hdr, _} = Frame.decode_frame(b_frame)

      {m2, actions} =
        Mux.step(
          m1,
          {:reply, %Header{op: 73, client_context: b_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}}}
        )

      assert [{:send, cancel_frame}, {:deliver, :b1, {:error, :bad_param}}] = actions
      assert {:ok, cancel_hdr, :cancel} = Frame.decode_frame(cancel_frame)
      assert cancel_hdr.client_context == b_hdr.client_context
      assert cancel_hdr.ipc_flags == 0
      assert m2.operations == %{}

      # NoAutoRename reg_service_reply collision also sends :cancel to free daemon request_state
      svc =
        {:reg_service,
         %{
           flags: Frame.flag_no_auto_rename(),
           interface_index: 0,
           name: "Dup",
           regtype: "_http._tcp",
           domain: "local",
           host: "",
           port: 4000,
           txt_record: <<>>
         }}

      {m3, [{:send, s_frame}]} = Mux.step(m2, {:open, :svc1, svc})
      {:ok, s_hdr, _} = Frame.decode_frame(s_frame)

      {m4, svc_err_actions} =
        Mux.step(
          m3,
          {:reply, %Header{op: 65, client_context: s_hdr.client_context},
           {:reg_service_reply,
            %{
              flags: 0,
              interface_index: 0,
              error: Frame.err_name_conflict(),
              name: "Dup",
              regtype: "_http._tcp.",
              domain: "local."
            }}}
        )

      assert [{:send, svc_cancel}, {:deliver, :svc1, {:error, :collision}}] = svc_err_actions
      assert {:ok, svc_cancel_hdr, :cancel} = Frame.decode_frame(svc_cancel)
      assert svc_cancel_hdr.client_context == s_hdr.client_context
      assert m4.operations == %{}
    end

    test "failed lightweight mutations on established service keep service alive and target mutation ref" do
      m0 = connected_mux()

      svc =
        {:reg_service,
         %{
           flags: 0,
           interface_index: 0,
           name: "LiveApp",
           regtype: "_http._tcp",
           domain: "local",
           host: "",
           port: 4000,
           txt_record: <<>>
         }}

      {m1, [{:send, s_frame}]} = Mux.step(m0, {:open, :svc1, svc})
      {:ok, s_hdr, _} = Frame.decode_frame(s_frame)

      # Establish service via reg_service_reply(error: 0)
      {m2, [{:deliver, :svc1, {:reg_service_reply, %{error: 0}}}]} =
        Mux.step(
          m1,
          {:reply, %Header{op: 65, client_context: s_hdr.client_context},
           {:reg_service_reply,
            %{
              flags: 2,
              interface_index: 0,
              error: 0,
              name: "LiveApp",
              regtype: "_http._tcp.",
              domain: "local."
            }}}
        )

      # Failed add_record rolls back optimistic child and delivers error to :extra1 without killing :svc1
      {m3, [{:send, _add_frame}]} =
        Mux.step(
          m2,
          {:add_record, :svc1, :extra1, %{flags: 0, rr_type: 16, rdata: <<1, "x">>, ttl: 60}}
        )

      {m4, add_err_actions} =
        Mux.step(
          m3,
          {:reply, %Header{op: 73, client_context: s_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}}}
        )

      assert add_err_actions == [{:deliver, :extra1, {:error, :bad_param}}]
      assert Map.has_key?(m4.operations, s_hdr.client_context)
      assert m4.operations[s_hdr.client_context].children == []
      assert m4.records == %{}
      refute Map.has_key?(m4.refs, :extra1)

      # Failed update_service_txt delivers error to :svc1 without removing :svc1
      {m5, [{:send, _txt_frame}]} = Mux.step(m4, {:update_service_txt, :svc1, <<1, "a">>, 60})

      {m6, txt_err_actions} =
        Mux.step(
          m5,
          {:reply, %Header{op: 73, client_context: s_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}}}
        )

      assert txt_err_actions == [{:deliver, :svc1, {:error, :bad_param}}]
      assert Map.has_key?(m6.operations, s_hdr.client_context)
    end

    test "update_record on standalone reg_record uses non-zero distinct context and correlates async_error" do
      m0 = connected_mux()

      rec = %{
        flags: Frame.flag_unique(),
        interface_index: 0,
        fullname: "standalone.local.",
        rr_type: Frame.type_a(),
        rr_class: Frame.class_in(),
        rdata: <<10, 0, 0, 1>>,
        ttl: 60
      }

      {m1, [{:send, reg_frame}]} = Mux.step(m0, {:register_record, :r1, rec})
      {:ok, reg_hdr, _} = Frame.decode_frame(reg_frame)

      {m2, [{:send, upd_frame}]} =
        Mux.step(m1, {:update_record, :r1, %{flags: 0, rdata: <<10, 0, 0, 2>>, ttl: 120}})

      {:ok, upd_hdr, {:update_record, _}} = Frame.decode_frame(upd_frame)
      assert upd_hdr.client_context != <<0::64>>
      assert upd_hdr.client_context != reg_hdr.client_context
      assert upd_hdr.reg_index == reg_hdr.reg_index

      # async_error for update_record delivers error to :r1 while keeping :r1, its claim,
      # and its stable update route alive until cancellation.
      {m3, err_actions} =
        Mux.step(
          m2,
          {:reply, %Header{op: 73, client_context: upd_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}}}
        )

      assert err_actions == [{:deliver, :r1, {:error, :bad_param}}]
      assert Map.has_key?(m3.operations, reg_hdr.client_context)
      assert length(m3.claims) == 1
      assert Map.has_key?(m3.pending_updates, upd_hdr.client_context)

      {m4, [{:send, _rem_frame}]} = Mux.step(m3, {:cancel, :r1})
      assert m4.pending_updates == %{}
    end

    test "preserves delayed and reversed-order errors across back-to-back updates with O(1) bookkeeping" do
      m0 = connected_mux()

      rec = %{
        flags: Frame.flag_unique(),
        interface_index: 0,
        fullname: "backtoback.local.",
        rr_type: Frame.type_a(),
        rr_class: Frame.class_in(),
        rdata: <<10, 0, 0, 1>>,
        ttl: 60
      }

      {m1, [{:send, reg_frame}]} = Mux.step(m0, {:register_record, :r1, rec})
      {:ok, reg_hdr, _} = Frame.decode_frame(reg_frame)

      {m2, [{:send, upd1_frame}]} =
        Mux.step(m1, {:update_record, :r1, %{flags: 0, rdata: <<10, 0, 0, 2>>, ttl: 60}})

      {:ok, upd1_hdr, _} = Frame.decode_frame(upd1_frame)
      ctx_after_first = m2.next_context_id

      {m3, [{:send, upd2_frame}]} =
        Mux.step(m2, {:update_record, :r1, %{flags: 0, rdata: <<10, 0, 0, 3>>, ttl: 90}})

      {:ok, upd2_hdr, _} = Frame.decode_frame(upd2_frame)

      # Stable per-record routing reuses the same non-zero update context and keeps O(1) state.
      assert upd1_hdr.client_context == upd2_hdr.client_context
      assert upd1_hdr.client_context != reg_hdr.client_context
      assert upd1_hdr.client_context != <<0::64>>
      assert m3.next_context_id == ctx_after_first
      assert map_size(m3.pending_updates) == 1

      # Deliver errors in reversed order (update 2 error first, update 1 error second).
      {m4, err2_actions} =
        Mux.step(
          m3,
          {:reply, %Header{op: 73, client_context: upd2_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: -65_539}}}
        )

      assert err2_actions == [{:deliver, :r1, {:error, :no_memory}}]

      {m5, err1_actions} =
        Mux.step(
          m4,
          {:reply, %Header{op: 73, client_context: upd1_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}}}
        )

      assert err1_actions == [{:deliver, :r1, {:error, :bad_param}}]
      assert Map.has_key?(m5.operations, reg_hdr.client_context)
      assert length(m5.claims) == 1

      # Many silent successful updates keep pending_updates strictly bounded to 1 entry.
      m_many =
        Enum.reduce(1..50, m5, fn i, acc ->
          {next, [{:send, frame}]} =
            Mux.step(acc, {:update_record, :r1, %{flags: 0, rdata: <<10, 0, 0, i>>, ttl: 120}})

          {:ok, hdr, _} = Frame.decode_frame(frame)
          assert hdr.client_context == upd1_hdr.client_context
          next
        end)

      assert map_size(m_many.pending_updates) == 1
      assert m_many.next_context_id == ctx_after_first
    end

    test "isolates update errors across independent refs, cancellation, ref reuse, fatal error, and eof" do
      m0 = connected_mux()

      rec1 = %{
        flags: Frame.flag_unique(),
        interface_index: 0,
        fullname: "rec1.local.",
        rr_type: Frame.type_a(),
        rr_class: Frame.class_in(),
        rdata: <<10, 0, 1, 1>>,
        ttl: 60
      }

      rec2 = %{rec1 | fullname: "rec2.local.", rdata: <<10, 0, 2, 1>>}

      {m1, [{:send, reg1_f}]} = Mux.step(m0, {:register_record, :r1, rec1})
      {m2, [{:send, reg2_f}]} = Mux.step(m1, {:register_record, :r2, rec2})
      {:ok, reg1_hdr, _} = Frame.decode_frame(reg1_f)
      {:ok, reg2_hdr, _} = Frame.decode_frame(reg2_f)

      {m3, [{:send, u1_f}]} =
        Mux.step(m2, {:update_record, :r1, %{flags: 0, rdata: <<10, 0, 1, 2>>, ttl: 60}})

      {m4, [{:send, u2_f}]} =
        Mux.step(m3, {:update_record, :r2, %{flags: 0, rdata: <<10, 0, 2, 2>>, ttl: 60}})

      {:ok, u1_hdr, _} = Frame.decode_frame(u1_f)
      {:ok, u2_hdr, _} = Frame.decode_frame(u2_f)

      contexts = [
        reg1_hdr.client_context,
        reg2_hdr.client_context,
        u1_hdr.client_context,
        u2_hdr.client_context
      ]

      assert length(Enum.uniq(contexts)) == 4
      assert map_size(m4.pending_updates) == 2

      # Interleaved errors route strictly to each record's own ref.
      {m5, a2} =
        Mux.step(
          m4,
          {:reply, %Header{op: 73, client_context: u2_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}}}
        )

      assert a2 == [{:deliver, :r2, {:error, :bad_param}}]

      {m6, a1} =
        Mux.step(
          m5,
          {:reply, %Header{op: 73, client_context: u1_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: -65_539}}}
        )

      assert a1 == [{:deliver, :r1, {:error, :no_memory}}]

      # Cancelling :r1 drops u1_ctx; late error for u1_ctx is dropped even after :r1 ref is reused.
      {m7, [{:send, _rem1}]} = Mux.step(m6, {:cancel, :r1})
      assert map_size(m7.pending_updates) == 1
      refute Map.has_key?(m7.pending_updates, u1_hdr.client_context)

      assert {^m7, []} =
               Mux.step(
                 m7,
                 {:reply, %Header{op: 73, client_context: u1_hdr.client_context, reg_index: 0},
                  {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}}}
               )

      # Re-registering :r1 allocates a fresh update context; stale u1_ctx still never delivers.
      {m8, [{:send, _reg1b}]} = Mux.step(m7, {:register_record, :r1, rec1})

      {m9, [{:send, u1b_f}]} =
        Mux.step(m8, {:update_record, :r1, %{flags: 0, rdata: <<10, 0, 1, 9>>, ttl: 60}})

      {:ok, u1b_hdr, _} = Frame.decode_frame(u1b_f)
      assert u1b_hdr.client_context != u1_hdr.client_context

      assert {^m9, []} =
               Mux.step(
                 m9,
                 {:reply, %Header{op: 73, client_context: u1_hdr.client_context, reg_index: 0},
                  {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}}}
               )

      # Fatal reg_record async_error on reg2_ctx removes :r2 AND purges u2_ctx.
      {m10, fatal_r2} =
        Mux.step(
          m9,
          {:reply, %Header{op: 73, client_context: reg2_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_name_conflict()}}}
        )

      assert fatal_r2 == [{:deliver, :r2, {:error, :collision}}]
      refute Map.has_key?(m10.pending_updates, u2_hdr.client_context)

      assert {^m10, []} =
               Mux.step(
                 m10,
                 {:reply, %Header{op: 73, client_context: u2_hdr.client_context, reg_index: 0},
                  {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}}}
               )

      # EOF clears remaining pending_updates and drops late errors.
      {m_closed, eof_actions} = Mux.step(m10, :eof)
      assert m_closed.phase == :closed
      assert m_closed.pending_updates == %{}
      assert eof_actions == [{:deliver, :r1, {:error, :closed}}]

      assert {^m_closed, []} =
               Mux.step(
                 m_closed,
                 {:reply, %Header{op: 73, client_context: u1b_hdr.client_context, reg_index: 0},
                  {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}}}
               )
    end
  end

  describe "addrinfo_reply_op filtering" do
    test "filters CNAME and per-family NoSuchRecord without aborting active resolution" do
      m0 = connected_mux()

      {m1, [{:send, req_frame}]} =
        Mux.step(
          m0,
          {:open, :ai1,
           {:addrinfo, %{flags: 0, interface_index: 0, protocol: 3, hostname: "alias.local."}}}
        )

      {:ok, req_hdr, _} = Frame.decode_frame(req_frame)
      reply_hdr = %Header{op: 72, client_context: req_hdr.client_context}

      # 1. CNAME intermediate is silently filtered
      cname =
        {:addrinfo_reply,
         %{
           flags: 2,
           interface_index: 4,
           error: 0,
           hostname: "alias.local.",
           rr_type: Frame.type_cname(),
           rr_class: 1,
           rdata: <<4, "host", 5, "local", 0>>,
           ttl: 120
         }}

      assert {^m1, []} = Mux.step(m1, {:reply, reply_hdr, cname})

      # 2. Per-family AAAA NoSuchRecord (-65554) is silently filtered
      aaaa_missing =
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
         }}

      assert {^m1, []} = Mux.step(m1, {:reply, reply_hdr, aaaa_missing})

      # 2b. PolicyDenied / Timeout with rr_type == 0 MUST be delivered, not swallowed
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

      assert {^m1, [{:deliver, :ai1, {:error, :policy_denied}}]} =
               Mux.step(m1, {:reply, reply_hdr, policy_denied})

      # 3. Valid A and AAAA records are delivered as :inet.ip_address() tuples
      a_reply =
        {:addrinfo_reply,
         %{
           flags: 2,
           interface_index: 4,
           error: 0,
           hostname: "host.local.",
           rr_type: Frame.type_a(),
           rr_class: 1,
           rdata: <<192, 168, 1, 50>>,
           ttl: 120
         }}

      assert {^m1,
              [
                {:deliver, :ai1,
                 {:addrinfo,
                  %{
                    flags: 2,
                    interface_index: 4,
                    hostname: "host.local.",
                    address: {192, 168, 1, 50},
                    ttl: 120
                  }}}
              ]} = Mux.step(m1, {:reply, reply_hdr, a_reply})

      aaaa_reply =
        {:addrinfo_reply,
         %{
           flags: 2,
           interface_index: 4,
           error: 0,
           hostname: "host.local.",
           rr_type: Frame.type_aaaa(),
           rr_class: 1,
           rdata: <<0xFE80::16, 0::16, 0::16, 0::16, 0::16, 0::16, 0::16, 1::16>>,
           ttl: 120
         }}

      assert {^m1,
              [
                {:deliver, :ai1,
                 {:addrinfo,
                  %{
                    flags: 2,
                    interface_index: 4,
                    hostname: "host.local.",
                    address: {0xFE80, 0, 0, 0, 0, 0, 0, 1},
                    ttl: 120
                  }}}
              ]} = Mux.step(m1, {:reply, reply_hdr, aaaa_reply})
    end
  end

  describe "service TXT update and add_record lifecycle" do
    test "updates service TXT via TXT_RECORD_INDEX and cleans up child add_record on service cancel" do
      m0 = connected_mux()

      svc =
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

      {m1, [{:send, svc_frame}]} = Mux.step(m0, {:open, :svc1, svc})
      {:ok, svc_hdr, _} = Frame.decode_frame(svc_frame)

      {m1_reg, [{:deliver, :svc1, {:reg_service_reply, %{error: 0}}}]} =
        Mux.step(
          m1,
          {:reply, %Header{op: 65, client_context: svc_hdr.client_context},
           {:reg_service_reply,
            %{
              flags: 2,
              interface_index: 0,
              error: 0,
              name: "App",
              regtype: "_http._tcp.",
              domain: "local."
            }}}
        )

      # Update service TXT with empty binary normalizes to <<0>>
      {m2, [{:send, upd_frame}]} = Mux.step(m1_reg, {:update_service_txt, :svc1, <<>>, 120})
      {:ok, upd_hdr, {:update_record, %{rdata: <<0>>, ttl: 120}}} = Frame.decode_frame(upd_frame)
      assert upd_hdr.client_context == svc_hdr.client_context
      assert upd_hdr.reg_index == Header.txt_record_index()

      # Add extra record onto :svc1
      {m3, [{:send, add_frame}]} =
        Mux.step(
          m2,
          {:add_record, :svc1, :extra1, %{flags: 0, rr_type: 16, rdata: <<1, "x">>, ttl: 60}}
        )

      {:ok, add_hdr, {:add_record, _}} = Frame.decode_frame(add_frame)
      assert add_hdr.client_context == svc_hdr.client_context
      assert add_hdr.reg_index == 0

      # Cancelling :svc1 removes both :svc1 and its child :extra1 from refs/records
      {m4, [{:send, cancel_frame}]} = Mux.step(m3, {:cancel, :svc1})
      {:ok, cancel_hdr, :cancel} = Frame.decode_frame(cancel_frame)
      assert cancel_hdr.client_context == svc_hdr.client_context
      assert m4.operations == %{}
      assert m4.records == %{}
      assert m4.refs == %{}
    end

    test "cancelling an add_record child removes it from service_op.children and does not corrupt reused refs" do
      m0 = connected_mux()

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

      {m1, [{:send, svc_frame}]} = Mux.step(m0, {:open, :svc1, svc})
      {:ok, svc_hdr, _} = Frame.decode_frame(svc_frame)

      {m1_reg, [{:deliver, :svc1, {:reg_service_reply, %{error: 0}}}]} =
        Mux.step(
          m1,
          {:reply, %Header{op: 65, client_context: svc_hdr.client_context},
           {:reg_service_reply,
            %{
              flags: 2,
              interface_index: 0,
              error: 0,
              name: "App",
              regtype: "_http._tcp.",
              domain: "local."
            }}}
        )

      {m2, [{:send, _add_frame}]} =
        Mux.step(
          m1_reg,
          {:add_record, :svc1, :reusable_ref,
           %{flags: 0, rr_type: 16, rdata: <<1, "x">>, ttl: 60}}
        )

      # Cancel child record; children list on :svc1 must be cleaned
      {m3, [{:send, rem_frame}]} = Mux.step(m2, {:cancel, :reusable_ref})

      assert {:ok, %Header{reg_index: 0}, {:remove_record, %{flags: 0}}} =
               Frame.decode_frame(rem_frame)

      assert m3.operations[svc_hdr.client_context].children == []
      refute Map.has_key?(m3.refs, :reusable_ref)

      # Reuse :reusable_ref for an unrelated browse op
      browse = {:browse, %{flags: 0, interface_index: 0, regtype: "_http._tcp", domain: "local"}}
      {m4, [{:send, _browse_frame}]} = Mux.step(m3, {:open, :reusable_ref, browse})
      assert Map.has_key?(m4.refs, :reusable_ref)

      # Cancelling :svc1 must NOT delete the unrelated :reusable_ref from mux.refs
      {m5, [{:send, _svc_cancel}]} = Mux.step(m4, {:cancel, :svc1})
      assert Map.has_key?(m5.refs, :reusable_ref)
      assert map_size(m5.operations) == 1
    end

    test "service-attached add_record updates preserve consecutive errors with bounded count and handle interleaved TXT & cancel" do
      m0 = connected_mux()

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

      {m1, [{:send, svc_frame}]} = Mux.step(m0, {:open, :svc1, svc})
      {:ok, svc_hdr, _} = Frame.decode_frame(svc_frame)

      {m2, [{:deliver, :svc1, {:reg_service_reply, %{error: 0}}}]} =
        Mux.step(
          m1,
          {:reply, %Header{op: 65, client_context: svc_hdr.client_context},
           {:reg_service_reply,
            %{
              flags: 2,
              interface_index: 0,
              error: 0,
              name: "App",
              regtype: "_http._tcp.",
              domain: "local."
            }}}
        )

      {m3, [{:send, _add_frame}]} =
        Mux.step(
          m2,
          {:add_record, :svc1, :child1, %{flags: 0, rr_type: 16, rdata: <<1, "a">>, ttl: 60}}
        )

      # Updating :child1 while add_record(:child1) is unconfirmed transitions permanently to :ambiguous.
      {m4, [{:send, _u1}]} =
        Mux.step(m3, {:update_record, :child1, %{flags: 0, rdata: <<1, "b">>, ttl: 60}})

      {m5, [{:send, _u2}]} =
        Mux.step(m4, {:update_record, :child1, %{flags: 0, rdata: <<1, "c">>, ttl: 90}})

      assert m5.operations[svc_hdr.client_context].last_mutation == :ambiguous

      {m6, e1_actions} =
        Mux.step(
          m5,
          {:reply, %Header{op: 73, client_context: svc_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: -65_539}}}
        )

      assert e1_actions == [{:deliver, :svc1, {:error, :no_memory}}]
      assert m6.operations[svc_hdr.client_context].last_mutation == :ambiguous

      {m7, e2_actions} =
        Mux.step(
          m6,
          {:reply, %Header{op: 73, client_context: svc_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}}}
        )

      assert e2_actions == [{:deliver, :svc1, {:error, :bad_param}}]
      assert m7.operations[svc_hdr.client_context].last_mutation == :ambiguous

      # Interleaved service TXT update keeps :ambiguous; errors route to :svc1 without killing it.
      {m8, [{:send, _txt_frame}]} =
        Mux.step(m7, {:update_service_txt, :svc1, <<1, "t">>, 0})

      assert m8.operations[svc_hdr.client_context].last_mutation == :ambiguous

      {m9, txt_e1} =
        Mux.step(
          m8,
          {:reply, %Header{op: 73, client_context: svc_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}}}
        )

      {m10, txt_e2} =
        Mux.step(
          m9,
          {:reply, %Header{op: 73, client_context: svc_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: -65_539}}}
        )

      assert txt_e1 == [{:deliver, :svc1, {:error, :bad_param}}]
      assert txt_e2 == [{:deliver, :svc1, {:error, :no_memory}}]
      assert m10.operations[svc_hdr.client_context].last_mutation == :ambiguous

      # Once ambiguous, child cancel remains :ambiguous so late errors route to :svc1 without misrouting.
      {m11, [{:send, _u3}]} =
        Mux.step(m10, {:update_record, :child1, %{flags: 0, rdata: <<1, "z">>, ttl: 60}})

      {m12, [{:send, _rem}]} = Mux.step(m11, {:cancel, :child1})
      refute Map.has_key?(m12.refs, :child1)
      assert m12.operations[svc_hdr.client_context].last_mutation == :ambiguous

      {m13, late_e1} =
        Mux.step(
          m12,
          {:reply, %Header{op: 73, client_context: svc_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}}}
        )

      assert late_e1 == [{:deliver, :svc1, {:error, :bad_param}}]

      {m14, late_e2} =
        Mux.step(
          m13,
          {:reply, %Header{op: 73, client_context: svc_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: -65_539}}}
        )

      assert late_e2 == [{:deliver, :svc1, {:error, :no_memory}}]
      assert Map.has_key?(m14.operations, svc_hdr.client_context)
    end

    test "interleaved child mutations mark service :ambiguous and never misattribute or remove another child" do
      m0 = connected_mux()

      svc =
        {:reg_service,
         %{
           flags: 0,
           interface_index: 0,
           name: "InterleavedApp",
           regtype: "_http._tcp",
           domain: "local",
           host: "",
           port: 4000,
           txt_record: <<>>
         }}

      {m1, [{:send, svc_frame}]} = Mux.step(m0, {:open, :svc1, svc})
      {:ok, svc_hdr, _} = Frame.decode_frame(svc_frame)

      {m2, [{:deliver, :svc1, {:reg_service_reply, %{error: 0}}}]} =
        Mux.step(
          m1,
          {:reply, %Header{op: 65, client_context: svc_hdr.client_context},
           {:reg_service_reply,
            %{
              flags: 2,
              interface_index: 0,
              error: 0,
              name: "InterleavedApp",
              regtype: "_http._tcp.",
              domain: "local."
            }}}
        )

      # Case 1: update child A twice -> add child B -> delayed error from A routes to :svc1
      # and MUST NOT remove child B (subsequent updates to child B remain valid).
      {m3, [{:send, _}]} =
        Mux.step(
          m2,
          {:add_record, :svc1, :child_a, %{flags: 0, rr_type: 16, rdata: <<1, "a">>, ttl: 60}}
        )

      {m4, [{:send, _}]} =
        Mux.step(m3, {:update_record, :child_a, %{flags: 0, rdata: <<2, "a1">>, ttl: 60}})

      {m5, [{:send, _}]} =
        Mux.step(m4, {:update_record, :child_a, %{flags: 0, rdata: <<2, "a2">>, ttl: 60}})

      {m6, [{:send, _}]} =
        Mux.step(
          m5,
          {:add_record, :svc1, :child_b, %{flags: 0, rr_type: 16, rdata: <<1, "b">>, ttl: 60}}
        )

      assert m6.operations[svc_hdr.client_context].last_mutation == :ambiguous

      {m7, delayed_a_err} =
        Mux.step(
          m6,
          {:reply, %Header{op: 73, client_context: svc_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}}}
        )

      assert delayed_a_err == [{:deliver, :svc1, {:error, :bad_param}}]
      assert Map.has_key?(m7.refs, :child_b)
      assert Map.has_key?(m7.refs, :child_a)

      # Case 2: update child B twice after A -> delayed errors route to :svc1, never misattributed to B.
      {m8, [{:send, _}]} =
        Mux.step(m7, {:update_record, :child_b, %{flags: 0, rdata: <<2, "b1">>, ttl: 60}})

      {m9, [{:send, _}]} =
        Mux.step(m8, {:update_record, :child_b, %{flags: 0, rdata: <<2, "b2">>, ttl: 60}})

      assert m9.operations[svc_hdr.client_context].last_mutation == :ambiguous

      {m10, err1} =
        Mux.step(
          m9,
          {:reply, %Header{op: 73, client_context: svc_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: -65_539}}}
        )

      {m11, err2} =
        Mux.step(
          m10,
          {:reply, %Header{op: 73, client_context: svc_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}}}
        )

      assert err1 == [{:deliver, :svc1, {:error, :no_memory}}]
      assert err2 == [{:deliver, :svc1, {:error, :bad_param}}]
      assert Map.has_key?(m11.refs, :child_a)
      assert Map.has_key?(m11.refs, :child_b)
    end

    test "service last_mutation never resets prematurely to nil across TXT bursts, add+update, or >64 overflow" do
      err_reply = {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_bad_param()}}
      child_params = %{flags: 0, rr_type: 16, rdata: <<1, "b">>, ttl: 60}

      open_registered_service = fn ->
        m0 = connected_mux()

        svc =
          {:reg_service,
           %{
             flags: 0,
             interface_index: 0,
             name: "ExactCount",
             regtype: "_http._tcp",
             domain: "local",
             host: "",
             port: 4000,
             txt_record: <<>>
           }}

        {m1, [{:send, svc_frame}]} = Mux.step(m0, {:open, :svc1, svc})
        {:ok, svc_hdr, _} = Frame.decode_frame(svc_frame)

        {m2, [{:deliver, :svc1, {:reg_service_reply, %{error: 0}}}]} =
          Mux.step(
            m1,
            {:reply, %Header{op: 65, client_context: svc_hdr.client_context},
             {:reg_service_reply,
              %{
                flags: 2,
                interface_index: 0,
                error: 0,
                name: "ExactCount",
                regtype: "_http._tcp.",
                domain: "local."
              }}}
          )

        {m2, svc_hdr.client_context}
      end

      # Case 1: update_service_txt x2 -> 1 error -> add_record(B) -> 2nd error => B stays valid & updatable.
      {m0, sc1} = open_registered_service.()
      err_hdr1 = %Header{op: 73, client_context: sc1, reg_index: 0}

      {m1, [{:send, _}]} = Mux.step(m0, {:update_service_txt, :svc1, <<1, "1">>, 0})
      {m2, [{:send, _}]} = Mux.step(m1, {:update_service_txt, :svc1, <<1, "2">>, 0})
      assert m2.operations[sc1].last_mutation == {:update_txt, 2}

      {m3, [{:deliver, :svc1, {:error, :bad_param}}]} =
        Mux.step(m2, {:reply, err_hdr1, err_reply})

      assert m3.operations[sc1].last_mutation == {:update_txt, 1}

      {m4, [{:send, _}]} = Mux.step(m3, {:add_record, :svc1, :child_b, child_params})
      assert m4.operations[sc1].last_mutation == :ambiguous

      {m5, [{:deliver, :svc1, {:error, :bad_param}}]} =
        Mux.step(m4, {:reply, err_hdr1, err_reply})

      assert Map.has_key?(m5.refs, :child_b)

      assert {_, [{:send, _}]} =
               Mux.step(m5, {:update_record, :child_b, %{flags: 0, rdata: <<1, "x">>, ttl: 60}})

      # Case 1b: update_service_txt x65 -> 64 errors -> add_record(B) -> 65th error => B stays valid.
      {t0, sc1b} = open_registered_service.()
      err_hdr1b = %Header{op: 73, client_context: sc1b, reg_index: 0}

      t64 =
        Enum.reduce(1..64, t0, fn i, acc ->
          {next, [{:send, _}]} = Mux.step(acc, {:update_service_txt, :svc1, <<1, i>>, 0})
          next
        end)

      assert t64.operations[sc1b].last_mutation == {:update_txt, 64}

      {t65, [{:send, _}]} = Mux.step(t64, {:update_service_txt, :svc1, <<1, 65>>, 0})
      assert t65.operations[sc1b].last_mutation == :ambiguous

      t_after_64_errs =
        Enum.reduce(1..64, t65, fn _, acc ->
          {next, [{:deliver, :svc1, {:error, :bad_param}}]} =
            Mux.step(acc, {:reply, err_hdr1b, err_reply})

          next
        end)

      assert t_after_64_errs.operations[sc1b].last_mutation == :ambiguous

      {t_b, [{:send, _}]} =
        Mux.step(t_after_64_errs, {:add_record, :svc1, :child_b, child_params})

      {t_after_65th, [{:deliver, :svc1, {:error, :bad_param}}]} =
        Mux.step(t_b, {:reply, err_hdr1b, err_reply})

      assert Map.has_key?(t_after_65th.refs, :child_b)

      assert {_, [{:send, _}]} =
               Mux.step(
                 t_after_65th,
                 {:update_record, :child_b, %{flags: 0, rdata: <<1, "x">>, ttl: 60}}
               )

      # Case 2: add_record(A) -> update_record(A) -> 1 error -> add_record(B) -> 2nd error => B stays valid.
      {a0, sc2} = open_registered_service.()
      err_hdr2 = %Header{op: 73, client_context: sc2, reg_index: 0}

      {a1, [{:send, _}]} = Mux.step(a0, {:add_record, :svc1, :child_a, child_params})

      {a2, [{:send, _}]} =
        Mux.step(a1, {:update_record, :child_a, %{flags: 0, rdata: <<1, "a">>, ttl: 60}})

      assert a2.operations[sc2].last_mutation == :ambiguous

      {a3, [{:deliver, :svc1, {:error, :bad_param}}]} =
        Mux.step(a2, {:reply, err_hdr2, err_reply})

      {a4, [{:send, _}]} = Mux.step(a3, {:add_record, :svc1, :child_b, child_params})

      {a5, [{:deliver, :svc1, {:error, :bad_param}}]} =
        Mux.step(a4, {:reply, err_hdr2, err_reply})

      assert Map.has_key?(a5.refs, :child_b)

      assert {_, [{:send, _}]} =
               Mux.step(a5, {:update_record, :child_b, %{flags: 0, rdata: <<1, "y">>, ttl: 60}})

      # Case 3: update_record(A) x65 -> 64 errors -> add_record(B) -> 65th error => B stays valid.
      # Test both from clean last_mutation: nil (exercising the exact 64 -> :ambiguous overflow)
      # and from normal add_record(A) flow.
      {u0, sc3} = open_registered_service.()
      err_hdr3 = %Header{op: 73, client_context: sc3, reg_index: 0}
      {u1, [{:send, _}]} = Mux.step(u0, {:add_record, :svc1, :child_a, child_params})

      # Direct cap-64 overflow check starting from last_mutation: nil on an existing child_a.
      u1_clean = %{u1 | operations: Map.update!(u1.operations, sc3, &%{&1 | last_mutation: nil})}

      u64 =
        Enum.reduce(1..64, u1_clean, fn i, acc ->
          {next, [{:send, _}]} =
            Mux.step(acc, {:update_record, :child_a, %{flags: 0, rdata: <<1, i>>, ttl: 60}})

          next
        end)

      assert u64.operations[sc3].last_mutation == {:update_record, :child_a, 64}

      {u65, [{:send, _}]} =
        Mux.step(u64, {:update_record, :child_a, %{flags: 0, rdata: <<1, 65>>, ttl: 60}})

      assert u65.operations[sc3].last_mutation == :ambiguous

      u_after_64_errs =
        Enum.reduce(1..64, u65, fn _, acc ->
          {next, [{:deliver, :svc1, {:error, :bad_param}}]} =
            Mux.step(acc, {:reply, err_hdr3, err_reply})

          next
        end)

      assert u_after_64_errs.operations[sc3].last_mutation == :ambiguous

      {u_b, [{:send, _}]} =
        Mux.step(u_after_64_errs, {:add_record, :svc1, :child_b, child_params})

      {u_after_65th, [{:deliver, :svc1, {:error, :bad_param}}]} =
        Mux.step(u_b, {:reply, err_hdr3, err_reply})

      assert Map.has_key?(u_after_65th.refs, :child_b)

      assert {_, [{:send, _}]} =
               Mux.step(
                 u_after_65th,
                 {:update_record, :child_b, %{flags: 0, rdata: <<1, "z">>, ttl: 60}}
               )
    end

    test "rejects service mutations before reg_service_reply and cleanly removes unconfirmed service on collision" do
      m0 = connected_mux()

      svc =
        {:reg_service,
         %{
           flags: Frame.flag_no_auto_rename(),
           interface_index: 0,
           name: "Pending",
           regtype: "_http._tcp",
           domain: "local",
           host: "",
           port: 4000,
           txt_record: <<>>
         }}

      {m1, [{:send, svc_frame}]} = Mux.step(m0, {:open, :svc1, svc})
      {:ok, svc_hdr, _} = Frame.decode_frame(svc_frame)

      child_params = %{flags: 0, rr_type: 16, rdata: <<1, "b">>, ttl: 60}

      # Pre-confirmation TXT update and add_record are rejected without mutating state or sending frames.
      assert {^m1, [{:deliver, :svc1, {:error, :invalid_state}}]} =
               Mux.step(m1, {:update_service_txt, :svc1, <<1, "1">>, 0})

      assert {^m1, [{:deliver, :child_b, {:error, :invalid_state}}]} =
               Mux.step(m1, {:add_record, :svc1, :child_b, child_params})

      # Initial registration collision cancels and removes the unconfirmed service cleanly.
      {m2, actions} =
        Mux.step(
          m1,
          {:reply, %Header{op: 73, client_context: svc_hdr.client_context, reg_index: 0},
           {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_name_conflict()}}}
        )

      assert [{:send, cancel_frame}, {:deliver, :svc1, {:error, :collision}}] = actions

      assert {:ok, %Header{op: 63, client_context: ctx}, :cancel} =
               Frame.decode_frame(cancel_frame)

      assert ctx == svc_hdr.client_context
      assert m2.operations == %{}
      assert m2.refs == %{}

      # Subsequent add_record on the failed service rejects with :bad_reference.
      assert {^m2, [{:deliver, :child_b, {:error, :bad_reference}}]} =
               Mux.step(m2, {:add_record, :svc1, :child_b, child_params})
    end
  end

  describe "daemon EOF (:eof) fan-out" do
    test "notifies pending sync caller during :connecting" do
      {m1, _} = Mux.step(Mux.new(), {:start_connection, :init_caller})
      {closed, actions} = Mux.step(m1, :eof)
      assert closed.phase == :closed
      assert actions == [{:reply, :init_caller, {:error, :closed}}]
      assert {^closed, []} = Mux.step(closed, :eof)
    end

    test "notifies and releases all active watchers and registrations in deterministic order" do
      m0 = connected_mux()
      browse = {:browse, %{flags: 0, interface_index: 0, regtype: "_http._tcp", domain: "local"}}

      rec = %{
        flags: Frame.flag_unique(),
        interface_index: 0,
        fullname: "eof.local.",
        rr_type: 1,
        rr_class: 1,
        rdata: <<127, 0, 0, 1>>,
        ttl: 60
      }

      {m1, _} = Mux.step(m0, {:open, :op1, browse})
      {m2, _} = Mux.step(m1, {:register_record, :op2, rec})
      {m3, _} = Mux.step(m2, {:open, :op3, browse})

      {closed, actions} = Mux.step(m3, :eof)
      assert closed.phase == :closed
      assert closed.operations == %{}
      assert closed.op_order == []
      assert closed.refs == %{}
      assert closed.records == %{}
      assert closed.claims == []

      assert actions == [
               {:deliver, :op1, {:error, :closed}},
               {:deliver, :op2, {:error, :closed}},
               {:deliver, :op3, {:error, :closed}}
             ]

      # Closed mux rejects new requests without emitting :send
      assert {^closed, [{:deliver, :op4, {:error, :closed}}]} =
               Mux.step(closed, {:open, :op4, browse})
    end
  end
end
