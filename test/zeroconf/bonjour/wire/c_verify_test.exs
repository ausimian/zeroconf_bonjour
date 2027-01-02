defmodule Zeroconf.Bonjour.Wire.CVerifyTest do
  # CVerify compiles/runs Apple's C ABI harness via System.cmd (~20 subprocesses);
  # keep async: false so OS subprocess bursts don't starve timing-sensitive BEAM tests.
  use ExUnit.Case, async: false

  import Bitwise, only: [bor: 2]

  alias Zeroconf.Bonjour.Test.CVerify
  alias Zeroconf.Bonjour.Wire.{Deframer, Frame, Header}

  @ctx <<0x01, 0x23, 0x45, 0x67, 0x89, 0xAB, 0xCD, 0xEF>>

  describe "Apple dnssd_ipc.h & dns_sd.h C ABI verification" do
    test "matches sizeof(ipc_msg_hdr), offsets, op codes, flags, and error codes" do
      assert :ok == CVerify.abi_check!()
    end
  end

  describe "Elixir-encoded packets decoded by Apple's C dnssd_ipc.c" do
    test "connection and cancel requests" do
      {:ok, conn_bin} = Frame.encode_request(:connection, client_context: @ctx)
      decoded = CVerify.decode!(conn_bin)
      assert decoded["version"] == 1
      assert decoded["datalen"] == 0
      assert decoded["ipc_flags"] == 0
      assert decoded["op"] == 1
      assert decoded["client_context"] == @ctx
      assert decoded["remaining_bytes"] == 0

      {:ok, cancel_bin} = Frame.encode_request(:cancel, client_context: @ctx)
      decoded_cancel = CVerify.decode!(cancel_bin)
      assert decoded_cancel["op"] == 63
      assert decoded_cancel["datalen"] == 0
      assert decoded_cancel["client_context"] == @ctx
      assert decoded_cancel["remaining_bytes"] == 0
    end

    test "reg_service request (including RFC 6763 empty TXT <<0>>)" do
      {:ok, bin} =
        Frame.encode_request(
          {:reg_service,
           %{
             flags: bor(Frame.flag_share_connection(), Frame.flag_no_auto_rename()),
             interface_index: 4,
             name: "My App",
             regtype: "_http._tcp,_admin",
             domain: "local",
             host: "",
             port: 4000,
             txt_record: <<>>
           }},
          client_context: @ctx
        )

      d = CVerify.decode!(bin)
      assert d["op"] == 5
      assert d["ipc_flags"] == Header.ipc_flag_noerrsd()
      assert d["client_context"] == @ctx
      assert d["flags"] == bor(Frame.flag_share_connection(), Frame.flag_no_auto_rename())
      assert d["interface_index"] == 4
      assert d["name"] == "My App"
      assert d["regtype"] == "_http._tcp,_admin"
      assert d["domain"] == "local"
      assert d["host"] == ""
      assert d["port"] == 4000
      assert d["txt_len"] == 1
      assert d["txt_record"] == <<0>>
      assert d["remaining_bytes"] == 0
    end

    test "browse, resolve, addrinfo, query, and enumeration requests" do
      {:ok, browse_bin} =
        Frame.encode_request(
          {:browse,
           %{
             flags: Frame.flag_share_connection(),
             interface_index: 0,
             regtype: "_services._dns-sd._udp",
             domain: "local"
           }},
          client_context: @ctx
        )

      d = CVerify.decode!(browse_bin)
      assert d["op"] == 6
      assert d["regtype"] == "_services._dns-sd._udp"
      assert d["domain"] == "local"
      assert d["remaining_bytes"] == 0

      {:ok, resolve_bin} =
        Frame.encode_request(
          {:resolve,
           %{
             flags: Frame.flag_share_connection(),
             interface_index: 5,
             name: "My.Service",
             regtype: "_http._tcp.",
             domain: "local."
           }},
          client_context: @ctx
        )

      d = CVerify.decode!(resolve_bin)
      assert d["op"] == 7
      assert d["name"] == "My.Service"
      assert d["regtype"] == "_http._tcp."
      assert d["domain"] == "local."
      assert d["remaining_bytes"] == 0

      {:ok, addrinfo_bin} =
        Frame.encode_request(
          {:addrinfo,
           %{
             flags: Frame.flag_share_connection(),
             interface_index: 0,
             protocol: bor(Frame.protocol_ipv4(), Frame.protocol_ipv6()),
             hostname: "macbook.local."
           }},
          client_context: @ctx
        )

      d = CVerify.decode!(addrinfo_bin)
      assert d["op"] == 15
      assert d["protocol"] == 3
      assert d["hostname"] == "macbook.local."
      assert d["remaining_bytes"] == 0

      {:ok, query_bin} =
        Frame.encode_request(
          {:query,
           %{
             flags: Frame.flag_share_connection(),
             interface_index: 0,
             name: "50.1.168.192.in-addr.arpa.",
             rr_type: Frame.type_ptr(),
             rr_class: Frame.class_in()
           }},
          client_context: @ctx
        )

      d = CVerify.decode!(query_bin)
      assert d["op"] == 8
      assert d["name"] == "50.1.168.192.in-addr.arpa."
      assert d["rr_type"] == 12
      assert d["rr_class"] == 1
      assert d["remaining_bytes"] == 0

      {:ok, enum_bin} =
        Frame.encode_request(
          {:enumeration,
           %{
             flags: bor(Frame.flag_share_connection(), Frame.flag_browse_domains()),
             interface_index: 0
           }},
          client_context: @ctx
        )

      d = CVerify.decode!(enum_bin)
      assert d["op"] == 4
      assert d["flags"] == bor(Frame.flag_share_connection(), Frame.flag_browse_domains())
      assert d["remaining_bytes"] == 0
    end

    test "reg_record, add_record, update_record, remove_record, and reconfirm_record requests" do
      {:ok, reg_rec_bin} =
        Frame.encode_request(
          {:reg_record,
           %{
             flags: Frame.flag_unique(),
             interface_index: 4,
             fullname: "myalias.local.",
             rr_type: Frame.type_a(),
             rr_class: Frame.class_in(),
             rdata: <<192, 168, 1, 50>>,
             ttl: 120
           }},
          client_context: @ctx,
          reg_index: 3
        )

      d = CVerify.decode!(reg_rec_bin)
      assert d["op"] == 2
      assert d["reg_index"] == 3
      assert d["fullname"] == "myalias.local."
      assert d["rr_type"] == 1
      assert d["rr_class"] == 1
      assert d["rdlen"] == 4
      assert d["rdata"] == <<192, 168, 1, 50>>
      assert d["ttl"] == 120
      assert d["remaining_bytes"] == 0

      {:ok, add_rec_bin} =
        Frame.encode_request(
          {:add_record, %{flags: 0, rr_type: Frame.type_txt(), rdata: <<3, "a=1">>, ttl: 90}},
          client_context: @ctx,
          reg_index: 4
        )

      d = CVerify.decode!(add_rec_bin)
      assert d["op"] == 10
      assert d["reg_index"] == 4
      assert d["rr_type"] == 16
      assert d["rdata"] == <<3, "a=1">>
      assert d["ttl"] == 90
      assert d["remaining_bytes"] == 0

      {:ok, upd_rec_bin} =
        Frame.encode_request(
          {:update_record, %{flags: 0, rdata: <<3, "b=2">>, ttl: 60}},
          client_context: @ctx,
          reg_index: Header.txt_record_index()
        )

      d = CVerify.decode!(upd_rec_bin)
      assert d["op"] == 11
      assert d["reg_index"] == 0xFFFF_FFFF
      assert d["rdata"] == <<3, "b=2">>
      assert d["ttl"] == 60
      assert d["remaining_bytes"] == 0

      {:ok, rem_rec_bin} =
        Frame.encode_request(
          {:remove_record, %{flags: 0}},
          client_context: <<0::64>>,
          reg_index: 3,
          ipc_flags: 0,
          ctrl_path: ""
        )

      d = CVerify.decode!(rem_rec_bin, ctrl_path: true)
      assert d["op"] == 3
      assert d["ipc_flags"] == 0
      assert d["ctrl_path"] == ""
      assert d["reg_index"] == 3
      assert d["remaining_bytes"] == 0

      {:ok, reconf_bin} =
        Frame.encode_request(
          {:reconfirm_record,
           %{
             flags: 0,
             interface_index: 4,
             fullname: "myalias.local.",
             rr_type: Frame.type_a(),
             rr_class: Frame.class_in(),
             rdata: <<192, 168, 1, 50>>
           }}
        )

      d = CVerify.decode!(reconf_bin)
      assert d["op"] == 9
      assert d["ipc_flags"] == 0
      assert d["fullname"] == "myalias.local."
      assert d["rdata"] == <<192, 168, 1, 50>>
      assert d["remaining_bytes"] == 0
    end

    test "async_error_op packet decoded by Apple's C decoder" do
      {:ok, err_bin} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: Frame.err_name_conflict()}},
          @ctx,
          0
        )

      d = CVerify.decode!(err_bin)
      assert d["op"] == 73
      assert d["datalen"] == 18
      assert d["client_context"] == @ctx
      assert d["reg_index"] == 0
      assert d["error"] == -65_548
      assert d["stub_port"] == 0
      assert d["stub_txt_len"] == 0
      assert d["remaining_bytes"] == 0
    end
  end

  describe "Apple C-encoded reply samples decoded by Elixir Deframer & Frame" do
    test "decodes escaped resolve_reply, trailing-TLV query_reply, addrinfo, and async_error stream" do
      s1 = CVerify.emit_sample!("resolve_reply_escaped")
      s2 = CVerify.emit_sample!("query_reply_trailing_tlvs")
      s3 = CVerify.emit_sample!("addrinfo_reply_a")
      s4 = CVerify.emit_sample!("addrinfo_reply_cname")
      s5 = CVerify.emit_sample!("async_error_conflict")

      stream = <<0::signed-big-32, s1::binary, s2::binary, s3::binary, s4::binary, s5::binary>>

      assert {:ok, events, next} =
               Deframer.feed_decoded(Deframer.new(expect_sync_ack: true), stream)

      assert next.mode == :frame
      assert next.data == <<>>

      assert [
               {:sync_ack, 0},
               {:reply, _,
                {:resolve_reply,
                 %{
                   fullname: "My\\.App\\032Name._http._tcp.local.",
                   target: "macbook.local.",
                   port: 4000,
                   txt_record: <<5, "v=1.0", 3, "tls">>
                 }}},
               {:reply, %{ipc_flags: 2},
                {:query_reply,
                 %{
                   name: "myalias.local.",
                   rr_type: 1,
                   rr_class: 1,
                   rdata: <<192, 168, 1, 50>>,
                   ttl: 120
                 }}},
               {:reply, _,
                {:addrinfo_reply,
                 %{
                   hostname: "host.local.",
                   rr_type: 1,
                   rdata: <<10, 0, 1, 42>>,
                   ttl: 120
                 }}},
               {:reply, _,
                {:addrinfo_reply,
                 %{
                   hostname: "alias.local.",
                   rr_type: 5
                 }}},
               {:reply, %{op: 73, reg_index: 0},
                {:async_error, %{flags: 0, interface_index: 0, error: -65_548}}}
             ] = events
    end
  end
end
