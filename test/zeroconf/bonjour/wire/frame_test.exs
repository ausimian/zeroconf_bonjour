defmodule Zeroconf.Bonjour.Wire.FrameTest do
  use ExUnit.Case, async: true

  import Bitwise, only: [bor: 2]

  alias Zeroconf.Bonjour.Wire.{Frame, Header}

  @ctx <<1, 2, 3, 4, 5, 6, 7, 8>>

  describe "request encode/decode round-trips" do
    test "round-trips all supported request types with datalen == byte_size(payload)" do
      requests = [
        :connection,
        :cancel,
        {:reg_service,
         %{
           flags: Frame.flag_no_auto_rename(),
           interface_index: 0,
           name: "My App",
           regtype: "_http._tcp",
           domain: "local",
           host: "",
           port: 4000,
           txt_record: <<9, "version=1", 3, "tls">>
         }},
        {:browse,
         %{
           flags: Frame.flag_share_connection(),
           interface_index: 4,
           regtype: "_http._tcp",
           domain: "local"
         }},
        {:resolve,
         %{
           flags: Frame.flag_share_connection(),
           interface_index: 4,
           name: "My.App",
           regtype: "_http._tcp.",
           domain: "local."
         }},
        {:addrinfo,
         %{
           flags: Frame.flag_share_connection(),
           interface_index: 0,
           protocol: bor(Frame.protocol_ipv4(), Frame.protocol_ipv6()),
           hostname: "myhost.local."
         }},
        {:query,
         %{
           flags: Frame.flag_share_connection(),
           interface_index: 0,
           name: "myalias.local.",
           rr_type: Frame.type_txt(),
           rr_class: Frame.class_in()
         }},
        {:enumeration,
         %{
           flags: bor(Frame.flag_share_connection(), Frame.flag_browse_domains()),
           interface_index: 0
         }},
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
        {:add_record,
         %{
           flags: 0,
           rr_type: Frame.type_txt(),
           rdata: <<5, "a=123">>,
           ttl: 60
         }},
        {:update_record,
         %{
           flags: 0,
           rdata: <<5, "b=456">>,
           ttl: 120
         }},
        {:remove_record, %{flags: 0}},
        {:reconfirm_record,
         %{
           flags: 0,
           interface_index: 4,
           fullname: "myalias.local.",
           rr_type: Frame.type_a(),
           rr_class: Frame.class_in(),
           rdata: <<192, 168, 1, 50>>
         }}
      ]

      for req <- requests do
        assert {:ok, wire} = Frame.encode_request(req, client_context: @ctx, reg_index: 7)
        assert {:ok, hdr, payload} = Header.take(wire)
        assert hdr.datalen == byte_size(payload)
        assert hdr.client_context == @ctx
        assert hdr.reg_index == 7
        assert {:ok, ^hdr, ^req} = Frame.decode_frame(wire)
      end
    end

    test "normalizes empty TXT record to canonical RFC 6763 <<0>> on reg_service encode" do
      req =
        {:reg_service,
         %{
           flags: 0,
           interface_index: 0,
           name: "EmptyTXT",
           regtype: "_http._tcp",
           domain: "local",
           host: "",
           port: 8080,
           txt_record: <<>>
         }}

      assert {:ok, wire} = Frame.encode_request(req)
      assert {:ok, _hdr, {:reg_service, decoded}} = Frame.decode_frame(wire)
      assert decoded.txt_record == <<0>>
    end
  end

  describe "Phase 1 spike IPC flag rules" do
    test "defaults to IPC_FLAGS_NOERRSD for shared/record ops and 0 for connection/cancel/reconfirm" do
      {:ok, conn_wire} = Frame.encode_request(:connection)
      {:ok, conn_hdr, _} = Header.take(conn_wire)
      assert conn_hdr.ipc_flags == 0

      {:ok, cancel_wire} = Frame.encode_request(:cancel)
      {:ok, cancel_hdr, _} = Header.take(cancel_wire)
      assert cancel_hdr.ipc_flags == 0

      {:ok, reconf_wire} =
        Frame.encode_request(
          {:reconfirm_record,
           %{
             flags: 0,
             interface_index: 0,
             fullname: "a.local.",
             rr_type: 1,
             rr_class: 1,
             rdata: <<1, 2, 3, 4>>
           }}
        )

      {:ok, reconf_hdr, _} = Header.take(reconf_wire)
      assert reconf_hdr.ipc_flags == 0

      {:ok, browse_wire} =
        Frame.encode_request(
          {:browse, %{flags: 0, interface_index: 0, regtype: "_http._tcp", domain: "local"}}
        )

      {:ok, browse_hdr, _} = Header.take(browse_wire)
      assert browse_hdr.ipc_flags == Header.ipc_flag_noerrsd()
    end

    test "rejects combining IPC_FLAGS_NOREPLY with IPC_FLAGS_NOERRSD" do
      bad_flags = bor(Header.ipc_flag_noreply(), Header.ipc_flag_noerrsd())

      assert {:error, :invalid_ipc_flags} =
               Frame.encode_request(
                 {:browse,
                  %{flags: 0, interface_index: 0, regtype: "_http._tcp", domain: "local"}},
                 ipc_flags: bad_flags
               )
    end

    test "forbids ctrl_path when IPC_FLAGS_NOERRSD is set, and permits it when unset" do
      req = {:remove_record, %{flags: 0}}

      assert {:error, :ctrl_path_forbidden_with_noerrsd} =
               Frame.encode_request(req, ipc_flags: Header.ipc_flag_noerrsd(), ctrl_path: "")

      assert {:ok, wire} = Frame.encode_request(req, ipc_flags: 0, ctrl_path: "")
      assert {:ok, hdr, payload} = Header.take(wire)
      assert payload == <<0, 0::32>>
      assert {:ok, ^req} = Frame.decode_request(hdr, payload, true)
    end

    test "rejects embedded NUL bytes in C-strings" do
      assert {:error, :embedded_nul} =
               Frame.encode_request(
                 {:browse,
                  %{flags: 0, interface_index: 0, regtype: "_http\0._tcp", domain: "local"}}
               )
    end
  end

  describe "reply encode/decode and trailing TLVs" do
    test "round-trips all supported reply types and ignores trailing TLV bytes" do
      replies = [
        {:enumeration_reply, %{flags: 2, interface_index: 0, error: 0, domain: "local."}},
        {:reg_service_reply,
         %{
           flags: 2,
           interface_index: 0,
           error: 0,
           name: "My App",
           regtype: "_http._tcp.",
           domain: "local."
         }},
        {:browse_reply,
         %{
           flags: 2,
           interface_index: 4,
           error: 0,
           name: "Printer",
           regtype: "_ipp._tcp.",
           domain: "local."
         }},
        {:resolve_reply,
         %{
           flags: 0,
           interface_index: 4,
           error: 0,
           fullname: "My\\.App\\032Name._http._tcp.local.",
           target: "macbook.local.",
           port: 4000,
           txt_record: <<3, "a=1">>
         }},
        {:query_reply,
         %{
           flags: 2,
           interface_index: 4,
           error: 0,
           name: "host.local.",
           rr_type: 16,
           rr_class: 1,
           rdata: <<0>>,
           ttl: 120
         }},
        {:reg_record_reply, %{flags: 0, interface_index: 4, error: 0}},
        {:addrinfo_reply,
         %{
           flags: 2,
           interface_index: 4,
           error: 0,
           hostname: "host.local.",
           rr_type: 1,
           rr_class: 1,
           rdata: <<192, 168, 1, 50>>,
           ttl: 120
         }},
        {:async_error, %{flags: 0, interface_index: 0, error: -65_548}}
      ]

      trailing_tlvs = <<0, 5, 0, 4, 1, 2, 3, 4>>

      for reply <- replies do
        assert {:ok, wire} =
                 Frame.encode_reply(
                   reply,
                   @ctx,
                   0,
                   Header.ipc_flag_trailing_tlvs(),
                   trailing_tlvs
                 )

        assert {:ok, hdr, payload} = Header.take(wire)
        assert hdr.datalen == byte_size(payload)
        assert {:ok, ^reply} = Frame.decode_reply(hdr, payload)
      end
    end

    test "async_error encodes exact 18-byte daemon payload layout" do
      {:ok, wire} =
        Frame.encode_reply({:async_error, %{flags: 0, interface_index: 0, error: -65_548}}, @ctx)

      {:ok, hdr, payload} = Header.take(wire)
      assert hdr.op == 73
      assert hdr.datalen == 18
      assert payload == <<0::32, 0::32, -65_548::signed-big-32, 0, 0, 0::16, 0::16>>
    end

    test "decode_reply is total on truncated/malformed payloads and never raises" do
      for op <- [64, 65, 66, 67, 68, 69, 72, 73, 999] do
        hdr = %Header{op: op}
        assert {:error, _} = Frame.decode_reply(hdr, <<>>)
        assert {:error, _} = Frame.decode_reply(hdr, <<0, 1, 2, 3>>)
      end

      # Truncated after 12-byte callback header (unterminated string or short tail)
      for op <- [64, 65, 66, 67, 68, 72] do
        hdr = %Header{op: op}
        assert {:error, _} = Frame.decode_reply(hdr, <<0::32, 0::32, 0::32, "no_nul">>)
      end

      # resolve_reply with txt_len exceeding remaining bytes
      assert {:error, :truncated_payload} =
               Frame.decode_reply(
                 %Header{op: 67},
                 <<0::32, 0::32, 0::32, "a", 0, "b", 0, 80::16, 50::16, "short">>
               )
    end
  end

  describe "DNS-escaped label and fullname helpers" do
    test "escapes, unescapes, and splits fullnames without breaking on escaped dots" do
      assert Frame.escape_label("My.App \\1") == "My\\.App\\032\\\\1"
      assert {:ok, "My.App \\1"} = Frame.unescape_label("My\\.App\\032\\\\1")

      assert {:ok, ["My.App Name", "_http", "_tcp", "local"]} =
               Frame.split_escaped_fullname("My\\.App\\032Name._http._tcp.local.")

      assert {:error, :invalid_escape} = Frame.unescape_label("trailing\\")
      assert {:error, :invalid_escape} = Frame.unescape_label("\\999")
      assert {:error, :invalid_escape} = Frame.unescape_label("\\12a")
      assert {:error, :invalid_escape} = Frame.unescape_label("\\9")
      assert {:error, :invalid_escape} = Frame.unescape_label("\\12")
      assert {:error, :invalid_escape} = Frame.unescape_label("a.b")
      assert {:error, :invalid_escape} = Frame.split_escaped_fullname("bad\\999.local.")
      assert {:error, :invalid_escape} = Frame.split_escaped_fullname("bad\\12a.local.")
      assert {:error, :invalid_escape} = Frame.split_escaped_fullname("bad\\9.local.")
      assert {:error, :invalid_escape} = Frame.split_escaped_fullname("")
      assert {:error, :invalid_escape} = Frame.split_escaped_fullname(".")
      assert {:error, :invalid_escape} = Frame.split_escaped_fullname(".local.")
      assert {:error, :invalid_escape} = Frame.split_escaped_fullname("a..local.")
      assert {:error, :invalid_escape} = Frame.split_escaped_fullname("a.local..")
      assert {:ok, ["foo."]} = Frame.split_escaped_fullname("foo\\.")
      assert {:ok, ["alias", "local"]} = Frame.split_escaped_fullname("\\097lias.local.")
    end
  end

  describe "error_reason/1" do
    test "maps known DNSServiceErrorType values and falls back to {:code, n}" do
      assert Frame.error_reason(0) == :ok
      assert Frame.error_reason(-65_548) == :collision
      assert Frame.error_reason(-65_554) == :no_such_record
      assert Frame.error_reason(-65_563) == :service_not_running
      assert Frame.error_reason(-65_568) == :timeout
      assert Frame.error_reason(-65_569) == :defunct_connection
      assert Frame.error_reason(-65_570) == :policy_denied
      assert Frame.error_reason(-99_999) == {:code, -99_999}
    end
  end
end
