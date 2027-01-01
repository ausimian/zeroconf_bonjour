defmodule Zeroconf.Bonjour.WireLawsTest do
  use ExUnit.Case, async: true
  use Lynx.Case

  @moduletag timeout: 120_000

  import Bitwise, only: [band: 2]

  alias Zeroconf.Bonjour.Wire.{Deframer, Frame, Header}

  laws "Header" do
    postlude "postlude/header"

    law header_roundtrip(version, datalen, ipc_flags, op, client_context, reg_index),
      requires:
        is_integer(version) and version >= 0 and version <= 0xFFFF_FFFF and
          is_integer(datalen) and datalen >= 0 and datalen <= 0xFFFF_FFFF and
          is_integer(ipc_flags) and ipc_flags >= 0 and ipc_flags <= 0xFFFF_FFFF and
          is_integer(op) and op >= 0 and op <= 0xFFFF_FFFF and
          is_binary(client_context) and byte_size(client_context) === 8 and
          is_integer(reg_index) and reg_index >= 0 and reg_index <= 0xFFFF_FFFF,
      ensures:
        (
          hdr = %Header{
            version: version,
            datalen: datalen,
            ipc_flags: ipc_flags,
            op: op,
            client_context: client_context,
            reg_index: reg_index
          }

          case Header.encode(hdr) do
            {:ok, bin} -> byte_size(bin) === 28 and Header.decode(bin) === {:ok, hdr}
            _ -> false
          end
        ),
      proof: ~LEAN"""
      exact HeaderProofs.header_roundtrip version datalen ipc_flags op client_context reg_index requires
      """

    law header_take_preserves_trailing(
          version,
          datalen,
          ipc_flags,
          op,
          client_context,
          reg_index,
          trailing
        ),
        requires:
          is_integer(version) and version >= 0 and version <= 0xFFFF_FFFF and
            is_integer(datalen) and datalen >= 0 and datalen <= 0xFFFF_FFFF and
            is_integer(ipc_flags) and ipc_flags >= 0 and ipc_flags <= 0xFFFF_FFFF and
            is_integer(op) and op >= 0 and op <= 0xFFFF_FFFF and
            is_binary(client_context) and byte_size(client_context) === 8 and
            is_integer(reg_index) and reg_index >= 0 and reg_index <= 0xFFFF_FFFF and
            is_binary(trailing),
        ensures:
          (
            hdr = %Header{
              version: version,
              datalen: datalen,
              ipc_flags: ipc_flags,
              op: op,
              client_context: client_context,
              reg_index: reg_index
            }

            case Header.encode(hdr) do
              {:ok, bin} ->
                Header.take(<<bin::binary, trailing::binary>>) === {:ok, hdr, trailing}

              _ ->
                false
            end
          ),
        proof: ~LEAN"""
        exact HeaderProofs.header_take_preserves_trailing version datalen ipc_flags op client_context reg_index trailing requires
        """

    law header_decode_total(bin),
      requires: is_binary(bin),
      ensures:
        (case Header.decode(bin) do
           {:ok, %Header{client_context: ctx}} -> byte_size(bin) === 28 and byte_size(ctx) === 8
           {:error, :invalid_header_size} -> byte_size(bin) !== 28
           _ -> false
         end),
      proof: ~LEAN"""
      exact HeaderProofs.header_decode_total bin requires
      """
  end

  laws "Frame.Requests" do
    postlude "postlude/frame_requests"
    termination_suffix &Zeroconf.Bonjour.Wire.Frame.nul_free?/1, ~LEAN"partial_fixpoint"
    termination_suffix &Zeroconf.Bonjour.Wire.Frame.find_nul/2, ~LEAN"partial_fixpoint"

    law connection_and_cancel_roundtrip_and_datalen(ctx, reg_index),
      requires:
        is_binary(ctx) and byte_size(ctx) === 8 and
          is_integer(reg_index) and reg_index >= 0 and reg_index <= 0xFFFF_FFFF,
      ensures:
        (
          conn_ok =
            case Frame.encode_request(:connection, ctx, reg_index, 0) do
              {:ok, wire} ->
                case Header.take(wire) do
                  {:ok, %Header{op: 1, datalen: datalen} = hdr, payload} ->
                    datalen === byte_size(payload) and
                      datalen === 0 and
                      Frame.decode_frame(wire) === {:ok, hdr, :connection}

                  _ ->
                    false
                end

              _ ->
                false
            end

          cancel_ok =
            case Frame.encode_request(:cancel, ctx, reg_index, 0) do
              {:ok, wire} ->
                case Header.take(wire) do
                  {:ok, %Header{op: 63, datalen: datalen} = hdr, payload} ->
                    datalen === byte_size(payload) and
                      datalen === 0 and
                      Frame.decode_frame(wire) === {:ok, hdr, :cancel}

                  _ ->
                    false
                end

              _ ->
                false
            end

          conn_ok and cancel_ok
        ),
      proof: ~LEAN"""
      exact FrameRequestProofs.connection_and_cancel_roundtrip_and_datalen ctx reg_index requires
      """

    law reg_service_empty_txt_canonical(ctx, flags, ifi, name, regtype, domain, host, port),
      requires:
        is_binary(ctx) and byte_size(ctx) === 8 and
          is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
          is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF and
          is_binary(name) and Frame.nul_free?(name) and
          is_binary(regtype) and Frame.nul_free?(regtype) and
          is_binary(domain) and Frame.nul_free?(domain) and
          is_binary(host) and Frame.nul_free?(host) and
          is_integer(port) and port >= 0 and port <= 0xFFFF and
          17 + byte_size(name) + byte_size(regtype) + byte_size(domain) + byte_size(host) <=
            0xFFFF_FFFF,
      ensures:
        (
          req =
            {:reg_service,
             %{
               flags: flags,
               interface_index: ifi,
               name: name,
               regtype: regtype,
               domain: domain,
               host: host,
               port: port,
               txt_record: <<>>
             }}

          expected =
            {:reg_service,
             %{
               flags: flags,
               interface_index: ifi,
               name: name,
               regtype: regtype,
               domain: domain,
               host: host,
               port: port,
               txt_record: <<0>>
             }}

          case Frame.encode_request(req, ctx, 0, Header.ipc_flag_noerrsd()) do
            {:ok, wire} ->
              case Header.take(wire) do
                {:ok, %Header{datalen: datalen} = hdr, payload} ->
                  datalen === byte_size(payload) and
                    Frame.decode_frame(wire) === {:ok, hdr, expected}

                _ ->
                  false
              end

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact FrameRequestProofs.reg_service_empty_txt_canonical ctx flags ifi name regtype domain host port requires
      """

    law reg_service_nonempty_txt_roundtrip_and_datalen(
          ctx,
          flags,
          ifi,
          name,
          regtype,
          domain,
          host,
          port,
          txt_record
        ),
        requires:
          is_binary(ctx) and byte_size(ctx) === 8 and
            is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
            is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF and
            is_binary(name) and Frame.nul_free?(name) and
            is_binary(regtype) and Frame.nul_free?(regtype) and
            is_binary(domain) and Frame.nul_free?(domain) and
            is_binary(host) and Frame.nul_free?(host) and
            is_integer(port) and port >= 0 and port <= 0xFFFF and
            is_binary(txt_record) and byte_size(txt_record) >= 1 and
            byte_size(txt_record) <= 0xFFFF and
            16 + byte_size(name) + byte_size(regtype) + byte_size(domain) + byte_size(host) +
              byte_size(txt_record) <= 0xFFFF_FFFF,
        ensures:
          (
            req =
              {:reg_service,
               %{
                 flags: flags,
                 interface_index: ifi,
                 name: name,
                 regtype: regtype,
                 domain: domain,
                 host: host,
                 port: port,
                 txt_record: txt_record
               }}

            case Frame.encode_request(req, ctx, 0, Header.ipc_flag_noerrsd()) do
              {:ok, wire} ->
                case Header.take(wire) do
                  {:ok, %Header{op: 5, datalen: datalen} = hdr, payload} ->
                    datalen === byte_size(payload) and
                      Frame.decode_frame(wire) === {:ok, hdr, req}

                  _ ->
                    false
                end

              _ ->
                false
            end
          ),
        proof: ~LEAN"""
        exact FrameRequestProofs.reg_service_nonempty_txt_roundtrip_and_datalen ctx flags ifi name regtype domain host port txt_record requires
        """

    law browse_request_roundtrip_and_datalen(ctx, reg_index, flags, ifi, regtype, domain),
      requires:
        is_binary(ctx) and byte_size(ctx) === 8 and
          is_integer(reg_index) and reg_index >= 0 and reg_index <= 0xFFFF_FFFF and
          is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
          is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF and
          is_binary(regtype) and Frame.nul_free?(regtype) and
          is_binary(domain) and Frame.nul_free?(domain) and
          10 + byte_size(regtype) + byte_size(domain) <= 0xFFFF_FFFF,
      ensures:
        (
          req = {:browse, %{flags: flags, interface_index: ifi, regtype: regtype, domain: domain}}

          case Frame.encode_request(req, ctx, reg_index, Header.ipc_flag_noerrsd()) do
            {:ok, wire} ->
              case Header.take(wire) do
                {:ok,
                 %Header{datalen: datalen, client_context: hdr_ctx, reg_index: hdr_reg} = hdr,
                 payload} ->
                  datalen === byte_size(payload) and
                    hdr_ctx === ctx and
                    hdr_reg === reg_index and
                    Frame.decode_frame(wire) === {:ok, hdr, req}

                _ ->
                  false
              end

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact FrameRequestProofs.browse_request_roundtrip_and_datalen ctx reg_index flags ifi regtype domain requires
      """

    law resolve_request_roundtrip_and_datalen(ctx, flags, ifi, name, regtype, domain),
      requires:
        is_binary(ctx) and byte_size(ctx) === 8 and
          is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
          is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF and
          is_binary(name) and Frame.nul_free?(name) and
          is_binary(regtype) and Frame.nul_free?(regtype) and
          is_binary(domain) and Frame.nul_free?(domain) and
          11 + byte_size(name) + byte_size(regtype) + byte_size(domain) <= 0xFFFF_FFFF,
      ensures:
        (
          req =
            {:resolve,
             %{flags: flags, interface_index: ifi, name: name, regtype: regtype, domain: domain}}

          case Frame.encode_request(req, ctx, 0, Header.ipc_flag_noerrsd()) do
            {:ok, wire} ->
              case Header.take(wire) do
                {:ok, %Header{op: 7, datalen: datalen} = hdr, payload} ->
                  datalen === byte_size(payload) and
                    Frame.decode_frame(wire) === {:ok, hdr, req}

                _ ->
                  false
              end

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact FrameRequestProofs.resolve_request_roundtrip_and_datalen ctx flags ifi name regtype domain requires
      """

    law addrinfo_request_roundtrip_and_datalen(ctx, flags, ifi, protocol, hostname),
      requires:
        is_binary(ctx) and byte_size(ctx) === 8 and
          is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
          is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF and
          is_integer(protocol) and protocol >= 0 and protocol <= 0xFFFF_FFFF and
          is_binary(hostname) and Frame.nul_free?(hostname) and
          13 + byte_size(hostname) <= 0xFFFF_FFFF,
      ensures:
        (
          req =
            {:addrinfo,
             %{flags: flags, interface_index: ifi, protocol: protocol, hostname: hostname}}

          case Frame.encode_request(req, ctx, 0, Header.ipc_flag_noerrsd()) do
            {:ok, wire} ->
              case Header.take(wire) do
                {:ok, %Header{op: 15, datalen: datalen} = hdr, payload} ->
                  datalen === byte_size(payload) and
                    Frame.decode_frame(wire) === {:ok, hdr, req}

                _ ->
                  false
              end

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact FrameRequestProofs.addrinfo_request_roundtrip_and_datalen ctx flags ifi protocol hostname requires
      """

    law query_request_roundtrip_and_datalen(ctx, flags, ifi, name, rr_type, rr_class),
      requires:
        is_binary(ctx) and byte_size(ctx) === 8 and
          is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
          is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF and
          is_binary(name) and Frame.nul_free?(name) and
          is_integer(rr_type) and rr_type >= 0 and rr_type <= 0xFFFF and
          is_integer(rr_class) and rr_class >= 0 and rr_class <= 0xFFFF and
          13 + byte_size(name) <= 0xFFFF_FFFF,
      ensures:
        (
          req =
            {:query,
             %{
               flags: flags,
               interface_index: ifi,
               name: name,
               rr_type: rr_type,
               rr_class: rr_class
             }}

          case Frame.encode_request(req, ctx, 0, Header.ipc_flag_noerrsd()) do
            {:ok, wire} ->
              case Header.take(wire) do
                {:ok, %Header{op: 8, datalen: datalen} = hdr, payload} ->
                  datalen === byte_size(payload) and
                    Frame.decode_frame(wire) === {:ok, hdr, req}

                _ ->
                  false
              end

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact FrameRequestProofs.query_request_roundtrip_and_datalen ctx flags ifi name rr_type rr_class requires
      """

    law enumeration_request_roundtrip_and_datalen(ctx, flags, ifi),
      requires:
        is_binary(ctx) and byte_size(ctx) === 8 and
          is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
          is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF,
      ensures:
        (
          req = {:enumeration, %{flags: flags, interface_index: ifi}}

          case Frame.encode_request(req, ctx, 0, Header.ipc_flag_noerrsd()) do
            {:ok, wire} ->
              case Header.take(wire) do
                {:ok, %Header{op: 4, datalen: datalen} = hdr, payload} ->
                  datalen === byte_size(payload) and
                    datalen === 8 and
                    Frame.decode_frame(wire) === {:ok, hdr, req}

                _ ->
                  false
              end

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact FrameRequestProofs.enumeration_request_roundtrip_and_datalen ctx flags ifi requires
      """

    law rejects_noreply_combined_with_noerrsd(ctx, reg_index, ipc_flags, req_flags),
      requires:
        is_integer(ipc_flags) and ipc_flags >= 0 and ipc_flags <= 0xFFFF_FFFF and
          band(ipc_flags, 1) !== 0 and band(ipc_flags, 4) !== 0,
      ensures:
        Frame.encode_request({:remove_record, %{flags: req_flags}}, ctx, reg_index, ipc_flags) ===
          {:error, :invalid_ipc_flags},
      proof: ~LEAN"""
      exact FrameRequestProofs.rejects_noreply_combined_with_noerrsd ctx reg_index ipc_flags req_flags requires
      """

    law rejects_ctrl_path_with_noerrsd(ctx, reg_index, ipc_flags, ctrl_path, req_flags),
      requires:
        is_integer(ipc_flags) and ipc_flags >= 0 and ipc_flags <= 0xFFFF_FFFF and
          band(ipc_flags, 1) === 0 and band(ipc_flags, 4) !== 0 and
          is_binary(ctrl_path),
      ensures:
        Frame.encode_request(
          {:remove_record, %{flags: req_flags}},
          ctx,
          reg_index,
          ipc_flags,
          ctrl_path
        ) === {:error, :ctrl_path_forbidden_with_noerrsd},
      proof: ~LEAN"""
      exact FrameRequestProofs.rejects_ctrl_path_with_noerrsd ctx reg_index ipc_flags ctrl_path req_flags requires
      """
  end

  laws "Frame.RecordRequests" do
    postlude "postlude/frame_records"
    termination_suffix &Zeroconf.Bonjour.Wire.Frame.nul_free?/1, ~LEAN"partial_fixpoint"
    termination_suffix &Zeroconf.Bonjour.Wire.Frame.find_nul/2, ~LEAN"partial_fixpoint"

    law reg_record_request_roundtrip_and_datalen(
          ctx,
          reg_index,
          flags,
          ifi,
          fullname,
          rr_type,
          rr_class,
          rdata,
          ttl
        ),
        requires:
          is_binary(ctx) and byte_size(ctx) === 8 and
            is_integer(reg_index) and reg_index >= 0 and reg_index <= 0xFFFF_FFFF and
            is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
            is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF and
            is_binary(fullname) and Frame.nul_free?(fullname) and
            is_integer(rr_type) and rr_type >= 0 and rr_type <= 0xFFFF and
            is_integer(rr_class) and rr_class >= 0 and rr_class <= 0xFFFF and
            is_binary(rdata) and byte_size(rdata) <= 0xFFFF and
            is_integer(ttl) and ttl >= 0 and ttl <= 0xFFFF_FFFF and
            19 + byte_size(fullname) + byte_size(rdata) <= 0xFFFF_FFFF,
        ensures:
          (
            req =
              {:reg_record,
               %{
                 flags: flags,
                 interface_index: ifi,
                 fullname: fullname,
                 rr_type: rr_type,
                 rr_class: rr_class,
                 rdata: rdata,
                 ttl: ttl
               }}

            case Frame.encode_request(req, ctx, reg_index, Header.ipc_flag_noerrsd()) do
              {:ok, wire} ->
                case Header.take(wire) do
                  {:ok, %Header{op: 2, datalen: datalen} = hdr, payload} ->
                    datalen === byte_size(payload) and
                      Frame.decode_frame(wire) === {:ok, hdr, req}

                  _ ->
                    false
                end

              _ ->
                false
            end
          ),
        proof: ~LEAN"""
        exact FrameRecordProofs.reg_record_request_roundtrip_and_datalen ctx reg_index flags ifi fullname rr_type rr_class rdata ttl requires
        """

    law add_record_request_roundtrip_and_datalen(ctx, reg_index, flags, rr_type, rdata, ttl),
      requires:
        is_binary(ctx) and byte_size(ctx) === 8 and
          is_integer(reg_index) and reg_index >= 0 and reg_index <= 0xFFFF_FFFF and
          is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
          is_integer(rr_type) and rr_type >= 0 and rr_type <= 0xFFFF and
          is_binary(rdata) and byte_size(rdata) <= 0xFFFF and
          is_integer(ttl) and ttl >= 0 and ttl <= 0xFFFF_FFFF,
      ensures:
        (
          req = {:add_record, %{flags: flags, rr_type: rr_type, rdata: rdata, ttl: ttl}}

          case Frame.encode_request(req, ctx, reg_index, Header.ipc_flag_noerrsd()) do
            {:ok, wire} ->
              case Header.take(wire) do
                {:ok, %Header{op: 10, datalen: datalen} = hdr, payload} ->
                  datalen === byte_size(payload) and
                    Frame.decode_frame(wire) === {:ok, hdr, req}

                _ ->
                  false
              end

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact FrameRecordProofs.add_record_request_roundtrip_and_datalen ctx reg_index flags rr_type rdata ttl requires
      """

    law update_record_request_roundtrip_and_datalen(ctx, reg_index, flags, rdata, ttl),
      requires:
        is_binary(ctx) and byte_size(ctx) === 8 and
          is_integer(reg_index) and reg_index >= 0 and reg_index <= 0xFFFF_FFFF and
          is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
          is_binary(rdata) and byte_size(rdata) <= 0xFFFF and
          is_integer(ttl) and ttl >= 0 and ttl <= 0xFFFF_FFFF,
      ensures:
        (
          req = {:update_record, %{flags: flags, rdata: rdata, ttl: ttl}}

          case Frame.encode_request(req, ctx, reg_index, Header.ipc_flag_noerrsd()) do
            {:ok, wire} ->
              case Header.take(wire) do
                {:ok, %Header{op: 11, datalen: datalen} = hdr, payload} ->
                  datalen === byte_size(payload) and
                    Frame.decode_frame(wire) === {:ok, hdr, req}

                _ ->
                  false
              end

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact FrameRecordProofs.update_record_request_roundtrip_and_datalen ctx reg_index flags rdata ttl requires
      """

    law remove_record_request_roundtrip_and_datalen(ctx, reg_index, flags),
      requires:
        is_binary(ctx) and byte_size(ctx) === 8 and
          is_integer(reg_index) and reg_index >= 0 and reg_index <= 0xFFFF_FFFF and
          is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF,
      ensures:
        (
          req = {:remove_record, %{flags: flags}}

          case Frame.encode_request(req, ctx, reg_index, Header.ipc_flag_noerrsd()) do
            {:ok, wire} ->
              case Header.take(wire) do
                {:ok, %Header{op: 3, datalen: datalen} = hdr, payload} ->
                  datalen === byte_size(payload) and
                    datalen === 4 and
                    Frame.decode_frame(wire) === {:ok, hdr, req}

                _ ->
                  false
              end

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact FrameRecordProofs.remove_record_request_roundtrip_and_datalen ctx reg_index flags requires
      """

    law reconfirm_record_request_roundtrip_and_datalen(
          ctx,
          flags,
          ifi,
          fullname,
          rr_type,
          rr_class,
          rdata
        ),
        requires:
          is_binary(ctx) and byte_size(ctx) === 8 and
            is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
            is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF and
            is_binary(fullname) and Frame.nul_free?(fullname) and
            is_integer(rr_type) and rr_type >= 0 and rr_type <= 0xFFFF and
            is_integer(rr_class) and rr_class >= 0 and rr_class <= 0xFFFF and
            is_binary(rdata) and byte_size(rdata) <= 0xFFFF and
            15 + byte_size(fullname) + byte_size(rdata) <= 0xFFFF_FFFF,
        ensures:
          (
            req =
              {:reconfirm_record,
               %{
                 flags: flags,
                 interface_index: ifi,
                 fullname: fullname,
                 rr_type: rr_type,
                 rr_class: rr_class,
                 rdata: rdata
               }}

            case Frame.encode_request(req, ctx, 0, 0) do
              {:ok, wire} ->
                case Header.take(wire) do
                  {:ok, %Header{op: 9, datalen: datalen} = hdr, payload} ->
                    datalen === byte_size(payload) and
                      Frame.decode_frame(wire) === {:ok, hdr, req}

                  _ ->
                    false
                end

              _ ->
                false
            end
          ),
        proof: ~LEAN"""
        exact FrameRecordProofs.reconfirm_record_request_roundtrip_and_datalen ctx flags ifi fullname rr_type rr_class rdata requires
        """
  end

  laws "Frame.Replies" do
    postlude "postlude/frame_replies"
    termination_suffix &Zeroconf.Bonjour.Wire.Frame.nul_free?/1, ~LEAN"partial_fixpoint"
    termination_suffix &Zeroconf.Bonjour.Wire.Frame.find_nul/2, ~LEAN"partial_fixpoint"

    law enumeration_reply_roundtrip_with_trailing_tlvs(
          ctx,
          flags,
          ifi,
          error,
          domain,
          trailing_tlvs
        ),
        requires:
          is_binary(ctx) and byte_size(ctx) === 8 and
            is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
            is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF and
            is_integer(error) and error >= -0x8000_0000 and error <= 0x7FFF_FFFF and
            is_binary(domain) and Frame.nul_free?(domain) and
            is_binary(trailing_tlvs) and
            13 + byte_size(domain) + byte_size(trailing_tlvs) <= 0xFFFF_FFFF,
        ensures:
          (
            reply =
              {:enumeration_reply,
               %{flags: flags, interface_index: ifi, error: error, domain: domain}}

            case Frame.encode_reply(reply, ctx, 0, Header.ipc_flag_trailing_tlvs(), trailing_tlvs) do
              {:ok, wire} ->
                case Header.take(wire) do
                  {:ok, %Header{op: 64, datalen: datalen} = hdr, payload} ->
                    datalen === byte_size(payload) and
                      Frame.decode_reply(hdr, payload) === {:ok, reply}

                  _ ->
                    false
                end

              _ ->
                false
            end
          ),
        proof: ~LEAN"""
        exact FrameReplyProofs.enumeration_reply_roundtrip_with_trailing_tlvs ctx flags ifi error domain trailing_tlvs requires
        """

    law reg_service_reply_roundtrip_with_trailing_tlvs(
          ctx,
          flags,
          ifi,
          error,
          name,
          regtype,
          domain,
          trailing_tlvs
        ),
        requires:
          is_binary(ctx) and byte_size(ctx) === 8 and
            is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
            is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF and
            is_integer(error) and error >= -0x8000_0000 and error <= 0x7FFF_FFFF and
            is_binary(name) and Frame.nul_free?(name) and
            is_binary(regtype) and Frame.nul_free?(regtype) and
            is_binary(domain) and Frame.nul_free?(domain) and
            is_binary(trailing_tlvs) and
            15 + byte_size(name) + byte_size(regtype) + byte_size(domain) +
              byte_size(trailing_tlvs) <= 0xFFFF_FFFF,
        ensures:
          (
            reply =
              {:reg_service_reply,
               %{
                 flags: flags,
                 interface_index: ifi,
                 error: error,
                 name: name,
                 regtype: regtype,
                 domain: domain
               }}

            case Frame.encode_reply(reply, ctx, 0, Header.ipc_flag_trailing_tlvs(), trailing_tlvs) do
              {:ok, wire} ->
                case Header.take(wire) do
                  {:ok, %Header{op: 65, datalen: datalen} = hdr, payload} ->
                    datalen === byte_size(payload) and
                      Frame.decode_reply(hdr, payload) === {:ok, reply}

                  _ ->
                    false
                end

              _ ->
                false
            end
          ),
        proof: ~LEAN"""
        exact FrameReplyProofs.reg_service_reply_roundtrip_with_trailing_tlvs ctx flags ifi error name regtype domain trailing_tlvs requires
        """

    law browse_reply_roundtrip_with_trailing_tlvs(
          ctx,
          flags,
          ifi,
          error,
          name,
          regtype,
          domain,
          trailing_tlvs
        ),
        requires:
          is_binary(ctx) and byte_size(ctx) === 8 and
            is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
            is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF and
            is_integer(error) and error >= -0x8000_0000 and error <= 0x7FFF_FFFF and
            is_binary(name) and Frame.nul_free?(name) and
            is_binary(regtype) and Frame.nul_free?(regtype) and
            is_binary(domain) and Frame.nul_free?(domain) and
            is_binary(trailing_tlvs) and
            15 + byte_size(name) + byte_size(regtype) + byte_size(domain) +
              byte_size(trailing_tlvs) <= 0xFFFF_FFFF,
        ensures:
          (
            reply =
              {:browse_reply,
               %{
                 flags: flags,
                 interface_index: ifi,
                 error: error,
                 name: name,
                 regtype: regtype,
                 domain: domain
               }}

            case Frame.encode_reply(reply, ctx, 0, Header.ipc_flag_trailing_tlvs(), trailing_tlvs) do
              {:ok, wire} ->
                case Header.take(wire) do
                  {:ok, %Header{op: 66, datalen: datalen} = hdr, payload} ->
                    datalen === byte_size(payload) and
                      Frame.decode_reply(hdr, payload) === {:ok, reply}

                  _ ->
                    false
                end

              _ ->
                false
            end
          ),
        proof: ~LEAN"""
        exact FrameReplyProofs.browse_reply_roundtrip_with_trailing_tlvs ctx flags ifi error name regtype domain trailing_tlvs requires
        """

    law resolve_reply_roundtrip_with_trailing_tlvs(
          ctx,
          flags,
          ifi,
          error,
          fullname,
          target,
          port,
          txt_record,
          trailing_tlvs
        ),
        requires:
          is_binary(ctx) and byte_size(ctx) === 8 and
            is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
            is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF and
            is_integer(error) and error >= -0x8000_0000 and error <= 0x7FFF_FFFF and
            is_binary(fullname) and Frame.nul_free?(fullname) and
            is_binary(target) and Frame.nul_free?(target) and
            is_integer(port) and port >= 0 and port <= 0xFFFF and
            is_binary(txt_record) and byte_size(txt_record) <= 0xFFFF and
            is_binary(trailing_tlvs) and
            18 + byte_size(fullname) + byte_size(target) + byte_size(txt_record) +
              byte_size(trailing_tlvs) <= 0xFFFF_FFFF,
        ensures:
          (
            reply =
              {:resolve_reply,
               %{
                 flags: flags,
                 interface_index: ifi,
                 error: error,
                 fullname: fullname,
                 target: target,
                 port: port,
                 txt_record: txt_record
               }}

            case Frame.encode_reply(reply, ctx, 0, Header.ipc_flag_trailing_tlvs(), trailing_tlvs) do
              {:ok, wire} ->
                case Header.take(wire) do
                  {:ok, %Header{op: 67, datalen: datalen} = hdr, payload} ->
                    datalen === byte_size(payload) and
                      Frame.decode_reply(hdr, payload) === {:ok, reply}

                  _ ->
                    false
                end

              _ ->
                false
            end
          ),
        proof: ~LEAN"""
        exact FrameReplyProofs.resolve_reply_roundtrip_with_trailing_tlvs ctx flags ifi error fullname target port txt_record trailing_tlvs requires
        """

    law query_reply_roundtrip_with_trailing_tlvs(
          ctx,
          flags,
          ifi,
          error,
          name,
          rr_type,
          rr_class,
          rdata,
          ttl,
          trailing_tlvs
        ),
        requires:
          is_binary(ctx) and byte_size(ctx) === 8 and
            is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
            is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF and
            is_integer(error) and error >= -0x8000_0000 and error <= 0x7FFF_FFFF and
            is_binary(name) and Frame.nul_free?(name) and
            is_integer(rr_type) and rr_type >= 0 and rr_type <= 0xFFFF and
            is_integer(rr_class) and rr_class >= 0 and rr_class <= 0xFFFF and
            is_binary(rdata) and byte_size(rdata) <= 0xFFFF and
            is_integer(ttl) and ttl >= 0 and ttl <= 0xFFFF_FFFF and
            is_binary(trailing_tlvs) and
            23 + byte_size(name) + byte_size(rdata) + byte_size(trailing_tlvs) <= 0xFFFF_FFFF,
        ensures:
          (
            reply =
              {:query_reply,
               %{
                 flags: flags,
                 interface_index: ifi,
                 error: error,
                 name: name,
                 rr_type: rr_type,
                 rr_class: rr_class,
                 rdata: rdata,
                 ttl: ttl
               }}

            case Frame.encode_reply(reply, ctx, 0, Header.ipc_flag_trailing_tlvs(), trailing_tlvs) do
              {:ok, wire} ->
                case Header.take(wire) do
                  {:ok, %Header{op: 68, datalen: datalen} = hdr, payload} ->
                    datalen === byte_size(payload) and
                      Frame.decode_reply(hdr, payload) === {:ok, reply}

                  _ ->
                    false
                end

              _ ->
                false
            end
          ),
        proof: ~LEAN"""
        exact FrameReplyProofs.query_reply_roundtrip_with_trailing_tlvs ctx flags ifi error name rr_type rr_class rdata ttl trailing_tlvs requires
        """

    law reg_record_reply_roundtrip_with_trailing_tlvs(ctx, flags, ifi, error, trailing_tlvs),
      requires:
        is_binary(ctx) and byte_size(ctx) === 8 and
          is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
          is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF and
          is_integer(error) and error >= -0x8000_0000 and error <= 0x7FFF_FFFF and
          is_binary(trailing_tlvs) and 12 + byte_size(trailing_tlvs) <= 0xFFFF_FFFF,
      ensures:
        (
          reply = {:reg_record_reply, %{flags: flags, interface_index: ifi, error: error}}

          case Frame.encode_reply(reply, ctx, 0, Header.ipc_flag_trailing_tlvs(), trailing_tlvs) do
            {:ok, wire} ->
              case Header.take(wire) do
                {:ok, %Header{op: 69, datalen: datalen} = hdr, payload} ->
                  datalen === byte_size(payload) and
                    datalen === 12 + byte_size(trailing_tlvs) and
                    Frame.decode_reply(hdr, payload) === {:ok, reply}

                _ ->
                  false
              end

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact FrameReplyProofs.reg_record_reply_roundtrip_with_trailing_tlvs ctx flags ifi error trailing_tlvs requires
      """

    law addrinfo_reply_roundtrip_with_trailing_tlvs(
          ctx,
          flags,
          ifi,
          error,
          hostname,
          rr_type,
          rr_class,
          rdata,
          ttl,
          trailing_tlvs
        ),
        requires:
          is_binary(ctx) and byte_size(ctx) === 8 and
            is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
            is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF and
            is_integer(error) and error >= -0x8000_0000 and error <= 0x7FFF_FFFF and
            is_binary(hostname) and Frame.nul_free?(hostname) and
            is_integer(rr_type) and rr_type >= 0 and rr_type <= 0xFFFF and
            is_integer(rr_class) and rr_class >= 0 and rr_class <= 0xFFFF and
            is_binary(rdata) and byte_size(rdata) <= 0xFFFF and
            is_integer(ttl) and ttl >= 0 and ttl <= 0xFFFF_FFFF and
            is_binary(trailing_tlvs) and
            23 + byte_size(hostname) + byte_size(rdata) + byte_size(trailing_tlvs) <= 0xFFFF_FFFF,
        ensures:
          (
            reply =
              {:addrinfo_reply,
               %{
                 flags: flags,
                 interface_index: ifi,
                 error: error,
                 hostname: hostname,
                 rr_type: rr_type,
                 rr_class: rr_class,
                 rdata: rdata,
                 ttl: ttl
               }}

            case Frame.encode_reply(reply, ctx, 0, Header.ipc_flag_trailing_tlvs(), trailing_tlvs) do
              {:ok, wire} ->
                case Header.take(wire) do
                  {:ok, %Header{op: 72, datalen: datalen} = hdr, payload} ->
                    datalen === byte_size(payload) and
                      Frame.decode_reply(hdr, payload) === {:ok, reply}

                  _ ->
                    false
                end

              _ ->
                false
            end
          ),
        proof: ~LEAN"""
        exact FrameReplyProofs.addrinfo_reply_roundtrip_with_trailing_tlvs ctx flags ifi error hostname rr_type rr_class rdata ttl trailing_tlvs requires
        """

    law async_error_reply_roundtrip_with_trailing_tlvs(ctx, flags, ifi, error, trailing_tlvs),
      requires:
        is_binary(ctx) and byte_size(ctx) === 8 and
          is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
          is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF and
          is_integer(error) and error >= -0x8000_0000 and error <= 0x7FFF_FFFF and
          is_binary(trailing_tlvs) and 18 + byte_size(trailing_tlvs) <= 0xFFFF_FFFF,
      ensures:
        (
          reply = {:async_error, %{flags: flags, interface_index: ifi, error: error}}

          case Frame.encode_reply(reply, ctx, 0, Header.ipc_flag_trailing_tlvs(), trailing_tlvs) do
            {:ok, wire} ->
              case Header.take(wire) do
                {:ok, %Header{op: 73, datalen: datalen} = hdr, payload} ->
                  datalen === byte_size(payload) and
                    datalen === 18 + byte_size(trailing_tlvs) and
                    Frame.decode_reply(hdr, payload) === {:ok, reply}

                _ ->
                  false
              end

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact FrameReplyProofs.async_error_reply_roundtrip_with_trailing_tlvs ctx flags ifi error trailing_tlvs requires
      """
  end

  laws "Deframer" do
    postlude "postlude/deframer"
    termination_suffix &Zeroconf.Bonjour.Wire.Deframer.drain/4, ~LEAN"partial_fixpoint"
    termination_suffix &Zeroconf.Bonjour.Wire.Deframer.decode_events/2, ~LEAN"partial_fixpoint"
    termination_suffix &Zeroconf.Bonjour.Wire.Frame.find_nul/2, ~LEAN"partial_fixpoint"

    law deframer_feed_total(mode, initial, max_size, chunk),
      requires:
        mode in [:sync_ack, :frame] and
          is_binary(initial) and is_binary(chunk) and
          is_integer(max_size) and max_size >= 0,
      ensures:
        (
          df = %Deframer{mode: mode, data: initial, max_payload_size: max_size}

          case Deframer.feed(df, chunk) do
            {:ok, events, %Deframer{mode: next_mode, data: rest, max_payload_size: ^max_size}} ->
              is_list(events) and next_mode in [:sync_ack, :frame] and is_binary(rest)

            {:error, events, _reason} ->
              is_list(events)

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact DeframerProofs.deframer_feed_total mode initial max_size chunk requires
      """

    law deframer_chunk_invariance(mode, initial, max_size, a, b),
      requires:
        mode in [:sync_ack, :frame] and
          is_binary(initial) and is_binary(a) and is_binary(b) and
          is_integer(max_size) and max_size >= 0,
      ensures:
        (
          df = %Deframer{mode: mode, data: initial, max_payload_size: max_size}
          combined = Deframer.feed(df, <<a::binary, b::binary>>)

          chunked =
            case Deframer.feed(df, a) do
              {:ok, events1, df1} ->
                case Deframer.feed(df1, b) do
                  {:ok, events2, df2} -> {:ok, events1 ++ events2, df2}
                  {:error, events2, err} -> {:error, events1 ++ events2, err}
                end

              {:error, events1, err} ->
                {:error, events1, err}
            end

          combined === chunked
        ),
      proof: ~LEAN"""
      exact DeframerProofs.deframer_chunk_invariance mode initial max_size a b requires
      """

    law deframer_trailing_tlvs_do_not_desync(ctx1, ctx2, flags, ifi, err1, err2, trailing_tlvs),
      requires:
        is_binary(ctx1) and byte_size(ctx1) === 8 and
          is_binary(ctx2) and byte_size(ctx2) === 8 and
          is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
          is_integer(ifi) and ifi >= 0 and ifi <= 0xFFFF_FFFF and
          is_integer(err1) and err1 >= -0x8000_0000 and err1 <= 0x7FFF_FFFF and
          is_integer(err2) and err2 >= -0x8000_0000 and err2 <= 0x7FFF_FFFF and
          is_binary(trailing_tlvs) and 18 + byte_size(trailing_tlvs) <= 16_777_216,
      ensures:
        (
          r1 = {:async_error, %{flags: flags, interface_index: ifi, error: err1}}
          r2 = {:async_error, %{flags: flags, interface_index: ifi, error: err2}}

          {:ok, f1} =
            Frame.encode_reply(r1, ctx1, 0, Header.ipc_flag_trailing_tlvs(), trailing_tlvs)

          {:ok, f2} = Frame.encode_reply(r2, ctx2, 0, 0, <<>>)

          case Deframer.feed_decoded(Deframer.new(:frame, 16_777_216), <<f1::binary, f2::binary>>) do
            {:ok,
             [
               {:reply, %Header{client_context: hc1}, ^r1},
               {:reply, %Header{client_context: hc2}, ^r2}
             ], %Deframer{mode: :frame, data: <<>>}} ->
              hc1 === ctx1 and hc2 === ctx2

            _ ->
              false
          end
        ),
      proof: ~LEAN"""
      exact DeframerProofs.deframer_trailing_tlvs_do_not_desync ctx1 ctx2 flags ifi err1 err2 trailing_tlvs requires
      """
  end
end
