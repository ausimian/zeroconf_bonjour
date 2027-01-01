defmodule Zeroconf.Bonjour.Wire.HeaderTest do
  use ExUnit.Case, async: true

  alias Zeroconf.Bonjour.Wire.Header

  describe "encode/1 and decode/1" do
    test "round-trips valid 28-byte header preserving opaque 8-byte client_context" do
      ctx = <<0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x23, 0x45, 0x67>>

      hdr = %Header{
        version: 1,
        datalen: 42,
        ipc_flags: Header.ipc_flag_noerrsd(),
        op: 5,
        client_context: ctx,
        reg_index: Header.txt_record_index()
      }

      assert {:ok, bin} = Header.encode(hdr)
      assert byte_size(bin) == 28

      # Verify exact network byte order (big-endian) for u32 fields and verbatim client_context
      assert bin ==
               <<1::unsigned-big-32, 42::unsigned-big-32, 4::unsigned-big-32, 5::unsigned-big-32,
                 0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x23, 0x45, 0x67, 0xFFFF_FFFF::unsigned-big-32>>

      assert {:ok, ^hdr} = Header.decode(bin)
    end

    test "rejects invalid header fields" do
      assert {:error, :invalid_header} = Header.encode(%Header{client_context: <<1, 2, 3>>})
      assert {:error, :invalid_header} = Header.encode(%Header{version: -1})
      assert {:error, :invalid_header} = Header.encode(%Header{datalen: 0x1_0000_0000})
      assert {:error, :invalid_header} = Header.encode(%Header{ipc_flags: -1})
      assert {:error, :invalid_header} = Header.encode(%Header{op: 0x1_0000_0000})
      assert {:error, :invalid_header} = Header.encode(%Header{reg_index: -1})
      assert {:error, :invalid_header} = Header.encode(:not_a_header)
    end

    test "decode/1 is total on wrong sizes and non-binaries" do
      assert {:error, :invalid_header_size} = Header.decode(<<>>)
      assert {:error, :invalid_header_size} = Header.decode(:binary.copy(<<0>>, 27))
      assert {:error, :invalid_header_size} = Header.decode(:binary.copy(<<0>>, 29))
      assert {:error, :invalid_input} = Header.decode(:not_a_binary)
    end
  end

  describe "take/1" do
    test "returns {:more, buf} on fewer than 28 bytes and splits header + remainder" do
      assert {:more, <<1, 2, 3>>} = Header.take(<<1, 2, 3>>)

      hdr = %Header{
        version: 1,
        datalen: 5,
        ipc_flags: 0,
        op: 66,
        client_context: <<0::64>>,
        reg_index: 0
      }

      {:ok, bin} = Header.encode(hdr)

      assert {:ok, ^hdr, <<"hello">>} = Header.take(bin <> "hello")
      assert {:error, :invalid_input} = Header.take(123)
    end
  end

  describe "op_code/1 and op_name/1" do
    test "bijectively maps all supported request and reply op codes" do
      ops = [
        {:connection, 1},
        {:reg_record, 2},
        {:remove_record, 3},
        {:enumeration, 4},
        {:reg_service, 5},
        {:browse, 6},
        {:resolve, 7},
        {:query, 8},
        {:reconfirm_record, 9},
        {:add_record, 10},
        {:update_record, 11},
        {:addrinfo, 15},
        {:cancel, 63},
        {:enumeration_reply, 64},
        {:reg_service_reply, 65},
        {:browse_reply, 66},
        {:resolve_reply, 67},
        {:query_reply, 68},
        {:reg_record_reply, 69},
        {:addrinfo_reply, 72},
        {:async_error, 73}
      ]

      for {name, code} <- ops do
        assert {:ok, ^code} = Header.op_code(name)
        assert {:ok, ^name} = Header.op_name(code)
      end

      assert {:error, :unknown_op} = Header.op_code(:bogus)
      assert {:error, :unknown_op} = Header.op_name(999)
    end
  end
end
