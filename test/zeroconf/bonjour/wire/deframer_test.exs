defmodule Zeroconf.Bonjour.Wire.DeframerTest do
  use ExUnit.Case, async: true

  alias Zeroconf.Bonjour.Wire.{Deframer, Frame, Header}

  @ctx <<0, 0, 0, 0, 0, 0, 0, 1>>

  describe "sync_ack -> frame transition" do
    test "parses initial 4-byte signed big-endian mStatus followed by framed replies" do
      {:ok, f1} =
        Frame.encode_reply(
          {:browse_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "Printer",
             regtype: "_ipp._tcp.",
             domain: "local."
           }},
          @ctx
        )

      {:ok, f2} =
        Frame.encode_reply(
          {:async_error, %{flags: 0, interface_index: 0, error: -65_548}},
          <<0, 0, 0, 0, 0, 0, 0, 2>>
        )

      stream = <<0::signed-big-32, f1::binary, f2::binary>>

      assert {:ok,
              [
                {:sync_ack, 0},
                {:reply, h1, {:browse_reply, _}},
                {:reply, h2, {:async_error, %{error: -65_548}}}
              ], next} = Deframer.feed_decoded(Deframer.new(expect_sync_ack: true), stream)

      assert h1.client_context == @ctx
      assert h2.client_context == <<0, 0, 0, 0, 0, 0, 0, 2>>
      assert next.mode == :frame
      assert next.data == <<>>
    end

    test "decodes negative sync ack mStatus codes" do
      assert {:ok, [{:sync_ack, -65_540}], next} =
               Deframer.feed(Deframer.new(expect_sync_ack: true), <<-65_540::signed-big-32>>)

      assert next.mode == :frame
    end
  end

  describe "chunk invariance" do
    test "arbitrary 1-byte and multi-byte splits match single-chunk feed" do
      {:ok, f1} =
        Frame.encode_reply(
          {:query_reply,
           %{
             flags: Frame.flag_add(),
             interface_index: 4,
             error: 0,
             name: "myalias.local.",
             rr_type: Frame.type_a(),
             rr_class: Frame.class_in(),
             rdata: <<192, 168, 1, 50>>,
             ttl: 120
           }},
          @ctx,
          0,
          Header.ipc_flag_trailing_tlvs(),
          <<0, 5, 0, 4, 0xDE, 0xAD, 0xBE, 0xEF>>
        )

      {:ok, f2} =
        Frame.encode_reply(
          {:resolve_reply,
           %{
             flags: 0,
             interface_index: 4,
             error: 0,
             fullname: "My\\.App._http._tcp.local.",
             target: "mac.local.",
             port: 4000,
             txt_record: <<0>>
           }},
          <<0, 0, 0, 0, 0, 0, 0, 2>>
        )

      stream = <<0::signed-big-32, f1::binary, f2::binary>>
      initial = Deframer.new(expect_sync_ack: true)

      assert {:ok, expected_events, expected_state} = Deframer.feed_decoded(initial, stream)
      assert length(expected_events) == 3

      # Feed byte-by-byte
      {byte_events, byte_state} =
        for <<byte <- stream>>, reduce: {[], initial} do
          {acc, df} ->
            {:ok, evs, df2} = Deframer.feed_decoded(df, <<byte>>)
            {acc ++ evs, df2}
        end

      assert byte_events == expected_events
      assert byte_state == expected_state

      # Feed across every single 2-way split point
      total = byte_size(stream)

      for split <- 0..total do
        <<a::binary-size(split), b::binary>> = stream
        {:ok, e1, d1} = Deframer.feed_decoded(initial, a)
        {:ok, e2, d2} = Deframer.feed_decoded(d1, b)
        assert e1 ++ e2 == expected_events
        assert d2 == expected_state
      end
    end
  end

  describe "framing error handling" do
    test "preserves prefix events before an invalid protocol version" do
      {:ok, good} =
        Frame.encode_reply({:reg_record_reply, %{flags: 0, interface_index: 0, error: 0}}, @ctx)

      {:ok, bad_hdr} = Header.encode(%Header{version: 2, datalen: 0, op: 69})

      assert {:error, [{:frame, _, _}], {:invalid_version, 2}} =
               Deframer.feed(Deframer.new(expect_sync_ack: false), good <> bad_hdr)
    end

    test "rejects frames exceeding max_payload_size" do
      {:ok, big_hdr} = Header.encode(%Header{version: 1, datalen: 1024, op: 69})

      assert {:error, [], :payload_too_large} =
               Deframer.feed(Deframer.new(expect_sync_ack: false, max_payload_size: 64), big_hdr)
    end
  end
end
