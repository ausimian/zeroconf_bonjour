defmodule Zeroconf.Bonjour.Wire.Deframer do
  @moduledoc """
  Pure incremental `SOCK_STREAM` deframer for the `mDNSResponder` UDS protocol.

  Supports an optional initial 4-byte big-endian signed `mStatus` synchronous
  acknowledgement (`expect_sync_ack?: true`, used on fresh `connection_request`
  and one-shot `reconfirm_record_request` sockets) followed by 28-byte
  `ipc_msg_hdr` + `datalen` payload frames.

  Because each framed message consumes the exact `28 + hdr.datalen` bytes from
  the stream and `Frame.decode_reply/2` ignores trailing bytes inside
  `hdr.datalen`, daemon replies carrying `IPC_FLAGS_TRAILING_TLVS` never
  desynchronise subsequent frames.

  ## Chunk invariance

  Feeding `a <> b` emits the exact same events and leaves the exact same
  remaining buffer state (or returns the exact same prefix events and framing
  error) as feeding `a` followed by `b`.
  """

  alias Zeroconf.Bonjour.Wire.{Frame, Header}

  @default_max_payload_size 16 * 1024 * 1024

  @type mode :: :sync_ack | :frame

  @type raw_event :: {:sync_ack, integer()} | {:frame, Header.t(), binary()}
  @type decoded_event :: {:sync_ack, integer()} | {:reply, Header.t(), Frame.reply()}

  @type framing_error ::
          {:invalid_version, non_neg_integer()} | :payload_too_large | :invalid_input

  @type t :: %__MODULE__{
          mode: mode(),
          data: binary(),
          max_payload_size: non_neg_integer()
        }

  defstruct mode: :sync_ack,
            data: <<>>,
            max_payload_size: @default_max_payload_size

  @doc """
  Creates a new deframer.

  Options:
  - `expect_sync_ack:` — whether the stream begins with a 4-byte big-endian
    signed `mStatus` ack before framed replies (default: `true`).
  - `max_payload_size:` — maximum accepted `ipc_msg_hdr.datalen` in bytes
    (default: `16 MiB`).
  """
  @spec new(keyword()) :: t()
  def new(opts \\ []) when is_list(opts) do
    mode = if Keyword.get(opts, :expect_sync_ack, true), do: :sync_ack, else: :frame
    max_payload_size = Keyword.get(opts, :max_payload_size, @default_max_payload_size)
    new(mode, max_payload_size)
  end

  @doc """
  Creates a new deframer with explicit initial `mode` (`:sync_ack` or `:frame`)
  and `max_payload_size`.
  """
  @spec new(mode(), non_neg_integer()) :: t()
  def new(mode, max_payload_size)
      when mode in [:sync_ack, :frame] and is_integer(max_payload_size) and
             max_payload_size >= 0 do
    %__MODULE__{mode: mode, data: <<>>, max_payload_size: max_payload_size}
  end

  @doc """
  Appends `chunk` to `deframer` and extracts all complete raw events
  (`{:sync_ack, status}` and `{:frame, header, payload}`) in arrival order.

  Returns `{:ok, events, next_deframer}` when no framing error occurs, or
  `{:error, prefix_events, reason}` preserving every event extracted prior to
  the invalid header.
  """
  @spec feed(t(), binary()) ::
          {:ok, [raw_event()], t()} | {:error, [raw_event()], framing_error()}
  def feed(%__MODULE__{mode: mode, data: data, max_payload_size: max} = deframer, chunk)
      when mode in [:sync_ack, :frame] and is_binary(data) and is_binary(chunk) and
             is_integer(max) and max >= 0 do
    combined = <<data::binary, chunk::binary>>

    case drain(mode, combined, max, []) do
      {:ok, rev_events, next_mode, rest} ->
        {:ok, :lists.reverse(rev_events), %{deframer | mode: next_mode, data: rest}}

      {:error, rev_events, reason} ->
        {:error, :lists.reverse(rev_events), reason}
    end
  end

  def feed(_deframer, _chunk), do: {:error, [], :invalid_input}

  @doc """
  Like `feed/2`, additionally decoding each extracted `{:frame, header, payload}`
  via `Frame.decode_reply/2` into `{:reply, header, reply}` and stopping at the
  first decode or framing error in arrival order.
  """
  @spec feed_decoded(t(), binary()) ::
          {:ok, [decoded_event()], t()} | {:error, [decoded_event()], framing_error() | atom()}
  def feed_decoded(deframer, chunk) do
    case feed(deframer, chunk) do
      {:ok, events, next} ->
        case decode_events(events, []) do
          {:ok, decoded} -> {:ok, decoded, next}
          {:error, prefix, reason} -> {:error, prefix, reason}
        end

      {:error, events, reason} ->
        case decode_events(events, []) do
          {:ok, decoded} -> {:error, decoded, reason}
          {:error, prefix, decode_err} -> {:error, prefix, decode_err}
        end
    end
  end

  defp decode_events([], acc), do: {:ok, :lists.reverse(acc)}

  defp decode_events([{:sync_ack, status} | rest], acc) do
    decode_events(rest, [{:sync_ack, status} | acc])
  end

  defp decode_events([{:frame, hdr, payload} | rest], acc) do
    case Frame.decode_reply(hdr, payload) do
      {:ok, reply} -> decode_events(rest, [{:reply, hdr, reply} | acc])
      {:error, reason} -> {:error, :lists.reverse(acc), reason}
    end
  end

  defp drain(mode, data, max, acc) do
    case take_one(mode, data, max) do
      {:ok, event, next_mode, rest} -> drain(next_mode, rest, max, [event | acc])
      {:more, next_mode, rest} -> {:ok, acc, next_mode, rest}
      {:error, reason} -> {:error, acc, reason}
    end
  end

  defp take_one(:sync_ack, data, _max) when byte_size(data) < 4 do
    {:more, :sync_ack, data}
  end

  defp take_one(:sync_ack, <<status::signed-big-32, rest::binary>>, _max) do
    {:ok, {:sync_ack, status}, :frame, rest}
  end

  defp take_one(:frame, data, max) do
    case Header.take(data) do
      {:more, rest} ->
        {:more, :frame, rest}

      {:ok, %Header{version: version, datalen: datalen} = hdr, rest} ->
        cond do
          version != Header.version() ->
            {:error, {:invalid_version, version}}

          datalen > max ->
            {:error, :payload_too_large}

          byte_size(rest) < datalen ->
            {:more, :frame, data}

          true ->
            <<payload::binary-size(datalen), remaining::binary>> = rest
            {:ok, {:frame, hdr, payload}, :frame, remaining}
        end
    end
  end
end
