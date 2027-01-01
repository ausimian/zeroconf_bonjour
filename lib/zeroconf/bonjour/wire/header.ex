defmodule Zeroconf.Bonjour.Wire.Header do
  @moduledoc """
  Pure encoder and decoder for the 28-byte `mDNSResponder` `ipc_msg_hdr`.

  All 32-bit integer fields (`version`, `datalen`, `ipc_flags`, `op`,
  `reg_index`) are transmitted in network byte order (big-endian), matching
  Apple's `ConvertHeaderBytes/1` in `dnssd_ipc.c`. The 8-byte `client_context`
  is transmitted verbatim without byte-swapping.
  """

  @header_size 28
  @version 1
  @max_u32 0xFFFF_FFFF
  @txt_record_index 0xFFFF_FFFF

  # IPC flags (dnssd_ipc.h)
  @ipc_flag_noreply 0x1
  @ipc_flag_trailing_tlvs 0x2
  @ipc_flag_noerrsd 0x4

  # request_op_t (dnssd_ipc.h)
  @op_connection 1
  @op_reg_record 2
  @op_remove_record 3
  @op_enumeration 4
  @op_reg_service 5
  @op_browse 6
  @op_resolve 7
  @op_query 8
  @op_reconfirm_record 9
  @op_add_record 10
  @op_update_record 11
  @op_addrinfo 15
  @op_cancel 63

  # reply_op_t (dnssd_ipc.h)
  @op_enumeration_reply 64
  @op_reg_service_reply 65
  @op_browse_reply 66
  @op_resolve_reply 67
  @op_query_reply 68
  @op_reg_record_reply 69
  @op_addrinfo_reply 72
  @op_async_error 73

  @type client_context :: <<_::64>>

  @type request_op_name ::
          :connection
          | :reg_record
          | :remove_record
          | :enumeration
          | :reg_service
          | :browse
          | :resolve
          | :query
          | :reconfirm_record
          | :add_record
          | :update_record
          | :addrinfo
          | :cancel

  @type reply_op_name ::
          :enumeration_reply
          | :reg_service_reply
          | :browse_reply
          | :resolve_reply
          | :query_reply
          | :reg_record_reply
          | :addrinfo_reply
          | :async_error

  @type op_name :: request_op_name() | reply_op_name()

  @type t :: %__MODULE__{
          version: non_neg_integer(),
          datalen: non_neg_integer(),
          ipc_flags: non_neg_integer(),
          op: non_neg_integer(),
          client_context: client_context(),
          reg_index: non_neg_integer()
        }

  defstruct version: @version,
            datalen: 0,
            ipc_flags: 0,
            op: 0,
            client_context: <<0, 0, 0, 0, 0, 0, 0, 0>>,
            reg_index: 0

  @doc "Returns the fixed wire size (`28` bytes) of `ipc_msg_hdr`."
  @spec header_size() :: 28
  def header_size, do: @header_size

  @doc "Returns the `mDNSResponder` IPC protocol version (`1`)."
  @spec version() :: 1
  def version, do: @version

  @doc "Returns `TXT_RECORD_INDEX` (`0xFFFF_FFFF`) for updating a service's default TXT record."
  @spec txt_record_index() :: 0xFFFF_FFFF
  def txt_record_index, do: @txt_record_index

  @doc "Returns `IPC_FLAGS_NOREPLY` (`0x1`)."
  @spec ipc_flag_noreply() :: 0x1
  def ipc_flag_noreply, do: @ipc_flag_noreply

  @doc "Returns `IPC_FLAGS_TRAILING_TLVS` (`0x2`)."
  @spec ipc_flag_trailing_tlvs() :: 0x2
  def ipc_flag_trailing_tlvs, do: @ipc_flag_trailing_tlvs

  @doc "Returns `IPC_FLAGS_NOERRSD` (`0x4`)."
  @spec ipc_flag_noerrsd() :: 0x4
  def ipc_flag_noerrsd, do: @ipc_flag_noerrsd

  @doc "Maps a symbolic operation name to its `dnssd_ipc.h` numeric op code."
  @spec op_code(op_name()) :: {:ok, non_neg_integer()} | {:error, :unknown_op}
  def op_code(:connection), do: {:ok, @op_connection}
  def op_code(:reg_record), do: {:ok, @op_reg_record}
  def op_code(:remove_record), do: {:ok, @op_remove_record}
  def op_code(:enumeration), do: {:ok, @op_enumeration}
  def op_code(:reg_service), do: {:ok, @op_reg_service}
  def op_code(:browse), do: {:ok, @op_browse}
  def op_code(:resolve), do: {:ok, @op_resolve}
  def op_code(:query), do: {:ok, @op_query}
  def op_code(:reconfirm_record), do: {:ok, @op_reconfirm_record}
  def op_code(:add_record), do: {:ok, @op_add_record}
  def op_code(:update_record), do: {:ok, @op_update_record}
  def op_code(:addrinfo), do: {:ok, @op_addrinfo}
  def op_code(:cancel), do: {:ok, @op_cancel}
  def op_code(:enumeration_reply), do: {:ok, @op_enumeration_reply}
  def op_code(:reg_service_reply), do: {:ok, @op_reg_service_reply}
  def op_code(:browse_reply), do: {:ok, @op_browse_reply}
  def op_code(:resolve_reply), do: {:ok, @op_resolve_reply}
  def op_code(:query_reply), do: {:ok, @op_query_reply}
  def op_code(:reg_record_reply), do: {:ok, @op_reg_record_reply}
  def op_code(:addrinfo_reply), do: {:ok, @op_addrinfo_reply}
  def op_code(:async_error), do: {:ok, @op_async_error}
  def op_code(_other), do: {:error, :unknown_op}

  @doc "Maps a numeric `dnssd_ipc.h` op code to its symbolic name."
  @spec op_name(non_neg_integer()) :: {:ok, op_name()} | {:error, :unknown_op}
  def op_name(@op_connection), do: {:ok, :connection}
  def op_name(@op_reg_record), do: {:ok, :reg_record}
  def op_name(@op_remove_record), do: {:ok, :remove_record}
  def op_name(@op_enumeration), do: {:ok, :enumeration}
  def op_name(@op_reg_service), do: {:ok, :reg_service}
  def op_name(@op_browse), do: {:ok, :browse}
  def op_name(@op_resolve), do: {:ok, :resolve}
  def op_name(@op_query), do: {:ok, :query}
  def op_name(@op_reconfirm_record), do: {:ok, :reconfirm_record}
  def op_name(@op_add_record), do: {:ok, :add_record}
  def op_name(@op_update_record), do: {:ok, :update_record}
  def op_name(@op_addrinfo), do: {:ok, :addrinfo}
  def op_name(@op_cancel), do: {:ok, :cancel}
  def op_name(@op_enumeration_reply), do: {:ok, :enumeration_reply}
  def op_name(@op_reg_service_reply), do: {:ok, :reg_service_reply}
  def op_name(@op_browse_reply), do: {:ok, :browse_reply}
  def op_name(@op_resolve_reply), do: {:ok, :resolve_reply}
  def op_name(@op_query_reply), do: {:ok, :query_reply}
  def op_name(@op_reg_record_reply), do: {:ok, :reg_record_reply}
  def op_name(@op_addrinfo_reply), do: {:ok, :addrinfo_reply}
  def op_name(@op_async_error), do: {:ok, :async_error}
  def op_name(_other), do: {:error, :unknown_op}

  @doc """
  Encodes a `%Header{}` into its exact 28-byte wire representation.
  """
  @spec encode(t()) :: {:ok, <<_::224>>} | {:error, :invalid_header}
  def encode(%__MODULE__{
        version: version,
        datalen: datalen,
        ipc_flags: ipc_flags,
        op: op,
        client_context: client_context,
        reg_index: reg_index
      })
      when is_integer(version) and version >= 0 and version <= @max_u32 and
             is_integer(datalen) and datalen >= 0 and datalen <= @max_u32 and
             is_integer(ipc_flags) and ipc_flags >= 0 and ipc_flags <= @max_u32 and
             is_integer(op) and op >= 0 and op <= @max_u32 and
             is_binary(client_context) and byte_size(client_context) == 8 and
             is_integer(reg_index) and reg_index >= 0 and reg_index <= @max_u32 do
    {:ok,
     <<version::unsigned-big-32, datalen::unsigned-big-32, ipc_flags::unsigned-big-32,
       op::unsigned-big-32, client_context::binary-size(8), reg_index::unsigned-big-32>>}
  end

  def encode(_other), do: {:error, :invalid_header}

  @doc """
  Decodes an exact 28-byte binary into a `%Header{}`.
  """
  @spec decode(binary()) :: {:ok, t()} | {:error, :invalid_header_size | :invalid_input}
  def decode(bin) when is_binary(bin) and byte_size(bin) != @header_size do
    {:error, :invalid_header_size}
  end

  def decode(
        <<version::unsigned-big-32, datalen::unsigned-big-32, ipc_flags::unsigned-big-32,
          op::unsigned-big-32, client_context::binary-size(8), reg_index::unsigned-big-32>>
      ) do
    {:ok,
     %__MODULE__{
       version: version,
       datalen: datalen,
       ipc_flags: ipc_flags,
       op: op,
       client_context: client_context,
       reg_index: reg_index
     }}
  end

  def decode(_other), do: {:error, :invalid_input}

  @doc """
  Extracts a 28-byte `%Header{}` from the front of `buffer`, returning
  `{:more, buffer}` when fewer than 28 bytes are available.
  """
  @spec take(binary()) :: {:ok, t(), binary()} | {:more, binary()} | {:error, :invalid_input}
  def take(buffer) when is_binary(buffer) and byte_size(buffer) < @header_size do
    {:more, buffer}
  end

  def take(
        <<version::unsigned-big-32, datalen::unsigned-big-32, ipc_flags::unsigned-big-32,
          op::unsigned-big-32, client_context::binary-size(8), reg_index::unsigned-big-32,
          rest::binary>>
      ) do
    {:ok,
     %__MODULE__{
       version: version,
       datalen: datalen,
       ipc_flags: ipc_flags,
       op: op,
       client_context: client_context,
       reg_index: reg_index
     }, rest}
  end

  def take(_other), do: {:error, :invalid_input}
end
