defmodule Zeroconf.Bonjour.Wire.Frame do
  @moduledoc """
  Pure request and reply wire codecs for the `mDNSResponder` UDS IPC protocol.

  Implements encoding and total decoding for `connection`, `reg_service`,
  `browse`, `resolve`, `addrinfo`, `query`, `enumeration`, `reg_record`,
  `add_record`, `update_record`, `remove_record`, `reconfirm_record`, `cancel`,
  and all corresponding daemon replies including `async_error_op` (`op = 73`).

  ## Protocol invariants enforced here

  - Every encoded frame sets `ipc_msg_hdr.datalen == byte_size(payload)`.
  - Requests with `IPC_FLAGS_NOERRSD` (`0x4`) omit any leading `ctrl_path`
    string; passing both `ctrl_path` and `IPC_FLAGS_NOERRSD` is rejected.
  - Combining `IPC_FLAGS_NOREPLY` (`0x1`) with `IPC_FLAGS_NOERRSD` (`0x4`) is
    rejected because `mDNSResponder`'s `append_reply()` drops `async_error_op`
    when `IPC_FLAGS_NOREPLY` is set.
  - RFC 6763 empty TXT records (`<<>>`) are normalized to the canonical single
    zero byte (`<<0>>`) on `reg_service` encoding.
  - Reply decoders ignore trailing bytes inside `hdr.datalen` (such as
    `IPC_FLAGS_TRAILING_TLVS`) and never raise on malformed or truncated data.
  """

  import Bitwise, only: [band: 2]

  alias Zeroconf.Bonjour.Wire.Header

  @max_u32 0xFFFF_FFFF
  @max_u16 0xFFFF
  @min_s32 -0x8000_0000
  @max_s32 0x7FFF_FFFF

  # kDNSServiceFlags (dns_sd.h)
  @flag_more_coming 0x1
  @flag_add 0x2
  @flag_default 0x4
  @flag_no_auto_rename 0x8
  @flag_shared 0x10
  @flag_unique 0x20
  @flag_browse_domains 0x40
  @flag_registration_domains 0x80
  @flag_long_lived_query 0x100
  @flag_force_multicast 0x400
  @flag_known_unique 0x800
  @flag_return_intermediates 0x1000
  @flag_share_connection 0x4000
  @flag_suppress_unusable 0x8000
  @flag_timeout 0x10000
  @flag_include_p2p 0x20000
  @flag_include_awdl 0x100000
  @flag_unicast_response 0x400000

  # kDNSServiceProtocol (dns_sd.h)
  @protocol_ipv4 0x01
  @protocol_ipv6 0x02

  # DNS RR class and common types (dns_sd.h)
  @class_in 1
  @type_a 1
  @type_cname 5
  @type_ptr 12
  @type_txt 16
  @type_aaaa 28
  @type_srv 33
  @type_any 255

  # kDNSServiceErr (dns_sd.h)
  @err_no_error 0
  @err_unknown -65_537
  @err_no_such_name -65_538
  @err_no_memory -65_539
  @err_bad_param -65_540
  @err_bad_reference -65_541
  @err_bad_state -65_542
  @err_bad_flags -65_543
  @err_unsupported -65_544
  @err_not_initialized -65_545
  @err_already_registered -65_547
  @err_name_conflict -65_548
  @err_invalid -65_549
  @err_firewall -65_550
  @err_incompatible -65_551
  @err_bad_interface_index -65_552
  @err_refused -65_553
  @err_no_such_record -65_554
  @err_no_auth -65_555
  @err_service_not_running -65_563
  @err_timeout -65_568
  @err_defunct_connection -65_569
  @err_policy_denied -65_570

  @zero_context <<0, 0, 0, 0, 0, 0, 0, 0>>

  @type error_reason ::
          :ok
          | :unknown
          | :no_such_name
          | :no_memory
          | :bad_param
          | :bad_reference
          | :bad_state
          | :bad_flags
          | :unsupported
          | :not_initialized
          | :already_registered
          | :collision
          | :invalid
          | :firewall
          | :incompatible
          | :bad_interface_index
          | :refused
          | :no_such_record
          | :no_auth
          | :service_not_running
          | :timeout
          | :defunct_connection
          | :policy_denied
          | {:code, integer()}

  @type request ::
          :connection
          | :cancel
          | {:reg_service, map()}
          | {:browse, map()}
          | {:resolve, map()}
          | {:addrinfo, map()}
          | {:query, map()}
          | {:enumeration, map()}
          | {:reg_record, map()}
          | {:add_record, map()}
          | {:update_record, map()}
          | {:remove_record, map()}
          | {:reconfirm_record, map()}

  @type reply ::
          {:enumeration_reply, map()}
          | {:reg_service_reply, map()}
          | {:browse_reply, map()}
          | {:resolve_reply, map()}
          | {:query_reply, map()}
          | {:reg_record_reply, map()}
          | {:addrinfo_reply, map()}
          | {:async_error, map()}

  @doc "Returns `kDNSServiceFlagsMoreComing` (`0x1`)."
  @spec flag_more_coming() :: 0x1
  def flag_more_coming, do: @flag_more_coming

  @doc "Returns `kDNSServiceFlagsAdd` (`0x2`)."
  @spec flag_add() :: 0x2
  def flag_add, do: @flag_add

  @doc "Returns `kDNSServiceFlagsDefault` (`0x4`)."
  @spec flag_default() :: 0x4
  def flag_default, do: @flag_default

  @doc "Returns `kDNSServiceFlagsNoAutoRename` (`0x8`)."
  @spec flag_no_auto_rename() :: 0x8
  def flag_no_auto_rename, do: @flag_no_auto_rename

  @doc "Returns `kDNSServiceFlagsShared` (`0x10`)."
  @spec flag_shared() :: 0x10
  def flag_shared, do: @flag_shared

  @doc "Returns `kDNSServiceFlagsUnique` (`0x20`)."
  @spec flag_unique() :: 0x20
  def flag_unique, do: @flag_unique

  @doc "Returns `kDNSServiceFlagsBrowseDomains` (`0x40`)."
  @spec flag_browse_domains() :: 0x40
  def flag_browse_domains, do: @flag_browse_domains

  @doc "Returns `kDNSServiceFlagsRegistrationDomains` (`0x80`)."
  @spec flag_registration_domains() :: 0x80
  def flag_registration_domains, do: @flag_registration_domains

  @doc "Returns `kDNSServiceFlagsLongLivedQuery` (`0x100`)."
  @spec flag_long_lived_query() :: 0x100
  def flag_long_lived_query, do: @flag_long_lived_query

  @doc "Returns `kDNSServiceFlagsForceMulticast` (`0x400`)."
  @spec flag_force_multicast() :: 0x400
  def flag_force_multicast, do: @flag_force_multicast

  @doc "Returns `kDNSServiceFlagsKnownUnique` (`0x800`)."
  @spec flag_known_unique() :: 0x800
  def flag_known_unique, do: @flag_known_unique

  @doc "Returns `kDNSServiceFlagsReturnIntermediates` (`0x1000`)."
  @spec flag_return_intermediates() :: 0x1000
  def flag_return_intermediates, do: @flag_return_intermediates

  @doc "Returns `kDNSServiceFlagsShareConnection` (`0x4000`)."
  @spec flag_share_connection() :: 0x4000
  def flag_share_connection, do: @flag_share_connection

  @doc "Returns `kDNSServiceFlagsSuppressUnusable` (`0x8000`)."
  @spec flag_suppress_unusable() :: 0x8000
  def flag_suppress_unusable, do: @flag_suppress_unusable

  @doc "Returns `kDNSServiceFlagsTimeout` (`0x10000`)."
  @spec flag_timeout() :: 0x10000
  def flag_timeout, do: @flag_timeout

  @doc "Returns `kDNSServiceFlagsIncludeP2P` (`0x20000`)."
  @spec flag_include_p2p() :: 0x20000
  def flag_include_p2p, do: @flag_include_p2p

  @doc "Returns `kDNSServiceFlagsIncludeAWDL` (`0x100000`)."
  @spec flag_include_awdl() :: 0x100000
  def flag_include_awdl, do: @flag_include_awdl

  @doc "Returns `kDNSServiceFlagsUnicastResponse` (`0x400000`)."
  @spec flag_unicast_response() :: 0x400000
  def flag_unicast_response, do: @flag_unicast_response

  @doc "Returns `kDNSServiceProtocol_IPv4` (`0x01`)."
  @spec protocol_ipv4() :: 0x01
  def protocol_ipv4, do: @protocol_ipv4

  @doc "Returns `kDNSServiceProtocol_IPv6` (`0x02`)."
  @spec protocol_ipv6() :: 0x02
  def protocol_ipv6, do: @protocol_ipv6

  @doc "Returns `kDNSServiceClass_IN` (`1`)."
  @spec class_in() :: 1
  def class_in, do: @class_in

  @doc "Returns `kDNSServiceType_A` (`1`)."
  @spec type_a() :: 1
  def type_a, do: @type_a

  @doc "Returns `kDNSServiceType_CNAME` (`5`)."
  @spec type_cname() :: 5
  def type_cname, do: @type_cname

  @doc "Returns `kDNSServiceType_PTR` (`12`)."
  @spec type_ptr() :: 12
  def type_ptr, do: @type_ptr

  @doc "Returns `kDNSServiceType_TXT` (`16`)."
  @spec type_txt() :: 16
  def type_txt, do: @type_txt

  @doc "Returns `kDNSServiceType_AAAA` (`28`)."
  @spec type_aaaa() :: 28
  def type_aaaa, do: @type_aaaa

  @doc "Returns `kDNSServiceType_SRV` (`33`)."
  @spec type_srv() :: 33
  def type_srv, do: @type_srv

  @doc "Returns `kDNSServiceType_ANY` (`255`)."
  @spec type_any() :: 255
  def type_any, do: @type_any

  @doc "Returns `kDNSServiceErr_BadParam` (`-65540`)."
  @spec err_bad_param() :: -65_540
  def err_bad_param, do: @err_bad_param

  @doc "Returns `kDNSServiceErr_NameConflict` (`-65548`)."
  @spec err_name_conflict() :: -65_548
  def err_name_conflict, do: @err_name_conflict

  @doc "Returns `kDNSServiceErr_NoSuchRecord` (`-65554`)."
  @spec err_no_such_record() :: -65_554
  def err_no_such_record, do: @err_no_such_record

  @doc "Returns `kDNSServiceErr_PolicyDenied` (`-65570`)."
  @spec err_policy_denied() :: -65_570
  def err_policy_denied, do: @err_policy_denied

  @doc """
  Maps a signed 32-bit `DNSServiceErrorType` status code to a symbolic reason.
  """
  @spec error_reason(integer()) :: error_reason()
  def error_reason(@err_no_error), do: :ok
  def error_reason(@err_unknown), do: :unknown
  def error_reason(@err_no_such_name), do: :no_such_name
  def error_reason(@err_no_memory), do: :no_memory
  def error_reason(@err_bad_param), do: :bad_param
  def error_reason(@err_bad_reference), do: :bad_reference
  def error_reason(@err_bad_state), do: :bad_state
  def error_reason(@err_bad_flags), do: :bad_flags
  def error_reason(@err_unsupported), do: :unsupported
  def error_reason(@err_not_initialized), do: :not_initialized
  def error_reason(@err_already_registered), do: :already_registered
  def error_reason(@err_name_conflict), do: :collision
  def error_reason(@err_invalid), do: :invalid
  def error_reason(@err_firewall), do: :firewall
  def error_reason(@err_incompatible), do: :incompatible
  def error_reason(@err_bad_interface_index), do: :bad_interface_index
  def error_reason(@err_refused), do: :refused
  def error_reason(@err_no_such_record), do: :no_such_record
  def error_reason(@err_no_auth), do: :no_auth
  def error_reason(@err_service_not_running), do: :service_not_running
  def error_reason(@err_timeout), do: :timeout
  def error_reason(@err_defunct_connection), do: :defunct_connection
  def error_reason(@err_policy_denied), do: :policy_denied
  def error_reason(code) when is_integer(code), do: {:code, code}

  @doc """
  Normalizes a raw TXT record binary per RFC 6763: an empty TXT record (`<<>>`)
  is encoded on `mDNSResponder` as the canonical single zero byte (`<<0>>`).
  """
  @spec normalize_txt(binary()) :: binary()
  def normalize_txt(<<>>), do: <<0>>
  def normalize_txt(bin) when is_binary(bin), do: bin

  @doc """
  Returns `true` if `binary` contains no embedded NUL (`0`) bytes.
  """
  @spec nul_free?(binary()) :: boolean()
  def nul_free?(<<>>), do: true
  def nul_free?(<<0, _rest::binary>>), do: false
  def nul_free?(<<_byte, rest::binary>>), do: nul_free?(rest)

  @doc """
  Returns the safe default `ipc_flags` for a request:
  `0` for `:connection`, `:cancel`, and `:reconfirm_record`, and
  `IPC_FLAGS_NOERRSD` (`0x4`) for all multiplexed/record operations.
  """
  @spec default_ipc_flags(request()) :: non_neg_integer()
  def default_ipc_flags(:connection), do: 0
  def default_ipc_flags(:cancel), do: 0
  def default_ipc_flags({:reconfirm_record, _}), do: 0
  def default_ipc_flags(_request), do: Header.ipc_flag_noerrsd()

  @doc """
  Encodes a request with keyword options (`:client_context`, `:reg_index`,
  `:ipc_flags`, and optional `:ctrl_path` when `IPC_FLAGS_NOERRSD` is not set).
  """
  @spec encode_request(request(), keyword()) :: {:ok, binary()} | {:error, atom()}
  def encode_request(request, opts \\ []) when is_list(opts) do
    ctx = Keyword.get(opts, :client_context, @zero_context)
    reg_index = Keyword.get(opts, :reg_index, 0)
    ipc_flags = Keyword.get(opts, :ipc_flags, default_ipc_flags(request))
    ctrl_path = Keyword.get(opts, :ctrl_path, nil)

    encode_request(request, ctx, reg_index, ipc_flags, ctrl_path)
  end

  @doc """
  Encodes a request with explicit `client_context`, `reg_index`, and
  `ipc_flags` (omitting `ctrl_path`).
  """
  @spec encode_request(request(), Header.client_context(), non_neg_integer(), non_neg_integer()) ::
          {:ok, binary()} | {:error, atom()}
  def encode_request(request, client_context, reg_index, ipc_flags) do
    encode_request(request, client_context, reg_index, ipc_flags, nil)
  end

  @doc """
  Encodes a request with explicit `client_context`, `reg_index`, `ipc_flags`,
  and optional `ctrl_path` (`nil` to omit).
  """
  @spec encode_request(
          request(),
          Header.client_context(),
          non_neg_integer(),
          non_neg_integer(),
          binary() | nil
        ) :: {:ok, binary()} | {:error, atom()}
  def encode_request(request, client_context, reg_index, ipc_flags, ctrl_path) do
    with :ok <- validate_ipc_flags(ipc_flags, ctrl_path),
         {:ok, op, payload} <- encode_request_payload(request),
         {:ok, body} <- prepend_ctrl_path(payload, ctrl_path) do
      wrap_frame(op, ipc_flags, client_context, reg_index, body)
    end
  end

  @doc """
  Encodes a daemon reply frame (for testing, verification, and round-trip laws).
  """
  @spec encode_reply(
          reply(),
          Header.client_context(),
          non_neg_integer(),
          non_neg_integer(),
          binary()
        ) :: {:ok, binary()} | {:error, atom()}
  def encode_reply(
        reply,
        client_context \\ @zero_context,
        reg_index \\ 0,
        ipc_flags \\ 0,
        trailing_tlvs \\ <<>>
      ) do
    if is_binary(trailing_tlvs) do
      with {:ok, op, payload} <- encode_reply_payload(reply) do
        wrap_frame(
          op,
          ipc_flags,
          client_context,
          reg_index,
          <<payload::binary, trailing_tlvs::binary>>
        )
      end
    else
      {:error, :invalid_trailing_tlvs}
    end
  end

  @doc """
  Decodes an exact wire frame (28-byte header + `datalen` payload) into
  `{:ok, header, message}`.
  """
  @spec decode_frame(binary()) :: {:ok, Header.t(), request() | reply()} | {:error, atom()}
  def decode_frame(binary) when is_binary(binary) do
    case Header.take(binary) do
      {:ok, %Header{datalen: datalen, op: op} = hdr, rest} ->
        if byte_size(rest) == datalen do
          if op >= 64 do
            with {:ok, reply} <- decode_reply(hdr, rest), do: {:ok, hdr, reply}
          else
            with {:ok, req} <- decode_request(hdr, rest), do: {:ok, hdr, req}
          end
        else
          {:error, :datalen_mismatch}
        end

      {:more, _} ->
        {:error, :truncated_header}

      {:error, reason} ->
        {:error, reason}
    end
  end

  def decode_frame(_other), do: {:error, :invalid_input}

  @doc """
  Decodes a request payload given its `%Header{}`.

  When `ctrl_path?: true` is passed (and `IPC_FLAGS_NOERRSD` is not set), strips
  the leading NUL-terminated `ctrl_path` before decoding the op payload.
  """
  @spec decode_request(Header.t(), binary(), boolean()) :: {:ok, request()} | {:error, atom()}
  def decode_request(header, payload, ctrl_path? \\ false)

  def decode_request(%Header{op: op, ipc_flags: ipc_flags}, payload, ctrl_path?)
      when is_integer(op) and is_integer(ipc_flags) and is_binary(payload) and
             is_boolean(ctrl_path?) do
    with {:ok, body} <- strip_ctrl_path(payload, ipc_flags, ctrl_path?) do
      decode_request_payload(op, body)
    end
  end

  def decode_request(_header, _payload, _ctrl_path?), do: {:error, :invalid_input}

  @doc """
  Total decoder for daemon reply payloads.

  Ignores any trailing bytes within `hdr.datalen` (such as `IPC_FLAGS_TRAILING_TLVS`)
  and returns `{:error, reason}` on truncated or malformed payloads without raising.
  """
  @spec decode_reply(Header.t(), binary()) :: {:ok, reply()} | {:error, atom()}
  def decode_reply(%Header{op: op}, payload) when is_integer(op) and is_binary(payload) do
    decode_reply_payload(op, payload)
  end

  def decode_reply(_header, _payload), do: {:error, :invalid_input}

  @doc """
  Escapes a single DNS-SD label (e.g. a service instance name) using RFC 1035 /
  DNS-SD backslash escaping for `.`, `\\`, and control/non-printable bytes.
  """
  @spec escape_label(binary()) :: binary()
  def escape_label(label) when is_binary(label) do
    do_escape_label(label, <<>>)
  end

  @doc """
  Unescapes a single DNS-SD escaped label (`\\.` -> `.`, `\\\\` -> `\\`,
  `\\DDD` -> byte value). Rejects unescaped `.`, truncated decimal escapes
  such as `\\12` or `\\9`, out-of-range decimal escapes (`> 255`), and trailing
  backslashes.
  """
  @spec unescape_label(binary()) :: {:ok, binary()} | {:error, :invalid_escape}
  def unescape_label(escaped) when is_binary(escaped) do
    do_unescape_label(escaped, <<>>)
  end

  @doc """
  Splits a DNS-escaped service fullname (such as
  `"My\\.App\\032Name._http._tcp.local."`) into its unescaped labels without
  splitting on escaped dots (`\\.`). Rejects empty labels (e.g. `""`,
  `"a..local."`, `"a.local.."`), truncated decimal escapes, and trailing
  backslashes.
  """
  @spec split_escaped_fullname(binary()) :: {:ok, [binary()]} | {:error, :invalid_escape}
  def split_escaped_fullname(<<>>), do: {:error, :invalid_escape}

  def split_escaped_fullname(fullname) when is_binary(fullname) do
    do_split_fullname(fullname, <<>>, [])
  end

  # -- Validation & Framing Helpers --

  defp validate_ipc_flags(ipc_flags, ctrl_path)
       when is_integer(ipc_flags) and ipc_flags >= 0 and ipc_flags <= @max_u32 do
    noreply? = band(ipc_flags, Header.ipc_flag_noreply()) != 0
    noerrsd? = band(ipc_flags, Header.ipc_flag_noerrsd()) != 0

    cond do
      noreply? and noerrsd? ->
        {:error, :invalid_ipc_flags}

      noerrsd? and not is_nil(ctrl_path) ->
        {:error, :ctrl_path_forbidden_with_noerrsd}

      true ->
        :ok
    end
  end

  defp validate_ipc_flags(_ipc_flags, _ctrl_path), do: {:error, :invalid_ipc_flags}

  defp prepend_ctrl_path(payload, nil), do: {:ok, payload}

  defp prepend_ctrl_path(payload, ctrl_path) when is_binary(ctrl_path) do
    if nul_free?(ctrl_path) do
      {:ok, <<ctrl_path::binary, 0, payload::binary>>}
    else
      {:error, :embedded_nul}
    end
  end

  defp prepend_ctrl_path(_payload, _ctrl_path), do: {:error, :invalid_ctrl_path}

  defp strip_ctrl_path(payload, _ipc_flags, false), do: {:ok, payload}

  defp strip_ctrl_path(payload, ipc_flags, true) do
    if band(ipc_flags, Header.ipc_flag_noerrsd()) != 0 do
      {:ok, payload}
    else
      case take_cstring(payload) do
        {:ok, _ctrl_path, rest} -> {:ok, rest}
        {:error, reason} -> {:error, reason}
      end
    end
  end

  defp wrap_frame(op, ipc_flags, client_context, reg_index, body) do
    hdr = %Header{
      version: Header.version(),
      datalen: byte_size(body),
      ipc_flags: ipc_flags,
      op: op,
      client_context: client_context,
      reg_index: reg_index
    }

    case Header.encode(hdr) do
      {:ok, hdr_bin} -> {:ok, <<hdr_bin::binary, body::binary>>}
      {:error, reason} -> {:error, reason}
    end
  end

  # -- Request Payload Encoding --

  defp encode_request_payload(:connection), do: {:ok, 1, <<>>}
  defp encode_request_payload(:cancel), do: {:ok, 63, <<>>}

  defp encode_request_payload(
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
       )
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 and
              is_integer(ifi) and ifi >= 0 and ifi <= @max_u32 and
              is_binary(name) and is_binary(regtype) and is_binary(domain) and is_binary(host) and
              is_integer(port) and port >= 0 and port <= @max_u16 and
              is_binary(txt_record) do
    txt_wire = normalize_txt(txt_record)

    cond do
      byte_size(txt_wire) > @max_u16 ->
        {:error, :txt_too_large}

      not (nul_free?(name) and nul_free?(regtype) and nul_free?(domain) and nul_free?(host)) ->
        {:error, :embedded_nul}

      true ->
        {:ok, 5,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, name::binary, 0, regtype::binary, 0,
           domain::binary, 0, host::binary, 0, port::unsigned-big-16,
           byte_size(txt_wire)::unsigned-big-16, txt_wire::binary>>}
    end
  end

  defp encode_request_payload(
         {:browse, %{flags: flags, interface_index: ifi, regtype: regtype, domain: domain}}
       )
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 and
              is_integer(ifi) and ifi >= 0 and ifi <= @max_u32 and
              is_binary(regtype) and is_binary(domain) do
    if nul_free?(regtype) and nul_free?(domain) do
      {:ok, 6,
       <<flags::unsigned-big-32, ifi::unsigned-big-32, regtype::binary, 0, domain::binary, 0>>}
    else
      {:error, :embedded_nul}
    end
  end

  defp encode_request_payload(
         {:resolve,
          %{flags: flags, interface_index: ifi, name: name, regtype: regtype, domain: domain}}
       )
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 and
              is_integer(ifi) and ifi >= 0 and ifi <= @max_u32 and
              is_binary(name) and is_binary(regtype) and is_binary(domain) do
    if nul_free?(name) and nul_free?(regtype) and nul_free?(domain) do
      {:ok, 7,
       <<flags::unsigned-big-32, ifi::unsigned-big-32, name::binary, 0, regtype::binary, 0,
         domain::binary, 0>>}
    else
      {:error, :embedded_nul}
    end
  end

  defp encode_request_payload(
         {:addrinfo,
          %{flags: flags, interface_index: ifi, protocol: protocol, hostname: hostname}}
       )
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 and
              is_integer(ifi) and ifi >= 0 and ifi <= @max_u32 and
              is_integer(protocol) and protocol >= 0 and protocol <= @max_u32 and
              is_binary(hostname) do
    if nul_free?(hostname) do
      {:ok, 15,
       <<flags::unsigned-big-32, ifi::unsigned-big-32, protocol::unsigned-big-32,
         hostname::binary, 0>>}
    else
      {:error, :embedded_nul}
    end
  end

  defp encode_request_payload(
         {:query,
          %{flags: flags, interface_index: ifi, name: name, rr_type: rr_type, rr_class: rr_class}}
       )
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 and
              is_integer(ifi) and ifi >= 0 and ifi <= @max_u32 and
              is_binary(name) and
              is_integer(rr_type) and rr_type >= 0 and rr_type <= @max_u16 and
              is_integer(rr_class) and rr_class >= 0 and rr_class <= @max_u16 do
    if nul_free?(name) do
      {:ok, 8,
       <<flags::unsigned-big-32, ifi::unsigned-big-32, name::binary, 0, rr_type::unsigned-big-16,
         rr_class::unsigned-big-16>>}
    else
      {:error, :embedded_nul}
    end
  end

  defp encode_request_payload({:enumeration, %{flags: flags, interface_index: ifi}})
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 and
              is_integer(ifi) and ifi >= 0 and ifi <= @max_u32 do
    {:ok, 4, <<flags::unsigned-big-32, ifi::unsigned-big-32>>}
  end

  defp encode_request_payload(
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
       )
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 and
              is_integer(ifi) and ifi >= 0 and ifi <= @max_u32 and
              is_binary(fullname) and
              is_integer(rr_type) and rr_type >= 0 and rr_type <= @max_u16 and
              is_integer(rr_class) and rr_class >= 0 and rr_class <= @max_u16 and
              is_binary(rdata) and
              is_integer(ttl) and ttl >= 0 and ttl <= @max_u32 do
    cond do
      byte_size(rdata) > @max_u16 ->
        {:error, :rdata_too_large}

      not nul_free?(fullname) ->
        {:error, :embedded_nul}

      true ->
        {:ok, 2,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, fullname::binary, 0,
           rr_type::unsigned-big-16, rr_class::unsigned-big-16, byte_size(rdata)::unsigned-big-16,
           rdata::binary, ttl::unsigned-big-32>>}
    end
  end

  defp encode_request_payload(
         {:add_record, %{flags: flags, rr_type: rr_type, rdata: rdata, ttl: ttl}}
       )
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 and
              is_integer(rr_type) and rr_type >= 0 and rr_type <= @max_u16 and
              is_binary(rdata) and
              is_integer(ttl) and ttl >= 0 and ttl <= @max_u32 do
    if byte_size(rdata) > @max_u16 do
      {:error, :rdata_too_large}
    else
      {:ok, 10,
       <<flags::unsigned-big-32, rr_type::unsigned-big-16, byte_size(rdata)::unsigned-big-16,
         rdata::binary, ttl::unsigned-big-32>>}
    end
  end

  defp encode_request_payload({:update_record, %{flags: flags, rdata: rdata, ttl: ttl}})
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 and
              is_binary(rdata) and
              is_integer(ttl) and ttl >= 0 and ttl <= @max_u32 do
    if byte_size(rdata) > @max_u16 do
      {:error, :rdata_too_large}
    else
      {:ok, 11,
       <<flags::unsigned-big-32, byte_size(rdata)::unsigned-big-16, rdata::binary,
         ttl::unsigned-big-32>>}
    end
  end

  defp encode_request_payload({:remove_record, %{flags: flags}})
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 do
    {:ok, 3, <<flags::unsigned-big-32>>}
  end

  defp encode_request_payload(
         {:reconfirm_record,
          %{
            flags: flags,
            interface_index: ifi,
            fullname: fullname,
            rr_type: rr_type,
            rr_class: rr_class,
            rdata: rdata
          }}
       )
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 and
              is_integer(ifi) and ifi >= 0 and ifi <= @max_u32 and
              is_binary(fullname) and
              is_integer(rr_type) and rr_type >= 0 and rr_type <= @max_u16 and
              is_integer(rr_class) and rr_class >= 0 and rr_class <= @max_u16 and
              is_binary(rdata) do
    cond do
      byte_size(rdata) > @max_u16 ->
        {:error, :rdata_too_large}

      not nul_free?(fullname) ->
        {:error, :embedded_nul}

      true ->
        {:ok, 9,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, fullname::binary, 0,
           rr_type::unsigned-big-16, rr_class::unsigned-big-16, byte_size(rdata)::unsigned-big-16,
           rdata::binary>>}
    end
  end

  defp encode_request_payload(_other), do: {:error, :invalid_request}

  # -- Request Payload Decoding --

  defp decode_request_payload(1, <<>>), do: {:ok, :connection}
  defp decode_request_payload(1, _), do: {:error, :invalid_payload}

  defp decode_request_payload(63, <<>>), do: {:ok, :cancel}
  defp decode_request_payload(63, _), do: {:error, :invalid_payload}

  defp decode_request_payload(
         5,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, rest::binary>>
       ) do
    with {:ok, name, rest} <- take_cstring(rest),
         {:ok, regtype, rest} <- take_cstring(rest),
         {:ok, domain, rest} <- take_cstring(rest),
         {:ok, host, rest} <- take_cstring(rest),
         {:ok, port, txt_record, _tail} <- take_port_and_txt(rest) do
      {:ok,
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
        }}}
    end
  end

  defp decode_request_payload(
         6,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, rest::binary>>
       ) do
    with {:ok, regtype, rest} <- take_cstring(rest),
         {:ok, domain, _tail} <- take_cstring(rest) do
      {:ok, {:browse, %{flags: flags, interface_index: ifi, regtype: regtype, domain: domain}}}
    end
  end

  defp decode_request_payload(
         7,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, rest::binary>>
       ) do
    with {:ok, name, rest} <- take_cstring(rest),
         {:ok, regtype, rest} <- take_cstring(rest),
         {:ok, domain, _tail} <- take_cstring(rest) do
      {:ok,
       {:resolve,
        %{flags: flags, interface_index: ifi, name: name, regtype: regtype, domain: domain}}}
    end
  end

  defp decode_request_payload(
         15,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, protocol::unsigned-big-32, rest::binary>>
       ) do
    with {:ok, hostname, _tail} <- take_cstring(rest) do
      {:ok,
       {:addrinfo, %{flags: flags, interface_index: ifi, protocol: protocol, hostname: hostname}}}
    end
  end

  defp decode_request_payload(
         8,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, rest::binary>>
       ) do
    case take_cstring(rest) do
      {:ok, name, <<rr_type::unsigned-big-16, rr_class::unsigned-big-16, _tail::binary>>} ->
        {:ok,
         {:query,
          %{flags: flags, interface_index: ifi, name: name, rr_type: rr_type, rr_class: rr_class}}}

      {:ok, _name, _short} ->
        {:error, :truncated_payload}

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp decode_request_payload(
         4,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, _tail::binary>>
       ) do
    {:ok, {:enumeration, %{flags: flags, interface_index: ifi}}}
  end

  defp decode_request_payload(
         2,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, rest::binary>>
       ) do
    with {:ok, fullname, rest} <- take_cstring(rest),
         {:ok, rr_type, rr_class, rdata, ttl, _tail} <- take_rr_with_ttl(rest) do
      {:ok,
       {:reg_record,
        %{
          flags: flags,
          interface_index: ifi,
          fullname: fullname,
          rr_type: rr_type,
          rr_class: rr_class,
          rdata: rdata,
          ttl: ttl
        }}}
    end
  end

  defp decode_request_payload(
         10,
         <<flags::unsigned-big-32, rr_type::unsigned-big-16, rdlen::unsigned-big-16,
           rest::binary>>
       ) do
    if byte_size(rest) >= rdlen + 4 do
      <<rdata::binary-size(rdlen), ttl::unsigned-big-32, _tail::binary>> = rest
      {:ok, {:add_record, %{flags: flags, rr_type: rr_type, rdata: rdata, ttl: ttl}}}
    else
      {:error, :truncated_payload}
    end
  end

  defp decode_request_payload(
         11,
         <<flags::unsigned-big-32, rdlen::unsigned-big-16, rest::binary>>
       ) do
    if byte_size(rest) >= rdlen + 4 do
      <<rdata::binary-size(rdlen), ttl::unsigned-big-32, _tail::binary>> = rest
      {:ok, {:update_record, %{flags: flags, rdata: rdata, ttl: ttl}}}
    else
      {:error, :truncated_payload}
    end
  end

  defp decode_request_payload(3, <<flags::unsigned-big-32, _tail::binary>>) do
    {:ok, {:remove_record, %{flags: flags}}}
  end

  defp decode_request_payload(
         9,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, rest::binary>>
       ) do
    case take_cstring(rest) do
      {:ok, fullname,
       <<rr_type::unsigned-big-16, rr_class::unsigned-big-16, rdlen::unsigned-big-16,
         tail::binary>>} ->
        if byte_size(tail) >= rdlen do
          <<rdata::binary-size(rdlen), _extra::binary>> = tail

          {:ok,
           {:reconfirm_record,
            %{
              flags: flags,
              interface_index: ifi,
              fullname: fullname,
              rr_type: rr_type,
              rr_class: rr_class,
              rdata: rdata
            }}}
        else
          {:error, :truncated_payload}
        end

      {:ok, _fullname, _short} ->
        {:error, :truncated_payload}

      {:error, reason} ->
        {:error, reason}
    end
  end

  defp decode_request_payload(op, _payload)
       when op in [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15],
       do: {:error, :truncated_payload}

  defp decode_request_payload(_op, _payload), do: {:error, :unsupported_op}

  # -- Reply Payload Encoding --

  defp encode_reply_payload(
         {:enumeration_reply, %{flags: flags, interface_index: ifi, error: error, domain: domain}}
       )
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 and
              is_integer(ifi) and ifi >= 0 and ifi <= @max_u32 and
              is_integer(error) and error >= @min_s32 and error <= @max_s32 and
              is_binary(domain) do
    if nul_free?(domain) do
      {:ok, 64,
       <<flags::unsigned-big-32, ifi::unsigned-big-32, error::signed-big-32, domain::binary, 0>>}
    else
      {:error, :embedded_nul}
    end
  end

  defp encode_reply_payload(
         {:reg_service_reply,
          %{
            flags: flags,
            interface_index: ifi,
            error: error,
            name: name,
            regtype: regtype,
            domain: domain
          }}
       )
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 and
              is_integer(ifi) and ifi >= 0 and ifi <= @max_u32 and
              is_integer(error) and error >= @min_s32 and error <= @max_s32 and
              is_binary(name) and is_binary(regtype) and is_binary(domain) do
    if nul_free?(name) and nul_free?(regtype) and nul_free?(domain) do
      {:ok, 65,
       <<flags::unsigned-big-32, ifi::unsigned-big-32, error::signed-big-32, name::binary, 0,
         regtype::binary, 0, domain::binary, 0>>}
    else
      {:error, :embedded_nul}
    end
  end

  defp encode_reply_payload(
         {:browse_reply,
          %{
            flags: flags,
            interface_index: ifi,
            error: error,
            name: name,
            regtype: regtype,
            domain: domain
          }}
       )
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 and
              is_integer(ifi) and ifi >= 0 and ifi <= @max_u32 and
              is_integer(error) and error >= @min_s32 and error <= @max_s32 and
              is_binary(name) and is_binary(regtype) and is_binary(domain) do
    if nul_free?(name) and nul_free?(regtype) and nul_free?(domain) do
      {:ok, 66,
       <<flags::unsigned-big-32, ifi::unsigned-big-32, error::signed-big-32, name::binary, 0,
         regtype::binary, 0, domain::binary, 0>>}
    else
      {:error, :embedded_nul}
    end
  end

  defp encode_reply_payload(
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
       )
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 and
              is_integer(ifi) and ifi >= 0 and ifi <= @max_u32 and
              is_integer(error) and error >= @min_s32 and error <= @max_s32 and
              is_binary(fullname) and is_binary(target) and
              is_integer(port) and port >= 0 and port <= @max_u16 and
              is_binary(txt_record) do
    cond do
      byte_size(txt_record) > @max_u16 ->
        {:error, :txt_too_large}

      not (nul_free?(fullname) and nul_free?(target)) ->
        {:error, :embedded_nul}

      true ->
        {:ok, 67,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, error::signed-big-32, fullname::binary,
           0, target::binary, 0, port::unsigned-big-16, byte_size(txt_record)::unsigned-big-16,
           txt_record::binary>>}
    end
  end

  defp encode_reply_payload(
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
       )
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 and
              is_integer(ifi) and ifi >= 0 and ifi <= @max_u32 and
              is_integer(error) and error >= @min_s32 and error <= @max_s32 and
              is_binary(name) and
              is_integer(rr_type) and rr_type >= 0 and rr_type <= @max_u16 and
              is_integer(rr_class) and rr_class >= 0 and rr_class <= @max_u16 and
              is_binary(rdata) and
              is_integer(ttl) and ttl >= 0 and ttl <= @max_u32 do
    cond do
      byte_size(rdata) > @max_u16 ->
        {:error, :rdata_too_large}

      not nul_free?(name) ->
        {:error, :embedded_nul}

      true ->
        {:ok, 68,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, error::signed-big-32, name::binary, 0,
           rr_type::unsigned-big-16, rr_class::unsigned-big-16, byte_size(rdata)::unsigned-big-16,
           rdata::binary, ttl::unsigned-big-32>>}
    end
  end

  defp encode_reply_payload(
         {:reg_record_reply, %{flags: flags, interface_index: ifi, error: error}}
       )
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 and
              is_integer(ifi) and ifi >= 0 and ifi <= @max_u32 and
              is_integer(error) and error >= @min_s32 and error <= @max_s32 do
    {:ok, 69, <<flags::unsigned-big-32, ifi::unsigned-big-32, error::signed-big-32>>}
  end

  defp encode_reply_payload(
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
       )
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 and
              is_integer(ifi) and ifi >= 0 and ifi <= @max_u32 and
              is_integer(error) and error >= @min_s32 and error <= @max_s32 and
              is_binary(hostname) and
              is_integer(rr_type) and rr_type >= 0 and rr_type <= @max_u16 and
              is_integer(rr_class) and rr_class >= 0 and rr_class <= @max_u16 and
              is_binary(rdata) and
              is_integer(ttl) and ttl >= 0 and ttl <= @max_u32 do
    cond do
      byte_size(rdata) > @max_u16 ->
        {:error, :rdata_too_large}

      not nul_free?(hostname) ->
        {:error, :embedded_nul}

      true ->
        {:ok, 72,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, error::signed-big-32, hostname::binary,
           0, rr_type::unsigned-big-16, rr_class::unsigned-big-16,
           byte_size(rdata)::unsigned-big-16, rdata::binary, ttl::unsigned-big-32>>}
    end
  end

  defp encode_reply_payload({:async_error, %{flags: flags, interface_index: ifi, error: error}})
       when is_integer(flags) and flags >= 0 and flags <= @max_u32 and
              is_integer(ifi) and ifi >= 0 and ifi <= @max_u32 and
              is_integer(error) and error >= @min_s32 and error <= @max_s32 do
    # Matches Apple uds_daemon.c returnAsyncErrorCode() 18-byte layout.
    {:ok, 73,
     <<flags::unsigned-big-32, ifi::unsigned-big-32, error::signed-big-32, 0, 0, 0::16, 0::16>>}
  end

  defp encode_reply_payload(_other), do: {:error, :invalid_reply}

  # -- Reply Payload Decoding (ignores trailing TLV bytes within datalen) --

  defp decode_reply_payload(
         64,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, error::signed-big-32, rest::binary>>
       ) do
    with {:ok, domain, _tail} <- take_cstring(rest) do
      {:ok,
       {:enumeration_reply, %{flags: flags, interface_index: ifi, error: error, domain: domain}}}
    end
  end

  defp decode_reply_payload(
         65,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, error::signed-big-32, rest::binary>>
       ) do
    decode_service_triplet(:reg_service_reply, flags, ifi, error, rest)
  end

  defp decode_reply_payload(
         66,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, error::signed-big-32, rest::binary>>
       ) do
    decode_service_triplet(:browse_reply, flags, ifi, error, rest)
  end

  defp decode_reply_payload(
         67,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, error::signed-big-32, rest::binary>>
       ) do
    with {:ok, fullname, rest} <- take_cstring(rest),
         {:ok, target, rest} <- take_cstring(rest),
         {:ok, port, txt_record, _tail} <- take_port_and_txt(rest) do
      {:ok,
       {:resolve_reply,
        %{
          flags: flags,
          interface_index: ifi,
          error: error,
          fullname: fullname,
          target: target,
          port: port,
          txt_record: txt_record
        }}}
    end
  end

  defp decode_reply_payload(
         68,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, error::signed-big-32, rest::binary>>
       ) do
    with {:ok, name, rest} <- take_cstring(rest),
         {:ok, rr_type, rr_class, rdata, ttl, _tail} <- take_rr_with_ttl(rest) do
      {:ok,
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
        }}}
    end
  end

  defp decode_reply_payload(
         69,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, error::signed-big-32, _tail::binary>>
       ) do
    {:ok, {:reg_record_reply, %{flags: flags, interface_index: ifi, error: error}}}
  end

  defp decode_reply_payload(
         72,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, error::signed-big-32, rest::binary>>
       ) do
    with {:ok, hostname, rest} <- take_cstring(rest),
         {:ok, rr_type, rr_class, rdata, ttl, _tail} <- take_rr_with_ttl(rest) do
      {:ok,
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
        }}}
    end
  end

  defp decode_reply_payload(
         73,
         <<flags::unsigned-big-32, ifi::unsigned-big-32, error::signed-big-32, _tail::binary>>
       ) do
    {:ok, {:async_error, %{flags: flags, interface_index: ifi, error: error}}}
  end

  defp decode_reply_payload(op, _payload) when op in [64, 65, 66, 67, 68, 69, 72, 73],
    do: {:error, :truncated_payload}

  defp decode_reply_payload(_op, _payload), do: {:error, :unsupported_op}

  defp decode_service_triplet(tag, flags, ifi, error, rest) do
    with {:ok, name, rest} <- take_cstring(rest),
         {:ok, regtype, rest} <- take_cstring(rest),
         {:ok, domain, _tail} <- take_cstring(rest) do
      {:ok,
       {tag,
        %{
          flags: flags,
          interface_index: ifi,
          error: error,
          name: name,
          regtype: regtype,
          domain: domain
        }}}
    end
  end

  # -- Binary Field Helpers --

  defp take_cstring(bin) do
    case find_nul(bin, 0) do
      {:found, len} ->
        <<str::binary-size(len), 0, rest::binary>> = bin
        {:ok, str, rest}

      :not_found ->
        {:error, :unterminated_string}
    end
  end

  defp find_nul(<<0, _rest::binary>>, idx), do: {:found, idx}
  defp find_nul(<<_byte, rest::binary>>, idx), do: find_nul(rest, idx + 1)
  defp find_nul(<<>>, _idx), do: :not_found

  defp take_port_and_txt(<<port::unsigned-big-16, txt_len::unsigned-big-16, rest::binary>>) do
    if byte_size(rest) >= txt_len do
      <<txt::binary-size(txt_len), tail::binary>> = rest
      {:ok, port, txt, tail}
    else
      {:error, :truncated_payload}
    end
  end

  defp take_port_and_txt(_), do: {:error, :truncated_payload}

  defp take_rr_with_ttl(
         <<rr_type::unsigned-big-16, rr_class::unsigned-big-16, rdlen::unsigned-big-16,
           rest::binary>>
       ) do
    if byte_size(rest) >= rdlen + 4 do
      <<rdata::binary-size(rdlen), ttl::unsigned-big-32, tail::binary>> = rest
      {:ok, rr_type, rr_class, rdata, ttl, tail}
    else
      {:error, :truncated_payload}
    end
  end

  defp take_rr_with_ttl(_), do: {:error, :truncated_payload}

  # -- DNS-Escaped Label Helpers --

  defp do_escape_label(<<>>, acc), do: acc

  defp do_escape_label(<<?., rest::binary>>, acc) do
    do_escape_label(rest, <<acc::binary, "\\.">>)
  end

  defp do_escape_label(<<?\\, rest::binary>>, acc) do
    do_escape_label(rest, <<acc::binary, "\\\\">>)
  end

  defp do_escape_label(<<b, rest::binary>>, acc) when b <= 32 or b == 127 do
    d1 = div(b, 100) + ?0
    d2 = rem(div(b, 10), 10) + ?0
    d3 = rem(b, 10) + ?0
    do_escape_label(rest, <<acc::binary, ?\\, d1, d2, d3>>)
  end

  defp do_escape_label(<<b, rest::binary>>, acc) do
    do_escape_label(rest, <<acc::binary, b>>)
  end

  defp do_unescape_label(<<>>, acc), do: {:ok, acc}

  defp do_unescape_label(<<?., _rest::binary>>, _acc), do: {:error, :invalid_escape}

  defp do_unescape_label(<<?\\, rest::binary>>, acc) do
    case take_escaped_byte(rest) do
      {:ok, byte, rest2} -> do_unescape_label(rest2, <<acc::binary, byte>>)
      {:error, reason} -> {:error, reason}
    end
  end

  defp do_unescape_label(<<byte, rest::binary>>, acc) do
    do_unescape_label(rest, <<acc::binary, byte>>)
  end

  defp do_split_fullname(<<>>, <<>>, labels), do: {:ok, :lists.reverse(labels)}
  defp do_split_fullname(<<>>, current, labels), do: {:ok, :lists.reverse([current | labels])}

  defp do_split_fullname(<<?., _rest::binary>>, <<>>, _labels), do: {:error, :invalid_escape}

  defp do_split_fullname(<<?., rest::binary>>, current, labels) do
    do_split_fullname(rest, <<>>, [current | labels])
  end

  defp do_split_fullname(<<?\\, rest::binary>>, current, labels) do
    case take_escaped_byte(rest) do
      {:ok, byte, rest2} -> do_split_fullname(rest2, <<current::binary, byte>>, labels)
      {:error, reason} -> {:error, reason}
    end
  end

  defp do_split_fullname(<<byte, rest::binary>>, current, labels) do
    do_split_fullname(rest, <<current::binary, byte>>, labels)
  end

  defp take_escaped_byte(<<d1, d2, d3, rest::binary>>)
       when d1 in ?0..?9 and d2 in ?0..?9 and d3 in ?0..?9 do
    value = (d1 - ?0) * 100 + (d2 - ?0) * 10 + (d3 - ?0)

    if value <= 255 do
      {:ok, value, rest}
    else
      {:error, :invalid_escape}
    end
  end

  defp take_escaped_byte(<<d1, _rest::binary>>) when d1 in ?0..?9 do
    {:error, :invalid_escape}
  end

  defp take_escaped_byte(<<byte, rest::binary>>), do: {:ok, byte, rest}
  defp take_escaped_byte(<<>>), do: {:error, :invalid_escape}
end
