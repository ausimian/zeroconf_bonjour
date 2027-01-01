defmodule Zeroconf.Bonjour.Machine.Mux do
  @moduledoc """
  Pure Sans-I/O multiplexer state machine for a `mDNSResponder` UDS connection.

  Owns:
  - Initial `connection_request` and one-shot `reconfirm_record_request`
    synchronous 4-byte `mStatus` acknowledgement tracking.
  - Collision-free allocation of opaque 8-byte `client_context` tokens and
    32-bit `reg_index` record identifiers (never colliding with
    `TXT_RECORD_INDEX` `0xFFFF_FFFF`).
  - Correlation of `async_error_op` (`op = 73`) strictly by `client_context`
    (ignoring `reg_index`, which `mDNSResponder` leaves as `0`), including:
    - a stable per-record `update_context` for standalone `reg_record` updates
      so delayed or reordered asynchronous update errors remain observable with
      O(1) bookkeeping per active updated record; and
    - bounded consecutive single-target child-update attribution (up to 64) for
      service-attached `add_record` updates sharing the parent service's
      `client_context`, transitioning permanently to `:ambiguous` whenever
      mutations on distinct targets on the same service interleave so delayed
      errors route to the parent service reference and never misattribute to or
      destructively roll back another child record.
  - Local uniqueness enforcement across active `Unique` / `KnownUnique`
    `reg_record_request` registrations sharing a connection (working around
    `mDNSResponder` assigning `rr->RRSet = (uintptr_t)request->sd`).
  - Filtering of non-`A`/`AAAA` (e.g. `CNAME`) and per-family `NoSuchRecord`
    (`-65554`) `addrinfo_reply_op` frames without aborting active resolution.
  - Deterministic daemon EOF (`:eof`) fan-out notifying and releasing every
    pending synchronous caller and active watcher.
  """

  import Bitwise, only: [band: 2, bor: 2]

  alias Zeroconf.Bonjour.Wire.{Frame, Header}

  @zero_context <<0, 0, 0, 0, 0, 0, 0, 0>>
  @max_u64 0xFFFF_FFFF_FFFF_FFFF
  @txt_record_index Header.txt_record_index()
  @max_service_child_update_count 64

  @type phase :: :idle | :connecting | :reconfirming | :connected | :closed

  @type pending_sync_ack :: {:connect, term()} | {:reconfirm, term()} | nil

  @type op_kind ::
          :reg_service
          | :browse
          | :resolve
          | :addrinfo
          | :query
          | :enumeration
          | :reg_record

  @type service_mutation ::
          {:add_record, term(), non_neg_integer()}
          | {:update_record, term(), pos_integer()}
          | {:update_service_txt, term()}
          | {:remove_record, term()}
          | :ambiguous
          | nil

  @type op_entry :: %{
          ref: term(),
          kind: op_kind(),
          context: Header.client_context(),
          reg_index: non_neg_integer() | nil,
          children: [{non_neg_integer(), term()}],
          registered?: boolean(),
          last_mutation: service_mutation(),
          update_context: Header.client_context() | nil
        }

  @type record_entry :: %{
          ref: term(),
          context: Header.client_context(),
          owner_context: Header.client_context(),
          kind: :reg_record | :add_record
        }

  @type claim ::
          {reg_index :: non_neg_integer(), norm_labels :: [binary()],
           rr_type :: non_neg_integer(), rr_class :: non_neg_integer(),
           interface_index :: non_neg_integer(), unique? :: boolean()}

  @type action ::
          {:send, binary()}
          | {:reply, term(), :ok | {:error, term()}}
          | {:deliver, term(), term()}
          | :close

  @type event ::
          {:start_connection, term()}
          | {:start_reconfirm, term(), map()}
          | {:sync_ack, integer()}
          | {:open, term(), Frame.request()}
          | {:register_record, term(), map()}
          | {:add_record, term(), term(), map()}
          | {:update_service_txt, term(), binary(), non_neg_integer()}
          | {:update_record, term(), map()}
          | {:cancel, term()}
          | {:reply, Header.t(), Frame.reply()}
          | :eof

  @type t :: %__MODULE__{
          phase: phase(),
          pending_sync_ack: pending_sync_ack(),
          next_context_id: pos_integer(),
          next_reg_index: non_neg_integer(),
          operations: %{optional(Header.client_context()) => op_entry()},
          op_order: [Header.client_context()],
          refs: %{
            optional(term()) => {:op, Header.client_context()} | {:record, non_neg_integer()}
          },
          records: %{optional(non_neg_integer()) => record_entry()},
          claims: [claim()],
          pending_updates: %{
            optional(Header.client_context()) => {Header.client_context(), term()}
          }
        }

  defstruct phase: :idle,
            pending_sync_ack: nil,
            next_context_id: 1,
            next_reg_index: 0,
            operations: %{},
            op_order: [],
            refs: %{},
            records: %{},
            claims: [],
            pending_updates: %{}

  @doc "Creates a fresh idle multiplexer state."
  @spec new() :: t()
  def new, do: %__MODULE__{}

  @doc """
  Normalizes a DNS presentation name into canonical unescaped, ASCII-lowercased
  labels for local uniqueness comparison.
  """
  @spec normalize_dns_name(binary()) :: {:ok, [binary()]} | {:error, :invalid_escape}
  def normalize_dns_name(name) when is_binary(name) do
    case Frame.split_escaped_fullname(name) do
      {:ok, labels} -> {:ok, downcase_labels(labels)}
      {:error, reason} -> {:error, reason}
    end
  end

  @doc """
  Advances the multiplexer state machine by a single event, returning
  `{next_state, actions}`.
  """
  @spec step(t(), event()) :: {t(), [action()]}
  def step(%__MODULE__{phase: :idle} = mux, {:start_connection, caller}) do
    {:ok, frame} = Frame.encode_request(:connection, @zero_context, 0, 0)
    next = %{mux | phase: :connecting, pending_sync_ack: {:connect, caller}}
    {next, [{:send, frame}]}
  end

  def step(%__MODULE__{phase: :closed} = mux, {:start_connection, caller}) do
    {mux, [{:reply, caller, {:error, :closed}}]}
  end

  def step(%__MODULE__{} = mux, {:start_connection, caller}) do
    {mux, [{:reply, caller, {:error, :invalid_state}}]}
  end

  def step(%__MODULE__{phase: :idle} = mux, {:start_reconfirm, caller, params}) do
    case Frame.encode_request({:reconfirm_record, params}, @zero_context, 0, 0) do
      {:ok, frame} ->
        next = %{mux | phase: :reconfirming, pending_sync_ack: {:reconfirm, caller}}
        {next, [{:send, frame}]}

      {:error, reason} ->
        {mux, [{:reply, caller, {:error, reason}}]}
    end
  end

  def step(%__MODULE__{phase: :closed} = mux, {:start_reconfirm, caller, _params}) do
    {mux, [{:reply, caller, {:error, :closed}}]}
  end

  def step(%__MODULE__{} = mux, {:start_reconfirm, caller, _params}) do
    {mux, [{:reply, caller, {:error, :invalid_state}}]}
  end

  def step(
        %__MODULE__{phase: :connecting, pending_sync_ack: {:connect, caller}} = mux,
        {:sync_ack, 0}
      ) do
    {%{mux | phase: :connected, pending_sync_ack: nil}, [{:reply, caller, :ok}]}
  end

  def step(
        %__MODULE__{phase: :connecting, pending_sync_ack: {:connect, caller}} = mux,
        {:sync_ack, err}
      )
      when is_integer(err) do
    {%{mux | phase: :closed, pending_sync_ack: nil},
     [{:reply, caller, {:error, Frame.error_reason(err)}}, :close]}
  end

  def step(
        %__MODULE__{phase: :reconfirming, pending_sync_ack: {:reconfirm, caller}} = mux,
        {:sync_ack, 0}
      ) do
    {%{mux | phase: :closed, pending_sync_ack: nil}, [{:reply, caller, :ok}, :close]}
  end

  def step(
        %__MODULE__{phase: :reconfirming, pending_sync_ack: {:reconfirm, caller}} = mux,
        {:sync_ack, err}
      )
      when is_integer(err) do
    {%{mux | phase: :closed, pending_sync_ack: nil},
     [{:reply, caller, {:error, Frame.error_reason(err)}}, :close]}
  end

  def step(%__MODULE__{} = mux, {:sync_ack, _status}) do
    {mux, []}
  end

  def step(%__MODULE__{phase: :connected} = mux, {:open, ref, req}) do
    handle_open(mux, ref, req)
  end

  def step(%__MODULE__{phase: :closed} = mux, {:open, ref, _req}) do
    {mux, [{:deliver, ref, {:error, :closed}}]}
  end

  def step(%__MODULE__{} = mux, {:open, ref, _req}) do
    {mux, [{:deliver, ref, {:error, :not_connected}}]}
  end

  def step(%__MODULE__{phase: :connected} = mux, {:register_record, ref, params}) do
    handle_register_record(mux, ref, params)
  end

  def step(%__MODULE__{phase: :closed} = mux, {:register_record, ref, _params}) do
    {mux, [{:deliver, ref, {:error, :closed}}]}
  end

  def step(%__MODULE__{} = mux, {:register_record, ref, _params}) do
    {mux, [{:deliver, ref, {:error, :not_connected}}]}
  end

  def step(%__MODULE__{phase: :connected} = mux, {:add_record, service_ref, rec_ref, params}) do
    handle_add_record(mux, service_ref, rec_ref, params)
  end

  def step(%__MODULE__{phase: :closed} = mux, {:add_record, _service_ref, rec_ref, _params}) do
    {mux, [{:deliver, rec_ref, {:error, :closed}}]}
  end

  def step(%__MODULE__{} = mux, {:add_record, _service_ref, rec_ref, _params}) do
    {mux, [{:deliver, rec_ref, {:error, :not_connected}}]}
  end

  def step(
        %__MODULE__{phase: :connected} = mux,
        {:update_service_txt, service_ref, txt_record, ttl}
      ) do
    handle_update_service_txt(mux, service_ref, txt_record, ttl)
  end

  def step(%__MODULE__{phase: :closed} = mux, {:update_service_txt, service_ref, _txt, _ttl}) do
    {mux, [{:deliver, service_ref, {:error, :closed}}]}
  end

  def step(%__MODULE__{} = mux, {:update_service_txt, service_ref, _txt, _ttl}) do
    {mux, [{:deliver, service_ref, {:error, :not_connected}}]}
  end

  def step(%__MODULE__{phase: :connected} = mux, {:update_record, rec_ref, params}) do
    handle_update_record(mux, rec_ref, params)
  end

  def step(%__MODULE__{phase: :closed} = mux, {:update_record, rec_ref, _params}) do
    {mux, [{:deliver, rec_ref, {:error, :closed}}]}
  end

  def step(%__MODULE__{} = mux, {:update_record, rec_ref, _params}) do
    {mux, [{:deliver, rec_ref, {:error, :not_connected}}]}
  end

  def step(%__MODULE__{phase: :connected} = mux, {:cancel, ref}) do
    handle_cancel(mux, ref)
  end

  def step(%__MODULE__{} = mux, {:cancel, _ref}) do
    {mux, []}
  end

  def step(%__MODULE__{phase: :connected} = mux, {:reply, %Header{} = hdr, reply}) do
    handle_reply(mux, hdr, reply)
  end

  def step(%__MODULE__{} = mux, {:reply, _hdr, _reply}) do
    {mux, []}
  end

  def step(%__MODULE__{} = mux, :eof) do
    handle_eof(mux)
  end

  # -- Subordinate Operation Opening --

  defp handle_open(mux, ref, req) do
    cond do
      Map.has_key?(mux.refs, ref) ->
        {mux, [{:deliver, ref, {:error, :duplicate_ref}}]}

      mux.next_context_id > @max_u64 ->
        {mux, [{:deliver, ref, {:error, :context_exhausted}}]}

      true ->
        case prepare_shared_request(req) do
          {:ok, kind, shared_req} ->
            ctx = <<mux.next_context_id::unsigned-big-64>>

            case Frame.encode_request(shared_req, ctx, 0, Header.ipc_flag_noerrsd()) do
              {:ok, frame} ->
                entry = %{
                  ref: ref,
                  kind: kind,
                  context: ctx,
                  reg_index: nil,
                  children: [],
                  registered?: false,
                  last_mutation: nil,
                  update_context: nil
                }

                next = %{
                  mux
                  | next_context_id: mux.next_context_id + 1,
                    operations: Map.put(mux.operations, ctx, entry),
                    op_order: [ctx | mux.op_order],
                    refs: Map.put(mux.refs, ref, {:op, ctx})
                }

                {next, [{:send, frame}]}

              {:error, reason} ->
                {mux, [{:deliver, ref, {:error, reason}}]}
            end

          {:error, reason} ->
            {mux, [{:deliver, ref, {:error, reason}}]}
        end
    end
  end

  defp prepare_shared_request({kind, %{flags: flags} = params})
       when kind in [:reg_service, :browse, :resolve, :addrinfo, :query, :enumeration] and
              is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF do
    shared_flags = bor(flags, Frame.flag_share_connection())
    {:ok, kind, {kind, %{params | flags: shared_flags}}}
  end

  defp prepare_shared_request(_other), do: {:error, :invalid_request}

  # -- Record Registration (with local Unique RRSet collision enforcement) --

  defp handle_register_record(
         mux,
         ref,
         %{
           flags: flags,
           interface_index: ifi,
           fullname: fullname,
           rr_type: rr_type,
           rr_class: rr_class
         } = params
       )
       when is_integer(flags) and flags >= 0 and flags <= 0xFFFF_FFFF and
              is_integer(ifi) and ifi >= 0 and is_binary(fullname) and
              is_integer(rr_type) and is_integer(rr_class) do
    cond do
      Map.has_key?(mux.refs, ref) ->
        {mux, [{:deliver, ref, {:error, :duplicate_ref}}]}

      mux.next_context_id > @max_u64 ->
        {mux, [{:deliver, ref, {:error, :context_exhausted}}]}

      mux.next_reg_index >= @txt_record_index ->
        {mux, [{:deliver, ref, {:error, :reg_index_exhausted}}]}

      not valid_record_scope_flags?(flags) ->
        {mux, [{:deliver, ref, {:error, :bad_flags}}]}

      true ->
        unique? = unique_record_flag?(flags)

        case normalize_dns_name(fullname) do
          {:error, reason} ->
            {mux, [{:deliver, ref, {:error, reason}}]}

          {:ok, norm_name} ->
            if has_unique_conflict?(mux.claims, norm_name, rr_type, rr_class, ifi, unique?) do
              {mux, [{:deliver, ref, {:error, :collision}}]}
            else
              ctx = <<mux.next_context_id::unsigned-big-64>>
              reg_index = mux.next_reg_index

              case Frame.encode_request(
                     {:reg_record, params},
                     ctx,
                     reg_index,
                     Header.ipc_flag_noerrsd()
                   ) do
                {:ok, frame} ->
                  op_entry = %{
                    ref: ref,
                    kind: :reg_record,
                    context: ctx,
                    reg_index: reg_index,
                    children: [],
                    registered?: false,
                    last_mutation: nil,
                    update_context: nil
                  }

                  rec_entry = %{
                    ref: ref,
                    context: ctx,
                    owner_context: @zero_context,
                    kind: :reg_record
                  }

                  claim = {reg_index, norm_name, rr_type, rr_class, ifi, unique?}

                  next = %{
                    mux
                    | next_context_id: mux.next_context_id + 1,
                      next_reg_index: reg_index + 1,
                      operations: Map.put(mux.operations, ctx, op_entry),
                      op_order: [ctx | mux.op_order],
                      refs: Map.put(mux.refs, ref, {:op, ctx}),
                      records: Map.put(mux.records, reg_index, rec_entry),
                      claims: [claim | mux.claims]
                  }

                  {next, [{:send, frame}]}

                {:error, reason} ->
                  {mux, [{:deliver, ref, {:error, reason}}]}
              end
            end
        end
    end
  end

  defp handle_register_record(mux, ref, _params) do
    {mux, [{:deliver, ref, {:error, :invalid_request}}]}
  end

  defp valid_record_scope_flags?(flags) do
    shared = if band(flags, Frame.flag_shared()) != 0, do: 1, else: 0
    unique = if band(flags, Frame.flag_unique()) != 0, do: 1, else: 0
    known_unique = if band(flags, Frame.flag_known_unique()) != 0, do: 1, else: 0
    shared + unique + known_unique == 1
  end

  defp unique_record_flag?(flags) do
    band(flags, Frame.flag_unique()) != 0 or band(flags, Frame.flag_known_unique()) != 0
  end

  defp has_unique_conflict?([], _name, _rr_type, _rr_class, _ifi, _unique?), do: false

  defp has_unique_conflict?(
         [{_idx, c_name, c_type, c_class, c_ifi, c_unique?} | rest],
         name,
         rr_type,
         rr_class,
         ifi,
         unique?
       ) do
    if c_name == name and c_type == rr_type and c_class == rr_class and
         interfaces_overlap?(c_ifi, ifi) and (unique? or c_unique?) do
      true
    else
      has_unique_conflict?(rest, name, rr_type, rr_class, ifi, unique?)
    end
  end

  defp interfaces_overlap?(a, b), do: a == b or a == 0 or b == 0

  # -- Add / Update / Cancel Record & Operation Helpers --

  defp handle_add_record(mux, service_ref, rec_ref, params) do
    cond do
      Map.has_key?(mux.refs, rec_ref) ->
        {mux, [{:deliver, rec_ref, {:error, :duplicate_ref}}]}

      mux.next_reg_index >= @txt_record_index ->
        {mux, [{:deliver, rec_ref, {:error, :reg_index_exhausted}}]}

      true ->
        case fetch_service_op(mux, service_ref) do
          {:ok, service_ctx, service_op} ->
            reg_index = mux.next_reg_index

            case Frame.encode_request(
                   {:add_record, params},
                   service_ctx,
                   reg_index,
                   Header.ipc_flag_noerrsd()
                 ) do
              {:ok, frame} ->
                rec_entry = %{
                  ref: rec_ref,
                  context: service_ctx,
                  owner_context: service_ctx,
                  kind: :add_record
                }

                next_mutation =
                  case service_op.last_mutation do
                    nil -> {:add_record, rec_ref, reg_index}
                    _other -> :ambiguous
                  end

                updated_op = %{
                  service_op
                  | children: [{reg_index, rec_ref} | service_op.children],
                    last_mutation: next_mutation
                }

                next = %{
                  mux
                  | next_reg_index: reg_index + 1,
                    operations: Map.put(mux.operations, service_ctx, updated_op),
                    records: Map.put(mux.records, reg_index, rec_entry),
                    refs: Map.put(mux.refs, rec_ref, {:record, reg_index})
                }

                {next, [{:send, frame}]}

              {:error, reason} ->
                {mux, [{:deliver, rec_ref, {:error, reason}}]}
            end

          :error ->
            {mux, [{:deliver, rec_ref, {:error, :bad_reference}}]}
        end
    end
  end

  defp handle_update_service_txt(mux, service_ref, txt_record, ttl)
       when is_binary(txt_record) and is_integer(ttl) do
    case fetch_service_op(mux, service_ref) do
      {:ok, service_ctx, service_op} ->
        params = %{flags: 0, rdata: Frame.normalize_txt(txt_record), ttl: ttl}

        case Frame.encode_request(
               {:update_record, params},
               service_ctx,
               @txt_record_index,
               Header.ipc_flag_noerrsd()
             ) do
          {:ok, frame} ->
            next_mutation =
              case service_op.last_mutation do
                nil -> {:update_service_txt, service_ref}
                {:update_service_txt, ^service_ref} -> {:update_service_txt, service_ref}
                _other -> :ambiguous
              end

            updated_op = %{service_op | last_mutation: next_mutation}
            next = %{mux | operations: Map.put(mux.operations, service_ctx, updated_op)}
            {next, [{:send, frame}]}

          {:error, reason} ->
            {mux, [{:deliver, service_ref, {:error, reason}}]}
        end

      :error ->
        {mux, [{:deliver, service_ref, {:error, :bad_reference}}]}
    end
  end

  defp handle_update_service_txt(mux, service_ref, _txt_record, _ttl) do
    {mux, [{:deliver, service_ref, {:error, :invalid_request}}]}
  end

  defp handle_update_record(mux, rec_ref, params) do
    case fetch_record_target(mux, rec_ref) do
      {:ok, :reg_record, op_ctx, %{update_context: nil} = op, reg_index} ->
        if mux.next_context_id > @max_u64 do
          {mux, [{:deliver, rec_ref, {:error, :context_exhausted}}]}
        else
          update_ctx = <<mux.next_context_id::unsigned-big-64>>

          case Frame.encode_request(
                 {:update_record, params},
                 update_ctx,
                 reg_index,
                 Header.ipc_flag_noerrsd()
               ) do
            {:ok, frame} ->
              updated_op = %{op | update_context: update_ctx}

              next = %{
                mux
                | next_context_id: mux.next_context_id + 1,
                  operations: Map.put(mux.operations, op_ctx, updated_op),
                  pending_updates: Map.put(mux.pending_updates, update_ctx, {op_ctx, rec_ref})
              }

              {next, [{:send, frame}]}

            {:error, reason} ->
              {mux, [{:deliver, rec_ref, {:error, reason}}]}
          end
        end

      {:ok, :reg_record, _op_ctx, %{update_context: update_ctx}, reg_index} ->
        case Frame.encode_request(
               {:update_record, params},
               update_ctx,
               reg_index,
               Header.ipc_flag_noerrsd()
             ) do
          {:ok, frame} ->
            {mux, [{:send, frame}]}

          {:error, reason} ->
            {mux, [{:deliver, rec_ref, {:error, reason}}]}
        end

      {:ok, :add_record, owner_ctx, reg_index} ->
        case Frame.encode_request(
               {:update_record, params},
               owner_ctx,
               reg_index,
               Header.ipc_flag_noerrsd()
             ) do
          {:ok, frame} ->
            operations = record_service_child_update(mux.operations, owner_ctx, rec_ref)

            {%{mux | operations: operations}, [{:send, frame}]}

          {:error, reason} ->
            {mux, [{:deliver, rec_ref, {:error, reason}}]}
        end

      :error ->
        {mux, [{:deliver, rec_ref, {:error, :bad_reference}}]}
    end
  end

  defp handle_cancel(mux, ref) do
    case Map.fetch(mux.refs, ref) do
      {:ok, {:op, ctx}} ->
        case Map.fetch(mux.operations, ctx) do
          {:ok, %{kind: :reg_record, reg_index: reg_index}} ->
            {:ok, frame} =
              Frame.encode_request(
                {:remove_record, %{flags: 0}},
                @zero_context,
                reg_index,
                Header.ipc_flag_noerrsd()
              )

            {remove_operation(mux, ctx), [{:send, frame}]}

          {:ok, _op} ->
            {:ok, frame} = Frame.encode_request(:cancel, ctx, 0, 0)
            {remove_operation(mux, ctx), [{:send, frame}]}

          :error ->
            {%{mux | refs: Map.delete(mux.refs, ref)}, []}
        end

      {:ok, {:record, reg_index}} ->
        case Map.fetch(mux.records, reg_index) do
          {:ok, %{owner_context: owner_ctx}} ->
            {:ok, frame} =
              Frame.encode_request(
                {:remove_record, %{flags: 0}},
                owner_ctx,
                reg_index,
                Header.ipc_flag_noerrsd()
              )

            operations = remove_child_from_service(mux.operations, owner_ctx, reg_index, ref)

            next = %{
              mux
              | operations: operations,
                records: Map.delete(mux.records, reg_index),
                refs: Map.delete(mux.refs, ref)
            }

            {next, [{:send, frame}]}

          :error ->
            {%{mux | refs: Map.delete(mux.refs, ref)}, []}
        end

      :error ->
        {mux, []}
    end
  end

  defp fetch_service_op(mux, service_ref) do
    case Map.fetch(mux.refs, service_ref) do
      {:ok, {:op, ctx}} ->
        case Map.fetch(mux.operations, ctx) do
          {:ok, %{kind: :reg_service} = op} -> {:ok, ctx, op}
          _ -> :error
        end

      _ ->
        :error
    end
  end

  defp fetch_record_target(mux, rec_ref) do
    case Map.fetch(mux.refs, rec_ref) do
      {:ok, {:op, ctx}} ->
        case Map.fetch(mux.operations, ctx) do
          {:ok, %{kind: :reg_record, reg_index: reg_index} = op} ->
            {:ok, :reg_record, ctx, op, reg_index}

          _ ->
            :error
        end

      {:ok, {:record, reg_index}} ->
        case Map.fetch(mux.records, reg_index) do
          {:ok, %{owner_context: owner_ctx}} -> {:ok, :add_record, owner_ctx, reg_index}
          :error -> :error
        end

      :error ->
        :error
    end
  end

  defp record_service_child_update(operations, owner_ctx, rec_ref) do
    case Map.fetch(operations, owner_ctx) do
      {:ok, %{last_mutation: {:update_record, ^rec_ref, count}} = op} ->
        next_count =
          if count < @max_service_child_update_count, do: count + 1, else: count

        Map.put(
          operations,
          owner_ctx,
          %{op | last_mutation: {:update_record, rec_ref, next_count}}
        )

      {:ok, %{last_mutation: nil} = op} ->
        Map.put(operations, owner_ctx, %{op | last_mutation: {:update_record, rec_ref, 1}})

      {:ok, %{last_mutation: {:add_record, ^rec_ref, _reg_index}} = op} ->
        Map.put(operations, owner_ctx, %{op | last_mutation: {:update_record, rec_ref, 1}})

      {:ok, op} ->
        Map.put(operations, owner_ctx, %{op | last_mutation: :ambiguous})

      :error ->
        operations
    end
  end

  defp remove_child_from_service(operations, owner_ctx, reg_index, ref) do
    case Map.fetch(operations, owner_ctx) do
      {:ok, %{children: children, last_mutation: prev} = op} ->
        next_mutation =
          case prev do
            nil -> {:remove_record, ref}
            {:add_record, ^ref, _idx} -> {:remove_record, ref}
            {:remove_record, ^ref} -> {:remove_record, ref}
            _other -> :ambiguous
          end

        updated = %{
          op
          | children: delete_child(children, reg_index),
            last_mutation: next_mutation
        }

        Map.put(operations, owner_ctx, updated)

      :error ->
        operations
    end
  end

  defp delete_child([], _reg_index), do: []
  defp delete_child([{reg_index, _ref} | rest], reg_index), do: delete_child(rest, reg_index)
  defp delete_child([head | rest], reg_index), do: [head | delete_child(rest, reg_index)]

  defp delete_optional_key(map, nil), do: map
  defp delete_optional_key(map, key), do: Map.delete(map, key)

  # -- Reply Correlation & Filtering --

  defp handle_reply(mux, %Header{client_context: ctx}, {:async_error, %{error: err}}) do
    case Map.fetch(mux.operations, ctx) do
      {:ok, %{kind: :reg_service, registered?: true} = op} ->
        handle_service_mutation_error(mux, ctx, op, err)

      {:ok, %{kind: :reg_service, last_mutation: mut} = op} when not is_nil(mut) ->
        handle_service_mutation_error(mux, ctx, op, err)

      {:ok, %{kind: :reg_record} = op} ->
        {remove_operation(mux, ctx), [{:deliver, op.ref, {:error, Frame.error_reason(err)}}]}

      {:ok, op} ->
        {:ok, cancel_frame} = Frame.encode_request(:cancel, ctx, 0, 0)

        {remove_operation(mux, ctx),
         [{:send, cancel_frame}, {:deliver, op.ref, {:error, Frame.error_reason(err)}}]}

      :error ->
        handle_record_update_error(mux, ctx, err)
    end
  end

  defp handle_reply(mux, %Header{client_context: ctx}, {:addrinfo_reply, payload}) do
    case Map.fetch(mux.operations, ctx) do
      {:ok, op} ->
        filter_addrinfo_reply(mux, op.ref, payload)

      :error ->
        {mux, []}
    end
  end

  defp handle_reply(mux, %Header{client_context: ctx}, {:reg_record_reply, %{error: 0}} = reply) do
    case Map.fetch(mux.operations, ctx) do
      {:ok, op} ->
        updated_op = %{op | registered?: true}

        {%{mux | operations: Map.put(mux.operations, ctx, updated_op)},
         [{:deliver, op.ref, reply}]}

      :error ->
        {mux, []}
    end
  end

  defp handle_reply(mux, %Header{client_context: ctx}, {:reg_record_reply, %{error: err}}) do
    case Map.fetch(mux.operations, ctx) do
      {:ok, op} ->
        {remove_operation(mux, ctx), [{:deliver, op.ref, {:error, Frame.error_reason(err)}}]}

      :error ->
        {mux, []}
    end
  end

  defp handle_reply(mux, %Header{client_context: ctx}, {:reg_service_reply, %{error: 0}} = reply) do
    case Map.fetch(mux.operations, ctx) do
      {:ok, op} ->
        updated_op = %{op | registered?: true}

        {%{mux | operations: Map.put(mux.operations, ctx, updated_op)},
         [{:deliver, op.ref, reply}]}

      :error ->
        {mux, []}
    end
  end

  defp handle_reply(mux, %Header{client_context: ctx}, {:reg_service_reply, %{error: err}}) do
    case Map.fetch(mux.operations, ctx) do
      {:ok, op} ->
        {:ok, cancel_frame} = Frame.encode_request(:cancel, ctx, 0, 0)

        {remove_operation(mux, ctx),
         [{:send, cancel_frame}, {:deliver, op.ref, {:error, Frame.error_reason(err)}}]}

      :error ->
        {mux, []}
    end
  end

  defp handle_reply(mux, %Header{client_context: ctx}, {_tag, %{error: 0}} = reply) do
    case Map.fetch(mux.operations, ctx) do
      {:ok, op} -> {mux, [{:deliver, op.ref, reply}]}
      :error -> {mux, []}
    end
  end

  defp handle_reply(mux, %Header{client_context: ctx}, {_tag, %{error: err}}) do
    case Map.fetch(mux.operations, ctx) do
      {:ok, op} -> {mux, [{:deliver, op.ref, {:error, Frame.error_reason(err)}}]}
      :error -> {mux, []}
    end
  end

  defp handle_reply(mux, _hdr, _reply), do: {mux, []}

  defp handle_service_mutation_error(mux, service_ctx, op, err) do
    reason = Frame.error_reason(err)

    case op.last_mutation do
      {:add_record, rec_ref, reg_index} ->
        updated_op = %{
          op
          | children: delete_child(op.children, reg_index),
            last_mutation: nil
        }

        next = %{
          mux
          | operations: Map.put(mux.operations, service_ctx, updated_op),
            records: Map.delete(mux.records, reg_index),
            refs: Map.delete(mux.refs, rec_ref)
        }

        {next, [{:deliver, rec_ref, {:error, reason}}]}

      {:update_record, rec_ref, count} when count > 1 ->
        updated_op = %{op | last_mutation: {:update_record, rec_ref, count - 1}}
        next = %{mux | operations: Map.put(mux.operations, service_ctx, updated_op)}
        {next, [{:deliver, rec_ref, {:error, reason}}]}

      {:update_record, rec_ref, _count} ->
        updated_op = %{op | last_mutation: nil}
        next = %{mux | operations: Map.put(mux.operations, service_ctx, updated_op)}
        {next, [{:deliver, rec_ref, {:error, reason}}]}

      {:update_service_txt, target_ref} ->
        updated_op = %{op | last_mutation: nil}
        next = %{mux | operations: Map.put(mux.operations, service_ctx, updated_op)}
        {next, [{:deliver, target_ref, {:error, reason}}]}

      {:remove_record, target_ref} ->
        updated_op = %{op | last_mutation: nil}
        next = %{mux | operations: Map.put(mux.operations, service_ctx, updated_op)}
        {next, [{:deliver, target_ref, {:error, reason}}]}

      :ambiguous ->
        {mux, [{:deliver, op.ref, {:error, reason}}]}

      nil ->
        {mux, [{:deliver, op.ref, {:error, reason}}]}
    end
  end

  defp handle_record_update_error(mux, update_ctx, err) do
    case Map.fetch(mux.pending_updates, update_ctx) do
      {:ok, {_owner_ctx, rec_ref}} ->
        {mux, [{:deliver, rec_ref, {:error, Frame.error_reason(err)}}]}

      :error ->
        {mux, []}
    end
  end

  defp filter_addrinfo_reply(
         mux,
         ref,
         %{
           flags: flags,
           interface_index: ifi,
           error: error,
           hostname: hostname,
           rr_type: rr_type,
           rdata: rdata,
           ttl: ttl
         }
       ) do
    cond do
      error == Frame.err_no_such_record() ->
        {mux, []}

      error != 0 ->
        {mux, [{:deliver, ref, {:error, Frame.error_reason(error)}}]}

      rr_type != Frame.type_a() and rr_type != Frame.type_aaaa() ->
        {mux, []}

      true ->
        case decode_ip_rdata(rr_type, rdata) do
          {:ok, address} ->
            event =
              {:addrinfo,
               %{
                 flags: flags,
                 interface_index: ifi,
                 hostname: hostname,
                 address: address,
                 ttl: ttl
               }}

            {mux, [{:deliver, ref, event}]}

          :error ->
            {mux, []}
        end
    end
  end

  defp decode_ip_rdata(1, <<a, b, c, d>>), do: {:ok, {a, b, c, d}}

  defp decode_ip_rdata(
         28,
         <<a::unsigned-big-16, b::unsigned-big-16, c::unsigned-big-16, d::unsigned-big-16,
           e::unsigned-big-16, f::unsigned-big-16, g::unsigned-big-16, h::unsigned-big-16>>
       ) do
    {:ok, {a, b, c, d, e, f, g, h}}
  end

  defp decode_ip_rdata(_rr_type, _rdata), do: :error

  # -- Operation Removal & EOF Fan-Out --

  defp remove_operation(mux, ctx) do
    case Map.fetch(mux.operations, ctx) do
      {:ok, %{ref: ref, reg_index: reg_index, children: children, update_context: update_ctx}} ->
        {records_after_children, refs_after_children} =
          drop_children(children, mux.records, Map.delete(mux.refs, ref))

        records =
          if is_nil(reg_index),
            do: records_after_children,
            else: Map.delete(records_after_children, reg_index)

        claims =
          if is_nil(reg_index),
            do: mux.claims,
            else: remove_claim(mux.claims, reg_index)

        %{
          mux
          | operations: Map.delete(mux.operations, ctx),
            op_order: delete_first(mux.op_order, ctx),
            refs: refs_after_children,
            records: records,
            claims: claims,
            pending_updates: delete_optional_key(mux.pending_updates, update_ctx)
        }

      :error ->
        mux
    end
  end

  defp drop_children([], records, refs), do: {records, refs}

  defp drop_children([{child_idx, child_ref} | rest], records, refs) do
    drop_children(rest, Map.delete(records, child_idx), Map.delete(refs, child_ref))
  end

  defp handle_eof(mux) do
    sync_actions =
      case mux.pending_sync_ack do
        {_kind, caller} -> [{:reply, caller, {:error, :closed}}]
        nil -> []
      end

    op_actions = collect_eof_deliveries(:lists.reverse(mux.op_order), mux.operations, [])

    closed = %{
      mux
      | phase: :closed,
        pending_sync_ack: nil,
        operations: %{},
        op_order: [],
        refs: %{},
        records: %{},
        claims: [],
        pending_updates: %{}
    }

    {closed, sync_actions ++ op_actions}
  end

  defp collect_eof_deliveries([], _operations, acc), do: :lists.reverse(acc)

  defp collect_eof_deliveries([ctx | rest], operations, acc) do
    case Map.fetch(operations, ctx) do
      {:ok, %{ref: ref}} ->
        collect_eof_deliveries(rest, operations, [{:deliver, ref, {:error, :closed}} | acc])

      :error ->
        collect_eof_deliveries(rest, operations, acc)
    end
  end

  defp remove_claim([], _reg_index), do: []

  defp remove_claim([{reg_index, _, _, _, _, _} | rest], reg_index) do
    remove_claim(rest, reg_index)
  end

  defp remove_claim([claim | rest], reg_index) do
    [claim | remove_claim(rest, reg_index)]
  end

  defp delete_first([], _target), do: []
  defp delete_first([target | rest], target), do: rest
  defp delete_first([head | rest], target), do: [head | delete_first(rest, target)]

  # -- Pure ASCII DNS Normalization Helpers --

  defp downcase_labels([]), do: []

  defp downcase_labels([label | rest]) do
    [ascii_downcase(label, <<>>) | downcase_labels(rest)]
  end

  defp ascii_downcase(<<>>, acc), do: acc

  defp ascii_downcase(<<c, rest::binary>>, acc) when c >= ?A and c <= ?Z do
    ascii_downcase(rest, <<acc::binary, c + 32>>)
  end

  defp ascii_downcase(<<c, rest::binary>>, acc) do
    ascii_downcase(rest, <<acc::binary, c>>)
  end
end
