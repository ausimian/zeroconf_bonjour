defmodule Zeroconf.Bonjour.Contract.FakeFixture do
  @moduledoc """
  `Zeroconf.Contract.Fixture` adapter running the shared deterministic contract
  suite against `Zeroconf.Bonjour` backed by `FakeTransport` and
  `Zeroconf.Bonjour.Contract.FakeDaemon`.
  """

  @behaviour Zeroconf.Contract.Fixture

  alias Zeroconf.Bonjour.Contract.FakeDaemon
  alias Zeroconf.Bonjour.Test.FakeTransport
  alias Zeroconf.Contract.Helpers
  alias Zeroconf.{Instance, Record}

  @impl Zeroconf.Contract.Fixture
  def capabilities do
    %{
      reconfirm_record: true,
      supervision_restart: true,
      stall_registration: true,
      stall_resolve_address: true,
      supports_stalled_lookup: true,
      supports_stalled_registration_late_reply: true,
      tracks_server_abandoned_pending: false,
      dual_stack_coalescing: false,
      async_update_record_errors: true,
      observed_record_ttl: :integer,
      validate_backend_opts: true,
      conflicting_reverse_ptr: true
    }
  end

  @impl Zeroconf.Contract.Fixture
  def start_server(opts) do
    auto_establish = Keyword.get(opts, :auto_establish, true)
    {:ok, daemon} = FakeDaemon.start_link(auto_establish: auto_establish)
    transport = FakeDaemon.transport(daemon)
    extra_backend_opts = Keyword.get(opts, :extra_backend_opts, [])

    default_backend_opts = [
      transport: FakeTransport,
      transport_opts: [endpoint: transport],
      connect_timeout: 2_000,
      register_timeout: Keyword.get(opts, :register_timeout, 2_000),
      reconfirm_timeout: 2_000
    ]

    backend_opts =
      Keyword.drop(default_backend_opts, Keyword.keys(extra_backend_opts)) ++ extra_backend_opts

    if Keyword.get(opts, :supervised, false) do
      children = [{Zeroconf, backend: Zeroconf.Bonjour, backend_opts: backend_opts}]

      case start_supervised(children) do
        {:ok, sup} ->
          [{_, zc, :worker, _}] = Supervisor.which_children(sup)
          {:ok, %{zc: zc, supervisor: sup, daemon: daemon}}

        {:error, reason} ->
          Helpers.stop_safely(daemon)
          {:error, reason}
      end
    else
      case start_unsupervised(backend_opts) do
        {:ok, zc} ->
          {:ok, %{zc: zc, supervisor: nil, daemon: daemon}}

        {:error, reason} ->
          Helpers.stop_safely(daemon)
          {:error, reason}
      end
    end
  end

  @impl Zeroconf.Contract.Fixture
  def stop_server(%{zc: zc, supervisor: sup, daemon: daemon}) do
    if is_pid(sup), do: Helpers.stop_safely(sup), else: Helpers.stop_safely(zc)
    Helpers.stop_safely(daemon)
  end

  @impl Zeroconf.Contract.Fixture
  def resource_counts(%{zc: zc, daemon: daemon}) do
    %{backend_state: %{handles: backend_handles, pending: pending, server: bonjour_server}} =
      :sys.get_state(zc)

    %{mux: mux} = :sys.get_state(bonjour_server)
    mux_handles = distinct_mux_handle_count(mux)

    %{
      backend_handles: max(map_size(backend_handles), mux_handles),
      daemon_handles: FakeDaemon.active_count(daemon),
      pending_ops: map_size(pending)
    }
  end

  @impl Zeroconf.Contract.Fixture
  def baseline_monitor_pids(zc) do
    %{backend_state: %{server: bonjour_server}} = :sys.get_state(zc)
    [bonjour_server]
  end

  @impl Zeroconf.Contract.Fixture
  def capture_handle(%{zc: zc, daemon: daemon}, ref) when is_reference(ref) do
    {:captured, FakeDaemon.main_conn_id(daemon), lookup_client_context!(zc, ref)}
  end

  @impl Zeroconf.Contract.Fixture
  def script_service_collision(%{daemon: daemon}, name) do
    FakeDaemon.put_script(daemon, {:service_collision, name}, true)
  end

  @impl Zeroconf.Contract.Fixture
  def script_record_collision(%{daemon: daemon}, name) do
    FakeDaemon.put_script(daemon, {:record_collision, trim_dot(name)}, true)
  end

  @impl Zeroconf.Contract.Fixture
  def script_resolve_service(%{daemon: daemon}, %Instance{} = inst, response) do
    key =
      {:resolve_service, inst.name, trim_dot(inst.type), normalize_domain(inst.domain),
       inst.interface_index}

    FakeDaemon.put_script(daemon, key, response)
  end

  @impl Zeroconf.Contract.Fixture
  def script_resolve_host(%{daemon: daemon}, hostname, events) do
    FakeDaemon.put_script(daemon, {:resolve_host, trim_dot(hostname)}, events)
  end

  @impl Zeroconf.Contract.Fixture
  def script_query_record(%{daemon: daemon}, name, rr_type, events) do
    {:ok, code} = Record.rr_type_to_code(rr_type)
    FakeDaemon.put_script(daemon, {:query_record, trim_dot(name), code}, events)
  end

  @impl Zeroconf.Contract.Fixture
  def script_resolve_address(%{daemon: daemon}, ip, response) do
    FakeDaemon.put_script(daemon, {:resolve_address, ip}, response)
  end

  @impl Zeroconf.Contract.Fixture
  def script_conflicting_reverse_address(%{daemon: daemon}, ip, multicast_host, unicast_host) do
    FakeDaemon.put_script(
      daemon,
      {:resolve_address, ip},
      {:conflict, multicast_host, unicast_host}
    )
  end

  @impl Zeroconf.Contract.Fixture
  def script_stalled_resolve_service(%{daemon: daemon}, %Instance{} = inst, notify_pid) do
    key =
      {:resolve_service, inst.name, trim_dot(inst.type), normalize_domain(inst.domain),
       inst.interface_index}

    FakeDaemon.put_script(daemon, key, {:stall, notify_pid})
  end

  @impl Zeroconf.Contract.Fixture
  def release_stalled_lookup(%{daemon: daemon}, stall_token, response) do
    FakeDaemon.release_stalled_lookup(daemon, stall_token, response)
  end

  @impl Zeroconf.Contract.Fixture
  def script_stalled_register_service(%{daemon: daemon}, name, notify_pid) do
    FakeDaemon.put_script(daemon, {:stall_register_service, name}, notify_pid)
  end

  @impl Zeroconf.Contract.Fixture
  def release_stalled_registration(%{daemon: daemon}, stall_token) do
    FakeDaemon.release_stalled_registration(daemon, stall_token)
  end

  @impl Zeroconf.Contract.Fixture
  def script_update_record_error(%{zc: zc, daemon: daemon}, ref, reason) do
    conn_id = FakeDaemon.main_conn_id(daemon)
    reg_index = lookup_record_index!(zc, ref)
    FakeDaemon.put_script(daemon, {:update_record_error, conn_id, reg_index}, reason)
  end

  @impl Zeroconf.Contract.Fixture
  def emit_event(%{daemon: daemon}, {:captured, conn_id, client_context}, event) do
    FakeDaemon.push_event(daemon, {:conn, conn_id, client_context}, event)
  end

  def emit_event(%{zc: zc, daemon: daemon}, ref, event) when is_reference(ref) do
    client_context = lookup_client_context!(zc, ref)
    FakeDaemon.push_event(daemon, client_context, event)
  end

  @impl Zeroconf.Contract.Fixture
  def emit_subtype_service_event(
        %{zc: zc, daemon: daemon},
        ref,
        direction,
        subtype,
        %Instance{} = inst
      ) do
    client_context = lookup_client_context!(zc, ref)
    FakeDaemon.push_subtype_event(daemon, client_context, direction, subtype, inst)
  end

  @impl Zeroconf.Contract.Fixture
  def emit_dual_stack_service_event(ctx, ref, _protocol, direction, %Instance{} = inst) do
    event = if direction == :added, do: {:service_added, inst}, else: {:service_removed, inst}
    emit_event(ctx, ref, event)
  end

  @impl Zeroconf.Contract.Fixture
  def emit_batch_marker(_ctx, _ref, _marker) do
    # Platform limitation: mDNSResponder IPC has no standalone wire opcode for
    # :all_for_now or :done, and Bonjour's service, service-type, and domain
    # browse translators never emit batch markers when MoreComing clears.
    # Actual internal :all_for_now suppression is exercised on watch_record
    # (whose query_reply translator emits :all_for_now when MoreComing clears)
    # in Zeroconf.Bonjour.ContractTest.
    :ok
  end

  @impl Zeroconf.Contract.Fixture
  def inject_handle_error(%{zc: zc, daemon: daemon}, ref, reason) do
    client_context = lookup_client_context!(zc, ref)
    FakeDaemon.push_error(daemon, client_context, reason)
  end

  @impl Zeroconf.Contract.Fixture
  def inject_service_late_collision(%{zc: zc, daemon: daemon}, ref, auto_rename) do
    client_context = lookup_client_context!(zc, ref)
    FakeDaemon.inject_service_late_collision(daemon, client_context, auto_rename)
  end

  @impl Zeroconf.Contract.Fixture
  def disconnect(%{daemon: daemon}, reason) do
    FakeDaemon.disconnect(daemon, reason)
  end

  # ---------------------------------------------------------------------------
  # Internal helpers
  # ---------------------------------------------------------------------------

  defp lookup_client_context!(zc, ref) do
    {:ok, backend_ref} = Helpers.backend_ref_for(zc, ref)
    %{backend_state: %{server: bonjour_server}} = :sys.get_state(zc)
    %{mux: mux} = :sys.get_state(bonjour_server)

    case Map.fetch!(mux.refs, backend_ref) do
      {:op, client_context} ->
        client_context

      {:record, reg_index} ->
        %{context: client_context} = Map.fetch!(mux.records, reg_index)
        client_context
    end
  end

  defp lookup_record_index!(zc, ref) do
    {:ok, backend_ref} = Helpers.backend_ref_for(zc, ref)
    %{backend_state: %{server: bonjour_server}} = :sys.get_state(zc)
    %{mux: mux} = :sys.get_state(bonjour_server)

    case Map.fetch!(mux.refs, backend_ref) do
      {:record, reg_index} ->
        reg_index

      {:op, client_context} ->
        %{reg_index: reg_index} = Map.fetch!(mux.operations, client_context)
        reg_index
    end
  end

  defp distinct_mux_handle_count(mux) do
    op_refs = MapSet.new(Map.values(mux.operations), & &1.ref)
    rec_refs = MapSet.new(Map.values(mux.records), & &1.ref)
    MapSet.union(op_refs, rec_refs) |> MapSet.size()
  end

  defp start_unsupervised(backend_opts) do
    prev_trap = Process.flag(:trap_exit, true)

    try do
      case Zeroconf.start_link(backend: Zeroconf.Bonjour, backend_opts: backend_opts) do
        {:ok, zc} ->
          {:ok, zc}

        {:error, reason} ->
          flush_supervisor_exit(reason)
          {:error, reason}
      end
    after
      Process.flag(:trap_exit, prev_trap)
    end
  end

  defp start_supervised(children) do
    prev_trap = Process.flag(:trap_exit, true)

    try do
      case Supervisor.start_link(children, strategy: :one_for_one) do
        {:ok, sup} ->
          {:ok, sup}

        {:error, reason} ->
          flush_supervisor_exit(reason)
          {:error, unwrap_supervisor_error(reason)}
      end
    after
      Process.flag(:trap_exit, prev_trap)
    end
  end

  defp flush_supervisor_exit(reason) do
    receive do
      {:EXIT, _sup, ^reason} -> :ok
    after
      0 -> :ok
    end
  end

  defp unwrap_supervisor_error({:shutdown, {:failed_to_start_child, _child_id, reason}}),
    do: reason

  defp unwrap_supervisor_error(reason), do: reason

  defp normalize_domain(nil), do: "local"
  defp normalize_domain(""), do: "local"
  defp normalize_domain(domain), do: trim_dot(domain)

  defp trim_dot(str), do: String.trim_trailing(str, ".")
end
