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
  alias Zeroconf.Instance

  @impl Zeroconf.Contract.Fixture
  def capabilities do
    %{
      reconfirm_record: true,
      supervision_restart: true,
      stall_registration: true,
      stall_resolve_address: true
    }
  end

  @impl Zeroconf.Contract.Fixture
  def start_server(opts) do
    auto_establish = Keyword.get(opts, :auto_establish, true)
    {:ok, daemon} = FakeDaemon.start_link(auto_establish: auto_establish)
    transport = FakeDaemon.transport(daemon)

    backend_opts =
      [
        transport: FakeTransport,
        transport_opts: [endpoint: transport],
        connect_timeout: 2_000,
        register_timeout: Keyword.get(opts, :register_timeout, 2_000),
        reconfirm_timeout: 2_000
      ]

    if Keyword.get(opts, :supervised, false) do
      children = [{Zeroconf, backend: Zeroconf.Bonjour, backend_opts: backend_opts}]
      {:ok, sup} = Supervisor.start_link(children, strategy: :one_for_one)
      [{_, zc, :worker, _}] = Supervisor.which_children(sup)
      {:ok, %{zc: zc, supervisor: sup, daemon: daemon}}
    else
      {:ok, zc} = Zeroconf.start_link(backend: Zeroconf.Bonjour, backend_opts: backend_opts)
      {:ok, %{zc: zc, supervisor: nil, daemon: daemon}}
    end
  end

  @impl Zeroconf.Contract.Fixture
  def stop_server(%{zc: zc, supervisor: sup, daemon: daemon}) do
    if is_pid(sup), do: Helpers.stop_safely(sup), else: Helpers.stop_safely(zc)
    Helpers.stop_safely(daemon)
  end

  @impl Zeroconf.Contract.Fixture
  def resource_counts(%{zc: zc, daemon: daemon}) do
    %{backend_state: %{handles: backend_handles, server: bonjour_server}} = :sys.get_state(zc)
    %{mux: mux} = :sys.get_state(bonjour_server)
    mux_handles = map_size(mux.operations) + map_size(mux.records)

    %{
      backend_handles: max(map_size(backend_handles), mux_handles),
      daemon_handles: FakeDaemon.active_count(daemon)
    }
  end

  @impl Zeroconf.Contract.Fixture
  def capture_handle(%{zc: zc}, ref) when is_reference(ref) do
    {:captured, lookup_client_context!(zc, ref)}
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
  def script_resolve_service(%{daemon: daemon}, %Instance{name: name, type: type}, response) do
    FakeDaemon.put_script(daemon, {:resolve_service, name, trim_dot(type)}, response)
  end

  @impl Zeroconf.Contract.Fixture
  def script_resolve_host(%{daemon: daemon}, hostname, events) do
    FakeDaemon.put_script(daemon, {:resolve_host, trim_dot(hostname)}, events)
  end

  @impl Zeroconf.Contract.Fixture
  def script_query_record(%{daemon: daemon}, name, rr_type, events) do
    FakeDaemon.put_script(
      daemon,
      {:query_record, trim_dot(name), rr_type_to_int(rr_type)},
      events
    )
  end

  @impl Zeroconf.Contract.Fixture
  def script_resolve_address(%{daemon: daemon}, ip, response) do
    FakeDaemon.put_script(daemon, {:resolve_address, ip}, response)
  end

  @impl Zeroconf.Contract.Fixture
  def emit_event(%{daemon: daemon}, {:captured, client_context}, event) do
    FakeDaemon.push_event(daemon, client_context, event)
  end

  def emit_event(%{zc: zc, daemon: daemon}, ref, event) when is_reference(ref) do
    client_context = lookup_client_context!(zc, ref)
    FakeDaemon.push_event(daemon, client_context, event)
  end

  @impl Zeroconf.Contract.Fixture
  def inject_handle_error(%{zc: zc, daemon: daemon}, ref, reason) do
    client_context = lookup_client_context!(zc, ref)
    FakeDaemon.push_error(daemon, client_context, reason)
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

  defp trim_dot(str), do: String.trim_trailing(str, ".")

  defp rr_type_to_int(:a), do: 1
  defp rr_type_to_int(:cname), do: 5
  defp rr_type_to_int(:ptr), do: 12
  defp rr_type_to_int(:txt), do: 16
  defp rr_type_to_int(:aaaa), do: 28
  defp rr_type_to_int(:srv), do: 33
  defp rr_type_to_int(n) when is_integer(n), do: n
end
