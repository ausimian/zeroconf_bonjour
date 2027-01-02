defmodule Zeroconf.Bonjour.Contract.LiveFixture do
  @moduledoc """
  `Zeroconf.Contract.LiveFixture` adapter for executing the shared live-daemon
  contract suite against macOS `mDNSResponder`.
  """

  @behaviour Zeroconf.Contract.LiveFixture

  alias Zeroconf.Contract.Helpers

  @impl Zeroconf.Contract.LiveFixture
  def backend, do: Zeroconf.Bonjour

  @impl Zeroconf.Contract.LiveFixture
  def expected_os, do: {:unix, :darwin}

  @impl Zeroconf.Contract.LiveFixture
  def capabilities do
    %{
      reconfirm_record: true,
      exact_txt_order: true,
      observed_record_ttl: :integer,
      strip_avahi_cookie_txt: false,
      check_avahi_dual_stack_env: false,
      strict_local_host_reverse_match: false,
      supports_multicast_ptr_registration: true
    }
  end

  @impl Zeroconf.Contract.LiveFixture
  def platform_exceptions do
    %{
      local_host_reverse_match:
        "macOS host LAN IPs may resolve to non-.local DHCP/cloud PTRs or run on loopback-only CI runners; Bonjour verifies exact .local reverse matching via synthetic RFC 5737 ForceMulticast PTR registration."
    }
  end

  @impl Zeroconf.Contract.LiveFixture
  def start_server(opts) do
    Zeroconf.start_link(Keyword.put_new(opts, :backend, Zeroconf.Bonjour))
  end

  @impl Zeroconf.Contract.LiveFixture
  def stop_server(zc), do: Helpers.stop_safely(zc)

  @impl Zeroconf.Contract.LiveFixture
  def live_handle_count(zc) do
    %{backend_state: %{handles: handles, server: bonjour_server}} = :sys.get_state(zc)
    %{mux: mux} = :sys.get_state(bonjour_server)
    op_refs = MapSet.new(Map.values(mux.operations), & &1.ref)
    rec_refs = MapSet.new(Map.values(mux.records), & &1.ref)
    max(map_size(handles), MapSet.union(op_refs, rec_refs) |> MapSet.size())
  end

  @impl Zeroconf.Contract.LiveFixture
  def baseline_monitor_pids(zc) do
    %{backend_state: %{server: bonjour_server}} = :sys.get_state(zc)
    [bonjour_server]
  end
end
