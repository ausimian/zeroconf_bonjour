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
      strip_avahi_cookie_txt: false
    }
  end

  @impl Zeroconf.Contract.LiveFixture
  def platform_exceptions do
    %{}
  end

  @impl Zeroconf.Contract.LiveFixture
  def start_server(opts) do
    Zeroconf.start_link(Keyword.put_new(opts, :backend, Zeroconf.Bonjour))
  end

  @impl Zeroconf.Contract.LiveFixture
  def stop_server(zc), do: Helpers.stop_safely(zc)
end
