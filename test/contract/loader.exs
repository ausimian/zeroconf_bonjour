unless Code.ensure_loaded?(Zeroconf.Bonjour.Contract.Loaded) do
  zeroconf_path =
    Mix.Project.deps_paths()[:zeroconf] ||
      raise "Could not locate :zeroconf dependency path for shared contract suite"

  contract_loader = Path.join(zeroconf_path, "test/contract/loader.exs")

  unless File.exists?(contract_loader) do
    raise """
    Shared Zeroconf contract suite not found at #{contract_loader}.
    Ensure :zeroconf includes `test/contract/loader.exs`.
    """
  end

  Code.require_file(contract_loader)
  Code.require_file("fake_daemon.exs", __DIR__)
  Code.require_file("fake_fixture.exs", __DIR__)
  Code.require_file("live_fixture.exs", __DIR__)

  defmodule Zeroconf.Bonjour.Contract.Loaded do
    @moduledoc false
  end
end
