unless Code.ensure_loaded?(Zeroconf.Bonjour.Contract.Loaded) do
  contract_dir =
    case System.get_env("ZEROCONF_CONTRACT_DIR") do
      dir when is_binary(dir) and dir != "" ->
        dir

      _ ->
        zeroconf_path =
          Mix.Project.deps_paths()[:zeroconf] ||
            raise "Could not locate :zeroconf dependency path for shared contract suite"

        Path.join(zeroconf_path, "test/contract")
    end

  contract_loader = Path.join(contract_dir, "loader.exs")

  unless File.exists?(contract_loader) do
    raise """
    Shared Zeroconf contract suite not found at #{contract_loader}.
    Ensure :zeroconf includes `test/contract/loader.exs` or set ZEROCONF_CONTRACT_DIR.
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
