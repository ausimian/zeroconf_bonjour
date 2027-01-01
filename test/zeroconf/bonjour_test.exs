defmodule Zeroconf.BonjourTest do
  use ExUnit.Case, async: true

  alias Zeroconf.Bonjour.Test.LayerDependencies

  @external_resource Boundary.Mix.manifest_path("boundary_references")
  @external_resource Boundary.Mix.manifest_path("boundary_modules")
  @external_resource Path.join(Mix.Project.manifest_path(), "compile.elixir")

  test "loads root module and satisfies layer boundaries" do
    assert Code.ensure_loaded?(Zeroconf.Bonjour)
    assert :ok == LayerDependencies.check_architecture()
  end
end
