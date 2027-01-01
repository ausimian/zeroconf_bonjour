Code.require_file("../../contract/loader.exs", __DIR__)

defmodule Zeroconf.Bonjour.ContractTest do
  use ExUnit.Case, async: true

  use Zeroconf.Contract.FakeSuite, fixture: Zeroconf.Bonjour.Contract.FakeFixture
end
