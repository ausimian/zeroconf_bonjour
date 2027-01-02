Code.require_file("../../contract/loader.exs", __DIR__)

defmodule Zeroconf.Bonjour.LiveContractTest do
  use ExUnit.Case, async: false

  @moduletag :bonjour

  use Zeroconf.Contract.LiveSuite, fixture: Zeroconf.Bonjour.Contract.LiveFixture
end
