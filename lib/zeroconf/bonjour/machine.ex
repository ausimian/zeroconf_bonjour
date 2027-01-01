defmodule Zeroconf.Bonjour.Machine do
  @moduledoc """
  Layer 1 pure Sans-I/O `mDNSResponder` multiplexer state machines (`Mux`).
  """

  use Zeroconf.Bonjour.Boundary,
    top_level?: true,
    deps: [Zeroconf.Bonjour.Wire],
    exports: :all
end
