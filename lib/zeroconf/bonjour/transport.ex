defmodule Zeroconf.Bonjour.Transport do
  @moduledoc """
  Behaviour seam for `mDNSResponder` Unix domain socket I/O injected into
  Layer 2 (`Zeroconf.Bonjour.Server`).
  """

  # Covers only the `Zeroconf.Bonjour.Transport` behaviour seam. Concrete
  # Layer 3 adapters (`Zeroconf.Bonjour.Transport.Socket`) declare their own
  # `top_level?: true` boundary so they remain outside this lower behaviour
  # boundary.
  use Zeroconf.Bonjour.Boundary,
    top_level?: true,
    deps: [Zeroconf.Bonjour.Wire, Zeroconf.Bonjour.Machine],
    exports: []
end
