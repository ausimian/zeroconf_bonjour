defmodule Zeroconf.Bonjour.Transport.Socket do
  @moduledoc """
  Layer 3 `Zeroconf.Bonjour.Transport` implementation over Erlang's `:socket`
  against `/var/run/mDNSResponder`.
  """

  use Zeroconf.Bonjour.Boundary,
    top_level?: true,
    deps: [Zeroconf.Bonjour.Wire, Zeroconf.Bonjour.Transport],
    exports: []
end
