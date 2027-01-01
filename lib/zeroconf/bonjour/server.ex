defmodule Zeroconf.Bonjour.Server do
  @moduledoc """
  Layer 2 OTP `GenServer` driving `Zeroconf.Bonjour.Machine.Mux` over an
  injected `Zeroconf.Bonjour.Transport`.
  """

  use Zeroconf.Bonjour.Boundary,
    top_level?: true,
    deps: [Zeroconf.Bonjour.Wire, Zeroconf.Bonjour.Machine, Zeroconf.Bonjour.Transport],
    exports: :all
end
