defmodule Zeroconf.Bonjour.Test do
  @moduledoc false

  use Zeroconf.Bonjour.Boundary,
    top_level?: true,
    deps: [
      Zeroconf.Bonjour,
      Zeroconf.Bonjour.Wire,
      Zeroconf.Bonjour.Machine,
      Zeroconf.Bonjour.Transport,
      Zeroconf.Bonjour.Server,
      Zeroconf.Bonjour.Transport.Socket
    ],
    exports: []
end
