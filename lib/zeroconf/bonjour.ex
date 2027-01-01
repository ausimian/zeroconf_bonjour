defmodule Zeroconf.Bonjour do
  @moduledoc """
  macOS `mDNSResponder` Unix domain socket backend for `Zeroconf`,
  communicating directly with `/var/run/mDNSResponder` using Erlang's
  `:socket`.
  """

  use Zeroconf.Bonjour.Boundary,
    top_level?: true,
    deps: [
      Zeroconf.Bonjour.Wire,
      Zeroconf.Bonjour.Machine,
      Zeroconf.Bonjour.Transport,
      Zeroconf.Bonjour.Server,
      Zeroconf.Bonjour.Transport.Socket
    ],
    exports: :all
end
