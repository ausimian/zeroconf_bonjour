defmodule Zeroconf.Bonjour.Wire do
  @moduledoc """
  Layer 1 pure `mDNSResponder` binary framing and payload codecs (`Header`,
  `Frame`, and `Deframer`).
  """

  use Zeroconf.Bonjour.Boundary,
    top_level?: true,
    deps: [],
    exports: :all
end
