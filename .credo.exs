# Credo configuration for Zeroconf.Bonjour.
#
# Lynx-verified Layer 1/2 modules that require flat inline guards or explicit
# `cond`/`case` structure so Lean 4 proofs in `laws/postlude/` stay tractable
# and stable can be listed here to exclude only those files from
# cyclomatic-complexity and nesting checks while enforcing strict defaults
# everywhere else.
lynx_verified_files = [
  "lib/zeroconf/bonjour/wire/header.ex",
  "lib/zeroconf/bonjour/wire/frame.ex",
  "lib/zeroconf/bonjour/machine/mux.ex"
]

%{
  configs: [
    %{
      name: "default",
      strict: true,
      checks: %{
        extra: [
          {Credo.Check.Refactor.CyclomaticComplexity, [files: %{excluded: lynx_verified_files}]},
          {Credo.Check.Refactor.Nesting, [files: %{excluded: lynx_verified_files}]}
        ]
      }
    }
  ]
}
