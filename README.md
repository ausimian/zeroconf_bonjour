# Zeroconf.Bonjour (`zeroconf_bonjour`)

macOS `mDNSResponder` Unix domain socket backend for
[`zeroconf`](https://github.com/ausimian/zeroconf), communicating directly with
`/var/run/mDNSResponder` using Erlang's `:socket`. Pure Elixir/OTP in
production—no NIFs required.

In `MIX_ENV=test`, a small C verification harness compiles against Apple's
open-source `dnssd_ipc.h` (on both Linux and macOS) to verify that the Elixir
wire framing matches the C IPC header definitions byte-for-byte.

## Installation

Add `zeroconf_bonjour` alongside `zeroconf`. Cross-platform applications can
gate its runtime inclusion by OS so Linux releases never bundle
`zeroconf_bonjour` while keeping a single `mix.lock`:

```elixir
defp deps do
  [
    {:zeroconf, "~> 0.1"},
    {:zeroconf_avahi, "~> 0.1", runtime: match?({:unix, :linux}, :os.type())},
    {:zeroconf_bonjour, "~> 0.1", runtime: match?({:unix, :darwin}, :os.type())}
  ]
end
```

## Documentation

- [Implementation Plan](https://github.com/ausimian/zeroconf_bonjour/blob/main/PLAN.md)
  — Phased roadmap including the early macOS `IPC_FLAGS_NOERRSD` spike and
  test-only C wire-format verification harness.
- [Lynx Verification Plan](LYNX_PROOF_PLAN.md) — Acyclic layer boundaries and
  Lean 4 formal verification targets via Lynx.
- [Contributor & Agent Instructions](https://github.com/ausimian/zeroconf_bonjour/blob/main/AGENTS.md)
  — Workflow, commit attribution, verification commands, and repository
  conventions.
- [Core API Design](https://github.com/ausimian/zeroconf/blob/main/API_DESIGN.md)
  — Public `Zeroconf` API and `Zeroconf.Backend` contract.

## License

MIT — see [LICENSE.md](LICENSE.md).
