# Zeroconf.Bonjour contributor instructions

## Commit attribution

This repository overrides the shared AI co-author rule. Reserve
`Co-Authored-By:` for human co-authors. For AI contributions, use
`Assisted-By:` in the final trailer block, separated from the commit body
by a blank line.

- Record the agent and actual model version, including the tier when known.
  If the model is unknown, use the agent name alone. Omit AI email addresses.
- Include each distinct agent and model once per commit. When amending or
  squashing, preserve human credits and distinct AI credits. Check the final
  message for duplicate trailers and convert any AI co-author lines to
  `Assisted-By:`.

Example commit message:

```text
fix: skip trailing TLVs within ipc_msg_hdr datalen

Assisted-By: Codex GPT-6
```

## Release notes

This repository overrides the shared release-note convention until its first
release. **Do not create or update `RELEASE.md` until after the initial
release.**

- When preparing the first release, describe the API that actually ships.
- Resume tracking changes in `RELEASE.md` relative to that published version
  afterwards.

## Repository boundaries

`zeroconf_bonjour` implements `Zeroconf.Backend` (from `ausimian/zeroconf`)
against macOS `mDNSResponder` over `/var/run/mDNSResponder` using Erlang's
`:socket`.

- Production runtime code must remain pure Elixir/OTP with **no NIFs**.
- The C wire-format verification harness (checking packet layouts against
  Apple's open-source `dnssd_ipc.h`) must compile strictly under
  `Mix.env() == :test` and must be excluded from Hex `package[:files]` so
  downstream consumers never require a C compiler.
- `zeroconf_bonjour` (including its C wire-format test suite) must compile and
  pass unit/wire tests on both Linux and macOS.

## Development and verification

- Work on a branch and open a pull request for changes to `main`. Use
  Conventional Commits with an imperative lowercase description and a
  subject of at most 72 characters.
- Keep wire framing, deframing, and multiplexer state machines pure. Keep
  dependencies acyclic across layers (`boundary` enforces this in `:test` and
  `:laws`). See [LYNX_PROOF_PLAN.md](LYNX_PROOF_PLAN.md) and
  [PLAN.md](PLAN.md).
- Run `mix precommit` before committing. It checks compilation with
  warnings-as-errors, formatting without rewriting files, `credo --strict`,
  and ExUnit. Lynx laws run separately.
- When changing verified behaviour or layer dependencies, run the affected
  laws or the full suite with `mix test.laws`.

## Worktree cleanup

After `git worktree remove`, verify that the entire worktree directory is
gone. Expert can keep running and recreate `.expert/` after Git removes
the worktree. When cleaning up merged worktrees, also check the parent
directory for remnants of earlier removals.

If a former worktree directory remains, confirm that `git worktree list`
no longer includes it and inspect all entries, including hidden files.
If only generated `.expert/` files remain, remove them, then use `rmdir`
on the empty worktree directory. Never follow symlinks or delete unrelated
files. Recheck the path and report any leftovers.

## Editing Elixir files with Synapse

Synapse's lint check ignores this repository's `.formatter.exs`. It rejects
correctly formatted calls to macros in `locals_without_parens`, such as
`law` and `server_law`, with "File is not formatted" and rolls the write
back.

- For `.ex` and `.exs` files, use `synapse_modify_files` with the
  `write_safely` action, `lint: false` and `auto_format: true`. Formatting
  then follows `.formatter.exs`. Do not use the `edit` action, which always
  lints.
- Do not add parentheses to these calls to satisfy the check.
- With `lint: false`, Synapse does not check the result or roll back a bad
  write. Rely on `mix precommit` instead.

## Distributed Erlang and resource ownership

`zeroconf_bonjour` is intentionally a node-local library.

- Unix domain sockets to `/var/run/mDNSResponder`, registrations, and active
  queries belong to the BEAM node that opened them.
- Do not implement transparent cross-node resource reuse or serialise live
  socket references across nodes.
- Test coordination locally without distributed Erlang or RPC infrastructure.
