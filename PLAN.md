# Zeroconf.Bonjour — Implementation Plan

Phased roadmap for **`zeroconf_bonjour`**, implementing `Zeroconf.Backend`
directly over `/var/run/mDNSResponder` using Erlang's `:socket`.

---

## Phase 0 — Repository & Design Baseline (Complete)

- [x] Initialize bare repository + `main` worktree layout and public GitHub
      upstream (`ausimian/zeroconf_bonjour`).
- [x] Document contributor rules (`AGENTS.md`), Lynx verification plan
      (`LYNX_PROOF_PLAN.md`), and roadmap (`PLAN.md`).

---

## Phase 1 — Mix Project Scaffold & macOS Protocol Spike

1. Create the Mix project following Cordial conventions:
   - `mix.exs` depending on `{:zeroconf, github: "ausimian/zeroconf"}` (during
     pre-0.1 development, switching to `{:zeroconf, "~> 0.1"}` upon initial
     publish).
   - `precommit`, `test.laws`, `laws.ide`, `preferred_envs`, `boundary`,
     `lynx`, `credo --strict`, `dialyxir`, and `ex_doc`.
   - `.formatter.exs`, `.credo.exs`, and `laws/test_helper.exs`.
   - Do not create `RELEASE.md` until after the initial release.
2. **Early macOS protocol spike against `/var/run/mDNSResponder`**:
   - Empirically verify `IPC_FLAGS_NOERRSD` behavior on macOS 13+ for all
     `MakeSeparateReturnSocket` operations (`update_record_request`,
     `reg_record_request`, `add_record_request`, `remove_record_request`, and
     shared-connection subordinate requests).
   - Confirm exact error-delivery semantics (inline vs `async_error_op`) and
     verify whether any operation still requires `SCM_RIGHTS`.

---

## Phase 2 — Test-Only C Wire Verification Harness & Layer 1 Wire Codecs

1. Build the test-only C wire verification harness under `test/c_verify/`
   (compiled strictly in `Mix.env() == :test`, excluded from Hex
   `package[:files]`, passing on both Linux and macOS) against Apple's
   open-source `dnssd_ipc.h`.
2. Implement Layer 1 pure modules:
   - `Zeroconf.Bonjour.Wire.Header` (28-byte `ipc_msg_hdr`, opaque 8-byte
     `client_context`).
   - `Zeroconf.Bonjour.Wire.Frame` (request & reply payloads, RFC 6763 empty
     TXT `<<0>>`, DNS-escaped `fullname` handling).
   - `Zeroconf.Bonjour.Wire.Deframer` (initial 4-byte sync ack → 28-byte
     framed messages, skipping trailing TLVs inside `datalen`).
   - `Zeroconf.Bonjour.Machine.Mux` (`client_context` & `reg_index`
     correlation, non-`A`/`AAAA` `addrinfo_reply_op` filtering, EOF fan-out).
3. ExUnit + C wire-format verification tests + Lynx `pure` laws
   (`wire_laws_test.exs`, `mux_laws_test.exs`).

---

## Phase 3 — Layer 2 & Layer 3 (`Server`, `:socket` Transport & Backend Facade)

1. `Zeroconf.Bonjour.Transport` behaviour seam +
   `Zeroconf.Bonjour.Transport.Socket` (pure `:socket` over
   `/var/run/mDNSResponder` / `DNSSD_UDS_PATH`).
2. `Zeroconf.Bonjour.Server` driving `Machine.Mux` over the injected transport.
3. `Zeroconf.Bonjour` implementing `@behaviour Zeroconf.Backend` (including
   optional `reconfirm_record/2`, `kDNSServiceFlagsNoAutoRename` default,
   `register_alias` via `reg_record_request` `A`/`AAAA`, `browse_service_types`
   via `_services._dns-sd._udp`, and `resolve_address` via `.arpa` `PTR`
   query).
4. Unit tests with fake transport + Lynx `server_law` suite
   (`server_laws_test.exs`, `layer_dependencies_laws_test.exs`).

---

## Phase 4 — Live macOS Integration Tests & CI

- Integration tests tagged `:bonjour` running against live `mDNSResponder` on
  macOS (registering services, TXT updates, `.local` host aliases, collision vs
  `auto_rename: true`, browsing, resolving to `:inet.ip_address()` tuples,
  reverse lookup, and `reconfirm_record`).
- GitHub Actions workflow: `mix precommit` (including the C wire-format tests)
  on Ubuntu and macOS, `dialyzer` + `docs --warnings-as-errors`, live
  `mDNSResponder` integration tests on `macos-latest`, and `mix test.laws` in
  `MIX_ENV=laws` on `ubuntu-22.04`.
