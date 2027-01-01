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

## Phase 1 — Mix Project Scaffold & macOS Protocol Spike (Complete)

- [x] Create the Mix project following Cordial conventions:
  - `mix.exs` depending on `{:zeroconf, github: "ausimian/zeroconf"}` (during
    pre-0.1 development, switching to `{:zeroconf, "~> 0.1"}` upon initial
    publish).
  - `precommit`, `test.laws`, `laws.ide`, `preferred_envs`, `boundary`,
    `lynx`, `credo --strict`, `dialyxir`, and `ex_doc`.
  - `.formatter.exs`, `.credo.exs`, and `laws/test_helper.exs`.
  - Do not create `RELEASE.md` until after the initial release.
- [x] **Early macOS protocol spike against `/var/run/mDNSResponder`** (verified
  empirically on macOS 27.0.1 / OTP 28 via pure Erlang `:socket` and
  cross-checked against Apple's `dnssd_ipc.h` / `uds_daemon.c`):
  - **`IPC_FLAGS_NOERRSD` (`0x4`) works for every `MakeSeparateReturnSocket`
    operation** (`update_record_request`, `reg_record_request`,
    `add_record_request`, `remove_record_request`, and all shared-connection
    subordinate requests: `reg_service`, `browse`, `resolve`, `query`,
    `addrinfo`, `enumeration`, `reconfirm_record`) on both shared connections
    and dedicated `reg_service_request` sockets. Without `IPC_FLAGS_NOERRSD`
    (and without `SCM_RIGHTS`), `mDNSResponder` immediately closes the socket
    with EOF.
  - **Wire payload rule**: When `IPC_FLAGS_NOERRSD` is set, `mDNSResponder`'s
    `read_msg()` skips reading the leading `ctrl_path` string, so requests
    **must omit** the 1-byte `<<0>>` `ctrl_path` placeholder that
    `dnssd_clientstub.c` prepends for `SeparateReturnSocket`.
  - **Error-delivery semantics**:
    - Initial request on a fresh socket (`connection_request` or one-shot
      `reconfirm_record_request`) *without* `IPC_FLAGS_NOERRSD` requires no
      `SCM_RIGHTS` and returns a 4-byte big-endian signed `mStatus` sync ack
      inline on the main socket.
    - Requests *with* `IPC_FLAGS_NOERRSD` are **silent on `mStatus_NoError`
      (`0`)** (no 4-byte sync ack and no `async_error_op`) and deliver errors
      as a framed **`async_error_op` (`op = 73`, `datalen = 18`)** on the main
      socket (`client_context` echoed, `reg_index` always `0`, payload
      `<<0::32, 0::32, err::32-signed-big, 0, 0, 0::16, 0::16>>`). The
      connection stays open and healthy.
    - Never combine `IPC_FLAGS_NOREPLY` (`0x1`) with `IPC_FLAGS_NOERRSD` when
      errors matter: `append_reply()` drops `async_error_op` when `no_reply`
      is set.
    - Synchronous conflicts (`NoAutoRename` service collisions and cross-socket
      `Unique` record collisions) also arrive as `async_error_op` (`-65548`).
  - **`SCM_RIGHTS` verdict**: No operation strictly requires `SCM_RIGHTS` when
    using `IPC_FLAGS_NOERRSD` (with a one-shot dedicated socket for
    `reconfirm_record_request` to receive its synchronous 4-byte ack). As a
    fallback if synchronous `ok` acks are ever desired for mutation ops, pure
    OTP 28 `:socket.sendmsg/2` (`ctrl: [%{level: :socket, type: :rights, ...}]`
    with the last payload byte held back) was also verified to work directly
    with `mDNSResponder` with zero NIFs.
  - **Shared-connection `Unique` record caveat**: `mDNSResponder` sets
    `rr->RRSet = (uintptr_t)request->sd`, so two `Unique` `reg_record_request`
    registrations on the same shared connection do not collide with each other
    (whereas a second connection immediately returns `-65548 NameConflict`).
    Phase 2/3 (`Machine.Mux`) must enforce local uniqueness across active
    `Unique` registrations on a shared connection (or isolate them).

---

## Phase 2 — Test-Only C Wire Verification Harness & Layer 1 Wire Codecs (Complete)

- [x] Build the test-only C wire verification harness under `test/c_verify/`
      (compiled strictly in `Mix.env() == :test`, excluded from Hex
      `package[:files]`, passing on both Linux and macOS) against Apple's
      open-source `dnssd_ipc.h`.
- [x] Implement Layer 1 pure modules:
  - `Zeroconf.Bonjour.Wire.Header` (28-byte `ipc_msg_hdr`, opaque 8-byte
    `client_context`).
  - `Zeroconf.Bonjour.Wire.Frame` (request & reply payloads, RFC 6763 empty
    TXT `<<0>>`, DNS-escaped `fullname` handling).
  - `Zeroconf.Bonjour.Wire.Deframer` (initial 4-byte sync ack → 28-byte
    framed messages, skipping trailing TLVs inside `datalen`).
  - `Zeroconf.Bonjour.Machine.Mux` (`client_context` & `reg_index`
    correlation, non-`A`/`AAAA` `addrinfo_reply_op` filtering, EOF fan-out).
- [x] ExUnit + C wire-format verification tests + Lynx `pure` laws
      (`wire_laws_test.exs`, `mux_laws_test.exs`).

---

## Phase 3 — Layer 2 & Layer 3 (`Server`, `:socket` Transport & Backend Facade) (Complete)

- [x] `Zeroconf.Bonjour.Transport` behaviour seam +
      `Zeroconf.Bonjour.Transport.Socket` (pure `:socket` over
      `/var/run/mDNSResponder` / `DNSSD_UDS_PATH`).
- [x] `Zeroconf.Bonjour.Server` driving `Machine.Mux` over the injected
      transport.
- [x] `Zeroconf.Bonjour` implementing `@behaviour Zeroconf.Backend` (including
      optional `reconfirm_record/2`, `kDNSServiceFlagsNoAutoRename` default,
      `register_alias` via `reg_record_request` `A`/`AAAA`,
      `browse_service_types` via `_services._dns-sd._udp`, and
      `resolve_address` via `.arpa` `PTR` query).
- [x] Unit tests with fake transport + Lynx `server_law` suite
      (`server_laws_test.exs`, `layer_dependencies_laws_test.exs`).

---

## Phase 4 — Live macOS Integration Tests & CI (Complete)

- [x] Integration tests tagged `:bonjour` running against live `mDNSResponder` on
      macOS (registering services, TXT updates, `.local` host aliases, collision vs
      `auto_rename: true`, browsing, resolving to `:inet.ip_address()` tuples,
      reverse lookup, and `reconfirm_record`).
- [x] GitHub Actions workflow: `mix precommit` (including the C wire-format tests)
      on Ubuntu and macOS, `dialyzer` + `docs --warnings-as-errors`, live
      `mDNSResponder` integration tests on `macos-latest`, and `mix test.laws` in
      `MIX_ENV=laws` on `ubuntu-22.04`.
