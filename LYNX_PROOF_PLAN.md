# Zeroconf.Bonjour — Architecture & Lynx Verification Plan

Architecture and formal verification plan for **`zeroconf_bonjour`**, the macOS
`mDNSResponder` `:socket` backend for
[`zeroconf`](https://github.com/ausimian/zeroconf), following Cordial's
conventions: strictly acyclic layers enforced by `boundary`, a dedicated
`:laws` Mix environment, Lean 4 formal proofs via **Lynx** (`~> 0.3.0`, Lean
`leanprover/lean4:v4.36.0`), and a test-only C wire-format verification
harness against Apple's open-source `dnssd_ipc.h`.

---

## 1. Layered Module Layout

Dependencies flow strictly downward (`Wire / Machine` → `Server` → `Transport`):

```text
lib/zeroconf/
├── bonjour.ex                 # Layer 3: @behaviour Zeroconf.Backend facade
└── bonjour/
    ├── wire/                  # Layer 1: Pure binary framing & codecs (Lynx `law`)
    │   ├── header.ex          # 28-byte ipc_msg_hdr encode/decode (opaque 8-byte client_context)
    │   ├── frame.ex           # Request/reply payload codecs (reg_service, browse, resolve, addrinfo, query, reg_record, update, remove, reconfirm, cancel)
    │   └── deframer.ex        # Incremental SOCK_STREAM buffer: 4-byte sync ack -> 28B header + datalen (skips trailing TLVs)
    │
    ├── machine/               # Layer 1: Pure Sans-I/O state machine (Lynx `law`)
    │   └── mux.ex             # client_context & reg_index allocation, in-flight sync acks, EOF fan-out
    │
    ├── transport.ex           # Behaviour seam for Unix domain socket I/O (injected via `dynamic` in Lynx laws)
    │
    ├── server.ex              # Layer 2: GenServer driving Machine.Mux with injected Transport (Lynx `server_law`)
    │
    └── transport/             # Layer 3: Thin :socket shell (`/var/run/mDNSResponder`)
        └── socket.ex
```

---

## 2. Lynx Verification Targets (`laws/`)

- **`laws/wire_laws_test.exs` (`pure`)**:
  - `Header`: `decode(encode(hdr)) == {:ok, hdr}`, exact 28-byte header size,
    and opaque 8-byte `client_context` preserved verbatim.
  - `Frame`: `datalen == byte_size(payload)` and encode/decode round-trips for
    all supported `request_op_t` / `reply_op_t` messages.
  - `Deframer`:
    - **Chunk invariance**: `feed(feed(s, a), b)` emits the exact same sync
      acks and frames as `feed(s, a <> b)` for arbitrary byte splits.
    - **Trailing TLV resilience**: extra bytes inside `hdr.datalen`
      (`IPC_FLAGS_TRAILING_TLVS`) are skipped cleanly without desynchronising
      subsequent frames.
- **`laws/mux_laws_test.exs` (`pure`) & `laws/server_laws_test.exs` (`server_law`)**:
  - Concurrent shared-connection operations never collide on `client_context`
    or `reg_index`.
  - Non-`A`/`AAAA` intermediate `addrinfo_reply_op` frames (e.g. `CNAME` or
    per-family `NoSuchRecord`) are filtered cleanly without aborting active
    address resolution.
  - Daemon EOF (`:closed`) notifies and releases all pending callers and
    watchers with no hung `GenServer.call`s.
- **`laws/layer_dependencies_laws_test.exs`**: Enforces acyclic `boundary`
  rules.

---

## 3. Complementary Test-Only C Wire Harness (`test/c_verify/`)

Lynx proves internal consistency of the Elixir wire codecs; the test-only C
verification harness anchors them to Apple's C ABI:

- Compiles **only** in `Mix.env() == :test` on both Linux and macOS against
  Apple's open-source `dnssd_ipc.h` (excluded from Hex `package[:files]`).
- Verifies `sizeof(ipc_msg_hdr) == 28`, struct field offsets, `request_op_t` /
  `reply_op_t` values, `IPC_FLAGS_*` / `kDNSServiceFlags*` bitmasks, and
  decodes real packets encoded by `Zeroconf.Bonjour.Wire.Frame`.

---

## 4. Mix Tooling Conventions

- `mix precommit` (`:test`): `compile --warnings-as-errors`,
  `format --check-formatted`, `credo --strict`, `test`.
- `mix test.laws` / `mix laws.ide` (`:laws`): runs Lynx law suites separately
  from ExUnit.
- `lynx` is `only: :laws`; `boundary` is `only: [:test, :laws], runtime: false`.
