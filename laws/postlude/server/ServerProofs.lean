module

public import Lynx
public import Lynx.Runner.Elab
public import Erlang.program
public import Elixir.Zeroconf.Bonjour.Machine.Mux
public import Elixir.Zeroconf.Bonjour.Server
public import Elixir.Zeroconf.Bonjour.ServerLawsTest

@[expose] public section

namespace ServerProofs

section Tactic
open Lean Elab Tactic

/-- Reusable tactic proof for `Zeroconf.Bonjour.Server` `server_law` checks at
call depth 24, falling back to `lynx_counterexample` on failure. -/
elab "bonjour_server_check" : tactic => do
  let depthId := Lean.mkIdent `depth
  evalTactic (← `(tactic|
    first | lynx_check ($depthId:ident := 24) | lynx_counterexample ($depthId:ident := 24)))

end Tactic

open Lynx

/-- Any pure `Result.ok v` computation terminates immediately with `.ok v`. -/
private theorem concurrent_ok (v : Term) :
    Lynx.concurrent (Result.ok v) (.ok v) := by
  refine Lynx.concurrent_of_invariant (Result.ok v)
    (fun cfg => ∃ elapsed, cfg = Concurrent.Config.start {} (Result.ok v) elapsed)
    (fun elapsed => ⟨elapsed, rfl⟩)
    (fun _ _ _ hinv hstep => by
      rcases hinv with ⟨elapsed, rfl⟩
      cases hstep)
    (fun _ _ hinv hterm => by
      rcases hinv with ⟨elapsed, rfl⟩
      cases hterm
      rfl)

/-- For any incoming message `msg` and any `:closed` `Zeroconf.Bonjour.Server`
state, `handle_info(msg, state)` returns `{:noreply, state}` with zero side
effects, zero transport calls, and exact state preservation. -/
theorem handle_info_closed_no_side_effects
    (dispatcher : Dispatcher)
    (transport transport_opts socket select_ref handshake_timer deframer watchers notify closed_reason : Term)
    (pending_sync_ack next_context_id next_reg_index operations op_order refs records claims pending_updates : Term)
    (msg : Term) :
    let st : Term :=
      .map [
        (.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Server"),
        (.atom "transport", transport),
        (.atom "transport_opts", transport_opts),
        (.atom "socket", socket),
        (.atom "select_ref", select_ref),
        (.atom "handshake_timer", handshake_timer),
        (.atom "mux",
          .map [
            (.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
            (.atom "phase", .atom "closed"),
            (.atom "pending_sync_ack", pending_sync_ack),
            (.atom "next_context_id", next_context_id),
            (.atom "next_reg_index", next_reg_index),
            (.atom "operations", operations),
            (.atom "op_order", op_order),
            (.atom "refs", refs),
            (.atom "records", records),
            (.atom "claims", claims),
            (.atom "pending_updates", pending_updates)
          ]),
        (.atom "deframer", deframer),
        (.atom "watchers", watchers),
        (.atom "notify", notify),
        (.atom "closed_reason", closed_reason)
      ]
    Elixir.Zeroconf.Bonjour.Server.«handle_info/2» dispatcher msg st =
      Result.ok (.tuple #[.atom "noreply", st]) := by
  intro st
  let mux : Term :=
    .map [
      (.atom "__struct__", .atom "Elixir.Zeroconf.Bonjour.Machine.Mux"),
      (.atom "phase", .atom "closed"),
      (.atom "pending_sync_ack", pending_sync_ack),
      (.atom "next_context_id", next_context_id),
      (.atom "next_reg_index", next_reg_index),
      (.atom "operations", operations),
      (.atom "op_order", op_order),
      (.atom "refs", refs),
      (.atom "records", records),
      (.atom "claims", claims),
      (.atom "pending_updates", pending_updates)
    ]
  have h_srv_mux :
      Term.getMapKeys [.atom "__struct__", .atom "mux"] st =
        [.atom "Elixir.Zeroconf.Bonjour.Server", mux] := rfl
  have h_mux_phase :
      Term.getMapKeys [.atom "__struct__", .atom "phase"] mux =
        [.atom "Elixir.Zeroconf.Bonjour.Machine.Mux", .atom "closed"] := rfl
  unfold Elixir.Zeroconf.Bonjour.Server.«handle_info/2»
  simp [h_srv_mux, h_mux_phase]

/-- Proof of the universally quantified Lean-kernel law
`closed_server_ignores_all_messages_without_side_effects`. -/
theorem closed_server_ignores_all_messages_law
    (transport transport_opts socket select_ref handshake_timer deframer watchers notify closed_reason : Term)
    (pending_sync_ack next_context_id next_reg_index operations op_order refs records claims pending_updates : Term)
    (msg : Term) :
    ∃ depth : Nat,
      Lynx.concurrent
        (Lynx.apply
          Elixir.Zeroconf.Bonjour.ServerLawsTest.«closed_server_ignores_all_messages_without_side_effects:ensures/19»
          Erlang.program.fun_table depth
          transport transport_opts socket select_ref handshake_timer deframer watchers notify closed_reason
          pending_sync_ack next_context_id next_reg_index operations op_order refs records
          claims pending_updates msg)
        (.ok Term.true) := by
  refine ⟨1, ?_⟩
  have h_ens :
      Lynx.apply
        Elixir.Zeroconf.Bonjour.ServerLawsTest.«closed_server_ignores_all_messages_without_side_effects:ensures/19»
        Erlang.program.fun_table 1
        transport transport_opts socket select_ref handshake_timer deframer watchers notify closed_reason
        pending_sync_ack next_context_id next_reg_index operations op_order refs records
        claims pending_updates msg =
      Result.ok Term.true := by
    simp only [Lynx.apply,
      Elixir.Zeroconf.Bonjour.ServerLawsTest.«closed_server_ignores_all_messages_without_side_effects:ensures/19»,
      pure_bind]
    rw [handle_info_closed_no_side_effects _
      transport transport_opts socket select_ref handshake_timer deframer watchers notify closed_reason
      pending_sync_ack next_context_id next_reg_index operations op_order refs records claims pending_updates
      msg]
    simp [Bind.bind, Result.bind, Erlang.erlang.«=:=/2», Term.true, Lynx.Result.ofExcept]
  rw [h_ens]
  exact concurrent_ok Term.true

end ServerProofs
