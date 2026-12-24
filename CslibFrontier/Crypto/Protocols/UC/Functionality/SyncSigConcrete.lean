/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Crypto.Protocols.UC.DummyAdversary
public import CslibFrontier.Crypto.Protocols.UC.Functionality.SyncSig
import CslibFrontier.Crypto.Game.ZeroError
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Functionality.ConcreteNorm

/-!
# Concrete zero-error bounds for the ideal synchronous PKI hybrid `fsyncSig`

This module gives **original library characterizations** (no cited theorem) over `Game.SuccWithin`
and distribution equality for the `n`-party synchronous multi-signer PKI hybrid functionality
`fsyncSig` (`CslibFrontier.Crypto.Protocols.UC.Functionality.SyncSig`), instantiated in the
**statistical, unbounded-local-computation, call-bounded UC port model**
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`; `Protocol.PolyBounded`,
`Adversary.PolyBounded`, and `Environment.PolyBounded` count oracle and private-coin calls only,
with unbounded local computation and no running-time guarantees, `#6043`).

* **Non-interfering event monitor (`fsyncSigMonitor`, `exec_fsyncSigMonitor_eq`).**
  `fsyncSigMonitor n sender rounds M` instruments `fsyncSig` with ghost flags tracking four
  failure events upon party `readInbox`: delivering a round-invalid chain
  (`SyncSigSecurityEvent.invalidChain`), delivering a chain longer than `C.card` without any
  authentic honest signer (`SyncSigSecurityEvent.missingHonestSigner`), delivering a chain whose
  message `sender` never signed (`SyncSigSecurityEvent.senderForgery`), or violating round bounds,
  same-round inbox stability, or honest-outbox delivery (`SyncSigSecurityEvent.roundInconsistency`).
  Its observable party and backdoor execution is identical to `fsyncSig` for every adversary,
  corruption set, and environment.
* **Concrete `0`-error security bounds (`Game.SuccWithin`).**
  `fsyncSig_validChain_succWithin`, `fsyncSig_honestSigner_succWithin`, and
  `fsyncSig_roundConsistent_succWithin` prove unconditional `0`-error security for every corruption
  set `C : Finset (Fin n)`, and `fsyncSig_unforgeable_succWithin` proves `0`-error unforgeability
  whenever `sender ∉ C` (lifting `SyncSigChain.sender_signed_of_isValid` and
  `SyncSigChain.exists_honest_signer_of_card_le`). All four bounds hold over arbitrary
  `{Resource : Type*}` and `Within` predicates with zero call-budget or `IsPPT` hypotheses.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SyncSigSecurityEvent`, `Cslib.Crypto.Protocols.UC.SyncSigMonitorState`,
  `Cslib.Crypto.Protocols.UC.SyncSigMonitorState.event`,
  `Cslib.Crypto.Protocols.UC.SyncSigMonitorState.input`,
  `Cslib.Crypto.Protocols.UC.SyncSigMonitorState.backdoor`,
  `Cslib.Crypto.Protocols.UC.fsyncSigMonitor`: event-monitored `fsyncSig` wrapper.
* `Cslib.Crypto.Protocols.UC.syncSigEventGame`: concrete game running `execMachine` on
  `fsyncSigMonitor` and reading the selected `SyncSigSecurityEvent` flag.

## Main results

* `Cslib.Crypto.Protocols.UC.exec_fsyncSigMonitor_eq`: `fsyncSigMonitor` has the exact same
  `exec` distribution as `fsyncSig` for every adversary, corruption set, and environment.
* `Cslib.Crypto.Protocols.UC.syncSigEventGame_dummyAdversary`: simplifies `syncSigEventGame` under
  `dummyAdversary` to running the environment directly against `corruptRouter`.
* `Cslib.Crypto.Protocols.UC.syncSigEventGame_eq_pure_false`: every monitored failure event has
  exact distribution `PMF.pure false` against `fsyncSigMonitor` (assuming `sender ∉ C` for
  `.senderForgery`).
* `Cslib.Crypto.Protocols.UC.fsyncSig_validChain_succWithin`,
  `Cslib.Crypto.Protocols.UC.fsyncSig_honestSigner_succWithin`,
  `Cslib.Crypto.Protocols.UC.fsyncSig_roundConsistent_succWithin`: unconditional `0`-error concrete
  bounds over arbitrary `C`, `{Resource : Type*}`, and `Within`.
* `Cslib.Crypto.Protocols.UC.fsyncSig_unforgeable_succWithin`: unconditional `0`-error concrete
  unforgeability whenever `sender ∉ C`, over arbitrary `{Resource : Type*}` and `Within`.

## References

* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]:
  §4 (pp. 661–663), synchronous authenticated signature-chain model.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution framework and static
  corruptions; the concrete UC characterizations here are original to this library.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ### Monitored `fsyncSig` functionality and concrete security games -/

/-- Security and consistency failure events monitored on `fsyncSigMonitor`: delivering a chain that
fails `SyncSigChain.isValid` (`invalidChain`), delivering a chain of length `> C.card` lacking an
honest signer (`missingHonestSigner`), delivering a chain whose message `sender` never signed
(`senderForgery`), or violating round bounds, same-round inbox stability, or honest-outbox delivery
(`roundInconsistency`). -/
inductive SyncSigSecurityEvent : Type
  | invalidChain
  | missingHonestSigner
  | senderForgery
  | roundInconsistency
  deriving DecidableEq, Repr

/-- State of `fsyncSigMonitor`: the underlying `SyncSigState` together with observed `readInbox`
snapshots, recorded valid honest outbox batches per round, and sticky failure flags. -/
structure SyncSigMonitorState (n : ℕ) (M : Type) : Type where
  /-- The underlying `fsyncSig` state. -/
  sig : SyncSigState n M
  /-- Previous `(round, party, prev)` responses observed via `readInbox`. -/
  seenInboxes : List (ℕ × Fin n × List (SyncSigChain n M)) := []
  /-- Valid chains submitted by honest parties during each round. -/
  honestSent : ℕ → List (SyncSigChain n M) := fun _ => []
  /-- Whether `readInbox` observed a round-invalid chain. -/
  invalidChain : Bool := false
  /-- Whether `readInbox` observed a chain longer than `C.card` with no honest signer. -/
  missingHonestSigner : Bool := false
  /-- Whether `readInbox` observed a chain whose payload `sender` never signed. -/
  senderForgery : Bool := false
  /-- Whether `readInbox` violated round bounds, inbox stability, or honest-outbox inclusion. -/
  roundInconsistency : Bool := false

/-- Read the Boolean failure flag selected by `ev` from `SyncSigMonitorState`. -/
@[expose] def SyncSigMonitorState.event {n : ℕ} {M : Type} (s : SyncSigMonitorState n M) :
    SyncSigSecurityEvent → Bool
  | .invalidChain => s.invalidChain
  | .missingHonestSigner => s.missingHonestSigner
  | .senderForgery => s.senderForgery
  | .roundInconsistency => s.roundInconsistency

/-- Party-port transition of `fsyncSigMonitor`: outputs match `SyncSigState.onInput`, `readInbox`
checks the four invariants against the current ledger and records `(r, i, prev)`, and `sendRound`
logs newly accepted honest outbox chains for round `s.sig.currentRound`. -/
@[expose] def SyncSigMonitorState.input {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (i : Fin n) (x : SyncSigIn n M)
    (s : SyncSigMonitorState n M) : Option (SyncSigOut n M) × SyncSigMonitorState n M :=
  let step := s.sig.onInput sender rounds i x
  match x with
  | .readInbox =>
    match step.1 with
    | some (.inbox r prev) =>
      let inv' := s.invalidChain ||
        (0 < r && prev.any fun ch => !ch.isValid sender s.sig.corrupt s.sig.signed (r - 1))
      let miss' := s.missingHonestSigner || (0 < r && prev.any fun ch =>
        decide (s.sig.corrupt.card < ch.signers.length) &&
          !(ch.signers.any fun p => decide (p ∉ s.sig.corrupt) && decide (ch.msg ∈ s.sig.signed p)))
      let forg' := s.senderForgery ||
        (0 < r && prev.any fun ch => !decide (ch.msg ∈ s.sig.signed sender))
      let round' := s.roundInconsistency || !(decide (r ≤ rounds)) ||
        (r == 0 && !prev.isEmpty) ||
        (s.seenInboxes.any fun (r₀, i₀, prev₀) => r₀ == r && i₀ == i && prev₀ != prev) ||
        (0 < r && !(s.honestSent (r - 1)).all fun ch => decide (ch ∈ prev))
      (step.1, { s with
        sig := step.2
        seenInboxes := (r, i, prev) :: s.seenInboxes
        invalidChain := inv'
        missingHonestSigner := miss'
        senderForgery := forg'
        roundInconsistency := round' })
    | _ => (step.1, { s with sig := step.2 })
  | .sendRound r _ =>
    let sent' :=
      if i ∉ s.sig.corrupt ∧ r = s.sig.currentRound ∧ s.sig.currentRound < rounds ∧
          s.sig.ready i = false then
        Function.update s.honestSent s.sig.currentRound
          (step.2.outbox i ++ s.honestSent s.sig.currentRound)
      else s.honestSent
    (step.1, { s with sig := step.2, honestSent := sent' })

/-- Backdoor transition of `fsyncSigMonitor`, delegating directly to `SyncSigState.onBackdoor`. -/
@[expose] def SyncSigMonitorState.backdoor {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (q : SyncSigBackQ n M)
    (s : SyncSigMonitorState n M) : SyncSigBackR n M × SyncSigMonitorState n M :=
  let step := s.sig.onBackdoor sender rounds q
  (step.1, { s with sig := step.2 })

/-- Instrumented version of `fsyncSig`: all outputs and state transitions on `sig` match `fsyncSig`
while `readInbox` and `sendRound` track security and round-consistency event flags. -/
@[expose] def fsyncSigMonitor (n : ℕ) (sender : Fin n) (rounds : ℕ) (M : Type) [DecidableEq M] :
    IdealFunctionality n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) where
  State := SyncSigMonitorState n M
  init _ C := pure { sig := { corrupt := C } }
  onInput i x s := pure (SyncSigMonitorState.input sender rounds i x s)
  onBackdoor q s := pure (SyncSigMonitorState.backdoor sender rounds q s)

/-- Concrete security game running `execMachine (fsyncSigMonitor ...).toProtocol A κ C` on
environment `Z` and evaluating the Boolean failure flag `ev`. -/
@[expose] noncomputable def syncSigEventGame {n : ℕ} {M : Type} [DecidableEq M]
    {AdvQ AdvR : Type} (sender : Fin n) (rounds : ℕ)
    (ev : SyncSigSecurityEvent)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Z : Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR) (κ : ℕ) : Game :=
  let F := fsyncSigMonitor n sender rounds M
  ((ProbComp.eval (execMachine F.toProtocol A κ C).init).bind fun st₀ =>
    (Machine.closeEval ((execMachine F.toProtocol A κ C).runFrom (Z κ z) st₀)).map
      fun (_, (_, s)) => s.event ev)

/-! ### Observational equivalence with `fsyncSig` -/

/-- `fsyncSigMonitor` has the exact same `exec` distribution as `fsyncSig` for every adversary `A`,
corruption set `C`, environment `Z`, security parameter `κ`, and auxiliary input `z`. -/
theorem exec_fsyncSigMonitor_eq {n : ℕ} {M : Type} [DecidableEq M] {AdvQ AdvR : Type}
    (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    exec (fsyncSigMonitor n sender rounds M).toProtocol A C Z κ z =
      exec (fsyncSig n sender rounds M).toProtocol A C Z κ z := by
  refine exec_eq_of_protocol_map_state _ _ A C Z κ z SyncSigMonitorState.sig
    (by simp [IdealFunctionality.toProtocol, fsyncSig, fsyncSigMonitor]) fun q s => ?_
  rcases q with ⟨i, x⟩ | bq <;>
    simp only [IdealFunctionality.toProtocol, fsyncSig, fsyncSigMonitor, StateT.run,
      ProbOracleComp.sample_pure, map_pure]
  · cases x <;> rfl
  · rfl

/-! ### Invariant lifting and unconditional zero-error bounds -/

private structure SyncSigMonitorInv {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (checkSender : Bool)
    (s : SyncSigMonitorState n M) : Prop where
  rounds_le : s.sig.currentRound ≤ rounds
  corrupt_sender : checkSender = true → sender ∉ s.sig.corrupt
  ready_false_outbox : ∀ p, s.sig.ready p = false → s.sig.outbox p = []
  delivered_valid : ∀ ⦃r j ch⦄, r < s.sig.currentRound → ch ∈ s.sig.delivered r j →
    ch.isValid sender s.sig.corrupt s.sig.signed r = true
  outbox_valid : ∀ ⦃p ch⦄, p ∉ s.sig.corrupt → ch ∈ s.sig.outbox p →
    ch.isValid sender s.sig.corrupt s.sig.signed s.sig.currentRound = true
  injected_valid : ∀ ⦃j ch⦄, ch ∈ s.sig.injected j →
    ch.isValid sender s.sig.corrupt s.sig.signed s.sig.currentRound = true
  seen_eq : ∀ ⦃r i prev⦄, (r, i, prev) ∈ s.seenInboxes →
    r ≤ s.sig.currentRound ∧ prev = (if r = 0 then [] else s.sig.delivered (r - 1) i)
  honestSent_cur : ∀ ⦃ch⦄, ch ∈ s.honestSent s.sig.currentRound →
    ∃ p ∉ s.sig.corrupt, ch ∈ s.sig.outbox p
  honestSent_deliv : ∀ ⦃r j ch⦄, r < s.sig.currentRound → ch ∈ s.honestSent r →
    ch ∈ s.sig.delivered r j
  honestSent_above : ∀ ⦃r⦄, s.sig.currentRound < r → s.honestSent r = []
  invalid_false : s.invalidChain = false
  missing_false : s.missingHonestSigner = false
  forged_false : checkSender = true → s.senderForgery = false
  round_false : s.roundInconsistency = false

private theorem readInbox_flags_false {n : ℕ} {M : Type} [DecidableEq M]
    {sender : Fin n} {rounds : ℕ} {checkSender : Bool} {s : SyncSigMonitorState n M}
    (hs : SyncSigMonitorInv sender rounds checkSender s) (i : Fin n) :
    let r := s.sig.currentRound
    let prev := if r = 0 then [] else s.sig.delivered (r - 1) i
    (s.invalidChain ||
      (0 < r && prev.any fun ch => !ch.isValid sender s.sig.corrupt s.sig.signed (r - 1))) = false ∧
    (s.missingHonestSigner || (0 < r && prev.any fun ch =>
      decide (s.sig.corrupt.card < ch.signers.length) &&
        !(ch.signers.any fun p => decide (p ∉ s.sig.corrupt) &&
          decide (ch.msg ∈ s.sig.signed p)))) = false ∧
    (checkSender = true →
      (s.senderForgery ||
        (0 < r && prev.any fun ch => !decide (ch.msg ∈ s.sig.signed sender))) = false) ∧
    (s.roundInconsistency || !(decide (r ≤ rounds)) || (r == 0 && !prev.isEmpty) ||
      (s.seenInboxes.any fun (r₀, i₀, prev₀) => r₀ == r && i₀ == i && prev₀ != prev) ||
      (0 < r && !(s.honestSent (r - 1)).all fun ch => decide (ch ∈ prev))) = false := by
  intro r prev
  have hdeliv : 0 < r → ∀ ch ∈ prev,
      ch.isValid sender s.sig.corrupt s.sig.signed (r - 1) = true := fun hr ch hmem =>
    hs.delivered_valid (Nat.sub_lt hr Nat.zero_lt_one)
      (by simpa [prev, Nat.pos_iff_ne_zero.mp hr] using hmem)
  have band : ∀ {a : Bool} {p : SyncSigChain n M → Bool}, a = false →
      (0 < r → ∀ ch ∈ prev, p ch = false) → (a || (decide (0 < r) && prev.any p)) = false :=
    fun ha hp => by
      by_cases hr : 0 < r
      · simpa [ha, hr] using hp hr
      · simp [ha, hr]
  refine ⟨band hs.invalid_false fun hr ch hm => by simp [hdeliv hr ch hm],
    band hs.missing_false fun hr ch hm => by
      by_cases hlt : s.sig.corrupt.card < ch.signers.length
      · obtain ⟨p, hp, hpC, hpsig⟩ := SyncSigChain.exists_honest_signer_of_card_le (hdeliv hr ch hm)
          (by have := (SyncSigChain.isValid_iff.mp (hdeliv hr ch hm)).2.2.1; omega)
        simp only [hlt, decide_true, Bool.true_and, Bool.not_eq_false', List.any_eq_true]
        exact ⟨p, hp, by simp [hpC, hpsig]⟩
      · simp [hlt],
    fun hc1 => band (hs.forged_false hc1) fun hr ch hm => by
      simp [SyncSigChain.sender_signed_of_isValid (hdeliv hr ch hm) (hs.corrupt_sender hc1)], ?_⟩
  rw [hs.round_false, Bool.false_or]
  simp only [Bool.or_eq_false_iff]
  refine ⟨⟨⟨by simpa using hs.rounds_le, by by_cases hr0 : r = 0 <;> simp [hr0, prev]⟩, ?_⟩, ?_⟩
  · rw [Bool.eq_false_iff]
    intro h
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    obtain ⟨⟨_, _, _⟩, hm, ⟨rfl, rfl⟩, hne⟩ := h
    exact hne (hs.seen_eq hm).2
  · by_cases hr : 0 < r
    · simpa [hr] using fun ch (hcm : ch ∈ s.honestSent (r - 1)) => by
        simpa [prev, Nat.pos_iff_ne_zero.mp hr] using
          hs.honestSent_deliv (Nat.sub_lt hr Nat.zero_lt_one) hcm (j := i)
    · simp [hr]

private theorem syncSigMonitorInv_onInput {n : ℕ} {M : Type} [DecidableEq M]
    {sender : Fin n} {rounds : ℕ} {checkSender : Bool} (i : Fin n) (x : SyncSigIn n M)
    {s : SyncSigMonitorState n M} (hs : SyncSigMonitorInv sender rounds checkSender s) :
    SyncSigMonitorInv sender rounds checkSender
      (SyncSigMonitorState.input sender rounds i x s).2 := by
  cases x with
  | readInbox =>
    have hf := readInbox_flags_false hs i
    refine { hs with
      seen_eq := fun _ _ _ hm => (List.mem_cons.1 hm).elim
        (fun heq => by
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj heq
          exact ⟨le_rfl, rfl⟩)
        (hs.seen_eq ·)
      invalid_false := hf.1, missing_false := hf.2.1, forged_false := hf.2.2.1
      round_false := hf.2.2.2 }
  | sendRound r chains =>
    simp only [SyncSigMonitorState.input, SyncSigState.onInput]
    split_ifs with hcond
    · obtain ⟨hiC, _, _, hready⟩ := hcond
      set validChains := chains.filter (s.sig.canSendChain sender i)
      set signed' := Function.update s.sig.signed i
        (validChains.map SyncSigChain.msg ++ s.sig.signed i)
      have hsub : ∀ p m, m ∈ s.sig.signed p → m ∈ signed' p :=
        fun p m hm => by rcases eq_or_ne p i with rfl | hp <;> simp_all [signed']
      refine { hs with
        ready_false_outbox := fun p hp => by
          rcases eq_or_ne p i with rfl | hpi
          · simp at hp
          · simpa [hpi] using hs.ready_false_outbox p (by simpa [hpi] using hp)
        delivered_valid := fun _ _ _ hr₀ hm =>
          SyncSigChain.isValid_mono hsub (hs.delivered_valid hr₀ hm)
        outbox_valid := fun p ch hp hm => by
          rcases eq_or_ne p i with rfl | hpi
          · have hmem : ch ∈ validChains := by simpa [validChains] using hm
            exact SyncSigState.isValid_of_canSendChain (s := s.sig) (List.mem_filter.mp hmem).2 hsub
              (fun hne ch₀ hc₀ =>
                hs.delivered_valid (Nat.sub_lt (Nat.pos_of_ne_zero hne) Nat.zero_lt_one) hc₀)
              (by simp [signed', List.mem_map_of_mem (f := SyncSigChain.msg) hmem])
          · exact SyncSigChain.isValid_mono hsub (hs.outbox_valid hp (by simpa [hpi] using hm))
        injected_valid := fun _ _ hm => SyncSigChain.isValid_mono hsub (hs.injected_valid hm)
        honestSent_cur := fun ch hch => by
          simp only [Function.update_self, List.mem_append] at hch
          rcases hch with hc | hc
          · exact ⟨i, hiC, by simp [hc]⟩
          · obtain ⟨p, hpC, hpout⟩ := hs.honestSent_cur hc
            exact ⟨p, hpC, by simpa [Function.update_of_ne (show p ≠ i from fun h =>
              absurd (h ▸ hpout) (by simp [hs.ready_false_outbox i hready]))] using hpout⟩
        honestSent_deliv := fun _ _ _ hr₀ hch =>
          hs.honestSent_deliv hr₀ (by simpa [Nat.ne_of_lt hr₀] using hch)
        honestSent_above := fun _ hr₀ => by
          simpa [Nat.ne_of_gt hr₀] using hs.honestSent_above hr₀ }
    · dsimp only
      exact hs

private theorem syncSigMonitorInv_onBackdoor {n : ℕ} {M : Type} [DecidableEq M]
    {sender : Fin n} {rounds : ℕ} {checkSender : Bool} (q : SyncSigBackQ n M)
    {s : SyncSigMonitorState n M} (hs : SyncSigMonitorInv sender rounds checkSender s) :
    SyncSigMonitorInv sender rounds checkSender
      (SyncSigMonitorState.backdoor sender rounds q s).2 := by
  cases q with
  | inspectParty _ => exact hs
  | inject recipient ch =>
    simp only [SyncSigMonitorState.backdoor, SyncSigState.onBackdoor]
    split_ifs with hc
    · dsimp only
      refine { hs with injected_valid := fun j _ hj => ?_ }
      rcases eq_or_ne j recipient with rfl | hjr
      · exact (List.mem_cons.mp (by simpa using hj)).elim
          (fun h => by simpa [h] using hc.2.2) (fun hm => hs.injected_valid hm)
      · exact hs.injected_valid (by simpa [hjr] using hj)
    · dsimp only
      exact hs
  | advanceRound =>
    simp only [SyncSigMonitorState.backdoor, SyncSigState.onBackdoor]
    split_ifs with hc
    · dsimp only
      refine { hs with
        rounds_le := hc.1
        ready_false_outbox := fun _ _ => rfl
        delivered_valid := fun r j ch hr hm => (Nat.lt_succ_iff_lt_or_eq.mp hr).elim
          (fun hlt => hs.delivered_valid hlt (by simpa [Nat.ne_of_lt hlt] using hm))
          (fun heq => by
            subst heq
            simp only [Function.update_self, List.mem_append, mem_honestOutboxChains_iff] at hm
            exact hm.elim (fun ⟨_, hpC, hpout⟩ => hs.outbox_valid hpC hpout)
              (fun hm => hs.injected_valid hm))
        outbox_valid := fun _ _ _ h => by cases h
        injected_valid := fun _ _ h => by cases h
        seen_eq := fun r _ _ hm => ⟨Nat.le_succ_of_le (hs.seen_eq hm).1, by
          by_cases hr0 : r = 0
          · simpa [hr0] using (hs.seen_eq hm).2
          · have := (hs.seen_eq hm).1
            simpa [hr0, Function.update_of_ne (by omega : r - 1 ≠ s.sig.currentRound)] using
              (hs.seen_eq hm).2⟩
        honestSent_cur := fun _ hch =>
          absurd hch (by simp [hs.honestSent_above (Nat.lt_succ_self _)])
        honestSent_deliv := fun r j ch hr hch => (Nat.lt_succ_iff_lt_or_eq.mp hr).elim
          (fun hlt => by
            simpa [Nat.ne_of_lt hlt] using
              hs.honestSent_deliv hlt (by simpa [Nat.ne_of_lt hlt] using hch) (j := j))
          (fun heq => by
            subst heq
            obtain ⟨_, hpC, hpout⟩ := hs.honestSent_cur hch
            simpa [mem_honestOutboxChains_iff] using Or.inl ⟨_, hpC, hpout⟩)
        honestSent_above := fun _ hr => hs.honestSent_above (Nat.lt_trans (Nat.lt_succ_self _) hr) }
    · dsimp only
      exact hs

/-- Simplifying `syncSigEventGame` against the dummy adversary collapses `execMachine` directly to
running `Z` against `corruptRouter C ((fsyncSigMonitor ...).toProtocol κ C)`. -/
theorem syncSigEventGame_dummyAdversary {n : ℕ} {M : Type} [DecidableEq M]
    (sender : Fin n) (rounds : ℕ) (ev : SyncSigSecurityEvent)
    (C : Finset (Fin n)) (z : List Bool)
    (Z : Environment n (SyncSigIn n M) (SyncSigOut n M)
      (RoutedNetQ n (SyncSigIn n M) (SyncSigBackQ n M))
      (RoutedNetR (SyncSigOut n M) (SyncSigBackR n M))) (κ : ℕ) :
    syncSigEventGame sender rounds ev (dummyAdversary n _ _) C z Z κ =
      (Machine.closeEval
        ((corruptRouter C ((fsyncSigMonitor n sender rounds M).toProtocol κ C)).runFrom
          (Z κ z) { sig := { corrupt := C } })).map
        fun res => res.2.event ev := by
  refine (eval_execMachine_dummyAdversary_runFrom (fsyncSigMonitor n sender rounds M).toProtocol κ C
    (Z κ z) (fun res => res.2.event ev)).trans ?_
  simp only [IdealFunctionality.toProtocol, fsyncSigMonitor, ProbComp.eval_pure, PMF.pure_bind]
  rfl

/-- Every monitored failure event under `fsyncSigMonitor` has exact distribution `PMF.pure false`
(assuming `sender ∉ C` for `.senderForgery`). -/
theorem syncSigEventGame_eq_pure_false {n : ℕ} {M : Type} [DecidableEq M] {AdvQ AdvR : Type}
    (sender : Fin n) (rounds : ℕ) (ev : SyncSigSecurityEvent)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    {C : Finset (Fin n)} (hev : ev = .senderForgery → sender ∉ C)
    (z : List Bool) (Z : Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR) (κ : ℕ) :
    syncSigEventGame sender rounds ev A C z Z κ = PMF.pure false :=
  execMachine_ideal_obs_eq_pure_false_of_inv (fsyncSigMonitor n sender rounds M) A κ C (Z κ z)
    (fun s => s.event ev) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (SyncSigMonitorInv sender rounds (decide (ev = .senderForgery)))
    (fun st₀ hst₀ => mem_support_execMachine_ideal_init_of_pure rfl hst₀ ▸
      ⟨Nat.zero_le _, fun hc => hev (of_decide_eq_true hc), fun _ _ => rfl,
        (fun _ _ _ h => absurd h (Nat.not_lt_zero _)), (fun _ _ _ h => by cases h),
        (fun _ _ h => by cases h), (fun _ _ _ h => by cases h), (fun _ h => by cases h),
        (fun _ _ _ h => absurd h (Nat.not_lt_zero _)), (fun _ _ => rfl),
        rfl, rfl, fun _ => rfl, rfl⟩)
    (fun i x _ => syncSigMonitorInv_onInput i x) (fun q _ => syncSigMonitorInv_onBackdoor q)
    fun _ hFinInv => by
      cases ev <;> first | exact hFinInv.invalid_false | exact hFinInv.missing_false |
        exact hFinInv.forged_false rfl | exact hFinInv.round_false

/-- **Concrete `0`-error valid-chain delivery of `fsyncSig`.** Every chain delivered to a party via
`readInbox` satisfies `SyncSigChain.isValid` for its round, across arbitrary `A`, `C`, `z`, `Z`,
`Resource`, and `Within`. -/
theorem fsyncSig_validChain_succWithin {n : ℕ} {M : Type} [DecidableEq M] {AdvQ AdvR : Type}
    {Resource : Type*} (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Within : ℕ → Resource → Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR → Prop) :
    Game.SuccWithin (syncSigEventGame sender rounds .invalidChain A C z) Within
      (fun _ _ => 0) :=
  Game.succWithin_zero_of_eq_pure_false fun κ _ Z _ =>
    syncSigEventGame_eq_pure_false sender rounds .invalidChain A (fun h => by cases h) z Z κ

/-- **Concrete `0`-error threshold honest-signer authenticity of `fsyncSig`.** Every delivered chain
with length exceeding `C.card` carries at least one authentic signature from an honest `p ∉ C`,
across arbitrary `A`, `C`, `z`, `Z`, `Resource`, and `Within`. -/
theorem fsyncSig_honestSigner_succWithin {n : ℕ} {M : Type} [DecidableEq M] {AdvQ AdvR : Type}
    {Resource : Type*} (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Within : ℕ → Resource → Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR → Prop) :
    Game.SuccWithin (syncSigEventGame sender rounds .missingHonestSigner A C z) Within
      (fun _ _ => 0) :=
  Game.succWithin_zero_of_eq_pure_false fun κ _ Z _ =>
    syncSigEventGame_eq_pure_false sender rounds .missingHonestSigner A (fun h => by cases h) z Z κ

/-- **Concrete `0`-error sender unforgeability of `fsyncSig`.** Whenever `sender ∉ C`, no party ever
receives a chain carrying a message that `sender` did not authentically sign, across arbitrary `A`,
`z`, `Z`, `Resource`, and `Within`. -/
theorem fsyncSig_unforgeable_succWithin {n : ℕ} {M : Type} [DecidableEq M] {AdvQ AdvR : Type}
    {Resource : Type*} (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    {C : Finset (Fin n)} (hs : sender ∉ C) (z : List Bool)
    (Within : ℕ → Resource → Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR → Prop) :
    Game.SuccWithin (syncSigEventGame sender rounds .senderForgery A C z) Within
      (fun _ _ => 0) :=
  Game.succWithin_zero_of_eq_pure_false fun κ _ Z _ =>
    syncSigEventGame_eq_pure_false sender rounds .senderForgery A (fun _ => hs) z Z κ

/-- **Concrete `0`-error round and inbox consistency of `fsyncSig`.** Round indices remain bounded
by `rounds`, round-`0` inboxes stay empty, repeated `readInbox` calls in the same round agree, and
every valid chain sent by an honest party in round `r` is delivered in `readInbox` at round `r + 1`,
across arbitrary `A`, `C`, `z`, `Z`, `Resource`, and `Within`. -/
theorem fsyncSig_roundConsistent_succWithin {n : ℕ} {M : Type} [DecidableEq M] {AdvQ AdvR : Type}
    {Resource : Type*} (sender : Fin n) (rounds : ℕ)
    (A : ExecAdversary n (SyncSigIn n M) (SyncSigOut n M)
      (SyncSigBackQ n M) (SyncSigBackR n M) AdvQ AdvR)
    (C : Finset (Fin n)) (z : List Bool)
    (Within : ℕ → Resource → Environment n (SyncSigIn n M) (SyncSigOut n M) AdvQ AdvR → Prop) :
    Game.SuccWithin (syncSigEventGame sender rounds .roundInconsistency A C z) Within
      (fun _ _ => 0) :=
  Game.succWithin_zero_of_eq_pure_false fun κ _ Z _ =>
    syncSigEventGame_eq_pure_false sender rounds .roundInconsistency A (fun h => by cases h) z Z κ

end Cslib.Crypto.Protocols.UC
