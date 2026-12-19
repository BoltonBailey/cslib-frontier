/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Execution
public import CslibFrontier.Crypto.Protocols.UC.Functionality.SubmitLatch

/-!
# Ideal `n`-party single-sender broadcast functionality `fbc`

This module defines the `n`-party single-sender ideal broadcast functionality `fbc` for the
call-bounded static-corruption UC execution model of
`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, together with its agreement, validity, and
zero-call-budget theorems. (Unrelated to `CslibFrontier/Crypto/Protocols/MPC/Broadcast.lean`,
which is an honest-layer all-to-all combinator for non-UC MPC protocols.)

## Functionality box (textbook style)

```text
+--------------------------------------------------------------------------------+
| Ideal Functionality fbc (n : N) (sender : Fin n) (M : Type)                    |
| Parties: i : Fin n (sender : Fin n). Captures senderCorrupt := (sender in C).  |
| State:   senderCorrupt, submitted := none, outcome := none, delivered := {}.   |
+--------------------------------------------------------------------------------+
| Party i -- BroadcastInput.broadcast m / poll:                                  |
|   broadcast m: if i = sender && submitted = none && outcome = none,            |
|                set submitted := some m; else no-op.  Return none.              |
|   poll:        if i in delivered, return outcome.map .delivered; else none.    |
| Backdoor -- BroadcastBackQ.poll / finalize / corruptBroadcast m / deliver i:   |
|   poll:               return .status submitted outcome delivered.              |
|   finalize:           if !senderCorrupt && outcome = none and                  |
|                       submitted = some m, set outcome := some (some m).        |
|                       Return .ack.  (Cannot pre-empt honest sender.)           |
|   corruptBroadcast m: if senderCorrupt && outcome = none,                      |
|                       set outcome := some m; return .ack.  (m : Option M.)     |
|   deliver i:          if outcome is some _, insert i into delivered.           |
|                       Return .ack.                                             |
+--------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model-specific mechanics (pull vs. textbook push)

* *Pull interface and non-consuming polling.* Party `sender : Fin n` submits `m : M` via
  `BroadcastInput.broadcast m` (write-once before `outcome` latches), and any party `i : Fin n`
  polls non-consumingly via `BroadcastInput.poll`, receiving `BroadcastOutput.delivered (m : Option
  M)` (`some m` for a broadcast value, `none` for agreed fallback on corrupt equivocation or
  silence) once `i ∈ s.delivered`. The adversary pulls `(submitted, outcome, delivered)` via
  `BroadcastBackQ.poll`.
* *Static sender corruption captured at `init`.* `fbc` records `senderCorrupt := decide (sender
  ∈ C)` at initialization:
  * If `sender ∉ C`, only `BroadcastBackQ.finalize` can latch `outcome`, and only after
    `s.submitted = some m` (`outcome := some (some m)`), so the adversary cannot pre-empt an honest
    sender to force fallback `none`.
  * If `sender ∈ C`, `BroadcastBackQ.finalize` is a no-op and `BroadcastBackQ.corruptBroadcast m`
    latches the single common `outcome := some m` (for any `m : Option M`, allowing `none`
    fallback), even though the corrupt sender may also write `submitted` via `corruptRouter C`.
* *Immutable single outcome & no built-in liveness.* Once latched, `outcome` never changes, giving
  unconditional agreement (`fbc_agreement`) and honest-sender validity (`fbc_validity_of_init`,
  `fbc_validity`) across all `C`. Delivery via `BroadcastBackQ.deliver i` is adversary-scheduled
  with no built-in liveness; a realizing protocol supplies a separate honest-completeness witness.

## How to audit this file

See `manual/workflows/uc-tcb-audit.md` for the full UC TCB checklist. The security meaning of any
theorem mentioning `fbc` depends on `BroadcastInput`, `BroadcastOutput`, `BroadcastBackQ`,
`BroadcastBackR`, `BroadcastState`, `BroadcastState.onInput`, `BroadcastState.onBackdoor`, and
`fbc` below, together with any realizing theorem's `Profile` and companion completeness guarantee.

## Main definitions

* `Cslib.Crypto.Protocols.UC.BroadcastInput`, `Cslib.Crypto.Protocols.UC.BroadcastOutput`,
  `Cslib.Crypto.Protocols.UC.BroadcastBackQ`, `Cslib.Crypto.Protocols.UC.BroadcastBackR`: party
  and backdoor ports of `fbc`.
* `Cslib.Crypto.Protocols.UC.BroadcastState`: private state of `fbc`, with pure step functions
  `BroadcastState.onInput` and `BroadcastState.onBackdoor`.
* `Cslib.Crypto.Protocols.UC.fbc`: the `n`-party single-sender ideal broadcast functionality.

## Main results

* `Cslib.Crypto.Protocols.UC.fbc_polyBounded`: `fbc` has polynomial call budget `0`.
* `Cslib.Crypto.Protocols.UC.fbc_agreement`: in any execution of `corruptRouter C (fbc ...)`
  (for any static corruption set `C`, including `sender ∈ C`), any two parties that receive a
  broadcast output receive the exact same `BroadcastOutput M`.
* `Cslib.Crypto.Protocols.UC.fbc_validity_of_init`, `Cslib.Crypto.Protocols.UC.fbc_validity`:
  when `sender ∉ C`, every output delivered from the initial state is `.delivered (some m)` for
  the sender's recorded input `m`, and after `sender` submits `m` every delivered output is
  `.delivered (some m)`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and ideal
  functionalities.
* [D. Dolev, H. R. Strong, *Authenticated Algorithms for Byzantine Agreement*][DolevStrong1983]:
  §1–§2 (pp. 656–659), single-sender Byzantine broadcast specification.
* [L. Lamport, R. Shostak, M. Pease, *The Byzantine Generals Problem*][LamportShostakPease1982]:
  agreement and validity for single-sender broadcast.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Interface and state -/

/-- Party inputs to `fbc`: `sender` submits a payload with `broadcast m`, and any party polls for
its delivered broadcast outcome with `poll`. -/
inductive BroadcastInput (M : Type) : Type
  | broadcast (m : M)
  | poll
  deriving DecidableEq, Repr

/-- Party outputs of `fbc`: `delivered (some m)` is the agreed broadcast message `m`, and
`delivered none` is the agreed fallback outcome (corrupted-sender equivocation or silence). -/
inductive BroadcastOutput (M : Type) : Type
  | delivered (m : Option M)
  deriving DecidableEq, Repr

/-- Backdoor queries of `fbc`: inspect status (`poll`), latch an honest sender's submitted message
(`finalize`), latch the common outcome for a corrupted sender (`corruptBroadcast m`), or deliver
the latched outcome to party `i` (`deliver i`). -/
inductive BroadcastBackQ (n : ℕ) (M : Type) : Type
  | poll
  | finalize
  | corruptBroadcast (m : Option M)
  | deliver (i : Fin n)
  deriving DecidableEq, Repr

/-- Backdoor replies of `fbc`: status snapshot or acknowledgement. -/
inductive BroadcastBackR (n : ℕ) (M : Type) : Type
  | status (submitted : Option M) (outcome : Option (Option M)) (delivered : Finset (Fin n))
  | ack
  deriving DecidableEq

/-- Private state of `fbc n sender M`. -/
structure BroadcastState (n : ℕ) (M : Type) : Type where
  /-- Whether `sender` belongs to the static corruption set `C`. -/
  senderCorrupt : Bool
  /-- First message submitted by `sender` while `outcome` is still `none`. -/
  submitted : Option M := none
  /-- The single immutable broadcast outcome once determined (`none` while pending). -/
  outcome : Option (Option M) := none
  /-- Parties whose output has been released via `BroadcastBackQ.deliver`. -/
  delivered : Finset (Fin n) := ∅
  deriving DecidableEq

/-! ### Pure transitions and ideal functionality -/

/-- Pure party-port transition of `fbc n sender M`. Only `sender` can latch `submitted` (while
`submitted` and `outcome` are both `none`), and `poll` returns the latched outcome once `i` is in
`delivered`. -/
def BroadcastState.onInput {n : ℕ} {M : Type} (sender i : Fin n) (x : BroadcastInput M)
    (s : BroadcastState n M) : Option (BroadcastOutput M) × BroadcastState n M :=
  match x with
  | .broadcast m =>
    if i = sender ∧ s.submitted.isNone ∧ s.outcome.isNone then
      (none, { s with submitted := some m })
    else (none, s)
  | .poll =>
    if i ∈ s.delivered then (s.outcome.map .delivered, s) else (none, s)

/-- Pure backdoor transition of `fbc n sender M`. With an honest sender, `finalize` latches
`some (some m)` only once `s.submitted = some m` (no pre-emption). -/
def BroadcastState.onBackdoor {n : ℕ} {M : Type} (q : BroadcastBackQ n M)
    (s : BroadcastState n M) : BroadcastBackR n M × BroadcastState n M :=
  match q with
  | .poll => (.status s.submitted s.outcome s.delivered, s)
  | .finalize =>
    match s.submitted with
    | some m =>
      if !s.senderCorrupt ∧ s.outcome.isNone then
        (.ack, { s with outcome := some (some m) })
      else (.ack, s)
    | none => (.ack, s)
  | .corruptBroadcast m =>
    if s.senderCorrupt ∧ s.outcome.isNone then
      (.ack, { s with outcome := some m })
    else (.ack, s)
  | .deliver i =>
    if s.outcome.isSome then
      (.ack, { s with delivered := insert i s.delivered })
    else (.ack, s)

/-- The `n`-party single-sender ideal broadcast functionality `fbc n sender M` for the
static-corruption pull-based UC model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`). -/
def fbc (n : ℕ) (sender : Fin n) (M : Type) :
    IdealFunctionality n (BroadcastInput M) (BroadcastOutput M)
      (BroadcastBackQ n M) (BroadcastBackR n M) where
  State := BroadcastState n M
  init _ C := pure { senderCorrupt := decide (sender ∈ C) }
  onInput i x s := pure (s.onInput sender i x)
  onBackdoor q s := pure (s.onBackdoor q)

end Cslib.Crypto.Protocols.UC

end

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Call budgets -/

private theorem fbc_isBounded (n : ℕ) (sender : Fin n) (M : Type) (κ : ℕ) (C : Finset (Fin n)) :
    ((fbc n sender M).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `fbc` has polynomial call budget `0`. -/
theorem fbc_polyBounded (n : ℕ) (sender : Fin n) (M : Type) :
    (fbc n sender M).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  exact fbc_isBounded n sender M κ C

/-! ### Monotonicity, agreement, and validity -/

/-- Environment/adversary program calling the routed interface of `fbc`. -/
abbrev BroadcastProg (n : ℕ) (M α : Type) : Type :=
  ProbOracleComp
    (protocolSpec n (BroadcastInput M) (BroadcastOutput M)
      (RoutedNetQ n (BroadcastInput M) (BroadcastBackQ n M))
      (RoutedNetR (BroadcastOutput M) (BroadcastBackR n M))) α

/-- Reflexive, transitive per-activation invariant of `fbc`: `senderCorrupt` is constant,
`submitted` and `outcome` are write-once, and with an honest sender any latched outcome equals
`some m` for the recorded `submitted = some m`. -/
abbrev BroadcastStepRel {n : ℕ} {M : Type} :
    BroadcastState n M → BroadcastState n M → Prop :=
  SubmitLatchRel (fun s => s.senderCorrupt = false)
    BroadcastState.submitted BroadcastState.outcome

/-- Every party input to `fbc` preserves `BroadcastStepRel`. -/
theorem broadcastStepRel_onInput {n : ℕ} {M : Type} (sender i : Fin n)
    (x : BroadcastInput M) (s : BroadcastState n M) :
    BroadcastStepRel s (s.onInput sender i x).2 := by
  cases x with
  | broadcast m =>
    dsimp only [BroadcastState.onInput]
    split_ifs with h
    · exact SubmitLatchRel.submit Iff.rfl h.2.1 rfl
    · exact SubmitLatchRel.refl _ _ _ _
  | poll =>
    dsimp only [BroadcastState.onInput]
    split_ifs <;> exact SubmitLatchRel.refl _ _ _ _

/-- Every backdoor query to `fbc` preserves `BroadcastStepRel`. -/
theorem broadcastStepRel_onBackdoor {n : ℕ} {M : Type} (q : BroadcastBackQ n M)
    (s : BroadcastState n M) : BroadcastStepRel s (s.onBackdoor q).2 := by
  cases q with
  | poll => exact SubmitLatchRel.refl _ _ _ _
  | finalize =>
    dsimp only [BroadcastState.onBackdoor]
    cases hsub : s.submitted with
    | none => exact SubmitLatchRel.refl _ _ _ _
    | some m =>
      split_ifs with h
      · exact SubmitLatchRel.finalize Iff.rfl hsub h.2 hsub.symm rfl
      · exact SubmitLatchRel.refl _ _ _ _
  | corruptBroadcast m =>
    dsimp only [BroadcastState.onBackdoor]
    split_ifs with h
    · exact SubmitLatchRel.corruptLatch Iff.rfl (fun hc => by rw [hc] at h; cases h.1) h.2 rfl
    · exact SubmitLatchRel.refl _ _ _ _
  | deliver i =>
    dsimp only [BroadcastState.onBackdoor]
    split_ifs
    · exact SubmitLatchRel.of_eq Iff.rfl rfl rfl
    · exact SubmitLatchRel.refl _ _ _ _

private theorem broadcastStepRel_runFrom {n : ℕ} {M α : Type} (sender : Fin n) (κ : ℕ)
    (C : Finset (Fin n)) (prog : BroadcastProg n M α) (s : BroadcastState n M)
    {x : α × BroadcastState n M}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fbc n sender M).toProtocol κ C)).runFrom prog s)).support) :
    BroadcastStepRel s x.2 := by
  refine corruptRouter_invariant_of_mem_support_runFrom C ((fbc n sender M).toProtocol κ C)
    BroadcastStepRel (SubmitLatchRel.refl _ _ _) (fun hab hbc => SubmitLatchRel.trans hab hbc)
    ?_ prog s hx
  rintro (⟨i, x'⟩ | bq) s' r hr <;> rw [Machine.mem_support_closeEval_pure.mp hr]
  · exact broadcastStepRel_onInput sender i x' s'
  · exact broadcastStepRel_onBackdoor bq s'

/-- A `poll` call that returns `some out` guarantees `s.outcome = some v` with
`out = .delivered v`. -/
theorem outcome_of_poll_eq_some {n : ℕ} {M : Type} {sender i : Fin n}
    {s : BroadcastState n M} {out : BroadcastOutput M}
    (h : (s.onInput sender i .poll).1 = some out) :
    ∃ v, s.outcome = some v ∧ out = .delivered v := by
  dsimp only [BroadcastState.onInput] at h
  split_ifs at h with hmem
  · cases hout : s.outcome with
    | none => rw [hout] at h; cases h
    | some v => rw [hout] at h; exact ⟨v, rfl, Option.some.inj h.symm⟩

/-- **Agreement of `fbc`:** for every static corruption set `C : Finset (Fin n)` (including
`sender ∈ C`), if party `i` receives `some out₁` on `poll` at state `s₁` and party `j` receives
`some out₂` on `poll` at any state `s₂` reachable from `s₁` via `corruptRouter C (fbc ...)`, then
`out₁ = out₂`. -/
theorem fbc_agreement {n : ℕ} {M α : Type} (sender : Fin n) (κ : ℕ) (C : Finset (Fin n))
    (prog : BroadcastProg n M α) {s₁ : BroadcastState n M} {x : α × BroadcastState n M}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fbc n sender M).toProtocol κ C)).runFrom prog s₁)).support)
    {i j : Fin n} {out₁ out₂ : BroadcastOutput M}
    (h₁ : (s₁.onInput sender i .poll).1 = some out₁)
    (h₂ : (x.2.onInput sender j .poll).1 = some out₂) :
    out₁ = out₂ := by
  have hrel := broadcastStepRel_runFrom sender κ C prog s₁ hx
  obtain ⟨v₁, hv₁, rfl⟩ := outcome_of_poll_eq_some h₁
  obtain ⟨v₂, hv₂, rfl⟩ := outcome_of_poll_eq_some h₂
  rw [Option.some.inj ((hrel.outcome_mono v₁ hv₁).symm.trans hv₂)]

/-- **Unconditional honest-sender validity from initialization:** when `sender ∉ C`, starting from
the initial state `{ senderCorrupt := decide (sender ∈ C) }` of `fbc`, every output `some out`
delivered to any party `i` along any run `prog` equals `.delivered (some m)` for the sender's
recorded submission `x.2.submitted = some m` (the adversary cannot pre-empt an honest sender to
force `.delivered none`). -/
theorem fbc_validity_of_init {n : ℕ} {M α : Type} (sender : Fin n) (κ : ℕ) (C : Finset (Fin n))
    (hs : sender ∉ C) (prog : BroadcastProg n M α) {x : α × BroadcastState n M}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fbc n sender M).toProtocol κ C)).runFrom prog
        { senderCorrupt := decide (sender ∈ C) })).support)
    {i : Fin n} {out : BroadcastOutput M}
    (hpoll : (x.2.onInput sender i .poll).1 = some out) :
    ∃ m, x.2.submitted = some m ∧ out = .delivered (some m) := by
  have hrel := broadcastStepRel_runFrom sender κ C prog { senderCorrupt := decide (sender ∈ C) } hx
  obtain ⟨v, hv, rfl⟩ := outcome_of_poll_eq_some hpoll
  obtain ⟨m, hsub, rfl⟩ := hrel.honest_outcome_of_none (decide_eq_false hs) rfl hv
  exact ⟨m, hsub, rfl⟩

/-- **Honest-sender validity after submission:** when `sender ∉ C`, if `sender` submits `m`
starting from the initial state `{ senderCorrupt := decide (sender ∈ C) }` (reaching `s₁`), then
every party `i` receiving an output `some out` along any subsequent run `prog` receives
`.delivered (some m)`. -/
theorem fbc_validity {n : ℕ} {M α : Type} (sender : Fin n) (κ : ℕ) (C : Finset (Fin n))
    (hs : sender ∉ C) (m : M) (prog : BroadcastProg n M α) {x : α × BroadcastState n M}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fbc n sender M).toProtocol κ C)).runFrom prog
        (({ senderCorrupt := decide (sender ∈ C) } : BroadcastState n M).onInput
          sender sender (.broadcast m)).2)).support)
    {i : Fin n} {out : BroadcastOutput M}
    (hpoll : (x.2.onInput sender i .poll).1 = some out) :
    out = .delivered (some m) := by
  have hrel := broadcastStepRel_runFrom sender κ C prog _ hx
  obtain ⟨v, hv, rfl⟩ := outcome_of_poll_eq_some hpoll
  have hstate : (({ senderCorrupt := decide (sender ∈ C) } : BroadcastState n M).onInput
      sender sender (.broadcast m)).2 =
      { senderCorrupt := decide (sender ∈ C), submitted := some m } := by
    simp [BroadcastState.onInput]
  rw [(hrel.honest_outcome_eq_of_submitted
    (by rw [hstate, decide_eq_false hs]) (by rw [hstate]) (by rw [hstate]) hv).2]

/-- Party inputs to `fbc` leave `BroadcastState.outcome` unchanged. -/
theorem BroadcastState.onInput_outcome_eq {n : ℕ} {M : Type} (sender i : Fin n)
    (x : BroadcastInput M) (s : BroadcastState n M) :
    (s.onInput sender i x).2.outcome = s.outcome := by
  cases x <;> simp only [BroadcastState.onInput] <;> split_ifs <;> rfl

/-- Party inputs from any party `i ≠ sender` leave `BroadcastState.submitted` unchanged. -/
theorem BroadcastState.onInput_submitted_of_ne {n : ℕ} {M : Type} {sender i : Fin n}
    (hne : i ≠ sender) (x : BroadcastInput M) (s : BroadcastState n M) :
    (s.onInput sender i x).2.submitted = s.submitted := by
  cases x with
  | broadcast _ => simp [BroadcastState.onInput, hne]
  | poll => simp only [BroadcastState.onInput]; split_ifs <;> rfl

/-- Backdoor queries to `fbc` leave `BroadcastState.submitted` unchanged. -/
theorem BroadcastState.onBackdoor_submitted_eq {n : ℕ} {M : Type} (q : BroadcastBackQ n M)
    (s : BroadcastState n M) : (s.onBackdoor q).2.submitted = s.submitted := by
  cases q with
  | finalize =>
    cases hsub : s.submitted with
    | none => simp [BroadcastState.onBackdoor, hsub]
    | some _ => simp only [BroadcastState.onBackdoor, hsub]; split_ifs <;> simp [hsub]
  | poll => rfl
  | corruptBroadcast _ | deliver _ =>
    dsimp [BroadcastState.onBackdoor]; split_ifs <;> rfl

/-- Backdoor queries to `fbc` leave `BroadcastState.senderCorrupt` unchanged. -/
theorem BroadcastState.onBackdoor_senderCorrupt_eq {n : ℕ} {M : Type} (q : BroadcastBackQ n M)
    (s : BroadcastState n M) : (s.onBackdoor q).2.senderCorrupt = s.senderCorrupt := by
  have h := (broadcastStepRel_onBackdoor q s).honest_iff
  cases hs : s.senderCorrupt <;> cases h' : (s.onBackdoor q).2.senderCorrupt <;> simp_all

end Cslib.Crypto.Protocols.UC
