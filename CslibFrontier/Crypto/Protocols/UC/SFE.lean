/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer

/-!
# Ideal UC Secure Function Evaluation with Abort

This module defines the `n`-party ideal functionality `fsfe` for secure function evaluation (SFE)
with abort of a deterministic function `f : (Fin n → In) → (Fin n → Out)` in this library's
call-bounded, static-corruption, pull-only UC execution model
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, based on the UC execution and emulation
framework of [Canetti2020], Section 4). The functionality adapts $\mathcal{F}_{\mathrm{sfe}}$ of
[BonehShoup2023] (v0.6, §23.5.3, printed pp. 1043–1044; with $\mathcal{F}_{\mathrm{ot}}$ in §23.5.7,
printed p. 1056, as its two-party special case) to `UC.IdealFunctionality`.

## Model and scope

* **Parties and inputs:** Each party `i : Fin n` submits its input `x i : In` once via
  `SFEInput.input (x i)` (write-once immutable) and polls for its output via `SFEInput.query`.
* **Delayed output and explicit selective abort:** Outputs wait until all `n` parties have
  submitted inputs (`SFEState.allSubmitted = true`) and the adversary issues `SFEBackdoor.deliver i`
  (provided no abort has occurred yet), after which party `i` observes `some (.output (f x i))`.
  Issuing `SFEBackdoor.abort` sets `aborted := true`: any party whose output was already delivered
  retains `some (.output (f x i))`, while undelivered parties observe `some .aborted` and
  subsequent `deliver` calls have no effect.
* **Deliberate model choices relative to [BonehShoup2023]:** In [BonehShoup2023] (v0.6, §23.5.3,
  printed pp. 1043–1044), $\mathcal{F}_{\mathrm{sfe}}$ is defined with per-wire recipient lists and
  **silent abort via withheld output delivery** (`none`, with no `.abort` backdoor command or
  `.aborted` token). Here we make two deliberate simplifications/conventions:
  1. explicit `SFEBackdoor.abort` commands yielding `some .aborted` for undelivered parties (the
     synchronous SFE-with-abort convention needed for #1212), and
  2. homogeneous per-party input/output types `f : (Fin n → In) → (Fin n → Out)` rather than
     per-wire recipient lists.
* **Minimal status leakage:** Polling `SFEBackdoor.query` returns `SFEBackdoorReply.status st` where
  `st : SFEStatus n` exposes only arrival, delivery, and abort Boolean flags, never honest inputs
  or other parties' outputs.
* **Call-bounded pull model:** As throughout `CslibFrontier/Crypto/Protocols/UC/Execution.lean`,
  activations are pull-based and `PolyBounded` / `IsBounded` count oracle calls and private coins
  only, not PPT interactive Turing machine running time.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SFEInput`, `Cslib.Crypto.Protocols.UC.SFEOutput`,
  `Cslib.Crypto.Protocols.UC.SFEStatus`, `Cslib.Crypto.Protocols.UC.SFEBackdoor`,
  `Cslib.Crypto.Protocols.UC.SFEBackdoorReply`, `Cslib.Crypto.Protocols.UC.SFEState`: named
  request, reply, status, backdoor, and state records for `n`-party SFE with abort.
* `Cslib.Crypto.Protocols.UC.fsfe`: the `n`-party ideal SFE functionality
  $\mathcal{F}_{\mathrm{SFE}}$ for a deterministic function `f : (Fin n → In) → (Fin n → Out)`.
* `Cslib.Crypto.Protocols.UC.SFECorruptEquiv`, `Cslib.Crypto.Protocols.UC.SFEPreOutputEquiv`:
  corrupted-party and backdoor equivalence relations for honest-input privacy.
* `Cslib.Crypto.Protocols.UC.otEvalFn`, `Cslib.Crypto.Protocols.UC.otSFE`,
  `Cslib.Crypto.Protocols.UC.otInSFEHybrid`, `Cslib.Crypto.Protocols.UC.OTInSFESimState`,
  `Cslib.Crypto.Protocols.UC.otInSFESim`: concrete 2-party `fsfe` instantiation of 1-out-of-2 OT,
  its role-typed hybrid wrapper, and its 2-call-per-activation simulator against `fot`.

## Main results

* `Cslib.Crypto.Protocols.UC.fsfe_isBounded`, `Cslib.Crypto.Protocols.UC.fsfe_polyBounded`,
  `Cslib.Crypto.Protocols.UC.fsfe_multiSession_polyBounded`: zero-call budget bounds for `fsfe` and
  its multi-session extension `(fsfe f).multiSession SSID`.
* `Cslib.Crypto.Protocols.UC.SFEState.monotone_of_mem_support_runFrom`: write-once input lock and
  delivery/abort monotonicity across arbitrary multi-step interactions.
* `Cslib.Crypto.Protocols.UC.eval_exec_honestSFEEnv`,
  `Cslib.Crypto.Protocols.UC.eval_exec_abortSFEEnv`: honest evaluation agreement (`f x i`) and
  abort behavior.
* `Cslib.Crypto.Protocols.UC.eval_runFrom_fsfe_corrupt_preAllSubmitted_eq`,
  `Cslib.Crypto.Protocols.UC.eval_runFrom_fsfe_corrupt_preDeliver_eq`,
  `Cslib.Crypto.Protocols.UC.eval_runFrom_fsfe_corrupt_eq`,
  `Cslib.Crypto.Protocols.UC.eval_runFrom_fsfe_corrupt_inputs_eq`: **honest-input privacy** before
  all inputs arrive, before corrupted-party delivery, and post-output when `f x i = f x' i` for
  all `i ∈ C`.
* `Cslib.Crypto.Protocols.UC.otInSFEHybrid_polyBounded`,
  `Cslib.Crypto.Protocols.UC.otInSFESim_polyBounded`,
  `Cslib.Crypto.Protocols.UC.exec_compose_otInSFEHybrid_eq`,
  `Cslib.Crypto.Protocols.UC.realizes_fot_of_otInSFEHybrid`,
  `Cslib.Crypto.Protocols.UC.realizes_fot_of_realizes_otSFE`: zero-error UC realization of `fot M`
  by `compose (otInSFEHybrid M) (otSFE M).toProtocol` for every `M` and `C`, and its modular
  composition corollary for any protocol realizing `otSFE M`.
* `Cslib.Crypto.Protocols.UC.otSFE_sender_abort_differs_from_fot`,
  `Cslib.Crypto.Protocols.UC.otSFE_selective_deliver_zero`: direct interface differences between
  bare `otSFE` and `fot`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044) for $\mathcal{F}_{\mathrm{sfe}}$ (with per-wire recipient lists and
  silent abort via withheld output delivery `none`) and §23.5.7 (printed p. 1056) for
  $\mathcal{F}_{\mathrm{ot}}$ as its two-party special case.
* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: the UC execution and
  emulation framework (not the definition of `fsfe` itself).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial
open scoped NNReal ENNReal

/-! ### Request, reply, status, backdoor, and state types -/

/-- Party-port inputs for `fsfe`: each party `i` submits its input once via `input val` and polls
for its output via `query`. -/
inductive SFEInput (In : Type) : Type
  | input (val : In)
  | query
  deriving DecidableEq, Repr

/-- Party-port outputs for `fsfe`: either the party's computed output `output val` or `aborted`. -/
inductive SFEOutput (Out : Type) : Type
  | output (val : Out)
  | aborted
  deriving DecidableEq, Repr

/-- Non-leaking status flags exposed on the backdoor of `fsfe`: per-party input arrival flags,
per-party output delivery flags, and the global abort flag. -/
structure SFEStatus (n : ℕ) : Type where
  /-- Whether party `i` has submitted its input. -/
  submitted : Fin n → Bool
  /-- Whether party `i`'s output has been released. -/
  delivered : Fin n → Bool
  /-- Whether the computation has been aborted. -/
  aborted : Bool

/-- Backdoor queries of `fsfe`: `query` reads `SFEStatus n`, `deliver party` releases output to
`party` once all inputs are present and no abort occurred, and `abort` sets the abort flag. -/
inductive SFEBackdoor (n : ℕ) : Type
  | query
  | deliver (party : Fin n)
  | abort
  deriving DecidableEq, Repr

/-- Backdoor replies of `fsfe`: either status flags or an acknowledgement. -/
inductive SFEBackdoorReply (n : ℕ) : Type
  | status (st : SFEStatus n)
  | ack

/-- Internal state of `fsfe`. -/
structure SFEState (n : ℕ) (In : Type) : Type where
  /-- Per-party submitted inputs, write-once. -/
  inputs : Fin n → Option In := fun _ => none
  /-- Per-party output delivery flags. -/
  delivered : Fin n → Bool := fun _ => false
  /-- Whether the adversary has aborted the evaluation. -/
  aborted : Bool := false

/-- Whether every party `i : Fin n` has submitted an input. -/
@[expose] def SFEState.allSubmitted {n : ℕ} {In : Type} (s : SFEState n In) : Bool :=
  decide (∀ i : Fin n, (s.inputs i).isSome)

/-- Extract the public `SFEStatus n` flags from `SFEState n In`. -/
@[expose] def SFEState.status {n : ℕ} {In : Type} (s : SFEState n In) : SFEStatus n where
  submitted i := (s.inputs i).isSome
  delivered := s.delivered
  aborted := s.aborted

/-- Evaluate `f` when all `n` parties have submitted inputs, returning `none` otherwise. -/
@[expose] def SFEState.eval? {n : ℕ} {In Out : Type}
    (f : (Fin n → In) → (Fin n → Out)) (s : SFEState n In) : Option (Fin n → Out) :=
  if h : ∀ i : Fin n, (s.inputs i).isSome then
    some (f fun i => (s.inputs i).get (h i))
  else
    none

/-- Party `i`'s observable output in state `s` on `SFEInput.query`. Delivered outputs persist even
if a selective `abort` occurs later; undelivered parties observe `some .aborted` after an abort. -/
@[expose] def SFEState.partyOutput {n : ℕ} {In Out : Type}
    (f : (Fin n → In) → (Fin n → Out)) (s : SFEState n In) (i : Fin n) :
    Option (SFEOutput Out) :=
  if s.delivered i then
    (s.eval? f).map fun y => .output (y i)
  else if s.aborted then
    some .aborted
  else
    none

/-- Monotonicity relation between states `s` and `s'` across activations of `fsfe`: every
submitted input is write-once immutable, and `delivered` and `aborted` are sticky. -/
structure SFEState.Monotone {n : ℕ} {In : Type} (s s' : SFEState n In) : Prop where
  /-- Once set, party `i`'s input cannot change. -/
  inputs_lock : ∀ i v, s.inputs i = some v → s'.inputs i = some v
  /-- Once delivered, party `i`'s output remains delivered. -/
  delivered_mono : ∀ i, s.delivered i = true → s'.delivered i = true
  /-- Once aborted, the session remains aborted. -/
  aborted_mono : s.aborted = true → s'.aborted = true

/-! ### Ideal `n`-party secure function evaluation with abort `fsfe` -/

/-- The ideal `n`-party secure function evaluation functionality with abort
$\mathcal{F}_{\mathrm{SFE}}$ adapting [BonehShoup2023] (v0.6, §23.5.3, printed pp. 1043–1044) for
a deterministic function `f : (Fin n → In) → (Fin n → Out)`:
- Each party `i : Fin n` submits `input val` once (subsequent inputs are ignored) and polls `query`
  to read its output once released (`some (.output (f x i))`), or `some .aborted` if aborted before
  its output was delivered.
- Backdoor `query` returns `SFEStatus n` (only arrival, delivery, and abort flags); `deliver i`
  releases party `i`'s output when all parties have submitted and no abort occurred; `abort` sets
  `aborted := true`.

Unlike [BonehShoup2023] (§23.5.3, pp. 1043–1044), which uses per-wire recipient lists and silent
abort via withheld output delivery (`none`), `fsfe` uses homogeneous per-party input/output types
and explicit `SFEBackdoor.abort` commands yielding `some .aborted` (the synchronous SFE-with-abort
convention needed for #1212). -/
@[expose] def fsfe {n : ℕ} {In Out : Type} (f : (Fin n → In) → (Fin n → Out)) :
    IdealFunctionality n (SFEInput In) (SFEOutput Out) (SFEBackdoor n) (SFEBackdoorReply n) where
  State := SFEState n In
  init _ _ := pure {}
  onInput i x s :=
    match x with
    | .input val =>
      if (s.inputs i).isNone then
        pure (none, { s with inputs := Function.update s.inputs i (some val) })
      else
        pure (none, s)
    | .query => pure (s.partyOutput f i, s)
  onBackdoor q s :=
    match q with
    | .query => pure (.status s.status, s)
    | .deliver i =>
      if s.allSubmitted && !s.aborted then
        pure (.ack, { s with delivered := Function.update s.delivered i true })
      else
        pure (.ack, s)
    | .abort => pure (.ack, { s with aborted := true })

/-! ### Call-budget bounds and multi-session compatibility -/

/-- `fsfe f` is deterministic and makes zero oracle calls per activation. -/
theorem fsfe_isBounded {n : ℕ} {In Out : Type} (f : (Fin n → In) → (Fin n → Out))
    (κ : ℕ) (C : Finset (Fin n)) : ((fsfe f).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | bq
  · cases x
    · by_cases hi : (s.inputs i).isNone <;>
        simp only [IdealFunctionality.toProtocol, fsfe, StateT.run, hi, ↓reduceIte,
          ProbOracleComp.sample_pure] <;>
        exact OracleComp.IsCostBounded.pure _ 0
    · simp only [IdealFunctionality.toProtocol, fsfe, StateT.run, ProbOracleComp.sample_pure]
      exact OracleComp.IsCostBounded.pure _ 0
  · cases bq
    · simp only [IdealFunctionality.toProtocol, fsfe, StateT.run, ProbOracleComp.sample_pure]
      exact OracleComp.IsCostBounded.pure _ 0
    · by_cases hd : (s.allSubmitted && !s.aborted) <;>
        simp only [IdealFunctionality.toProtocol, fsfe, StateT.run, hd, ↓reduceIte,
          ProbOracleComp.sample_pure] <;>
        exact OracleComp.IsCostBounded.pure _ 0
    · simp only [IdealFunctionality.toProtocol, fsfe, StateT.run, ProbOracleComp.sample_pure]
      exact OracleComp.IsCostBounded.pure _ 0

/-- `fsfe f` has polynomial call budget `0`. -/
theorem fsfe_polyBounded {n : ℕ} {In Out : Type} (f : (Fin n → In) → (Fin n → Out)) :
    (fsfe f).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  exact fsfe_isBounded f κ C

/-- The lazy multi-session extension `(fsfe f).multiSession SSID` has polynomial call budget `0`. -/
theorem fsfe_multiSession_polyBounded {n : ℕ} {In Out : Type}
    (f : (Fin n → In) → (Fin n → Out)) (SSID : Type) [DecidableEq SSID] :
    ((fsfe f).multiSession SSID).toProtocol.PolyBounded 0 :=
  IdealFunctionality.multiSession_polyBounded_of_zero SSID (fsfe_polyBounded f)

/-! ### State invariants and write-once input lock -/

theorem SFEState.Monotone.refl {n : ℕ} {In : Type} (s : SFEState n In) : SFEState.Monotone s s :=
  ⟨fun _ _ h => h, fun _ h => h, fun h => h⟩

theorem SFEState.Monotone.trans {n : ℕ} {In : Type} {a b c : SFEState n In}
    (hab : SFEState.Monotone a b) (hbc : SFEState.Monotone b c) : SFEState.Monotone a c where
  inputs_lock i v h := hbc.inputs_lock i v (hab.inputs_lock i v h)
  delivered_mono i h := hbc.delivered_mono i (hab.delivered_mono i h)
  aborted_mono h := hbc.aborted_mono (hab.aborted_mono h)

private theorem fsfe_single_step_monotone {n : ℕ} {In Out : Type}
    (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ) (C : Finset (Fin n))
    (q₀ : (Fin n × SFEInput In) ⊕ SFEBackdoor n) (s : SFEState n In)
    (r : protocolSpec n (SFEInput In) (SFEOutput Out) (SFEBackdoor n)
      (SFEBackdoorReply n) q₀ × SFEState n In)
    (hr : r ∈ (Machine.closeEval (((fsfe f).toProtocol κ C).handle q₀ |>.run s)).support) :
    SFEState.Monotone s r.2 := by
  rcases q₀ with ⟨i, x⟩ | bq
  · cases x with
    | input val =>
      dsimp only [IdealFunctionality.toProtocol, fsfe, StateT.run] at hr
      split_ifs at hr with hi
      · erw [ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr
        subst hr
        refine ⟨fun j v hj => ?_, fun _ h => h, fun h => h⟩
        by_cases hji : j = i
        · subst hji
          rw [hj] at hi
          cases hi
        · dsimp only
          rw [Function.update_of_ne hji]
          exact hj
      · erw [ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr
        subst hr; exact SFEState.Monotone.refl s
    | query =>
      dsimp only [IdealFunctionality.toProtocol, fsfe, StateT.run] at hr
      erw [ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr
      subst hr; exact SFEState.Monotone.refl s
  · cases bq with
    | query =>
      dsimp only [IdealFunctionality.toProtocol, fsfe, StateT.run] at hr
      erw [ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr
      subst hr; exact SFEState.Monotone.refl s
    | deliver i =>
      dsimp only [IdealFunctionality.toProtocol, fsfe, StateT.run] at hr
      split_ifs at hr with hd
      · erw [ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr
        subst hr
        refine ⟨fun _ _ h => h, fun j hj => ?_, fun h => h⟩
        by_cases hji : j = i
        · subst hji; simp [Function.update_self]
        · dsimp only; rw [Function.update_of_ne hji]; exact hj
      · erw [ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr
        subst hr; exact SFEState.Monotone.refl s
    | abort =>
      dsimp only [IdealFunctionality.toProtocol, fsfe, StateT.run] at hr
      erw [ProbOracleComp.sample_pure, Machine.closeEval_pure, PMF.mem_support_pure_iff] at hr
      subst hr
      exact ⟨fun _ _ h => h, fun _ h => h, fun _ => rfl⟩

/-- **Write-once input lock and delivery/abort monotonicity:** across any program run against
`corruptRouter C ((fsfe f).toProtocol κ C)`, every reachable final state satisfies
`SFEState.Monotone` relative to the starting state `s`. -/
theorem SFEState.monotone_of_mem_support_runFrom {n : ℕ} {In Out α : Type}
    (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ) (C : Finset (Fin n))
    (prog : ProbOracleComp
      (protocolSpec n (SFEInput In) (SFEOutput Out) (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
        (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) α)
    (s : SFEState n In) {x : α × SFEState n In}
    (hx : x ∈ (Machine.closeEval
      ((corruptRouter C ((fsfe f).toProtocol κ C)).runFrom prog s)).support) :
    SFEState.Monotone s x.2 :=
  corruptRouter_invariant_of_mem_support_runFrom C ((fsfe f).toProtocol κ C)
    SFEState.Monotone SFEState.Monotone.refl (fun hab hbc => hab.trans hbc)
    (fsfe_single_step_monotone f κ C) prog s hx

/-! ### Honest evaluation agreement and abort correctness -/

/-- Helper environment prefix submitting the first `k ≤ n` inputs of `x` to `fsfe`. -/
private def submitSFEPrefix {n : ℕ} {In Out AdvQ AdvR : Type} (x : Fin n → In) :
    (k : ℕ) → k ≤ n →
    ProbOracleComp (execSpec n (SFEInput In) (SFEOutput Out) AdvQ AdvR) Unit
  | 0, _ => pure ()
  | k + 1, hk => do
    submitSFEPrefix x k (Nat.le_of_succ_le hk)
    let _ ← ProbOracleComp.query
      (spec := execSpec n (SFEInput In) (SFEOutput Out) AdvQ AdvR)
      (Sum.inl (⟨k, hk⟩, .input (x ⟨k, hk⟩)))
    return ()

/-- Honest-execution environment (`C = ∅`) for `fsfe f`: all `n` parties submit `x`, the backdoor
releases output to party `target`, and `target` polls `some (.output (f x target))`. -/
def honestSFEEnv {n : ℕ} {In Out : Type} [DecidableEq Out]
    (f : (Fin n → In) → (Fin n → Out)) (x : Fin n → In) (target : Fin n) :
    Environment n (SFEInput In) (SFEOutput Out)
      (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
      (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n)) := fun _ _ => do
  submitSFEPrefix x n (le_refl n)
  let _ ← ProbOracleComp.query
    (spec := execSpec n (SFEInput In) (SFEOutput Out) _ _) (Sum.inr (.inr (.deliver target)))
  let out ← ProbOracleComp.query
    (spec := execSpec n (SFEInput In) (SFEOutput Out) _ _) (Sum.inl (target, .query))
  return decide (out = some (.output (f x target)))

/-- Abort-test environment (`C = ∅`) for `fsfe f`: all `n` parties submit `x`, the backdoor issues
`abort`, and `target` polls `some .aborted`. -/
def abortSFEEnv {n : ℕ} {In Out : Type} (x : Fin n → In) (target : Fin n) :
    Environment n (SFEInput In) (SFEOutput Out)
      (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
      (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n)) := fun _ _ => do
  submitSFEPrefix x n (le_refl n)
  let _ ← ProbOracleComp.query
    (spec := execSpec n (SFEInput In) (SFEOutput Out) _ _) (Sum.inr (.inr .abort))
  let out ← ProbOracleComp.query
    (spec := execSpec n (SFEInput In) (SFEOutput Out) _ _) (Sum.inl (target, .query))
  return match out with | some .aborted => true | _ => false

private theorem runFrom_submitSFEPrefix {n : ℕ} {In Out : Type}
    (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ) (x : Fin n → In) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (corruptRouter ∅ ((fsfe f).toProtocol κ ∅)).runFrom (submitSFEPrefix x k hk) {} =
        pure ((), { inputs := fun i => if i.val < k then some (x i) else none,
                    delivered := fun _ => false, aborted := false })
  | 0, _ => by
    dsimp only [submitSFEPrefix]
    erw [Machine.runFrom_pure]
    simp only [Nat.not_lt_zero, ↓reduceIte]
  | k + 1, hk => by
    dsimp only [submitSFEPrefix]
    erw [Machine.runFrom_bind, runFrom_submitSFEPrefix f κ x k (Nat.le_of_succ_le hk), pure_bind,
      Machine.runFrom_bind, Machine.runFrom_query]
    have hnone :
        ((if (⟨k, hk⟩ : Fin n).val < k then some (x ⟨k, hk⟩) else none) : Option In).isNone =
          true := by
      simp
    simp only [corruptRouter, IdealFunctionality.toProtocol, fsfe, Finset.notMem_empty, ↓reduceIte,
      StateT.run, hnone, ProbOracleComp.sample_pure, pure_bind, Machine.runFrom_pure]
    refine congrArg (fun fn => pure ((), ({ inputs := fn } : SFEState n In)))
      (funext fun j => ?_)
    by_cases hjk : j = ⟨k, hk⟩
    · subst hjk
      simp [Function.update_self]
    · have hval : j.val ≠ k := fun h => hjk (Fin.ext h)
      rw [Function.update_of_ne hjk]
      by_cases hlt : j.val < k
      · simp only [hlt, Nat.lt_succ_iff_lt_or_eq, true_or, ↓reduceIte]
      · simp only [hlt, Nat.lt_succ_iff_lt_or_eq, hval, or_self, ↓reduceIte]

/-- **Honest evaluation agreement of `fsfe`:** when all parties submit `x` and the backdoor
delivers to `target` without aborting, `target` observes `some (.output (f x target))` with
probability `1`. -/
theorem eval_exec_honestSFEEnv {n : ℕ} {In Out : Type} [DecidableEq Out]
    (f : (Fin n → In) → (Fin n → Out)) (x : Fin n → In) (target : Fin n)
    (κ : ℕ) (z : List Bool) :
    (exec (fsfe f).toProtocol (dummyAdversary n _ _) ∅ (honestSFEEnv f x target) κ z).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, honestSFEEnv, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, Machine.closeProgram_bind, Machine.closeProgram_map,
    Machine.closeProgram_pure, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
  have hinit : (corruptRouter (∅ : Finset (Fin n)) ((fsfe f).toProtocol κ ∅)).init =
      (pure ({} : SFEState n In) :
        ProbComp (corruptRouter (∅ : Finset (Fin n)) ((fsfe f).toProtocol κ ∅)).State) := rfl
  have hinp : (fun i : Fin n => if i.val < n then some (x i) else none) =
      fun i => some (x i) := funext fun i => by simp [i.isLt]
  let sAll : SFEState n In := { inputs := fun i => some (x i) }
  have hall : sAll.allSubmitted = true := by simp [sAll, SFEState.allSubmitted]
  have heval : sAll.eval? f = some (f x) := by simp [sAll, SFEState.eval?]
  erw [hinit, ProbOracleComp.sample_pure, Machine.closeProgram_pure, ProbComp.eval_pure,
    PMF.pure_bind, runFrom_submitSFEPrefix f κ x n (le_refl n), Machine.closeProgram_pure,
    ProbComp.eval_pure, PMF.pure_bind, hinp]
  simp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe, Finset.notMem_empty,
    ↓reduceIte, StateT.run, Functor.map, StateT.map]
  erw [show sAll.allSubmitted = true from hall]
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte, ProbOracleComp.sample_pure, pure_bind,
    Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_bind, SFEState.partyOutput,
    Function.update_self]
  erw [heval]
  simp only [Option.map_some, decide_true, PMF.pure_map]

/-- **Abort correctness of `fsfe`:** when all parties submit `x` and the backdoor aborts before
delivering to `target`, `target` observes `some .aborted` with probability `1`. -/
theorem eval_exec_abortSFEEnv {n : ℕ} {In Out : Type}
    (f : (Fin n → In) → (Fin n → Out)) (x : Fin n → In) (target : Fin n)
    (κ : ℕ) (z : List Bool) :
    (exec (fsfe f).toProtocol (dummyAdversary n _ _) ∅ (abortSFEEnv x target) κ z).eval =
      PMF.pure true := by
  rw [exec_dummyAdversary]
  simp only [Machine.run, Machine.link, abortSFEEnv, Machine.runFrom_bind, Machine.runFrom_query,
    Machine.runFrom_pure, Machine.closeProgram_bind, Machine.closeProgram_map,
    Machine.closeProgram_pure, ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
  have hinit : (corruptRouter (∅ : Finset (Fin n)) ((fsfe f).toProtocol κ ∅)).init =
      (pure ({} : SFEState n In) :
        ProbComp (corruptRouter (∅ : Finset (Fin n)) ((fsfe f).toProtocol κ ∅)).State) := rfl
  erw [hinit, ProbOracleComp.sample_pure, Machine.closeProgram_pure, ProbComp.eval_pure,
    PMF.pure_bind, runFrom_submitSFEPrefix f κ x n (le_refl n), Machine.closeProgram_pure,
    ProbComp.eval_pure, PMF.pure_bind]
  simp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe, Finset.notMem_empty,
    ↓reduceIte, StateT.run, Functor.map, StateT.map, ProbOracleComp.sample_pure, pure_bind,
    Machine.closeProgram_pure, ProbComp.eval_pure, PMF.pure_bind, SFEState.partyOutput,
    Bool.false_eq_true, ↓reduceIte, PMF.pure_map]

/-! ### Honest-input privacy -/

/-- State equivalence for post-output honest-input privacy of `fsfe f` under static corruption set
`C`: corrupted inputs match, all arrival/delivery/abort flags match, and for every pair of full
input vectors extending `s₁` and `s₂` and agreeing on `C`, `f` yields the same outputs on `C`. -/
structure SFECorruptEquiv {n : ℕ} {In Out : Type} (C : Finset (Fin n))
    (f : (Fin n → In) → (Fin n → Out)) (s₁ s₂ : SFEState n In) : Prop where
  /-- Corrupted parties' submitted inputs agree. -/
  inputs_corrupt : ∀ i ∈ C, s₁.inputs i = s₂.inputs i
  /-- All parties have the same input-arrival status. -/
  submitted_eq : ∀ i, (s₁.inputs i).isSome = (s₂.inputs i).isSome
  /-- Output delivery flags agree. -/
  delivered_eq : s₁.delivered = s₂.delivered
  /-- Abort flags agree. -/
  aborted_eq : s₁.aborted = s₂.aborted
  /-- All completions extending `s₁` and `s₂` and agreeing on `C` produce identical `f`-outputs
  on `C`. -/
  outputs_corrupt : ∀ (x₁ x₂ : Fin n → In),
    (∀ j v, s₁.inputs j = some v → x₁ j = v) →
    (∀ j v, s₂.inputs j = some v → x₂ j = v) →
    (∀ j ∈ C, x₁ j = x₂ j) →
    ∀ i ∈ C, f x₁ i = f x₂ i

/-- State equivalence for pre-output honest-input privacy of `fsfe f` under static corruption set
`C`: corrupted inputs, arrival flags, honest-party delivery flags, and abort flags match, while
no corrupted party has received its output yet. -/
structure SFEPreOutputEquiv {n : ℕ} {In : Type} (C : Finset (Fin n))
    (s₁ s₂ : SFEState n In) : Prop where
  /-- Corrupted parties' submitted inputs agree. -/
  inputs_corrupt : ∀ i ∈ C, s₁.inputs i = s₂.inputs i
  /-- All parties have the same input-arrival status. -/
  submitted_eq : ∀ i, (s₁.inputs i).isSome = (s₂.inputs i).isSome
  /-- No corrupted party has had its output delivered in `s₁`. -/
  corrupt_undelivered₁ : ∀ i ∈ C, s₁.delivered i = false
  /-- No corrupted party has had its output delivered in `s₂`. -/
  corrupt_undelivered₂ : ∀ i ∈ C, s₂.delivered i = false
  /-- Delivery flags on honest parties match. -/
  honest_delivered_eq : ∀ i ∉ C, s₁.delivered i = s₂.delivered i
  /-- Abort flags agree. -/
  aborted_eq : s₁.aborted = s₂.aborted

private theorem sfeState_allSubmitted_eq_of_submitted_eq {n : ℕ} {In : Type}
    {s₁ s₂ : SFEState n In} (hsub : ∀ i, (s₁.inputs i).isSome = (s₂.inputs i).isSome) :
    s₁.allSubmitted = s₂.allSubmitted := by
  simp [SFEState.allSubmitted, hsub]

private theorem sfeState_status_eq_of_flags {n : ℕ} {In : Type} {s₁ s₂ : SFEState n In}
    (hsub : ∀ i, (s₁.inputs i).isSome = (s₂.inputs i).isSome)
    (hdel : s₁.delivered = s₂.delivered) (hab : s₁.aborted = s₂.aborted) :
    s₁.status = s₂.status := by
  simp only [SFEState.status, hdel, hab]
  congr 1
  funext i
  exact hsub i

private theorem sfeState_partyOutput_eq_of_equiv {n : ℕ} {In Out : Type}
    {C : Finset (Fin n)} {f : (Fin n → In) → (Fin n → Out)}
    {s₁ s₂ : SFEState n In} (h : SFECorruptEquiv C f s₁ s₂) {i : Fin n} (hi : i ∈ C) :
    s₁.partyOutput f i = s₂.partyOutput f i := by
  simp only [SFEState.partyOutput, h.delivered_eq, h.aborted_eq]
  split_ifs with hdel hab
  · by_cases hs₁ : ∀ j : Fin n, (s₁.inputs j).isSome = true
    · have hs₂ : ∀ j : Fin n, (s₂.inputs j).isSome = true := fun j =>
        (h.submitted_eq j) ▸ hs₁ j
      have hx₁ : ∀ j v (hj' : (s₁.inputs j).isSome = true),
          s₁.inputs j = some v → (s₁.inputs j).get hj' = v := fun j v hj' hj => by
        simp [hj]
      have hx₂ : ∀ j v (hj' : (s₂.inputs j).isSome = true),
          s₂.inputs j = some v → (s₂.inputs j).get hj' = v := fun j v hj' hj => by
        simp [hj]
      have hxC : ∀ j ∈ C, ∀ (hj₁ : (s₁.inputs j).isSome = true)
          (hj₂ : (s₂.inputs j).isSome = true),
          (s₁.inputs j).get hj₁ = (s₂.inputs j).get hj₂ := fun j hj hj₁ hj₂ => by
        have hin := h.inputs_corrupt j hj
        congr 1
      simp only [SFEState.eval?, eq_true hs₁, eq_true hs₂, ↓reduceDIte, Option.map_some]
      congr 2
      exact h.outputs_corrupt _ _ (fun j v => hx₁ j v _) (fun j v => hx₂ j v _)
        (fun j hj => hxC j hj _ _) i hi
    · have hns₂ : ¬ ∀ j : Fin n, (s₂.inputs j).isSome = true := fun h2 =>
        hs₁ fun j => (h.submitted_eq j).symm ▸ h2 j
      simp only [SFEState.eval?, eq_false hs₁, eq_false hns₂, ↓reduceDIte, Option.map_none]
  · rfl
  · rfl

private theorem eval_runFrom_fsfe_corrupt_invariant {n : ℕ} {In Out α : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ)
    (Inv : RoutedNetQ n (SFEInput In) (SFEBackdoor n) → Prop)
    (R : SFEState n In → SFEState n In → Prop)
    (hstep : ∀ q s₁ s₂, Inv q → R s₁ s₂ →
      ∃ r s₁' s₂',
        ((corruptRouter C ((fsfe f).toProtocol κ C)).handle (.inr q)).run s₁ =
          pure (r, s₁') ∧
        ((corruptRouter C ((fsfe f).toProtocol κ C)).handle (.inr q)).run s₂ =
          pure (r, s₂') ∧
        R s₁' s₂')
    (program : ProbOracleComp
      (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
        (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) α)
    (hprog : OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) Inv) program)
    {s₁ s₂ : SFEState n In} (hR : R s₁ s₂) :
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter C ((fsfe f).toProtocol κ C)).runFrom (liftNet program) s₁)).eval =
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter C ((fsfe f).toProtocol κ C)).runFrom (liftNet program) s₂)).eval := by
  let M := corruptRouter C ((fsfe f).toProtocol κ C)
  have hfst : ∀ {s₁ s₂ : SFEState n In}, R s₁ s₂ →
      Prod.fst <$> M.runFrom (liftNet program) s₁ =
      Prod.fst <$> M.runFrom (liftNet program) s₂ := by
    induction program using OracleComp.induction with
    | pure a =>
      intro s₁ s₂ _; rfl
    | query_bind q cont ih =>
      intro s₁ s₂ hR'
      have hq := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
      rw [PFunctor.FreeM.bind_eq_bind]
      dsimp only [liftNet]
      rcases q with k | nq
      · rw [Machine.liftRightProgram_bind]
        have hs : Machine.liftRightProgram (partySpec n (SFEInput In) (SFEOutput Out))
            (OracleComp.query (spec := probOracleSpec
              (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
                (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n)))) (Sum.inl k)) =
            ProbOracleComp.sample (ProbComp.unifFin k) := by
          rw [← Machine.liftRightProgram_sample (partySpec n (SFEInput In) (SFEOutput Out))]
          rfl
        erw [Machine.runFrom_bind, hs, Machine.runFrom_sample, bind_map_left, map_bind]
        exact bind_congr fun c => ih c (hq.2 c) hR'
      · obtain ⟨r, s₁', s₂', hr₁, hr₂, hR''⟩ := hstep nq s₁ s₂ hq.1 hR'
        have hrun_nq : ∀ (s : SFEState n In),
            M.runFrom (Machine.liftRightProgram (partySpec n (SFEInput In) (SFEOutput Out))
              (OracleComp.query (spec := probOracleSpec
                (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
                  (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n)))) (Sum.inr nq) >>= cont))
              s =
            ((corruptRouter C ((fsfe f).toProtocol κ C)).handle (.inr nq)).run s >>= fun x =>
              M.runFrom (liftNet (cont x.1)) x.2 := fun s => by
          rw [Machine.liftRightProgram_bind]
          erw [Machine.runFrom_bind, Machine.liftRightProgram_query, Machine.runFrom_query]
        erw [hrun_nq s₁, hrun_nq s₂, hr₁, hr₂, pure_bind, pure_bind]
        exact ih r (hq.2 r) hR''
  have hclose := congrArg (fun p => (Machine.closeProgram p).eval) (hfst hR)
  simpa only [Machine.closeProgram_map] using hclose

private theorem sfeCorrupt_input_branch {n : ℕ} {In Out : Type} {C : Finset (Fin n)}
    (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ) {i : Fin n} (hi : i ∈ C) (val : In)
    {s₁ s₂ : SFEState n In} (h_corrupt : ∀ j ∈ C, s₁.inputs j = s₂.inputs j)
    (h_sub : ∀ j, (s₁.inputs j).isSome = (s₂.inputs j).isSome)
    (P : SFEState n In → SFEState n In → Prop) (h_refl : P s₁ s₂)
    (h_upd : (s₁.inputs i).isNone → (s₂.inputs i).isNone →
      let s₁' : SFEState n In := { s₁ with inputs := Function.update s₁.inputs i (some val) }
      let s₂' : SFEState n In := { s₂ with inputs := Function.update s₂.inputs i (some val) }
      (∀ j ∈ C, s₁'.inputs j = s₂'.inputs j) →
      (∀ j, (s₁'.inputs j).isSome = (s₂'.inputs j).isSome) →
      P s₁' s₂') :
    ∃ r : RoutedNetR (SFEOutput Out) (SFEBackdoorReply n),
      ∃ s₁' s₂' : SFEState n In,
        ((corruptRouter C ((fsfe f).toProtocol κ C)).handle
          (.inr (.inl (i, .input val)))).run s₁ = pure (r, s₁') ∧
        ((corruptRouter C ((fsfe f).toProtocol κ C)).handle
          (.inr (.inl (i, .input val)))).run s₂ = pure (r, s₂') ∧
        P s₁' s₂' := by
  have hnone : (s₁.inputs i).isNone = (s₂.inputs i).isNone := by rw [h_corrupt i hi]
  by_cases hn : (s₁.inputs i).isNone
  · have hn₂ : (s₂.inputs i).isNone := hnone ▸ hn
    refine ⟨.inl none, { s₁ with inputs := Function.update s₁.inputs i (some val) },
      { s₂ with inputs := Function.update s₂.inputs i (some val) }, ?_, ?_, h_upd hn hn₂ ?_ ?_⟩
    · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
      simp only [hi, ↓reduceIte, StateT.run, Functor.map, StateT.map, hn,
        ProbOracleComp.sample_pure, pure_bind]
    · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
      simp only [hi, ↓reduceIte, StateT.run, Functor.map, StateT.map, hn₂,
        ProbOracleComp.sample_pure, pure_bind]
    · intro j hj
      by_cases hji : j = i
      · subst hji; simp [Function.update_self]
      · dsimp only
        rw [Function.update_of_ne hji, Function.update_of_ne hji]
        exact h_corrupt j hj
    · intro j
      by_cases hji : j = i
      · subst hji; simp [Function.update_self]
      · dsimp only
        rw [Function.update_of_ne hji, Function.update_of_ne hji]
        exact h_sub j
  · have hn₂ : (s₂.inputs i).isNone = false := by
      rw [← hnone]; exact Bool.eq_false_iff.mpr hn
    refine ⟨.inl none, s₁, s₂, ?_, ?_, h_refl⟩
    · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
      simp only [hi, ↓reduceIte, StateT.run, Functor.map, StateT.map, hn, Bool.false_eq_true,
        ProbOracleComp.sample_pure, pure_bind]
    · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
      simp only [hi, ↓reduceIte, StateT.run, Functor.map, StateT.map, hn₂, Bool.false_eq_true,
        ProbOracleComp.sample_pure, pure_bind]

private theorem sfeCorruptEquiv_step {n : ℕ} {In Out : Type}
    {C : Finset (Fin n)} (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ)
    (q : RoutedNetQ n (SFEInput In) (SFEBackdoor n))
    {s₁ s₂ : SFEState n In} (h : SFECorruptEquiv C f s₁ s₂) :
    ∃ r : RoutedNetR (SFEOutput Out) (SFEBackdoorReply n),
      ∃ s₁' s₂' : SFEState n In,
        ((corruptRouter C ((fsfe f).toProtocol κ C)).handle (.inr q)).run s₁ = pure (r, s₁') ∧
        ((corruptRouter C ((fsfe f).toProtocol κ C)).handle (.inr q)).run s₂ = pure (r, s₂') ∧
        SFECorruptEquiv C f s₁' s₂' := by
  rcases q with ⟨i, inp⟩ | bq
  · by_cases hi : i ∈ C
    · cases inp with
      | input val =>
        refine sfeCorrupt_input_branch f κ hi val h.inputs_corrupt h.submitted_eq
          (SFECorruptEquiv C f) h fun hn₁ hn₂ h_corrupt h_sub => ?_
        refine ⟨h_corrupt, h_sub, h.delivered_eq, h.aborted_eq, fun x₁ x₂ hx₁ hx₂ hxC => ?_⟩
        refine h.outputs_corrupt x₁ x₂ ?_ ?_ hxC
        · intro j v hj
          by_cases hji : j = i
          · subst hji; rw [Option.isNone_iff_eq_none] at hn₁; rw [hn₁] at hj; cases hj
          · exact hx₁ j v (by simpa [Function.update_of_ne hji] using hj)
        · intro j v hj
          by_cases hji : j = i
          · subst hji; rw [Option.isNone_iff_eq_none] at hn₂; rw [hn₂] at hj; cases hj
          · exact hx₂ j v (by simpa [Function.update_of_ne hji] using hj)
      | query =>
        refine ⟨.inl (s₁.partyOutput f i), s₁, s₂, ?_, ?_, h⟩
        · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
          simp only [hi, ↓reduceIte, StateT.run, Functor.map, StateT.map,
            ProbOracleComp.sample_pure, pure_bind]
        · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
          simp only [hi, ↓reduceIte, StateT.run, Functor.map, StateT.map,
            ProbOracleComp.sample_pure, pure_bind, sfeState_partyOutput_eq_of_equiv h hi]
    · refine ⟨.inl none, s₁, s₂, ?_, ?_, h⟩
      · dsimp only [corruptRouter, routeNet]; simp only [hi, ↓reduceIte, StateT.run]; rfl
      · dsimp only [corruptRouter, routeNet]; simp only [hi, ↓reduceIte, StateT.run]; rfl
  · cases bq with
    | query =>
      refine ⟨.inr (.status s₁.status), s₁, s₂, ?_, ?_, h⟩
      · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
        simp only [StateT.run, Functor.map, StateT.map, ProbOracleComp.sample_pure, pure_bind]
      · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
        simp only [StateT.run, Functor.map, StateT.map, ProbOracleComp.sample_pure, pure_bind,
          sfeState_status_eq_of_flags h.submitted_eq h.delivered_eq h.aborted_eq]
    | deliver j =>
      have hall := sfeState_allSubmitted_eq_of_submitted_eq h.submitted_eq
      by_cases hd : (s₁.allSubmitted && !s₁.aborted)
      · have hd₂ : (s₂.allSubmitted && !s₂.aborted) = true := by
          rw [← hall, ← h.aborted_eq]; exact hd
        refine ⟨.inr .ack, { s₁ with delivered := Function.update s₁.delivered j true },
          { s₂ with delivered := Function.update s₂.delivered j true }, ?_, ?_, ?_⟩
        · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
          simp only [StateT.run, Functor.map, StateT.map, hd, ↓reduceIte,
            ProbOracleComp.sample_pure, pure_bind]
        · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
          simp only [StateT.run, Functor.map, StateT.map, hd₂, ↓reduceIte,
            ProbOracleComp.sample_pure, pure_bind]
        · exact ⟨h.inputs_corrupt, h.submitted_eq,
            congrArg (Function.update · j true) h.delivered_eq, h.aborted_eq, h.outputs_corrupt⟩
      · have hd₂ : (s₂.allSubmitted && !s₂.aborted) = false := by
          rw [← hall, ← h.aborted_eq]; exact Bool.eq_false_iff.mpr hd
        refine ⟨.inr .ack, s₁, s₂, ?_, ?_, h⟩
        · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
          simp only [StateT.run, Functor.map, StateT.map, hd, Bool.false_eq_true, ↓reduceIte,
            ProbOracleComp.sample_pure, pure_bind]
        · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
          simp only [StateT.run, Functor.map, StateT.map, hd₂, Bool.false_eq_true, ↓reduceIte,
            ProbOracleComp.sample_pure, pure_bind]
    | abort =>
      refine ⟨.inr .ack, { s₁ with aborted := true }, { s₂ with aborted := true }, ?_, ?_,
        ⟨h.inputs_corrupt, h.submitted_eq, h.delivered_eq, rfl, h.outputs_corrupt⟩⟩
      · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
        simp only [StateT.run, Functor.map, StateT.map, ProbOracleComp.sample_pure, pure_bind]
      · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
        simp only [StateT.run, Functor.map, StateT.map, ProbOracleComp.sample_pure, pure_bind]

/-- **Honest-input privacy (post-output):** for static corruption set `C`, any two states
`s₁, s₂` satisfying `SFECorruptEquiv C f s₁ s₂` produce identical distributions across every
network-port program `liftNet program` (including all corrupted-party inputs/queries and all
backdoor queries/deliveries/aborts). -/
theorem eval_runFrom_fsfe_corrupt_eq {n : ℕ} {In Out α : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ)
    {s₁ s₂ : SFEState n In} (h : SFECorruptEquiv C f s₁ s₂)
    (program : ProbOracleComp
      (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
        (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) α) :
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter C ((fsfe f).toProtocol κ C)).runFrom (liftNet program) s₁)).eval =
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter C ((fsfe f).toProtocol κ C)).runFrom (liftNet program) s₂)).eval :=
  eval_runFrom_fsfe_corrupt_invariant C f κ (fun _ => True) (SFECorruptEquiv C f)
    (fun q _ _ _ hR => sfeCorruptEquiv_step f κ q hR) program
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) program) h

/-- **Honest-input privacy (input-vector form):** two full input vectors `x₁, x₂ : Fin n → In`
agreeing on `C` and producing identical `f`-outputs on `C` induce identical `C`-and-backdoor
behavior across every network-port program `liftNet program`. -/
theorem eval_runFrom_fsfe_corrupt_inputs_eq {n : ℕ} {In Out α : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ)
    {x₁ x₂ : Fin n → In} (hxC : ∀ i ∈ C, x₁ i = x₂ i) (hfC : ∀ i ∈ C, f x₁ i = f x₂ i)
    (delivered : Fin n → Bool) (aborted : Bool)
    (program : ProbOracleComp
      (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
        (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) α) :
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter C ((fsfe f).toProtocol κ C)).runFrom (liftNet program)
        { inputs := fun i => some (x₁ i), delivered := delivered, aborted := aborted })).eval =
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter C ((fsfe f).toProtocol κ C)).runFrom (liftNet program)
          { inputs := fun i => some (x₂ i),
            delivered := delivered, aborted := aborted })).eval := by
  refine eval_runFrom_fsfe_corrupt_eq C f κ ?_ program
  refine ⟨fun i hi => by simp [hxC i hi], fun _ => rfl, rfl, rfl, fun y₁ y₂ hy₁ hy₂ _ i hi => ?_⟩
  have heq₁ : y₁ = x₁ := funext fun j => hy₁ j (x₁ j) rfl
  have heq₂ : y₂ = x₂ := funext fun j => hy₂ j (x₂ j) rfl
  subst heq₁ heq₂
  exact hfC i hi

private theorem sfePreOutputEquiv_step {n : ℕ} {In Out : Type}
    {C : Finset (Fin n)} (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ)
    (q : RoutedNetQ n (SFEInput In) (SFEBackdoor n))
    {s₁ s₂ : SFEState n In} (h : SFEPreOutputEquiv C s₁ s₂)
    (hq : match q with
      | .inr (.deliver i) => i ∈ C → s₁.allSubmitted = false
      | _ => True) :
    ∃ r : RoutedNetR (SFEOutput Out) (SFEBackdoorReply n),
      ∃ s₁' s₂' : SFEState n In,
        ((corruptRouter C ((fsfe f).toProtocol κ C)).handle (.inr q)).run s₁ = pure (r, s₁') ∧
        ((corruptRouter C ((fsfe f).toProtocol κ C)).handle (.inr q)).run s₂ = pure (r, s₂') ∧
        SFEPreOutputEquiv C s₁' s₂' ∧
        (∀ j ∉ C, s₁'.inputs j = s₁.inputs j) := by
  rcases q with ⟨i, inp⟩ | bq
  · by_cases hi : i ∈ C
    · cases inp with
      | input val =>
        refine sfeCorrupt_input_branch f κ hi val h.inputs_corrupt h.submitted_eq
          (fun s₁' s₂' => SFEPreOutputEquiv C s₁' s₂' ∧ ∀ j ∉ C, s₁'.inputs j = s₁.inputs j)
          ⟨h, fun _ _ => rfl⟩ fun _ _ h_corrupt h_sub => ?_
        refine ⟨⟨h_corrupt, h_sub, h.corrupt_undelivered₁, h.corrupt_undelivered₂,
          h.honest_delivered_eq, h.aborted_eq⟩, fun j hj => ?_⟩
        have hji : j ≠ i := fun hjeq => hj (hjeq.symm ▸ hi)
        dsimp only
        rw [Function.update_of_ne hji]
      | query =>
        have hd₁ := h.corrupt_undelivered₁ i hi
        have hd₂ := h.corrupt_undelivered₂ i hi
        have hout : s₁.partyOutput f i = s₂.partyOutput f i := by
          simp [SFEState.partyOutput, hd₁, hd₂, h.aborted_eq]
        refine ⟨.inl (s₁.partyOutput f i), s₁, s₂, ?_, ?_, h, fun _ _ => rfl⟩
        · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
          simp only [hi, ↓reduceIte, StateT.run, Functor.map, StateT.map,
            ProbOracleComp.sample_pure, pure_bind]
        · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
          simp only [hi, ↓reduceIte, StateT.run, Functor.map, StateT.map,
            ProbOracleComp.sample_pure, pure_bind, hout]
    · refine ⟨.inl none, s₁, s₂, ?_, ?_, h, fun _ _ => rfl⟩
      · dsimp only [corruptRouter, routeNet]; simp only [hi, ↓reduceIte, StateT.run]; rfl
      · dsimp only [corruptRouter, routeNet]; simp only [hi, ↓reduceIte, StateT.run]; rfl
  · cases bq with
    | query =>
      have hdel : s₁.delivered = s₂.delivered := funext fun j => by
        by_cases hj : j ∈ C
        · rw [h.corrupt_undelivered₁ j hj, h.corrupt_undelivered₂ j hj]
        · exact h.honest_delivered_eq j hj
      refine ⟨.inr (.status s₁.status), s₁, s₂, ?_, ?_, h, fun _ _ => rfl⟩
      · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
        simp only [StateT.run, Functor.map, StateT.map, ProbOracleComp.sample_pure, pure_bind]
      · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
        simp only [StateT.run, Functor.map, StateT.map, ProbOracleComp.sample_pure, pure_bind,
          sfeState_status_eq_of_flags h.submitted_eq hdel h.aborted_eq]
    | deliver j =>
      have hall := sfeState_allSubmitted_eq_of_submitted_eq h.submitted_eq
      by_cases hj : j ∈ C
      · have hnot := hq hj
        have hnot₂ : s₂.allSubmitted = false := hall ▸ hnot
        refine ⟨.inr .ack, s₁, s₂, ?_, ?_, h, fun _ _ => rfl⟩
        · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
          simp only [StateT.run, Functor.map, StateT.map, hnot, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, ProbOracleComp.sample_pure, pure_bind]
        · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
          simp only [StateT.run, Functor.map, StateT.map, hnot₂, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, ProbOracleComp.sample_pure, pure_bind]
      · by_cases hd : (s₁.allSubmitted && !s₁.aborted)
        · have hd₂ : (s₂.allSubmitted && !s₂.aborted) = true := by
            rw [← hall, ← h.aborted_eq]; exact hd
          refine ⟨.inr .ack, { s₁ with delivered := Function.update s₁.delivered j true },
            { s₂ with delivered := Function.update s₂.delivered j true }, ?_, ?_, ?_,
            fun _ _ => rfl⟩
          · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
            simp only [StateT.run, Functor.map, StateT.map, hd, ↓reduceIte,
              ProbOracleComp.sample_pure, pure_bind]
          · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
            simp only [StateT.run, Functor.map, StateT.map, hd₂, ↓reduceIte,
              ProbOracleComp.sample_pure, pure_bind]
          · refine ⟨h.inputs_corrupt, h.submitted_eq, ?_, ?_, fun k hk => ?_, h.aborted_eq⟩
            · intro k hk
              dsimp only
              rw [Function.update_of_ne (fun hkj => by subst hkj; exact hj hk)]
              exact h.corrupt_undelivered₁ k hk
            · intro k hk
              dsimp only
              rw [Function.update_of_ne (fun hkj => by subst hkj; exact hj hk)]
              exact h.corrupt_undelivered₂ k hk
            · by_cases hkj : k = j
              · subst hkj; simp [Function.update_self]
              · dsimp only
                rw [Function.update_of_ne hkj, Function.update_of_ne hkj]
                exact h.honest_delivered_eq k hk
        · have hd₂ : (s₂.allSubmitted && !s₂.aborted) = false := by
            rw [← hall, ← h.aborted_eq]; exact Bool.eq_false_iff.mpr hd
          refine ⟨.inr .ack, s₁, s₂, ?_, ?_, h, fun _ _ => rfl⟩
          · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
            simp only [StateT.run, Functor.map, StateT.map, hd, Bool.false_eq_true, ↓reduceIte,
              ProbOracleComp.sample_pure, pure_bind]
          · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
            simp only [StateT.run, Functor.map, StateT.map, hd₂, Bool.false_eq_true, ↓reduceIte,
              ProbOracleComp.sample_pure, pure_bind]
    | abort =>
      refine ⟨.inr .ack, { s₁ with aborted := true }, { s₂ with aborted := true }, ?_, ?_,
        ⟨h.inputs_corrupt, h.submitted_eq, h.corrupt_undelivered₁, h.corrupt_undelivered₂,
          h.honest_delivered_eq, rfl⟩, fun _ _ => rfl⟩
      · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
        simp only [StateT.run, Functor.map, StateT.map, ProbOracleComp.sample_pure, pure_bind]
      · dsimp only [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe]
        simp only [StateT.run, Functor.map, StateT.map, ProbOracleComp.sample_pure, pure_bind]

/-- **Honest-input privacy (pre-all-submitted):** if at least one honest party `j ∉ C` has not
yet submitted an input (`s₁.inputs j = none`), and `s₁, s₂` match on `C`, arrival flags, and
undelivered/abort flags, then ANY network-port program `liftNet program` produces identical output
distributions on `s₁` and `s₂` regardless of honest inputs or `f`-outputs. -/
theorem eval_runFrom_fsfe_corrupt_preAllSubmitted_eq {n : ℕ} {In Out α : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ)
    {s₁ s₂ : SFEState n In} (h : SFEPreOutputEquiv C s₁ s₂)
    (hhonest : ∃ j ∉ C, s₁.inputs j = none)
    (program : ProbOracleComp
      (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
        (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) α) :
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter C ((fsfe f).toProtocol κ C)).runFrom (liftNet program) s₁)).eval =
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter C ((fsfe f).toProtocol κ C)).runFrom (liftNet program) s₂)).eval := by
  refine eval_runFrom_fsfe_corrupt_invariant C f κ (fun _ => True)
    (fun a b => SFEPreOutputEquiv C a b ∧ ∃ j ∉ C, a.inputs j = none)
    (fun q s₁' s₂' _ ⟨hR', j, hjC, hjnone⟩ => ?_) program
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) program)
    ⟨h, hhonest⟩
  have hnotAll : s₁'.allSubmitted = false := by
    simp only [SFEState.allSubmitted, decide_eq_false_iff_not, not_forall]
    exact ⟨j, by simp [hjnone]⟩
  have hq : match q with
      | .inr (.deliver i) => i ∈ C → s₁'.allSubmitted = false
      | _ => True := by
    cases q with
    | inl _ => trivial
    | inr bq => cases bq <;> first | trivial | exact fun _ => hnotAll
  obtain ⟨r, s₁'', s₂'', hr₁, hr₂, hR'', hkeep⟩ := sfePreOutputEquiv_step f κ q hR' hq
  exact ⟨r, s₁'', s₂'', hr₁, hr₂, hR'', j, hjC, (hkeep j hjC).trans hjnone⟩

/-- **Honest-input privacy (pre-output, even after all inputs arrive):** for any two states
`s₁, s₂` satisfying `SFEPreOutputEquiv C s₁ s₂` (including two full input vectors `x₁, x₂` agreeing
on `C` without requiring `f x₁ i = f x₂ i`), any network-port program `program` that does not
invoke `.deliver i` for `i ∈ C` produces identical output distributions on `s₁` and `s₂`. -/
theorem eval_runFrom_fsfe_corrupt_preDeliver_eq {n : ℕ} {In Out α : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ)
    {s₁ s₂ : SFEState n In} (h : SFEPreOutputEquiv C s₁ s₂)
    (program : ProbOracleComp
      (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
        (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) α)
    (hnodel : OracleComp.QueriesSatisfy
      (Sum.elim (fun _ => True) fun q => match q with
        | .inr (.deliver i) => i ∉ C
        | _ => True) program) :
    (Prod.fst <$> Machine.closeProgram
      ((corruptRouter C ((fsfe f).toProtocol κ C)).runFrom (liftNet program) s₁)).eval =
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter C ((fsfe f).toProtocol κ C)).runFrom (liftNet program) s₂)).eval := by
  refine eval_runFrom_fsfe_corrupt_invariant C f κ
    (fun q => match q with | .inr (.deliver i) => i ∉ C | _ => True)
    (SFEPreOutputEquiv C) (fun q s₁' s₂' hq hR => ?_) program hnodel h
  obtain ⟨r, s₁', s₂', hr₁, hr₂, hR', _⟩ := sfePreOutputEquiv_step f κ q hR (by
    rcases q with ⟨_, _⟩ | bq
    · trivial
    · cases bq with
      | deliver i => intro hiC; exact absurd hiC hq
      | _ => trivial)
  exact ⟨r, s₁', s₂', hr₁, hr₂, hR'⟩

/-! ### Relationship between `fot` and 2-party `fsfe` -/

/-- The 2-party deterministic function for 1-out-of-2 oblivious transfer: sender `0` supplies
`OTMessages M` (receiving `Unit`), receiver `1` supplies `Bool` (receiving `msgs.select b`).
Malformed role inputs default to `.inl ()`. -/
@[expose] def otEvalFn (M : Type) (x : Fin 2 → OTMessages M ⊕ Bool) : Fin 2 → Unit ⊕ M :=
  fun i =>
    if i = 0 then .inl ()
    else
      match x 0, x 1 with
      | .inl msgs, .inr b => .inr (msgs.select b)
      | _, _ => .inl ()

/-- Concrete 2-party `fsfe` instantiation of 1-out-of-2 oblivious transfer. -/
@[expose] def otSFE (M : Type) :
    IdealFunctionality 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M))
      (SFEBackdoor 2) (SFEBackdoorReply 2) :=
  fsfe (otEvalFn M)

/-- Role-enforcing 2-party hybrid protocol adapting `otSFE M` to the `OTInput M` / `OTOutput M`
interface of `fot M`:
- Party `0` forwards `.send msgs` as `(0, .input (.inl msgs))` and returns `none`.
- Party `1` forwards `.choose b` as `(1, .input (.inr b))` (returning `none`) and `.query` as
  `(1, .query)` (mapping `.output (.inr m)` to `.delivered m` and `.aborted` to `.aborted`). -/
@[expose] def otInSFEHybrid (M : Type) :
    HybridProtocol 2 (OTInput M) (OTOutput M) Unit Unit
      (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M)) := fun _ _ => {
  State := Unit
  init := pure ()
  handle q _ :=
    match q with
    | .inl (0, .send msgs) => do
      let _ ← ProbOracleComp.query
        (spec := partySpec 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M)))
        (0, .input (.inl msgs))
      return (none, ())
    | .inl (1, .choose b) => do
      let _ ← ProbOracleComp.query
        (spec := partySpec 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M)))
        (1, .input (.inr b))
      return (none, ())
    | .inl (1, .query) => do
      let out ← ProbOracleComp.query
        (spec := partySpec 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M)))
        (1, .query)
      let mapped : Option (OTOutput M) := match out with
        | some (.output (.inr m)) => some (.delivered m)
        | some .aborted => some .aborted
        | _ => none
      return (mapped, ())
    | .inl _ => pure (none, ())
    | .inr () => pure ((), ()) }

/-- `otInSFEHybrid M` makes at most `1` subroutine call per activation. -/
theorem otInSFEHybrid_polyBounded (M : Type) : (otInSFEHybrid M).PolyBounded 1 := fun _ _ => by
  rw [Polynomial.eval_one]
  refine ⟨OracleComp.IsCostBounded.pure _ 1, fun q _ => ?_⟩
  rcases q with ⟨i, x⟩ | ⟨⟩
  · fin_cases i <;> cases x <;>
      first
      | exact OracleComp.IsCostBounded.pure _ 1
      | exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  · exact OracleComp.IsCostBounded.pure _ 1

/-- Internal state of `otInSFESim M`, tracking corrupted-party `otSFE` inputs (including malformed
inputs not forwarded to `fot M`), per-party delivery flags, and abort status. -/
structure OTInSFESimState (M : Type) : Type where
  /-- Recorded corrupted sender `0` input to `otSFE`, if `0 ∈ C` has submitted. -/
  corruptIn0 : Option (OTMessages M ⊕ Bool) := none
  /-- Recorded corrupted receiver `1` input to `otSFE`, if `1 ∈ C` has submitted. -/
  corruptIn1 : Option (OTMessages M ⊕ Bool) := none
  /-- Whether `otSFE` has delivered output to party `0`. -/
  sfeDel0 : Bool := false
  /-- Whether `otSFE` has delivered output to party `1`. -/
  sfeDel1 : Bool := false
  /-- Whether `otSFE` has been aborted. -/
  sfeAborted : Bool := false
  deriving DecidableEq, Repr

private def OTInSFESimState.wf0 {M : Type} (C : Finset (Fin 2)) (st : OTInSFESimState M) : Bool :=
  if (0 : Fin 2) ∈ C then
    match st.corruptIn0 with
    | some (.inl _) => true
    | _ => false
  else true

private def OTInSFESimState.wf1 {M : Type} (C : Finset (Fin 2)) (st : OTInSFESimState M) : Bool :=
  if (1 : Fin 2) ∈ C then
    match st.corruptIn1 with
    | some (.inr _) => true
    | _ => false
  else true

/-- Two-call-per-activation simulator for `compose (otInSFEHybrid M) (otSFE M).toProtocol` against
`fot M`, working for every message type `M` and every static corruption set `C : Finset (Fin 2)`:
- Tracks `(corruptIn0, corruptIn1, sfeDel0, sfeDel1, sfeAborted)` in `OTInSFESimState M`.
- Polls `OTBackdoor.query` on `fot M` to reconstruct `SFEStatus` and `allSubmitted`.
- Forwards well-formed corrupted `.inl msgs` / `.inr b` inputs once to `fot M`.
- Forwards `.deliver 1` as `OTBackdoor.deliver` iff `allSub && !sfeAborted` with well-formed inputs,
  and forwards `.abort` as `OTBackdoor.abort` iff `!sfeDel1`. -/
def otInSFESim (M : Type) :
    Adversary 2
      (RoutedNetQ 2 (OTInput M)
        (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
      (RoutedNetR (OTOutput M)
        (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2)))
      (RoutedNetQ 2 (OTInput M) OTBackdoor)
      (RoutedNetR (OTOutput M) OTBackdoorReply) := fun _ C => {
  State := OTInSFESimState M
  init := pure {}
  handle q st :=
    match q with
    | .inl _ => pure (.inl none, st)
    | .inr (.inl ()) => pure (.inr (.inl ()), st)
    | .inr (.inr (.inl (i, .input val))) =>
      if i ∈ C then
        if i = 0 then
          if st.corruptIn0.isNone then
            let st' := { st with corruptIn0 := some val }
            match val with
            | .inl msgs => do
              let _ ← queryNet (NetR := RoutedNetR (OTOutput M) OTBackdoorReply)
                (.inl ((0 : Fin 2), .send msgs))
              return (.inr (.inr (.inl none)), st')
            | .inr _ => pure (.inr (.inr (.inl none)), st')
          else pure (.inr (.inr (.inl none)), st)
        else
          if st.corruptIn1.isNone then
            let st' := { st with corruptIn1 := some val }
            match val with
            | .inr b => do
              let _ ← queryNet (NetR := RoutedNetR (OTOutput M) OTBackdoorReply)
                (.inl ((1 : Fin 2), .choose b))
              return (.inr (.inr (.inl none)), st')
            | .inl _ => pure (.inr (.inr (.inl none)), st')
          else pure (.inr (.inr (.inl none)), st)
      else pure (.inr (.inr (.inl none)), st)
    | .inr (.inr (.inl (i, .query))) =>
      if i ∈ C then
        if i = 0 then
          let out : Option (SFEOutput (Unit ⊕ M)) :=
            if st.sfeDel0 then some (.output (.inl ()))
            else if st.sfeAborted then some .aborted
            else none
          pure (.inr (.inr (.inl out)), st)
        else
          if st.sfeDel1 then
            if st.wf0 C && st.wf1 C then do
              let reply ← queryNet (NetR := RoutedNetR (OTOutput M) OTBackdoorReply)
                (.inl ((1 : Fin 2), .query))
              let out : Option (SFEOutput (Unit ⊕ M)) := match reply with
                | .inl (some (.delivered m)) => some (.output (.inr m))
                | _ => none
              return (.inr (.inr (.inl out)), st)
            else pure (.inr (.inr (.inl (some (.output (.inl ()))))), st)
          else if st.sfeAborted then
            pure (.inr (.inr (.inl (some .aborted))), st)
          else
            pure (.inr (.inr (.inl none)), st)
      else pure (.inr (.inr (.inl none)), st)
    | .inr (.inr (.inr .query)) => do
      let reply ← queryNet (NetR := RoutedNetR (OTOutput M) OTBackdoorReply) (.inr .query)
      let otSt : OTStatus := match reply with
        | .inr (.status s) => s
        | _ => ⟨false, false, false, false⟩
      let sub0 := if (0 : Fin 2) ∈ C then st.corruptIn0.isSome else otSt.senderReady
      let sub1 := if (1 : Fin 2) ∈ C then st.corruptIn1.isSome else otSt.receiverReady
      let sfeSt : SFEStatus 2 := {
        submitted := fun i => if i = 0 then sub0 else sub1
        delivered := fun i => if i = 0 then st.sfeDel0 else st.sfeDel1
        aborted := st.sfeAborted }
      return (.inr (.inr (.inr (.status sfeSt))), st)
    | .inr (.inr (.inr (.deliver j))) => do
      let reply ← queryNet (NetR := RoutedNetR (OTOutput M) OTBackdoorReply) (.inr .query)
      let otSt : OTStatus := match reply with
        | .inr (.status s) => s
        | _ => ⟨false, false, false, false⟩
      let sub0 := if (0 : Fin 2) ∈ C then st.corruptIn0.isSome else otSt.senderReady
      let sub1 := if (1 : Fin 2) ∈ C then st.corruptIn1.isSome else otSt.receiverReady
      if sub0 && sub1 && !st.sfeAborted then
        if j = 0 then
          return (.inr (.inr (.inr .ack)), { st with sfeDel0 := true })
        else
          let st' := { st with sfeDel1 := true }
          if st.wf0 C && st.wf1 C then do
            let _ ← queryNet (NetR := RoutedNetR (OTOutput M) OTBackdoorReply) (.inr .deliver)
            return (.inr (.inr (.inr .ack)), st')
          else
            return (.inr (.inr (.inr .ack)), st')
      else
        return (.inr (.inr (.inr .ack)), st)
    | .inr (.inr (.inr .abort)) =>
      let st' := { st with sfeAborted := true }
      if !st.sfeDel1 then do
        let _ ← queryNet (NetR := RoutedNetR (OTOutput M) OTBackdoorReply) (.inr .abort)
        return (.inr (.inr (.inr .ack)), st')
      else
        pure (.inr (.inr (.inr .ack)), st') }

/-- `otInSFESim M` makes at most `2` oracle calls per activation. -/
theorem otInSFESim_polyBounded (M : Type) : (otInSFESim M).PolyBounded 2 := fun _ C => by
  rw [Polynomial.eval_ofNat]
  refine ⟨OracleComp.IsCostBounded.pure _ 2, fun q st => ?_⟩
  have h1 : ∀ {α : Type} (nq : RoutedNetQ 2 (OTInput M) OTBackdoor)
      (k : RoutedNetR (OTOutput M) OTBackdoorReply → α),
      (queryNet (NetR := RoutedNetR (OTOutput M) OTBackdoorReply) nq >>=
        fun r => pure (k r)).IsQueryBounded 2 := fun _ _ =>
    ((OracleComp.IsCostBounded.query _).bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono
      (by omega)
  rcases q with ⟨i, x⟩ | ⟨⟨⟩ | ⟨⟨i, inp⟩ | bq⟩⟩
  · exact OracleComp.IsCostBounded.pure _ 2
  · exact OracleComp.IsCostBounded.pure _ 2
  · cases inp with
    | input val =>
      dsimp only [otInSFESim, StateT.run]
      cases val <;> split_ifs <;>
        first | exact h1 _ _ | exact OracleComp.IsCostBounded.pure _ 2
    | query =>
      dsimp only [otInSFESim, StateT.run]
      split_ifs <;> first | exact h1 _ _ | exact OracleComp.IsCostBounded.pure _ 2
  · cases bq with
    | query =>
      dsimp only [otInSFESim, StateT.run]
      exact h1 _ _
    | deliver j =>
      dsimp only [otInSFESim, StateT.run]
      refine ((OracleComp.IsCostBounded.query _).bind fun _ => ?_).mono (by omega : 1 + 1 ≤ 2)
      split_ifs <;>
        first
        | exact ((OracleComp.IsCostBounded.query _).bind fun _ =>
            OracleComp.IsCostBounded.pure _ 0).mono (by omega)
        | exact OracleComp.IsCostBounded.pure _ 1
    | abort =>
      dsimp only [otInSFESim, StateT.run]
      split_ifs <;> first | exact h1 _ _ | exact OracleComp.IsCostBounded.pure _ 2

private def OTInSFESimState.corruptIn {M : Type} (sim : OTInSFESimState M) (i : Fin 2) :
    Option (OTMessages M ⊕ Bool) :=
  if i = 0 then sim.corruptIn0 else sim.corruptIn1

private def OTInSFESimState.setCorruptIn {M : Type} (sim : OTInSFESimState M) (i : Fin 2)
    (v : Option (OTMessages M ⊕ Bool)) : OTInSFESimState M :=
  if i = 0 then { sim with corruptIn0 := v } else { sim with corruptIn1 := v }

private def OTState.sfeInput {M : Type} (ot : OTState M) (i : Fin 2) :
    Option (OTMessages M ⊕ Bool) :=
  if i = 0 then ot.senderMsgs.map Sum.inl else ot.receiverChoice.map Sum.inr

private def otInputMatches {M : Type} (i : Fin 2) (v : OTMessages M ⊕ Bool) : Bool :=
  if i = 0 then match v with | .inl _ => true | .inr _ => false
  else match v with | .inr _ => true | .inl _ => false

private def OTState.setInput {M : Type} (ot : OTState M) (i : Fin 2)
    (val : OTMessages M ⊕ Bool) : OTState M :=
  if i = 0 then
    match val with | .inl msgs => { ot with senderMsgs := some msgs } | .inr _ => ot
  else
    match val with | .inr b => { ot with receiverChoice := some b } | .inl _ => ot

private theorem fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

private structure OTInSFECoupling {M : Type} (C : Finset (Fin 2))
    (sfe : SFEState 2 (OTMessages M ⊕ Bool))
    (sim : OTInSFESimState M) (ot : OTState M) : Prop where
  in_corrupt : ∀ i ∈ C,
    sim.corruptIn i = sfe.inputs i ∧
    ot.sfeInput i = (sfe.inputs i).filter (otInputMatches i)
  in_honest : ∀ i ∉ C, sfe.inputs i = ot.sfeInput i
  del0_eq : sim.sfeDel0 = sfe.delivered 0
  del1_eq : sim.sfeDel1 = sfe.delivered 1
  aborted_eq : sim.sfeAborted = sfe.aborted
  del0_allSub : sfe.delivered 0 = true → sfe.allSubmitted = true
  del1_allSub : sfe.delivered 1 = true → sfe.allSubmitted = true
  ot_delivered_eq :
    ot.delivered = (sfe.delivered 1 && ot.senderMsgs.isSome && ot.receiverChoice.isSome)
  ot_aborted_eq : ot.aborted = (sfe.aborted && !sfe.delivered 1)

private theorem OTInSFECoupling.init {M : Type} (C : Finset (Fin 2)) :
    OTInSFECoupling (M := M) C {} {} {} where
  in_corrupt i _ := by rcases fin2_eq_zero_or_one i with rfl | rfl <;> exact ⟨rfl, rfl⟩
  in_honest i _ := by rcases fin2_eq_zero_or_one i with rfl | rfl <;> rfl
  del0_eq := rfl
  del1_eq := rfl
  aborted_eq := rfl
  del0_allSub h := by cases h
  del1_allSub h := by cases h
  ot_delivered_eq := rfl
  ot_aborted_eq := rfl

private theorem OTInSFECoupling.sub_eq {M : Type} {C : Finset (Fin 2)}
    {sfe : SFEState 2 (OTMessages M ⊕ Bool)} {sim : OTInSFESimState M} {ot : OTState M}
    (h : OTInSFECoupling C sfe sim ot) (i : Fin 2) :
    (if i ∈ C then (sim.corruptIn i).isSome else (ot.sfeInput i).isSome) =
      (sfe.inputs i).isSome := by
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, (h.in_corrupt i hi).1]
  · simp only [hi, ↓reduceIte, h.in_honest i hi]

private theorem OTInSFECoupling.allSub_eq {M : Type} {C : Finset (Fin 2)}
    {sfe : SFEState 2 (OTMessages M ⊕ Bool)} {sim : OTInSFESimState M} {ot : OTState M}
    (h : OTInSFECoupling C sfe sim ot) :
    ((if (0 : Fin 2) ∈ C then sim.corruptIn0.isSome else ot.senderMsgs.isSome) &&
      (if (1 : Fin 2) ∈ C then sim.corruptIn1.isSome else ot.receiverChoice.isSome)) =
      sfe.allSubmitted := by
  have h0 : (if (0 : Fin 2) ∈ C then sim.corruptIn0.isSome else ot.senderMsgs.isSome) =
      (sfe.inputs 0).isSome := by
    simpa only [OTInSFESimState.corruptIn, OTState.sfeInput, ↓reduceIte,
      Option.isSome_map] using h.sub_eq 0
  have h1 : (if (1 : Fin 2) ∈ C then sim.corruptIn1.isSome else ot.receiverChoice.isSome) =
      (sfe.inputs 1).isSome := by
    simpa only [OTInSFESimState.corruptIn, OTState.sfeInput, (by decide : (1 : Fin 2) ≠ 0),
      ↓reduceIte, Option.isSome_map] using h.sub_eq 1
  rw [h0, h1]
  simp only [SFEState.allSubmitted, Fin.forall_fin_two, Bool.decide_and, Bool.decide_eq_true]

private theorem OTInSFECoupling.wf_eq {M : Type} {C : Finset (Fin 2)}
    {sfe : SFEState 2 (OTMessages M ⊕ Bool)} {sim : OTInSFESimState M} {ot : OTState M}
    (h : OTInSFECoupling C sfe sim ot) {i : Fin 2} (hsub : (sfe.inputs i).isSome = true) :
    (if i = 0 then sim.wf0 C else sim.wf1 C) =
      (if i = 0 then ot.senderMsgs.isSome else ot.receiverChoice.isSome) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  by_cases hi : i ∈ C
  · obtain ⟨h1, h2⟩ := h.in_corrupt i hi
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      · simp only [OTInSFESimState.wf0, OTInSFESimState.wf1, OTInSFESimState.corruptIn,
          OTState.sfeInput, ↓reduceIte, h10, hi] at h1 h2 ⊢
        have h2' := congrArg Option.isSome h2
        simp only [Option.isSome_map] at h2'
        rw [h1, h2']
        cases hs : sfe.inputs _ with
        | none => simp [hs] at hsub
        | some v => cases v <;> rfl
  · have hhon := h.in_honest i hi
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      · simp only [OTInSFESimState.wf0, OTInSFESimState.wf1, OTState.sfeInput, ↓reduceIte, h10,
          hi] at hhon ⊢
        rw [hhon, Option.isSome_map] at hsub; exact hsub.symm

private theorem OTInSFECoupling.sfeInput_some_iff {M : Type} {C : Finset (Fin 2)}
    {sfe : SFEState 2 (OTMessages M ⊕ Bool)} {sim : OTInSFESimState M} {ot : OTState M}
    (h : OTInSFECoupling C sfe sim ot) (i : Fin 2) (v : OTMessages M ⊕ Bool)
    (hm : otInputMatches i v = true) :
    ot.sfeInput i = some v ↔ sfe.inputs i = some v := by
  by_cases hi : i ∈ C
  · rw [(h.in_corrupt i hi).2, Option.filter_eq_some_iff]
    exact ⟨fun ⟨hs, _⟩ => hs, fun hs => ⟨hs, hm⟩⟩
  · rw [h.in_honest i hi]

private theorem OTInSFECoupling.senderMsgs_some_iff {M : Type} {C : Finset (Fin 2)}
    {sfe : SFEState 2 (OTMessages M ⊕ Bool)} {sim : OTInSFESimState M} {ot : OTState M}
    (h : OTInSFECoupling C sfe sim ot) (msgs : OTMessages M) :
    ot.senderMsgs = some msgs ↔ sfe.inputs 0 = some (.inl msgs) := by
  simpa only [OTState.sfeInput, ↓reduceIte, Option.map_eq_some_iff, Sum.inl.injEq,
    exists_eq_right] using h.sfeInput_some_iff 0 (.inl msgs) rfl

private theorem OTInSFECoupling.receiverChoice_some_iff {M : Type} {C : Finset (Fin 2)}
    {sfe : SFEState 2 (OTMessages M ⊕ Bool)} {sim : OTInSFESimState M} {ot : OTState M}
    (h : OTInSFECoupling C sfe sim ot) (b : Bool) :
    ot.receiverChoice = some b ↔ sfe.inputs 1 = some (.inr b) := by
  simpa only [OTState.sfeInput, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, Option.map_eq_some_iff,
    Sum.inr.injEq, exists_eq_right] using h.sfeInput_some_iff 1 (.inr b) rfl

private theorem otSFE_partyOutput_zero_of_delivered {M : Type}
    {sfe : SFEState 2 (OTMessages M ⊕ Bool)} (hd0 : sfe.delivered 0 = true)
    (hall : sfe.allSubmitted = true) :
    sfe.partyOutput (otEvalFn M) 0 = some (.output (.inl ())) := by
  have h : ∀ i : Fin 2, (sfe.inputs i).isSome = true := by
    simpa only [SFEState.allSubmitted, decide_eq_true_eq] using hall
  simp [SFEState.partyOutput, hd0, SFEState.eval?, h, otEvalFn]

private theorem otSFE_partyOutput_one_of_delivered {M : Type}
    {sfe : SFEState 2 (OTMessages M ⊕ Bool)} (hd1 : sfe.delivered 1 = true)
    {v0 v1 : OTMessages M ⊕ Bool}
    (hs0 : sfe.inputs 0 = some v0) (hs1 : sfe.inputs 1 = some v1) :
    sfe.partyOutput (otEvalFn M) 1 =
      some (.output (match v0, v1 with
        | .inl msgs, .inr b => .inr (msgs.select b)
        | _, _ => .inl ())) := by
  have hall : ∀ i : Fin 2, (sfe.inputs i).isSome = true := fun i => by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> simp [hs0, hs1]
  simp only [SFEState.partyOutput, hd1, ↓reduceIte, SFEState.eval?, hall, implies_true,
    dite_true, Option.map_some, otEvalFn, (by decide : (1 : Fin 2) ≠ 0), hs0, hs1,
    Option.get_some]
  cases v0 <;> cases v1 <;> rfl

private theorem OTInSFECoupling.partyOutput_one_map {M : Type} {C : Finset (Fin 2)}
    {sfe : SFEState 2 (OTMessages M ⊕ Bool)} {sim : OTInSFESimState M} {ot : OTState M}
    (h : OTInSFECoupling C sfe sim ot) :
    (match sfe.partyOutput (otEvalFn M) 1 with
      | some (.output (.inr m)) => some (.delivered m)
      | some .aborted => some .aborted
      | _ => none) = ot.receiverOutput := by
  cases hd1 : sfe.delivered 1 with
  | false =>
    simp only [SFEState.partyOutput, OTState.receiverOutput, h.ot_delivered_eq, h.ot_aborted_eq,
      hd1, Bool.false_and, Bool.not_false, Bool.and_true]
    cases hab : sfe.aborted <;> simp
  | true =>
    have hall : ∀ i : Fin 2, (sfe.inputs i).isSome = true := by
      simpa only [SFEState.allSubmitted, decide_eq_true_eq] using h.del1_allSub hd1
    obtain ⟨v0, hs0⟩ := Option.isSome_iff_exists.mp (hall 0)
    obtain ⟨v1, hs1⟩ := Option.isSome_iff_exists.mp (hall 1)
    rw [otSFE_partyOutput_one_of_delivered hd1 hs0 hs1]
    simp only [OTState.receiverOutput, h.ot_delivered_eq, h.ot_aborted_eq, hd1, Bool.not_true,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    cases v0 with
    | inl msgs =>
      have hot0 : ot.senderMsgs = some msgs := (h.senderMsgs_some_iff msgs).mpr hs0
      cases v1 with
      | inl _ =>
        have hot1 : ot.receiverChoice = none :=
          Option.eq_none_iff_forall_ne_some.mpr fun b hr => by
            have := (h.receiverChoice_some_iff b).mp hr; rw [hs1] at this; cases this
        simp [hot0, hot1]
      | inr b =>
        have hot1 : ot.receiverChoice = some b := (h.receiverChoice_some_iff b).mpr hs1
        simp [hot0, hot1]
    | inr _ =>
      have hot0 : ot.senderMsgs = none :=
        Option.eq_none_iff_forall_ne_some.mpr fun msgs hm => by
          have := (h.senderMsgs_some_iff msgs).mp hm; rw [hs0] at this; cases this
      simp [hot0]

private theorem OTInSFECoupling.delivered_false_of_input_none {M : Type} {C : Finset (Fin 2)}
    {sfe : SFEState 2 (OTMessages M ⊕ Bool)} {sim : OTInSFESimState M} {ot : OTState M}
    (h : OTInSFECoupling C sfe sim ot) {i : Fin 2} (hi : (sfe.inputs i).isNone = true) :
    sfe.delivered 0 = false ∧ sfe.delivered 1 = false := by
  have hnotAll : sfe.allSubmitted = false := by
    simp only [SFEState.allSubmitted, decide_eq_false_iff_not, not_forall]
    exact ⟨i, by rw [Option.isNone_iff_eq_none] at hi; simp [hi]⟩
  refine ⟨?_, ?_⟩
  · cases h0 : sfe.delivered 0 with
    | false => rfl
    | true => have := h.del0_allSub h0; rw [hnotAll] at this; cases this
  · cases h1 : sfe.delivered 1 with
    | false => rfl
    | true => have := h.del1_allSub h1; rw [hnotAll] at this; cases this

private theorem sfe_runFrom_pure {M α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (a : α) (sfe : SFEState 2 (OTMessages M ⊕ Bool)) :
    (corruptRouter C ((otSFE M).toProtocol κ C)).runFrom (pure a) sfe = pure (a, sfe) :=
  Machine.runFrom_pure (corruptRouter C ((otSFE M).toProtocol κ C)) a sfe

private theorem sfe_runFrom_bind {M α β : Type} (κ : ℕ) (C : Finset (Fin 2))
    (p : ProbOracleComp
      (protocolSpec 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M))
        (RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2))
        (RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))) α)
    (k : α → ProbOracleComp
      (protocolSpec 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M))
        (RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2))
        (RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))) β)
    (sfe : SFEState 2 (OTMessages M ⊕ Bool)) :
    (corruptRouter C ((otSFE M).toProtocol κ C)).runFrom (p >>= k) sfe =
      (corruptRouter C ((otSFE M).toProtocol κ C)).runFrom p sfe >>= fun x =>
        (corruptRouter C ((otSFE M).toProtocol κ C)).runFrom (k x.1) x.2 :=
  Machine.runFrom_bind (corruptRouter C ((otSFE M).toProtocol κ C)) p k sfe

private theorem sfe_runFrom_map {M α β : Type} (κ : ℕ) (C : Finset (Fin 2))
    (f : α → β)
    (p : ProbOracleComp
      (protocolSpec 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M))
        (RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2))
        (RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))) α)
    (sfe : SFEState 2 (OTMessages M ⊕ Bool)) :
    (corruptRouter C ((otSFE M).toProtocol κ C)).runFrom (f <$> p) sfe =
      Prod.map f _root_.id <$> (corruptRouter C ((otSFE M).toProtocol κ C)).runFrom p sfe :=
  Machine.runFrom_map (corruptRouter C ((otSFE M).toProtocol κ C)) f p sfe

private theorem fot_runFrom_pure {M α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (a : α) (ot : OTState M) :
    (corruptRouter C ((fot M).toProtocol κ C)).runFrom (pure a) ot = pure (a, ot) :=
  Machine.runFrom_pure (corruptRouter C ((fot M).toProtocol κ C)) a ot

private theorem fot_runFrom_liftNet_pure {M α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (a : α) (ot : OTState M) :
    (corruptRouter C ((fot M).toProtocol κ C)).runFrom (liftNet (pure a)) ot = pure (a, ot) := by
  rw [liftNet, Machine.liftRightProgram_pure]
  exact fot_runFrom_pure κ C a ot

private theorem fot_map_runFrom_liftNet_pure {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    {r : RoutedNetR (OTOutput M)
      (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))}
    (sim : OTInSFESimState M) (ot : OTState M) :
    (fun (((r', sA), sP) : (_ × OTInSFESimState M) × OTState M) => (r', (sA, sP))) <$>
      (corruptRouter C ((fot M).toProtocol κ C)).runFrom (liftNet (pure (r, sim))) ot =
    pure (r, (sim, ot)) := by
  rw [fot_runFrom_liftNet_pure]
  exact map_pure _ _

private theorem fot_runFrom_bind {M α β : Type} (κ : ℕ) (C : Finset (Fin 2))
    (p : ProbOracleComp
      (protocolSpec 2 (OTInput M) (OTOutput M)
        (RoutedNetQ 2 (OTInput M) OTBackdoor)
        (RoutedNetR (OTOutput M) OTBackdoorReply)) α)
    (k : α → ProbOracleComp
      (protocolSpec 2 (OTInput M) (OTOutput M)
        (RoutedNetQ 2 (OTInput M) OTBackdoor)
        (RoutedNetR (OTOutput M) OTBackdoorReply)) β)
    (ot : OTState M) :
    (corruptRouter C ((fot M).toProtocol κ C)).runFrom (p >>= k) ot =
      (corruptRouter C ((fot M).toProtocol κ C)).runFrom p ot >>= fun x =>
        (corruptRouter C ((fot M).toProtocol κ C)).runFrom (k x.1) x.2 :=
  Machine.runFrom_bind (corruptRouter C ((fot M).toProtocol κ C)) p k ot

private theorem real_otInSFE_liftParty_pure {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    (out : Option (OTOutput M)) (sfe : SFEState 2 (OTMessages M ⊕ Bool)) :
    Equiv.prodAssoc _ _ _ <$> (corruptRouter C ((otSFE M).toProtocol κ C)).runFrom
        (liftParty (pure (out, ()))) sfe =
      pure (out, ((), sfe)) := by
  rw [liftParty, OracleComp.interpret_pure, sfe_runFrom_pure]
  exact map_pure _ _

private theorem real_otInSFE_liftParty_query_bind {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (inp : SFEInput (OTMessages M ⊕ Bool))
    (f : Option (SFEOutput (Unit ⊕ M)) → Option (OTOutput M))
    (sfe : SFEState 2 (OTMessages M ⊕ Bool)) :
    Equiv.prodAssoc _ _ _ <$> (corruptRouter C ((otSFE M).toProtocol κ C)).runFrom
        (liftParty (do
          let r ← ProbOracleComp.query
            (spec := partySpec 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M)))
            (i, inp)
          return (f r, ()))) sfe =
      (fun p => (f p.1, ((), p.2))) <$>
        ((corruptRouter C ((otSFE M).toProtocol κ C)).handle (.inl (i, inp))).run sfe := by
  simp only [liftParty, OracleComp.interpret_bind, OracleComp.interpret_pure,
    ProbOracleComp.interpret_query, queryParty, sfe_runFrom_bind, Machine.runFrom_pure]
  erw [Machine.runFrom_query, ← bind_pure_comp, ← bind_pure_comp, bind_assoc]
  simp only [pure_bind]
  rfl

private theorem real_otInSFE_handle_inl_of_notMem {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (x : OTInput M) (sfe : SFEState 2 (OTMessages M ⊕ Bool)) :
    ((corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).handle
        (.inl (i, x))).run ((), sfe) =
      Equiv.prodAssoc _ _ _ <$> (corruptRouter C ((otSFE M).toProtocol κ C)).runFrom
        (liftParty (((otInSFEHybrid M κ C).handle (.inl (i, x))).run ())) sfe := by
  rw [corruptRouter_handle_inl_of_notMem C _ hi]; rfl

private theorem real_otInSFE_handle_inr_inl {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : OTInput M) (sfe : SFEState 2 (OTMessages M ⊕ Bool)) :
    ((corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).handle
        (.inr (.inl (i, x)))).run ((), sfe) =
      pure (.inl none, ((), sfe)) := by
  by_cases hi : i ∈ C
  · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
    erw [StateT.run_map]
    change Prod.map Sum.inl _root_.id <$> (Equiv.prodAssoc _ _ _ <$>
      (corruptRouter C ((otSFE M).toProtocol κ C)).runFrom
        (liftParty (((otInSFEHybrid M κ C).handle (.inl (i, x))).run ())) sfe) = _
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> cases x
    · erw [real_otInSFE_liftParty_query_bind κ C 0 _ (fun _ => none) sfe,
        corruptRouter_handle_inl_of_mem C _ hi, StateT.run_pure, map_pure]; rfl
    · erw [real_otInSFE_liftParty_pure κ C none sfe, map_pure]; rfl
    · erw [real_otInSFE_liftParty_pure κ C none sfe, map_pure]; rfl
    · erw [real_otInSFE_liftParty_pure κ C none sfe, map_pure]; rfl
    · erw [real_otInSFE_liftParty_query_bind κ C 1 _ (fun _ => none) sfe,
        corruptRouter_handle_inl_of_mem C _ hi, StateT.run_pure, map_pure]; rfl
    · erw [real_otInSFE_liftParty_query_bind κ C 1 _ _ sfe,
        corruptRouter_handle_inl_of_mem C _ hi, StateT.run_pure, map_pure]; rfl
  · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]; rfl

private theorem real_otInSFE_handle_inr_inr_inr {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2))
    (sfe : SFEState 2 (OTMessages M ⊕ Bool)) :
    ((corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).handle
        (.inr (.inr (.inr subQ)))).run ((), sfe) =
      (fun p => (.inr (.inr p.1), ((), p.2))) <$>
        ((corruptRouter C ((otSFE M).toProtocol κ C)).handle (.inr subQ)).run sfe := by
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map]
  change Prod.map Sum.inr _root_.id <$> (Equiv.prodAssoc _ _ _ <$>
    (corruptRouter C ((otSFE M).toProtocol κ C)).runFrom
      ((StateT.lift (Sum.inr <$> queryAdv subQ)).run ()) sfe) = _
  simp only [StateT.run_lift, queryAdv, bind_pure_comp, Functor.map_map, sfe_runFrom_map]
  erw [Machine.runFrom_query]
  rfl

private theorem ideal_otInSFE_handle_inl_of_notMem {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (x : OTInput M) (sim : OTInSFESimState M) (ot : OTState M) :
    ((execMachine (fot M).toProtocol (otInSFESim M) κ C).handle (.inl (i, x))).run (sim, ot) =
      (fun p => (p.1, (sim, p.2))) <$> (((fot M).toProtocol κ C).handle (.inl (i, x))).run ot :=
  execMachine_handle_inl_of_notMem (fot M).toProtocol (otInSFESim M) κ C hi x (sim, ot)

private theorem ideal_otInSFE_handle_inr {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 (OTInput M)
      (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
    (sim : OTInSFESimState M) (ot : OTState M) :
    ((execMachine (fot M).toProtocol (otInSFESim M) κ C).handle (.inr q)).run (sim, ot) =
      (fun (((r, sA), sP) : (_ × OTInSFESimState M) × OTState M) => (r, (sA, sP))) <$>
        (corruptRouter C ((fot M).toProtocol κ C)).runFrom
          (liftNet (((otInSFESim M κ C).handle q).run sim)) ot :=
  rfl

private theorem fot_runFrom_liftNet_queryNet_bind {M α : Type} (κ : ℕ) (C : Finset (Fin 2))
    (nq : RoutedNetQ 2 (OTInput M) OTBackdoor)
    (k : RoutedNetR (OTOutput M) OTBackdoorReply →
      ProbOracleComp (netSpec (RoutedNetQ 2 (OTInput M) OTBackdoor)
        (RoutedNetR (OTOutput M) OTBackdoorReply)) α)
    {ot ot₁ : OTState M} {r₀ : RoutedNetR (OTOutput M) OTBackdoorReply}
    (hstep : ((corruptRouter C ((fot M).toProtocol κ C)).handle (.inr nq)).run ot =
      pure (r₀, ot₁)) :
    (corruptRouter C ((fot M).toProtocol κ C)).runFrom
        (liftNet (queryNet (NetR := RoutedNetR (OTOutput M) OTBackdoorReply) nq >>= k)) ot =
      (corruptRouter C ((fot M).toProtocol κ C)).runFrom (liftNet (k r₀)) ot₁ := by
  rw [liftNet, queryNet, Machine.liftRightProgram_bind, Machine.liftRightProgram_query,
    fot_runFrom_bind]
  erw [Machine.runFrom_query, hstep, pure_bind]

private theorem fot_handle_backdoor_query {M : Type} (κ : ℕ) (C : Finset (Fin 2)) (ot : OTState M) :
    ((corruptRouter C ((fot M).toProtocol κ C)).handle (.inr (.inr .query))).run ot =
      pure (.inr (.status ot.status), ot) := rfl

private theorem fot_handle_backdoor_deliver {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    (ot : OTState M) :
    ((corruptRouter C ((fot M).toProtocol κ C)).handle (.inr (.inr .deliver))).run ot =
      pure (.inr .ack,
        if ot.senderMsgs.isSome && ot.receiverChoice.isSome && !ot.aborted then
          { ot with delivered := true }
        else ot) := by
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map]
  simp only [IdealFunctionality.toProtocol, fot, StateT.run]
  split_ifs <;> rfl

private theorem fot_handle_backdoor_abort {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    (ot : OTState M) :
    ((corruptRouter C ((fot M).toProtocol κ C)).handle (.inr (.inr .abort))).run ot =
      pure (.inr .ack, if !ot.delivered then { ot with aborted := true } else ot) := by
  rw [corruptRouter_handle_inr_inr]
  erw [StateT.run_map]
  simp only [IdealFunctionality.toProtocol, fot, StateT.run]
  split_ifs <;> rfl

private theorem real_otInSFE_liftParty_input {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (val : OTMessages M ⊕ Bool)
    (sfe : SFEState 2 (OTMessages M ⊕ Bool)) :
    Equiv.prodAssoc _ _ _ <$> (corruptRouter C ((otSFE M).toProtocol κ C)).runFrom
        (liftParty (do
          let _ ← ProbOracleComp.query
            (spec := partySpec 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M)))
            (i, .input val)
          return ((none : Option (OTOutput M)), ()))) sfe =
      pure ((none : Option (OTOutput M)), ((),
        if (sfe.inputs i).isNone then
          { sfe with inputs := Function.update sfe.inputs i (some val) }
        else sfe)) := by
  rw [real_otInSFE_liftParty_query_bind κ C i (.input val) (fun _ => none) sfe,
    corruptRouter_handle_inl_of_notMem C _ hi]
  simp only [otSFE, IdealFunctionality.toProtocol, fsfe, StateT.run]
  split_ifs <;> rfl

private theorem real_otInSFE_subParty_input_none {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (val : OTMessages M ⊕ Bool)
    {sfe : SFEState 2 (OTMessages M ⊕ Bool)} (hnone : (sfe.inputs i).isNone = true) :
    ((corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).handle
        (.inr (.inr (.inr (.inl (i, .input val)))))).run ((), sfe) =
      pure (.inr (.inr (.inl none)),
        ((), { sfe with inputs := Function.update sfe.inputs i (some val) })) := by
  rw [real_otInSFE_handle_inr_inr_inr, corruptRouter_handle_inr_inl_of_mem C _ hi]
  erw [StateT.run_map]
  simp only [otSFE, IdealFunctionality.toProtocol, fsfe, StateT.run, hnone, ↓reduceIte,
    ProbOracleComp.sample_pure]
  rfl

private theorem real_otInSFE_subParty_input_some {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (val : OTMessages M ⊕ Bool)
    {sfe : SFEState 2 (OTMessages M ⊕ Bool)} (hnone : (sfe.inputs i).isNone = false) :
    ((corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).handle
        (.inr (.inr (.inr (.inl (i, .input val)))))).run ((), sfe) =
      pure (.inr (.inr (.inl none)), ((), sfe)) := by
  rw [real_otInSFE_handle_inr_inr_inr, corruptRouter_handle_inr_inl_of_mem C _ hi]
  erw [StateT.run_map]
  simp only [otSFE, IdealFunctionality.toProtocol, fsfe, StateT.run, hnone, Bool.false_eq_true,
    ↓reduceIte, ProbOracleComp.sample_pure]
  rfl

private theorem OTInSFECoupling.update_input {M : Type} {C : Finset (Fin 2)}
    {sfe : SFEState 2 (OTMessages M ⊕ Bool)} {sim : OTInSFESimState M} {ot : OTState M}
    (h : OTInSFECoupling C sfe sim ot) {i : Fin 2} (hnone : (sfe.inputs i).isNone = true)
    (val : OTMessages M ⊕ Bool) (hhon : i ∉ C → otInputMatches i val = true) :
    OTInSFECoupling C { sfe with inputs := Function.update sfe.inputs i (some val) }
      (if i ∈ C then sim.setCorruptIn i (some val) else sim) (ot.setInput i val) := by
  obtain ⟨hd0, hd1⟩ := h.delivered_false_of_input_none hnone
  have hotNone : ot.sfeInput i = none := by
    rw [Option.isNone_iff_eq_none] at hnone
    by_cases hi : i ∈ C
    · rw [(h.in_corrupt i hi).2, hnone]; rfl
    · rw [← h.in_honest i hi, hnone]
  have hotSelf : (ot.setInput i val).sfeInput i = (some val).filter (otInputMatches i) := by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> cases val <;>
      simp only [OTState.setInput, OTState.sfeInput, otInputMatches, Option.filter, ↓reduceIte,
        (by decide : (1 : Fin 2) ≠ 0)] at hotNone ⊢ <;> first | rfl | exact hotNone
  have hotNe : ∀ {j : Fin 2}, j ≠ i → (ot.setInput i val).sfeInput j = ot.sfeInput j :=
    fun {j} hji => by
      rcases fin2_eq_zero_or_one i with rfl | rfl <;>
        rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        first | exact absurd rfl hji | cases val <;> rfl
  have hotFlags : (ot.setInput i val).delivered = ot.delivered ∧
      (ot.setInput i val).aborted = ot.aborted := by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> cases val <;> exact ⟨rfl, rfl⟩
  have hsimFlags : (if i ∈ C then sim.setCorruptIn i (some val) else sim).sfeDel0 = sim.sfeDel0 ∧
      (if i ∈ C then sim.setCorruptIn i (some val) else sim).sfeDel1 = sim.sfeDel1 ∧
      (if i ∈ C then sim.setCorruptIn i (some val) else sim).sfeAborted = sim.sfeAborted := by
    split_ifs <;> first | exact ⟨rfl, rfl, rfl⟩ |
      (rcases fin2_eq_zero_or_one i with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩)
  refine ⟨fun j hj => ?_, fun j hj => ?_, hsimFlags.1.trans h.del0_eq,
    hsimFlags.2.1.trans h.del1_eq, hsimFlags.2.2.trans h.aborted_eq,
    fun h0d => (by rw [hd0] at h0d; cases h0d), fun h1d => (by rw [hd1] at h1d; cases h1d),
    by simpa only [hotFlags.1, hd1, Bool.false_and] using h.ot_delivered_eq,
    hotFlags.2.trans h.ot_aborted_eq⟩
  · by_cases hji : j = i
    · subst hji; simp only [Function.update_self, hj, ↓reduceIte, hotSelf, and_true]
      rcases fin2_eq_zero_or_one j with rfl | rfl <;>
        simp [OTInSFESimState.setCorruptIn, OTInSFESimState.corruptIn]
    · simp only [Function.update_of_ne hji, hotNe hji]
      split_ifs with hi
      · have : (sim.setCorruptIn i (some val)).corruptIn j = sim.corruptIn j := by
          rcases fin2_eq_zero_or_one i with rfl | rfl <;>
            rcases fin2_eq_zero_or_one j with rfl | rfl <;>
            first | exact absurd rfl hji |
              simp [OTInSFESimState.setCorruptIn, OTInSFESimState.corruptIn]
        rw [this]; exact h.in_corrupt j hj
      · exact h.in_corrupt j hj
  · by_cases hji : j = i
    · subst hji; simp only [Function.update_self, hotSelf, Option.filter_some, hhon hj, ↓reduceIte]
    · simp only [Function.update_of_ne hji, hotNe hji]; exact h.in_honest j hj

private theorem otInSFE_step_party_honest_input {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (x : OTInput M) (val : OTMessages M ⊕ Bool)
    (hm : otInputMatches i val = true)
    {sfe : SFEState 2 (OTMessages M ⊕ Bool)} {sim : OTInSFESimState M} {ot : OTState M}
    (h : OTInSFECoupling C sfe sim ot)
    (hrealHyb : ((otInSFEHybrid M κ C).handle (.inl (i, x))).run () = do
      let _ ← ProbOracleComp.query
        (spec := partySpec 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M)))
        (i, .input val)
      return (none, ()))
    (hidealFot : (((fot M).toProtocol κ C).handle (.inl (i, x))).run ot =
      pure (none, if (ot.sfeInput i).isNone then ot.setInput i val else ot)) :
    ∃ (r : Option (OTOutput M)) (sfe' : SFEState 2 (OTMessages M ⊕ Bool))
      (sim' : OTInSFESimState M) (ot' : OTState M),
      ((corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).handle
          (.inl (i, x))).run ((), sfe) = pure (r, ((), sfe')) ∧
      ((execMachine (fot M).toProtocol (otInSFESim M) κ C).handle
          (.inl (i, x))).run (sim, ot) = pure (r, (sim', ot')) ∧
      OTInSFECoupling C sfe' sim' ot' := by
  have hreal0 :
      ((corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).handle
          (.inl (i, x))).run ((), sfe) =
        pure (none, ((), if (sfe.inputs i).isNone then
          { sfe with inputs := Function.update sfe.inputs i (some val) } else sfe)) := by
    rw [real_otInSFE_handle_inl_of_notMem κ C hi, hrealHyb]
    exact real_otInSFE_liftParty_input κ C hi val sfe
  have hideal0 :
      ((execMachine (fot M).toProtocol (otInSFESim M) κ C).handle
          (.inl (i, x))).run (sim, ot) =
        pure (none, (sim, if (ot.sfeInput i).isNone then ot.setInput i val else ot)) := by
    rw [ideal_otInSFE_handle_inl_of_notMem κ C hi, hidealFot]
    exact map_pure _ _
  have hin : (sfe.inputs i).isNone = (ot.sfeInput i).isNone := by rw [h.in_honest i hi]
  by_cases hnone : (ot.sfeInput i).isNone
  · have hnoneSfe : (sfe.inputs i).isNone = true := hin.trans hnone
    have hupd := h.update_input hnoneSfe val (fun _ => hm)
    simp only [hi, ↓reduceIte] at hupd
    refine ⟨none, { sfe with inputs := Function.update sfe.inputs i (some val) }, sim,
      ot.setInput i val, ?_, ?_, hupd⟩
    · simp only [hreal0, hnoneSfe, ↓reduceIte]; rfl
    · simp only [hideal0, hnone, ↓reduceIte]; rfl
  · have hnoneF : (ot.sfeInput i).isNone = false := Bool.eq_false_iff.mpr hnone
    have hnoneSfe : (sfe.inputs i).isNone = false := hin.trans hnoneF
    refine ⟨none, sfe, sim, ot, ?_, ?_, h⟩
    · simp only [hreal0, hnoneSfe, Bool.false_eq_true, ↓reduceIte]; rfl
    · simp only [hideal0, hnoneF, Bool.false_eq_true, ↓reduceIte]; rfl

private theorem otInSFE_step_party {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : OTInput M)
    {sfe : SFEState 2 (OTMessages M ⊕ Bool)} {sim : OTInSFESimState M} {ot : OTState M}
    (h : OTInSFECoupling C sfe sim ot) :
    ∃ (r : Option (OTOutput M)) (sfe' : SFEState 2 (OTMessages M ⊕ Bool))
      (sim' : OTInSFESimState M) (ot' : OTState M),
      ((corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).handle
          (.inl (i, x))).run ((), sfe) = pure (r, ((), sfe')) ∧
      ((execMachine (fot M).toProtocol (otInSFESim M) κ C).handle
          (.inl (i, x))).run (sim, ot) = pure (r, (sim', ot')) ∧
      OTInSFECoupling C sfe' sim' ot' := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  by_cases hi : i ∈ C
  · refine ⟨none, sfe, sim, ot, ?_, ?_, h⟩
    · rw [corruptRouter_handle_inl_of_mem C _ hi]; rfl
    · rw [execMachine_handle_inl_of_mem _ _ _ _ hi]; rfl
  · rcases fin2_eq_zero_or_one i with rfl | rfl
    · have h0 : (0 : Fin 2) ∉ C := hi
      cases x with
      | send msgs =>
        refine otInSFE_step_party_honest_input κ C h0 (.send msgs) (.inl msgs) rfl h rfl ?_
        simp only [IdealFunctionality.toProtocol, fot, StateT.run, OTState.sfeInput,
          OTState.setInput, ↓reduceIte, Option.isNone_map]
        split_ifs <;> rfl
      | choose _ | query =>
        refine ⟨none, sfe, sim, ot, ?_, ?_, h⟩
        · rw [real_otInSFE_handle_inl_of_notMem κ C h0]
          exact real_otInSFE_liftParty_pure κ C none sfe
        · rw [ideal_otInSFE_handle_inl_of_notMem κ C h0]
          simp only [IdealFunctionality.toProtocol, fot, StateT.run, ↓reduceIte,
            ProbOracleComp.sample_pure, map_pure]; rfl
    · have h1 : (1 : Fin 2) ∉ C := hi
      cases x with
      | send _ =>
        refine ⟨none, sfe, sim, ot, ?_, ?_, h⟩
        · rw [real_otInSFE_handle_inl_of_notMem κ C h1]
          exact real_otInSFE_liftParty_pure κ C none sfe
        · rw [ideal_otInSFE_handle_inl_of_notMem κ C h1]
          simp only [IdealFunctionality.toProtocol, fot, StateT.run, h10, ↓reduceIte,
            ProbOracleComp.sample_pure, map_pure]; rfl
      | choose b =>
        refine otInSFE_step_party_honest_input κ C h1 (.choose b) (.inr b) rfl h rfl ?_
        simp only [IdealFunctionality.toProtocol, fot, StateT.run, OTState.sfeInput,
          OTState.setInput, h10, ↓reduceIte, Option.isNone_map]
        split_ifs <;> rfl
      | query =>
        refine ⟨ot.receiverOutput, sfe, sim, ot, ?_, ?_, h⟩
        · rw [real_otInSFE_handle_inl_of_notMem κ C h1]
          erw [real_otInSFE_liftParty_query_bind κ C 1 _ _ sfe,
            corruptRouter_handle_inl_of_notMem C _ h1]
          simp only [otSFE, IdealFunctionality.toProtocol, fsfe, StateT.run,
            ProbOracleComp.sample_pure]
          erw [map_pure]
          change pure ((match sfe.partyOutput (otEvalFn M) 1 with
            | some (.output (.inr m)) => some (.delivered m)
            | some .aborted => some .aborted
            | _ => none), ((), sfe)) = pure (ot.receiverOutput, ((), sfe))
          rw [h.partyOutput_one_map]
        · rw [ideal_otInSFE_handle_inl_of_notMem κ C h1]
          simp only [IdealFunctionality.toProtocol, fot, StateT.run, h10, ↓reduceIte,
            ProbOracleComp.sample_pure, map_pure]; rfl

private theorem ideal_otInSFE_subParty_input_none {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (val : OTMessages M ⊕ Bool)
    {sim : OTInSFESimState M} {ot : OTState M}
    (hsim : (sim.corruptIn i).isNone = true) (hot : ot.sfeInput i = none) :
    ((execMachine (fot M).toProtocol (otInSFESim M) κ C).handle
        (.inr (.inr (.inr (.inl (i, .input val)))))).run (sim, ot) =
      pure (.inr (.inr (.inl none)), (sim.setCorruptIn i (some val), ot.setInput i val)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [ideal_otInSFE_handle_inr]
  rcases fin2_eq_zero_or_one i with rfl | rfl
  · simp only [OTInSFESimState.corruptIn, ↓reduceIte] at hsim
    simp only [OTState.sfeInput, ↓reduceIte, Option.map_eq_none_iff] at hot
    dsimp only [otInSFESim, StateT.run]
    simp only [hi, ↓reduceIte, hsim, OTInSFESimState.setCorruptIn, OTState.setInput]
    cases val with
    | inl msgs =>
      rw [fot_runFrom_liftNet_queryNet_bind κ C (.inl (0, .send msgs)) _ (ot := ot) (by
        rw [corruptRouter_handle_inr_inl_of_mem C _ hi]; erw [StateT.run_map]
        simp only [IdealFunctionality.toProtocol, fot, StateT.run, ↓reduceIte, hot,
          Option.isNone_none, ProbOracleComp.sample_pure]; rfl)]
      exact fot_map_runFrom_liftNet_pure κ C _ _
    | inr b => exact fot_map_runFrom_liftNet_pure κ C _ _
  · simp only [OTInSFESimState.corruptIn, h10, ↓reduceIte] at hsim
    simp only [OTState.sfeInput, h10, ↓reduceIte, Option.map_eq_none_iff] at hot
    dsimp only [otInSFESim, StateT.run]
    simp only [hi, h10, ↓reduceIte, hsim, OTInSFESimState.setCorruptIn, OTState.setInput]
    cases val with
    | inr b =>
      rw [fot_runFrom_liftNet_queryNet_bind κ C (.inl (1, .choose b)) _ (ot := ot) (by
        rw [corruptRouter_handle_inr_inl_of_mem C _ hi]; erw [StateT.run_map]
        simp only [IdealFunctionality.toProtocol, fot, StateT.run, h10, ↓reduceIte, hot,
          Option.isNone_none, ProbOracleComp.sample_pure]; rfl)]
      exact fot_map_runFrom_liftNet_pure κ C _ _
    | inl msgs => exact fot_map_runFrom_liftNet_pure κ C _ _

private theorem otInSFE_step_subParty {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (inp : SFEInput (OTMessages M ⊕ Bool))
    {sfe : SFEState 2 (OTMessages M ⊕ Bool)} {sim : OTInSFESimState M} {ot : OTState M}
    (h : OTInSFECoupling C sfe sim ot) :
    ∃ (r : RoutedNetR (OTOutput M)
        (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2)))
      (sfe' : SFEState 2 (OTMessages M ⊕ Bool))
      (sim' : OTInSFESimState M) (ot' : OTState M),
      ((corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).handle
          (.inr (.inr (.inr (.inl (i, inp)))))).run ((), sfe) = pure (r, ((), sfe')) ∧
      ((execMachine (fot M).toProtocol (otInSFESim M) κ C).handle
          (.inr (.inr (.inr (.inl (i, inp)))))).run (sim, ot) = pure (r, (sim', ot')) ∧
      OTInSFECoupling C sfe' sim' ot' := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  by_cases hi : i ∈ C
  · cases inp with
    | input val =>
      by_cases hnone : (sfe.inputs i).isNone
      · obtain ⟨hc, hot⟩ := h.in_corrupt i hi
        have hsim : (sim.corruptIn i).isNone = true := hc.symm ▸ hnone
        have hotNone : ot.sfeInput i = none := by
          rw [Option.isNone_iff_eq_none] at hnone; rw [hot, hnone]; rfl
        have hupd := h.update_input hnone val (fun hin => absurd hi hin)
        simp only [hi, ↓reduceIte] at hupd
        exact ⟨.inr (.inr (.inl none)),
          { sfe with inputs := Function.update sfe.inputs i (some val) },
          sim.setCorruptIn i (some val), ot.setInput i val,
          real_otInSFE_subParty_input_none κ C hi val hnone,
          ideal_otInSFE_subParty_input_none κ C hi val hsim hotNone, hupd⟩
      · have hnoneF : (sfe.inputs i).isNone = false := Bool.eq_false_iff.mpr hnone
        have hsim : (sim.corruptIn i).isNone = false := (h.in_corrupt i hi).1.symm ▸ hnoneF
        refine ⟨.inr (.inr (.inl none)), sfe, sim, ot,
          real_otInSFE_subParty_input_some κ C hi val hnoneF, ?_, h⟩
        rw [ideal_otInSFE_handle_inr]
        rcases fin2_eq_zero_or_one i with rfl | rfl
        · simp only [OTInSFESimState.corruptIn, ↓reduceIte] at hsim
          simp only [otInSFESim, StateT.run, hi, ↓reduceIte, hsim, Bool.false_eq_true]
          exact fot_map_runFrom_liftNet_pure κ C _ _
        · simp only [OTInSFESimState.corruptIn, h10, ↓reduceIte] at hsim
          simp only [otInSFESim, StateT.run, hi, h10, ↓reduceIte, hsim, Bool.false_eq_true]
          exact fot_map_runFrom_liftNet_pure κ C _ _
    | query =>
      have hrealQ :
          ((corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).handle
            (.inr (.inr (.inr (.inl (i, .query)))))).run ((), sfe) =
            pure (.inr (.inr (.inl (sfe.partyOutput (otEvalFn M) i))), ((), sfe)) := by
        rw [real_otInSFE_handle_inr_inr_inr, corruptRouter_handle_inr_inl_of_mem C _ hi]
        erw [StateT.run_map]
        simp only [otSFE, IdealFunctionality.toProtocol, fsfe, StateT.run,
          ProbOracleComp.sample_pure]
        rfl
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · have h0 : (0 : Fin 2) ∈ C := hi
        have hout0 : sfe.partyOutput (otEvalFn M) 0 =
            if sim.sfeDel0 then some (.output (.inl ()))
            else if sim.sfeAborted then some .aborted
            else none := by
          rw [h.del0_eq, h.aborted_eq]
          cases hd0 : sfe.delivered 0 with
          | false => simp [SFEState.partyOutput, hd0]
          | true =>
            simpa only [↓reduceIte] using
              otSFE_partyOutput_zero_of_delivered hd0 (h.del0_allSub hd0)
        refine ⟨.inr (.inr (.inl (sfe.partyOutput (otEvalFn M) 0))), sfe, sim, ot, hrealQ, ?_, h⟩
        rw [ideal_otInSFE_handle_inr, hout0]
        simp only [otInSFESim, StateT.run, h0, ↓reduceIte]
        exact fot_map_runFrom_liftNet_pure κ C _ _
      · have h1 : (1 : Fin 2) ∈ C := hi
        cases hd1 : sfe.delivered 1 with
        | false =>
          have hsimD1 : sim.sfeDel1 = false := h.del1_eq.trans hd1
          refine ⟨.inr (.inr (.inl (sfe.partyOutput (otEvalFn M) 1))), sfe, sim, ot, hrealQ, ?_, h⟩
          rw [ideal_otInSFE_handle_inr]
          simp only [otInSFESim, StateT.run, h1, h10, ↓reduceIte, hsimD1, Bool.false_eq_true,
            SFEState.partyOutput, hd1, h.aborted_eq]
          cases sfe.aborted <;>
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact fot_map_runFrom_liftNet_pure κ C _ _
        | true =>
          have hsimD1 : sim.sfeDel1 = true := h.del1_eq.trans hd1
          have hall : ∀ j : Fin 2, (sfe.inputs j).isSome = true := by
            simpa only [SFEState.allSubmitted, decide_eq_true_eq] using h.del1_allSub hd1
          have hwf0 : sim.wf0 C = ot.senderMsgs.isSome := by
            simpa only [↓reduceIte] using h.wf_eq (hall 0)
          have hwf1 : sim.wf1 C = ot.receiverChoice.isSome := by
            simpa only [h10, ↓reduceIte] using h.wf_eq (hall 1)
          by_cases hwf : sim.wf0 C && sim.wf1 C
          · have hboth : (ot.senderMsgs.isSome && ot.receiverChoice.isSome) = true := by
              rwa [hwf0, hwf1] at hwf
            cases hot0 : ot.senderMsgs with
            | none => simp [hot0] at hboth
            | some msgs =>
              cases hot1 : ot.receiverChoice with
              | none => simp [hot1] at hboth
              | some b =>
                have hs0 : sfe.inputs 0 = some (.inl msgs) := (h.senderMsgs_some_iff msgs).mp hot0
                have hs1 : sfe.inputs 1 = some (.inr b) := (h.receiverChoice_some_iff b).mp hot1
                have hotDel : ot.delivered = true := by
                  simpa only [hd1, hot0, hot1, Option.isSome_some, Bool.and_self] using
                    h.ot_delivered_eq
                have hotAb : ot.aborted = false := by
                  simpa only [hd1, Bool.not_true, Bool.and_false] using h.ot_aborted_eq
                have hout1 :
                    sfe.partyOutput (otEvalFn M) 1 = some (.output (.inr (msgs.select b))) :=
                  otSFE_partyOutput_one_of_delivered hd1 hs0 hs1
                refine ⟨.inr (.inr (.inl (sfe.partyOutput (otEvalFn M) 1))), sfe, sim, ot,
                  hrealQ, ?_, h⟩
                rw [ideal_otInSFE_handle_inr, hout1]
                dsimp only [otInSFESim, StateT.run]
                simp only [h1, h10, ↓reduceIte, hsimD1, hwf]
                rw [fot_runFrom_liftNet_queryNet_bind κ C (.inl (1, .query)) _ (by
                  rw [corruptRouter_handle_inr_inl_of_mem C _ h1]; erw [StateT.run_map]
                  simp only [IdealFunctionality.toProtocol, fot, StateT.run, h10, ↓reduceIte,
                    OTState.receiverOutput, hotAb, hotDel, hot0, hot1, Bool.false_eq_true,
                    ProbOracleComp.sample_pure]; rfl)]
                exact fot_map_runFrom_liftNet_pure κ C _ _
          · have hwfF : (sim.wf0 C && sim.wf1 C) = false := Bool.eq_false_iff.mpr hwf
            have hnotBoth : (ot.senderMsgs.isSome && ot.receiverChoice.isSome) = false := by
              rwa [hwf0, hwf1] at hwfF
            have hout1 : sfe.partyOutput (otEvalFn M) 1 = some (.output (.inl ())) := by
              obtain ⟨v0, hs0⟩ := Option.isSome_iff_exists.mp (hall 0)
              obtain ⟨v1, hs1⟩ := Option.isSome_iff_exists.mp (hall 1)
              rw [otSFE_partyOutput_one_of_delivered hd1 hs0 hs1]
              cases v0 with
              | inr _ => rfl
              | inl msgs =>
                cases v1 with
                | inl _ => rfl
                | inr b =>
                  have := (h.senderMsgs_some_iff msgs).mpr hs0
                  have := (h.receiverChoice_some_iff b).mpr hs1
                  simp_all
            refine ⟨.inr (.inr (.inl (sfe.partyOutput (otEvalFn M) 1))), sfe, sim, ot,
              hrealQ, ?_, h⟩
            rw [ideal_otInSFE_handle_inr, hout1]
            simp only [otInSFESim, StateT.run, h1, h10, ↓reduceIte, hsimD1, hwfF,
              Bool.false_eq_true]
            exact fot_map_runFrom_liftNet_pure κ C _ _
  · refine ⟨.inr (.inr (.inl none)), sfe, sim, ot, ?_, ?_, h⟩
    · rw [real_otInSFE_handle_inr_inr_inr, corruptRouter_handle_inr_inl_of_notMem C _ hi]; rfl
    · rw [ideal_otInSFE_handle_inr]
      cases inp <;>
        · simp only [otInSFESim, StateT.run, hi, ↓reduceIte]
          exact fot_map_runFrom_liftNet_pure κ C _ _

private theorem otInSFE_step_subBackdoor {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    (bq : SFEBackdoor 2)
    {sfe : SFEState 2 (OTMessages M ⊕ Bool)} {sim : OTInSFESimState M} {ot : OTState M}
    (h : OTInSFECoupling C sfe sim ot) :
    ∃ (r : RoutedNetR (OTOutput M)
        (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2)))
      (sfe' : SFEState 2 (OTMessages M ⊕ Bool))
      (sim' : OTInSFESimState M) (ot' : OTState M),
      ((corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).handle
          (.inr (.inr (.inr (.inr bq))))).run ((), sfe) = pure (r, ((), sfe')) ∧
      ((execMachine (fot M).toProtocol (otInSFESim M) κ C).handle
          (.inr (.inr (.inr (.inr bq))))).run (sim, ot) = pure (r, (sim', ot')) ∧
      OTInSFECoupling C sfe' sim' ot' := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  cases bq with
  | query =>
    have hst :
        ({ submitted := fun i : Fin 2 =>
            if i = 0 then
              if (0 : Fin 2) ∈ C then sim.corruptIn0.isSome else ot.status.senderReady
            else
              if (1 : Fin 2) ∈ C then sim.corruptIn1.isSome else ot.status.receiverReady
           delivered := fun i : Fin 2 => if i = 0 then sim.sfeDel0 else sim.sfeDel1
           aborted := sim.sfeAborted } : SFEStatus 2) = sfe.status := by
      cases sfe with | mk inputs del ab =>
      simp only [SFEState.status, OTState.status] at h ⊢
      congr 1
      · funext i; rcases fin2_eq_zero_or_one i with rfl | rfl
        · simpa only [OTInSFESimState.corruptIn, OTState.sfeInput, ↓reduceIte,
            Option.isSome_map] using h.sub_eq 0
        · simpa only [OTInSFESimState.corruptIn, OTState.sfeInput, h10, ↓reduceIte,
            Option.isSome_map] using h.sub_eq 1
      · funext i; rcases fin2_eq_zero_or_one i with rfl | rfl
        · simpa only [↓reduceIte] using h.del0_eq
        · simpa only [h10, ↓reduceIte] using h.del1_eq
      · exact h.aborted_eq
    refine ⟨.inr (.inr (.inr (.status sfe.status))), sfe, sim, ot, ?_, ?_, h⟩
    · rw [real_otInSFE_handle_inr_inr_inr, corruptRouter_handle_inr_inr]
      erw [StateT.run_map]
      simp only [otSFE, IdealFunctionality.toProtocol, fsfe, StateT.run, ProbOracleComp.sample_pure]
      rfl
    · rw [ideal_otInSFE_handle_inr]
      dsimp only [otInSFESim, StateT.run]
      rw [fot_runFrom_liftNet_queryNet_bind κ C (.inr .query) _ (fot_handle_backdoor_query κ C ot)]
      simp only [hst]
      exact fot_map_runFrom_liftNet_pure κ C _ _
  | deliver j =>
    have hcondSim :
        ((if (0 : Fin 2) ∈ C then sim.corruptIn0.isSome else ot.status.senderReady) &&
          (if (1 : Fin 2) ∈ C then sim.corruptIn1.isSome else ot.status.receiverReady) &&
          !sim.sfeAborted) = (sfe.allSubmitted && !sfe.aborted) := by
      simp only [OTState.status, h.allSub_eq, h.aborted_eq]
    have hidealStep :
        ((execMachine (fot M).toProtocol (otInSFESim M) κ C).handle
            (.inr (.inr (.inr (.inr (.deliver j)))))).run (sim, ot) =
          (fun (((r, sA), sP) : (_ × OTInSFESimState M) × OTState M) => (r, (sA, sP))) <$>
            (corruptRouter C ((fot M).toProtocol κ C)).runFrom
              (liftNet (if sfe.allSubmitted && !sfe.aborted then
                if j = 0 then pure (.inr (.inr (.inr .ack)), { sim with sfeDel0 := true })
                else if sim.wf0 C && sim.wf1 C then do
                  let _ ← queryNet (NetR := RoutedNetR (OTOutput M) OTBackdoorReply) (.inr .deliver)
                  return (.inr (.inr (.inr .ack)), { sim with sfeDel1 := true })
                else pure (.inr (.inr (.inr .ack)), { sim with sfeDel1 := true })
              else pure (.inr (.inr (.inr .ack)), sim))) ot := by
      rw [ideal_otInSFE_handle_inr]
      dsimp only [otInSFESim, StateT.run]
      rw [fot_runFrom_liftNet_queryNet_bind κ C (.inr .query) _ (fot_handle_backdoor_query κ C ot)]
      dsimp only
      rw [hcondSim]
    have hrealStep :
        ((corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).handle
            (.inr (.inr (.inr (.inr (.deliver j)))))).run ((), sfe) =
          pure (.inr (.inr (.inr .ack)),
            ((), if sfe.allSubmitted && !sfe.aborted then
              { sfe with delivered := Function.update sfe.delivered j true } else sfe)) := by
      rw [real_otInSFE_handle_inr_inr_inr, corruptRouter_handle_inr_inr]
      erw [StateT.run_map]
      simp only [otSFE, IdealFunctionality.toProtocol, fsfe, StateT.run]
      split_ifs <;> rfl
    by_cases hcond : sfe.allSubmitted && !sfe.aborted
    · obtain ⟨hall, hnotAb'⟩ := (Bool.and_eq_true _ _).mp hcond
      have hnotAb : sfe.aborted = false := by simpa using hnotAb'
      simp only [hcond, ↓reduceIte] at hrealStep hidealStep
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · refine ⟨.inr (.inr (.inr .ack)),
          { sfe with delivered := Function.update sfe.delivered 0 true },
          { sim with sfeDel0 := true }, ot, hrealStep, ?_, ?_⟩
        · rw [hidealStep]
          simp only [↓reduceIte]
          exact fot_map_runFrom_liftNet_pure κ C _ _
        · refine ⟨h.in_corrupt, h.in_honest, by simp [Function.update_self],
            by simpa only [Function.update_of_ne h10] using h.del1_eq,
            h.aborted_eq, fun _ => hall,
            fun h1d => h.del1_allSub (by simpa only [Function.update_of_ne h10] using h1d),
            by simpa only [Function.update_of_ne h10] using h.ot_delivered_eq,
            by simpa only [Function.update_of_ne h10] using h.ot_aborted_eq⟩
      · have hall' : ∀ i : Fin 2, (sfe.inputs i).isSome = true := by
          simpa only [SFEState.allSubmitted, decide_eq_true_eq] using hall
        have hwf0 : sim.wf0 C = ot.senderMsgs.isSome := by
          simpa only [↓reduceIte] using h.wf_eq (hall' 0)
        have hwf1 : sim.wf1 C = ot.receiverChoice.isSome := by
          simpa only [h10, ↓reduceIte] using h.wf_eq (hall' 1)
        have hotAb : ot.aborted = false := by
          simpa only [hnotAb, Bool.false_and] using h.ot_aborted_eq
        by_cases hwf : sim.wf0 C && sim.wf1 C
        · have hboth : (ot.senderMsgs.isSome && ot.receiverChoice.isSome) = true := by
            rwa [hwf0, hwf1] at hwf
          refine ⟨.inr (.inr (.inr .ack)),
            { sfe with delivered := Function.update sfe.delivered 1 true },
            { sim with sfeDel1 := true }, { ot with delivered := true }, hrealStep, ?_, ?_⟩
          · rw [hidealStep]
            simp only [h10, ↓reduceIte, hwf]
            rw [fot_runFrom_liftNet_queryNet_bind κ C (.inr .deliver) _
              (fot_handle_backdoor_deliver κ C ot)]
            simp only [hboth, hotAb, Bool.not_false, Bool.and_self, ↓reduceIte]
            exact fot_map_runFrom_liftNet_pure κ C _ _
          · refine ⟨h.in_corrupt, h.in_honest,
              by simpa only [Function.update_of_ne h01] using h.del0_eq,
              by simp [Function.update_self], h.aborted_eq,
              fun h0d => h.del0_allSub (by simpa only [Function.update_of_ne h01] using h0d),
              fun _ => hall, by simp [Function.update_self, hboth],
              by simp [Function.update_self, hotAb]⟩
        · have hwfF : (sim.wf0 C && sim.wf1 C) = false := Bool.eq_false_iff.mpr hwf
          have hnotBoth : (ot.senderMsgs.isSome && ot.receiverChoice.isSome) = false := by
            rwa [hwf0, hwf1] at hwfF
          have hotDelF : ot.delivered = false := by
            have := h.ot_delivered_eq
            rw [Bool.and_assoc, hnotBoth, Bool.and_false] at this; exact this
          refine ⟨.inr (.inr (.inr .ack)),
            { sfe with delivered := Function.update sfe.delivered 1 true },
            { sim with sfeDel1 := true }, ot, hrealStep, ?_, ?_⟩
          · rw [hidealStep]
            simp only [h10, ↓reduceIte, hwfF, Bool.false_eq_true]
            exact fot_map_runFrom_liftNet_pure κ C _ _
          · refine ⟨h.in_corrupt, h.in_honest,
              by simpa only [Function.update_of_ne h01] using h.del0_eq,
              by simp [Function.update_self], h.aborted_eq,
              fun h0d => h.del0_allSub (by simpa only [Function.update_of_ne h01] using h0d),
              fun _ => hall, by simp [Function.update_self, hnotBoth, hotDelF],
              by simp [Function.update_self, hotAb]⟩
    · have hcondF : (sfe.allSubmitted && !sfe.aborted) = false := Bool.eq_false_iff.mpr hcond
      simp only [hcondF, Bool.false_eq_true, ↓reduceIte] at hrealStep hidealStep
      refine ⟨.inr (.inr (.inr .ack)), sfe, sim, ot, hrealStep, ?_, h⟩
      rw [hidealStep]
      exact fot_map_runFrom_liftNet_pure κ C _ _
  | abort =>
    have hrealAb :
        ((corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).handle
            (.inr (.inr (.inr (.inr .abort))))).run ((), sfe) =
          pure (.inr (.inr (.inr .ack)), ((), { sfe with aborted := true })) := by
      rw [real_otInSFE_handle_inr_inr_inr, corruptRouter_handle_inr_inr]
      erw [StateT.run_map]
      simp only [otSFE, IdealFunctionality.toProtocol, fsfe, StateT.run, ProbOracleComp.sample_pure]
      rfl
    cases hd1 : sfe.delivered 1 with
    | false =>
      have hsimD1 : sim.sfeDel1 = false := h.del1_eq.trans hd1
      have hotDelF : ot.delivered = false := by
        simpa only [hd1, Bool.false_and] using h.ot_delivered_eq
      refine ⟨.inr (.inr (.inr .ack)), { sfe with aborted := true },
        { sim with sfeAborted := true }, { ot with aborted := true }, hrealAb, ?_, ?_⟩
      · rw [ideal_otInSFE_handle_inr]
        dsimp only [otInSFESim, StateT.run]
        simp only [hsimD1, Bool.not_false, ↓reduceIte]
        rw [fot_runFrom_liftNet_queryNet_bind κ C (.inr .abort) _
          (fot_handle_backdoor_abort κ C ot)]
        simp only [hotDelF, Bool.not_false, ↓reduceIte]
        exact fot_map_runFrom_liftNet_pure κ C _ _
      · refine ⟨h.in_corrupt, h.in_honest, h.del0_eq, h.del1_eq,
          rfl, h.del0_allSub, h.del1_allSub, h.ot_delivered_eq, by simp [hd1]⟩
    | true =>
      have hsimD1 : sim.sfeDel1 = true := h.del1_eq.trans hd1
      have hotAbF : ot.aborted = false := by
        simpa only [hd1, Bool.not_true, Bool.and_false] using h.ot_aborted_eq
      refine ⟨.inr (.inr (.inr .ack)), { sfe with aborted := true },
        { sim with sfeAborted := true }, ot, hrealAb, ?_, ?_⟩
      · rw [ideal_otInSFE_handle_inr]
        simp only [otInSFESim, StateT.run, hsimD1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact fot_map_runFrom_liftNet_pure κ C _ _
      · refine ⟨h.in_corrupt, h.in_honest, h.del0_eq, h.del1_eq,
          rfl, h.del0_allSub, h.del1_allSub, h.ot_delivered_eq, by simp [hd1, hotAbF]⟩

private theorem otInSFE_handle_step {M : Type} (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OTInput M) ⊕
      RoutedNetQ 2 (OTInput M)
        (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
    {sfe : SFEState 2 (OTMessages M ⊕ Bool)} {sim : OTInSFESimState M} {ot : OTState M}
    (h : OTInSFECoupling C sfe sim ot) :
    ∃ (r : execSpec 2 (OTInput M) (OTOutput M)
        (RoutedNetQ 2 (OTInput M)
          (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
        (RoutedNetR (OTOutput M)
          (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))) q)
      (sfe' : SFEState 2 (OTMessages M ⊕ Bool))
      (sim' : OTInSFESimState M) (ot' : OTState M),
      ((corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).handle q).run
          ((), sfe) = pure (r, ((), sfe')) ∧
      ((execMachine (fot M).toProtocol (otInSFESim M) κ C).handle q).run (sim, ot) =
          pure (r, (sim', ot')) ∧
      OTInSFECoupling C sfe' sim' ot' := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨⟨⟩ | ⟨⟨i, inp⟩ | bq⟩⟩⟩
  · exact otInSFE_step_party κ C i x h
  · refine ⟨.inl none, sfe, sim, ot, real_otInSFE_handle_inr_inl κ C i x sfe, ?_, h⟩
    rw [ideal_otInSFE_handle_inr]
    exact fot_map_runFrom_liftNet_pure κ C _ _
  · refine ⟨.inr (.inl ()), sfe, sim, ot, ?_, ?_, h⟩
    · rw [corruptRouter_handle_inr_inr]
      erw [StateT.run_map]
      change Prod.map Sum.inr _root_.id <$> (Equiv.prodAssoc _ _ _ <$>
        (corruptRouter C ((otSFE M).toProtocol κ C)).runFrom
          (liftParty ((Sum.inl <$> (otInSFEHybrid M κ C).handle (.inr ())).run ())) sfe) = _
      simp only [otInSFEHybrid, StateT.run, liftParty]
      rfl
    · rw [ideal_otInSFE_handle_inr]
      exact fot_map_runFrom_liftNet_pure κ C _ _
  · exact otInSFE_step_subParty κ C i inp h
  · exact otInSFE_step_subBackdoor κ C bq h

/-- **Exact execution equivalence for `otInSFEHybrid`:** for every message type `M`, every static
corruption set `C : Finset (Fin 2)`, and every environment `Z`, running
`compose (otInSFEHybrid M) (otSFE M).toProtocol` with the dummy adversary is identically equal (as a
`ProbComp Bool` program) to running `fot M` with `otInSFESim M`. -/
theorem exec_compose_otInSFEHybrid_eq (M : Type) (C : Finset (Fin 2))
    (Z : Environment 2 (OTInput M) (OTOutput M)
      (RoutedNetQ 2 (OTInput M)
        (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
      (RoutedNetR (OTOutput M)
        (Unit ⊕ RoutedNetR (SFEOutput (Unit ⊕ M)) (SFEBackdoorReply 2))))
    (κ : ℕ) (z : List Bool) :
    exec (compose (otInSFEHybrid M) (otSFE M).toProtocol) (dummyAdversary 2 _ _) C Z κ z =
      exec (fot M).toProtocol (otInSFESim M) C Z κ z := by
  rw [exec_dummyAdversary]
  dsimp only [exec, Machine.run, Machine.link]
  congr 1
  have hinitR :
      (corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).init =
        pure ((), ({} : SFEState 2 (OTMessages M ⊕ Bool))) := rfl
  have hinitI :
      (execMachine (fot M).toProtocol (otInSFESim M) κ C).init =
        pure (({} : OTInSFESimState M), ({} : OTState M)) := rfl
  erw [hinitR, hinitI, ProbOracleComp.sample_pure, ProbOracleComp.sample_pure,
    pure_bind, pure_bind]
  rw [← bind_pure_comp, ← bind_pure_comp]
  refine Machine.runFrom_intertwine
    (corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C))
    (execMachine (fot M).toProtocol (otInSFESim M) κ C)
    (fun _ => True)
    (fun sR sI => OTInSFECoupling C sR.2 sI.1 sI.2)
    (Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    ((), {}) ({}, {}) (OTInSFECoupling.init C)
    (fun x => pure x.1) (fun x => pure x.1) (fun _ _ _ _ => rfl)
    fun q ⟨⟨⟩, sfe⟩ ⟨sim, ot⟩ k₁ k₂ _ hR hcont => ?_
  obtain ⟨r, sfe', sim', ot', hrR, hrI, hR'⟩ := otInSFE_handle_step κ C q hR
  erw [hrR, hrI, pure_bind, pure_bind]
  exact hcont r ((), sfe') (sim', ot') hR'

/-- **Zero-error UC realization of `fot M` via `otInSFEHybrid M` and `otSFE M`:** for every message
type `M`, the composed hybrid protocol `compose (otInSFEHybrid M) (otSFE M).toProtocol` UC-realizes
`fot M` with zero error via the 2-call-per-activation simulator `otInSFESim M`. -/
theorem realizes_fot_of_otInSFEHybrid (M : Type) :
    Realizes (compose (otInSFEHybrid M) (otSFE M).toProtocol) (fot M) := by
  rw [Realizes, emulates_iff_emulatesDummy]
  refine ⟨otInSFESim M, 2, otInSFESim_polyBounded M, fun _ =>
    ⟨fun _ => 0, negligible_zero, fun C Z _ κ z => ?_⟩⟩
  rw [advantage, exec_compose_otInSFEHybrid_eq, Game.advantage_self]

/-- Composition corollary in this library's call-bounded static-UC model (`Realizes`): any protocol
`π` that realizes `otSFE M` composes with `otInSFEHybrid M` to realize `fot M`. -/
theorem realizes_fot_of_realizes_otSFE {M NQ NR : Type}
    {π : Protocol 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M)) NQ NR}
    (hπ : Realizes π (otSFE M)) :
    Realizes (compose (otInSFEHybrid M) π) (fot M) :=
  Realizes.compose_trans (otInSFEHybrid_polyBounded M) hπ (realizes_fot_of_otInSFEHybrid M)

/-- **Semantic difference 1 (sender abort visibility):** after an `.abort` on the backdoor, sender
`0` polling `.query` receives `some .aborted` in `otSFE M` (since every party of `fsfe` receives an
output or abort), whereas sender `0` always receives `none` in `fot M`. -/
theorem otSFE_sender_abort_differs_from_fot (M : Type) (κ : ℕ) (C : Finset (Fin 2)) :
    (((otSFE M).toProtocol κ C).run do
      let _ ← ProbOracleComp.query (Sum.inr SFEBackdoor.abort)
      ProbOracleComp.query (Sum.inl ((0 : Fin 2), .query))).eval =
      PMF.pure (some (SFEOutput.aborted : SFEOutput (Unit ⊕ M))) ∧
    (((fot M).toProtocol κ C).run do
      let _ ← ProbOracleComp.query (Sum.inr OTBackdoor.abort)
      ProbOracleComp.query (Sum.inl ((0 : Fin 2), .query))).eval =
      PMF.pure (none : Option (OTOutput M)) := by
  constructor <;>
    simp [Machine.run, Machine.link, otSFE, fot, IdealFunctionality.toProtocol, fsfe,
      SFEState.partyOutput, StateT.run, ProbOracleComp.sample_pure]

/-- **Semantic difference 2 (selective per-party delivery in `otSFE`):** after both parties submit
`(msgs, b)`, issuing `.deliver 0` releases `some (.output (.inl ()))` to sender `0` while receiver
`1` still observes `none`, and a subsequent `.abort` leaves sender `0` with its delivered output and
receiver `1` with `some .aborted`. (`fot` has only a single `.deliver` for receiver `1`.) -/
theorem otSFE_selective_deliver_zero {M : Type} (msgs : OTMessages M) (b : Bool)
    (κ : ℕ) :
    (((otSFE M).toProtocol κ ∅).run do
      let _ ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), .input (.inl msgs)))
      let _ ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), .input (.inr b)))
      let _ ← ProbOracleComp.query (Sum.inr (SFEBackdoor.deliver 0))
      let r₁Before ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), .query))
      let _ ← ProbOracleComp.query (Sum.inr SFEBackdoor.abort)
      let r₀After ← ProbOracleComp.query (Sum.inl ((0 : Fin 2), .query))
      let r₁After ← ProbOracleComp.query (Sum.inl ((1 : Fin 2), .query))
      return (r₁Before, r₀After, r₁After)).eval =
      PMF.pure (none, some (.output (.inl ())), some .aborted) := by
  let sAll : SFEState 2 (OTMessages M ⊕ Bool) :=
    { inputs := Function.update (Function.update (fun _ : Fin 2 => none) 0
        (some (Sum.inl msgs))) 1 (some (Sum.inr b)) }
  have hall : sAll.allSubmitted = true := by
    simp [sAll, SFEState.allSubmitted, Fin.forall_fin_two, Function.update_self,
      Function.update_of_ne]
  let sDel0 : SFEState 2 (OTMessages M ⊕ Bool) :=
    { sAll with delivered := Function.update (fun _ : Fin 2 => false) 0 true }
  let sDel0Ab : SFEState 2 (OTMessages M ⊕ Bool) := { sDel0 with aborted := true }
  simp only [Machine.run, Machine.link, otSFE, IdealFunctionality.toProtocol, fsfe,
    StateT.run, apply_ite ProbOracleComp.sample, ProbOracleComp.sample_pure, Option.isNone_none,
    ↓reduceIte, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), pure_bind,
    Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure,
    Machine.closeProgram_bind, Machine.closeProgram_map, Machine.closeProgram_pure,
    ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure]
  erw [hall]
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Machine.closeProgram_pure,
    ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
  simp only [SFEState.partyOutput, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), SFEState.eval?, Fin.forall_fin_two,
    Option.isSome_some, and_self, ↓reduceDIte, otEvalFn, ↓reduceIte, Option.map_some]
  rfl

end Cslib.Crypto.Protocols.UC
