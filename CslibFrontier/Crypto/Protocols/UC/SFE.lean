/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ObliviousTransfer
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.UpdateSimp

/-!
# Ideal UC Secure Function Evaluation with Abort

This module defines the `n`-party ideal functionality `fsfe` for secure function evaluation (SFE)
with abort of a deterministic function `f : (Fin n → In) → (Fin n → Out)` in this library's
call-bounded, static-corruption, pull-only UC execution model
(`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, based on the UC execution and emulation
framework of [Canetti2020], Section 4). The functionality adapts $\mathcal{F}_{\mathrm{sfe}}$ of
[BonehShoup2023] (v0.6, §23.5.3, printed pp. 1043–1044; with $\mathcal{F}_{\mathrm{ot}}$ in §23.5.7,
printed p. 1056, as its two-party special case) to `UC.IdealFunctionality`.

## Functionality box (textbook style)

```text
+--------------------------------------------------------------------------------+
| Ideal Functionality fsfe (f : (Fin n -> In) -> (Fin n -> Out))                 |
| Parties: i : Fin n. Static C routed externally via corruptRouter C.            |
| State:   inputs : Fin n -> Option In := (fun _ => none),                       |
|          delivered : Fin n -> Bool := (fun _ => false), aborted := false.      |
+--------------------------------------------------------------------------------+
| Party i -- SFEInput.input val / query:                                         |
|   input val: if (inputs i) = none, set inputs i := some val; else no-op.       |
|              Return none.  (Write-once per party.)                             |
|   query:     if delivered i, return (eval? f).map (fun y => .output (y i));    |
|              else if aborted, return some .aborted; else return none.          |
|              (Non-consuming poll; delivered outputs persist after abort.)      |
| Backdoor -- SFEBackdoor.query / deliver i / abort:                             |
|   query:     return .status { submitted, delivered, aborted } (no inputs).     |
|   deliver i: if allSubmitted && !aborted, set delivered i := true.             |
|              Return .ack.  (Per-party selective release.)                      |
|   abort:     unconditionally set aborted := true; return .ack.                 |
|              (Already-delivered parties keep output; future deliver is no-op.) |
+--------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model-specific mechanics (pull vs. textbook push)

* *Queried backdoor and non-consuming polling.* Each party `i : Fin n` submits `SFEInput.input val`
  once (write-once immutable) and polls non-consumingly via `SFEInput.query`; the adversary pulls
  status flags via `SFEBackdoor.query` and selectively delivers or aborts.
* *Static corruption via `corruptRouter`.* `fsfe` ignores `C` at `init`; corrupted parties' inputs
  flow through `corruptRouter C`.
* *Selective abort and persistent delivered outputs.* Outputs await `SFEState.allSubmitted = true`
  and per-party `SFEBackdoor.deliver i` (provided `!aborted`). Crucially, `SFEBackdoor.abort` sets
  `aborted := true` unconditionally even if some parties already received `deliver i`, and
  `SFEState.partyOutput` checks `s.delivered i` *before* `s.aborted`: already-delivered parties keep
  `some (.output (f x i))`, undelivered parties read `some .aborted`, and future `deliver` calls are
  no-ops. (This contrasts with `fot`, where `deliver` and `abort` are mutually exclusive.)
* *Deliberate model choices relative to [BonehShoup2023].* In [BonehShoup2023] (v0.6, §23.5.3,
  printed pp. 1043–1044), $\mathcal{F}_{\mathrm{sfe}}$ uses per-wire recipient lists and **silent
  abort via withheld delivery** (`none`). Here we instead use:
  1. explicit `SFEBackdoor.abort` yielding `some .aborted` for undelivered parties (the synchronous
     SFE-with-abort convention needed for #1212), and
  2. homogeneous per-party types `f : (Fin n → In) → (Fin n → Out)` rather than per-wire recipient
     lists.
* *Minimal status leakage.* Polling `SFEBackdoor.query` returns `SFEBackdoorReply.status st` where
  `st : SFEStatus n` exposes only arrival, delivery, and abort Boolean flags, never honest inputs
  or other parties' outputs.
* *No built-in liveness & call-bounded pull model.* Delivery is adversary-scheduled, and
  `PolyBounded` / `IsBounded` count oracle calls and private coins only, not PPT ITM running time.

## How to audit this file

See `manual/workflows/uc-tcb-audit.md` for the full UC TCB checklist. The security meaning of any
theorem mentioning `fsfe` depends on `SFEInput`, `SFEOutput`, `SFEStatus`, `SFEBackdoor`,
`SFEBackdoorReply`, `SFEState`, `SFEState.eval?`, `SFEState.partyOutput`, `SFEState.input`,
`SFEState.backdoor`, and `fsfe` below (and `otEvalFn`, `otSFE`, `otInSFEHybrid` for the 2-party OT
instantiation), together with any realizing theorem's `Profile` and companion completeness
guarantee.

## Main definitions

* `Cslib.Crypto.Protocols.UC.SFEInput`, `Cslib.Crypto.Protocols.UC.SFEOutput`,
  `Cslib.Crypto.Protocols.UC.SFEStatus`, `Cslib.Crypto.Protocols.UC.SFEBackdoor`,
  `Cslib.Crypto.Protocols.UC.SFEBackdoorReply`, `Cslib.Crypto.Protocols.UC.SFEState`: named
  request, reply, status, backdoor, and state records for `n`-party SFE with abort.
* `Cslib.Crypto.Protocols.UC.fsfe`: the `n`-party ideal SFE functionality
  $\mathcal{F}_{\mathrm{SFE}}$ for a deterministic function `f : (Fin n → In) → (Fin n → Out)`,
  with the steps `Cslib.Crypto.Protocols.UC.SFEState.input` and
  `Cslib.Crypto.Protocols.UC.SFEState.backdoor`.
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
* `Cslib.Crypto.Protocols.UC.SFEState.monotone_of_mem_support_runFrom`,
  `Cslib.Crypto.Protocols.UC.SFEState.monotone_of_mem_support_execMachine`: write-once input lock
  and delivery/abort monotonicity across arbitrary multi-step `corruptRouter` and `execMachine`
  interactions.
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

/-! ### The transition of `fsfe` as a function of the state -/

/-- The step of `fsfe f` on input `x` of party `i`, as a function of the state: the party's output
and the next state. The first `input` of each party is recorded and later ones are ignored; `query`
returns `SFEState.partyOutput`. -/
@[expose] def SFEState.input {n : ℕ} {In Out : Type} (f : (Fin n → In) → (Fin n → Out))
    (i : Fin n) (x : SFEInput In) (s : SFEState n In) : Option (SFEOutput Out) × SFEState n In :=
  match x with
  | .input val =>
    if (s.inputs i).isNone then (none, { s with inputs := Function.update s.inputs i (some val) })
    else (none, s)
  | .query => (s.partyOutput f i, s)

/-- The step of `fsfe` on backdoor query `q`, as a function of the state: the reply and the next
state. `query` returns the status flags, `deliver i` releases party `i`'s output once every party
has submitted and no abort occurred, and `abort` sets the abort flag. -/
@[expose] def SFEState.backdoor {n : ℕ} {In : Type} (q : SFEBackdoor n) (s : SFEState n In) :
    SFEBackdoorReply n × SFEState n In :=
  match q with
  | .query => (.status s.status, s)
  | .deliver i =>
    if s.allSubmitted && !s.aborted then
      (.ack, { s with delivered := Function.update s.delivered i true })
    else (.ack, s)
  | .abort => (.ack, { s with aborted := true })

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
  onInput i x s := pure (SFEState.input f i x s)
  onBackdoor q s := pure (SFEState.backdoor q s)

/-- `s.allSubmitted = true` iff every party has submitted an input. -/
@[simp, scoped grind =]
theorem SFEState.allSubmitted_eq_true {n : ℕ} {In : Type} (s : SFEState n In) :
    s.allSubmitted = true ↔ ∀ i : Fin n, (s.inputs i).isSome = true := by
  simp [SFEState.allSubmitted]

/-- A `query` input activation of `fsfe` returns `s.partyOutput f i` without changing state. -/
@[simp, scoped grind =]
theorem SFEState.input_query {n : ℕ} {In Out : Type} (f : (Fin n → In) → (Fin n → Out))
    (i : Fin n) (s : SFEState n In) :
    SFEState.input f i .query s = (s.partyOutput f i, s) := rfl

/-- A `query` backdoor activation of `fsfe` returns `.status s.status` without changing state. -/
@[simp, scoped grind =]
theorem SFEState.backdoor_query {n : ℕ} {In : Type} (s : SFEState n In) :
    SFEState.backdoor .query s = (.status s.status, s) := rfl

/-- An `abort` backdoor activation of `fsfe` returns `.ack` and sets `aborted := true`. -/
@[simp, scoped grind =]
theorem SFEState.backdoor_abort {n : ℕ} {In : Type} (s : SFEState n In) :
    SFEState.backdoor .abort s = (.ack, { s with aborted := true }) := rfl

/-- An input activation of `fsfe f` is deterministic: it returns `SFEState.input`. -/
@[local simp, local grind =]
private theorem fsfe_handle_inl_run {n : ℕ} {In Out : Type} (f : (Fin n → In) → (Fin n → Out))
    (κ : ℕ) (C : Finset (Fin n)) (i : Fin n) (x : SFEInput In) (s : SFEState n In) :
    (((fsfe f).toProtocol κ C).handle (.inl (i, x))).run s = pure (SFEState.input f i x s) :=
  rfl

/-- A backdoor activation of `fsfe f` is deterministic: it returns `SFEState.backdoor`. -/
@[local simp, local grind =]
private theorem fsfe_handle_inr_run {n : ℕ} {In Out : Type} (f : (Fin n → In) → (Fin n → Out))
    (κ : ℕ) (C : Finset (Fin n)) (q : SFEBackdoor n) (s : SFEState n In) :
    (((fsfe f).toProtocol κ C).handle (.inr q)).run s = pure (SFEState.backdoor q s) :=
  rfl

/-- A network-port activation of the routed `fsfe f` at a corrupted party returns
`SFEState.input`. -/
theorem corruptRouter_fsfe_handle_inl_run {n : ℕ} {In Out : Type} {C : Finset (Fin n)}
    (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ) {i : Fin n} (hi : i ∈ C) (x : SFEInput In)
    (s : SFEState n In) :
    ((corruptRouter C ((fsfe f).toProtocol κ C)).handle (.inr (.inl (i, x)))).run s =
      pure (.inl (SFEState.input f i x s).fst, (SFEState.input f i x s).snd) := by
  rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
  rfl

/-- A backdoor activation of the routed `fsfe f` returns `SFEState.backdoor`. -/
theorem corruptRouter_fsfe_handle_inr_run {n : ℕ} {In Out : Type} (C : Finset (Fin n))
    (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ) (b : SFEBackdoor n) (s : SFEState n In) :
    ((corruptRouter C ((fsfe f).toProtocol κ C)).handle (.inr (.inr b))).run s =
      pure (.inr (SFEState.backdoor b s).fst, (SFEState.backdoor b s).snd) := by
  rw [corruptRouter_handle_inr_inr]
  rfl

/-! ### Call-budget bounds and multi-session compatibility -/

/-- `fsfe f` is deterministic and makes zero oracle calls per activation. -/
theorem fsfe_isBounded {n : ℕ} {In Out : Type} (f : (Fin n → In) → (Fin n → Out))
    (κ : ℕ) (C : Finset (Fin n)) : ((fsfe f).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | bq <;> exact OracleComp.IsCostBounded.pure _ 0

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
  · have hr' : r ∈ (Machine.closeEval (pure (SFEState.input f i x s))).support := hr
    rw [Machine.mem_support_closeEval_pure] at hr'
    subst hr'
    cases x with
    | query => exact SFEState.Monotone.refl s
    | input val =>
      simp only [SFEState.input]
      split_ifs with hi
      · exact ⟨fun j v hj => by by_cases hji : j = i <;> simp_all, fun _ h => h, fun h => h⟩
      · exact SFEState.Monotone.refl s
  · have hr' : r ∈ (Machine.closeEval (pure (SFEState.backdoor bq s))).support := hr
    rw [Machine.mem_support_closeEval_pure] at hr'
    subst hr'
    cases bq with
    | query => exact SFEState.Monotone.refl s
    | deliver i =>
      simp only [SFEState.backdoor]
      split_ifs
      · exact ⟨fun _ _ h => h, fun j hj => by by_cases hji : j = i <;> simp_all, fun h => h⟩
      · exact SFEState.Monotone.refl s
    | abort => exact ⟨fun _ _ h => h, fun _ h => h, fun _ => rfl⟩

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

/-- **Write-once input lock and delivery/abort monotonicity for `execMachine`:** across any
program run against `execMachine (fsfe f).toProtocol S κ C`, every reachable final functionality
state satisfies `SFEState.Monotone` relative to `sP₀`. -/
theorem SFEState.monotone_of_mem_support_execMachine {n : ℕ} {In Out AdvQ AdvR α : Type}
    (f : (Fin n → In) → (Fin n → Out))
    (S : ExecAdversary n (SFEInput In) (SFEOutput Out) (SFEBackdoor n) (SFEBackdoorReply n)
      AdvQ AdvR)
    (κ : ℕ) (C : Finset (Fin n)) (prog : ProbOracleComp (execSpec n (SFEInput In) (SFEOutput Out)
      AdvQ AdvR) α)
    {sA₀ : (liftAdversary (S κ C)).State} {sP₀ : SFEState n In}
    {a : α} {sA₁ : (liftAdversary (S κ C)).State} {sP₁ : SFEState n In}
    (hx : (a, sA₁, sP₁) ∈ (Machine.closeEval
      ((execMachine (fsfe f).toProtocol S κ C).runFrom prog (sA₀, sP₀))).support) :
    SFEState.Monotone sP₀ sP₁ :=
  execMachine_invariant_of_mem_support_runFrom (fsfe f).toProtocol S κ C
    SFEState.Monotone SFEState.Monotone.refl (fun hab hbc => hab.trans hbc)
    (fsfe_single_step_monotone f κ C) prog (sA₀, sP₀) hx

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
    simp only [submitSFEPrefix, Nat.not_lt_zero, ↓reduceIte]
    rfl
  | k + 1, hk => by
    let M := corruptRouter (∅ : Finset (Fin n)) ((fsfe f).toProtocol κ ∅)
    let s₀ : M.State := {}
    have hprev : M.runFrom (submitSFEPrefix x k (Nat.le_of_succ_le hk)) s₀ =
        pure ((), { inputs := fun i => if i.val < k then some (x i) else none,
                    delivered := fun _ => false, aborted := false }) :=
      runFrom_submitSFEPrefix f κ x k (Nat.le_of_succ_le hk)
    change M.runFrom (submitSFEPrefix x k (Nat.le_of_succ_le hk) >>= fun _ =>
        ProbOracleComp.query (Sum.inl (⟨k, hk⟩, .input (x ⟨k, hk⟩))) >>= fun _ => pure ())
      s₀ = _
    rw [Machine.runFrom_bind, hprev, pure_bind, Machine.runFrom_bind, Machine.runFrom_query]
    have hnone :
        ((if (⟨k, hk⟩ : Fin n).val < k then some (x ⟨k, hk⟩) else none) : Option In).isNone =
          true := by simp
    simp only [M, corruptRouter, IdealFunctionality.toProtocol, fsfe, SFEState.input,
      Finset.notMem_empty, ↓reduceIte, StateT.run, hnone, ProbOracleComp.sample_pure,
      pure_bind, Machine.runFrom_pure]
    refine congrArg (fun fn => pure ((), ({ inputs := fn } : SFEState n In))) (funext fun j => ?_)
    by_cases hjk : j = ⟨k, hk⟩
    · simp [hjk]
    · have hne : j.val ≠ k := fun h => hjk (Fin.ext h)
      rw [Function.update_of_ne hjk]
      simp [show j.val < k + 1 ↔ j.val < k by omega]

private theorem eval_exec_sfeAfterPrefix {n : ℕ} {In Out : Type}
    (f : (Fin n → In) → (Fin n → Out)) (x : Fin n → In) (κ : ℕ) (z : List Bool)
    (tail : ProbOracleComp
      (protocolSpec n (SFEInput In) (SFEOutput Out)
        (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
        (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n))) Bool) :
    (exec (fsfe f).toProtocol (dummyAdversary n _ _) ∅
        (fun _ _ => submitSFEPrefix x n (le_refl n) >>= fun _ => tail) κ z).eval =
      (Prod.fst <$> Machine.closeProgram
        ((corruptRouter ∅ ((fsfe f).toProtocol κ ∅)).runFrom tail
          { inputs := fun i => some (x i) })).eval := by
  let M := corruptRouter (∅ : Finset (Fin n)) ((fsfe f).toProtocol κ ∅)
  have hinit : M.init = (pure ({} : SFEState n In) : ProbComp M.State) := rfl
  have hpref : M.runFrom (submitSFEPrefix x n (le_refl n)) ({} : M.State) =
      pure ((), { inputs := fun i => some (x i) }) := by
    simpa only [Fin.is_lt, ↓reduceIte] using runFrom_submitSFEPrefix f κ x n (le_refl n)
  rw [exec_dummyAdversary]
  change (Machine.closeProgram
    (M.link (submitSFEPrefix x n (le_refl n) >>= fun _ => tail))).eval = _
  uc_norm [Machine.link, hinit, hpref]

/-- **Honest evaluation agreement of `fsfe`:** when all parties submit `x` and the backdoor
delivers to `target` without aborting, `target` observes `some (.output (f x target))` with
probability `1`. -/
theorem eval_exec_honestSFEEnv {n : ℕ} {In Out : Type} [DecidableEq Out]
    (f : (Fin n → In) → (Fin n → Out)) (x : Fin n → In) (target : Fin n)
    (κ : ℕ) (z : List Bool) :
    (exec (fsfe f).toProtocol (dummyAdversary n _ _) ∅ (honestSFEEnv f x target) κ z).eval =
      PMF.pure true := by
  rw [show honestSFEEnv f x target = fun _ _ => submitSFEPrefix x n (le_refl n) >>= fun _ => do
        let _ ← ProbOracleComp.query
          (spec := protocolSpec n (SFEInput In) (SFEOutput Out) _ _)
          (Sum.inr (.inr (.deliver target)))
        let out ← ProbOracleComp.query
          (spec := protocolSpec n (SFEInput In) (SFEOutput Out) _ _) (Sum.inl (target, .query))
        return decide (out = some (.output (f x target))) from rfl,
    eval_exec_sfeAfterPrefix]
  have hall : ({ inputs := fun i => some (x i) } : SFEState n In).allSubmitted = true := by simp
  have heval : ∀ d, ({ inputs := fun i => some (x i), delivered := d } : SFEState n In).eval? f =
      some (f x) := fun _ => by simp [SFEState.eval?]
  uc_norm [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe, Finset.notMem_empty,
    ↓reduceIte, StateT.run, SFEState.backdoor, hall, Bool.not_false, Bool.and_true,
    SFEState.input_query, SFEState.partyOutput, heval, Function.update_self, Option.map_some,
    decide_true]

/-- **Abort correctness of `fsfe`:** when all parties submit `x` and the backdoor aborts before
delivering to `target`, `target` observes `some .aborted` with probability `1`. -/
theorem eval_exec_abortSFEEnv {n : ℕ} {In Out : Type}
    (f : (Fin n → In) → (Fin n → Out)) (x : Fin n → In) (target : Fin n)
    (κ : ℕ) (z : List Bool) :
    (exec (fsfe f).toProtocol (dummyAdversary n _ _) ∅ (abortSFEEnv x target) κ z).eval =
      PMF.pure true := by
  rw [show abortSFEEnv x target = fun _ _ => submitSFEPrefix x n (le_refl n) >>= fun _ => do
        let _ ← ProbOracleComp.query
          (spec := protocolSpec n (SFEInput In) (SFEOutput Out) _ _) (Sum.inr (.inr .abort))
        let out ← ProbOracleComp.query
          (spec := protocolSpec n (SFEInput In) (SFEOutput Out) _ _) (Sum.inl (target, .query))
        return match out with | some .aborted => true | _ => false from rfl,
    eval_exec_sfeAfterPrefix]
  uc_norm [corruptRouter, routeNet, IdealFunctionality.toProtocol, fsfe, Finset.notMem_empty,
    ↓reduceIte, StateT.run, SFEState.backdoor_abort, SFEState.input_query, SFEState.partyOutput]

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

section HonestInputPrivacy

variable {n : ℕ} {In : Type}

private theorem sfeState_allSubmitted_eq_of_submitted_eq
    {s₁ s₂ : SFEState n In} (hsub : ∀ i, (s₁.inputs i).isSome = (s₂.inputs i).isSome) :
    s₁.allSubmitted = s₂.allSubmitted := by
  simp [SFEState.allSubmitted, hsub]

private theorem sfeState_status_eq_of_flags {s₁ s₂ : SFEState n In}
    (hsub : ∀ i, (s₁.inputs i).isSome = (s₂.inputs i).isSome)
    (hdel : s₁.delivered = s₂.delivered) (hab : s₁.aborted = s₂.aborted) :
    s₁.status = s₂.status := by
  simp only [SFEState.status, hdel, hab]
  exact congrArg (SFEStatus.mk · _ _) (funext hsub)

variable {Out : Type}

private theorem sfeState_partyOutput_eq_of_equiv
    {C : Finset (Fin n)} {f : (Fin n → In) → (Fin n → Out)}
    {s₁ s₂ : SFEState n In} (h : SFECorruptEquiv C f s₁ s₂) {i : Fin n} (hi : i ∈ C) :
    s₁.partyOutput f i = s₂.partyOutput f i := by
  simp only [SFEState.partyOutput, h.delivered_eq, h.aborted_eq]
  split_ifs with hdel hab
  · by_cases hs₁ : ∀ j : Fin n, (s₁.inputs j).isSome = true
    · have hs₂ : ∀ j : Fin n, (s₂.inputs j).isSome = true := fun j => h.submitted_eq j ▸ hs₁ j
      simp only [SFEState.eval?, eq_true hs₁, eq_true hs₂, ↓reduceDIte, Option.map_some]
      congr 2
      exact h.outputs_corrupt _ _ (fun _ _ hj => by simp [hj]) (fun _ _ hj => by simp [hj])
        (fun j hj => by simp only [h.inputs_corrupt j hj]) i hi
    · have hns₂ : ¬ ∀ j : Fin n, (s₂.inputs j).isSome = true := fun h2 =>
        hs₁ fun j => (h.submitted_eq j).symm ▸ h2 j
      simp only [SFEState.eval?, eq_false hs₁, eq_false hns₂, ↓reduceDIte, Option.map_none]
  · rfl
  · rfl

private theorem eval_runFrom_fsfe_corrupt_invariant {α : Type}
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
  have hfst : Prod.fst <$> M.runFrom (liftNet program) s₁ =
      Prod.fst <$> M.runFrom (liftNet program) s₂ := by
    induction program using OracleComp.induction generalizing s₁ s₂ with
    | pure a => rfl
    | query_bind q cont ih =>
      have hq := OracleComp.QueriesSatisfy.liftBind_iff.mp hprog
      rw [PFunctor.FreeM.bind_eq_bind]
      rcases q with k | nq
      · uc_norm [liftNet, show Machine.liftRightProgram (partySpec n (SFEInput In) (SFEOutput Out))
            (OracleComp.query (spec := probOracleSpec (netSpec _ _)) (Sum.inl k)) =
            ProbOracleComp.sample (ProbComp.unifFin k) from rfl]
        exact bind_congr fun c => ih c (hq.2 c) hR
      · obtain ⟨r, s₁', s₂', hr₁, hr₂, hR'⟩ := hstep nq s₁ s₂ hq.1 hR
        uc_norm [liftNet, show OracleComp.query (spec := probOracleSpec
            (netSpec (RoutedNetQ n (SFEInput In) (SFEBackdoor n))
              (RoutedNetR (SFEOutput Out) (SFEBackdoorReply n)))) (Sum.inr nq) =
            ProbOracleComp.query nq from rfl, M, hr₁, hr₂]
        exact ih r (hq.2 r) hR'
  simpa only [Machine.closeProgram_map] using
    congrArg (fun p => (Machine.closeProgram p).eval) hfst

/-- Every `input` activation of `fsfe f` replies `none`. -/
@[local simp, local grind =]
private theorem SFEState.input_fst_input
    (f : (Fin n → In) → (Fin n → Out)) (i : Fin n) (val : In) (s : SFEState n In) :
    (SFEState.input f i (.input val) s).fst = none := by
  unfold SFEState.input
  split_ifs <;> rfl

/-- Every `deliver` query to `fsfe` is acknowledged. -/
@[local simp, local grind =]
private theorem SFEState.backdoor_fst_deliver (j : Fin n)
    (s : SFEState n In) : (SFEState.backdoor (.deliver j) s).fst = .ack := by
  unfold SFEState.backdoor
  split_ifs <;> rfl

/-- A network-port activation of the routed `fsfe f` from two states returns the same reply and
`R`-related states whenever the steps `SFEState.input` and `SFEState.backdoor` do. -/
private theorem fsfe_net_step {C : Finset (Fin n)}
    (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ)
    (q : RoutedNetQ n (SFEInput In) (SFEBackdoor n)) {s₁ s₂ : SFEState n In}
    (R : SFEState n In → SFEState n In → Prop) (hR : R s₁ s₂)
    (hin : ∀ i ∈ C, ∀ x, q = .inl (i, x) →
      (SFEState.input f i x s₁).fst = (SFEState.input f i x s₂).fst ∧
        R (SFEState.input f i x s₁).snd (SFEState.input f i x s₂).snd)
    (hback : ∀ b, q = .inr b →
      (SFEState.backdoor b s₁).fst = (SFEState.backdoor b s₂).fst ∧
        R (SFEState.backdoor b s₁).snd (SFEState.backdoor b s₂).snd) :
    ∃ r : RoutedNetR (SFEOutput Out) (SFEBackdoorReply n),
      ∃ s₁' s₂' : SFEState n In,
        ((corruptRouter C ((fsfe f).toProtocol κ C)).handle (.inr q)).run s₁ = pure (r, s₁') ∧
        ((corruptRouter C ((fsfe f).toProtocol κ C)).handle (.inr q)).run s₂ = pure (r, s₂') ∧
        R s₁' s₂' := by
  rcases q with ⟨i, x⟩ | b
  · by_cases hi : i ∈ C
    · obtain ⟨hfst, hsnd⟩ := hin i hi x rfl
      refine ⟨_, _, _, corruptRouter_fsfe_handle_inl_run f κ hi x s₁, ?_, hsnd⟩
      rw [hfst]
      exact corruptRouter_fsfe_handle_inl_run f κ hi x s₂
    · refine ⟨.inl none, s₁, s₂, ?_, ?_, hR⟩ <;>
        · rw [corruptRouter_handle_inr_inl_of_notMem C _ hi]
          rfl
  · obtain ⟨hfst, hsnd⟩ := hback b rfl
    refine ⟨_, _, _, corruptRouter_fsfe_handle_inr_run C f κ b s₁, ?_, hsnd⟩
    rw [hfst]
    exact corruptRouter_fsfe_handle_inr_run C f κ b s₂

private theorem sfeCorrupt_input_branch {C : Finset (Fin n)}
    (f : (Fin n → In) → (Fin n → Out)) {i : Fin n} (hi : i ∈ C) (val : In)
    {s₁ s₂ : SFEState n In} (h_corrupt : ∀ j ∈ C, s₁.inputs j = s₂.inputs j)
    (h_sub : ∀ j, (s₁.inputs j).isSome = (s₂.inputs j).isSome)
    (P : SFEState n In → SFEState n In → Prop) (h_refl : P s₁ s₂)
    (h_upd : (s₁.inputs i).isNone → (s₂.inputs i).isNone →
      let s₁' : SFEState n In := { s₁ with inputs := Function.update s₁.inputs i (some val) }
      let s₂' : SFEState n In := { s₂ with inputs := Function.update s₂.inputs i (some val) }
      (∀ j ∈ C, s₁'.inputs j = s₂'.inputs j) →
      (∀ j, (s₁'.inputs j).isSome = (s₂'.inputs j).isSome) →
      P s₁' s₂') :
    P (SFEState.input f i (.input val) s₁).snd (SFEState.input f i (.input val) s₂).snd := by
  have hnone : (s₂.inputs i).isNone = (s₁.inputs i).isNone := by rw [h_corrupt i hi]
  simp only [SFEState.input, hnone]
  split_ifs with hn
  · exact h_upd hn (hnone ▸ hn)
      (fun j hj => by by_cases hji : j = i <;> simp [hji, h_corrupt j hj])
      (fun j => by by_cases hji : j = i <;> simp [hji, h_sub j])
  · exact h_refl

private theorem sfeCorruptEquiv_step
    {C : Finset (Fin n)} (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ)
    (q : RoutedNetQ n (SFEInput In) (SFEBackdoor n))
    {s₁ s₂ : SFEState n In} (h : SFECorruptEquiv C f s₁ s₂) :
    ∃ r : RoutedNetR (SFEOutput Out) (SFEBackdoorReply n),
      ∃ s₁' s₂' : SFEState n In,
        ((corruptRouter C ((fsfe f).toProtocol κ C)).handle (.inr q)).run s₁ = pure (r, s₁') ∧
        ((corruptRouter C ((fsfe f).toProtocol κ C)).handle (.inr q)).run s₂ = pure (r, s₂') ∧
        SFECorruptEquiv C f s₁' s₂' := by
  refine fsfe_net_step f κ q (SFECorruptEquiv C f) h (fun i hi x _ => ?_) (fun b _ => ?_)
  · cases x with
    | input val =>
      refine ⟨by simp, sfeCorrupt_input_branch f hi val h.inputs_corrupt h.submitted_eq
        (SFECorruptEquiv C f) h fun hn₁ hn₂ h_corrupt h_sub => ?_⟩
      have hlock : ∀ {s : SFEState n In} {x : Fin n → In}, (s.inputs i).isNone = true →
          (∀ j v, Function.update s.inputs i (some val) j = some v → x j = v) →
          ∀ j v, s.inputs j = some v → x j = v := fun hn hx j v hj =>
        hx j v ((Function.update_of_ne
          (fun hji => by simp [hji, Option.isNone_iff_eq_none.mp hn] at hj) _ _).trans hj)
      exact ⟨h_corrupt, h_sub, h.delivered_eq, h.aborted_eq, fun x₁ x₂ hx₁ hx₂ hxC =>
        h.outputs_corrupt x₁ x₂ (hlock hn₁ hx₁) (hlock hn₂ hx₂) hxC⟩
    | query => exact ⟨sfeState_partyOutput_eq_of_equiv h hi, h⟩
  · cases b with
    | query =>
      exact ⟨congrArg SFEBackdoorReply.status
        (sfeState_status_eq_of_flags h.submitted_eq h.delivered_eq h.aborted_eq), h⟩
    | deliver j =>
      have hcond : (s₂.allSubmitted && !s₂.aborted) = (s₁.allSubmitted && !s₁.aborted) := by
        rw [sfeState_allSubmitted_eq_of_submitted_eq h.submitted_eq, h.aborted_eq]
      refine ⟨by simp, ?_⟩
      simp only [SFEState.backdoor, hcond]
      split_ifs
      · exact ⟨h.inputs_corrupt, h.submitted_eq,
          congrArg (Function.update · j true) h.delivered_eq, h.aborted_eq, h.outputs_corrupt⟩
      · exact h
    | abort =>
      exact ⟨rfl, h.inputs_corrupt, h.submitted_eq, h.delivered_eq, rfl, h.outputs_corrupt⟩

/-- **Honest-input privacy (post-output):** for static corruption set `C`, any two states
`s₁, s₂` satisfying `SFECorruptEquiv C f s₁ s₂` produce identical distributions across every
network-port program `liftNet program` (including all corrupted-party inputs/queries and all
backdoor queries/deliveries/aborts). -/
theorem eval_runFrom_fsfe_corrupt_eq {α : Type}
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
producing identical `f`-outputs on `C` induce identical `C`-and-backdoor behavior across every
network-port program `liftNet program` (even when `x₁` and `x₂` differ on `C`, since every
party slot is already populated so `.input` activations are no-ops, status exposes only flags,
and polls reveal only `f`-outputs on `C`). -/
theorem eval_runFrom_fsfe_corrupt_inputs_eq {α : Type}
    (C : Finset (Fin n)) (f : (Fin n → In) → (Fin n → Out)) (κ : ℕ)
    {x₁ x₂ : Fin n → In} (hfC : ∀ i ∈ C, f x₁ i = f x₂ i)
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
  refine eval_runFrom_fsfe_corrupt_invariant C f κ (fun _ => True)
    (fun s₁ s₂ => s₁.inputs = (fun i => some (x₁ i)) ∧ s₂.inputs = (fun i => some (x₂ i)) ∧
      s₁.delivered = s₂.delivered ∧ s₁.aborted = s₂.aborted)
    (fun q s₁ s₂ _ ⟨hs1, hs2, hdel, hab⟩ => by
      refine fsfe_net_step f κ q _ ⟨hs1, hs2, hdel, hab⟩ (fun i hi x _ => ?_) (fun b _ => ?_)
      · cases x with
        | input _ => simp [SFEState.input, hs1, hs2, hdel, hab]
        | query =>
          have h1 : s₁.eval? f = some (f x₁) := by simp [SFEState.eval?, hs1]
          have h2 : s₂.eval? f = some (f x₂) := by simp [SFEState.eval?, hs2]
          simp [SFEState.input, SFEState.partyOutput, h1, h2, hs1, hs2, hdel, hab, hfC i hi]
      · cases b with
        | query => simp [SFEState.backdoor, SFEState.status, hs1, hs2, hdel, hab]
        | deliver _ =>
          cases ha : s₂.aborted <;>
            simp [SFEState.backdoor, SFEState.allSubmitted, hs1, hs2, hdel, hab, ha]
        | abort => simp [SFEState.backdoor, hs1, hs2, hdel])
    program (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) program)
    ⟨rfl, rfl, rfl, rfl⟩

private theorem sfePreOutputEquiv_step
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
  refine fsfe_net_step f κ q
    (fun s₁' s₂' => SFEPreOutputEquiv C s₁' s₂' ∧ ∀ j ∉ C, s₁'.inputs j = s₁.inputs j)
    ⟨h, fun _ _ => rfl⟩ (fun i hi x _ => ?_) (fun b hb => ?_)
  · cases x with
    | input val =>
      refine ⟨by simp, sfeCorrupt_input_branch f hi val h.inputs_corrupt h.submitted_eq
        (fun s₁' s₂' => SFEPreOutputEquiv C s₁' s₂' ∧ ∀ j ∉ C, s₁'.inputs j = s₁.inputs j)
        ⟨h, fun _ _ => rfl⟩ fun _ _ h_corrupt h_sub =>
        ⟨⟨h_corrupt, h_sub, h.corrupt_undelivered₁, h.corrupt_undelivered₂,
          h.honest_delivered_eq, h.aborted_eq⟩, fun j hj =>
          Function.update_of_ne (fun (hjeq : j = i) => hj (hjeq ▸ hi)) _ _⟩⟩
    | query =>
      exact ⟨by simp [SFEState.partyOutput, h.corrupt_undelivered₁ i hi,
        h.corrupt_undelivered₂ i hi, h.aborted_eq], h, fun _ _ => rfl⟩
  · subst hb
    cases b with
    | query =>
      have hdel : s₁.delivered = s₂.delivered := funext fun j =>
        if hj : j ∈ C then (h.corrupt_undelivered₁ j hj).trans (h.corrupt_undelivered₂ j hj).symm
        else h.honest_delivered_eq j hj
      exact ⟨congrArg SFEBackdoorReply.status
        (sfeState_status_eq_of_flags h.submitted_eq hdel h.aborted_eq), h, fun _ _ => rfl⟩
    | deliver j =>
      have hcond : (s₂.allSubmitted && !s₂.aborted) = (s₁.allSubmitted && !s₁.aborted) := by
        rw [sfeState_allSubmitted_eq_of_submitted_eq h.submitted_eq, h.aborted_eq]
      refine ⟨by simp, ?_⟩
      simp only [SFEState.backdoor, hcond]
      split_ifs with hd
      · have hj : j ∉ C := fun hj => by simp [hq hj] at hd
        have hne : ∀ k ∈ C, k ≠ j := fun _ hk hkj => hj (hkj ▸ hk)
        exact ⟨⟨h.inputs_corrupt, h.submitted_eq,
          fun k hk => by simp [hne k hk, h.corrupt_undelivered₁ k hk],
          fun k hk => by simp [hne k hk, h.corrupt_undelivered₂ k hk],
          fun k hk => by by_cases hkj : k = j <;> simp [hkj, h.honest_delivered_eq k hk],
          h.aborted_eq⟩, fun _ _ => rfl⟩
      · exact ⟨h, fun _ _ => rfl⟩
    | abort =>
      exact ⟨rfl, ⟨h.inputs_corrupt, h.submitted_eq, h.corrupt_undelivered₁,
        h.corrupt_undelivered₂, h.honest_delivered_eq, rfl⟩, fun _ _ => rfl⟩

/-- **Honest-input privacy (pre-all-submitted):** if at least one honest party `j ∉ C` has not
yet submitted an input (`s₁.inputs j = none`), and `s₁, s₂` match on `C`, arrival flags, and
undelivered/abort flags, then ANY network-port program `liftNet program` produces identical output
distributions on `s₁` and `s₂` regardless of honest inputs or `f`-outputs. -/
theorem eval_runFrom_fsfe_corrupt_preAllSubmitted_eq {α : Type}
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
  obtain ⟨r, s₁'', s₂'', hr₁, hr₂, hR'', hkeep⟩ := sfePreOutputEquiv_step f κ q hR' (by
    rcases q with _ | bq
    · trivial
    · cases bq <;> first | trivial | exact fun _ => hnotAll)
  exact ⟨r, s₁'', s₂'', hr₁, hr₂, hR'', j, hjC, (hkeep j hjC).trans hjnone⟩

/-- **Honest-input privacy (pre-output, even after all inputs arrive):** for any two states
`s₁, s₂` satisfying `SFEPreOutputEquiv C s₁ s₂` (including two full input vectors `x₁, x₂` agreeing
on `C` without requiring `f x₁ i = f x₂ i`), any network-port program `program` that does not
invoke `.deliver i` for `i ∈ C` produces identical output distributions on `s₁` and `s₂`. -/
theorem eval_runFrom_fsfe_corrupt_preDeliver_eq {α : Type}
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
    rcases q with _ | bq
    · trivial
    · cases bq <;> first | trivial | exact fun hiC => absurd hiC hq)
  exact ⟨r, s₁', s₂', hr₁, hr₂, hR'⟩

end HonestInputPrivacy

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
    ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega)
  rcases q with ⟨_, _⟩ | ⟨⟨⟩ | ⟨⟨_, inp⟩ | bq⟩⟩
  · exact .pure _ 2
  · exact .pure _ 2
  · cases inp with
    | input val =>
      dsimp only [otInSFESim, StateT.run]
      cases val <;> split_ifs <;> first | exact h1 _ _ | exact .pure _ 2
    | query =>
      dsimp only [otInSFESim, StateT.run]
      split_ifs <;> first | exact h1 _ _ | exact .pure _ 2
  · cases bq with
    | query =>
      dsimp only [otInSFESim, StateT.run]
      exact h1 _ _
    | abort =>
      dsimp only [otInSFESim, StateT.run]
      split_ifs <;> first | exact h1 _ _ | exact .pure _ 2
    | deliver _ =>
      dsimp only [otInSFESim, StateT.run]
      refine ((OracleComp.IsCostBounded.query _).bind fun _ => ?_).mono (by omega : 1 + 1 ≤ 2)
      split_ifs <;> first
        | exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega)
        | exact .pure _ 1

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

section OTInSFECouplingProof

variable {M : Type} {C : Finset (Fin 2)}
variable {sfe : SFEState 2 (OTMessages M ⊕ Bool)} {sim : OTInSFESimState M} {ot : OTState M}

private theorem OTInSFECoupling.sub_eq (h : OTInSFECoupling C sfe sim ot) (i : Fin 2) :
    (if i = 0 then (if (0 : Fin 2) ∈ C then sim.corruptIn0.isSome else ot.senderMsgs.isSome)
      else (if (1 : Fin 2) ∈ C then sim.corruptIn1.isSome else ot.receiverChoice.isSome)) =
      (sfe.inputs i).isSome := by
  by_cases hi : i ∈ C <;> rcases fin2_eq_zero_or_one i with rfl | rfl
  · simpa only [OTInSFESimState.corruptIn, ↓reduceIte, hi] using
      congrArg Option.isSome (h.in_corrupt 0 hi).1
  · simpa only [OTInSFESimState.corruptIn, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, hi] using
      congrArg Option.isSome (h.in_corrupt 1 hi).1
  · simpa only [OTState.sfeInput, ↓reduceIte, hi, Option.isSome_map] using
      congrArg Option.isSome (h.in_honest 0 hi).symm
  · simpa only [OTState.sfeInput, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, hi,
      Option.isSome_map] using congrArg Option.isSome (h.in_honest 1 hi).symm

private theorem OTInSFECoupling.allSub_eq (h : OTInSFECoupling C sfe sim ot) :
    ((if (0 : Fin 2) ∈ C then sim.corruptIn0.isSome else ot.senderMsgs.isSome) &&
      (if (1 : Fin 2) ∈ C then sim.corruptIn1.isSome else ot.receiverChoice.isSome)) =
      sfe.allSubmitted := by
  have h0 := h.sub_eq 0
  have h1 := h.sub_eq 1
  simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)] at h0 h1
  simp only [h0, h1, SFEState.allSubmitted, Fin.forall_fin_two, Bool.decide_and,
    Bool.decide_eq_true]

private theorem OTInSFECoupling.wf_eq (h : OTInSFECoupling C sfe sim ot) {i : Fin 2}
    (hsub : (sfe.inputs i).isSome = true) :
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
        rw [hhon, Option.isSome_map] at hsub
        exact hsub.symm

private theorem OTInSFECoupling.wf_and_eq (h : OTInSFECoupling C sfe sim ot)
    (hall : sfe.allSubmitted = true) :
    (sim.wf0 C && sim.wf1 C) = (ot.senderMsgs.isSome && ot.receiverChoice.isSome) := by
  have hall' := sfe.allSubmitted_eq_true.mp hall
  have hwf0 := h.wf_eq (hall' 0)
  have hwf1 := h.wf_eq (hall' 1)
  simp only [↓reduceIte, (by decide : (1 : Fin 2) ≠ 0)] at hwf0 hwf1
  rw [hwf0, hwf1]

private theorem OTInSFECoupling.sfeInput_some_iff (h : OTInSFECoupling C sfe sim ot)
    (i : Fin 2) (v : OTMessages M ⊕ Bool) (hm : otInputMatches i v = true) :
    ot.sfeInput i = some v ↔ sfe.inputs i = some v := by
  by_cases hi : i ∈ C
  · rw [(h.in_corrupt i hi).2, Option.filter_eq_some_iff]
    exact ⟨fun ⟨hs, _⟩ => hs, fun hs => ⟨hs, hm⟩⟩
  · rw [h.in_honest i hi]

private theorem OTInSFECoupling.senderMsgs_some_iff (h : OTInSFECoupling C sfe sim ot)
    (msgs : OTMessages M) :
    ot.senderMsgs = some msgs ↔ sfe.inputs 0 = some (.inl msgs) := by
  simpa only [OTState.sfeInput, ↓reduceIte, Option.map_eq_some_iff, Sum.inl.injEq,
    exists_eq_right] using h.sfeInput_some_iff 0 (.inl msgs) rfl

private theorem OTInSFECoupling.receiverChoice_some_iff (h : OTInSFECoupling C sfe sim ot)
    (b : Bool) :
    ot.receiverChoice = some b ↔ sfe.inputs 1 = some (.inr b) := by
  simpa only [OTState.sfeInput, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, Option.map_eq_some_iff,
    Sum.inr.injEq, exists_eq_right] using h.sfeInput_some_iff 1 (.inr b) rfl

private theorem otSFE_partyOutput_zero_of_delivered (hd0 : sfe.delivered 0 = true)
    (hall : sfe.allSubmitted = true) :
    sfe.partyOutput (otEvalFn M) 0 = some (.output (.inl ())) := by
  simp [SFEState.partyOutput, hd0, SFEState.eval?, sfe.allSubmitted_eq_true.mp hall, otEvalFn]

private theorem otSFE_partyOutput_one_of_delivered (hd1 : sfe.delivered 1 = true)
    {v0 v1 : OTMessages M ⊕ Bool} (hs0 : sfe.inputs 0 = some v0) (hs1 : sfe.inputs 1 = some v1) :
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

private theorem OTInSFECoupling.partyOutput_one_eq (h : OTInSFECoupling C sfe sim ot) :
    sfe.partyOutput (otEvalFn M) 1 =
      match ot.receiverOutput with
      | some (.delivered m) => some (.output (.inr m))
      | some .aborted => some .aborted
      | none => if sfe.delivered 1 then some (.output (.inl ())) else none := by
  cases hd1 : sfe.delivered 1 with
  | false =>
    simp only [SFEState.partyOutput, OTState.receiverOutput, h.ot_delivered_eq, h.ot_aborted_eq,
      hd1, Bool.false_and, Bool.not_false, Bool.and_true]
    cases sfe.aborted <;> simp
  | true =>
    have hall := sfe.allSubmitted_eq_true.mp (h.del1_allSub hd1)
    obtain ⟨v0, hs0⟩ := Option.isSome_iff_exists.mp (hall 0)
    obtain ⟨v1, hs1⟩ := Option.isSome_iff_exists.mp (hall 1)
    rw [otSFE_partyOutput_one_of_delivered hd1 hs0 hs1]
    simp only [OTState.receiverOutput, h.ot_delivered_eq, h.ot_aborted_eq, hd1, Bool.not_true,
      Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bool.true_and]
    cases v0 with
    | inl msgs =>
      have hot0 := (h.senderMsgs_some_iff msgs).mpr hs0
      cases v1 with
      | inl _ =>
        cases hot1 : ot.receiverChoice with
        | none => simp [hot0]
        | some b => exact absurd ((h.receiverChoice_some_iff b).mp hot1) (by simp [hs1])
      | inr b => simp [hot0, (h.receiverChoice_some_iff b).mpr hs1]
    | inr _ =>
      cases hot0 : ot.senderMsgs with
      | none => simp
      | some msgs => exact absurd ((h.senderMsgs_some_iff msgs).mp hot0) (by simp [hs0])

private theorem OTInSFECoupling.delivered_false_of_input_none (h : OTInSFECoupling C sfe sim ot)
    {i : Fin 2} (hi : (sfe.inputs i).isNone = true) :
    sfe.delivered 0 = false ∧ sfe.delivered 1 = false := by
  have hnotAll : sfe.allSubmitted = false := by
    simp only [SFEState.allSubmitted, decide_eq_false_iff_not, not_forall]
    exact ⟨i, by simp [Option.isNone_iff_eq_none.mp hi]⟩
  exact ⟨Bool.eq_false_iff.mpr fun h0 => Bool.false_ne_true (hnotAll.symm.trans (h.del0_allSub h0)),
    Bool.eq_false_iff.mpr fun h1 => Bool.false_ne_true (hnotAll.symm.trans (h.del1_allSub h1))⟩

private theorem real_otInSFE_subParty_mem (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (inp : SFEInput (OTMessages M ⊕ Bool))
    (sfe : SFEState 2 (OTMessages M ⊕ Bool)) :
    ((corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).handle
        (.inr (.inr (.inr (.inl (i, inp)))))).run ((), sfe) =
      pure (.inr (.inr (.inl (SFEState.input (otEvalFn M) i inp sfe).fst)),
        ((), (SFEState.input (otEvalFn M) i inp sfe).snd)) := by
  uc_norm [corruptRouter_handle_inr_inr, compose, hybridWrap, Machine.comp, queryAdv, otSFE,
    corruptRouter_handle_inr_inl_of_mem C _ hi]

private theorem real_otInSFE_subBackdoor (κ : ℕ) (C : Finset (Fin 2))
    (bq : SFEBackdoor 2) (sfe : SFEState 2 (OTMessages M ⊕ Bool)) :
    ((corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).handle
        (.inr (.inr (.inr (.inr bq))))).run ((), sfe) =
      pure (.inr (.inr (.inr (SFEState.backdoor bq sfe).fst)),
        ((), (SFEState.backdoor bq sfe).snd)) := by
  uc_norm [corruptRouter_handle_inr_inr, compose, hybridWrap, Machine.comp, queryAdv, otSFE]

private theorem ideal_otInSFE_handle_inl_of_notMem (κ : ℕ) {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : OTInput M) (sim : OTInSFESimState M) (ot : OTState M) :
    ((execMachine (fot M).toProtocol (otInSFESim M) κ C).handle (.inl (i, x))).run (sim, ot) =
      (fun p => (p.1, sim, p.2)) <$> (((fot M).toProtocol κ C).handle (.inl (i, x))).run ot :=
  execMachine_handle_inl_of_notMem (fot M).toProtocol (otInSFESim M) κ C hi x (sim, ot)

private theorem ideal_otInSFE_handle_inr (κ : ℕ) (C : Finset (Fin 2))
    (q : RoutedNetQ 2 (OTInput M)
      (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
    (sim : OTInSFESimState M) (ot : OTState M) :
    ((execMachine (fot M).toProtocol (otInSFESim M) κ C).handle (.inr q)).run (sim, ot) =
      Equiv.prodAssoc _ _ _ <$>
        (corruptRouter C ((fot M).toProtocol κ C)).runFrom
          (liftNet (((otInSFESim M κ C).handle q).run sim)) ot :=
  execMachine_handle_inr (fot M).toProtocol (otInSFESim M) κ C q (sim, ot)

private abbrev OTInSFEStep (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OTInput M) ⊕
      RoutedNetQ 2 (OTInput M)
        (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
    (sfe : SFEState 2 (OTMessages M ⊕ Bool)) (sim : OTInSFESimState M) (ot : OTState M) : Prop :=
  ∃ r sfe' sim' ot',
    ((corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).handle q).run
        ((), sfe) = pure (r, ((), sfe')) ∧
    ((execMachine (fot M).toProtocol (otInSFESim M) κ C).handle q).run (sim, ot) =
        pure (r, (sim', ot')) ∧
    OTInSFECoupling C sfe' sim' ot'

private theorem OTInSFECoupling.update_input (h : OTInSFECoupling C sfe sim ot)
    {i : Fin 2} (hnone : (sfe.inputs i).isNone = true) (val : OTMessages M ⊕ Bool)
    (hhon : i ∉ C → otInputMatches i val = true) :
    OTInSFECoupling C { sfe with inputs := Function.update sfe.inputs i (some val) }
      (if i ∈ C then sim.setCorruptIn i (some val) else sim) (ot.setInput i val) := by
  obtain ⟨hd0, hd1⟩ := h.delivered_false_of_input_none hnone
  have hotNone : ot.sfeInput i = none := by
    rw [Option.isNone_iff_eq_none] at hnone
    by_cases hi : i ∈ C
    · simp [(h.in_corrupt i hi).2, hnone]
    · exact (h.in_honest i hi).symm.trans hnone
  have hotSelf : (ot.setInput i val).sfeInput i = (some val).filter (otInputMatches i) := by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> cases val <;>
      simp only [OTState.setInput, OTState.sfeInput, otInputMatches, Option.filter, ↓reduceIte,
        (by decide : (1 : Fin 2) ≠ 0)] at hotNone ⊢ <;> first | rfl | exact hotNone
  have hotNe : ∀ {j : Fin 2}, j ≠ i → (ot.setInput i val).sfeInput j = ot.sfeInput j :=
    fun {j} hji => by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hji | cases val <;> rfl
  have hotFlags : (ot.setInput i val).delivered = ot.delivered ∧
      (ot.setInput i val).aborted = ot.aborted := by fin_cases i <;> cases val <;> exact ⟨rfl, rfl⟩
  have hsimFlags : (if i ∈ C then sim.setCorruptIn i (some val) else sim).sfeDel0 = sim.sfeDel0 ∧
      (if i ∈ C then sim.setCorruptIn i (some val) else sim).sfeDel1 = sim.sfeDel1 ∧
      (if i ∈ C then sim.setCorruptIn i (some val) else sim).sfeAborted = sim.sfeAborted := by
    split_ifs <;> first | exact ⟨rfl, rfl, rfl⟩ | (fin_cases i <;> exact ⟨rfl, rfl, rfl⟩)
  refine ⟨fun j hj => ?_, fun j hj => ?_, hsimFlags.1.trans h.del0_eq,
    hsimFlags.2.1.trans h.del1_eq, hsimFlags.2.2.trans h.aborted_eq,
    fun h0d => absurd (hd0.symm.trans h0d) Bool.false_ne_true,
    fun h1d => absurd (hd1.symm.trans h1d) Bool.false_ne_true,
    by simpa only [hotFlags.1, hd1, Bool.false_and] using h.ot_delivered_eq,
    hotFlags.2.trans h.ot_aborted_eq⟩
  · by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, hj, ↓reduceIte, hotSelf, and_true]
      fin_cases j <;> simp [OTInSFESimState.setCorruptIn, OTInSFESimState.corruptIn]
    · simp only [Function.update_of_ne hji, hotNe hji]
      split_ifs with hi
      · have hci : (sim.setCorruptIn i (some val)).corruptIn j = sim.corruptIn j := by
          fin_cases i <;> fin_cases j <;> first
            | exact absurd rfl hji
            | simp [OTInSFESimState.setCorruptIn, OTInSFESimState.corruptIn]
        exact hci.symm ▸ h.in_corrupt j hj
      · exact h.in_corrupt j hj
  · by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, hotSelf, Option.filter_some, hhon hj, ↓reduceIte]
    · simp only [Function.update_of_ne hji, hotNe hji, h.in_honest j hj]

private theorem otInSFE_step_party_honest_input (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∉ C) (x : OTInput M) (val : OTMessages M ⊕ Bool)
    (hm : otInputMatches i val = true) (h : OTInSFECoupling C sfe sim ot)
    (hrealHyb : (otInSFEHybrid M κ C).handle (.inl (i, x)) () = do
      let _ ← ProbOracleComp.query
        (spec := partySpec 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEOutput (Unit ⊕ M)))
        (i, .input val)
      return (none, ()))
    (hidealFot : (((fot M).toProtocol κ C).handle (.inl (i, x))).run ot =
      pure (none, if (ot.sfeInput i).isNone then ot.setInput i val else ot)) :
    OTInSFEStep κ C (.inl (i, x)) sfe sim ot := by
  have hreal0 :
      ((corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).handle
          (.inl (i, x))).run ((), sfe) =
        pure (none, ((), if (sfe.inputs i).isNone then
          { sfe with inputs := Function.update sfe.inputs i (some val) } else sfe)) := by
    rw [corruptRouter_handle_inl_of_notMem C _ hi]
    uc_norm [compose, hybridWrap, Machine.comp, StateT.run, hrealHyb, otSFE,
      corruptRouter_handle_inl_of_notMem C _ hi, IdealFunctionality.toProtocol, fsfe,
      SFEState.input]
    split_ifs <;> rfl
  have hideal0 :
      ((execMachine (fot M).toProtocol (otInSFESim M) κ C).handle (.inl (i, x))).run (sim, ot) =
        pure (none, (sim, if (ot.sfeInput i).isNone then ot.setInput i val else ot)) :=
    (ideal_otInSFE_handle_inl_of_notMem κ hi x sim ot).trans <|
      (congrArg ((fun p => (p.1, sim, p.2)) <$> ·) hidealFot).trans (map_pure _ _)
  have hin : (sfe.inputs i).isNone = (ot.sfeInput i).isNone :=
    congrArg Option.isNone (h.in_honest i hi)
  cases hnone : (ot.sfeInput i).isNone with
  | true =>
    have hnoneSfe : (sfe.inputs i).isNone = true := hin.trans hnone
    have hupd := h.update_input hnoneSfe val (fun _ => hm)
    simp only [hi, ↓reduceIte] at hupd
    simp only [hnoneSfe, ↓reduceIte] at hreal0
    simp only [hnone, ↓reduceIte] at hideal0
    exact ⟨none, _, sim, _, hreal0, hideal0, hupd⟩
  | false =>
    have hnoneSfe : (sfe.inputs i).isNone = false := hin.trans hnone
    simp only [hnoneSfe, Bool.false_eq_true, ↓reduceIte] at hreal0
    simp only [hnone, Bool.false_eq_true, ↓reduceIte] at hideal0
    exact ⟨none, sfe, sim, ot, hreal0, hideal0, h⟩

private theorem otInSFE_step_party (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (x : OTInput M)
    (h : OTInSFECoupling C sfe sim ot) :
    OTInSFEStep κ C (.inl (i, x)) sfe sim ot := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  by_cases hi : i ∈ C
  · exact ⟨none, sfe, sim, ot,
      (congrArg (StateT.run · ((), sfe)) (corruptRouter_handle_inl_of_mem C _ hi x)).trans rfl,
      (congrArg (StateT.run · (sim, ot)) (execMachine_handle_inl_of_mem _ _ _ _ hi x)).trans rfl, h⟩
  · rcases fin2_eq_zero_or_one i with rfl | rfl
    · cases x with
      | send msgs =>
        refine otInSFE_step_party_honest_input κ C hi (.send msgs) (.inl msgs) rfl h rfl ?_
        simp only [IdealFunctionality.toProtocol, fot, StateT.run, OTState.sfeInput,
          OTState.setInput, ↓reduceIte, Option.isNone_map]
        split_ifs <;> rfl
      | choose _ | query =>
        exact ⟨none, sfe, sim, ot,
          (congrArg (StateT.run · ((), sfe)) (corruptRouter_handle_inl_of_notMem C _ hi _)).trans
            rfl,
          (ideal_otInSFE_handle_inl_of_notMem κ hi _ sim ot).trans rfl, h⟩
    · cases x with
      | send _ =>
        exact ⟨none, sfe, sim, ot,
          (congrArg (StateT.run · ((), sfe)) (corruptRouter_handle_inl_of_notMem C _ hi _)).trans
            rfl,
          (ideal_otInSFE_handle_inl_of_notMem κ hi _ sim ot).trans rfl, h⟩
      | choose b =>
        refine otInSFE_step_party_honest_input κ C hi (.choose b) (.inr b) rfl h rfl ?_
        simp only [IdealFunctionality.toProtocol, fot, StateT.run, OTState.sfeInput,
          OTState.setInput, h10, ↓reduceIte, Option.isNone_map]
        split_ifs <;> rfl
      | query =>
        refine ⟨ot.receiverOutput, sfe, sim, ot, ?_,
          (ideal_otInSFE_handle_inl_of_notMem κ hi .query sim ot).trans rfl, h⟩
        rw [corruptRouter_handle_inl_of_notMem C _ hi]
        uc_norm [compose, hybridWrap, Machine.comp, otInSFEHybrid, otSFE,
          corruptRouter_handle_inl_of_notMem C _ hi, IdealFunctionality.toProtocol, fsfe,
          SFEState.input_query, StateT.run, Equiv.prodAssoc_apply, h.partyOutput_one_eq]
        cases ot.receiverOutput with
        | none => split_ifs <;> rfl
        | some out => cases out <;> rfl

private theorem ideal_otInSFE_subParty_input_none (κ : ℕ) (C : Finset (Fin 2))
    {i : Fin 2} (hi : i ∈ C) (val : OTMessages M ⊕ Bool)
    (hsim : (sim.corruptIn i).isNone = true) (hot : ot.sfeInput i = none) :
    ((execMachine (fot M).toProtocol (otInSFESim M) κ C).handle
        (.inr (.inr (.inr (.inl (i, .input val)))))).run (sim, ot) =
      pure (.inr (.inr (.inl none)), (sim.setCorruptIn i (some val), ot.setInput i val)) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rw [ideal_otInSFE_handle_inr]
  dsimp only [otInSFESim, StateT.run]
  rcases fin2_eq_zero_or_one i with rfl | rfl <;>
    · simp only [OTInSFESimState.corruptIn, h10, ↓reduceIte] at hsim
      simp only [OTState.sfeInput, h10, ↓reduceIte, Option.map_eq_none_iff] at hot
      cases val
      all_goals uc_norm [hi, h10, ↓reduceIte, hsim, OTInSFESimState.setCorruptIn, OTState.setInput,
        liftNet, queryNet, corruptRouter_handle_inr_inl_of_mem C _ hi]
      simp only [IdealFunctionality.toProtocol, fot, StateT.run, h10, hot,
        Option.isNone_none, ↓reduceIte]
      rfl

private theorem OTInSFECoupling.withFlags (h : OTInSFECoupling C sfe sim ot)
    {del : Fin 2 → Bool} {ab d0 d1 abS od oa : Bool}
    (h0 : d0 = del 0) (h1 : d1 = del 1) (hab : abS = ab)
    (h0s : del 0 = true → sfe.allSubmitted = true)
    (h1s : del 1 = true → sfe.allSubmitted = true)
    (hod : od = (del 1 && ot.senderMsgs.isSome && ot.receiverChoice.isSome))
    (hoa : oa = (ab && !del 1)) :
    OTInSFECoupling C { sfe with delivered := del, aborted := ab }
      { sim with sfeDel0 := d0, sfeDel1 := d1, sfeAborted := abS }
      { ot with delivered := od, aborted := oa } :=
  ⟨h.in_corrupt, h.in_honest, h0, h1, hab, h0s, h1s, hod, hoa⟩

private theorem otInSFE_step_subParty (κ : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (inp : SFEInput (OTMessages M ⊕ Bool)) (h : OTInSFECoupling C sfe sim ot) :
    OTInSFEStep κ C (.inr (.inr (.inr (.inl (i, inp))))) sfe sim ot := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  by_cases hi : i ∈ C
  · cases inp with
    | input val =>
      have hrealI := real_otInSFE_subParty_mem κ C hi (.input val) sfe
      cases hnone : (sfe.inputs i).isNone with
      | true =>
        simp only [SFEState.input, hnone, ↓reduceIte] at hrealI
        have hupd := h.update_input hnone val (fun hin => absurd hi hin)
        simp only [hi, ↓reduceIte] at hupd
        exact ⟨.inr (.inr (.inl none)), _, sim.setCorruptIn i (some val), ot.setInput i val,
          hrealI,
          ideal_otInSFE_subParty_input_none κ C hi val ((h.in_corrupt i hi).1.symm ▸ hnone)
            (by simp [(h.in_corrupt i hi).2, Option.isNone_iff_eq_none.mp hnone]), hupd⟩
      | false =>
        simp only [SFEState.input, hnone, Bool.false_eq_true, ↓reduceIte] at hrealI
        have hsim : (sim.corruptIn i).isNone = false := (h.in_corrupt i hi).1.symm ▸ hnone
        refine ⟨.inr (.inr (.inl none)), sfe, sim, ot, hrealI, ?_, h⟩
        rw [ideal_otInSFE_handle_inr]
        rcases fin2_eq_zero_or_one i with rfl | rfl <;>
          simp only [OTInSFESimState.corruptIn, h10, ↓reduceIte] at hsim <;>
          simp only [otInSFESim, StateT.run, hi, h10, ↓reduceIte, hsim, Bool.false_eq_true] <;> rfl
    | query =>
      refine ⟨.inr (.inr (.inl (sfe.partyOutput (otEvalFn M) i))), sfe, sim, ot,
        real_otInSFE_subParty_mem κ C hi .query sfe, ?_, h⟩
      rw [ideal_otInSFE_handle_inr]
      rcases fin2_eq_zero_or_one i with rfl | rfl
      · have hout0 : sfe.partyOutput (otEvalFn M) 0 = if sim.sfeDel0 then some (.output (.inl ()))
            else if sim.sfeAborted then some .aborted else none := by
          cases hd0 : sfe.delivered 0
          · simp [SFEState.partyOutput, h.del0_eq, h.aborted_eq, hd0]
          · simpa [h.del0_eq, hd0] using otSFE_partyOutput_zero_of_delivered hd0 (h.del0_allSub hd0)
        simp only [otInSFESim, StateT.run, hi, ↓reduceIte, hout0]
        rfl
      · cases hd1 : sfe.delivered 1 with
        | false =>
          cases hab : sfe.aborted <;>
            simp only [otInSFESim, StateT.run, hi, h10, ↓reduceIte, h.del1_eq, hd1,
              Bool.false_eq_true, SFEState.partyOutput, h.aborted_eq, hab] <;> rfl
        | true =>
          have hwfAnd := h.wf_and_eq (h.del1_allSub hd1)
          cases hwf : sim.wf0 C && sim.wf1 C with
          | true =>
            obtain ⟨⟨msgs, hot0⟩, ⟨b, hot1⟩⟩ := ((Bool.and_eq_true _ _).mp
              (hwfAnd.symm.trans hwf)).imp Option.isSome_iff_exists.mp Option.isSome_iff_exists.mp
            have hotOut : ot.receiverOutput = some (.delivered (msgs.select b)) := by
              simp [OTState.receiverOutput, h.ot_aborted_eq, h.ot_delivered_eq, hd1, hot0, hot1]
            dsimp only [otInSFESim, StateT.run]
            uc_norm [h.partyOutput_one_eq, hotOut, hi, h10, ↓reduceIte, h.del1_eq, hd1, hwf,
              liftNet, queryNet, corruptRouter_handle_inr_inl_of_mem C _ hi]
            simp only [IdealFunctionality.toProtocol, fot, StateT.run, h10, ↓reduceIte, hotOut]
            rfl
          | false =>
            simp only [otInSFESim, StateT.run, hi, h10, ↓reduceIte, h.del1_eq, hd1, hwf,
              Bool.false_eq_true, h.partyOutput_one_eq,
              show ot.receiverOutput = none by simp [OTState.receiverOutput, h.ot_aborted_eq,
                h.ot_delivered_eq, hd1, hwfAnd.symm.trans hwf]]
            rfl
  · refine ⟨.inr (.inr (.inl none)), sfe, sim, ot,
      by uc_norm [corruptRouter_handle_inr_inr, compose, hybridWrap, Machine.comp, queryAdv,
        corruptRouter_handle_inr_inl_of_notMem C _ hi], ?_, h⟩
    rw [ideal_otInSFE_handle_inr]
    cases inp <;> simp only [otInSFESim, StateT.run, hi, ↓reduceIte] <;> rfl

private theorem otInSFE_step_subBackdoor (κ : ℕ) (C : Finset (Fin 2)) (bq : SFEBackdoor 2)
    (h : OTInSFECoupling C sfe sim ot) :
    OTInSFEStep κ C (.inr (.inr (.inr (.inr bq)))) sfe sim ot := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hfotQ : ((corruptRouter C ((fot M).toProtocol κ C)).handle (.inr (.inr .query))).run
      (ot : (corruptRouter C ((fot M).toProtocol κ C)).State) =
      pure (.inr (.status ot.status), ot) := rfl
  cases bq with
  | query =>
    refine ⟨.inr (.inr (.inr (.status sfe.status))), sfe, sim, ot,
      real_otInSFE_subBackdoor κ C .query sfe, ?_, h⟩
    rw [ideal_otInSFE_handle_inr]
    dsimp only [otInSFESim, StateT.run]
    uc_norm [liftNet, queryNet, hfotQ]
    dsimp only [Equiv.prodAssoc, Equiv.coe_fn_mk]
    have hst : (⟨fun i =>
        if i = 0 then if 0 ∈ C then sim.corruptIn0.isSome else ot.status.senderReady
        else if 1 ∈ C then sim.corruptIn1.isSome else ot.status.receiverReady,
        fun i => if i = 0 then sim.sfeDel0 else sim.sfeDel1, sim.sfeAborted⟩ : SFEStatus 2) =
        sfe.status := by
      cases sfe
      simp only [SFEState.status, OTState.status, h.aborted_eq]
      exact congrArg₂ (SFEStatus.mk · · _) (_root_.funext h.sub_eq)
        (_root_.funext fun i => by fin_cases i <;> simp [h.del0_eq, h.del1_eq])
    rw [hst]
    rfl
  | deliver j =>
    have hrealD := real_otInSFE_subBackdoor κ C (.deliver j) sfe
    cases hcond : sfe.allSubmitted && !sfe.aborted with
    | false =>
      simp only [SFEState.backdoor, hcond, Bool.false_eq_true, ↓reduceIte] at hrealD
      refine ⟨.inr (.inr (.inr .ack)), sfe, sim, ot, hrealD, ?_, h⟩
      rw [ideal_otInSFE_handle_inr]
      dsimp only [otInSFESim, StateT.run]
      uc_norm [liftNet, queryNet, hfotQ, OTState.status, h.allSub_eq, h.aborted_eq, hcond,
        Bool.false_eq_true, ↓reduceIte]
    | true =>
      obtain ⟨hall, hnotAb'⟩ := (Bool.and_eq_true _ _).mp hcond
      have hnotAb : sfe.aborted = false := by simpa using hnotAb'
      have hwfAnd := h.wf_and_eq hall
      simp only [SFEState.backdoor, hcond, ↓reduceIte] at hrealD
      rcases fin2_eq_zero_or_one j with rfl | rfl
      · refine ⟨.inr (.inr (.inr .ack)), _, { sim with sfeDel0 := true }, ot, hrealD, ?_,
          h.withFlags (by simp) (by simp [h.del1_eq]) h.aborted_eq (fun _ => hall) (fun _ => hall)
            (by simp [h.ot_delivered_eq]) (by simp [h.ot_aborted_eq])⟩
        rw [ideal_otInSFE_handle_inr]
        dsimp only [otInSFESim, StateT.run]
        uc_norm [liftNet, queryNet, hfotQ, OTState.status, h.allSub_eq, h.aborted_eq, hcond]
      · cases hwf : sim.wf0 C && sim.wf1 C with
        | false =>
          refine ⟨.inr (.inr (.inr .ack)), _, { sim with sfeDel1 := true }, ot, hrealD, ?_,
            h.withFlags (by simp [h.del0_eq]) (by simp) h.aborted_eq (fun _ => hall) (fun _ => hall)
              (by simp [hwfAnd.symm.trans hwf, h.ot_delivered_eq, Bool.and_assoc])
              (by simp [hnotAb, h.ot_aborted_eq])⟩
          rw [ideal_otInSFE_handle_inr]
          dsimp only [otInSFESim, StateT.run]
          uc_norm [liftNet, queryNet, hfotQ, OTState.status, h.allSub_eq, h.aborted_eq, hcond,
            h10, hwf, Bool.false_eq_true, ↓reduceIte]
        | true =>
          have hboth : (ot.senderMsgs.isSome && ot.receiverChoice.isSome) = true :=
            hwfAnd.symm.trans hwf
          have hotAb : ot.aborted = false := by simpa [hnotAb] using h.ot_aborted_eq
          refine ⟨.inr (.inr (.inr .ack)), _, { sim with sfeDel1 := true },
            { ot with delivered := true }, hrealD, ?_,
            h.withFlags (by simp [h.del0_eq]) (by simp) h.aborted_eq (fun _ => hall) (fun _ => hall)
              (by simp [hboth]) (by simp [hnotAb, h.ot_aborted_eq])⟩
          rw [ideal_otInSFE_handle_inr]
          dsimp only [otInSFESim, StateT.run]
          uc_norm [liftNet, queryNet, hfotQ, OTState.status, h.allSub_eq, h.aborted_eq, hcond,
            h10, hwf, ↓reduceIte]
          uc_norm [corruptRouter_handle_inr_inr]
          simp only [IdealFunctionality.toProtocol, fot, StateT.run, hboth, hotAb,
            Bool.not_false, Bool.and_self, ↓reduceIte]
          rfl
  | abort =>
    cases hd1 : sfe.delivered 1 with
    | false =>
      have hotDelF : ot.delivered = false := by simpa [hd1] using h.ot_delivered_eq
      refine ⟨.inr (.inr (.inr .ack)), { sfe with aborted := true },
        { sim with sfeAborted := true }, { ot with aborted := true },
        real_otInSFE_subBackdoor κ C .abort sfe, ?_,
        h.withFlags h.del0_eq h.del1_eq rfl h.del0_allSub h.del1_allSub h.ot_delivered_eq
          (by simp [hd1])⟩
      rw [ideal_otInSFE_handle_inr]
      dsimp only [otInSFESim, StateT.run]
      uc_norm [liftNet, queryNet, corruptRouter_handle_inr_inr, h.del1_eq, hd1, Bool.not_false,
        ↓reduceIte]
      simp only [IdealFunctionality.toProtocol, fot, StateT.run, hotDelF, Bool.not_false,
        ↓reduceIte]
      rfl
    | true =>
      refine ⟨.inr (.inr (.inr .ack)), { sfe with aborted := true },
        { sim with sfeAborted := true }, ot, real_otInSFE_subBackdoor κ C .abort sfe, ?_,
        h.withFlags h.del0_eq h.del1_eq rfl h.del0_allSub h.del1_allSub h.ot_delivered_eq
          (by simp [hd1, h.ot_aborted_eq])⟩
      rw [ideal_otInSFE_handle_inr]
      simp only [otInSFESim, StateT.run, h.del1_eq, hd1, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      rfl

private theorem otInSFE_handle_step (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × OTInput M) ⊕
      RoutedNetQ 2 (OTInput M)
        (Unit ⊕ RoutedNetQ 2 (SFEInput (OTMessages M ⊕ Bool)) (SFEBackdoor 2)))
    (h : OTInSFECoupling C sfe sim ot) :
    OTInSFEStep κ C q sfe sim ot := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨⟨⟩ | ⟨⟨i, inp⟩ | bq⟩⟩⟩
  · exact otInSFE_step_party κ C i x h
  · refine ⟨.inl none, sfe, sim, ot, ?_, (ideal_otInSFE_handle_inr κ C _ sim ot).trans rfl, h⟩
    by_cases hi : i ∈ C
    · rw [corruptRouter_handle_inr_inl_of_mem C _ hi]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> cases x <;>
        first | rfl | uc_norm [compose, hybridWrap, Machine.comp, otInSFEHybrid,
          corruptRouter_handle_inl_of_mem C _ hi, StateT.run_map, StateT.run]
    · exact (congrArg (StateT.run · ((), sfe))
        (corruptRouter_handle_inr_inl_of_notMem C _ hi x)).trans rfl
  · exact ⟨.inr (.inl ()), sfe, sim, ot,
      by uc_norm [corruptRouter_handle_inr_inr, compose, hybridWrap, Machine.comp, otInSFEHybrid,
        StateT.run_map, StateT.run],
      (ideal_otInSFE_handle_inr κ C _ sim ot).trans rfl, h⟩
  · exact otInSFE_step_subParty κ C i inp h
  · exact otInSFE_step_subBackdoor κ C bq h

end OTInSFECouplingProof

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
  have hinitR :
      (corruptRouter C (compose (otInSFEHybrid M) (otSFE M).toProtocol κ C)).init =
        pure ((), ({} : SFEState 2 (OTMessages M ⊕ Bool))) := rfl
  have hinitI :
      (execMachine (fot M).toProtocol (otInSFESim M) κ C).init =
        pure (({} : OTInSFESimState M), ({} : OTState M)) := rfl
  rw [exec_dummyAdversary]
  dsimp only [exec, Machine.run, Machine.link]
  congr 1
  uc_norm [hinitR, hinitI]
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
  uc_norm [hrR, hrI]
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
      SFEState.input, SFEState.backdoor, SFEState.partyOutput, StateT.run,
      ProbOracleComp.sample_pure]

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
    simp [sAll, SFEState.allSubmitted, Fin.forall_fin_two]
  rw [Machine.eval_run_eq_bind_closeEval]
  uc_norm [otSFE, IdealFunctionality.toProtocol, fsfe, SFEState.input, SFEState.backdoor,
    StateT.run, Option.isNone_none, ↓reduceIte, Cslib.Tactic.UpdateSimp.reduceUpdate,
    show sAll.allSubmitted = true from hall, Bool.not_false, Bool.and_self, SFEState.partyOutput,
    SFEState.eval?, Fin.forall_fin_two, Option.isSome_some, and_self, ↓reduceDIte, otEvalFn,
    Option.map_some]

end Cslib.Crypto.Protocols.UC
