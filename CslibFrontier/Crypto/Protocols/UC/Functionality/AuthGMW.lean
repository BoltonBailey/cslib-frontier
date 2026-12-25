/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Execution

/-!
# Ideal Authenticated Committed-Wire-Share Functionality `fAuthGMW`

This module defines the `n`-party authenticated committed-wire-share functionality
`fAuthGMW (n : ℕ) (cap : ℕ → ℕ)` for this library's static-corruption, pull-only UC execution
model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`, adapting the execution framework of
[Canetti2020], Section 4). It is an original library construction providing the authenticated
reactive arithmetic-black-box interface over Boolean wires used by malicious `n`-party GMW
circuit evaluation (targeting `fsfe`, [BonehShoup2023], §23.5.3, pp. 1043–1044; cf.
[Goldreich2004], Section 7.5.2.3, pp. 705–707) and designed for modular realization from pairwise
committed OT and broadcast.

## Functionality box (textbook style)

```text
+----------------------------------------------------------------------------------+
| Ideal Functionality fAuthGMW (n : N) (cap : N -> N)                              |
| Parties: i : Fin n. Static C routed externally via corruptRouter C.              |
| State:   cap := cap k, wires : N -> Option Bool, inputVal : N -> Fin n -> ...,   |
|          wireCmd : N -> Fin n -> Option (AuthGMWWireOp n),                       |
|          openVote : N -> Fin n -> Fin n -> Bool,                                 |
|          opened : N -> Fin n -> Bool, aborted := false.                          |
+----------------------------------------------------------------------------------+
| Party i -- AuthGMWInput n:                                                       |
|   commitInput w owner b: if w < cap && wireCmd w i = none, record wireCmd w i    |
|                          := some (.input owner), and if i = owner record         |
|                          inputVal w owner := some b. Return none.                |
|   gate w op:             if w < cap && op.inBounds cap && wireCmd w i = none,    |
|                          record wireCmd w i := some (.gate op). Return none.     |
|   openTo w r:            if w < cap, set openVote w r i := true. Return none.    |
|   queryWire w:           if w < cap && wires w is some, return some .wireReady;  |
|                          else if aborted, return some .aborted; else none.       |
|   queryOpen w:           if w < cap && opened w i, return (wires w).map .opened; |
|                          else if aborted, return some .aborted; else none.       |
| Backdoor -- AuthGMWBackQ n:                                                      |
|   queryWire w op:        return .wireStatus votes defined aborted (no bits!).    |
|   queryOpen w r:         return .openStatus votes opened aborted (no bits!).     |
|   deliverWire w op:      if w < cap && op.inBounds cap && !aborted &&            |
|                          wires w = none && all parties voted (w, op) and         |
|                          evalWireOp w op = some v, set wires w := some v.        |
|   deliverOpen w r:       if w < cap && !aborted && wires w is some &&            |
|                          all parties voted openTo w r, set opened w r := true.   |
|   abort:                 set aborted := true; return .ack.                       |
+----------------------------------------------------------------------------------+
```

*The Lean definitions below are authoritative; the box above is a reading aid.*

## Model-specific mechanics

* *`κ`-independent interface with bounded wire IDs.* All message types (`AuthGMWInput n`,
  `AuthGMWOutput`, `AuthGMWBackQ n`, `AuthGMWBackR n`) are independent of `κ` for compatibility
  with `UC.compose`; `fAuthGMW n cap` captures `cap κ` at `init` and ignores wire IDs `≥ cap κ`.
* *All-party consensus and minimal leakage.* No wire is defined or opened without agreement of
  all `n` parties (preventing a corrupted party from hijacking an honest party's wire or opening
  an internal wire). Backdoor queries return only vote/defined/opened/aborted flags, never wire
  bit values; a party learns an opened bit only through its own `queryOpen` port.
* *Selective abort with persistent openings.* Already-opened wires remain readable after `abort`
  (`opened w i` is checked before `aborted`), matching `fsfe`'s persistent delivery semantics;
  future `deliverWire` and `deliverOpen` calls become no-ops.

## How to audit this file

See `manual/workflows/uc-tcb-audit.md` for the UC TCB checklist. The security meaning of any
theorem mentioning `fAuthGMW` depends on `AuthGMWGateOp`, `AuthGMWWireOp`, `AuthGMWInput`,
`AuthGMWOutput`, `AuthGMWBackQ`, `AuthGMWBackR`, `AuthGMWState`, `AuthGMWState.evalWireOp`,
`AuthGMWState.onInput`, `AuthGMWState.onBackdoor`, and `fAuthGMW` below.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWGateOp`, `Cslib.Crypto.Protocols.UC.AuthGMWWireOp`,
  `Cslib.Crypto.Protocols.UC.AuthGMWWireOp.deps`, `Cslib.Crypto.Protocols.UC.AuthGMWInput`,
  `Cslib.Crypto.Protocols.UC.AuthGMWOutput`, `Cslib.Crypto.Protocols.UC.AuthGMWBackQ`,
  `Cslib.Crypto.Protocols.UC.AuthGMWBackR`, `Cslib.Crypto.Protocols.UC.AuthGMWState`: request,
  reply, backdoor, and state types for `fAuthGMW`.
* `Cslib.Crypto.Protocols.UC.fAuthGMW`: the `n`-party authenticated committed-wire-share ideal
  functionality.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWWireOp.inBounds_iff_deps`,
  `Cslib.Crypto.Protocols.UC.AuthGMWWireOp.depsReady_eq`,
  `Cslib.Crypto.Protocols.UC.AuthGMWState.evalWireOp_isSome_iff_deps`,
  `Cslib.Crypto.Protocols.UC.AuthGMWState.onInput_frame`,
  `Cslib.Crypto.Protocols.UC.AuthGMWState.onBackdoor_fields`,
  `Cslib.Crypto.Protocols.UC.AuthGMWState.onBackdoor_deliverOpen_eq_self`: shared transition frame
  and wire-evaluation lemmas.
* `Cslib.Crypto.Protocols.UC.fAuthGMW_isBounded`,
  `Cslib.Crypto.Protocols.UC.fAuthGMW_polyBounded`: zero-call budget bounds for `fAuthGMW`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC execution and ideal
  functionalities.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party Boolean circuit evaluation architecture.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Interface and state types -/

/-- Non-input Boolean gate operations on committed wires of `fAuthGMW`. -/
inductive AuthGMWGateOp : Type
  | const (b : Bool)
  | not (w₁ : ℕ)
  | xor (w₁ w₂ : ℕ)
  | and (w₁ w₂ : ℕ)
  deriving DecidableEq, Repr

/-- Wire-defining operations of `fAuthGMW`: input commitment owned by `owner`, or a gate. -/
inductive AuthGMWWireOp (n : ℕ) : Type
  | input (owner : Fin n)
  | gate (op : AuthGMWGateOp)
  deriving DecidableEq, Repr

/-- Whether every wire ID referenced by a gate operation is strictly below `cap`. -/
def AuthGMWGateOp.inBounds (cap : ℕ) : AuthGMWGateOp → Bool
  | .const _ => true
  | .not w₁ => decide (w₁ < cap)
  | .xor w₁ w₂ => decide (w₁ < cap ∧ w₂ < cap)
  | .and w₁ w₂ => decide (w₁ < cap ∧ w₂ < cap)

/-- Whether every wire ID referenced by a wire operation is strictly below `cap`. -/
def AuthGMWWireOp.inBounds {n : ℕ} (cap : ℕ) : AuthGMWWireOp n → Bool
  | .input _ => true
  | .gate op => op.inBounds cap

/-- Party-port inputs of `fAuthGMW n cap`. -/
inductive AuthGMWInput (n : ℕ) : Type
  | commitInput (w : ℕ) (owner : Fin n) (b : Bool)
  | gate (w : ℕ) (op : AuthGMWGateOp)
  | openTo (w : ℕ) (recipient : Fin n)
  | queryWire (w : ℕ)
  | queryOpen (w : ℕ)
  deriving DecidableEq, Repr

/-- Party-port outputs of `fAuthGMW`: wire-defined notification, opened bit, or abort. -/
inductive AuthGMWOutput : Type
  | wireReady
  | opened (b : Bool)
  | aborted
  deriving DecidableEq, Repr

/-- Backdoor queries of `fAuthGMW n cap`: non-leaking status queries, scheduled wire/opening
delivery, and abort. -/
inductive AuthGMWBackQ (n : ℕ) : Type
  | queryWire (w : ℕ) (op : AuthGMWWireOp n)
  | queryOpen (w : ℕ) (recipient : Fin n)
  | deliverWire (w : ℕ) (op : AuthGMWWireOp n)
  | deliverOpen (w : ℕ) (recipient : Fin n)
  | abort
  deriving DecidableEq, Repr

/-- Backdoor replies of `fAuthGMW n cap`: non-leaking vote/status flags or acknowledgement. -/
inductive AuthGMWBackR (n : ℕ) : Type
  | wireStatus (votes : Fin n → Bool) (defined : Bool) (aborted : Bool)
  | openStatus (votes : Fin n → Bool) (opened : Bool) (aborted : Bool)
  | ack

/-- Private state of `fAuthGMW n cap`. -/
structure AuthGMWState (n : ℕ) : Type where
  /-- Wire-ID upper bound `cap κ` captured at initialization. -/
  cap : ℕ
  /-- Logical bit value of each defined wire `w < cap`. -/
  wires : ℕ → Option Bool := fun _ => none
  /-- Write-once input bit submitted by `owner` for wire `w < cap`. -/
  inputVal : ℕ → Fin n → Option Bool := fun _ _ => none
  /-- Write-once wire-defining command voted by party `i` on wire `w < cap`. -/
  wireCmd : ℕ → Fin n → Option (AuthGMWWireOp n) := fun _ _ => none
  /-- Monotone vote recording whether party `i` authorized opening wire `w` to `recipient`. -/
  openVote : ℕ → Fin n → Fin n → Bool := fun _ _ _ => false
  /-- Monotone flag recording whether wire `w` has been opened to `recipient`. -/
  opened : ℕ → Fin n → Bool := fun _ _ => false
  /-- Whether the functionality has been aborted. -/
  aborted : Bool := false

/-! ### Pure transitions and ideal functionality -/

/-- Evaluate a wire-defining operation against the current `wires` and `inputVal` tables. -/
def AuthGMWState.evalWireOp {n : ℕ} (s : AuthGMWState n) (w : ℕ) : AuthGMWWireOp n → Option Bool
  | .input owner => s.inputVal w owner
  | .gate (.const b) => some b
  | .gate (.not w₁) => (s.wires w₁).map (!·)
  | .gate (.xor w₁ w₂) =>
    match s.wires w₁, s.wires w₂ with
    | some a, some b => some (a ^^ b)
    | _, _ => none
  | .gate (.and w₁ w₂) =>
    match s.wires w₁, s.wires w₂ with
    | some a, some b => some (a && b)
    | _, _ => none

/-- Pure party-port step of `fAuthGMW`. Input/gate votes are write-once per `(w, i)`; opening votes
are monotone; `queryOpen` prioritizes already-delivered openings over `aborted`. -/
def AuthGMWState.onInput {n : ℕ} (i : Fin n) (x : AuthGMWInput n) (s : AuthGMWState n) :
    Option AuthGMWOutput × AuthGMWState n :=
  match x with
  | .commitInput w owner b =>
    if w < s.cap ∧ (s.wireCmd w i).isNone then
      let cmd' := fun w' j => if w' = w ∧ j = i then some (.input owner) else s.wireCmd w' j
      let inVal' :=
        if i = owner then
          fun w' j => if w' = w ∧ j = owner then some b else s.inputVal w' j
        else s.inputVal
      (none, { s with wireCmd := cmd', inputVal := inVal' })
    else (none, s)
  | .gate w op =>
    if w < s.cap ∧ op.inBounds s.cap ∧ (s.wireCmd w i).isNone then
      let cmd' := fun w' j => if w' = w ∧ j = i then some (.gate op) else s.wireCmd w' j
      (none, { s with wireCmd := cmd' })
    else (none, s)
  | .openTo w recipient =>
    if w < s.cap then
      let ov' := fun w' r j => if w' = w ∧ r = recipient ∧ j = i then true else s.openVote w' r j
      (none, { s with openVote := ov' })
    else (none, s)
  | .queryWire w =>
    if w < s.cap ∧ (s.wires w).isSome then (some .wireReady, s)
    else if s.aborted then (some .aborted, s)
    else (none, s)
  | .queryOpen w =>
    if w < s.cap ∧ s.opened w i then ((s.wires w).map .opened, s)
    else if s.aborted then (some .aborted, s)
    else (none, s)

/-- Pure backdoor step of `fAuthGMW`. Queries never leak wire values; `deliverWire` and
`deliverOpen` require unanimous party votes and `!s.aborted`; `abort` is sticky. -/
def AuthGMWState.onBackdoor {n : ℕ} (q : AuthGMWBackQ n) (s : AuthGMWState n) :
    AuthGMWBackR n × AuthGMWState n :=
  match q with
  | .queryWire w op =>
    if w < s.cap then
      (.wireStatus (fun i => op.inBounds s.cap && decide (s.wireCmd w i = some op))
        (s.wires w).isSome s.aborted, s)
    else
      (.wireStatus (fun _ => false) false s.aborted, s)
  | .queryOpen w r =>
    if w < s.cap then
      (.openStatus (fun i => s.openVote w r i) (s.opened w r) s.aborted, s)
    else
      (.openStatus (fun _ => false) false s.aborted, s)
  | .deliverWire w op =>
    if w < s.cap ∧ op.inBounds s.cap ∧ !s.aborted ∧ (s.wires w).isNone ∧
        ∀ i : Fin n, s.wireCmd w i = some op then
      match s.evalWireOp w op with
      | some v => (.ack, { s with wires := fun w' => if w' = w then some v else s.wires w' })
      | none => (.ack, s)
    else (.ack, s)
  | .deliverOpen w r =>
    if w < s.cap ∧ !s.aborted ∧ (s.wires w).isSome ∧ ∀ i : Fin n, s.openVote w r i = true then
      (.ack, { s with opened := fun w' r' => if w' = w ∧ r' = r then true else s.opened w' r' })
    else (.ack, s)
  | .abort => (.ack, { s with aborted := true })

/-- The `n`-party authenticated committed-wire-share ideal functionality `fAuthGMW n cap`. -/
def fAuthGMW (n : ℕ) (cap : ℕ → ℕ) :
    IdealFunctionality n (AuthGMWInput n) AuthGMWOutput (AuthGMWBackQ n) (AuthGMWBackR n) where
  State := AuthGMWState n
  init κ _ := pure { cap := cap κ }
  onInput i x s := pure (s.onInput i x)
  onBackdoor q s := pure (s.onBackdoor q)

/-- Wire IDs whose values are read when evaluating an `AuthGMWWireOp`. -/
def AuthGMWWireOp.deps {n : ℕ} : AuthGMWWireOp n → List ℕ
  | .input _ => []
  | .gate (.const _) => []
  | .gate (.not w₁) => [w₁]
  | .gate (.xor w₁ w₂) => [w₁, w₂]
  | .gate (.and w₁ w₂) => [w₁, w₂]

/-- `op.inBounds cap = true` iff every dependency wire of `op` is strictly below `cap`. -/
theorem AuthGMWWireOp.inBounds_iff_deps {n : ℕ} (cap : ℕ) (op : AuthGMWWireOp n) :
    op.inBounds cap = true ↔ ∀ u ∈ op.deps, u < cap := by
  cases op with
  | input _ => simp [AuthGMWWireOp.inBounds, AuthGMWWireOp.deps]
  | gate g => cases g <;> simp [AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds, AuthGMWWireOp.deps]

/-- Check whether every dependency wire of `op` is present in `ready`. -/
def AuthGMWWireOp.depsReady {n : ℕ} (ready : List ℕ) : AuthGMWWireOp n → Bool
  | .input _ | .gate (.const _) => true
  | .gate (.not w₁) => ready.contains w₁
  | .gate (.xor w₁ w₂) | .gate (.and w₁ w₂) => ready.contains w₁ && ready.contains w₂

/-- Evaluating `op.depsReady ready` equals evaluating `f` across `op.deps` whenever `ready.contains`
agrees pointwise with `f`. -/
theorem AuthGMWWireOp.depsReady_eq {n : ℕ} (ready : List ℕ) {f : ℕ → Bool}
    (hf : ∀ w, ready.contains w = f w) (op : AuthGMWWireOp n) :
    op.depsReady ready = op.deps.all f := by
  cases op with
  | input _ => rfl
  | gate g =>
    cases g <;>
      simp only [AuthGMWWireOp.depsReady, AuthGMWWireOp.deps, List.all_cons, List.all_nil,
        Bool.and_true, hf]

/-- `s.evalWireOp w op` succeeds iff the owner's input bit (for `.input`) or every dependency wire
(for `.gate`) is defined in `s`. -/
theorem AuthGMWState.evalWireOp_isSome_iff_deps {n : ℕ} (s : AuthGMWState n) (w : ℕ)
    (op : AuthGMWWireOp n) :
    (s.evalWireOp w op).isSome = true ↔
      match op with
      | .input owner => (s.inputVal w owner).isSome = true
      | .gate _ => ∀ u ∈ op.deps, (s.wires u).isSome = true := by
  cases op with
  | input owner => simp [AuthGMWState.evalWireOp]
  | gate g =>
    cases g with
    | const _ => simp [AuthGMWState.evalWireOp, AuthGMWWireOp.deps]
    | not w₁ => simp [AuthGMWState.evalWireOp, AuthGMWWireOp.deps]
    | xor w₁ w₂ =>
      cases h₁ : s.wires w₁ <;> cases h₂ : s.wires w₂ <;>
        simp [AuthGMWState.evalWireOp, AuthGMWWireOp.deps, h₁, h₂]
    | and w₁ w₂ =>
      cases h₁ : s.wires w₁ <;> cases h₂ : s.wires w₂ <;>
        simp [AuthGMWState.evalWireOp, AuthGMWWireOp.deps, h₁, h₂]

/-- Frame and monotonicity invariants of `AuthGMWState.onInput`: party `i`'s input preserves `cap`,
`wires`, `opened`, `aborted`, all other parties' command/input/open-vote slots, never overwrites
previously set `wireCmd` entries, and preserves `inputVal` monotonicity and the invariant that
`wireCmd = none` implies `inputVal = none`. -/
theorem AuthGMWState.onInput_frame {n : ℕ} (i : Fin n) (x : AuthGMWInput n)
    (s : AuthGMWState n) :
    let s' := (s.onInput i x).2
    s'.cap = s.cap ∧ s'.wires = s.wires ∧ s'.opened = s.opened ∧ s'.aborted = s.aborted ∧
    (∀ w j, j ≠ i → s'.wireCmd w j = s.wireCmd w j) ∧
    (∀ w j, j ≠ i → s'.inputVal w j = s.inputVal w j) ∧
    (∀ w r j, j ≠ i → s'.openVote w r j = s.openVote w r j) ∧
    ((∀ w j, s.wireCmd w j = none → s.inputVal w j = none) →
      (∀ w j b, s.inputVal w j = some b → s'.inputVal w j = some b) ∧
      (∀ w j, s'.wireCmd w j = none → s'.inputVal w j = none)) ∧
    (∀ w j op, s.wireCmd w j = some op → s'.wireCmd w j = some op) := by
  have hcmd_step : ∀ (w : ℕ) (op : AuthGMWWireOp n), (s.wireCmd w i).isNone = true →
      (∀ w' j op', s.wireCmd w' j = some op' →
        (if w' = w ∧ j = i then some op else s.wireCmd w' j) = some op') ∧
      (∀ (h0 : ∀ w' j, s.wireCmd w' j = none → s.inputVal w' j = none) w' j,
        (if w' = w ∧ j = i then some op else s.wireCmd w' j) = none →
        s.inputVal w' j = none) := fun w op hnone =>
    ⟨fun w' j op' hop' => by
      by_cases hwi : w' = w ∧ j = i
      · obtain ⟨rfl, rfl⟩ := hwi
        simp [hop'] at hnone
      · simp [hwi, hop'],
     fun h0 w' j hj => by
      by_cases hwi : w' = w ∧ j = i
      · simp [hwi] at hj
      · simp only [hwi, ↓reduceIte] at hj
        exact h0 w' j hj⟩
  cases x with
  | commitInput w owner b =>
    dsimp only [AuthGMWState.onInput]
    split_ifs with h1 h2
    · subst h2
      obtain ⟨hcm, hcn⟩ := hcmd_step w (.input i) h1.2
      refine ⟨rfl, rfl, rfl, rfl, fun _ _ hne => by simp [hne], fun _ _ hne => by simp [hne],
        fun _ _ _ _ => rfl, fun h0 => ⟨fun w' j b' hb' => ?_, fun w' j hj => ?_⟩, hcm⟩
      · by_cases hwi : w' = w ∧ j = i
        · obtain ⟨rfl, rfl⟩ := hwi
          have hnil := h0 w' j (Option.isNone_iff_eq_none.mp h1.2)
          rw [hnil] at hb'
          cases hb'
        · simp [hwi, hb']
      · by_cases hwi : w' = w ∧ j = i
        · simp [hwi] at hj
        · simp only [hwi, ↓reduceIte] at hj ⊢
          exact h0 w' j hj
    · obtain ⟨hcm, hcn⟩ := hcmd_step w (.input owner) h1.2
      exact ⟨rfl, rfl, rfl, rfl, fun _ _ hne => by simp [hne], fun _ _ _ => rfl,
        fun _ _ _ _ => rfl, fun h0 => ⟨fun _ _ _ h => h, hcn h0⟩, hcm⟩
    · exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
        fun h0 => ⟨fun _ _ _ h => h, h0⟩, fun _ _ _ h => h⟩
  | gate w op =>
    dsimp only [AuthGMWState.onInput]
    split_ifs with h1
    · obtain ⟨hcm, hcn⟩ := hcmd_step w (.gate op) h1.2.2
      exact ⟨rfl, rfl, rfl, rfl, fun _ _ hne => by simp [hne], fun _ _ _ => rfl,
        fun _ _ _ _ => rfl, fun h0 => ⟨fun _ _ _ h => h, hcn h0⟩, hcm⟩
    · exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
        fun h0 => ⟨fun _ _ _ h => h, h0⟩, fun _ _ _ h => h⟩
  | openTo w r =>
    dsimp only [AuthGMWState.onInput]
    split_ifs <;>
      exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ _ hne => by simp [hne], fun h0 => ⟨fun _ _ _ h => h, h0⟩, fun _ _ _ h => h⟩
  | queryWire _ | queryOpen _ =>
    dsimp only [AuthGMWState.onInput]
    split_ifs <;>
      exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
        fun h0 => ⟨fun _ _ _ h => h, h0⟩, fun _ _ _ h => h⟩

/-- Backdoor transitions never modify `cap`, `wireCmd`, `inputVal`, or `openVote`. -/
theorem AuthGMWState.onBackdoor_fields {n : ℕ} (q : AuthGMWBackQ n) (s : AuthGMWState n) :
    let s' := (s.onBackdoor q).2
    s'.cap = s.cap ∧ s'.wireCmd = s.wireCmd ∧ s'.inputVal = s.inputVal ∧
    s'.openVote = s.openVote := by
  cases q with
  | deliverWire _ _ =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs
    · cases s.evalWireOp _ _ <;> exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  | deliverOpen _ _ | queryWire _ _ | queryOpen _ _ =>
    dsimp only [AuthGMWState.onBackdoor]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | abort => exact ⟨rfl, rfl, rfl, rfl⟩

/-- `queryOpen` never modifies the functionality state. -/
theorem AuthGMWState.onInput_queryOpen_snd {n : ℕ} (i : Fin n) (w : ℕ) (s : AuthGMWState n) :
    (s.onInput i (.queryOpen w)).2 = s := by
  dsimp only [AuthGMWState.onInput]
  split_ifs <;> rfl

/-- `deliverOpen` always acknowledges with `AuthGMWBackR.ack`. -/
theorem AuthGMWState.onBackdoor_deliverOpen_fst {n : ℕ} (w : ℕ) (r : Fin n) (s : AuthGMWState n) :
    (s.onBackdoor (.deliverOpen w r)).1 = .ack := by
  dsimp only [AuthGMWState.onBackdoor]
  split_ifs <;> rfl

/-- If `deliverOpen w r` flips `opened w r` from `false` to `true`, then all delivery guards hold
and the resulting state updates only `opened w r` to `true`. -/
theorem AuthGMWState.onBackdoor_deliverOpen_of_flip {n : ℕ} (s : AuthGMWState n)
    (w : ℕ) (r : Fin n)
    (h : ((s.onBackdoor (.deliverOpen w r)).2.opened w r && !s.opened w r) = true) :
    (w < s.cap ∧ (!s.aborted) = true ∧ (s.wires w).isSome = true ∧
      ∀ i : Fin n, s.openVote w r i = true) ∧
    (s.onBackdoor (.deliverOpen w r)).2 = { s with
      opened := fun w' r' => if w' = w ∧ r' = r then true else s.opened w' r' } := by
  dsimp only [AuthGMWState.onBackdoor] at h ⊢
  by_cases hcond : w < s.cap ∧ (!s.aborted) = true ∧ (s.wires w).isSome = true ∧
      ∀ i : Fin n, s.openVote w r i = true
  · rw [ite_eq_left hcond]
    exact ⟨hcond, rfl⟩
  · rw [ite_eq_right hcond] at h
    cases s.opened w r <;> simp at h

/-- If `deliverOpen w r` does not flip `opened w r` from `false` to `true`, the state is
unchanged. -/
theorem AuthGMWState.onBackdoor_deliverOpen_eq_self {n : ℕ} (s : AuthGMWState n)
    (w : ℕ) (r : Fin n)
    (h : ¬ ((s.onBackdoor (.deliverOpen w r)).2.opened w r && !s.opened w r) = true) :
    (s.onBackdoor (.deliverOpen w r)).2 = s := by
  dsimp only [AuthGMWState.onBackdoor] at h ⊢
  split_ifs with hcond
  · rw [ite_eq_left hcond] at h
    have hop : s.opened w r = true := by
      cases hs : s.opened w r <;> simp [hs] at h ⊢
    cases hs2 : s
    simp only [AuthGMWState.mk.injEq, true_and, and_true]
    funext w' r'
    by_cases hwr : w' = w ∧ r' = r
    · obtain ⟨rfl, rfl⟩ := hwr
      simpa [hs2] using hop.symm
    · simp [hwr]
  · rfl

/-! ### Call-budget bounds -/

/-- `fAuthGMW` is purely deterministic and makes zero oracle calls per activation. -/
theorem fAuthGMW_isBounded (n : ℕ) (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) :
    ((fAuthGMW n cap).toProtocol κ C).IsBounded 0 := by
  refine ⟨OracleComp.IsCostBounded.pure _ 0, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | q <;> exact OracleComp.IsCostBounded.pure _ 0

/-- `fAuthGMW` has polynomial call budget `0`. -/
theorem fAuthGMW_polyBounded (n : ℕ) (cap : ℕ → ℕ) :
    (fAuthGMW n cap).toProtocol.PolyBounded 0 := fun κ C => by
  rw [Polynomial.eval_zero]
  exact fAuthGMW_isBounded n cap κ C

end Cslib.Crypto.Protocols.UC

end
