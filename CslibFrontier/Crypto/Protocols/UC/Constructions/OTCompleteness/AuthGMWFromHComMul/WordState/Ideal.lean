/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMWConcrete
public import CslibFrontier.Crypto.Protocols.UC.PPT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwineConcrete
import CslibFrontier.Crypto.Protocols.UC.PPT.FiniteNetwork
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Association-List Word State and Strict-PPT Certificate for `fAuthGMW2Word`

Defines the association-list word-state counterpart `fAuthGMW2Word cap` of `fAuthGMW 2 cap`
(`CslibFrontier/Crypto/Protocols/UC/Functionality/AuthGMW.lean`, `#1212`), proving exact UC
execution equivalence (`eval_exec_fAuthGMW2Word_eq`) and uniform strict PPT (`fAuthGMW2Word_isPPT`)
over `(authGMWPartyPort 2, authGMWBackPort 2)` without `Decoder.finite` truncation.

## Main definitions

* `Cslib.Crypto.Protocols.UC.fAuthGMW2Word`: word-state ideal functionality counterpart of
  `fAuthGMW 2 cap`.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_fAuthGMW2Word_eq`: exact UC execution equivalence between
  `fAuthGMW2Word cap` and `fAuthGMW 2 cap`.
* `Cslib.Crypto.Protocols.UC.fAuthGMW2Word_isPPT`: uniform strict-PPT certificate for
  `fAuthGMW2Word cap` whenever `ComputableInPolyTime cap encUnary encNat`.

## Scope and guarantees

All definitions and certificates operate in this library's two-party, static-corruption, pull-based
word-port UC model (`WordInterface.lean`, `PPT.lean`). No equivalence with interactive Turing
machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705-706, Construction 7.5.10): semi-honest multi-party Boolean-circuit
  evaluation background; Sections 7.5.3-7.5.4 treat malicious security via the GMW zero-knowledge
  compiler (this construction instead evaluates Boolean circuits via committed authenticated
  shares).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

/-! ### Shared `Fin 2` polynomial-time helpers -/

@[local fun_prop] private theorem computable_fin2_eq0 :
    ComputableInPolyTime (fun i : Fin 2 => decide (i = 0)) (encFinEnum (Fin 2)) encBool :=
  .of_finite _

@[local fun_prop] private theorem computable_fin2_one_sub :
    ComputableInPolyTime (fun i : Fin 2 => (1 : Fin 2) - i)
      (encFinEnum (Fin 2)) (encFinEnum (Fin 2)) :=
  .of_finite _

@[local fun_prop] private theorem computable_fin2_val :
    ComputableInPolyTime (fun i : Fin 2 => i.val) (encFinEnum (Fin 2)) encNat :=
  .of_finite _

/-! ### Part 1: Association-list word state and strict-PPT certificate for `fAuthGMW2Word` -/

/-- Association-list word state for `fAuthGMW 2 cap`, replacing total function fields with
prepend-only lists over binary `encNat` wire IDs and `encAuthGMWWireOp 2` commands. -/
private structure AuthGMW2WordState : Type where
  cap : ℕ
  wires : List (ℕ × Bool) := []
  inputVal0 : List (ℕ × Bool) := []
  inputVal1 : List (ℕ × Bool) := []
  wireCmd0 : List (ℕ × AuthGMWWireOp 2) := []
  wireCmd1 : List (ℕ × AuthGMWWireOp 2) := []
  openVote : List (ℕ × (Fin 2 × Fin 2)) := []
  opened : List (ℕ × Fin 2) := []
  aborted : Bool := false
  deriving DecidableEq, Repr

private dec_structure encAuthGMW2WordState authGMW2WordStateDecoder : AuthGMW2WordState where
  cap : Decoder.nat,
  wires : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  inputVal0 : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  inputVal1 : (Decoder.list (Decoder.nat.pair Decoder.bool)),
  wireCmd0 : (Decoder.list (Decoder.nat.pair (authGMWWireOpDecoder 2))),
  wireCmd1 : (Decoder.list (Decoder.nat.pair (authGMWWireOpDecoder 2))),
  openVote : (Decoder.list (Decoder.nat.pair ((WordPort.finDecoder 2).pair
    (WordPort.finDecoder 2)))),
  opened : (Decoder.list (Decoder.nat.pair (WordPort.finDecoder 2))),
  aborted : Decoder.bool

private def AuthGMW2WordState.inputValList (s : AuthGMW2WordState) (i : Fin 2) :
    List (ℕ × Bool) :=
  if i = 0 then s.inputVal0 else s.inputVal1

private def AuthGMW2WordState.setInputValList (s : AuthGMW2WordState) (i : Fin 2)
    (l : List (ℕ × Bool)) : AuthGMW2WordState :=
  if i = 0 then { s with inputVal0 := l } else { s with inputVal1 := l }

private def AuthGMW2WordState.wireCmdList (s : AuthGMW2WordState) (i : Fin 2) :
    List (ℕ × AuthGMWWireOp 2) :=
  if i = 0 then s.wireCmd0 else s.wireCmd1

private def AuthGMW2WordState.setWireCmdList (s : AuthGMW2WordState) (i : Fin 2)
    (l : List (ℕ × AuthGMWWireOp 2)) : AuthGMW2WordState :=
  if i = 0 then { s with wireCmd0 := l } else { s with wireCmd1 := l }

private def AuthGMW2WordState.toAuthGMWState (s : AuthGMW2WordState) : AuthGMWState 2 where
  cap := s.cap
  wires w := s.wires.lookup w
  inputVal w j := (s.inputValList j).lookup w
  wireCmd w j := (s.wireCmdList j).lookup w
  openVote w r j := s.openVote.contains (w, (r, j))
  opened w r := s.opened.contains (w, r)
  aborted := s.aborted

private def AuthGMW2WordState.evalWireOp (s : AuthGMW2WordState) (w : ℕ) :
    AuthGMWWireOp 2 → Option Bool
  | .input owner => (s.inputValList owner).lookup w
  | .gate (.const b) => some b
  | .gate (.not w₁) => (s.wires.lookup w₁).map (!·)
  | .gate (.xor w₁ w₂) =>
    match s.wires.lookup w₁, s.wires.lookup w₂ with
    | some a, some b => some (a ^^ b)
    | _, _ => none
  | .gate (.and w₁ w₂) =>
    match s.wires.lookup w₁, s.wires.lookup w₂ with
    | some a, some b => some (a && b)
    | _, _ => none

private def AuthGMW2WordState.stepInput (i : Fin 2) (x : AuthGMWInput 2)
    (s : AuthGMW2WordState) : Option AuthGMWOutput × AuthGMW2WordState :=
  match x with
  | .commitInput w owner b =>
    if w < s.cap && ((s.wireCmdList i).lookup w).isNone then
      let s1 := s.setWireCmdList i ((w, .input owner) :: s.wireCmdList i)
      let s2 := if i = owner then s1.setInputValList owner ((w, b) :: s1.inputValList owner)
        else s1
      (none, s2)
    else (none, s)
  | .gate w g =>
    if w < s.cap && g.inBounds s.cap && ((s.wireCmdList i).lookup w).isNone then
      (none, s.setWireCmdList i ((w, .gate g) :: s.wireCmdList i))
    else (none, s)
  | .openTo w r =>
    if w < s.cap then (none, { s with openVote := (w, (r, i)) :: s.openVote }) else (none, s)
  | .queryWire w =>
    if w < s.cap && (s.wires.lookup w).isSome then (some .wireReady, s)
    else if s.aborted then (some .aborted, s)
    else (none, s)
  | .queryOpen w =>
    if w < s.cap && s.opened.contains (w, i) then ((s.wires.lookup w).map .opened, s)
    else if s.aborted then (some .aborted, s)
    else (none, s)

private def AuthGMW2WordState.stepBackdoor (q : AuthGMWBackQ 2) (s : AuthGMW2WordState) :
    AuthGMWBackR 2 × AuthGMW2WordState :=
  match q with
  | .queryWire w op =>
    if w < s.cap then
      (.wireStatus (fun i => op.inBounds s.cap && decide ((s.wireCmdList i).lookup w = some op))
        (s.wires.lookup w).isSome s.aborted, s)
    else (.wireStatus (fun _ => false) false s.aborted, s)
  | .queryOpen w r =>
    if w < s.cap then
      (.openStatus (fun i => s.openVote.contains (w, (r, i))) (s.opened.contains (w, r)) s.aborted,
        s)
    else (.openStatus (fun _ => false) false s.aborted, s)
  | .deliverWire w op =>
    if w < s.cap && op.inBounds s.cap && !s.aborted && (s.wires.lookup w).isNone &&
        (s.wireCmd0.lookup w == some op) && (s.wireCmd1.lookup w == some op) then
      match s.evalWireOp w op with
      | some v => (.ack, { s with wires := (w, v) :: s.wires })
      | none => (.ack, s)
    else (.ack, s)
  | .deliverOpen w r =>
    if w < s.cap && !s.aborted && (s.wires.lookup w).isSome &&
        s.openVote.contains (w, (r, 0)) && s.openVote.contains (w, (r, 1)) then
      (.ack, { s with opened := (w, r) :: s.opened })
    else (.ack, s)
  | .abort => (.ack, { s with aborted := true })

/-- Association-list word-state ideal functionality corresponding to `fAuthGMW 2 cap`. -/
def fAuthGMW2Word (cap : ℕ → ℕ) :
    IdealFunctionality 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWBackQ 2) (AuthGMWBackR 2) where
  State := AuthGMW2WordState
  init κ _ := pure { cap := cap κ }
  onInput i x s := pure (s.stepInput i x)
  onBackdoor q s := pure (s.stepBackdoor q)

private theorem authGMWState_eq {s₁ s₂ : AuthGMWState 2}
    (h1 : s₁.cap = s₂.cap) (h2 : s₁.wires = s₂.wires) (h3 : s₁.inputVal = s₂.inputVal)
    (h4 : s₁.wireCmd = s₂.wireCmd) (h5 : s₁.openVote = s₂.openVote)
    (h6 : s₁.opened = s₂.opened) (h7 : s₁.aborted = s₂.aborted) : s₁ = s₂ := by
  cases s₁; cases s₂
  dsimp only at h1 h2 h3 h4 h5 h6 h7
  subst h1 h2 h3 h4 h5 h6 h7
  rfl

private theorem toAuthGMWState_setWireCmd (s : AuthGMW2WordState) (i : Fin 2) (w : ℕ)
    (op : AuthGMWWireOp 2) :
    (s.setWireCmdList i ((w, op) :: s.wireCmdList i)).toAuthGMWState =
      { s.toAuthGMWState with
        wireCmd := fun w' j =>
          if w' = w ∧ j = i then some op else s.toAuthGMWState.wireCmd w' j } := by
  refine authGMWState_eq (by fin_cases i <;> rfl) (by fin_cases i <;> rfl) ?_ ?_
    (by fin_cases i <;> rfl) (by fin_cases i <;> rfl) (by fin_cases i <;> rfl)
  · funext w' j
    dsimp only [AuthGMW2WordState.toAuthGMWState, AuthGMW2WordState.setWireCmdList,
      AuthGMW2WordState.inputValList]
    fin_cases i <;> fin_cases j <;> rfl
  · funext w' j
    dsimp only [AuthGMW2WordState.toAuthGMWState, AuthGMW2WordState.setWireCmdList,
      AuthGMW2WordState.wireCmdList]
    fin_cases i <;> fin_cases j <;> simp [List.lookup_cons_eq_ite]

private theorem toAuthGMWState_setInputVal (s : AuthGMW2WordState) (i : Fin 2) (w : ℕ)
    (b : Bool) :
    (s.setInputValList i ((w, b) :: s.inputValList i)).toAuthGMWState =
      { s.toAuthGMWState with
        inputVal := fun w' j =>
          if w' = w ∧ j = i then some b else s.toAuthGMWState.inputVal w' j } := by
  refine authGMWState_eq (by fin_cases i <;> rfl) (by fin_cases i <;> rfl) ?_ ?_
    (by fin_cases i <;> rfl) (by fin_cases i <;> rfl) (by fin_cases i <;> rfl)
  · funext w' j
    dsimp only [AuthGMW2WordState.toAuthGMWState, AuthGMW2WordState.setInputValList,
      AuthGMW2WordState.inputValList]
    fin_cases i <;> fin_cases j <;> simp [List.lookup_cons_eq_ite]
  · funext w' j
    dsimp only [AuthGMW2WordState.toAuthGMWState, AuthGMW2WordState.setInputValList,
      AuthGMW2WordState.wireCmdList]
    fin_cases i <;> fin_cases j <;> rfl

private theorem toAuthGMWState_stepInput (i : Fin 2) (x : AuthGMWInput 2)
    (s : AuthGMW2WordState) :
    let res := s.stepInput i x
    (res.1, res.2.toAuthGMWState) = s.toAuthGMWState.onInput i x := by
  cases x with
  | commitInput w owner b =>
    dsimp only [AuthGMW2WordState.stepInput, AuthGMWState.onInput]
    by_cases h : w < s.cap ∧ ((s.wireCmdList i).lookup w).isNone = true
    · have hr : w < s.toAuthGMWState.cap ∧ (s.toAuthGMWState.wireCmd w i).isNone = true := by
        simpa [AuthGMW2WordState.toAuthGMWState] using h
      simp only [Bool.and_eq_true, decide_eq_true_eq, eq_true h, eq_true hr, ↓reduceIte]
      split_ifs with hi
      · subst hi
        refine Prod.ext rfl (by rw [toAuthGMWState_setInputVal, toAuthGMWState_setWireCmd])
      · exact Prod.ext rfl (toAuthGMWState_setWireCmd s i w (.input owner))
    · have hr : ¬(w < s.toAuthGMWState.cap ∧ (s.toAuthGMWState.wireCmd w i).isNone = true) := by
        simpa [AuthGMW2WordState.toAuthGMWState] using h
      simp only [Bool.and_eq_true, decide_eq_true_eq, eq_false h, eq_false hr, ↓reduceIte]
  | gate w g =>
    dsimp only [AuthGMW2WordState.stepInput, AuthGMWState.onInput]
    by_cases h : w < s.cap ∧ g.inBounds s.cap ∧ ((s.wireCmdList i).lookup w).isNone = true
    · have hr : w < s.toAuthGMWState.cap ∧ g.inBounds s.toAuthGMWState.cap ∧
          (s.toAuthGMWState.wireCmd w i).isNone = true := by
        simpa [AuthGMW2WordState.toAuthGMWState] using h
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, eq_true h, eq_true hr, ↓reduceIte]
      exact Prod.ext rfl (toAuthGMWState_setWireCmd s i w (.gate g))
    · have hr : ¬(w < s.toAuthGMWState.cap ∧ g.inBounds s.toAuthGMWState.cap ∧
          (s.toAuthGMWState.wireCmd w i).isNone = true) := by
        simpa [AuthGMW2WordState.toAuthGMWState] using h
      simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, eq_false h, eq_false hr,
        ↓reduceIte]
  | openTo w r =>
    dsimp only [AuthGMW2WordState.stepInput, AuthGMWState.onInput]
    by_cases hw : w < s.cap
    · simp only [eq_true hw, eq_true (show w < s.toAuthGMWState.cap from hw), ↓reduceIte]
      refine Prod.ext rfl
        (authGMWState_eq (by rfl) (by rfl) (by rfl) (by rfl) ?_ (by rfl) (by rfl))
      funext w' r' j'
      by_cases he : w' = w ∧ r' = r ∧ j' = i
      · rcases he with ⟨rfl, rfl, rfl⟩
        simp [AuthGMW2WordState.toAuthGMWState]
      · simp [AuthGMW2WordState.toAuthGMWState, he]
    · simp only [eq_false hw, eq_false (show ¬(w < s.toAuthGMWState.cap) from hw), ↓reduceIte]
  | queryWire w =>
    simp only [AuthGMW2WordState.stepInput, AuthGMWState.onInput,
      AuthGMW2WordState.toAuthGMWState, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h1 : w < s.cap ∧ (s.wires.lookup w).isSome = true
    · simp only [eq_true h1, ↓reduceIte]
    · simp only [eq_false h1, ↓reduceIte]
      by_cases ha : s.aborted = true
      · simp only [eq_true ha, ↓reduceIte]
      · simp only [eq_false ha, ↓reduceIte]
  | queryOpen w =>
    simp only [AuthGMW2WordState.stepInput, AuthGMWState.onInput,
      AuthGMW2WordState.toAuthGMWState, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h1 : w < s.cap ∧ s.opened.contains (w, i) = true
    · simp only [eq_true h1, ↓reduceIte]
    · simp only [eq_false h1, ↓reduceIte]
      by_cases ha : s.aborted = true
      · simp only [eq_true ha, ↓reduceIte]
      · simp only [eq_false ha, ↓reduceIte]

private theorem evalWireOp_toAuthGMWState (s : AuthGMW2WordState) (w : ℕ)
    (op : AuthGMWWireOp 2) :
    s.evalWireOp w op = s.toAuthGMWState.evalWireOp w op := by
  cases op with
  | input owner => rfl
  | gate g => cases g <;> rfl

private theorem toAuthGMWState_stepBackdoor (q : AuthGMWBackQ 2) (s : AuthGMW2WordState) :
    let res := s.stepBackdoor q
    (res.1, res.2.toAuthGMWState) = s.toAuthGMWState.onBackdoor q := by
  cases q with
  | queryWire w op =>
    dsimp only [AuthGMW2WordState.stepBackdoor, AuthGMWState.onBackdoor]
    by_cases hw : w < s.cap
    · simp only [eq_true hw, eq_true (show w < s.toAuthGMWState.cap from hw), ↓reduceIte]
      refine Prod.ext (congrArg (fun v => AuthGMWBackR.wireStatus v _ _) (funext fun i => ?_)) rfl
      fin_cases i <;> rfl
    · simp only [eq_false hw, eq_false (show ¬(w < s.toAuthGMWState.cap) from hw), ↓reduceIte]
      rfl
  | queryOpen w r =>
    dsimp only [AuthGMW2WordState.stepBackdoor, AuthGMWState.onBackdoor,
      AuthGMW2WordState.toAuthGMWState]
    split_ifs <;> rfl
  | deliverWire w op =>
    dsimp only [AuthGMW2WordState.stepBackdoor, AuthGMWState.onBackdoor]
    have hcmd : (∀ i : Fin 2, s.toAuthGMWState.wireCmd w i = some op) ↔
        s.wireCmd0.lookup w = some op ∧ s.wireCmd1.lookup w = some op :=
      ⟨fun h => ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i => by fin_cases i <;> assumption⟩
    split_ifs with hL hR₁ hR₂
    · rw [evalWireOp_toAuthGMWState]
      cases s.toAuthGMWState.evalWireOp w op with
      | none => rfl
      | some _ =>
        refine Prod.ext rfl
          (authGMWState_eq rfl (funext fun w' => ?_) rfl rfl rfl rfl rfl)
        simp [AuthGMW2WordState.toAuthGMWState, List.lookup_cons_eq_ite]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hL
      exact absurd ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2.1, hcmd.mpr ⟨hL.2.2.2.2.1, hL.2.2.2.2.2⟩⟩ hR₁
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at hL
      exact absurd (hcmd.mp hR₂.2.2.2.2)
        fun hc => hL ⟨hR₂.1, hR₂.2.1, hR₂.2.2.1, hR₂.2.2.2.1, hc.1, hc.2⟩
    · rfl
  | deliverOpen w r =>
    dsimp only [AuthGMW2WordState.stepBackdoor, AuthGMWState.onBackdoor]
    have hov : (∀ i : Fin 2, s.toAuthGMWState.openVote w r i = true) ↔
        s.openVote.contains (w, (r, 0)) = true ∧ s.openVote.contains (w, (r, 1)) = true :=
      ⟨fun h => ⟨h 0, h 1⟩, fun ⟨h0, h1⟩ i => by fin_cases i <;> assumption⟩
    split_ifs with hL hR₁ hR₂
    · refine Prod.ext rfl (authGMWState_eq rfl rfl rfl rfl rfl ?_ rfl)
      funext w' r'
      by_cases he : w' = w ∧ r' = r
      · rcases he with ⟨rfl, rfl⟩
        simp [AuthGMW2WordState.toAuthGMWState]
      · simp [AuthGMW2WordState.toAuthGMWState, he]
    · simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hL
      exact absurd ⟨hL.1, hL.2.1, hL.2.2.1, hov.mpr ⟨hL.2.2.2.1, hL.2.2.2.2⟩⟩ hR₁
    · simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hL
      exact absurd (hov.mp hR₂.2.2.2) fun hc => hL ⟨hR₂.1, hR₂.2.1, hR₂.2.2.1, hc.1, hc.2⟩
    · rfl
  | abort => rfl

/-- Exact UC execution equivalence between `fAuthGMW2Word cap` and `fAuthGMW 2 cap` for every
adversary, static corruption set, environment, security parameter, and auxiliary word. -/
theorem eval_exec_fAuthGMW2Word_eq (cap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWBackQ 2) (AuthGMWBackR 2)
      AdvQ AdvR)
    (C : Finset (Fin 2)) (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput AdvQ AdvR) (κ : ℕ)
    (z : List Bool) :
    (exec (fAuthGMW2Word cap).toProtocol A C Z κ z).eval =
      (exec (fAuthGMW 2 cap).toProtocol A C Z κ z).eval := by
  rw [exec_eq_exec_dummy (fAuthGMW2Word cap).toProtocol,
    exec_eq_exec_dummy (fAuthGMW 2 cap).toProtocol]
  refine Game.advantage_eq_zero_iff.mp (nonpos_iff_eq_zero.mp
    (kernel_ucDummy_exact_indistinguishableWithin
      (π₁ := (fAuthGMW2Word cap).toProtocol) (π₂ := (fAuthGMW 2 cap).toProtocol)
      (fun _ _ _ => True) (fun _ _ s => PMF.pure s.toAuthGMWState)
      (fun κ _ => by
        simp only [IdealFunctionality.toProtocol, fAuthGMW2Word, fAuthGMW, ProbComp.eval_pure,
          PMF.pure_bind]
        refine congrArg PMF.pure
          (authGMWState_eq (by rfl) (by rfl) ?_ ?_ ?_ ?_ (by rfl))
        · funext w j; fin_cases j <;> rfl
        · funext w j; fin_cases j <;> rfl
        · funext w r j; rfl
        · funext w r; rfl)
      (fun _ _ _ _ => trivial)
      (fun _ _ q s _ => by
        change AuthGMW2WordState at s
        rcases q with ⟨i, x⟩ | bq <;>
          simp only [IdealFunctionality.toProtocol, fAuthGMW2Word, fAuthGMW, StateT.run,
            Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]
        · exact congrArg PMF.pure (toAuthGMWState_stepInput i x s)
        · exact congrArg PMF.pure (toAuthGMWState_stepBackdoor bq s))
      (fun _ _ _ _ _ _ _ => trivial)
      (fun _ (_ : Unit) _ => True) κ () ⟨C, absorbAdversary C A Z, z⟩ trivial))

@[local fun_prop] private theorem computable_authGMW2_evalWireOp :
    ComputableInPolyTime (fun p : AuthGMW2WordState × (ℕ × AuthGMWWireOp 2) =>
      p.1.evalWireOp p.2.1 p.2.2)
      (encProd encAuthGMW2WordState (encProd encNat (encAuthGMWWireOp 2)))
      (encSilentOption encBool) := by
  have hGate : ComputableInPolyTime
      (fun p : (AuthGMW2WordState × ℕ) × AuthGMWGateOp => p.1.1.evalWireOp p.1.2 (.gate p.2))
      (encProd (encProd encAuthGMW2WordState encNat) encAuthGMWGateOp) (encSilentOption encBool) :=
    (authGMWGateOp_elim_poly
      (fC := fun _ b => some b)
      (fN := fun p w₁ => (p.1.wires.lookup w₁).map (!·))
      (fX := fun p q => match p.1.wires.lookup q.1, p.1.wires.lookup q.2 with
        | some a, some b => some (a ^^ b) | _, _ => none)
      (fA := fun p q => match p.1.wires.lookup q.1, p.1.wires.lookup q.2 with
        | some a, some b => some (a && b) | _, _ => none)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)).of_enc_eq
      fun ⟨_, g⟩ => by cases g <;> rfl
  have hIn : ComputableInPolyTime
      (fun p : (AuthGMW2WordState × ℕ) × Fin 2 => p.1.1.evalWireOp p.1.2 (.input p.2))
      (encProd (encProd encAuthGMW2WordState encNat) (encFinEnum (Fin 2)))
      (encSilentOption encBool) := by
    dsimp only [AuthGMW2WordState.evalWireOp, AuthGMW2WordState.inputValList]
    realize_ppt
  have hAll : ComputableInPolyTime
      (fun p : (AuthGMW2WordState × ℕ) × AuthGMWWireOp 2 => p.1.1.evalWireOp p.1.2 p.2)
      (encProd (encProd encAuthGMW2WordState encNat) (encAuthGMWWireOp 2))
      (encSilentOption encBool) :=
    (authGMWWireOp_elim_poly 2
      (fI := fun (p : AuthGMW2WordState × ℕ) (o : Fin 2) => p.1.evalWireOp p.2 (.input o))
      (fG := fun (p : AuthGMW2WordState × ℕ) (g : AuthGMWGateOp) => p.1.evalWireOp p.2 (.gate g))
      hIn hGate).of_enc_eq fun ⟨_, op⟩ => by cases op <;> rfl
  exact (hAll.comp (by realize_ppt : ComputableInPolyTime
    (fun p : AuthGMW2WordState × (ℕ × AuthGMWWireOp 2) => ((p.1, p.2.1), p.2.2)) _ _)).of_enc_eq
    fun _ => rfl

private theorem computable_authGMW2_stepInput :
    ComputableInPolyTime
      (fun p : (Fin 2 × AuthGMWInput 2) × AuthGMW2WordState => p.2.stepInput p.1.1 p.1.2)
      (encProd (authGMWPartyPort 2).query encAuthGMW2WordState)
      (encProd (authGMWPartyPort 2).reply encAuthGMW2WordState) := by
  let D := encProd (encSilentOption (encSum encUnit (encSilentOption encBool)))
    encAuthGMW2WordState
  have hstep := by
    refine authGMWInput_elim_poly 2 (eg := encProd encAuthGMW2WordState (encFinEnum (Fin 2)))
      (ed := D)
      (fun s x => ((none : AuthGMWOutKey),
        if x.1 < s.1.cap && ((s.1.wireCmdList s.2).lookup x.1).isNone then
          let s1 := s.1.setWireCmdList s.2 ((x.1, .input x.2.1) :: s.1.wireCmdList s.2)
          if s.2 = x.2.1 then s1.setInputValList x.2.1 ((x.1, x.2.2) :: s1.inputValList x.2.1)
          else s1
        else s.1))
      (fun s x => ((none : AuthGMWOutKey),
        if x.1 < s.1.cap && x.2.inBounds s.1.cap && ((s.1.wireCmdList s.2).lookup x.1).isNone then
          s.1.setWireCmdList s.2 ((x.1, .gate x.2) :: s.1.wireCmdList s.2) else s.1))
      (fun s x => ((none : AuthGMWOutKey),
        if x.1 < s.1.cap then { s.1 with openVote := (x.1, (x.2, s.2)) :: s.1.openVote } else s.1))
      (fun s w => (if w < s.1.cap && (s.1.wires.lookup w).isSome then some (.inr none)
        else if s.1.aborted then some (.inl ()) else none, s.1))
      (fun s w => (if w < s.1.cap && s.1.opened.contains (w, s.2) then
          (s.1.wires.lookup w).elim none (fun b => some (.inr (some b)))
        else if s.1.aborted then some (.inl ()) else none, s.1))
      ?_ ?_ ?_ ?_ ?_
    all_goals
      try dsimp only [AuthGMW2WordState.setWireCmdList, AuthGMW2WordState.wireCmdList,
        AuthGMW2WordState.setInputValList, AuthGMW2WordState.inputValList]
      realize_ppt
  have hwrap : ComputableInPolyTime
      (fun p : (Fin 2 × AuthGMWInput 2) × AuthGMW2WordState => ((p.2, p.1.1), p.1.2))
      (encProd (authGMWPartyPort 2).query encAuthGMW2WordState)
      (encProd (encProd encAuthGMW2WordState (encFinEnum (Fin 2))) (authGMWInputPort 2).query) := by
    change ComputableInPolyTime _
      (encProd (encProd (encFinEnum (Fin 2)) (authGMWInputPort 2).query) encAuthGMW2WordState) _
    realize_ppt
  have hmap : ComputableInPolyTime
      (fun r : AuthGMWOutKey × AuthGMW2WordState => (authGMWOutKeyToOutput r.1, r.2))
      D (encProd (authGMWPartyPort 2).reply encAuthGMW2WordState) := by realize_ppt
  refine (hmap.comp (hstep.comp hwrap)).of_enc_eq fun ⟨⟨i, x⟩, s⟩ => congrArg _ ?_
  cases x <;> dsimp only [Function.comp_def, AuthGMW2WordState.stepInput, authGMWOutKeyToOutput]
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs <;> rfl
  · split_ifs
    · cases s.wires.lookup _ <;> rfl
    · rfl
    · rfl

private abbrev AuthGMW2BackRKey := Unit ⊕ (Bool × Bool × Bool × Bool × Bool)

private def authGMW2ToBackR : AuthGMW2BackRKey → AuthGMWBackR 2
  | .inl () => .ack
  | .inr (true, p0, p1, f1, f2) => .wireStatus (fun i => if i = 0 then p0 else p1) f1 f2
  | .inr (false, p0, p1, f1, f2) => .openStatus (fun i => if i = 0 then p0 else p1) f1 f2

private theorem computable_authGMW2_stepBackdoor :
    ComputableInPolyTime
      (fun p : AuthGMWBackQ 2 × AuthGMW2WordState => p.2.stepBackdoor p.1)
      (encProd (authGMWBackPort 2).query encAuthGMW2WordState)
      (encProd (authGMWBackPort 2).reply encAuthGMW2WordState) := by
  let K := encSum encUnit (encProd encBool (encProd encBool (encProd encBool
    (encProd encBool encBool))))
  let hToBackR : ComputableInPolyTime authGMW2ToBackR K (authGMWBackPort 2).reply := .of_finite _
  have hstep := by
    refine authGMWBackQ_elim_poly 2 (eg := encAuthGMW2WordState)
      (ed := encProd K encAuthGMW2WordState)
      (fun s x => (if x.1 < s.cap then
          .inr (true, x.2.inBounds s.cap && decide (s.wireCmd0.lookup x.1 = some x.2),
            x.2.inBounds s.cap && decide (s.wireCmd1.lookup x.1 = some x.2),
            (s.wires.lookup x.1).isSome, s.aborted)
        else .inr (true, false, false, false, s.aborted), s))
      (fun s x => (if x.1 < s.cap then
          .inr (false, s.openVote.contains (x.1, (x.2, 0)),
            s.openVote.contains (x.1, (x.2, 1)), s.opened.contains (x.1, x.2), s.aborted)
        else .inr (false, false, false, false, s.aborted), s))
      (fun s x => (.inl (), if x.1 < s.cap && x.2.inBounds s.cap && !s.aborted &&
          (s.wires.lookup x.1).isNone && (s.wireCmd0.lookup x.1 == some x.2) &&
          (s.wireCmd1.lookup x.1 == some x.2) then
        (s.evalWireOp x.1 x.2).elim s (fun v => { s with wires := (x.1, v) :: s.wires }) else s))
      (fun s x => (.inl (), if x.1 < s.cap && !s.aborted && (s.wires.lookup x.1).isSome &&
          s.openVote.contains (x.1, (x.2, 0)) && s.openVote.contains (x.1, (x.2, 1)) then
        { s with opened := (x.1, x.2) :: s.opened } else s))
      (fun s _ => (.inl (), { s with aborted := true })) ?_ ?_ ?_ ?_ ?_
    all_goals realize_ppt
  have hswap : ComputableInPolyTime (fun p : AuthGMWBackQ 2 × AuthGMW2WordState => (p.2, p.1))
      (encProd (authGMWBackPort 2).query encAuthGMW2WordState)
      (encProd encAuthGMW2WordState (authGMWBackPort 2).query) := by realize_ppt
  have hmap : ComputableInPolyTime (fun r : AuthGMW2BackRKey × AuthGMW2WordState =>
      (authGMW2ToBackR r.1, r.2))
      (encProd K encAuthGMW2WordState)
      (encProd (authGMWBackPort 2).reply encAuthGMW2WordState) :=
    (hToBackR.comp (.fst _ _)).prod (.snd _ _)
  refine (hmap.comp (hstep.comp hswap)).of_enc_eq fun ⟨q, s⟩ => congrArg _ ?_
  cases q with
  | queryWire w op | queryOpen w r =>
    dsimp only [Function.comp_def, AuthGMW2WordState.stepBackdoor, authGMW2ToBackR]
    split_ifs <;> (dsimp only; congr 2; funext i; fin_cases i <;> rfl)
  | deliverWire w op =>
    dsimp only [Function.comp_def, AuthGMW2WordState.stepBackdoor, authGMW2ToBackR]
    split_ifs
    · cases s.evalWireOp w op <;> rfl
    · rfl
  | deliverOpen w r =>
    dsimp only [Function.comp_def, AuthGMW2WordState.stepBackdoor, authGMW2ToBackR]
    split_ifs <;> rfl
  | abort => rfl

private theorem length_encAuthGMW2WordState_setWireCmd_le (s : AuthGMW2WordState) (i : Fin 2)
    (w : ℕ) (op : AuthGMWWireOp 2) :
    (encAuthGMW2WordState (s.setWireCmdList i ((w, op) :: s.wireCmdList i))).length ≤
      (encAuthGMW2WordState s).length + 256 * (encNat w).length +
        128 * (encAuthGMWWireOp 2 op).length + 384 := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    · simp only [AuthGMW2WordState.setWireCmdList, AuthGMW2WordState.wireCmdList,
        Fin.reduceEq, ↓reduceIte]
      enc_len [encAuthGMW2WordState_apply, encAuthGMW2WordStateFields]

private theorem length_encAuthGMW2WordState_setInputVal_le (s : AuthGMW2WordState) (i : Fin 2)
    (w : ℕ) (b : Bool) :
    (encAuthGMW2WordState (s.setInputValList i ((w, b) :: s.inputValList i))).length ≤
      (encAuthGMW2WordState s).length + 64 * (encNat w).length + 128 := by
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    · simp only [AuthGMW2WordState.setInputValList, AuthGMW2WordState.inputValList,
        Fin.reduceEq, ↓reduceIte]
      enc_len [encAuthGMW2WordState_apply, encAuthGMW2WordStateFields]

private theorem length_encAuthGMW2WordState_stepInput_le (i : Fin 2) (x : AuthGMWInput 2)
    (s : AuthGMW2WordState) :
    ((authGMWPartyPort 2).reply (s.stepInput i x).1).length ≤ 16 ∧
      (encAuthGMW2WordState (s.stepInput i x).2).length ≤
        (encAuthGMW2WordState s).length + 1024 * ((authGMWPartyPort 2).query (i, x)).length +
          2048 := by
  have hrep : ∀ o : Option AuthGMWOutput, ((authGMWPartyPort 2).reply o).length ≤ 16 := by
    intro o; exact (length_authGMWPartyPort_reply_le 2 o).trans (by decide)
  refine ⟨hrep _, ?_⟩
  cases x with
  | commitInput w owner b =>
    have ho : (encFinEnum (Fin 2) owner).length < 2 := by
      simpa only [Nat.card_fin] using length_encFinEnum_lt owner
    have hq := length_authGMWPartyPort_query_commitInput_le 2 i w owner b
    have hop : (encAuthGMWWireOp 2 (.input owner)).length ≤ 4 := by fin_cases owner <;> decide
    dsimp only [AuthGMW2WordState.stepInput]
    split_ifs
    · have ha := length_encAuthGMW2WordState_setWireCmd_le s i w (.input owner)
      have hb := length_encAuthGMW2WordState_setInputVal_le
        (s.setWireCmdList i ((w, .input owner) :: s.wireCmdList i)) owner w b
      dsimp only at ha hb ⊢; omega
    · have ha := length_encAuthGMW2WordState_setWireCmd_le s i w (.input owner)
      dsimp only at ha ⊢; omega
    · dsimp only; omega
  | gate w g =>
    have hq := length_authGMWPartyPort_query_gate_le 2 i w g
    have hop : (encAuthGMWWireOp 2 (.gate g)).length ≤ 2 * (encAuthGMWGateOp g).length + 4 := by
      change (encSum (encFinEnum (Fin 2)) encAuthGMWGateOp (.inr g)).length ≤ _
      rw [encSum_inr, List.length_cons]; omega
    dsimp only [AuthGMW2WordState.stepInput]
    split_ifs
    · have ha := length_encAuthGMW2WordState_setWireCmd_le s i w (.gate g)
      dsimp only at ha ⊢; omega
    · dsimp only; omega
  | openTo w r =>
    have hr : (encFinEnum (Fin 2) r).length < 2 := by
      simpa only [Nat.card_fin] using length_encFinEnum_lt r
    have hi : (encFinEnum (Fin 2) i).length < 2 := by
      simpa only [Nat.card_fin] using length_encFinEnum_lt i
    have hq := length_authGMWPartyPort_query_openTo_le 2 i w r
    dsimp only [AuthGMW2WordState.stepInput]
    split_ifs
    · dsimp only; enc_len [encAuthGMW2WordState_apply, encAuthGMW2WordStateFields]
    · dsimp only; omega
  | queryWire _ | queryOpen _ =>
    dsimp only [AuthGMW2WordState.stepInput]
    repeat' split_ifs
    all_goals (dsimp only; omega)

private theorem length_encAuthGMW2WordState_stepBackdoor_le (q : AuthGMWBackQ 2)
    (s : AuthGMW2WordState) :
    ((authGMWBackPort 2).reply (s.stepBackdoor q).1).length ≤ 64 ∧
      (encAuthGMW2WordState (s.stepBackdoor q).2).length ≤
        (encAuthGMW2WordState s).length + 1024 * ((authGMWBackPort 2).query q).length + 2048 := by
  refine ⟨(length_authGMWBackPort_reply_le 2 _).trans (by decide), ?_⟩
  cases q with
  | queryWire _ _ | queryOpen _ _ =>
    dsimp only [AuthGMW2WordState.stepBackdoor]
    split_ifs <;> (dsimp only; omega)
  | deliverWire w op =>
    have hq : (encNat w).length ≤ ((authGMWBackPort 2).query (.deliverWire w op)).length := by
      rw [authGMWBackPort_query_apply]
      simp only [authGMWBackQEquiv, Equiv.coe_fn_mk]
      enc_len [encOption_some]
    dsimp only [AuthGMW2WordState.stepBackdoor]
    split_ifs
    · cases s.evalWireOp w op
      · dsimp only; omega
      · dsimp only; enc_len [encAuthGMW2WordState_apply, encAuthGMW2WordStateFields]
    · dsimp only; omega
  | deliverOpen w r =>
    have hr : (encFinEnum (Fin 2) r).length < 2 := by
      simpa only [Nat.card_fin] using length_encFinEnum_lt r
    have hq : 2 * (encNat w).length ≤ ((authGMWBackPort 2).query (.deliverOpen w r)).length := by
      rw [authGMWBackPort_query_apply]
      simp only [authGMWBackQEquiv, Equiv.coe_fn_mk]
      enc_len [encOption_some]
    dsimp only [AuthGMW2WordState.stepBackdoor]
    split_ifs
    · dsimp only; enc_len [encAuthGMW2WordState_apply, encAuthGMW2WordStateFields]
    · dsimp only; omega
  | abort =>
    dsimp only [AuthGMW2WordState.stepBackdoor]
    enc_len [encAuthGMW2WordState_apply, encAuthGMW2WordStateFields]

/-- In the word-port UC model over `(authGMWPartyPort 2, authGMWBackPort 2)`, `fAuthGMW2Word cap`
is uniform strict PPT whenever `cap` is computable in polynomial time from unary `κ` to binary
`encNat`. -/
theorem fAuthGMW2Word_isPPT {cap : ℕ → ℕ} (hcap : ComputableInPolyTime cap encUnary encNat) :
    (fAuthGMW2Word cap).IsPPT (authGMWPartyPort 2) (authGMWBackPort 2) := by
  have hinit : ComputableInPolyTime
      (fun p : ℕ × Finset (Fin 2) => ({ cap := cap p.1 } : AuthGMW2WordState))
      (encProd encUnary (encFinite (Finset (Fin 2)))) encAuthGMW2WordState := by
    realize_ppt
  refine ⟨{
    stateCodec := WordCodec.ofDecoder authGMW2WordStateDecoder
    init := (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
      dsimp only [fAuthGMW2Word]; simp only [map_pure]; rfl
    onInput := IdealFunctionality.wordStep_isPPTOn authGMW2WordStateDecoder
      (fun p : (Fin 2 × AuthGMWInput 2) × AuthGMW2WordState => p.2.stepInput p.1.1 p.1.2)
      (fun q => (fAuthGMW2Word cap).onInput q.1 q.2) (fun _ _ => rfl)
      computable_authGMW2_stepInput
    onBackdoor := IdealFunctionality.wordStep_isPPTOn authGMW2WordStateDecoder
      (fun p : AuthGMWBackQ 2 × AuthGMW2WordState => p.2.stepBackdoor p.1)
      (fAuthGMW2Word cap).onBackdoor (fun _ _ => rfl) computable_authGMW2_stepBackdoor
    normalize := authGMW2WordStateDecoder.computableInPolyTime.encoding_comp
    growth := fun req =>
      1024 * (((authGMWPartyPort 2).query ((authGMWPartyPort 2).queryDecoder.decode req)).length +
        ((authGMWBackPort 2).query ((authGMWBackPort 2).queryDecoder.decode req)).length) + 2048
    growth_poly := ((PolyBounded.const 1024).mul
      ((authGMWPartyPort 2).queryDecoder.computableInPolyTime.polyBounded_length.add
        (authGMWBackPort 2).queryDecoder.computableInPolyTime.polyBounded_length)).add
      (.const 2048)
    preserve_onInput := fun req s res hres => by
      simp only [fAuthGMW2Word, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := res)).mp hres
      let q := (authGMWPartyPort 2).queryDecoder.decode req
      have h := (length_encAuthGMW2WordState_stepInput_le q.1 q.2 s).2
      dsimp only [WordCodec.ofDecoder]
      exact h.trans (by
        rw [add_assoc]
        exact Nat.add_le_add_left
          (Nat.add_le_add_right (Nat.mul_le_mul_left 1024 (Nat.le_add_right _ _)) 2048) _)
    preserve_onBackdoor := fun req s res hres => by
      simp only [fAuthGMW2Word, StateT.run, ProbComp.eval_pure] at hres
      obtain rfl := (PMF.mem_support_pure_iff (a := _) (a' := res)).mp hres
      let q := (authGMWBackPort 2).queryDecoder.decode req
      have h := (length_encAuthGMW2WordState_stepBackdoor_le q s).2
      dsimp only [WordCodec.ofDecoder]
      exact h.trans (by
        rw [add_assoc]
        exact Nat.add_le_add_left
          (Nat.add_le_add_right (Nat.mul_le_mul_left 1024 (Nat.le_add_left _ _)) 2048) _) }⟩


/-! ### Checked non-vacuity witnesses -/

/- `fAuthGMW2Word_isPPT` instantiates cleanly on a constant polynomial-time circuit capacity
`fun _ => 4` as well as at the `cap = 0` boundary. -/
private example :
    (fAuthGMW2Word (fun _ => 4)).IsPPT (authGMWPartyPort 2) (authGMWBackPort 2) ∧
      (fAuthGMW2Word (fun _ => 0)).IsPPT (authGMWPartyPort 2) (authGMWBackPort 2) :=
  ⟨fAuthGMW2Word_isPPT (.const 4), fAuthGMW2Word_isPPT (.const 0)⟩

end Cslib.Crypto.Protocols.UC

end
