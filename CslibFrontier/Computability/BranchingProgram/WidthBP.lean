/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.BranchingProgram.MonoidProgram
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import Mathlib.Data.List.GetD

/-!
# Encoded layered width-`w` branching programs

This module defines a canonical `MultiTapeTM`-encoded layered width-`w` branching-program model
(`WidthBPStep`, `WidthBPInstance` via `enc_structure`, with `numInputs` and `width` in unary),
its total evaluation and exact `#SAT` count (`WidthBPInstance.eval`, `WidthBPInstance.satCount`),
and a faithful length- and width-preserving bridge from single-start-state `MonoidProgram`s over
`Function.End (Fin w)` (`WidthBPInstance.ofMonoidProgram`, `WidthBPInstance.eval_ofMonoidProgram`).

Keeping the base model separate from the De Morgan compiler and `E^NP` transfer in
`CslibFrontier.Computability.BranchingProgram.WidthBPSharpSAT` lets downstream consumers such as
`CslibFrontier.Computability.BranchingProgram.KPassOBDD` avoid importing `Oracle.Exponential` and
`Real.log`.

## Main definitions

* `Cslib.BranchingPrograms.WidthBPStep`, `Cslib.BranchingPrograms.encWidthBPStep`,
  `Cslib.BranchingPrograms.WidthBPInstance`, `Cslib.BranchingPrograms.encWidthBPInstance`:
  canonical encoded layered width-`w` branching programs (`numInputs` and `width` in unary).
* `Cslib.BranchingPrograms.WidthBPInstance.evalVar`,
  `Cslib.BranchingPrograms.WidthBPStep.nextState`,
  `Cslib.BranchingPrograms.WidthBPInstance.evalSteps`,
  `Cslib.BranchingPrograms.WidthBPInstance.eval`,
  `Cslib.BranchingPrograms.WidthBPInstance.satCount`,
  `Cslib.BranchingPrograms.WidthBPInstance.ofMonoidProgram`: total evaluation, exact `#SAT` count,
  and faithful bridge from single-start-state `MonoidProgram`s over `Function.End (Fin w)`.

## Main results

* `Cslib.BranchingPrograms.WidthBPStep.foldl_nextState_lt`: stepping preserves state bounds `s < w`.
* `Cslib.BranchingPrograms.WidthBPInstance.eval_ofMonoidProgram`: semantic faithfulness of the
  `MonoidProgram` bridge.
-/

public section

namespace Cslib.BranchingPrograms

open Finset Cslib.BitString Turing.MultiTapeTM

/-- One instruction of an encoded layered width-`w` branching program: query bit `var` and apply
transition table `mapFalse` (if `false`) or `mapTrue` (if `true`). -/
structure WidthBPStep where
  /-- Binary-encoded input variable index queried at this step. -/
  var : ℕ
  /-- Transition table when the queried bit is `false` (entries reduced modulo `width`). -/
  mapFalse : List ℕ
  /-- Transition table when the queried bit is `true` (entries reduced modulo `width`). -/
  mapTrue : List ℕ

instance : Inhabited WidthBPStep := ⟨⟨0, [], []⟩⟩

/-- Canonical field-tuple encoding of `WidthBPStep`. -/
enc_structure encWidthBPStep : WidthBPStep where
  var : encNat, mapFalse : (encList encNat), mapTrue : (encList encNat)

/-- Encoded layered width-`w` branching program instance: `numInputs` and `width` in unary,
`startState` in binary, `acceptStates` as a framed list of binary state indices, and `steps` as a
framed list of `WidthBPStep`s executed in order from `startState`. -/
structure WidthBPInstance where
  /-- Number of Boolean input bits (unary-encoded). -/
  numInputs : ℕ
  /-- State-space width `w` (unary-encoded). -/
  width : ℕ
  /-- Initial state index (reduced modulo `width`). -/
  startState : ℕ
  /-- List of accepting state indices; since states reached by `eval` lie in `0, …, width - 1`,
  entries `≥ width` are never matched (unlike `startState`, `mapFalse`, and `mapTrue`, which are
  reduced modulo `width`). -/
  acceptStates : List ℕ
  /-- Sequence of transition steps executed from `startState`. -/
  steps : List WidthBPStep

instance : Inhabited WidthBPInstance := ⟨⟨0, 0, 0, [], []⟩⟩

/-- Canonical field-tuple encoding of `WidthBPInstance`. -/
enc_structure encWidthBPInstance : WidthBPInstance where
  numInputs : encUnary, width : encUnary, startState : encNat,
  acceptStates : (encList encNat), steps : (encList encWidthBPStep)

/-- Total bit lookup on `x : BitString n` (out-of-range indices `v ≥ n` read `false`). -/
@[expose] def WidthBPInstance.evalVar {n : ℕ} (x : BitString n) (v : ℕ) : Bool :=
  if hv : v < n then x ⟨v, hv⟩ else false

/-- One state transition of a `WidthBPStep` modulo `w`. When `w = 0`, `Nat.mod_zero` leaves the
looked-up entry unreduced; `WidthBPInstance.eval` guards `width = 0` separately. -/
@[expose] def WidthBPStep.nextState (w : ℕ) (st : WidthBPStep) (b : Bool) (s : ℕ) : ℕ :=
  (if b then st.mapTrue else st.mapFalse).getD s 0 % w

/-- State reached by folding `steps` from initial state `s₀` on input `x`, reducing each transition
modulo `w` (when `steps = []`, `s₀` is returned unreduced). -/
@[expose] def WidthBPInstance.evalSteps {n : ℕ} (w : ℕ) (steps : List WidthBPStep)
    (x : BitString n) (s₀ : ℕ) : ℕ :=
  steps.foldl (fun s st => st.nextState w (WidthBPInstance.evalVar x st.var) s) s₀

/-- Folding `WidthBPStep.nextState w` over any step list preserves `s < w`. -/
theorem WidthBPStep.foldl_nextState_lt {w : ℕ} (f : WidthBPStep → Bool)
    (l : List WidthBPStep) {s : ℕ} (hs : s < w) :
    l.foldl (fun u st => st.nextState w (f st) u) s < w := by
  induction l generalizing s with
  | nil => exact hs
  | cons _ _ ih => exact ih (Nat.mod_lt _ (Nat.zero_lt_of_lt hs))

/-- Boolean evaluation of a `WidthBPInstance` on `x : BitString P.numInputs`: returns `false` if
`P.width = 0`, otherwise simulates `P.steps` from `P.startState % P.width` and accepts iff the
final state belongs to `P.acceptStates` (entries `≥ P.width` in `acceptStates` are ignored). -/
@[expose] def WidthBPInstance.eval (P : WidthBPInstance) (x : BitString P.numInputs) : Bool :=
  if P.width = 0 then false
  else
    let fin := WidthBPInstance.evalSteps P.width P.steps x (P.startState % P.width)
    P.acceptStates.any (· == fin)

/-- Exact number of satisfying inputs of `P : WidthBPInstance`. -/
@[expose] def WidthBPInstance.satCount (P : WidthBPInstance) : ℕ :=
  #{x : BitString P.numInputs | P.eval x = true}

open Classical in
/-- Faithful bridge from a single-start-state `MonoidProgram (Fin n) Bool (Function.End (Fin w))`
to a `WidthBPInstance` of the same input arity, width, and length. Since `(f * g) s = f (g s)` in
`Function.End`, `P.toList` is reversed so the last instruction acts first. -/
@[expose] noncomputable def WidthBPInstance.ofMonoidProgram {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Function.End (Fin w)))
    (s₀ : Fin w) (A : Set (Fin w)) : WidthBPInstance where
  numInputs := n
  width := w
  startState := s₀.val
  acceptStates := (List.finRange w).filterMap fun s => if s ∈ A then some s.val else none
  steps := P.toList.reverse.map fun I =>
    { var := I.var.val
      mapFalse := (List.finRange w).map fun s => (I.select false s).val
      mapTrue := (List.finRange w).map fun s => (I.select true s).val }

/-- `WidthBPInstance.ofMonoidProgram` preserves the input arity `n`. -/
@[simp] theorem WidthBPInstance.ofMonoidProgram_numInputs {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Function.End (Fin w))) (s₀ : Fin w) (A : Set (Fin w)) :
    (WidthBPInstance.ofMonoidProgram P s₀ A).numInputs = n := rfl

/-- `WidthBPInstance.ofMonoidProgram` preserves the state-space width `w`. -/
@[simp] theorem WidthBPInstance.ofMonoidProgram_width {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Function.End (Fin w))) (s₀ : Fin w) (A : Set (Fin w)) :
    (WidthBPInstance.ofMonoidProgram P s₀ A).width = w := rfl

/-- `WidthBPInstance.ofMonoidProgram` preserves the program length `P.toList.length`. -/
@[simp] theorem WidthBPInstance.ofMonoidProgram_steps_length {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Function.End (Fin w))) (s₀ : Fin w) (A : Set (Fin w)) :
    (WidthBPInstance.ofMonoidProgram P s₀ A).steps.length = P.toList.length := by
  simp only [ofMonoidProgram, List.length_map, List.length_reverse]

private theorem evalSteps_ofMonoidProgram {n w : ℕ} (x : BitString n)
    (l : List (Instruction (Fin n) Bool (Function.End (Fin w)))) (s₀ : Fin w) :
    WidthBPInstance.evalSteps w
        (l.reverse.map fun I =>
          { var := I.var.val
            mapFalse := (List.finRange w).map fun s => (I.select false s).val
            mapTrue := (List.finRange w).map fun s => (I.select true s).val })
        x s₀.val =
      ((l.map (·.eval x)).prod s₀).val := by
  induction l with
  | nil => rfl
  | cons I l ih =>
    simp only [WidthBPInstance.evalSteps, List.reverse_cons, List.map_append, List.map_cons,
      List.map_nil, List.foldl_append, List.foldl_cons, List.foldl_nil, List.prod_cons]
    change WidthBPStep.nextState w _ (WidthBPInstance.evalVar x I.var.val)
      (WidthBPInstance.evalSteps w _ x s₀.val) = _
    rw [ih, show WidthBPInstance.evalVar x I.var.val = x I.var by
      simp [WidthBPInstance.evalVar, I.var.isLt], WidthBPStep.nextState]
    set cur : Fin w := (l.map (·.eval x)).prod s₀
    rw [show (if x I.var then (List.finRange w).map fun s => (I.select true s).val
          else (List.finRange w).map fun s => (I.select false s).val) =
        (List.finRange w).map fun s => (I.select (x I.var) s).val by cases x I.var <;> rfl,
      List.getD_eq_getElem _ _ (by simp [cur.isLt]), List.getElem_map, List.getElem_finRange]
    exact Nat.mod_eq_of_lt (I.select (x I.var) cur).isLt

/-- `WidthBPInstance.ofMonoidProgram P s₀ A` evaluates to `true` iff `P.eval x s₀ ∈ A`. -/
theorem WidthBPInstance.eval_ofMonoidProgram {n w : ℕ}
    (P : MonoidProgram (Fin n) Bool (Function.End (Fin w))) (s₀ : Fin w) (A : Set (Fin w))
    (x : BitString n) :
    (WidthBPInstance.ofMonoidProgram P s₀ A).eval x = true ↔ P.eval x s₀ ∈ A := by
  classical
  have hw : w ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt s₀.isLt)
  simp only [WidthBPInstance.eval, ofMonoidProgram, hw, ↓reduceIte, Nat.mod_eq_of_lt s₀.isLt,
    evalSteps_ofMonoidProgram, ← MonoidProgram.eval_eq_prod, List.any_eq_true, List.mem_filterMap,
    List.mem_finRange, true_and, beq_iff_eq]
  refine ⟨fun ⟨a, ⟨s, hs⟩, hval⟩ => ?_,
    fun hmem => ⟨(P.eval x s₀).val, ⟨P.eval x s₀, by simp [hmem]⟩, rfl⟩⟩
  split_ifs at hs with hmem
  exact Fin.ext (Option.some.inj hs |>.trans hval) ▸ hmem

/-! #### Boundary witnesses for `WidthBPInstance` -/

-- Width 0 always evaluates to `false`, even with `0 ∈ acceptStates`.
private example :
    ({ numInputs := 1, width := 0, startState := 0, acceptStates := [0],
       steps := [] } : WidthBPInstance).eval (fun _ => false) = false := rfl

-- Width 1 reduces `startState` modulo 1 to state 0 and accepts when `0 ∈ acceptStates`.
private example :
    ({ numInputs := 1, width := 1, startState := 5, acceptStates := [0],
       steps := [] } : WidthBPInstance).eval (fun _ => true) = true := rfl

-- Entries `≥ width` in `acceptStates` are ignored (unlike `startState`, which is reduced mod `w`).
private example :
    ({ numInputs := 1, width := 2, startState := 2, acceptStates := [2],
       steps := [] } : WidthBPInstance).eval (fun _ => false) = false := rfl

-- Out-of-range variable indices read `false` (selecting `mapFalse`).
private example :
    ({ numInputs := 1, width := 2, startState := 0, acceptStates := [1],
       steps := [{ var := 5, mapFalse := [1, 1], mapTrue := [0, 0] }] } : WidthBPInstance).eval
      (fun _ => true) = true := rfl

end Cslib.BranchingPrograms
