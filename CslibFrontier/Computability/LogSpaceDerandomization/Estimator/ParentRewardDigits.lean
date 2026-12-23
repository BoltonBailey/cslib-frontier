/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.PortDigits

/-!
# Digits of the reward at the copy parent

A line of a reward is read at the parent of the cursor, entered through the line's copy symbol.
A cursor with a different symbol reads zero. The parent line of a reward reads the preceding
reward at the parent and multiplies it by the copy weight, which reads the detectors at the
parent.

## Main definitions

* `copyEnter`: the copy entry, which tests the symbol of a cursor and moves to its parent.
* `CopyParentRead.digit`: a digit read at the parent of a cursor with the given symbol.
* `VecCallData.parentRewardDigit`: the digits of the parent line of a reward.

## Main results

* `copyEnter_eq_true_iff`, `copyEnter_of_symbol_ne`: the copy entry succeeds exactly at the
  cursors with the given symbol, and moves to their parent.
* `VecCallData.parentRewardDigit_value`: the digits represent the parent line of the reward.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib.Probability Cslib.SignedDigitStream
  Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

/-- Enter a copy line through the symbol `j`: move to the parent of the cursor `v` if its symbol
is `j`, and otherwise reject and keep the cursor. -/
@[expose] def copyEnter (m : ℕ) (j : Fin (m + 1)) (v : ℕ) : Bool × ℕ :=
  if v % (m + 1) = j.val then (true, v / (m + 1)) else (false, v)

variable {P : ℕ} {HP : FourthRootHierarchyParams 16 1 16 32 8}

/-- The copy entry tests the symbol of the cursor and moves to its parent. -/
theorem copyEnter_eq_true_iff [Fact P.Prime] (j : Fin (HP.m + 1)) (z w : ZMod P) :
    copyEnter HP.m j z.val = (true, w.val) ↔
      HierarchyBase.symbol HP z = j ∧ HierarchyBase.parent HP z = w := by
  rw [← (ZMod.val_injective P).eq_iff, parent_val, Fin.ext_iff]
  by_cases h : z.val % (HP.m + 1) = j.val <;> simp [copyEnter, HierarchyBase.symbol, h]

/-- A cursor with a different symbol rejects the copy entry and keeps its value. -/
theorem copyEnter_of_symbol_ne (j : Fin (HP.m + 1)) (z : ZMod P)
    (hj : HierarchyBase.symbol HP z ≠ j) : copyEnter HP.m j z.val = (false, z.val) := by
  rw [copyEnter, ite_eq_right]
  exact fun h => hj (Fin.ext h)

/-- The digit at the cursor `x` of a copy line with the symbol `i`: the digit `atParent` at the
parent of `x` if `x` has the symbol `i`, and zero otherwise. -/
@[expose] def CopyParentRead.digit {m : ℕ} (i : Fin (m + 1)) (atParent : ℕ → Dig) (x : ℕ) : Dig :=
  let move := copyEnter m i x
  if move.1 then atParent move.2 else zeroDig

namespace VecCallData

/-- The digits of the parent line with the symbol `i` of the reward call `r` at the cursor `x`:
at the parent of `x`, the preceding reward times the copy weight, which reads the source
detectors of the correction. A cursor with a different symbol reads zero. -/
@[expose] def parentRewardDigit {m : ℕ} (r : VecCallData) (P rounds : ℕ)
    (i : Fin (m + 1)) (read : VecCallData → ℕ → ℕ → Dig) (x t : ℕ) : Dig :=
  CopyParentRead.digit i (fun z => copyDigits (decide (i = 0)) rounds
    (read (r.parentRewardCall P i) z)
    (fun l => read ((r.correctionCall P rounds i 0).sourceDetectorCall l) z) t) x

open Classical in
/-- **The digits of the parent line represent it**, if the vectors are read correctly at the
parent of the cursor, at the clock and environment of the call. -/
theorem parentRewardDigit_value [Fact P.Prime] (E : Estimates P concreteParams)
    (v : VecTask P) (M : ℕ) (σ : Environment P 3) (x : ZMod P)
    (i : Fin (concreteParams.m + 1)) (read : VecCallData → ℕ → ℕ → Dig)
    (hkind : v.kind = .reward) (hE : E.Shaped)
    (hread : HierarchyBase.symbol concreteParams x = i →
      ∀ w : VecTask P, (streamVal (fun t =>
        (read ⟨.ofTask w, M, ofEnv σ⟩ (HierarchyBase.parent concreteParams x).val t).val)) =
          E.vec w σ (HierarchyBase.parent concreteParams x)) :
    let r : VecCallData := ⟨.ofTask v, M, ofEnv σ⟩
    (streamVal fun t => (r.parentRewardDigit P concreteParams.k i read x.val t).val) =
      v.line E.row E.vec (v.weights E.vec) (false, i) σ x := by
  intro r
  let z := HierarchyBase.parent concreteParams x
  rw [VecTask.line, hkind]
  by_cases hi : HierarchyBase.symbol concreteParams x = i
  · have he := (copyEnter_eq_true_iff i x z).mpr ⟨hi, rfl⟩
    simp only [hi, ↓reduceIte, parentRewardDigit, CopyParentRead.digit, he]
    let w := read (r.parentRewardCall P i) z.val
    let d l := read ((r.correctionCall P concreteParams.k i 0).sourceDetectorCall l) z.val
    have hw : (streamVal fun t => (w t).val) = E.vec (v.same i) σ z := by
      unfold w
      rw [parentRewardCall_ofTask]
      exact hread hi _
    have habs (w : VecTask P) : |E.vec w σ z| ≤ 1 :=
      (abs_of_nonneg (hE.vec w σ z).1).trans_le (hE.vec w σ z).2
    have hs := copyDigits_value i σ z
      (fun l => E.vec (sourceDetector (v.corrFrame i) (v.stage - 1) l)) (detector := d)
      (by simpa only [one_mul] using hw) (habs _) fun _ l _ => ⟨?_, habs _⟩
    · simpa only [one_mul, w, d, z, VecTask.weights, Bool.false_eq_true, ↓reduceIte] using hs
    · unfold d
      rw [correctionCall_ofTask, RowCallData.sourceDetectorCall_ofTask]
      exact hread hi _
  · simp [hi, parentRewardDigit, CopyParentRead.digit, copyEnter_of_symbol_ne i x hi, streamVal,
      zeroDig]

end VecCallData

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
