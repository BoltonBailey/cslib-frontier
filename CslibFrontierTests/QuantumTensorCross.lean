/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests of tensor cross reconstruction and quantum pivot detection)

import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.QuantumCross
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
The two-bit NAND constraint has three satisfying boundary assignments. The cross selected at
the all-false pair incorrectly predicts one at the all-true pair; its bordered determinant is
`-1`, so the quantum discrepancy predicate detects the missing pivot and
`cross_reconstruct_or_search` takes the search branch. A one-sided unary constraint with an
empty row boundary has rank one, so a `1 × 1` nonsingular core exercises the
exact-reconstruction branch of `cross_reconstruct_or_search` and evaluates the capped
contraction to `1`. Both networks have no internal edges, exercising the single empty internal
assignment in contraction.
-/

-- This test module intentionally exports no declarations.
set_option linter.privateModule false

open Cslib.Circuits.Frontier Cslib.Quantum Matrix Cslib.ForMathlib.Matrix
open scoped BigOperators

namespace CslibFrontierTests.QuantumTensorCross

private def nandNetwork : OpenBitNetwork ℚ (Unit ⊕ Unit) Unit Empty where
  src := Empty.elim
  tgt := Empty.elim
  site _ := ()
  tensor _ _ x := if x (.inl ()) && x (.inr ()) then 0 else 1
  tensor_congr _ _ _ _ := rfl
  exterior_congr _ _ x y h := by
    rw [h (.inl ()) rfl, h (.inr ()) rfl]

private def selected : Fin 1 → (Unit → Bool) := fun _ _ => false

private theorem selected_core : nandNetwork.boundaryMatrix.submatrix selected selected = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [OpenBitNetwork.boundaryMatrix, TensorNetwork.contraction, nandNetwork, selected]

-- The all-true entry is zero, whereas the selected cross predicts one.
private theorem missing_pivot :
    nandNetwork.boundaryMatrix (fun _ => true) (fun _ => true) ≠
      crossInterpolation nandNetwork.boundaryMatrix selected selected
        (fun _ => true) (fun _ => true) := by
  rw [crossInterpolation_apply, selected_core]
  norm_num [OpenBitNetwork.boundaryMatrix, TensorNetwork.contraction, nandNetwork, selected,
    dotProduct, Fin.sum_univ_one]

example : crossResidualNumerator nandNetwork.boundaryMatrix selected selected
    (fun _ => true) (fun _ => true) = -1 := by
  rw [crossResidualNumerator_eq (by simp [selected_core]), crossInterpolation_apply, selected_core]
  norm_num [OpenBitNetwork.boundaryMatrix, TensorNetwork.contraction, nandNetwork, selected,
    dotProduct, Fin.sum_univ_one]

-- The oracle recognizes the actual exceptional boundary pair, regardless of the numbering.
example (index : Fin 4 ≃ (Unit → Bool) × (Unit → Bool)) :
    nandNetwork.crossOracle selected selected index
      (index.symm ((fun _ => true), (fun _ => true))) = true := by
  simp only [OpenBitNetwork.crossOracle, Equiv.apply_symm_apply, decide_eq_true_eq]
  exact (crossResidualNumerator_ne_zero_iff (by simp [selected_core]) _ _).mpr missing_pivot

example :
    (nandNetwork.cap (Equiv.emptySum Empty (Unit ⊕ Unit)) (fun _ _ => 1)).contraction
      Empty.elim = 3 := by
  rw [OpenBitNetwork.contraction_cap_eq_sum_boundaryMatrix]
  simp only [OpenBitNetwork.boundaryMatrix]
  rw [← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool,
    ← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool,
    ← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool]
  norm_num [OpenBitNetwork.boundaryMatrix, TensorNetwork.contraction, nandNetwork,
    Equiv.funUnique]

-- In this concrete constraint, the reconstruction alternative is false; the theorem supplies
-- an actual successful search stage and a nontrivial rank lower bound.
example (index : Fin 4 ≃ (Unit → Bool) × (Unit → Bool)) :
    1 < nandNetwork.boundaryMatrix.rank ∧
      1 / 4 ≤ ∑ z with nandNetwork.crossOracle selected selected index z = true,
        regProb (run (randomGrover 4 (Nat.sqrt 4 + 1))
          (randomGroverInit 4 (Nat.sqrt 4 + 1))
          (nandNetwork.crossOracle selected selected index) (Nat.sqrt 4)) z := by
  rcases nandNetwork.cross_reconstruct_or_search selected selected index
      (by simp [selected_core]) with ⟨h, _⟩ | h
  · exact False.elim (missing_pivot
      (congrFun (congrFun h (fun _ => true)) (fun _ => true)).symm)
  · exact h

private def oneSidedNetwork : OpenBitNetwork ℚ (Empty ⊕ Unit) Unit Empty where
  src := Empty.elim
  tgt := Empty.elim
  site _ := ()
  tensor _ _ x := if x (.inr ()) then 1 else 0
  tensor_congr _ _ _ _ := rfl
  exterior_congr _ _ x y h := by rw [h (.inr ()) rfl]

private def oneSidedRow : Fin 1 → (Empty → Bool) := fun _ => Empty.elim

private def oneSidedCol : Fin 1 → (Unit → Bool) := fun _ _ => true

private theorem oneSided_core :
    oneSidedNetwork.boundaryMatrix.submatrix oneSidedRow oneSidedCol = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [OpenBitNetwork.boundaryMatrix, TensorNetwork.contraction, oneSidedNetwork,
    oneSidedRow, oneSidedCol]

-- On the rank-one `oneSidedNetwork` (empty row boundary giving a single row), a `1 × 1`
-- nonsingular core rules out the search branch (`rank ≤ 1`), so `cross_reconstruct_or_search`
-- supplies exact reconstruction and evaluates the capped contraction via marginals to `1`.
example (index : Fin 2 ≃ (Empty → Bool) × (Unit → Bool)) :
    crossInterpolation oneSidedNetwork.boundaryMatrix oneSidedRow oneSidedCol =
        oneSidedNetwork.boundaryMatrix ∧
      (oneSidedNetwork.cap (Equiv.emptySum Empty (Empty ⊕ Unit)) (fun _ _ => 1)).contraction
        Empty.elim = 1 := by
  rcases oneSidedNetwork.cross_reconstruct_or_search oneSidedRow oneSidedCol index
      (by simp [oneSided_core]) with ⟨hrecon, hsum⟩ | ⟨hrank, _⟩
  · refine ⟨hrecon, ?_⟩
    rw [hsum, oneSided_core]
    simp only [inv_one, one_mulVec, dotProduct, Fintype.sum_unique]
    rw [← (Equiv.funUnique Unit Bool).symm.sum_comp, Fintype.sum_bool]
    norm_num [OpenBitNetwork.boundaryMatrix, TensorNetwork.contraction, oneSidedNetwork,
      oneSidedRow, oneSidedCol, Equiv.funUnique]
  · exact absurd hrank
      (not_lt_of_ge (by simpa using rank_le_card_height oneSidedNetwork.boundaryMatrix))

-- Starting from the empty minor on the rank-2 NAND matrix, `2` stages and `13` retries per stage
-- bound the adaptive error strictly below `1 / 20`.
example (index : Fin 4 ≃ (Unit → Bool) × (Unit → Bool)) :
    nandNetwork.crossPivotError index 13 2 Fin.elim0 Fin.elim0 < 1 / 20 := by
  have hrank : nandNetwork.boundaryMatrix.rank ≤ 0 + 2 := by
    simpa using rank_le_card_height nandNetwork.boundaryMatrix
  have hle := nandNetwork.crossPivotError_le index 13 2 Fin.elim0 Fin.elim0 (by simp) hrank
  have hcast : ((nandNetwork.boundaryMatrix.rank - 0 : ℕ) : ℝ) ≤ 2 := by
    exact_mod_cast hrank
  calc nandNetwork.crossPivotError index 13 2 Fin.elim0 Fin.elim0
      ≤ ((nandNetwork.boundaryMatrix.rank - 0 : ℕ) : ℝ) * (3 / 4) ^ 13 := hle
    _ ≤ 2 * (3 / 4) ^ 13 := by gcongr
    _ < 1 / 20 := by norm_num

-- With zero remaining stages on a non-exact minor, stopping fails with probability `1`.
example (index : Fin 4 ≃ (Unit → Bool) × (Unit → Bool)) :
    nandNetwork.crossPivotError index 13 0 selected selected = 1 := by
  have hne : crossInterpolation nandNetwork.boundaryMatrix selected selected ≠
      nandNetwork.boundaryMatrix := fun h =>
    missing_pivot (congrFun (congrFun h (fun _ => true)) (fun _ => true)).symm
  simp [OpenBitNetwork.crossPivotError, hne]

end CslibFrontierTests.QuantumTensorCross
