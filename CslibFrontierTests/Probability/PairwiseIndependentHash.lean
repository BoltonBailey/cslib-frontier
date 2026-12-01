/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Probability.BitString.AffineHash
import CslibFrontier.Probability.PairwiseIndependentHash.Discrepancy
import CslibFrontier.Probability.PairwiseIndependentHash.SetHitting
import CslibFrontier.Probability.PairwiseIndependentHash.SupportSize
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-! Checked singleton and multi-element target-set witnesses and sign-discrepancy bounds for
`Cslib.Probability.IsPairwiseIndependentHash`. -/

namespace CslibFrontierTests.Probability.PairwiseIndependentHash

open Finset Cslib Cslib.BitString Cslib.Probability

private theorem testHash :
    IsPairwiseIndependentHash (Cslib.BitString.LinearHash.affineHash (k := 2) (n := 2)) :=
  Cslib.BitString.LinearHash.isPairwiseIndependentHash_affineHash 2 2

private abbrev y0 : BitString 2 := fun _ => false
private abbrev y1 : BitString 2 := fun i => i.val == 0

/-- Singleton target (`#G = 1`): `dens_filter_disjoint_image_le` gives `4 / (2 * 1) = 2` on
`#S = 2`, matching `dens_filter_notMem_image_le`. -/
example :
    let S : Finset (BitString 2) := {y0, y1}
    let G : Finset (BitString 2) := {y0}
    dens {i | Disjoint (S.image (Cslib.BitString.LinearHash.affineHash i)) G} ≤
      (4 : ℚ≥0) / (2 * 1) := by
  have hS : ({y0, y1} : Finset (BitString 2)).Nonempty := Finset.insert_nonempty _ _
  have hG : ({y0} : Finset (BitString 2)).Nonempty := Finset.singleton_nonempty _
  have h := testHash.dens_filter_disjoint_image_le hS hG
  have hcardS : ({y0, y1} : Finset (BitString 2)).card = 2 := by decide
  have hcardG : ({y0} : Finset (BitString 2)).card = 1 := by decide
  simpa [hcardS, hcardG, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using h

/-- Multi-element target (`#S = 4`, `#G = 2`): `dens_filter_disjoint_image_le` gives the
nontrivial bound `4 / (4 * 2) = 1 / 2` (strictly below `1` and tighter than the singleton bound). -/
example :
    let S : Finset (BitString 2) := Finset.univ
    let G : Finset (BitString 2) := {y0, y1}
    dens {i | Disjoint (S.image (Cslib.BitString.LinearHash.affineHash i)) G} ≤
      (1 / 2 : ℚ≥0) := by
  have hG : ({y0, y1} : Finset (BitString 2)).Nonempty := Finset.insert_nonempty _ _
  have h := testHash.dens_filter_disjoint_image_le (Finset.univ_nonempty (α := BitString 2)) hG
  have hcardG : ({y0, y1} : Finset (BitString 2)).card = 2 := by decide
  refine h.trans_eq ?_
  rw [hcardG]
  norm_num [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Exact `#G`-dependent marginal density: `dens {i | h i x ∈ G} = 2 / 4 = 1 / 2` for `#G = 2`. -/
example :
    let G : Finset (BitString 2) := {y0, y1}
    dens {i | Cslib.BitString.LinearHash.affineHash i y0 ∈ G} = (1 / 2 : ℚ≥0) := by
  have h := testHash.dens_filter_apply_mem y0 {y0, y1}
  have hcardG : ({y0, y1} : Finset (BitString 2)).card = 2 := by decide
  dsimp only
  rw [h, hcardG]
  norm_num [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-! ### Boolean sign discrepancy (`PairwiseIndependentHash.Discrepancy`) -/

private def xorHash (s : Bool × Bool) (a : Fin 3) : Bool :=
  match a with
  | 0 => s.1
  | 1 => s.2
  | 2 => s.1 ^^ s.2

private theorem isPairwiseIndependentHash_xorHash : IsPairwiseIndependentHash xorHash where
  dens_filter_apply_eq x y := by
    rw [Finset.dens]
    have hc : ({i : Bool × Bool | xorHash i x = y} : Finset (Bool × Bool)).card = 2 := by
      fin_cases x <;> cases y <;> decide
    rw [hc]
    norm_num [Fintype.card_prod, Fintype.card_bool]
  dens_filter_apply_eq_and_apply_eq {x₁ x₂} hx y₁ y₂ := by
    rw [Finset.dens]
    have hc : ({i : Bool × Bool | xorHash i x₁ = y₁ ∧ xorHash i x₂ = y₂} :
        Finset (Bool × Bool)).card = 1 := by
      fin_cases x₁ <;> fin_cases x₂ <;>
        first | contradiction | (cases y₁ <;> cases y₂ <;> decide)
    rw [hc]
    norm_num [Fintype.card_prod, Fintype.card_bool]

/-- Second-moment identity, heavy-weight exact discrepancy (`w 0 = 2 / 3 ≥ 1 / 2`, witnessing
tightness of `≤ 2 / 3`), balanced weighted discrepancy (`w = (1/3, 1/3, 1/3)`), and uniform
subset discrepancy (`|S| = 3`) on `xorHash`. -/
example :
    let wSq : Fin 3 → ℝ := ![1 / 2, 1 / 3, 1 / 6]
    let wHeavy : Fin 3 → ℝ := ![2 / 3, 1 / 6, 1 / 6]
    let wBal : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    (Fintype.card (Bool × Bool) : ℝ)⁻¹ *
        ∑ s : Bool × Bool, (∑ a : Fin 3, wSq a * signVal (xorHash s a)) ^ 2 = 7 / 18 ∧
      (Fintype.card (Bool × Bool) : ℝ)⁻¹ *
        ∑ s : Bool × Bool, |∑ a : Fin 3, wHeavy a * signVal (xorHash s a)| = 2 / 3 ∧
      (Fintype.card (Bool × Bool) : ℝ)⁻¹ *
        ∑ s : Bool × Bool, |∑ a : Fin 3, wBal a * signVal (xorHash s a)| ≤ 2 / 3 ∧
      (Fintype.card (Bool × Bool) : ℝ)⁻¹ *
        ∑ s : Bool × Bool, |∑ a ∈ (Finset.univ : Finset (Fin 3)), signVal (xorHash s a)| ≤
          3 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (expect_sq_weighted_sign_sum isPairwiseIndependentHash_xorHash
      ![1 / 2, 1 / 3, 1 / 6]).trans ?_
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  · exact weighted_discrepancy_eq_of_ge_half isPairwiseIndependentHash_xorHash
      (fun a => by fin_cases a <;> norm_num)
      (by simp [Fin.sum_univ_three]; norm_num)
      (a₁ := 0) (by norm_num)
  · exact weighted_discrepancy_le_two_thirds isPairwiseIndependentHash_xorHash
      (fun a => by fin_cases a <;> norm_num)
      (by simp [Fin.sum_univ_three]; norm_num)
      (fun a => by fin_cases a <;> norm_num)
  · simpa [Finset.card_univ, Fintype.card_fin] using
      uniform_discrepancy_le_half isPairwiseIndependentHash_xorHash
        (S := (Finset.univ : Finset (Fin 3))) (by decide)

end CslibFrontierTests.Probability.PairwiseIndependentHash
