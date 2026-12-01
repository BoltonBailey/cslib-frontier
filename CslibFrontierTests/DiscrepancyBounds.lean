/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Communication.Discrepancy.GreaterThan
import CslibFrontier.Computability.Communication.Discrepancy.LinearThreshold
import CslibFrontier.Probability.PMF.Map
import Mathlib.Tactic.NormNum

/-! Module-encapsulated clients and boundary tests for Greater-Than and linear-threshold
discrepancy bounds. -/

open Cslib Cslib.BitString Cslib.Communication Cslib.Circuits.Boolean.WeightedThreshold
  Cslib.Probability
open scoped BigOperators ENNReal

-- `greaterThanBits` interprets `Fin.last` as the most significant bit:
-- `![false, true]` has value 2 while `![true, false]` has value 1.
example : greaterThanBits 2 ![false, true] ![true, false] = true := by
  decide

example : greaterThanBits 2 ![true, false] ![false, true] = false := by
  decide

-- Strictness: equal bit strings evaluate to `false`, including the empty `0`-bit case.
example : greaterThanBits 2 ![true, false] ![true, false] = false := by
  decide

example (x y : BitString 0) : greaterThanBits 0 x y = false := by
  simp [greaterThanBits, Cslib.Communication.greaterThan, Subsingleton.elim x y]

-- Connecting `ecomplexity_greaterThan_lower_bound` directly to `Cslib.Communication.greaterThan`
-- via `BitString.equivFin` through the exposed `greaterThanBits` definition.
example (n : ℕ) (hn : 0 < n) :
    ENNReal.ofReal (Real.logb 2 (n : ℝ) / 2 - 6) ≤
      (PublicCoin.ecomplexityFun (1 / 3)
        (fun x y : BitString n =>
          Cslib.Communication.greaterThan (BitString.equivFin n x)
            (BitString.equivFin n y)) : ℝ≥0∞) :=
  ecomplexity_greaterThan_lower_bound n hn

-- `greaterThanDist` on `n = 1` puts mass `1 / 2` on opposite bits and `0` on equal bits.
example : greaterThanDist 1 (by decide) (![true], ![false]) = (2 : ℝ≥0∞)⁻¹ := by
  rw [greaterThanDist, Cslib.Probability.PMF.map_equiv_apply]
  simpa using greaterThanDistSucc_zero_apply ![true] ![false]

example : greaterThanDist 1 (by decide) (![false], ![false]) = 0 := by
  rw [greaterThanDist, Cslib.Probability.PMF.map_equiv_apply]
  simpa using greaterThanDistSucc_zero_apply ![false] ![false]

-- `greaterThanDistExplicit` is exposed (its body unfolds under ordinary `import`) and agrees
-- with `greaterThanDistSucc` on `n = 1`.
example :
    greaterThanDistExplicit 0 =
      (PMF.uniformOfFintype (Fin 1)).bind (fun k =>
        (PMF.uniformOfFintype (BitString 1 × BitString 1)).map fun ⟨a, b⟩ =>
          (a, fun i : Fin 1 => if k.val < i.val then a i else if i = k then !a k else b i)) ∧
    greaterThanDistExplicit 0 (![true], ![false]) = (2 : ℝ≥0∞)⁻¹ := by
  refine ⟨rfl, ?_⟩
  rw [greaterThanDistExplicit_eq_greaterThanDistSucc, greaterThanDistSucc_zero_apply]
  simp

-- `greaterThanDistSucc_succ_apply_snoc` exposes the recursive mass formula on `n = 2`.
example :
    greaterThanDistSucc 1
        (Fin.snoc (α := fun _ => Bool) ![true] false,
         Fin.snoc (α := fun _ => Bool) ![false] false) =
      (8 : ℝ≥0∞)⁻¹ := by
  rw [greaterThanDistSucc_succ_apply_snoc]
  simp only [↓reduceIte, greaterThanDistSucc_zero_apply, Matrix.cons_val_zero, Bool.not_false]
  rw [div_eq_mul_inv]
  norm_num [← ENNReal.mul_inv]

-- `abs_sum_mul_signVal_ltf_le` at a threshold tie `θ = A x + B y`:
-- on the point mass at `(![false], ![false])` with `A x = (x 0).toNat`, `B y = 0`, `θ = 0`,
-- the tie `0 ≤ 0 + 0` evaluates to `true` (`signVal = -1`), giving `1 ≤ 17 * discrepancy ν g`.
example :
    let ν : PMF (BitString 1 × BitString 1) := PMF.pure (![false], ![false])
    let g : BitString 1 → BitString 1 → Bool := fun _ _ => false
    let A : BitString 1 → ℝ := fun x => (x 0).toNat
    let B : BitString 1 → ℝ := fun _ => 0
    (∑ x : BitString 1, ∑ y : BitString 1,
      (ν (x, y)).toReal * signVal (g x y) * signVal (decide ((0 : ℝ) ≤ A x + B y)) = -1) ∧
    (1 : ℝ) ≤ 17 * discrepancy ν g := by
  intro ν g A B
  have hcard : Fintype.card (BitString 1) = 2 ^ 1 := by simp
  have h := abs_sum_mul_signVal_ltf_le hcard ν g A B 0
  have hsum :
      ∑ x : BitString 1, ∑ y : BitString 1,
        (ν (x, y)).toReal * signVal (g x y) * signVal (decide ((0 : ℝ) ≤ A x + B y)) = -1 := by
    rw [← Fintype.sum_prod_type', Finset.sum_eq_single (![false], ![false])]
    · simp [ν, g, A, B]
    · intro p _ hp
      simp [ν, PMF.pure_apply, hp]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsum] at h
  norm_num at h
  exact ⟨hsum, h⟩

-- `half_le_signVal_majority_mul_sum_sub_half` is tight at `S = 0` (`majority 0 = true`)
-- and at an even tie `S = 2` (`![true, false]`, weight `1 ≥ (2 + 1) / 2`).
example :
    signVal (Cslib.majority 0 Fin.elim0) *
        ((∑ k : Fin 0, signVal (Fin.elim0 k)) - 1 / 2) = 1 / 2 ∧
      (1 / 2 : ℝ) ≤ signVal (Cslib.majority 0 Fin.elim0) *
        ((∑ k : Fin 0, signVal (Fin.elim0 k)) - 1 / 2) := by
  refine ⟨?_, half_le_signVal_majority_mul_sum_sub_half Fin.elim0⟩
  have hm : Cslib.majority 0 Fin.elim0 = true := by decide
  simp only [hm, signVal_true, Finset.univ_eq_empty, Finset.sum_empty]
  norm_num

example :
    signVal (Cslib.majority 2 ![true, false]) *
        ((∑ k : Fin 2, signVal (![true, false] k)) - 1 / 2) = 1 / 2 ∧
      (1 / 2 : ℝ) ≤ signVal (Cslib.majority 2 ![true, false]) *
        ((∑ k : Fin 2, signVal (![true, false] k)) - 1 / 2) := by
  refine ⟨?_, half_le_signVal_majority_mul_sum_sub_half ![true, false]⟩
  have hm : Cslib.majority 2 ![true, false] = true := by decide
  simp only [hm, signVal_true, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    signVal_false]
  norm_num

-- Calling `one_le_majOfLtf_size_mul_discrepancy` on a concrete 1-gate majority-of-LTF circuit
-- computing the 2-bit disjunction `x 0 || y 0` under any distribution `ν`.
example (ν : PMF (BitString 1 × BitString 1)) :
    (1 : ℝ) ≤ 35 * discrepancy ν (fun x y => x 0 || y 0) := by
  have hC : ∀ u : BitString (1 + 1),
      Cslib.majority 1 (fun _ : Fin 1 => ltfEval (fun _ : Fin (1 + 1) => (1 : ℝ)) 1 u) =
        (u (Fin.castAdd 1 0) || u (Fin.natAdd 1 0)) := by
    intro u
    have hltf : ltfEval (fun _ : Fin (1 + 1) => (1 : ℝ)) 1 u =
        (u (Fin.castAdd 1 0) || u (Fin.natAdd 1 0)) := by
      unfold ltfEval
      rw [Fin.sum_univ_add, Fin.sum_univ_one, Fin.sum_univ_one]
      cases u (Fin.castAdd 1 0) <;> cases u (Fin.natAdd 1 0) <;> norm_num
    rw [hltf]
    cases (u (Fin.castAdd 1 0) || u (Fin.natAdd 1 0)) <;> decide
  have h := one_le_majOfLtf_size_mul_discrepancy
    (mA := 1) (mB := 1) (S := 1)
    (fun x y => x 0 || y 0) (fun _ _ => (1 : ℝ)) (fun _ => 1) hC ν
  norm_num at h
  exact h
