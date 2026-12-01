/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.ResourceAllocation.DivisibleVCG
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tests and boundary witnesses for divisible-resource VCG and Exercise 21.3

Exercises `CslibFrontier.GameTheory.ResourceAllocation.DivisibleVCG` as an ordinary `module`
client:

* DSIC, efficiency, nonnegative Clarke-pivot payments, and individual rationality of
  `divisibleVCG` on continuous/admissible utilities.
* Symmetric boundary witness: two identical users with `U(x) = 2 log (1 + x)` on capacity `2`
  receive equal allocations `![1, 1]` and pay the exact same per-unit price `2 log (3 / 2)`.
* Asymmetric Exercise 21.3 witness (`priceDiscrimUtilities` on capacity `3`): strictly distinct
  per-unit prices `log 2 < 3 log (4 / 3)` under both direct-revelation `divisibleVCG` and the
  logarithmic `SSVCGMechanism`.
* Non-DSIC witness for SSVCG (`exists_ssvcg_no_dominant_strategy`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.DivisibleVCG

open Cslib.GameTheory Set

/-! ### 1. DSIC, payment nonnegativity, and individual rationality on a concrete instance -/

section BasicProperties

/-- Exercising `divisibleVCG` DSIC, social optimality, nonnegative payments, and individual
rationality on `priceDiscrimUtilities` with capacity `3`. -/
example :
    let M := divisibleVCG (ι := Fin 2) 3
    let U := priceDiscrimUtilities
    M.IsDSICOn (fun _ => {u : ℝ → ℝ | ContinuousOn u (Icc 0 3)}) ∧
    (⟨3, U⟩ : KellyGame (Fin 2)).IsSocialOptimum (M.allocation U) ∧
    (∀ i, 0 ≤ M.payment U i) ∧
    (∀ i, 0 ≤ M.payoff (U i) U i) := by
  intro M U
  obtain ⟨hU, _, _, _, _, _, _⟩ := exists_divisibleVCG_ne_perUnitPrice
  have hcont : ∀ i, ContinuousOn (U i) (Icc 0 3) :=
    fun i => (hU i).continuousOn.mono Icc_subset_Ici_self
  have hC : (0 : ℝ) ≤ 3 := by norm_num
  refine ⟨divisibleVCG_isDSICOn_continuousOn hC,
    divisibleVCG_allocation_isSocialOptimum hC hcont,
    fun i => divisibleVCG_payment_nonneg hC hcont i,
    fun i => ?_⟩
  have h0 : U i 0 = 0 := by
    fin_cases i <;> simp [U, priceDiscrimUtilities]
  simpa only [h0] using divisibleVCG_payoff_ge_zero_utility hC hcont i

end BasicProperties

/-! ### 2. Symmetric equal-price boundary vs. Exercise 21.3 distinct per-unit prices -/

section PriceDiscrimination

/-- Symmetric boundary witness: when two identical users have `U_0(x) = U_1(x) = 2 log (1 + x)` on
capacity `2`, `divisibleVCG 2` allocates `![1, 1]` and charges both users the same per-unit price
`2 log (3 / 2)` (showing that distinct per-unit prices in Exercise 21.3 require asymmetry). -/
example :
    let M := divisibleVCG (ι := Fin 2) 2
    let U : Fin 2 → ℝ → ℝ := fun _ x => 2 * Real.log (1 + x)
    M.allocation U = ![1, 1] ∧
    M.perUnitPrice U 0 = M.perUnitPrice U 1 := by
  intro M U
  have hfam := isSSVCGSurrogateFamily_mul_log_one_add
  have hU : ∀ i : Fin 2, IsAdmissibleUtility (U i) := fun _ => hfam.admissible 2 two_pos
  have hstrict : ∀ i : Fin 2, StrictConcaveOn ℝ (Ici 0) (U i) :=
    fun _ => hfam.strictConcaveOn 2 two_pos
  obtain ⟨hlog_adm, _, hlog_deriv⟩ := isAdmissibleUtility_log_one_add
  have hderiv2 : derivWithin (fun t => 2 * Real.log (1 + t)) (Ici 0) 1 = 1 := by
    have h1 : HasDerivWithinAt (fun t => Real.log (1 + t)) (1 / (1 + 1)) (Ici 0) 1 := by
      rw [← hlog_deriv 1 zero_le_one]; exact hlog_adm.hasDerivWithinAt zero_le_one
    rw [(h1.const_mul 2).derivWithin (uniqueDiffOn_Ici 0 1 zero_le_one)]
    norm_num
  have hopt : (⟨2, U⟩ : KellyGame (Fin 2)).IsSocialOptimum ![1, 1] := by
    rw [KellyGame.isSocialOptimum_iff_kkt two_pos hU]
    refine ⟨⟨fun i => by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩,
      by simp [Fin.sum_univ_two]; norm_num, 1, zero_lt_one, fun i => ?_, fun i _ => ?_⟩
    · fin_cases i <;> exact hderiv2.le
    · fin_cases i <;> exact hderiv2
  have halloc : M.allocation U = ![1, 1] :=
    divisibleVCG_allocation_eq_of_isSocialOptimum two_pos.le
      (fun i => (hU i).continuousOn.mono Icc_subset_Ici_self)
      (fun i => (hstrict i).subset Icc_subset_Ici_self (convex_Icc 0 2)) hopt
  refine ⟨halloc, ?_⟩
  have hswap : (fun x : Fin 2 → ℝ => ∑ j ∈ Finset.univ.erase (0 : Fin 2), U j (x j)) ''
        {x | (⟨2, U⟩ : KellyGame (Fin 2)).IsFeasibleAllocation x} =
      (fun x : Fin 2 → ℝ => ∑ j ∈ Finset.univ.erase (1 : Fin 2), U j (x j)) ''
        {x | (⟨2, U⟩ : KellyGame (Fin 2)).IsFeasibleAllocation x} := by
    have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    have her1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    ext y
    simp only [mem_image, her0, her1, Finset.sum_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨![x 1, x 0], ⟨fun i => by fin_cases i <;> simp [hx.1], ?_⟩, rfl⟩
      simpa [Fin.sum_univ_two, add_comm] using hx.2
    · rintro ⟨x, hx, rfl⟩
      refine ⟨![x 1, x 0], ⟨fun i => by fin_cases i <;> simp [hx.1], ?_⟩, rfl⟩
      simpa [Fin.sum_univ_two, add_comm] using hx.2
  have hpiv : M.pivot 0 U = M.pivot 1 U := by
    rw [divisibleVCG_pivot_apply, divisibleVCG_pivot_apply]
    exact congrArg sSup hswap
  have her0 : Finset.univ.erase (0 : Fin 2) = {1} := by decide
  have her1 : Finset.univ.erase (1 : Fin 2) = {0} := by decide
  simp only [DivisibleGrovesMechanism.perUnitPrice, DivisibleGrovesMechanism.payment, hpiv, halloc,
    her0, her1, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, U]

/-- Exercise 21.3 witness: `divisibleVCG 3` and the logarithmic `SSVCGMechanism` both charge
strictly distinct per-unit prices (`log 2 ≠ 3 log (4 / 3)`) on `priceDiscrimUtilities`. -/
example :
    (divisibleVCG (ι := Fin 2) 3).perUnitPrice priceDiscrimUtilities 0 ≠
      (divisibleVCG (ι := Fin 2) 3).perUnitPrice priceDiscrimUtilities 1 ∧
    (⟨3, fun θ x => θ * Real.log (1 + x)⟩ : SSVCGMechanism (Fin 2)).payment ![3, 2] 0 /
        (⟨3, fun θ x => θ * Real.log (1 + x)⟩ : SSVCGMechanism (Fin 2)).allocation ![3, 2] 0 ≠
      (⟨3, fun θ x => θ * Real.log (1 + x)⟩ : SSVCGMechanism (Fin 2)).payment ![3, 2] 1 /
        (⟨3, fun θ x => θ * Real.log (1 + x)⟩ : SSVCGMechanism (Fin 2)).allocation ![3, 2] 1 := by
  exact ⟨ne_of_lt exists_divisibleVCG_ne_perUnitPrice.2.2.2.2.2.2,
    ne_of_lt exists_ssvcg_ne_perUnitPrice.2⟩

/-- Non-DSIC witness for SSVCG (§21.4.2, p. 564). -/
example :
    ¬ ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ₁ : ℝ, 0 < θ₁ → ∀ t : ℝ, 0 < t →
      (⟨1, fun θ x => θ * Real.log (1 + x)⟩ : SSVCGMechanism (Fin 2)).payoff (fun _ x => x)
          ![t, θ₁] 0 ≤
        (⟨1, fun θ x => θ * Real.log (1 + x)⟩ : SSVCGMechanism (Fin 2)).payoff (fun _ x => x)
          ![θ₀, θ₁] 0 :=
  exists_ssvcg_no_dominant_strategy

end PriceDiscrimination

end CslibFrontierTests.GameTheory.DivisibleVCG
