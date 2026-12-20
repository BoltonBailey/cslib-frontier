/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.Matrix.Permanent.FixedPointTruncation
import CslibFrontier.Foundations.Data.Matrix.Permanent
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Tests for matrix permanent fixed-point truncation, attenuation, and perturbation

Checked clients exercising the public API of `FixedPointTruncation` and `Perturbation` without
unfolding private definition bodies: exact fixed-point strata (derangements of `Fin 3`),
principal-submatrix expansion and tail truncation on an asymmetric `3 × 3` matrix, off-diagonal
attenuation over `ℕ` and `ℤ` including `simp` specializations at `0` and `1`, and entrywise
perturbation bounds on both `Fin` and subtype principal submatrices.
-/

set_option linter.privateModule false

open Matrix Cslib.ForMathlib.Matrix

namespace CslibFrontierTests.Foundations.Data.Matrix.Permanent

/-- Exact stratum `n = 0` counts the `2` derangements of `Fin 3`. -/
example :
    (∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ σ.supportFinsetᶜ.card = 0), (1 : ℤ)) =
      2 := by
  rw [sum_perm_fixed_eq_inclusion_exclusion]
  simp_rw [fixedSubsetSum_eq_sum_choose]
  decide

/-- Asymmetric `3 × 3` matrix whose `3`-cycle `(0 2 1)` has weight `5 * 2 * 3 = 30` under
`∏ i, B (σ i) i`, whereas its inverse `(0 1 2)` has weight `0`; transposition `(0 2)` has weight
`5 * 1 * 4 = 20`, and the identity has weight `1`. -/
private def asymB : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 2, 4; 0, 1, 3; 5, 0, 1]

/-- Fixed-point subset sum `s = 1` and tail truncations `K = 1` (≤ 1 fixed point) and `K = 2`
(derangements only) on `asymB`. -/
example :
    fixedSubsetSum (fun σ ↦ ∏ i : Fin 3, asymB (σ i) i) 1 = 23 ∧
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ σ.supportFinsetᶜ.card < 3 - 1),
      ∏ i : Fin 3, asymB (σ i) i) = 50 ∧
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) ↦ σ.supportFinsetᶜ.card < 3 - 2),
      ∏ i : Fin 3, asymB (σ i) i) = 30 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fixedSubsetSum_prod_eq_sum_permanent]
    decide
  · rw [show (3 - 1 : ℕ) = Fintype.card (Fin 3) - 1 from rfl,
      sum_perm_fixed_lt_prod_eq_permanent_sub asymB (K := 1) (by decide)]
    decide
  · rw [show (3 - 2 : ℕ) = Fintype.card (Fin 3) - 2 from rfl,
      sum_perm_fixed_lt_prod_eq_permanent_sub asymB (K := 2) (by decide)]
    decide

/-- Off-diagonal attenuation at `ξ = 0` and `ξ = 1` simplifies directly via `@[simp]` over any
commutative semiring (and concrete `ℝ`), and at `ξ = 2` evaluates the support-graded permanent over
`ℕ` and `ℤ`. -/
example {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R] (A : Matrix α α R) :
    (attenuateOffDiag 0 A).permanent = (∏ i : α, A i i) ∧
      (attenuateOffDiag 1 A).permanent = A.permanent := by
  simp

example (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (attenuateOffDiag 0 A).permanent = (∏ i : Fin 2, A i i) ∧
      (attenuateOffDiag 1 A).permanent = A.permanent := by
  simp

example :
    (attenuateOffDiag (2 : ℤ) asymB).permanent = 1 + 2 ^ 2 * 20 + 2 ^ 3 * 30 ∧
    (attenuateOffDiag (2 : ℕ) !![1, 2; 3, 4]).permanent = 1 * 4 + 2 ^ 2 * (3 * 2) := by
  constructor
  · rw [permanent_attenuateOffDiag]
    decide
  · rw [permanent_attenuateOffDiag]
    decide

/-- Entrywise perturbation bound on concrete `2 × 2` real matrices and on a subtype principal
submatrix `(Iᶜ : Finset (Fin 3))`, matching `FixedPointTruncation`. -/
example :
    |(!![(1 : ℝ), 1; 1, 1]).permanent - (!![(1 / 2 : ℝ), 1; 1, 1]).permanent| ≤
      ((2 : ℕ).factorial : ℝ) * (2 : ℝ) * (1 / 2 : ℝ) := by
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using
    abs_permanent_sub_le (!![(1 : ℝ), 1; 1, 1]) (!![(1 / 2 : ℝ), 1; 1, 1]) (ε := (1 / 2 : ℝ))
      (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)
      (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)
      (fun i j => by fin_cases i <;> fin_cases j <;> norm_num)

example (I : Finset (Fin 3)) (A B : Matrix (Fin 3) (Fin 3) ℝ) {ε : ℝ}
    (hA : ∀ i j, |A i j| ≤ 1) (hB : ∀ i j, |B i j| ≤ 1) (hd : ∀ i j, |A i j - B i j| ≤ ε) :
    |(A.submatrix (Subtype.val : (Iᶜ : Finset (Fin 3)) → Fin 3) Subtype.val).permanent -
        (B.submatrix (Subtype.val : (Iᶜ : Finset (Fin 3)) → Fin 3) Subtype.val).permanent| ≤
      ((Fintype.card (Iᶜ : Finset (Fin 3))).factorial : ℝ) *
        (Fintype.card (Iᶜ : Finset (Fin 3)) : ℝ) * ε :=
  abs_permanent_sub_le _ _ (fun i j => hA i j) (fun i j => hB i j) (fun i j => hd i j)

end CslibFrontierTests.Foundations.Data.Matrix.Permanent
