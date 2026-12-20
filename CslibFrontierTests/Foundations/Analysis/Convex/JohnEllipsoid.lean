/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Analysis.Convex.JohnEllipsoid
import Mathlib.Algebra.Order.Star.Real -- shake: keep (StarOrderedRing ℝ for PosDef.one)

/-! # Concrete witnesses for Loewner–John ellipsoid and trace-leverage theorems -/

namespace CslibFrontierTests.JohnEllipsoid

open Matrix Finset Cslib.ForMathlib.Matrix

/-- On the unit square `K = [-1, 1]² ⊆ ℝ²`, the unit disk `ellipsoid 1 0` is the unique
maximum-volume origin-centered ellipsoid in `K`, and the `√2`-rounding bound `x ⬝ᵥ (1⁻¹ *ᵥ x) ≤ 2`
is attained at the corner `(1, 1)`. -/
example :
    let K : Set (Fin 2 → ℝ) := {x | ∀ i : Fin 2, |x i| ≤ 1}
    ellipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ⊆ K ∧
      (∀ B : Matrix (Fin 2) (Fin 2) ℝ,
        B.PosDef → ellipsoid B 0 ⊆ K → B.det ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ).det) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℝ, A.PosDef → ellipsoid A 0 ⊆ K →
        A.det = (1 : Matrix (Fin 2) (Fin 2) ℝ).det → A = 1) ∧
      ((fun _ : Fin 2 => (1 : ℝ)) ∈ K ∧
        (fun _ : Fin 2 => (1 : ℝ)) ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ *ᵥ fun _ => 1) = 2) := by
  intro K
  have hK_conv : Convex ℝ K := fun x hx y hy a b ha hb hab i => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by gcongr; exacts [hx i, hy i]
      _ = 1 := by linarith
  have h1_sub : ellipsoid (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ⊆ K := fun x hx i => by
    rw [mem_ellipsoid, sub_zero, inv_one, one_mulVec] at hx
    have hsq : (x i) ^ 2 ≤ 1 :=
      (Finset.single_le_sum (f := fun j : Fin 2 => (x j) ^ 2) (fun _ _ => sq_nonneg _)
        (mem_univ i)).trans (by simpa only [dotProduct, ← sq] using hx)
    nlinarith [sq_abs (x i), abs_nonneg (x i)]
  have hmax : ∀ B : Matrix (Fin 2) (Fin 2) ℝ, B.PosDef → ellipsoid B 0 ⊆ K →
      B.det ≤ (1 : Matrix (Fin 2) (Fin 2) ℝ).det := fun B hB hBsub => by
    have hdiag (i : Fin 2) : 0 < B i i ∧ B i i ≤ 1 := by
      have hpos : 0 < B i i := by
        have hne : (Pi.single i (1 : ℝ) : Fin 2 → ℝ) ≠ 0 :=
          fun h => one_ne_zero (α := ℝ) (by simpa using congrFun h i)
        simpa [dotProduct_single, mulVec_single] using (posDef_iff_dotProduct_mulVec.mp hB).2 hne
      refine ⟨hpos, ?_⟩
      set v : Fin 2 → ℝ := (Real.sqrt (B i i))⁻¹ • (B *ᵥ Pi.single i 1)
      have hv_ell : v ∈ ellipsoid B 0 := by
        rw [mem_ellipsoid, sub_zero, show B⁻¹ *ᵥ v = (Real.sqrt (B i i))⁻¹ • Pi.single i 1 by
          simp only [v, mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hB.det_pos.ne'.isUnit,
            one_mulVec]]
        simp only [v, dotProduct_smul, dotProduct_single, mulVec_single, op_smul_eq_smul, one_smul,
          Pi.smul_apply, Matrix.col_apply, smul_eq_mul, mul_one]
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      have hvi := hBsub hv_ell i
      have hval : v i = Real.sqrt (B i i) := by
        simp only [v, Pi.smul_apply, smul_eq_mul, mulVec_single, op_smul_eq_smul, one_smul,
          Matrix.col_apply]
        rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hpos).ne', Real.mul_self_sqrt hpos.le]
      rw [hval, abs_of_pos (Real.sqrt_pos.mpr hpos)] at hvi
      have hsq : Real.sqrt (B i i) ^ 2 ≤ 1 ^ 2 := by nlinarith [Real.sqrt_nonneg (B i i)]
      rwa [Real.sq_sqrt hpos.le, one_pow] at hsq
    have h01 : B 1 0 = B 0 1 := (congrFun (congrFun hB.isHermitian.isSymm.eq 1) 0).symm
    rw [det_one, Matrix.det_fin_two, h01]
    nlinarith [(hdiag 0).1, (hdiag 0).2, (hdiag 1).1, (hdiag 1).2, sq_nonneg (B 0 1)]
  refine ⟨h1_sub, hmax, fun A hA hAsub hAdet => ?_, fun _ => by norm_num, by simp [dotProduct]⟩
  exact (johnEllipsoid_unique hK_conv PosDef.one hA h1_sub hAsub hmax hAdet).symm

/-- Standard basis features `e₀, e₁` on `ℝ²` give `gramMatrix = 1`, exact leverage scores `1`,
trace-leverage sum `2`, and a non-vacuous witness of `exists_johnProb_leverageScore_le`. -/
example :
    let φ : Fin 2 → Fin 2 → ℝ := fun i => Pi.single i 1
    gramMatrix φ (fun _ => 1) = 1 ∧
      (∀ i : Fin 2, leverageScore φ (fun _ => 1) i = 1) ∧
      (∑ i : Fin 2, (1 : ℝ) * leverageScore φ (fun _ => 1) i = 2) ∧
      (∃ μ : Fin 2 → ℝ,
        (∀ x, 0 ≤ μ x) ∧ (∑ x, μ x = 1) ∧ (gramMatrix φ μ).PosDef ∧
        (∀ x, leverageScore φ μ x ≤ 2) ∧ (∑ x, μ x * leverageScore φ μ x = 2)) := by
  intro φ
  have hG : gramMatrix φ (fun _ => 1) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gramMatrix_apply, φ, Fin.sum_univ_two]
  have hspan : ∀ v : Fin 2 → ℝ, (∀ x, φ x ⬝ᵥ v = 0) → v = 0 := fun v hv => by
    ext i
    simpa [φ, dotProduct_single] using hv i
  refine ⟨hG, fun i => ?_, ?_, ?_⟩
  · simp [leverageScore, hG, φ]
  · simpa [Fintype.card_fin] using sum_mul_leverageScore_eq_card (φ := φ) (μ := fun _ => 1)
      (by rw [hG, det_one]; exact isUnit_one)
  · simpa using exists_johnProb_leverageScore_le (by omega : 0 < 2) φ hspan

/-- Polymorphic `leverageScore_convexComb_le` exercised over `ι = Bool` with non-uniform weights
`μ = (3, 1)` mixed with uniform `ν₀ = (1, 1)` at `ε = 1 / 2`: at `x = false`, the leverage score
strictly increases from `1 / 3` to `1 / 2` (violating an unscaled bound) while staying below
`(1 - 1 / 2)⁻¹ * (1 / 3) = 2 / 3`. -/
example :
    let φ : Bool → Bool → ℝ := fun b => Pi.single b 1
    let μ : Bool → ℝ := fun b => if b then 1 else 3
    let με := (1 - (1 / 2 : ℝ)) • μ + (1 / 2 : ℝ) • (fun _ => 1)
    leverageScore φ μ false = 1 / 3 ∧
      leverageScore φ με false = 1 / 2 ∧
      (gramMatrix φ με).PosDef ∧
      leverageScore φ με false ≤ (1 - (1 / 2 : ℝ))⁻¹ * leverageScore φ μ false := by
  intro φ μ με
  have hdiag (w : Bool → ℝ) : gramMatrix φ w = diagonal w := by
    ext i j
    cases i <;> cases j <;> simp [gramMatrix_apply, φ]
  have hlev (w : Bool → ℝ) (hw : ∀ b, w b ≠ 0) : leverageScore φ w false = (w false)⁻¹ := by
    have hinv : (diagonal w)⁻¹ = diagonal (fun b => (w b)⁻¹) :=
      Matrix.inv_eq_right_inv <| by
        rw [diagonal_mul_diagonal]
        ext i j
        cases i <;> cases j <;> simp [hw]
    simp [leverageScore, hdiag, hinv, φ]
  have hG : (gramMatrix φ μ).PosDef :=
    gramMatrix_posDef_of_spanning φ (fun b => by cases b <;> norm_num [μ]) fun v hv =>
      funext fun b => by simpa [φ, dotProduct_single] using hv b
  have hμ_val : leverageScore φ μ false = 1 / 3 := by
    rw [hlev μ (fun b => by cases b <;> norm_num [μ])]
    norm_num [μ]
  have hμε_val : leverageScore φ με false = 1 / 2 := by
    rw [hlev με (fun b => by cases b <;> norm_num [με, μ])]
    norm_num [με, μ]
  exact ⟨hμ_val, hμε_val,
    leverageScore_convexComb_le φ (fun _ => zero_le_one) hG (by norm_num) (by norm_num) false⟩

end CslibFrontierTests.JohnEllipsoid
