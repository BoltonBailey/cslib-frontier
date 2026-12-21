/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Communication.Conical.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Grothendieck
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Finite sign rounding for conical lifting

We use `Cslib.ForMathlib.Matrix.grothendieck_inequality` and finite-dimensional separation to place
half the matrix of inner products in the convex hull of sign products. The resulting
finite distribution works simultaneously for every pair of functions.
-/

public section

open Finset
open Cslib.ForMathlib.Matrix (grothendieck_inequality inftyToOneNorm inftyToOneNorm_le_iff
  inftyToOneNorm_nonneg krivineConstant krivineConstant_eq)
open scoped BigOperators RealInnerProductSpace

namespace Cslib.Communication.Conical

private theorem krivineConstant_le_two : krivineConstant ≤ 2 := by
  rw [krivineConstant_eq]
  have h : (2 : ℝ) ^ 5 ≤ (1 + √2) ^ 4 := by
    have hs : 7 / 5 ≤ √(2 : ℝ) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    exact le_trans (by norm_num : (2 : ℝ) ^ 5 ≤ (1 + 7 / 5) ^ 4)
      (pow_le_pow_left₀ (by norm_num) (by linarith) 4)
  have ht := Real.log_le_log (by norm_num) h
  rw [Real.log_pow, Real.log_pow] at ht
  norm_num at ht
  apply (div_le_iff₀ (by linarith [Real.log_two_gt_d9])).mpr
  linarith [Real.log_two_gt_d9, Real.pi_lt_d2]

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]

-- Embed functions with the uniform inner product in Euclidean space.
private theorem vector_bound (u : I → X → ℝ) (v : J → X → ℝ)
    (hu : ∀ i, (𝔼 x, u i x ^ 2) ≤ 1) (hv : ∀ j, (𝔼 x, v j x ^ 2) ≤ 1)
    (A : Matrix I J ℝ) :
    ∑ i, ∑ j, A i j * ((𝔼 x, u i x * v j x) / 2) ≤ inftyToOneNorm A := by
  let e : (X → ℝ) → EuclideanSpace ℝ X :=
    fun f => WithLp.toLp 2 fun x => f x / √(Fintype.card X : ℝ)
  have he (f g : X → ℝ) : ⟪e f, e g⟫ = 𝔼 x, f x * g x := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Fintype.expect_eq_sum_div_card, Finset.sum_div]
    simp only [dotProduct, e, star_trivial, div_mul_div_comm,
      Real.mul_self_sqrt (Nat.cast_nonneg _), mul_comm]
  have hn (f : X → ℝ) (h : (𝔼 x, f x ^ 2) ≤ 1) : ‖e f‖ ≤ 1 := by
    have hh := he f f
    rw [real_inner_self_eq_norm_sq] at hh
    simp only [sq] at h
    nlinarith
  have hb := (grothendieck_inequality A (e ∘ u) (e ∘ v)
    (fun i => hn _ (hu i)) (fun j => hn _ (hv j))).trans
    (mul_le_mul_of_nonneg_right krivineConstant_le_two (inftyToOneNorm_nonneg A))
  simp only [Function.comp_apply, he] at hb
  simp only [← mul_div_assoc, ← Finset.sum_div]
  linarith [le_abs_self (∑ i, ∑ j, A i j * (𝔼 x, u i x * v j x))]

-- A strict separator would be a matrix violating the bilinear bound.
private theorem sign_hull (M : I × J → ℝ)
    (h : ∀ A : Matrix I J ℝ, ∑ i, ∑ j, A i j * M (i, j) ≤ inftyToOneNorm A) :
    M ∈ convexHull ℝ (Set.range fun p : (I → Bool) × (J → Bool) =>
      fun q : I × J => sign (p.1 q.1) * sign (p.2 q.2)) := by
  classical
  by_contra hM
  obtain ⟨l, c, hl, hc⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((Set.finite_range _).isClosed_convexHull ℝ) hM
  let A : Matrix I J ℝ := Matrix.of fun i j => l (Pi.single (i, j) 1)
  have hA (z : I × J → ℝ) : l z = ∑ i, ∑ j, A i j * z (i, j) := by
    have hz : (∑ q, z q • (Pi.single q 1 : I × J → ℝ)) = z := by
      ext q
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      l z = l (∑ q, z q • (Pi.single q 1 : I × J → ℝ)) := congrArg l hz.symm
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, Fintype.sum_prod_type, A,
        Matrix.of_apply, mul_comm]
  have hs (s : I → Bool) (t : J → Bool) :
      ∑ i, ∑ j, A i j * sign (s i) * sign (t j) ≤ c := by
    have ht := (hl _ (subset_convexHull ℝ _ (Set.mem_range_self (s, t)))).le
    rw [hA] at ht
    simpa only [mul_assoc] using ht
  apply not_le_of_gt hc
  rw [hA]
  refine (h A).trans ((inftyToOneNorm_le_iff A).mpr ?_)
  intro s t
  change |∑ i, ∑ j, A i j * sign (s i) * sign (t j)| ≤ c
  refine abs_le.mpr ⟨?_, hs s t⟩
  have hn : ∀ b, sign (!b) = -sign b := by
    intro b
    cases b <;> simp [sign]
  have ht := hs (fun i => !(s i)) t
  simp only [hn, mul_neg, neg_mul, Finset.sum_neg_distrib] at ht
  exact neg_le.mp ht

omit [Fintype I] [Fintype J] in
/-- Two finite lists of real functions of uniform second moment at most one admit
a common distribution of pairs of sign vectors. Each expected cross product equals
half the corresponding mean product of the original functions. -/
theorem sign_rounding [Finite I] [Finite J] (u : I → X → ℝ) (v : J → X → ℝ)
    (hu : ∀ i, (𝔼 x, u i x ^ 2) ≤ 1) (hv : ∀ j, (𝔼 x, v j x ^ 2) ≤ 1) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (a : Ω → I → ℝ) (b : Ω → J → ℝ),
      (∀ o, 0 ≤ w o) ∧ (∑ o, w o) = 1 ∧ (∀ o i, a o i = 1 ∨ a o i = -1) ∧
      (∀ o j, b o j = 1 ∨ b o j = -1) ∧
      ∀ i j, 2 * (∑ o, w o * (a o i * b o j)) = 𝔼 x, u i x * v j x := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite J
  let M : I × J → ℝ := fun q => (𝔼 x, u q.1 x * v q.2 x) / 2
  obtain ⟨Ω, _, w, z, hw, hw₁, hz, he⟩ :=
    mem_convexHull_iff_exists_fintype.mp (sign_hull M (vector_bound u v hu hv))
  choose p hp using hz
  have hs (b : Bool) : sign b = 1 ∨ sign b = -1 := by cases b <;> simp [sign]
  refine ⟨Ω, inferInstance, w, fun o i => sign ((p o).1 i), fun o j => sign ((p o).2 j),
    hw, hw₁, fun _ _ => hs _, fun _ _ => hs _, ?_⟩
  intro i j
  have he' := congrFun he (i, j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hp, M] at he'
  linarith

end Cslib.Communication.Conical
