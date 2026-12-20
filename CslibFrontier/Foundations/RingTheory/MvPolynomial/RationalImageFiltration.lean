/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.RingTheory.MvPolynomial.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.TotalDegreeDimension
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Degree filtration of a rationally parametrized affine image

Suppose the numerators and their common denominator have degree at most d. The Nth power
of the denominator clears every expression of degree at most N, leaving a numerator of
degree at most dN. Counting the numerators bounds the Hilbert function independently of
the number of output coordinates.

## Main results

* `Cslib.ForMathlib.MvPolynomial.finrank_rational_image_le_choose` bounds the dimension by a
  monomial count.
-/

public section

namespace Cslib.ForMathlib.MvPolynomial

open _root_.MvPolynomial Module Finset

variable {k K σ I : Type*} [CommSemiring k] [CommSemiring K] [Algebra k K]

/-- Clearing a common denominator to a uniform order preserves the linear growth of
the numerator degree under rational substitution. -/
private theorem exists_cleared_substitution (φ : MvPolynomial σ k →ₐ[k] K)
    (Y : I → MvPolynomial σ k) (δ : MvPolynomial σ k) (x : I → K)
    (hx : ∀ i, φ (Y i) = φ δ * x i) {d N : ℕ}
    (hδ : δ.totalDegree ≤ d) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (P : MvPolynomial I k) (hP : P.totalDegree ≤ N) :
    ∃ Q : MvPolynomial σ k, Q.totalDegree ≤ N * d ∧ φ Q = φ δ ^ N * aeval x P := by
  classical
  let H (r : ℕ) := homogeneousComponent r P
  let B (r : ℕ) := δ ^ (N - r) * aeval Y (H r)
  refine ⟨∑ r ∈ range (P.totalDegree + 1), B r, totalDegree_finsetSum_le ?_, ?_⟩
  · intro r hr
    have hrN : r ≤ N := (Nat.le_of_lt_succ (mem_range.mp hr)).trans hP
    have hhd := (homogeneousComponent_isHomogeneous r P).totalDegree_le
    calc
      (B r).totalDegree ≤ (δ ^ (N - r)).totalDegree + (aeval Y (H r)).totalDegree :=
        totalDegree_mul ..
      _ ≤ (N - r) * d + r * d := Nat.add_le_add
        ((totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hδ))
        ((totalDegree_aeval_le_mul hY _).trans (Nat.mul_le_mul_right _ hhd))
      _ = N * d := by rw [← Nat.add_mul, Nat.sub_add_cancel hrN]
  · have hsum : ∑ r ∈ range (P.totalDegree + 1), H r = P := sum_homogeneousComponent P
    have hh (r : ℕ) : aeval (fun i => φ δ * x i) (H r) = φ δ ^ r * aeval x (H r) := by
      have h := ((homogeneousComponent_isHomogeneous r P).map (algebraMap k K)).eval_smul (φ δ) x
      change eval₂ (algebraMap k K) (φ δ • x) (homogeneousComponent r P) =
        φ δ ^ r * eval₂ (algebraMap k K) x (homogeneousComponent r P)
      simpa only [eval_map, coe_eval₂Hom] using h
    rw [map_sum]
    conv_rhs => rw [← hsum, map_sum, mul_sum]
    apply sum_congr rfl
    intro r hr
    have hrN := (Nat.le_of_lt_succ (mem_range.mp hr)).trans hP
    rw [show B r = _ from rfl, map_mul, map_pow, comp_aeval_apply, funext hx, hh,
      ← mul_assoc, ← pow_add, Nat.sub_add_cancel hrN]

/-- The degree-N coordinate filtration of a rational image in h parameters has
dimension at most the number of monomials of degree at most dN in h variables. -/
theorem finrank_rational_image_le_choose [StrongRankCondition k] [IsLeftCancelMulZero K]
    [Finite σ] (φ : MvPolynomial σ k →ₐ[k] K)
    (Y : I → MvPolynomial σ k) (δ : MvPolynomial σ k) (x : I → K)
    (hx : ∀ i, φ (Y i) = φ δ * x i) (hne : φ δ ≠ 0) {d : ℕ}
    (hδ : δ.totalDegree ≤ d) (hY : ∀ i, (Y i).totalDegree ≤ d) (N : ℕ) :
    finrank k ((restrictTotalDegree I k N).map (aeval x).toLinearMap) ≤
      (N * d + Nat.card σ).choose (Nat.card σ) := by
  let W := (restrictTotalDegree I k N).map (aeval x).toLinearMap
  let μ := LinearMap.mulLeft k ((φ δ) ^ N)
  have hm : Function.Injective μ := mul_right_injective₀ (pow_ne_zero N hne)
  have hle : W.map μ ≤ (restrictTotalDegree σ k (N * d)).map φ.toLinearMap := by
    rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    obtain ⟨Q, hQ, he⟩ := exists_cleared_substitution φ Y δ x hx hδ hY P
      ((mem_restrictTotalDegree _ _ _).mp hP)
    exact ⟨Q, (mem_restrictTotalDegree _ _ _).mpr hQ, he⟩
  calc
    finrank k W = finrank k (W.map μ) := (Submodule.equivMapOfInjective μ hm W).finrank_eq
    _ ≤ finrank k ((restrictTotalDegree σ k (N * d)).map φ.toLinearMap) :=
      Submodule.finrank_mono hle
    _ ≤ finrank k (restrictTotalDegree σ k (N * d)) := Submodule.finrank_map_le ..
    _ = _ := by
      let := Fintype.ofFinite σ
      rw [finrank_restrictTotalDegree, Nat.card_eq_fintype_card]

end Cslib.ForMathlib.MvPolynomial
