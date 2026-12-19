/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.SecondQuantization.PolynomialApprox
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bosonic Kraus Polynomial Approximation and Condensate Sandwiching

This module develops intermediate Kraus-operator approximation and condensate-sandwiching
machinery for the second-quantization compressed-oracle engine (`#18368`, Slice 1), formalizing
steps after Section 10, Lemma 10.3, and Theorem 10.1 (`cor:sandwiching`) of
[Bostanci, Haferkamp, Nirkhe, and Zhandry][BostanciHaferkampNirkheZhandry2026]: the square-root
Taylor polynomial `tSqrtPoly`, the bosonic momentum-basis Kraus operators `e_x(G̃_y^2)`, and the
operator-level condensate sandwiching bound `normBound_prod_krausOp_sub_sandwiched`.

## Main definitions

* `Cslib.Quantum.CompressedOracle.SecondQuantization.sqrtCoeff`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.tSqrtPoly`: Catalan convolution coefficients
  and truncated polynomial approximation to `√(1 - z / 2)`.
* `Cslib.Quantum.CompressedOracle.SecondQuantization.krausEigFn`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.krausOp`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.sandwichedKrausOp`: eigenvalue functions
  `e_0, e_1`, momentum-basis Kraus operators `e_x(G̃_y^2)`, and `(R, r)`-sandwiched operators
  `Con_r e_x(Con_R G̃_y^2 Con_R) Con_r`.
* `Cslib.Quantum.CompressedOracle.SecondQuantization.sandwichInnerRad`,
  `Cslib.Quantum.CompressedOracle.SecondQuantization.sandwichOuterRad`: explicit inner and outer
  condensate radii for `normBound_prod_krausOp_sub_sandwiched`.

## Main results

* `Cslib.Quantum.CompressedOracle.SecondQuantization.abs_tSqrtPoly_sub_sqrt_le`: uniform
  exponential accuracy `2^{-(d+1)}` of `tSqrtPoly d` on `[0, 1]`.
* `Cslib.Quantum.CompressedOracle.SecondQuantization.normBound_prod_krausOp_sub_sandwiched`:
  intermediate step (after [BostanciHaferkampNirkheZhandry2026], Theorem 10.1) establishing
  operator-level condensate sandwiching for arbitrary products of Kraus operators on `Con_0`.

## References

* [J. Bostanci, J. Haferkamp, C. Nirkhe, and M. Zhandry, *Separating QMA from QCMA with a
  Classical Oracle*][BostanciHaferkampNirkheZhandry2026], Section 10
-/

public section

namespace Cslib.Quantum.CompressedOracle.SecondQuantization

open Matrix Finset Polynomial Cslib.Quantum Cslib.Quantum.CompressedOracle Cslib.Probability
open Cslib.ForMathlib.Matrix (continuousOn_spectrum_matrix)
open scoped BigOperators ComplexOrder

/-! ### Square-root Taylor polynomial and Kraus eigenvalue approximations -/

section SqrtAndKrausPoly

/-- Catalan-type Taylor coefficients `c_k` of `1 - √(1 - t) = ∑_{k ≥ 1} c_k t^k`, defined by the
convolution recursion `c_0 = 0`, `c_1 = 1 / 2`,
`c_{m + 2} = (1 / 2) ∑_{i=1}^{m+1} c_i c_{m+2-i}`. -/
noncomputable def sqrtCoeff : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 2
  | m + 2 =>
    (1 / 2 : ℝ) * ∑ i : Fin (m + 1), sqrtCoeff (i.val + 1) * sqrtCoeff (m + 1 - i.val)

private theorem sqrtCoeff_one : sqrtCoeff 1 = 1 / 2 := by simp [sqrtCoeff]

private theorem sqrtCoeff_add_two (m : ℕ) :
    sqrtCoeff (m + 2) =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 (m + 1), sqrtCoeff i * sqrtCoeff (m + 2 - i) := by
  rw [sqrtCoeff]
  congr 1
  refine Finset.sum_bij (fun (i : Fin (m + 1)) _ => i.val + 1) ?_ ?_ ?_ ?_
  · intro i _; rw [mem_Icc]; have := i.isLt; omega
  · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
  · intro k hk; rw [mem_Icc] at hk; exact ⟨⟨k - 1, by omega⟩, mem_univ _, by dsimp; omega⟩
  · intro i _; congr 2; have := i.isLt; omega

/-- All `sqrtCoeff m` are nonnegative. -/
theorem sqrtCoeff_nonneg (m : ℕ) : 0 ≤ sqrtCoeff m := by
  refine Nat.strongRecOn m fun n ih => ?_
  match n with
  | 0 => simp [sqrtCoeff]
  | 1 => rw [sqrtCoeff_one]; norm_num
  | k + 2 =>
    rw [sqrtCoeff_add_two]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi => by
      rw [mem_Icc] at hi
      exact mul_nonneg (ih i (by omega)) (ih (k + 2 - i) (by omega)))

private theorem sum_sqrtCoeff_le_one : ∀ d : ℕ, ∑ k ∈ Finset.Icc 1 d, sqrtCoeff k ≤ 1
  | 0 => by simp
  | 1 => by simp [sqrtCoeff_one]; norm_num
  | d + 2 => by
    have ih := sum_sqrtCoeff_le_one (d + 1)
    have hsplit : ∑ k ∈ Finset.Icc 1 (d + 2), sqrtCoeff k =
        1 / 2 + (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 (d + 2),
          ∑ i ∈ Finset.Icc 1 (k - 1), sqrtCoeff i * sqrtCoeff (k - i) := by
      have h1 : Finset.Icc 1 (d + 2) = insert 1 (Finset.Icc 2 (d + 2)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp), sqrtCoeff_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by rw [mem_Icc] at hk; omega⟩
      simpa using sqrtCoeff_add_two m
    rw [hsplit]
    have hconv : ∑ k ∈ Finset.Icc 2 (d + 2),
          ∑ i ∈ Finset.Icc 1 (k - 1), sqrtCoeff i * sqrtCoeff (k - i) ≤
        (∑ i ∈ Finset.Icc 1 (d + 1), sqrtCoeff i) * (∑ j ∈ Finset.Icc 1 (d + 1), sqrtCoeff j) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product',
        ← Finset.sum_sigma (Finset.Icc 2 (d + 2)) (fun k => Finset.Icc 1 (k - 1))
          (fun p => sqrtCoeff p.2 * sqrtCoeff (p.1 - p.2))]
      let f : (Σ _k : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
      have hinj : Set.InjOn f ((Finset.Icc 2 (d + 2)).sigma (fun k => Finset.Icc 1 (k - 1))) := by
        rintro ⟨k₁, i₁⟩ h1 ⟨k₂, i₂⟩ h2 heq
        simp only [Finset.mem_coe, Finset.mem_sigma, mem_Icc, f] at h1 h2 heq
        have hi : i₁ = i₂ := congrArg Prod.fst heq
        have hj : k₁ - i₁ = k₂ - i₂ := congrArg Prod.snd heq
        subst hi
        congr 1
        omega
      have hsub : ((Finset.Icc 2 (d + 2)).sigma (fun k => Finset.Icc 1 (k - 1))).image f ⊆
          Finset.Icc 1 (d + 1) ×ˢ Finset.Icc 1 (d + 1) := by
        refine Finset.image_subset_iff.mpr fun p hp => ?_
        rcases p with ⟨k, i⟩
        simp only [Finset.mem_sigma, mem_Icc, mem_product, f] at hp ⊢
        omega
      calc ∑ p ∈ (Finset.Icc 2 (d + 2)).sigma (fun k => Finset.Icc 1 (k - 1)),
              sqrtCoeff p.2 * sqrtCoeff (p.1 - p.2)
          = ∑ q ∈ ((Finset.Icc 2 (d + 2)).sigma (fun k => Finset.Icc 1 (k - 1))).image f,
              sqrtCoeff q.1 * sqrtCoeff q.2 := by
            rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
        _ ≤ ∑ q ∈ Finset.Icc 1 (d + 1) ×ˢ Finset.Icc 1 (d + 1), sqrtCoeff q.1 * sqrtCoeff q.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun _ _ _ => mul_nonneg (sqrtCoeff_nonneg _) (sqrtCoeff_nonneg _))
    have hsq : (∑ i ∈ Finset.Icc 1 (d + 1), sqrtCoeff i) *
        (∑ j ∈ Finset.Icc 1 (d + 1), sqrtCoeff j) ≤ 1 := by
      have hnn : 0 ≤ ∑ i ∈ Finset.Icc 1 (d + 1), sqrtCoeff i :=
        Finset.sum_nonneg fun _ _ => sqrtCoeff_nonneg _
      nlinarith
    linarith

/-- Each binomial series coefficient of `1 - √(1 - u)` is bounded by `1`. -/
theorem sqrtCoeff_le_one (k : ℕ) : sqrtCoeff k ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [sqrtCoeff]
  · exact (Finset.single_le_sum (f := sqrtCoeff) (fun j _ => sqrtCoeff_nonneg j)
      (mem_Icc.mpr ⟨hk, le_rfl⟩)).trans (sum_sqrtCoeff_le_one k)

/-- Truncated degree-`d` polynomial approximation `1 - ∑_{k=1}^d c_k (z / 2)^k` to `√(1 - z / 2)`
([BostanciHaferkampNirkheZhandry2026], Eq. (3577)). -/
@[expose] noncomputable def tSqrtPoly (d : ℕ) : ℝ[X] :=
  1 - ∑ k ∈ Finset.Icc 1 d, C (sqrtCoeff k * (2 : ℝ)⁻¹ ^ k) * X ^ k

private theorem natDegree_tSqrtPoly_le (d : ℕ) : (tSqrtPoly d).natDegree ≤ d := by
  unfold tSqrtPoly
  compute_degree!
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k ≤ d := (mem_Icc.mp hk).2
  compute_degree!

private theorem tSqrtPoly_sq_sub_eq {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    (1 - ∑ k ∈ Finset.Icc 1 d, sqrtCoeff k * t ^ k) ^ 2 - (1 - t) =
      ∑ p ∈ (Finset.Icc 1 d ×ˢ Finset.Icc 1 d).filter (fun p => d < p.1 + p.2),
        sqrtCoeff p.1 * sqrtCoeff p.2 * t ^ (p.1 + p.2) := by
  set S : ℝ := ∑ k ∈ Finset.Icc 1 d, sqrtCoeff k * t ^ k
  have hS2 : S ^ 2 = ∑ p ∈ Finset.Icc 1 d ×ˢ Finset.Icc 1 d,
      sqrtCoeff p.1 * sqrtCoeff p.2 * t ^ (p.1 + p.2) := by
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ => by rw [pow_add]; ring
  have hlow : ∑ p ∈ (Finset.Icc 1 d ×ˢ Finset.Icc 1 d).filter (fun p => p.1 + p.2 ≤ d),
      sqrtCoeff p.1 * sqrtCoeff p.2 * t ^ (p.1 + p.2) = 2 * S - t := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.Icc 1 d ×ˢ Finset.Icc 1 d).filter (fun p => p.1 + p.2 ≤ d))
      (t := Finset.Icc 2 d) (g := fun p : ℕ × ℕ => p.1 + p.2)
      (f := fun p : ℕ × ℕ => sqrtCoeff p.1 * sqrtCoeff p.2 * t ^ (p.1 + p.2))
      (fun p hp => by
        simp only [mem_filter, mem_product, mem_Icc] at hp ⊢
        omega)
    rw [← hfib]
    have hslice (k : ℕ) (hk : k ∈ Finset.Icc 2 d) :
        ∑ p ∈ ((Finset.Icc 1 d ×ˢ Finset.Icc 1 d).filter (fun p => p.1 + p.2 ≤ d)).filter
            (fun p => p.1 + p.2 = k),
          sqrtCoeff p.1 * sqrtCoeff p.2 * t ^ (p.1 + p.2) =
        2 * sqrtCoeff k * t ^ k := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by rw [mem_Icc] at hk; omega⟩
      have hbij :
          ∑ p ∈ ((Finset.Icc 1 d ×ˢ Finset.Icc 1 d).filter (fun p => p.1 + p.2 ≤ d)).filter
              (fun p => p.1 + p.2 = m + 2),
            sqrtCoeff p.1 * sqrtCoeff p.2 * t ^ (p.1 + p.2) =
          ∑ i ∈ Finset.Icc 1 (m + 1), sqrtCoeff i * sqrtCoeff (m + 2 - i) * t ^ (m + 2) := by
        refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [mem_filter, mem_product, mem_Icc] at hp ⊢
          omega
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [mem_filter] at hp₁ hp₂
          exact Prod.ext h (by omega)
        · intro i hi
          rw [mem_Icc] at hi hk
          exact ⟨(i, m + 2 - i), by simp only [mem_filter, mem_product, mem_Icc]; omega, rfl⟩
        · intro p hp
          simp only [mem_filter] at hp
          rw [hp.2, show p.2 = m + 2 - p.1 by omega]
      rw [hbij, ← Finset.sum_mul, sqrtCoeff_add_two]
      ring
    rw [Finset.sum_congr rfl hslice]
    have h1 : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    have hS_split : S = sqrtCoeff 1 * t ^ 1 + ∑ k ∈ Finset.Icc 2 d, sqrtCoeff k * t ^ k := by
      simp only [S]
      rw [h1, Finset.sum_insert (by simp)]
    rw [hS_split]
    simp only [sqrtCoeff_one, pow_one, mul_add, Finset.mul_sum]
    have hsum_eq : ∑ k ∈ Finset.Icc 2 d, 2 * sqrtCoeff k * t ^ k =
        ∑ k ∈ Finset.Icc 2 d, 2 * (sqrtCoeff k * t ^ k) :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum_eq]
    ring
  have hpart := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 d ×ˢ Finset.Icc 1 d)
    (fun p : ℕ × ℕ => p.1 + p.2 ≤ d)
    (fun p : ℕ × ℕ => sqrtCoeff p.1 * sqrtCoeff p.2 * t ^ (p.1 + p.2))
  have hnot : (Finset.Icc 1 d ×ˢ Finset.Icc 1 d).filter (fun p => ¬p.1 + p.2 ≤ d) =
      (Finset.Icc 1 d ×ˢ Finset.Icc 1 d).filter (fun p => d < p.1 + p.2) := by
    ext p
    simp only [mem_filter, not_le]
  rw [hnot, hlow] at hpart
  linarith [show (1 - S) ^ 2 - (1 - t) = S ^ 2 - (2 * S - t) by ring]

/-- Error bound for `tSqrtPoly d` on `[0, 1]`:
`|(tSqrtPoly d).eval z - √(1 - z / 2)| ≤ 2^{-(d + 1)}`. -/
theorem abs_tSqrtPoly_sub_sqrt_le (d : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    |(tSqrtPoly d).eval z - Real.sqrt (1 - z / 2)| ≤ (2 : ℝ)⁻¹ ^ (d + 1) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hev : (tSqrtPoly 0).eval z = 1 := by simp [tSqrtPoly]
    rw [hev, zero_add, pow_one]
    have hge : 1 / 2 ≤ Real.sqrt (1 - z / 2) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
    have hle : Real.sqrt (1 - z / 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    rw [abs_of_nonneg (by linarith)]
    linarith
  · set t : ℝ := z / 2
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 / 2 := by simp only [t]; linarith
    set S : ℝ := ∑ k ∈ Finset.Icc 1 d, sqrtCoeff k * t ^ k
    have heval : (tSqrtPoly d).eval z = 1 - S := by
      rw [tSqrtPoly, ← Polynomial.coe_evalRingHom]
      simp only [map_sub, map_one, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
        Polynomial.eval_C, Polynomial.eval_X, S, t]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc, ← mul_pow, div_eq_inv_mul]
    rw [heval]
    have hS_le : S ≤ 1 / 2 := by
      calc S ≤ ∑ k ∈ Finset.Icc 1 d, sqrtCoeff k * (1 / 2 : ℝ) :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ ht0 ht1 k).trans
                (pow_le_of_le_one (by norm_num) (by norm_num)
                  (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hk).1)))
              (sqrtCoeff_nonneg k)
        _ = (∑ k ∈ Finset.Icc 1 d, sqrtCoeff k) * (1 / 2) := (Finset.sum_mul ..).symm
        _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right (sum_sqrtCoeff_le_one d) (by norm_num)
        _ = 1 / 2 := one_mul _
    have hsq_diff := tSqrtPoly_sq_sub_eq hd t
    have hdiff_nn : 0 ≤ (1 - S) ^ 2 - (1 - t) := by
      rw [hsq_diff]
      exact Finset.sum_nonneg fun p _ =>
        mul_nonneg (mul_nonneg (sqrtCoeff_nonneg _) (sqrtCoeff_nonneg _)) (pow_nonneg ht0 _)
    have hdiff_le : (1 - S) ^ 2 - (1 - t) ≤ (2 : ℝ)⁻¹ ^ (d + 1) := by
      rw [hsq_diff]
      calc ∑ p ∈ (Finset.Icc 1 d ×ˢ Finset.Icc 1 d).filter (fun p => d < p.1 + p.2),
              sqrtCoeff p.1 * sqrtCoeff p.2 * t ^ (p.1 + p.2)
          ≤ ∑ p ∈ (Finset.Icc 1 d ×ˢ Finset.Icc 1 d).filter (fun p => d < p.1 + p.2),
              sqrtCoeff p.1 * sqrtCoeff p.2 * (2 : ℝ)⁻¹ ^ (d + 1) := by
            refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (sqrtCoeff_nonneg _) (sqrtCoeff_nonneg _))
            have hgt : d + 1 ≤ p.1 + p.2 := (mem_filter.mp hp).2
            exact (pow_le_pow_left₀ ht0 ht1 _).trans
              (by rw [one_div]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hgt)
        _ ≤ ∑ p ∈ Finset.Icc 1 d ×ˢ Finset.Icc 1 d,
              sqrtCoeff p.1 * sqrtCoeff p.2 * (2 : ℝ)⁻¹ ^ (d + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => mul_nonneg (mul_nonneg (sqrtCoeff_nonneg _) (sqrtCoeff_nonneg _))
                (by positivity))
        _ = (∑ i ∈ Finset.Icc 1 d, sqrtCoeff i) * (∑ j ∈ Finset.Icc 1 d, sqrtCoeff j) *
              (2 : ℝ)⁻¹ ^ (d + 1) := by
            rw [← Finset.sum_mul, Finset.sum_mul_sum, ← Finset.sum_product']
        _ ≤ 1 * 1 * (2 : ℝ)⁻¹ ^ (d + 1) := by
            have hnn : 0 ≤ ∑ i ∈ Finset.Icc 1 d, sqrtCoeff i :=
              Finset.sum_nonneg fun _ _ => sqrtCoeff_nonneg _
            gcongr <;> exact sum_sqrtCoeff_le_one d
        _ = (2 : ℝ)⁻¹ ^ (d + 1) := by ring
    have hsqrt_ge : 1 / 2 ≤ Real.sqrt (1 - t) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      norm_num
      linarith
    have hsum_ge : 1 ≤ (1 - S) + Real.sqrt (1 - t) := by linarith
    have hprod_eq : ((1 - S) - Real.sqrt (1 - t)) * ((1 - S) + Real.sqrt (1 - t)) =
        (1 - S) ^ 2 - (1 - t) := by
      have hsq := Real.sq_sqrt (show 0 ≤ 1 - t by linarith)
      nlinarith
    have hge0 : 0 ≤ (1 - S) - Real.sqrt (1 - t) := by nlinarith
    rw [abs_of_nonneg hge0]
    nlinarith

private noncomputable def krausPoly (d'' : ℕ) : Bool → ℝ[X]
  | false => 1 - X ^ 2
  | true => C (Real.sqrt 2) * X * (tSqrtPoly d'').comp (X ^ 2)

private theorem natDegree_krausPoly_le (d'' : ℕ) (b : Bool) :
    (krausPoly d'' b).natDegree ≤ 2 * d'' + 2 := by
  cases b with
  | false =>
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  | true =>
    refine (Polynomial.natDegree_mul_le).trans ?_
    have h1 : (C (Real.sqrt 2) * (X : ℝ[X])).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have h2 : ((tSqrtPoly d'').comp ((X : ℝ[X]) ^ 2)).natDegree ≤ 2 * d'' :=
      (Polynomial.natDegree_comp_le).trans
        (by
          have := Nat.mul_le_mul (natDegree_tSqrtPoly_le d'')
            (Polynomial.natDegree_X_pow_le (R := ℝ) 2)
          omega)
    omega

private theorem polyL1Norm_krausPoly_le_two (d'' : ℕ) (b : Bool) :
    polyL1Norm (krausPoly d'' b) ≤ 2 := by
  cases b with
  | false =>
    calc polyL1Norm ((1 : ℝ[X]) - X ^ 2)
        ≤ polyL1Norm (1 : ℝ[X]) + polyL1Norm (X ^ 2 : ℝ[X]) := polyL1Norm_sub_le _ _
      _ = 2 := by
          have h1 : polyL1Norm (1 : ℝ[X]) = 1 := by simp [polyL1Norm]
          have h2 : polyL1Norm (X ^ 2 : ℝ[X]) = 1 := by
            rw [polyL1Norm, Polynomial.natDegree_X_pow, Finset.sum_eq_single 2]
            · simp
            · intro j _ hj; simp [Polynomial.coeff_X_pow, hj]
            · simp
          linarith
  | true =>
    have hsum_comp : ∀ (s : Finset ℕ) (f : ℕ → ℝ[X]) (q : ℝ[X]),
        (∑ k ∈ s, f k).comp q = ∑ k ∈ s, (f k).comp q := by
      intro s f q
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_comp, ih]
    have hcomp : (tSqrtPoly d'').comp ((X : ℝ[X]) ^ 2) =
        1 - ∑ k ∈ Finset.Icc 1 d'', C (sqrtCoeff k * (2 : ℝ)⁻¹ ^ k) * X ^ (2 * k) := by
      rw [tSqrtPoly, Polynomial.sub_comp, Polynomial.one_comp, hsum_comp]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, ← pow_mul]
    have hL1_tsqrt : polyL1Norm ((tSqrtPoly d'').comp ((X : ℝ[X]) ^ 2)) ≤ 11 / 8 := by
      rw [hcomp]
      have hsum_le : polyL1Norm (∑ k ∈ Finset.Icc 1 d'',
          C (sqrtCoeff k * (2 : ℝ)⁻¹ ^ k) * (X : ℝ[X]) ^ (2 * k)) ≤ 3 / 8 := by
        calc polyL1Norm _
            ≤ ∑ k ∈ Finset.Icc 1 d'',
                polyL1Norm (C (sqrtCoeff k * (2 : ℝ)⁻¹ ^ k) * (X : ℝ[X]) ^ (2 * k)) :=
              polyL1Norm_sum_le _ _
          _ = ∑ k ∈ Finset.Icc 1 d'', sqrtCoeff k * (2 : ℝ)⁻¹ ^ k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [polyL1Norm_C_mul, abs_of_nonneg (mul_nonneg (sqrtCoeff_nonneg k) (by positivity))]
              have hXp : polyL1Norm ((X : ℝ[X]) ^ (2 * k)) = 1 := by
                rw [polyL1Norm, Polynomial.natDegree_X_pow, Finset.sum_eq_single (2 * k)]
                · simp
                · intro j _ hj; simp [Polynomial.coeff_X_pow, hj]
                · simp
              rw [hXp, mul_one]
          _ ≤ 3 / 8 := by
              rcases eq_or_ne d'' 0 with rfl | hd''
              · norm_num
              · have h1 : Finset.Icc 1 d'' = insert 1 (Finset.Icc 2 d'') := by
                  ext k; simp only [mem_Icc, mem_insert]; omega
                rw [h1, Finset.sum_insert (by simp)]
                have htail : ∑ k ∈ Finset.Icc 2 d'', sqrtCoeff k * (2 : ℝ)⁻¹ ^ k ≤
                    (∑ k ∈ Finset.Icc 2 d'', sqrtCoeff k) * (1 / 4) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_
                    (sqrtCoeff_nonneg k)
                  calc (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 2 :=
                        pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_Icc.mp hk).1
                    _ = 1 / 4 := by norm_num
                have hrest : ∑ k ∈ Finset.Icc 2 d'', sqrtCoeff k ≤ 1 / 2 := by
                  have htot := sum_sqrtCoeff_le_one d''
                  rw [h1, Finset.sum_insert (by simp), sqrtCoeff_one] at htot
                  linarith
                rw [sqrtCoeff_one]
                norm_num at htail ⊢
                linarith
      calc polyL1Norm ((1 : ℝ[X]) - ∑ k ∈ Finset.Icc 1 d'',
              C (sqrtCoeff k * (2 : ℝ)⁻¹ ^ k) * (X : ℝ[X]) ^ (2 * k))
          ≤ polyL1Norm (1 : ℝ[X]) + polyL1Norm (∑ k ∈ Finset.Icc 1 d'',
              C (sqrtCoeff k * (2 : ℝ)⁻¹ ^ k) * (X : ℝ[X]) ^ (2 * k)) := polyL1Norm_sub_le _ _
        _ ≤ 1 + 3 / 8 := by
            have h1 : polyL1Norm (1 : ℝ[X]) = 1 := by simp [polyL1Norm]
            linarith
        _ = 11 / 8 := by norm_num
    rw [krausPoly, mul_assoc, polyL1Norm_C_mul, abs_of_nonneg (Real.sqrt_nonneg 2),
      polyL1Norm_X_mul]
    have hsqrt2 : Real.sqrt 2 ≤ 16 / 11 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    nlinarith [polyL1Norm_nonneg ((tSqrtPoly d'').comp ((X : ℝ[X]) ^ 2))]

/-- Kraus operator eigenvalue functions `e_0(γ) = 1 - exp(-κ γ)` (`false`) and
`e_1(γ) = √(exp(-κ γ) (2 - exp(-κ γ)))` (`true`) ([BostanciHaferkampNirkheZhandry2026],
Definition 10.3). -/
@[expose] noncomputable def krausEigFn (κ : ℝ) : Bool → ℝ → ℝ
  | false, γ => 1 - Real.exp (-κ * γ)
  | true, γ => Real.sqrt (Real.exp (-κ * γ) * (2 - Real.exp (-κ * γ)))

private theorem krausEigFn_nonneg {κ γ : ℝ} (hκ : 0 ≤ κ) (hγ : 0 ≤ γ) (b : Bool) :
    0 ≤ krausEigFn κ b γ := by
  cases b with
  | false =>
    simp only [krausEigFn]
    have : Real.exp (-κ * γ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  | true => exact Real.sqrt_nonneg _

/-- Unconditional upper bound `krausEigFn κ b γ ≤ 1` for all `κ, γ : ℝ` and `b : Bool`. -/
private theorem krausEigFn_le_one {κ γ : ℝ} (b : Bool) :
    krausEigFn κ b γ ≤ 1 := by
  cases b with
  | false =>
    simp only [krausEigFn]
    linarith [Real.exp_pos (-κ * γ)]
  | true =>
    simp only [krausEigFn]
    rw [Real.sqrt_le_one]
    have hsq := sq_nonneg (1 - Real.exp (-κ * γ))
    nlinarith

private theorem abs_krausPoly_sub_krausEigFn_le (d'' : ℕ) {κ γ : ℝ} (hκ : 0 ≤ κ) (hγ : 0 ≤ γ)
    (b : Bool) :
    |(krausPoly d'' b).eval (Real.exp (-κ * γ / 2)) - krausEigFn κ b γ| ≤ (2 : ℝ)⁻¹ ^ d'' := by
  cases b with
  | false =>
    have hsq : (Real.exp (-κ * γ / 2)) ^ 2 = Real.exp (-κ * γ) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    simp only [krausPoly, krausEigFn, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_pow,
      Polynomial.eval_X, hsq, sub_self, abs_zero]
    positivity
  | true =>
    set u := Real.exp (-κ * γ)
    have hu0 : 0 ≤ u := (Real.exp_pos _).le
    have hu1 : u ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hκ hγ])
    have hsq : (Real.exp (-κ * γ / 2)) ^ 2 = u := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    have he1 :
        krausEigFn κ true γ = Real.sqrt 2 * Real.exp (-κ * γ / 2) * Real.sqrt (1 - u / 2) := by
      simp only [krausEigFn, u]
      rw [show Real.exp (-κ * γ) * (2 - Real.exp (-κ * γ)) =
        2 * (Real.exp (-κ * γ / 2)) ^ 2 * (1 - Real.exp (-κ * γ) / 2) by rw [hsq]; ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (Real.exp_pos _).le]
    have hp1 : (krausPoly d'' true).eval (Real.exp (-κ * γ / 2)) =
        Real.sqrt 2 * Real.exp (-κ * γ / 2) * (tSqrtPoly d'').eval u := by
      simp only [krausPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_comp, Polynomial.eval_pow, hsq]
    rw [hp1, he1, ← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    have hle1 : Real.exp (-κ * γ / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    calc Real.sqrt 2 * Real.exp (-κ * γ / 2) * |(tSqrtPoly d'').eval u - Real.sqrt (1 - u / 2)|
        ≤ 2 * 1 * (2 : ℝ)⁻¹ ^ (d'' + 1) :=
          mul_le_mul (mul_le_mul hsqrt2 hle1 (Real.exp_pos _).le (by norm_num))
            (abs_tSqrtPoly_sub_sqrt_le d'' hu0 hu1) (abs_nonneg _) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ d'' := by rw [pow_succ']; ring

end SqrtAndKrausPoly

/-! ### Momentum-basis Kraus operators and product telescoping bounds -/

section KrausOperators

/-- Momentum-basis Kraus operator `e_x(G̃_y^2)` on `Sym (BitString n) ℓ`. -/
noncomputable def krausOp (n ℓ : ℕ) (κ : ℝ) (b : Bool) (y : BitString n) :
    Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
  cfc (krausEigFn κ b) (singleHop n ℓ y * singleHop n ℓ y)

/-- Condensate-sandwiched Kraus operator `Con_r · e_x(Con_R · G̃_y^2 · Con_R) · Con_r`. -/
@[expose] noncomputable def sandwichedKrausOp (n ℓ : ℕ) (κ : ℝ) (R r : ℕ) (b : Bool)
    (y : BitString n) : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
  conProj n ℓ r *
    cfc (krausEigFn κ b) (conProj n ℓ R * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ R) *
    conProj n ℓ r

private theorem singleHop_sq_eq_fockHadamard_conj_all (n ℓ : ℕ) (y : BitString n) :
    singleHop n ℓ y * singleHop n ℓ y =
      fockHadamard n ℓ * (diagonal fun s => (gammaWeight n ℓ s y : ℂ)) * fockHadamard n ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · have h0 : singleHop n 0 y = 0 := by simp [singleHop_eq_sum]
    have hg0 : (diagonal fun s : Sym (BitString n) 0 => (gammaWeight n 0 s y : ℂ)) = 0 := by
      ext s t
      simp [gammaWeight, diagonal_apply]
    rw [h0, hg0, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]
  · exact singleHop_sq_eq_fockHadamard_conj n ℓ hℓ y

/-- Exact scalar identity `G̃_0^2 = ℓ • 1` for all `ℓ : ℕ` (including `ℓ = 0`). -/
theorem singleHop_sq_zero_all (n ℓ : ℕ) :
    singleHop n ℓ 0 * singleHop n ℓ 0 = (ℓ : ℂ) • 1 := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [singleHop_eq_sum]
  · exact singleHop_sq_zero n ℓ hℓ

/-- Diagonalization of `krausOp` in the position basis via `fockHadamard`. -/
theorem krausOp_eq_conj_diagonal (n ℓ : ℕ) (κ : ℝ) (b : Bool) (y : BitString n) :
    krausOp n ℓ κ b y =
      fockHadamard n ℓ *
        diagonal (fun s : Sym (BitString n) ℓ => (krausEigFn κ b (gammaWeight n ℓ s y) : ℂ)) *
        fockHadamard n ℓ := by
  rw [krausOp, singleHop_sq_eq_fockHadamard_conj_all]
  exact cfc_conj_diagonal (fockHadamard_isHermitian n ℓ) (fockHadamard_mul_self n ℓ) _ _

private theorem listProd_fockHadamard_conj_diagonal (n ℓ : ℕ) :
    ∀ (k : ℕ) (f : Fin k → Sym (BitString n) ℓ → ℂ),
      (List.ofFn fun i : Fin k => fockHadamard n ℓ * diagonal (f i) * fockHadamard n ℓ).prod =
        fockHadamard n ℓ * diagonal (fun s => ∏ i : Fin k, f i s) * fockHadamard n ℓ
  | 0, _ => by simp [fockHadamard_mul_self]
  | k + 1, f => by
    rw [List.ofFn_succ, List.prod_cons,
      listProd_fockHadamard_conj_diagonal n ℓ k (fun i => f i.succ)]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (fockHadamard n ℓ) (fockHadamard n ℓ), fockHadamard_mul_self,
      Matrix.one_mul, ← Matrix.mul_assoc (diagonal _), diagonal_mul_diagonal]
    congr 2
    congr 1
    funext s
    exact (Fin.prod_univ_succ fun i => f i s).symm

private theorem normBound_krausOp (n ℓ : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (b : Bool) (y : BitString n) :
    NormBound (krausOp n ℓ κ b y) 1 := by
  refine normBound_cfc_of_abs_le (posSemidef_singleHop_sq n ℓ y).isHermitian zero_le_one fun i => ?_
  have heig := (posSemidef_singleHop_sq n ℓ y).eigenvalues_nonneg i
  rw [abs_of_nonneg (krausEigFn_nonneg hκ heig b)]
  exact krausEigFn_le_one b

private theorem normBound_sandwichedKrausOp (n ℓ : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (R r : ℕ) (b : Bool)
    (y : BitString n) : NormBound (sandwichedKrausOp n ℓ κ R r b y) 1 := by
  unfold sandwichedKrausOp
  have hpsd : (conProj n ℓ R * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ R).PosSemidef := by
    have h := (posSemidef_singleHop_sq n ℓ y).mul_mul_conjTranspose_same (conProj n ℓ R)
    rwa [(conProj_isHermitian n ℓ R).eq] at h
  have hmid : NormBound (cfc (krausEigFn κ b)
      (conProj n ℓ R * (singleHop n ℓ y * singleHop n ℓ y) * conProj n ℓ R)) 1 := by
    refine normBound_cfc_of_abs_le hpsd.isHermitian zero_le_one fun i => ?_
    have heig := hpsd.eigenvalues_nonneg i
    rw [abs_of_nonneg (krausEigFn_nonneg hκ heig b)]
    exact krausEigFn_le_one b
  simpa only [one_mul] using ((normBound_conProj n ℓ r).mul hmid).mul (normBound_conProj n ℓ r)

private theorem krausOp_zero (n ℓ : ℕ) (κ : ℝ) (b : Bool) :
    krausOp n ℓ κ b 0 = (krausEigFn κ b (ℓ : ℝ) : ℂ) • 1 := by
  rw [krausOp, singleHop_sq_zero_all]
  have h1 : (ℓ : ℂ) • (1 : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ) =
      algebraMap ℝ (Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ) (ℓ : ℝ) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext s t
    simp [Complex.real_smul]
  rw [h1, cfc_algebraMap, Algebra.algebraMap_eq_smul_one]
  ext s t
  simp [Complex.real_smul]

private theorem sandwichedKrausOp_zero_eq {n ℓ R r : ℕ} (h : r ≤ R) (κ : ℝ) (b : Bool) :
    sandwichedKrausOp n ℓ κ R r b 0 = conProj n ℓ r * krausOp n ℓ κ b 0 * conProj n ℓ r := by
  rw [sandwichedKrausOp, singleHop_sq_zero_all, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    conProj_mul_self, krausOp_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    conProj_mul_self]
  have hdiag : (ℓ : ℂ) • conProj n ℓ R =
      diagonal fun s : Sym (BitString n) ℓ =>
        ((if IsCondensate n ℓ R s then (ℓ : ℝ) else 0 : ℝ) : ℂ) := by
    ext s t
    simp only [conProj, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hdiag]
  have hcfc : cfc (krausEigFn κ b)
      (diagonal fun s : Sym (BitString n) ℓ =>
        ((if IsCondensate n ℓ R s then (ℓ : ℝ) else 0 : ℝ) : ℂ)) =
      diagonal fun s : Sym (BitString n) ℓ =>
        (krausEigFn κ b (if IsCondensate n ℓ R s then (ℓ : ℝ) else 0) : ℂ) := by
    simpa only [Matrix.one_mul, Matrix.mul_one] using
      cfc_conj_diagonal (Matrix.isHermitian_one (n := Sym (BitString n) ℓ) (α := ℂ))
        (Matrix.mul_one 1) (fun s => if IsCondensate n ℓ R s then (ℓ : ℝ) else 0) (krausEigFn κ b)
  rw [hcfc]
  ext s t
  simp only [conProj, mul_diagonal, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  by_cases hst : s = t
  · subst hst
    by_cases hs : IsCondensate n ℓ r s
    · have hsR : IsCondensate n ℓ R s := le_trans hs h
      simp [hs, hsR]
    · simp [hs]
  · simp [hst]

private theorem normBound_listProd_sub_of_step {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (l₁ l₂ : List (Matrix α α ℂ)) {δ : ℝ}, 0 ≤ δ →
      (hlen : l₁.length = l₂.length) →
      (∀ A ∈ l₁, NormBound A 1) →
      (∀ B ∈ l₂, NormBound B (1 + δ)) →
      (∀ i : Fin l₁.length, NormBound (l₁[i] - l₂[i.cast hlen]) δ) →
      NormBound (l₁.prod - l₂.prod) ((l₁.length : ℝ) * δ * (1 + δ) ^ l₁.length)
  | [], [], _, _, _, _, _, _ => by
    simp only [List.prod_nil, sub_self, List.length_nil, Nat.cast_zero, zero_mul]
    exact normBound_zero le_rfl
  | A :: l₁, B :: l₂, δ, hδ, hlen, h1, h2, hstep => by
    have hlen' : l₁.length = l₂.length := Nat.succ.inj hlen
    have hA : NormBound A 1 := h1 A (by simp)
    have hAB : NormBound (A - B) δ := hstep ⟨0, Nat.succ_pos _⟩
    have hl₂_prod : NormBound l₂.prod ((1 + δ) ^ l₁.length) := by
      clear hA hAB hstep h1 hlen
      have h2' : ∀ B ∈ l₂, NormBound B (1 + δ) := fun B hB => h2 B (List.mem_cons_of_mem _ hB)
      clear h2
      induction l₁ generalizing l₂ with
      | nil =>
        cases l₂ with
        | nil => intro φ; simp
        | cons _ _ => simp at hlen'
      | cons _ tl ih =>
        cases l₂ with
        | nil => simp at hlen'
        | cons b tl₂ =>
          rw [List.prod_cons, List.length_cons, pow_succ']
          exact (h2' b (List.mem_cons_self ..)).mul
            (ih tl₂ (Nat.succ.inj hlen') fun x hx => h2' x (List.mem_cons_of_mem _ hx))
    have hih := normBound_listProd_sub_of_step l₁ l₂ hδ hlen'
      (fun x hx => h1 x (by simp [hx]))
      (fun x hx => h2 x (by simp [hx]))
      (fun i => hstep ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hsplit : (A :: l₁).prod - (B :: l₂).prod =
        A * (l₁.prod - l₂.prod) + (A - B) * l₂.prod := by
      simp only [List.prod_cons, Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hsplit, List.length_cons]
    refine ((hA.mul hih).add (hAB.mul hl₂_prod)).mono ?_
    have hpow_le : (1 + δ) ^ l₁.length ≤ (1 + δ) ^ (l₁.length + 1) :=
      pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
    cast_nlinarith [mul_nonneg (Nat.cast_nonneg l₁.length) hδ]

private theorem normBound_listProd_contractions_sub {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (l₁ l₂ : List (Matrix α α ℂ)) {δ : ℝ}, 0 ≤ δ →
      (hlen : l₁.length = l₂.length) →
      (∀ A ∈ l₁, NormBound A 1) →
      (∀ B ∈ l₂, NormBound B 1) →
      (∀ i : Fin l₁.length, NormBound (l₁[i] - l₂[i.cast hlen]) δ) →
      NormBound (l₁.prod - l₂.prod) ((l₁.length : ℝ) * δ)
  | [], [], _, _, _, _, _, _ => by
    simp only [List.prod_nil, sub_self, List.length_nil, Nat.cast_zero, zero_mul]
    exact normBound_zero le_rfl
  | A :: l₁, B :: l₂, δ, hδ, hlen, h1, h2, hstep => by
    have hlen' : l₁.length = l₂.length := Nat.succ.inj hlen
    have hl₂_prod : NormBound l₂.prod 1 := by
      clear h1 hstep hlen hlen'
      have h2' : ∀ B ∈ l₂, NormBound B 1 := fun B hB => h2 B (List.mem_cons_of_mem _ hB)
      clear h2
      induction l₂ with
      | nil => intro φ; simp
      | cons x xs ih =>
        rw [List.prod_cons]
        simpa only [one_mul] using
          (h2' x (List.mem_cons_self ..)).mul
            (ih fun y hy => h2' y (List.mem_cons_of_mem _ hy))
    have hih := normBound_listProd_contractions_sub l₁ l₂ hδ hlen'
      (fun x hx => h1 x (by simp [hx]))
      (fun x hx => h2 x (by simp [hx]))
      (fun i => hstep ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hsplit : (A :: l₁).prod - (B :: l₂).prod =
        A * (l₁.prod - l₂.prod) + (A - B) * l₂.prod := by
      simp only [List.prod_cons, Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hsplit, List.length_cons]
    refine (((h1 A (by simp)).mul hih).add ((hstep ⟨0, Nat.succ_pos _⟩).mul hl₂_prod)).mono ?_
    cast_linarith

end KrausOperators

/-! ### Multivariate Kraus containment (Lemma 10.3) and sandwiching (Theorem 10.1) -/

section CondensateContainmentAndSandwich

/-- Helper degree `d''` for `tSqrtPoly` in Lemma 10.3. -/
noncomputable def krausSqrtDeg (m : ℕ) (ε : ℝ) : ℕ :=
  2 * flatLogParam (ε / (4 * (m + 1 : ℝ))) + 2

/-- Definitional formula for `krausSqrtDeg`. -/
theorem krausSqrtDeg_eq (m : ℕ) (ε : ℝ) :
    krausSqrtDeg m ε = 2 * flatLogParam (ε / (4 * (m + 1 : ℝ))) + 2 := by rfl

/-- Overall degree bound `D(m, r, ε)` of the multivariate Kraus approximation
([BostanciHaferkampNirkheZhandry2026], Lemma 10.3). -/
noncomputable def aKrausDeg (m r : ℕ) (ε : ℝ) : ℕ :=
  flatPolyDeg ((2 * krausSqrtDeg m ε + 2 : ℕ) * m * 32) r (ε / (2 * (2 : ℝ) ^ m))

/-- Definitional formula for `aKrausDeg`. -/
theorem aKrausDeg_eq (m r : ℕ) (ε : ℝ) :
    aKrausDeg m r ε =
      flatPolyDeg ((2 * krausSqrtDeg m ε + 2 : ℕ) * m * 32) r (ε / (2 * (2 : ℝ) ^ m)) := by rfl

/-- Monotonicity of `aKrausDeg m r ε` in the number of factors `m`. -/
private theorem aKrausDeg_mono_m {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    aKrausDeg m₁ r ε ≤ aKrausDeg m₂ r ε := by
  have hsq_le : krausSqrtDeg m₁ ε ≤ krausSqrtDeg m₂ ε := by
    rw [krausSqrtDeg_eq, krausSqrtDeg_eq]
    refine Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (flatLogParam_anti (by positivity) (div_le_div_of_nonneg_left hε.le (by positivity)
        (by gcongr)))) 2
  rw [aKrausDeg_eq, aKrausDeg_eq, flatPolyDeg_eq, flatPolyDeg_eq]
  have hL_le : flatLogParam (ε / (2 * (2 : ℝ) ^ m₁)) ≤ flatLogParam (ε / (2 * (2 : ℝ) ^ m₂)) :=
    flatLogParam_anti (by positivity) (div_le_div_of_nonneg_left hε.le (by positivity)
      (by gcongr; norm_num))
  have hM_le : Nat.ceil ((2 * krausSqrtDeg m₁ ε + 2 : ℕ) * m₁ * (32 : ℝ)) ≤
      Nat.ceil ((2 * krausSqrtDeg m₂ ε + 2 : ℕ) * m₂ * (32 : ℝ)) := by
    apply Nat.ceil_mono
    gcongr
  gcongr

/-- Antitonicity of `aKrausDeg m r ε` in the accuracy parameter `ε`. -/
private theorem aKrausDeg_anti_eps (m r : ℕ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    aKrausDeg m r ε₂ ≤ aKrausDeg m r ε₁ := by
  have hsq : krausSqrtDeg m ε₂ ≤ krausSqrtDeg m ε₁ := by
    rw [krausSqrtDeg_eq, krausSqrtDeg_eq]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (flatLogParam_anti (by positivity)
        (div_le_div_of_nonneg_right hle (by positivity)))) 2
  rw [aKrausDeg_eq, aKrausDeg_eq, flatPolyDeg_eq, flatPolyDeg_eq]
  have hL : flatLogParam (ε₂ / (2 * (2 : ℝ) ^ m)) ≤ flatLogParam (ε₁ / (2 * (2 : ℝ) ^ m)) :=
    flatLogParam_anti (by positivity) (div_le_div_of_nonneg_right hle (by positivity))
  have hM : Nat.ceil ((2 * krausSqrtDeg m ε₂ + 2 : ℕ) * m * (32 : ℝ)) ≤
      Nat.ceil ((2 * krausSqrtDeg m ε₁ + 2 : ℕ) * m * (32 : ℝ)) := by
    apply Nat.ceil_mono
    gcongr
  gcongr

/-- Elementary logarithmic upper bound on `krausSqrtDeg`. -/
private theorem krausSqrtDeg_le_of_le_two_pow {m M : ℕ} {ε : ℝ} (hε : 0 < ε) (hM : 1 ≤ M)
    (h : 16 * (m + 1 : ℝ) / ε ≤ (2 : ℝ) ^ M) : krausSqrtDeg m ε ≤ 2 * M + 2 := by
  rw [krausSqrtDeg_eq]
  have hL : flatLogParam (ε / (4 * (m + 1 : ℝ))) ≤ M := by
    have h4 : 4 / (ε / (4 * (m + 1 : ℝ))) ≤ (2 : ℝ) ^ M := by
      have : 4 / (ε / (4 * (m + 1 : ℝ))) = 16 * (m + 1 : ℝ) / ε := by field_simp; ring
      linarith
    exact (flatLogParam_le_of_le_two_pow (by positivity) h4).trans (max_le hM le_rfl)
  omega

/-- Elementary polynomial upper bound on `aKrausDeg`. -/
theorem aKrausDeg_le_of_le_two_pow {m r M₁ M₂ : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (h1 : 16 * (m + 1 : ℝ) / ε ≤ (2 : ℝ) ^ M₁)
    (h2 : 8 * (2 : ℝ) ^ m / ε ≤ (2 : ℝ) ^ M₂) :
    aKrausDeg m r ε ≤ r / 2 + 1 + 32 * max 1 ((4 * M₁ + 6) * m * 32) * M₂ + 2 * M₂ := by
  rw [aKrausDeg_eq, flatPolyDeg_eq]
  have hsq : krausSqrtDeg m ε ≤ 2 * M₁ + 2 := krausSqrtDeg_le_of_le_two_pow hε hM₁ h1
  have hL : flatLogParam (ε / (2 * (2 : ℝ) ^ m)) ≤ M₂ := by
    have h4 : 4 / (ε / (2 * (2 : ℝ) ^ m)) ≤ (2 : ℝ) ^ M₂ := by
      have : 4 / (ε / (2 * (2 : ℝ) ^ m)) = 8 * (2 : ℝ) ^ m / ε := by field_simp; ring
      linarith
    exact (flatLogParam_le_of_le_two_pow (by positivity) h4).trans (max_le hM₂ le_rfl)
  have hceil : Nat.ceil (((2 * krausSqrtDeg m ε + 2 : ℕ) * m * 32 : ℝ)) ≤
      (4 * M₁ + 6) * m * 32 := by
    rw [show ((2 * krausSqrtDeg m ε + 2 : ℕ) * m * 32 : ℝ) =
      (((2 * krausSqrtDeg m ε + 2) * m * 32 : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
    exact Nat.mul_le_mul_right 32 (Nat.mul_le_mul_right m (by omega))
  gcongr

private noncomputable def krausPolyOp (n ℓ : ℕ) (κ : ℝ) (d'' : ℕ) (b : Bool) (y : BitString n) :
    Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
  cfc (fun γ : ℝ => (krausPoly d'' b).eval (Real.exp (-κ * γ / 2)))
    (singleHop n ℓ y * singleHop n ℓ y)

private theorem normBound_prod_krausOp_sub_krausPolyOp {n ℓ m : ℕ} {κ ε : ℝ}
    (hκ0 : 0 ≤ κ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (x : Fin m → Bool) (y : Fin m → BitString n) :
    NormBound
      ((List.ofFn fun i : Fin m => krausOp n ℓ κ (x i) (y i)).prod -
       (List.ofFn fun i : Fin m => krausPolyOp n ℓ κ (krausSqrtDeg m ε) (x i) (y i)).prod)
      (ε / 2) := by
  set d'' := krausSqrtDeg m ε
  have hδ_le : (2 : ℝ)⁻¹ ^ d'' ≤ ε / (4 * (m + 1 : ℝ)) := by
    set L := flatLogParam (ε / (4 * (m + 1 : ℝ)))
    have h1 : (2 : ℝ)⁻¹ ^ d'' ≤ (4 : ℝ)⁻¹ ^ L := by
      have hpow : (2 : ℝ)⁻¹ ^ (2 * L) = (4 : ℝ)⁻¹ ^ L := by rw [pow_mul]; norm_num
      rw [← hpow]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by dsimp [d'', krausSqrtDeg]; omega)
    have h2 : (4 : ℝ)⁻¹ ^ L ≤ Real.exp (-(L : ℝ)) := inv_four_pow_le_exp_neg L
    have h3 : Real.exp (-(L : ℝ)) ≤ (ε / (4 * (m + 1 : ℝ))) / 4 :=
      exp_neg_flatLogParam_le (by positivity)
    linarith [show 0 < ε / (4 * (m + 1 : ℝ)) by positivity]
  have hdiff_i (i : Fin m) :
      NormBound (krausOp n ℓ κ (x i) (y i) - krausPolyOp n ℓ κ d'' (x i) (y i))
        (ε / (4 * (m + 1 : ℝ))) := by
    have hpsd := posSemidef_singleHop_sq n ℓ (y i)
    rw [krausOp, krausPolyOp,
      ← cfc_sub (krausEigFn κ (x i))
        (fun γ : ℝ => (krausPoly d'' (x i)).eval (Real.exp (-κ * γ / 2)))
        (singleHop n ℓ (y i) * singleHop n ℓ (y i))
        (continuousOn_spectrum_matrix _ _) (continuousOn_spectrum_matrix _ _)]
    refine normBound_cfc_of_abs_le hpsd.isHermitian (by positivity) fun k => ?_
    rw [abs_sub_comm]
    exact (abs_krausPoly_sub_krausEigFn_le d'' hκ0 (hpsd.eigenvalues_nonneg k) (x i)).trans hδ_le
  have hP_norm (i : Fin m) :
      NormBound (krausPolyOp n ℓ κ d'' (x i) (y i)) (1 + ε / (4 * (m + 1 : ℝ))) := by
    have hrew : krausPolyOp n ℓ κ d'' (x i) (y i) =
        krausOp n ℓ κ (x i) (y i) +
          (krausPolyOp n ℓ κ d'' (x i) (y i) - krausOp n ℓ κ (x i) (y i)) := by
      abel
    rw [hrew]
    refine (normBound_krausOp n ℓ hκ0 (x i) (y i)).add ?_
    have := (hdiff_i i).neg
    rwa [neg_sub] at this
  have hhyb := normBound_listProd_sub_of_step
    (List.ofFn fun i : Fin m => krausOp n ℓ κ (x i) (y i))
    (List.ofFn fun i : Fin m => krausPolyOp n ℓ κ d'' (x i) (y i))
    (δ := ε / (4 * (m + 1 : ℝ))) (by positivity)
    (by simp)
    (fun A hA => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA; exact normBound_krausOp n ℓ hκ0 _ _)
    (fun B hB => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB; exact hP_norm i)
    (fun i => by
      simp only [Fin.getElem_fin, List.getElem_ofFn, Fin.val_cast]
      exact hdiff_i ⟨i.val, by simpa using i.isLt⟩)
  simp only [List.length_ofFn] at hhyb
  refine hhyb.mono ?_
  have hpow2 : (1 + ε / (4 * (m + 1 : ℝ))) ^ m ≤ 2 := by
    calc (1 + ε / (4 * (m + 1 : ℝ))) ^ m
        ≤ (Real.exp (ε / (4 * (m + 1 : ℝ)))) ^ m :=
          pow_le_pow_left₀ (by positivity)
            (by linarith [Real.add_one_le_exp (ε / (4 * (m + 1 : ℝ)))]) m
      _ = Real.exp ((m : ℝ) * (ε / (4 * (m + 1 : ℝ)))) :=
          (Real.exp_natCast_mul m (ε / (4 * (m + 1 : ℝ)))).symm
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith)
      _ ≤ 2 := by
          have h1 : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_natCast_mul]
            norm_num
            linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2)]
  have hfrac : (m : ℝ) * (ε / (4 * (m + 1 : ℝ))) ≤ ε / 4 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  nlinarith [mul_nonneg (Nat.cast_nonneg m) (show 0 ≤ ε / (4 * (m + 1 : ℝ)) by positivity)]

private theorem prod_krausPolyOp_eq_sum_matExp (n ℓ m d'' : ℕ) (κ : ℝ)
    (x : Fin m → Bool) (y : Fin m → BitString n) :
    (List.ofFn fun i : Fin m => krausPolyOp n ℓ κ d'' (x i) (y i)).prod =
      ∑ k : Fin m → Fin (2 * d'' + 2 + 1),
        ((∏ i : Fin m, (krausPoly d'' (x i)).coeff (k i).val : ℝ) : ℂ) •
          matExp (-(∑ i : Fin m,
            (((κ * ((k i).val : ℝ) / 2) : ℝ) : ℂ) •
              (singleHop n ℓ (y i) * singleHop n ℓ (y i)))) := by
  set K := 2 * d'' + 2
  have hP_diag (i : Fin m) : krausPolyOp n ℓ κ d'' (x i) (y i) =
      fockHadamard n ℓ *
        diagonal (fun s =>
          (((krausPoly d'' (x i)).eval (Real.exp (-κ * gammaWeight n ℓ s (y i) / 2)) : ℝ) : ℂ)) *
        fockHadamard n ℓ := by
    rw [krausPolyOp, singleHop_sq_eq_fockHadamard_conj_all]
    exact cfc_conj_diagonal (fockHadamard_isHermitian n ℓ) (fockHadamard_mul_self n ℓ) _ _
  have hprod_diag : (List.ofFn fun i : Fin m => krausPolyOp n ℓ κ d'' (x i) (y i)).prod =
      fockHadamard n ℓ *
        diagonal (fun s => ∏ i : Fin m,
          (((krausPoly d'' (x i)).eval (Real.exp (-κ * gammaWeight n ℓ s (y i) / 2)) : ℝ) : ℂ)) *
        fockHadamard n ℓ := by
    simp_rw [hP_diag]
    exact listProd_fockHadamard_conj_diagonal n ℓ m _
  have hW_diag (k : Fin m → Fin (K + 1)) :
      matExp (-(∑ i : Fin m,
          (((κ * ((k i).val : ℝ) / 2) : ℝ) : ℂ) • (singleHop n ℓ (y i) * singleHop n ℓ (y i)))) =
      fockHadamard n ℓ *
        diagonal (fun s => (Real.exp (-∑ i : Fin m,
          κ * ((k i).val : ℝ) / 2 * gammaWeight n ℓ s (y i)) : ℂ)) *
        fockHadamard n ℓ := by
    have hW_eq : -(∑ i : Fin m,
          (((κ * ((k i).val : ℝ) / 2) : ℝ) : ℂ) • (singleHop n ℓ (y i) * singleHop n ℓ (y i))) =
        fockHadamard n ℓ *
          diagonal (fun s => ((-∑ i : Fin m,
            κ * ((k i).val : ℝ) / 2 * gammaWeight n ℓ s (y i) : ℝ) : ℂ)) *
          fockHadamard n ℓ := by
      have hterm (i : Fin m) :
          (((κ * ((k i).val : ℝ) / 2) : ℝ) : ℂ) • (singleHop n ℓ (y i) * singleHop n ℓ (y i)) =
          fockHadamard n ℓ *
            diagonal (fun s => ((κ * ((k i).val : ℝ) / 2 * gammaWeight n ℓ s (y i) : ℝ) : ℂ)) *
            fockHadamard n ℓ := by
        rw [singleHop_sq_eq_fockHadamard_conj_all, ← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 1; congr 1; ext s t
        simp only [Matrix.smul_apply, diagonal_apply, smul_eq_mul]
        split_ifs <;> simp [Complex.ofReal_mul]
      simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum]
      rw [← Matrix.neg_mul, ← Matrix.mul_neg]
      congr 2; ext s t
      simp only [Matrix.neg_apply, Matrix.sum_apply, diagonal_apply, Complex.ofReal_neg,
        Complex.ofReal_sum]
      split_ifs <;> simp
    rw [matExp_eq_cfc, hW_eq]
    exact cfc_conj_diagonal (fockHadamard_isHermitian n ℓ) (fockHadamard_mul_self n ℓ) _ _
  have hterm_smul (k : Fin m → Fin (K + 1)) :
      ((∏ i : Fin m, (krausPoly d'' (x i)).coeff (k i).val : ℝ) : ℂ) •
        matExp (-(∑ i : Fin m,
          (((κ * ((k i).val : ℝ) / 2) : ℝ) : ℂ) •
            (singleHop n ℓ (y i) * singleHop n ℓ (y i)))) =
      fockHadamard n ℓ *
        (((∏ i : Fin m, (krausPoly d'' (x i)).coeff (k i).val : ℝ) : ℂ) •
          diagonal (fun s =>
            (Real.exp (-∑ i : Fin m, κ * ((k i).val : ℝ) / 2 * gammaWeight n ℓ s (y i)) : ℂ))) *
        fockHadamard n ℓ := by
    rw [hW_diag k, Matrix.mul_smul, Matrix.smul_mul]
  rw [hprod_diag]
  simp_rw [hterm_smul, ← Matrix.sum_mul, ← Matrix.mul_sum]
  congr 2; ext s t
  simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  split_ifs with hst
  · subst hst
    have hfactor (i : Fin m) :
        (((krausPoly d'' (x i)).eval (Real.exp (-κ * gammaWeight n ℓ s (y i) / 2)) : ℝ) : ℂ) =
        ∑ j : Fin (K + 1),
          ((krausPoly d'' (x i)).coeff j.val : ℂ) *
            (Real.exp (-(κ * (j.val : ℝ) / 2 * gammaWeight n ℓ s (y i))) : ℂ) := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_krausPoly_le d'' (x i))),
        Fin.sum_univ_eq_sum_range (fun j => ((krausPoly d'' (x i)).coeff j : ℂ) *
          (Real.exp (-(κ * (j : ℝ) / 2 * gammaWeight n ℓ s (y i))) : ℂ)) (K + 1),
        Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.ofReal_mul, ← Real.exp_natCast_mul]
      congr 3
      ring
    simp_rw [hfactor, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Complex.ofReal_prod, ← Real.exp_sum,
      Finset.sum_neg_distrib]
  · simp

private theorem normBound_sub_conProj_mul_prod_krausOp {n ℓ m r : ℕ} {κ ε : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (x : Fin m → Bool) (y : Fin m → BitString n) (hy : ∀ i, y i ≠ 0) :
    NormBound
      (((1 - conProj n ℓ (r + 2 * aKrausDeg m r ε)) *
        (List.ofFn fun i : Fin m => krausOp n ℓ κ (x i) (y i)).prod) * conProj n ℓ r) ε := by
  set d'' := krausSqrtDeg m ε
  set D := aKrausDeg m r ε
  set K := 2 * d'' + 2
  set ε' := ε / (2 * (2 : ℝ) ^ m)
  have hε'_pos : 0 < ε' := by positivity
  let W_k (k : Fin m → Fin (K + 1)) : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
    ∑ i : Fin m, (((κ * ((k i).val : ℝ) / 2) : ℝ) : ℂ) • (singleHop n ℓ (y i) * singleHop n ℓ (y i))
  let coeff_k (k : Fin m → Fin (K + 1)) : ℝ :=
    ∏ i : Fin m, (krausPoly d'' (x i)).coeff (k i).val
  let A_poly : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
    ∑ k : Fin m → Fin (K + 1),
      (coeff_k k : ℂ) • realPolyEval (flatPoly (K * m * 32) r ε') (W_k k)
  have hWk_cb (k : Fin m → Fin (K + 1)) : CondensateBounded n ℓ (W_k k) (K * m * 32) := by
    have hcb := condensateBounded_sum_smul (univ : Finset (Fin m))
      (fun i => κ * ((k i).val : ℝ) / 2) (fun i _ => by positivity)
      (fun i => singleHop n ℓ (y i) * singleHop n ℓ (y i))
      (fun i _ => condensateBounded_singleHop_sq (hy i))
    refine ⟨hcb.1, fun m' => (hcb.2.1 m').mono ?_, hcb.2.2⟩
    have hsum_le : ∑ i : Fin m, κ * ((k i).val : ℝ) / 2 ≤ (K : ℝ) * (m : ℝ) := by
      calc ∑ i : Fin m, κ * ((k i).val : ℝ) / 2
          ≤ ∑ _i : Fin m, (K : ℝ) := Finset.sum_le_sum fun i _ => by
            have hki : ((k i).val : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (k i).isLt)
            nlinarith
        _ = (K : ℝ) * (m : ℝ) := by simp [mul_comm]
    have h32 : 0 ≤ (32 : ℝ) * ((m' + 1 : ℕ) : ℝ) := by positivity
    nlinarith
  have hstep2 : NormBound
      (((List.ofFn fun i : Fin m => krausPolyOp n ℓ κ d'' (x i) (y i)).prod - A_poly) *
        conProj n ℓ r) (ε / 2) := by
    have hdiff : ((List.ofFn fun i : Fin m => krausPolyOp n ℓ κ d'' (x i) (y i)).prod - A_poly) *
        conProj n ℓ r =
        ∑ k : Fin m → Fin (K + 1), (coeff_k k : ℂ) •
          ((matExp (-W_k k) - realPolyEval (flatPoly (K * m * 32) r ε') (W_k k)) *
            conProj n ℓ r) := by
      rw [prod_krausPolyOp_eq_sum_matExp]
      dsimp only [A_poly, coeff_k, W_k]
      rw [← Finset.sum_sub_distrib, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← smul_sub, Matrix.smul_mul]
    rw [hdiff]
    have hL1_prod : ∑ k : Fin m → Fin (K + 1), |coeff_k k| ≤ (2 : ℝ) ^ m := by
      have heq : ∑ k : Fin m → Fin (K + 1), |coeff_k k| =
          ∏ i : Fin m, ∑ j : Fin (K + 1), |(krausPoly d'' (x i)).coeff j.val| := by
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun k _ => by simp only [coeff_k, Finset.abs_prod]
      rw [heq]
      calc ∏ i : Fin m, ∑ j : Fin (K + 1), |(krausPoly d'' (x i)).coeff j.val|
          ≤ ∏ _i : Fin m, (2 : ℝ) := by
            gcongr with i _
            rw [Fin.sum_univ_eq_sum_range (fun j => |(krausPoly d'' (x i)).coeff j|) (K + 1),
              ← polyL1Norm_eq_sum_of_natDegree_le (natDegree_krausPoly_le d'' (x i))]
            exact polyL1Norm_krausPoly_le_two d'' (x i)
        _ = (2 : ℝ) ^ m := by simp
    have hb := normBound_sum_smul (univ : Finset (Fin m → Fin (K + 1))) (fun k => (coeff_k k : ℂ))
      (fun k => (matExp (-W_k k) - realPolyEval (flatPoly (K * m * 32) r ε') (W_k k)) *
        conProj n ℓ r)
      (fun _ => ε')
      (fun k _ => normBound_matExp_neg_sub_flatPoly_mul_conProj (by positivity) hε'_pos (hWk_cb k))
    refine hb.mono ?_
    have hsum_norm : ∑ k : Fin m → Fin (K + 1), ‖(coeff_k k : ℂ)‖ * ε' =
        (∑ k : Fin m → Fin (K + 1), |coeff_k k|) * ε' := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hsum_norm]
    calc (∑ k : Fin m → Fin (K + 1), |coeff_k k|) * ε'
        ≤ (2 : ℝ) ^ m * ε' := by gcongr
      _ = ε / 2 := by simp only [ε']; field_simp
  have hkill : (1 - conProj n ℓ (r + 2 * D)) * (A_poly * conProj n ℓ r) = 0 := by
    have hterm (k : Fin m → Fin (K + 1)) :
        (1 - conProj n ℓ (r + 2 * D)) *
          (realPolyEval (flatPoly (K * m * 32) r ε') (W_k k) * conProj n ℓ r) = 0 := by
      simp only [realPolyEval, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj_le : j ≤ D :=
        (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans (natDegree_flatPoly_le _ _ _)
      rw [pow_mul_conProj_shift (hWk_cb k) r j, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      have hzero : (1 - conProj n ℓ (r + 2 * D)) * conProj n ℓ (r + 2 * j) = 0 := by
        rw [Matrix.sub_mul, Matrix.one_mul, conProj_mul_conProj_of_ge (by omega), sub_self]
      rw [hzero, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
    simp only [A_poly, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul]
    exact Finset.sum_eq_zero fun k _ => by rw [hterm k, smul_zero]
  have hrew : ((1 - conProj n ℓ (r + 2 * D)) *
        (List.ofFn fun i : Fin m => krausOp n ℓ κ (x i) (y i)).prod) * conProj n ℓ r =
      (1 - conProj n ℓ (r + 2 * D)) *
        (((List.ofFn fun i : Fin m => krausOp n ℓ κ (x i) (y i)).prod -
          (List.ofFn fun i : Fin m => krausPolyOp n ℓ κ d'' (x i) (y i)).prod) * conProj n ℓ r +
         ((List.ofFn fun i : Fin m => krausPolyOp n ℓ κ d'' (x i) (y i)).prod - A_poly) *
           conProj n ℓ r) := by
    simp only [Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc] at hkill ⊢
    rw [sub_add_sub_cancel, hkill, sub_zero]
  rw [hrew]
  have hstep1 := normBound_prod_krausOp_sub_krausPolyOp (n := n) (ℓ := ℓ) hκ0 hε0 hε1 x y
  have htot := (normBound_one_sub_conProj n ℓ (r + 2 * D)).mul
    ((hstep1.mul (normBound_conProj n ℓ r)).add hstep2)
  simpa only [one_mul, mul_one, add_halves] using htot

private theorem cfc_krausPoly_exp_eq_sum_matExp {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℂ} (hA : A.IsHermitian) (d'' : ℕ) (κ : ℝ) (b : Bool) :
    cfc (fun γ : ℝ => (krausPoly d'' b).eval (Real.exp (-κ * γ / 2))) A =
      ∑ k : Fin (2 * d'' + 2 + 1),
        ((krausPoly d'' b).coeff k.val : ℂ) •
          matExp (-(((κ * (k.val : ℝ) / 2 : ℝ) : ℂ) • A)) := by
  have hfun : (fun γ : ℝ => (krausPoly d'' b).eval (Real.exp (-κ * γ / 2))) =
      fun γ : ℝ => ∑ k : Fin (2 * d'' + 2 + 1),
        (krausPoly d'' b).coeff k.val * Real.exp (-(κ * (k.val : ℝ) / 2) * γ) := by
    funext γ
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_krausPoly_le d'' b)),
      Fin.sum_univ_eq_sum_range (fun j => (krausPoly d'' b).coeff j *
        Real.exp (-(κ * (j : ℝ) / 2) * γ)) (2 * d'' + 2 + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Real.exp_natCast_mul]
    congr 2
    ring
  rw [hfun, cfc_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsmul : -(((κ * (k.val : ℝ) / 2 : ℝ) : ℂ) • A) = (-(κ * (k.val : ℝ) / 2)) • A := by
    ext s t
    simp [Complex.real_smul]
  rw [cfc_const_mul _ _ A (continuousOn_spectrum_matrix A _), hsmul, ← matExp_smul_eq_cfc hA]
  ext s t
  simp [Complex.real_smul]

private theorem normBound_cfc_krausEigFn_sub_flatApprox {n ℓ r : ℕ} {κ ε : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε0 : 0 < ε) (b : Bool)
    {A : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ}
    (hA : CondensateBounded n ℓ A 32) :
    NormBound
      ((cfc (krausEigFn κ b) A -
        ∑ k : Fin (2 * krausSqrtDeg 1 (ε / 2) + 2 + 1),
          ((krausPoly (krausSqrtDeg 1 (ε / 2)) b).coeff k.val : ℂ) •
            realPolyEval (flatPoly ((2 * krausSqrtDeg 1 (ε / 2) + 2 : ℕ) * 1 * 32) r
              ((ε / 2) / (2 * (2 : ℝ) ^ 1)))
              (((κ * (k.val : ℝ) / 2 : ℝ) : ℂ) • A)) * conProj n ℓ r) (ε / 2) := by
  set d'' := krausSqrtDeg 1 (ε / 2)
  set K := 2 * d'' + 2
  set ε' := (ε / 2) / (2 * (2 : ℝ) ^ 1)
  have hε'_pos : 0 < ε' := by positivity
  have hAh := hA.1.isHermitian
  have hδ_le : (2 : ℝ)⁻¹ ^ d'' ≤ (ε / 2) / (4 * (1 + 1 : ℝ)) := by
    set L := flatLogParam ((ε / 2) / (4 * (1 + 1 : ℝ)))
    have h1 : (2 : ℝ)⁻¹ ^ d'' ≤ (4 : ℝ)⁻¹ ^ L := by
      have hpow : (2 : ℝ)⁻¹ ^ (2 * L) = (4 : ℝ)⁻¹ ^ L := by rw [pow_mul]; norm_num
      have hge : 2 * L ≤ d'' := by
        change 2 * flatLogParam ((ε / 2) / (4 * (1 + 1 : ℝ))) ≤
          2 * flatLogParam ((ε / 2) / (4 * ((1 : ℕ) + 1 : ℝ))) + 2
        norm_num
      rw [← hpow]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hge
    have h2 : (4 : ℝ)⁻¹ ^ L ≤ Real.exp (-(L : ℝ)) := inv_four_pow_le_exp_neg L
    have h3 : Real.exp (-(L : ℝ)) ≤ ((ε / 2) / (4 * (1 + 1 : ℝ))) / 4 :=
      exp_neg_flatLogParam_le (by positivity)
    linarith [show 0 < (ε / 2) / (4 * (1 + 1 : ℝ)) by positivity]
  have hp1 : NormBound
      ((cfc (krausEigFn κ b) A -
        cfc (fun γ : ℝ => (krausPoly d'' b).eval (Real.exp (-κ * γ / 2))) A) * conProj n ℓ r)
      (ε / 4) := by
    rw [← cfc_sub (krausEigFn κ b)
      (fun γ : ℝ => (krausPoly d'' b).eval (Real.exp (-κ * γ / 2))) A
      (continuousOn_spectrum_matrix A _) (continuousOn_spectrum_matrix A _)]
    have hb : NormBound
        (cfc (fun γ : ℝ => krausEigFn κ b γ -
          (krausPoly d'' b).eval (Real.exp (-κ * γ / 2))) A) (ε / 4) := by
      refine normBound_cfc_of_abs_le hAh (by positivity) fun i => ?_
      rw [abs_sub_comm]
      exact (abs_krausPoly_sub_krausEigFn_le d'' hκ0 (hA.1.eigenvalues_nonneg i) b).trans
        (by linarith)
    simpa only [mul_one] using hb.mul (normBound_conProj n ℓ r)
  have hcfc_eq := cfc_krausPoly_exp_eq_sum_matExp hAh d'' κ b
  have hp2 : NormBound
      ((cfc (fun γ : ℝ => (krausPoly d'' b).eval (Real.exp (-κ * γ / 2))) A -
        ∑ k : Fin (K + 1), ((krausPoly d'' b).coeff k.val : ℂ) •
          realPolyEval (flatPoly (K * 1 * 32) r ε') (((κ * (k.val : ℝ) / 2 : ℝ) : ℂ) • A)) *
        conProj n ℓ r) (ε / 4) := by
    have hdiff :
        (cfc (fun γ : ℝ => (krausPoly d'' b).eval (Real.exp (-κ * γ / 2))) A -
          ∑ k : Fin (K + 1), ((krausPoly d'' b).coeff k.val : ℂ) •
            realPolyEval (flatPoly (K * 1 * 32) r ε') (((κ * (k.val : ℝ) / 2 : ℝ) : ℂ) • A)) *
          conProj n ℓ r =
        ∑ k : Fin (K + 1), ((krausPoly d'' b).coeff k.val : ℂ) •
          ((matExp (-(((κ * (k.val : ℝ) / 2 : ℝ) : ℂ) • A)) -
            realPolyEval (flatPoly (K * 1 * 32) r ε') (((κ * (k.val : ℝ) / 2 : ℝ) : ℂ) • A)) *
            conProj n ℓ r) := by
      rw [hcfc_eq, ← Finset.sum_sub_distrib, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← smul_sub, Matrix.smul_mul]
    rw [hdiff]
    have hcb (k : Fin (K + 1)) :
        CondensateBounded n ℓ (((κ * (k.val : ℝ) / 2 : ℝ) : ℂ) • A) (K * 1 * 32) := by
      have h1 := condensateBounded_sum_smul ({()} : Finset Unit)
        (fun _ => κ * (k.val : ℝ) / 2) (fun _ _ => by positivity) (fun _ => A) (fun _ _ => hA)
      simp only [Finset.sum_singleton] at h1
      refine ⟨h1.1, fun m' => (h1.2.1 m').mono ?_, h1.2.2⟩
      have hk_le : (k.val : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp k.isLt)
      have h32 : 0 ≤ (32 : ℝ) * ((m' + 1 : ℕ) : ℝ) := by positivity
      have hκk : κ * (k.val : ℝ) / 2 ≤ (K : ℝ) * 1 := by nlinarith
      nlinarith
    have hb := normBound_sum_smul (univ : Finset (Fin (K + 1)))
      (fun k => ((krausPoly d'' b).coeff k.val : ℂ))
      (fun k => (matExp (-(((κ * (k.val : ℝ) / 2 : ℝ) : ℂ) • A)) -
        realPolyEval (flatPoly (K * 1 * 32) r ε') (((κ * (k.val : ℝ) / 2 : ℝ) : ℂ) • A)) *
        conProj n ℓ r)
      (fun _ => ε')
      (fun k _ => normBound_matExp_neg_sub_flatPoly_mul_conProj (by positivity) hε'_pos (hcb k))
    refine hb.mono ?_
    have hsum_norm : ∑ k : Fin (K + 1), ‖((krausPoly d'' b).coeff k.val : ℂ)‖ * ε' =
        (∑ k : Fin (K + 1), |(krausPoly d'' b).coeff k.val|) * ε' := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by rw [Complex.norm_real, Real.norm_eq_abs]
    rw [hsum_norm]
    have hL1 : ∑ k : Fin (K + 1), |(krausPoly d'' b).coeff k.val| ≤ 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun j => |(krausPoly d'' b).coeff j|) (K + 1),
        ← polyL1Norm_eq_sum_of_natDegree_le (natDegree_krausPoly_le d'' b)]
      exact polyL1Norm_krausPoly_le_two d'' b
    calc (∑ k : Fin (K + 1), |(krausPoly d'' b).coeff k.val|) * ε'
        ≤ 2 * ε' := by gcongr
      _ = ε / 4 := by simp only [ε']; ring
  have hsplit : (cfc (krausEigFn κ b) A -
      ∑ k : Fin (K + 1), ((krausPoly d'' b).coeff k.val : ℂ) •
        realPolyEval (flatPoly (K * 1 * 32) r ε') (((κ * (k.val : ℝ) / 2 : ℝ) : ℂ) • A)) *
      conProj n ℓ r =
      (cfc (krausEigFn κ b) A -
        cfc (fun γ : ℝ => (krausPoly d'' b).eval (Real.exp (-κ * γ / 2))) A) * conProj n ℓ r +
      (cfc (fun γ : ℝ => (krausPoly d'' b).eval (Real.exp (-κ * γ / 2))) A -
        ∑ k : Fin (K + 1), ((krausPoly d'' b).coeff k.val : ℂ) •
          realPolyEval (flatPoly (K * 1 * 32) r ε') (((κ * (k.val : ℝ) / 2 : ℝ) : ℂ) • A)) *
        conProj n ℓ r := by
    simp only [Matrix.sub_mul]
    abel
  rw [hsplit]
  refine (hp1.add hp2).mono ?_
  linarith

private theorem normBound_single_krausOp_sub_sandwiched {n ℓ r R : ℕ} {κ ε : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε0 : 0 < ε) (b : Bool) {y : BitString n} (hy : y ≠ 0)
    (hR : r + 2 * aKrausDeg 1 r (ε / 2) ≤ R) :
    NormBound (conProj n ℓ r * krausOp n ℓ κ b y * conProj n ℓ r -
      sandwichedKrausOp n ℓ κ R r b y) ε := by
  set W := singleHop n ℓ y * singleHop n ℓ y
  set WR := conProj n ℓ R * W * conProj n ℓ R
  have hWcb : CondensateBounded n ℓ W 32 := condensateBounded_singleHop_sq hy
  have hWRcb : CondensateBounded n ℓ WR 32 := condensateBounded_conProj_sandwich hWcb
  set d'' := krausSqrtDeg 1 (ε / 2)
  set K := 2 * d'' + 2
  set ε' := (ε / 2) / (2 * (2 : ℝ) ^ 1)
  let approx (A : Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ) :=
    ∑ k : Fin (K + 1), ((krausPoly d'' b).coeff k.val : ℂ) •
      realPolyEval (flatPoly (K * 1 * 32) r ε') (((κ * (k.val : ℝ) / 2 : ℝ) : ℂ) • A)
  have hagree : approx W * conProj n ℓ r = approx WR * conProj n ℓ r := by
    simp only [approx, Matrix.sum_mul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hcbW := condensateBounded_sum_smul ({()} : Finset Unit)
      (fun _ => κ * (k.val : ℝ) / 2) (fun _ _ => by positivity) (fun _ => W) (fun _ _ => hWcb)
    have hcbWR := condensateBounded_sum_smul ({()} : Finset Unit)
      (fun _ => κ * (k.val : ℝ) / 2) (fun _ _ => by positivity) (fun _ => WR) (fun _ _ => hWRcb)
    simp only [Finset.sum_singleton] at hcbW hcbWR
    have hag : conProj n ℓ R * (((κ * (k.val : ℝ) / 2 : ℝ) : ℂ) • W) * conProj n ℓ R =
        conProj n ℓ R * (((κ * (k.val : ℝ) / 2 : ℝ) : ℂ) • WR) * conProj n ℓ R := by
      simp only [WR, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (conProj n ℓ R) (conProj n ℓ R), conProj_mul_self]
    have hdeg_le : r + 2 * (flatPoly (K * 1 * 32) r ε').natDegree ≤ R := by
      have hd := natDegree_flatPoly_le (K * 1 * 32) r ε'
      have hD : flatPolyDeg (K * 1 * 32) r ε' = aKrausDeg 1 r (ε / 2) := by
        simp only [aKrausDeg, K, d'', ε']
        norm_num
      omega
    exact realPolyEval_eq_of_agree_on_conProj hcbW hcbWR hag _ hdeg_le
  have hsplit : conProj n ℓ r * krausOp n ℓ κ b y * conProj n ℓ r -
      sandwichedKrausOp n ℓ κ R r b y =
      conProj n ℓ r * ((cfc (krausEigFn κ b) W - approx W) * conProj n ℓ r -
        (cfc (krausEigFn κ b) WR - approx WR) * conProj n ℓ r) := by
    calc conProj n ℓ r * krausOp n ℓ κ b y * conProj n ℓ r - sandwichedKrausOp n ℓ κ R r b y
        = conProj n ℓ r * (cfc (krausEigFn κ b) W * conProj n ℓ r -
            cfc (krausEigFn κ b) WR * conProj n ℓ r) := by
          simp only [krausOp, sandwichedKrausOp, W, WR, Matrix.mul_sub, Matrix.mul_assoc]
      _ = conProj n ℓ r * ((cfc (krausEigFn κ b) W * conProj n ℓ r - approx W * conProj n ℓ r) -
            (cfc (krausEigFn κ b) WR * conProj n ℓ r - approx WR * conProj n ℓ r)) := by
          rw [hagree]; congr 1; abel
      _ = _ := by simp only [Matrix.sub_mul]
  rw [hsplit]
  have h1 := normBound_cfc_krausEigFn_sub_flatApprox (r := r) hκ0 hκ1 hε0 b hWcb
  have h2 := normBound_cfc_krausEigFn_sub_flatApprox (r := r) hκ0 hκ1 hε0 b hWRcb
  have hb := (normBound_conProj n ℓ r).mul (h1.add h2.neg)
  simpa only [sub_eq_add_neg, one_mul, add_halves] using hb

private theorem krausProd_split_zero {n ℓ k : ℕ} (κ : ℝ)
    (x : Fin k → Bool) (y : Fin k → BitString n) :
    (List.ofFn fun i : Fin k => krausOp n ℓ κ (x i) (y i)).prod =
      (∏ i ∈ (univ : Finset (Fin k)).filter (fun i => y i = 0),
        (krausEigFn κ (x i) (ℓ : ℝ) : ℂ)) •
      (List.ofFn fun j : Fin ((List.finRange k).filter fun i => y i ≠ 0).length =>
        krausOp n ℓ κ (x (((List.finRange k).filter fun i => y i ≠ 0)[j]))
          (y (((List.finRange k).filter fun i => y i ≠ 0)[j]))).prod := by
  have hlist : ∀ (L : List (Fin k)),
      (L.map fun i => krausOp n ℓ κ (x i) (y i)).prod =
        ((L.filter fun i => y i = 0).map fun i => (krausEigFn κ (x i) (ℓ : ℝ) : ℂ)).prod •
        ((L.filter fun i => y i ≠ 0).map fun i => krausOp n ℓ κ (x i) (y i)).prod := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.prod_cons, ih, List.filter_cons, List.filter_cons]
      by_cases hy0 : y a = 0
      · rw [decide_eq_true hy0, decide_eq_false (not_not.mpr hy0), hy0, krausOp_zero]
        simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.prod_cons, Matrix.smul_mul,
          Matrix.one_mul, smul_smul]
      · rw [decide_eq_false hy0, decide_eq_true hy0]
        simp only [↓reduceIte, Bool.false_eq_true, List.map_cons, List.prod_cons, Matrix.mul_smul]
  have hsc :
      (((List.finRange k).filter fun i => y i = 0).map
        fun i => (krausEigFn κ (x i) (ℓ : ℝ) : ℂ)).prod =
      ∏ i ∈ (univ : Finset (Fin k)).filter (fun i => y i = 0),
        (krausEigFn κ (x i) (ℓ : ℝ) : ℂ) := by
    have hnodup : ((List.finRange k).filter fun i => y i = 0).Nodup :=
      (List.nodup_finRange k).filter _
    have hset : (⟨↑((List.finRange k).filter fun i => y i = 0), hnodup⟩ : Finset (Fin k)) =
        (univ : Finset (Fin k)).filter (fun i => y i = 0) := by
      ext i
      change i ∈ (List.finRange k).filter (fun i => y i = 0) ↔
        i ∈ (univ : Finset (Fin k)).filter (fun i => y i = 0)
      simp
    rw [← hset, Finset.prod_eq_multiset_prod, Multiset.map_coe, Multiset.prod_coe]
  have hnz :
      (((List.finRange k).filter fun i => y i ≠ 0).map
        fun i => krausOp n ℓ κ (x i) (y i)).prod =
      (List.ofFn fun j : Fin ((List.finRange k).filter fun i => y i ≠ 0).length =>
        krausOp n ℓ κ (x (((List.finRange k).filter fun i => y i ≠ 0)[j]))
          (y (((List.finRange k).filter fun i => y i ≠ 0)[j]))).prod := by
    let L := (List.finRange k).filter fun i => y i ≠ 0
    let f : Fin k → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ :=
      fun i => krausOp n ℓ κ (x i) (y i)
    change (L.map f).prod = (List.ofFn fun j : Fin L.length => f (L[j])).prod
    congr 1
    exact List.ext_getElem (by simp) (by simp)
  rw [List.ofFn_eq_map, hlist (List.finRange k), hsc, hnz]

/-- Inner condensate radius `r(m, ε)` for condensate sandwiching (`cor:sandwiching`). -/
noncomputable def sandwichInnerRad (m : ℕ) (ε : ℝ) : ℕ :=
  2 * aKrausDeg m 0 (ε / (2 * (m + 1 : ℝ)))

/-- Definitional formula for `sandwichInnerRad`. -/
theorem sandwichInnerRad_eq (m : ℕ) (ε : ℝ) :
    sandwichInnerRad m ε = 2 * aKrausDeg m 0 (ε / (2 * (m + 1 : ℝ))) := by rfl

/-- Outer condensate radius `R(m, r, ε)` for condensate sandwiching (`cor:sandwiching`). -/
noncomputable def sandwichOuterRad (m r : ℕ) (ε : ℝ) : ℕ :=
  r + 2 * aKrausDeg 1 r (ε / (4 * (m + 1 : ℝ)))

/-- Definitional formula for `sandwichOuterRad`. -/
theorem sandwichOuterRad_eq (m r : ℕ) (ε : ℝ) :
    sandwichOuterRad m r ε = r + 2 * aKrausDeg 1 r (ε / (4 * (m + 1 : ℝ))) := by rfl

/-- Monotonicity of `sandwichInnerRad` in the factor count `m`. -/
theorem sandwichInnerRad_mono_m {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {ε : ℝ} (hε : 0 < ε) :
    sandwichInnerRad m₁ ε ≤ sandwichInnerRad m₂ ε := by
  rw [sandwichInnerRad_eq, sandwichInnerRad_eq]
  refine Nat.mul_le_mul_left 2 ?_
  have hε_le : ε / (2 * (m₂ + 1 : ℝ)) ≤ ε / (2 * (m₁ + 1 : ℝ)) :=
    div_le_div_of_nonneg_left hε.le (by positivity) (by gcongr)
  exact (aKrausDeg_anti_eps m₁ 0 (by positivity) hε_le).trans
    (aKrausDeg_mono_m hm 0 (by positivity))

/-- Monotonicity of `sandwichOuterRad` in the factor count `m`. -/
theorem sandwichOuterRad_mono_m {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    sandwichOuterRad m₁ r ε ≤ sandwichOuterRad m₂ r ε := by
  rw [sandwichOuterRad_eq, sandwichOuterRad_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2
    (aKrausDeg_anti_eps 1 r (by positivity)
      (div_le_div_of_nonneg_left hε.le (by positivity) (by gcongr)))) r

private theorem norm_prod_krausEigFn_le_one {ι : Type*} (s : Finset ι) {κ γ : ℝ} (hκ : 0 ≤ κ)
    (hγ : 0 ≤ γ) (b : ι → Bool) :
    ‖∏ i ∈ s, (krausEigFn κ (b i) γ : ℂ)‖ ≤ 1 := by
  classical
  rw [norm_prod]
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : ‖(krausEigFn κ (b a) γ : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (krausEigFn_nonneg hκ hγ _)]
      exact krausEigFn_le_one _
    exact (mul_le_mul_of_nonneg_right h1
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)).trans (by linarith)

private theorem normBound_compl_conProj_mul_prod_krausOp {n ℓ m k r : ℕ} {κ ε : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hk : k ≤ m) (hr : sandwichInnerRad m ε ≤ r)
    (x : Fin k → Bool) (y : Fin k → BitString n) :
    NormBound
      (((1 - conProj n ℓ r) *
        (List.ofFn fun i : Fin k => krausOp n ℓ κ (x i) (y i)).prod) * conProj n ℓ 0)
      (ε / (2 * (m + 1 : ℝ))) := by
  let nzIdx := (List.finRange k).filter fun i => y i ≠ 0
  have hfactor := krausProd_split_zero (n := n) (ℓ := ℓ) κ x y
  rw [hfactor, Matrix.mul_smul, Matrix.smul_mul]
  have hsc_le : ‖∏ i ∈ (univ : Finset (Fin k)).filter (fun i => y i = 0),
      (krausEigFn κ (x i) (ℓ : ℝ) : ℂ)‖ ≤ 1 :=
    norm_prod_krausEigFn_le_one _ hκ0 (Nat.cast_nonneg ℓ) x
  have hlen_le : nzIdx.length ≤ m :=
    (List.length_filter_le _ _).trans (by rw [List.length_finRange]; exact hk)
  have hrad_le : 2 * aKrausDeg nzIdx.length 0 (ε / (2 * (m + 1 : ℝ))) ≤ r :=
    (Nat.mul_le_mul_left 2 (aKrausDeg_mono_m hlen_le 0 (by positivity))).trans hr
  have hnz_bound := normBound_sub_conProj_mul_prod_krausOp (n := n) (ℓ := ℓ)
    (m := nzIdx.length) (r := 0) hκ0 hκ1 (show 0 < ε / (2 * (m + 1 : ℝ)) by positivity)
    (by
      rw [div_le_one (by positivity)]
      nlinarith)
    (fun j => x (nzIdx[j])) (fun j => y (nzIdx[j]))
    (fun j => of_decide_eq_true (List.mem_filter.mp (List.getElem_mem j.isLt)).2)
  have hproj_sub : 1 - conProj n ℓ r =
      (1 - conProj n ℓ r) *
        (1 - conProj n ℓ (0 + 2 * aKrausDeg nzIdx.length 0 (ε / (2 * (m + 1 : ℝ))))) := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul,
      conProj_mul_conProj_of_ge (by omega)]
    abel
  intro φ
  rw [map_smul, LinearMap.smul_apply, norm_smul, hproj_sub, Matrix.mul_assoc, Matrix.mul_assoc]
  have hb := ((normBound_one_sub_conProj n ℓ r).mul hnz_bound) φ
  simp only [one_mul, Matrix.mul_assoc] at hb
  calc ‖_‖ * ‖_‖ ≤ 1 * (ε / (2 * (m + 1 : ℝ)) * ‖φ‖) :=
        mul_le_mul hsc_le hb (norm_nonneg _) zero_le_one
    _ = ε / (2 * (m + 1 : ℝ)) * ‖φ‖ := one_mul _

private theorem normBound_prod_krausOp_sub_conProj_sandwiched {n ℓ m r : ℕ} {κ ε : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hr : sandwichInnerRad m ε ≤ r) (x : Fin m → Bool) (y : Fin m → BitString n) :
    NormBound
      (((List.ofFn fun i : Fin m => krausOp n ℓ κ (x i) (y i)).prod -
        (List.ofFn fun i : Fin m =>
          conProj n ℓ r * krausOp n ℓ κ (x i) (y i) * conProj n ℓ r).prod) *
        conProj n ℓ 0) (ε / 2) := by
  let K_op (i : Fin m) := krausOp n ℓ κ (x i) (y i)
  let M_op (i : Fin m) := conProj n ℓ r * K_op i * conProj n ℓ r
  have hcons (F : Fin m → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ) (k : ℕ)
      (hk : k + 1 ≤ m) :
      (List.ofFn fun i : Fin (k + 1) => F ⟨m - (k + 1) + i.val, by omega⟩).prod =
        F ⟨m - (k + 1), by omega⟩ *
          (List.ofFn fun i : Fin k => F ⟨m - k + i.val, by omega⟩).prod := by
    rw [List.ofFn_succ, List.prod_cons]
    congr 3
    funext i
    congr 1
    exact Fin.ext (by dsimp; omega)
  have hind : ∀ k : ℕ, (hk : k ≤ m) →
      NormBound
        (((List.ofFn fun i : Fin k => K_op ⟨m - k + i.val, by omega⟩).prod -
          (List.ofFn fun i : Fin k => M_op ⟨m - k + i.val, by omega⟩).prod) * conProj n ℓ 0)
        ((k : ℝ) * (ε / (2 * (m + 1 : ℝ)))) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [normBound_zero]
    | succ k ih =>
      intro hk
      let j₀ : Fin m := ⟨m - (k + 1), by omega⟩
      set PK := (List.ofFn fun i : Fin k => K_op ⟨m - k + i.val, by omega⟩).prod
      set PM := (List.ofFn fun i : Fin k => M_op ⟨m - k + i.val, by omega⟩).prod
      have hPM_left : conProj n ℓ r * (PM * conProj n ℓ 0) = PM * conProj n ℓ 0 := by
        cases k with
        | zero => simp [PM, conProj_mul_conProj_of_ge (Nat.zero_le r)]
        | succ k' =>
          simp only [PM, List.ofFn_succ, List.prod_cons, M_op, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (conProj n ℓ r) (conProj n ℓ r), conProj_mul_self]
      have hsplit' : (K_op j₀ * PK - M_op j₀ * PM) * conProj n ℓ 0 =
          (1 - conProj n ℓ r) * ((K_op j₀ * PK) * conProj n ℓ 0) +
          (conProj n ℓ r * K_op j₀) * ((PK - PM) * conProj n ℓ 0) := by
        simp only [M_op, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_assoc]
        rw [hPM_left]
        abel
      rw [hcons K_op k hk, hcons M_op k hk, hsplit']
      have hM1 : NormBound (conProj n ℓ r * K_op j₀) 1 := by
        simpa only [one_mul] using (normBound_conProj n ℓ r).mul (normBound_krausOp n ℓ hκ0 _ _)
      have htop : NormBound ((1 - conProj n ℓ r) * ((K_op j₀ * PK) * conProj n ℓ 0))
          (ε / (2 * (m + 1 : ℝ))) := by
        rw [← Matrix.mul_assoc, ← hcons K_op k hk]
        exact normBound_compl_conProj_mul_prod_krausOp hκ0 hκ1 hε0 hε1 hk hr
          (fun i => x ⟨m - (k + 1) + i.val, by omega⟩) (fun i => y ⟨m - (k + 1) + i.val, by omega⟩)
      have hb := htop.add (hM1.mul (ih (Nat.le_of_succ_le hk)))
      refine hb.mono ?_
      push_cast
      ring_nf
      linarith
  have hfull := hind m le_rfl
  have hEq (F : Fin m → Matrix (Sym (BitString n) ℓ) (Sym (BitString n) ℓ) ℂ) :
      (List.ofFn fun i : Fin m => F ⟨m - m + i.val, by omega⟩) = List.ofFn F := by
    congr 1
    funext i
    congr 1
    ext
    simp
  rw [hEq K_op, hEq M_op] at hfull
  refine hfull.mono ?_
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Intermediate step (after [BostanciHaferkampNirkheZhandry2026], Theorem 10.1 /
`cor:sandwiching`): for `0 ≤ κ ≤ 1`, `0 < ε ≤ 1`, and any sequence of `m` query strings
`y : Fin m → BitString n` and Kraus outcomes `x : Fin m → Bool`, replacing every Kraus operator
`e_{x_i}(G̃_{y_i}^2)` by `Con_r · e_{x_i}(Con_R · G̃_{y_i}^2 · Con_R) · Con_r` (with
`r ≥ sandwichInnerRad m ε` and `R ≥ sandwichOuterRad m r ε`) changes the product on the
`0`-condensate subspace `Con_0` by at most `ε` in operator norm. -/
theorem normBound_prod_krausOp_sub_sandwiched {n ℓ m r R : ℕ} {κ ε : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hr : sandwichInnerRad m ε ≤ r)
    (hR : sandwichOuterRad m r ε ≤ R)
    (x : Fin m → Bool) (y : Fin m → BitString n) :
    NormBound
      (((List.ofFn fun i : Fin m => krausOp n ℓ κ (x i) (y i)).prod -
        (List.ofFn fun i : Fin m => sandwichedKrausOp n ℓ κ R r (x i) (y i)).prod) *
        conProj n ℓ 0) ε := by
  let K_op (i : Fin m) := krausOp n ℓ κ (x i) (y i)
  let M_op (i : Fin m) := conProj n ℓ r * K_op i * conProj n ℓ r
  let S_op (i : Fin m) := sandwichedKrausOp n ℓ κ R r (x i) (y i)
  have hhyb1 :=
    normBound_prod_krausOp_sub_conProj_sandwiched (n := n) (ℓ := ℓ) hκ0 hκ1 hε0 hε1 hr x y
  have hhyb2 : NormBound (((List.ofFn M_op).prod - (List.ofFn S_op).prod) * conProj n ℓ 0)
      (ε / 2) := by
    have hstep (i : Fin m) : NormBound (M_op i - S_op i) (ε / (2 * (m + 1 : ℝ))) := by
      by_cases hy0 : y i = 0
      · have heq : S_op i = M_op i := by
          simp only [S_op, M_op, K_op, hy0]
          exact sandwichedKrausOp_zero_eq (by rw [sandwichOuterRad_eq] at hR; omega) κ (x i)
        rw [heq, sub_self]
        exact normBound_zero (by positivity)
      · have hε2 : ε / (2 * (m + 1 : ℝ)) / 2 = ε / (4 * (m + 1 : ℝ)) := by
          field_simp
          ring
        have hR' : r + 2 * aKrausDeg 1 r (ε / (2 * (m + 1 : ℝ)) / 2) ≤ R := by
          rw [hε2]
          exact hR
        exact normBound_single_krausOp_sub_sandwiched hκ0 hκ1 (by positivity) (x i) hy0 hR'
    have hM1 (i : Fin m) : NormBound (M_op i) 1 := by
      simpa only [one_mul] using
        ((normBound_conProj n ℓ r).mul (normBound_krausOp n ℓ hκ0 _ _)).mul
          (normBound_conProj n ℓ r)
    have hb := normBound_listProd_contractions_sub (List.ofFn M_op) (List.ofFn S_op)
      (δ := ε / (2 * (m + 1 : ℝ))) (by positivity) (by simp)
      (fun A hA => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hA; exact hM1 i)
      (fun B hB => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB
        exact normBound_sandwichedKrausOp n ℓ hκ0 R r _ _)
      (fun i => by
        simp only [Fin.getElem_fin, List.getElem_ofFn, Fin.val_cast]
        exact hstep ⟨i.val, by simpa using i.isLt⟩)
    simp only [List.length_ofFn] at hb
    refine (hb.mul (normBound_conProj n ℓ 0)).mono ?_
    rw [mul_one, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hsplit : ((List.ofFn K_op).prod - (List.ofFn S_op).prod) * conProj n ℓ 0 =
      ((List.ofFn K_op).prod - (List.ofFn M_op).prod) * conProj n ℓ 0 +
      ((List.ofFn M_op).prod - (List.ofFn S_op).prod) * conProj n ℓ 0 := by
    simp only [Matrix.sub_mul]
    abel
  rw [hsplit]
  simpa only [add_halves] using hhyb1.add hhyb2

end CondensateContainmentAndSandwich

end Cslib.Quantum.CompressedOracle.SecondQuantization
