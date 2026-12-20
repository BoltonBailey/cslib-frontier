/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.CoveringRadius
public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice

import CslibFrontier.Foundations.Analysis.Lattice.SublatticeDet
import CslibFrontier.Foundations.Probability.Gaussian.OffCenterTail
import CslibFrontier.Foundations.Probability.Gaussian.Poisson
import CslibFrontier.Foundations.Probability.Gaussian.Transference
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Banaszczyk covering-radius and cosine-distance transference theorems

This module formalizes Banaszczyk's covering-radius transference theorem ([Banaszczyk1993],
Theorem 2.2, p. 632) and inhomogeneous dual cosine-distance theorem ([Banaszczyk1993],
Theorem 2.3, pp. 632–633), together with the complementary elementary lower bound
`1 / 2 ≤ λ₁(L) · μ(L*)` and the dimension-`1` equality and dimension-`2` `1 / √2` upper bound
for `(2.2)` (sharpness at `ℤ²` in dimension `2` is not separately proved here):

* `Cslib.ForMathlib.ZLattice.half_le_minimum_mul_coveringRadius_dual`:
  `1 / 2 ≤ λ₁(L) · μ(L*)` for every full-rank discrete lattice in positive dimension.
* `Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_eq_half_of_finrank_eq_one`:
  `λ₁(L) · μ(L*) = 1 / 2` in dimension `1` ([Banaszczyk1993], Theorem 2.2 proof, p. 632).
* `Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_le_inv_sqrt_two_of_finrank_eq_two`:
  `λ₁(L) · μ(L*) ≤ 1 / √2` in dimension `2` ([Banaszczyk1993], Theorem 2.2 proof, p. 632).
* `Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_le`:
  `λ₁(L) · μ(L*) ≤ n / 2` for every full-rank discrete lattice in dimension `n ≥ 0`
  ([Banaszczyk1993], Theorem 2.2, p. 632).
* `Cslib.ForMathlib.ZLattice.exists_dual_cos_inner_le_and_norm_mul_infDist_le`:
  for `u ∉ L` (forcing `n = finrank ℝ E ≥ 1`),
  `∃ v ∈ L*, cos (2π ⟪u, v⟫) ≤ 1 / 10 ∧ ‖v‖ · d(u, L) ≤ n`
  ([Banaszczyk1993], Theorem 2.3, pp. 632–633).

For `n ≥ 3` in Theorem (2.2), Banaszczyk's printed equation (15) writes `λ₁(L*) > 2^{-1/2} √n`
where the proof immediately reads it as `μ(L*) > 2^{-1/2} √n` (giving
`(L* + u) ∩ 2^{-1/2} √n B_n = ∅`). In Theorem (2.3) for `n ≥ 2`, we choose `c = 99 / 100` in
`ZLattice.tsum_gaussianWeight_norm_sub_gt_lt` at width `s = d(u, L) / √n` so the strict tail region
`{z ∈ L | c · s · √n < ‖z - u‖}` covers all of `L` without needing a strict-vs-closed ball
boundary perturbation, while keeping the resulting cosine threshold strictly below `1 / 10`.

## Main results

* `Cslib.ForMathlib.ZLattice.half_le_minimum_mul_coveringRadius_dual`: elementary lower bound
  `1 / 2 ≤ λ₁(L) · μ(L*)`.
* `Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_eq_half_of_finrank_eq_one` and
  `Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_le_inv_sqrt_two_of_finrank_eq_two`:
  exact `1 / 2` equality in dimension `1` and `1 / √2` upper bound in dimension `2` (sharpness at
  `ℤ²` in dimension `2` is not separately proved as a theorem).
* `Cslib.ForMathlib.ZLattice.minimum_mul_coveringRadius_dual_le`: Banaszczyk's covering-radius
  transference theorem ([Banaszczyk1993], Theorem 2.2, p. 632).
* `Cslib.ForMathlib.ZLattice.exists_dual_cos_inner_le_and_norm_mul_infDist_le`: Banaszczyk's
  dual inhomogeneous cosine-distance theorem ([Banaszczyk1993], Theorem 2.3, pp. 632–633).

## References

* [W. Banaszczyk, *New Bounds in Some Transference Theorems in the Geometry of
  Numbers*][Banaszczyk1993], *Mathematische Annalen* 296(4), 625–635, 1993 (Theorem 2.2,
  p. 632; Theorem 2.3, pp. 632–633; Lemma 1.5, p. 630; Corollary 1.2, p. 627).
-/

public section

noncomputable section

open Module MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

open ZLattice

namespace Cslib.ForMathlib.ZLattice

section LowerAndLowDim

/-- Complementary elementary transference lower bound: for every full-rank discrete lattice `L`
in a nontrivial finite-dimensional real inner product space `E` (`n = finrank ℝ E ≥ 1`),
`1 / 2 ≤ λ₁(L) * μ(L*)`. Attained with equality in dimension `1`. -/
theorem half_le_minimum_mul_coveringRadius_dual
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    (1 / 2 : ℝ) ≤
      minimum L * coveringRadius (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨v, hvL, hv0, hvnorm⟩ := exists_norm_eq_minimum (ne_bot L)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let u : E := (2 * ‖v‖ ^ 2)⁻¹ • v
  have hinf : (1 / 2 : ℝ) / ‖v‖ ≤ Metric.infDist u (D : Set E) := by
    refine (Metric.le_infDist ⟨0, D.zero_mem⟩).mpr fun w hwD ↦ ?_
    obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hwD v hvL)
    have hmv : ⟪w, v⟫ = (m : ℝ) := by
      simpa only [innerₗ_apply_apply, algebraMap_int_eq, eq_intCast] using hm.symm
    have huv : ⟪u, v⟫ = 1 / 2 := by
      simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hvpos.ne']
    have hhalf : (1 / 2 : ℝ) ≤ |1 / 2 - (m : ℝ)| := by
      rcases le_or_gt m 0 with hm0 | hm0
      · have hmR : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm0
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hmR : (1 : ℝ) ≤ m := Int.cast_one (R := ℝ) ▸ Int.cast_le.mpr hm0
        rw [abs_of_nonpos (by linarith)]
        linarith
    have hcs := abs_real_inner_le_norm (u - w) v
    rw [inner_sub_left, huv, hmv, ← dist_eq_norm] at hcs
    exact (div_le_iff₀ hvpos).mpr (hhalf.trans hcs)
  calc
    (1 / 2 : ℝ) = ‖v‖ * ((1 / 2 : ℝ) / ‖v‖) := by field_simp [hvpos.ne']
    _ ≤ ‖v‖ * Metric.infDist u (D : Set E) := mul_le_mul_of_nonneg_left hinf hvpos.le
    _ ≤ minimum L * coveringRadius D := by
      rw [hvnorm]
      exact mul_le_mul_of_nonneg_left (infDist_le_coveringRadius D u) (minimum_nonneg L)

/-- In dimension `1`, `λ₁(L) * μ(L*) = 1 / 2` ([Banaszczyk1993], Theorem 2.2 proof,
printed p. 632). -/
theorem minimum_mul_coveringRadius_dual_eq_half_of_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (hn : finrank ℝ E = 1) :
    minimum L * coveringRadius (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) = 1 / 2 := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have h1 := one_le_minimum_mul_successiveMinimum_dual L
  have h2 := minimum_mul_successiveMinimum_dual_le L
  rw [hn] at h1 h2
  rw [Nat.cast_one] at h2
  rw [successiveMinimum_one D (ne_bot D)] at h1 h2
  rw [coveringRadius_eq_half_mul_minimum_of_finrank_eq_one D hn]
  linarith

/-- In dimension `2`, `λ₁(L) * μ(L*) ≤ 2 ^ (-1 / 2) = 1 / √2 < 1` ([Banaszczyk1993],
Theorem 2.2 proof, printed p. 632). -/
theorem minimum_mul_coveringRadius_dual_le_inv_sqrt_two_of_finrank_eq_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (hn : finrank ℝ E = 2) :
    minimum L * coveringRadius (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) ≤
      1 / Real.sqrt 2 := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  obtain ⟨b, hb0, hb_le, hinner⟩ :=
    exists_reduced_basis_of_finrank_eq_two ((ZLattice.rank ℝ L).trans hn)
  let v : E := (b 0 : E)
  let v₂ : E := (b 1 : E)
  have hv0 : v ≠ 0 := fun h ↦ b.ne_zero 0 (Subtype.ext h)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let t : ℝ := ⟪v₂, v⟫ / ‖v‖ ^ 2
  let v₂_perp : E := v₂ - t • v
  have hv₂_eq : v₂ = t • v + v₂_perp := (add_sub_cancel _ _).symm
  have ht_abs : |t| ≤ 1 / 2 := by
    dsimp only [t]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hvpos),
      div_le_div_iff₀ (sq_pos_of_pos hvpos) zero_lt_two, one_mul, mul_comm]
    simpa only [v, v₂, real_inner_comm (b 1 : E) (b 0 : E)] using hinner
  have horth : ⟪v₂_perp, v⟫ = 0 := by
    simp only [v₂_perp, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, t]
    field_simp [hvpos.ne']
    ring
  have hperp0 : v₂_perp ≠ 0 := fun h0 ↦ by
    have h1 : ‖v₂‖ = |t| * ‖v‖ := by
      rw [hv₂_eq, h0, add_zero, norm_smul, Real.norm_eq_abs]
    nlinarith
  have hperp_pos : 0 < ‖v₂_perp‖ := norm_pos_iff.mpr hperp0
  let w₂ : E := (‖v₂_perp‖ ^ 2)⁻¹ • v₂_perp
  let w_perp : E := (‖v‖ ^ 2)⁻¹ • v
  let w₁ : E := (-t) • w₂ + w_perp
  have hmemD {w : E} (m₀ m₁ : ℤ) (h0 : ⟪w, v⟫ = (m₀ : ℝ)) (h1 : ⟪w, v₂⟫ = (m₁ : ℝ)) :
      w ∈ D := fun x hx ↦ by
    have hx' := congrArg (Subtype.val : L → E) (b.sum_repr ⟨x, hx⟩).symm
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul,
      ← Int.cast_smul_eq_zsmul ℝ] at hx'
    refine Submodule.mem_one.mpr ⟨b.repr ⟨x, hx⟩ 0 * m₀ + b.repr ⟨x, hx⟩ 1 * m₁, ?_⟩
    change ((b.repr ⟨x, hx⟩ 0 * m₀ + b.repr ⟨x, hx⟩ 1 * m₁ : ℤ) : ℝ) = ⟪w, x⟫
    conv_rhs => rw [hx']
    simp only [inner_add_right, real_inner_smul_right,
      show (b 0 : E) = v from rfl, show (b 1 : E) = v₂ from rfl, h0, h1]
    push_cast
    ring
  have hw₂_v : ⟪w₂, v⟫ = 0 := by simp only [w₂, real_inner_smul_left, horth, mul_zero]
  have hw₁_v : ⟪w₁, v⟫ = 1 := by
    simp only [w₁, inner_add_left, real_inner_smul_left, hw₂_v, mul_zero, zero_add,
      w_perp, real_inner_self_eq_norm_sq]
    field_simp [hvpos.ne']
  have hw₂D : w₂ ∈ D := hmemD 0 1 (by simpa only [Int.cast_zero] using hw₂_v) <| by
    rw [hv₂_eq, inner_add_right, real_inner_smul_right, hw₂_v, mul_zero, zero_add]
    simp only [w₂, real_inner_smul_left, real_inner_self_eq_norm_sq, Int.cast_one]
    field_simp [hperp_pos.ne']
  have hw₁D : w₁ ∈ D := hmemD 1 0 (by simpa only [Int.cast_one] using hw₁_v) <| by
    rw [hv₂_eq, inner_add_right, real_inner_smul_right, hw₁_v, mul_one]
    simp only [w₁, w_perp, w₂, inner_add_left, real_inner_smul_left, real_inner_comm v₂_perp v,
      horth, mul_zero, add_zero, real_inner_self_eq_norm_sq, Int.cast_zero]
    field_simp [hperp_pos.ne']
    ring
  have horth_w : ⟪w_perp, w₂⟫ = 0 := by
    simp only [w_perp, w₂, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm v₂_perp v, horth, mul_zero]
  have hinv_norm {x : E} (hx : x ≠ 0) : ‖(‖x‖ ^ 2)⁻¹ • x‖ = ‖x‖⁻¹ := by
    have hxpos := norm_pos_iff.mpr hx
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hxpos)),
      sq, mul_inv, mul_assoc, inv_mul_cancel₀ hxpos.ne', mul_one]
  have hnorm_w : ‖w₂‖ ≤ ‖w₁‖ := by
    have hge : (1 - t ^ 2) * ‖v‖ ^ 2 ≤ ‖v₂_perp‖ ^ 2 := by
      have hsq : ‖v₂‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 + ‖v₂_perp‖ ^ 2 := by
        rw [hv₂_eq, norm_add_sq_real, real_inner_smul_left, real_inner_comm v₂_perp v, horth,
          mul_zero, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      nlinarith [sq_le_sq₀ (norm_nonneg v) (norm_nonneg v₂) |>.mpr hb_le]
    have hmul : (1 - t ^ 2) * ‖w₂‖ ^ 2 ≤ ‖w_perp‖ ^ 2 := by
      rw [show ‖w₂‖ = ‖v₂_perp‖⁻¹ from hinv_norm hperp0, show ‖w_perp‖ = ‖v‖⁻¹ from hinv_norm hv0,
        inv_pow, inv_pow, ← one_div, ← one_div, mul_one_div,
        div_le_div_iff₀ (sq_pos_of_pos hperp_pos) (sq_pos_of_pos hvpos)]
      linarith
    have hw₁_sq : ‖w₁‖ ^ 2 = t ^ 2 * ‖w₂‖ ^ 2 + ‖w_perp‖ ^ 2 := by
      rw [show w₁ = (-t) • w₂ + w_perp from rfl, norm_add_sq_real, real_inner_smul_left,
        real_inner_comm w_perp w₂, horth_w, mul_zero, mul_zero, add_zero, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, neg_sq]
    exact le_of_sq_le_sq (by nlinarith) (norm_nonneg w₁)
  have hcov := coveringRadius_le_div_sqrt_two_of_finrank_eq_two D hn hw₁D hw₂D
    (smul_ne_zero (inv_ne_zero (sq_pos_of_pos hperp_pos).ne') hperp0) horth_w
    (by simpa only [abs_neg] using ht_abs) rfl hnorm_w
  rw [show ‖w_perp‖ = (minimum L)⁻¹ from hb0 ▸ hinv_norm hv0, inv_eq_one_div, div_div] at hcov
  calc
    minimum L * coveringRadius D
      ≤ minimum L * (1 / (minimum L * Real.sqrt 2)) :=
        mul_le_mul_of_nonneg_left hcov (minimum_nonneg L)
    _ = 1 / Real.sqrt 2 := by
        rw [← hb0, mul_one_div]
        simpa only [mul_one] using mul_div_mul_left (1 : ℝ) (Real.sqrt 2) hvpos.ne'

end LowerAndLowDim

section Theorem22

private theorem one_div_sqrt_two_pi_lt_inv_sqrt_two :
    1 / Real.sqrt (2 * Real.pi) < 1 / Real.sqrt 2 := by
  refine div_lt_div_of_pos_left zero_lt_one (Real.sqrt_pos.mpr zero_lt_two) ?_
  exact Real.sqrt_lt_sqrt zero_lt_two.le (by linarith [Real.pi_gt_three])

private theorem banaszczyk_cov_const_cube_lt_quarter :
    ((1 / Real.sqrt 2) * Real.sqrt (2 * Real.pi * Real.exp 1) *
      Real.exp (-Real.pi * (1 / Real.sqrt 2) ^ 2)) ^ 3 < 1 / 4 := by
  rw [show (1 / Real.sqrt 2) ^ 2 = 1 / 2 by rw [one_div_pow, Real.sq_sqrt zero_le_two]]
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have he_gt : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hnum : (16 * (3.15 : ℝ) ^ 3) ^ 4 < (2.718 : ℝ) ^ 25 := by norm_num
  real_log [hpi_gt, hpi_lt, he_gt, hnum]

private theorem gaussianMass_lt_of_lt_infDist
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : ℝ} (hs : 0 < s) {u : E} {c : ℝ} (hc : 1 / Real.sqrt (2 * Real.pi) < c)
    (hinf : c * s * Real.sqrt (finrank ℝ E) < Metric.infDist u (L : Set E)) :
    gaussianMass L s u <
      (c * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * c ^ 2)) ^ finrank ℝ E *
        gaussianMass L s 0 := by
  have huniv : {z : L | c * s * Real.sqrt (finrank ℝ E) < ‖(z : E) - u‖} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun z ↦ by
      rw [Set.mem_ofPred_eq, ← dist_eq_norm, dist_comm]
      exact hinf.trans_le (Metric.infDist_le_dist_of_mem z.property)
  have htail := tsum_gaussianWeight_norm_sub_gt_lt L s hs u c hc
  rwa [huniv, tsum_univ (fun z : L ↦ gaussianWeight s ((z : E) - u))] at htail

/-- **Banaszczyk's covering-radius transference theorem** ([Banaszczyk1993], Theorem 2.2,
printed p. 632): for every full-rank discrete lattice `L` in a finite-dimensional real inner
product space `E` of dimension `n = finrank ℝ E` (including `n = 0`),
`λ₁(L) * μ(L*) ≤ n / 2`. -/
theorem minimum_mul_coveringRadius_dual_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    minimum L * coveringRadius (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) ≤
      (finrank ℝ E : ℝ) / 2 := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  rcases Nat.lt_trichotomy (finrank ℝ E) 2 with hn2 | hn2 | hn3
  · rcases Nat.lt_trichotomy (finrank ℝ E) 1 with hn0 | hn1 | hn1'
    · have : Subsingleton E := finrank_zero_iff.mp (Nat.lt_one_iff.mp hn0)
      rw [Subsingleton.elim L ⊥, minimum_bot, coveringRadius_eq_zero_of_subsingleton,
        Nat.lt_one_iff.mp hn0, Nat.cast_zero, zero_div, mul_zero]
    · rw [minimum_mul_coveringRadius_dual_eq_half_of_finrank_eq_one L hn1, hn1, Nat.cast_one]
    · omega
  · have h2 := minimum_mul_coveringRadius_dual_le_inv_sqrt_two_of_finrank_eq_two L hn2
    have hsqrt : 1 / Real.sqrt 2 ≤ (finrank ℝ E : ℝ) / 2 := by
      rw [hn2, Nat.cast_ofNat, div_self two_ne_zero]
      exact div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by norm_num)) (Real.sqrt_nonneg 2)
    exact h2.trans hsqrt
  · have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
    have hcov_pos : 0 < coveringRadius D := coveringRadius_pos D
    by_contra! hgt
    let c : ℝ := 1 / Real.sqrt 2
    have hc : 1 / Real.sqrt (2 * Real.pi) < c := one_div_sqrt_two_pi_lt_inv_sqrt_two
    have hsqrt_pos : 0 < Real.sqrt (finrank ℝ E) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hgap : c * Real.sqrt (finrank ℝ E) / coveringRadius D <
        minimum L / (c * Real.sqrt (finrank ℝ E)) := by
      rw [div_lt_div_iff₀ hcov_pos (by positivity)]
      have hsq : (c * Real.sqrt (finrank ℝ E)) ^ 2 = (finrank ℝ E : ℝ) / 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        simp only [c, one_div, inv_pow, Real.sq_sqrt zero_le_two]
        ring
      nlinarith
    obtain ⟨s, hs_gt, hs_lt⟩ := exists_between hgap
    have hs : 0 < s := (div_pos (by positivity) hcov_pos).trans hs_gt
    have hs' : 0 < 1 / s := one_div_pos.mpr hs
    have hR₁ : c * s * Real.sqrt (finrank ℝ E) < minimum L := by
      linarith [(lt_div_iff₀ (by positivity : 0 < c * Real.sqrt (finrank ℝ E))).mp hs_lt]
    have hR₂ : c * (1 / s) * Real.sqrt (finrank ℝ E) < coveringRadius D := by
      rw [mul_one_div, mul_comm _ (Real.sqrt _), ← mul_div_assoc, div_lt_iff₀ hs]
      linarith [(div_lt_iff₀ hcov_pos).mp hs_gt]
    obtain ⟨u, hu⟩ := (lt_coveringRadius_iff D).mp hR₂
    have hupp := gaussianMass_lt_of_lt_infDist D hs' hc hu
    let C : ℝ := c * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * c ^ 2)
    have hC_pow : C ^ finrank ℝ E ≤ C ^ 3 :=
      pow_le_pow_of_le_one (by positivity) (banaszczykConstant_lt_one hc).le hn3
    have hC3 : C ^ 3 < 1 / 4 := banaszczyk_cov_const_cube_lt_quarter
    have htail_sub : {v : L | v ≠ 0} ⊆
        {v : L | c * s * Real.sqrt (finrank ℝ E) < ‖(v : E) - 0‖} := fun v hv ↦ by
      rw [Set.mem_ofPred_eq, sub_zero]
      exact hR₁.trans_le (minimum_le_norm v.property fun h0 ↦ hv (Subtype.ext h0))
    have hsumL : Summable (fun v : L ↦ gaussianWeight s (v : E)) := by
      simpa only [sub_zero] using summable_gaussianWeight L s hs 0
    have hL_mass : gaussianMass L s 0 - 1 < C ^ finrank ℝ E * gaussianMass L s 0 := by
      rw [gaussianMass_zero_sub_one_eq_tsum L s hs]
      refine lt_of_le_of_lt ((hsumL.subtype _).tsum_le_tsum_of_inj
        (Set.inclusion htail_sub) (Set.inclusion_injective htail_sub)
        (fun _ _ ↦ (gaussianWeight_pos _ _).le) (fun _ ↦ by simp only [sub_zero, le_rfl])
        ((summable_gaussianWeight L s hs 0).subtype _))
        (tsum_gaussianWeight_norm_sub_gt_lt L s hs 0 c hc)
    have hdual_le : gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) D)
        (1 / (1 / s)) 0 - 1 ≤ 1 / 3 := by
      rw [dualSubmodule_dualSubmodule L, one_div_one_div]
      have : C ^ finrank ℝ E * gaussianMass L s 0 ≤ 1 / 4 * gaussianMass L s 0 :=
        mul_le_mul_of_nonneg_right (hC_pow.trans hC3.le) (gaussianMass_pos L s hs 0).le
      linarith
    have hdiv := gaussianMass_div_le_of_dual_mass_le D (1 / s) hs' (1 / 3) (by norm_num)
      hdual_le 0 u
    rw [div_le_iff₀ (gaussianMass_pos D (1 / s) hs' u)] at hdiv
    norm_num at hdiv
    rw [one_div] at hupp
    have hm0 := gaussianMass_pos D (1 / s) hs' 0
    rw [one_div] at hm0
    have : C ^ finrank ℝ E * gaussianMass D s⁻¹ 0 ≤ 1 / 4 * gaussianMass D s⁻¹ 0 :=
      mul_le_mul_of_nonneg_right (hC_pow.trans hC3.le) hm0.le
    linarith

end Theorem22

section Theorem23

private theorem banaszczyk_23_const_sq_lt :
    21 * ((99 / 100 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) *
      Real.exp (-Real.pi * (99 / 100 : ℝ) ^ 2)) ^ 2 < 1 := by
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hnum : 21 * (99 / 100 : ℝ) ^ 2 * 2 * 3.15 < (2.7 : ℝ) ^ 5 := by norm_num
  real_log [hpi_gt, hpi_lt, he_gt, hnum]

private theorem exists_dual_cos_inner_le_of_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : finrank ℝ E = 1) {u : E} (hu : u ∉ L) :
    ∃ v ∈ LinearMap.BilinForm.dualSubmodule (innerₗ E) L,
      Real.cos (2 * Real.pi * ⟪u, v⟫) ≤ 1 / 10 ∧
        ‖v‖ * Metric.infDist u (L : Set E) ≤ (finrank ℝ E : ℝ) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  obtain ⟨v₀, hv₀0, hL_eq⟩ :=
    exists_eq_span_singleton_of_finrank_eq_one ((ZLattice.rank ℝ L).trans hn)
  have hv₀L : v₀ ∈ L := hL_eq ▸ Submodule.mem_span_singleton_self v₀
  have hv₀pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀0
  let w₀ : E := (‖v₀‖ ^ 2)⁻¹ • v₀
  have hw₀D : w₀ ∈ D := fun x hx ↦ by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.mp (hL_eq ▸ hx)
    refine Submodule.mem_one.mpr ⟨m, ?_⟩
    simp only [w₀, innerₗ_apply_apply, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, algebraMap_int_eq, eq_intCast]
    field_simp [hv₀pos.ne']
  have hspan : Submodule.span ℝ {v₀} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv₀0, hn])
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : u ∈ _)
  let k : ℤ := round r
  let δ : ℝ := r - k
  have hδ_le : |δ| ≤ 1 / 2 := abs_sub_round r
  have hδ0 : δ ≠ 0 := fun h0 ↦ hu <| by
    rw [show r = (k : ℝ) from sub_eq_zero.mp h0, Int.cast_smul_eq_zsmul]
    exact L.smul_mem k hv₀L
  have hδ_pos : 0 < |δ| := abs_pos.mpr hδ0
  let m : ℕ := ⌊1 / (2 * |δ|)⌋₊
  have hm_ge1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr <|
    Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div (by positivity)).mpr (by linarith))
  have hmδ_le : (m : ℝ) * |δ| ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hδ_pos.le).trans_eq
      (by field_simp [hδ_pos.ne'])
  have hmδ_ge : 1 / 4 < (m : ℝ) * |δ| := by
    have h1 : 1 < ((m : ℝ) + 1) * (2 * |δ|) :=
      (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one (1 / (2 * |δ|)))
    nlinarith
  refine ⟨(m : ℤ) • w₀, D.smul_mem (m : ℤ) hw₀D, ?_, ?_⟩
  · have hinner : ⟪r • v₀, (m : ℤ) • w₀⟫ = (m : ℝ) * k + (m : ℝ) * δ := by
      simp only [w₀, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [show r = k + δ from (add_sub_cancel _ _).symm]
      field_simp [hv₀pos.ne']
    rw [hinner, mul_add, add_comm, mul_comm (2 * Real.pi) ((m : ℝ) * k),
      show (m : ℝ) * (k : ℝ) = (((m : ℤ) * k : ℤ) : ℝ) from by rw [Int.cast_mul, Int.cast_natCast],
      Real.cos_add_int_mul_two_pi, ← Real.cos_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos zero_lt_two, abs_of_pos Real.pi_pos, abs_of_nonneg (Nat.cast_nonneg m)]
    exact (Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])).trans (by norm_num)
  · have hinf_le : Metric.infDist (r • v₀) (L : Set E) ≤ |δ| * ‖v₀‖ := by
      refine (Metric.infDist_le_dist_of_mem (L.smul_mem k hv₀L)).trans_eq ?_
      rw [dist_eq_norm, ← Int.cast_smul_eq_zsmul ℝ, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have hnorm_v : ‖(m : ℤ) • w₀‖ = (m : ℝ) / ‖v₀‖ := by
      simp only [w₀, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ m),
        abs_of_pos (inv_pos.mpr (sq_pos_of_pos hv₀pos))]
      field_simp [hv₀pos.ne']
    rw [hnorm_v, hn, Nat.cast_one]
    calc
      (m : ℝ) / ‖v₀‖ * Metric.infDist (r • v₀) (L : Set E)
        ≤ (m : ℝ) / ‖v₀‖ * (|δ| * ‖v₀‖) := mul_le_mul_of_nonneg_left hinf_le (by positivity)
      _ = (m : ℝ) * |δ| := by field_simp [hv₀pos.ne']
      _ ≤ 1 := by linarith

/-- **Banaszczyk's inhomogeneous dual cosine-distance transference theorem** ([Banaszczyk1993],
Theorem 2.3, printed pp. 632–633): for every full-rank discrete lattice `L` in a finite-dimensional
real inner product space `E` and every `u ∉ L` (forcing `n = finrank ℝ E ≥ 1`), there exists
`v ∈ L*` such that `cos (2π ⟪u, v⟫) ≤ 1 / 10` and `‖v‖ * Metric.infDist u (L : Set E) ≤ n`. -/
theorem exists_dual_cos_inner_le_and_norm_mul_infDist_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {u : E} (hu : u ∉ L) :
    ∃ v ∈ LinearMap.BilinForm.dualSubmodule (innerₗ E) L,
      Real.cos (2 * Real.pi * ⟪u, v⟫) ≤ 1 / 10 ∧
        ‖v‖ * Metric.infDist u (L : Set E) ≤ (finrank ℝ E : ℝ) := by
  have : Nontrivial E := ⟨⟨u, 0, fun h0 ↦ hu (h0 ▸ L.zero_mem)⟩⟩
  have hnpos : 0 < finrank ℝ E := Module.finrank_pos
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hnpos) with hn1 | hn2
  · exact exists_dual_cos_inner_le_of_finrank_eq_one L hn1.symm hu
  · classical
    let _ : MeasurableSpace E := borel E
    have _ : BorelSpace E := ⟨rfl⟩
    let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
    have : DiscreteTopology D := discreteTopology_dualSubmodule L
    have : IsZLattice ℝ D := isZLattice_dualSubmodule L
    have hclosed : IsClosed (L : Set E) := L.toAddSubgroup.isClosed_of_discreteTopology
    let d : ℝ := Metric.infDist u (L : Set E)
    have hd_pos : 0 < d := (hclosed.notMem_iff_infDist_pos ⟨0, L.zero_mem⟩).mp hu
    have hsqrt_pos : 0 < Real.sqrt (finrank ℝ E) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hnpos)
    let s : ℝ := d / Real.sqrt (finrank ℝ E)
    have hs : 0 < s := div_pos hd_pos hsqrt_pos
    have hs' : 0 < 1 / s := one_div_pos.mpr hs
    let c : ℝ := 99 / 100
    have hc : 1 / Real.sqrt (2 * Real.pi) < c :=
      one_div_sqrt_two_pi_lt_inv_sqrt_two.trans ((div_lt_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mpr
        (by dsimp only [c]; nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]))
    let C : ℝ := c * Real.sqrt (2 * Real.pi * Real.exp 1) * Real.exp (-Real.pi * c ^ 2)
    have hC_pow : C ^ finrank ℝ E ≤ C ^ 2 :=
      pow_le_pow_of_le_one (by positivity) (banaszczykConstant_lt_one hc).le hn2
    have hC2 : 21 * C ^ 2 < 1 := banaszczyk_23_const_sq_lt
    have htail_L := gaussianMass_lt_of_lt_infDist L hs hc <| by
      rw [show c * s * Real.sqrt (finrank ℝ E) = c * d from by
        simp only [s]
        field_simp [hsqrt_pos.ne']]
      exact mul_lt_of_lt_one_left hd_pos (by norm_num [c])
    rw [gaussianMass_eq_tsum_dual_cos L s hs u, gaussianMass_zero_poisson_eq L s hs, mul_left_comm]
      at htail_L
    have hcos_upp :
        (∑' w : D, gaussianWeight (1 / s) (w : E) * Real.cos (2 * Real.pi * ⟪u, (w : E)⟫)) <
          C ^ finrank ℝ E * gaussianMass D (1 / s) 0 :=
      lt_of_mul_lt_mul_left htail_L (div_pos (pow_pos hs _) (covolume_pos L volume)).le
    have hcd : c * (1 / s) * Real.sqrt (finrank ℝ E) * d ≤ (finrank ℝ E : ℝ) := by
      rw [show s = d / Real.sqrt (finrank ℝ E) from rfl]
      field_simp [hd_pos.ne', hsqrt_pos.ne']
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num [c])
    by_contra! hbad
    let T : Set D := {w : D | c * (1 / s) * Real.sqrt (finrank ℝ E) < ‖(w : E) - 0‖}
    have hsumD : Summable (fun w : D ↦ gaussianWeight (1 / s) (w : E)) := by
      simpa only [sub_zero] using summable_gaussianWeight D (1 / s) hs' 0
    let f : D → ℝ := fun w ↦
      gaussianWeight (1 / s) (w : E) * Real.cos (2 * Real.pi * ⟪u, (w : E)⟫)
    have hsumf : Summable f := Summable.of_norm_bounded hsumD fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianWeight_pos _ _).le]
      exact mul_le_of_le_one_right (gaussianWeight_pos _ _).le (Real.abs_cos_le_one _)
    have hpt (w : D) :
        (1 / 10 : ℝ) * gaussianWeight (1 / s) (w : E) -
          (11 / 10 : ℝ) * T.indicator (fun z : D ↦ gaussianWeight (1 / s) (z : E)) w ≤ f w := by
      by_cases hw : w ∈ T
      · rw [Set.indicator_of_mem hw]
        nlinarith [Real.neg_one_le_cos (2 * Real.pi * ⟪u, (w : E)⟫),
          gaussianWeight_pos (1 / s) (w : E)]
      · have hw_le : ‖(w : E)‖ ≤ c * (1 / s) * Real.sqrt (finrank ℝ E) := by
          simpa only [T, Set.mem_ofPred_eq, sub_zero, not_lt] using hw
        have hcos_gt : 1 / 10 < Real.cos (2 * Real.pi * ⟪u, (w : E)⟫) := by_contra fun hle ↦
          (hbad (w : E) w.property (not_lt.mp hle)).not_ge
            ((mul_le_mul_of_nonneg_right hw_le hd_pos.le).trans hcd)
        rw [Set.indicator_of_notMem hw, mul_zero, sub_zero]
        nlinarith [gaussianWeight_pos (1 / s) (w : E)]
    have hsum_lhs : (1 / 10 : ℝ) * gaussianMass D (1 / s) 0 -
        (11 / 10 : ℝ) * ∑' w : T, gaussianWeight (1 / s) ((w.val : E) - 0) ≤ ∑' w : D, f w := by
      have hts := Summable.tsum_le_tsum hpt
        ((hsumD.mul_left _).sub ((hsumD.indicator T).mul_left _)) hsumf
      rw [Summable.tsum_sub (hsumD.mul_left _) ((hsumD.indicator T).mul_left _), tsum_mul_left,
        tsum_mul_left, ← tsum_subtype T] at hts
      simpa only [gaussianMass, sub_zero] using hts
    have hT_lt := tsum_gaussianWeight_norm_sub_gt_lt D (1 / s) hs' 0 c hc
    have hlow :
        (1 / 10 - 11 / 10 * C ^ finrank ℝ E) * gaussianMass D (1 / s) 0 < ∑' w : D, f w := by
      change (∑' w : T, gaussianWeight (1 / s) ((w : E) - 0)) <
        C ^ finrank ℝ E * gaussianMass D (1 / s) 0 at hT_lt
      linarith
    have hcmp := lt_of_mul_lt_mul_right (hlow.trans hcos_upp) (gaussianMass_pos D (1 / s) hs' 0).le
    linarith

end Theorem23

end Cslib.ForMathlib.ZLattice
