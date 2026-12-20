/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice

import CslibFrontier.Foundations.Probability.Gaussian.OffCenterTail
import CslibFrontier.Foundations.Probability.Gaussian.Poisson
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# First-and-last successive-minimum transference bounds

This module proves the `i = 1` first-and-last successive-minimum transference bounds
`1 ≤ λ₁(L) · λ_n(L*) ≤ n` for full-rank discrete Euclidean lattices as a foundational intermediate
step toward `#1213` (after [Banaszczyk1993], Theorem 2.1).

The general-index transference theorem `[Banaszczyk1993]`, Theorem 2.1 states
`1 ≤ λ_i(L) · λ_{n - i + 1}(L*) ≤ n` for all `1 ≤ i ≤ n`, which is **not** proved or claimed here;
these results formalize only the `i = 1` first-and-last case and are not registered as a cited
headline in `CslibFrontierResults/`.

## Main results

* `Cslib.ForMathlib.ZLattice.one_le_minimum_mul_successiveMinimum_dual`: `i = 1` lower bound
  `1 ≤ λ₁(L) * λ_n(L*)` for full-rank discrete lattices in positive dimension (`[Nontrivial E]`).
* `Cslib.ForMathlib.ZLattice.minimum_mul_successiveMinimum_dual_le`: `i = 1` upper bound
  `λ₁(L) * λ_n(L*) ≤ n` for full-rank discrete lattices in every finite dimension `n ≥ 0`.

## References

* [Banaszczyk1993]: W. Banaszczyk, *New Bounds in Some Transference Theorems in the Geometry of
  Numbers*, Math. Ann. 296 (1993). `manual/sources.md` currently records local primary-source
  verification only for Lemma 1.5(ii) (printed p. 630), used in the proof via
  `ZLattice.tsum_gaussianWeight_norm_sub_gt_lt`; Theorem 2.1 has not been verified locally in
  `manual/sources.md` and is not claimed as a registered headline here.
-/

public section

noncomputable section

open Module MeasureTheory ProbabilityTheory ZLattice
open scoped RealInnerProductSpace

namespace Cslib.ForMathlib.ZLattice

/-- Foundation step toward `#1213` (the `i = 1` first-and-last successive-minimum lower bound
`1 ≤ λ₁(L) · λ_n(L*)`, after [Banaszczyk1993], Theorem 2.1; not the full general-index bound
`1 ≤ λ_i(L) · λ_{n - i + 1}(L*) ≤ n` for all `1 ≤ i ≤ n`, which is not claimed here): for every
full-rank discrete lattice `L` in a nontrivial finite-dimensional real inner product space `E` of
dimension `n = finrank ℝ E ≥ 1`, `1 ≤ λ₁(L) * λ_n(L*)`.

Note: `manual/sources.md` currently records local verification only for [Banaszczyk1993],
Lemma 1.5(ii); this `i = 1` transference step is not registered in `CslibFrontierResults/`. -/
theorem one_le_minimum_mul_successiveMinimum_dual
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    1 ≤ minimum L *
      successiveMinimum (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (finrank ℝ E) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨v, hvL, hv0, hvnorm⟩ := exists_norm_eq_minimum (ne_bot L)
  obtain ⟨w, hw_li, hwD, hwnorm⟩ :=
    exists_linearIndependent_norm_le_successiveMinimum D (le_refl (finrank ℝ E))
  have hspan : Submodule.span ℝ (Set.range w) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hw_li, Fintype.card_fin])
  obtain ⟨i, hi⟩ := exists_one_le_mul_of_dual hspan hwD hvL hv0
  calc
    (1 : ℝ) ≤ ‖w i‖ * ‖v‖ := hi
    _ = ‖v‖ * ‖w i‖ := mul_comm _ _
    _ ≤ minimum L * successiveMinimum D (finrank ℝ E) := by
      rw [hvnorm]
      exact mul_le_mul_of_nonneg_left (hwnorm i) (minimum_nonneg L)

/-- Vectors of `L` of norm at most `R < λ_n(L)` cannot span the ambient space `E`. -/
private theorem span_short_ne_top_of_lt_successiveMinimum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < successiveMinimum L (finrank ℝ E)) :
    Submodule.span ℝ {w : E | w ∈ L ∧ ‖w‖ ≤ R} ≠ ⊤ := by
  intro htop
  obtain ⟨B, hBA, hspB, hliB⟩ := exists_linearIndependent ℝ {w : E | w ∈ L ∧ ‖w‖ ≤ R}
  have := hliB.finite
  have : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card B = finrank ℝ E := by
    rw [← finrank_span_eq_card hliB, Subtype.range_coe, hspB, htop, finrank_top]
  let eB : Fin (finrank ℝ E) ≃ B := (Fintype.equivFinOfCardEq hcard).symm
  have hle := successiveMinimum_le_of_linearIndependent (hliB.comp eB eB.injective)
    (fun i ↦ (hBA (eB i).property).1) hR0 (fun i ↦ (hBA (eB i).property).2)
  exact hR.not_ge hle

private theorem one_div_sqrt_two_pi_lt_three_fifths :
    1 / Real.sqrt (2 * Real.pi) < (3 / 5 : ℝ) := by
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hsq : (1 : ℝ) ^ 2 < ((3 / 5 : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [Real.pi_gt_three]
  nlinarith [Real.sqrt_nonneg (2 * Real.pi)]

private theorem banaszczyk_pair_sq_lt_one :
    ((3 / 5 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) *
        Real.exp (-Real.pi * (3 / 5 : ℝ) ^ 2)) ^ 2 +
      2 * ((5 / 6 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) *
        Real.exp (-Real.pi * (5 / 6 : ℝ) ^ 2)) ^ 2 < 1 := by
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have he_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h1 : ((3 / 5 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) *
      Real.exp (-Real.pi * (3 / 5 : ℝ) ^ 2)) ^ 2 < 2 / 3 := by
    have hnum : ((27 / 25 : ℝ) * 3.15) ^ 4 < (2.7 : ℝ) ^ 5 := by norm_num
    real_log [hpi_gt, hpi_lt, he_gt, hnum]
  have h2 : 2 * ((5 / 6 : ℝ) * Real.sqrt (2 * Real.pi * Real.exp 1) *
      Real.exp (-Real.pi * (5 / 6 : ℝ) ^ 2)) ^ 2 < 1 / 3 := by
    have hnum : ((25 / 3 : ℝ) * 3.15) ^ 3 < (2.7 : ℝ) ^ 10 := by norm_num
    real_log [hpi_gt, hpi_lt, he_gt, hnum]
  linarith

/-- In dimension one, the product of the first minima of a full-rank discrete lattice and its dual
is at most `1` (hence equals `1`). -/
private theorem minimum_mul_successiveMinimum_dual_le_of_finrank_eq_one
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : finrank ℝ E = 1) :
    minimum L *
      successiveMinimum (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (finrank ℝ E) ≤
      (finrank ℝ E : ℝ) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  obtain ⟨v, hvL, hv0, hvnorm⟩ := exists_norm_eq_minimum (ne_bot L)
  have hspan : Submodule.span ℝ {v} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv0, hn])
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let w : E := (‖v‖ ^ 2)⁻¹ • v
  have hw0 : w ≠ 0 := smul_ne_zero (inv_ne_zero (sq_pos_of_pos hvpos).ne') hv0
  have hwD : w ∈ D := fun u hu ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_top : u ∈ _)
    set k : ℤ := ⌊r⌋
    have hfr : r - k = 0 := by
      by_contra hne
      have hmem : (r - k) • v ∈ L := by
        simpa only [sub_smul, Int.cast_smul_eq_zsmul] using L.sub_mem hu (L.smul_mem k hvL)
      have hle := minimum_le_norm hmem (smul_ne_zero hne hv0)
      rw [← hvnorm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le r))]
        at hle
      nlinarith [Int.lt_floor_add_one r]
    refine Submodule.mem_one.mpr ⟨k, ?_⟩
    rw [sub_eq_zero.mp hfr]
    simp only [w, innerₗ_apply_apply, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, algebraMap_int_eq, eq_intCast]
    field_simp [hvpos.ne']
  rw [hn, Nat.cast_one, successiveMinimum_one D (ne_bot D), ← hvnorm]
  calc
    ‖v‖ * minimum D ≤ ‖v‖ * ‖w‖ := mul_le_mul_of_nonneg_left (minimum_le_norm hwD hw0) hvpos.le
    _ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hvpos))]
      field_simp [hvpos.ne']

/-- Poisson lower bound on `gaussianMass L s c` for vectors `c` orthogonal to all short dual
lattice vectors: if `W` is a real subspace containing `{w ∈ L* | ‖w‖ ≤ c₂ * (1 / s) * √n}` with
`c₂ > 1 / √(2π)`, then every `c ∈ Wᗮ` satisfies
`(1 - 2 * C(c₂)^n) * gaussianMass L s 0 < gaussianMass L s c`. -/
private theorem gaussianMass_gt_of_mem_orthogonal_dual
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {s c₂ : ℝ} (hs : 0 < s) (hc₂ : 1 / Real.sqrt (2 * Real.pi) < c₂)
    {W : Submodule ℝ E}
    (hW : ∀ w ∈ LinearMap.BilinForm.dualSubmodule (innerₗ E) L,
      ‖w‖ ≤ c₂ * (1 / s) * Real.sqrt (finrank ℝ E) → w ∈ W)
    {c : E} (hc : c ∈ Wᗮ) :
    (1 - 2 * (c₂ * Real.sqrt (2 * Real.pi * Real.exp 1) *
        Real.exp (-Real.pi * c₂ ^ 2)) ^ finrank ℝ E) * gaussianMass L s 0 <
      gaussianMass L s c := by
  classical
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  let Tail : Set D := {w : D | c₂ * (1 / s) * Real.sqrt (finrank ℝ E) < ‖(w : E) - 0‖}
  have hs' : 0 < 1 / s := one_div_pos.mpr hs
  have hsumD : Summable (fun w : D ↦ gaussianWeight (1 / s) ((w : E) - 0)) :=
    summable_gaussianWeight D (1 / s) hs' 0
  have hsum_cos : Summable (fun w : D ↦
      gaussianWeight (1 / s) (w : E) * Real.cos (2 * Real.pi * ⟪c, (w : E)⟫)) :=
    Summable.of_norm_bounded (by simpa only [sub_zero] using hsumD) fun w ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianWeight_pos _ _).le]
      exact mul_le_of_le_one_right (gaussianWeight_pos _ _).le (Real.abs_cos_le_one _)
  have hpt (w : D) :
      gaussianWeight (1 / s) ((w : E) - 0) -
        2 * Tail.indicator (fun z : D ↦ gaussianWeight (1 / s) ((z : E) - 0)) w ≤
        gaussianWeight (1 / s) (w : E) * Real.cos (2 * Real.pi * ⟪c, (w : E)⟫) := by
    by_cases hw : w ∈ Tail
    · rw [Set.indicator_of_mem hw, sub_zero]
      nlinarith [Real.neg_one_le_cos (2 * Real.pi * ⟪c, (w : E)⟫),
        gaussianWeight_pos (1 / s) (w : E)]
    · have hle : ‖(w : E)‖ ≤ c₂ * (1 / s) * Real.sqrt (finrank ℝ E) := by
        simpa only [Tail, Set.mem_ofPred_eq, sub_zero, not_lt] using hw
      have hcw : ⟪c, (w : E)⟫ = 0 :=
        real_inner_comm (w : E) c ▸ (Submodule.mem_orthogonal W c).mp hc (w : E)
          (hW (w : E) w.property hle)
      simp [Set.indicator_of_notMem hw, hcw]
  have hsum_lhs : gaussianMass D (1 / s) 0 -
      2 * ∑' w : Tail, gaussianWeight (1 / s) ((w.val : E) - 0) ≤
      ∑' w : D, gaussianWeight (1 / s) (w : E) * Real.cos (2 * Real.pi * ⟪c, (w : E)⟫) := by
    have hts := Summable.tsum_le_tsum hpt (hsumD.sub ((hsumD.indicator Tail).mul_left 2)) hsum_cos
    rwa [Summable.tsum_sub hsumD ((hsumD.indicator Tail).mul_left 2), tsum_mul_left,
      ← tsum_subtype Tail] at hts
  have hTail := tsum_gaussianWeight_norm_sub_gt_lt D (1 / s) hs' 0 c₂ hc₂
  rw [gaussianMass_eq_tsum_dual_cos L s hs c, gaussianMass_zero_poisson_eq L s hs]
  have hfactor : 0 < s ^ finrank ℝ E / covolume L volume :=
    div_pos (pow_pos hs _) (covolume_pos L volume)
  nlinarith

/-- Foundation step toward `#1213` (the `i = 1` first-and-last successive-minimum upper bound
`λ₁(L) · λ_n(L*) ≤ n`, after [Banaszczyk1993], Theorem 2.1; not the full general-index bound
`1 ≤ λ_i(L) · λ_{n - i + 1}(L*) ≤ n` for all `1 ≤ i ≤ n`, which is not claimed here): for every
full-rank discrete lattice `L` in a finite-dimensional real inner product space `E` of dimension
`n = finrank ℝ E` (all `n ≥ 0`, including `n = 0` and `n = 1`), `λ₁(L) * λ_n(L*) ≤ n`.

The proof applies the locally verified shifted tail bound [Banaszczyk1993], Lemma 1.5(ii)
(`tsum_gaussianWeight_norm_sub_gt_lt`). Note: `manual/sources.md` currently records local
verification only for Lemma 1.5(ii); this `i = 1` transference step is not registered in
`CslibFrontierResults/`. -/
theorem minimum_mul_successiveMinimum_dual_le
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    minimum L *
      successiveMinimum (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (finrank ℝ E) ≤
      (finrank ℝ E : ℝ) := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  rcases Nat.lt_trichotomy (finrank ℝ E) 1 with hn0 | hn1 | hn2
  · rw [Nat.lt_one_iff.mp hn0, successiveMinimum_zero, mul_zero, Nat.cast_zero]
  · exact minimum_mul_successiveMinimum_dual_le_of_finrank_eq_one L hn1
  · have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
    have hDne : D ≠ ⊥ := ne_bot D
    have hmin_pos : 0 < minimum L := minimum_pos (ne_bot L)
    have hsucc_pos : 0 < successiveMinimum D (finrank ℝ E) :=
      (minimum_pos hDne).trans_le (minimum_le_successiveMinimum D hDne (by omega) le_rfl)
    by_contra hlt
    push Not at hlt
    have hc₁ : 1 / Real.sqrt (2 * Real.pi) < (3 / 5 : ℝ) := one_div_sqrt_two_pi_lt_three_fifths
    have hc₂ : 1 / Real.sqrt (2 * Real.pi) < (5 / 6 : ℝ) := hc₁.trans (by norm_num)
    have hsqrt_pos : 0 < Real.sqrt (finrank ℝ E) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
    have hgap : (5 / 6 : ℝ) * Real.sqrt (finrank ℝ E) / successiveMinimum D (finrank ℝ E) <
        minimum L / (2 * (3 / 5 : ℝ) * Real.sqrt (finrank ℝ E)) := by
      rw [div_lt_div_iff₀ hsucc_pos (by positivity)]
      nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (finrank ℝ E))]
    obtain ⟨s, hs_gt, hs_lt⟩ := exists_between hgap
    have hs : 0 < s := (div_pos (by positivity) hsucc_pos).trans hs_gt
    have h2R₁ : 2 * ((3 / 5 : ℝ) * s * Real.sqrt (finrank ℝ E)) < minimum L := by
      linarith [(lt_div_iff₀ (by positivity : 0 < 2 * (3 / 5 : ℝ) * Real.sqrt (finrank ℝ E))).mp
        hs_lt]
    have hR₂ : (5 / 6 : ℝ) * (1 / s) * Real.sqrt (finrank ℝ E) <
        successiveMinimum D (finrank ℝ E) := by
      rw [mul_one_div, mul_comm _ (Real.sqrt _), ← mul_div_assoc, div_lt_iff₀ hs]
      linarith [(div_lt_iff₀ hsucc_pos).mp hs_gt]
    let W := Submodule.span ℝ
      {w : E | w ∈ D ∧ ‖w‖ ≤ (5 / 6 : ℝ) * (1 / s) * Real.sqrt (finrank ℝ E)}
    have hW_ne_top : W ≠ ⊤ := span_short_ne_top_of_lt_successiveMinimum D (by positivity) hR₂
    obtain ⟨u₀, hu₀, hu₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun hbot ↦ hW_ne_top (W.orthogonal_eq_bot_iff.mp hbot))
    let c : E := (minimum L / (2 * ‖u₀‖)) • u₀
    have hc_norm : ‖c‖ = minimum L / 2 := by
      have hu0 : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀0
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp
    have htail_lt := tsum_gaussianWeight_norm_sub_gt_lt L s hs c (3 / 5 : ℝ) hc₁
    have huniv : {z : L | (3 / 5 : ℝ) * s * Real.sqrt (finrank ℝ E) < ‖(z : E) - c‖} =
        Set.univ := by
      refine Set.eq_univ_iff_forall.mpr fun z ↦ ?_
      change (3 / 5 : ℝ) * s * Real.sqrt (finrank ℝ E) < ‖(z : E) - c‖
      by_cases hz : (z : E) = 0
      · simp [hz, hc_norm]; linarith
      · linarith [minimum_le_norm z.property hz, norm_sub_norm_le (z : E) c]
    rw [huniv, tsum_univ (fun z : L ↦ gaussianWeight s ((z : E) - c))] at htail_lt
    have hlow_gt := gaussianMass_gt_of_mem_orthogonal_dual L hs hc₂ (W := W)
      (fun w hw hwn ↦ Submodule.subset_span ⟨hw, hwn⟩) (c := c) (Wᗮ.smul_mem _ hu₀)
    have hA₁ := pow_le_pow_of_le_one (by positivity) (banaszczykConstant_lt_one hc₁).le hn2
    have hA₂ := pow_le_pow_of_le_one (by positivity) (banaszczykConstant_lt_one hc₂).le hn2
    have h1lt := lt_of_mul_lt_mul_right (hlow_gt.trans htail_lt) (gaussianMass_pos L s hs 0).le
    linarith [banaszczyk_pair_sq_lt_one]

end Cslib.ForMathlib.ZLattice
