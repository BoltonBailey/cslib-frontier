/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.Gaussian.CoefficientFiber
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Algebra.Order.Round
public import Mathlib.MeasureTheory.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Distributions.Gaussian.Real

import CslibFrontier.Foundations.MeasureTheory.Function.Round
import CslibFrontier.Foundations.MeasureTheory.Group.UnitAddCircle
import CslibFrontier.Foundations.MeasureTheory.Measure.ProdMap
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Mixture
import CslibFrontier.Foundations.Probability.Gaussian.Projection
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.Floor

/-!
# LWE sample generation from lattice discrete Gaussians

This module provides exact distributional intermediate steps toward #2767 and #1213, after
[Regev2009], Lemma 3.11 and §4: modulo-`q` residue uniformity of basis coordinates of
`D_{L, r, c}`, single-sample continuous torus LWE closeness (`ZLattice.tvDist_regevSample_le`,
after [Regev2009], Lemma 3.11), the exact nearest-integer rounding bridge from `UnitAddCircle`
to `ZMod q` (`ZLattice.closeTo_regevSampleRounded`, after [Regev2009], §4), and `m`-sample
tensorization (`ZLattice.closeTo_regevSampleRounded_pi`).

The theorems here formalize exact distributional bounds for samples drawn from the idealized
discrete Gaussian `D_{L, r}` and continuous scalar Gaussian noise `N(0, α'² / (2π))`. No
discrete-Gaussian sampling algorithm, finite-precision arithmetic, or quantum reduction for #1213
is formalized or claimed here.

## Main definitions

* `ProbabilityTheory.torusGaussian`: the continuous torus Gaussian `Ψ_α` on `UnitAddCircle`,
  defined as the canonical mod-one pushforward of `gaussianReal 0 (α² / (2π))`.
* `ProbabilityTheory.roundMod`, `ProbabilityTheory.roundUnitAddCircle`: nearest-integer rounding
  from `ℝ` and `UnitAddCircle` to `ZMod q`.
* `ProbabilityTheory.roundedGaussian`: the discretized Gaussian `Ψ̄_{q, α}` on `ZMod q`.
* `ProbabilityTheory.torusLWEMeasure`, `ProbabilityTheory.discreteLWESample`: ideal single-sample
  continuous (torus) and rounded (`ZMod q`) LWE distributions.
* `ZLattice.dualSecret`: the modulo-`q` secret vector induced by a dual lattice vector `x₀ ∈ L*`
  and a `ℤ`-basis `b` of `L`.
* `ZLattice.regevSampleMeasure`, `ZLattice.regevSampleRounded`: the single-sample joint
  continuous and rounded distributions produced from `D_{L, r}` and scalar Gaussian noise.

## Main results

* `ZLattice.closeTo_map_coefficientMod_discreteGaussian_uniform` and
  `ZLattice.tvDist_map_coefficientMod_discreteGaussian_le`: above `q * η_ε(L)`, the residue vector
  `coefficientMod L b q v` of `v ~ D_{L, r, c}` is within half-L¹ distance `ε / (2 * (1 - ε))`
  (full-L¹ `tvDist ≤ ε / (1 - ε)`) of uniform on `ι → ZMod q`.
* `ProbabilityTheory.torusGaussian_prod_add`: convolution of two continuous torus Gaussians adds
  their squared width parameters.
* `ProbabilityTheory.roundMod_add_div` and `ProbabilityTheory.roundUnitAddCircle_div_add`:
  exact rounding shift identities on `ℝ` and `UnitAddCircle`.
* `ProbabilityTheory.roundedGaussian_toMeasure_eq_map_torusGaussian`,
  `ProbabilityTheory.map_roundUnitAddCircle_volume`, `ProbabilityTheory.discreteLWESample_apply`,
  `ProbabilityTheory.pmfProd_map_shift_eq_sum`, and
  `ProbabilityTheory.map_roundUnitAddCircle_torusLWEMeasure`: rounding `torusGaussian`, uniform
  `volume`, and `torusLWEMeasure` recovers `roundedGaussian`, uniform `ZMod q`, and
  `discreteLWESample` exactly, and shifted PMF-product measures expand as finite mixtures.
* `ProbabilityTheory.roundedGaussian_eq_toPMF_map_floor`: `roundedGaussian q α` is the integer
  nearest to a continuous Gaussian of width `α q`, modulo `q` (the rounded Gaussian errors of
  [AnthropicLattices2026P04], Definition 1.1(c)).
* `ProbabilityTheory.roundedGaussian_pi_toMeasure_eq_map`: `m` independent rounded Gaussians are
  the coordinatewise rounding of `m` independent continuous Gaussians of width `α q`.
* `ZLattice.div_inner_dualSubmodule_coe_unitAddCircle`: for `v ∈ L` and `x₀ ∈ L*`, `⟪v, x₀⟫ / q`
  modulo `1` depends only on `coefficientMod L b q v` and `dualSecret L b q x₀`.
* `ZLattice.tvDist_regevSample_le` and `ZLattice.tvDist_regevSample_le_of_mul_norm_le`: exact
  distributional intermediate step (after [Regev2009], Lemma 3.11) bounding the continuous torus
  full-L¹ distance on `(ι → ZMod q) × UnitAddCircle` by `6 * ε`.
* `ZLattice.closeTo_regevSampleRounded` and `ZLattice.closeTo_regevSampleRounded_pi`: exact
  distributional intermediate step (after [Regev2009], §4) bounding the rounded `ZMod q`
  single-sample half-L¹ distance (`CloseTo`) by `3 * ε`, and `m`-sample tensorization via
  `Cslib.Probability.PMF.pi`.

## References

* [Regev2009], Lemma 3.11 (continuous torus closeness) and §4 (nearest-integer rounding to
  `ZMod q`). Statistical distance uses the full-L¹ convention (`tvDist`, range `[0, 2]`), while
  `CloseTo` uses the half-L¹ convention (`dist = tvDist / 2`).
* [MicciancioRegev2007], Definition 3.1, p. 10 of the December 27, 2005 author's copy, for
  `ZLattice.smoothingParameter`.
* [AnthropicLattices2026P04], Definition 1.1(c), p. 2, for the rounded Gaussian error law.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Module Cslib.Probability
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Cslib.Probability.PMF

/-! ### Part 1: Residue uniformity of `coefficientMod` -/

namespace ZLattice

section ResidueUniformity

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι] in
private theorem isZLattice_natCast_smul (q : ℕ) [NeZero q]
    [DiscreteTopology ↥((q : ℝ) • L)] :
    IsZLattice ℝ ((q : ℝ) • L) := by
  constructor
  rw [eq_top_iff]
  intro x _
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hx : (q : ℝ)⁻¹ • x ∈ Submodule.span ℝ (L : Set E) := by
    rw [IsZLattice.span_top (K := ℝ) (L := L)]
    trivial
  have hmem : (q : ℝ) • ((q : ℝ)⁻¹ • x) ∈
      Submodule.span ℝ ((((q : ℝ) • L : Submodule ℤ E) : Set E)) := by
    refine Submodule.span_induction (p := fun y _ ↦ (q : ℝ) • y ∈
        Submodule.span ℝ ((((q : ℝ) • L : Submodule ℤ E) : Set E))) ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact Submodule.subset_span
        ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨y, hy, rfl⟩)
    · rw [smul_zero]
      exact zero_mem _
    · intro y z _ _ hy hz
      rw [smul_add]
      exact add_mem hy hz
    · intro c y _ hy
      rw [smul_comm]
      exact Submodule.smul_mem _ c hy
  rwa [smul_inv_smul₀ hq] at hmem

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fintype ι]
  [DecidableEq ι] [DiscreteTopology L] [IsZLattice ℝ L] in
private theorem dist_uniformOfFintype_le_of_mem_Icc {α : Type*} [Fintype α] [Nonempty α]
    (μ : PMF α) (m : α → ℝ) (Z M ε : ℝ)
    (hZ : 0 < Z) (hM : 0 < M) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hμ : ∀ a, (μ a).toReal = m a / Z)
    (hm : ∀ a, m a ∈ Set.Icc (M * (1 - ε)) (M * (1 + ε))) :
    dist μ (PMF.uniformOfFintype α) ≤ ε / (2 * (1 - ε)) := by
  let N : ℝ := (Fintype.card α : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsum_m : ∑ a : α, m a = Z := by
    have h1 := μ.tsum_coe
    rw [tsum_fintype] at h1
    ennreal_to_real at h1
    exact (div_eq_one_iff_eq hZ.ne').mp (by simpa only [hμ, ← Finset.sum_div] using h1)
  let mean : ℝ := Z / N
  have hZ_lb : N * (M * (1 - ε)) ≤ Z := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsum_m] using
      Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦ (hm a).1
  have h0 : ∑ a : α, (m a - mean) = 0 := by
    simp only [Finset.sum_sub_distrib, hsum_m, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mean, N, mul_div_cancel₀ _ hN.ne', sub_self]
  have hvar : ∑ a : α, (m a - mean) ^ 2 ≤ N * (M * ε) ^ 2 := by
    have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) ↦
      show (m a - mean) ^ 2 + 2 * (mean - M) * (m a - mean) ≤ (M * ε) ^ 2 by
        nlinarith [(hm a).1, (hm a).2, sq_nonneg (mean - M)]
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, h0, mul_zero, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum
  have habs : ∑ a : α, |m a - mean| ≤ N * M * ε := by
    have hcs : (∑ a : α, |m a - mean|) ^ 2 ≤ N * ∑ a : α, (m a - mean) ^ 2 := by
      simpa only [Finset.card_univ, sq_abs] using
        sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a : α ↦ |m a - mean|)
    nlinarith [mul_le_mul_of_nonneg_left hvar hN.le,
      Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ abs_nonneg (m a - mean),
      mul_nonneg (mul_nonneg hN.le hM.le) hε0]
  have hterm (a : α) : |(μ a).toReal - (PMF.uniformOfFintype α a).toReal| = |m a - mean| / Z := by
    rw [hμ a, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      show m a / Z - (Fintype.card α : ℝ)⁻¹ = (m a - mean) / Z by
        dsimp only [mean, N]
        field_simp [hZ.ne', hN.ne'],
      abs_div, abs_of_pos hZ]
  rw [Cslib.Probability.PMF.dist_eq]
  simp_rw [hterm]
  rw [← Finset.sum_div, div_div, div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith [mul_pos hN hM]

/-- Exact distributional intermediate step toward #2767 and #1213 (after [Regev2009], Claim 3.8
and Lemma 3.11): above `q * η_ε(L)`, the residue vector of basis coordinates modulo `q` of
`D_{L, r, c}` is within half-L¹ statistical distance `ε / (2 * (1 - ε))` of uniform on
`ι → ZMod q`. -/
theorem closeTo_map_coefficientMod_discreteGaussian_uniform
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q] (r : ℝ) (hr : 0 < r) (c : E)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : (q : ℝ) * smoothingParameter L ε ≤ r) :
    CloseTo ((discreteGaussian L r hr c).map (coefficientMod L b q))
      (PMF.uniformOfFintype (ι → ZMod q))
      (ENNReal.ofReal (ε / (2 * (1 - ε)))) := by
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  have _ : DiscreteTopology ↥((q : ℝ) • L) :=
    DiscreteTopology.of_subset inferInstance (Cslib.ForMathlib.ZLattice.natCast_smul_le L q)
  have _ : IsZLattice ℝ ((q : ℝ) • L) := isZLattice_natCast_smul L q
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hη_smul : smoothingParameter ((q : ℝ) • L) ε ≤ r := by
    rw [smoothingParameter_smul L hqpos.ne' hε0, abs_of_pos hqpos]
    exact hη
  refine closeTo_of_dist_le_ofReal (dist_uniformOfFintype_le_of_mem_Icc
    ((discreteGaussian L r hr c).map (coefficientMod L b q))
    (fun a ↦ gaussianMass ((q : ℝ) • L) r (c - coefficientLift L b q a))
    (gaussianMass L r c) (r ^ finrank ℝ E / covolume ((q : ℝ) • L)) ε
    (gaussianMass_pos L r hr c) (div_pos (pow_pos hr _) (covolume_pos ((q : ℝ) • L) volume))
    hε0.le hε1
    (fun a ↦ by
      have hm1 := (gaussianMass_pos ((q : ℝ) • L) r hr (c - coefficientLift L b q a)).le
      have hm2 := (gaussianMass_pos L r hr c).le
      rw [map_coefficientMod_discreteGaussian_apply]
      ennreal_to_real)
    (fun a ↦ gaussianMass_mem_Icc_of_smoothingParameter_le ((q : ℝ) • L) r hr ε hε0 hη_smul _))

/-- Full-L¹ form of `closeTo_map_coefficientMod_discreteGaussian_uniform`: above `q * η_ε(L)`,
the residue marginal has full-L¹ total variation distance at most `ε / (1 - ε)` from uniform. -/
theorem tvDist_map_coefficientMod_discreteGaussian_le
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q] (r : ℝ) (hr : 0 < r) (c : E)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : (q : ℝ) * smoothingParameter L ε ≤ r) :
    tvDist (((discreteGaussian L r hr c).map (coefficientMod L b q)).toMeasure)
      (PMF.uniformOfFintype (ι → ZMod q)).toMeasure ≤ ε / (1 - ε) := by
  have hnonneg : 0 ≤ ε / (2 * (1 - ε)) := div_nonneg hε0.le (by linarith)
  have h := (closeTo_ofReal_iff_tvDist_le hnonneg).mp
    (closeTo_map_coefficientMod_discreteGaussian_uniform L b q r hr c ε hε0 hε1 hη)
  have heq : 2 * (ε / (2 * (1 - ε))) = ε / (1 - ε) := by field_simp
  rwa [heq] at h

end ResidueUniformity

end ZLattice

/-! ### Part 2: Continuous torus Gaussian `Ψ_α` and rounded discrete Gaussian `Ψ̄_{q, α}` -/

namespace ProbabilityTheory

/-- The continuous torus Gaussian `Ψ_α` on `UnitAddCircle = ℝ ⧸ ℤ`, defined as the mod-one
pushforward of the centered real Gaussian of width `α` (variance `α² / (2π)`), after
[Regev2009], §2. -/
@[expose] def torusGaussian (α : ℝ) : Measure UnitAddCircle :=
  (gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).map (fun x : ℝ ↦ (x : UnitAddCircle))

instance isProbabilityMeasure_torusGaussian (α : ℝ) :
    IsProbabilityMeasure (torusGaussian α) := by
  unfold torusGaussian
  infer_instance

/-- Convolution of two continuous torus Gaussians adds their squared width parameters: pushing
`(torusGaussian σ₁).prod (torusGaussian σ₂)` forward by addition gives
`torusGaussian √(σ₁² + σ₂²)`. -/
theorem torusGaussian_prod_add (σ₁ σ₂ : ℝ) :
    ((torusGaussian σ₁).prod (torusGaussian σ₂)).map
      (fun p : UnitAddCircle × UnitAddCircle ↦ p.1 + p.2) =
      torusGaussian (Real.sqrt (σ₁ ^ 2 + σ₂ ^ 2)) := by
  let v₁ : ℝ≥0 := (σ₁ ^ 2 / (2 * Real.pi)).toNNReal
  let v₂ : ℝ≥0 := (σ₂ ^ 2 / (2 * Real.pi)).toNNReal
  have hv : v₁ + v₂ = ((Real.sqrt (σ₁ ^ 2 + σ₂ ^ 2)) ^ 2 / (2 * Real.pi)).toNNReal := by
    apply NNReal.coe_injective
    rw [Real.sq_sqrt (by positivity), NNReal.coe_add, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
    ring
  rw [show (torusGaussian σ₁).prod (torusGaussian σ₂) = ((gaussianReal 0 v₁).prod
        (gaussianReal 0 v₂)).map (Prod.map QuotientAddGroup.mk QuotientAddGroup.mk) from
      Measure.map_prod_map _ _ AddCircle.measurable_mk' AddCircle.measurable_mk',
    Measure.map_map measurable_add (AddCircle.measurable_mk'.prodMap AddCircle.measurable_mk'),
    show (fun p : UnitAddCircle × UnitAddCircle ↦ p.1 + p.2) ∘
        Prod.map (QuotientAddGroup.mk : ℝ → UnitAddCircle) QuotientAddGroup.mk =
        QuotientAddGroup.mk ∘ fun p : ℝ × ℝ ↦ p.1 + p.2 from rfl,
    ← Measure.map_map AddCircle.measurable_mk' measurable_add]
  exact congrArg (Measure.map _)
    ((gaussianReal_conv_gaussianReal (m₁ := 0) (v₁ := v₁) (m₂ := 0) (v₂ := v₂)).trans
      (by rw [zero_add, hv]))

/-- Nearest-integer rounding of `q * x` reduced modulo `q`. -/
@[expose] def roundMod (q : ℕ) (x : ℝ) : ZMod q :=
  (round ((q : ℝ) * x) : ZMod q)

/-- Shifting `x` by an integer preserves `roundMod q x`. -/
@[simp] theorem roundMod_add_intCast (q : ℕ) (x : ℝ) (k : ℤ) :
    roundMod q (x + k) = roundMod q x := by
  unfold roundMod
  have hmul : (q : ℝ) * (x + k) = (q : ℝ) * x + (((q : ℤ) * k : ℤ) : ℝ) := by
    push_cast
    ring
  rw [hmul, round_add_intCast]
  simp

/-- Exact rounding shift identity on `ℝ` for multiples of `1 / q`. -/
theorem roundMod_add_div (q : ℕ) [NeZero q] (k : ℤ) (e : ℝ) :
    roundMod q ((k : ℝ) / q + e) = (k : ZMod q) + roundMod q e := by
  unfold roundMod
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hmul : (q : ℝ) * ((k : ℝ) / q + e) = (k : ℝ) + (q : ℝ) * e := by
    rw [mul_add, mul_div_cancel₀ _ hq]
  rw [hmul, round_intCast_add, Int.cast_add]

/-- `roundMod q` is measurable from `ℝ` to `ZMod q`. -/
theorem measurable_roundMod (q : ℕ) : Measurable (roundMod q) :=
  (measurable_of_countable (Int.cast : ℤ → ZMod q)).comp
    (measurable_round.comp (measurable_const_mul (q : ℝ)))

/-- Nearest-integer rounding from `UnitAddCircle = ℝ ⧸ ℤ` to `ZMod q`, descending from
`roundMod q` via integer shift invariance. -/
def roundUnitAddCircle (q : ℕ) (u : UnitAddCircle) : ZMod q :=
  Quotient.liftOn' u (roundMod q) fun x y h ↦ by
    have hmem : -x + y ∈ AddSubgroup.zmultiples (1 : ℝ) :=
      QuotientAddGroup.leftRel_apply.mp h
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    have hy : y = x + (k : ℝ) := by
      have hk' : (k : ℝ) = -x + y := by simpa only [zsmul_eq_mul, mul_one] using hk
      linarith
    rw [hy, roundMod_add_intCast]

/-- On canonical quotient representatives, `roundUnitAddCircle` agrees with `roundMod`. -/
@[simp] theorem roundUnitAddCircle_coe (q : ℕ) (x : ℝ) :
    roundUnitAddCircle q (x : UnitAddCircle) = roundMod q x := by
  unfold roundUnitAddCircle
  rfl

/-- Intrinsic exact rounding shift identity on `UnitAddCircle` for multiples of `1 / q`. -/
theorem roundUnitAddCircle_div_add (q : ℕ) [NeZero q] (k : ℤ) (u : UnitAddCircle) :
    roundUnitAddCircle q ((((k : ℝ) / q : ℝ) : UnitAddCircle) + u) =
      (k : ZMod q) + roundUnitAddCircle q u := by
  induction u using QuotientAddGroup.induction_on with
  | H e =>
    change roundUnitAddCircle q (((k : ℝ) / q + e : ℝ) : UnitAddCircle) = _
    rw [roundUnitAddCircle_coe, roundUnitAddCircle_coe]
    exact roundMod_add_div q k e

/-- `roundUnitAddCircle q` is measurable from `UnitAddCircle` to `ZMod q`. -/
theorem measurable_roundUnitAddCircle (q : ℕ) : Measurable (roundUnitAddCircle q) := by
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hfun : roundUnitAddCircle q =
      (roundMod q) ∘ Subtype.val ∘ (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0) := by
    funext u
    have hu : (((AddCircle.measurableEquivIco (T := (1 : ℝ)) 0 u : Set.Ico (0 : ℝ) (0 + 1)) : ℝ) :
        UnitAddCircle) = u :=
      (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).symm_apply_apply u
    conv_lhs => rw [← hu]
    rw [roundUnitAddCircle_coe]
    rfl
  rw [hfun]
  exact (measurable_roundMod q).comp
    (measurable_subtypeVal.comp (AddCircle.measurableEquivIco (T := (1 : ℝ)) 0).measurable)

/-- The discretized torus Gaussian `Ψ̄_{q, α}` on `ZMod q` (after [Regev2009], §4), obtained by
pushing forward `gaussianReal 0 (α² / (2π))` by `roundMod q`. -/
def roundedGaussian (q : ℕ) [NeZero q] (α : ℝ) : PMF (ZMod q) :=
  ((gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).map (roundMod q)).toPMF

/-- The measure induced by `roundedGaussian q α` is the `roundMod q` pushforward of
`gaussianReal 0 (α² / (2π))`. -/
theorem roundedGaussian_toMeasure (q : ℕ) [NeZero q] (α : ℝ) :
    (roundedGaussian q α).toMeasure =
      (gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).map (roundMod q) :=
  Measure.toPMF_toMeasure _

/-- Pushing forward `torusGaussian α` by `roundUnitAddCircle q` produces `roundedGaussian q α`. -/
theorem roundedGaussian_toMeasure_eq_map_torusGaussian (q : ℕ) [NeZero q] (α : ℝ) :
    (roundedGaussian q α).toMeasure =
      (torusGaussian α).map (roundUnitAddCircle q) := by
  rw [roundedGaussian_toMeasure, torusGaussian,
    Measure.map_map (measurable_roundUnitAddCircle q) AddCircle.measurable_mk']
  rfl

/-- Exact atom probabilities of `roundedGaussian q α`. -/
theorem roundedGaussian_apply (q : ℕ) [NeZero q] (α : ℝ) (y : ZMod q) :
    roundedGaussian q α y =
      gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal) (roundMod q ⁻¹' {y}) := by
  change ((gaussianReal 0 ((α ^ 2 / (2 * Real.pi)).toNNReal)).map (roundMod q)) {y} = _
  rw [Measure.map_apply (measurable_roundMod q) (measurableSet_singleton y)]

/-- `roundedGaussian q α` is the law, modulo `q`, of the integer `⌊x + 1/2⌋` nearest to a
continuous Gaussian `x` of width `α q`, that is, of variance `(α q)² / (2π)`: the rounded Gaussian
error law of decision LWE in [AnthropicLattices2026P04], Definition 1.1(c), p. 2 (`Ψ̄_α` of
[Regev2009], Section 2). -/
theorem roundedGaussian_eq_toPMF_map_floor (q : ℕ) [NeZero q] (α : ℝ) :
    roundedGaussian q α =
      ((gaussianReal 0 (((α * q) ^ 2 / (2 * Real.pi)).toNNReal)).map
        fun x : ℝ => ((⌊x + 1 / 2⌋ : ℤ) : ZMod q)).toPMF := by
  have hfloor : Measurable fun x : ℝ => ((⌊x + 1 / 2⌋ : ℤ) : ZMod q) :=
    (measurable_of_countable _).comp (Int.measurable_floor.comp (measurable_add_const _))
  have hround : roundMod q = (fun x : ℝ => ((⌊x + 1 / 2⌋ : ℤ) : ZMod q)) ∘ ((q : ℝ) * ·) := by
    funext x
    simp only [roundMod, round_eq, Function.comp_apply]
  have hvar : NNReal.mk ((q : ℝ) ^ 2) (sq_nonneg _) * (α ^ 2 / (2 * Real.pi)).toNNReal =
      ((α * q) ^ 2 / (2 * Real.pi)).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ (by positivity)]
    ring
  apply PMF.toMeasure_injective
  rw [roundedGaussian_toMeasure, Measure.toPMF_toMeasure, hround,
    ← Measure.map_map hfloor (measurable_const_mul _), gaussianReal_map_const_mul, mul_zero, hvar]

/-- The product of `m` independent rounded Gaussians `roundedGaussian q α` is the coordinatewise
nearest-integer pushforward, modulo `q`, of `m` independent continuous Gaussians of width `α q`. -/
theorem roundedGaussian_pi_toMeasure_eq_map (m q : ℕ) [NeZero q] (α : ℝ) :
    (PMF.pi fun _ : Fin m => roundedGaussian q α).toMeasure =
      (Measure.pi fun _ : Fin m => gaussianReal 0 (((α * q) ^ 2 / (2 * Real.pi)).toNNReal)).map
        fun y i => ((round (y i) : ℤ) : ZMod q) := by
  have hcoord : (roundedGaussian q α).toMeasure =
      (gaussianReal 0 (((α * q) ^ 2 / (2 * Real.pi)).toNNReal)).map
        fun x : ℝ => ((round x : ℤ) : ZMod q) := by
    rw [roundedGaussian_eq_toPMF_map_floor q α, Measure.toPMF_toMeasure]
    simp only [round_eq]
  rw [PMF.toMeasure_pi]
  simp only [hcoord]
  exact (Measure.pi_map_pi fun _ =>
    ((measurable_of_countable _).comp measurable_round).aemeasurable).symm

/-- Rounding Haar probability measure (`volume`) on `UnitAddCircle` via `roundUnitAddCircle q`
gives the uniform measure on `ZMod q`. -/
theorem map_roundUnitAddCircle_volume (q : ℕ) [NeZero q] :
    (volume : Measure UnitAddCircle).map (roundUnitAddCircle q) =
      (PMF.uniformOfFintype (ZMod q)).toMeasure := by
  have _ := Cslib.ForMathlib.MeasureTheory.isProbabilityMeasure_volume_unitAddCircle
  have hmeas := measurable_roundUnitAddCircle q
  have hconst (y : ZMod q) :
      (volume : Measure UnitAddCircle) (roundUnitAddCircle q ⁻¹' {y}) =
      (volume : Measure UnitAddCircle) (roundUnitAddCircle q ⁻¹' {0}) := by
    have hmp := measurePreserving_add_left (volume : Measure UnitAddCircle)
      ((((y.val : ℤ) : ℝ) / q : ℝ) : UnitAddCircle)
    have hpre : (fun u : UnitAddCircle ↦
        ((((y.val : ℤ) : ℝ) / q : ℝ) : UnitAddCircle) + u) ⁻¹'
          (roundUnitAddCircle q ⁻¹' {y}) = roundUnitAddCircle q ⁻¹' {0} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [roundUnitAddCircle_div_add]
      simp
    rw [← hpre, hmp.measure_preimage (hmeas (measurableSet_singleton y)).nullMeasurableSet]
  have hsum : (q : ℝ≥0∞) *
      (volume : Measure UnitAddCircle) (roundUnitAddCircle q ⁻¹' {0}) = 1 := by
    have h1 : (∑ y : ZMod q, ((volume : Measure UnitAddCircle).map (roundUnitAddCircle q)) {y}) =
        ((volume : Measure UnitAddCircle).map (roundUnitAddCircle q)) Set.univ := by
      rw [← measure_biUnion_finset (fun y _ z _ h ↦ by simpa [Function.onFun] using h)
        (fun _ _ ↦ measurableSet_singleton _)]
      congr 1
      ext y
      simp
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, measure_univ] at h1
    simp only [Measure.map_apply hmeas (measurableSet_singleton _), hconst, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul] at h1
    exact h1
  have hval : (volume : Measure UnitAddCircle) (roundUnitAddCircle q ⁻¹' {0}) = (q : ℝ≥0∞)⁻¹ := by
    have hq0 : (q : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    calc _ = (q : ℝ≥0∞)⁻¹ * ((q : ℝ≥0∞) * _) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hq0 (ENNReal.natCast_ne_top q), one_mul]
      _ = (q : ℝ≥0∞)⁻¹ := by rw [hsum, mul_one]
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton y), hconst y, hval,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y),
    PMF.uniformOfFintype_apply, ZMod.card]

private theorem toMeasure_bind_eq_sum {α β : Type*} [Fintype α] [MeasurableSpace β]
    (p : PMF α) (f : α → PMF β) :
    (p.bind f).toMeasure = ∑ a : α, (p a).toNNReal • (f a).toMeasure := by
  ext s hs
  rw [PMF.toMeasure_bind_apply p f s hs, ← Measure.sum_fintype, Measure.sum_apply _ hs]
  exact tsum_congr fun a ↦ by
    rw [smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_toNNReal (p.apply_ne_top a)]

/-- Expand a shifted product measure `(p.toMeasure.prod φ).map (a, shift a + t)` as a finite
mixture over `a`. -/
theorem pmfProd_map_shift_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (p : PMF α) (φ : Measure UnitAddCircle) [SFinite φ]
    (shift : α → UnitAddCircle) :
    (p.toMeasure.prod φ).map (fun x ↦ (x.1, shift x.1 + x.2)) =
      ∑ a : α, (p a).toNNReal • φ.map (fun t ↦ (a, shift a + t)) := by
  have hmp : Measurable (fun x : α × UnitAddCircle ↦ (x.1, shift x.1 + x.2)) :=
    measurable_fst.prodMk
      (((measurable_of_countable shift).comp measurable_fst).add measurable_snd)
  conv_lhs => rw [← PMF.bind_pure p]
  rw [toMeasure_bind_eq_sum, ← Measure.sum_fintype, Measure.prod_sum_left, Measure.sum_fintype,
    Measure.map_finset_sum' hmp.aemeasurable]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [PMF.toMeasure_pure, Measure.prod_smul_left, Measure.map_smul _ hmp.aemeasurable,
    Measure.dirac_prod, Measure.map_map hmp measurable_prodMk_left]
  rfl

/-- Ideal single-sample continuous LWE measure on `(ι → ZMod q) × UnitAddCircle`: draw
`a ~ Uniform(ι → ZMod q)` and `t ~ torusGaussian β` independently, and output
`(a, (∑ i, (a i).val * (s i).val) / q + t)`. -/
@[expose] def torusLWEMeasure {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) [NeZero q]
    (s : ι → ZMod q) (β : ℝ) : Measure ((ι → ZMod q) × UnitAddCircle) :=
  ((PMF.uniformOfFintype (ι → ZMod q)).toMeasure.prod (torusGaussian β)).map
    fun p ↦ (p.1, ((((∑ i, (p.1 i).val * (s i).val : ℕ) : ℝ) / q : ℝ) : UnitAddCircle) + p.2)

instance isProbabilityMeasure_torusLWEMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) [NeZero q] (s : ι → ZMod q) (β : ℝ) :
    IsProbabilityMeasure (torusLWEMeasure q s β) := by
  unfold torusLWEMeasure
  infer_instance

/-- Ideal single-sample discrete `ZMod q` LWE distribution: draw `a ~ Uniform(ι → ZMod q)` and
`e ~ χ` independently, and output `(a, (∑ i, a i * s i) + e)`. -/
@[expose] def discreteLWESample {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) [NeZero q]
    (s : ι → ZMod q) (χ : PMF (ZMod q)) : PMF ((ι → ZMod q) × ZMod q) :=
  (PMF.uniformOfFintype (ι → ZMod q)).bind fun a ↦
    χ.map fun e ↦ (a, (∑ i, a i * s i) + e)

/-- Exact atom probabilities of `discreteLWESample`. -/
theorem discreteLWESample_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) [NeZero q]
    (s : ι → ZMod q) (χ : PMF (ZMod q)) (a : ι → ZMod q) (b : ZMod q) :
    discreteLWESample q s χ (a, b) =
      (Fintype.card (ι → ZMod q) : ℝ≥0∞)⁻¹ * χ (b - ∑ i, a i * s i) := by
  simp only [discreteLWESample, PMF.bind_apply, PMF.map_apply, PMF.uniformOfFintype_apply,
    Prod.mk.injEq]
  have hinner (a' : ι → ZMod q) :
      (∑' e : ZMod q, if a = a' ∧ b = (∑ i, a' i * s i) + e then χ e else 0) =
        if a' = a then χ (b - ∑ i, a' i * s i) else 0 := by
    by_cases ha : a' = a
    · subst ha
      have heq (e : ZMod q) : (b = (∑ i, a' i * s i) + e) ↔ (e = b - ∑ i, a' i * s i) := by
        constructor <;> intro h <;> simp [h]
      simp only [true_and, ite_true, heq, tsum_ite_eq]
    · simp only [Ne.symm ha, ha, false_and, ite_false, tsum_zero]
  simp_rw [hinner, mul_ite, mul_zero, tsum_ite_eq]

/-- Rounding the second coordinate of `torusLWEMeasure q s β` recovers
`discreteLWESample q s (roundedGaussian q β)` exactly. -/
theorem map_roundUnitAddCircle_torusLWEMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) [NeZero q] (s : ι → ZMod q) (β : ℝ) :
    (torusLWEMeasure q s β).map (Prod.map id (roundUnitAddCircle q)) =
      (discreteLWESample q s (roundedGaussian q β)).toMeasure := by
  let shift (a : ι → ZMod q) : UnitAddCircle :=
    ((((∑ i, (a i).val * (s i).val : ℕ) : ℝ) / q : ℝ) : UnitAddCircle)
  have hmeas_prod : Measurable (fun p : (ι → ZMod q) × UnitAddCircle ↦ (p.1, shift p.1 + p.2)) :=
    measurable_fst.prodMk
      (measurable_add.comp (((measurable_of_countable shift).comp measurable_fst).prodMk
        measurable_snd))
  have hmeas_round : Measurable (Prod.map (id : (ι → ZMod q) → (ι → ZMod q))
      (roundUnitAddCircle q)) :=
    measurable_id.prodMap (measurable_roundUnitAddCircle q)
  have hmeas_disc : Measurable (fun p : (ι → ZMod q) × ZMod q ↦
      (p.1, (∑ i, p.1 i * s i) + p.2)) :=
    measurable_of_countable _
  have hdisc_eq : (discreteLWESample q s (roundedGaussian q β)).toMeasure =
      ((PMF.uniformOfFintype (ι → ZMod q)).toMeasure.prod (roundedGaussian q β).toMeasure).map
        (fun p ↦ (p.1, (∑ i, p.1 i * s i) + p.2)) := by
    rw [← Cslib.Probability.PMF.toMeasure_bind_pair, PMF.toMeasure_map _ _ hmeas_disc]
    congr 1
    simp only [discreteLWESample, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [torusLWEMeasure, Measure.map_map hmeas_round hmeas_prod, hdisc_eq,
    roundedGaussian_toMeasure_eq_map_torusGaussian,
    Measure.map_map_prod_right _ _ (measurable_roundUnitAddCircle q) hmeas_disc]
  congr 1
  funext ⟨a, u⟩
  simp only [Function.comp_def, Prod.map_apply, id_eq]
  congr 1
  have hk := roundUnitAddCircle_div_add q ((∑ i, (a i).val * (s i).val : ℕ) : ℤ) u
  have hcast : (((∑ i, (a i).val * (s i).val : ℕ) : ℤ) : ZMod q) = ∑ i, a i * s i := by
    rw [Int.cast_natCast]
    simp only [Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  simpa only [Int.cast_natCast, hcast] using hk

-- Boundary and non-vacuity checks for Part 2 (half-integer tie wrap-around, torus shift
-- wrap-around, and exact matching vs mismatching atom probabilities of `discreteLWESample`).
private example : roundMod 7 ((6 : ℝ) / 7 + (1 : ℝ) / 14) = 0 := by
  rw [roundMod]
  have h : ((7 : ℕ) : ℝ) * ((6 : ℝ) / 7 + (1 : ℝ) / 14) = (13 : ℝ) / 2 := by norm_num
  rw [h, round_eq_div]
  have hf : ⌊(2 : ℝ) * ((13 : ℝ) / 2)⌋ = 13 := by norm_num
  rw [hf]
  decide

private example :
    roundUnitAddCircle 7
      ((((5 : ℤ) : ℝ) / ((7 : ℕ) : ℝ) : ℝ) +
        ((((4 : ℤ) : ℝ) / ((7 : ℕ) : ℝ) : ℝ) : UnitAddCircle)) = 2 := by
  rw [roundUnitAddCircle_div_add, roundUnitAddCircle_coe, roundMod]
  have h : ((7 : ℕ) : ℝ) * (((4 : ℤ) : ℝ) / ((7 : ℕ) : ℝ)) = ((4 : ℤ) : ℝ) := by norm_num
  rw [h, round_intCast]
  decide

private example :
    discreteLWESample (ι := Fin 2) 5 ![1, 2] (PMF.pure 1) (![3, 4], 2) = (25 : ℝ≥0∞)⁻¹ ∧
    discreteLWESample (ι := Fin 2) 5 ![1, 2] (PMF.pure 1) (![3, 4], 1) = 0 := by
  rw [discreteLWESample_apply, discreteLWESample_apply]
  have hcard : Fintype.card (Fin 2 → ZMod 5) = 25 := by decide
  have hdot : (∑ i : Fin 2, (![3, 4] : Fin 2 → ZMod 5) i * (![1, 2] : Fin 2 → ZMod 5) i) = 1 := by
    decide
  rw [hcard, hdot]
  constructor
  · have hsub : (2 : ZMod 5) - 1 = 1 := by decide
    rw [hsub, PMF.pure_apply_self, mul_one, Nat.cast_ofNat]
  · have hne : (1 : ZMod 5) - 1 ≠ 1 := by decide
    rw [PMF.pure_apply_of_ne _ _ hne, mul_zero]

end ProbabilityTheory

/-! ### Part 3: Continuous torus and rounded `ZMod q` sample closeness -/

namespace ZLattice

section RegevSampleCloseness

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [Fintype ι]

/-- The modulo-`q` secret vector associated to a dual lattice point `x₀ ∈ L*` and a `ℤ`-basis `b`
of `L`: coordinate `i` is the integer inner product `⟪b i, x₀⟫` reduced modulo `q`. -/
@[expose] def dualSecret (L : Submodule ℤ E) (b : Module.Basis ι ℤ L) (q : ℕ)
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) : ι → ZMod q :=
  fun i ↦ ((LinearMap.BilinForm.dualSubmodulePairing (innerₗ E) x₀ (b i) : ℤ) : ZMod q)

omit [FiniteDimensional ℝ E] [Fintype ι] in
/-- Coordinatewise evaluation of `dualSecret`. -/
@[simp] theorem dualSecret_apply (L : Submodule ℤ E) (b : Module.Basis ι ℤ L) (q : ℕ)
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (i : ι) :
    dualSecret L b q x₀ i =
      ((LinearMap.BilinForm.dualSubmodulePairing (innerₗ E) x₀ (b i) : ℤ) : ZMod q) :=
  rfl

omit [FiniteDimensional ℝ E] in
/-- For `v ∈ L` and `x₀ ∈ L*`, reducing `⟪v, x₀⟫ / q` modulo `1` depends only on the residue
vector `coefficientMod L b q v` and equals `(∑ i, (a i).val * (s i).val) / q (mod 1)`. -/
theorem div_inner_dualSubmodule_coe_unitAddCircle (L : Submodule ℤ E)
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q]
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (v : L) :
    ((⟪(v : E), (x₀ : E)⟫ / (q : ℝ) : ℝ) : UnitAddCircle) =
      ((((∑ i, (coefficientMod L b q v i).val * (dualSecret L b q x₀ i).val : ℕ) : ℝ) /
        (q : ℝ) : ℝ) : UnitAddCircle) := by
  let kv : ℤ := LinearMap.BilinForm.dualSubmodulePairing (innerₗ E) x₀ v
  have hkv_real : (kv : ℝ) = ⟪(v : E), (x₀ : E)⟫ := by
    have hspec := LinearMap.BilinForm.dualSubmodulePairing_spec (innerₗ E) x₀ v
    simpa only [kv, eq_intCast, innerₗ_apply_apply, real_inner_comm] using hspec
  have hkv_sum : kv = ∑ i : ι,
      b.equivFun v i * LinearMap.BilinForm.dualSubmodulePairing (innerₗ E) x₀ (b i) := by
    have hv : v = ∑ i : ι, b.equivFun v i • b i := (b.sum_equivFun v).symm
    have hlin := map_sum (LinearMap.BilinForm.dualSubmoduleToDual (innerₗ E) L x₀)
      (fun i ↦ b.equivFun v i • b i) Finset.univ
    simp only [LinearMap.map_smul, smul_eq_mul, LinearMap.BilinForm.dualSubmoduleToDual_apply_apply]
      at hlin
    simpa only [kv, ← hv] using hlin
  let ka : ℕ := ∑ i : ι, (coefficientMod L b q v i).val * (dualSecret L b q x₀ i).val
  have hmod : ((kv - (ka : ℤ) : ℤ) : ZMod q) = 0 := by
    rw [Int.cast_sub, sub_eq_zero, hkv_sum]
    simp only [ka, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.cast_sum, Nat.cast_mul,
      ZMod.natCast_zmod_val, coefficientMod, dualSecret, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (kv - (ka : ℤ)) q).mp hmod
  have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hdiff : ⟪(v : E), (x₀ : E)⟫ / (q : ℝ) = (ka : ℝ) / (q : ℝ) + (m : ℝ) := by
    rw [← hkv_real]
    have hm_real : (kv : ℝ) = (ka : ℝ) + (q : ℝ) * (m : ℝ) := by
      have : kv = (ka : ℤ) + (q : ℤ) * m := by linarith
      exact_mod_cast this
    rw [hm_real, add_div, mul_div_cancel_left₀ _ hq]
  rw [hdiff]
  change ((((ka : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) + ((m : ℝ) : UnitAddCircle)) = _
  have hm0 : ((m : ℝ) : UnitAddCircle) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, by simp⟩
  rw [hm0, add_zero]

variable [MeasurableSpace E] [BorelSpace E]

/-- Single-sample joint continuous distribution (after [Regev2009], Lemma 3.11): draw
`v ~ D_{L, r}` (centered at `0`) and `e' ~ N(0, α'² / (2π))` independently, and output
`(coefficientMod L b q v, (⟪v, x⟫ / q + e' : UnitAddCircle))`. -/
@[expose] def regevSampleMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) (q : ℕ) (r α' : ℝ) (hr : 0 < r) (x : E) :
    Measure ((ι → ZMod q) × UnitAddCircle) :=
  ((discreteGaussian L r hr 0).toMeasure.prod
    (gaussianReal 0 ((α' ^ 2 / (2 * Real.pi)).toNNReal))).map
      fun p : L × ℝ ↦
        (coefficientMod L b q p.1, ((⟪(p.1 : E), x⟫ / (q : ℝ) + p.2 : ℝ) : UnitAddCircle))

local instance countable_of_discreteTopology (M : Submodule ℤ E) [DiscreteTopology M] :
    Countable M :=
  TopologicalSpace.separableSpace_iff_countable.mp inferInstance

private theorem measurable_regevSampleMap (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) (q : ℕ) (x : E) :
    Measurable (fun p : L × ℝ ↦
      (coefficientMod L b q p.1, ((⟪(p.1 : E), x⟫ / (q : ℝ) + p.2 : ℝ) : UnitAddCircle))) := by
  have h1 : Measurable (fun p : L × ℝ ↦ coefficientMod L b q p.1) :=
    (measurable_of_countable (coefficientMod L b q)).comp measurable_fst
  have h2 : Measurable (fun p : L × ℝ ↦ ⟪(p.1 : E), x⟫ / (q : ℝ) + p.2) :=
    (((continuous_subtypeVal.inner continuous_const).measurable.comp measurable_fst).div_const
      (q : ℝ)).add measurable_snd
  exact h1.prodMk (AddCircle.measurable_mk'.comp h2)

instance isProbabilityMeasure_regevSampleMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) (q : ℕ) (r α' : ℝ) (hr : 0 < r) (x : E) :
    IsProbabilityMeasure (regevSampleMeasure L b q r α' hr x) := by
  unfold regevSampleMeasure
  infer_instance

/-- The rounded discrete single-sample LWE distribution on `(ι → ZMod q) × ZMod q` produced from
`D_{L, r}` by rounding the second coordinate of `regevSampleMeasure` via `roundUnitAddCircle q`. -/
def regevSampleRounded (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q]
    (r α' : ℝ) (hr : 0 < r) (x : E) : PMF ((ι → ZMod q) × ZMod q) :=
  ((regevSampleMeasure L b q r α' hr x).map (Prod.map id (roundUnitAddCircle q))).toPMF

omit [BorelSpace E] in
/-- The measure induced by `regevSampleRounded` is the rounded pushforward of
`regevSampleMeasure`. -/
theorem regevSampleRounded_toMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q]
    (r α' : ℝ) (hr : 0 < r) (x : E) :
    (regevSampleRounded L b q r α' hr x).toMeasure =
      (regevSampleMeasure L b q r α' hr x).map (Prod.map id (roundUnitAddCircle q)) :=
  Measure.toPMF_toMeasure _

/-- Direct real-rounding description of `regevSampleRounded`: draw `v ~ D_{L, r}` and
`e' ~ N(0, α'² / (2π))` independently and output
`(coefficientMod L b q v, roundMod q (⟪v, x⟫ / q + e'))`. -/
theorem regevSampleRounded_toMeasure_eq_map (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q]
    (r α' : ℝ) (hr : 0 < r) (x : E) :
    (regevSampleRounded L b q r α' hr x).toMeasure =
      ((discreteGaussian L r hr 0).toMeasure.prod
        (gaussianReal 0 ((α' ^ 2 / (2 * Real.pi)).toNNReal))).map
          fun p : L × ℝ ↦
            (coefficientMod L b q p.1, roundMod q (⟪(p.1 : E), x⟫ / (q : ℝ) + p.2)) := by
  rw [regevSampleRounded_toMeasure, regevSampleMeasure,
    Measure.map_map (measurable_id.prodMap (measurable_roundUnitAddCircle q))
      (measurable_regevSampleMap L b q x)]
  congr 1

local instance discreteTopology_natCast_smul (L : Submodule ℤ E) [DiscreteTopology L] (q : ℕ) :
    DiscreteTopology ↥((q : ℝ) • L) :=
  DiscreteTopology.of_subset inferInstance (Cslib.ForMathlib.ZLattice.natCast_smul_le L q)

/-- Conditional scalar-plus-noise distribution on `UnitAddCircle` given residue `a`. -/
private def condNoiseMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) (q : ℕ)
    (r α' : ℝ) (hr : 0 < r) (e : E) (a : ι → ZMod q) : Measure UnitAddCircle :=
  (Measure.conv
    (((discreteGaussian ((q : ℝ) • L) r hr (-(coefficientLift L b q a : E))).toMeasure.map
      (fun w : ↥((q : ℝ) • L) ↦ (w : E) + (coefficientLift L b q a : E))).map
      (fun y : E ↦ ⟪(q : ℝ)⁻¹ • e, y⟫))
    (gaussianReal 0 ((α' ^ 2 / (2 * Real.pi)).toNNReal))).map (fun t : ℝ ↦ (t : UnitAddCircle))

omit [BorelSpace E] in
private theorem isProbabilityMeasure_condNoiseMeasure (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) (q : ℕ) (r α' : ℝ) (hr : 0 < r) (e : E)
    (a : ι → ZMod q) : IsProbabilityMeasure (condNoiseMeasure L b q r α' hr e a) := by
  unfold condNoiseMeasure
  infer_instance

variable [DecidableEq ι]

private theorem regevSampleMeasure_eq_sum_smul (L : Submodule ℤ E) [DiscreteTopology L]
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q] (r α' : ℝ) (hr : 0 < r)
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (e : E) :
    regevSampleMeasure L b q r α' hr ((x₀ : E) + e) =
      ∑ a : ι → ZMod q,
        ((discreteGaussian L r hr 0).map (coefficientMod L b q) a).toNNReal •
          (condNoiseMeasure L b q r α' hr e a).map
            (fun t : UnitAddCircle ↦
              (a, ((((∑ i, (a i).val * (dualSecret L b q x₀ i).val : ℕ) : ℝ) /
                (q : ℝ) : ℝ) : UnitAddCircle) + t)) := by
  let γ := gaussianReal 0 ((α' ^ 2 / (2 * Real.pi)).toNNReal)
  let shift (a : ι → ZMod q) : UnitAddCircle :=
    ((((∑ i, (a i).val * (dualSecret L b q x₀ i).val : ℕ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)
  let Φ : ((ι → ZMod q) × L) × ℝ → (ι → ZMod q) × UnitAddCircle :=
    fun p ↦ (p.1.1, shift p.1.1 + ((⟪(q : ℝ)⁻¹ • e, (p.1.2 : E)⟫ + p.2 : ℝ) : UnitAddCircle))
  have hΦ : Measurable Φ :=
    ((measurable_of_countable Prod.fst).comp measurable_fst).prodMk
      (((measurable_of_countable (shift ∘ Prod.fst)).comp measurable_fst).add
        (AddCircle.measurable_mk'.comp
          (((measurable_of_countable fun z : (ι → ZMod q) × L ↦
            ⟪(q : ℝ)⁻¹ • e, (z.2 : E)⟫).comp measurable_fst).add measurable_snd)))
  have hfac : regevSampleMeasure L b q r α' hr ((x₀ : E) + e) =
      (((discreteGaussian L r hr 0).map (fun v ↦ (coefficientMod L b q v, v))).toMeasure.prod
        γ).map Φ := by
    rw [regevSampleMeasure, ← PMF.toMeasure_map _ _ (measurable_of_countable _),
      Measure.map_map_prod_left _ _ (measurable_of_countable _) hΦ]
    refine congrArg (Measure.map · _) (funext fun ⟨v, t⟩ ↦ Prod.ext rfl ?_)
    have hsp : ⟪(v : E), (x₀ : E) + e⟫ / (q : ℝ) + t =
        ⟪(v : E), (x₀ : E)⟫ / (q : ℝ) + (⟪(q : ℝ)⁻¹ • e, (v : E)⟫ + t) := by
      rw [inner_add_right, add_div, add_assoc, inner_smul_left, RCLike.conj_to_real,
        real_inner_comm e _, inv_mul_eq_div]
    rw [hsp]
    change (((⟪(v : E), (x₀ : E)⟫ / (q : ℝ) : ℝ) : UnitAddCircle) +
      ((⟪(q : ℝ)⁻¹ • e, (v : E)⟫ + t : ℝ) : UnitAddCircle)) = _
    rw [div_inner_dualSubmodule_coe_unitAddCircle L b q x₀ v]
  rw [hfac, map_coefficientMod_pair_discreteGaussian L b q r hr 0, toMeasure_bind_eq_sum,
    ← Measure.sum_fintype, Measure.prod_sum_left, Measure.sum_fintype,
    Measure.map_finset_sum' hΦ.aemeasurable]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Measure.prod_smul_left, Measure.map_smul _ hΦ.aemeasurable]
  have hin : Measurable (fun y : E ↦ ⟪(q : ℝ)⁻¹ • e, y⟫) :=
    (continuous_const.inner continuous_id).measurable
  have hm1 : Measurable (fun t : UnitAddCircle ↦ (a, shift a + t)) :=
    measurable_const.prodMk (measurable_const_add (shift a))
  congr 1
  rw [zero_sub, ← PMF.toMeasure_map _ _ (measurable_of_countable _),
    Measure.map_map_prod_left _ _ (measurable_of_countable _) hΦ, condNoiseMeasure, Measure.conv,
    Measure.map_map hin (measurable_of_countable _),
    Measure.map_map hm1 AddCircle.measurable_mk',
    Measure.map_map (hm1.comp AddCircle.measurable_mk') measurable_add,
    Measure.map_map_prod_left _ _ (measurable_of_countable _)
      ((hm1.comp AddCircle.measurable_mk').comp measurable_add)]
  rfl

/-- Exact distributional intermediate step toward #2767 and #1213 (after [Regev2009], Lemma 3.11;
continuous torus form, without a discrete-Gaussian sampling algorithm or finite-precision
arithmetic): under `0 < ε` and `q * η_ε(L) ≤ 1 / √(1 / r² + (‖e‖ / (q * α'))²)`, the
single-sample joint distribution
`(coefficientMod L b q v, (⟪v, x₀ + e⟫ / q + e' : UnitAddCircle))` is within full-L¹ distance
`6 * ε` of `torusLWEMeasure q (dualSecret L b q x₀) √((r * ‖e‖ / q)² + α'²)`. -/
theorem tvDist_regevSample_le (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q]
    (r α' : ℝ) (hr : 0 < r) (hα' : 0 < α')
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (e : E)
    (ε : ℝ) (hε0 : 0 < ε)
    (hη : (q : ℝ) * smoothingParameter L ε ≤ 1 / Real.sqrt (1 / r ^ 2 + (‖e‖ / (q * α')) ^ 2)) :
    tvDist
      (regevSampleMeasure L b q r α' hr ((x₀ : E) + e))
      (torusLWEMeasure q (dualSecret L b q x₀) (Real.sqrt ((r * ‖e‖ / q) ^ 2 + α' ^ 2))) ≤
      6 * ε := by
  rcases le_or_gt (1 / 2) ε with hεhalf | hεhalf
  · refine tvDist_le_add.trans ?_
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
    linarith
  have _ : IsZLattice ℝ ((q : ℝ) • L) := isZLattice_natCast_smul L q
  have _ (a : ι → ZMod q) := isProbabilityMeasure_condNoiseMeasure L b q r α' hr e a
  let s := dualSecret L b q x₀
  let β := Real.sqrt ((r * ‖e‖ / q) ^ 2 + α' ^ 2)
  let p_marg := (discreteGaussian L r hr 0).map (coefficientMod L b q)
  let u_marg := PMF.uniformOfFintype (ι → ZMod q)
  let g (a : ι → ZMod q) : UnitAddCircle → (ι → ZMod q) × UnitAddCircle :=
    fun t ↦ (a, ((((∑ i, (a i).val * (s i).val : ℕ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) + t)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hnorm_z : ‖(q : ℝ)⁻¹ • e‖ = ‖e‖ / (q : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hqpos, inv_mul_eq_div]
  have hη_smul : smoothingParameter ((q : ℝ) • L) ε ≤
      1 / Real.sqrt (1 / r ^ 2 + (‖(q : ℝ)⁻¹ • e‖ / α') ^ 2) := by
    simpa only [smoothingParameter_smul L hqpos.ne' hε0, abs_of_pos hqpos, hnorm_z, div_div]
      using hη
  have hη_r : (q : ℝ) * smoothingParameter L ε ≤ r := by
    have hsqrt : 1 / r ≤ Real.sqrt (1 / r ^ 2 + (‖e‖ / (q * α')) ^ 2) :=
      Real.le_sqrt_of_sq_le (le_add_of_le_of_nonneg (by rw [div_pow, one_pow]) (sq_nonneg _))
    exact hη.trans (by simpa only [one_div_one_div] using
      one_div_le_one_div_of_le (one_div_pos.mpr hr) hsqrt)
  have hβ_sq : β ^ 2 = (r * ‖(q : ℝ)⁻¹ • e‖) ^ 2 + α' ^ 2 := by
    rw [Real.sq_sqrt (by positivity), hnorm_z, mul_div_assoc]
  have hcomp (a : ι → ZMod q) :
      tvDist ((condNoiseMeasure L b q r α' hr e a).map (g a)) ((torusGaussian β).map (g a)) ≤
        4 * ε :=
    (Cslib.ForMathlib.MeasureTheory.tvDist_map_le _ _
      (measurable_const.prodMk (measurable_const_add _))).trans (by
      simpa only [condNoiseMeasure, torusGaussian, hβ_sq] using
        tvDist_map_mod_one_conv_map_inner_discreteGaussian_le_of_smoothingParameter_le
          ((q : ℝ) • L) r α' hr hα' (coefficientLift L b q a : E) ((q : ℝ)⁻¹ • e)
          ε hε0 hεhalf hη_smul)
  change tvDist _ (torusLWEMeasure q s β) ≤ 6 * ε
  rw [regevSampleMeasure_eq_sum_smul L b q r α' hr x₀ e, torusLWEMeasure,
    pmfProd_map_shift_eq_sum (PMF.uniformOfFintype (ι → ZMod q)) (torusGaussian β)
      (fun a ↦ ((((∑ i, (a i).val * (s i).val : ℕ) : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle))]
  refine (tvDist_finsetSum_smul_le Finset.univ (fun a ↦ (p_marg a).toNNReal)
    (fun a ↦ (u_marg a).toNNReal) (fun a ↦ (condNoiseMeasure L b q r α' hr e a).map (g a))
    (fun a ↦ (torusGaussian β).map (g a))).trans ?_
  rw [Finset.sum_add_distrib]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one,
    ENNReal.coe_toNNReal_eq_toReal]
  have hpart1 : ∑ a : ι → ZMod q, (p_marg a).toReal *
      tvDist ((condNoiseMeasure L b q r α' hr e a).map (g a)) ((torusGaussian β).map (g a)) ≤
      4 * ε := by
    have h1 := p_marg.tsum_coe
    rw [tsum_fintype] at h1
    ennreal_to_real at h1
    exact (Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (hcomp a) ENNReal.toReal_nonneg).trans_eq
      (by rw [← Finset.sum_mul, h1, one_mul])
  have hdtv := Cslib.Probability.PMF.dist_eq_tvDist_toMeasure_div_two p_marg u_marg
  rw [Cslib.Probability.PMF.dist_eq] at hdtv
  have hfrac : ε / (1 - ε) ≤ 2 * ε := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  linarith [tvDist_map_coefficientMod_discreteGaussian_le L b q r hr 0 ε hε0 (by linarith) hη_r]

/-- Exact distributional corollary of `tvDist_regevSample_le` under the simplified smoothing
premises `√2 * q * η_ε(L) ≤ r` and `r * ‖e‖ ≤ q * α'` (including the boundary `α' = 0`, where
`r * ‖e‖ ≤ 0` forces `e = 0`). -/
theorem tvDist_regevSample_le_of_mul_norm_le (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q]
    (r α' : ℝ) (hr : 0 < r)
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (e : E)
    (ε : ℝ) (hε0 : 0 < ε)
    (hη : Real.sqrt 2 * (q : ℝ) * smoothingParameter L ε ≤ r)
    (hre : r * ‖e‖ ≤ (q : ℝ) * α') :
    tvDist
      (regevSampleMeasure L b q r α' hr ((x₀ : E) + e))
      (torusLWEMeasure q (dualSecret L b q x₀) (Real.sqrt ((r * ‖e‖ / q) ^ 2 + α' ^ 2))) ≤
      6 * ε := by
  have hq : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  by_cases hα' : 0 < α'
  · have h1 : ‖e‖ / ((q : ℝ) * α') ≤ 1 / r :=
      (div_le_div_iff₀ (mul_pos hq hα') hr).mpr (by linarith)
    have h2 : (‖e‖ / ((q : ℝ) * α')) ^ 2 ≤ 1 / r ^ 2 := by
      simpa only [div_pow, one_pow] using
        pow_le_pow_left₀ (div_nonneg (norm_nonneg e) (mul_pos hq hα').le) h1 2
    have h4 : Real.sqrt (1 / r ^ 2 + (‖e‖ / ((q : ℝ) * α')) ^ 2) ≤ Real.sqrt 2 / r :=
      (Real.sqrt_le_sqrt (show _ ≤ 2 / r ^ 2 by
        have : (2 : ℝ) / r ^ 2 = 1 / r ^ 2 + 1 / r ^ 2 := by ring
        linarith)).trans_eq (by rw [Real.sqrt_div (by positivity), Real.sqrt_sq hr.le])
    have h5 : r / Real.sqrt 2 ≤ 1 / Real.sqrt (1 / r ^ 2 + (‖e‖ / ((q : ℝ) * α')) ^ 2) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two) (by positivity), one_mul, mul_comm]
      exact (le_div_iff₀ hr).mp h4
    exact tvDist_regevSample_le L b q r α' hr hα' x₀ e ε hε0
      (((le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mpr (by linarith)).trans h5)
  · rcases le_or_gt (1 / 2) ε with hεhalf | hεhalf
    · refine tvDist_le_add.trans ?_
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
      linarith
    have hα'0 : α' = 0 := by nlinarith [mul_nonneg hr.le (norm_nonneg e)]
    subst hα'0
    have he0 : e = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg e])
    subst he0
    let ψ (a : ι → ZMod q) : (ι → ZMod q) × UnitAddCircle :=
      (a, ((((∑ i, (a i).val * (dualSecret L b q x₀ i).val : ℕ) : ℝ) / (q : ℝ) : ℝ) :
        UnitAddCircle))
    have h0var : ((0 : ℝ) ^ 2 / (2 * Real.pi)).toNNReal = 0 := by simp
    have hregev : regevSampleMeasure L b q r 0 hr ((x₀ : E) + 0) =
        ((discreteGaussian L r hr 0).map (coefficientMod L b q)).toMeasure.map ψ := by
      rw [regevSampleMeasure, h0var, gaussianReal_zero_var, Measure.prod_dirac,
        Measure.map_map (measurable_regevSampleMap L b q _) measurable_prodMk_right,
        ← PMF.toMeasure_map _ _ (measurable_of_countable _),
        Measure.map_map (measurable_of_countable ψ) (measurable_of_countable _)]
      refine congrArg (Measure.map · _) (funext fun v ↦ Prod.ext rfl ?_)
      simpa only [Function.comp_def, add_zero, ψ] using
        div_inner_dualSubmodule_coe_unitAddCircle L b q x₀ v
    have htorus : torusLWEMeasure q (dualSecret L b q x₀)
          (Real.sqrt ((r * ‖(0 : E)‖ / (q : ℝ)) ^ 2 + 0 ^ 2)) =
        (PMF.uniformOfFintype (ι → ZMod q)).toMeasure.map ψ := by
      have hmp : Measurable (fun p : (ι → ZMod q) × UnitAddCircle ↦ (p.1, (ψ p.1).2 + p.2)) :=
        measurable_fst.prodMk
          (((measurable_of_countable (fun a ↦ (ψ a).2)).comp measurable_fst).add measurable_snd)
      rw [show Real.sqrt ((r * ‖(0 : E)‖ / (q : ℝ)) ^ 2 + 0 ^ 2) = 0 by simp, torusLWEMeasure,
        torusGaussian, h0var, gaussianReal_zero_var,
        Measure.map_dirac' AddCircle.measurable_mk', Measure.prod_dirac,
        Measure.map_map hmp measurable_prodMk_right]
      refine congrArg (Measure.map · _) (funext fun a ↦ Prod.ext rfl ?_)
      simp only [Function.comp_def, QuotientAddGroup.mk_zero, add_zero, ψ]
    rw [hregev, htorus]
    have hη_r : (q : ℝ) * smoothingParameter L ε ≤ r := by
      nlinarith [Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ 2 by norm_num),
        mul_nonneg hq.le (smoothingParameter_nonneg L ε)]
    have hfrac : ε / (1 - ε) ≤ 2 * ε := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
    linarith [Cslib.ForMathlib.MeasureTheory.tvDist_map_le
        ((discreteGaussian L r hr 0).map (coefficientMod L b q)).toMeasure
        (PMF.uniformOfFintype (ι → ZMod q)).toMeasure (measurable_of_countable ψ),
      tvDist_map_coefficientMod_discreteGaussian_le L b q r hr 0 ε hε0 (by linarith) hη_r]

/-- Exact distributional intermediate step toward #2767 and #1213 (after [Regev2009], §4
nearest-integer rounding, without a discrete-Gaussian sampling algorithm or finite-precision
arithmetic): applying `roundUnitAddCircle q` to the second coordinate gives a
`PMF ((ι → ZMod q) × ZMod q)` within half-L¹ statistical distance `3 * ε` of
`discreteLWESample q (dualSecret L b q x₀) (roundedGaussian q √((r * ‖e‖ / q)² + α'²))`. -/
theorem closeTo_regevSampleRounded (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q]
    (r α' : ℝ) (hr : 0 < r) (hα' : 0 < α')
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (e : E)
    (ε : ℝ) (hε0 : 0 < ε)
    (hη : (q : ℝ) * smoothingParameter L ε ≤ 1 / Real.sqrt (1 / r ^ 2 + (‖e‖ / (q * α')) ^ 2)) :
    CloseTo
      (regevSampleRounded L b q r α' hr ((x₀ : E) + e))
      (discreteLWESample q (dualSecret L b q x₀)
        (roundedGaussian q (Real.sqrt ((r * ‖e‖ / q) ^ 2 + α' ^ 2))))
      (ENNReal.ofReal (3 * ε)) := by
  rw [closeTo_ofReal_iff_tvDist_le (by positivity), regevSampleRounded_toMeasure,
    ← map_roundUnitAddCircle_torusLWEMeasure]
  have hdp := Cslib.ForMathlib.MeasureTheory.tvDist_map_le
    (regevSampleMeasure L b q r α' hr ((x₀ : E) + e))
    (torusLWEMeasure q (dualSecret L b q x₀) (Real.sqrt ((r * ‖e‖ / q) ^ 2 + α' ^ 2)))
    (measurable_id.prodMap (measurable_roundUnitAddCircle q))
  have hcont := tvDist_regevSample_le L b q r α' hr hα' x₀ e ε hε0 hη
  linarith

/-- Exact distributional `m`-sample tensorization step toward #2767 and #1213: `m` independent
rounded samples from `regevSampleRounded` are within half-L¹ statistical distance `m * (3 * ε)` of
`m` independent ideal discrete `ZMod q` LWE samples. -/
theorem closeTo_regevSampleRounded_pi (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (b : Module.Basis ι ℤ L) (q : ℕ) [NeZero q]
    (r α' : ℝ) (hr : 0 < r) (hα' : 0 < α')
    (x₀ : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (e : E)
    (ε : ℝ) (hε0 : 0 < ε)
    (hη : (q : ℝ) * smoothingParameter L ε ≤ 1 / Real.sqrt (1 / r ^ 2 + (‖e‖ / (q * α')) ^ 2))
    (m : ℕ) :
    CloseTo
      (Cslib.Probability.PMF.pi (fun _ : Fin m ↦
        regevSampleRounded L b q r α' hr ((x₀ : E) + e)))
      (Cslib.Probability.PMF.pi (fun _ : Fin m ↦
        discreteLWESample q (dualSecret L b q x₀)
          (roundedGaussian q (Real.sqrt ((r * ‖e‖ / q) ^ 2 + α' ^ 2)))))
      (ENNReal.ofReal ((m : ℝ) * (3 * ε))) := by
  have hone := (closeTo_ofReal_iff_dist_le (by positivity)).mp
    (closeTo_regevSampleRounded L b q r α' hr hα' x₀ e ε hε0 hη)
  refine closeTo_of_dist_le_ofReal ?_
  calc
    dist _ _ ≤ ∑ _ : Fin m, dist (regevSampleRounded L b q r α' hr ((x₀ : E) + e))
        (discreteLWESample q (dualSecret L b q x₀)
          (roundedGaussian q (Real.sqrt ((r * ‖e‖ / q) ^ 2 + α' ^ 2)))) :=
      Cslib.Probability.PMF.dist_pi_le_sum _ _
    _ = (m : ℝ) * dist _ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (m : ℝ) * (3 * ε) := mul_le_mul_of_nonneg_left hone (Nat.cast_nonneg m)

end RegevSampleCloseness

end ZLattice
