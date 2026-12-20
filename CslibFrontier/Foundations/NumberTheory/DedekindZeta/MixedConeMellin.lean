/-
Copyright (c) 2026 Axiom Math, The FLT Project, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, The FLT Project, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.DedekindZeta.IdealClassConeSeries
public import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.FractionalIdealShapeLattice
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

import CslibFrontier.Foundations.NumberTheory.DedekindZeta.GaussianConeMellin
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-!
# Fundamental-cone Mellin unfolding of fractional-ideal theta series

Unfolds the radial-logarithmic Mellin integral of `fractionalShapeIdealTheta K (mk0 K J) - 1`
over the infinite fundamental slab `unitFundamentalParamSet K` (`ℝ × [0, 1)^{r₁ + r₂ - 1}`)
into the fundamental-cone Dirichlet series `fundamentalConeZeta K J s` weighted by the
archimedean Gamma factors (`[Hecke1917Zeta, §3, eqs. (4)–(5), pp. 85–87]`).

Adapted from `AxiomMath/DedekindZetaZeroFree`
(`https://github.com/AxiomMath/DedekindZetaZeroFree`, commit
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`, Apache 2.0, `MixedConeMellin`,
`MixedConeMellinSummability`, and `MixedTraceNorm`, with change-of-variables helpers adapted from
`LeanPool/lean-pool` commit `68aa6ee63d20ad76bcc15f595adfc72949991f06`), reusing
`NumberFieldTheta.FractionalIdealShapeLattice` and `NumberFieldTheta.IdealElementDecomposition`.

## Main results

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.integrableOn_fractionalShapeIdealTheta_logMellin`:
  absolute Bochner integrability of the log-Mellin integrand on `unitFundamentalParamSet K` for
  `1 < s.re`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.setIntegral_fractionalShapeIdealTheta_logMellin`:
  explicit evaluation of the log-Mellin integral over `unitFundamentalParamSet K` in terms of
  `Gammaℝ s ^ r₁ * Gammaℂ s ^ r₂ * fundamentalConeZeta K J s` ([Hecke1917Zeta, §3, pp. 85–87]).

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper* [Hecke1917Zeta], §3,
  pp. 85–87.
-/

public section

noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Cslib.ForMathlib.NumberTheory.NumberFieldTheta
open scoped nonZeroDivisors

namespace Cslib.ForMathlib.NumberTheory.DedekindZeta

variable (K : Type*) [Field K] [NumberField K]

/-! ### Norm-square bridge and cone radial kernel -/

open Classical in
private theorem norm_sq_traceRadialScale_traceEmbedding
    (q : InfinitePlace K → ℝ) (hq : ∀ v, q v ≠ 0) (x : K) :
    ‖traceRadialScale K q hq (traceEmbedding K x)‖ ^ 2 =
      ∑ v : InfinitePlace K, (v.mult : ℝ) * (q v) ^ 2 * (v x) ^ 2 := by
  classical
  have hfst (w : {w : InfinitePlace K // IsReal w}) :
      (WithLp.fst (traceRadialScale K q hq (traceEmbedding K x))).ofLp w =
        q w.val * embedding_of_isReal w.property x := by
    have h := congrFun (congrArg Prod.fst (traceToMixed_traceRadialScale K q hq
      (traceEmbedding K x))) w
    rw [traceEmbedding, ContinuousLinearEquiv.apply_symm_apply] at h
    simp only [traceToMixed, mixedEmbedding.euclidean.toMixed, mixedSpaceOfRealSpace_apply] at h
    exact h
  have hsnd (w : {w : InfinitePlace K // IsComplex w}) :
      (WithLp.snd (traceRadialScale K q hq (traceEmbedding K x))).ofLp w =
        (q w.val : ℂ) * (Real.sqrt 2 • w.val.embedding x) := by
    have h := congrFun (congrArg Prod.snd (traceToMixed_traceRadialScale K q hq
      (traceEmbedding K x))) w
    rw [traceEmbedding, ContinuousLinearEquiv.apply_symm_apply] at h
    change divideBySqrtTwo ((WithLp.snd (traceRadialScale K q hq (traceEmbedding K x))).ofLp w) =
      (q w.val : ℂ) * (mixedEmbedding K x).snd w at h
    have h' := congrArg divideBySqrtTwo.symm h
    rw [ContinuousLinearEquiv.symm_apply_apply, divideBySqrtTwo_symm_apply,
      mixedEmbedding_apply_isComplex] at h'
    simpa [Complex.real_smul, mul_assoc, mul_comm (q w.val : ℂ)] using h'
  rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    sum_eq_sum_add_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun w _ ↦ ?_)
    (Finset.sum_congr rfl fun w _ ↦ ?_)
  · rw [hfst, Real.norm_eq_abs, sq_abs, mul_pow, mult_isReal, Nat.cast_one, one_mul,
      ← norm_embedding_of_isReal w.property x, Real.norm_eq_abs, sq_abs, mul_comm (q w.val ^ 2)]
  · rw [hsnd, norm_mul, _root_.norm_smul, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), ← InfinitePlace.norm_embedding_eq w.val x,
      mult_isComplex, Nat.cast_ofNat, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by norm_num)]
    ring

open Classical in
private theorem mixedGaussian_eq_exp_norm_sq
    (x : K) (q : InfinitePlace K → ℝ) (hq : ∀ v, q v ≠ 0) :
    mixedGaussian K x q =
      Complex.exp (-(Real.pi : ℂ) *
        (‖traceRadialScale K q hq (traceEmbedding K x)‖ : ℂ) ^ 2) := by
  unfold mixedGaussian
  rw [← norm_sq_traceRadialScale_traceEmbedding K q hq, Complex.ofReal_pow]

private def mixedConeRadialKernel (x : K) (s : ℂ) (y : realSpace K) : ℂ :=
  (mixedRadialJacobian K y : ℂ) * mixedMellinGaussian K x s (expMapBasis y)

private theorem mixedCone_expMapBasis_image_univ :
    expMapBasis '' (Set.univ : Set (realSpace K)) =
      Set.univ.pi (fun _ : InfinitePlace K ↦ Set.Ioi (0 : ℝ)) := by
  ext q
  constructor
  · rintro ⟨x, -, rfl⟩
    exact Set.mem_univ_pi.mpr fun w ↦ expMapBasis_pos x w
  · intro hq
    have htarget : q ∈ expMapBasis.target := hq
    exact ⟨expMapBasis.symm q, Set.mem_univ _, expMapBasis.right_inv htarget⟩

private theorem mixedCone_pi_restrict :
    Measure.pi (fun _ : InfinitePlace K ↦ (volume : Measure ℝ).restrict (Set.Ioi 0)) =
      (volume : Measure (realSpace K)).restrict
        (Set.univ.pi (fun _ : InfinitePlace K ↦ Set.Ioi (0 : ℝ))) := by
  rw [← Measure.restrict_pi_pi, ← MeasureTheory.volume_pi]

private theorem integral_mixedConeRadialKernel (x : K) (s : ℂ) :
    (∫ y : realSpace K, mixedConeRadialKernel K x s y) =
      ∫ q : realSpace K, mixedMellinGaussian K x s q
        ∂Measure.pi (fun _ : InfinitePlace K ↦ (volume : Measure ℝ).restrict (Set.Ioi 0)) := by
  rw [mixedCone_pi_restrict, ← mixedCone_expMapBasis_image_univ]
  symm
  convert setIntegral_expMapBasis_image (K := K) MeasurableSet.univ
    (mixedMellinGaussian K x s) using 1
  simp only [setIntegral_univ, mixedConeRadialKernel, mixedRadialJacobian,
    Complex.real_smul, mul_comm (b := (Module.finrank ℚ K : ℝ))]

private theorem integrable_mixedConeRadialKernel {x : K} (hx : x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    Integrable (mixedConeRadialKernel K x s) := by
  have h := integrable_mixedMellinGaussian K x hx s hs
  rw [mixedCone_pi_restrict, ← mixedCone_expMapBasis_image_univ] at h
  have h' := (integrableOn_expMapBasis_image_iff (K := K) MeasurableSet.univ
    (mixedMellinGaussian K x s)).mp h
  change Integrable (fun y ↦ (mixedRadialJacobian K y : ℂ) *
    mixedMellinGaussian K x s (expMapBasis y))
  simpa only [integrableOn_univ, mixedConeRadialKernel, mixedRadialJacobian, smul_eq_mul,
    Complex.real_smul, mul_comm (b := (Module.finrank ℚ K : ℝ))] using h'

private theorem integral_norm_mixedConeRadialKernel (x : K) (s : ℂ) :
    (∫ y : realSpace K, ‖mixedConeRadialKernel K x s y‖) =
      ∫ q : realSpace K, ‖mixedMellinGaussian K x s q‖
        ∂Measure.pi (fun _ : InfinitePlace K ↦ (volume : Measure ℝ).restrict (Set.Ioi 0)) := by
  classical
  rw [mixedCone_pi_restrict, ← mixedCone_expMapBasis_image_univ]
  symm
  convert setIntegral_expMapBasis_image (K := K) MeasurableSet.univ
    (fun q ↦ ‖mixedMellinGaussian K x s q‖) using 1
  simp only [setIntegral_univ]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun y ↦ ?_
  have hprod : 0 < ∏ v : {v : InfinitePlace K // IsComplex v}, expMapBasis y v.val :=
    Finset.prod_pos fun _ _ ↦ expMapBasis_pos _ _
  have hreg := Units.regulator_pos K
  have hpos : 0 ≤ mixedRadialJacobian K y := by unfold mixedRadialJacobian; positivity
  dsimp only [mixedConeRadialKernel]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos]
  simp only [smul_eq_mul, mixedRadialJacobian, mul_comm (b := (Module.finrank ℚ K : ℝ))]

private theorem mixedConeRadialKernel_add_unitCoordinateShift
    (x : K) (s : ℂ) (y : realSpace K) (z : unitShiftIndex K) :
    mixedConeRadialKernel K x s (y + unitCoordinateShift z) =
      mixedConeRadialKernel K (((fundamentalUnitForShift z : (𝓞 K)ˣ) : K) * x) s y := by
  simp only [mixedConeRadialKernel, mixedRadialJacobian_mul_mixedMellinGaussian]
  have hrad : (y + unitCoordinateShift z) Units.dirichletUnitTheorem.w₀ =
      y Units.dirichletUnitTheorem.w₀ := by simp [unitCoordinateShift]
  rw [hrad, expMapBasis_add_unitCoordinateShift]
  congr 1
  unfold mixedGaussian
  congr 3
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [map_mul]
  ring

private theorem hasSum_integral_norm_mixedConeRadialKernel_unitSlab
    (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun z : unitShiftIndex K ↦
      ∫ y in unitFundamentalParamSet K, ‖mixedConeRadialKernel K
        (((fundamentalUnitForShift z : (𝓞 K)ˣ) : K) * idealSetElement K J a) s y‖)
      (∫ y : realSpace K, ‖mixedConeRadialKernel K (idealSetElement K J a) s y‖) := by
  classical
  let f : realSpace K → ℝ := fun y ↦ ‖mixedConeRadialKernel K (idealSetElement K J a) s y‖
  have hf : Integrable f :=
    (integrable_mixedConeRadialKernel K (idealSetElement_ne_zero K J a) hs).norm
  have hp : HasSum (fun z : unitShiftIndex K ↦ ∫ y in unitFundamentalTranslate z, f y)
      (∫ y, f y) := by
    simpa only [iUnion_unitFundamentalTranslate, setIntegral_univ] using
      hasSum_integral_iUnion (fun z : unitShiftIndex K ↦ measurableSet_unitFundamentalTranslate z)
        pairwise_disjoint_unitFundamentalTranslate
        (by rw [iUnion_unitFundamentalTranslate]; simpa only [integrableOn_univ] using hf)
  refine hp.congr_fun fun z ↦ ?_
  rw [setIntegral_unitFundamentalTranslate f z]
  refine setIntegral_congr_fun measurableSet_unitFundamentalParamSet fun y _ ↦ ?_
  exact congrArg norm (mixedConeRadialKernel_add_unitCoordinateShift K
    (idealSetElement K J a) s y z).symm

private theorem hasSum_integral_mixedMellinGaussian_idealSet
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : idealSet K J ↦
      ∫ q : InfinitePlace K → ℝ, mixedMellinGaussian K (idealSetElement K J a) s q
        ∂Measure.pi (fun _v : InfinitePlace K ↦ (volume : Measure ℝ).restrict (Set.Ioi 0)))
      (((1 / 2 : ℂ) ^ nrRealPlaces K * (1 / 4 : ℂ) ^ nrComplexPlaces K *
          Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K) *
        fundamentalConeZeta K J s) := by
  have h := (hasSum_idealSet_inverseNormPower K J hs).mul_left
    ((1 / 2 : ℂ) ^ nrRealPlaces K * (1 / 4 : ℂ) ^ nrComplexPlaces K *
      Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K)
  refine h.congr_fun fun a ↦ ?_
  rw [integral_mixedMellinGaussian K (idealSetElement K J a) (idealSetElement_ne_zero K J a) s
    (lt_trans zero_lt_one hs)]
  congr 2
  exact_mod_cast absNorm_idealSetElement K J a

private theorem summable_prod_integral_norm_mixedConeRadialKernel_unitSlab
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : idealSet K J × unitShiftIndex K ↦
      ∫ y in unitFundamentalParamSet K, ‖mixedConeRadialKernel K
        (((fundamentalUnitForShift p.snd : (𝓞 K)ˣ) : K) * idealSetElement K J p.fst) s y‖) := by
  classical
  refine (summable_prod_of_nonneg fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun a ↦
    (hasSum_integral_norm_mixedConeRadialKernel_unitSlab K J a (lt_trans zero_lt_one hs)).summable,
    ?_⟩
  have hbase := (hasSum_idealSet_inverseNormPower K J (s := (s.re : ℂ)) hs).summable.norm
  have hsum_ideal : Summable (fun a : idealSet K J ↦
      ∫ q : InfinitePlace K → ℝ, ‖mixedMellinGaussian K (idealSetElement K J a) s q‖
        ∂Measure.pi (fun _v : InfinitePlace K ↦ (volume : Measure ℝ).restrict (Set.Ioi 0))) := by
    refine (hbase.mul_left ((1 / 2 : ℝ) ^ nrRealPlaces K * (1 / 4 : ℝ) ^ nrComplexPlaces K *
      ‖Complex.Gammaℝ (s.re : ℂ)‖ ^ nrRealPlaces K *
      ‖Complex.Gammaℂ (s.re : ℂ)‖ ^ nrComplexPlaces K)).congr fun a ↦ ?_
    rw [integral_norm_mixedMellinGaussian K (idealSetElement K J a) (idealSetElement_ne_zero K J a)
      s (lt_trans zero_lt_one hs), absNorm_idealSetElement K J a, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (idealSetIntNorm_ne_zero K J a)))]
    simp
  refine hsum_ideal.congr fun a ↦ ?_
  rw [(hasSum_integral_norm_mixedConeRadialKernel_unitSlab K J a
    (lt_trans zero_lt_one hs)).tsum_eq, integral_norm_mixedConeRadialKernel]

/-! ### Nonzero cone theta decomposition and log-Mellin unfolding -/

private theorem coneTheta_eq_one_add_nonzero
    (J : (Ideal (𝓞 K))⁰) (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J) q hq =
      1 + ∑' x : nonzeroIdealElement K J, mixedGaussian K (((x : 𝓞 K) : K)) q := by
  classical
  let I := FractionalIdeal.mk0 K J
  have hxJ (x : ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) :
      ∃ y ∈ (J : Ideal (𝓞 K)), algebraMap (𝓞 K) K y = (x : K) := by
    have hx : (x : K) ∈ (FractionalIdeal.mk0 K J : FractionalIdeal (𝓞 K)⁰ K) := x.prop
    simpa only [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] using hx
  let eJ : ↥(J : Ideal (𝓞 K)) ≃ ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) :=
    { toFun := fun x ↦ ⟨((x : 𝓞 K) : K), by
        change ((x : 𝓞 K) : K) ∈ (FractionalIdeal.mk0 K J : FractionalIdeal (𝓞 K)⁰ K)
        rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
        exact ⟨(x : 𝓞 K), x.prop, rfl⟩⟩
      invFun := fun x ↦ ⟨(hxJ x).choose, (hxJ x).choose_spec.left⟩
      left_inv := fun x ↦ Subtype.ext <| RingOfIntegers.coe_injective <|
        (hxJ ⟨((x : 𝓞 K) : K), by
          change ((x : 𝓞 K) : K) ∈ (FractionalIdeal.mk0 K J : FractionalIdeal (𝓞 K)⁰ K)
          rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
          exact ⟨(x : 𝓞 K), x.prop, rfl⟩⟩).choose_spec.right
      right_inv := fun x ↦ Subtype.ext (hxJ x).choose_spec.right }
  let eShape := eJ.trans (fractionalIdealElementShapeEquiv K I q hq)
  let f : ↥(J : Ideal (𝓞 K)) → ℂ := fun x ↦ mixedGaussian K (((x : 𝓞 K) : K)) q
  have hs : Summable f :=
    (eShape.summable_iff.mpr (summable_latticeGaussian (shapeIdealLattice K I q hq)
      Real.pi_pos)).congr fun x ↦ by
      dsimp only [Function.comp_apply, f, eShape, eJ]
      rw [Equiv.trans_apply, fractionalIdealElementShapeEquiv_coe,
        ← mixedGaussian_eq_exp_norm_sq]
      rfl
  have heq : fractionalShapeIdealTheta K I q hq = ∑' x, f x := by
    rw [fractionalShapeIdealTheta, latticeTheta, ← eShape.tsum_eq]
    refine tsum_congr fun x ↦ ?_
    dsimp only [eShape, eJ, Equiv.trans_apply]
    rw [fractionalIdealElementShapeEquiv_coe, ← mixedGaussian_eq_exp_norm_sq]
    rfl
  let eNz : nonzeroIdealElement K J ≃
      {x : ↥(J : Ideal (𝓞 K)) // x ∉ ({0} : Finset ↥(J : Ideal (𝓞 K)))} :=
    { toFun := fun x ↦ ⟨⟨x.val, x.property.left⟩, fun hx ↦
        x.property.right (congrArg Subtype.val (Finset.mem_singleton.mp hx))⟩
      invFun := fun x ↦ ⟨x.val.val, x.val.property,
        fun hx ↦ x.property (Finset.mem_singleton.mpr (Subtype.ext hx))⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [heq, ← hs.sum_add_tsum_subtype_compl ({0} : Finset ↥(J : Ideal (𝓞 K))),
    Finset.sum_singleton, show f 0 = 1 by simp [f, mixedGaussian], ← eNz.tsum_eq]
  rfl

private theorem coneRadialConstant_ne_zero :
    ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
      Units.regulator K) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (mul_pos (mul_pos (by positivity)
    (Nat.cast_pos.mpr Module.finrank_pos)) (Units.regulator_pos K)).ne'

private theorem cone_tsum_radialKernel
    (J : (Ideal (𝓞 K))⁰) (s : ℂ) (y : realSpace K) :
    (∑' x : nonzeroIdealElement K J, mixedConeRadialKernel K (((x : 𝓞 K) : K)) s y) =
      (((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
        Units.regulator K : ℝ) : ℂ) *
      (Complex.exp ((Module.finrank ℚ K : ℂ) * s * (y Units.dirichletUnitTheorem.w₀ : ℂ)) *
        (fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J) (expMapBasis y)
          (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) - 1)) := by
  rw [coneTheta_eq_one_add_nonzero, add_sub_cancel_left, ← mul_assoc, ← tsum_mul_left]
  exact tsum_congr fun x ↦ mixedRadialJacobian_mul_mixedMellinGaussian K y (((x : 𝓞 K) : K)) s

private theorem cone_summable_integral_norm
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun x : nonzeroIdealElement K J ↦ ∫ y in unitFundamentalParamSet K,
      ‖mixedConeRadialKernel K (((x : 𝓞 K) : K)) s y‖) := by
  rw [← (idealElementMulDecompositionEquiv K J).summable_iff]
  convert summable_prod_integral_norm_mixedConeRadialKernel_unitSlab K J hs using 1
  funext p
  refine setIntegral_congr_fun measurableSet_unitFundamentalParamSet fun y _ ↦ ?_
  rw [idealElementMulDecompositionEquiv_coe]

/-- Bochner integrability of the log-Mellin integrand of `fractionalShapeIdealTheta - 1` on
`unitFundamentalParamSet K` for `1 < s.re` ([Hecke1917Zeta, §3, p. 86]). -/
theorem integrableOn_fractionalShapeIdealTheta_logMellin
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn
      (fun y : realSpace K ↦
        Complex.exp ((Module.finrank ℚ K : ℂ) * s * (y Units.dirichletUnitTheorem.w₀ : ℂ)) *
          (fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J) (expMapBasis y)
            (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) - 1))
      (unitFundamentalParamSet K) := by
  classical
  have := countable_nonzeroIdealElement K J
  let μ := (volume : Measure (realSpace K)).restrict (unitFundamentalParamSet K)
  have hF_int (x : nonzeroIdealElement K J) :
      Integrable (mixedConeRadialKernel K (((x : 𝓞 K) : K)) s) μ :=
    (integrable_mixedConeRadialKernel K (RingOfIntegers.coe_ne_zero_iff.mpr x.prop.right)
      (lt_trans zero_lt_one hs)).integrableOn
  let G : nonzeroIdealElement K J → Lp ℂ 1 μ := fun i ↦ (hF_int i).toL1 _
  have hG_norm : Summable fun i ↦ ‖G i‖ := (cone_summable_integral_norm K J hs).congr fun i ↦ by
    dsimp only [G]
    rw [Integrable.norm_toL1_eq_lintegral_eNorm _ (hF_int i),
      integral_norm_eq_lintegral_eNorm (hF_int i).aestronglyMeasurable]
  have hG_enorm : (∑' i, ‖G i‖ₑ) ≠ ⊤ := by
    simp only [eNorm_eq_nnNorm, ENNReal.tsum_coe_ne_top_iff_summable]
    exact NNReal.summable_coe.mp (by simpa using hG_norm)
  have hcoe : (⇑(∑' i, G i) : realSpace K → ℂ) =ᵐ[μ] fun y ↦
      ∑' i : nonzeroIdealElement K J, mixedConeRadialKernel K (((i : 𝓞 K) : K)) s y := by
    filter_upwards [Lp.coeFn_tsum hG_enorm,
      ae_all_iff.mpr (fun i ↦ (hF_int i).coeFn_toL1)] with y hsum hterm
    exact hsum.trans (tsum_congr hterm)
  have hscaled : IntegrableOn (fun y ↦
      (((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
        Units.regulator K : ℝ) : ℂ)⁻¹ *
      ∑' i : nonzeroIdealElement K J, mixedConeRadialKernel K (((i : 𝓞 K) : K)) s y)
      (unitFundamentalParamSet K) :=
    ((L1.integrable_coeFn (∑' i, G i)).congr hcoe).const_mul _
  refine hscaled.congr_fun (fun y _ ↦ ?_) measurableSet_unitFundamentalParamSet
  dsimp only
  rw [cone_tsum_radialKernel, ← mul_assoc, inv_mul_cancel₀ (coneRadialConstant_ne_zero K), one_mul]

/-- Evaluation of the log-Mellin integral of `fractionalShapeIdealTheta - 1` over
`unitFundamentalParamSet K` ([Hecke1917Zeta, §3, eqs. (4)–(5), pp. 85–87]). -/
theorem setIntegral_fractionalShapeIdealTheta_logMellin
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    (∫ y : realSpace K in unitFundamentalParamSet K,
      Complex.exp ((Module.finrank ℚ K : ℂ) * s * (y Units.dirichletUnitTheorem.w₀ : ℂ)) *
        (fractionalShapeIdealTheta K (FractionalIdeal.mk0 K J) (expMapBasis y)
          (fun w ↦ ne_of_gt (expMapBasis_pos _ w)) - 1)) =
      (2 : ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K) : ℤ)) /
        ((Module.finrank ℚ K : ℂ) * (Units.regulator K : ℂ)) *
        Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K *
        fundamentalConeZeta K J s := by
  classical
  have := countable_nonzeroIdealElement K J
  have := countable_idealSet K J
  have hi (x : nonzeroIdealElement K J) : IntegrableOn
      (mixedConeRadialKernel K (((x : 𝓞 K) : K)) s) (unitFundamentalParamSet K) :=
    (integrable_mixedConeRadialKernel K (RingOfIntegers.coe_ne_zero_iff.mpr x.prop.right)
      (lt_trans zero_lt_one hs)).integrableOn
  have hp : Summable (fun p : idealSet K J × unitShiftIndex K ↦ ∫ y in unitFundamentalParamSet K,
      mixedConeRadialKernel K
        (((fundamentalUnitForShift p.snd : (𝓞 K)ˣ) : K) * idealSetElement K J p.fst) s y) :=
    (summable_prod_integral_norm_mixedConeRadialKernel_unitSlab K J hs).of_norm_bounded
      fun _ ↦ norm_integral_le_integral_norm _
  have htsum_eq : (∫ y in unitFundamentalParamSet K,
      ∑' x : nonzeroIdealElement K J, mixedConeRadialKernel K (((x : 𝓞 K) : K)) s y) =
      ((1 / 2 : ℂ) ^ nrRealPlaces K * (1 / 4 : ℂ) ^ nrComplexPlaces K *
        Complex.Gammaℝ s ^ nrRealPlaces K * Complex.Gammaℂ s ^ nrComplexPlaces K) *
        fundamentalConeZeta K J s := by
    rw [← integral_tsum_of_summable_integral_norm hi (cone_summable_integral_norm K J hs),
      ← (idealElementMulDecompositionEquiv K J).tsum_eq]
    have hrw : ∀ p : idealSet K J × unitShiftIndex K, (∫ y in unitFundamentalParamSet K,
        mixedConeRadialKernel K (((idealElementMulDecompositionEquiv K J p : 𝓞 K) : K)) s y) =
        ∫ y in unitFundamentalParamSet K, mixedConeRadialKernel K
          (((fundamentalUnitForShift p.snd : (𝓞 K)ˣ) : K) * idealSetElement K J p.fst) s y :=
      fun p ↦ setIntegral_congr_fun measurableSet_unitFundamentalParamSet fun y _ ↦ by
        rw [idealElementMulDecompositionEquiv_coe]
    rw [tsum_congr hrw, hp.tsum_prod]
    have hin (a : idealSet K J) : (∑' z : unitShiftIndex K, ∫ y in unitFundamentalParamSet K,
        mixedConeRadialKernel K
          (((fundamentalUnitForShift z : (𝓞 K)ˣ) : K) * idealSetElement K J a) s y) =
        ∫ q : realSpace K, mixedMellinGaussian K (idealSetElement K J a) s q
          ∂Measure.pi (fun _ : InfinitePlace K ↦ (volume : Measure ℝ).restrict (Set.Ioi 0)) := by
      rw [← integral_mixedConeRadialKernel, integral_eq_tsum_setIntegral_add_unitCoordinateShift _
        (integrable_mixedConeRadialKernel K (idealSetElement_ne_zero K J a)
          (lt_trans zero_lt_one hs))]
      exact tsum_congr fun z ↦ setIntegral_congr_fun measurableSet_unitFundamentalParamSet
        fun y _ ↦
          (mixedConeRadialKernel_add_unitCoordinateShift K (idealSetElement K J a) s y z).symm
    rw [tsum_congr hin]
    exact (hasSum_integral_mixedMellinGaussian_idealSet K J hs).tsum_eq
  simp_rw [cone_tsum_radialKernel] at htsum_eq
  rw [integral_const_mul] at htsum_eq
  have hi' := congrArg (fun z : ℂ ↦ ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K *
    (Module.finrank ℚ K : ℝ) * Units.regulator K) : ℝ) : ℂ)⁻¹ * z) htsum_eq
  rw [← mul_assoc, inv_mul_cancel₀ (coneRadialConstant_ne_zero K), one_mul] at hi'
  have hnorm : ((((2 : ℝ)⁻¹ ^ nrComplexPlaces K * (Module.finrank ℚ K : ℝ) *
      Units.regulator K) : ℝ) : ℂ)⁻¹ *
      ((1 / 2 : ℂ) ^ nrRealPlaces K * (1 / 4 : ℂ) ^ nrComplexPlaces K) =
      (2 : ℂ) ^ (-(↑(nrRealPlaces K + nrComplexPlaces K) : ℤ)) /
        ((Module.finrank ℚ K : ℂ) * (Units.regulator K : ℂ)) := by
    push_cast
    rw [zpow_neg, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_natCast, zpow_natCast,
      show (1 / 4 : ℂ) = (2 : ℂ)⁻¹ ^ 2 by norm_num, one_div, inv_pow, ← pow_mul, Nat.mul_comm 2,
      pow_mul]
    simp only [mul_inv_rev, inv_inv, inv_pow]
    field_simp
  calc
    _ = _ := hi'
    _ = _ := by rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hnorm]

end Cslib.ForMathlib.NumberTheory.DedekindZeta

end
