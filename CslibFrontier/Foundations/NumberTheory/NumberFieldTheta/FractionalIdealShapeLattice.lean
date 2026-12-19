/-
Copyright (c) 2026 The FLT Project, Axiom Math, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project, Axiom Math, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.GaussianLattice
public import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.TraceIdealDuality

import CslibFrontier.Tactic.ENNRealToReal

/-!
# Radial-shape fractional ideal lattices and Poisson summation

Deforms `traceIdealLattice K I` by a place-wise nonzero scaling `q : InfinitePlace K → ℝ`
(`shapeIdealLattice K I q hq`), computes its covolume, identifies its inner-product dual lattice
with the conjugate shape lattice for `traceDualIdealUnit K I` and `w ↦ (q w)⁻¹`, and establishes
Poisson summation for `fractionalShapeIdealTheta K I q hq` ([Hecke1917Zeta, §2, pp. 82–84]).

## Main definitions

* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.traceRadialScale`: place-wise radial scaling on
  `mixedEmbedding.euclidean.mixedSpace K`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.shapeIdealLattice`: the deformed fractional ideal
  lattice `I` scaled at each infinite place by `q`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.conjugateShapeIdealLattice`: conjugate of
  `shapeIdealLattice K I q hq` under `traceConjugation K`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.fractionalIdealElementShapeEquiv`: bijection
  between `I` and `shapeIdealLattice K I q hq`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.fractionalShapeIdealTheta`: Gaussian theta
  series `latticeTheta (shapeIdealLattice K I q hq) π`.

## Main results

* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.covolume_traceIdealLattice`:
  `covolume (traceIdealLattice K I) = absNorm I * √|discr K|`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.dualLattice_shapeIdealLattice`: duality between
  `shapeIdealLattice K I q hq` and `conjugateShapeIdealLattice K (traceDualIdealUnit K I) q⁻¹`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.covolume_shapeIdealLattice`: explicit covolume
  formula in terms of `|(∏_{w real} q w) * ∏_{w complex} (q w)²|` and `absNorm I * √|discr K|`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.fractionalShapeIdealTheta_poissonSummation`:
  Hecke's theta transformation identity for `fractionalShapeIdealTheta`
  ([Hecke1917Zeta, §2, pp. 83–84]).

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper* [Hecke1917Zeta], §2,
  pp. 82–84.
* Ported from `AxiomMath/DedekindZetaZeroFree` commit
  `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4` (`FractionalIdealShapeLattice.lean`, derived from
  `LeanPool/lean-pool` commit `68aa6ee63d20ad76bcc15f595adfc72949991f06`, Apache-2.0).
-/

public section

noncomputable section

open Complex Module NumberField NumberField.InfinitePlace
open scoped nonZeroDivisors RealInnerProductSpace

namespace Cslib.ForMathlib.NumberTheory.NumberFieldTheta

section TraceCovolume

variable (K : Type*) [Field K] [NumberField K]

private def traceToEuclidean :
    mixedEmbedding.euclidean.mixedSpace K ≃L[ℝ] mixedEmbedding.euclidean.mixedSpace K :=
  (traceToMixed K).trans (mixedEmbedding.euclidean.toMixed K).symm

open Classical in
private theorem traceIdealLattice_eq_comap_euclideanIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    traceIdealLattice K I =
      ZLattice.comap ℝ (euclideanIdealLattice K I) (traceToEuclidean K).toLinearMap :=
  rfl

private theorem divideBySqrtTwo_toLinearMap :
    (divideBySqrtTwo : ℂ ≃L[ℝ] ℂ).toLinearMap = (Real.sqrt 2)⁻¹ • LinearMap.id :=
  rfl

private theorem det_divideBySqrtTwo :
    LinearMap.det (divideBySqrtTwo : ℂ ≃L[ℝ] ℂ).toLinearMap = 2⁻¹ := by
  rw [divideBySqrtTwo_toLinearMap, LinearMap.det_smul]
  simp

omit [NumberField K] in
private theorem unscaleComplexCoordinates_toLinearMap :
    (unscaleComplexCoordinates K).toLinearMap =
      LinearMap.pi (fun w ↦ (divideBySqrtTwo : ℂ ≃L[ℝ] ℂ).toLinearMap.comp (LinearMap.proj w)) := by
  apply LinearMap.ext
  intro z
  funext w
  simp [unscaleComplexCoordinates]

open Classical in
private theorem det_unscaleComplexCoordinates :
    LinearMap.det (unscaleComplexCoordinates K).toLinearMap = (2⁻¹) ^ nrComplexPlaces K := by
  rw [unscaleComplexCoordinates_toLinearMap, LinearMap.det_pi]
  simp [det_divideBySqrtTwo]

private theorem det_traceToEuclidean :
    LinearMap.det (traceToEuclidean K).toLinearMap = (2⁻¹) ^ nrComplexPlaces K := by
  let u := (ContinuousLinearEquiv.refl ℝ ({w : InfinitePlace K // IsReal w} → ℝ)).prodCongr
    (unscaleComplexCoordinates K)
  have hmap : (traceToEuclidean K).toLinearMap =
      (mixedEmbedding.euclidean.toMixed K).symm.toLinearEquiv.toLinearMap.comp
        (u.toLinearMap.comp
          ((mixedEmbedding.euclidean.toMixed K).symm.toLinearEquiv.symm.toLinearMap)) :=
    LinearMap.ext fun _ ↦ rfl
  rw [hmap,
    LinearMap.det_conj u.toLinearMap (mixedEmbedding.euclidean.toMixed K).symm.toLinearEquiv]
  change LinearMap.det (LinearMap.prodMap (LinearMap.id (R := ℝ)
      (M := {w : InfinitePlace K // IsReal w} → ℝ)) (unscaleComplexCoordinates K).toLinearMap) = _
  rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, det_unscaleComplexCoordinates]

private theorem covolume_comap_continuousLinearEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (μ : MeasureTheory.Measure E) [MeasureTheory.Measure.IsAddHaarMeasure μ]
    (e : E ≃L[ℝ] E) :
    ZLattice.covolume (ZLattice.comap ℝ L e.toLinearMap) μ =
      |LinearMap.det e.toLinearMap|⁻¹ * ZLattice.covolume L μ := by
  classical
  let b := Free.chooseBasis ℤ L
  have hfund : ZSpan.fundamentalDomain
        ((b.ofZLatticeComap ℝ L e.toLinearEquiv).ofZLatticeBasis ℝ
          (ZLattice.comap ℝ L e.toLinearMap)) =
      e ⁻¹' ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L) := by
    rw [← e.image_symm_eq_preimage, ← e.symm.coe_toLinearEquiv, ZSpan.map_fundamentalDomain]
    congr 1
    ext
    simp
  have hmeasure : μ (e ⁻¹' ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) =
      ENNReal.ofReal |(LinearMap.det e.toLinearMap)⁻¹| *
        μ (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) :=
    MeasureTheory.Measure.addHaar_preimage_linearMap μ
      (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero _
  have hfin : μ (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ L)) ≠ ⊤ :=
    (Bornology.IsBounded.measure_lt_top (ZSpan.fundamentalDomain_isBounded _)).ne
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ μ
      (ZLattice.isAddFundamentalDomain (b.ofZLatticeComap ℝ L e.toLinearEquiv) μ),
    ZLattice.covolume_eq_measure_fundamentalDomain L μ (ZLattice.isAddFundamentalDomain b μ),
    hfund, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, hmeasure]
  ennreal_to_real
  simp

open Classical in
/-- The covolume of `traceIdealLattice K I` is `absNorm I * √|discr K|`
([Hecke1917Zeta, §1, p. 81]). -/
theorem covolume_traceIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ZLattice.covolume (traceIdealLattice K I) =
      FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) * √|discr K| := by
  rw [traceIdealLattice_eq_comap_euclideanIdealLattice K I,
    covolume_comap_continuousLinearEquiv (euclideanIdealLattice K I) MeasureTheory.volume
      (traceToEuclidean K),
    det_traceToEuclidean, covolume_euclideanIdealLattice]
  have hpos : 0 < (2⁻¹ : ℝ) ^ nrComplexPlaces K := by positivity
  grind

end TraceCovolume

section ShapeLattice

open mixedEmbedding

variable (K : Type*) [Field K] [NumberField K]

/-- Place-wise scaling vector `q : InfinitePlace K → ℝ` (nonzero everywhere) as a unit of
`mixedSpace K`. -/
@[expose] def radialMixedSpaceUnit (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    (mixedSpace K)ˣ where
  val := mixedSpaceOfRealSpace q
  inv := mixedSpaceOfRealSpace fun w ↦ (q w)⁻¹
  val_inv := by
    rw [mixedSpaceOfRealSpace_apply, mixedSpaceOfRealSpace_apply]
    exact Prod.ext (funext fun w ↦ by simp [hq w.val]) (funext fun w ↦ by simp_all)
  inv_val := by
    rw [mixedSpaceOfRealSpace_apply, mixedSpaceOfRealSpace_apply]
    exact Prod.ext (funext fun w ↦ by simp [hq w.val]) (funext fun w ↦ by simp_all)

omit [NumberField K] in
/-- Value coercion of `radialMixedSpaceUnit K q hq`. -/
@[simp]
theorem radialMixedSpaceUnit_val (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    (radialMixedSpaceUnit K q hq : mixedSpace K) = mixedSpaceOfRealSpace q :=
  rfl

open Classical in
/-- Radial scaling of `mixedEmbedding.euclidean.mixedSpace K` induced by `q : InfinitePlace K → ℝ`
at every infinite place. -/
@[expose] def traceRadialScale (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    mixedEmbedding.euclidean.mixedSpace K ≃L[ℝ] mixedEmbedding.euclidean.mixedSpace K :=
  ((traceToMixed K).toLinearEquiv.trans
    ((radialMixedSpaceUnit K q hq).mulLeftLinearEquiv ℝ (mixedSpace K))).trans
    (traceToMixed K).symm.toLinearEquiv |>.toContinuousLinearEquiv

/-- `traceToMixed K (traceRadialScale K q hq v) = mixedSpaceOfRealSpace q * traceToMixed K v`. -/
theorem traceToMixed_traceRadialScale (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (v : mixedEmbedding.euclidean.mixedSpace K) :
    traceToMixed K (traceRadialScale K q hq v) = mixedSpaceOfRealSpace q * traceToMixed K v := by
  rw [traceRadialScale]
  simp

open Classical in
/-- `traceRadialScale K q hq` is self-adjoint with respect to the Euclidean inner product. -/
theorem inner_traceRadialScale (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (v z : mixedEmbedding.euclidean.mixedSpace K) :
    inner ℝ (traceRadialScale K q hq v) z = inner ℝ v (traceRadialScale K q hq z) := by
  suffices
      (∑ w : {w : InfinitePlace K // IsReal w},
          (WithLp.fst z).ofLp w * (q w.val * (WithLp.fst v).ofLp w)) +
        ∑ w : {w : InfinitePlace K // IsComplex w},
          (((WithLp.snd z).ofLp w).re *
              (Real.sqrt 2 * (q w.val * divideBySqrtTwo ((WithLp.snd v).ofLp w)).re) +
            ((WithLp.snd z).ofLp w).im *
              (Real.sqrt 2 * (q w.val * divideBySqrtTwo ((WithLp.snd v).ofLp w)).im)) =
        (∑ w : {w : InfinitePlace K // IsReal w},
            q w.val * (WithLp.fst z).ofLp w * (WithLp.fst v).ofLp w) +
          ∑ w : {w : InfinitePlace K // IsComplex w},
            (Real.sqrt 2 * (q w.val * divideBySqrtTwo ((WithLp.snd z).ofLp w)).re *
                ((WithLp.snd v).ofLp w).re +
              Real.sqrt 2 * (q w.val * divideBySqrtTwo ((WithLp.snd z).ofLp w)).im *
                ((WithLp.snd v).ofLp w).im) by
    simpa [traceRadialScale, traceToMixed, unscaleComplexCoordinates,
      mixedEmbedding.euclidean.toMixed, mixedSpaceOfRealSpace_apply, radialMixedSpaceUnit,
      WithLp.prod_inner_apply, PiLp.inner_apply, LinearEquiv.prodCongr_symm,
      LinearEquiv.prodCongr_apply, ContinuousLinearEquiv.prodCongr_symm,
      ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.piCongrRight_symm_apply]
  refine congrArg₂ (· + ·) (by grind) (Finset.sum_congr rfl fun w _ ↦ ?_)
  simp only [divideBySqrtTwo, ContinuousLinearEquiv.smulLeft_apply_apply, Units.smul_def,
    Units.val_mk0, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, zero_mul, sub_zero, add_zero]
  ring

/-- The inverse of `traceRadialScale K q hq` is `traceRadialScale K q⁻¹`. -/
theorem traceRadialScale_symm_apply (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (v : mixedEmbedding.euclidean.mixedSpace K) :
    (traceRadialScale K q hq).symm v =
      traceRadialScale K (fun w ↦ (q w)⁻¹) (fun w ↦ inv_ne_zero (hq w)) v := by
  apply (traceToMixed K).injective
  rw [traceToMixed_traceRadialScale]
  have h := traceToMixed_traceRadialScale K q hq ((traceRadialScale K q hq).symm v)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [mixedSpaceOfRealSpace_apply]
  apply Prod.ext
  · funext w
    have hw := congrFun (congrArg Prod.fst h) w
    change (traceToMixed K ((traceRadialScale K q hq).symm v)).1 w =
      (q w.val)⁻¹ * (traceToMixed K v).1 w
    change (traceToMixed K v).1 w =
      q w.val * (traceToMixed K ((traceRadialScale K q hq).symm v)).1 w at hw
    rw [hw]
    simp_all
  · funext w
    have hw := congrFun (congrArg Prod.snd h) w
    change (traceToMixed K ((traceRadialScale K q hq).symm v)).2 w =
      ((↑((q w.val)⁻¹) : ℂ) * (traceToMixed K v).2 w)
    change (traceToMixed K v).2 w =
      (q w.val : ℂ) * (traceToMixed K ((traceRadialScale K q hq).symm v)).2 w at hw
    rw [hw]
    simp_all

/-- `traceConjugation K` commutes with `traceRadialScale K q hq`. -/
theorem traceConjugation_traceRadialScale (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (v : mixedEmbedding.euclidean.mixedSpace K) :
    traceConjugation K (traceRadialScale K q hq v) =
      traceRadialScale K q hq (traceConjugation K v) := by
  classical
  suffices (fun w ↦ (Real.sqrt 2 : ℂ) *
        ((q w.val : ℂ) * starRingEnd ℂ (divideBySqrtTwo ((WithLp.snd v).ofLp w)))) =
      (ContinuousLinearEquiv.piCongrRight (fun _ ↦ divideBySqrtTwo)).symm
        ((fun w ↦ (q w.val : ℂ)) *
          (ContinuousLinearEquiv.piCongrRight (fun _ ↦ divideBySqrtTwo))
            (fun w ↦ starRingEnd ℂ ((WithLp.snd v).ofLp w))) by
    simpa [traceConjugation, traceRadialScale, traceToMixed, unscaleComplexCoordinates,
      mixedEmbedding.euclidean.toMixed, mixedSpaceOfRealSpace_apply, radialMixedSpaceUnit,
      LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply, ContinuousLinearEquiv.prodCongr_symm,
      ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.piCongrRight_symm_apply]
  funext w
  rw [ContinuousLinearEquiv.piCongrRight_symm_apply, divideBySqrtTwo_symm_apply]
  simp [divideBySqrtTwo]

open Classical in
/-- The shape-deformed fractional ideal lattice `q • traceIdealLattice K I` inside
`mixedEmbedding.euclidean.mixedSpace K`. -/
@[expose] def shapeIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
  ZLattice.comap ℝ (traceIdealLattice K I) (traceRadialScale K q hq).symm.toLinearMap

open Classical in
instance (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    DiscreteTopology (shapeIdealLattice K I q hq) := by
  unfold shapeIdealLattice
  infer_instance

open Classical in
instance (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    IsZLattice ℝ (shapeIdealLattice K I q hq) := by
  unfold shapeIdealLattice
  infer_instance

open Classical in
/-- Complex-place conjugate of `shapeIdealLattice K I q hq`. -/
@[expose] def conjugateShapeIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
  (shapeIdealLattice K I q hq).map
    ((traceConjugation K).toLinearEquiv.restrictScalars ℤ).toLinearMap

/-- Membership characterization for `conjugateShapeIdealLattice`. -/
theorem mem_conjugateShapeIdealLattice_iff (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (v : mixedEmbedding.euclidean.mixedSpace K) :
    v ∈ conjugateShapeIdealLattice K I q hq ↔
      traceConjugation K v ∈ shapeIdealLattice K I q hq := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hv
    exact ⟨traceConjugation K v, hv, by simp⟩

open Classical in
/-- Membership characterization for the inner-product dual of `shapeIdealLattice K I q hq`. -/
theorem mem_dualLattice_shapeIdealLattice_iff (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (v : mixedEmbedding.euclidean.mixedSpace K) :
    v ∈ LinearMap.BilinForm.dualSubmodule (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
        (shapeIdealLattice K I q hq) ↔
      traceRadialScale K q hq v ∈
        LinearMap.BilinForm.dualSubmodule (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
          (traceIdealLattice K I) := by
  simp only [LinearMap.BilinForm.mem_dualSubmodule, innerₗ_apply_apply, Submodule.mem_one]
  constructor
  · intro hv x hx
    have hqx : traceRadialScale K q hq x ∈ shapeIdealLattice K I q hq := by
      change (traceRadialScale K q hq).symm (traceRadialScale K q hq x) ∈ traceIdealLattice K I
      simpa using hx
    obtain ⟨n, hn⟩ := hv _ hqx
    exact ⟨n, hn.trans (inner_traceRadialScale K q hq v x).symm⟩
  · intro hv z hz
    obtain ⟨n, hn⟩ := hv ((traceRadialScale K q hq).symm z) hz
    refine ⟨n, ?_⟩
    rw [inner_traceRadialScale K q hq, ContinuousLinearEquiv.apply_symm_apply] at hn
    exact hn

open Classical in
/-- The inner-product dual lattice of `shapeIdealLattice K I q hq` is
`conjugateShapeIdealLattice K (traceDualIdealUnit K I) q⁻¹`. -/
theorem dualLattice_shapeIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    LinearMap.BilinForm.dualSubmodule (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
        (shapeIdealLattice K I q hq) =
      conjugateShapeIdealLattice K (traceDualIdealUnit K I)
        (fun w ↦ (q w)⁻¹) (fun w ↦ inv_ne_zero (hq w)) := by
  ext v
  rw [mem_dualLattice_shapeIdealLattice_iff, dualLattice_traceIdealLattice,
    mem_conjugateTraceIdealLattice_iff, mem_conjugateShapeIdealLattice_iff]
  change traceConjugation K (traceRadialScale K q hq v) ∈
      traceIdealLattice K (traceDualIdealUnit K I) ↔
    (traceRadialScale K (fun w ↦ (q w)⁻¹) (fun w ↦ inv_ne_zero (hq w))).symm
        (traceConjugation K v) ∈
      traceIdealLattice K (traceDualIdealUnit K I)
  rw [traceRadialScale_symm_apply, traceConjugation_traceRadialScale]
  simp

/-- `traceRadialScale K q hq (traceEmbedding K x)` lies in `shapeIdealLattice K I q hq` iff
`x ∈ I`. -/
theorem traceRadialScale_traceEmbedding_mem_shapeIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) (x : K) :
    traceRadialScale K q hq (traceEmbedding K x) ∈ shapeIdealLattice K I q hq ↔
      x ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  change (traceRadialScale K q hq).symm (traceRadialScale K q hq (traceEmbedding K x)) ∈
      traceIdealLattice K I ↔ _
  rw [ContinuousLinearEquiv.symm_apply_apply, traceEmbedding_mem_traceIdealLattice]

open Classical in
private theorem dualLatticeTheta_shapeIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    latticeTheta
        (LinearMap.BilinForm.dualSubmodule (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
          (shapeIdealLattice K I q hq)) Real.pi =
      latticeTheta
        (shapeIdealLattice K (traceDualIdealUnit K I) (fun w ↦ (q w)⁻¹)
          (fun w ↦ inv_ne_zero (hq w))) Real.pi := by
  rw [dualLattice_shapeIdealLattice, conjugateShapeIdealLattice]
  exact latticeTheta_map_linearIsometryEquiv
    (shapeIdealLattice K (traceDualIdealUnit K I) (fun w ↦ (q w)⁻¹)
      (fun w ↦ inv_ne_zero (hq w)))
    (traceConjugation K) Real.pi

end ShapeLattice

section ShapeCovolume

open mixedEmbedding

variable (K : Type*) [Field K] [NumberField K]

omit [NumberField K] in
private theorem radialMixedSpaceUnit_toLinearMap (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    ((radialMixedSpaceUnit K q hq).mulLeftLinearEquiv ℝ (mixedSpace K)).toLinearMap =
      LinearMap.prodMap
        (LinearMap.pi (fun w ↦ (q w.val • LinearMap.id).comp (LinearMap.proj w)))
        (LinearMap.pi (fun w ↦ (q w.val • LinearMap.id).comp (LinearMap.proj w))) := by
  apply LinearMap.ext
  intro x
  exact Prod.ext
    (funext fun w ↦ by simp [radialMixedSpaceUnit, mixedSpaceOfRealSpace_apply])
    (funext fun w ↦ by simp [radialMixedSpaceUnit, mixedSpaceOfRealSpace_apply])

open Classical in
private theorem det_radialMixedSpaceUnit (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    LinearMap.det ((radialMixedSpaceUnit K q hq).mulLeftLinearEquiv ℝ
        (mixedSpace K)).toLinearMap =
      (∏ w : {w : InfinitePlace K // IsReal w}, q w.val) *
        ∏ w : {w : InfinitePlace K // IsComplex w}, (q w.val) ^ 2 := by
  rw [radialMixedSpaceUnit_toLinearMap, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi]
  simp [LinearMap.det_smul]

open Classical in
/-- Determinant of `traceRadialScale K q hq`. -/
theorem det_traceRadialScale (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    LinearMap.det (traceRadialScale K q hq).toLinearMap =
      (∏ w : {w : InfinitePlace K // IsReal w}, q w.val) *
        ∏ w : {w : InfinitePlace K // IsComplex w}, (q w.val) ^ 2 := by
  let r := ((radialMixedSpaceUnit K q hq).mulLeftLinearEquiv ℝ (mixedSpace K)).toLinearMap
  have hmap : (traceRadialScale K q hq).toLinearMap =
      (traceToMixed K).symm.toLinearEquiv.toLinearMap.comp
        (r.comp ((traceToMixed K).symm.toLinearEquiv.symm.toLinearMap)) := by
    ext x
    simp [traceRadialScale, r]
  have hdet : LinearMap.det (traceRadialScale K q hq).toLinearMap = LinearMap.det r := by
    rw [hmap]
    exact LinearMap.det_conj r (traceToMixed K).symm.toLinearEquiv
  rw [hdet]
  exact det_radialMixedSpaceUnit K q hq

open Classical in
/-- Covolume of `shapeIdealLattice K I q hq`. -/
theorem covolume_shapeIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    ZLattice.covolume (shapeIdealLattice K I q hq) =
      |(∏ w : {w : InfinitePlace K // IsReal w}, q w.val) *
        ∏ w : {w : InfinitePlace K // IsComplex w}, (q w.val) ^ 2| *
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) * √|discr K|) := by
  have hsymm : LinearMap.det (traceRadialScale K q hq).symm.toLinearMap =
      (LinearMap.det (traceRadialScale K q hq).toLinearMap)⁻¹ :=
    LinearEquiv.det_coe_symm (traceRadialScale K q hq).toLinearEquiv
  rw [shapeIdealLattice,
    covolume_comap_continuousLinearEquiv (traceIdealLattice K I) MeasureTheory.volume
      (traceRadialScale K q hq).symm,
    hsymm, det_traceRadialScale, abs_inv, inv_inv, covolume_traceIdealLattice]

end ShapeCovolume

section ShapeTheta

variable (K : Type*) [Field K] [NumberField K]

open Classical in
/-- Map embedding elements `x ∈ I` into `shapeIdealLattice K I q hq`. -/
@[expose] def fractionalIdealElementShapeMap (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (x : ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) :
    shapeIdealLattice K I q hq :=
  ⟨traceRadialScale K q hq (traceEmbedding K (x : K)),
    (traceRadialScale_traceEmbedding_mem_shapeIdealLattice K I q hq _).2 x.prop⟩

/-- `fractionalIdealElementShapeMap K I q hq` is bijective. -/
theorem fractionalIdealElementShapeMap_bijective (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    Function.Bijective (fractionalIdealElementShapeMap K I q hq) := by
  constructor
  · intro x y hxy
    have htrace : traceEmbedding K (x : K) = traceEmbedding K (y : K) :=
      (traceRadialScale K q hq).injective (congrArg Subtype.val hxy)
    apply Subtype.ext
    apply mixedEmbedding_injective K
    simpa [traceEmbedding] using congrArg (traceToMixed K) htrace
  · intro v
    have hv : (traceRadialScale K q hq).symm (v : mixedEmbedding.euclidean.mixedSpace K) ∈
        traceIdealLattice K I :=
      v.prop
    obtain ⟨x, hx, hxv⟩ := exists_traceEmbedding_eq_of_mem_traceIdealLattice K I hv
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    change traceRadialScale K q hq (traceEmbedding K x) = v
    simp_all

/-- Equivalence between `I` and `shapeIdealLattice K I q hq`. -/
@[expose] def fractionalIdealElementShapeEquiv (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) ≃ shapeIdealLattice K I q hq :=
  Equiv.ofBijective (fractionalIdealElementShapeMap K I q hq)
    (fractionalIdealElementShapeMap_bijective K I q hq)

/-- Coercion of `fractionalIdealElementShapeEquiv K I q hq x` to
`mixedEmbedding.euclidean.mixedSpace K`. -/
@[simp]
theorem fractionalIdealElementShapeEquiv_coe (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (x : ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) :
    ((fractionalIdealElementShapeEquiv K I q hq x : shapeIdealLattice K I q hq) :
      mixedEmbedding.euclidean.mixedSpace K) =
      traceRadialScale K q hq (traceEmbedding K (x : K)) :=
  rfl

open Classical in
/-- Hecke's shape-deformed ideal theta series
`∑_{x ∈ I} exp (-π * ∑_v n_v q_v² |x_v|²)` ([Hecke1917Zeta, §2, pp. 82–84]). -/
@[expose] def fractionalShapeIdealTheta (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) : ℂ :=
  latticeTheta (shapeIdealLattice K I q hq) Real.pi

open Classical in
/-- Poisson summation for `fractionalShapeIdealTheta` against `traceDualIdealUnit K I` and
`w ↦ (q w)⁻¹` ([Hecke1917Zeta, §2, pp. 83–84]). -/
theorem fractionalShapeIdealTheta_poissonSummation (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0) :
    fractionalShapeIdealTheta K I q hq =
      (ZLattice.covolume (shapeIdealLattice K I q hq) : ℂ)⁻¹ *
        fractionalShapeIdealTheta K (traceDualIdealUnit K I)
          (fun w ↦ (q w)⁻¹) (fun w ↦ inv_ne_zero (hq w)) := by
  rw [fractionalShapeIdealTheta,
    latticeGaussian_poissonSummation (shapeIdealLattice K I q hq) Real.pi_pos]
  have hpi : ((Real.pi : ℂ) / Real.pi) = 1 := by simp
  have hparam : Real.pi ^ 2 / Real.pi = Real.pi := by grind
  rw [hpi, one_cpow, one_mul, hparam, dualLatticeTheta_shapeIdealLattice]
  rfl

end ShapeTheta

end Cslib.ForMathlib.NumberTheory.NumberFieldTheta

end
