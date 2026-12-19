/-
Copyright (c) 2026 The FLT Project, Axiom Math, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project, Axiom Math, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.Dual
public import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.TraceDualIdeal
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic

import Mathlib.NumberTheory.NumberField.Discriminant.Basic

/-!
# Trace-embedding duality for fractional ideal lattices

Identifies the inner-product dual lattice of the trace-scaled canonical embedding
`traceIdealLattice K I` inside `mixedEmbedding.euclidean.mixedSpace K` with the conjugate of
`traceIdealLattice K (traceDualIdealUnit K I)` ([Hecke1917Zeta, §1, pp. 81–82]).

## Main definitions

* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.euclideanIdealLattice`: image of `I` in
  `mixedEmbedding.euclidean.mixedSpace K` under `mixedEmbedding.euclidean.toMixed`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.mixedTracePairing`: real trace pairing on
  `mixedEmbedding.mixedSpace K`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.divideBySqrtTwo`,
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.unscaleComplexCoordinates`,
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.traceToMixed`,
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.traceEmbedding`,
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.traceIdealLattice`:
  trace-normalized embedding and lattice for a fractional ideal `I`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.traceConjugation`,
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.conjugateTraceIdealLattice`:
  complex-place conjugation on the Euclidean mixed space and the conjugated trace lattice.

## Main results

* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.covolume_euclideanIdealLattice`: covolume of
  `euclideanIdealLattice K I`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.mixedTracePairing_mixedEmbedding`:
  `mixedTracePairing K (mixedEmbedding K x) (mixedEmbedding K y) = Algebra.trace ℚ K (x * y)`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.inner_traceEmbedding_traceConjugation`:
  `⟪traceEmbedding K x, traceConjugation K (traceEmbedding K y)⟫ = Algebra.trace ℚ K (x * y)`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.dualLattice_traceIdealLattice`:
  `(traceIdealLattice K I)* = conjugateTraceIdealLattice K (traceDualIdealUnit K I)`
  ([Hecke1917Zeta, §1, pp. 81–82]).

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper* [Hecke1917Zeta], §1,
  pp. 81–82.
* Ported from `AxiomMath/DedekindZetaZeroFree` commit
  `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4` (`TraceIdealDuality.lean`, derived from
  `LeanPool/lean-pool` commit `68aa6ee63d20ad76bcc15f595adfc72949991f06`, Apache-2.0).
-/

public section

noncomputable section

open Complex Module NumberField NumberField.InfinitePlace Submodule
open scoped ComplexConjugate nonZeroDivisors RealInnerProductSpace

namespace Cslib.ForMathlib.NumberTheory.NumberFieldTheta

variable (K : Type*) [Field K] [NumberField K]

open Classical in
/-- Fractional ideal lattice `I` embedded into `mixedEmbedding.euclidean.mixedSpace K` via
`mixedEmbedding.euclidean.toMixed`. -/
@[expose] def euclideanIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
  ZLattice.comap ℝ (mixedEmbedding.idealLattice K I)
    (mixedEmbedding.euclidean.toMixed K).toLinearMap

open Classical in
instance (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    DiscreteTopology (euclideanIdealLattice K I) := by
  unfold euclideanIdealLattice
  infer_instance

open Classical in
instance (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsZLattice ℝ (euclideanIdealLattice K I) := by
  unfold euclideanIdealLattice
  infer_instance

open Classical in
/-- Covolume of `euclideanIdealLattice K I`. -/
theorem covolume_euclideanIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ZLattice.covolume (euclideanIdealLattice K I) =
      FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) *
        (2⁻¹) ^ nrComplexPlaces K * √|discr K| := by
  rw [euclideanIdealLattice,
    ZLattice.covolume_comap (mixedEmbedding.idealLattice K I)
      MeasureTheory.volume MeasureTheory.volume
      (mixedEmbedding.euclidean.volumePreserving_toMixed K),
    mixedEmbedding.covolume_idealLattice]

open Classical in
/-- Real trace bilinear pairing on `mixedEmbedding.mixedSpace K`:
`∑_{v real} x_v y_v + ∑_{v complex} 2 Re(x_v y_v)`. -/
def mixedTracePairing (x y : mixedEmbedding.mixedSpace K) : ℝ :=
  (∑ w : {w : InfinitePlace K // IsReal w}, x.1 w * y.1 w) +
    ∑ w : {w : InfinitePlace K // IsComplex w}, 2 * (x.2 w * y.2 w).re

open Classical in
private theorem sum_fiber_infinitePlace_mk (z : K) (w : InfinitePlace K) :
    ∑ φ ∈ (Finset.univ.filter fun φ : K →+* ℂ ↦ InfinitePlace.mk φ = w), φ z =
      if IsReal w then w.embedding z else w.embedding z + conj (w.embedding z) := by
  have hmk (φ : K →+* ℂ) :
      InfinitePlace.mk φ = w ↔
        φ = w.embedding ∨ ComplexEmbedding.conjugate φ = w.embedding :=
    ⟨fun h ↦ mk_eq_iff.mp (h.trans (mk_embedding w).symm),
      fun h ↦ (mk_eq_iff.mpr h).trans (mk_embedding w)⟩
  by_cases hw : IsReal w
  · have hconj : ComplexEmbedding.conjugate w.embedding = w.embedding :=
      ComplexEmbedding.isReal_iff.mp (isReal_iff.mp hw)
    have hfilter : Finset.univ.filter (fun φ : K →+* ℂ ↦ InfinitePlace.mk φ = w) =
        {w.embedding} := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hmk]
      exact ⟨fun h ↦ h.elim id fun hc ↦ by
          simpa [hconj] using congrArg ComplexEmbedding.conjugate hc,
        fun h ↦ Or.inl h⟩
    simp [hfilter, hw]
  · have hne : ComplexEmbedding.conjugate w.embedding ≠ w.embedding := by
      rwa [Ne, ← ComplexEmbedding.isReal_iff, ← isReal_iff]
    have hfilter : Finset.univ.filter (fun φ : K →+* ℂ ↦ InfinitePlace.mk φ = w) =
        {w.embedding, ComplexEmbedding.conjugate w.embedding} := by
      ext φ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hmk]
      exact ⟨fun h ↦ h.elim Or.inl fun hc ↦
          Or.inr (by simpa using congrArg ComplexEmbedding.conjugate hc),
        fun h ↦ h.elim (fun h1 ↦ Or.inl h1) (fun h2 ↦ Or.inr (by simp [h2]))⟩
    simp [hfilter, hne.symm, hw, ComplexEmbedding.conjugate_coe_eq]

open Classical in
private theorem sum_embeddings_eq_sum_places (z : K) :
    (∑ φ : K →+* ℂ, φ z) =
      (∑ w : {w : InfinitePlace K // IsReal w}, ((embedding_of_isReal w.property z : ℝ) : ℂ)) +
        ∑ w : {w : InfinitePlace K // IsComplex w},
          (w.val.embedding z + conj (w.val.embedding z)) := by
  rw [← Finset.sum_fiberwise Finset.univ InfinitePlace.mk (fun φ : K →+* ℂ ↦ φ z)]
  simp_rw [sum_fiber_infinitePlace_mk]
  rw [← Fintype.sum_subtype_add_sum_subtype (p := fun w : InfinitePlace K ↦ IsReal w)]
  apply congrArg₂
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [w.property, embedding_of_isReal_apply]
  · rw [Fintype.sum_equiv
      (Equiv.subtypeEquivRight (fun w : InfinitePlace K ↦ not_isReal_iff_isComplex))]
    intro w
    simp [not_isReal_iff_isComplex.mp w.property]

/-- The `mixedTracePairing` of the canonical embeddings of `x, y : K` equals `trace ℚ K (x * y)`. -/
theorem mixedTracePairing_mixedEmbedding (x y : K) :
    mixedTracePairing K (mixedEmbedding K x) (mixedEmbedding K y) =
      Algebra.trace ℚ K (x * y) := by
  classical
  have hemb : (∑ σ : K →ₐ[ℚ] ℂ, σ (x * y)) = ∑ φ : K →+* ℂ, φ (x * y) := by
    rw [Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ)]
    simp
  have htrace : ((Algebra.trace ℚ K (x * y) : ℚ) : ℂ) =
      (∑ w : {w : InfinitePlace K // IsReal w},
          ((embedding_of_isReal w.property (x * y) : ℝ) : ℂ)) +
        ∑ w : {w : InfinitePlace K // IsComplex w},
          (w.val.embedding (x * y) + conj (w.val.embedding (x * y))) := by
    rw [← sum_embeddings_eq_sum_places K (x * y), ← hemb]
    exact trace_eq_sum_embeddings (K := ℚ) (L := K) (E := ℂ) (x := x * y)
  have hre : Algebra.trace ℚ K (x * y) =
      (∑ w : {w : InfinitePlace K // IsReal w}, embedding_of_isReal w.property (x * y)) +
        ∑ w : {w : InfinitePlace K // IsComplex w},
          (w.val.embedding (x * y) + conj (w.val.embedding (x * y))).re := by
    simpa only [Complex.add_re, Complex.re_sum, Complex.ofReal_re, Complex.ratCast_re] using
      congrArg Complex.re htrace
  have hreal (w : {w : InfinitePlace K // IsReal w}) :
      embedding_of_isReal w.property (x * y) =
        embedding_of_isReal w.property x * embedding_of_isReal w.property y := by simp
  have hcomplex (w : {w : InfinitePlace K // IsComplex w}) :
      (w.val.embedding (x * y) + conj (w.val.embedding (x * y))).re =
        2 * (w.val.embedding x * w.val.embedding y).re := by
    rw [map_mul]
    simp only [Complex.add_re, Complex.conj_re]
    ring
  simp_rw [hreal, hcomplex] at hre
  simpa only [mixedTracePairing, mixedEmbedding.mixedEmbedding_apply_isReal,
    mixedEmbedding.mixedEmbedding_apply_isComplex] using hre.symm

/-- Scaling `ℂ` by `(√2)⁻¹` as a real continuous linear equivalence. -/
@[expose] def divideBySqrtTwo : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℂ)
    (Units.mk0 (Real.sqrt 2)⁻¹ (inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))))

/-- The inverse of `divideBySqrtTwo` scales by `√2`. -/
@[simp]
theorem divideBySqrtTwo_symm_apply (z : ℂ) :
    divideBySqrtTwo.symm z = Real.sqrt 2 • z := by
  apply divideBySqrtTwo.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change z = ((Real.sqrt 2)⁻¹ : ℝ) • (Real.sqrt 2 • z)
  simp

/-- Coordinatewise scaling by `(√2)⁻¹` on the complex places of `mixedEmbedding.mixedSpace K`. -/
@[expose] def unscaleComplexCoordinates :
    ({w : InfinitePlace K // IsComplex w} → ℂ) ≃L[ℝ]
      ({w : InfinitePlace K // IsComplex w} → ℂ) :=
  ContinuousLinearEquiv.piCongrRight fun _ ↦ divideBySqrtTwo

/-- Continuous linear equivalence between `mixedEmbedding.euclidean.mixedSpace K` and
`mixedEmbedding.mixedSpace K` normalizing complex coordinates by `(√2)⁻¹` so the Euclidean inner
product matches the algebraic trace pairing (up to complex conjugation). -/
@[expose] def traceToMixed :
    mixedEmbedding.euclidean.mixedSpace K ≃L[ℝ] mixedEmbedding.mixedSpace K :=
  (mixedEmbedding.euclidean.toMixed K).trans
    ((ContinuousLinearEquiv.refl ℝ ({w : InfinitePlace K // IsReal w} → ℝ)).prodCongr
      (unscaleComplexCoordinates K))

/-- The trace-normalized embedding `K → mixedEmbedding.euclidean.mixedSpace K`. -/
@[expose] def traceEmbedding (x : K) : mixedEmbedding.euclidean.mixedSpace K :=
  (traceToMixed K).symm (mixedEmbedding K x)

open Classical in
/-- Lattice image of a fractional ideal `I` under `traceEmbedding K`. -/
@[expose] def traceIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
  ZLattice.comap ℝ (mixedEmbedding.idealLattice K I) (traceToMixed K).toLinearMap

open Classical in
instance (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : DiscreteTopology (traceIdealLattice K I) := by
  unfold traceIdealLattice
  infer_instance

open Classical in
instance (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : IsZLattice ℝ (traceIdealLattice K I) := by
  unfold traceIdealLattice
  infer_instance

/-- `traceEmbedding K x` lies in `traceIdealLattice K I` iff `x ∈ I`. -/
theorem traceEmbedding_mem_traceIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {x : K} :
    traceEmbedding K x ∈ traceIdealLattice K I ↔ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
  change traceToMixed K (traceEmbedding K x) ∈ mixedEmbedding.idealLattice K I ↔ _
  rw [traceEmbedding, ContinuousLinearEquiv.apply_symm_apply, mixedEmbedding.mem_idealLattice]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ (mixedEmbedding_injective K hxy).symm ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Every element of `traceIdealLattice K I` is `traceEmbedding K x` for some `x ∈ I`. -/
theorem exists_traceEmbedding_eq_of_mem_traceIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {v : mixedEmbedding.euclidean.mixedSpace K} (hv : v ∈ traceIdealLattice K I) :
    ∃ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K), traceEmbedding K x = v := by
  change traceToMixed K v ∈ mixedEmbedding.idealLattice K I at hv
  rw [mixedEmbedding.mem_idealLattice] at hv
  obtain ⟨x, hx, hvx⟩ := hv
  refine ⟨x, hx, (traceToMixed K).injective ?_⟩
  rw [traceEmbedding, ContinuousLinearEquiv.apply_symm_apply, hvx]

open Classical in
/-- Coordinatewise complex conjugation on `mixedEmbedding.euclidean.mixedSpace K` as a linear
isometry equivalence. -/
@[expose] def traceConjugation :
    mixedEmbedding.euclidean.mixedSpace K ≃ₗᵢ[ℝ] mixedEmbedding.euclidean.mixedSpace K :=
  LinearIsometryEquiv.withLpProdCongr 2
    (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ {w : InfinitePlace K // IsReal w}))
    (LinearIsometryEquiv.piLpCongrRight 2 fun _ ↦ Complex.conjLIE)

/-- `traceConjugation K` is an involution. -/
@[simp]
theorem traceConjugation_involutive (x : mixedEmbedding.euclidean.mixedSpace K) :
    traceConjugation K (traceConjugation K x) = x := by
  apply WithLp.ofLp_injective
  refine Prod.ext rfl ?_
  apply WithLp.ofLp_injective
  funext w
  simp [traceConjugation]

open Classical in
/-- The Euclidean inner product `⟪traceEmbedding K x, traceConjugation K (traceEmbedding K y)⟫`
equals `Algebra.trace ℚ K (x * y)`. -/
theorem inner_traceEmbedding_traceConjugation (x y : K) :
    inner ℝ (traceEmbedding K x) (traceConjugation K (traceEmbedding K y)) =
      Algebra.trace ℚ K (x * y) := by
  rw [← mixedTracePairing_mixedEmbedding K x y]
  suffices
      (∑ w : {w : InfinitePlace K // IsReal w},
          embedding_of_isReal w.property y * embedding_of_isReal w.property x) +
        ((∑ w : {w : InfinitePlace K // IsComplex w},
            Real.sqrt 2 * (w.val.embedding y).re * (Real.sqrt 2 * (w.val.embedding x).re)) -
          ∑ w : {w : InfinitePlace K // IsComplex w},
            Real.sqrt 2 * (w.val.embedding y).im * (Real.sqrt 2 * (w.val.embedding x).im)) =
        (∑ w : {w : InfinitePlace K // IsReal w},
            embedding_of_isReal w.property x * embedding_of_isReal w.property y) +
          ∑ w : {w : InfinitePlace K // IsComplex w},
            2 * ((w.val.embedding x).re * (w.val.embedding y).re -
              (w.val.embedding x).im * (w.val.embedding y).im) by
    simpa [traceEmbedding, traceToMixed, unscaleComplexCoordinates,
      mixedEmbedding.euclidean.toMixed, traceConjugation, mixedTracePairing,
      WithLp.prod_inner_apply, PiLp.inner_apply, LinearEquiv.prodCongr_symm,
      LinearEquiv.prodCongr_apply, ContinuousLinearEquiv.prodCongr_symm,
      ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.piCongrRight_symm_apply,
      mixedEmbedding.mixedEmbedding_apply_isReal, mixedEmbedding.mixedEmbedding_apply_isComplex]
  have hmul (a b : ℝ) : Real.sqrt 2 * a * (Real.sqrt 2 * b) = 2 * (a * b) := by grind
  simp_rw [hmul, mul_sub, Finset.sum_sub_distrib]
  grind

private def traceIdealRealBasis (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Basis (Free.ChooseBasisIndex ℤ I) ℝ (mixedEmbedding.euclidean.mixedSpace K) :=
  (mixedEmbedding.fractionalIdealLatticeBasis K I).map (traceToMixed K).symm.toLinearEquiv

private theorem traceIdealRealBasis_apply (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (i : Free.ChooseBasisIndex ℤ I) :
    traceIdealRealBasis K I i = traceEmbedding K (basisOfFractionalIdeal K I i) := by
  rw [traceIdealRealBasis, Basis.map_apply, mixedEmbedding.fractionalIdealLatticeBasis_apply]
  rfl

private theorem span_traceIdealRealBasis (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    span ℤ (Set.range (traceIdealRealBasis K I)) = traceIdealLattice K I := by
  classical
  rw [traceIdealLattice]
  let eZ : mixedEmbedding.euclidean.mixedSpace K ≃ₗ[ℤ] mixedEmbedding.mixedSpace K :=
    (traceToMixed K).toLinearEquiv.restrictScalars ℤ
  have hrange : Set.range (traceIdealRealBasis K I) =
      eZ.symm '' Set.range (mixedEmbedding.fractionalIdealLatticeBasis K I) := by
    ext x
    simp [eZ, traceIdealRealBasis]
  calc
    span ℤ (Set.range (traceIdealRealBasis K I)) =
        (span ℤ (Set.range (mixedEmbedding.fractionalIdealLatticeBasis K I))).map
          eZ.symm.toLinearMap := by simp_all
    _ = (mixedEmbedding.idealLattice K I).map eZ.symm.toLinearMap := by
      rw [mixedEmbedding.span_idealLatticeBasis]
    _ = ZLattice.comap ℝ (mixedEmbedding.idealLattice K I) (traceToMixed K).toLinearMap :=
      Submodule.map_equiv_eq_comap_symm eZ.symm _

open Classical in
private theorem innerDualBasis_traceIdealRealBasis_apply (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (i : Free.ChooseBasisIndex ℤ I) :
    LinearMap.BilinForm.dualBasis (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
        ZLattice.innerₗ_nondegenerate (traceIdealRealBasis K I) i =
      traceConjugation K (traceEmbedding K ((basisOfFractionalIdeal K I).traceDual i)) := by
  have h : LinearMap.BilinForm.dualBasis (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
        ZLattice.innerₗ_nondegenerate (traceIdealRealBasis K I) =
      fun j ↦ traceConjugation K
        (traceEmbedding K ((basisOfFractionalIdeal K I).traceDual j)) := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro a b
    rw [traceIdealRealBasis_apply]
    change inner ℝ
        (traceConjugation K (traceEmbedding K ((basisOfFractionalIdeal K I).traceDual a)))
      (traceEmbedding K (basisOfFractionalIdeal K I b)) = _
    rw [real_inner_comm, inner_traceEmbedding_traceConjugation K, Module.Basis.trace_mul_traceDual]
    split_ifs <;> norm_num
  exact congrFun h i

private theorem span_traceDual_basisOfFractionalIdeal (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    span ℤ (Set.range (basisOfFractionalIdeal K I).traceDual) =
      ((traceDualIdealUnit K I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).restrictScalars
        ℤ := by
  rw [coe_traceDualIdealUnit,
    FractionalIdeal.coeToSubmodule_dual (A := ℤ) (K := ℚ) (Units.ne_zero I)]
  symm
  apply Submodule.traceDual_span_of_basis ℤ
  ext x
  exact (mem_span_basisOfFractionalIdeal K).symm

private def traceEmbeddingIntLinearMap : K →ₗ[ℤ] mixedEmbedding.euclidean.mixedSpace K :=
  ((traceToMixed K).symm.toLinearEquiv.toLinearMap.restrictScalars ℤ).comp
    (mixedEmbedding K).toIntAlgHom.toLinearMap

@[simp]
private theorem traceEmbeddingIntLinearMap_apply (x : K) :
    traceEmbeddingIntLinearMap K x = traceEmbedding K x :=
  rfl

open Classical in
/-- Image of `traceIdealLattice K I` under `traceConjugation K`. -/
@[expose] def conjugateTraceIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Submodule ℤ (mixedEmbedding.euclidean.mixedSpace K) :=
  (traceIdealLattice K I).map
    ((traceConjugation K).toLinearEquiv.restrictScalars ℤ).toLinearMap

/-- Membership in `conjugateTraceIdealLattice K I` is conjugation membership in
`traceIdealLattice K I`. -/
theorem mem_conjugateTraceIdealLattice_iff (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (v : mixedEmbedding.euclidean.mixedSpace K) :
    v ∈ conjugateTraceIdealLattice K I ↔ traceConjugation K v ∈ traceIdealLattice K I := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hv
    exact ⟨traceConjugation K v, hv, by simp⟩

private theorem map_traceEmbeddingIntLinearMap_fractionalIdeal
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ((I : Submodule (𝓞 K) K).restrictScalars ℤ).map (traceEmbeddingIntLinearMap K) =
      traceIdealLattice K I := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (traceEmbedding_mem_traceIdealLattice K I).2 hx
  · intro hv
    obtain ⟨x, hx, hxv⟩ := exists_traceEmbedding_eq_of_mem_traceIdealLattice K I hv
    exact ⟨x, hx, by simpa using hxv⟩

open Classical in
private theorem span_conjugate_traceDual_basisOfFractionalIdeal
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    span ℤ (Set.range fun i : Free.ChooseBasisIndex ℤ I ↦
        traceConjugation K (traceEmbedding K ((basisOfFractionalIdeal K I).traceDual i))) =
      conjugateTraceIdealLattice K (traceDualIdealUnit K I) := by
  let cZ : mixedEmbedding.euclidean.mixedSpace K ≃ₗ[ℤ] mixedEmbedding.euclidean.mixedSpace K :=
    (traceConjugation K).toLinearEquiv.restrictScalars ℤ
  have hrange : Set.range (fun i : Free.ChooseBasisIndex ℤ I ↦
        traceConjugation K (traceEmbedding K ((basisOfFractionalIdeal K I).traceDual i))) =
      (cZ.toLinearMap.comp (traceEmbeddingIntLinearMap K)) ''
        Set.range (basisOfFractionalIdeal K I).traceDual := by
    ext x
    simp [cZ]
  calc
    span ℤ (Set.range fun i : Free.ChooseBasisIndex ℤ I ↦
        traceConjugation K (traceEmbedding K ((basisOfFractionalIdeal K I).traceDual i))) =
        (span ℤ (Set.range (basisOfFractionalIdeal K I).traceDual)).map
          (cZ.toLinearMap.comp (traceEmbeddingIntLinearMap K)) := by
      rw [hrange, Submodule.map_span]
    _ = (((traceDualIdealUnit K I : FractionalIdeal (𝓞 K)⁰ K) :
          Submodule (𝓞 K) K).restrictScalars ℤ).map
          (cZ.toLinearMap.comp (traceEmbeddingIntLinearMap K)) := by
      rw [span_traceDual_basisOfFractionalIdeal]
    _ = conjugateTraceIdealLattice K (traceDualIdealUnit K I) := by
      rw [Submodule.map_comp, map_traceEmbeddingIntLinearMap_fractionalIdeal]
      rfl

open Classical in
/-- The inner-product dual lattice of `traceIdealLattice K I` equals
`conjugateTraceIdealLattice K (traceDualIdealUnit K I)` ([Hecke1917Zeta, §1, pp. 81–82]). -/
theorem dualLattice_traceIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    LinearMap.BilinForm.dualSubmodule (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
        (traceIdealLattice K I) =
      conjugateTraceIdealLattice K (traceDualIdealUnit K I) := by
  rw [← span_traceIdealRealBasis K I,
    LinearMap.BilinForm.dualSubmodule_span_of_basis (innerₗ (mixedEmbedding.euclidean.mixedSpace K))
      ZLattice.innerₗ_nondegenerate (traceIdealRealBasis K I)]
  rw [show Set.range (LinearMap.BilinForm.dualBasis
      (innerₗ (mixedEmbedding.euclidean.mixedSpace K)) ZLattice.innerₗ_nondegenerate
      (traceIdealRealBasis K I)) =
      Set.range (fun i : Free.ChooseBasisIndex ℤ I ↦
        traceConjugation K (traceEmbedding K ((basisOfFractionalIdeal K I).traceDual i))) by
    congr 1
    funext i
    exact innerDualBasis_traceIdealRealBasis_apply K I i]
  exact span_conjugate_traceDual_basisOfFractionalIdeal K I

end Cslib.ForMathlib.NumberTheory.NumberFieldTheta

end
