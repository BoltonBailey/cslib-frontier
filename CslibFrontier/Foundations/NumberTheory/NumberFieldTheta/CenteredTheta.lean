/-
Copyright (c) 2026 Axiom Math, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.FractionalIdealShapeLattice
public import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.UnitSlabIntegration

/-!
# Centered fractional ideal theta series and Poisson transformation

Normalizes `fractionalShapeIdealTheta K I q hq` along the covolume-`t` slice `mixedThetaShape`,
establishes Hecke's centered theta transformation formula
`mixedRadialTheta K I (1 / t) u = (t : ℂ) * mixedRadialTheta K (traceDualIdealUnit K I) t (-u)`
([Hecke1917Zeta, §2, pp. 82–84]), proves unit-shift periodicity and angular integrability of
`mixedRadialTheta`, and closes the angular-average identity
`mixedAngularAverage K I (1 / t) = (t : ℂ) * mixedAngularAverage K (traceDualIdealUnit K I) t`
over the fundamental log-unit cube `unitAngularParamSet K` ([Hecke1917Zeta, §3, pp. 86–87]).

## Main definitions

* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.mixedThetaCovolume`: the base ideal lattice
  covolume `absNorm I * √|discr K|`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.mixedThetaShape`: place-wise radial scale
  `q(I, t, u)` making `shapeIdealLattice K I q hq` have covolume `t`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.mixedRadialTheta`: the centered fractional ideal
  theta series at volume parameter `t` and unit-cube angle `u`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.mixedAngularAverage`: angular integral of
  `mixedRadialTheta` over `unitAngularParamSet K`.

## Main results

* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.covolume_shapeIdealLattice_mixedThetaShape`:
  for `0 < t`, `ZLattice.covolume (shapeIdealLattice K I (mixedThetaShape K I t u) _) = t`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.mixedRadialTheta_poisson`:
  pointwise centered theta transformation formula ([Hecke1917Zeta, §2, pp. 83–84]).
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.mixedRadialTheta_add_unitShift`: unit-lattice
  periodicity of `mixedRadialTheta` under integer shifts of `u`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.integrableOn_mixedRadialTheta`: Bochner
  integrability of `mixedRadialTheta K I t` on `unitAngularParamSet K`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.mixedAngularAverage_poisson`:
  angular-averaged centered theta transformation formula ([Hecke1917Zeta, §3, pp. 86–87]).

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper* [Hecke1917Zeta], §§2–3,
  pp. 82–87.
* Ported and consolidated from `AxiomMath/DedekindZetaZeroFree` commit
  `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4` (`MixedThetaDefinitions.lean` and
  `CenteredPoissonSummation.lean`, Apache-2.0).
-/

public section

noncomputable section

open Complex MeasureTheory Module NumberField NumberField.InfinitePlace NumberField.Units
  NumberField.Units.dirichletUnitTheorem mixedEmbedding mixedEmbedding.fundamentalCone
open scoped nonZeroDivisors

namespace Cslib.ForMathlib.NumberTheory.NumberFieldTheta

variable (K : Type*) [Field K] [NumberField K]

/-- Base ideal lattice covolume `absNorm I * √|discr K|` ([Hecke1917Zeta, §1, p. 81]). -/
@[expose] def mixedThetaCovolume (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : ℝ :=
  (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) * Real.sqrt |(discr K : ℝ)|

/-- `mixedThetaCovolume K I` is strictly positive. -/
theorem mixedThetaCovolume_pos (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    0 < mixedThetaCovolume K I := by
  have hnorm : (0 : ℝ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) := by
    exact_mod_cast (FractionalIdeal.absNorm_nonneg _).lt_of_ne'
      (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I))
  have hdisc : 0 < Real.sqrt |(discr K : ℝ)| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  exact mul_pos hnorm hdisc

private theorem mixedThetaCovolume_traceDualIdealUnit (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    mixedThetaCovolume K (traceDualIdealUnit K I) = (mixedThetaCovolume K I)⁻¹ := by
  have hnorm := congrArg (Rat.cast (K := ℝ)) (absNorm_traceDualIdealUnit K I)
  have hone := congrArg (Rat.cast (K := ℝ)) (absNorm_traceDual_one K)
  rw [Rat.cast_mul, Rat.cast_inv] at hnorm
  rw [Rat.cast_inv, Rat.cast_abs, Rat.cast_intCast] at hone
  rw [mixedThetaCovolume, mixedThetaCovolume, hnorm, hone]
  have hsqrt : Real.sqrt |(discr K : ℝ)| ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))))
  have hmul : |(discr K : ℝ)|⁻¹ * Real.sqrt |(discr K : ℝ)| =
      (Real.sqrt |(discr K : ℝ)|)⁻¹ := by
    field_simp [hsqrt]
    grind [Real.sq_sqrt (abs_nonneg (discr K : ℝ))]
  calc
    ((|(discr K : ℝ)|)⁻¹ * (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹) *
        Real.sqrt |(discr K : ℝ)| =
      (|(discr K : ℝ)|⁻¹ * Real.sqrt |(discr K : ℝ)|) *
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹ := by ring
    _ = (Real.sqrt |(discr K : ℝ)|)⁻¹ *
        (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)⁻¹ := by rw [hmul]
    _ = ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
        Real.sqrt |(discr K : ℝ)|)⁻¹ := by rw [mul_inv, mul_comm]

/-- Place-wise scaling vector `q(I, t, u)` giving `shapeIdealLattice` covolume `t`
([Hecke1917Zeta, §§2–3, pp. 82–87]). -/
@[expose] def mixedThetaShape (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ)
    (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) : InfinitePlace K → ℝ :=
  expMapBasis
    (unitSlabCoordinates
      ((Real.log t - Real.log (mixedThetaCovolume K I)) / (Module.finrank ℚ K : ℝ)) u)

/-- Every coordinate of `mixedThetaShape K I t u` is strictly positive. -/
theorem mixedThetaShape_pos (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ)
    (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) (w : InfinitePlace K) :
    0 < mixedThetaShape K I t u w :=
  expMapBasis_pos _ w

private theorem expMapBasis_neg_apply (x : realSpace K) (w : InfinitePlace K) :
    expMapBasis (-x) w = (expMapBasis x w)⁻¹ := by
  classical
  rw [expMapBasis_apply', expMapBasis_apply']
  simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Real.exp_neg]
  have hprod :
      (∏ i : {w : InfinitePlace K // w ≠ w₀},
          w (fundSystem K ((Units.equivFinRank K).symm i)) ^ (-x i)) =
        (∏ i : {w : InfinitePlace K // w ≠ w₀},
          w (fundSystem K ((Units.equivFinRank K).symm i)) ^ x i)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Real.rpow_neg (apply_nonneg _ _) _
  rw [hprod, mul_inv]

private theorem mixedThetaShape_inv_eq (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    (fun w ↦ (mixedThetaShape K I (1 / t) u w)⁻¹) =
      mixedThetaShape K (traceDualIdealUnit K I) t (-u) := by
  have hrad :
      -((Real.log (1 / t) - Real.log (mixedThetaCovolume K I)) / (Module.finrank ℚ K : ℝ)) =
        (Real.log t - Real.log (mixedThetaCovolume K (traceDualIdealUnit K I))) /
          (Module.finrank ℚ K : ℝ) := by
    rw [one_div, Real.log_inv, mixedThetaCovolume_traceDualIdealUnit, Real.log_inv]
    ring
  ext w
  rw [mixedThetaShape, mixedThetaShape, ← expMapBasis_neg_apply, ← unitSlabCoordinates_neg, hrad]

open Classical in
private theorem prod_places_sq_eq_prod_mult (q : InfinitePlace K → ℝ) :
    (∏ w : {w : InfinitePlace K // IsReal w}, q w.val) *
      ∏ w : {w : InfinitePlace K // IsComplex w}, (q w.val) ^ 2 =
      ∏ w : InfinitePlace K, q w ^ w.mult := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (p := fun w : InfinitePlace K ↦ IsReal w)
    (fun w ↦ q w ^ w.mult)]
  congr 1
  · refine Finset.prod_congr rfl fun w _ ↦ ?_
    simp
  · rw [Fintype.prod_equiv
      (Equiv.subtypeEquivRight fun w : InfinitePlace K ↦ not_isReal_iff_isComplex)]
    intro w
    simp [InfinitePlace.IsComplex.mult_eq_two (not_isReal_iff_isComplex.mp w.property)]

open Classical in
/-- For `0 < t`, `shapeIdealLattice K I (mixedThetaShape K I t u)` has covolume `t`. -/
theorem covolume_shapeIdealLattice_mixedThetaShape (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    {t : ℝ} (ht : 0 < t) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    ZLattice.covolume
        (shapeIdealLattice K I (mixedThetaShape K I t u)
          (fun w ↦ ne_of_gt (mixedThetaShape_pos K I t u w))) = t := by
  rw [covolume_shapeIdealLattice, prod_places_sq_eq_prod_mult, mixedThetaShape,
    prod_expMapBasis_pow, unitSlabCoordinates_apply_w₀]
  have hfin : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hcov : 0 < mixedThetaCovolume K I := mixedThetaCovolume_pos K I
  have hexp :
      Real.exp ((Real.log t - Real.log (mixedThetaCovolume K I)) / (Module.finrank ℚ K : ℝ)) ^
          Module.finrank ℚ K =
        t / mixedThetaCovolume K I := by
    rw [← Real.exp_natCast_mul]
    have harg : (Module.finrank ℚ K : ℝ) *
        ((Real.log t - Real.log (mixedThetaCovolume K I)) / (Module.finrank ℚ K : ℝ)) =
        Real.log t - Real.log (mixedThetaCovolume K I) := by
      field_simp [hfin]
    rw [harg, Real.exp_sub, Real.exp_log ht, Real.exp_log hcov]
  rw [hexp, abs_of_pos (div_pos ht hcov)]
  change (t / mixedThetaCovolume K I) * mixedThetaCovolume K I = t
  exact div_mul_cancel₀ t (ne_of_gt hcov)

/-- Centered fractional ideal theta series `ϑ(I, t, u)` ([Hecke1917Zeta, §§2–3, pp. 82–87]). -/
@[expose] def mixedRadialTheta (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ)
    (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) : ℂ :=
  fractionalShapeIdealTheta K I (mixedThetaShape K I t u)
    (fun w ↦ ne_of_gt (mixedThetaShape_pos K I t u w))

/-- Centered theta transformation formula:
`mixedRadialTheta K I (1 / t) u = t * mixedRadialTheta K (traceDualIdealUnit K I) t (-u)`
([Hecke1917Zeta, §2, pp. 83–84]). -/
theorem mixedRadialTheta_poisson (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {t : ℝ} (ht : 0 < t)
    (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    mixedRadialTheta K I (1 / t) u =
      (t : ℂ) * mixedRadialTheta K (traceDualIdealUnit K I) t (-u) := by
  rw [mixedRadialTheta,
    fractionalShapeIdealTheta_poissonSummation K I (mixedThetaShape K I (1 / t) u)
      (fun w ↦ ne_of_gt (mixedThetaShape_pos K I (1 / t) u w)),
    covolume_shapeIdealLattice_mixedThetaShape K I (one_div_pos.mpr ht) u]
  have hcov : (((1 / t : ℝ) : ℂ))⁻¹ = (t : ℂ) := by
    push_cast
    simp
  have hshape : (fun w ↦ (mixedThetaShape K I (1 / t) u w)⁻¹) =
      mixedThetaShape K (traceDualIdealUnit K I) t (-u) :=
    mixedThetaShape_inv_eq K I t u
  rw [hcov]
  congr 1
  simp_rw [hshape]
  rfl

private theorem traceRadialScale_fst_apply (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (x : mixedEmbedding.euclidean.mixedSpace K) (w : {w : InfinitePlace K // IsReal w}) :
    (WithLp.fst (traceRadialScale K q hq x)).ofLp w = q w.val * (WithLp.fst x).ofLp w := by
  have h := congrFun (congrArg Prod.fst (traceToMixed_traceRadialScale K q hq x)) w
  simpa [traceToMixed, mixedEmbedding.euclidean.toMixed, mixedSpaceOfRealSpace_apply] using h

private theorem traceRadialScale_snd_apply (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (x : mixedEmbedding.euclidean.mixedSpace K) (w : {w : InfinitePlace K // IsComplex w}) :
    (WithLp.snd (traceRadialScale K q hq x)).ofLp w =
      (q w.val : ℂ) * (WithLp.snd x).ofLp w := by
  have h := congrFun (congrArg Prod.snd (traceToMixed_traceRadialScale K q hq x)) w
  change divideBySqrtTwo ((WithLp.snd (traceRadialScale K q hq x)).ofLp w) =
    (q w.val : ℂ) * divideBySqrtTwo ((WithLp.snd x).ofLp w) at h
  exact divideBySqrtTwo.injective
    (h.trans (by rw [← Complex.real_smul, ← map_smul, Complex.real_smul]))

private theorem traceEmbedding_fst_apply (y : K) (w : {w : InfinitePlace K // IsReal w}) :
    (WithLp.fst (traceEmbedding K y)).ofLp w = embedding_of_isReal w.property y := by
  simp [traceEmbedding, traceToMixed, mixedEmbedding.euclidean.toMixed]

private theorem traceEmbedding_snd_apply (y : K) (w : {w : InfinitePlace K // IsComplex w}) :
    (WithLp.snd (traceEmbedding K y)).ofLp w = Real.sqrt 2 • w.val.embedding y := by
  have h := congrFun (congrArg Prod.snd ((traceToMixed K).apply_symm_apply (mixedEmbedding K y))) w
  change divideBySqrtTwo ((WithLp.snd (traceEmbedding K y)).ofLp w) = w.val.embedding y at h
  simpa [divideBySqrtTwo_symm_apply] using congrArg divideBySqrtTwo.symm h

open Classical in
private theorem norm_sq_traceRadialScale_mul_unit (u : (𝓞 K)ˣ)
    (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (huq : ∀ w, w (algebraMap (𝓞 K) K (u : 𝓞 K)) * q w ≠ 0) (y : K) :
    ‖traceRadialScale K (fun w ↦ w (algebraMap (𝓞 K) K (u : 𝓞 K)) * q w) huq
        (traceEmbedding K y)‖ ^ 2 =
      ‖traceRadialScale K q hq (traceEmbedding K (algebraMap (𝓞 K) K (u : 𝓞 K) * y))‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  refine congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun w _ ↦ ?_) (Finset.sum_congr rfl fun w _ ↦ ?_)
  · simp only [traceRadialScale_fst_apply, traceEmbedding_fst_apply, map_mul, Real.norm_eq_abs,
      sq_abs]
    have hw : (w.val (algebraMap (𝓞 K) K (u : 𝓞 K))) ^ 2 =
        (embedding_of_isReal w.property (algebraMap (𝓞 K) K (u : 𝓞 K))) ^ 2 := by
      rw [← InfinitePlace.norm_embedding_of_isReal w.property (algebraMap (𝓞 K) K (u : 𝓞 K)),
        Real.norm_eq_abs, sq_abs]
    calc
      (w.val (algebraMap (𝓞 K) K (u : 𝓞 K)) * q w.val *
          embedding_of_isReal w.property y) ^ 2 =
          (w.val (algebraMap (𝓞 K) K (u : 𝓞 K))) ^ 2 *
            (q w.val * embedding_of_isReal w.property y) ^ 2 := by ring
      _ = (embedding_of_isReal w.property (algebraMap (𝓞 K) K (u : 𝓞 K))) ^ 2 *
            (q w.val * embedding_of_isReal w.property y) ^ 2 := by rw [hw]
      _ = (q w.val * (embedding_of_isReal w.property (algebraMap (𝓞 K) K (u : 𝓞 K)) *
            embedding_of_isReal w.property y)) ^ 2 := by ring
  · simp only [traceRadialScale_snd_apply, traceEmbedding_snd_apply, map_mul, norm_mul,
      _root_.norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      ← InfinitePlace.norm_embedding_eq w.val (algebraMap (𝓞 K) K (u : 𝓞 K))]
    ring

open Classical in
private theorem fractionalShapeIdealTheta_mul_unit (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (u : (𝓞 K)ˣ) (q : InfinitePlace K → ℝ) (hq : ∀ w, q w ≠ 0)
    (huq : ∀ w, w (algebraMap (𝓞 K) K (u : 𝓞 K)) * q w ≠ 0) :
    fractionalShapeIdealTheta K I (fun w ↦ w (algebraMap (𝓞 K) K (u : 𝓞 K)) * q w) huq =
      fractionalShapeIdealTheta K I q hq := by
  rw [fractionalShapeIdealTheta, fractionalShapeIdealTheta, latticeTheta, latticeTheta,
    ← (fractionalIdealElementShapeEquiv K I _ huq).tsum_eq,
    ← (fractionalIdealElementShapeEquiv K I q hq).tsum_eq]
  conv_rhs => rw [← (MulAction.toPerm u).tsum_eq]
  refine tsum_congr fun x ↦ ?_
  have hx : ((u • x : ↥((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)) : K) =
      algebraMap (𝓞 K) K (u : 𝓞 K) * (x : K) := rfl
  simp only [fractionalIdealElementShapeEquiv_coe, MulAction.toPerm_apply, hx,
    ← Complex.ofReal_pow, norm_sq_traceRadialScale_mul_unit K u q hq huq]

/-- Unit-shift periodicity of `mixedRadialTheta K I t` under integer shifts of the angular vector
`u` ([Hecke1917Zeta, §3, pp. 86–87]). -/
theorem mixedRadialTheta_add_unitShift (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ)
    (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    mixedRadialTheta K I t (u + fun i ↦ (z i : ℝ)) = mixedRadialTheta K I t u := by
  classical
  let c := (Real.log t - Real.log (mixedThetaCovolume K I)) / (Module.finrank ℚ K : ℝ)
  have hslab : unitSlabCoordinates (K := K) c (u + fun i ↦ (z i : ℝ)) =
      unitSlabCoordinates c u + unitCoordinateShift z := by
    ext w
    by_cases hw : w = w₀
    · simp [unitCoordinateShift, hw]
    · simp [unitSlabCoordinates_apply_ne _ _ ⟨w, hw⟩, unitCoordinateShift, hw]
  have hshape : mixedThetaShape K I t (u + fun i ↦ (z i : ℝ)) =
      fun w ↦ w (algebraMap (𝓞 K) K (fundamentalUnitForShift z : 𝓞 K)) *
        mixedThetaShape K I t u w := by
    ext w
    simpa [mixedThetaShape, hslab, Pi.mul_apply, c] using
      congrFun (expMapBasis_add_unitCoordinateShift (unitSlabCoordinates c u) z) w
  rw [mixedRadialTheta, mixedRadialTheta]
  simp_rw [hshape]
  exact fractionalShapeIdealTheta_mul_unit K I (fundamentalUnitForShift z)
    (mixedThetaShape K I t u) _ _

open Classical in
/-- Lower bound `d ^ 2 * ‖x‖ ^ 2 ≤ ‖traceRadialScale K q hq x‖ ^ 2` when `0 ≤ d ≤ q w`. -/
theorem norm_sq_traceRadialScale_ge {q : InfinitePlace K → ℝ} (hq : ∀ w, q w ≠ 0)
    {d : ℝ} (hd : 0 ≤ d) (hdq : ∀ w, d ≤ q w)
    (x : mixedEmbedding.euclidean.mixedSpace K) :
    d ^ 2 * ‖x‖ ^ 2 ≤ ‖traceRadialScale K q hq x‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun w _ ↦ ?_) (Finset.sum_le_sum fun w _ ↦ ?_)
  · rw [traceRadialScale_fst_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ hd (hd.trans (hdq w.val))).mpr (hdq w.val)) (sq_nonneg _)
  · rw [traceRadialScale_snd_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hd.trans (hdq w.val)), mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ hd (hd.trans (hdq w.val))).mpr (hdq w.val)) (sq_nonneg _)

open Classical in
private theorem continuous_mixedThetaShape (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) :
    Continuous (mixedThetaShape K I t) := by
  have hslab : Continuous (fun u : {w : InfinitePlace K // w ≠ w₀} → ℝ ↦
      unitSlabCoordinates (K := K)
        ((Real.log t - Real.log (mixedThetaCovolume K I)) / (Module.finrank ℚ K : ℝ)) u) := by
    refine continuous_pi fun w ↦ ?_
    by_cases hw : w = w₀
    · simpa [unitSlabCoordinates, unitRadialAngularEquiv, hw] using
        (continuous_const : Continuous fun _ : {w : InfinitePlace K // w ≠ w₀} → ℝ ↦
          (Real.log t - Real.log (mixedThetaCovolume K I)) / (Module.finrank ℚ K : ℝ))
    · simpa [unitSlabCoordinates, unitRadialAngularEquiv, hw] using
        (continuous_apply (⟨w, hw⟩ : {w : InfinitePlace K // w ≠ w₀}))
  exact (continuous_expMapBasis K).comp hslab

open Classical in
private theorem mixedRadialTheta_eq_tsum_traceIdealLattice (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (t : ℝ) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    mixedRadialTheta K I t u =
      ∑' v : traceIdealLattice K I, Complex.exp (-(Real.pi : ℂ) *
        (‖traceRadialScale K (mixedThetaShape K I t u)
          (fun w ↦ ne_of_gt (mixedThetaShape_pos K I t u w))
          (v : mixedEmbedding.euclidean.mixedSpace K)‖ : ℂ) ^ 2) := by
  let q := mixedThetaShape K I t u
  let hq : ∀ w, q w ≠ 0 := fun w ↦ ne_of_gt (mixedThetaShape_pos K I t u w)
  let e : traceIdealLattice K I ≃ shapeIdealLattice K I q hq :=
    { toFun := fun v ↦ ⟨traceRadialScale K q hq v, by
        change (traceRadialScale K q hq).symm (traceRadialScale K q hq v) ∈ traceIdealLattice K I
        simp⟩
      invFun := fun v ↦ ⟨(traceRadialScale K q hq).symm v, v.prop⟩
      left_inv := fun v ↦ Subtype.ext (by simp)
      right_inv := fun v ↦ Subtype.ext (by simp) }
  exact (e.tsum_eq fun v ↦ Complex.exp (-(Real.pi : ℂ) *
    (‖(v : mixedEmbedding.euclidean.mixedSpace K)‖ : ℂ) ^ 2)).symm

open Classical in
private theorem continuous_mixedRadialTheta (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) :
    Continuous (mixedRadialTheta K I t) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  let S : Set ({w : InfinitePlace K // w ≠ w₀} → ℝ) := Metric.closedBall u₀ 1
  have hw_min (w : InfinitePlace K) : ∃ umin ∈ S,
      ∀ u ∈ S, mixedThetaShape K I t umin w ≤ mixedThetaShape K I t u w :=
    (isCompact_closedBall u₀ 1).exists_isMinOn (Metric.nonempty_closedBall.mpr zero_le_one)
      ((continuous_apply w).comp (continuous_mixedThetaShape K I t)).continuousOn
  let fmin : InfinitePlace K → ℝ := fun w ↦ mixedThetaShape K I t (hw_min w).choose w
  let d := Finset.univ.inf' ⟨w₀, Finset.mem_univ _⟩ fmin
  have hd : 0 < d := (Finset.lt_inf'_iff _).mpr fun w _ ↦ mixedThetaShape_pos K I t _ w
  have hd_le : ∀ u ∈ S, ∀ w, d ≤ mixedThetaShape K I t u w := fun u hu w ↦
    (Finset.inf'_le fmin (Finset.mem_univ w)).trans ((hw_min w).choose_spec.2 u hu)
  have hcS : ContinuousOn (fun u ↦ mixedRadialTheta K I t u) S := by
    simp_rw [mixedRadialTheta_eq_tsum_traceIdealLattice]
    refine continuousOn_tsum (fun v ↦ ?_)
      ((summable_latticeGaussian (traceIdealLattice K I)
        (mul_pos Real.pi_pos (sq_pos_of_pos hd))).norm)
      fun v u hu ↦ ?_
    · have hscale : Continuous (fun u ↦ traceRadialScale K (mixedThetaShape K I t u)
          (fun w ↦ ne_of_gt (mixedThetaShape_pos K I t u w))
          (v : mixedEmbedding.euclidean.mixedSpace K)) := by
        have h' : (fun u ↦ traceRadialScale K (mixedThetaShape K I t u)
            (fun w ↦ ne_of_gt (mixedThetaShape_pos K I t u w))
            (v : mixedEmbedding.euclidean.mixedSpace K)) =
            fun u ↦ (traceToMixed K).symm (mixedEmbedding.mixedSpaceOfRealSpace
              (mixedThetaShape K I t u) * traceToMixed K
                (v : mixedEmbedding.euclidean.mixedSpace K)) := by
          ext1 u
          apply (traceToMixed K).injective
          rw [traceToMixed_traceRadialScale, ContinuousLinearEquiv.apply_symm_apply]
        rw [h']
        exact (traceToMixed K).symm.continuous.comp
          ((mixedEmbedding.mixedSpaceOfRealSpace.continuous.comp
            (continuous_mixedThetaShape K I t)).mul continuous_const)
      exact (Continuous.comp Complex.continuous_exp
        (continuous_const.mul ((continuous_ofReal.comp hscale.norm).pow 2))).continuousOn
    · rw [Complex.norm_exp, Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hge := norm_sq_traceRadialScale_ge K (fun w ↦ ne_of_gt (mixedThetaShape_pos K I t u w))
        hd.le (hd_le u hu) (v : mixedEmbedding.euclidean.mixedSpace K)
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
        ← Complex.ofReal_pow]
      nlinarith [Real.pi_pos]
  exact hcS.continuousAt (Metric.closedBall_mem_nhds u₀ zero_lt_one)

open Classical in
/-- `mixedRadialTheta K I t` is Bochner integrable on `unitAngularParamSet K`. -/
theorem integrableOn_mixedRadialTheta (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) :
    IntegrableOn (mixedRadialTheta K I t) (unitAngularParamSet K) :=
  ((continuous_mixedRadialTheta K I t).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
    fun _ hu i hi ↦ ⟨(hu i hi).1, (hu i hi).2.le⟩

open Classical in
/-- Angular average of `mixedRadialTheta K I t` over the fundamental unit cube
`unitAngularParamSet K` ([Hecke1917Zeta, §3, pp. 86–87]). -/
@[expose] def mixedAngularAverage (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) : ℂ :=
  ∫ u in unitAngularParamSet K, mixedRadialTheta K I t u

open Classical in
/-- Expresses `mixedAngularAverage K I t - 1` as the angular integral of
`mixedRadialTheta K I t - 1`. -/
theorem mixedAngularAverage_sub_one_eq (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) :
    mixedAngularAverage K I t - 1 =
      ∫ u in unitAngularParamSet K, (mixedRadialTheta K I t u - 1) := by
  have hone : (∫ _ in unitAngularParamSet K, (1 : ℂ)) = 1 := by
    rw [setIntegral_const, Measure.real_def, volume_unitAngularParamSet (K := K),
      ENNReal.toReal_one, one_smul]
  rw [integral_sub (integrableOn_mixedRadialTheta K I t)
    (integrableOn_const (hs := by rw [volume_unitAngularParamSet]; exact ENNReal.one_ne_top)),
    hone, mixedAngularAverage]

open Classical in
/-- Angular-averaged centered theta transformation identity:
`mixedAngularAverage K I (1 / t) = t * mixedAngularAverage K (traceDualIdealUnit K I) t`
([Hecke1917Zeta, §3, pp. 86–87]). -/
theorem mixedAngularAverage_poisson (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {t : ℝ} (ht : 0 < t) :
    mixedAngularAverage K I (1 / t) =
      (t : ℂ) * mixedAngularAverage K (traceDualIdealUnit K I) t := by
  let e : ({w : InfinitePlace K // w ≠ w₀} → ℝ) ≃ᵐ ({w : InfinitePlace K // w ≠ w₀} → ℝ) :=
    { toFun := fun u ↦ (fun _ ↦ 1) - u
      invFun := fun u ↦ (fun _ ↦ 1) - u
      left_inv := fun u ↦ by ext i; dsimp; ring
      right_inv := fun u ↦ by ext i; dsimp; ring
      measurable_toFun := measurable_const.sub measurable_id
      measurable_invFun := measurable_const.sub measurable_id }
  have he : MeasurePreserving e volume volume := by
    have he' : (e : ({w : InfinitePlace K // w ≠ w₀} → ℝ) → _) =
        (MeasurableEquiv.neg _).trans (MeasurableEquiv.addLeft (fun _ ↦ (1 : ℝ))) := by
      ext u i
      simp [e, sub_eq_add_neg]
    rw [he']
    exact (measurePreserving_add_left volume (fun _ ↦ (1 : ℝ))).comp
      (Measure.measurePreserving_neg volume)
  have himage : e '' unitAngularParamSet K =
      Set.univ.pi fun _ ↦ Set.Ioc (0 : ℝ) 1 := by
    rw [e.image_eq_preimage_symm]
    ext y
    simp only [Set.mem_preimage, unitAngularParamSet, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_Ico, Set.mem_Ioc]
    change (∀ i, 0 ≤ 1 - y i ∧ 1 - y i < 1) ↔ ∀ i, 0 < y i ∧ y i ≤ 1
    constructor <;> intro h i <;> rcases h i with ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩
  have hae : (Set.univ.pi fun _ : {w : InfinitePlace K // w ≠ w₀} ↦ Set.Ioc (0 : ℝ) 1)
      =ᵐ[volume] unitAngularParamSet K :=
    Measure.univ_pi_Ioc_ae_eq_Icc.trans Measure.univ_pi_Ico_ae_eq_Icc.symm
  have hneg_avg :
      (∫ u in unitAngularParamSet K, mixedRadialTheta K (traceDualIdealUnit K I) t (-u)) =
        mixedAngularAverage K (traceDualIdealUnit K I) t := by
    calc
      (∫ u in unitAngularParamSet K, mixedRadialTheta K (traceDualIdealUnit K I) t (-u)) =
          ∫ u in unitAngularParamSet K, mixedRadialTheta K (traceDualIdealUnit K I) t (e u) := by
        refine setIntegral_congr_fun measurableSet_unitAngularParamSet fun u _ ↦ ?_
        have heu : e u = -u + fun i ↦ ((1 : ℤ) : ℝ) := by
          ext i
          simp [e, sub_eq_add_neg, add_comm]
        rw [heu, mixedRadialTheta_add_unitShift]
      _ = ∫ y in e '' unitAngularParamSet K,
            mixedRadialTheta K (traceDualIdealUnit K I) t y :=
        (he.setIntegral_image_emb e.measurableEmbedding _ _).symm
      _ = mixedAngularAverage K (traceDualIdealUnit K I) t := by
        rw [himage, setIntegral_congr_set hae]
        rfl
  rw [mixedAngularAverage, ← hneg_avg]
  calc
    (∫ u in unitAngularParamSet K, mixedRadialTheta K I (1 / t) u) =
        ∫ u in unitAngularParamSet K,
          (t : ℂ) * mixedRadialTheta K (traceDualIdealUnit K I) t (-u) :=
      setIntegral_congr_fun measurableSet_unitAngularParamSet
        fun u _ ↦ mixedRadialTheta_poisson K I ht u
    _ = (t : ℂ) * ∫ u in unitAngularParamSet K,
          mixedRadialTheta K (traceDualIdealUnit K I) t (-u) := by
      simpa [smul_eq_mul] using
        (integral_smul (𝕜 := ℂ) (t : ℂ)
          (fun u ↦ mixedRadialTheta K (traceDualIdealUnit K I) t (-u))
          (μ := volume.restrict (unitAngularParamSet K)))

private example (t : ℝ) (ht : 0 < t) :
    mixedRadialTheta ℚ 1 (1 / t) 0 = (t : ℂ) * mixedRadialTheta ℚ 1 t 0 := by
  have hdual : traceDualIdealUnit ℚ 1 = 1 := by
    ext x
    rw [coe_traceDualIdealUnit, Units.val_one]
    refine ⟨fun hx ↦ ?_, fun hx ↦ FractionalIdeal.one_le_dual_one ℤ ℚ hx⟩
    obtain ⟨z, hz⟩ :=
      (FractionalIdeal.mem_dual one_ne_zero).mp hx 1 (FractionalIdeal.one_mem_one (𝓞 ℚ)⁰)
    simp only [Algebra.traceForm_apply, mul_one, Algebra.trace_self, LinearMap.id_apply,
      eq_intCast] at hz
    exact (FractionalIdeal.mem_one_iff _).mpr ⟨(z : 𝓞 ℚ), by simpa using hz⟩
  simpa [hdual] using mixedRadialTheta_poisson ℚ 1 ht 0

private example : mixedThetaCovolume ℚ 1 = 1 := by
  simp [mixedThetaCovolume]

end Cslib.ForMathlib.NumberTheory.NumberFieldTheta

end
