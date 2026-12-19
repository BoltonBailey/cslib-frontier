/-
Copyright (c) 2026 The FLT Project, Axiom Math, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project, Axiom Math, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.NormLeOne

/-!
# Log-unit fundamental domain integration and torsion-free unit decomposition

Unfolding of integrals over `NumberField.mixedEmbedding.realSpace K` across log-unit
translates of the infinite fundamental slab `ℝ × [0, 1)^{r₁ + r₂ - 1}`
([Hecke1917Zeta, §3, pp. 84–87]), together with the explicit product decomposition
`torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ) ≃ (𝓞 K)ˣ`.

## Main definitions

* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.unitFundamentalParamSet`: the slab
  `{x : realSpace K | ∀ w ≠ w₀, x w ∈ [0, 1)}`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.unitFloor`,
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.unitCoordinateShift`, and
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.fundamentalUnitForShift`: coordinatewise unit
  floors, integer shifts in log unit coordinates, and the corresponding fundamental-unit products.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.unitFundamentalTranslate`: translates of the
  fundamental slab by integer shifts.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.unitExponentReindex`,
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.unitDecompositionMap`, and
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.unitDecompositionEquiv`: splitting of `(𝓞 K)ˣ`
  into torsion units times fundamental-unit powers.

## Main results

* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.expMapBasis_add_unitCoordinateShift`:
  action of unit shifts under `expMapBasis`.
* Unfolding integrable functions over `realSpace K` as a sum over `unitFundamentalParamSet K`:
Cslib.ForMathlib.NumberTheory.NumberFieldTheta.integral_eq_tsum_setIntegral_add_unitCoordinateShift.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.setIntegral_expMapBasis_image` and
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.integrableOn_expMapBasis_image_iff`:
  Bochner change of variables along `expMapBasis`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.bijective_unitDecompositionMap`: bijectivity of
  the torsion-free unit decomposition.

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper* [Hecke1917Zeta], §3,
  pp. 84–87.
* Ported and consolidated from `AxiomMath/DedekindZetaZeroFree` commit
  `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4` (`FundamentalDomainIntegration.lean` and
  `TorsionFreeDecomposition.lean`, derived from `LeanPool/lean-pool` commit
  `68aa6ee63d20ad76bcc15f595adfc72949991f06`, Apache-2.0).
-/

public section

noncomputable section

open Finset MeasureTheory Module NumberField NumberField.InfinitePlace
  NumberField.Units Set dirichletUnitTheorem
open mixedEmbedding mixedEmbedding.fundamentalCone

namespace Cslib.ForMathlib.NumberTheory.NumberFieldTheta

section FundamentalDomain

variable {K : Type*} [Field K] [NumberField K]

open Classical in
/-- The infinite fundamental slab `ℝ × [0, 1)^{r₁ + r₂ - 1}` in `realSpace K`
([Hecke1917Zeta, §3, p. 86]). -/
abbrev unitFundamentalParamSet (K : Type*) [Field K] [NumberField K] :
    Set (realSpace K) :=
  Set.univ.pi fun w ↦ if w = w₀ then Set.univ else Set.Ico 0 1

/-- `unitFundamentalParamSet K` is measurable. -/
theorem measurableSet_unitFundamentalParamSet :
    MeasurableSet (unitFundamentalParamSet K) := by
  classical
  refine MeasurableSet.univ_pi fun _ ↦ ?_
  split_ifs <;> simp

/-- Characterization of membership in `unitFundamentalParamSet K`. -/
theorem mem_unitFundamentalParamSet_iff (x : realSpace K) :
    x ∈ unitFundamentalParamSet K ↔ ∀ w, w ≠ w₀ → x w ∈ Set.Ico 0 1 := by
  simp

open Classical in
/-- Coordinatewise floor on all places other than `w₀` (and `0` at `w₀`). -/
@[expose] def unitFloor (x : realSpace K) : InfinitePlace K → ℤ :=
  fun w ↦ if w = w₀ then 0 else ⌊x w⌋

open Classical in
/-- Embedding of an integer shift `z : {w // w ≠ w₀} → ℤ` into `realSpace K` (with `0` at `w₀`).
-/
@[expose] def unitCoordinateShift (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) : realSpace K :=
  fun w ↦ if hw : w = w₀ then 0 else z ⟨w, hw⟩

open Classical in
/-- Product of fundamental units corresponding to an integer coordinate shift `z`. -/
@[expose] def fundamentalUnitForShift (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) : (𝓞 K)ˣ :=
  ∏ i, fundSystem K ((Units.equivFinRank K).symm i) ^ z i

/-- Shifting `x` by `unitCoordinateShift z` multiplies `expMapBasis x` by the place valuations
of `fundamentalUnitForShift z`. -/
theorem expMapBasis_add_unitCoordinateShift (x : realSpace K)
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    expMapBasis (x + unitCoordinateShift z) =
      (fun w ↦ w (fundamentalUnitForShift z)) * expMapBasis x := by
  classical
  ext w
  rw [expMapBasis_apply', expMapBasis_apply']
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  have hradial : (x + unitCoordinateShift z) w₀ = x w₀ := by
    simp [unitCoordinateShift]
  have hcoord (i : {w : InfinitePlace K // w ≠ w₀}) :
      (x + unitCoordinateShift z) i = x i + (z i : ℝ) := by
    simp [unitCoordinateShift, i.prop]
  have hrpow (i : {w : InfinitePlace K // w ≠ w₀}) :
      w (fundSystem K ((Units.equivFinRank K).symm i)) ^ (x i + (z i : ℝ)) =
        w (fundSystem K ((Units.equivFinRank K).symm i)) ^ x i *
          w (fundSystem K ((Units.equivFinRank K).symm i)) ^ z i := by
    rw [Real.rpow_add_intCast]
    simp
  rw [hradial]
  simp_rw [hcoord, hrpow, Finset.prod_mul_distrib]
  have hunit : w (fundamentalUnitForShift z) =
      ∏ i, w (fundSystem K ((Units.equivFinRank K).symm i)) ^ z i := by
    rw [fundamentalUnitForShift, Units.coe_prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases z i <;> simp [zpow_negSucc, map_inv₀]
  grind

/-- The translate of `unitFundamentalParamSet K` by `unitCoordinateShift z`. -/
@[expose] def unitFundamentalTranslate (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    Set (realSpace K) :=
  (fun x ↦ x - unitCoordinateShift z) ⁻¹' unitFundamentalParamSet K

/-- Every `unitFundamentalTranslate z` is measurable. -/
theorem measurableSet_unitFundamentalTranslate (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    MeasurableSet (unitFundamentalTranslate z) :=
  (measurable_id.sub_const _) measurableSet_unitFundamentalParamSet

/-- Membership in `unitFundamentalTranslate z` holds iff the non-`w₀` floors equal `z`. -/
theorem mem_unitFundamentalTranslate_iff (x : realSpace K)
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    x ∈ unitFundamentalTranslate z ↔
      (fun i : {w : InfinitePlace K // w ≠ w₀} ↦ unitFloor x i) = z := by
  rw [unitFundamentalTranslate, Set.mem_preimage, mem_unitFundamentalParamSet_iff]
  constructor
  · intro hx
    funext i
    have hi' : x i - (z i : ℝ) ∈ Set.Ico 0 1 := by
      simpa [unitCoordinateShift, i.prop] using hx i i.prop
    have hfloor : ⌊x i - (z i : ℝ)⌋ = 0 := Int.floor_eq_zero_iff.mpr hi'
    simp only [Int.floor_sub_intCast] at hfloor
    simpa [unitFloor, i.prop] using sub_eq_zero.mp hfloor
  · intro hz w hw
    have hfloor' : ⌊x w⌋ = z ⟨w, hw⟩ := by
      simpa [unitFloor, hw] using congr_fun hz ⟨w, hw⟩
    have hshift : unitCoordinateShift z w = (z ⟨w, hw⟩ : ℝ) := by
      simp [unitCoordinateShift, hw]
    simp only [Pi.sub_apply, hshift, ← hfloor']
    simpa only [Int.fract] using
      (show Int.fract (x w) ∈ Set.Ico (0 : ℝ) 1 from ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)

/-- Distinct unit fundamental translates are disjoint. -/
theorem pairwise_disjoint_unitFundamentalTranslate :
    Pairwise fun (z z' : {w : InfinitePlace K // w ≠ w₀} → ℤ) ↦
      Disjoint (unitFundamentalTranslate z) (unitFundamentalTranslate z') := by
  intro z z' hne
  rw [Set.disjoint_left]
  intro x hx hx'
  have hz := (mem_unitFundamentalTranslate_iff x z).mp hx
  have hz' := (mem_unitFundamentalTranslate_iff x z').mp hx'
  simp_all

/-- The union of `unitFundamentalTranslate z` over all integer shifts `z` is `Set.univ`. -/
theorem iUnion_unitFundamentalTranslate :
    ⋃ z : {w : InfinitePlace K // w ≠ w₀} → ℤ, unitFundamentalTranslate z = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨fun i ↦ unitFloor x i, (mem_unitFundamentalTranslate_iff _ _).mpr rfl⟩

/-- `unitFundamentalTranslate z` equals the `+ unitCoordinateShift z` image of
`unitFundamentalParamSet K`. -/
theorem unitFundamentalTranslate_eq_image (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    unitFundamentalTranslate z =
      (fun x ↦ x + unitCoordinateShift z) '' unitFundamentalParamSet K := by
  ext x
  constructor
  · intro hx
    exact ⟨x - unitCoordinateShift z, hx, by simp⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [unitFundamentalTranslate] using hy

/-- Set integral over `unitFundamentalTranslate z` reduces to `unitFundamentalParamSet K`. -/
theorem setIntegral_unitFundamentalTranslate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : realSpace K → E) (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    (∫ x in unitFundamentalTranslate z, f x) =
      ∫ x in unitFundamentalParamSet K, f (x + unitCoordinateShift z) := by
  rw [unitFundamentalTranslate_eq_image]
  let e : realSpace K ≃ᵐ realSpace K := MeasurableEquiv.addRight (unitCoordinateShift z)
  have he : MeasurePreserving e volume volume :=
    ⟨e.measurable, by simpa [e] using (map_add_right_eq_self volume (unitCoordinateShift z))⟩
  exact he.setIntegral_image_emb e.measurableEmbedding f (unitFundamentalParamSet K)

/-- Integral over `realSpace K` unfolds into a sum over unit fundamental translates. -/
theorem integral_eq_tsum_setIntegral_unitFundamentalTranslate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : realSpace K → E) (hf : Integrable f) :
    (∫ x, f x) =
      ∑' z : {w : InfinitePlace K // w ≠ w₀} → ℤ, ∫ x in unitFundamentalTranslate z, f x := by
  calc
    (∫ x, f x) =
        ∫ x in ⋃ z : {w : InfinitePlace K // w ≠ w₀} → ℤ, unitFundamentalTranslate z, f x := by
      rw [iUnion_unitFundamentalTranslate, setIntegral_univ]
    _ = _ := integral_iUnion measurableSet_unitFundamentalTranslate
      pairwise_disjoint_unitFundamentalTranslate (by rw [iUnion_unitFundamentalTranslate]; simp_all)

/-- Integral over `realSpace K` unfolds into a sum of integrals over `unitFundamentalParamSet K`
([Hecke1917Zeta, §3, p. 86]). -/
theorem integral_eq_tsum_setIntegral_add_unitCoordinateShift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : realSpace K → E) (hf : Integrable f) :
    (∫ x, f x) =
      ∑' z : {w : InfinitePlace K // w ≠ w₀} → ℤ,
        ∫ x in unitFundamentalParamSet K, f (x + unitCoordinateShift z) := by
  rw [integral_eq_tsum_setIntegral_unitFundamentalTranslate f hf]
  congr 1
  funext z
  exact setIntegral_unitFundamentalTranslate f z

open Classical in
/-- Bochner set-integral change of variables under `expMapBasis`. -/
theorem setIntegral_expMapBasis_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (realSpace K)} (hs : MeasurableSet s) (f : realSpace K → E) :
    (∫ q in expMapBasis '' s, f q) =
      ∫ x in s,
        (Real.exp (x w₀ * Module.finrank ℚ K) *
          (∏ w : {w : InfinitePlace K // IsComplex w}, expMapBasis x w.val)⁻¹ *
          2⁻¹ ^ nrComplexPlaces K * Module.finrank ℚ K * regulator K) •
            f (expMapBasis x) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x _ ↦ (hasFDerivAt_expMapBasis K x).hasFDerivWithinAt) (injective_expMapBasis K).injOn]
  refine setIntegral_congr_fun hs fun x _ ↦ ?_
  change |(fderiv_expMapBasis K x).det| • f (expMapBasis x) = _
  rw [abs_det_fderiv_expMapBasis]

open Classical in
/-- Bochner integrability equivalence under `expMapBasis`. -/
theorem integrableOn_expMapBasis_image_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set (realSpace K)} (hs : MeasurableSet s) (f : realSpace K → E) :
    IntegrableOn f (expMapBasis '' s) ↔
      IntegrableOn
        (fun x ↦
          (Real.exp (x w₀ * Module.finrank ℚ K) *
            (∏ w : {w : InfinitePlace K // IsComplex w}, expMapBasis x w.val)⁻¹ *
            2⁻¹ ^ nrComplexPlaces K * Module.finrank ℚ K * regulator K) •
              f (expMapBasis x))
        s := by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (fun x _ ↦ (hasFDerivAt_expMapBasis K x).hasFDerivWithinAt) (injective_expMapBasis K).injOn]
  refine integrableOn_congr_fun (fun x _ ↦ ?_) hs
  rw [abs_det_fderiv_expMapBasis]

end FundamentalDomain

section TorsionFreeDecomposition

variable (K : Type*) [Field K] [NumberField K]

/-- Reindexing of integer unit exponents between `Fin (rank K)` and `{w // w ≠ w₀}`. -/
@[expose] def unitExponentReindex :
    (Fin (rank K) → ℤ) ≃ ({w : InfinitePlace K // w ≠ w₀} → ℤ) where
  toFun f i := f ((Units.equivFinRank K).symm i)
  invFun z i := z (Units.equivFinRank K i)
  left_inv f := by simp
  right_inv z := by simp

/-- `fundamentalUnitForShift (unitExponentReindex K f)` equals `∏ i, fundSystem K i ^ f i`. -/
theorem fundamentalUnitForShift_unitExponentReindex (f : Fin (rank K) → ℤ) :
    fundamentalUnitForShift (unitExponentReindex K f) = ∏ i, fundSystem K i ^ f i := by
  classical
  exact (Fintype.prod_equiv (Units.equivFinRank K)
    (fun i ↦ fundSystem K i ^ f i)
    (fun w ↦ fundSystem K ((Units.equivFinRank K).symm w) ^ unitExponentReindex K f w)
    (fun _ ↦ by simp [unitExponentReindex])).symm

/-- Product map `(ζ, z) ↦ ζ * fundamentalUnitForShift z` from torsion times shift exponents to
`(𝓞 K)ˣ`. -/
@[expose] def unitDecompositionMap :
    torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ) → (𝓞 K)ˣ :=
  fun p ↦ p.1 * fundamentalUnitForShift p.2

/-- `unitDecompositionMap K` is bijective. -/
theorem bijective_unitDecompositionMap : Function.Bijective (unitDecompositionMap K) := by
  classical
  constructor
  · rintro ⟨ζ, z⟩ ⟨ζ', z'⟩ h
    let f := (unitExponentReindex K).symm z
    let f' := (unitExponentReindex K).symm z'
    have hfund : fundamentalUnitForShift z = ∏ i, fundSystem K i ^ f i := by
      rw [← fundamentalUnitForShift_unitExponentReindex K f]
      simp [f]
    have hfund' : fundamentalUnitForShift z' = ∏ i, fundSystem K i ^ f' i := by
      rw [← fundamentalUnitForShift_unitExponentReindex K f']
      simp [f']
    have hu := exist_unique_eq_mul_prod K (unitDecompositionMap K (ζ, z))
    have h₁ : unitDecompositionMap K (ζ, z) = ζ * ∏ i, fundSystem K i ^ f i := by
      rw [unitDecompositionMap, hfund]
    have h₂ : unitDecompositionMap K (ζ, z) = ζ' * ∏ i, fundSystem K i ^ f' i := by
      calc
        unitDecompositionMap K (ζ, z) = unitDecompositionMap K (ζ', z') := h
        _ = ζ' * ∏ i, fundSystem K i ^ f' i := by rw [unitDecompositionMap, hfund']
    have hp : (ζ, f) = (ζ', f') := hu.unique h₁ h₂
    exact Prod.ext (by simp_all) ((unitExponentReindex K).symm.injective (by grind))
  · intro u
    obtain ⟨⟨ζ, f⟩, hu, _⟩ := exist_unique_eq_mul_prod K u
    refine ⟨(ζ, unitExponentReindex K f), ?_⟩
    rw [unitDecompositionMap, fundamentalUnitForShift_unitExponentReindex]
    simp_all

/-- Equivalence `torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ) ≃ (𝓞 K)ˣ` induced by
Dirichlet's unit theorem. -/
@[expose] def unitDecompositionEquiv :
    torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ) ≃ (𝓞 K)ˣ :=
  Equiv.ofBijective (unitDecompositionMap K) (bijective_unitDecompositionMap K)

/-- Evaluation of `unitDecompositionEquiv K`. -/
@[simp]
theorem unitDecompositionEquiv_apply
    (p : torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ)) :
    unitDecompositionEquiv K p = p.1 * fundamentalUnitForShift p.2 :=
  rfl

/-- `fundamentalUnitForShift 0 = 1`. -/
@[simp]
theorem fundamentalUnitForShift_zero : fundamentalUnitForShift (K := K) 0 = 1 := by
  classical
  simp [fundamentalUnitForShift]

/-- `fundamentalUnitForShift` turns addition of exponent vectors into unit multiplication. -/
theorem fundamentalUnitForShift_add (z z' : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    fundamentalUnitForShift (z + z') =
      fundamentalUnitForShift z * fundamentalUnitForShift z' := by
  classical
  simp [fundamentalUnitForShift, zpow_add, Finset.prod_mul_distrib]

/-- `fundamentalUnitForShift (-z) = (fundamentalUnitForShift z)⁻¹`. -/
@[simp]
theorem fundamentalUnitForShift_neg (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    fundamentalUnitForShift (-z) = (fundamentalUnitForShift z)⁻¹ := by
  classical
  simp [fundamentalUnitForShift, Finset.prod_inv_distrib]

/-- Inverse of `unitDecompositionEquiv K` on `ζ * fundamentalUnitForShift z`. -/
theorem unitDecompositionEquiv_symm_apply_mul (ζ : torsion K)
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    (unitDecompositionEquiv K).symm (ζ * fundamentalUnitForShift z) = (ζ, z) :=
  (unitDecompositionEquiv K).symm_apply_apply (ζ, z)

/-- Inverse of `unitDecompositionEquiv K` on `fundamentalUnitForShift z`. -/
@[simp]
theorem unitDecompositionEquiv_symm_apply_fundamentalUnitForShift
    (z : {w : InfinitePlace K // w ≠ w₀} → ℤ) :
    (unitDecompositionEquiv K).symm (fundamentalUnitForShift z) = (1, z) := by
  simpa using unitDecompositionEquiv_symm_apply_mul K 1 z

/-- Multiplicativity of `unitDecompositionEquiv K`. -/
theorem unitDecompositionEquiv_mul
    (p q : torsion K × ({w : InfinitePlace K // w ≠ w₀} → ℤ)) :
    unitDecompositionEquiv K (p.1 * q.1, p.2 + q.2) =
      unitDecompositionEquiv K p * unitDecompositionEquiv K q := by
  simp only [unitDecompositionEquiv_apply, fundamentalUnitForShift_add, Subgroup.coe_mul]
  ac_rfl

/-- Multiplicativity of `(unitDecompositionEquiv K).symm`. -/
@[simp]
theorem unitDecompositionEquiv_symm_mul (u v : (𝓞 K)ˣ) :
    (unitDecompositionEquiv K).symm (u * v) =
      (((unitDecompositionEquiv K).symm u).1 * ((unitDecompositionEquiv K).symm v).1,
       ((unitDecompositionEquiv K).symm u).2 + ((unitDecompositionEquiv K).symm v).2) := by
  apply (unitDecompositionEquiv K).injective
  simp only [Equiv.apply_symm_apply, unitDecompositionEquiv_mul]

end TorsionFreeDecomposition

end Cslib.ForMathlib.NumberTheory.NumberFieldTheta

end
