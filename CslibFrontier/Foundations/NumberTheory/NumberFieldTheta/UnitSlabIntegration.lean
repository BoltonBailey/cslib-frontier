/-
Copyright (c) 2026 The FLT Project, Axiom Math, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project, Axiom Math, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.UnitFundamentalDomain

/-!
# Radial-angular disintegration on the log-unit fundamental slab

Disintegrates integrals over `unitFundamentalParamSet K` (`ℝ × [0, 1)^{r₁ + r₂ - 1}`) into an
outer radial integral over `a : ℝ` and an inner angular integral over `unitAngularParamSet K`
([Hecke1917Zeta, §3, pp. 86–87]).

## Main definitions

* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.unitAngularParamSet`: the unit cube
  `[0, 1)^{r₁ + r₂ - 1}` in `{w : InfinitePlace K // w ≠ w₀} → ℝ`.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.unitRadialAngularEquiv` and
  `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.unitSlabCoordinates`: measurable isomorphism
  between `realSpace K` and `ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ)`.

## Main results

* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.measurePreserving_unitRadialAngularEquiv`:
  `unitRadialAngularEquiv` preserves Lebesgue volume.
* `Cslib.ForMathlib.NumberTheory.NumberFieldTheta.setIntegral_radialSlab_eq_radialAngular`:
  Fubini/product-measure disintegration over the radial and angular unit-slab coordinates
  ([Hecke1917Zeta, §3, pp. 86–87]), specialized to `unitFundamentalParamSet K` in
Cslib.ForMathlib.NumberTheory.NumberFieldTheta.setIntegral_unitFundamentalParamSet_eq_radialAngular.

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper* [Hecke1917Zeta], §3,
  pp. 86–87.
* Ported from `AxiomMath/DedekindZetaZeroFree` commit
  `15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4` (`UnitSlabRadialAngularIntegration.lean`, derived
  from `LeanPool/lean-pool` commit `68aa6ee63d20ad76bcc15f595adfc72949991f06`, Apache-2.0).
-/

public section

noncomputable section

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.Units Set
  dirichletUnitTheorem mixedEmbedding

namespace Cslib.ForMathlib.NumberTheory.NumberFieldTheta

variable {K : Type*} [Field K] [NumberField K]

/-- The unit angular cube `[0, 1)^{r₁ + r₂ - 1}` in `{w : InfinitePlace K // w ≠ w₀} → ℝ`. -/
@[expose] def unitAngularParamSet (K : Type*) [Field K] [NumberField K] :
    Set ({w : InfinitePlace K // w ≠ w₀} → ℝ) :=
  Set.univ.pi fun _ ↦ Ico 0 1

/-- `unitAngularParamSet K` is measurable. -/
theorem measurableSet_unitAngularParamSet : MeasurableSet (unitAngularParamSet K) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

open Classical in
/-- `unitAngularParamSet K` has unit Lebesgue measure. -/
theorem volume_unitAngularParamSet :
    (volume : Measure ({w : InfinitePlace K // w ≠ w₀} → ℝ)) (unitAngularParamSet K) = 1 := by
  rw [unitAngularParamSet, MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ico]

open Classical in
/-- Measurable equivalence splitting `realSpace K` into the `w₀`-coordinate and the remaining
coordinates `{w : InfinitePlace K // w ≠ w₀} → ℝ`. -/
@[expose] def unitRadialAngularEquiv :
    mixedEmbedding.realSpace K ≃ᵐ (ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ)) where
  toFun y := (y w₀, fun w ↦ y w)
  invFun p w := if hw : w = w₀ then p.1 else p.2 ⟨w, hw⟩
  left_inv y := by
    ext w
    by_cases hw : w = w₀ <;> simp [hw]
  right_inv p := by
    rcases p with ⟨a, u⟩
    exact Prod.ext (by simp) (funext fun w ↦ by simp [w.prop])
  measurable_toFun :=
    (measurable_pi_apply w₀).prodMk (Measurable.of_eval fun w ↦ measurable_pi_apply w.val)
  measurable_invFun := by
    apply Measurable.of_eval
    intro w
    change Measurable (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦
      if hw : w = w₀ then p.1 else p.2 ⟨w, hw⟩)
    by_cases hw : w = w₀
    · simpa [hw] using
        (measurable_fst : Measurable (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦ p.1))
    · simpa only [dite_eq_right hw, Function.comp_def] using
        ((measurable_pi_apply (⟨w, hw⟩ : {w : InfinitePlace K // w ≠ w₀})).comp
          (measurable_snd :
            Measurable (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦ p.2)))

/-- Reconstructs a vector in `realSpace K` from radial coordinate `a` at `w₀` and angular
coordinates `u` on `{w // w ≠ w₀}`. -/
@[expose] def unitSlabCoordinates (a : ℝ) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    mixedEmbedding.realSpace K :=
  (unitRadialAngularEquiv (K := K)).symm (a, u)

/-- Evaluation of `unitSlabCoordinates` at `w₀`. -/
@[simp]
theorem unitSlabCoordinates_apply_w₀ (a : ℝ) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    unitSlabCoordinates a u w₀ = a := by
  simp [unitSlabCoordinates, unitRadialAngularEquiv]

/-- Evaluation of `unitSlabCoordinates` away from `w₀`. -/
@[simp]
theorem unitSlabCoordinates_apply_ne (a : ℝ) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ)
    (w : {w : InfinitePlace K // w ≠ w₀}) :
    unitSlabCoordinates a u w = u w := by
  simp [unitSlabCoordinates, unitRadialAngularEquiv, w.prop]

/-- Negating both radial and angular coordinates negates `unitSlabCoordinates`. -/
@[simp]
theorem unitSlabCoordinates_neg (a : ℝ) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    unitSlabCoordinates (-a) (-u) = -unitSlabCoordinates (K := K) a u := by
  ext w
  by_cases hw : w = w₀ <;> simp [unitSlabCoordinates, unitRadialAngularEquiv, hw]

open Classical in
/-- `unitRadialAngularEquiv` preserves Lebesgue volume. -/
theorem measurePreserving_unitRadialAngularEquiv :
    MeasurePreserving (unitRadialAngularEquiv (K := K)) volume
      ((volume : Measure ℝ).prod (volume : Measure ({w : InfinitePlace K // w ≠ w₀} → ℝ))) := by
  let _ : Fintype {w : InfinitePlace K // w = w₀} := Unique.fintype
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace K ↦ ℝ) (fun w ↦ w = w₀)
  have he := volume_preserving_piEquivPiSubtypeProd (fun _ : InfinitePlace K ↦ ℝ) (fun w ↦ w = w₀)
  rw [Measure.volume_eq_prod] at he
  have hf := (volume_preserving_funUnique {w : InfinitePlace K // w = w₀} ℝ).prod
    (MeasurePreserving.id (volume : Measure ({w : InfinitePlace K // w ≠ w₀} → ℝ)))
  have he' : MeasurePreserving e volume
      ((volume : Measure ({w : InfinitePlace K // w = w₀} → ℝ)).prod
        (volume : Measure ({w : InfinitePlace K // w ≠ w₀} → ℝ))) := by
    convert he using 1
    congr 4
    exact Subsingleton.elim _ _
  have hdefault : (default : {w : InfinitePlace K // w = w₀}).val = w₀ :=
    (default : {w : InfinitePlace K // w = w₀}).prop
  simpa [unitRadialAngularEquiv, e, Function.comp_def, MeasurableEquiv.piEquivPiSubtypeProd,
    MeasurableEquiv.funUnique, MeasurableEquiv.piUnique, Equiv.piEquivPiSubtypeProd, Prod.map,
    hdefault] using hf.comp he'

/-- Image of a radial slab `unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}` under
`unitRadialAngularEquiv`. -/
theorem unitRadialAngularEquiv_image_radialSlab (s : Set ℝ) :
    (unitRadialAngularEquiv (K := K)) '' (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}) =
      s ×ˢ unitAngularParamSet K := by
  rw [MeasurableEquiv.image_eq_preimage_symm]
  ext p
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod]
  change ((unitSlabCoordinates p.1 p.2 ∈ unitFundamentalParamSet K) ∧
    unitSlabCoordinates p.1 p.2 w₀ ∈ s) ↔ _
  rw [unitSlabCoordinates_apply_w₀, mem_unitFundamentalParamSet_iff]
  have hunit : (∀ w : InfinitePlace K, w ≠ w₀ →
      unitSlabCoordinates p.1 p.2 w ∈ Ico (0 : ℝ) 1) ↔ p.2 ∈ unitAngularParamSet K := by
    refine ⟨fun h w _ ↦ by simpa using h w w.prop, fun h w hw ↦ ?_⟩
    have h' : ∀ i : {w : InfinitePlace K // w ≠ w₀}, p.2 i ∈ Ico (0 : ℝ) 1 := by
      simpa [unitAngularParamSet] using h
    simpa [unitSlabCoordinates, unitRadialAngularEquiv, hw] using h' ⟨w, hw⟩
  rw [hunit, and_comm]

open Classical in
/-- Product-measure characterization of `IntegrableOn` on a radial slab. -/
theorem integrableOn_radialSlab_iff {E : Type*} [NormedAddCommGroup E]
    (f : mixedEmbedding.realSpace K → E) (s : Set ℝ) :
    IntegrableOn f (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}) ↔
      IntegrableOn (fun p ↦ f (unitSlabCoordinates (K := K) p.1 p.2)) (s ×ˢ unitAngularParamSet K)
        ((volume : Measure ℝ).prod (volume : Measure ({w : InfinitePlace K // w ≠ w₀} → ℝ))) := by
  let e := unitRadialAngularEquiv (K := K)
  have he := measurePreserving_unitRadialAngularEquiv (K := K)
  have hpre : e.symm ⁻¹' (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}) =
      s ×ˢ unitAngularParamSet K := by
    rw [← MeasurableEquiv.image_eq_preimage_symm]
    exact unitRadialAngularEquiv_image_radialSlab s
  have h := (he.symm e).integrableOn_comp_preimage e.symm.measurableEmbedding
    (f := f) (s := unitFundamentalParamSet K ∩ {y | y w₀ ∈ s})
  rw [hpre] at h
  exact h.symm

open Classical in
/-- Iterated radial-angular integral on a radial slab of `unitFundamentalParamSet K`. -/
theorem setIntegral_radialSlab_eq_radialAngular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : mixedEmbedding.realSpace K → E) (s : Set ℝ)
    (hf : IntegrableOn f (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s})) :
    (∫ y in unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}, f y) =
      ∫ a in s, ∫ u in unitAngularParamSet K, f (unitSlabCoordinates a u) := by
  let e := unitRadialAngularEquiv (K := K)
  have he := measurePreserving_unitRadialAngularEquiv (K := K)
  have hchange := he.setIntegral_image_emb e.measurableEmbedding (fun p ↦ f (e.symm p))
    (unitFundamentalParamSet K ∩ {y | y w₀ ∈ s})
  rw [unitRadialAngularEquiv_image_radialSlab] at hchange
  change (∫ p in s ×ˢ unitAngularParamSet K, f (e.symm p)
    ∂(volume : Measure ℝ).prod (volume : Measure ({w : InfinitePlace K // w ≠ w₀} → ℝ))) =
    (∫ y in unitFundamentalParamSet K ∩ {y | y w₀ ∈ s}, f (e.symm (e y))) at hchange
  simp only [MeasurableEquiv.symm_apply_apply] at hchange
  rw [← hchange]
  exact setIntegral_prod (fun p ↦ f (e.symm p)) ((integrableOn_radialSlab_iff f s).mp hf)

open Classical in
/-- Iterated radial-angular integral over all of `unitFundamentalParamSet K`
([Hecke1917Zeta, §3, p. 87]). -/
theorem setIntegral_unitFundamentalParamSet_eq_radialAngular
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : mixedEmbedding.realSpace K → E) (hf : IntegrableOn f (unitFundamentalParamSet K)) :
    (∫ y in unitFundamentalParamSet K, f y) =
      ∫ a : ℝ, ∫ u in unitAngularParamSet K, f (unitSlabCoordinates a u) := by
  simpa using setIntegral_radialSlab_eq_radialAngular f Set.univ (by simpa using hf)

end Cslib.ForMathlib.NumberTheory.NumberFieldTheta

end
