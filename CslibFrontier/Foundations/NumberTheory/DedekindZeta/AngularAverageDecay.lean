/-
Copyright (c) 2026 Axiom Math, The FLT Project, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math, The FLT Project, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.CenteredTheta
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import CslibFrontier.Foundations.Analysis.Lattice.Minimum

/-!
# Continuity and rapid decay of angular-averaged centered theta series

Establishes joint continuity of `mixedRadialTheta K I` on `(0, ∞) × ℝ^{r₁ + r₂ - 1}`, continuity
and local integrability of `mixedAngularAverage K I` on `(0, ∞)`, and uniform super-polynomial
decay `mixedAngularAverage K I t - 1 = O(t ^ r)` as `t → +∞` for every `r : ℝ`
([Hecke1917Zeta, §3, pp. 86–87]).

Adapted from `AxiomMath/DedekindZetaZeroFree`
(`https://github.com/AxiomMath/DedekindZetaZeroFree`, commit
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`, Apache 2.0, `AngularAverageRegularityAndDecay`,
`UniformMixedThetaTail`, and `TranslatedLatticeGap`), using `CenteredTheta` and `ZLattice.minimum`.

## Main results

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.continuousOn_mixedRadialTheta`: joint continuity
  of `(t, u) ↦ mixedRadialTheta K I t u` on `(0, ∞) × ℝ^{r₁ + r₂ - 1}`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.continuousOn_mixedAngularAverage`: continuity of
  `mixedAngularAverage K I` on `(0, ∞)`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.locallyIntegrableOn_mixedAngularAverage`: local
  integrability of `mixedAngularAverage K I` on `(0, ∞)`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.mixedAngularAverage_sub_one_isBigO`:
  `(fun t ↦ mixedAngularAverage K I t - 1) =O[atTop] (fun t ↦ t ^ r)` for every `r : ℝ`.

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper* [Hecke1917Zeta], §3,
  pp. 86–87.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory NumberField NumberField.InfinitePlace
open NumberField.Units NumberField.Units.dirichletUnitTheorem
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Cslib.ForMathlib.NumberTheory.NumberFieldTheta
open scoped nonZeroDivisors Topology

namespace Cslib.ForMathlib.NumberTheory.DedekindZeta

variable (K : Type*) [Field K] [NumberField K]

/-! ### Nonzero lattice decomposition and scaling bounds -/

open Classical in
private theorem exists_min_on_compact {α : Type*} [TopologicalSpace α] {S : Set α}
    (hSc : IsCompact S) (hSne : S.Nonempty) (f : α → InfinitePlace K → ℝ)
    (hf : ContinuousOn f S) (hf_pos : ∀ x ∈ S, ∀ w, 0 < f x w) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ S, ∀ w, d ≤ f x w := by
  have hw_min (w : InfinitePlace K) : ∃ xmin ∈ S, ∀ x ∈ S, f xmin w ≤ f x w :=
    hSc.exists_isMinOn hSne ((continuous_apply w).comp_continuousOn hf)
  refine ⟨Finset.univ.inf' ⟨w₀, Finset.mem_univ _⟩ (fun w ↦ f (hw_min w).choose w),
    (Finset.lt_inf'_iff _).mpr fun w _ ↦ hf_pos _ (hw_min w).choose_spec.left w, fun x hx w ↦ ?_⟩
  exact (Finset.inf'_le _ (Finset.mem_univ w)).trans ((hw_min w).choose_spec.right x hx)

open Classical in
private theorem mixedRadialTheta_sub_one_eq_tsum_ne_zero
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (t : ℝ) (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    mixedRadialTheta K I t u - 1 =
      ∑' v : {v : traceIdealLattice K I // v ≠ 0}, Complex.exp (-(Real.pi : ℂ) *
        (‖traceRadialScale K (mixedThetaShape K I t u)
          (fun w ↦ ne_of_gt (mixedThetaShape_pos K I t u w))
          (v.val : euclidean.mixedSpace K)‖ : ℂ) ^ 2) := by
  let q := mixedThetaShape K I t u
  let hq : ∀ w, q w ≠ 0 := fun w ↦ ne_of_gt (mixedThetaShape_pos K I t u w)
  let e : traceIdealLattice K I ≃ shapeIdealLattice K I q hq :=
    { toFun := fun v ↦ ⟨traceRadialScale K q hq v.val, by
        change (traceRadialScale K q hq).symm (traceRadialScale K q hq v.val) ∈
          traceIdealLattice K I
        simp [v.property]⟩
      invFun := fun v ↦ ⟨(traceRadialScale K q hq).symm v.val, v.property⟩
      left_inv := fun v ↦ Subtype.ext (by simp)
      right_inv := fun v ↦ Subtype.ext (by simp) }
  let g : traceIdealLattice K I → ℂ := fun v ↦
    Complex.exp (-(Real.pi : ℂ) * (‖traceRadialScale K q hq (v : euclidean.mixedSpace K)‖ : ℂ) ^ 2)
  have hs : Summable g :=
    (e.summable_iff.mpr (summable_latticeGaussian (shapeIdealLattice K I q hq) Real.pi_pos)).congr
      fun v ↦ by dsimp only [Function.comp_apply, g, e]; rfl
  have hsum : mixedRadialTheta K I t u = ∑' v : traceIdealLattice K I, g v := by
    rw [mixedRadialTheta, fractionalShapeIdealTheta, latticeTheta, ← e.tsum_eq]
    rfl
  let enz : {v : traceIdealLattice K I // v ≠ 0} ≃
      ({v : traceIdealLattice K I // v ∉ ({0} : Finset (traceIdealLattice K I))}) :=
    Equiv.subtypeEquivRight fun v ↦ by simp
  rw [hsum, ← hs.sum_add_tsum_subtype_compl ({0} : Finset (traceIdealLattice K I)),
    Finset.sum_singleton, show g 0 = 1 by simp [g], ← enz.tsum_eq, add_sub_cancel_left]
  rfl

private theorem traceIdealLattice_ne_bot (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    traceIdealLattice K I ≠ ⊥ := by
  by_contra hbot
  apply Units.ne_zero I
  ext x
  simp only [FractionalIdeal.mem_zero_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ Submodule.zero_mem _⟩
  have hmem : traceEmbedding K x ∈ traceIdealLattice K I :=
    (traceEmbedding_mem_traceIdealLattice K I).mpr hx
  rw [hbot, Submodule.mem_bot] at hmem
  exact mixedEmbedding_injective K (by simpa [traceEmbedding] using congrArg (traceToMixed K) hmem)

/-! ### Continuity and local integrability -/

open Classical in
private theorem continuousOn_mixedThetaShape (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ContinuousOn (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦
      mixedThetaShape K I p.fst p.snd) (Set.Ioi 0 ×ˢ Set.univ) := by
  have hlog_comp : ContinuousOn (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦
      Real.log p.fst) (Set.Ioi 0 ×ˢ Set.univ) :=
    Real.continuousOn_log.comp continuousOn_fst fun p hp ↦ ne_of_gt (Set.mem_Ioi.mp hp.left)
  have hlog : ContinuousOn (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦
      (Real.log p.fst - Real.log (mixedThetaCovolume K I)) / (Module.finrank ℚ K : ℝ))
      (Set.Ioi 0 ×ˢ Set.univ) :=
    (hlog_comp.sub continuousOn_const).div_const _
  have hslab : ContinuousOn (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦
      unitSlabCoordinates (K := K)
        ((Real.log p.fst - Real.log (mixedThetaCovolume K I)) / (Module.finrank ℚ K : ℝ))
        p.snd) (Set.Ioi 0 ×ˢ Set.univ) := by
    refine continuousOn_pi.mpr fun w ↦ ?_
    by_cases hw : w = w₀
    · simpa [unitSlabCoordinates, unitRadialAngularEquiv, hw] using hlog
    · rw [show (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦
          unitSlabCoordinates (K := K)
            ((Real.log p.fst - Real.log (mixedThetaCovolume K I)) / (Module.finrank ℚ K : ℝ))
            p.snd w) = fun p ↦ p.snd ⟨w, hw⟩ from funext fun p ↦
          unitSlabCoordinates_apply_ne _ p.snd ⟨w, hw⟩]
      exact (continuous_apply (⟨w, hw⟩ : {w : InfinitePlace K // w ≠ w₀})).continuousOn.comp
        continuousOn_snd fun _ _ ↦ Set.mem_univ _
  exact (continuous_expMapBasis K).comp_continuousOn hslab

open Classical in
private theorem continuousOn_mixedRadialTheta_compact (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (S : Set (ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ))) (hSc : IsCompact S)
    (hSne : S.Nonempty) (hS : S ⊆ Set.Ioi 0 ×ˢ Set.univ) :
    ContinuousOn (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦
      mixedRadialTheta K I p.fst p.snd) S := by
  have hshape := (continuousOn_mixedThetaShape K I).mono hS
  obtain ⟨d, hd, hd_le⟩ := exists_min_on_compact K hSc hSne _ hshape fun p _ w ↦
    mixedThetaShape_pos K I p.fst p.snd w
  have htsum : ContinuousOn (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦
      1 + ∑' v : {v : traceIdealLattice K I // v ≠ 0}, Complex.exp (-(Real.pi : ℂ) *
        (‖traceRadialScale K (mixedThetaShape K I p.fst p.snd)
          (fun w ↦ ne_of_gt (mixedThetaShape_pos K I p.fst p.snd w))
          (v.val : euclidean.mixedSpace K)‖ : ℂ) ^ 2)) S := by
    refine continuousOn_const.add (continuousOn_tsum (fun v ↦ ?_)
      ((summable_latticeGaussian (traceIdealLattice K I)
        (mul_pos Real.pi_pos (sq_pos_of_pos hd))).norm.subtype _) fun v p hp ↦ ?_)
    · have hscale : ContinuousOn (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦
          traceRadialScale K (mixedThetaShape K I p.fst p.snd)
            (fun w ↦ ne_of_gt (mixedThetaShape_pos K I p.fst p.snd w))
            (v.val : euclidean.mixedSpace K)) S := by
        have h' : (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦
            traceRadialScale K (mixedThetaShape K I p.fst p.snd)
              (fun w ↦ ne_of_gt (mixedThetaShape_pos K I p.fst p.snd w))
              (v.val : euclidean.mixedSpace K)) =
            fun p ↦ (traceToMixed K).symm (mixedSpaceOfRealSpace
              (mixedThetaShape K I p.fst p.snd) *
              traceToMixed K (v.val : euclidean.mixedSpace K)) := by
          ext1 p
          apply (traceToMixed K).injective
          rw [traceToMixed_traceRadialScale, ContinuousLinearEquiv.apply_symm_apply]
        rw [h']
        exact (traceToMixed K).symm.continuous.comp_continuousOn
          ((mixedSpaceOfRealSpace.continuous.comp_continuousOn hshape).mul continuousOn_const)
      exact Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hscale.norm).pow 2))
    · dsimp only [Function.comp_apply]
      rw [Complex.norm_exp, Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      have hge := norm_sq_traceRadialScale_ge K (fun w ↦ ne_of_gt (mixedThetaShape_pos K I _ _ w))
        hd.le (hd_le p hp) (v.val : euclidean.mixedSpace K)
      simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
        ← Complex.ofReal_pow]
      nlinarith [Real.pi_pos]
  refine htsum.congr fun p _ ↦ ?_
  dsimp only
  rw [← mixedRadialTheta_sub_one_eq_tsum_ne_zero K I p.fst p.snd, add_sub_cancel]

open Classical in
/-- Joint continuity of `(t, u) ↦ mixedRadialTheta K I t u` on `(0, ∞) × ℝ^{r₁ + r₂ - 1}`. -/
theorem continuousOn_mixedRadialTheta (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ContinuousOn (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦
      mixedRadialTheta K I p.fst p.snd) (Set.Ioi 0 ×ˢ Set.univ) := by
  intro p₀ hp₀
  have ht₀ : 0 < p₀.fst := Set.mem_Ioi.mp hp₀.left
  let S : Set (ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ)) :=
    Set.Icc (p₀.fst / 2) (p₀.fst + 1) ×ˢ
      Set.univ.pi fun i ↦ Set.Icc (p₀.snd i - 1) (p₀.snd i + 1)
  have hSc : IsCompact S := isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hSne : S.Nonempty :=
    ⟨p₀, ⟨⟨(half_lt_self ht₀).le, (lt_add_one p₀.fst).le⟩,
      fun _ _ ↦ ⟨(sub_one_lt _).le, (lt_add_one _).le⟩⟩⟩
  have hS : S ⊆ Set.Ioi 0 ×ˢ Set.univ := fun p hp ↦
    ⟨lt_of_lt_of_le (half_pos ht₀) hp.left.left, Set.mem_univ _⟩
  have hnhds : S ∈ 𝓝 p₀ :=
    prod_mem_nhds (Icc_mem_nhds (half_lt_self ht₀) (lt_add_one p₀.fst))
      (set_pi_mem_nhds Set.finite_univ fun i _ ↦
        Icc_mem_nhds (sub_one_lt (p₀.snd i)) (lt_add_one (p₀.snd i)))
  exact ((continuousOn_mixedRadialTheta_compact K I S hSc hSne hS).continuousAt
    hnhds).continuousWithinAt

open Classical in
/-- Continuity of `mixedAngularAverage K I` on `(0, ∞)` ([Hecke1917Zeta, §3, pp. 86–87]). -/
theorem continuousOn_mixedAngularAverage (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ContinuousOn (mixedAngularAverage K I) (Set.Ioi 0) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := Set.mem_Ioi.mp ht₀
  let s : Set ℝ := Set.Icc (t₀ / 2) (t₀ + 1)
  let K₀ : Set ({w : InfinitePlace K // w ≠ w₀} → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 1
  let S : Set (ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ)) := s ×ˢ K₀
  have hSc : IsCompact S := isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hSne : S.Nonempty :=
    ⟨(t₀, 0), ⟨⟨(half_lt_self ht₀_pos).le, (lt_add_one t₀).le⟩,
      fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩⟩
  have hS : S ⊆ Set.Ioi 0 ×ˢ Set.univ := fun p hp ↦
    ⟨lt_of_lt_of_le (half_pos ht₀_pos) hp.left.left, Set.mem_univ _⟩
  have hcont : ContinuousOn (fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦
      mixedRadialTheta K I p.fst p.snd) S := (continuousOn_mixedRadialTheta K I).mono hS
  obtain ⟨pmax, _, hpmax⟩ := hSc.exists_isMaxOn hSne hcont.norm
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ p ∈ S, ‖mixedRadialTheta K I p.fst p.snd‖ ≤ M :=
    ⟨‖mixedRadialTheta K I pmax.fst pmax.snd‖, fun _ hp ↦ hpmax hp⟩
  have hfin : IsFiniteMeasure (volume.restrict (unitAngularParamSet K)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_unitAngularParamSet]; exact ENNReal.one_lt_top⟩
  have hsub : unitAngularParamSet K ⊆ K₀ := fun u hu i hi ↦ Set.Ico_subset_Icc_self (hu i hi)
  have h_eq : mixedAngularAverage K I =
      fun t ↦ ∫ u in unitAngularParamSet K, mixedRadialTheta K I t u := rfl
  have hcont_s : ContinuousOn (mixedAngularAverage K I) s := by
    rw [h_eq]
    refine MeasureTheory.continuousOn_of_dominated
      (F := fun t u ↦ mixedRadialTheta K I t u) (s := s)
      (μ := volume.restrict (unitAngularParamSet K)) (bound := fun _ ↦ M)
      (fun t _ ↦ (integrableOn_mixedRadialTheta K I t).aestronglyMeasurable)
      (fun t ht ↦ ae_restrict_of_forall_mem measurableSet_unitAngularParamSet fun u hu ↦
        hM (t, u) ⟨ht, hsub hu⟩)
      (integrable_const _) ?_
    refine ae_restrict_of_forall_mem measurableSet_unitAngularParamSet fun u hu ↦ ?_
    have htu : ContinuousOn (fun t : ℝ ↦ (t, u)) s :=
      continuousOn_id.prodMk continuousOn_const
    have hcomp : ContinuousOn
        ((fun p : ℝ × ({w : InfinitePlace K // w ≠ w₀} → ℝ) ↦
          mixedRadialTheta K I p.fst p.snd) ∘ fun t : ℝ ↦ (t, u)) s :=
      hcont.comp htu fun t ht ↦ ⟨ht, hsub hu⟩
    simpa only [Function.comp_def] using hcomp
  exact (hcont_s.continuousAt (Icc_mem_nhds (half_lt_self ht₀_pos)
    (lt_add_one t₀))).continuousWithinAt

/-- Local integrability of `mixedAngularAverage K I` on `(0, ∞)`
([Hecke1917Zeta, §3, pp. 86–87]). -/
theorem locallyIntegrableOn_mixedAngularAverage (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    LocallyIntegrableOn (mixedAngularAverage K I) (Set.Ioi 0) :=
  (continuousOn_mixedAngularAverage K I).locallyIntegrableOn measurableSet_Ioi

/-! ### Uniform super-polynomial decay at `∞` -/

open Classical in
private theorem mixedThetaShape_scale_eq (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {t : ℝ} (ht : 0 < t)
    (u : {w : InfinitePlace K // w ≠ w₀} → ℝ) :
    mixedThetaShape K I t u =
      ((t / mixedThetaCovolume K I) ^ (1 / (Module.finrank ℚ K : ℝ))) •
        expMapBasis (unitSlabCoordinates 0 u) := by
  have hcov := mixedThetaCovolume_pos K I
  rw [mixedThetaShape, expMapBasis_apply'', unitSlabCoordinates_apply_w₀,
    ← Real.log_div ht.ne' hcov.ne', div_eq_mul_one_div,
    ← Real.rpow_def_of_pos (div_pos ht hcov)]
  congr 2
  ext w
  by_cases hw : w = w₀
  · simp [hw, unitSlabCoordinates_apply_w₀]
  · simp [hw, unitSlabCoordinates_apply_ne _ _ ⟨w, hw⟩]

open Classical in
private theorem exists_pos_unitCube_thetaShape_bound :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ u ∈ Set.univ.pi (fun _ : {w : InfinitePlace K // w ≠ w₀} ↦
      Set.Icc (0 : ℝ) 1), ∀ w : InfinitePlace K, d₀ ≤ expMapBasis (unitSlabCoordinates 0 u) w := by
  let K₀ : Set ({w : InfinitePlace K // w ≠ w₀} → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 1
  have hcont : Continuous (fun u : {w : InfinitePlace K // w ≠ w₀} → ℝ ↦
      expMapBasis (unitSlabCoordinates (K := K) 0 u)) := by
    refine (continuous_expMapBasis K).comp (continuous_pi fun w ↦ ?_)
    by_cases hw : w = w₀
    · simpa [unitSlabCoordinates, unitRadialAngularEquiv, hw] using continuous_const
    · simpa [unitSlabCoordinates, unitRadialAngularEquiv, hw] using
        (continuous_apply (⟨w, hw⟩ : {w : InfinitePlace K // w ≠ w₀}))
  exact exists_min_on_compact K (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ _ hcont.continuousOn fun _ _ w ↦ expMapBasis_pos _ w

open Classical in
private theorem mixedRadialTheta_sub_one_uniform_exp_bound (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ c₁ C : ℝ, 0 < c₁ ∧ 0 ≤ C ∧ ∀ {t : ℝ}, 1 ≤ t →
      ∀ u ∈ unitAngularParamSet K,
        ‖mixedRadialTheta K I t u - 1‖ ≤
          C * Real.exp (-c₁ * t ^ (2 / (Module.finrank ℚ K : ℝ))) := by
  obtain ⟨d₀, hd₀, hd₀_le⟩ := exists_pos_unitCube_thetaShape_bound K
  have hcov := mixedThetaCovolume_pos K I
  let n : ℝ := (Module.finrank ℚ K : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Module.finrank_pos
  let a₀ : ℝ := d₀ ^ 2 / mixedThetaCovolume K I ^ (2 / n)
  let m : ℝ := ZLattice.minimum (traceIdealLattice K I)
  have hm : 0 < m := ZLattice.minimum_pos (traceIdealLattice_ne_bot K I)
  let c₁ : ℝ := Real.pi / 2 * a₀ * m ^ 2
  let c₂ : ℝ := Real.pi / 2 * a₀
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  let tail : {v : traceIdealLattice K I // v ≠ 0} → ℝ :=
    fun v ↦ Real.exp (-c₂ * ‖(v.val : euclidean.mixedSpace K)‖ ^ 2)
  have htail_sum : Summable tail :=
    ((summable_latticeGaussian (traceIdealLattice K I) hc₂).norm.subtype _).congr fun v ↦ by
      simp [tail, Complex.norm_exp, Complex.mul_re, ← Complex.ofReal_pow]
  refine ⟨c₁, ∑' v, tail v, hc₁, tsum_nonneg fun _ ↦ (Real.exp_pos _).le, fun {t} ht u hu ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let scale : ℝ := (t / mixedThetaCovolume K I) ^ (1 / n) * d₀
  have hshape_le (w : InfinitePlace K) : scale ≤ mixedThetaShape K I t u w := by
    rw [mixedThetaShape_scale_eq K I ht_pos u, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left
      (hd₀_le u (fun i hi ↦ Set.Ico_subset_Icc_self (hu i hi)) w)
      (Real.rpow_nonneg (div_pos ht_pos hcov).le _)
  have hterm (v : {v : traceIdealLattice K I // v ≠ 0}) :
      ‖Complex.exp (-(Real.pi : ℂ) * (‖traceRadialScale K (mixedThetaShape K I t u)
        (fun w ↦ ne_of_gt (mixedThetaShape_pos K I t u w))
        (v.val : euclidean.mixedSpace K)‖ : ℂ) ^ 2)‖ ≤
        Real.exp (-c₁ * t ^ (2 / n)) * tail v := by
    rw [Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    simp only [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, ← Complex.ofReal_pow, neg_zero, zero_mul, sub_zero]
    have hge := norm_sq_traceRadialScale_ge K (fun w ↦ ne_of_gt (mixedThetaShape_pos K I t u w))
      (by positivity) hshape_le (v.val : euclidean.mixedSpace K)
    have hsq : scale ^ 2 = a₀ * t ^ (2 / n) := by
      rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul (div_pos ht_pos hcov).le, one_div_mul_eq_div,
        Real.div_rpow ht_pos.le hcov.le]
      simp [a₀]; ring
    have hm_le : m ^ 2 ≤ ‖(v.val : euclidean.mixedSpace K)‖ ^ 2 :=
      (sq_le_sq₀ hm.le (norm_nonneg _)).mpr
        (ZLattice.minimum_le_norm v.val.property (Subtype.coe_ne_coe.mpr v.property))
    have ht_pow : 1 ≤ t ^ (2 / n) := Real.one_le_rpow ht (by positivity)
    dsimp only [c₁, c₂]
    nlinarith [Real.pi_pos, show 0 ≤ Real.pi / 2 * a₀ by positivity, hsq ▸ hge,
      mul_le_mul_of_nonneg_right hm_le (Real.rpow_nonneg ht_pos.le (2 / n)),
      mul_le_mul_of_nonneg_right ht_pow (sq_nonneg ‖(v.val : euclidean.mixedSpace K)‖)]
  have hnorm_sum := (htail_sum.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [mixedRadialTheta_sub_one_eq_tsum_ne_zero]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans
    ((hnorm_sum.tsum_le_tsum hterm (htail_sum.mul_left _)).trans_eq ?_)
  rw [tsum_mul_left, mul_comm]

open Classical in
/-- Uniform super-polynomial decay `mixedAngularAverage K I t - 1 = O(t ^ r)` as `t → +∞`
for every real `r` ([Hecke1917Zeta, §3, pp. 86–87]). -/
theorem mixedAngularAverage_sub_one_isBigO (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (r : ℝ) :
    (fun t ↦ mixedAngularAverage K I t - 1) =O[atTop] (fun t ↦ t ^ r) := by
  obtain ⟨c₁, C, hc₁, hC, hbound⟩ := mixedRadialTheta_sub_one_uniform_exp_bound K I
  have hn_pos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hexp_o : (fun t : ℝ ↦ Real.exp (-c₁ * t ^ (2 / (Module.finrank ℚ K : ℝ)))) =o[atTop]
      fun t : ℝ ↦ t ^ r := by
    have hbase := (isLittleO_exp_neg_mul_rpow_atTop hc₁
      (r * ((Module.finrank ℚ K : ℝ) / 2))).comp_tendsto
      (tendsto_rpow_atTop (div_pos two_pos hn_pos))
    refine hbase.congr' .rfl ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Function.comp_apply, ← Real.rpow_mul (by linarith)]
    congr 1
    field_simp [hn_pos.ne']
  have h1 : (fun t ↦ mixedAngularAverage K I t - 1) =O[atTop]
      fun t : ℝ ↦ C * Real.exp (-c₁ * t ^ (2 / (Module.finrank ℚ K : ℝ))) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [one_mul, Real.norm_of_nonneg (mul_nonneg hC (Real.exp_pos _).le),
      mixedAngularAverage_sub_one_eq]
    have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (μ := volume) (s := unitAngularParamSet K)
      (by rw [volume_unitAngularParamSet]; exact ENNReal.one_lt_top)
      (fun u hu ↦ hbound ht u hu)
    simpa only [Measure.real_def, volume_unitAngularParamSet, ENNReal.toReal_one, mul_one] using hle
  exact h1.trans (hexp_o.isBigO.const_mul_left C)

private example (r : ℝ) : (fun t ↦ mixedAngularAverage ℚ 1 t - 1) =O[atTop] (fun t ↦ t ^ r) :=
  mixedAngularAverage_sub_one_isBigO ℚ 1 r

end Cslib.ForMathlib.NumberTheory.DedekindZeta

end
