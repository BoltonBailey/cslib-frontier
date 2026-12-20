/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Uniform sphere measure, Gaussian polar decomposition, and spherical ring averaging

This file sets up the rotational-symmetry measure-theoretic infrastructure used in the continuous
Forster lower bound for intersections of halfspaces following [BunJuvekar2026].

For ambient dimension `d`, we define the uniform probability measure `sphereMeasure d` on the unit
sphere in `EuclideanSpace ℝ (Fin d)` as the pushforward of `stdGaussian` under radial
normalization `x ↦ ‖x‖⁻¹ • x`. Using Mathlib's `stdGaussian_map` and polar decomposition
`Measure.measurePreserving_homeomorphUnitSphereProd`, we establish:

* `O(d)`-invariance of `sphereMeasure d` (`sphereMeasure_map_linearIsometryEquiv`) and an explicit
  Householder reflection sending `e₀` to any unit vector (`exists_linearIsometryEquiv_e0`).
* Independence of direction and radius under `stdGaussian` (`integral_stdGaussian_normalize_norm`).
* For odd dimension `d = 2 K + 3`, exact disintegration of `sphereMeasure (2 K + 3)` along the
  first coordinate `s ∈ [-1, 1]` with Gegenbauer density `gegenbauerNormConst K * (1 - s²) ^ K`
  (`integral_sphereMeasure_disintegrate_e0`), where `0 < gegenbauerNormConst K ≤ K + 1`.
  The law `sphereMeasure_eq_map_latitudePoint` realizes this as a pushforward of independent
  `latitudeMeasure K` and `sphereMeasure (2 K + 2)` samples.
* Symmetry and marginal invariance of the spherical ring averaging operator `ringAvg s`
  (`ringStep_map_eq_sphereMeasure`, `integral_sphereMeasure_ringAvg_symm`).

## Main definitions

* `Cslib.Communication.SignRankIntersection.normalizeVec`: radial normalization `x ↦ ‖x‖⁻¹ • x`.
* `Cslib.Communication.SignRankIntersection.sphereMeasure`: uniform probability measure on the
  unit sphere in `EuclideanSpace ℝ (Fin d)`.
* `Cslib.Communication.SignRankIntersection.gegenbauerNormConst`: normalizing constant
  `(∫_{-1}^1 (1 - s²) ^ K ds)⁻¹`.
* `Cslib.Communication.SignRankIntersection.latitudeMeasure` and
  `Cslib.Communication.SignRankIntersection.latitudePoint`: first-coordinate Gegenbauer law and
  recombination map for odd dimension `2 K + 3`.
* `Cslib.Communication.SignRankIntersection.ringStep` and
  `Cslib.Communication.SignRankIntersection.ringAvg`: random step at inner product `s` and the
  corresponding spherical ring averaging operator `T_s`.

## References

* [M. Bun and M. Juvekar, *UPPᶜᶜ is Not Closed Under Intersection*][BunJuvekar2026].
-/

open MeasureTheory ProbabilityTheory Finset Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

public section

namespace Cslib.Communication.SignRankIntersection

/-- Radial normalization `x ↦ ‖x‖⁻¹ • x` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def normalizeVec {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  ‖x‖⁻¹ • x

/-- The uniform probability measure on the unit sphere in `EuclideanSpace ℝ (Fin d)`, defined as
the pushforward of the standard Gaussian measure under radial normalization. -/
noncomputable def sphereMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (stdGaussian (EuclideanSpace ℝ (Fin d))).map normalizeVec

theorem measurable_normalizeVec (d : ℕ) : Measurable (@normalizeVec d) :=
  continuous_norm.measurable.inv.smul measurable_id

instance isProbabilityMeasure_sphereMeasure (d : ℕ) : IsProbabilityMeasure (sphereMeasure d) :=
  ⟨by rw [sphereMeasure, Measure.map_apply (measurable_normalizeVec d) .univ, preimage_univ,
    measure_univ]⟩

theorem stdGaussian_singleton_zero_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he0 : e0 ≠ 0 := by
    rw [← norm_ne_zero_iff]
    simp [e0]
  simpa using (measure_mono (s := {0}) (t := {x | ⟪e0, x⟫ ∈ ({0} : Set ℝ)}) (by simp)).trans
    (stdGaussian_inner_mem_le he0 (measurableSet_singleton 0))

theorem ae_ne_zero_stdGaussian {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ x ∂stdGaussian (EuclideanSpace ℝ (Fin d)), x ≠ 0 := by
  simpa [ae_iff] using stdGaussian_singleton_zero_eq_zero hd

theorem ae_norm_eq_one_sphereMeasure {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ x ∂sphereMeasure d, ‖x‖ = 1 := by
  rw [sphereMeasure, ae_map_iff (measurable_normalizeVec d).aemeasurable
    (isClosed_eq continuous_norm continuous_const).measurableSet]
  filter_upwards [ae_ne_zero_stdGaussian hd] with x hx
  simp [normalizeVec, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- `sphereMeasure d` is invariant under every linear isometry equivalence (`O(d)`-invariance). -/
theorem sphereMeasure_map_linearIsometryEquiv {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (sphereMeasure d).map U = sphereMeasure d := by
  rw [sphereMeasure, Measure.map_map U.continuous.measurable (measurable_normalizeVec d),
    show ⇑U ∘ normalizeVec = normalizeVec ∘ ⇑U from
      funext fun x => by simp [normalizeVec, map_smul, U.norm_map],
    ← Measure.map_map (measurable_normalizeVec d) U.continuous.measurable, stdGaussian_map U]

/-- Explicit Householder reflection sending `e₀` to any unit vector `x`. -/
theorem exists_linearIsometryEquiv_e0 {d : ℕ} (hd : 1 ≤ d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ = 1) :
    ∃ U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      U (EuclideanSpace.single ⟨0, hd⟩ 1) = x := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  exact ⟨Submodule.reflection (ℝ ∙ (e0 - x))ᗮ, Submodule.reflection_sub (by simp [e0, hx])⟩

/-! ### Gaussian density and polar decomposition -/

theorem stdGaussian_eq_withDensity (d : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) =
      volume.withDensity (fun x : EuclideanSpace ℝ (Fin d) =>
        ENNReal.ofReal ((√(2 * π))⁻¹ ^ d * Real.exp (-‖x‖ ^ 2 / 2))) := by
  have hpi : ∀ n : ℕ, (Measure.pi fun _ : Fin n => gaussianReal 0 1) =
      volume.withDensity (fun x : Fin n → ℝ => ∏ i, gaussianPDF 0 1 (x i)) := by
    intro n
    induction n with
    | zero =>
      rw [show (fun x : Fin 0 → ℝ => ∏ i : Fin 0, gaussianPDF 0 1 (x i)) = 1 from
          funext fun _ => Finset.prod_empty, withDensity_one, Measure.pi_of_empty,
        show (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ => volume from rfl,
        Measure.pi_of_empty]
    | succ n ih =>
      let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
      rw [← (measurePreserving_piFinSuccAbove
            (fun _ : Fin (n + 1) => gaussianReal 0 1) 0).symm.map_eq,
        ih, gaussianReal_of_var_ne_zero 0 one_ne_zero,
        prod_withDensity (measurable_gaussianPDF 0 1)
          (Finset.measurable_prod _ fun _ _ => by fun_prop)]
      ext s hs
      rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
        withDensity_apply _ hs,
        ← (volume_preserving_piFinSuccAbove _ 0).symm.setLIntegral_comp_preimage_emb
          e.measurableEmbedding]
      exact setLIntegral_congr_fun (e.measurable hs) fun _ _ => by simp [Fin.prod_univ_succ]
  have hmp := PiLp.volume_preserving_toLp (Fin d)
  rw [← map_pi_eq_stdGaussian, hpi]
  ext s hs
  rw [Measure.map_apply hmp.measurable hs, withDensity_apply _ (hmp.measurable hs),
    withDensity_apply _ hs,
    ← hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
  refine setLIntegral_congr_fun (hmp.measurable hs) fun x _ => ?_
  simp only [gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
    EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity), prod_mul_distrib, prod_const,
    card_univ, Fintype.card_fin, ← Real.exp_sum, ← sum_div, ← sum_neg_distrib]

private theorem stdGaussian_polar_factor (m : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map (fun x => (‖x‖, normalizeVec x)) =
      ((stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map norm).prod (sphereMeasure (m + 1)) ∧
    ∃ c : ℝ≥0∞, (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map norm =
      c • (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun r => ENNReal.ofReal (r ^ m * Real.exp (-r ^ 2 / 2))) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  have : Nontrivial E := ⟨⟨EuclideanSpace.single 0 1, 0, fun h => by
    simpa using congr_fun (congr_arg WithLp.ofLp h) 0⟩⟩
  let ρ : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal ((√(2 * π))⁻¹ ^ (m + 1) * Real.exp (-r ^ 2 / 2))
  let μS : Measure (Metric.sphere (0 : E) 1) := (volume : Measure E).toSphere
  let μR : Measure (Set.Ioi (0 : ℝ)) := Measure.volumeIoiPow m
  let νR : Measure (Set.Ioi (0 : ℝ)) := μR.withDensity (fun r => ρ r.val)
  let φ : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ) → E :=
    Subtype.val ∘ (homeomorphUnitSphereProd E).symm
  have hφ_meas : Measurable φ :=
    measurable_subtypeVal.comp (homeomorphUnitSphereProd E).symm.continuous.measurable
  have hφ_norm (p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) : ‖φ p‖ = p.2.val := by
    simp [φ, homeomorphUnitSphereProd, norm_smul, abs_of_pos p.2.property.out]
  have hφ_dir (p : Metric.sphere (0 : E) 1 × Set.Ioi (0 : ℝ)) : normalizeVec (φ p) = p.1.val := by
    simp [φ, homeomorphUnitSphereProd, normalizeVec, norm_smul, abs_of_pos p.2.property.out,
      smul_smul, inv_mul_cancel₀ p.2.property.out.ne']
  have hφ_vol : (μS.prod μR).map φ = volume := by
    have hmp := (show Module.finrank ℝ E - 1 = m by simp [E]) ▸
      (volume : Measure E).measurePreserving_homeomorphUnitSphereProd
    have hsymm : (μS.prod μR).map (homeomorphUnitSphereProd E).symm = volume.comap Subtype.val :=
      (hmp.symm (homeomorphUnitSphereProd E).toMeasurableEquiv).map_eq
    rw [show φ = Subtype.val ∘ (homeomorphUnitSphereProd E).symm from rfl,
      ← Measure.map_map measurable_subtypeVal
        (homeomorphUnitSphereProd E).symm.continuous.measurable,
      hsymm, (MeasurableEmbedding.subtypeVal (measurableSet_singleton (0 : E)).compl).map_comap,
      Subtype.range_coe, restrict_compl_singleton]
  have hstd : stdGaussian E = (μS.prod νR).map φ := by
    rw [show μS.prod νR = (μS.prod μR).withDensity (fun p => ρ p.2.val) from
        prod_withDensity_right (by fun_prop), stdGaussian_eq_withDensity (m + 1)]
    ext s hs
    rw [withDensity_apply _ hs, Measure.map_apply hφ_meas hs, withDensity_apply _ (hφ_meas hs),
      ← hφ_vol, setLIntegral_map (f := fun x : E =>
        ENNReal.ofReal ((√(2 * π))⁻¹ ^ (m + 1) * Real.exp (-‖x‖ ^ 2 / 2))) hs (by fun_prop) hφ_meas]
    exact setLIntegral_congr_fun (hφ_meas hs) fun p _ => by simp [ρ, hφ_norm p]
  have hcS0 : μS Set.univ ≠ 0 :=
    mt Measure.measure_univ_eq_zero.mp (Measure.toSphere_ne_zero (μ := (volume : Measure E)))
  have hprod_one : μS Set.univ * νR Set.univ = 1 := by
    simpa [hstd, Measure.map_apply hφ_meas .univ, ← univ_prod_univ, Measure.prod_prod] using
      (measure_univ : (stdGaussian E) Set.univ = 1)
  have : IsFiniteMeasure νR := ⟨lt_top_iff_ne_top.mpr fun h => by simp [h, hcS0] at hprod_one⟩
  have hm : Measurable (fun x : E => (‖x‖, normalizeVec x)) :=
    continuous_norm.measurable.prodMk (measurable_normalizeVec (m + 1))
  have hjoint : (stdGaussian E).map (fun x => (‖x‖, normalizeVec x)) =
      (νR.map Subtype.val).prod (μS.map Subtype.val) := by
    rw [hstd, Measure.map_map hm hφ_meas,
      Measure.map_prod_map _ _ measurable_subtypeVal measurable_subtypeVal, ← Measure.prod_swap,
      Measure.map_map (hm.comp hφ_meas) measurable_swap]
    congr 1
    ext p <;> simp [hφ_norm, hφ_dir]
  have hrad : (stdGaussian E).map norm = μS Set.univ • νR.map Subtype.val := by
    have := congr_arg (Measure.map Prod.fst) hjoint
    rwa [Measure.map_map measurable_fst hm, Measure.map_fst_prod,
      Measure.map_apply measurable_subtypeVal .univ, Set.preimage_univ] at this
  have hsph : sphereMeasure (m + 1) = νR Set.univ • μS.map Subtype.val := by
    have := congr_arg (Measure.map Prod.snd) hjoint
    rwa [Measure.map_map measurable_snd hm, Measure.map_snd_prod,
      Measure.map_apply measurable_subtypeVal .univ, Set.preimage_univ] at this
  refine ⟨by rw [hjoint, hrad, hsph, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        hprod_one, one_smul],
      μS Set.univ * ENNReal.ofReal ((√(2 * π))⁻¹ ^ (m + 1)), ?_⟩
  rw [hrad]
  ext s hs
  have hmc := (MeasurableEmbedding.subtypeVal (measurableSet_Ioi (a := (0 : ℝ)))).map_comap
    (volume : Measure ℝ)
  rw [Subtype.range_coe] at hmc
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Measure.map_apply measurable_subtypeVal hs,
    withDensity_apply _ hs, ← hmc, setLIntegral_map hs (by fun_prop) measurable_subtypeVal,
    show νR = (volume.comap Subtype.val).withDensity
      (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.val ^ m) * ρ r.val) from
        (withDensity_mul _ (by fun_prop) (by fun_prop)).symm,
    withDensity_apply _ (measurable_subtypeVal hs), mul_assoc,
    ← lintegral_const_mul (ENNReal.ofReal ((√(2 * π))⁻¹ ^ (m + 1))) (by fun_prop)]
  congr 1
  refine setLIntegral_congr_fun (measurable_subtypeVal hs) fun r _ => ?_
  dsimp only [ρ]
  rw [← ENNReal.ofReal_mul (pow_nonneg r.property.out.le _), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Independence of direction `normalizeVec x` and radius `‖x‖` under `stdGaussian`. -/
theorem integral_stdGaussian_normalize_norm {d : ℕ} (hd : 1 ≤ d)
    {Ψ : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hΨ : Measurable Ψ)
    (hbd : ∃ B, ∀ p, |Ψ p| ≤ B) :
    ∫ x, Ψ (normalizeVec x, ‖x‖) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫ u, ∫ z, Ψ (u, ‖z‖) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) ∂sphereMeasure d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  obtain ⟨B, hB⟩ := hbd
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map (fun x => (normalizeVec x, ‖x‖)) =
      (sphereMeasure (m + 1)).prod ((stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map norm) := by
    rw [← Measure.prod_swap, ← (stdGaussian_polar_factor m).1,
      Measure.map_map measurable_swap
        (continuous_norm.measurable.prodMk (measurable_normalizeVec (m + 1)))]
    rfl
  rw [← integral_map
      ((measurable_normalizeVec (m + 1)).prodMk continuous_norm.measurable).aemeasurable
      hΨ.aestronglyMeasurable, hmap,
    integral_prod _ (Integrable.of_bound hΨ.aestronglyMeasurable B
      (.of_forall fun p => by simpa [Real.norm_eq_abs] using hB p))]
  exact integral_congr_ae (.of_forall fun u =>
    integral_map continuous_norm.measurable.aemeasurable
      (hΨ.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)

/-! ### Gegenbauer normalizing constant and radial density in odd dimension `2 K + 3` -/

/-- Normalizing constant `(∫_{-1}^1 (1 - s²) ^ K ds)⁻¹` for the Gegenbauer weight on `[-1, 1]`. -/
@[expose] noncomputable def gegenbauerNormConst (K : ℕ) : ℝ :=
  (∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ K)⁻¹

theorem integral_one_sub_sq_pow_ge (K : ℕ) :
    ((K : ℝ) + 1)⁻¹ ≤ ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) ^ K := by
  have hci (a b : ℝ) : IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) ^ K) volume a b :=
    (by fun_prop : Continuous fun s : ℝ => (1 - s ^ 2) ^ K).intervalIntegrable a b
  have hneg : 0 ≤ ∫ s in (-1 : ℝ)..0, (1 - s ^ 2) ^ K :=
    intervalIntegral.integral_nonneg (by norm_num) fun s hs =>
      pow_nonneg (by nlinarith [hs.1, hs.2]) K
  have hcomp : ∫ s in (0 : ℝ)..1, (1 - s) ^ K ≤ ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ K :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((by fun_prop : Continuous fun s : ℝ => (1 - s) ^ K).intervalIntegrable 0 1) (hci 0 1)
      fun s hs => pow_le_pow_left₀ (by linarith [hs.2]) (by nlinarith [hs.1, hs.2]) K
  have heval : ∫ s in (0 : ℝ)..1, (1 - s) ^ K = ((K : ℝ) + 1)⁻¹ := by
    have h1 := intervalIntegral.integral_comp_sub_left (fun t => t ^ K) (1 : ℝ) (a := 0) (b := 1)
    simpa [integral_pow] using h1
  linarith [intervalIntegral.integral_add_adjacent_intervals (hci (-1) 0) (hci 0 1)]

theorem gegenbauerNormConst_pos (K : ℕ) : 0 < gegenbauerNormConst K :=
  inv_pos.mpr (lt_of_lt_of_le (by positivity) (integral_one_sub_sq_pow_ge K))

theorem gegenbauerNormConst_le (K : ℕ) : gegenbauerNormConst K ≤ (K : ℝ) + 1 := by
  simpa [gegenbauerNormConst] using inv_anti₀ (by positivity) (integral_one_sub_sq_pow_ge K)

/-! ### Spherical ring step and averaging operator `ringAvg` -/

/-- Random step on the unit sphere at inner product `s` from `x`, using Gaussian seed `h`:
`ringStep s x h = s • x + √(1 - s²) • normalizeVec (h - ⟪h, x⟫ • x)`. -/
@[expose] noncomputable def ringStep {d : ℕ} (s : ℝ) (x h : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  let w := h - ⟪h, x⟫ • x
  s • x + √(1 - s ^ 2) • normalizeVec w

/-- Spherical ring averaging operator `T_s f(x) = 𝔼_{h ~ N(0, I)}[f(ringStep s x h)]`. -/
@[expose] noncomputable def ringAvg {d : ℕ} (s : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ h, f (ringStep s x h) ∂stdGaussian (EuclideanSpace ℝ (Fin d))

theorem measurable_ringStep {d : ℕ} :
    Measurable
      (fun ⟨s, x, h⟩ => ringStep s x h :
        ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  unfold ringStep normalizeVec
  fun_prop

theorem ringStep_linearIsometryEquiv {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℝ) (x h : EuclideanSpace ℝ (Fin d)) :
    ringStep s (U x) (U h) = U (ringStep s x h) := by
  simp only [ringStep, normalizeVec, U.inner_map_map, map_add, map_sub, map_smul]
  rw [show U h - ⟪h, x⟫ • U x = U (h - ⟪h, x⟫ • x) by simp, U.norm_map]

theorem ringAvg_comp_linearIsometryEquiv {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (s : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ringAvg s (f ∘ U) x = ringAvg s f (U x) := by
  simpa only [ringAvg, Function.comp_apply, ringStep_linearIsometryEquiv] using
    (⟨U.continuous.measurable, stdGaussian_map U⟩ :
      MeasurePreserving U (stdGaussian _) (stdGaussian _)).integral_comp
      U.toHomeomorph.measurableEmbedding (fun h => f (ringStep s (U x) h))

theorem ringStep_inner_left_ae {d : ℕ} (s : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) :
    ∀ᵐ h ∂stdGaussian (EuclideanSpace ℝ (Fin d)), ⟪x, ringStep s x h⟫ = s := by
  filter_upwards with h
  simp only [ringStep, normalizeVec, inner_add_right, inner_smul_right, inner_sub_right,
    real_inner_self_eq_norm_sq, hx, one_pow, mul_one, real_inner_comm h x, sub_self, mul_zero,
    add_zero]

theorem ringStep_norm_ae {d : ℕ} (hd : 2 ≤ d) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1) :
    ∀ᵐ h ∂stdGaussian (EuclideanSpace ℝ (Fin d)), ‖ringStep s x h‖ = 1 := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_e0 (by omega) hx
  let e1 : EuclideanSpace ℝ (Fin d) := U (EuclideanSpace.single ⟨1, hd⟩ 1)
  have he1_ne : e1 ≠ 0 := norm_ne_zero_iff.mp (by simp [e1])
  have he1_orth : ⟪e1, x⟫ = 0 := by
    rw [← hU, U.inner_map_map]
    simp [EuclideanSpace.inner_single_left]
  have hae : ∀ᵐ h ∂stdGaussian (EuclideanSpace ℝ (Fin d)), ⟪e1, h⟫ ≠ 0 := by
    rw [ae_iff]
    simpa using stdGaussian_inner_mem_le he1_ne (measurableSet_singleton 0)
  filter_upwards [hae] with h hh
  set w := h - ⟪h, x⟫ • x
  have hw_ne : w ≠ 0 := fun h0 => hh <| by
    simpa [w, inner_sub_right, inner_smul_right, he1_orth] using congr_arg (⟪e1, ·⟫) h0
  have hwx : ⟪x, normalizeVec w⟫ = 0 := by
    simp [normalizeVec, w, inner_smul_right, inner_sub_right, hx, real_inner_comm h x]
  have hsq : ‖ringStep s x h‖ ^ 2 = 1 := by
    have hwn : ‖normalizeVec w‖ = 1 := by
      simp [normalizeVec, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    simp only [ringStep]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hx, hwn,
      mul_one, mul_one, sq_abs, sq_abs, Real.sq_sqrt (by nlinarith [hs.1, hs.2]),
      inner_smul_left, inner_smul_right, hwx]
    ring
  nlinarith [norm_nonneg (ringStep s x h)]

/-! ### Exact disintegration in odd dimension `2 K + 3` -/

/-- The law of the first coordinate of `sphereMeasure (2 * K + 3)`, with Gegenbauer density
`gegenbauerNormConst K * (1 - s ^ 2) ^ K` on `(-1, 1]` (uniform on `(-1, 1]` when `K = 0`). -/
noncomputable def latitudeMeasure (K : ℕ) : Measure ℝ :=
  (volume.restrict (Ioc (-1 : ℝ) 1)).withDensity fun s =>
    ENNReal.ofReal (gegenbauerNormConst K * (1 - s ^ 2) ^ K)

theorem integral_latitudeMeasure (K : ℕ) (g : ℝ → ℝ) :
    ∫ s, g s ∂latitudeMeasure K =
      gegenbauerNormConst K * ∫ s in (-1 : ℝ)..1, g s * (1 - s ^ 2) ^ K := by
  rw [latitudeMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (gegenbauerNormConst_pos K).le
    (pow_nonneg (by nlinarith [hs.1, hs.2]) K)), smul_eq_mul]
  ring

instance isProbabilityMeasure_latitudeMeasure (K : ℕ) :
    IsProbabilityMeasure (latitudeMeasure K) := by
  refine isProbabilityMeasure_iff_real.mpr ?_
  have h := integral_latitudeMeasure K (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one, one_mul] at h
  rw [h, gegenbauerNormConst, inv_mul_cancel₀ (inv_pos.mp (gegenbauerNormConst_pos K)).ne']

/-- Build a point in `ℝ ^ (2 * K + 3)` with first coordinate `p.1` and equatorial component
`√(1 - p.1 ^ 2) • p.2`, lying on the unit sphere whenever `p.1 ∈ [-1, 1]` and `‖p.2‖ = 1`. -/
@[expose] noncomputable def latitudePoint (K : ℕ)
    (p : ℝ × EuclideanSpace ℝ (Fin (2 * K + 2))) : EuclideanSpace ℝ (Fin (2 * K + 3)) :=
  WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp (√(1 - p.1 ^ 2) • p.2)))

private noncomputable def coordCons {m : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp p.2))

private theorem gaussian_split (m : ℕ) :
    Measurable (@coordCons m) ∧
      (∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin m)), ‖coordCons (t, v)‖ ^ 2 = t ^ 2 + ‖v‖ ^ 2) ∧
      MeasurePreserving (@coordCons m)
        ((gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin m))))
        (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))) := by
  have hemb_meas : Measurable (@coordCons m) :=
    (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).measurable.comp <| measurable_pi_iff.mpr <|
      Fin.cases measurable_fst fun j =>
        (measurable_pi_apply j).comp
          ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm.measurable.comp measurable_snd)
  refine ⟨hemb_meas, fun t v => by
    simp [coordCons, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ], ⟨hemb_meas, ?_⟩⟩
  have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) 0).symm
  have h2 := (MeasurePreserving.id (gaussianReal 0 1)).prod
    (measurePreserving_toLp_pi_gaussianReal (Fin m))
  have h3 := measurePreserving_toLp_pi_gaussianReal (Fin (m + 1))
  rw [← h3.map_eq, ← h1.map_eq, ← h2.map_eq,
    Measure.map_map hemb_meas h2.measurable, Measure.map_map h3.measurable h1.measurable]
  congr 1
  ext ⟨t, v⟩ i
  refine Fin.cases ?_ ?_ i <;> simp [coordCons, Fin.insertNthEquiv]

theorem measurable_latitudePoint (K : ℕ) : Measurable (latitudePoint K) :=
  (gaussian_split (2 * K + 2)).1.comp (measurable_fst.prodMk
    ((Real.continuous_sqrt.measurable.comp
      (measurable_const.sub (measurable_fst.pow_const 2))).smul measurable_snd))

private theorem gaussian_latitude_law (K : ℕ) :
    ((gaussianReal 0 1).prod
        ((stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 2)))).map norm)).map
      (fun p : ℝ × ℝ => p.1 / √(p.1 ^ 2 + p.2 ^ 2)) = latitudeMeasure K := by
  let lat : ℝ × ℝ → ℝ := fun p => p.1 / √(p.1 ^ 2 + p.2 ^ 2)
  have hlat_meas : Measurable lat := by fun_prop
  obtain ⟨c, hrad⟩ := (stdGaussian_polar_factor (2 * K + 1)).2
  let k : ℝ × ℝ → ℝ≥0∞ := fun p =>
    gaussianPDF 0 1 p.1 * ENNReal.ofReal (p.2 ^ (2 * K + 1) * Real.exp (-p.2 ^ 2 / 2))
  let u : ℝ → ℝ≥0∞ := fun ρ =>
    ENNReal.ofReal ((√(2 * π))⁻¹ * ρ ^ (2 * K + 2) * Real.exp (-ρ ^ 2 / 2))
  let ν := (gaussianReal 0 1).prod ((stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 2)))).map norm)
  have hν : ν = c • (volume.restrict (Set.univ ×ˢ Ioi (0 : ℝ))).withDensity k := by
    dsimp only [ν]
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, hrad, Measure.prod_smul_right,
      prod_withDensity (measurable_gaussianPDF 0 1) (by fun_prop),
      show (volume : Measure ℝ).prod (volume.restrict (Ioi (0 : ℝ))) =
          (volume : Measure (ℝ × ℝ)).restrict (Set.univ ×ˢ Ioi (0 : ℝ)) by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]]
  let C : ℝ≥0∞ := c * ∫⁻ ρ in Ioi (0 : ℝ), u ρ
  let μ₀ : Measure ℝ :=
    (volume.restrict (Ioc (-1 : ℝ) 1)).withDensity fun s => ENNReal.ofReal ((1 - s ^ 2) ^ K)
  have hlaw : ν.map lat = C • μ₀ := by
    ext A hA
    let g : ℝ × ℝ → ℝ≥0∞ := (lat ⁻¹' A ∩ (Set.univ ×ˢ Ioi (0 : ℝ))).indicator k
    let S : Set ℝ := Ioo 0 π ∩ Real.cos ⁻¹' A
    let v : ℝ → ℝ≥0∞ := S.indicator fun θ =>
      ENNReal.ofReal |-(Real.sin θ)| * ENNReal.ofReal ((1 - Real.cos θ ^ 2) ^ K)
    have hS_meas : MeasurableSet S := measurableSet_Ioo.inter (Real.continuous_cos.measurable hA)
    have hcongr : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
        ENNReal.ofReal p.1 • g (polarCoord.symm p) = u p.1 * v p.2 := by
      rintro ⟨ρ, θ⟩ ⟨hρ : (0 : ℝ) < ρ, hθ⟩
      have hsq : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
        linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ
      have hsin_iff : 0 < ρ * Real.sin θ ↔ θ ∈ Ioo 0 π := by
        rw [mul_pos_iff_of_pos_left hρ]
        exact ⟨fun hs => ⟨by_contra fun h => by
          linarith [Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.2 (not_lt.1 h))
            (by linarith [hθ.1]), Real.sin_neg θ], hθ.2⟩,
          fun h => Real.sin_pos_of_pos_of_lt_pi h.1 h.2⟩
      have hmem_iff : polarCoord.symm (ρ, θ) ∈ lat ⁻¹' A ∩ (Set.univ ×ˢ Ioi (0 : ℝ)) ↔ θ ∈ S := by
        simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
          Set.mem_Ioi, polarCoord_symm_apply, lat, hsq, Real.sqrt_sq hρ.le,
          mul_div_cancel_left₀ _ hρ.ne', hsin_iff, and_comm]
      by_cases h : θ ∈ S
      · have hsp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h.1.1 h.1.2
        dsimp only [g, v, u]
        rw [Set.indicator_of_mem (hmem_iff.2 h), Set.indicator_of_mem h]
        simp only [k, gaussianPDF, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero,
          polarCoord_symm_apply, smul_eq_mul, abs_neg, abs_of_pos hsp]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hρ.le,
          ← ENNReal.ofReal_mul hsp.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [mul_pow ρ (Real.sin θ), pow_succ (Real.sin θ), pow_mul, Real.sin_sq]
        have hexp : Real.exp (-(ρ * Real.cos θ) ^ 2 / 2) * Real.exp (-(ρ * Real.sin θ) ^ 2 / 2) =
            Real.exp (-ρ ^ 2 / 2) := by
          rw [← Real.exp_add]
          exact congrArg Real.exp (by linear_combination -hsq / 2)
        linear_combination
          ((√(2 * π))⁻¹ * ρ ^ (2 * K + 2) * Real.sin θ * (1 - Real.cos θ ^ 2) ^ K) * hexp
      · dsimp only [g, v]
        rw [Set.indicator_of_notMem (mt hmem_iff.1 h), Set.indicator_of_notMem h,
          smul_zero, mul_zero]
    rw [Measure.map_apply hlat_meas hA, hν, smul_apply, smul_eq_mul,
      withDensity_apply _ (hlat_meas hA), Measure.restrict_restrict (hlat_meas hA),
      ← lintegral_indicator ((hlat_meas hA).inter (MeasurableSet.univ.prod measurableSet_Ioi)),
      ← lintegral_comp_polarCoord_symm g, polarCoord_target,
      setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
      Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_mul (by fun_prop : Measurable u).aemeasurable
        (Measurable.indicator (by fun_prop) hS_meas).aemeasurable,
      smul_apply, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [lintegral_indicator hS_meas, Measure.restrict_restrict hS_meas,
      Set.inter_eq_self_of_subset_left
        (Set.inter_subset_left.trans (Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl)),
      ← lintegral_image_eq_lintegral_abs_deriv_mul (g := fun s => ENNReal.ofReal ((1 - s ^ 2) ^ K))
        hS_meas (fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt)
        (Real.cosPartialHomeomorph.injOn.mono Set.inter_subset_left),
      Set.image_inter_preimage,
      show Real.cos '' Set.Ioo 0 π = Set.Ioo (-1 : ℝ) 1 from
        Real.cosPartialHomeomorph.image_source_eq_target,
      Set.inter_comm, ← Measure.restrict_restrict hA, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      withDensity_apply _ hA]
  have hlat_smul : latitudeMeasure K = ENNReal.ofReal (gegenbauerNormConst K) • μ₀ := by
    rw [latitudeMeasure, ← withDensity_smul _ (by fun_prop)]
    exact congrArg _ (funext fun _ => ENNReal.ofReal_mul (gegenbauerNormConst_pos K).le)
  have h1 : ENNReal.ofReal (gegenbauerNormConst K) * μ₀ Set.univ = 1 := by
    simpa [hlat_smul] using (measure_univ : latitudeMeasure K Set.univ = 1)
  have h2 : C * μ₀ Set.univ = 1 := by
    simpa [Measure.map_apply hlat_meas .univ] using congr_arg (· Set.univ) hlaw.symm
  rw [hlaw, (ENNReal.mul_left_inj (fun h => by simp [h] at h1) (fun h => by
      simp [h, (ENNReal.ofReal_pos.2 (gegenbauerNormConst_pos K)).ne'] at h1)).mp
    (h2.trans h1.symm), ← hlat_smul]

/-- The normalized Gaussian in odd dimension `2 * K + 3` is the pushforward of the product of
`latitudeMeasure K` and `sphereMeasure (2 * K + 2)` under `latitudePoint K`. -/
theorem sphereMeasure_eq_map_latitudePoint (K : ℕ) :
    sphereMeasure (2 * K + 3) =
      ((latitudeMeasure K).prod (sphereMeasure (2 * K + 2))).map (latitudePoint K) := by
  let m := 2 * K + 2
  let lat : ℝ × ℝ → ℝ := fun p => p.1 / √(p.1 ^ 2 + p.2 ^ 2)
  have hlat_meas : Measurable lat := by fun_prop
  have ⟨hemb_meas, hemb_norm_sq, hmp_split⟩ := gaussian_split m
  have hae : (normalizeVec ∘ @coordCons m) =ᵐ[
      (gaussianReal 0 1).prod (stdGaussian (EuclideanSpace ℝ (Fin m)))]
      (fun p => latitudePoint K (lat (p.1, ‖p.2‖), normalizeVec p.2)) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
        (ae_ne_zero_stdGaussian (d := m) (by omega))] with ⟨t, z⟩ hz
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hden : 0 < t ^ 2 + ‖z‖ ^ 2 := by positivity
    have htot : ‖coordCons (t, z)‖ = √(t ^ 2 + ‖z‖ ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), hemb_norm_sq]
    have hrad : √(1 - (t / √(t ^ 2 + ‖z‖ ^ 2)) ^ 2) = ‖z‖ / √(t ^ 2 + ‖z‖ ^ 2) := by
      rw [div_pow, Real.sq_sqrt hden.le, one_sub_div hden.ne', add_sub_cancel_left,
        Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hnorm_pos.le]
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, normalizeVec, htot]
      simp [coordCons, latitudePoint, lat, div_eq_inv_mul]
    · simp only [Function.comp_apply, normalizeVec, htot]
      simp only [coordCons, latitudePoint, lat, hrad, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, Fin.cons_succ]
      field_simp [hnorm_pos.ne']
  let f := latitudePoint K ∘ Prod.map lat id ∘ MeasurableEquiv.prodAssoc.symm
  have hf : Measurable f :=
    (measurable_latitudePoint K).comp
      ((hlat_meas.prodMap measurable_id).comp MeasurableEquiv.prodAssoc.symm.measurable)
  have hm : Measurable (fun z : EuclideanSpace ℝ (Fin m) => (‖z‖, normalizeVec z)) :=
    continuous_norm.measurable.prodMk (measurable_normalizeVec m)
  rw [sphereMeasure, ← hmp_split.map_eq,
    Measure.map_map (measurable_normalizeVec (2 * K + 3)) hemb_meas, Measure.map_congr hae,
    show (fun p : ℝ × EuclideanSpace ℝ (Fin m) =>
        latitudePoint K (lat (p.1, ‖p.2‖), normalizeVec p.2)) =
      f ∘ Prod.map id (fun z => (‖z‖, normalizeVec z)) from rfl,
    ← Measure.map_map hf (measurable_id.prodMap hm),
    ← Measure.map_prod_map _ _ measurable_id hm,
    Measure.map_id, (stdGaussian_polar_factor (2 * K + 1)).1, ← Measure.prodAssoc_prod,
    Measure.map_map hf MeasurableEquiv.prodAssoc.measurable,
    show f ∘ MeasurableEquiv.prodAssoc = latitudePoint K ∘ Prod.map lat id from
      funext fun ⟨⟨_, _⟩, _⟩ => rfl,
    ← Measure.map_map (measurable_latitudePoint K) (hlat_meas.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hlat_meas measurable_id, Measure.map_id, gaussian_latitude_law K]

/-- Exact disintegration of `sphereMeasure (2 K + 3)` along coordinate `0` (`s ∈ [-1, 1]`):
`∫ y, Φ y ∂sphereMeasure (2 K + 3) = c_K ∫_{-1}^1 (ringAvg s Φ e₀) (1 - s²) ^ K ds`. -/
theorem integral_sphereMeasure_disintegrate_e0 (K : ℕ)
    {Φ : EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ} (hΦ : Measurable Φ)
    (hbd : ∃ B, ∀ y, |Φ y| ≤ B) :
    ∫ y, Φ y ∂sphereMeasure (2 * K + 3) =
      gegenbauerNormConst K *
        ∫ s in (-1 : ℝ)..1,
          ringAvg s Φ (EuclideanSpace.single 0 1) * (1 - s ^ 2) ^ K := by
  obtain ⟨B, hB⟩ := hbd
  rw [sphereMeasure_eq_map_latitudePoint K,
    integral_map (measurable_latitudePoint K).aemeasurable hΦ.aestronglyMeasurable,
    integral_prod (fun p => Φ (latitudePoint K p))
      (Integrable.of_bound (hΦ.comp (measurable_latitudePoint K)).aestronglyMeasurable
        B (.of_forall fun p => by simpa [Real.norm_eq_abs] using hB _)),
    integral_latitudeMeasure]
  let m := 2 * K + 2
  have ⟨_, hemb_norm_sq, hmp_split⟩ := gaussian_split m
  let e0 : EuclideanSpace ℝ (Fin (2 * K + 3)) := EuclideanSpace.single 0 1
  congr 1
  refine intervalIntegral.integral_congr fun s _ => congrArg (· * _) ?_
  symm
  have hstep (p : ℝ × EuclideanSpace ℝ (Fin m)) :
      ringStep s e0 (coordCons p) = latitudePoint K (s, normalizeVec p.2) := by
    have hsub : coordCons p - ⟪coordCons p, e0⟫ • e0 = coordCons (0, p.2) := by
      ext i
      refine Fin.cases ?_ ?_ i <;> simp [coordCons, e0, EuclideanSpace.inner_single_right]
    have hnorm0 : ‖coordCons (0, p.2)‖ = ‖p.2‖ := by
      nlinarith [hemb_norm_sq 0 p.2, norm_nonneg (coordCons (0, p.2)), norm_nonneg p.2]
    simp only [ringStep, hsub, normalizeVec, hnorm0]
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [coordCons, latitudePoint, e0]
  rw [ringAvg, sphereMeasure, ← hmp_split.map_eq,
    integral_map (f := fun h => Φ (ringStep s e0 h)) hmp_split.measurable.aemeasurable
      (hΦ.comp (measurable_ringStep.comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id)))).aestronglyMeasurable,
    integral_map (f := fun u => Φ (latitudePoint K (s, u))) (measurable_normalizeVec m).aemeasurable
      (hΦ.comp ((measurable_latitudePoint K).comp
        (measurable_const.prodMk measurable_id))).aestronglyMeasurable]
  simp_rw [hstep]
  simpa using integral_fun_snd (μ := gaussianReal 0 1)
    (ν := stdGaussian (EuclideanSpace ℝ (Fin m)))
    (fun v => Φ (latitudePoint K (s, normalizeVec v)))

/-- Two-variable disintegration of `sphereMeasure (2 K + 3) × sphereMeasure (2 K + 3)` into the
inner product `s = ⟪x, y⟫` with density `gegenbauerNormConst K * (1 - s²) ^ K`. -/
theorem integral_sphereMeasure_prod_disintegrate (K : ℕ)
    {Ψ : EuclideanSpace ℝ (Fin (2 * K + 3)) × EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ}
    (hΨ : Measurable Ψ) (hbd : ∃ B, ∀ p, |Ψ p| ≤ B) :
    ∫ x, ∫ y, Ψ (x, y) ∂sphereMeasure (2 * K + 3) ∂sphereMeasure (2 * K + 3) =
      gegenbauerNormConst K *
        ∫ s in (-1 : ℝ)..1,
          (∫ x, ∫ h, Ψ (x, ringStep s x h) ∂stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 3)))
            ∂sphereMeasure (2 * K + 3)) * (1 - s ^ 2) ^ K := by
  obtain ⟨B, hB⟩ := hbd
  let d := 2 * K + 3
  let E := EuclideanSpace ℝ (Fin d)
  rw [integral_congr_ae (μ := sphereMeasure d)
      (g := fun x => gegenbauerNormConst K *
        ∫ s in (-1 : ℝ)..1, ringAvg s (fun y => Ψ (x, y)) x * (1 - s ^ 2) ^ K) ?_,
    integral_const_mul]
  swap
  · filter_upwards [ae_norm_eq_one_sphereMeasure (d := d) (by omega)] with x hx
    obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_e0 (d := d) (by omega) hx
    rw [← sphereMeasure_map_linearIsometryEquiv U,
      integral_map (f := fun y => Ψ (x, y)) U.continuous.measurable.aemeasurable
        (hΨ.comp (by fun_prop)).aestronglyMeasurable,
      integral_sphereMeasure_disintegrate_e0 K (Φ := fun y => Ψ (x, U y))
        (hΨ.comp (by fun_prop)) ⟨B, fun _ => hB _⟩]
    congr 1
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hU0 : U (EuclideanSpace.single 0 1) = x := hU
    simpa only [Function.comp_def, hU0] using congrArg (· * (1 - s ^ 2) ^ K)
      (ringAvg_comp_linearIsometryEquiv U s (fun y => Ψ (x, y)) (EuclideanSpace.single 0 1))
  congr 1
  simp_rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hint_xs : Integrable (fun p : E × ℝ =>
      ringAvg p.2 (fun y => Ψ (p.1, y)) p.1 * (1 - p.2 ^ 2) ^ K)
      ((sphereMeasure d).prod (volume.restrict (Set.Ioc (-1) 1))) := by
    have hm1 : Measurable (fun q : (E × ℝ) × E => Ψ (q.1.1, ringStep q.1.2 q.1.1 q.2)) :=
      hΨ.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_ringStep.comp ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
    refine (integrable_const B).mono'
      (hm1.stronglyMeasurable.integral_prod_right.measurable.mul (by fun_prop)).aestronglyMeasurable
      ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp
    have h0 : 0 ≤ 1 - p.2 ^ 2 := by nlinarith [hp.1, hp.2]
    have hr : ‖ringAvg p.2 (fun y => Ψ (p.1, y)) p.1‖ ≤ B := by
      simpa [ringAvg] using norm_integral_le_of_norm_le_const (μ := stdGaussian E)
        (f := fun h => Ψ (p.1, ringStep p.2 p.1 h)) (C := B)
        (.of_forall fun _ => by simpa [Real.norm_eq_abs] using hB _)
    rw [norm_mul, norm_pow, Real.norm_of_nonneg h0]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h0 (by nlinarith))).trans hr
  rw [integral_integral_swap hint_xs]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ _ => integral_mul_const _ _

/-- Symmetry of `(x, ringStep s x h)` under `sphereMeasure (2 K + 3) × stdGaussian`: the joint
law of `(x, ringStep s x h)` equals the joint law of `(ringStep s x h, x)` for all `s ∈ [-1, 1]`. -/
theorem ringStep_joint_symm (K : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ((sphereMeasure (2 * K + 3)).prod (stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 3))))).map
        (fun p => (p.1, ringStep s p.1 p.2)) =
      ((sphereMeasure (2 * K + 3)).prod (stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 3))))).map
        (fun p => (ringStep s p.1 p.2, p.1)) := by
  let d := 2 * K + 3
  let E := EuclideanSpace ℝ (Fin d)
  let μ := sphereMeasure d
  let γ := stdGaussian E
  have hstep (t : ℝ) : Measurable (fun p : E × E => ringStep t p.1 p.2) :=
    measurable_ringStep.comp (measurable_const.prodMk measurable_id)
  have hmp1 : Measurable (fun p : E × E => (p.1, ringStep s p.1 p.2)) :=
    measurable_fst.prodMk (hstep s)
  have hmp2 : Measurable (fun p : E × E => (ringStep s p.1 p.2, p.1)) :=
    (hstep s).prodMk measurable_fst
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  let D : E × E → ℝ := fun q => F q - F q.swap
  have hD_cont : Continuous D := F.continuous.sub (F.continuous.comp continuous_swap)
  have hD_bd : ∀ q, ‖D q‖ ≤ 2 * ‖F‖ := fun q =>
    (norm_sub_le (F q) (F q.swap)).trans
      (by linarith [F.norm_coe_le_norm q, F.norm_coe_le_norm q.swap])
  let M : ℝ → ℝ := fun t => ∫ p, D (p.1, ringStep t p.1 p.2) ∂(μ.prod γ)
  have hM_eq (t : ℝ) : M t = ∫ x, ∫ h, D (x, ringStep t x h) ∂γ ∂μ :=
    integral_prod _ (Integrable.of_bound
      (hD_cont.measurable.comp (measurable_fst.prodMk (hstep t))).aestronglyMeasurable
      (2 * ‖F‖) (.of_forall fun _ => hD_bd _))
  have hM_cont : Continuous M :=
    continuous_of_dominated (bound := fun _ => 2 * ‖F‖)
      (fun t => (hD_cont.measurable.comp (measurable_fst.prodMk (hstep t))).aestronglyMeasurable)
      (fun _ => .of_forall fun _ => hD_bd _) (integrable_const _)
      (.of_forall fun _ => hD_cont.comp (continuous_const.prodMk
        ((continuous_id.smul continuous_const).add
          ((Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).smul
            continuous_const))))
  have hΨ_meas : Measurable fun q : E × E => M ⟪q.1, q.2⟫ * D q :=
    (hM_cont.measurable.comp continuous_inner.measurable).mul hD_cont.measurable
  have hΨ_bd : ∀ q : E × E, |M ⟪q.1, q.2⟫ * D q| ≤ 2 * ‖F‖ * (2 * ‖F‖) := fun q => by
    rw [abs_mul]
    refine mul_le_mul ?_ (by simpa [Real.norm_eq_abs] using hD_bd q) (abs_nonneg _) (by positivity)
    simpa [M, Real.norm_eq_abs] using
      norm_integral_le_of_norm_le_const (μ := μ.prod γ)
        (f := fun p : E × E => D (p.1, ringStep ⟪q.1, q.2⟫ p.1 p.2)) (C := 2 * ‖F‖)
        (.of_forall fun _ => hD_bd _)
  have hdis := integral_sphereMeasure_prod_disintegrate K hΨ_meas ⟨_, hΨ_bd⟩
  have hlhs : ∫ x, ∫ y, M ⟪x, y⟫ * D (x, y) ∂μ ∂μ = 0 := by
    suffices ∫ x, ∫ y, M ⟪x, y⟫ * D (x, y) ∂μ ∂μ = -(∫ x, ∫ y, M ⟪x, y⟫ * D (x, y) ∂μ ∂μ) by
      linarith
    nth_rw 1 [integral_integral_swap (Integrable.of_bound hΨ_meas.aestronglyMeasurable _
      (.of_forall fun q => by simpa only [Function.uncurry, Real.norm_eq_abs] using hΨ_bd q))]
    simp_rw [← integral_neg]
    exact integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun y => by
      simp only [D, Prod.swap_prod_mk, real_inner_comm x y]
      ring))
  have hrhs : ∫ t in (-1 : ℝ)..1,
      (∫ x, ∫ h, M ⟪x, ringStep t x h⟫ * D (x, ringStep t x h) ∂γ ∂μ) * (1 - t ^ 2) ^ K =
      ∫ t in (-1 : ℝ)..1, M t ^ 2 * (1 - t ^ 2) ^ K := by
    refine intervalIntegral.integral_congr fun t _ => congrArg (· * _) ?_
    rw [sq]
    nth_rw 2 [hM_eq t]
    simp_rw [← integral_const_mul]
    exact integral_congr_ae <| (ae_norm_eq_one_sphereMeasure (d := d) (by omega)).mono fun x hx =>
      integral_congr_ae <| (ringStep_inner_left_ae t hx).mono fun _ hh => by simp only [hh]
  have hMs : M s = 0 := by
    rw [hlhs, hrhs] at hdis
    have hzero : ∫ t in (-1 : ℝ)..1, M t ^ 2 * (1 - t ^ 2) ^ K = 0 :=
      mul_left_cancel₀ (gegenbauerNormConst_pos K).ne' (by simpa using hdis.symm)
    refine Measure.eqOn_Icc_of_ae_eq volume (by norm_num) ?_ hM_cont.continuousOn
      continuousOn_const hs
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    by_contra hne
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (g := fun u : ℝ => M u ^ 2 * (1 - u ^ 2) ^ K) (by norm_num : (-1 : ℝ) < 1) continuousOn_const
      ((hM_cont.pow 2).mul (by fun_prop : Continuous fun u : ℝ => (1 - u ^ 2) ^ K)).continuousOn
      (fun u hu => mul_nonneg (sq_nonneg _) (pow_nonneg (by nlinarith [hu.1, hu.2]) K))
      ⟨t, Ioo_subset_Icc_self ht, mul_pos (sq_pos_of_ne_zero hne)
        (pow_pos (by nlinarith [ht.1, ht.2]) K)⟩
    simp [hzero] at hlt
  rw [integral_map hmp1.aemeasurable F.continuous.aestronglyMeasurable,
    integral_map hmp2.aemeasurable F.continuous.aestronglyMeasurable]
  have hint (φ : E × E → E × E) (hφ : Measurable φ) : Integrable (fun p => F (φ p)) (μ.prod γ) :=
    Integrable.of_bound (F.continuous.measurable.comp hφ).aestronglyMeasurable ‖F‖
      (.of_forall fun _ => F.norm_coe_le_norm _)
  have hsub := integral_sub (hint _ hmp1) (hint _ hmp2)
  dsimp only [M, D, Prod.swap_prod_mk] at hMs
  linarith

/-- Marginal invariance of `ringStep`: for `x ~ sphereMeasure (2 K + 3)` and independent
`h ~ stdGaussian`, `ringStep s x h` has distribution `sphereMeasure (2 K + 3)`. -/
theorem ringStep_map_eq_sphereMeasure (K : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ((sphereMeasure (2 * K + 3)).prod (stdGaussian (EuclideanSpace ℝ (Fin (2 * K + 3))))).map
        (fun p => ringStep s p.1 p.2) =
      sphereMeasure (2 * K + 3) := by
  have hstep : Measurable (fun p : EuclideanSpace ℝ (Fin (2 * K + 3)) ×
      EuclideanSpace ℝ (Fin (2 * K + 3)) => ringStep s p.1 p.2) :=
    measurable_ringStep.comp (measurable_const.prodMk measurable_id)
  have hsym := congr_arg (Measure.map Prod.fst) (ringStep_joint_symm K hs)
  rw [Measure.map_map measurable_fst (measurable_fst.prodMk hstep),
    Measure.map_map measurable_fst (hstep.prodMk measurable_fst)] at hsym
  exact hsym.symm.trans (by
    change ((sphereMeasure (2 * K + 3)).prod _).map Prod.fst = _
    rw [Measure.map_fst_prod, measure_univ, one_smul])

/-- Self-adjointness of `ringAvg s` on bounded measurable functions. -/
theorem integral_sphereMeasure_ringAvg_symm (K : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    {f g : EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    ∫ x, f x * ringAvg s g x ∂sphereMeasure (2 * K + 3) =
      ∫ x, ringAvg s f x * g x ∂sphereMeasure (2 * K + 3) := by
  rcases hfb, hgb with ⟨⟨Cf, hCf⟩, ⟨Cg, hCg⟩⟩
  let E := EuclideanSpace ℝ (Fin (2 * K + 3))
  have hstep : Measurable (fun p : E × E => ringStep s p.1 p.2) :=
    measurable_ringStep.comp (measurable_const.prodMk measurable_id)
  have hfg : Measurable fun q : E × E => f q.1 * g q.2 :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  have heq := congr_arg (fun ν => ∫ q : E × E, f q.1 * g q.2 ∂ν) (ringStep_joint_symm K hs)
  rw [integral_map (f := fun q : E × E => f q.1 * g q.2) (measurable_fst.prodMk hstep).aemeasurable
      hfg.aestronglyMeasurable,
    integral_map (f := fun q : E × E => f q.1 * g q.2) (hstep.prodMk measurable_fst).aemeasurable
      hfg.aestronglyMeasurable] at heq
  have hint (φ : E × E → E × E) (hφ : Measurable φ) :
      Integrable (fun p => f (φ p).1 * g (φ p).2)
        ((sphereMeasure (2 * K + 3)).prod (stdGaussian E)) :=
    Integrable.of_bound (hfg.comp hφ).aestronglyMeasurable (Cf * Cg) (.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hCf _) (hCg _) (abs_nonneg _) ((abs_nonneg _).trans (hCf 0)))
  rw [integral_prod _ (hint _ (measurable_fst.prodMk hstep)),
    integral_prod _ (hint _ (hstep.prodMk measurable_fst))] at heq
  simpa only [ringAvg, integral_const_mul, integral_mul_const] using heq

/-- Marginal integral invariance of `ringAvg s` on bounded measurable functions. -/
theorem integral_sphereMeasure_ringAvg (K : ℕ) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1)
    {f : EuclideanSpace ℝ (Fin (2 * K + 3)) → ℝ} (hf : Measurable f)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) :
    ∫ x, ringAvg s f x ∂sphereMeasure (2 * K + 3) = ∫ x, f x ∂sphereMeasure (2 * K + 3) := by
  simpa [ringAvg, integral_const] using
    integral_sphereMeasure_ringAvg_symm K hs (f := fun _ => (1 : ℝ)) (g := f)
      measurable_const hf ⟨1, fun _ => by norm_num⟩ hfb

end Cslib.Communication.SignRankIntersection
