/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/MeasureTheory/Integral/IntervalIntegral/`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrating and differentiating a primitive

This file proves three facts about the primitive `v ↦ ∫ z in 0..v, g z`.

* **Measurability in a parameter.** If `G` is jointly measurable and `c`, `d` are measurable, then
  `a ↦ ∫ z in c a..d a, G a z` is measurable.
* **Tail formula.** For a finite measure `μ` concentrated on `[0, h]`,
  `∫ v, (∫ z in 0..v, g z) ∂μ = ∫ z in (0, h], μ([z, ∞)) · g z`.
  The proof swaps the order of integration over the triangle `0 < z ≤ v`. With `g = 1` this is the
  layer-cake formula `E[v] = ∫ P(v ≥ z) dz` on `[0, h]`. Mathlib's layer-cake theorem
  `MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul` is the nonnegative `lintegral` relative.
  Here `g` is a signed integrable function and the integrals are Bochner integrals.
* **Fundamental theorem of calculus on `[0, ∞)`.** If `u` is continuous on `[0, ∞)`, then
  `t ↦ ∫ z in 0..t, u z` has derivative `u x` within `[0, ∞)` at every `x ≥ 0`.

## Main results

* `MeasureTheory.measurable_intervalIntegral`: measurability of parametric interval integrals.
* `MeasureTheory.integral_intervalIntegral_eq_integral_measureReal_Ici_mul`: the tail formula.
* `MeasureTheory.hasDerivWithinAt_integral_Ici_of_continuousOn`: FTC on `[0, ∞)` for a continuous
  integrand.
-/

open Set

public section

namespace MeasureTheory

/-- A parametric interval integral `a ↦ ∫ z in c a..d a, G a z` is measurable when `G` is jointly
measurable and the endpoints are measurable. -/
theorem measurable_intervalIntegral {α : Type*} [MeasurableSpace α] {G : α → ℝ → ℝ}
    (hG : Measurable (Function.uncurry G)) {c d : α → ℝ} (hc : Measurable c)
    (hd : Measurable d) :
    Measurable fun a => ∫ z in c a..d a, G a z := by
  have key {c d : α → ℝ} (hc : Measurable c) (hd : Measurable d) :
      Measurable fun a => ∫ z in Ioc (c a) (d a), G a z := by
    have hm : StronglyMeasurable (Function.uncurry fun a z =>
        {p : α × ℝ | c p.1 < p.2 ∧ p.2 ≤ d p.1}.indicator (Function.uncurry G) (a, z)) :=
      (hG.indicator ((measurableSet_lt (hc.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hd.comp measurable_fst)))).stronglyMeasurable
    convert (hm.integral_prod_right (ν := volume)).measurable using 1
    funext a
    rw [← integral_indicator measurableSet_Ioc]; rfl
  exact (key hc hd).sub (key hd hc)

/-- **Tail formula for a primitive.** If the finite measure `μ` is concentrated on `[0, h]` and `g`
is measurable and integrable on `(0, h]`, then
`∫ v, (∫ z in 0..v, g z) ∂μ = ∫ z in (0, h], μ([z, ∞)) · g z`. The proof swaps the order of
integration over the triangle `0 < z ≤ v`. -/
theorem integral_intervalIntegral_eq_integral_measureReal_Ici_mul {μ : Measure ℝ}
    [IsFiniteMeasure μ] {h : ℝ} (hμ : ∀ᵐ v ∂μ, v ∈ Icc 0 h) {g : ℝ → ℝ} (hgm : Measurable g)
    (hg : IntegrableOn g (Ioc 0 h)) :
    ∫ v, (∫ z in (0 : ℝ)..v, g z) ∂μ = ∫ z in Ioc 0 h, μ.real (Ici z) * g z := by
  set S : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ p.1}
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  set G : ℝ × ℝ → ℝ := S.indicator (fun p => g p.2) with hG
  have hGint : Integrable G (μ.prod volume) :=
    Integrable.mono' (g := fun p => (Ioc 0 h).indicator (fun z => ‖g z‖) p.2)
      ((IntegrableOn.integrable_indicator hg.norm measurableSet_Ioc).comp_snd μ)
      (((hgm.comp measurable_snd).indicator hSm).aestronglyMeasurable) <| by
        filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ)
          (ν := (volume : Measure ℝ))).ae hμ] with p hp
        by_cases hpS : p ∈ S
        · have hp2 : p.2 ∈ Ioc 0 h := ⟨hpS.1, hpS.2.trans hp.2⟩
          rw [hG, indicator_of_mem hpS, indicator_of_mem hp2]
        · rw [hG, indicator_of_notMem hpS, norm_zero]
          exact indicator_nonneg (fun _ _ => norm_nonneg _) _
  have hR (z : ℝ) : ∫ v, G (v, z) ∂μ =
      (Ioi 0).indicator (fun z => μ.real (Ici z) * g z) z := by
    by_cases hz : 0 < z
    · have hGv : (fun v => G (v, z)) = (Ici z).indicator fun _ => g z := funext fun v => by
        by_cases hv : z ≤ v <;> simp [G, S, hz, hv]
      rw [indicator_of_mem (show z ∈ Ioi 0 from hz), hGv,
        integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul]
    · simp [G, S, hz]
  have hcongr : (fun v => ∫ z in (0 : ℝ)..v, g z) =ᵐ[μ] fun v => ∫ z, G (v, z) :=
    hμ.mono fun v hv => by
      dsimp only
      rw [intervalIntegral.integral_of_le hv.1, ← integral_indicator measurableSet_Ioc]
      rfl
  rw [integral_congr_ae hcongr,
    integral_integral_swap (μ := μ) (ν := volume) (f := fun v z => G (v, z)) hGint]
  simp_rw [hR]
  rw [integral_indicator measurableSet_Ioi]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    fun z hz => ?_
  have hzh : h < z := lt_of_not_ge fun h' => hz.2 ⟨hz.1, h'⟩
  rw [measureReal_def, measure_mono_null (s := Ici z) (t := {v | v ∉ Icc 0 h})
    (fun v (hv : z ≤ v) (hv' : v ∈ Icc 0 h) => absurd (hv'.2.trans_lt hzh) (not_lt.2 hv))
    (ae_iff.1 hμ), ENNReal.toReal_zero, zero_mul]

/-- Fundamental theorem of calculus on `[0, ∞)` for a function continuous on `[0, ∞)`: the
primitive `t ↦ ∫ z in 0..t, u z` has derivative `u x` within `[0, ∞)` at every `x ≥ 0`. -/
theorem hasDerivWithinAt_integral_Ici_of_continuousOn {u : ℝ → ℝ} {x : ℝ}
    (hu : ContinuousOn u (Ici 0)) (hx : 0 ≤ x) :
    HasDerivWithinAt (fun t => ∫ z in (0 : ℝ)..t, u z) (u x) (Ici 0) x := by
  have : Fact (x ∈ Icc 0 (x + 1)) := ⟨⟨hx, le_of_lt (lt_add_one x)⟩⟩
  have hcont : ContinuousOn u (Icc 0 (x + 1)) := hu.mono Icc_subset_Ici_self
  have hint : IntervalIntegrable u volume 0 x :=
    (hu.mono fun _ hz => le_trans (le_min le_rfl hx) (mem_Icc.1 hz).1).intervalIntegrable
  have hd : HasDerivWithinAt (fun t => ∫ z in (0 : ℝ)..t, u z) (u x) (Icc 0 (x + 1)) x :=
    intervalIntegral.integral_hasDerivWithinAt_right hint
      (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x)
      (hcont x ⟨hx, le_of_lt (lt_add_one x)⟩)
  exact hd.mono_of_mem_nhdsWithin <|
    Filter.inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (lt_add_one x)))

end MeasureTheory
