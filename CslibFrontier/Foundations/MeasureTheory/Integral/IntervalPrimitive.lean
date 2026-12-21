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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrating and differentiating a primitive

This file proves four facts about parametric interval integrals and primitives
`v ↦ ∫ z in a..v, g z`.

* **Measurability in a parameter.** If `G` is jointly measurable and `c`, `d` are measurable, then
  `a ↦ ∫ z in c a..d a, G a z` is measurable.
* **Integrability in a parameter.** For a finite measure `μ`, if `g` is integrable on `(a, b]` and
  the a.e.-measurable endpoints `c v`, `d v` lie in `[a, b]` `μ`-a.e., then
  `v ↦ ∫ z in c v..d v, g z` is `μ`-integrable.
* **Tail Fubini formulas.** For a finite measure `μ` concentrated on `[a, b]` and `g` integrable on
  `(a, b]`,
  `∫ v, (∫ z in a..v, g z) ∂μ = ∫ z in (a, b], μ([z, ∞)) · g z` and
  `∫ v, (∫ z in v..b, g z) ∂μ = ∫ z in (a, b], μ((−∞, z]) · g z`.
  The proofs swap the order of integration over `z ≤ v` (respectively `v ≤ z`) in `ℝ × (a, b]`.
  With `a = 0` and `g = 1`, the upper-tail identity is the layer-cake formula
  `E[v] = ∫ P(v ≥ z) dz` on `[0, b]`. Mathlib's layer-cake theorem
  `MeasureTheory.lintegral_comp_eq_lintegral_meas_le_mul` is the nonnegative `lintegral` relative;
  here `g` is a signed integrable function and the integrals are Bochner integrals.
* **Fundamental theorem of calculus on `[0, ∞)`.** If `u` is continuous on `[0, ∞)`, then
  `t ↦ ∫ z in 0..t, u z` has derivative `u x` within `[0, ∞)` at every `x ≥ 0`, and the clamped
  primitive `u ↦ ∫ t in 0..u, f (max 0 t)` has two-sided derivative `f (max 0 w)` everywhere.

## Main results

* `Cslib.ForMathlib.MeasureTheory.measurable_intervalIntegral`: measurability of parametric
  interval integrals.
* `Cslib.ForMathlib.MeasureTheory.integrable_intervalIntegral`: integrability of parametric
  interval integrals with endpoints a.e. in `[a, b]`.
* `Cslib.ForMathlib.MeasureTheory.integral_intervalIntegral_eq_integral_measureReal_Ici_mul`:
  upper-tail Fubini formula on `[a, b]`.
* `Cslib.ForMathlib.MeasureTheory.integral_intervalIntegral_eq_integral_measureReal_Iic_mul`:
  lower-tail Fubini formula on `[a, b]`.
* `Cslib.ForMathlib.MeasureTheory.hasDerivWithinAt_integral_Ici_of_continuousOn`: FTC on `[0, ∞)`
  for a continuous integrand.
* `Cslib.ForMathlib.MeasureTheory.hasDerivAt_integral_comp_max_zero`: antiderivative of
  `t ↦ f (max 0 t)` for a function continuous on `[0, ∞)`.
-/

open Set

public section

namespace Cslib.ForMathlib.MeasureTheory

open _root_.MeasureTheory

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

/-- A parametric interval integral `v ↦ ∫ z in c v..d v, g z` is integrable against a finite
measure `μ` whenever `g` is integrable on `(a, b]` and the a.e.-measurable endpoints `c v`, `d v`
lie in `[a, b]` `μ`-a.e. -/
theorem integrable_intervalIntegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {a b : ℝ} {c d : α → ℝ} (hc : AEMeasurable c μ) (hd : AEMeasurable d μ)
    (hcd : ∀ᵐ v ∂μ, c v ∈ Icc a b ∧ d v ∈ Icc a b) {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc a b)) :
    Integrable (fun v => ∫ z in c v..d v, g z) μ := by
  have hsub {u w : ℝ} (hu : u ∈ Icc a b) (hw : w ∈ Icc a b) : uIoc u w ⊆ Ioc a b :=
    fun _ hz => ⟨(le_min hu.1 hw.1).trans_lt hz.1, hz.2.trans (max_le hu.2 hw.2)⟩
  set g' := hg.aestronglyMeasurable.mk g
  have haeq : (fun v => ∫ z in c v..d v, g z) =ᵐ[μ]
      fun v => ∫ z in hc.mk c v..hd.mk d v, g' z := by
    filter_upwards [hcd, hc.ae_eq_mk, hd.ae_eq_mk] with v ⟨hcv, hdv⟩ hvc hvd
    rw [← hvc, ← hvd]
    exact intervalIntegral.integral_congr_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset (hsub hcv hdv) hg.aestronglyMeasurable.ae_eq_mk)
  refine Integrable.of_bound
    ((measurable_intervalIntegral (G := fun _ z => g' z)
        (hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp measurable_snd)
        hc.measurable_mk hd.measurable_mk).aestronglyMeasurable.congr haeq.symm)
    (∫ z in Ioc a b, ‖g z‖) (hcd.mono fun v ⟨hcv, hdv⟩ => ?_)
  have hnorm : ‖∫ z in c v..d v, g z‖ ≤ ∫ z in uIoc (c v) (d v), ‖g z‖ := by
    rcases le_total (c v) (d v) with h | h
    · rw [uIoc_of_le h, ← intervalIntegral.integral_of_le h]
      exact intervalIntegral.norm_integral_le_integral_norm h
    · rw [uIoc_of_ge h, ← intervalIntegral.integral_of_le h, ← norm_neg,
        ← intervalIntegral.integral_symm]
      exact intervalIntegral.norm_integral_le_integral_norm h
  exact hnorm.trans (setIntegral_mono_set hg.norm
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall (hsub hcv hdv)))

/-- Shared Fubini step for upper- and lower-tail primitive identities over
`μ × volume|_{(a, b]}`. -/
private theorem integral_intervalIntegral_fubini {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    {c d : ℝ → ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc a b))
    {T : ℝ → Set ℝ} (hSm : MeasurableSet {p : ℝ × ℝ | p.1 ∈ T p.2})
    (hL : ∀ᵐ v ∂μ, {z | v ∈ T z} ∩ Icc a b = Icc (c v) (d v) ∧ c v ≤ d v) :
    ∫ v, (∫ z in c v..d v, g z) ∂μ = ∫ z in Ioc a b, μ.real (T z) * g z := by
  set S : Set (ℝ × ℝ) := {p | p.1 ∈ T p.2}
  have hTm (z : ℝ) : MeasurableSet (T z) := hSm.preimage (measurable_id.prodMk measurable_const)
  have hUm (v : ℝ) : MeasurableSet {z | v ∈ T z} :=
    hSm.preimage (measurable_const.prodMk measurable_id)
  have hslice {B : Set ℝ} {k : ℝ → ℝ × ℝ} (hk : ∀ x, k x ∈ S ↔ x ∈ B) :
      (fun x => S.indicator (fun p : ℝ × ℝ => g p.2) (k x)) =
        B.indicator (fun x => g (k x).2) :=
    funext fun x => by
      by_cases hx : x ∈ B
      · rw [indicator_of_mem ((hk x).2 hx), indicator_of_mem hx]
      · rw [indicator_of_notMem (mt (hk x).1 hx), indicator_of_notMem hx]
  have hL' : ∀ᵐ v ∂μ,
      ∫ z in Ioc a b, S.indicator (fun p : ℝ × ℝ => g p.2) (v, z) = ∫ z in c v..d v, g z :=
    hL.mono fun v ⟨hset, hle⟩ => by
      rw [hslice (B := {z | v ∈ T z}) (k := fun z => (v, z)) (fun _ => Iff.rfl),
        integral_indicator (hUm v), Measure.restrict_congr_set Ioc_ae_eq_Icc,
        Measure.restrict_restrict (hUm v), hset, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hle]
  rw [← integral_congr_ae hL',
    integral_integral_swap (μ := μ) (ν := volume.restrict (Ioc a b))
      (f := fun v z => S.indicator (fun p : ℝ × ℝ => g p.2) (v, z)) ((hg.comp_snd μ).indicator hSm)]
  refine setIntegral_congr_fun measurableSet_Ioc fun z _ => ?_
  rw [hslice (B := T z) (k := fun v => (v, z)) (fun _ => Iff.rfl), integral_indicator (hTm z)]
  dsimp only
  rw [setIntegral_const, smul_eq_mul]

/-- **Upper-tail Fubini formula for a primitive.** If the finite measure `μ` is concentrated on
`[a, b]` and `g` is integrable on `(a, b]`, then
`∫ v, (∫ z in a..v, g z) ∂μ = ∫ z in (a, b], μ([z, ∞)) · g z`. The proof swaps the order of
integration over the region `z ≤ v` in `ℝ × (a, b]`. -/
theorem integral_intervalIntegral_eq_integral_measureReal_Ici_mul {μ : Measure ℝ}
    [IsFiniteMeasure μ] {a b : ℝ} (hμ : ∀ᵐ v ∂μ, v ∈ Icc a b) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc a b)) :
    ∫ v, (∫ z in a..v, g z) ∂μ = ∫ z in Ioc a b, μ.real (Ici z) * g z :=
  integral_intervalIntegral_fubini hg (measurableSet_le measurable_snd measurable_fst)
    (hμ.mono fun _ hv => ⟨ext fun _ =>
      ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hv.2⟩⟩, hv.1⟩)

/-- **Lower-tail Fubini formula for a primitive.** If the finite measure `μ` is concentrated on
`[a, b]` and `g` is integrable on `(a, b]`, then
`∫ v, (∫ z in v..b, g z) ∂μ = ∫ z in (a, b], μ((−∞, z]) · g z`. The proof swaps the order of
integration over the region `v ≤ z` in `ℝ × (a, b]`. -/
theorem integral_intervalIntegral_eq_integral_measureReal_Iic_mul {μ : Measure ℝ}
    [IsFiniteMeasure μ] {a b : ℝ} (hμ : ∀ᵐ v ∂μ, v ∈ Icc a b) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc a b)) :
    ∫ v, (∫ z in v..b, g z) ∂μ = ∫ z in Ioc a b, μ.real (Iic z) * g z :=
  integral_intervalIntegral_fubini hg (measurableSet_le measurable_fst measurable_snd)
    (hμ.mono fun _ hv => ⟨ext fun _ =>
      ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hv.1.trans h1, h2⟩⟩, hv.2⟩)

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

/-- Antiderivative of `fun t => f (max 0 t)` for a function `f` continuous on `[0, ∞)`. -/
theorem hasDerivAt_integral_comp_max_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (w : ℝ) :
    HasDerivAt (fun u => ∫ t in (0 : ℝ)..u, f (max 0 t)) (f (max 0 w)) w := by
  have hcont : Continuous (fun t : ℝ => f (max 0 t)) :=
    hf.comp_continuous (continuous_const.max continuous_id) fun t => le_max_left 0 t
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 w)
    hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

end Cslib.ForMathlib.MeasureTheory
