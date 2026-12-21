/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Probability.BernsteinPi
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Probability.UniformOn
import CslibFrontier.Foundations.Probability.Reasonable

/-!
# Bernstein's inequality for uniform tuples

For a uniformly random tuple `θ : ι → G` over a finite set `G`, the coordinates are independent.
Bernstein's inequality (`ProbabilityTheory.measure_sum_ge_le_bernstein_pi`) then bounds the number
of tuples on which a sum `∑ i, f i (θ i)` of centered coordinate functions is large
(`Cslib.ForMathlib.ProbabilityTheory.card_filter_sum_ge_le_bernstein`): if `𝔼 g, f i g ≤ 0`,
`f i g ≤ b` and `𝔼 g, f i g ^ 2 ≤ s2 i`, the fraction of tuples with `ε ≤ ∑ i, f i (θ i)` is at
most `exp (-ε² / (2 (∑ i, s2 i + b ε / 3)))`.

## Main results

* `Cslib.ForMathlib.ProbabilityTheory.pi_uniformOn_univ`: independent uniform coordinates are
  uniform on tuples.
* `Cslib.ForMathlib.ProbabilityTheory.card_filter_sum_ge_le_bernstein`: Bernstein's inequality for
  uniform tuples.
-/

public section

open MeasureTheory Finset Real ProbabilityTheory
open scoped BigOperators ENNReal

namespace Cslib.ForMathlib.ProbabilityTheory

variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [Fintype G] [Nonempty G] [MeasurableSpace G]
  [DiscreteMeasurableSpace G]

omit [Nonempty G] [DecidableEq ι] [Fintype G] in
/-- Independent uniform coordinates are uniform on tuples. -/
theorem pi_uniformOn_univ [Finite G] :
    Measure.pi (fun _ : ι => uniformOn (Set.univ : Set G)) =
      uniformOn (Set.univ : Set (ι → G)) := by
  classical
  have := Fintype.ofFinite G
  refine Measure.ext_of_singleton fun f => ?_
  rw [Measure.pi_singleton, uniformOn_univ]
  simp only [uniformOn_univ, Measure.count_singleton, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Nat.cast_pow, one_div]
  rw [ENNReal.inv_pow]

/-- **Bernstein's inequality for uniform tuples.** If the coordinate functions satisfy
`𝔼 g, f i g ≤ 0`, `f i g ≤ b` and `𝔼 g, f i g ^ 2 ≤ s2 i`, then at most a fraction
`exp (-ε² / (2 (∑ i, s2 i + b ε / 3)))` of the tuples `θ` have `ε ≤ ∑ i, f i (θ i)`. -/
theorem card_filter_sum_ge_le_bernstein [LinearOrder ι] (f : ι → G → ℝ) {b ε : ℝ} {s2 : ι → ℝ}
    (hb : 0 ≤ b) (hσ : ∀ i, 0 ≤ s2 i) (hε : 0 ≤ ε) (hmean : ∀ i, 𝔼 g, f i g ≤ 0)
    (hupper : ∀ i g, f i g ≤ b) (hvar : ∀ i, 𝔼 g, f i g ^ 2 ≤ s2 i) :
    (#{θ : ι → G | ε ≤ ∑ i, f i (θ i)} : ℝ) ≤
      exp (-ε ^ 2 / (2 * ((∑ i, s2 i) + b * ε / 3))) * Fintype.card (ι → G) := by
  classical
  have hupd (i : ι) (v : ι → G) (z : G) : Function.update v i z i = z := Function.update_self ..
  have h := measure_sum_ge_le_bernstein_pi (μ := fun _ : ι => uniformOn (Set.univ : Set G))
    (Y := fun i v => f i (v i)) hb hσ hε
    (fun i => (measurable_of_countable (f i)).comp (measurable_pi_apply i))
    (fun i j hij v z => by simp [Function.update_of_ne hij.ne])
    (fun _ _ => Integrable.of_finite) (fun _ _ => Integrable.of_finite)
    (fun i v => by simpa only [hupd, integral_uniformOn_univ] using hmean i)
    (fun i v => hupper i (v i))
    (fun i v => by simpa only [hupd, integral_uniformOn_univ] using hvar i)
  rw [pi_uniformOn_univ, measureReal_def, uniformOn_univ] at h
  have hcard : (0 : ℝ) < Fintype.card (ι → G) := by exact_mod_cast Fintype.card_pos
  rw [← div_le_iff₀ hcard]
  convert h using 1
  rw [ENNReal.toReal_div, Measure.count_apply_finite _ (Set.toFinite _)]
  simp only [ENNReal.toReal_natCast]
  congr 2
  simp

end Cslib.ForMathlib.ProbabilityTheory
