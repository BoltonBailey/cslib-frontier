/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/MeasureTheory/Group/Convolution.lean`)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Convolution

/-!
# Products of convolutions

A finite product of convolutions is the convolution of the products
(`Cslib.ForMathlib.MeasureTheory.Measure.pi_conv`): adding independent `X_i ~ μ i` and
`Y_i ~ ν i` coordinatewise gives the same law on `ι → M` as adding `X ~ Measure.pi μ` and
`Y ~ Measure.pi ν`. The proof transports the product of the pair laws along
`MeasurableEquiv.arrowProdEquivProdArrow`.

## Main results

* `Cslib.ForMathlib.MeasureTheory.Measure.pi_conv`: `Measure.pi (fun i => μ i ∗ ν i)` is
  `Measure.pi μ ∗ Measure.pi ν`.
-/

public section

open MeasureTheory

namespace Cslib.ForMathlib.MeasureTheory.Measure

/-- **A product of convolutions is the convolution of the products.** For σ-finite measures
`μ i`, `ν i` on an additive monoid `M`, adding independent `X_i ~ μ i` and `Y_i ~ ν i`
coordinatewise gives the same law on `ι → M` as adding `X ~ Measure.pi μ` and
`Y ~ Measure.pi ν`. -/
theorem pi_conv {ι M : Type*} [Fintype ι] [AddMonoid M] [MeasurableSpace M]
    [MeasurableAdd₂ M] (μ ν : ι → Measure M) [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    [∀ i, SigmaFinite (μ i ∗ ν i)] :
    Measure.pi (fun i => μ i ∗ ν i) = Measure.pi μ ∗ Measure.pi ν := by
  have e := measurePreserving_arrowProdEquivProdArrow M M ι μ ν
  have : ∀ i, SigmaFinite (((μ i).prod (ν i)).map fun x => x.1 + x.2) := fun i =>
    inferInstanceAs (SigmaFinite (μ i ∗ ν i))
  change Measure.pi (fun i => ((μ i).prod (ν i)).map fun x => x.1 + x.2) =
    ((Measure.pi μ).prod (Measure.pi ν)).map fun x => x.1 + x.2
  rw [← e.map_eq, Measure.map_map (by fun_prop) e.measurable,
    ← Measure.pi_map_pi (fun i => (measurable_add (M := M)).aemeasurable)]
  rfl

end Cslib.ForMathlib.MeasureTheory.Measure
