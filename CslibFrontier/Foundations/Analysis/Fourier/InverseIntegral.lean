/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Fourier.FourierTransform

/-!
# The inverse Fourier transform on the line as an integral of products

Mathlib writes the inverse Fourier transform of a function on the line with the scalar action of the
circle (`Real.fourierInv_eq`). For complex functions this file restates it with multiplication
(`fourierInv_apply`), and shows that the integrand is integrable.

## Main results

* `Cslib.ForMathlib.Analysis.Fourier.integrable_fourierChar_mul`: a tone of variable frequency
  times an integrable function is integrable.

## References

This is an original assembly of Mathlib's API.
-/

public section

open MeasureTheory
open scoped FourierTransform

namespace Cslib.ForMathlib.Analysis.Fourier

/-- The inverse Fourier transform on the line as an integral of products. -/
theorem fourierInv_apply (X : ℝ → ℂ) (t : ℝ) : 𝓕⁻ X t = ∫ f, 𝐞 (f * t) * X f := by
  rw [Real.fourierInv_eq]
  refine integral_congr_ae (ae_of_all _ fun f => ?_)
  simp [Circle.smul_def, mul_comm]

/-- The additive character of a measurable function times an integrable function is integrable. -/
theorem integrable_fourierChar_mul {X : ℝ → ℂ} (hX : Integrable X) {g : ℝ → ℝ}
    (hg : Measurable g) : Integrable fun f => (𝐞 (g f) : ℂ) * X f := by
  have : Measurable fun f => (𝐞 (g f) : ℂ) :=
    (continuous_subtypeVal.comp Real.continuous_fourierChar).measurable.comp hg
  exact hX.bdd_mul (c := 1) this.aestronglyMeasurable (ae_of_all _ fun f => (Circle.norm_coe _).le)

end Cslib.ForMathlib.Analysis.Fourier
