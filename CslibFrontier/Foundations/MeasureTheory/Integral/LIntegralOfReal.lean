/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, `Mathlib/MeasureTheory/Integral/Bochner/Set.lean`)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# A lower integral below an integrable bound

If `f ≤ e` on a measurable set `s`, `e` is integrable on `s` and `0 ≤ e` there, then
`∫⁻_s ofReal f ≤ ofReal (∫_s e)`, with no measurability of `f`
(`Cslib.ForMathlib.MeasureTheory.lintegral_ofReal_le_of_forall_le`). This bounds the lower
integral of a function that is only known to lie below a certified envelope.

## Main results

* `Cslib.ForMathlib.MeasureTheory.lintegral_ofReal_le_of_forall_le`.
-/

public section

open MeasureTheory

namespace Cslib.ForMathlib.MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **A lower integral below an integrable bound.** If `f ≤ e` on a measurable set `s`, with `e`
nonnegative and integrable on `s`, then `∫⁻_s ofReal f ≤ ofReal (∫_s e)` (and `0 ≤ ∫_s e`), with
no measurability of `f`. -/
theorem lintegral_ofReal_le_of_forall_le {s : Set α} (hs : MeasurableSet s) {f e : α → ℝ}
    (he : IntegrableOn e s μ) (he0 : ∀ x ∈ s, 0 ≤ e x) (hfe : ∀ x ∈ s, f x ≤ e x) :
    0 ≤ ∫ x in s, e x ∂μ ∧
      ∫⁻ x in s, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal (∫ x in s, e x ∂μ) := by
  refine ⟨setIntegral_nonneg hs he0, ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal he (ae_restrict_of_forall_mem hs he0)]
  exact setLIntegral_mono' hs fun x hx => ENNReal.ofReal_le_ofReal (hfe x hx)

end Cslib.ForMathlib.MeasureTheory
