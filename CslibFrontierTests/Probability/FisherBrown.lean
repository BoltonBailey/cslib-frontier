/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Probability.Divergence.FisherBrown

/-!
# The MMSE density from a `module` client

`Cslib.Probability.ditherResidual` has no library caller that evaluates it yet, so this client,
with an ordinary import, evaluates it through its public defining equation
`Cslib.Probability.ditherResidual_def`:

* a dither with a single level has `R = 0`, and Brown's identity
  (`Cslib.Probability.fisherInformation_sum_gaussianPDFReal_eq`) gives back the floor's `J = 1`;
* the dither with levels `0` and `1`, weight `1/2` each, on a floor of variance `1` has
  `R (1/2) = φ₀(1/2) / 4 > 0`, which is `f (1/2)` times the conditional variance `1/4`.
-/

namespace Cslib.Probability.FisherBrownTests

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A single dither level: the MMSE density vanishes. -/
example (x : ℝ) : ditherResidual (fun _ : Fin 1 => 1) (fun _ => 0) 1 x = 0 := by
  simp [ditherResidual_def]

/-- A single dither level: Brown's identity recovers the floor's Fisher information `1`. -/
example : fisherInformation (fun x => ∑ _ : Fin 1, 1 * gaussianPDFReal 0 1 x) = 1 := by
  have h := fisherInformation_sum_gaussianPDFReal_eq (w := fun _ : Fin 1 => (1 : ℝ))
    (D := fun _ => 0) (v := 1) (fun _ => zero_le_one) (by simp) one_ne_zero
  simpa [ditherResidual_def] using h

/-- Two levels `0, 1` with weight `1/2` each on a floor of variance `1`: at the midpoint,
`R (1/2) = φ₀(1/2) / 4`. -/
example : ditherResidual (fun _ : Fin 2 => (1 / 2 : ℝ)) ![0, 1] 1 (1 / 2) =
    gaussianPDFReal 0 1 (1 / 2) / 4 := by
  have h1 : gaussianPDFReal 1 1 (1 / 2) = gaussianPDFReal 0 1 (1 / 2) := by
    simp only [gaussianPDFReal]
    norm_num
  have hg := gaussianPDFReal_pos 0 1 (1 / 2 : ℝ) one_ne_zero
  rw [ditherResidual_def]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h1]
  field_simp
  ring

/-- The MMSE density is nonnegative, so `M = 0` is a lower bound on `∫_S R` for every `S`, and
the bound through `Cslib.Probability.fisherInformation_sum_gaussianPDFReal_le_sub` is the floor's
`1`. -/
example (S : Set ℝ) :
    fisherInformation (fun x => ∑ t : Fin 2, 1 / 2 * gaussianPDFReal (![0, 1] t) 1 x) ≤ 1 := by
  have hw (_ : Fin 2) : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h := fisherInformation_sum_gaussianPDFReal_le_sub (w := fun _ : Fin 2 => (1 / 2 : ℝ))
    (D := ![0, 1]) (v := 1) (S := S) hw (by norm_num) one_ne_zero
    (setIntegral_nonneg_of_ae (ae_of_all _ (ditherResidual_nonneg hw)))
  simpa using h

end Cslib.Probability.FisherBrownTests
