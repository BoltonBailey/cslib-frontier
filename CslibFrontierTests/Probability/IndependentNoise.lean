/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests for distinguishing signals in a Gaussian floor plus other noise)

import CslibFrontier.Probability.Distinguishing.IndependentNoise

/-!
# Extra independent noise never helps: instances

The trace-count bound with a Gaussian floor of variance at least `10⁻⁶` and, on top of it, a
two-level dither `±M` on every sample, drawn independently of the secret. The dither alone would
not give any variance-only bound (most nonzero shifts of `±M` have disjoint supports), but with
the floor present the bound of the floor alone still holds: advantage `1/2` with per-sample signal
difference `10⁻⁵` needs at least `10⁴` scalar traces.
-/

namespace Cslib.Probability.IndependentNoiseTests

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Scalar traces with signal difference at most `10⁻⁵` per sample, a Gaussian floor of variance
at least `10⁻⁶` and on top a dither `±M`, the same in every sample, with law `ρ`: advantage `1/2`
needs at least `10⁴` traces, for every `M`. -/
example {N : ℕ} {s₀ s₁ : Fin N → Fin 1 → ℝ} {v : ℝ≥0} (hv : (1 / 10 ^ 6 : ℝ) ≤ v) (M : ℝ)
    {ρ : Measure (Fin N → Fin 1 → ℝ)}
    (hρ : ρ = (2⁻¹ : ENNReal) • (Measure.dirac (fun _ _ => M) + Measure.dirac (fun _ _ => -M)))
    (hs : ∀ j, |s₀ j 0 - s₁ j 0| ≤ 1 / 1000 * (1 / 100))
    {A : Set (Fin N → Fin 1 → ℝ)}
    (hadv : (1 / 2 : ℝ) ≤
      |((Measure.pi fun j => Measure.pi fun k => gaussianReal (s₀ j k) v) ∗ ρ).real A -
        ((Measure.pi fun j => Measure.pi fun k => gaussianReal (s₁ j k) v) ∗ ρ).real A|) :
    10000 ≤ N := by
  have hs' : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ (1 / 1000 * (1 / 100) : ℝ) ^ 2 := fun j => by
    rw [Fin.sum_univ_one]
    exact sq_le_sq' (abs_le.mp (hs j)).1 (abs_le.mp (hs j)).2
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [hρ]; simp [ENNReal.inv_two_add_inv_two]⟩
  have h := four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_conv_sub ρ
    (by norm_num) hv hs' (by norm_num) hadv
  have hN : (10000 : ℝ) ≤ N := by linarith
  exact_mod_cast hN

end Cslib.Probability.IndependentNoiseTests
