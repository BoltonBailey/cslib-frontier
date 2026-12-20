/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.ODE.StateSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.Analysis.ODE.SingleInputGain
import CslibFrontier.Probability.Distinguishing

/-!
# Distinguishing two inputs of an LTI system from sampled, noisy outputs

An LTI system `ẋ = A x + B u`, `y = C x + D u` is run `N` times ("traces"). In trace `r`, under
hypothesis `b ∈ {0, 1}`, it is driven from a state that does not depend on `b` by an input `u_b r`
continuous on `[0, ∞)`. The two inputs agree in every entry but `j`, where they differ by at most
`I`: `|u₀ r s j - u₁ r s j| ≤ I` for `s ≥ 0`. The output entry `i` is sampled at `d` times
`τ r k ≥ 0` per trace, and every sample carries additive Gaussian noise of variance `v ≥ σ² > 0`,
independent across samples and traces. The record of all `N d` samples then has the law

  `Measure.pi fun r => Measure.pi fun k => gaussianReal (y_b r (τ r k) i) v`.

If the kernel entry `h τ i j` is integrable on `(0, ∞)` and the `(i, j)` gain is at most `ε`,
`|D i j| + ∫₀^∞ |h τ i j| dτ ≤ ε`, then every measurable test on the record distinguishes the two
hypotheses with advantage at most `√(N d (ε I)² / (4 σ²))`
(`Cslib.Probability.abs_measureReal_pi_gaussianReal_output_sub_le`). Equivalently, advantage
`δ ≥ 0` needs `4 δ² σ² ≤ N d (ε I)²`, that is `N ≥ 4 δ² σ² / (d ε² I²)` traces when
`d ε I ≠ 0`
(`Cslib.Probability.four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_output_sub`).

The proof composes the gain bound
`Cslib.ForMathlib.LTISystem.IsSolutionOn.abs_output_sub_apply_le_of_single`, which bounds every
sample difference by `ε I`, with the trace-count bound for sample-wise
bounded differences, `Cslib.Probability.abs_measureReal_pi_gaussianReal_sub_le_of_abs_sub_le`.
Every assumption is a hypothesis: the bound `I` on the difference of the inputs, the gain bound
`ε`, the noise model (Gaussian, of variance at least `σ²`, independent across samples and traces)
and the product form of the trace law. The tests are non-adaptive and deterministic, as in
`Cslib.Probability.abs_measureReal_pi_gaussianReal_sub_le`.

## Main results

* `Cslib.Probability.abs_measureReal_pi_gaussianReal_output_sub_le`: the advantage bound.
* `Cslib.Probability.four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_output_sub`: the
  trace-count lower bound.
-/

public section

namespace Cslib.Probability

open Set Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Finite p]
  {S : LTISystem n m p} {N d : ℕ} {u₀ u₁ : Fin N → ℝ → m → ℝ} {x₀ x₁ : Fin N → ℝ → n → ℝ}
  {j : m} {I ε σsq : ℝ} {v : ℝ≥0} {τ : Fin N → Fin d → ℝ} {A : Set (Fin N → Fin d → ℝ)}

/-- **Advantage bound for sampled outputs of an LTI system in Gaussian noise.** In trace `r`, the
solutions `x₀ r`, `x₁ r` start from the same state and are driven by inputs continuous on
`[0, ∞)` that agree in every entry but `j` and differ there by at most `I`. If the kernel entry
`h τ i j` is integrable on `(0, ∞)`, the `(i, j)` gain `|D i j| + ∫₀^∞ |h τ i j| dτ` is at most
`ε`, output `i` is sampled at times `τ r k ≥ 0`, and every sample carries Gaussian noise of
variance `v ≥ σsq > 0`, independent across samples and traces, then every measurable test on the
`N` traces has advantage at most `√(N d (ε I)² / (4 σsq))`. -/
theorem abs_measureReal_pi_gaussianReal_output_sub_le
    (hx₀ : ∀ r, S.IsSolutionOn (u₀ r) (x₀ r) (Ici 0))
    (hx₁ : ∀ r, S.IsSolutionOn (u₁ r) (x₁ r) (Ici 0))
    (hu₀ : ∀ r, ContinuousOn (u₀ r) (Ici 0)) (hu₁ : ∀ r, ContinuousOn (u₁ r) (Ici 0))
    (h₀ : ∀ r, x₀ r 0 = x₁ r 0) (hj : ∀ r s, 0 ≤ s → ∀ j', j' ≠ j → u₀ r s j' = u₁ r s j')
    (hI : ∀ r s, 0 ≤ s → |u₀ r s j - u₁ r s j| ≤ I) (i : p)
    (hi : IntegrableOn (fun t => S.responseKernel t i j) (Ioi 0))
    (hε : |S.D i j| + ∫ t in Ioi 0, |S.responseKernel t i j| ≤ ε) (hτ : ∀ r k, 0 ≤ τ r k)
    (hσ : 0 < σsq) (hv : σsq ≤ v) (hA : MeasurableSet A) :
    |(Measure.pi fun r => Measure.pi fun k =>
          gaussianReal ((S.C *ᵥ x₀ r (τ r k) + S.D *ᵥ u₀ r (τ r k)) i) v).real A -
        (Measure.pi fun r => Measure.pi fun k =>
          gaussianReal ((S.C *ᵥ x₁ r (τ r k) + S.D *ᵥ u₁ r (τ r k)) i) v).real A| ≤
      √(N * d * (ε * I) ^ 2 / (4 * σsq)) :=
  abs_measureReal_pi_gaussianReal_sub_le_of_abs_sub_le hσ hv (fun r k =>
    Cslib.ForMathlib.LTISystem.IsSolutionOn.abs_output_sub_apply_le_of_single (hx₀ r) (hx₁ r)
      (hu₀ r) (hu₁ r) (h₀ r) (hj r) (hI r) i hi hε (hτ r k)) hA

/-- **Trace-count lower bound for sampled outputs of an LTI system in Gaussian noise.** In the
setting of `abs_measureReal_pi_gaussianReal_output_sub_le`, a test with advantage at least
`δ ≥ 0` needs `4 δ² σsq ≤ N d (ε I)²`, that is `N ≥ 4 δ² σsq / (d ε² I²)` traces when
`d ε I ≠ 0`. -/
theorem four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_output_sub
    (hx₀ : ∀ r, S.IsSolutionOn (u₀ r) (x₀ r) (Ici 0))
    (hx₁ : ∀ r, S.IsSolutionOn (u₁ r) (x₁ r) (Ici 0))
    (hu₀ : ∀ r, ContinuousOn (u₀ r) (Ici 0)) (hu₁ : ∀ r, ContinuousOn (u₁ r) (Ici 0))
    (h₀ : ∀ r, x₀ r 0 = x₁ r 0) (hj : ∀ r s, 0 ≤ s → ∀ j', j' ≠ j → u₀ r s j' = u₁ r s j')
    (hI : ∀ r s, 0 ≤ s → |u₀ r s j - u₁ r s j| ≤ I) (i : p)
    (hi : IntegrableOn (fun t => S.responseKernel t i j) (Ioi 0))
    (hε : |S.D i j| + ∫ t in Ioi 0, |S.responseKernel t i j| ≤ ε) (hτ : ∀ r k, 0 ≤ τ r k)
    (hσ : 0 < σsq) (hv : σsq ≤ v) (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hadv : δ ≤ |(Measure.pi fun r => Measure.pi fun k =>
          gaussianReal ((S.C *ᵥ x₀ r (τ r k) + S.D *ᵥ u₀ r (τ r k)) i) v).real A -
        (Measure.pi fun r => Measure.pi fun k =>
          gaussianReal ((S.C *ᵥ x₁ r (τ r k) + S.D *ᵥ u₁ r (τ r k)) i) v).real A|) :
    4 * δ ^ 2 * σsq ≤ N * d * (ε * I) ^ 2 :=
  four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_sub_of_abs_sub_le hσ hv (fun r k =>
    Cslib.ForMathlib.LTISystem.IsSolutionOn.abs_output_sub_apply_le_of_single (hx₀ r) (hx₁ r)
      (hu₀ r) (hu₁ r) (h₀ r) (hj r) (hI r) i hi hε (hτ r k)) hA hδ hadv

end Cslib.Probability
