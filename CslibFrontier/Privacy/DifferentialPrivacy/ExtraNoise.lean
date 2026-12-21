/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.PairwiseClose
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import CslibFrontier.Privacy.DifferentialPrivacy.Gaussian
import CslibFrontier.Probability.Distinguishing.IndependentNoise

/-!
# Pairwise closeness survives extra independent noise

Let `P : S → Measure Ω` be `(ε, δ)`-pairwise close (`Cslib.Privacy.PairwiseClose`), and let the
attacker see the observation only after further noise that does not depend on the secret. Then
the laws of what the attacker sees are `(ε, δ)`-pairwise close with the same parameters:

* after a Markov kernel `κ` (`Cslib.Privacy.PairwiseClose.comp`): the post-processing property
  of differential privacy [DworkRoth2014, Proposition 2.1], here for measure-valued laws;
* after added independent noise of law `ρ`, the law becoming the convolution `P s ∗ ρ`
  (`Cslib.Privacy.PairwiseClose.conv`).

Each is the event bound of `CslibFrontier.Probability.Distinguishing.IndependentNoise`
(`Cslib.Probability.comp_apply_le_mul_add`, `Cslib.Probability.conv_apply_le_mul_add`) with
`r = exp ε`, applied to every pair of secrets. An observation `g (X, Z)` with `Z ~ ρ` independent
of `X` is post-processing by the kernel `x ↦ ρ.map (g (x, ·))`; that identity of laws is not
proved here.

For Gaussian traces this says that only a certified Gaussian component counts, in the
form of pairwise closeness. Let secret `s` give `N` traces of samples, and let the means of any
two secrets have total squared Euclidean distance at most `E` (for instance `E = N a²` when they
differ by at most `a` per trace). If every sample carries Gaussian noise of variance at least
`σ²` and the record carries, on top of it, further noise of any law `ρ` independent of the secret
(not necessarily Gaussian, possibly correlated across samples and traces), then the laws are
`(E / σ² + log (1 / δ), δ)`-pairwise close as without `ρ`
(`Cslib.Privacy.pairwiseClose_pi_gaussianReal`, then `Cslib.Privacy.PairwiseClose.conv`), and a
uniform secret on `S` is guessed within `q` tries with probability at most
`q · exp (N a² / σ² + log (1 / δ)) / |S| + δ`
(`Cslib.Privacy.sum_inv_card_mul_measure_pi_gaussianReal_conv_mem_le`). Only the floor `σ²`
enters; `ρ` is arbitrary.

## Main results

* `Cslib.Privacy.PairwiseClose.comp`, `Cslib.Privacy.PairwiseClose.conv`: pairwise closeness
  survives a Markov kernel and added independent noise.
* `Cslib.Privacy.sum_inv_card_mul_measure_pi_gaussianReal_conv_mem_le`: the guessing bound for a
  uniform secret, with a Gaussian floor and any further independent noise.

## References

* [DworkRoth2014]
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

public section

namespace Cslib.Privacy

namespace PairwiseClose

variable {S Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : S → Measure Ω} {ε : ℝ} {δ : ℝ≥0∞}

/-- **Post-processing.** If `P` is `(ε, δ)`-pairwise close, so is `fun s => κ ∘ₘ P s` for every
Markov kernel `κ`. -/
theorem comp (h : PairwiseClose P ε δ) (κ : Kernel Ω Ω') [IsMarkovKernel κ] :
    PairwiseClose (fun s => κ ∘ₘ P s) ε δ :=
  fun s s' A _ => Probability.comp_apply_le_mul_add κ (h s s') A

/-- **Added independent noise.** If `P` is `(ε, δ)`-pairwise close, so is `fun s => P s ∗ ρ` for
every probability law `ρ` of the added noise. -/
theorem conv [AddMonoid Ω] [MeasurableAdd₂ Ω] (h : PairwiseClose P ε δ) (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] :
    PairwiseClose (fun s => P s ∗ ρ) ε δ :=
  fun s s' A _ => Probability.conv_apply_le_mul_add ρ (h s s') A

end PairwiseClose

variable {S : Type*} {N d : ℕ} {v : ℝ≥0} {σsq : ℝ} {δ : ℝ}

/-- **Guessing a uniform secret from Gaussian traces with further independent noise.** Let secret
`s` give `N` traces of `d` samples with means `m s j k`, independent Gaussian noise of variance
`v ≥ σsq > 0`, and on top of it further noise of any law `ρ` on the whole record, independent of
the Gaussian part and of the secret (not necessarily Gaussian, possibly correlated across samples
and traces). If the means of any two secrets differ by at most `a` per trace in Euclidean norm, a
strategy with at most `q` measurable candidates per record finds a uniform secret on `S` with
probability at most `q · exp (N a² / σsq + log (1 / δ)) / |S| + δ`, for every `0 < δ`: the bound
of `Cslib.Privacy.sum_inv_card_mul_measure_pi_gaussianReal_mem_le`, whatever `ρ` is. -/
theorem sum_inv_card_mul_measure_pi_gaussianReal_conv_mem_le [Fintype S] [Nonempty S]
    (m : S → Fin N → Fin d → ℝ) (ρ : Measure (Fin N → Fin d → ℝ)) [IsProbabilityMeasure ρ]
    {a : ℝ} (hσ : 0 < σsq) (hv : σsq ≤ v) (hm : ∀ s s' j, ∑ k, (m s j k - m s' j k) ^ 2 ≤ a ^ 2)
    (hδ : 0 < δ) {g : (Fin N → Fin d → ℝ) → Finset S} (hg : ∀ s, MeasurableSet {o | s ∈ g o})
    {q : ℕ} (hq : ∀ o, (g o).card ≤ q) :
    ∑ s, (Fintype.card S : ℝ≥0∞)⁻¹ *
        ((Measure.pi fun j => Measure.pi fun k => gaussianReal (m s j k) v) ∗ ρ) {o | s ∈ g o} ≤
      q * ENNReal.ofReal (exp (N * a ^ 2 / σsq + log (1 / δ))) / Fintype.card S +
        ENNReal.ofReal δ :=
  ((pairwiseClose_pi_gaussianReal m hσ hv
    (fun s s' => (Finset.sum_le_sum fun j _ => hm s s' j).trans_eq (by simp)) hδ).conv ρ
    ).sum_inv_card_mul_measure_mem_le hg hq

end Cslib.Privacy
