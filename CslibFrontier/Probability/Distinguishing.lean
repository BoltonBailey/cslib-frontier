/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
import CslibFrontier.Probability.Divergence.Gaussian
import CslibFrontier.Probability.Divergence.Product
import CslibFrontier.Probability.Pinsker

/-!
# Distinguishing two signals in additive Gaussian noise

Two hypotheses `b ∈ {0, 1}` produce `N` independent observations ("traces"). Trace `j` is a
vector of `d` samples, the known signal `s_b j : Fin d → ℝ` plus Gaussian noise of variance `v`,
independent across samples and traces. Its law is
`Measure.pi fun j => Measure.pi fun k => gaussianReal (s_b j k) v`. A test is a measurable set
`A` of trace records, and its advantage is `|P₀ A - P₁ A|`.

If the signals differ by at most `a` per trace in Euclidean norm, `∑ k, (s₀ j k - s₁ j k)² ≤ a²`,
and the noise variance is at least `σ² > 0`, then every test has advantage at most
`√(N a² / (4 σ²))` (`Cslib.Probability.abs_measureReal_pi_gaussianReal_sub_le`). Equivalently,
advantage `δ ≥ 0` needs `4 δ² σ² ≤ N a²` traces
(`Cslib.Probability.four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_sub`).

The proof is the Kullback–Leibler route: the divergence tensorizes over the independent traces and
samples (`Cslib.Probability.klDiv_pi`), equals `∑ (s₀ j k - s₁ j k)² / (2 v)` for Gaussians of
equal variance (`Cslib.Probability.klDiv_pi_gaussianReal`), and bounds the advantage by Pinsker's
inequality (`Cslib.Probability.abs_measureReal_sub_le_sqrt_of_klDiv_le`).

When every sample differs by at most `c`, `|s₀ j k - s₁ j k| ≤ c`, the per-trace energy is at
most `d c²` and the bound reads `√(N d c² / (4 σ²))`
(`Cslib.Probability.abs_measureReal_pi_gaussianReal_sub_le_of_abs_sub_le`). Independent injected
Gaussian noise of variance `w` adds to the variance: the law of a sample is then the convolution
`gaussianReal (s_b j k) v ∗ gaussianReal 0 w = gaussianReal (s_b j k) (v + w)`
(`ProbabilityTheory.gaussianReal_conv_gaussianReal`), so after that rewrite the bounds here hold
with `σ² + w` in place of `σ²`. Independent noise of any other law, Gaussian or not, cannot raise
the advantage, so the bounds here hold with `σ²` alone
(`CslibFrontier.Probability.Distinguishing.IndependentNoise`).

The signals may vary from trace to trace (for instance with a known per-trace input), but they are
fixed in advance: the tests here are non-adaptive, deterministic tests on the whole record.

## Main results

* `Cslib.Probability.abs_measureReal_pi_sub_le_of_klDiv_le`: the advantage bound for independent
  observations with bounded per-observation divergence.
* `Cslib.Probability.klDiv_pi_gaussianReal_le`, `Cslib.Probability.klDiv_pi_pi_gaussianReal_le`:
  the divergence of one trace is at most `a² / (2 σ²)`, and of `N` traces at most
  `N a² / (2 σ²)`.
* `Cslib.Probability.abs_measureReal_pi_gaussianReal_sub_le`: the advantage bound.
* `Cslib.Probability.four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_sub`: the
  trace-count lower bound.
* `Cslib.Probability.abs_measureReal_pi_gaussianReal_sub_le_of_abs_sub_le`,
  `Cslib.Probability.four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_sub_of_abs_sub_le`:
  the same for sample-wise bounded differences.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

variable {N d : ℕ} {s₀ s₁ : Fin N → Fin d → ℝ} {a σsq : ℝ} {v : ℝ≥0}
  {A : Set (Fin N → Fin d → ℝ)}

/-- **Advantage bound for independent observations.** If each of `N` independent observations
has divergence at most `K` (in nats) between the two hypotheses, then every measurable test on the
whole record has advantage at most `√(N K / 2)`: the divergence tensorizes
(`Cslib.Probability.klDiv_pi`) and Pinsker's inequality bounds the advantage. -/
theorem abs_measureReal_pi_sub_le_of_klDiv_le {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Fin N → Measure Ω} [∀ j, IsProbabilityMeasure (μ j)] [∀ j, IsProbabilityMeasure (ν j)]
    {K : ℝ} (hμν : ∀ j, klDiv (μ j) (ν j) ≤ ENNReal.ofReal K)
    {B : Set (Fin N → Ω)} (hB : MeasurableSet B) :
    |(Measure.pi μ).real B - (Measure.pi ν).real B| ≤ √(N * K / 2) := by
  refine abs_measureReal_sub_le_sqrt_of_klDiv_le hB ?_
  rw [klDiv_pi]
  calc ∑ j, klDiv (μ j) (ν j) ≤ ∑ _j : Fin N, ENNReal.ofReal K :=
        Finset.sum_le_sum fun j _ => hμν j
    _ = ENNReal.ofReal (N * K) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]

/-- **Divergence of one trace.** For a trace of `d` samples, the signal plus Gaussian noise of
variance `v ≥ σsq > 0` independent across samples, if the two signals differ by at most `a` in
Euclidean norm, then the divergence between the two trace laws is at most `a² / (2 σsq)` nats. -/
theorem klDiv_pi_gaussianReal_le {m₀ m₁ : Fin d → ℝ} (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hm : ∑ k, (m₀ k - m₁ k) ^ 2 ≤ a ^ 2) :
    klDiv (Measure.pi fun k => gaussianReal (m₀ k) v) (Measure.pi fun k => gaussianReal (m₁ k) v) ≤
      ENNReal.ofReal (a ^ 2 / (2 * σsq)) := by
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp only [NNReal.coe_zero] at hv
    linarith
  rw [klDiv_pi_gaussianReal _ _ hv0, ← Finset.sum_div]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (∑ k, (m₀ k - m₁ k) ^ 2) / (2 * v) ≤ a ^ 2 / (2 * v) :=
        div_le_div_of_nonneg_right hm (by positivity)
    _ ≤ a ^ 2 / (2 * σsq) :=
        div_le_div_of_nonneg_left (sq_nonneg a) (by linarith) (by linarith)

/-- **Divergence of a trace record.** For `N` independent traces as in
`klDiv_pi_gaussianReal_le`, if the two signals differ by at most `a` per trace in Euclidean norm,
then the divergence between the two record laws is at most `N a² / (2 σsq)` nats. -/
theorem klDiv_pi_pi_gaussianReal_le (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ a ^ 2) :
    klDiv (Measure.pi fun j => Measure.pi fun k => gaussianReal (s₀ j k) v)
        (Measure.pi fun j => Measure.pi fun k => gaussianReal (s₁ j k) v) ≤
      ENNReal.ofReal (N * a ^ 2 / (2 * σsq)) := by
  rw [klDiv_pi]
  calc ∑ j, klDiv (Measure.pi fun k => gaussianReal (s₀ j k) v)
        (Measure.pi fun k => gaussianReal (s₁ j k) v)
      ≤ ∑ _j : Fin N, ENNReal.ofReal (a ^ 2 / (2 * σsq)) :=
        Finset.sum_le_sum fun j _ => klDiv_pi_gaussianReal_le hσ hv (hs j)
    _ = ENNReal.ofReal (N * a ^ 2 / (2 * σsq)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc,
        ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]

/-- **Advantage bound for signals in additive Gaussian noise.** Let `N` independent traces of `d`
samples each be the signal `s_b j k` plus Gaussian noise of variance `v ≥ σsq > 0`, independent
across samples and traces. If the two signals differ by at most `a` per trace in Euclidean norm,
then every measurable test `A` distinguishes the two hypotheses with advantage at most
`√(N a² / (4 σsq))`. -/
theorem abs_measureReal_pi_gaussianReal_sub_le (hσ : 0 < σsq) (hv : σsq ≤ v)
    (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ a ^ 2) (hA : MeasurableSet A) :
    |(Measure.pi fun j => Measure.pi fun k => gaussianReal (s₀ j k) v).real A -
        (Measure.pi fun j => Measure.pi fun k => gaussianReal (s₁ j k) v).real A| ≤
      √(N * a ^ 2 / (4 * σsq)) := by
  convert abs_measureReal_pi_sub_le_of_klDiv_le (fun j => klDiv_pi_gaussianReal_le hσ hv (hs j))
    hA using 2
  ring

/-- **Trace-count lower bound for signals in additive Gaussian noise.** In the setting of
`abs_measureReal_pi_gaussianReal_sub_le`, a test with advantage at least `δ ≥ 0` needs
`4 δ² σsq ≤ N a²`, that is `N ≥ 4 δ² σsq / a²` traces when `a ≠ 0`. -/
theorem four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_sub (hσ : 0 < σsq)
    (hv : σsq ≤ v) (hs : ∀ j, ∑ k, (s₀ j k - s₁ j k) ^ 2 ≤ a ^ 2) (hA : MeasurableSet A)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hadv : δ ≤ |(Measure.pi fun j => Measure.pi fun k => gaussianReal (s₀ j k) v).real A -
      (Measure.pi fun j => Measure.pi fun k => gaussianReal (s₁ j k) v).real A|) :
    4 * δ ^ 2 * σsq ≤ N * a ^ 2 := by
  have h := hadv.trans (abs_measureReal_pi_gaussianReal_sub_le hσ hv hs hA)
  have h2 : δ ^ 2 ≤ N * a ^ 2 / (4 * σsq) :=
    calc δ ^ 2 ≤ √(N * a ^ 2 / (4 * σsq)) ^ 2 := pow_le_pow_left₀ hδ h 2
      _ = N * a ^ 2 / (4 * σsq) := Real.sq_sqrt (div_nonneg (by positivity) (by linarith))
  rw [le_div_iff₀ (by linarith)] at h2
  linarith

/-- Squares of `d` numbers bounded by `c` in absolute value sum to at most `d c²`. -/
private theorem sum_sq_le_of_abs_le {f : Fin d → ℝ} {c : ℝ} (h : ∀ k, |f k| ≤ c) :
    ∑ k, f k ^ 2 ≤ d * c ^ 2 :=
  calc ∑ k, f k ^ 2 ≤ ∑ _k : Fin d, c ^ 2 :=
        Finset.sum_le_sum fun k _ => sq_le_sq' (abs_le.1 (h k)).1 (abs_le.1 (h k)).2
    _ = d * c ^ 2 := by simp

/-- **Advantage bound for sample-wise bounded signal differences.** In the setting of
`abs_measureReal_pi_gaussianReal_sub_le`, if every sample of the two signals differs by at most
`c`, `|s₀ j k - s₁ j k| ≤ c`, then every measurable test has advantage at most
`√(N d c² / (4 σsq))`. -/
theorem abs_measureReal_pi_gaussianReal_sub_le_of_abs_sub_le (hσ : 0 < σsq) (hv : σsq ≤ v)
    {c : ℝ} (hs : ∀ j k, |s₀ j k - s₁ j k| ≤ c) (hA : MeasurableSet A) :
    |(Measure.pi fun j => Measure.pi fun k => gaussianReal (s₀ j k) v).real A -
        (Measure.pi fun j => Measure.pi fun k => gaussianReal (s₁ j k) v).real A| ≤
      √(N * d * c ^ 2 / (4 * σsq)) := by
  have hd : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  have h := abs_measureReal_pi_gaussianReal_sub_le (a := √d * c) hσ hv
    (fun j => by rw [mul_pow, hd]; exact sum_sq_le_of_abs_le (hs j)) hA
  rwa [mul_pow, hd, ← mul_assoc] at h

/-- **Trace-count lower bound for sample-wise bounded signal differences.** In the setting of
`abs_measureReal_pi_gaussianReal_sub_le_of_abs_sub_le`, a test with advantage at least `δ ≥ 0`
needs `4 δ² σsq ≤ N d c²`. -/
theorem four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_sub_of_abs_sub_le
    (hσ : 0 < σsq) (hv : σsq ≤ v) {c : ℝ} (hs : ∀ j k, |s₀ j k - s₁ j k| ≤ c)
    (hA : MeasurableSet A) {δ : ℝ} (hδ : 0 ≤ δ)
    (hadv : δ ≤ |(Measure.pi fun j => Measure.pi fun k => gaussianReal (s₀ j k) v).real A -
      (Measure.pi fun j => Measure.pi fun k => gaussianReal (s₁ j k) v).real A|) :
    4 * δ ^ 2 * σsq ≤ N * d * c ^ 2 := by
  have hd : √(d : ℝ) ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
  have h := four_mul_sq_mul_le_of_le_abs_measureReal_pi_gaussianReal_sub (a := √d * c) hσ hv
    (fun j => by rw [mul_pow, hd]; exact sum_sq_le_of_abs_le (hs j)) hA hδ hadv
  rwa [mul_pow, hd, ← mul_assoc] at h

end Cslib.Probability
