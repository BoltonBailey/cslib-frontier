/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Probability.PMF.ToMeasure
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.SubGaussian

/-!
# Sub-Gaussian moment-generating functions under finite product laws

Two facts about Mathlib's `ProbabilityTheory.HasSubgaussianMGF` under the independent finite
product `Cslib.Probability.PMF.pi`, read through `PMF.toMeasure`.

* A weighted sum of coordinate functions, each sub-Gaussian with variance proxy `c`, with weights
  bounded by `W` in absolute value, is sub-Gaussian with variance proxy `card ι * W ^ 2 * c`. The
  exact proxy `∑ i, w i ^ 2 * c` is `ProbabilityTheory.hasSubgaussianMGF_sum_mul_measurePi`; the
  uniform bound is what a caller has when the weights depend on data and only their size is known.
* Adaptive additivity along `Fin.snoc`: if a function of `k + 1` independent coordinates is
  `X init + Y init last`, where `X` is `c₁`-sub-Gaussian under the law of the first `k`
  coordinates and `Y init` is `c₂`-sub-Gaussian under the law of the last coordinate for every
  value `init` of the first `k`, then it is `(c₁ + c₂)`-sub-Gaussian under the product law. The
  last summand may depend on the earlier coordinates in any way; only its conditional proxy is
  uniform. Iterating gives sums of adapted increments with arbitrary conditional proxies.
  Mathlib's `ProbabilityTheory.Kernel.HasSubgaussianMGF.add_compProd` and
  `ProbabilityTheory.HasSubgaussianMGF.add_of_hasCondSubgaussianMGF` state the same additivity for
  Markov kernels and conditional expectations, and
  `CslibFrontier.Foundations.Probability.AzumaPi` assumes bounded increments; here the finite
  product makes the proof a finite sum.

## Main results

* `Cslib.Probability.PMF.hasSubgaussianMGF_pi_sum_mul`: weighted sums with bounded weights.
* `Cslib.Probability.PMF.hasSubgaussianMGF_pi_snoc`: adaptive additivity along `Fin.snoc`.
-/

public section

namespace Cslib.Probability.PMF

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- **Weighted sums with bounded weights under a finite product law**: if every coordinate
function `f i` is `c`-sub-Gaussian under `p i` and `|w i| ≤ W` for every `i`, then
`∑ i, w i * f i (x i)` is sub-Gaussian with variance proxy `card ι * W ^ 2 * c` under `pi p`. -/
theorem hasSubgaussianMGF_pi_sum_mul {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] (p : ∀ i, PMF (α i))
    {f : ∀ i, α i → ℝ} {c : ℝ≥0} (hf : ∀ i, HasSubgaussianMGF (f i) c (p i).toMeasure)
    (w : ι → ℝ) {W : ℝ≥0} (hw : ∀ i, |w i| ≤ W) :
    HasSubgaussianMGF (fun x : ∀ i, α i => ∑ i, w i * f i (x i)) (Fintype.card ι * W ^ 2 * c)
      (pi p).toMeasure := by
  rw [toMeasure_pi]
  refine Cslib.ForMathlib.ProbabilityTheory.HasSubgaussianMGF.mono
    (hasSubgaussianMGF_sum_mul_measurePi hf w) ?_
  calc ∑ i, NNReal.mk (w i ^ 2) (sq_nonneg (w i)) * c ≤ ∑ _i : ι, W ^ 2 * c := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ c.coe_nonneg
        rw [← NNReal.coe_le_coe, NNReal.coe_mk, NNReal.coe_pow]
        have hsq := pow_le_pow_left₀ (abs_nonneg (w i)) (hw i) 2
        rwa [sq_abs] at hsq
    _ = Fintype.card ι * W ^ 2 * c := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

/-- **Adaptive sub-Gaussian additivity along `Fin.snoc`**: if `F (Fin.snoc init last)` splits as
`X init + Y init last`, where `X` is `c₁`-sub-Gaussian under the product of the first `k`
coordinate laws and `Y init` is `c₂`-sub-Gaussian under the last coordinate law for every `init`,
then `F` is `(c₁ + c₂)`-sub-Gaussian under the full product law. The last summand may depend on
`init`. -/
theorem hasSubgaussianMGF_pi_snoc {k : ℕ} {α : Fin (k + 1) → Type*} [∀ i, Finite (α i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] (p : ∀ i, PMF (α i))
    {F : (∀ i, α i) → ℝ} {X : (∀ r : Fin k, α r.castSucc) → ℝ}
    {Y : (∀ r : Fin k, α r.castSucc) → α (Fin.last k) → ℝ} {c₁ c₂ : ℝ≥0}
    (hF : ∀ init last, F (Fin.snoc init last) = X init + Y init last)
    (hX : HasSubgaussianMGF X c₁ (pi fun r : Fin k => p r.castSucc).toMeasure)
    (hY : ∀ init, HasSubgaussianMGF (Y init) c₂ (p (Fin.last k)).toMeasure) :
    HasSubgaussianMGF F (c₁ + c₂) (pi p).toMeasure where
  integrable_exp_mul _ := Integrable.of_finite
  mgf_le t := by
    let _ (i : Fin (k + 1)) : Fintype (α i) := Fintype.ofFinite (α i)
    have hstep (init : ∀ r : Fin k, α r.castSucc) :
        ∑ last, (p (Fin.last k) last).toReal * Real.exp (t * F (Fin.snoc init last)) ≤
          Real.exp (t * X init) * Real.exp (c₂ * t ^ 2 / 2) := by
      have h := (hY init).mgf_le t
      rw [mgf, integral_toMeasure_fintype] at h
      simp_rw [hF, mul_add, Real.exp_add, mul_left_comm _ (Real.exp (t * X init)),
        ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    have h₁ := hX.mgf_le t
    rw [mgf, integral_toMeasure_fintype] at h₁
    rw [mgf, integral_toMeasure_fintype, sum_pi_fin_succ_last_mul]
    calc _ ≤ ∑ init, (pi (fun r : Fin k => p r.castSucc) init).toReal *
            (Real.exp (t * X init) * Real.exp (c₂ * t ^ 2 / 2)) :=
          Finset.sum_le_sum fun init _ =>
            mul_le_mul_of_nonneg_left (hstep init) ENNReal.toReal_nonneg
      _ ≤ Real.exp (c₁ * t ^ 2 / 2) * Real.exp (c₂ * t ^ 2 / 2) := by
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
      _ = Real.exp (↑(c₁ + c₂) * t ^ 2 / 2) := by
          rw [← Real.exp_add, NNReal.coe_add]
          ring_nf

end Cslib.Probability.PMF
