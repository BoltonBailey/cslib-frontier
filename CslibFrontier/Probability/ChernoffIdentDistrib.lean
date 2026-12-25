/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Probability.IdentDistrib
import CslibFrontier.Foundations.Probability.IndepExpSum
import Mathlib.Probability.Moments.Basic

/-!
# The Chernoff bound for sums of i.i.d. random variables

For independent real random variables `X₁, …, Xₙ` with the common law of `Y` and any `z ∈ (0, 1]`,
`Prob {X₁ + ⋯ + Xₙ ≤ θ n} ≤ (z ^ (-θ) · E[z ^ Y])ⁿ` [Roth2006], Proposition 4.20 (p. 139). The
variables are indexed by a finite set `s` of an arbitrary index type; only the family indexed by `s`
is assumed independent, and no measurability beyond the common law is required. Roth writes the
bound with `α_θ = inf_{z ∈ (0, 1]} z ^ (-θ) E[z ^ Y]`; since it holds for every `z`, it holds for
the infimum. The proof is Mathlib's Chernoff bound `ProbabilityTheory.measure_le_le_exp_mul_mgf` at
`t = log z ≤ 0`, with the moment generating function of the sum factoring under independence.

## Main results

* `Cslib.Probability.measureReal_sum_le_le_rpow_mul_integral`: the Chernoff bound of
  [Roth2006], Proposition 4.20.

## References

* [R. M. Roth, *Introduction to Coding Theory*, Notes on Chapter 4][Roth2006]
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory Real Finset

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **The Chernoff bound for i.i.d. sums** [Roth2006], Proposition 4.20 (p. 139). Let the `X i`,
`i ∈ s`, be independent with the common law of `Y`, and let `z ^ Y` be integrable for some
`z ∈ (0, 1]`. Then `Prob {∑_{i ∈ s} X i ≤ θ |s|} ≤ (z ^ (-θ) E[z ^ Y]) ^ |s|`. Only the family
indexed by `s` is assumed independent, and the common law supplies the a.e. measurability. Roth's
`α_θ` is the infimum of `z ^ (-θ) E[z ^ X]` over `z ∈ (0, 1]`; a `z` without the integrability
contributes `∞` to his infimum. -/
theorem measureReal_sum_le_le_rpow_mul_integral {ι : Type*} {X : ι → Ω → ℝ} {Y : Ω → ℝ}
    (s : Finset ι) (hind : iIndepFun (fun i : s => X i) μ)
    (hid : ∀ i ∈ s, IdentDistrib (X i) Y μ μ) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1)
    (hint : Integrable (fun ω => z ^ Y ω) μ) (θ : ℝ) :
    μ.real {ω | ∑ i ∈ s, X i ω ≤ θ * #s} ≤ (z ^ (-θ) * μ[fun ω => z ^ Y ω]) ^ #s := by
  have := hind.isProbabilityMeasure
  set t := log z
  have ht : t ≤ 0 := log_nonpos hz0.le hz1
  have hpow (x : ℝ) : z ^ x = exp (t * x) := rpow_def_of_pos hz0 x
  have hexp : Measurable fun x : ℝ => exp (t * x) := by fun_prop
  have hmeas (i : s) : AEMeasurable (X i) μ := (hid i i.property).aemeasurable_fst
  have hint' : ∀ i ∈ (univ : Finset s), Integrable (fun ω => exp (t * X i ω)) μ :=
    fun i _ => ((hid i i.property).comp hexp).integrable_iff.2
      (by simpa only [hpow, Function.comp_def] using hint)
  have hS : (∑ i : s, fun ω => X i ω) = ∑ i ∈ s, X i := by
    simpa using Finset.sum_coe_sort s X
  have hsum := measure_le_le_exp_mul_mgf (X := ∑ i ∈ s, X i) (θ * #s) ht
    (hS ▸ Cslib.ForMathlib.Probability.integrable_exp_mul_sum_of_aemeasurable hind hmeas hint')
  rw [← hS, hind.mgf_sum₀ hmeas, prod_congr rfl fun (i : s) _ =>
    mgf_congr_of_identDistrib _ _ (hid i i.property) t, prod_const, card_univ,
    Fintype.card_coe, hS] at hsum
  simp only [Finset.sum_apply] at hsum
  refine hsum.trans_eq ?_
  rw [mul_pow, hpow, ← exp_natCast_mul]
  congr 1
  · ring_nf
  · simp only [mgf, hpow]

end Cslib.Probability
