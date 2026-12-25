/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Init
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.Moments.SubGaussian

import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.SubGaussian

/-!
# Entrywise Sub-Gaussian Tail Bounds for Negacyclic Polynomial Laws

Reusable `ℓ_∞` union bounds for `Negacyclic ℤ d` polynomials and finite indexed families
`ι → Negacyclic ℤ d` whose coefficients are sampled independently from sub-Gaussian laws via
`Cslib.Probability.PMF.pi` (background: [Hoeffding1963], [Vershynin2018]).

## Scope

* The first two results wrap `Cslib.Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian` for
  `Negacyclic.ofCoeffs`, covering single polynomials (`Fin d`) and arbitrary finite indexed
  families (`ι × Fin d`, including vectors of polynomials and multi-key key-switching error
  tables `Fin n × Fin ℓ`).
* `toOuterMeasure_pi_bind_err_bad_le` wraps `Cslib.Probability.PMF.toOuterMeasure_pi_exists_le`
  to union-bound `n` independent mask-plus-integer-error key/ciphertext draws.
* No positivity assumption is required on `σ : ℝ≥0`; at `σ = 0`, Lean's division-by-zero
  convention gives `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, yielding a valid trivial upper
  bound.

No `CslibFrontierResults/` entry is claimed.

## Main results

* `Cslib.Crypto.RLWE.toOuterMeasure_polyOfCoeffLaw_le`: entrywise `ℓ_∞` tail bound for a single
  `Negacyclic ℤ d` polynomial with independent sub-Gaussian coefficients.
* `Cslib.Crypto.RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le`: entrywise `ℓ_∞` tail bound for a
  finite indexed family `ι → Negacyclic ℤ d` with independent sub-Gaussian coefficients.
* `Cslib.Crypto.RLWE.toOuterMeasure_pi_bind_err_bad_le`: product union bound over `n`
  independent draws pairing a value from `maskLaw j` with an `ℓ_∞`-bounded integer-error draw.

## References

Background references only.

* [W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*][Hoeffding1963],
  Journal of the American Statistical Association 58(301), 1963, pp. 13--30.
* [R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*][Vershynin2018], Cambridge Series in Statistical and Probabilistic Mathematics,
  vol. 47, Cambridge University Press, 2018.
-/

public section

namespace Cslib.Crypto.RLWE

open ProbabilityTheory
open scoped NNReal

/-- Entrywise `ℓ_∞` tail bound for a `Negacyclic ℤ d` polynomial sampled from independent
sub-Gaussian integer coefficients with variance proxy `σ ^ 2`: the probability that some
coefficient exceeds `B` in absolute value is at most
`d * (2 * exp (-(B + 1)² / (2 * σ²)))`. -/
theorem toOuterMeasure_polyOfCoeffLaw_le {d : ℕ} {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Fin d → PMF Ω) (val : Ω → ℤ) (σ : ℝ≥0) (B : ℕ)
    (hsub : ∀ r : Fin d, HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ r).toMeasure) :
    ((Probability.PMF.pi μ).map fun ω => Negacyclic.ofCoeffs fun r => val (ω r)).toOuterMeasure
        {p | ¬ ∀ r : Fin d, |p.coeffs r| ≤ (B : ℤ)} ≤
      Real.toNNReal ((d : ℝ) * (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  simpa only [Fintype.card_fin] using
    Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ val σ B hsub
      (fun ω => Negacyclic.ofCoeffs fun r => val (ω r))
      {p | ¬ ∀ r : Fin d, |p.coeffs r| ≤ (B : ℤ)}
      (fun ω hω hall => hω fun r => by simpa only [Negacyclic.coeffs_ofCoeffs] using hall r)

/-- Entrywise `ℓ_∞` tail bound for a finite indexed family `ι → Negacyclic ℤ d` sampled from
independent sub-Gaussian integer coefficients with variance proxy `σ ^ 2`: the probability that
some coefficient of some polynomial exceeds `B` in absolute value is at most
`(Fintype.card ι * d) * (2 * exp (-(B + 1)² / (2 * σ²)))`. -/
theorem toOuterMeasure_polyFamilyOfCoeffLaw_le {ι : Type*} [Fintype ι] {d : ℕ} {Ω : Type*}
    [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : ι × Fin d → PMF Ω) (val : Ω → ℤ) (σ : ℝ≥0) (B : ℕ)
    (hsub : ∀ p : ι × Fin d,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ p).toMeasure) :
    ((Probability.PMF.pi μ).map fun ω i =>
        Negacyclic.ofCoeffs fun r => val (ω (i, r))).toOuterMeasure
        {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B : ℤ)} ≤
      Real.toNNReal (((Fintype.card ι * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  simpa only [Fintype.card_prod, Fintype.card_fin] using
    Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian μ val σ B hsub
      (fun ω i => Negacyclic.ofCoeffs fun r => val (ω (i, r)))
      {e | ¬ ∀ i r, |(e i).coeffs r| ≤ (B : ℤ)}
      (fun ω hω hall => hω fun i r => by
        simpa only [Negacyclic.coeffs_ofCoeffs] using hall (i, r))

/-- Product union bound over `n` independent draws pairing a value from `maskLaw j` with an integer
error polynomial from `errLaw` satisfying `P j (f j a e) e`: if `errLaw` exceeds `B` with
probability at most `δ`, then some coordinate fails to have a `B`-bounded witness with probability
at most `n * δ`. -/
theorem toOuterMeasure_pi_bind_err_bad_le {n d : ℕ} {α β : Type*} [Finite β]
    (maskLaw : Fin n → PMF α) (errLaw : PMF (Negacyclic ℤ d)) (B : ℕ) {δ : ℝ≥0}
    (herr : errLaw.toOuterMeasure {e | ¬ ∀ k, |e.coeffs k| ≤ (B : ℤ)} ≤ δ)
    (f : Fin n → α → Negacyclic ℤ d → β) (P : Fin n → β → Negacyclic ℤ d → Prop)
    (hf : ∀ j a e, P j (f j a e) e) :
    (Probability.PMF.pi fun j : Fin n =>
      (maskLaw j).bind fun a => errLaw.bind fun e => PMF.pure (f j a e)).toOuterMeasure
        {x | ¬ ∀ j, ∃ e, P j (x j) e ∧ ∀ k, |e.coeffs k| ≤ (B : ℤ)} ≤
      ((n : ℝ≥0) * δ : ℝ≥0) := by
  let bad (j : Fin n) : Set β := {y | ¬ ∃ e, P j y e ∧ ∀ k, |e.coeffs k| ≤ (B : ℤ)}
  have hsub : {x : Fin n → β | ¬ ∀ j, ∃ e, P j (x j) e ∧ ∀ k, |e.coeffs k| ≤ (B : ℤ)} ⊆
      {x | ∃ j, x j ∈ bad j} := fun _ h => not_forall.mp h
  refine (MeasureTheory.OuterMeasure.mono _ hsub).trans
    ((Probability.PMF.toOuterMeasure_pi_exists_le _ bad).trans ?_)
  have hcoord (j : Fin n) :
      ((maskLaw j).bind fun a =>
        errLaw.bind fun e => PMF.pure (f j a e)).toOuterMeasure (bad j) ≤ (δ : ENNReal) := by
    refine Probability.PMF.toOuterMeasure_bind_le _ _ _ fun a =>
      (Probability.PMF.toOuterMeasure_bind_le_add errLaw _ _ _ 0 fun e _ he => ?_).trans
        (by simpa only [add_zero] using herr)
    have hmem : f j a e ∉ bad j := not_not.mpr ⟨e, hf j a e, not_not.mp he⟩
    simp only [PMF.toOuterMeasure_pure_apply, ite_eq_right hmem, le_rfl]
  calc ∑ j : Fin n, _ ≤ ∑ _j : Fin n, (δ : ENNReal) := Finset.sum_le_sum fun j _ => hcoord j
    _ = (((n : ℝ≥0) * δ : ℝ≥0) : ENNReal) := by simp

end Cslib.Crypto.RLWE
