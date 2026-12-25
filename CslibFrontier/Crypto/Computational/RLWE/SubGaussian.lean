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
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Entrywise Sub-Gaussian Tail Bounds for Negacyclic Polynomial Laws

Reusable `ℓ_∞` union bounds for `Negacyclic ℤ d` polynomials, finite indexed families
`ι → Negacyclic ℤ d` (full or restricted to a subset `S : Finset ι`), and doubly indexed finite
families `ι → κ → Negacyclic ℤ d` whose coefficients are sampled independently from sub-Gaussian
laws via `Cslib.Probability.PMF.pi` (background: [Hoeffding1963], [Vershynin2018]).

## Scope

* `toOuterMeasure_polyOfCoeffLaw_le` wraps
  `Cslib.Probability.PMF.toOuterMeasure_map_pi_le_of_subgaussian` for `Negacyclic.ofCoeffs` on a
  single polynomial (`Fin d`).
* `toOuterMeasure_polyFamilyOfCoeffLaw_subset_le` bounds the entrywise `ℓ_∞` tail over any
  active subset `S : Finset ι` of an indexed family `ι → Negacyclic ℤ d`, paying only `S.card * d`
  and requiring sub-Gaussianity only on `S ×ˢ Finset.univ`; `toOuterMeasure_polyFamilyOfCoeffLaw_le`
  specializes it to `S = Finset.univ`, and `toOuterMeasure_polyMatrixOfCoeffLaw_le` curries
  `toOuterMeasure_polyFamilyOfCoeffLaw_le` over `ι × κ` for doubly indexed tables `ι → κ →
  Negacyclic ℤ d` (such as multi-key relinearization-key error tables `Fin n → Fin ℓ →
  Negacyclic ℤ d`).
* `toOuterMeasure_pi_bind_err_bad_le` wraps `Cslib.Probability.PMF.toOuterMeasure_pi_exists_le`
  to union-bound `n` independent mask-plus-integer-error key/ciphertext draws.
* No positivity assumption is required on `σ : ℝ≥0`; at `σ = 0`, Lean's division-by-zero
  convention gives `Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / 0) = 1`, yielding a valid trivial upper
  bound.

No `CslibFrontierResults/` entry is claimed.

## Main results

* `Cslib.Crypto.RLWE.toOuterMeasure_polyOfCoeffLaw_le`: entrywise `ℓ_∞` tail bound for a single
  `Negacyclic ℤ d` polynomial with independent sub-Gaussian coefficients.
* `Cslib.Crypto.RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_subset_le`: subset-restricted entrywise
  `ℓ_∞` tail bound over `i ∈ S` for a finite indexed family `ι → Negacyclic ℤ d`.
* `Cslib.Crypto.RLWE.toOuterMeasure_polyFamilyOfCoeffLaw_le`: full-index entrywise `ℓ_∞` tail
  bound for a finite indexed family `ι → Negacyclic ℤ d` (`S = Finset.univ` specialization).
* `Cslib.Crypto.RLWE.toOuterMeasure_polyMatrixOfCoeffLaw_le`: entrywise `ℓ_∞` tail bound for a
  doubly indexed finite family `ι → κ → Negacyclic ℤ d`.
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

/-- Subset-restricted entrywise `ℓ_∞` tail bound for a finite indexed family `ι → Negacyclic ℤ d`
sampled from independent sub-Gaussian integer coefficients on `S`: the probability that any
index `i ∈ S` has a coefficient exceeding `B` in absolute value is at most
`(S.card * d) * (2 * exp (-(B + 1)² / (2 * σ²)))`. -/
theorem toOuterMeasure_polyFamilyOfCoeffLaw_subset_le {ι : Type*} [Fintype ι] {d : ℕ}
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (S : Finset ι)
    (μ : ι × Fin d → PMF Ω) (val : Ω → ℤ) (σ : ℝ≥0) (B : ℕ)
    (hsub : ∀ i ∈ S, ∀ r : Fin d,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ (i, r)).toMeasure) :
    ((Probability.PMF.pi μ).map fun ω i =>
        Negacyclic.ofCoeffs fun r => val (ω (i, r))).toOuterMeasure
        {e | ¬ ∀ i ∈ S, ∀ r : Fin d, |(e i).coeffs r| ≤ (B : ℤ)} ≤
      Real.toNNReal (((S.card * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  classical
  let δ : ℝ := 2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2))
  let bad (idx : ι × Fin d) : Set Ω :=
    if idx.1 ∈ S then {x | ((B + 1 : ℕ) : ℝ) ≤ |(val x : ℝ)|} else ∅
  let φ : (ι × Fin d → Ω) → (ι → Negacyclic ℤ d) :=
    fun ω i => Negacyclic.ofCoeffs fun r => val (ω (i, r))
  have hsub_ev : φ ⁻¹' {e | ¬ ∀ i ∈ S, ∀ r : Fin d, |(e i).coeffs r| ≤ (B : ℤ)} ⊆
      {ω | ∃ idx, ω idx ∈ bad idx} := fun ω hω => by
    simp only [φ, Set.mem_preimage, Set.mem_ofPred_eq, not_forall] at hω
    obtain ⟨i, hi, r, hir⟩ := hω
    refine ⟨(i, r), ?_⟩
    simp only [bad, hi, ↓reduceIte, Set.mem_ofPred_eq]
    exact_mod_cast show (B : ℤ) + 1 ≤ |val (ω (i, r))| by omega
  have hmono : ((Probability.PMF.pi μ).map φ).toOuterMeasure
        {e | ¬ ∀ i ∈ S, ∀ r : Fin d, |(e i).coeffs r| ≤ (B : ℤ)} ≤
      (Probability.PMF.pi μ).toOuterMeasure {ω | ∃ idx, ω idx ∈ bad idx} := by
    rw [PMF.toOuterMeasure_map_apply]
    exact MeasureTheory.OuterMeasure.mono _ hsub_ev
  have hsum := Probability.PMF.toOuterMeasure_pi_exists_le μ bad
  ennreal_to_real at hmono hsum
  have hterm : ∑ idx : ι × Fin d, ((μ idx).toOuterMeasure (bad idx)).toReal ≤
      ((S.card * d : ℕ) : ℝ) * δ := by
    calc ∑ idx : ι × Fin d, ((μ idx).toOuterMeasure (bad idx)).toReal
        = ∑ idx ∈ S ×ˢ (Finset.univ : Finset (Fin d)),
            ((μ idx).toOuterMeasure {x | ((B + 1 : ℕ) : ℝ) ≤ |(val x : ℝ)|}).toReal := by
          have hfilt : (Finset.univ : Finset (ι × Fin d)).filter (fun idx => idx.1 ∈ S) =
              S ×ˢ (Finset.univ : Finset (Fin d)) := by
            ext ⟨i, r⟩
            simp
          rw [← hfilt, Finset.sum_filter]
          refine Finset.sum_congr rfl fun idx _ => ?_
          by_cases hi : idx.1 ∈ S <;> simp [bad, hi]
      _ ≤ ∑ _idx ∈ S ×ˢ (Finset.univ : Finset (Fin d)), δ :=
          Finset.sum_le_sum fun ⟨i, r⟩ hidx => by
            have hi : i ∈ S := (Finset.mem_product.mp hidx).1
            simpa only [δ, NNReal.coe_pow] using
              Probability.PMF.toOuterMeasure_abs_ge_toReal_le (μ (i, r))
                (fun x => (val x : ℝ)) (σ ^ 2) (Nat.cast_nonneg (B + 1)) (hsub i hi r)
      _ = ((S.card * d : ℕ) : ℝ) * δ := by
          simp [Finset.card_product, nsmul_eq_mul]
  rw [← ENNReal.ofReal_toReal (Probability.PMF.toOuterMeasure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal ((hmono.trans hsum).trans hterm)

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
  simpa only [Finset.mem_univ, true_implies, Finset.card_univ] using
    toOuterMeasure_polyFamilyOfCoeffLaw_subset_le Finset.univ μ val σ B fun i _ r => hsub (i, r)

/-- Entrywise `ℓ_∞` tail bound for a doubly indexed finite family `ι → κ → Negacyclic ℤ d` sampled
from independent sub-Gaussian integer coefficients with variance proxy `σ ^ 2`: the probability
that some coefficient of some entry exceeds `B` in absolute value is at most
`(Fintype.card ι * Fintype.card κ * d) * (2 * exp (-(B + 1)² / (2 * σ²)))`. -/
theorem toOuterMeasure_polyMatrixOfCoeffLaw_le {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ}
    {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : (ι × κ) × Fin d → PMF Ω) (val : Ω → ℤ) (σ : ℝ≥0) (B : ℕ)
    (hsub : ∀ p : (ι × κ) × Fin d,
      HasSubgaussianMGF (fun x => (val x : ℝ)) (σ ^ 2) (μ p).toMeasure) :
    ((Probability.PMF.pi μ).map fun ω i k =>
        Negacyclic.ofCoeffs fun r => val (ω ((i, k), r))).toOuterMeasure
        {e | ¬ ∀ i k r, |(e i k).coeffs r| ≤ (B : ℤ)} ≤
      Real.toNNReal (((Fintype.card ι * Fintype.card κ * d : ℕ) : ℝ) *
        (2 * Real.exp (-((B + 1 : ℕ) : ℝ) ^ 2 / (2 * (σ : ℝ) ^ 2)))) := by
  have h := toOuterMeasure_polyFamilyOfCoeffLaw_le (ι := ι × κ) μ val σ B hsub
  rw [PMF.toOuterMeasure_map_apply] at h ⊢
  simpa only [Fintype.card_prod, Set.preimage_ofPred_eq, Prod.forall] using h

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
