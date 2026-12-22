/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.DensityMatrix.GentleMeasurement
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gentle Sequential Shadow Tomography

This module formalizes Aaronson's gentle sequential shadow tomography algorithms
([Aaronson2018], `arXiv:1711.01053v2`), building on sequential gentle-measurement disturbance and
post-selection bounds in `CslibFrontier.Foundations.Quantum.DensityMatrix.GentleMeasurement`:

## Main definitions

* `Cslib.Quantum.productOutcomeEffect`, `Cslib.Quantum.thresholdEffect`: collective `k`-copy
  product and threshold two-outcome POVM effects.
* `Cslib.Quantum.aaronsonShadowCopies`: copy-block schedule `max 1 ⌈2 log(8M²/δ²) / ε²⌉₊` for
  Proposition 20 promise shadow tomography.
* `Cslib.Quantum.avgMarginalAccept`, `Cslib.Quantum.aaronsonStepEffect`,
  `Cslib.Quantum.aaronsonAdaptiveEffects`, `Cslib.Quantum.IsAaronsonMistakeSeq`: adaptive
  maximally-mixed marginal predictors and post-selected threshold measurement schedules for §5.

## Main results

* `Cslib.Quantum.aaronsonShadowCopies_le`: explicit `≤ 12 log(M/δ) / ε²` copy-count bound.
* `Cslib.Quantum.aaronson_gentleShadowTomography_promise` ([Aaronson2018], §6.2 Proposition 20,
  pp. 24–25): simultaneous threshold decision on `M` two-outcome measurements with joint success
  probability `≥ 1 - δ`, copy budget `≤ 12 log(M/δ) / ε²`, and trace disturbance `≤ 2 δ / √M`.
* `Cslib.Quantum.avgMarginalAccept_invCard_smul_one`,
  `Cslib.Quantum.aaronsonStepEffect_contraction_le`,
  `Cslib.Quantum.aaronsonAdaptiveEffects_seqAcceptProb_le`,
  `Cslib.Quantum.aaronson_postSelectShadowTomography_rounds_le` ([Aaronson2018], §5 Main Result,
  pp. 16–18): maximally-mixed marginal expectation `|ι|⁻¹ Re Tr(E)`, correlated Markov contraction
  `≤ 1 - ε/5` per step (p. 17), and post-selection iteration cap `≤ 5 (q log |ι| + log 2) / ε`
  (pp. 17–18, conditioned on `16 * steps.length * exp(-q ε² / 8) ≤ 1`).

## References

* [S. Aaronson, *Shadow tomography of quantum states*][Aaronson2018].
-/

set_option autoImplicit false

open scoped ComplexOrder

namespace Cslib.Quantum

open Cslib.Probability

public section

section AaronsonGentleShadowTomography

open Matrix
open scoped MatrixOrder

/-- Collective `k`-copy product-outcome POVM effect `⨂_{j < k} (if b j then Λ else 1 - Λ)`. -/
@[expose] def productOutcomeEffect {ι : Type*} [DecidableEq ι] {k : ℕ} (Λ : Matrix ι ι ℂ)
    (b : Fin k → Bool) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  productDensity fun j => if b j then Λ else 1 - Λ

/-- Each collective product effect `productOutcomeEffect Λ b` is positive semidefinite when
`0 ≤ Λ ≤ 1`. -/
theorem productOutcomeEffect_posSemidef {ι : Type*} [Finite ι] [DecidableEq ι] {k : ℕ}
    {Λ : Matrix ι ι ℂ} (hΛ : Λ.PosSemidef ∧ (1 - Λ).PosSemidef) (b : Fin k → Bool) :
    (productOutcomeEffect Λ b).PosSemidef :=
  posSemidef_productDensity _ fun j => by cases b j <;> simp [hΛ.1, hΛ.2]

/-- Completeness of collective product outcomes:
`∑ b : Fin k → Bool, productOutcomeEffect Λ b = 1`. -/
theorem sum_productOutcomeEffect {ι : Type*} [DecidableEq ι] (k : ℕ) (Λ : Matrix ι ι ℂ) :
    ∑ b : Fin k → Bool, productOutcomeEffect Λ b = 1 := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [productOutcomeEffect, productDensity_apply]
  have hps : (∑ b : Fin k → Bool,
        ∏ j : Fin k, (if b j = true then Λ else 1 - Λ) (x j) (y j)) =
      ∏ j : Fin k, ∑ c : Bool, (if c = true then Λ else 1 - Λ) (x j) (y j) :=
    (Fintype.prod_sum fun j (c : Bool) => (if c = true then Λ else 1 - Λ) (x j) (y j)).symm
  rw [hps]
  have hcoord (j : Fin k) :
      (∑ c : Bool, (if c then Λ else 1 - Λ) (x j) (y j)) = (1 : Matrix ι ι ℂ) (x j) (y j) := by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, Matrix.sub_apply, Matrix.one_apply]
    ring
  simp_rw [hcoord, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · rw [ite_eq_right fun h' => absurd h' h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- Threshold collective two-outcome POVM effect summing `productOutcomeEffect Λ b` over all
Boolean outcome vectors `b : Fin k → Bool` satisfying `P b`. -/
@[expose] def thresholdEffect {ι : Type*} [DecidableEq ι] (k : ℕ) (Λ : Matrix ι ι ℂ)
    (P : (Fin k → Bool) → Prop) [DecidablePred P] :
    Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  ∑ b ∈ Finset.univ.filter P, productOutcomeEffect Λ b

/-- `thresholdEffect k Λ P` and `1 - thresholdEffect k Λ P` are valid two-outcome POVM effects. -/
theorem thresholdEffect_isEffect {ι : Type*} [Finite ι] [DecidableEq ι] (k : ℕ)
    {Λ : Matrix ι ι ℂ} (hΛ : Λ.PosSemidef ∧ (1 - Λ).PosSemidef)
    (P : (Fin k → Bool) → Prop) [DecidablePred P] :
    (thresholdEffect k Λ P).PosSemidef ∧ (1 - thresholdEffect k Λ P).PosSemidef := by
  refine ⟨Finset.sum_induction _ (fun M => Matrix.PosSemidef M) (fun _ _ ha hb => ha.add hb)
    Matrix.PosSemidef.zero (fun b _ => productOutcomeEffect_posSemidef hΛ b), ?_⟩
  have hcompl : 1 - thresholdEffect k Λ P =
      ∑ b ∈ Finset.univ.filter (fun b => ¬ P b), productOutcomeEffect Λ b := by
    have hsplit : ∑ b : Fin k → Bool, productOutcomeEffect Λ b =
        thresholdEffect k Λ P +
          ∑ b ∈ Finset.univ.filter (fun b => ¬ P b), productOutcomeEffect Λ b := by
      simpa only [thresholdEffect] using (Finset.sum_filter_add_sum_filter_not Finset.univ P _).symm
    rw [← sum_productOutcomeEffect k Λ, hsplit]
    abel
  rw [hcompl]
  exact Finset.sum_induction _ (fun M => Matrix.PosSemidef M) (fun _ _ ha hb => ha.add hb)
    Matrix.PosSemidef.zero (fun b _ => productOutcomeEffect_posSemidef hΛ b)

private theorem re_trace_effect_mul_density_mem_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Λ ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hΛ : Λ.PosSemidef ∧ (1 - Λ).PosSemidef) :
    0 ≤ (Λ * ρ).trace.re ∧ (Λ * ρ).trace.re ≤ 1 := by
  have h0 : 0 ≤ (Λ * ρ).trace.re := hΛ.1.re_trace_mul_nonneg hρ.posSemidef
  have h1 : 0 ≤ ((1 - Λ) * ρ).trace.re := hΛ.2.re_trace_mul_nonneg hρ.posSemidef
  rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.trace_eq_one, Complex.sub_re,
    Complex.one_re] at h1
  exact ⟨h0, by linarith⟩

private theorem trace_productOutcomeEffect_mul_productDensity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) {Λ ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (hΛ : Λ.PosSemidef ∧ (1 - Λ).PosSemidef) (b : Fin k → Bool) :
    (productOutcomeEffect Λ b * productDensity (fun _ => ρ)).trace.re =
      ((PMF.pi fun _ : Fin k =>
        PMF.coin ⟨(Λ * ρ).trace.re, re_trace_effect_mul_density_mem_unit hρ hΛ⟩) b).toReal := by
  let p := (Λ * ρ).trace.re
  have htr : (productOutcomeEffect Λ b * productDensity (fun _ => ρ)).trace =
      ∏ j : Fin k, if b j then (p : ℂ) else (1 - p : ℂ) := by
    have hre1 : (p : ℂ) = (Λ * ρ).trace :=
      Cslib.ForMathlib.Matrix.IsHermitian.ofReal_re_trace_mul hΛ.1.isHermitian
        hρ.posSemidef.isHermitian
    have hre0 : ((1 - p : ℝ) : ℂ) = ((1 - Λ) * ρ).trace := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, hre1, sub_mul, Matrix.one_mul, Matrix.trace_sub,
        hρ.trace_eq_one]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, productOutcomeEffect,
      productDensity_apply]
    have hrow (x : Fin k → ι) :
        (∑ y : Fin k → ι, (∏ j : Fin k, (if b j then Λ else 1 - Λ) (x j) (y j)) *
            ∏ j : Fin k, ρ (y j) (x j)) =
          ∏ j : Fin k, ((if b j then Λ else 1 - Λ) * ρ) (x j) (x j) := by
      simp_rw [← Finset.prod_mul_distrib, Matrix.mul_apply]
      exact (Fintype.prod_sum fun j z => (if b j then Λ else 1 - Λ) (x j) z * ρ z (x j)).symm
    simp_rw [hrow]
    have hsum_tr : (∑ x : Fin k → ι, ∏ j : Fin k, ((if b j then Λ else 1 - Λ) * ρ) (x j) (x j)) =
        ∏ j : Fin k, ∑ z : ι, ((if b j then Λ else 1 - Λ) * ρ) z z :=
      (Fintype.prod_sum fun j z => ((if b j then Λ else 1 - Λ) * ρ) z z).symm
    rw [hsum_tr]
    refine Finset.prod_congr rfl fun j _ => ?_
    cases hj : b j
    · simp only [Bool.false_eq_true, ↓reduceIte]
      change ((1 - Λ) * ρ).trace = 1 - (p : ℂ)
      rw [← hre0, Complex.ofReal_sub, Complex.ofReal_one]
    · simp only [↓reduceIte]
      change (Λ * ρ).trace = (p : ℂ)
      exact hre1.symm
  rw [htr, PMF.pi_apply, ENNReal.toReal_prod]
  have hreal : (∏ j : Fin k, if b j then (p : ℂ) else (1 - p : ℂ)) =
      ((∏ j : Fin k, if b j then p else 1 - p : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun j _ => by cases b j <;> simp
  rw [hreal, Complex.ofReal_re]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [PMF.coin_apply_toReal]

private theorem trace_thresholdEffect_mul_productDensity_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) {Λ ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (hΛ : Λ.PosSemidef ∧ (1 - Λ).PosSemidef) (P : (Fin k → Bool) → Prop) [DecidablePred P] :
    (thresholdEffect k Λ P * productDensity (fun _ => ρ)).trace.re =
      ((PMF.pi fun _ : Fin k =>
        PMF.coin ⟨(Λ * ρ).trace.re, re_trace_effect_mul_density_mem_unit hρ hΛ⟩).toOuterMeasure
        {b | P b}).toReal := by
  rw [thresholdEffect, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  simp_rw [trace_productOutcomeEffect_mul_productDensity k hρ hΛ]
  rw [← ENNReal.toReal_sum (fun b _ => PMF.apply_ne_top _ b),
    show ({b : Fin k → Bool | P b} : Set (Fin k → Bool)) = ↑(Finset.univ.filter P) by
      ext b
      simp,
    PMF.toOuterMeasure_apply_finset]

private theorem thresholdEffect_hoeffding_far_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 0 < k) {Λ ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (hΛ : Λ.PosSemidef ∧ (1 - Λ).PosSemidef)
    (Q : (Fin k → Bool) → Prop) [DecidablePred Q] {δ : ℝ} (hδ : 0 ≤ δ)
    (hsub : ∀ b : Fin k → Bool, Q b →
      δ * k ≤ |((Finset.univ.filter fun t => b t = true).card : ℝ) - k * (Λ * ρ).trace.re|) :
    (thresholdEffect k Λ Q * productDensity (fun _ => ρ)).trace.re ≤
      2 * Real.exp (-2 * (k : ℝ) * δ ^ 2) := by
  let μ := PMF.coin ⟨(Λ * ρ).trace.re, re_trace_effect_mul_density_mem_unit hρ hΛ⟩
  rw [trace_thresholdEffect_mul_productDensity_eq k hρ hΛ Q]
  let P := PMF.pi fun _ : Fin k => μ
  have hset : {b : Fin k → Bool | Q b} ⊆
      {b | δ * k ≤
        |((Finset.univ.filter fun t => b t = true).card : ℝ) - k * (μ true).toReal|} := by
    intro b hb
    rw [Set.mem_ofPred_eq] at hb ⊢
    simpa [μ, PMF.coin_apply_toReal] using hsub b hb
  have hmono : P.toOuterMeasure {b : Fin k → Bool | Q b} ≤
      P.toOuterMeasure {b | δ * k ≤
        |((Finset.univ.filter fun t => b t = true).card : ℝ) - k * (μ true).toReal|} :=
    P.toOuterMeasure.mono hset
  ennreal_to_real at hmono
  refine hmono.trans ?_
  have hhoeff := PMF.iid_bool_count_far_le hk μ (by positivity : 0 ≤ δ * k)
  refine hhoeff.trans_eq ?_
  congr 2
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  field_simp [hk_ne]

private theorem thresholdEffect_hoeffding_accept_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 0 < k) {Λ ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (hΛ : Λ.PosSemidef ∧ (1 - Λ).PosSemidef) {c ε : ℝ} (hε : 0 < ε)
    (hρc : c ≤ (Λ * ρ).trace.re) :
    ((1 - thresholdEffect k Λ fun b => (c - ε / 2) * k ≤
        ((Finset.univ.filter fun t => b t = true).card : ℝ)) *
      productDensity (fun _ => ρ)).trace.re ≤ 2 * Real.exp (-(k : ℝ) * ε ^ 2 / 2) := by
  let Q : (Fin k → Bool) → Prop :=
    fun b => ((Finset.univ.filter fun t => b t = true).card : ℝ) < (c - ε / 2) * k
  have hcompl : 1 - thresholdEffect k Λ (fun b => (c - ε / 2) * k ≤
        ((Finset.univ.filter fun t => b t = true).card : ℝ)) = thresholdEffect k Λ Q := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k → Bool))
      (fun b => (c - ε / 2) * k ≤ ((Finset.univ.filter fun t => b t = true).card : ℝ))
      (productOutcomeEffect Λ)).symm
    rw [← sum_productOutcomeEffect k Λ, hsplit]
    have hQ : Finset.univ.filter (fun b => ¬ (c - ε / 2) * k ≤
        ((Finset.univ.filter fun t => b t = true).card : ℝ)) = Finset.univ.filter Q := by
      ext b
      simp [Q]
    rw [thresholdEffect, thresholdEffect, hQ]
    abel
  rw [hcompl]
  refine (thresholdEffect_hoeffding_far_le hk hρ hΛ Q (by positivity : 0 ≤ ε / 2) fun b hb => by
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact le_abs.mpr (Or.inr (by nlinarith))).trans_eq ?_
  congr 2
  ring

private theorem thresholdEffect_hoeffding_reject_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} (hk : 0 < k) {Λ ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (hΛ : Λ.PosSemidef ∧ (1 - Λ).PosSemidef) {c ε : ℝ} (hε : 0 < ε)
    (hρc : (Λ * ρ).trace.re ≤ c - ε) :
    (thresholdEffect k Λ (fun b => (c - ε / 2) * k ≤
        ((Finset.univ.filter fun t => b t = true).card : ℝ)) *
      productDensity (fun _ => ρ)).trace.re ≤ 2 * Real.exp (-(k : ℝ) * ε ^ 2 / 2) := by
  refine (thresholdEffect_hoeffding_far_le hk hρ hΛ _ (by positivity : 0 ≤ ε / 2) fun b hb => by
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact (le_abs_self _).trans' (by nlinarith)).trans_eq ?_
  congr 2
  ring

/-- Copy-block size `k ≥ 1` for Aaronson (2018) Proposition 20 sequential gentle promise
tomography. -/
noncomputable def aaronsonShadowCopies (M : ℕ) (ε δ : ℝ) : ℕ :=
  max 1 ⌈2 * Real.log (8 * (M : ℝ) ^ 2 / δ ^ 2) / ε ^ 2⌉₊

/-- Specification equation for `aaronsonShadowCopies`. -/
@[simp] theorem aaronsonShadowCopies_eq (M : ℕ) (ε δ : ℝ) :
    aaronsonShadowCopies M ε δ = max 1 ⌈2 * Real.log (8 * (M : ℝ) ^ 2 / δ ^ 2) / ε ^ 2⌉₊ := by
  rfl

/-- Explicit upper bound `aaronsonShadowCopies M ε δ ≤ 12 * log (M / δ) / ε^2` under `0 < ε ≤ 1`,
`0 < δ`, and `2 * δ ≤ M`. -/
theorem aaronsonShadowCopies_le {M : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hδ : 0 < δ) (hMδ : 2 * δ ≤ (M : ℝ)) :
    (aaronsonShadowCopies M ε δ : ℝ) ≤ 12 * Real.log ((M : ℝ) / δ) / ε ^ 2 := by
  have hMpos : (0 : ℝ) < M := by linarith
  have hlog2 : Real.log 2 ≤ Real.log ((M : ℝ) / δ) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hδ).mpr hMδ)
  have hlog8 : Real.log (8 * (M : ℝ) ^ 2 / δ ^ 2) =
      3 * Real.log 2 + 2 * Real.log ((M : ℝ) / δ) := by
    rw [show 8 * (M : ℝ) ^ 2 / δ ^ 2 = 2 ^ 3 * ((M : ℝ) / δ) ^ 2 by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    ring
  have hlog_le : Real.log (8 * (M : ℝ) ^ 2 / δ ^ 2) ≤ 5 * Real.log ((M : ℝ) / δ) := by linarith
  have h1_le : (1 : ℝ) ≤ 2 * Real.log ((M : ℝ) / δ) / ε ^ 2 := by
    have hlt : (1 : ℝ) < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    exact (one_le_div (sq_pos_of_pos hε)).mpr (by linarith)
  have harg_nn : 0 ≤ 2 * Real.log (8 * (M : ℝ) ^ 2 / δ ^ 2) / ε ^ 2 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : 0 ≤ Real.log (8 * (M : ℝ) ^ 2 / δ ^ 2) := by linarith
    positivity
  rw [aaronsonShadowCopies_eq, Nat.cast_max, Nat.cast_one]
  have hmul6 : 12 * Real.log ((M : ℝ) / δ) / ε ^ 2 =
      6 * (2 * Real.log ((M : ℝ) / δ) / ε ^ 2) := by ring
  refine max_le (by linarith) ?_
  have hceil := (Nat.ceil_lt_add_one harg_nn).le
  have hdiv : 2 * Real.log (8 * (M : ℝ) ^ 2 / δ ^ 2) / ε ^ 2 ≤
      10 * Real.log ((M : ℝ) / δ) / ε ^ 2 :=
    div_le_div_of_nonneg_right (by linarith) (sq_nonneg ε)
  have hsum12 : 10 * Real.log ((M : ℝ) / δ) / ε ^ 2 + 2 * Real.log ((M : ℝ) / δ) / ε ^ 2 =
      12 * Real.log ((M : ℝ) / δ) / ε ^ 2 := by ring
  linarith

/-- **Sequential Gentle Shadow Tomography (Promise Version)** ([Aaronson2018], §6.2 Proposition 20,
pp. 24–25): given an unknown state `ρ` on `ℂ^ι`, `M` two-outcome measurements `E m`
(`0 ≤ E m ≤ 1`), and thresholds `c m : ℝ` under the promise that for every `m`, either
`Re Tr(E m * ρ) ≥ c m` or `Re Tr(E m * ρ) ≤ c m - ε`, applying the sequential collective threshold
measurements `Λs` on `k = aaronsonShadowCopies M ε δ` copies `ρ^{⊗ k}` correctly decides every
`m ∈ Fin M` simultaneously with joint probability at least `1 - δ` while using
`k ≤ 12 * Real.log (M / δ) / ε ^ 2` copies (under `0 < ε ≤ 1`, `0 < δ`, `2 * δ ≤ M`, which forces
`M ≥ 1`); moreover whenever `δ ≤ 1`, post-selection disturbs `ρ^{⊗ k}` in trace distance by at
most `2 * δ / √M`. -/
theorem aaronson_gentleShadowTomography_promise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ) {M : ℕ}
    (E : Fin M → Matrix ι ι ℂ) (hE : ∀ m : Fin M, (E m).PosSemidef ∧ (1 - E m).PosSemidef)
    (c : Fin M → ℝ) {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hMδ : 2 * δ ≤ (M : ℝ))
    (hpromise : ∀ m : Fin M, c m ≤ (E m * ρ).trace.re ∨ (E m * ρ).trace.re ≤ c m - ε) :
    let k := aaronsonShadowCopies M ε δ
    let A (m : Fin M) := thresholdEffect k (E m) fun b =>
      (c m - ε / 2) * k ≤ ((Finset.univ.filter fun t => b t = true).card : ℝ)
    let Λs := List.ofFn fun m : Fin M =>
      if c m ≤ (E m * ρ).trace.re then A m else 1 - A m
    1 - δ ≤ seqAcceptProb Λs (productDensity fun _ => ρ) ∧
      (k : ℝ) ≤ 12 * Real.log ((M : ℝ) / δ) / ε ^ 2 ∧
      (δ ≤ 1 →
        traceDistance (productDensity fun _ => ρ)
            (postMeasureSeq Λs (productDensity fun _ => ρ)) ≤
          2 * δ / Real.sqrt (M : ℝ)) := by
  intro k A Λs
  have hMpos : (0 : ℝ) < M := by linarith
  have hk_pos : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)
  have hk_mul : Real.log (8 * (M : ℝ) ^ 2 / δ ^ 2) ≤ (k : ℝ) * ε ^ 2 / 2 := by
    have hk_bound : 2 * Real.log (8 * (M : ℝ) ^ 2 / δ ^ 2) / ε ^ 2 ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    linarith [(div_le_iff₀ (sq_pos_of_pos hε)).mp hk_bound]
  have htail : 2 * Real.exp (-(k : ℝ) * ε ^ 2 / 2) ≤ δ ^ 2 / (4 * (M : ℝ) ^ 2) := by
    have hexp : Real.exp (-(k : ℝ) * ε ^ 2 / 2) ≤
        Real.exp (-Real.log (8 * (M : ℝ) ^ 2 / δ ^ 2)) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at hexp
    have hmul : 2 * (δ ^ 2 / (8 * (M : ℝ) ^ 2)) = δ ^ 2 / (4 * (M : ℝ) ^ 2) := by ring
    linarith
  have hρk : IsDensityMatrix (productDensity fun _ : Fin k => ρ) :=
    isDensityMatrix_productDensity _ (fun _ => hρ)
  have hΛs_eff : ∀ Λ ∈ Λs, Λ.PosSemidef ∧ (1 - Λ).PosSemidef := by
    rintro Λ hΛ
    rcases List.mem_ofFn.mp hΛ with ⟨m, rfl⟩
    have hA := thresholdEffect_isEffect k (hE m)
      (fun b => (c m - ε / 2) * k ≤ ((Finset.univ.filter fun t => b t = true).card : ℝ))
    split_ifs
    · exact hA
    · exact ⟨hA.2, by simpa only [sub_sub_cancel] using hA.1⟩
  have hfail (Λ : Matrix (Fin k → ι) (Fin k → ι) ℂ) (hΛ : Λ ∈ Λs) :
      1 - δ ^ 2 / (4 * (M : ℝ) ^ 2) ≤ (Λ * productDensity fun _ => ρ).trace.re := by
    rcases List.mem_ofFn.mp hΛ with ⟨m, rfl⟩
    by_cases hplus : c m ≤ (E m * ρ).trace.re
    · have hrej := (thresholdEffect_hoeffding_accept_le hk_pos hρ (hE m) hε hplus).trans htail
      rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, hρk.trace_eq_one, Complex.sub_re,
        Complex.one_re] at hrej
      simp only [hplus, ↓reduceIte]
      linarith
    · simpa only [hplus, ↓reduceIte, sub_mul, Matrix.one_mul, Matrix.trace_sub, hρk.trace_eq_one,
        Complex.sub_re, Complex.one_re, sub_le_sub_iff_left] using
        (thresholdEffect_hoeffding_reject_le hk_pos hρ (hE m) hε
          ((hpromise m).resolve_left hplus)).trans htail
  have hlen : Λs.length = M := List.length_ofFn
  have hacc : 1 - δ ≤ seqAcceptProb Λs (productDensity fun _ => ρ) := by
    have hq := seqAcceptProb_ge_one_sub_two_mul_sqrt hρk Λs hΛs_eff hfail
    have hsqrt : Real.sqrt (δ ^ 2 / (4 * (M : ℝ) ^ 2)) = δ / (2 * (M : ℝ)) := by
      rw [show δ ^ 2 / (4 * (M : ℝ) ^ 2) = (δ / (2 * (M : ℝ))) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    rw [hlen, hsqrt, show 2 * (M : ℝ) * (δ / (2 * (M : ℝ))) = δ by field_simp [hMpos.ne']] at hq
    exact hq
  refine ⟨hacc, aaronsonShadowCopies_le hε hε1 hδ hMδ, fun hδ1 => ?_⟩
  have hgentle : 4 * (Λs.length : ℝ) * (δ ^ 2 / (4 * (M : ℝ) ^ 2)) < 1 := by
    rw [hlen, show 4 * (M : ℝ) * (δ ^ 2 / (4 * (M : ℝ) ^ 2)) = δ ^ 2 / M by
      field_simp [hMpos.ne'], div_lt_one hMpos]
    nlinarith [sq_nonneg δ]
  have htd := (traceDistance_postMeasureSeq_le_of_uniform_gentle hρk Λs hΛs_eff hfail hgentle).2.2.2
  refine htd.trans_eq ?_
  rw [hlen, show (M : ℝ) * (δ ^ 2 / (4 * (M : ℝ) ^ 2)) = (δ / (2 * Real.sqrt (M : ℝ))) ^ 2 by
      rw [div_pow, mul_pow, Real.sq_sqrt hMpos.le]
      field_simp [hMpos.ne']
      ring,
    Real.sqrt_sq (by positivity)]
  ring

private theorem productDensity_update_one_sub {ι : Type*} [DecidableEq ι] {q : ℕ}
    (j : Fin q) (Λ : Matrix ι ι ℂ) :
    productDensity (Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j (1 - Λ)) =
      1 - productDensity (Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j Λ) := by
  ext x y
  rw [Matrix.sub_apply, productDensity_apply, productDensity_apply]
  have h1 : (1 : Matrix (Fin q → ι) (Fin q → ι) ℂ) x y =
      ∏ i : Fin q, (1 : Matrix ι ι ℂ) (x i) (y i) := by
    rw [Matrix.one_apply]
    by_cases h : x = y
    · subst h
      simp
    · rw [ite_eq_right fun h' => absurd h' h]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])).symm
  rw [h1, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hother (i : Fin q) (hi : i ∈ Finset.univ.erase j) :
      Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j (1 - Λ) i (x i) (y i) =
          (1 : Matrix ι ι ℂ) (x i) (y i) ∧
        Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j Λ i (x i) (y i) =
          (1 : Matrix ι ι ℂ) (x i) (y i) := by
    have hij := (Finset.mem_erase.mp hi).1
    simp [Function.update_of_ne hij]
  have hp1 : ∏ i ∈ Finset.univ.erase j,
      Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j (1 - Λ) i (x i) (y i) =
      ∏ i ∈ Finset.univ.erase j, (1 : Matrix ι ι ℂ) (x i) (y i) :=
    Finset.prod_congr rfl fun i hi => (hother i hi).1
  have hp2 : ∏ i ∈ Finset.univ.erase j,
      Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j Λ i (x i) (y i) =
      ∏ i ∈ Finset.univ.erase j, (1 : Matrix ι ι ℂ) (x i) (y i) :=
    Finset.prod_congr rfl fun i hi => (hother i hi).2
  rw [hp1, hp2, Function.update_self, Function.update_self, Matrix.sub_apply]
  ring

/-- Expected count of accepting registers under the collective product measurement
`productOutcomeEffect Λ` on any `q`-copy state `σ` equals the sum of single-register marginal
acceptances. -/
private theorem trace_sum_productOutcomeEffect_count {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (Λ : Matrix ι ι ℂ) (σ : Matrix (Fin q → ι) (Fin q → ι) ℂ) :
    (∑ b : Fin q → Bool,
        (((Finset.univ.filter fun t => b t = true).card : ℝ) : ℂ) •
          productOutcomeEffect Λ b * σ).trace.re =
      ∑ j : Fin q,
        (productDensity (Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j Λ) *
          σ).trace.re := by
  have hsplit (b : Fin q → Bool) :
      (((Finset.univ.filter fun t => b t = true).card : ℝ) : ℂ) =
        ∑ j : Fin q, if b j then (1 : ℂ) else 0 := by
    simp [Finset.sum_boole]
  have hsum :
      (∑ b : Fin q → Bool,
          (((Finset.univ.filter fun t => b t = true).card : ℝ) : ℂ) • productOutcomeEffect Λ b) =
        ∑ j : Fin q,
          productDensity (Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j Λ) := by
    simp_rw [hsplit, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext x y
    rw [Matrix.sum_apply, productDensity_apply]
    let factor : Fin q → Bool → ℂ := fun i c =>
      if i = j then (if c then Λ (x i) (y i) else 0) else (if c then Λ else 1 - Λ) (x i) (y i)
    have hterm (b : Fin q → Bool) :
        ((if b j then (1 : ℂ) else 0) • productOutcomeEffect Λ b) x y =
          ∏ i : Fin q, factor i (b i) := by
      cases hbj : b j
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_smul, Matrix.zero_apply]
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [factor, hbj])).symm
      · simp only [↓reduceIte, one_smul, productOutcomeEffect, productDensity_apply]
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases hij : i = j
        · subst hij
          simp [factor, hbj]
        · simp [factor, hij]
    simp_rw [hterm, ← Fintype.prod_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    by_cases hij : i = j
    · subst hij
      simp [factor, Function.update_self]
    · simp only [factor, hij, ↓reduceIte, Bool.false_eq_true, Function.update_of_ne hij,
        Matrix.sub_apply]
      ring
  rw [← Finset.sum_mul, hsum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

/-- Average single-register acceptance probability of effect `E` across the `q` registers of a
`q`-copy state `σ` ([Aaronson2018], §5, pp. 16–17). -/
@[expose] noncomputable def avgMarginalAccept {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ)
    (E : Matrix ι ι ℂ) (σ : Matrix (Fin q → ι) (Fin q → ι) ℂ) : ℝ :=
  (q : ℝ)⁻¹ * ∑ j : Fin q,
    (productDensity (Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j E) * σ).trace.re

/-- Complement identity `avgMarginalAccept q (1 - E) σ = 1 - avgMarginalAccept q E σ` on any
normalized state `σ` when `0 < q`. -/
theorem avgMarginalAccept_one_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℕ} (hq : 0 < q)
    (E : Matrix ι ι ℂ) {σ : Matrix (Fin q → ι) (Fin q → ι) ℂ} (hσ : IsDensityMatrix σ) :
    avgMarginalAccept q (1 - E) σ = 1 - avgMarginalAccept q E σ := by
  have hterm (j : Fin q) :
      (productDensity (Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j (1 - E)) *
          σ).trace.re =
        1 - (productDensity (Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j E) *
          σ).trace.re := by
    rw [productDensity_update_one_sub, sub_mul, Matrix.one_mul, Matrix.trace_sub, hσ.trace_eq_one,
      Complex.sub_re, Complex.one_re]
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp only [avgMarginalAccept, hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hqne]

/-- Average marginal acceptance probability lies in `[0, 1]` whenever `0 ≤ E ≤ 1` and `σ` is a
density matrix (even when `σ` is entangled across registers). -/
theorem avgMarginalAccept_mem_unit {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ)
    {E : Matrix ι ι ℂ} (hE : E.PosSemidef ∧ (1 - E).PosSemidef)
    {σ : Matrix (Fin q → ι) (Fin q → ι) ℂ} (hσ : IsDensityMatrix σ) :
    0 ≤ avgMarginalAccept q E σ ∧ avgMarginalAccept q E σ ≤ 1 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [avgMarginalAccept]
  · have hterm (j : Fin q) :
        0 ≤ (productDensity (Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j E) *
            σ).trace.re ∧
          (productDensity (Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j E) *
            σ).trace.re ≤ 1 := by
      have hpos1 : (productDensity
          (Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j E)).PosSemidef := by
        refine posSemidef_productDensity _ fun i => ?_
        by_cases hij : i = j
        · subst hij
          simpa [Function.update_self] using hE.1
        · simpa [Function.update_of_ne hij] using Matrix.PosSemidef.one
      have hpos0 : (1 - productDensity
          (Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j E)).PosSemidef := by
        rw [← productDensity_update_one_sub]
        refine posSemidef_productDensity _ fun i => ?_
        by_cases hij : i = j
        · subst hij
          simpa [Function.update_self] using hE.2
        · simpa [Function.update_of_ne hij] using Matrix.PosSemidef.one
      exact re_trace_effect_mul_density_mem_unit hσ ⟨hpos1, hpos0⟩
    have hsum0 : 0 ≤ ∑ j : Fin q,
        (productDensity (Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j E) *
          σ).trace.re :=
      Finset.sum_nonneg fun j _ => (hterm j).1
    have hsum1 : ∑ j : Fin q,
        (productDensity (Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j E) *
          σ).trace.re ≤ q := by
      calc ∑ j : Fin q,
            (productDensity (Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j E) *
              σ).trace.re
          ≤ ∑ _j : Fin q, (1 : ℝ) := Finset.sum_le_sum fun j _ => (hterm j).2
        _ = q := by simp
    have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    refine ⟨mul_nonneg (inv_nonneg.mpr hqpos.le) hsum0, ?_⟩
    rw [avgMarginalAccept, inv_mul_le_one₀ hqpos]
    exact hsum1

/-- On the maximally mixed `q`-copy state `(|ι|^q)⁻¹ • 1`, the average single-register
acceptance probability equals `(Fintype.card ι : ℝ)⁻¹ * E.trace.re` ([Aaronson2018], §5,
p. 16). -/
theorem avgMarginalAccept_invCard_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {q : ℕ} (hq : 0 < q) (E : Matrix ι ι ℂ) :
    avgMarginalAccept q E
        ((Fintype.card (Fin q → ι) : ℂ)⁻¹ • (1 : Matrix (Fin q → ι) (Fin q → ι) ℂ)) =
      (Fintype.card ι : ℝ)⁻¹ * E.trace.re := by
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hterm (j : Fin q) :
      (productDensity (Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j E) *
          ((Fintype.card (Fin q → ι) : ℂ)⁻¹ •
            (1 : Matrix (Fin q → ι) (Fin q → ι) ℂ))).trace.re =
        (Fintype.card ι : ℝ)⁻¹ * E.trace.re := by
    have htr :
        (productDensity (Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j E)).trace =
          E.trace * (Fintype.card ι : ℂ) ^ (q - 1) := by
      simp only [Matrix.trace, Matrix.diag_apply, productDensity_apply]
      rw [(Fintype.prod_sum fun i (z : ι) =>
        Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j E i z z).symm,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
      have hrest :
          (∏ i ∈ Finset.univ.erase j, ∑ z : ι,
            Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j E i z z) =
            (Fintype.card ι : ℂ) ^ (q - 1) := by
        have heach : ∀ i ∈ Finset.univ.erase j,
            (∑ z : ι, Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j E i z z) =
              (Fintype.card ι : ℂ) := fun i hi => by
          simp [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [Finset.prod_congr rfl heach, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      rw [hrest]
    have hcard :
        (Fintype.card (Fin q → ι) : ℂ) = (Fintype.card ι : ℂ) * (Fintype.card ι : ℂ) ^ (q - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← pow_succ', Nat.sub_add_cancel hq]
    have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have htr_eq :
        (productDensity (Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j E) *
            ((Fintype.card (Fin q → ι) : ℂ)⁻¹ •
              (1 : Matrix (Fin q → ι) (Fin q → ι) ℂ))).trace =
          ((Fintype.card ι : ℝ)⁻¹ : ℂ) * E.trace := by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, htr, hcard]
      push_cast
      field_simp [hd]
    rw [htr_eq, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  simp only [avgMarginalAccept, hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hqne]

private theorem thresholdEffect_flip {ι : Type*} [DecidableEq ι]
    (q : ℕ) (E : Matrix ι ι ℂ) (T : ℝ) :
    thresholdEffect q E (fun b => ((Finset.univ.filter fun t => b t = true).card : ℝ) ≤ T) =
      thresholdEffect q (1 - E)
        (fun b => (q : ℝ) - T ≤ ((Finset.univ.filter fun t => b t = true).card : ℝ)) := by
  let e : (Fin q → Bool) ≃ (Fin q → Bool) :=
    { toFun := fun b t => !b t
      invFun := fun b t => !b t
      left_inv := fun b => funext fun t => Bool.not_not _
      right_inv := fun b => funext fun t => Bool.not_not _ }
  have hcard (b : Fin q → Bool) :
      ((Finset.univ.filter fun t => e b t = true).card : ℝ) =
        (q : ℝ) - ((Finset.univ.filter fun t => b t = true).card : ℝ) := by
    have hsum : (Finset.univ.filter fun t => e b t = true).card +
        (Finset.univ.filter fun t => b t = true).card = q := by
      rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
      have h1 (t : Fin q) :
          (if e b t = true then 1 else 0) + (if b t = true then 1 else 0) = 1 := by
        cases hbt : b t <;> simp [e, hbt]
      simp [h1]
    have hreal : ((Finset.univ.filter fun t => e b t = true).card : ℝ) +
        ((Finset.univ.filter fun t => b t = true).card : ℝ) = q := by
      exact_mod_cast hsum
    linarith
  have hprod (b : Fin q → Bool) :
      productOutcomeEffect (1 - E) (e b) = productOutcomeEffect E b := by
    ext x y
    simp only [productOutcomeEffect, productDensity_apply]
    refine Finset.prod_congr rfl fun t _ => ?_
    cases hbt : b t <;> simp [e, hbt]
  rw [thresholdEffect, thresholdEffect, Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_equiv e _ _ fun b => ?_
  rw [hcard b, hprod b]
  have hiff : (q : ℝ) - T ≤ (q : ℝ) - ((Finset.univ.filter fun t => b t = true).card : ℝ) ↔
      ((Finset.univ.filter fun t => b t = true).card : ℝ) ≤ T := by
    constructor <;> intro h <;> linarith
  simp [hiff]

/-- Single adaptive Aaronson §5 collective threshold POVM effect at current post-selected state
`σ`: tests `(μ + ε/4) q ≤ count` when `high = true`, and `count ≤ (μ - ε/4) q` when
`high = false`, where `μ = avgMarginalAccept q E σ`. -/
@[expose] noncomputable def aaronsonStepEffect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (ε : ℝ) (E : Matrix ι ι ℂ) (high : Bool)
    (σ : Matrix (Fin q → ι) (Fin q → ι) ℂ) : Matrix (Fin q → ι) (Fin q → ι) ℂ :=
  let μ := avgMarginalAccept q E σ
  if high then
    thresholdEffect q E fun b =>
      (μ + ε / 4) * q ≤ ((Finset.univ.filter fun t => b t = true).card : ℝ)
  else
    thresholdEffect q E fun b =>
      ((Finset.univ.filter fun t => b t = true).card : ℝ) ≤ (μ - ε / 4) * q

private theorem aaronsonStepEffect_isEffect {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℕ) (ε : ℝ)
    {E : Matrix ι ι ℂ} (hE : E.PosSemidef ∧ (1 - E).PosSemidef) (high : Bool)
    (σ : Matrix (Fin q → ι) (Fin q → ι) ℂ) :
    (aaronsonStepEffect q ε E high σ).PosSemidef ∧
      (1 - aaronsonStepEffect q ε E high σ).PosSemidef := by
  unfold aaronsonStepEffect
  split_ifs <;> exact thresholdEffect_isEffect q hE _

private theorem thresholdEffect_markov_high_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 0 < q) {E : Matrix ι ι ℂ} (hE : E.PosSemidef ∧ (1 - E).PosSemidef)
    {σ : Matrix (Fin q → ι) (Fin q → ι) ℂ} (hσ : IsDensityMatrix σ) {ε : ℝ} (hε : 0 < ε) :
    let μ := avgMarginalAccept q E σ
    (thresholdEffect q E (fun b => (μ + ε / 4) * q ≤
        ((Finset.univ.filter fun t => b t = true).card : ℝ)) * σ).trace.re ≤
      μ / (μ + ε / 4) := by
  intro μ
  have hμ0 : 0 ≤ μ := (avgMarginalAccept_mem_unit q hE hσ).1
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hden : 0 < (μ + ε / 4) * q := by positivity
  have hterm_nn (b : Fin q → Bool) : 0 ≤ (productOutcomeEffect E b * σ).trace.re :=
    (productOutcomeEffect_posSemidef hE b).re_trace_mul_nonneg hσ.posSemidef
  have hsum_le :
      ((μ + ε / 4) * q) * (thresholdEffect q E (fun b => (μ + ε / 4) * q ≤
          ((Finset.univ.filter fun t => b t = true).card : ℝ)) * σ).trace.re ≤
        (q : ℝ) * μ := by
    let P : (Fin q → Bool) → Prop :=
      fun b => (μ + ε / 4) * q ≤ ((Finset.univ.filter fun t => b t = true).card : ℝ)
    calc ((μ + ε / 4) * q) * (thresholdEffect q E P * σ).trace.re
        = ∑ b ∈ Finset.univ.filter P,
            ((μ + ε / 4) * q) * (productOutcomeEffect E b * σ).trace.re := by
          rw [thresholdEffect, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
      _ ≤ ∑ b ∈ Finset.univ.filter P,
            ((Finset.univ.filter fun t => b t = true).card : ℝ) *
              (productOutcomeEffect E b * σ).trace.re := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hPb : (μ + ε / 4) * q ≤ ((Finset.univ.filter fun t => b t = true).card : ℝ) :=
            (Finset.mem_filter.mp hb).2
          exact mul_le_mul_of_nonneg_right hPb (hterm_nn b)
      _ ≤ ∑ b : Fin q → Bool,
            ((Finset.univ.filter fun t => b t = true).card : ℝ) *
              (productOutcomeEffect E b * σ).trace.re :=
          Finset.sum_le_univ_sum_of_nonneg fun b =>
            mul_nonneg (Nat.cast_nonneg _) (hterm_nn b)
      _ = (∑ b : Fin q → Bool,
            (((Finset.univ.filter fun t => b t = true).card : ℝ) : ℂ) •
              productOutcomeEffect E b * σ).trace.re := by
          rw [Matrix.trace_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
      _ = ∑ j : Fin q,
            (productDensity (Function.update (fun _ : Fin q => (1 : Matrix ι ι ℂ)) j E) *
              σ).trace.re :=
          trace_sum_productOutcomeEffect_count q E σ
      _ = (q : ℝ) * μ := by
          dsimp only [μ, avgMarginalAccept]
          field_simp [hqpos.ne']
  calc (thresholdEffect q E (fun b => (μ + ε / 4) * q ≤
          ((Finset.univ.filter fun t => b t = true).card : ℝ)) * σ).trace.re
      ≤ ((q : ℝ) * μ) / ((μ + ε / 4) * q) := (le_div_iff₀' hden).mpr hsum_le
    _ = μ / (μ + ε / 4) := by field_simp [hqpos.ne']

private theorem div_add_quarter_le_one_sub_fifth {u ε : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) : u / (u + ε / 4) ≤ 1 - ε / 5 := by
  have hden1 : 0 < u + ε / 4 := by linarith
  have hden2 : 0 < 1 + ε / 4 := by linarith
  have h1 : u / (u + ε / 4) ≤ 1 / (1 + ε / 4) := by
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith
  have h2 : 1 / (1 + ε / 4) ≤ 1 - ε / 5 := by
    rw [div_le_iff₀ hden2]
    nlinarith
  exact h1.trans h2

/-- Correlated Markov contraction step ([Aaronson2018], §5, p. 17): for any `q`-copy density
matrix `σ` (even entangled) and `0 < ε ≤ 1`, observing `aaronsonStepEffect q ε E high σ` shrinks
the trace inner product with `σ` to at most `1 - ε / 5`. -/
theorem aaronsonStepEffect_contraction_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 0 < q) {E : Matrix ι ι ℂ} (hE : E.PosSemidef ∧ (1 - E).PosSemidef)
    (high : Bool) {σ : Matrix (Fin q → ι) (Fin q → ι) ℂ} (hσ : IsDensityMatrix σ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (aaronsonStepEffect q ε E high σ * σ).trace.re ≤ 1 - ε / 5 := by
  cases high
  · simp only [aaronsonStepEffect, Bool.false_eq_true, ↓reduceIte]
    rw [thresholdEffect_flip,
      show (q : ℝ) - (avgMarginalAccept q E σ - ε / 4) * q =
        (avgMarginalAccept q (1 - E) σ + ε / 4) * q by
        rw [avgMarginalAccept_one_sub hq E hσ]
        ring]
    have hE' : (1 - E).PosSemidef ∧ (1 - (1 - E)).PosSemidef :=
      ⟨hE.2, by simpa only [sub_sub_cancel] using hE.1⟩
    have hm := avgMarginalAccept_mem_unit q hE' hσ
    exact (thresholdEffect_markov_high_le hq hE' hσ hε).trans
      (div_add_quarter_le_one_sub_fifth hm.1 hm.2 hε hε1)
  · simp only [aaronsonStepEffect, ↓reduceIte]
    have hm := avgMarginalAccept_mem_unit q hE hσ
    exact (thresholdEffect_markov_high_le hq hE hσ hε).trans
      (div_add_quarter_le_one_sub_fifth hm.1 hm.2 hε hε1)

/-- Sequential adaptive list of Aaronson §5 threshold POVM effects generated by `steps` starting
from the state `σ`. -/
@[expose] noncomputable def aaronsonAdaptiveEffects {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (ε : ℝ) : List (Matrix ι ι ℂ × Bool) → Matrix (Fin q → ι) (Fin q → ι) ℂ →
      List (Matrix (Fin q → ι) (Fin q → ι) ℂ)
  | [], _ => []
  | (E, high) :: rest, σ =>
      let Λ := aaronsonStepEffect q ε E high σ
      Λ :: aaronsonAdaptiveEffects q ε rest (postMeasureStep Λ σ)

@[simp] theorem length_aaronsonAdaptiveEffects {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (ε : ℝ) (steps : List (Matrix ι ι ℂ × Bool)) (σ : Matrix (Fin q → ι) (Fin q → ι) ℂ) :
    (aaronsonAdaptiveEffects q ε steps σ).length = steps.length := by
  induction steps generalizing σ with
  | nil => rfl
  | cons p rest ih => simp [aaronsonAdaptiveEffects, ih]

private theorem aaronsonAdaptiveEffects_isEffect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (ε : ℝ) (steps : List (Matrix ι ι ℂ × Bool))
    (hE : ∀ p ∈ steps, p.1.PosSemidef ∧ (1 - p.1).PosSemidef)
    (σ : Matrix (Fin q → ι) (Fin q → ι) ℂ) :
    ∀ Λ ∈ aaronsonAdaptiveEffects q ε steps σ, Λ.PosSemidef ∧ (1 - Λ).PosSemidef := by
  induction steps generalizing σ with
  | nil => simp [aaronsonAdaptiveEffects]
  | cons p rest ih =>
    intro Λ hΛ
    simp only [aaronsonAdaptiveEffects, List.mem_cons] at hΛ
    rcases hΛ with rfl | htail
    · exact aaronsonStepEffect_isEffect q ε (hE p (List.mem_cons_self ..)) p.2 σ
    · exact ih (fun x hx => hE x (List.mem_cons_of_mem p hx)) _ Λ htail

/-- Multi-step adaptive Markov contraction ([Aaronson2018], §5, p. 17): along any adaptive
sequence `steps`, the joint post-selection acceptance probability starting from any density matrix
`σ` decays exponentially as `≤ (1 - ε / 5) ^ steps.length`. -/
theorem aaronsonAdaptiveEffects_seqAcceptProb_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 0 < q) (steps : List (Matrix ι ι ℂ × Bool))
    (hE : ∀ p ∈ steps, p.1.PosSemidef ∧ (1 - p.1).PosSemidef)
    {σ : Matrix (Fin q → ι) (Fin q → ι) ℂ} (hσ : IsDensityMatrix σ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    seqAcceptProb (aaronsonAdaptiveEffects q ε steps σ) σ ≤ (1 - ε / 5) ^ steps.length := by
  induction steps generalizing σ with
  | nil => simp [aaronsonAdaptiveEffects, hσ.trace_eq_one]
  | cons p rest ih =>
    rcases p with ⟨E, high⟩
    have hEp := hE (E, high) (List.mem_cons_self ..)
    have hrest := fun x hx => hE x (List.mem_cons_of_mem (E, high) hx)
    let Λ := aaronsonStepEffect q ε E high σ
    have hΛ := aaronsonStepEffect_isEffect q ε hEp high σ
    rw [aaronsonAdaptiveEffects, seqAcceptProb_cons hσ.posSemidef hΛ.1, List.length_cons, pow_succ']
    have hnn : 0 ≤ (Λ * σ).trace.re := hΛ.1.re_trace_mul_nonneg hσ.posSemidef
    rcases hnn.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact mul_nonneg (by linarith) (pow_nonneg (by linarith) _)
    · have hσ' : IsDensityMatrix (postMeasureStep Λ σ) := by
        rw [postMeasureStep_eq]
        exact isDensityMatrix_postMeasurement hσ hΛ.1 hpos
      have hstep : (Λ * σ).trace.re ≤ 1 - ε / 5 :=
        aaronsonStepEffect_contraction_le hq hEp high hσ hε hε1
      have htail : seqAcceptProb (aaronsonAdaptiveEffects q ε rest (postMeasureStep Λ σ))
          (postMeasureStep Λ σ) ≤ (1 - ε / 5) ^ rest.length :=
        ih hrest hσ'
      have htail_nn : 0 ≤ seqAcceptProb (aaronsonAdaptiveEffects q ε rest (postMeasureStep Λ σ))
          (postMeasureStep Λ σ) := seqAcceptProb_nonneg hσ'.posSemidef _
      exact mul_le_mul hstep htail htail_nn (by linarith)

/-- Predicate stating that along `steps`, starting from `σ`, every measurement `(E, high)`
exhibits at least an `ε / 2` discrepancy between the true expectation `Re Tr(E ρ)` and the
current average post-selected marginal `avgMarginalAccept q E σ` in direction `high`. -/
@[expose] noncomputable def IsAaronsonMistakeSeq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (ε : ℝ) (ρ : Matrix ι ι ℂ) :
    List (Matrix ι ι ℂ × Bool) → Matrix (Fin q → ι) (Fin q → ι) ℂ → Prop
  | [], _ => True
  | (E, high) :: rest, σ =>
      (if high then avgMarginalAccept q E σ + ε / 2 ≤ (E * ρ).trace.re
       else (E * ρ).trace.re ≤ avgMarginalAccept q E σ - ε / 2) ∧
        IsAaronsonMistakeSeq q ε ρ rest (postMeasureStep (aaronsonStepEffect q ε E high σ) σ)

private theorem aaronsonStepEffect_hoeffding_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 0 < q) {ρ E : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (hE : E.PosSemidef ∧ (1 - E).PosSemidef) (high : Bool) {ε : ℝ} (hε : 0 < ε)
    {σ : Matrix (Fin q → ι) (Fin q → ι) ℂ}
    (hgap : if high then avgMarginalAccept q E σ + ε / 2 ≤ (E * ρ).trace.re
      else (E * ρ).trace.re ≤ avgMarginalAccept q E σ - ε / 2) :
    1 - 2 * Real.exp (-(q : ℝ) * ε ^ 2 / 8) ≤
      (aaronsonStepEffect q ε E high σ * productDensity (fun _ => ρ)).trace.re := by
  have hrho_q : IsDensityMatrix (productDensity fun _ : Fin q => ρ) :=
    isDensityMatrix_productDensity _ (fun _ => hρ)
  have hmain (F : Matrix ι ι ℂ) (hF : F.PosSemidef ∧ (1 - F).PosSemidef) (μ : ℝ)
      (hFgap : μ + ε / 2 ≤ (F * ρ).trace.re) :
      1 - 2 * Real.exp (-(q : ℝ) * ε ^ 2 / 8) ≤
        (thresholdEffect q F (fun b => (μ + ε / 4) * q ≤
            ((Finset.univ.filter fun t => b t = true).card : ℝ)) *
          productDensity fun _ => ρ).trace.re := by
    have hacc := thresholdEffect_hoeffding_accept_le (ε := ε / 2) hq hρ hF (by positivity)
      (c := μ + ε / 2) hFgap
    rw [show μ + ε / 2 - ε / 2 / 2 = μ + ε / 4 by ring,
      show -(q : ℝ) * (ε / 2) ^ 2 / 2 = -(q : ℝ) * ε ^ 2 / 8 by ring] at hacc
    rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, hrho_q.trace_eq_one, Complex.sub_re,
      Complex.one_re] at hacc
    linarith
  cases high
  · simp only [Bool.false_eq_true, ↓reduceIte] at hgap ⊢
    simp only [aaronsonStepEffect, Bool.false_eq_true, ↓reduceIte]
    rw [thresholdEffect_flip,
      show (q : ℝ) - (avgMarginalAccept q E σ - ε / 4) * q =
        (1 - avgMarginalAccept q E σ + ε / 4) * q by ring]
    have hF : (1 - E).PosSemidef ∧ (1 - (1 - E)).PosSemidef :=
      ⟨hE.2, by simpa only [sub_sub_cancel] using hE.1⟩
    have hFgap : (1 - avgMarginalAccept q E σ) + ε / 2 ≤ ((1 - E) * ρ).trace.re := by
      rw [sub_mul, Matrix.one_mul, Matrix.trace_sub, hρ.trace_eq_one, Complex.sub_re,
        Complex.one_re]
      linarith
    exact hmain (1 - E) hF (1 - avgMarginalAccept q E σ) hFgap
  · simp only [↓reduceIte] at hgap ⊢
    exact hmain E hE (avgMarginalAccept q E σ) hgap

private theorem aaronsonAdaptiveEffects_hoeffding_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 0 < q) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ)
    (steps : List (Matrix ι ι ℂ × Bool))
    (hE : ∀ p ∈ steps, p.1.PosSemidef ∧ (1 - p.1).PosSemidef) {ε : ℝ} (hε : 0 < ε)
    (σ : Matrix (Fin q → ι) (Fin q → ι) ℂ) (hm : IsAaronsonMistakeSeq q ε ρ steps σ) :
    ∀ Λ ∈ aaronsonAdaptiveEffects q ε steps σ,
      1 - 2 * Real.exp (-(q : ℝ) * ε ^ 2 / 8) ≤ (Λ * productDensity (fun _ => ρ)).trace.re := by
  induction steps generalizing σ with
  | nil => simp [aaronsonAdaptiveEffects]
  | cons p rest ih =>
    rcases p with ⟨E, high⟩
    obtain ⟨hgap, hmrest⟩ := hm
    intro Λ hΛ
    simp only [aaronsonAdaptiveEffects, List.mem_cons] at hΛ
    rcases hΛ with rfl | htail
    · exact aaronsonStepEffect_hoeffding_le hq hρ (hE (E, high) (List.mem_cons_self ..))
        high hε hgap
    · exact ih (fun x hx => hE x (List.mem_cons_of_mem (E, high) hx))
        (postMeasureStep (aaronsonStepEffect q ε E high σ) σ) hmrest Λ htail

/-- **Postselected Gentle Shadow Tomography Round Bound** ([Aaronson2018], §5 Main Result,
pp. 17–18, conditioned sub-argument inside the proof of Theorem 2): starting from the `q`-copy
maximally mixed state `σ₀ = (|ι|^q)⁻¹ • 1` (`0 < q`), any adaptive mistake sequence `steps` of
two-outcome measurements (`0 ≤ E ≤ 1`) whose marginal predictions on the post-selected states differ
from `Re Tr(E ρ)` by at least `ε / 2` (`0 < ε ≤ 1`) satisfies
`steps.length ≤ 5 * (q * Real.log |ι| + Real.log 2) / ε` whenever
`16 * steps.length * exp(-q ε² / 8) ≤ 1`. -/
theorem aaronson_postSelectShadowTomography_rounds_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) {q : ℕ} (hq : 0 < q)
    (steps : List (Matrix ι ι ℂ × Bool))
    (hE : ∀ p ∈ steps, p.1.PosSemidef ∧ (1 - p.1).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hmistake : IsAaronsonMistakeSeq q ε ρ steps
      ((Fintype.card (Fin q → ι) : ℂ)⁻¹ • (1 : Matrix (Fin q → ι) (Fin q → ι) ℂ)))
    (hconc : 16 * (steps.length : ℝ) * Real.exp (-(q : ℝ) * ε ^ 2 / 8) ≤ 1) :
    (steps.length : ℝ) ≤ 5 * ((q : ℝ) * Real.log (Fintype.card ι : ℝ) + Real.log 2) / ε := by
  have : Nonempty ι := nonempty_of_isDensityMatrix hρ
  let σ₀ : Matrix (Fin q → ι) (Fin q → ι) ℂ :=
    (Fintype.card (Fin q → ι) : ℂ)⁻¹ • (1 : Matrix (Fin q → ι) (Fin q → ι) ℂ)
  have hσ₀ : IsDensityMatrix σ₀ := isDensityMatrix_invCard_smul_one
  have hρq : IsDensityMatrix (productDensity fun _ : Fin q => ρ) :=
    isDensityMatrix_productDensity _ (fun _ => hρ)
  let Λs := aaronsonAdaptiveEffects q ε steps σ₀
  have hΛs := aaronsonAdaptiveEffects_isEffect q ε steps hE σ₀
  have hupper : seqAcceptProb Λs σ₀ ≤ (1 - ε / 5) ^ Λs.length := by
    rw [length_aaronsonAdaptiveEffects]
    exact aaronsonAdaptiveEffects_seqAcceptProb_le hq steps hE hσ₀ hε hε1
  have hγ : ∀ Λ ∈ Λs, 1 - 2 * Real.exp (-(q : ℝ) * ε ^ 2 / 8) ≤
      (Λ * productDensity fun _ => ρ).trace.re :=
    aaronsonAdaptiveEffects_hoeffding_mem hq hρ steps hE hε σ₀ hmistake
  have hbound : 4 * (Λs.length : ℝ) * (2 * Real.exp (-(q : ℝ) * ε ^ 2 / 8)) ≤ 1 / 2 := by
    rw [length_aaronsonAdaptiveEffects]
    linarith
  have hcap := postSelectSeq_rounds_le hρq Λs hΛs (η := ε / 5) (by positivity) (by linarith)
    hupper hγ hbound
  rw [length_aaronsonAdaptiveEffects] at hcap
  refine hcap.trans_eq ?_
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : (Fintype.card (Fin q → ι) : ℝ) = (Fintype.card ι : ℝ) ^ q := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [hcard, Real.log_mul (by norm_num) (pow_pos hd q).ne', Real.log_pow]
  field_simp [hε.ne']
  ring

end AaronsonGentleShadowTomography

end

end Cslib.Quantum
