/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.StochasticDomination.Adapted
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Probability.Azuma
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StochasticDomination.SequentialUpper
import CslibFrontier.Probability.StochasticDomination.BernoulliAzuma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative Lower-Tail Inequality for Adapted Bernoulli Counts

This module establishes a Chernoff-style multiplicative lower-tail inequality for the cumulative
number of successes (`Cslib.Probability.PMF.seqCount`) in a finite-horizon sequential `PMF`
process (`Cslib.Probability.PMF.seqProcess`) when the conditional probability of each step's event
given the prior history is uniformly bounded below by a parameter `p > 0`.

For the matching upper-tail entry point (with per-step conditional bounds `p t`), see
`Cslib.Probability.azuma_bernoulli_upper` in
`CslibFrontier.Probability.StochasticDomination.BernoulliAzuma`.

## Main results

* `Cslib.Probability.bernoulli_seqCount_lower_tail`: lower tail bound
  `Pr[X ≤ N p - Δ] ≤ exp(-Δ² / (2 N p))` under conditional probability lower bound `≥ p`.
-/

public section

namespace Cslib.Probability

open Finset
open scoped BigOperators Cslib.Probability.PMF

open Cslib.Probability.PMF

/-- Multiplicative lower-tail concentration inequality for adapted Bernoulli sums: if `E t h`
occurs with conditional probability at least `p > 0` at every step `t < N` on the support of the
sequential process, then for `μ = N * p` and `0 < Δ ≤ μ`,
`Pr[seqCount E N ≤ μ - Δ] ≤ exp(-Δ² / (2 μ))`. -/
theorem bernoulli_seqCount_lower_tail {α : Type*} [Finite α]
    (step : ∀ t : ℕ, (Fin t → α) → PMF α) (E : ∀ t : ℕ, (Fin t → α) → Set α)
    {N : ℕ} (hN : 0 < N) {p Δ : ℝ} (hp0 : 0 < p) (hΔ0 : 0 < Δ) (hΔμ : Δ ≤ (N : ℝ) * p)
    (hcond : ∀ t < N, ∀ h ∈ (seqProcess step t).support,
      p ≤ ((step t h).toOuterMeasure (E t h)).toReal) :
    ((seqProcess step N).toOuterMeasure
      {h | (seqCount E N h : ℝ) ≤ (N : ℝ) * p - Δ}).toReal ≤
      Real.exp (-Δ ^ 2 / (2 * ((N : ℝ) * p))) := by
  classical
  have := Fintype.ofFinite α
  set μ : ℝ := (N : ℝ) * p
  have hμ : 0 < μ := mul_pos (Nat.cast_pos.mpr hN) hp0
  set lam : ℝ := Δ / μ
  have hlam0 : 0 < lam := div_pos hΔ0 hμ
  have hmgf :
      ∑ h : Fin N → α, ((seqProcess step N) h).toReal * Real.exp (-lam * (seqCount E N h : ℝ)) ≤
        Real.exp (μ * (Real.exp (-lam) - 1)) := by
    have hp1 : p ≤ 1 := by
      have h0 : Fin.elim0 ∈ (seqProcess step 0).support := by simp [seqProcess]
      exact (hcond 0 hN Fin.elim0 h0).trans (PMF.toOuterMeasure_toReal_le_one _ _)
    have hexp_lt : Real.exp (-lam) - 1 ≤ 0 := sub_nonpos.2 (Real.exp_le_one_iff.2 (by linarith))
    have hbase_nn : 0 ≤ 1 + p * (Real.exp (-lam) - 1) := by
      have := Real.exp_pos (-lam); nlinarith
    have hprod_le :
        ∏ _t ∈ Finset.range N, (1 + p * (Real.exp (-lam) - 1)) ≤
          Real.exp (μ * (Real.exp (-lam) - 1)) := by
      rw [Finset.prod_const, Finset.card_range]
      calc (1 + p * (Real.exp (-lam) - 1)) ^ N
          ≤ (Real.exp (p * (Real.exp (-lam) - 1))) ^ N :=
            pow_le_pow_left₀ hbase_nn
              (by linarith [Real.add_one_le_exp (p * (Real.exp (-lam) - 1))]) N
        _ = Real.exp (μ * (Real.exp (-lam) - 1)) := by
            rw [← Real.exp_natCast_mul]; dsimp only [μ]; ring_nf
    have hts := _root_.Cslib.Probability.seqProcess_exp_seqCount_le step E (fun _ => p) N (-lam)
      (fun _ _ => hbase_nn)
      (fun t ht h hh => mul_le_mul_of_nonpos_right (hcond t ht h hh) hexp_lt)
    rw [tsum_fintype] at hts
    exact hts.trans hprod_le
  have hset :
      {h : Fin N → α | (seqCount E N h : ℝ) ≤ μ - Δ} =
        {h : Fin N → α |
          Real.exp (-lam * (μ - Δ)) ≤ Real.exp (-lam * (seqCount E N h : ℝ))} := by
    ext h
    simp only [Set.mem_ofPred_eq, Real.exp_le_exp]
    constructor
    · intro hh; nlinarith
    · intro hh; nlinarith
  have hmarkov := Cslib.Probability.PMF.toOuterMeasure_toReal_le_tsum_div (seqProcess step N)
    (f := fun h : Fin N → α => Real.exp (-lam * (seqCount E N h : ℝ)))
    (fun _ => (Real.exp_pos _).le)
    (fun h => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam0.le)
      (Nat.cast_nonneg _)))
    (Real.exp_pos (-lam * (μ - Δ)))
  rw [← hset, tsum_fintype] at hmarkov
  have hbound : ((seqProcess step N).toOuterMeasure {h | (seqCount E N h : ℝ) ≤ μ - Δ}).toReal ≤
      Real.exp (μ * (Real.exp (-lam) - 1) - (-lam * (μ - Δ))) := by
    rw [Real.exp_sub]
    exact hmarkov.trans (div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le)
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  have hexp_quad : Real.exp (-lam) ≤ 1 - lam + lam ^ 2 / 2 :=
    Real.exp_neg_le_one_sub_add_sq_div_two hlam0.le
  have hstep : μ * (Real.exp (-lam) - 1) - (-lam * (μ - Δ)) ≤
      μ * (-lam + lam ^ 2 / 2) + lam * (μ - Δ) := by
    nlinarith
  refine hstep.trans_eq ?_
  have hΔeq : Δ = μ * lam := (mul_div_cancel₀ Δ hμ.ne').symm
  rw [hΔeq]
  field_simp [hμ.ne']
  ring

end Cslib.Probability
