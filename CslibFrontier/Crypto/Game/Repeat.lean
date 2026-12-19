/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import Mathlib.Tactic.Ring

/-!
# Game bounds for repeated probabilistic programs

Two general composition bounds for running a `ProbComp` program repeatedly inside a `Game`:

* **Approximate sampler replication:** `advantage_replicate_iid_le` lifts a uniform one-draw
  distinguishing-advantage bound between `prog : ProbComp α` and `μ : PMF α` to `count`
  independent draws `OracleComp.replicate count prog` versus `PMF.iid μ count`, with linear loss
  `count * c`. `advantage_replicate_uniform_le` specializes `μ` to `PMF.uniformOfFintype α` via
  `Probability.PMF.iid_uniformOfFintype`.
* **Sequential stateful repetition:** `seqMultiRun` executes a stateful Boolean step
  `step : σ → ProbComp (Bool × σ)` up to `k` times, stopping with `false` on the first rejection.
  `succProbability_seqMultiRun_le` shows that if every state passes a single step with probability
  at most `p`, all `k` steps pass with probability at most `p ^ k`.

## Main definitions

* `Cslib.Crypto.Game.seqMultiRun`: run a stateful Boolean step sequentially until `k` successes or
  the first failure.

## Main results

* `Cslib.Crypto.Game.advantage_replicate_iid_le`: linear advantage loss under
  `OracleComp.replicate` against `PMF.iid`.
* `Cslib.Crypto.Game.advantage_replicate_uniform_le`: specialization to uniform finite tuples
  `PMF.uniformOfFintype (Fin count → α)`.
* `Cslib.Crypto.Game.succProbability_seqMultiRun_le`,
  `Cslib.Crypto.Game.succProbability_seqMultiRun_ge`: exponential decay `p ^ k` and lower bound
  `p ^ k` for acceptance probability under `k` sequential stateful steps.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped NNReal

/-- Sequential replication of an approximate sampler `prog` against `μ` scales a uniform
post-processing advantage bound linearly in `count`. -/
theorem advantage_replicate_iid_le {α : Type} (count : ℕ)
    (prog : ProbComp α) (μ : PMF α) {c : ℝ≥0}
    (hc : ∀ k : α → Game, advantage ((ProbComp.eval prog).bind k) (μ.bind k) ≤ c)
    (k : List α → Game) :
    advantage
      ((ProbComp.eval (OracleComp.replicate count prog)).bind k)
      ((PMF.iid μ count).bind fun tuple => k (List.ofFn tuple)) ≤
      (count : ℝ≥0) * c := by
  induction count generalizing k with
  | zero =>
      simp [OracleComp.replicate_zero, PMF.iid, List.ofFn_zero]
  | succ m ih =>
      simp only [OracleComp.replicate_succ, PMF.iid, pmf_norm, Function.comp_def, List.ofFn_succ]
      refine (advantage_triangle _
        (μ.bind fun x =>
          (ProbComp.eval (OracleComp.replicate m prog)).bind fun xs => k (x :: xs)) _).trans ?_
      have hhead := hc fun x =>
        (ProbComp.eval (OracleComp.replicate m prog)).bind fun xs => k (x :: xs)
      have htail := advantage_bind_le_nnreal μ _ _ fun x => ih (fun xs => k (x :: xs))
      calc
        _ ≤ c + (m : ℝ≥0) * c := add_le_add hhead htail
        _ = ((m + 1 : ℕ) : ℝ≥0) * c := by push_cast; ring

/-- Replicating an approximate uniform sampler `prog` against `PMF.uniformOfFintype α` scales
pointwise advantage linearly in `count`. -/
theorem advantage_replicate_uniform_le {α : Type} [Fintype α] [Nonempty α] (count : ℕ)
    (prog : ProbComp α) {c : ℝ≥0}
    (hc : ∀ k : α → Game,
      advantage ((ProbComp.eval prog).bind k) ((PMF.uniformOfFintype α).bind k) ≤ c)
    (k : List α → Game) :
    advantage
      ((ProbComp.eval (OracleComp.replicate count prog)).bind k)
      ((PMF.uniformOfFintype (Fin count → α)).bind fun tuple => k (List.ofFn tuple)) ≤
      (count : ℝ≥0) * c := by
  rw [← Probability.PMF.iid_uniformOfFintype]
  exact advantage_replicate_iid_le count prog (PMF.uniformOfFintype α) hc k

/-- Run a stateful Boolean step `k` times sequentially from initial state `st`, stopping with
`false` on the first rejected step and returning `true` when all `k` steps accept. -/
@[expose] def seqMultiRun {σ : Type} (step : σ → ProbComp (Bool × σ)) :
    ℕ → σ → ProbComp Bool
  | 0, _ => pure true
  | k + 1, st => do
      let (ok, st') ← step st
      if ok then seqMultiRun step k st' else pure false

/-- If every state passes one call to `step` with probability at most `p`, then `k` sequential
stateful repetitions accept with probability at most `p ^ k`. -/
theorem succProbability_seqMultiRun_le {σ : Type}
    (step : σ → ProbComp (Bool × σ)) {p : ℝ≥0}
    (hstep : ∀ st, succProbability (ProbComp.eval (Prod.fst <$> step st)) ≤ p)
    (k : ℕ) (st : σ) :
    succProbability (ProbComp.eval (seqMultiRun step k st)) ≤ p ^ k := by
  induction k generalizing st with
  | zero =>
      simp [seqMultiRun, ProbComp.eval_pure, succProbability]
  | succ k ih =>
      refine Game.succProbability_le_iff_apply_true_le.mpr <|
        (le_trans (b := (ProbComp.eval (Prod.fst <$> step st)) true * (p : ENNReal) ^ k) ?_ ?_)
      · simp only [seqMultiRun, ProbComp.eval_bind, ProbComp.eval_map, PMF.bind_apply]
        conv_rhs => rw [← PMF.bind_pure_comp, PMF.bind_apply, ← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun r => ?_
        rcases r with ⟨_ | _, st'⟩
        · simp [ProbComp.eval_pure]
        · simp only [↓reduceIte, Function.comp_apply, PMF.pure_apply_self, mul_one]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [ENNReal.coe_pow] using
              Game.succProbability_le_iff_apply_true_le.mp (ih st')) zero_le
      · rw [ENNReal.coe_pow, pow_succ']
        exact mul_le_mul_of_nonneg_right
          (Game.succProbability_le_iff_apply_true_le.mp (hstep st)) zero_le

/-- If every state passes one call to `step` with probability at least `p`, then `k` sequential
stateful repetitions accept with probability at least `p ^ k`. -/
theorem succProbability_seqMultiRun_ge {σ : Type}
    (step : σ → ProbComp (Bool × σ)) {p : ℝ≥0}
    (hstep : ∀ st, p ≤ succProbability (ProbComp.eval (Prod.fst <$> step st)))
    (k : ℕ) (st : σ) :
    p ^ k ≤ succProbability (ProbComp.eval (seqMultiRun step k st)) := by
  refine le_succProbability_iff_le_apply_true.mpr ?_
  induction k generalizing st with
  | zero => simp [seqMultiRun, ProbComp.eval_pure]
  | succ k ih =>
      have hpst : (p : ENNReal) ≤ (ProbComp.eval (Prod.fst <$> step st)) true :=
        le_succProbability_iff_le_apply_true.mp (hstep st)
      rw [ENNReal.coe_pow, pow_succ']
      calc (p : ENNReal) * (p : ENNReal) ^ k
          ≤ (ProbComp.eval (Prod.fst <$> step st)) true * (p : ENNReal) ^ k :=
            mul_le_mul_of_nonneg_right hpst zero_le
        _ = ∑' r : Bool × σ, (ProbComp.eval (step st)) r *
              (if r.1 = true then (p : ENNReal) ^ k else 0) := by
            simp only [ProbComp.eval_map, ← PMF.bind_pure_comp, PMF.bind_apply,
              ← ENNReal.tsum_mul_right]
            refine tsum_congr fun r => ?_
            rcases r with ⟨_ | _, _⟩ <;> simp [PMF.pure_apply]
        _ ≤ ∑' r : Bool × σ, (ProbComp.eval (step st)) r *
              (if r.1 = true then (ProbComp.eval (seqMultiRun step k r.2)) true else 0) :=
            tsum_le_tsum fun r => mul_le_mul_of_nonneg_left (by
              rcases r with ⟨_ | _, st'⟩
              · simp
              · simpa only [↓reduceIte, ENNReal.coe_pow] using ih st') zero_le
        _ = (ProbComp.eval (seqMultiRun step (k + 1) st)) true := by
            simp only [seqMultiRun, ProbComp.eval_bind, PMF.bind_apply]
            refine tsum_congr fun r => ?_
            rcases r with ⟨_ | _, _⟩ <;> simp [ProbComp.eval_pure, PMF.pure_apply]

end Cslib.Crypto.Game
