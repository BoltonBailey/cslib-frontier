/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.OptimalStopping.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.Product
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Mixtures theorem for randomized optimal stopping rules

A *behavioral randomized stopping rule* (`BehavioralRule α := List α → PMF Bool`) flips an
independent coin `rule h : PMF Bool` at each observed history `h` (most recent observation first)
to decide whether to stop. Its stopping-time distribution on remaining observations `xs` after
`past` is `randomizedStopIndex rule past xs : PMF (Option ℕ)`, and its expected payoff is
`randomizedPayoff rule reward past xs`, which equals the expectation of `reward` at
`randomizedStopIndex` (`randomizedPayoff_eq_tsum_randomizedStopIndex`).

This module proves the general mixtures equivalence between behavioral randomized stopping rules
and mixtures of deterministic stopping rules (`List α → Bool`), following Kuhn's theorem for
single-agent perfect-recall decision trees:

1. **Canonical `Uniform[0, 1)` quantile coupling** (arbitrary observation type `α`, arbitrary
   horizon, arbitrary observation law `μ : PMF (List α)`):
   Let `survProb rule h` be the probability that `rule` does not stop along the history `h`, and
   define the deterministic rule `quantileRule rule u h := decide (u < 1 - survProb rule h)`.
   When `u` is drawn from Lebesgue measure restricted to `[0, 1)` (`unitUniform`), `quantileRule`
   induces the exact same stopping-time distribution on every trajectory `xs`
   (`randomizedStopIndex_eq_unitUniform_quantileRule`) and the exact same expected payoff under
   every observation law `μ` (`expectedRandomizedPayoff_eq_lintegral_quantileRule`).
2. **Finite-support `PMF` mixture** (finite observation type `[Fintype α]`, horizon `n`):
   Drawing an independent coin for every nonempty history of length at most `n` yields a discrete
   mixture `mixedOfBehavioral n rule : PMF (List α → Bool)` over deterministic rules with the exact
   same stopping-time distribution (`randomizedStopIndex_eq_map_mixedOfBehavioral`) and expected
   payoff (`expectedRandomizedPayoff_eq_tsum_mixedOfBehavioral`), so some single deterministic rule
   does at least as well (`exists_deterministic_ge_randomized`).
3. **Converse (mixed → behavioral)** (arbitrary `α`, arbitrary `ν : PMF (List α → Bool)`):
   Conditioning on surviving the prior history yields `behavioralOfMixed ν : BehavioralRule α`
   inducing the exact same stopping-time distribution (`randomizedStopIndex_behavioralOfMixed`) and
   expected payoff (`expectedRandomizedPayoff_behavioralOfMixed`).
4. **Optimality corollaries**: the supremum expected payoff over behavioral randomized stopping
   rules equals the supremum over deterministic stopping rules for every observation law `μ`
   (`iSup_expectedRandomizedPayoff_eq_iSup_deterministic`), and under `jointLaw laws` no behavioral
   randomized rule exceeds `valueFrom` or `optimalRule` (`expectedRandomizedPayoff_le_valueFrom`,
   `expectedRandomizedPayoff_le_optimalRule`).

## Main definitions

* `Cslib.Probability.OptimalStopping.BehavioralRule`: behavioral randomized stopping rules.
* `Cslib.Probability.OptimalStopping.randomizedStopIndex`,
  `Cslib.Probability.OptimalStopping.randomizedPayoff`: stopping-time distribution and expected
  payoff of a behavioral rule.
* `Cslib.Probability.OptimalStopping.unitUniform`, `Cslib.Probability.OptimalStopping.survProb`,
  `Cslib.Probability.OptimalStopping.quantileRule`: the canonical `Uniform[0, 1)` coupling.
* `Cslib.Probability.OptimalStopping.mixedOfBehavioral`,
  `Cslib.Probability.OptimalStopping.behavioralOfMixed`: finite-horizon discrete mixture and
  mixed-to-behavioral conversion.

## Main results

* `Cslib.Probability.OptimalStopping.randomizedStopIndex_eq_unitUniform_quantileRule`,
  `Cslib.Probability.OptimalStopping.expectedRandomizedPayoff_eq_lintegral_quantileRule`:
  general mixtures theorem via the `Uniform[0, 1)` quantile coupling.
* `Cslib.Probability.OptimalStopping.randomizedStopIndex_eq_map_mixedOfBehavioral`,
  `Cslib.Probability.OptimalStopping.expectedRandomizedPayoff_eq_tsum_mixedOfBehavioral`,
  `Cslib.Probability.OptimalStopping.exists_deterministic_ge_randomized`: finite-support discrete
  mixtures theorem.
* `Cslib.Probability.OptimalStopping.randomizedStopIndex_behavioralOfMixed`,
  `Cslib.Probability.OptimalStopping.expectedRandomizedPayoff_behavioralOfMixed`: converse from
  discrete mixtures to behavioral rules.
* `Cslib.Probability.OptimalStopping.iSup_expectedRandomizedPayoff_eq_iSup_deterministic`,
  `Cslib.Probability.OptimalStopping.expectedRandomizedPayoff_le_valueFrom`,
  `Cslib.Probability.OptimalStopping.expectedRandomizedPayoff_le_optimalRule`: randomization does
  not increase optimal stopping value.

## References

* [H. W. Kuhn, *Extensive games and the problem of information*][Kuhn1953]
-/

public section

namespace Cslib.Probability.OptimalStopping

open MeasureTheory
open scoped ENNReal

variable {α : Type*}

/-! ### Behavioral randomized stopping rules -/

/-- A behavioral randomized stopping rule: on observing a history (most recent observation first),
it returns a Boolean coin deciding whether to stop. -/
abbrev BehavioralRule (α : Type*) : Type _ := List α → PMF Bool

/-- The distribution of the stopping position of a behavioral rule `rule` on remaining observations
`xs` after the history `past` (most recent first). -/
@[expose] noncomputable def randomizedStopIndex (rule : BehavioralRule α) :
    List α → List α → PMF (Option ℕ)
  | _, [] => PMF.pure none
  | past, x :: future => do
      let b ← rule (x :: past)
      if b then
        return some 0
      else
        (randomizedStopIndex rule (x :: past) future).map (Option.map (· + 1))

/-- The expected payoff of a behavioral rule `rule` on a fixed sequence of remaining observations
`xs` after the history `past` (most recent first). -/
@[expose] noncomputable def randomizedPayoff (rule : BehavioralRule α)
    (reward : List α → List α → ℝ≥0∞) : List α → List α → ℝ≥0∞
  | _, [] => 0
  | past, x :: future =>
      rule (x :: past) true * reward (x :: past) future +
        rule (x :: past) false * randomizedPayoff rule reward (x :: past) future

private theorem randomizedStopIndex_cons (rule : BehavioralRule α) (past : List α) (x : α)
    (future : List α) :
    randomizedStopIndex rule past (x :: future) =
      (rule (x :: past)).bind fun b =>
        if b then PMF.pure (some 0)
        else (randomizedStopIndex rule (x :: past) future).map (Option.map (· + 1)) :=
  rfl

/-- A deterministic rule embedded as a behavioral rule has deterministic stopping index. -/
theorem randomizedStopIndex_pure (stop : List α → Bool) :
    ∀ (past xs : List α),
      randomizedStopIndex (fun h => PMF.pure (stop h)) past xs =
        PMF.pure (stopIndex stop past xs)
  | _, [] => rfl
  | past, x :: future => by
      rw [randomizedStopIndex_cons, stopIndex, PMF.pure_bind]
      cases h : stop (x :: past)
      · simp only [Bool.false_eq_true, ↓reduceIte, randomizedStopIndex_pure stop (x :: past) future,
          PMF.pure_map]
      · simp

/-- A deterministic rule embedded as a behavioral rule collects the same payoff. -/
theorem randomizedPayoff_pure (stop : List α → Bool) (reward : List α → List α → ℝ≥0∞) :
    ∀ (past xs : List α),
      randomizedPayoff (fun h => PMF.pure (stop h)) reward past xs = payoff stop reward past xs
  | _, [] => rfl
  | past, x :: future => by
      simp only [randomizedPayoff, payoff_cons]
      cases h : stop (x :: past)
      · simp [randomizedPayoff_pure stop reward (x :: past) future]
      · simp

private theorem randomizedStopIndex_cons_apply (rule : BehavioralRule α) (past : List α) (x : α)
    (future : List α) (o : Option ℕ) :
    randomizedStopIndex rule past (x :: future) o =
      rule (x :: past) true * PMF.pure (some 0) o +
        rule (x :: past) false *
          ((randomizedStopIndex rule (x :: past) future).map (Option.map (· + 1))) o := by
  rw [randomizedStopIndex_cons, PMF.bind_apply, tsum_bool, add_comm]
  simp

private theorem randomizedStopIndex_cons_some_zero (rule : BehavioralRule α) (past : List α) (x : α)
    (future : List α) :
    randomizedStopIndex rule past (x :: future) (some 0) = rule (x :: past) true := by
  rw [randomizedStopIndex_cons_apply, PMF.pure_apply_self, mul_one, PMF.map_apply]
  simp

private theorem randomizedStopIndex_cons_some_succ (rule : BehavioralRule α) (past : List α)
    (x : α) (future : List α) (k : ℕ) :
    randomizedStopIndex rule past (x :: future) (some (k + 1)) =
      rule (x :: past) false * randomizedStopIndex rule (x :: past) future (some k) := by
  rw [randomizedStopIndex_cons_apply, PMF.pure_apply_of_ne _ _ (by simp), mul_zero, zero_add]
  congr 1
  rw [PMF.map_apply, tsum_eq_single (some k)]
  · simp
  · intro a ha
    cases a with
    | none => simp
    | some j =>
      simp only [Option.map_some, Option.some.injEq, Nat.add_right_cancel_iff]
      exact ite_eq_right fun h => absurd (congrArg some h.symm) ha

private theorem randomizedStopIndex_cons_none (rule : BehavioralRule α) (past : List α) (x : α)
    (future : List α) :
    randomizedStopIndex rule past (x :: future) none =
      rule (x :: past) false * randomizedStopIndex rule (x :: past) future none := by
  rw [randomizedStopIndex_cons_apply, PMF.pure_apply_of_ne _ _ (by simp), mul_zero, zero_add]
  congr 1
  rw [PMF.map_apply, tsum_eq_single none]
  · simp
  · intro a ha
    cases a with
    | none => exact absurd rfl ha
    | some j => simp

/-- The expected payoff of a behavioral rule is the expectation of the reward evaluated at its
stopping-time distribution. -/
theorem randomizedPayoff_eq_tsum_randomizedStopIndex (rule : BehavioralRule α)
    (reward : List α → List α → ℝ≥0∞) :
    ∀ (past xs : List α),
      randomizedPayoff rule reward past xs =
        ∑' o : Option ℕ, randomizedStopIndex rule past xs o *
          o.elim 0 fun k => reward ((xs.take (k + 1)).reverse ++ past) (xs.drop (k + 1))
  | _, [] => by simp [randomizedPayoff, randomizedStopIndex]
  | past, x :: future => by
      rw [randomizedPayoff, randomizedPayoff_eq_tsum_randomizedStopIndex rule reward (x :: past)
        future, randomizedStopIndex_cons, Cslib.Probability.PMF.tsum_bind_mul, tsum_bool, add_comm]
      simp only [↓reduceIte, Bool.false_eq_true, Cslib.Probability.PMF.tsum_pure_mul,
        Cslib.Probability.PMF.tsum_map_mul]
      congr 1
      congr 1
      refine tsum_congr fun o => ?_
      cases o with
      | none => simp
      | some k => simp [List.take_succ_cons, List.reverse_cons]

/-! ### Canonical `Uniform[0, 1)` quantile coupling -/

/-- The uniform probability measure on `[0, 1)`. -/
@[expose] noncomputable def unitUniform : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

instance isProbabilityMeasure_unitUniform : IsProbabilityMeasure unitUniform where
  measure_univ := by
    simp [unitUniform, Real.volume_Ico]

/-- Survival probability of `rule` along the history `h` (most recent observation first): the
probability that `rule` does not stop at any observation in `h`. -/
@[expose] noncomputable def survProb (rule : BehavioralRule α) : List α → ℝ
  | [] => 1
  | x :: past => survProb rule past * (rule (x :: past) false).toReal

private theorem survProb_nonneg (rule : BehavioralRule α) :
    ∀ h : List α, 0 ≤ survProb rule h
  | [] => zero_le_one
  | _ :: past => mul_nonneg (survProb_nonneg rule past) ENNReal.toReal_nonneg

private theorem survProb_le_one (rule : BehavioralRule α) :
    ∀ h : List α, survProb rule h ≤ 1
  | [] => le_rfl
  | x :: past =>
      (mul_le_of_le_one_right (survProb_nonneg rule past)
        (by
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top
            (PMF.coe_le_one (rule (x :: past)) false))).trans (survProb_le_one rule past)

private theorem survProb_cons_le (rule : BehavioralRule α) (x : α) (past : List α) :
    survProb rule (x :: past) ≤ survProb rule past :=
  mul_le_of_le_one_right (survProb_nonneg rule past)
    (by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (rule (x :: past)) false))

private theorem survProb_append_le (rule : BehavioralRule α) :
    ∀ (pre past : List α), survProb rule (pre ++ past) ≤ survProb rule past
  | [], _ => le_rfl
  | y :: pre, past =>
      (survProb_cons_le rule y (pre ++ past)).trans (survProb_append_le rule pre past)

private theorem survProb_sub_cons (rule : BehavioralRule α) (x : α) (past : List α) :
    survProb rule past - survProb rule (x :: past) =
      survProb rule past * (rule (x :: past) true).toReal := by
  rw [survProb, Cslib.Probability.PMF.toReal_false_eq_one_sub]
  ring

/-- Canonical deterministic stopping rule at quantile `u ∈ [0, 1)`: stop at history `h` iff `u`
lies below the cumulative stopping probability `1 - survProb rule h`. -/
@[expose] noncomputable def quantileRule (rule : BehavioralRule α) (u : ℝ) : List α → Bool :=
  fun h => decide (u < 1 - survProb rule h)

private theorem stopIndex_quantileRule_iff (rule : BehavioralRule α) :
    ∀ (past xs : List α) (u : ℝ) (o : Option ℕ),
      1 - survProb rule past ≤ u → u < 1 →
      (stopIndex (quantileRule rule u) past xs = o ↔
        match o with
        | none => 1 - survProb rule (xs.reverse ++ past) ≤ u
        | some k =>
            k < xs.length ∧
              1 - survProb rule ((xs.take k).reverse ++ past) ≤ u ∧
              u < 1 - survProb rule ((xs.take (k + 1)).reverse ++ past))
  | past, [], u, o, hlo, _ => by
      cases o with
      | none => simp [stopIndex, hlo]
      | some k => simp [stopIndex]
  | past, x :: future, u, o, hlo, hhi => by
      cases o with
      | none =>
        simp only [stopIndex, quantileRule, List.reverse_cons, List.append_assoc,
          List.singleton_append]
        by_cases hu : u < 1 - survProb rule (x :: past)
        · simp only [hu, decide_true, ↓reduceIte, reduceCtorEq, false_iff, not_le]
          linarith [survProb_append_le rule future.reverse (x :: past)]
        · have hu' : 1 - survProb rule (x :: past) ≤ u := not_lt.mp hu
          simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff]
          exact stopIndex_quantileRule_iff rule (x :: past) future u none hu' hhi
      | some k =>
        cases k with
        | zero =>
          simp only [stopIndex, quantileRule, List.length_cons, Nat.zero_lt_succ, List.take_zero,
            List.reverse_nil, List.nil_append, List.take_succ_cons, List.reverse_cons,
            List.singleton_append, true_and, hlo]
          by_cases hu : u < 1 - survProb rule (x :: past) <;> simp [hu]
        | succ k =>
          simp only [stopIndex, quantileRule, List.length_cons, Nat.add_lt_add_iff_right,
            List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
          by_cases hu : u < 1 - survProb rule (x :: past)
          · simp only [hu, decide_true, ↓reduceIte, Option.some.injEq, Nat.zero_ne_add_one,
              false_iff, not_and]
            intro _ hge
            linarith [survProb_append_le rule (future.take k).reverse (x :: past)]
          · have hu' : 1 - survProb rule (x :: past) ≤ u := not_lt.mp hu
            simp only [hu, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff]
            rw [show (∃ a, stopIndex (quantileRule rule u) (x :: past) future = some a ∧
                a + 1 = k + 1) ↔
                stopIndex (quantileRule rule u) (x :: past) future = some k by
              constructor
              · rintro ⟨a, ha, heq⟩; have : a = k := by omega
                rwa [← this]
              · intro h; exact ⟨k, h, rfl⟩]
            exact stopIndex_quantileRule_iff rule (x :: past) future u (some k) hu' hhi

private theorem survProb_mul_randomizedStopIndex (rule : BehavioralRule α) :
    ∀ (past xs : List α) (o : Option ℕ),
      ENNReal.ofReal (survProb rule past) * randomizedStopIndex rule past xs o =
        match o with
        | none => ENNReal.ofReal (survProb rule (xs.reverse ++ past))
        | some k =>
            if k < xs.length then
              ENNReal.ofReal
                ((1 - survProb rule ((xs.take (k + 1)).reverse ++ past)) -
                  (1 - survProb rule ((xs.take k).reverse ++ past)))
            else 0
  | past, [], none => by simp [randomizedStopIndex]
  | past, [], some k => by simp [randomizedStopIndex]
  | past, x :: future, none => by
      rw [randomizedStopIndex_cons_none, ← mul_assoc,
        ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
        ← ENNReal.ofReal_mul (survProb_nonneg rule past)]
      simpa [survProb, List.reverse_cons, List.append_assoc] using
        survProb_mul_randomizedStopIndex rule (x :: past) future none
  | past, x :: future, some 0 => by
      rw [randomizedStopIndex_cons_some_zero, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
        ← ENNReal.ofReal_mul (survProb_nonneg rule past)]
      simp only [List.length_cons, Nat.zero_lt_succ, ↓reduceIte, List.take_succ_cons,
        List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append]
      congr 1
      rw [← survProb_sub_cons]
      ring
  | past, x :: future, some (k + 1) => by
      rw [randomizedStopIndex_cons_some_succ, ← mul_assoc,
        ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
        ← ENNReal.ofReal_mul (survProb_nonneg rule past)]
      simpa [survProb, List.take_succ_cons, List.reverse_cons, List.append_assoc] using
        survProb_mul_randomizedStopIndex rule (x :: past) future (some k)

/-- **General mixtures theorem (stopping-time distribution)**: for any observation type `α`, any
behavioral rule `rule : BehavioralRule α`, any observation sequence `xs : List α`, and any stopping
time `o : Option ℕ`, the canonical `Uniform[0, 1)` quantile coupling `quantileRule rule u` induces
the exact same stopping-time distribution as `rule`. -/
theorem randomizedStopIndex_eq_unitUniform_quantileRule (rule : BehavioralRule α)
    (xs : List α) (o : Option ℕ) :
    randomizedStopIndex rule [] xs o =
      unitUniform {u | stopIndex (quantileRule rule u) [] xs = o} := by
  have h1 := survProb_mul_randomizedStopIndex rule [] xs o
  simp only [survProb, ENNReal.ofReal_one, one_mul, List.append_nil] at h1
  rw [h1, unitUniform, Measure.restrict_apply']
  · cases o with
    | none =>
      have hset : {u | stopIndex (quantileRule rule u) [] xs = none} ∩ Set.Ico 0 1 =
          Set.Ico (1 - survProb rule xs.reverse) 1 := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico]
        constructor
        · rintro ⟨hs, hu0, hu1⟩
          have hiff := (stopIndex_quantileRule_iff rule [] xs u none
            (by simpa [survProb] using hu0) hu1).mp hs
          simpa using And.intro hiff hu1
        · rintro ⟨hlo, hu1⟩
          have hu0 : 0 ≤ u := by linarith [survProb_le_one rule xs.reverse]
          exact ⟨(stopIndex_quantileRule_iff rule [] xs u none
            (by simpa [survProb] using hu0) hu1).mpr (by simpa using hlo), hu0, hu1⟩
      rw [hset, Real.volume_Ico, sub_sub_cancel]
    | some k =>
      by_cases hk : k < xs.length
      · simp only [hk, ↓reduceIte]
        have hset : {u | stopIndex (quantileRule rule u) [] xs = some k} ∩ Set.Ico 0 1 =
            Set.Ico (1 - survProb rule (xs.take k).reverse)
              (1 - survProb rule (xs.take (k + 1)).reverse) := by
          ext u
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico]
          constructor
          · rintro ⟨hs, hu0, hu1⟩
            have hiff := (stopIndex_quantileRule_iff rule [] xs u (some k)
              (by simpa [survProb] using hu0) hu1).mp hs
            simpa using hiff.2
          · rintro ⟨hlo, hhi⟩
            have hu0 : 0 ≤ u := by linarith [survProb_le_one rule (xs.take k).reverse]
            have hu1 : u < 1 := by linarith [survProb_nonneg rule (xs.take (k + 1)).reverse]
            exact ⟨(stopIndex_quantileRule_iff rule [] xs u (some k)
              (by simpa [survProb] using hu0) hu1).mpr ⟨hk, by simpa using hlo, by simpa using hhi⟩,
              hu0, hu1⟩
        rw [hset, Real.volume_Ico]
      · simp only [hk, ↓reduceIte]
        have hset : {u | stopIndex (quantileRule rule u) [] xs = some k} ∩ Set.Ico 0 1 = ∅ := by
          ext u
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ico, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro hs
          exact absurd (stopIndex_lt _ [] xs hs) hk
        rw [hset, measure_empty]
  · exact measurableSet_Ico

private theorem measurable_payoff_quantileRule (rule : BehavioralRule α)
    (reward : List α → List α → ℝ≥0∞) :
    ∀ (past xs : List α), Measurable fun u : ℝ => payoff (quantileRule rule u) reward past xs
  | _, [] => by simp only [payoff_nil]; exact measurable_const
  | past, x :: future => by
      simp only [payoff_cons, quantileRule, decide_eq_true_eq]
      exact Measurable.ite measurableSet_Iio measurable_const
        (measurable_payoff_quantileRule rule reward (x :: past) future)

private theorem measurableSet_stopIndex_quantileRule (rule : BehavioralRule α) :
    ∀ (past xs : List α) (o : Option ℕ),
      MeasurableSet {u : ℝ | stopIndex (quantileRule rule u) past xs = o}
  | _, [], none => by simp [stopIndex]
  | _, [], some _ => by simp [stopIndex]
  | past, x :: future, o => by
      have hset : {u : ℝ | stopIndex (quantileRule rule u) past (x :: future) = o} =
          ({u : ℝ | u < 1 - survProb rule (x :: past)} ∩ {u | some 0 = o}) ∪
          ({u : ℝ | u < 1 - survProb rule (x :: past)}ᶜ ∩
            {u | (stopIndex (quantileRule rule u) (x :: past) future).map (· + 1) = o}) := by
        ext u
        by_cases hu : u < 1 - survProb rule (x :: past) <;>
          simp [stopIndex, quantileRule, hu]
      rw [hset]
      refine (measurableSet_Iio.inter (MeasurableSet.const _)).union
        (measurableSet_Iio.compl.inter ?_)
      cases o with
      | none =>
        simpa [Option.map_eq_none_iff] using
          measurableSet_stopIndex_quantileRule rule (x :: past) future none
      | some k =>
        cases k with
        | zero =>
          have : {u : ℝ | (stopIndex (quantileRule rule u) (x :: past) future).map (· + 1) =
              some 0} = ∅ := by
            ext u; simp [Option.map_eq_some_iff]
          rw [this]; exact MeasurableSet.empty
        | succ k =>
          have : {u : ℝ | (stopIndex (quantileRule rule u) (x :: past) future).map (· + 1) =
              some (k + 1)} =
              {u : ℝ | stopIndex (quantileRule rule u) (x :: past) future = some k} := by
            ext u
            simp only [Set.mem_ofPred_eq, Option.map_eq_some_iff]
            constructor
            · rintro ⟨a, ha, heq⟩; have : a = k := by omega
              rwa [← this]
            · intro h; exact ⟨k, h, rfl⟩
          rw [this]
          exact measurableSet_stopIndex_quantileRule rule (x :: past) future (some k)

/-- **Trajectory payoff equivalence under the quantile coupling**: on every observation sequence
`xs`, the expected payoff of a behavioral rule equals the `Uniform[0, 1)` average of the payoffs of
the deterministic quantile rules `quantileRule rule u`. -/
theorem randomizedPayoff_eq_lintegral_quantileRule (rule : BehavioralRule α)
    (reward : List α → List α → ℝ≥0∞) (xs : List α) :
    randomizedPayoff rule reward [] xs =
      ∫⁻ u, payoff (quantileRule rule u) reward [] xs ∂unitUniform := by
  rw [randomizedPayoff_eq_tsum_randomizedStopIndex]
  let r : Option ℕ → ℝ≥0∞ :=
    fun o => o.elim 0 fun k => reward ((xs.take (k + 1)).reverse ++ []) (xs.drop (k + 1))
  have hdecomp (u : ℝ) :
      payoff (quantileRule rule u) reward [] xs =
        ∑' o : Option ℕ, Set.indicator {v | stopIndex (quantileRule rule v) [] xs = o}
          (fun _ => r o) u := by
    rw [payoff_eq_stopIndex, tsum_eq_single (stopIndex (quantileRule rule u) [] xs)]
    · simp [r]
    · intro o ho
      simp [Ne.symm ho]
  simp_rw [hdecomp]
  rw [lintegral_tsum fun o => (measurable_const.indicator
      (measurableSet_stopIndex_quantileRule rule [] xs o)).aemeasurable]
  refine tsum_congr fun o => ?_
  rw [lintegral_indicator_const (measurableSet_stopIndex_quantileRule rule [] xs o),
    randomizedStopIndex_eq_unitUniform_quantileRule, mul_comm]

/-- **General mixtures theorem (expected payoff)**: for any observation type `α`, any observation
law `μ : PMF (List α)` (not necessarily independent), any reward function, and any behavioral
randomized stopping rule `rule`, the expected payoff of `rule` equals the `Uniform[0, 1)` average
of the expected payoffs of the deterministic stopping rules `quantileRule rule u`. -/
theorem expectedRandomizedPayoff_eq_lintegral_quantileRule (rule : BehavioralRule α)
    (reward : List α → List α → ℝ≥0∞) (μ : PMF (List α)) :
    ∑' xs, μ xs * randomizedPayoff rule reward [] xs =
      ∫⁻ u, (∑' xs, μ xs * payoff (quantileRule rule u) reward [] xs) ∂unitUniform := by
  have : Countable μ.support := PMF.support_countable μ
  have hsupp_lhs :
      ∑' xs, μ xs * randomizedPayoff rule reward [] xs =
        ∑' xs : μ.support, μ xs.val * randomizedPayoff rule reward [] xs.val :=
    (tsum_subtype_eq_of_support_subset
      (f := fun xs : List α => μ xs * randomizedPayoff rule reward [] xs) fun xs hxs =>
        Function.mem_support.mpr fun h0 => Function.mem_support.mp hxs (by simp [h0])).symm
  have hsupp_rhs (u : ℝ) :
      ∑' xs, μ xs * payoff (quantileRule rule u) reward [] xs =
        ∑' xs : μ.support, μ xs.val * payoff (quantileRule rule u) reward [] xs.val :=
    (tsum_subtype_eq_of_support_subset
      (f := fun xs : List α => μ xs * payoff (quantileRule rule u) reward [] xs) fun xs hxs =>
        Function.mem_support.mpr fun h0 => Function.mem_support.mp hxs (by simp [h0])).symm
  rw [hsupp_lhs]
  simp_rw [hsupp_rhs]
  rw [lintegral_tsum (f := fun (xs : μ.support) u =>
    μ xs.val * payoff (quantileRule rule u) reward [] xs.val) fun xs =>
    (measurable_const.mul (measurable_payoff_quantileRule rule reward [] xs.val)).aemeasurable]
  refine tsum_congr fun xs => ?_
  rw [lintegral_const_mul _ (measurable_payoff_quantileRule rule reward [] xs.val),
    randomizedPayoff_eq_lintegral_quantileRule]

/-! ### Finite-horizon discrete `PMF` mixture for finite observation spaces -/

/-- Code for nonempty histories of length `1 ≤ k ≤ n`. -/
private abbrev HistCode (α : Type*) (n : ℕ) : Type _ :=
  Σ k : Fin n, Fin (k.val + 1) → α

private def histToCode {n : ℕ} (h : List α) (h1 : 1 ≤ h.length) (hn : h.length ≤ n) :
    HistCode α n :=
  ⟨⟨h.length - 1, by omega⟩, fun i => h[i.val]'(by
    have hi : i.val < (h.length - 1) + 1 := i.isLt
    omega)⟩

private def codeToHist {n : ℕ} (c : HistCode α n) : List α :=
  List.ofFn c.2

private theorem codeToHist_histToCode {n : ℕ} (h : List α) (h1 : 1 ≤ h.length)
    (hn : h.length ≤ n) : codeToHist (histToCode h h1 hn) = h := by
  refine List.ext_getElem (by simp [codeToHist, histToCode]; omega) fun i hi1 hi2 => ?_
  simp only [codeToHist, histToCode, List.getElem_ofFn]

private def ruleOfCoins (n : ℕ) (coins : HistCode α n → Bool) : List α → Bool :=
  fun h => if hh : 1 ≤ h.length ∧ h.length ≤ n then coins (histToCode h hh.1 hh.2) else false

/-- **Finite-horizon discrete mixture** over deterministic stopping rules for a behavioral rule
`rule` on a finite observation type `α`: draw an independent coin for each nonempty history of
length at most `n`. -/
noncomputable def mixedOfBehavioral [Fintype α] (n : ℕ) (rule : BehavioralRule α) :
    PMF (List α → Bool) :=
  (Cslib.Probability.PMF.pi fun c : HistCode α n => rule (codeToHist c)).map (ruleOfCoins n)

/-- Coordinate `i₀` of `Cslib.Probability.PMF.pi` is independent of any function ignoring `i₀`. -/
private theorem pi_map_pair_of_indep {ι β : Type*} [Fintype ι]
    (p : ι → PMF Bool) (i₀ : ι) (g : (ι → Bool) → β)
    (hg : ∀ x y : ι → Bool, (∀ i, i ≠ i₀ → x i = y i) → g x = g y) :
    (Cslib.Probability.PMF.pi p).map (fun x => (x i₀, g x)) =
      (p i₀).bind fun a => ((Cslib.Probability.PMF.pi p).map g).map fun y => (a, y) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.map_apply, PMF.bind_apply]
  have hrhs : ∑' a' : Bool, p i₀ a' * (((Cslib.Probability.PMF.pi p).map g).map (a', ·)) (a, b) =
      p i₀ a * ((Cslib.Probability.PMF.pi p).map g) b := by
    rw [tsum_eq_single a]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single b]
      · simp
      · intro b' hb'; simp [Ne.symm hb']
    · intro a' ha'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ => by simp [Ne.symm ha'], mul_zero]
  rw [hrhs, PMF.map_apply, ← ENNReal.tsum_mul_left, tsum_fintype, tsum_fintype]
  have hsum_split : ∀ f : (ι → Bool) → ℝ≥0∞,
      ∑ x : ι → Bool, f x =
        ∑ y : {i : ι // i ≠ i₀} → Bool,
          (f (fun i => if h : i = i₀ then true else y ⟨i, h⟩) +
           f (fun i => if h : i = i₀ then false else y ⟨i, h⟩)) := by
    intro f
    let e : (Bool × ({i : ι // i ≠ i₀} → Bool)) ≃ (ι → Bool) :=
      { toFun := fun ⟨c, y⟩ i => if h : i = i₀ then c else y ⟨i, h⟩
        invFun := fun x => (x i₀, fun i => x i.val)
        left_inv := fun ⟨c, y⟩ => by
          ext
          · simp
          · rename_i j; simp [j.property]
        right_inv := fun x => by
          funext i
          by_cases h : i = i₀ <;> simp [h] }
    rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_bool]
    rfl
  rw [hsum_split, hsum_split]
  refine Finset.sum_congr rfl fun y _ => ?_
  set xT : ι → Bool := fun i => if h : i = i₀ then true else y ⟨i, h⟩
  set xF : ι → Bool := fun i => if h : i = i₀ then false else y ⟨i, h⟩
  have hgx : g xT = g xF := hg xT xF fun i hi => by simp [xT, xF, hi]
  have hpiT : Cslib.Probability.PMF.pi p xT =
      p i₀ true * ∏ i ∈ Finset.univ.erase i₀,
        (if h : i = i₀ then 1 else p i (y ⟨i, h⟩)) := by
    rw [Cslib.Probability.PMF.pi_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    simp only [xT, ↓reduceDIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [(Finset.mem_erase.mp hi).1]
  have hpiF : Cslib.Probability.PMF.pi p xF =
      p i₀ false * ∏ i ∈ Finset.univ.erase i₀,
        (if h : i = i₀ then 1 else p i (y ⟨i, h⟩)) := by
    rw [Cslib.Probability.PMF.pi_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
    simp only [xF, ↓reduceDIte]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [(Finset.mem_erase.mp hi).1]
  have hxTi : xT i₀ = true := by simp [xT]
  have hxFi : xF i₀ = false := by simp [xF]
  rw [hxTi, hxFi, hgx, hpiT, hpiF]
  by_cases hb : b = g xF
  · subst hb
    cases a <;> simp only [Prod.mk.injEq, and_true, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, zero_add, add_zero]
    · rw [← mul_add, ← add_mul, Cslib.Probability.PMF.apply_true_add_apply_false, one_mul]
    · rw [← mul_add, ← add_mul, Cslib.Probability.PMF.apply_true_add_apply_false, one_mul]
  · simp [hb]

private theorem stopIndex_ruleOfCoins_congr {n : ℕ} (c₁ c₂ : HistCode α n → Bool) :
    ∀ (past xs : List α), (∀ code : HistCode α n, past.length ≤ code.1.val → c₁ code = c₂ code) →
      stopIndex (ruleOfCoins n c₁) past xs = stopIndex (ruleOfCoins n c₂) past xs
  | _, [], _ => rfl
  | past, x :: future, hEq => by
      simp only [stopIndex]
      have hcur : ruleOfCoins n c₁ (x :: past) = ruleOfCoins n c₂ (x :: past) := by
        simp only [ruleOfCoins]
        split_ifs with hh
        · exact hEq (histToCode (x :: past) hh.1 hh.2) (by simp [histToCode])
        · rfl
      rw [hcur]
      split_ifs
      · rfl
      · congr 1
        exact stopIndex_ruleOfCoins_congr c₁ c₂ (x :: past) future fun code hc =>
          hEq code (by simp only [List.length_cons] at hc; omega)

private theorem randomizedStopIndex_eq_map_pi [Fintype α] (n : ℕ) (rule : BehavioralRule α) :
    ∀ (past xs : List α), past.length + xs.length ≤ n →
      randomizedStopIndex rule past xs =
        (Cslib.Probability.PMF.pi fun c : HistCode α n => rule (codeToHist c)).map
          fun coins => stopIndex (ruleOfCoins n coins) past xs
  | _, [], _ => by
      simp only [randomizedStopIndex, stopIndex]
      exact (PMF.map_const _ _).symm
  | past, x :: future, hlen => by
      classical
      have hh1 : 1 ≤ (x :: past).length := by simp
      have hhn : (x :: past).length ≤ n := by simp only [List.length_cons] at hlen ⊢; omega
      let c₀ : HistCode α n := histToCode (x :: past) hh1 hhn
      let p : HistCode α n → PMF Bool := fun c => rule (codeToHist c)
      let g : (HistCode α n → Bool) → Option ℕ :=
        fun coins => stopIndex (ruleOfCoins n coins) (x :: past) future
      have hg : ∀ coins₁ coins₂, (∀ c, c ≠ c₀ → coins₁ c = coins₂ c) → g coins₁ = g coins₂ := by
        intro coins₁ coins₂ hEq
        refine stopIndex_ruleOfCoins_congr coins₁ coins₂ (x :: past) future fun code hc => ?_
        apply hEq
        intro heq
        subst heq
        simp only [c₀, histToCode, List.length_cons] at hc
        omega
      have hind := pi_map_pair_of_indep p c₀ g hg
      have hf : (fun coins => stopIndex (ruleOfCoins n coins) past (x :: future)) =
          (fun pair : Bool × Option ℕ =>
            if pair.1 then some 0 else pair.2.map (· + 1)) ∘
            (fun coins => (coins c₀, g coins)) := by
        funext coins
        simp only [Function.comp_apply, stopIndex, g, ruleOfCoins, hh1, hhn, and_self, ↓reduceDIte,
          c₀]
      rw [hf, ← PMF.map_comp, hind, PMF.map_bind]
      have hpc₀ : p c₀ = rule (x :: past) := by
        simp only [p, c₀, codeToHist_histToCode]
      rw [hpc₀]
      have ih := randomizedStopIndex_eq_map_pi n rule (x :: past) future
        (by simp only [List.length_cons] at hlen ⊢; omega)
      rw [randomizedStopIndex_cons]
      refine congrArg (PMF.bind (rule (x :: past))) ?_
      funext b
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp, Function.comp_def, ih]
        rfl
      · simp only [↓reduceIte, PMF.map_comp, Function.comp_def]
        exact (PMF.map_const _ _).symm

/-- **Finite-horizon discrete mixtures theorem (stopping-time distribution)**: on a finite
observation type `α`, for every sequence `xs` of length at most `n`, the finite-support mixture
`mixedOfBehavioral n rule : PMF (List α → Bool)` induces the exact same stopping-time distribution
as `rule`. -/
theorem randomizedStopIndex_eq_map_mixedOfBehavioral [Fintype α] (n : ℕ)
    (rule : BehavioralRule α) {xs : List α} (hlen : xs.length ≤ n) :
    randomizedStopIndex rule [] xs =
      (mixedOfBehavioral n rule).map fun stop => stopIndex stop [] xs := by
  rw [mixedOfBehavioral, PMF.map_comp]
  exact randomizedStopIndex_eq_map_pi n rule [] xs (by simpa using hlen)

/-- **Finite-horizon discrete mixtures theorem (expected payoff)**: under any observation law `μ`
supported on sequences of length at most `n` over a finite type `α`, the expected payoff of `rule`
equals the expectation over `stop ~ mixedOfBehavioral n rule` of the deterministic expected payoff
of `stop`. -/
theorem expectedRandomizedPayoff_eq_tsum_mixedOfBehavioral [Fintype α] (n : ℕ)
    (rule : BehavioralRule α) (reward : List α → List α → ℝ≥0∞) (μ : PMF (List α))
    (hsupp : ∀ xs ∈ μ.support, xs.length ≤ n) :
    ∑' xs, μ xs * randomizedPayoff rule reward [] xs =
      ∑' stop, mixedOfBehavioral n rule stop * ∑' xs, μ xs * payoff stop reward [] xs := by
  have htraj (xs : List α) (hxs : xs.length ≤ n) :
      randomizedPayoff rule reward [] xs =
        ∑' stop, mixedOfBehavioral n rule stop * payoff stop reward [] xs := by
    rw [randomizedPayoff_eq_tsum_randomizedStopIndex,
      randomizedStopIndex_eq_map_mixedOfBehavioral n rule hxs,
      Cslib.Probability.PMF.tsum_map_mul]
    refine tsum_congr fun stop => ?_
    rw [payoff_eq_stopIndex]
  calc ∑' xs, μ xs * randomizedPayoff rule reward [] xs
      = ∑' xs, μ xs * ∑' stop, mixedOfBehavioral n rule stop * payoff stop reward [] xs := by
          refine tsum_congr fun xs => ?_
          by_cases h0 : μ xs = 0
          · simp [h0]
          · rw [htraj xs (hsupp xs (Function.mem_support.mpr h0))]
    _ = ∑' xs, ∑' stop, mixedOfBehavioral n rule stop * (μ xs * payoff stop reward [] xs) := by
          refine tsum_congr fun xs => ?_
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun stop => by ring
    _ = ∑' stop, ∑' xs, mixedOfBehavioral n rule stop * (μ xs * payoff stop reward [] xs) :=
          tsum_comm
    _ = ∑' stop, mixedOfBehavioral n rule stop * ∑' xs, μ xs * payoff stop reward [] xs :=
          tsum_congr fun stop => ENNReal.tsum_mul_left

/-- **Finite-horizon derandomization**: on a finite observation type `α` and any observation law
`μ` supported on sequences of length at most `n`, some deterministic stopping rule achieves at
least the expected payoff of `rule`. -/
theorem exists_deterministic_ge_randomized [Finite α] (n : ℕ) (rule : BehavioralRule α)
    (reward : List α → List α → ℝ≥0∞) (μ : PMF (List α))
    (hsupp : ∀ xs ∈ μ.support, xs.length ≤ n) :
    ∃ stop : List α → Bool,
      ∑' xs, μ xs * randomizedPayoff rule reward [] xs ≤
        ∑' xs, μ xs * payoff stop reward [] xs := by
  classical
  have := Fintype.ofFinite α
  let f : (HistCode α n → Bool) → ℝ≥0∞ :=
    fun coins => ∑' xs, μ xs * payoff (ruleOfCoins n coins) reward [] xs
  obtain ⟨coins, -, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨ruleOfCoins n coins, ?_⟩
  rw [expectedRandomizedPayoff_eq_tsum_mixedOfBehavioral n rule reward μ hsupp,
    mixedOfBehavioral, Cslib.Probability.PMF.tsum_map_mul]
  exact Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun c => hmax c (Finset.mem_univ c)

/-! ### Converse: discrete mixtures to behavioral rules -/

/-- Whether a deterministic stopping rule survives (does not stop at) every prefix of `h`. -/
private def survived (stop : List α → Bool) : List α → Bool
  | [] => true
  | x :: past => !stop (x :: past) && survived stop past

/-- Total mixture mass of deterministic rules surviving `h`. -/
private noncomputable def survMass (ν : PMF (List α → Bool)) (h : List α) : ℝ≥0∞ :=
  ∑' stop, ν stop * if survived stop h then 1 else 0

/-- Total mixture mass of deterministic rules surviving `past` and stopping at `x :: past`. -/
private noncomputable def stopMass (ν : PMF (List α → Bool)) (x : α) (past : List α) : ℝ≥0∞ :=
  ∑' stop, ν stop * if stop (x :: past) && survived stop past then 1 else 0

private theorem survMass_le_one (ν : PMF (List α → Bool)) (h : List α) : survMass ν h ≤ 1 :=
  Cslib.Probability.PMF.tsum_mul_le_of_forall_le ν fun stop => by split_ifs <;> simp

private theorem survMass_ne_top (ν : PMF (List α → Bool)) (h : List α) : survMass ν h ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (survMass_le_one ν h)

private theorem stopMass_add_survMass (ν : PMF (List α → Bool)) (x : α) (past : List α) :
    stopMass ν x past + survMass ν (x :: past) = survMass ν past := by
  rw [stopMass, survMass, survMass, ← tsum_add]
  refine tsum_congr fun stop => ?_
  rw [← mul_add, survived]
  cases stop (x :: past) <;> cases survived stop past <;> simp

/-- **Mixed-to-behavioral conversion**: given any discrete mixture `ν : PMF (List α → Bool)` over
deterministic stopping rules on an arbitrary type `α`, the conditional behavioral rule stops at
`x :: past` with probability `P_ν(stop at x :: past | survived past)`. -/
noncomputable def behavioralOfMixed (ν : PMF (List α → Bool)) : BehavioralRule α
  | [] => PMF.pure false
  | x :: past =>
      open scoped Classical in
      if h0 : survMass ν past = 0 then PMF.pure false
      else
        PMF.ofFintype
          (fun b => cond b (stopMass ν x past / survMass ν past)
            (survMass ν (x :: past) / survMass ν past))
          (by
            rw [Fintype.sum_bool]
            simp only [Bool.cond_true, Bool.cond_false]
            rw [← ENNReal.add_div, stopMass_add_survMass,
              ENNReal.div_self h0 (survMass_ne_top ν past)])

private theorem survMass_mul_randomizedStopIndex_behavioralOfMixed (ν : PMF (List α → Bool)) :
    ∀ (past xs : List α) (o : Option ℕ),
      survMass ν past * randomizedStopIndex (behavioralOfMixed ν) past xs o =
        ∑' stop, ν stop * if survived stop past = true ∧ stopIndex stop past xs = o then 1 else 0
  | past, [], o => by
      cases o with
      | none => simp [randomizedStopIndex, stopIndex, survMass]
      | some k => simp [randomizedStopIndex, stopIndex]
  | past, x :: future, o => by
      by_cases h0 : survMass ν past = 0
      · rw [h0, zero_mul]
        symm
        refine tsum_eq_zero_iff.mpr fun stop => ?_
        by_cases hsurv : survived stop past = true
        · have hν0 : ν stop = 0 := by
            have hle :
                ν stop * (if survived stop past then (1 : ℝ≥0∞) else 0) ≤ survMass ν past :=
              le_tsum (f := fun s => ν s * if survived s past then 1 else 0) stop
            simp only [hsurv, ↓reduceIte, mul_one, h0, nonpos_iff_eq_zero] at hle
            exact hle
          simp [hν0]
        · simp [hsurv]
      · have htrue : behavioralOfMixed ν (x :: past) true =
            stopMass ν x past / survMass ν past := by
          simp [behavioralOfMixed, h0]
        have hfalse : behavioralOfMixed ν (x :: past) false =
            survMass ν (x :: past) / survMass ν past := by
          simp [behavioralOfMixed, h0]
        cases o with
        | none =>
          rw [randomizedStopIndex_cons_none, ← mul_assoc, hfalse,
            ENNReal.mul_div_cancel h0 (survMass_ne_top ν past),
            survMass_mul_randomizedStopIndex_behavioralOfMixed ν (x :: past) future none]
          refine tsum_congr fun stop => ?_
          congr 1
          simp only [survived, stopIndex]
          rcases Bool.eq_false_or_eq_true (stop (x :: past)) with hstop | hstop <;>
            rcases Bool.eq_false_or_eq_true (survived stop past) with hsurv | hsurv <;>
            simp [hstop, hsurv]
        | some k =>
          cases k with
          | zero =>
            rw [randomizedStopIndex_cons_some_zero, htrue,
              ENNReal.mul_div_cancel h0 (survMass_ne_top ν past), stopMass]
            refine tsum_congr fun stop => ?_
            congr 1
            simp only [stopIndex]
            rcases Bool.eq_false_or_eq_true (stop (x :: past)) with hstop | hstop <;>
              rcases Bool.eq_false_or_eq_true (survived stop past) with hsurv | hsurv <;>
              simp [hstop, hsurv]
          | succ k =>
            rw [randomizedStopIndex_cons_some_succ, ← mul_assoc, hfalse,
              ENNReal.mul_div_cancel h0 (survMass_ne_top ν past),
              survMass_mul_randomizedStopIndex_behavioralOfMixed ν (x :: past) future (some k)]
            refine tsum_congr fun stop => ?_
            congr 1
            simp only [survived, stopIndex]
            rcases Bool.eq_false_or_eq_true (stop (x :: past)) with hstop | hstop <;>
              rcases Bool.eq_false_or_eq_true (survived stop past) with hsurv | hsurv <;>
              simp [hstop, hsurv, Option.map_eq_some_iff]

/-- **Converse mixtures theorem (stopping-time distribution)**: every discrete mixture `ν` of
deterministic stopping rules has an observationally equivalent behavioral rule
`behavioralOfMixed ν` with the exact same stopping-time distribution on every trajectory `xs`. -/
theorem randomizedStopIndex_behavioralOfMixed (ν : PMF (List α → Bool)) (xs : List α) :
    randomizedStopIndex (behavioralOfMixed ν) [] xs =
      ν.map fun stop => stopIndex stop [] xs := by
  ext o
  have h := survMass_mul_randomizedStopIndex_behavioralOfMixed ν [] xs o
  have h1 : survMass ν [] = 1 := by simp [survMass, survived]
  rw [h1, one_mul] at h
  rw [h, PMF.map_apply]
  refine tsum_congr fun stop => ?_
  by_cases ho : stopIndex stop [] xs = o
  · simp [survived, ho]
  · simp [survived, ho, Ne.symm ho]

/-- **Converse mixtures theorem (expected payoff)**: `behavioralOfMixed ν` attains the exact same
expected payoff as the mixture `ν` under every observation law `μ` and reward function. -/
theorem expectedRandomizedPayoff_behavioralOfMixed (ν : PMF (List α → Bool))
    (reward : List α → List α → ℝ≥0∞) (μ : PMF (List α)) :
    ∑' xs, μ xs * randomizedPayoff (behavioralOfMixed ν) reward [] xs =
      ∑' stop, ν stop * ∑' xs, μ xs * payoff stop reward [] xs := by
  have htraj (xs : List α) :
      randomizedPayoff (behavioralOfMixed ν) reward [] xs =
        ∑' stop, ν stop * payoff stop reward [] xs := by
    rw [randomizedPayoff_eq_tsum_randomizedStopIndex, randomizedStopIndex_behavioralOfMixed,
      Cslib.Probability.PMF.tsum_map_mul]
    refine tsum_congr fun stop => ?_
    rw [payoff_eq_stopIndex]
  simp_rw [htraj, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun stop => ?_
  exact tsum_congr fun xs => by ring

/-! ### Optimality corollaries -/

/-- **Randomization does not increase the supremum expected payoff**: for every observation type
`α`, observation law `μ : PMF (List α)` (correlated or independent), and reward function, the
supremum expected payoff over behavioral randomized stopping rules equals the supremum over
deterministic stopping rules. -/
theorem iSup_expectedRandomizedPayoff_eq_iSup_deterministic
    (reward : List α → List α → ℝ≥0∞) (μ : PMF (List α)) :
    (⨆ rule : BehavioralRule α, ∑' xs, μ xs * randomizedPayoff rule reward [] xs) =
      ⨆ stop : List α → Bool, ∑' xs, μ xs * payoff stop reward [] xs := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun rule => ?_
    rw [expectedRandomizedPayoff_eq_lintegral_quantileRule]
    calc ∫⁻ u, (∑' xs, μ xs * payoff (quantileRule rule u) reward [] xs) ∂unitUniform
        ≤ ∫⁻ _, (⨆ stop : List α → Bool, ∑' xs, μ xs * payoff stop reward [] xs) ∂unitUniform :=
          lintegral_mono fun u =>
            le_iSup (fun stop : List α → Bool => ∑' xs, μ xs * payoff stop reward [] xs)
              (quantileRule rule u)
      _ = ⨆ stop : List α → Bool, ∑' xs, μ xs * payoff stop reward [] xs := by
          rw [lintegral_const, measure_univ, mul_one]
  · refine iSup_le fun stop => ?_
    refine le_iSup_of_le (fun h => PMF.pure (stop h)) ?_
    simp only [randomizedPayoff_pure, le_rfl]

/-- **No behavioral randomized rule beats backward induction**: under independent observations
`jointLaw laws`, every behavioral randomized stopping rule has expected payoff at most
`valueFrom reward laws []`. -/
theorem expectedRandomizedPayoff_le_valueFrom (rule : BehavioralRule α)
    (reward : List α → List α → ℝ≥0∞) (laws : List (PMF α)) :
    ∑' xs, jointLaw laws xs * randomizedPayoff rule reward [] xs ≤ valueFrom reward laws [] := by
  rw [valueFrom_eq_iSup, ← iSup_expectedRandomizedPayoff_eq_iSup_deterministic]
  exact le_iSup (fun r : BehavioralRule α =>
    ∑' xs, jointLaw laws xs * randomizedPayoff r reward [] xs) rule

/-- **Deterministic backward induction is optimal even among behavioral randomized rules**:
`optimalRule` achieves at least the expected payoff of every behavioral randomized stopping rule. -/
theorem expectedRandomizedPayoff_le_optimalRule (rule : BehavioralRule α)
    (reward : List α → List α → ℝ≥0∞) (laws : List (PMF α)) :
    ∑' xs, jointLaw laws xs * randomizedPayoff rule reward [] xs ≤
      ∑' xs, jointLaw laws xs * payoff (optimalRule reward laws) reward [] xs := by
  rw [tsum_payoff_optimalRule]
  exact expectedRandomizedPayoff_le_valueFrom rule reward laws

end Cslib.Probability.OptimalStopping
