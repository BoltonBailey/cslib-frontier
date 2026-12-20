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
import CslibFrontier.Probability.PMF.Option
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product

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
  rw [randomizedStopIndex_cons, Cslib.Probability.PMF.bind_bool_apply]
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
  exact congrArg (rule (x :: past) false * ·) <|
    Cslib.Probability.PMF.map_apply_eq_of_unique _ rfl fun a _ h => by cases a <;> simp_all

private theorem randomizedStopIndex_cons_none (rule : BehavioralRule α) (past : List α) (x : α)
    (future : List α) :
    randomizedStopIndex rule past (x :: future) none =
      rule (x :: past) false * randomizedStopIndex rule (x :: past) future none := by
  rw [randomizedStopIndex_cons_apply, PMF.pure_apply_of_ne _ _ (by simp), mul_zero, zero_add,
    Cslib.Probability.PMF.map_optionMap_apply_none]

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
      congr 2
      refine tsum_congr fun o => ?_
      cases o <;> simp [List.take_succ_cons, List.reverse_cons]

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

private theorem survProb_cons_le (rule : BehavioralRule α) (x : α) (past : List α) :
    survProb rule (x :: past) ≤ survProb rule past :=
  mul_le_of_le_one_right (survProb_nonneg rule past)
    (Cslib.Probability.PMF.toReal_apply_le_one _ false)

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

/-- Quantile subinterval of `[1 - survProb rule past, 1)` on which `quantileRule rule u` stops at
position `o` along `xs` after `past`. -/
private noncomputable def quantileInterval (rule : BehavioralRule α) (past xs : List α) :
    Option ℕ → Set ℝ
  | none => Set.Ico (1 - survProb rule (xs.reverse ++ past)) 1
  | some k =>
      if k < xs.length then
        Set.Ico (1 - survProb rule ((xs.take k).reverse ++ past))
          (1 - survProb rule ((xs.take (k + 1)).reverse ++ past))
      else ∅

private theorem measurableSet_quantileInterval (rule : BehavioralRule α) (past xs : List α)
    (o : Option ℕ) : MeasurableSet (quantileInterval rule past xs o) := by
  cases o <;> simp only [quantileInterval]
  · exact measurableSet_Ico
  · split_ifs
    · exact measurableSet_Ico
    · exact MeasurableSet.empty

private theorem quantileInterval_subset_Ico (rule : BehavioralRule α) (past xs : List α)
    (o : Option ℕ) : quantileInterval rule past xs o ⊆ Set.Ico (1 - survProb rule past) 1 := by
  cases o with
  | none =>
      exact Set.Ico_subset_Ico_left (sub_le_sub_left (survProb_append_le rule _ past) 1)
  | some k =>
      simp only [quantileInterval]
      split_ifs
      · exact Set.Ico_subset_Ico (sub_le_sub_left (survProb_append_le rule _ past) 1)
          (sub_le_self 1 (survProb_nonneg rule _))
      · exact Set.empty_subset _

private theorem stopIndex_quantileRule_iff (rule : BehavioralRule α) :
    ∀ (past xs : List α) (u : ℝ) (o : Option ℕ),
      u ∈ Set.Ico (1 - survProb rule past) 1 →
      (stopIndex (quantileRule rule u) past xs = o ↔ u ∈ quantileInterval rule past xs o)
  | past, [], u, none, hu => by simp [stopIndex, quantileInterval, hu.1, hu.2]
  | _, [], _, some _, _ => by simp [stopIndex, quantileInterval]
  | past, x :: future, u, none, hu => by
      simp only [stopIndex, quantileRule, quantileInterval, List.reverse_cons, List.append_assoc,
        List.singleton_append, Set.mem_Ico]
      by_cases hx : u < 1 - survProb rule (x :: past)
      · simp only [hx, decide_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
        intro hge
        linarith [survProb_append_le rule future.reverse (x :: past)]
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_eq_none_iff]
        exact stopIndex_quantileRule_iff rule (x :: past) future u none ⟨not_lt.mp hx, hu.2⟩
  | past, x :: future, u, some 0, hu => by
      simp only [stopIndex, quantileRule, quantileInterval, List.length_cons, Nat.zero_lt_succ,
        ↓reduceIte, List.take_zero, List.reverse_nil, List.nil_append, List.take_succ_cons,
        List.reverse_cons, List.singleton_append, Set.mem_Ico, hu.1, true_and]
      by_cases hx : u < 1 - survProb rule (x :: past) <;> simp [hx]
  | past, x :: future, u, some (k + 1), hu => by
      simp only [stopIndex, quantileRule, quantileInterval, List.length_cons,
        Nat.add_lt_add_iff_right, List.take_succ_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append]
      by_cases hx : u < 1 - survProb rule (x :: past)
      · simp only [hx, decide_true, ↓reduceIte, Option.some.injEq, Nat.zero_ne_add_one, false_iff]
        split_ifs with hk
        · intro hmem
          linarith [hmem.1, survProb_append_le rule (future.take k).reverse (x :: past)]
        · exact Set.notMem_empty u
      · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff,
          Nat.add_right_cancel_iff, exists_eq_right]
        exact stopIndex_quantileRule_iff rule (x :: past) future u (some k) ⟨not_lt.mp hx, hu.2⟩

private theorem stopIndex_quantileRule_inter_eq (rule : BehavioralRule α) (past xs : List α)
    (o : Option ℕ) :
    {u | stopIndex (quantileRule rule u) past xs = o} ∩ Set.Ico (1 - survProb rule past) 1 =
      quantileInterval rule past xs o := by
  ext u
  constructor
  · rintro ⟨hs, hu⟩
    exact (stopIndex_quantileRule_iff rule past xs u o hu).mp hs
  · intro hu
    have hI := quantileInterval_subset_Ico rule past xs o hu
    exact ⟨(stopIndex_quantileRule_iff rule past xs u o hI).mpr hu, hI⟩

private theorem survProb_mul_randomizedStopIndex (rule : BehavioralRule α) :
    ∀ (past xs : List α) (o : Option ℕ),
      ENNReal.ofReal (survProb rule past) * randomizedStopIndex rule past xs o =
        volume (quantileInterval rule past xs o)
  | past, [], none => by simp [randomizedStopIndex, quantileInterval, Real.volume_Ico]
  | _, [], some _ => by simp [randomizedStopIndex, quantileInterval]
  | past, x :: future, none => by
      rw [randomizedStopIndex_cons_none, ← mul_assoc,
        ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
        ← ENNReal.ofReal_mul (survProb_nonneg rule past)]
      simpa [survProb, quantileInterval, List.reverse_cons, List.append_assoc] using
        survProb_mul_randomizedStopIndex rule (x :: past) future none
  | past, x :: future, some 0 => by
      rw [randomizedStopIndex_cons_some_zero, ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
        ← ENNReal.ofReal_mul (survProb_nonneg rule past)]
      simp only [quantileInterval, List.length_cons, Nat.zero_lt_succ, ↓reduceIte,
        List.take_succ_cons, List.take_zero, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, Real.volume_Ico]
      congr 1
      rw [← survProb_sub_cons]
      ring
  | past, x :: future, some (k + 1) => by
      rw [randomizedStopIndex_cons_some_succ, ← mul_assoc,
        ← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
        ← ENNReal.ofReal_mul (survProb_nonneg rule past)]
      simpa [survProb, quantileInterval, List.take_succ_cons, List.reverse_cons,
        List.append_assoc] using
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
  have h2 := stopIndex_quantileRule_inter_eq rule [] xs o
  simp only [survProb, ENNReal.ofReal_one, one_mul, sub_self] at h1 h2
  rw [h1, unitUniform, Measure.restrict_apply' measurableSet_Ico, h2]

private theorem measurable_payoff_quantileRule (rule : BehavioralRule α)
    (reward : List α → List α → ℝ≥0∞) :
    ∀ (past xs : List α), Measurable fun u : ℝ => payoff (quantileRule rule u) reward past xs
  | _, [] => by
      simp only [payoff_nil]
      exact measurable_const
  | past, x :: future => by
      simp only [payoff_cons, quantileRule, decide_eq_true_eq]
      exact Measurable.ite measurableSet_Iio measurable_const
        (measurable_payoff_quantileRule rule reward (x :: past) future)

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
  have hcongr : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      payoff (quantileRule rule u) reward [] xs =
        ∑' o : Option ℕ, (quantileInterval rule [] xs o).indicator (fun _ => r o) u := by
    intro u hu
    have hu' : u ∈ Set.Ico (1 - survProb rule []) 1 := by simpa [survProb] using hu
    rw [payoff_eq_stopIndex, tsum_eq_single (stopIndex (quantileRule rule u) [] xs)]
    · rw [Set.indicator_of_mem ((stopIndex_quantileRule_iff rule [] xs u _ hu').mp rfl)]
    · intro o ho
      exact Set.indicator_of_notMem
        (fun hm => ho ((stopIndex_quantileRule_iff rule [] xs u o hu').mpr hm).symm) _
  rw [unitUniform, setLIntegral_congr_fun measurableSet_Ico hcongr,
    lintegral_tsum fun o => (measurable_const.indicator
      (measurableSet_quantileInterval rule [] xs o)).aemeasurable]
  refine tsum_congr fun o => ?_
  have hsub : quantileInterval rule [] xs o ⊆ Set.Ico 0 1 := by
    simpa [survProb] using quantileInterval_subset_Ico rule [] xs o
  have hvol := survProb_mul_randomizedStopIndex rule [] xs o
  simp only [survProb, ENNReal.ofReal_one, one_mul] at hvol
  rw [lintegral_indicator_const (measurableSet_quantileInterval rule [] xs o),
    Measure.restrict_apply (measurableSet_quantileInterval rule [] xs o),
    Set.inter_eq_left.mpr hsub, hvol, mul_comm]

/-- **General mixtures theorem (expected payoff)**: for any observation type `α`, any observation
law `μ : PMF (List α)` (not necessarily independent), any reward function, and any behavioral
randomized stopping rule `rule`, the expected payoff of `rule` equals the `Uniform[0, 1)` average
of the expected payoffs of the deterministic stopping rules `quantileRule rule u`. -/
theorem expectedRandomizedPayoff_eq_lintegral_quantileRule (rule : BehavioralRule α)
    (reward : List α → List α → ℝ≥0∞) (μ : PMF (List α)) :
    ∑' xs, μ xs * randomizedPayoff rule reward [] xs =
      ∫⁻ u, (∑' xs, μ xs * payoff (quantileRule rule u) reward [] xs) ∂unitUniform := by
  have : Countable μ.support := PMF.support_countable μ
  have hsupp (f : List α → ℝ≥0∞) :
      ∑' xs, μ xs * f xs = ∑' xs : μ.support, μ xs.val * f xs.val :=
    (tsum_subtype_eq_of_support_subset (f := fun xs => μ xs * f xs) fun xs hxs =>
      Function.mem_support.mpr fun h0 => Function.mem_support.mp hxs (by simp [h0])).symm
  rw [hsupp]
  simp_rw [hsupp (fun xs => payoff (quantileRule rule _) reward [] xs)]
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
  have hupd (a : Bool) :
      Cslib.Probability.PMF.pi (Function.update p i₀ (PMF.pure a)) =
        (Cslib.Probability.PMF.pi p).map fun x => Function.update x i₀ a := by
    let f (i : ι) : Bool → Bool := if i = i₀ then Function.const Bool a else id
    have hfun : (fun x : ι → Bool => fun i => f i (x i)) =
        fun x => Function.update x i₀ a :=
      funext fun x => funext fun i => by by_cases h : i = i₀ <;> simp [f, h]
    rw [← hfun, ← Cslib.Probability.PMF.pi_map p f]
    refine congrArg Cslib.Probability.PMF.pi (funext fun i => ?_)
    by_cases h : i = i₀ <;> simp [f, h, PMF.map_const, PMF.map_id]
  calc (Cslib.Probability.PMF.pi p).map (fun x => (x i₀, g x))
      = ((Cslib.Probability.PMF.pi p).map fun x => (x i₀, x)).map (fun q => (q.1, g q.2)) := by
          rw [PMF.map_comp]
          rfl
    _ = ((p i₀).bind fun a =>
          (Cslib.Probability.PMF.pi (Function.update p i₀ (PMF.pure a))).map (a, ·)).map
            (fun q => (q.1, g q.2)) := by
          rw [← Cslib.Probability.PMF.pi_bind_update_pair p i₀]
    _ = (p i₀).bind fun a => ((Cslib.Probability.PMF.pi p).map g).map fun y => (a, y) := by
          simp only [PMF.map_bind, hupd, PMF.map_comp, Function.comp_def]
          refine congrArg (PMF.bind (p i₀)) (funext fun a =>
            congrArg (PMF.map · (Cslib.Probability.PMF.pi p)) (funext fun x => ?_))
          exact congrArg (a, ·) (hg _ _ fun i hi => Function.update_of_ne hi _ _)

private theorem stopIndex_ruleOfCoins_congr {n : ℕ} (c₁ c₂ : HistCode α n → Bool) :
    ∀ (past xs : List α), (∀ code : HistCode α n, past.length ≤ code.1.val → c₁ code = c₂ code) →
      stopIndex (ruleOfCoins n c₁) past xs = stopIndex (ruleOfCoins n c₂) past xs
  | _, [], _ => rfl
  | past, x :: future, hEq => by
      have hcur : ruleOfCoins n c₁ (x :: past) = ruleOfCoins n c₂ (x :: past) := by
        simp only [ruleOfCoins]
        split_ifs with hh
        · exact hEq (histToCode (x :: past) hh.1 hh.2) (by simp [histToCode])
        · rfl
      simp only [stopIndex, hcur]
      split_ifs
      · rfl
      · exact congrArg (Option.map (· + 1)) <|
          stopIndex_ruleOfCoins_congr c₁ c₂ (x :: past) future fun code hc =>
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
      have hg : ∀ coins₁ coins₂, (∀ c, c ≠ c₀ → coins₁ c = coins₂ c) → g coins₁ = g coins₂ :=
        fun coins₁ coins₂ hEq =>
          stopIndex_ruleOfCoins_congr coins₁ coins₂ (x :: past) future fun code hc =>
            hEq code fun heq => by
              subst heq
              simp only [c₀, histToCode, List.length_cons] at hc
              omega
      have hf : (fun coins => stopIndex (ruleOfCoins n coins) past (x :: future)) =
          (fun pair : Bool × Option ℕ => if pair.1 then some 0 else pair.2.map (· + 1)) ∘
            (fun coins => (coins c₀, g coins)) := funext fun coins => by
        simp only [Function.comp_apply, stopIndex, g, ruleOfCoins, hh1, hhn, and_self, ↓reduceDIte,
          c₀]
      have ih := randomizedStopIndex_eq_map_pi n rule (x :: past) future
        (by simp only [List.length_cons] at hlen ⊢; omega)
      rw [hf, ← PMF.map_comp, pi_map_pair_of_indep p c₀ g hg, PMF.map_bind,
        show p c₀ = rule (x :: past) by simp only [p, c₀, codeToHist_histToCode],
        randomizedStopIndex_cons]
      refine congrArg (PMF.bind (rule (x :: past))) (funext fun b => ?_)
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

private theorem expectedRandomizedPayoff_eq_tsum_of_stopIndex_eq (rule : BehavioralRule α)
    (ν : PMF (List α → Bool)) (reward : List α → List α → ℝ≥0∞) (μ : PMF (List α))
    (hstop : ∀ xs ∈ μ.support,
      randomizedStopIndex rule [] xs = ν.map fun stop => stopIndex stop [] xs) :
    ∑' xs, μ xs * randomizedPayoff rule reward [] xs =
      ∑' stop, ν stop * ∑' xs, μ xs * payoff stop reward [] xs := by
  calc ∑' xs, μ xs * randomizedPayoff rule reward [] xs
      = ∑' xs, μ xs * ∑' stop, ν stop * payoff stop reward [] xs :=
          Cslib.Probability.PMF.tsum_mul_congr_support μ fun xs hxs => by
            rw [randomizedPayoff_eq_tsum_randomizedStopIndex, hstop xs hxs,
              Cslib.Probability.PMF.tsum_map_mul]
            exact tsum_congr fun stop => by rw [payoff_eq_stopIndex]
    _ = ∑' xs, ∑' stop, ν stop * (μ xs * payoff stop reward [] xs) :=
          tsum_congr fun xs => (ENNReal.tsum_mul_left).symm.trans (tsum_congr fun _ => by ring)
    _ = ∑' stop, ∑' xs, ν stop * (μ xs * payoff stop reward [] xs) := tsum_comm
    _ = ∑' stop, ν stop * ∑' xs, μ xs * payoff stop reward [] xs :=
          tsum_congr fun _ => ENNReal.tsum_mul_left

/-- **Finite-horizon discrete mixtures theorem (expected payoff)**: under any observation law `μ`
supported on sequences of length at most `n` over a finite type `α`, the expected payoff of `rule`
equals the expectation over `stop ~ mixedOfBehavioral n rule` of the deterministic expected payoff
of `stop`. -/
theorem expectedRandomizedPayoff_eq_tsum_mixedOfBehavioral [Fintype α] (n : ℕ)
    (rule : BehavioralRule α) (reward : List α → List α → ℝ≥0∞) (μ : PMF (List α))
    (hsupp : ∀ xs ∈ μ.support, xs.length ≤ n) :
    ∑' xs, μ xs * randomizedPayoff rule reward [] xs =
      ∑' stop, mixedOfBehavioral n rule stop * ∑' xs, μ xs * payoff stop reward [] xs :=
  expectedRandomizedPayoff_eq_tsum_of_stopIndex_eq rule (mixedOfBehavioral n rule) reward μ
    fun xs hxs => randomizedStopIndex_eq_map_mixedOfBehavioral n rule (hsupp xs hxs)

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
      cases o <;> simp [randomizedStopIndex, stopIndex, survMass]
  | past, x :: future, o => by
      by_cases h0 : survMass ν past = 0
      · rw [h0, zero_mul]
        refine (tsum_eq_zero_iff.mpr fun stop => ?_).symm
        have hstop0 := tsum_eq_zero_iff.mp h0 stop
        by_cases hsurv : survived stop past = true <;> simp_all
      · have hcancel : survMass ν past * behavioralOfMixed ν (x :: past) false =
            survMass ν (x :: past) := by
          simp only [behavioralOfMixed, h0, ↓reduceDIte, PMF.ofFintype_apply, Bool.cond_false]
          exact ENNReal.mul_div_cancel h0 (survMass_ne_top ν past)
        match o with
        | some 0 =>
          rw [randomizedStopIndex_cons_some_zero]
          simp only [behavioralOfMixed, h0, ↓reduceDIte, PMF.ofFintype_apply, Bool.cond_true]
          rw [ENNReal.mul_div_cancel h0 (survMass_ne_top ν past), stopMass]
          refine tsum_congr fun stop => congrArg (ν stop * ·) ?_
          cases hst : stop (x :: past) <;> simp [stopIndex, hst]
        | none =>
          rw [randomizedStopIndex_cons_none, ← mul_assoc, hcancel,
            survMass_mul_randomizedStopIndex_behavioralOfMixed ν (x :: past) future none]
          refine tsum_congr fun stop => congrArg (ν stop * ·) ?_
          cases hst : stop (x :: past) <;> cases hsv : survived stop past <;>
            simp [survived, stopIndex, hst, hsv]
        | some (k + 1) =>
          rw [randomizedStopIndex_cons_some_succ, ← mul_assoc, hcancel,
            survMass_mul_randomizedStopIndex_behavioralOfMixed ν (x :: past) future (some k)]
          refine tsum_congr fun stop => congrArg (ν stop * ·) ?_
          cases hst : stop (x :: past) <;> cases hsv : survived stop past <;>
            simp [survived, stopIndex, hst, hsv]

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
      ∑' stop, ν stop * ∑' xs, μ xs * payoff stop reward [] xs :=
  expectedRandomizedPayoff_eq_tsum_of_stopIndex_eq (behavioralOfMixed ν) ν reward μ fun xs _ =>
    randomizedStopIndex_behavioralOfMixed ν xs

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
