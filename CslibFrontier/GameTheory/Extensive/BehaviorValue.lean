/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Extensive.Basic

/-!
# Bounds on the value of a behavior profile from its leaves

Under a profile of behavior strategies the terminal paths have nonnegative probabilities
(`terminalProbBehavior_nonneg`) summing to `1` (`sum_terminalProbBehavior`), so by
`ExtensiveTree.evalBehavior_eq_sum_terminal` the value is a weighted average of the leaves. Hence:
the value is at most (`evalBehavior_le_of_payoff_le`) and at least (`le_evalBehavior_of_le_payoff`)
a bound on every leaf reached with positive probability, and when it attains such a bound, every
leaf reached with positive probability attains it (`payoff_eq_of_le_evalBehavior`,
`payoff_eq_of_evalBehavior_le`). None of this needs perfect recall.

## Main results

* `Cslib.GameTheory.Extensive.terminalProbBehavior_nonneg`,
  `Cslib.GameTheory.Extensive.sum_terminalProbBehavior`: the terminal-path probabilities of a
  profile of behavior strategies are nonnegative and sum to `1`.
* `Cslib.GameTheory.Extensive.evalBehavior_le_of_payoff_le`,
  `Cslib.GameTheory.Extensive.le_evalBehavior_of_le_payoff`: the value lies between bounds on the
  leaves reached with positive probability.
* `Cslib.GameTheory.Extensive.evalBehavior_le_of_forall_payoff_le`,
  `Cslib.GameTheory.Extensive.le_evalBehavior_of_forall_le_payoff`: the same with a bound on every
  leaf.
* `Cslib.GameTheory.Extensive.payoff_eq_of_le_evalBehavior`,
  `Cslib.GameTheory.Extensive.payoff_eq_of_evalBehavior_le`: a value equal to a bound on the leaves
  reached with positive probability forces every such leaf to that bound.
* `Cslib.GameTheory.Extensive.terminalProbBehavior_congr_occursInfoSet`: the probability of a
  terminal path depends only on the strategies at the information sets occurring in the tree.
* `Cslib.GameTheory.Extensive.isBehaviorStrategy_update`: a unilateral deviation to a behavior
  strategy keeps a profile of behavior strategies, as every lemma here assumes.
-/

public section

namespace Cslib.GameTheory.Extensive

open Finset

variable {ι : Type*} {H : ι → Type*} {Act : ∀ i, H i → Type} [∀ i h, Fintype (Act i h)]
  {β : ∀ i, ∀ h : H i, Act i h → ℝ}

/-- Under a profile of behavior strategies, every terminal path has nonnegative probability. -/
theorem terminalProbBehavior_nonneg (hβ : ∀ i, IsBehaviorStrategy (β i)) :
    ∀ {T : ExtensiveTree ι H Act} (z : Terminal T), 0 ≤ terminalProbBehavior β z
  | _, .leaf => by simp
  | _, @Terminal.chance _ _ _ _ _ _ hprob _ c sub => by
    simpa using mul_nonneg (hprob.nonneg c) (terminalProbBehavior_nonneg hβ sub)
  | _, @Terminal.decision _ _ _ i h _ a sub => by
    simpa using mul_nonneg ((hβ i h).nonneg a) (terminalProbBehavior_nonneg hβ sub)

/-- Under a profile of behavior strategies, the probabilities of the terminal paths sum to `1`. -/
theorem sum_terminalProbBehavior (hβ : ∀ i, IsBehaviorStrategy (β i)) :
    ∀ T : ExtensiveTree ι H Act, ∑ z : Terminal T, terminalProbBehavior β z = 1
  | .leaf w => by rw [sum_terminal_leaf]; simp
  | @ExtensiveTree.chance _ _ _ _ _ _ hprob next => by
    rw [sum_terminal_chance]
    simp [← mul_sum, sum_terminalProbBehavior hβ, hprob.sum_eq_one]
  | .decision i h next => by
    rw [sum_terminal_decision]
    simp [← mul_sum, sum_terminalProbBehavior hβ, (hβ i h).sum_eq_one]

omit [∀ i h, Fintype (Act i h)] in
/-- The probability of a terminal path depends only on the strategies at the information sets
occurring in the tree. -/
theorem terminalProbBehavior_congr_occursInfoSet {β₁ β₂ : ∀ i, ∀ h : H i, Act i h → ℝ} :
    ∀ {T : ExtensiveTree ι H Act} (z : Terminal T),
      (∀ i h, T.OccursInfoSet i h → β₁ i h = β₂ i h) →
      terminalProbBehavior β₁ z = terminalProbBehavior β₂ z
  | _, .leaf, _ => by simp
  | _, .chance c sub, hβ => by
    rw [terminalProbBehavior_chance, terminalProbBehavior_chance,
      terminalProbBehavior_congr_occursInfoSet sub fun i h ⟨v, hv⟩ => hβ i h ⟨.chance c v, hv⟩]
  | _, .decision a sub, hβ => by
    rw [terminalProbBehavior_decision, terminalProbBehavior_decision, hβ _ _ ⟨.here, rfl⟩,
      terminalProbBehavior_congr_occursInfoSet sub fun i h ⟨v, hv⟩ => hβ i h ⟨.decision a v, hv⟩]

/-- Replacing one player's strategy in a profile of behavior strategies by a behavior strategy
gives a profile of behavior strategies. -/
theorem isBehaviorStrategy_update [DecidableEq ι] (hβ : ∀ i, IsBehaviorStrategy (β i))
    {i : ι} {β' : ∀ h : H i, Act i h → ℝ} (hβ' : IsBehaviorStrategy β') (j : ι) :
    IsBehaviorStrategy (Function.update β i β' j) := by
  by_cases hj : j = i
  · subst hj; simpa using hβ'
  · rw [Function.update_of_ne hj]; exact hβ j

variable {j : ι} {c : ℝ} {T : ExtensiveTree ι H Act}

/-- The value is at most a bound on every leaf reached with positive probability. -/
theorem evalBehavior_le_of_payoff_le (hβ : ∀ i, IsBehaviorStrategy (β i))
    (h : ∀ z : Terminal T, terminalProbBehavior β z ≠ 0 → z.payoff j ≤ c) :
    T.evalBehavior β j ≤ c := by
  rw [T.evalBehavior_eq_sum_terminal, ← one_mul c, ← sum_terminalProbBehavior hβ T, sum_mul]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : terminalProbBehavior β z = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (h z hz) (terminalProbBehavior_nonneg hβ z)

/-- The value is at least a bound on every leaf reached with positive probability. -/
theorem le_evalBehavior_of_le_payoff (hβ : ∀ i, IsBehaviorStrategy (β i))
    (h : ∀ z : Terminal T, terminalProbBehavior β z ≠ 0 → c ≤ z.payoff j) :
    c ≤ T.evalBehavior β j := by
  rw [T.evalBehavior_eq_sum_terminal, ← one_mul c, ← sum_terminalProbBehavior hβ T, sum_mul]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : terminalProbBehavior β z = 0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (h z hz) (terminalProbBehavior_nonneg hβ z)

/-- The value is at most a bound on every leaf. -/
theorem evalBehavior_le_of_forall_payoff_le (hβ : ∀ i, IsBehaviorStrategy (β i))
    (h : ∀ z : Terminal T, z.payoff j ≤ c) : T.evalBehavior β j ≤ c :=
  evalBehavior_le_of_payoff_le hβ fun z _ => h z

/-- The value is at least a bound on every leaf. -/
theorem le_evalBehavior_of_forall_le_payoff (hβ : ∀ i, IsBehaviorStrategy (β i))
    (h : ∀ z : Terminal T, c ≤ z.payoff j) : c ≤ T.evalBehavior β j :=
  le_evalBehavior_of_le_payoff hβ fun z _ => h z

/-- If every leaf reached with positive probability pays at most `c` and the value is at least `c`,
every leaf reached with positive probability pays exactly `c`. -/
theorem payoff_eq_of_le_evalBehavior (hβ : ∀ i, IsBehaviorStrategy (β i))
    (hle : ∀ z : Terminal T, terminalProbBehavior β z ≠ 0 → z.payoff j ≤ c)
    (hge : c ≤ T.evalBehavior β j) {z : Terminal T} (hz : terminalProbBehavior β z ≠ 0) :
    z.payoff j = c := by
  have hnn (z : Terminal T) (_ : z ∈ univ) : 0 ≤ terminalProbBehavior β z * (c - z.payoff j) := by
    by_cases h0 : terminalProbBehavior β z = 0
    · simp [h0]
    · exact mul_nonneg (terminalProbBehavior_nonneg hβ z) (sub_nonneg.2 (hle z h0))
  rw [T.evalBehavior_eq_sum_terminal] at hge
  have h0 : ∑ z : Terminal T, terminalProbBehavior β z * (c - z.payoff j) = 0 := le_antisymm
    (by simpa [mul_sub, ← sum_mul, sum_terminalProbBehavior hβ] using hge) (sum_nonneg hnn)
  have := (sum_eq_zero_iff_of_nonneg hnn).1 h0 z (mem_univ z)
  linarith [(mul_eq_zero.1 this).resolve_left hz]

/-- If every leaf reached with positive probability pays at least `c` and the value is at most `c`,
every leaf reached with positive probability pays exactly `c`. -/
theorem payoff_eq_of_evalBehavior_le (hβ : ∀ i, IsBehaviorStrategy (β i))
    (hge : ∀ z : Terminal T, terminalProbBehavior β z ≠ 0 → c ≤ z.payoff j)
    (hle : T.evalBehavior β j ≤ c) {z : Terminal T} (hz : terminalProbBehavior β z ≠ 0) :
    z.payoff j = c := by
  have hnn (z : Terminal T) (_ : z ∈ univ) : 0 ≤ terminalProbBehavior β z * (z.payoff j - c) := by
    by_cases h0 : terminalProbBehavior β z = 0
    · simp [h0]
    · exact mul_nonneg (terminalProbBehavior_nonneg hβ z) (sub_nonneg.2 (hge z h0))
  rw [T.evalBehavior_eq_sum_terminal] at hle
  have h0 : ∑ z : Terminal T, terminalProbBehavior β z * (z.payoff j - c) = 0 := le_antisymm
    (by simpa [mul_sub, ← sum_mul, sum_terminalProbBehavior hβ] using hle) (sum_nonneg hnn)
  have := (sum_eq_zero_iff_of_nonneg hnn).1 h0 z (mem_univ z)
  linarith [(mul_eq_zero.1 this).resolve_left hz]

omit [∀ i h, Fintype (Act i h)] in
/-- A terminal path of nonzero probability under a profile is reached by each player's
strategy. -/
theorem realizationProbBehavior_ne_zero_of_terminalProbBehavior [DecidableEq ι]
    {T : ExtensiveTree ι H Act} {β : ∀ i, ∀ h : H i, Act i h → ℝ} {z : Terminal T}
    (hz : terminalProbBehavior β z ≠ 0) (i : ι) :
    realizationProbBehavior (β i) (z.seq i) ≠ 0 := by
  induction z with
  | leaf => simp
  | chance c sub ih =>
    rw [terminalProbBehavior_chance] at hz
    rw [Terminal.seq_chance]
    exact ih (right_ne_zero_of_mul hz)
  | @decision j h next a sub ih =>
    rw [terminalProbBehavior_decision] at hz
    by_cases hji : j = i
    · subst hji
      rw [Terminal.seq_decision_self, realizationProbBehavior_cons]
      exact mul_ne_zero (left_ne_zero_of_mul hz) (ih (right_ne_zero_of_mul hz))
    · rw [Terminal.seq_decision_ne hji]
      exact ih (right_ne_zero_of_mul hz)

end Cslib.GameTheory.Extensive
