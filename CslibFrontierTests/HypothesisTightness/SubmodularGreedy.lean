/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

-- module: exempt (reduces non-exposed knapsackGreedy on concrete finite witnesses)
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.Submodular.Greedy
import CslibFrontier.Algorithms.Lean.Submodular.KnapsackGreedy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Hypothesis-Tightness Counterexamples: Submodular Greedy & Knapsack Greedy

Kernel-checked necessity counterexamples showing that dropping each structural hypothesis of the
flagship submodular maximization theorems in `CslibFrontier.Algorithms.Lean.Submodular.Greedy` and
`CslibFrontier.Algorithms.Lean.Submodular.KnapsackGreedy` (while preserving all remaining
hypotheses) strictly violates the approximation bound.

## Mapping from flagship theorems to counterexamples

* `one_sub_pow_mul_le_submodularGreedy` and `one_sub_exp_neg_one_mul_le_submodularGreedy`:
  * Drop `hf : IsSubmodular f`: `submodularGreedy_drop_isSubmodular` (3-element threshold synergy).
  * Drop `hmono : Monotone f`: `submodularGreedy_drop_monotone`
    (2-element nonnegative directed cut).
  * Drop `hf0 : 0 ≤ f ∅`: `submodularGreedy_drop_empty_nonneg` (constant `-1`, `k = 2`).
  * Drop `hOPT_sub : OPT ⊆ xs.toFinset`: `submodularGreedy_drop_opt_subset` (`xs = []`,
    `OPT = {0}`).
  * Drop `hOPT_card : OPT.card ≤ k`: `submodularGreedy_drop_opt_card` (`|OPT| = 2 > 1 = k`).
* `half_one_sub_exp_neg_one_mul_le_knapsackGreedy`:
  * Drop `hf : IsSubmodular f`: `knapsackGreedy_drop_isSubmodular` (3-element threshold synergy).
  * Drop `hmono : Monotone f`: `knapsackGreedy_drop_monotone` (5-element nonnegative directed cut).
  * Drop `hf0 : 0 ≤ f ∅`: `knapsackGreedy_drop_empty_nonneg` (constant `-1`, `xs = []`, `B = 0`).
  * Drop `hw : ∀ x ∈ xs, 0 < w x`: `knapsackGreedy_drop_weight_pos` (2 elements, `w = (-1, 2)`,
    `B = 1`).
  * Drop `hOPT_sub : OPT ⊆ xs.toFinset`: `knapsackGreedy_drop_opt_subset` (`xs = []`, `OPT = {0}`).
  * Drop `hOPT_feas : modularSum w OPT ≤ B`: `knapsackGreedy_drop_opt_feas` (`w 0 = 2 > 1 = B`).
-/

namespace CslibFrontierTests.HypothesisTightness

open Cslib.Algorithms.Lean.Submodular

private lemma exp_neg_one_lt_half : Real.exp (-1) < 1 / 2 := by
  rw [Real.exp_neg, one_div]
  refine (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num)).mpr ?_
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

/-- Local argmax-scan combinator definitionally equal to `knapsackGreedy`'s internal scan on
concrete finite candidate lists, avoiding `import all`. -/
private def scanStep {ι γ β : Type*} [LT β] [DecidableLT β]
    (step : ι → γ × β) (score : γ → β → β) (best : γ) (bestVal : β) : List ι → γ × β
  | [] => (best, bestVal)
  | x :: xs =>
    let p := step x
    if score best bestVal < score p.1 p.2 then scanStep step score p.1 p.2 xs
    else scanStep step score best bestVal xs

/-- Advances one accepted round of `knapsackGreedy`'s internal density-greedy loop using
definitional equality on the argmax scan, without requiring `import all`. -/
private lemma congr_ite_loop {α β : Type*} [DecidableEq α]
    (F : Finset α → β → β → List α → Finset α × β) {P : Prop} [Decidable P]
    {elseBranch : Finset α × β} (hP : P)
    {p q : α × β} (hp : p = q) {S : Finset α} {wS : β} {rem : List α} (rem' : List α)
    (hrem : rem.filter (· ≠ q.1) = rem') {res : Finset α × β}
    (h : F (insert q.1 S) q.2 wS rem' = res) :
    (if P then F (insert p.1 S) p.2 wS (rem.filter (· ≠ p.1)) else elseBranch) = res := by
  rw [ite_eq_left hP, hp, hrem]
  exact h

/-- Monotone supermodular synergy on `Fin 3`: element `0` gives `1` alone, while `{1, 2}` yields a
complementary bonus of `10` only when both `1` and `2` are selected. -/
private def supermodSyn (S : Finset (Fin 3)) : ℝ :=
  (if (0 : Fin 3) ∈ S then 1 else 0) + (if (1 : Fin 3) ∈ S ∧ (2 : Fin 3) ∈ S then 10 else 0)

private lemma monotone_supermodSyn : Monotone supermodSyn := by
  intro A B hAB
  unfold supermodSyn
  have h0 : (if (0 : Fin 3) ∈ A then (1 : ℝ) else 0) ≤ if (0 : Fin 3) ∈ B then 1 else 0 := by
    by_cases hA : (0 : Fin 3) ∈ A
    · simp only [hA, hAB hA, ↓reduceIte, le_refl]
    · simp only [hA, ↓reduceIte]
      split_ifs <;> norm_num
  have h12 : (if (1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A then (10 : ℝ) else 0) ≤
      if (1 : Fin 3) ∈ B ∧ (2 : Fin 3) ∈ B then 10 else 0 := by
    by_cases hA : (1 : Fin 3) ∈ A ∧ (2 : Fin 3) ∈ A
    · simp only [hA, hAB hA.1, hAB hA.2, and_self, ↓reduceIte, le_refl]
    · simp only [hA, ↓reduceIte]
      split_ifs <;> norm_num
  linarith

private lemma not_isSubmodular_supermodSyn : ¬ IsSubmodular supermodSyn := by
  intro h
  have h12 := h {1} {2}
  have hu : (({1} : Finset (Fin 3)) ∪ {2}) = {1, 2} := by decide
  have hi : (({1} : Finset (Fin 3)) ∩ {2}) = ∅ := by decide
  rw [hu, hi] at h12
  simp only [supermodSyn, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty] at h12
  norm_num at h12

/-- Nonnegative directed cut indicator `1_{u ∈ S ∧ v ∉ S}` on `Fin n`. -/
private def directedCut {n : ℕ} (u v : Fin n) (S : Finset (Fin n)) : ℝ :=
  if u ∈ S ∧ v ∉ S then 1 else 0

private lemma isSubmodular_directedCut {n : ℕ} (u v : Fin n) :
    IsSubmodular (directedCut u v) := by
  intro A B
  unfold directedCut
  simp only [Finset.mem_union, Finset.mem_inter]
  by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;>
    by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B <;>
    simp only [huA, hvA, huB, hvB, and_true, and_false, or_true, or_false,
      not_true_eq_false, not_false_eq_true, ↓reduceIte] <;>
    norm_num

/-! ### Cardinality-constrained greedy (`Greedy.lean`) -/

/-- Necessity of `hf : IsSubmodular f` in `one_sub_pow_mul_le_submodularGreedy` and
`one_sub_exp_neg_one_mul_le_submodularGreedy`: on `Fin 3` with `k = 2` and `OPT = {1, 2}`, the
monotone threshold synergy `supermodSyn` satisfies all other hypotheses (`Monotone`, `0 ≤ f ∅`,
`0 < k`, `OPT ⊆ xs.toFinset`, `OPT.card ≤ k`), yet greedy picks `{0, 1}` of value `1` against
`f OPT = 10`, strictly violating both bounds. -/
theorem submodularGreedy_drop_isSubmodular :
    ∃ (f : Finset (Fin 3) → ℝ) (xs : List (Fin 3)) (k : ℕ) (OPT : Finset (Fin 3)),
      Monotone f ∧ 0 ≤ f ∅ ∧ 0 < k ∧ OPT ⊆ xs.toFinset ∧ OPT.card ≤ k ∧
      ¬ IsSubmodular f ∧
      ¬ ((1 - (1 - 1 / (k : ℝ)) ^ k) * f OPT ≤ f (submodularGreedy f xs k)) ∧
      ¬ ((1 - Real.exp (-1)) * f OPT ≤ f (submodularGreedy f xs k)) := by
  refine ⟨supermodSyn, [0, 1, 2], 2, {1, 2}, monotone_supermodSyn,
    by simp only [supermodSyn, Finset.notMem_empty, and_false, ↓reduceIte, add_zero, le_refl],
    by omega, by decide, by decide, not_isSubmodular_supermodSyn, ?_, ?_⟩
  all_goals
    have hgreed : submodularGreedy supermodSyn [0, 1, 2] 2 = {1, 0} := by
      have h0 : ([0, 1, 2] : List (Fin 3)).eraseDups = [0, 1, 2] := by decide
      have h1 : submodularGreedyStep supermodSyn [0, 1, 2] ∅ = {0} := by
        simp only [submodularGreedyStep, List.filter_cons, List.filter_nil, Finset.notMem_empty,
          not_false_eq_true, decide_true, ↓reduceIte, scanCandidates, supermodSyn,
          Finset.mem_insert]
        norm_num
      have h2 : submodularGreedyStep supermodSyn [0, 1, 2] {0} = {1, 0} := by
        have hf : ([0, 1, 2] : List (Fin 3)).filter (· ∉ ({0} : Finset (Fin 3))) = [1, 2] := by
          decide
        rw [submodularGreedyStep, hf]
        simp only [scanCandidates, supermodSyn, Finset.mem_insert, Finset.mem_singleton]
        norm_num
      rw [submodularGreedy_succ, submodularGreedy_succ, submodularGreedy_zero, h0, h1, h2]
    have hval : supermodSyn (submodularGreedy supermodSyn [0, 1, 2] 2) = 1 := by
      rw [hgreed]
      simp only [supermodSyn, Finset.mem_insert, Finset.mem_singleton]
      norm_num
    have hopt : supermodSyn {1, 2} = 10 := by
      simp only [supermodSyn, Finset.mem_insert, Finset.mem_singleton]
      norm_num
    rw [hval, hopt]
    linarith [exp_neg_one_lt_half]

/-- Necessity of `hmono : Monotone f` in `one_sub_pow_mul_le_submodularGreedy` and
`one_sub_exp_neg_one_mul_le_submodularGreedy`: on `Fin 2` with `k = 2` and `OPT = {0}`, the
nonnegative directed cut `directedCut 0 1` is submodular with `f ∅ = 0`, yet greedy picks `{0}` and
then inserts `1`, collapsing value from `1` to `0` and strictly violating both bounds. -/
theorem submodularGreedy_drop_monotone :
    ∃ (f : Finset (Fin 2) → ℝ) (xs : List (Fin 2)) (k : ℕ) (OPT : Finset (Fin 2)),
      IsSubmodular f ∧ 0 ≤ f ∅ ∧ 0 < k ∧ OPT ⊆ xs.toFinset ∧ OPT.card ≤ k ∧
      ¬ Monotone f ∧
      ¬ ((1 - (1 - 1 / (k : ℝ)) ^ k) * f OPT ≤ f (submodularGreedy f xs k)) ∧
      ¬ ((1 - Real.exp (-1)) * f OPT ≤ f (submodularGreedy f xs k)) := by
  refine ⟨directedCut 0 1, [0, 1], 2, {0}, isSubmodular_directedCut 0 1,
    by simp only [directedCut, Finset.notMem_empty, false_and, ↓reduceIte, le_refl],
    by omega, by decide, by decide, ?_, ?_, ?_⟩
  · intro hm
    have hle := hm (show ({0} : Finset (Fin 2)) ⊆ {0, 1} by decide)
    simp only [directedCut, Finset.mem_singleton, Finset.mem_insert] at hle
    norm_num at hle
  all_goals
    have hgreed : submodularGreedy (directedCut (0 : Fin 2) 1) [0, 1] 2 = {1, 0} := by
      have h0 : ([0, 1] : List (Fin 2)).eraseDups = [0, 1] := by decide
      have h1 : submodularGreedyStep (directedCut (0 : Fin 2) 1) [0, 1] ∅ = {0} := by
        simp only [submodularGreedyStep, List.filter_cons, List.filter_nil, Finset.notMem_empty,
          not_false_eq_true, decide_true, ↓reduceIte, scanCandidates, directedCut,
          Finset.mem_insert]
        norm_num
      have h2 : submodularGreedyStep (directedCut (0 : Fin 2) 1) [0, 1] {0} = {1, 0} := by
        have hf : ([0, 1] : List (Fin 2)).filter (· ∉ ({0} : Finset (Fin 2))) = [1] := by decide
        rw [submodularGreedyStep, hf]
        rfl
      rw [submodularGreedy_succ, submodularGreedy_succ, submodularGreedy_zero, h0, h1, h2]
    have hval : directedCut (0 : Fin 2) 1 (submodularGreedy (directedCut 0 1) [0, 1] 2) = 0 := by
      rw [hgreed]
      simp only [directedCut, Finset.mem_insert, Finset.mem_singleton]
      norm_num
    have hopt : directedCut (0 : Fin 2) 1 {0} = 1 := by
      simp only [directedCut, Finset.mem_singleton]
      norm_num
    rw [hval, hopt]
    linarith [exp_neg_one_lt_half]

/-- Necessity of `hf0 : 0 ≤ f ∅` in `one_sub_pow_mul_le_submodularGreedy` and
`one_sub_exp_neg_one_mul_le_submodularGreedy`: the constant function `f _ = -1` on `xs = []`,
`k = 2`, `OPT = ∅` is monotone and submodular, yet both bounds evaluate to `-(3/4) > -1` and
`-(1 - exp (-1)) > -1`. -/
theorem submodularGreedy_drop_empty_nonneg :
    ∃ (f : Finset (Fin 1) → ℝ) (xs : List (Fin 1)) (k : ℕ) (OPT : Finset (Fin 1)),
      IsSubmodular f ∧ Monotone f ∧ 0 < k ∧ OPT ⊆ xs.toFinset ∧ OPT.card ≤ k ∧
      ¬ (0 ≤ f ∅) ∧
      ¬ ((1 - (1 - 1 / (k : ℝ)) ^ k) * f OPT ≤ f (submodularGreedy f xs k)) ∧
      ¬ ((1 - Real.exp (-1)) * f OPT ≤ f (submodularGreedy f xs k)) := by
  refine ⟨fun _ => -1, [], 2, ∅, fun _ _ => le_rfl, fun _ _ _ => le_rfl, by omega,
    Finset.empty_subset _, by decide, by norm_num, ?_, ?_⟩
  · norm_num
  · linarith [Real.exp_pos (-1)]

/-- Necessity of `hOPT_sub : OPT ⊆ xs.toFinset` in `one_sub_pow_mul_le_submodularGreedy` and
`one_sub_exp_neg_one_mul_le_submodularGreedy`: with `xs = []`, `OPT = {0}`, and `k = 1`, greedy
returns `∅` of value `0` against `f OPT = 1`. -/
theorem submodularGreedy_drop_opt_subset :
    ∃ (f : Finset (Fin 1) → ℝ) (xs : List (Fin 1)) (k : ℕ) (OPT : Finset (Fin 1)),
      IsSubmodular f ∧ Monotone f ∧ 0 ≤ f ∅ ∧ 0 < k ∧ OPT.card ≤ k ∧
      ¬ (OPT ⊆ xs.toFinset) ∧
      ¬ ((1 - (1 - 1 / (k : ℝ)) ^ k) * f OPT ≤ f (submodularGreedy f xs k)) ∧
      ¬ ((1 - Real.exp (-1)) * f OPT ≤ f (submodularGreedy f xs k)) := by
  let f : Finset (Fin 1) → ℝ := modularSum (fun _ => 1)
  refine ⟨f, [], 1, {0}, isSubmodular_modularSum _, monotone_modularSum (fun _ => zero_le_one),
    by simp only [f, modularSum_empty, le_refl], by omega, by decide, by decide, ?_, ?_⟩
  all_goals
    have hgreed : submodularGreedy f [] 1 = ∅ := by
      simp only [submodularGreedy, submodularGreedyLoop, submodularGreedyStep, List.eraseDups_nil,
        List.filter_nil]
    rw [hgreed]
    simp only [f, modularSum, Finset.sum_empty, Finset.sum_singleton]
    linarith [exp_neg_one_lt_half]

/-- Necessity of `hOPT_card : OPT.card ≤ k` in `one_sub_pow_mul_le_submodularGreedy` and
`one_sub_exp_neg_one_mul_le_submodularGreedy`: on `Fin 2` with unit modular objective, `k = 1`, and
`OPT = {0, 1}`, greedy picks a singleton of value `1` against `f OPT = 2`, strictly violating both
`1 * 2 = 2` and `(1 - exp (-1)) * 2 > 1`. -/
theorem submodularGreedy_drop_opt_card :
    ∃ (f : Finset (Fin 2) → ℝ) (xs : List (Fin 2)) (k : ℕ) (OPT : Finset (Fin 2)),
      IsSubmodular f ∧ Monotone f ∧ 0 ≤ f ∅ ∧ 0 < k ∧ OPT ⊆ xs.toFinset ∧
      ¬ (OPT.card ≤ k) ∧
      ¬ ((1 - (1 - 1 / (k : ℝ)) ^ k) * f OPT ≤ f (submodularGreedy f xs k)) ∧
      ¬ ((1 - Real.exp (-1)) * f OPT ≤ f (submodularGreedy f xs k)) := by
  let f : Finset (Fin 2) → ℝ := modularSum (fun _ => 1)
  refine ⟨f, [0, 1], 1, {0, 1}, isSubmodular_modularSum _,
    monotone_modularSum (fun _ => zero_le_one),
    by simp only [f, modularSum_empty, le_refl], by omega, by decide, by decide, ?_, ?_⟩
  all_goals
    have hgreed : submodularGreedy f [0, 1] 1 = {0} := by
      have h0 : ([0, 1] : List (Fin 2)).eraseDups = [0, 1] := by decide
      simp only [submodularGreedy, h0, submodularGreedyLoop, submodularGreedyStep, scanCandidates,
        List.filter_cons, List.filter_nil, Finset.notMem_empty, not_false_eq_true, decide_true,
        ↓reduceIte, f, modularSum, Finset.sum_insert, Finset.sum_empty, lt_self_iff_false]
      rfl
    rw [hgreed]
    have hopt : f {0, 1} = 2 := by
      simp only [f, modularSum, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
      norm_num
    have h0 : f {0} = 1 := by simp only [f, modularSum, Finset.sum_singleton]
    rw [hopt, h0]
    linarith [exp_neg_one_lt_half]

/-! ### Knapsack-constrained greedy (`KnapsackGreedy.lean`) -/

/-- Necessity of `hf : IsSubmodular f` in `half_one_sub_exp_neg_one_mul_le_knapsackGreedy`: on
`Fin 3` with unit weights, `B = 2`, and `OPT = {1, 2}`, `supermodSyn` attains `10` on `OPT`, while
both best-singleton and density-greedy attain only `1 < ((1 - exp (-1)) / 2) * 10`. -/
theorem knapsackGreedy_drop_isSubmodular :
    ∃ (f : Finset (Fin 3) → ℝ) (w : Fin 3 → ℝ) (B : ℝ) (xs : List (Fin 3)) (OPT : Finset (Fin 3)),
      Monotone f ∧ 0 ≤ f ∅ ∧ (∀ x ∈ xs, 0 < w x) ∧ OPT ⊆ xs.toFinset ∧ modularSum w OPT ≤ B ∧
      ¬ IsSubmodular f ∧
      ¬ (((1 - Real.exp (-1)) / 2) * f OPT ≤ f (knapsackGreedy f w B xs)) := by
  let w : Fin 3 → ℝ := fun _ => 1
  have hfeas : modularSum w {1, 2} ≤ 2 := by
    simp only [modularSum, w, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    norm_num
  refine ⟨supermodSyn, w, 2, [0, 1, 2], {1, 2}, monotone_supermodSyn,
    by simp only [supermodSyn, Finset.notMem_empty, and_false, ↓reduceIte, add_zero, le_refl],
    fun _ _ => zero_lt_one, by decide, hfeas, not_isSubmodular_supermodSyn, ?_⟩
  have hfilt : ([0, 1, 2] : List (Fin 3)).eraseDups.filter (fun x => decide (w x ≤ 2)) =
      [0, 1, 2] := by
    rw [show ([0, 1, 2] : List (Fin 3)).eraseDups = [0, 1, 2] by decide]
    simp only [w, List.filter_cons, List.filter_nil]
    norm_num
  have hknap : knapsackGreedy supermodSyn w 2 [0, 1, 2] = {0} := by
    unfold knapsackGreedy
    rw [hfilt]
    dsimp only [List.length_cons, List.length_nil]
    refine (show ∀ s g : Finset (Fin 3) × ℝ, s = ({0}, 1) → g = ({1, 0}, 1) →
        (if s.2 < g.2 then g.1 else s.1) = {0} from fun s g hs hg => by
      rw [hs, hg]
      norm_num) _ _ ?_ ?_
    · change scanStep (fun S => (S, supermodSyn S)) (fun _ v => v) {0} (supermodSyn {0})
        ([1, 2].map ({·})) = ({0}, 1)
      simp only [List.map_cons, List.map_nil, scanStep, supermodSyn, Finset.mem_singleton]
      norm_num
    · let step S v c cs := scanStep (fun x => (x, supermodSyn (insert x S)))
        (fun x u => (u - v) / w x) c (supermodSyn (insert c S)) cs
      have ⟨hp1, hp2⟩ : step ∅ (supermodSyn ∅) 0 [1, 2] = (0, 1) ∧
          step {0} 1 1 [2] = (1, 1) := by
        simp only [step, scanStep, supermodSyn, w, Finset.notMem_empty, Finset.mem_insert,
          Finset.mem_singleton]
        norm_num
      conv_lhs => whnf
      change (if _ then _ else _) = _
      refine congr_ite_loop _ (by norm_num [w]) hp1 [1, 2] (by decide) ?_
      conv_lhs => whnf
      change (if _ then _ else _) = _
      refine congr_ite_loop _ (by norm_num [w]) hp2 [2] (by decide) ?_
      conv_lhs => whnf
      change (if _ then _ else _) = _
      rw [ite_eq_right (by norm_num [w])]
      rfl
  rw [hknap]
  simp only [supermodSyn, Finset.mem_insert, Finset.mem_singleton]
  norm_num
  linarith [exp_neg_one_lt_half]

/-- Necessity of `hmono : Monotone f` in `half_one_sub_exp_neg_one_mul_le_knapsackGreedy`: on
`Fin 5` with unit weights, `B = 5`, and `OPT = {0, 1, 2, 3}`, the nonnegative directed-cut sum
`f S = ∑ i : Fin 4, directedCut i.castSucc 4 S` is submodular with `f ∅ = 0` and `f OPT = 4`, yet
every singleton has value `≤ 1` and density greedy inserts all 5 items (including poison `4`) to
reach value `0`, so `knapsackGreedy` attains `1 < ((1 - exp (-1)) / 2) * 4`. -/
theorem knapsackGreedy_drop_monotone :
    ∃ (f : Finset (Fin 5) → ℝ) (w : Fin 5 → ℝ) (B : ℝ) (xs : List (Fin 5)) (OPT : Finset (Fin 5)),
      IsSubmodular f ∧ 0 ≤ f ∅ ∧ (∀ x ∈ xs, 0 < w x) ∧ OPT ⊆ xs.toFinset ∧ modularSum w OPT ≤ B ∧
      ¬ Monotone f ∧
      ¬ (((1 - Real.exp (-1)) / 2) * f OPT ≤ f (knapsackGreedy f w B xs)) := by
  let f : Finset (Fin 5) → ℝ := fun S => ∑ i : Fin 4, directedCut i.castSucc 4 S
  let w : Fin 5 → ℝ := fun _ => 1
  have hf_eq : ∀ S : Finset (Fin 5), f S =
      (if (0 : Fin 5) ∈ S ∧ (4 : Fin 5) ∉ S then (1 : ℝ) else 0) +
      (if (1 : Fin 5) ∈ S ∧ (4 : Fin 5) ∉ S then 1 else 0) +
      (if (2 : Fin 5) ∈ S ∧ (4 : Fin 5) ∉ S then 1 else 0) +
      (if (3 : Fin 5) ∈ S ∧ (4 : Fin 5) ∉ S then 1 else 0) := fun S => by
    simp only [f, Fin.sum_univ_four, directedCut]
    rfl
  refine ⟨f, w, 5, [0, 1, 2, 3, 4], {0, 1, 2, 3},
    isSubmodular_sum Finset.univ (fun (i : Fin 4) _ => isSubmodular_directedCut i.castSucc 4),
    by simp only [f, directedCut, Finset.notMem_empty, false_and, ↓reduceIte,
      Finset.sum_const_zero, le_refl],
    fun _ _ => zero_lt_one, by decide, by norm_num [modularSum, w], ?_, ?_⟩
  · intro hm
    have hle := hm (show ({0} : Finset (Fin 5)) ⊆ {0, 4} by decide)
    rw [hf_eq, hf_eq] at hle
    simp only [Finset.mem_singleton, Finset.mem_insert] at hle
    norm_num at hle
  · have hfilt : ([0, 1, 2, 3, 4] : List (Fin 5)).eraseDups.filter (fun x => decide (w x ≤ 5)) =
        [0, 1, 2, 3, 4] := by
      rw [show ([0, 1, 2, 3, 4] : List (Fin 5)).eraseDups = [0, 1, 2, 3, 4] by decide]
      simp only [w, List.filter_cons, List.filter_nil]
      norm_num
    have hknap : knapsackGreedy f w 5 [0, 1, 2, 3, 4] = {0} := by
      unfold knapsackGreedy
      rw [hfilt]
      dsimp only [List.length_cons, List.length_nil]
      refine (show ∀ s g : Finset (Fin 5) × ℝ, s = ({0}, 1) → g = ({4, 3, 2, 1, 0}, 0) →
          (if s.2 < g.2 then g.1 else s.1) = {0} from fun s g hs hg => by
        rw [hs, hg]
        norm_num) _ _ ?_ ?_
      · change scanStep (fun S => (S, f S)) (fun _ v => v) {0} (f {0})
          ([1, 2, 3, 4].map ({·})) = ({0}, 1)
        simp only [List.map_cons, List.map_nil, scanStep, hf_eq, Finset.mem_singleton]
        norm_num
      · let step S v c cs := scanStep (fun x => (x, f (insert x S)))
          (fun x u => (u - v) / w x) c (f (insert c S)) cs
        have ⟨hp1, hp2, hp3, hp4, hp5⟩ : step ∅ (f ∅) 0 [1, 2, 3, 4] = (0, 1) ∧
            step {0} 1 1 [2, 3, 4] = (1, 2) ∧ step {1, 0} 2 2 [3, 4] = (2, 3) ∧
            step {2, 1, 0} 3 3 [4] = (3, 4) ∧ step {3, 2, 1, 0} 4 4 [] = (4, 0) := by
          simp only [step, scanStep, hf_eq, w, Finset.notMem_empty, Finset.mem_insert,
            Finset.mem_singleton]
          norm_num
        conv_lhs => whnf
        change (if _ then _ else _) = _
        refine congr_ite_loop _ (by norm_num [w]) hp1 [1, 2, 3, 4] (by decide) ?_
        conv_lhs => whnf
        change (if _ then _ else _) = _
        refine congr_ite_loop _ (by norm_num [w]) hp2 [2, 3, 4] (by decide) ?_
        conv_lhs => whnf
        change (if _ then _ else _) = _
        refine congr_ite_loop _ (by norm_num [w]) hp3 [3, 4] (by decide) ?_
        conv_lhs => whnf
        change (if _ then _ else _) = _
        refine congr_ite_loop _ (by norm_num [w]) hp4 [4] (by decide) ?_
        conv_lhs => whnf
        change (if _ then _ else _) = _
        refine congr_ite_loop _ (by norm_num [w]) hp5 [] (by decide) rfl
    rw [hknap, hf_eq, hf_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    norm_num
    linarith [exp_neg_one_lt_half]

/-- Necessity of `hf0 : 0 ≤ f ∅` in `half_one_sub_exp_neg_one_mul_le_knapsackGreedy`: constant
`f _ = -1` on `xs = []`, `B = 0`, `OPT = ∅` satisfies all other hypotheses while
`((1 - exp (-1)) / 2) * (-1) > -1`. -/
theorem knapsackGreedy_drop_empty_nonneg :
    ∃ (f : Finset (Fin 1) → ℝ) (w : Fin 1 → ℝ) (B : ℝ) (xs : List (Fin 1)) (OPT : Finset (Fin 1)),
      IsSubmodular f ∧ Monotone f ∧ (∀ x ∈ xs, 0 < w x) ∧ OPT ⊆ xs.toFinset ∧
      modularSum w OPT ≤ B ∧ ¬ (0 ≤ f ∅) ∧
      ¬ (((1 - Real.exp (-1)) / 2) * f OPT ≤ f (knapsackGreedy f w B xs)) := by
  refine ⟨fun _ => -1, fun _ => 1, 0, [], ∅, fun _ _ => le_rfl, fun _ _ _ => le_rfl,
    (fun _ hx => nomatch hx), Finset.empty_subset _, by simp only [modularSum_empty, le_refl],
    by norm_num, ?_⟩
  rw [knapsackGreedy_nil]
  linarith [Real.exp_pos (-1)]

/-- Necessity of `hw : ∀ x ∈ xs, 0 < w x` in `half_one_sub_exp_neg_one_mul_le_knapsackGreedy`: with
negative weight `w 0 = -1`, `w 1 = 2`, and `B = 1`, `OPT = {0, 1}` fits in budget `1`, yet item `1`
exceeds `B` individually and is discarded by `knapsackGreedy`'s feasibility filter, giving value `0`
against `f OPT = 1`. -/
theorem knapsackGreedy_drop_weight_pos :
    ∃ (f : Finset (Fin 2) → ℝ) (w : Fin 2 → ℝ) (B : ℝ) (xs : List (Fin 2)) (OPT : Finset (Fin 2)),
      IsSubmodular f ∧ Monotone f ∧ 0 ≤ f ∅ ∧ OPT ⊆ xs.toFinset ∧ modularSum w OPT ≤ B ∧
      ¬ (∀ x ∈ xs, 0 < w x) ∧
      ¬ (((1 - Real.exp (-1)) / 2) * f OPT ≤ f (knapsackGreedy f w B xs)) := by
  let v : Fin 2 → ℝ := fun i => if i = 1 then 1 else 0
  let w : Fin 2 → ℝ := fun i => if i = 0 then -1 else 2
  let f : Finset (Fin 2) → ℝ := modularSum v
  have hfeas : modularSum w {0, 1} ≤ 1 := by
    simp only [modularSum, w, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    norm_num
  refine ⟨f, w, 1, [0, 1], {0, 1}, isSubmodular_modularSum v,
    monotone_modularSum (fun i => by fin_cases i <;> norm_num [v]),
    by simp only [f, modularSum_empty, le_refl], by decide, hfeas,
    fun hw => by
      have h0 := hw 0 List.mem_cons_self
      simp only [w, ↓reduceIte] at h0
      linarith, ?_⟩
  have hfilt : ([0, 1] : List (Fin 2)).eraseDups.filter (fun x => decide (w x ≤ 1)) = [0] := by
    rw [show ([0, 1] : List (Fin 2)).eraseDups = [0, 1] by decide]
    simp only [w, List.filter_cons, List.filter_nil]
    norm_num
  have hknap : knapsackGreedy f w 1 [0, 1] = {0} := by
    unfold knapsackGreedy
    rw [hfilt]
    dsimp only [List.length_singleton, List.map_nil]
    change (if f {0} < (if (0 : ℝ) + w 0 ≤ 1 then ({0}, f {0}) else (∅, f ∅)).2
      then (if (0 : ℝ) + w 0 ≤ 1 then ({0}, f {0}) else (∅, f ∅)).1 else {0}) = {0}
    simp only [w, ↓reduceIte]
    norm_num
  have hval : f (knapsackGreedy f w 1 [0, 1]) = 0 := by
    rw [hknap]
    simp only [f, modularSum, Finset.sum_singleton, v]
    norm_num
  have hopt : f {0, 1} = 1 := by
    simp only [f, modularSum, v, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    norm_num
  rw [hval, hopt]
  linarith [exp_neg_one_lt_half]

/-- Necessity of `hOPT_sub : OPT ⊆ xs.toFinset` in
`half_one_sub_exp_neg_one_mul_le_knapsackGreedy`: with `xs = []`, `OPT = {0}`, `w = 1`, `B = 1`,
`knapsackGreedy` returns `∅` of value `0` against `f OPT = 1`. -/
theorem knapsackGreedy_drop_opt_subset :
    ∃ (f : Finset (Fin 1) → ℝ) (w : Fin 1 → ℝ) (B : ℝ) (xs : List (Fin 1)) (OPT : Finset (Fin 1)),
      IsSubmodular f ∧ Monotone f ∧ 0 ≤ f ∅ ∧ (∀ x ∈ xs, 0 < w x) ∧ modularSum w OPT ≤ B ∧
      ¬ (OPT ⊆ xs.toFinset) ∧
      ¬ (((1 - Real.exp (-1)) / 2) * f OPT ≤ f (knapsackGreedy f w B xs)) := by
  let f : Finset (Fin 1) → ℝ := modularSum (fun _ => 1)
  refine ⟨f, fun _ => 1, 1, [], {0}, isSubmodular_modularSum _,
    monotone_modularSum (fun _ => zero_le_one), by simp only [f, modularSum_empty, le_refl],
    (fun _ hx => nomatch hx), by simp only [modularSum, Finset.sum_singleton, le_refl], by decide,
    ?_⟩
  rw [knapsackGreedy_nil]
  simp only [f, modularSum, Finset.sum_empty, Finset.sum_singleton]
  linarith [exp_neg_one_lt_half]

/-- Necessity of `hOPT_feas : modularSum w OPT ≤ B` in
`half_one_sub_exp_neg_one_mul_le_knapsackGreedy`: on `Fin 1` with `w 0 = 2`, `B = 1`, and
`OPT = {0}`, item `0` exceeds the budget so `knapsackGreedy` returns `∅` of value `0` against
`f OPT = 1`. -/
theorem knapsackGreedy_drop_opt_feas :
    ∃ (f : Finset (Fin 1) → ℝ) (w : Fin 1 → ℝ) (B : ℝ) (xs : List (Fin 1)) (OPT : Finset (Fin 1)),
      IsSubmodular f ∧ Monotone f ∧ 0 ≤ f ∅ ∧ (∀ x ∈ xs, 0 < w x) ∧ OPT ⊆ xs.toFinset ∧
      ¬ (modularSum w OPT ≤ B) ∧
      ¬ (((1 - Real.exp (-1)) / 2) * f OPT ≤ f (knapsackGreedy f w B xs)) := by
  let f : Finset (Fin 1) → ℝ := modularSum (fun _ => 1)
  let w : Fin 1 → ℝ := fun _ => 2
  have hnot_feas : ¬ (modularSum w {0} ≤ 1) := by
    simp only [modularSum, w, Finset.sum_singleton]
    norm_num
  refine ⟨f, w, 1, [0], {0}, isSubmodular_modularSum _, monotone_modularSum (fun _ => zero_le_one),
    by simp only [f, modularSum_empty, le_refl], fun _ _ => by norm_num [w], by decide,
    hnot_feas, ?_⟩
  have hsub : knapsackGreedy f w 1 [0] ⊆ ({0} : Finset (Fin 1)) := by
    have h := knapsackGreedy_subset_toFinset f w 1 [0]
    rwa [show ([0] : List (Fin 1)).toFinset = {0} by decide] at h
  have hfeas := modularSum_knapsackGreedy_le f w (B := 1) zero_le_one [0]
  have hemp : knapsackGreedy f w 1 [0] = ∅ := by
    rcases Finset.subset_singleton_iff.mp hsub with h | h
    · exact h
    · rw [h] at hfeas
      simp only [modularSum, w, Finset.sum_singleton] at hfeas
      linarith
  rw [hemp]
  simp only [f, modularSum, Finset.sum_empty, Finset.sum_singleton]
  linarith [exp_neg_one_lt_half]

end CslibFrontierTests.HypothesisTightness
