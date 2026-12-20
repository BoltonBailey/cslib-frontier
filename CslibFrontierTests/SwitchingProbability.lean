/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.DecisionTree.SwitchingProbability
import CslibFrontier.Foundations.Data.Nat.Choose.Ratio
import Mathlib.Tactic.NormNum

/-! # Checked clients for Arora–Barak, Lemma 13.2 and Exercise 13.3(a)

The hypotheses are satisfiable: the conjunction `x₀ ∧ x₁` is a `2`-DNF, the disjunction `x₀ ∨ x₁`
is a `1`-DNF (the case `k = 1`), and the corrected binomial inequality applies at `n = 5`,
`t = 3`. -/

set_option linter.privateModule false

open Finset Cslib Cslib.Logic.PL Cslib.BitString
open Cslib.ForMathlib.Nat (choose_add_le_choose_mul_div_pow)

open Classical in
/-- Lemma 13.2 for the `2`-DNF `x₀ ∧ x₁` on `n ≥ 2` variables. -/
example (n s t : ℕ) (hn : 2 ≤ n) :
    (#{ρ ∈ PartialAssignment.withFree (Fin n) (n - t) |
        ¬ ∃ G : CNF (Fin n), (∀ c ∈ G, c.length ≤ s) ∧
          ∀ x, CNF.eval x G = (ρ.fill x ⟨0, by omega⟩ && ρ.fill x ⟨1, by omega⟩)} : ℝ) /
      #(PartialAssignment.withFree (Fin n) (n - t)) ≤
    (((n - t : ℕ) : ℝ) * 2 ^ 10 / n) ^ ((s : ℝ) / 2) := by
  have h := DNF.card_filter_not_cnf_div_card_le (n := n) (s := s) (t := t) (k := 2)
    (f := fun x => x ⟨0, by omega⟩ && x ⟨1, by omega⟩)
    ⟨[[(⟨0, by omega⟩, true), (⟨1, by omega⟩, true)]], by simp, fun x => by
      simp [DNF.eval, Term.eval, Literal.eval]⟩
  exact_mod_cast h

open Classical in
/-- Lemma 13.2 at `k = 1`, for the `1`-DNF `x₀ ∨ x₁` on `n ≥ 2` variables: the bound is
`((n - t) / n) ^ (s / 2)`. -/
example (n s t : ℕ) (hn : 2 ≤ n) :
    (#{ρ ∈ PartialAssignment.withFree (Fin n) (n - t) |
        ¬ ∃ G : CNF (Fin n), (∀ c ∈ G, c.length ≤ s) ∧
          ∀ x, CNF.eval x G = (ρ.fill x ⟨0, by omega⟩ || ρ.fill x ⟨1, by omega⟩)} : ℝ) /
      #(PartialAssignment.withFree (Fin n) (n - t)) ≤
    (((n - t : ℕ) : ℝ) / n) ^ ((s : ℝ) / 2) := by
  have h := DNF.card_filter_not_cnf_div_card_le (n := n) (s := s) (t := t) (k := 1)
    (f := fun x => x ⟨0, by omega⟩ || x ⟨1, by omega⟩)
    ⟨[[(⟨0, by omega⟩, true)], [(⟨1, by omega⟩, true)]], by simp, fun x => by
      simp [DNF.eval, Term.eval, Literal.eval]⟩
  simpa using h

/-- Exercise 13.3(a), corrected, at `n = 5`, `t = 3`, `k = 1` (both conjuncts). -/
example :
    ((5 : ℕ).choose (3 + 1) : ℝ) ≤ (5 : ℕ).choose 3 * (((5 - 3 : ℕ) : ℝ) / 3) ^ 1 ∧
      ((5 : ℕ).choose 3 : ℝ) * (((5 - 3 : ℕ) : ℝ) / 3) ^ 1 ≤
        (5 : ℕ).choose 3 * (2 * ((5 - 3 : ℕ) : ℝ) / 5) ^ 1 :=
  choose_add_le_choose_mul_div_pow (by norm_num) (by norm_num)

/-- Boundary witness for Exercise 13.3(a) at minimal valid `t = n = 1`, `k = 1`
(`n < 2 * t` and `t ≤ n`, so `0 < n`, `0 < t`, and `n - t = 0` without `ℕ`-truncation). -/
example :
    ((1 : ℕ).choose (1 + 1) : ℝ) ≤ (1 : ℕ).choose 1 * (((1 - 1 : ℕ) : ℝ) / (1 : ℕ)) ^ 1 ∧
      ((1 : ℕ).choose 1 : ℝ) * (((1 - 1 : ℕ) : ℝ) / (1 : ℕ)) ^ 1 ≤
        (1 : ℕ).choose 1 * (2 * ((1 - 1 : ℕ) : ℝ) / (1 : ℕ)) ^ 1 :=
  choose_add_le_choose_mul_div_pow (n := 1) (t := 1) (k := 1) (by norm_num) le_rfl
