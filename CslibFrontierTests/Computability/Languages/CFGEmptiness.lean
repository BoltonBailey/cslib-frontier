/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.Classes.P.CFGEmptiness

/-!
# Checks for emptiness of context-free grammars

Runs the marking procedure of `CslibFrontier.Computability.Languages.Emptiness` on grammars over
`Bool`: without rules, with an `ε`-rule, with a cycle of unit rules that is never left, with a chain
of rules that needs as many rounds as there are rules, with a start rule that contains one
generating and one non-generating nonterminal, with recursion that a second rule ends, and with an
initial nonterminal that has no rule. It also uses the correctness theorem for a grammar whose
nonterminals are not numbers, and the membership in `P` for two alphabets.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CFGEmptiness

open Cslib.Language Cslib.Complexity Cslib.ForMathlib.ContextFreeGrammar

/-- No rules. -/
def noRules : ListGrammar Bool := ⟨0, []⟩

/-- `0 → ε`. -/
def epsilon : ListGrammar Bool := ⟨0, [⟨0, []⟩]⟩

/-- `0 → 1`, `1 → 0`, `1 → 0 a 1`. -/
def cycle : ListGrammar Bool :=
  ⟨0, [⟨0, [.nonterminal 1]⟩, ⟨1, [.nonterminal 0]⟩,
    ⟨1, [.nonterminal 0, .terminal true, .nonterminal 1]⟩]⟩

/-- `0 → 1`, `1 → 2 2`, `2 → 3 b`, `3 → a`. -/
def chain : ListGrammar Bool :=
  ⟨0, [⟨0, [.nonterminal 1]⟩, ⟨1, [.nonterminal 2, .nonterminal 2]⟩,
    ⟨2, [.nonterminal 3, .terminal false]⟩, ⟨3, [.terminal true]⟩]⟩

/-- `0 → 1 2`, `1 → a`, `2 → a 2`. -/
def halfDead : ListGrammar Bool :=
  ⟨0, [⟨0, [.nonterminal 1, .nonterminal 2]⟩, ⟨1, [.terminal true]⟩,
    ⟨2, [.terminal true, .nonterminal 2]⟩]⟩

/-- `0 → a 0 b`, `0 → ε`. -/
def balanced : ListGrammar Bool :=
  ⟨0, [⟨0, [.terminal true, .nonterminal 0, .terminal false]⟩, ⟨0, []⟩]⟩

/-- Initial nonterminal `5`, and the rule `0 → a`. -/
def noStartRule : ListGrammar Bool := ⟨5, [⟨0, [.terminal true]⟩]⟩

/-! ### Emptiness is decided by evaluation -/

example : noRules.toGrammar.language = 0 := by decide
example : epsilon.toGrammar.language ≠ 0 := by decide
example : cycle.toGrammar.language = 0 := by decide
example : chain.toGrammar.language ≠ 0 := by decide
example : halfDead.toGrammar.language = 0 := by decide
example : (balanced.toGrammar.language : Set (List Bool)).Nonempty := by decide
example : noStartRule.toGrammar.language = 0 := by decide

/-! ### The marks -/

example : generatingNTs cycle.rules = [] := by decide
example : generatingNTs chain.rules = [0, 1, 2, 3] := by decide
example : generatingNTs halfDead.rules = [1] := by decide

/-- One round less than there are rules is not enough for `chain`. -/
example : 0 ∉ (generatingRound chain.rules)^[chain.rules.length - 1] [] := by decide

/-! ### Grammars with other nonterminals -/

/-- `S → A`, `A → A`, with nonterminals `S = false` and `A = true`. -/
def loopRules : List (ContextFreeRule Bool Bool) :=
  [⟨false, [.nonterminal true]⟩, ⟨true, [.nonterminal true]⟩]

example : (⟨Bool, false, loopRules.toFinset⟩ : ContextFreeGrammar Bool).language = 0 :=
  (language_eq_zero_iff (g := ⟨Bool, false, loopRules.toFinset⟩) (rules := loopRules)
    fun _ => List.mem_toFinset.symm).mpr (by decide)

/-! ### Membership in `P` -/

example : cfgEmptiness Bool ∈ P (encListGrammar Bool Turing.MultiTapeTM.encBool) :=
  cfgEmptiness_mem_P _

example : cfgNonemptiness ℕ ∈ P (encListGrammar ℕ Turing.MultiTapeTM.encUnary) :=
  cfgNonemptiness_mem_P _

example : cycle ∈ cfgEmptiness Bool := show cycle.toGrammar.language = 0 by decide

example : chain ∈ cfgNonemptiness Bool :=
  show (chain.toGrammar.language : Set (List Bool)).Nonempty by decide

end CslibFrontierTests.CFGEmptiness
