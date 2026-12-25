/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ChomskyNormalForm.Conversion
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The size of the Chomsky normal form

The conversion `ContextFreeGrammar.toChomskyNormalForm` ([Sipser, Theorem 2.9][Sipser2013];
[Autebert, Berstel, and Boasson, Theorem 3.1][AutebertBerstelBoasson1997]) is effective, and this
module bounds the size of its result. Let `g` have `p` rules with `n` distinct left-hand sides, and
let every right-hand side have length at most `m`. Then the steps give at most

1. `p * 2 ^ m` rules after removing `ε`-rules, since each set of erased positions of a right-hand
   side can give a new rule (`Cslib.ForMathlib.ContextFreeGrammar.card_elimNilRules_le`);
2. `n * (p * 2 ^ m)` rules after removing unit rules, since each left-hand side can inherit each
   remaining rule (`Cslib.ForMathlib.ContextFreeGrammar.card_elimUnitRules_le`);
3. `2 * m - 1` rules for each of these after isolating terminals and splitting long right-hand sides
   (`Cslib.length_properRulesToCNFRules_le`);
4. twice as many after adding the fresh start symbol
   (`Cslib.ChomskyNormalFormGrammar.length_rules_freshStart_le`).

So the conversion is polynomial in the number of rules and exponential only in `m`. The exponential
factor comes from removing `ε`-rules before splitting long right-hand sides, and this conversion
attains it: a rule `S → A₁ ⋯ Aₘ` with distinct nullable `Aᵢ` gives `2 ^ m - 1` rules. Neither source
states a size bound; the bounds here are for the conversion of this library. A right-hand side of a
rule in Chomsky normal form has length at most `2`, so the number of rules also bounds the total
length of the grammar and the number of nonterminals that occur in it
(`Cslib.ChomskyNormalFormGrammar.card_nonterminals_le`) up to a constant factor.

## Main definitions

* `Cslib.ChomskyNormalFormGrammar.nonterminals`: the finitely many nonterminals that occur in a
  grammar.

## Main results

* `Cslib.ForMathlib.ContextFreeGrammar.length_rules_toChomskyNormalForm_le`: the number of rules of
  the Chomsky normal form is at most `2 * (n * (p * 2 ^ m) * (2 * m - 1))`.
* `Cslib.ForMathlib.ContextFreeGrammar.exists_chomskyNormalFormGrammar_size_le`: every context-free
  grammar has an equivalent grammar in Chomsky normal form within these bounds on the numbers of
  rules and nonterminals.

## References

* [J.-M. Autebert, J. Berstel, L. Boasson, *Context-Free Languages and Pushdown Automata*]
  [AutebertBerstelBoasson1997]
* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
-/

public section

namespace Cslib.ChomskyNormalFormGrammar

variable {T : Type*} (G : ChomskyNormalFormGrammar T) [DecidableEq G.NT]

/-- The nonterminals that occur in `G`: the start symbol and the nonterminals of the rules. The
type `G.NT` may contain further, unused, elements. -/
def nonterminals : Finset G.NT :=
  insert G.initial (G.rules.flatMap fun | .leaf A _ => [A] | .node A B C => [A, B, C]).toFinset

/-- The start symbol occurs in `G`. -/
theorem initial_mem_nonterminals : G.initial ∈ G.nonterminals :=
  Finset.mem_insert_self _ _

variable {G} in
/-- The nonterminals of every rule of `G` occur in `G`. -/
theorem mem_nonterminals_of_mem_rules {r : ChomskyNormalFormRule T G.NT} (hr : r ∈ G.rules)
    {A : G.NT} (hA : A = r.input ∨ .nonterminal A ∈ r.output) : A ∈ G.nonterminals := by
  refine Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨r, hr, ?_⟩))
  cases r <;> simpa [ChomskyNormalFormRule.input, ChomskyNormalFormRule.output] using hA

/-- At most three nonterminals for each rule occur in `G`, besides the start symbol. -/
theorem card_nonterminals_le : G.nonterminals.card ≤ 3 * G.rules.length + 1 := by
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((List.toFinset_card_le _).trans ?_))
  induction G.rules with
  | nil => simp
  | cons r rs ih => cases r <;> grind

/-- A fresh start symbol at most doubles the number of rules. -/
theorem length_rules_freshStart_le (nil : Bool) :
    (G.freshStart nil).rules.length ≤ 2 * G.rules.length := by
  simp only [freshStart]
  induction G.rules with
  | nil => simp
  | cons r rs ih => cases r <;> grind

end Cslib.ChomskyNormalFormGrammar

namespace Cslib.ForMathlib.ContextFreeGrammar

open _root_.ContextFreeGrammar

variable {T : Type*} [DecidableEq T] (g : ContextFreeGrammar T) [DecidableEq g.NT] {m : ℕ}

/-- Removing `ε`-rules and unit rules from a grammar whose right-hand sides have length at most `m`
gives at most `n * (p * 2 ^ m)` rules, for `p` rules with `n` distinct left-hand sides. -/
theorem card_rules_toProper_le (hm : ∀ r ∈ g.rules, r.output.length ≤ m) :
    (toProper g).rules.card ≤
      (g.rules.image ContextFreeRule.input).card * (g.rules.card * 2 ^ m) := by
  refine (card_elimUnitRules_le (elimNil g)).trans (Nat.mul_le_mul (Finset.card_le_card ?_) ?_)
  · intro A hA
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨r', hr', hin, -⟩ := exists_sublist_of_mem_elimNilRules hr
    exact Finset.mem_image.mpr ⟨r', hr', hin⟩
  · exact (card_elimNilRules_le g).trans <| Finset.sum_le_card_nsmul _ _ _ fun r hr =>
      Nat.pow_le_pow_right two_pos (hm r hr)

/-- Removing `ε`-rules and unit rules does not lengthen right-hand sides. -/
theorem length_output_le_of_mem_toProper (hm : ∀ r ∈ g.rules, r.output.length ≤ m)
    {r : ContextFreeRule T g.NT} (hr : r ∈ (toProper g).rules) : r.output.length ≤ m := by
  obtain ⟨-, r₂, hr₂, hout⟩ := exists_rules_of_mem_elimUnitRules hr
  obtain ⟨r₁, hr₁, -, hsub⟩ := exists_sublist_of_mem_elimNilRules hr₂
  exact hout ▸ hsub.length_le.trans (hm r₁ hr₁)

/-- **Size of the Chomsky normal form.** For a grammar `g` with `p` rules, `n` distinct left-hand
sides and right-hand sides of length at most `m`, the grammar `g.toChomskyNormalForm rules` has at
most `2 * (n * (p * 2 ^ m) * (2 * m - 1))` rules: polynomial in the number of rules and exponential
in `m`. The list `rules` enumerates rules of `toProper g` without repetitions. -/
theorem length_rules_toChomskyNormalForm_le (hm : ∀ r ∈ g.rules, r.output.length ≤ m)
    {rules : List (ContextFreeRule T g.NT)} (hnodup : rules.Nodup)
    (hrules : ∀ r ∈ rules, r ∈ (toProper g).rules) :
    (g.toChomskyNormalForm rules).rules.length ≤
      2 * ((g.rules.image ContextFreeRule.input).card * (g.rules.card * 2 ^ m) * (2 * m - 1)) := by
  refine (ChomskyNormalFormGrammar.length_rules_freshStart_le _ _).trans
    (Nat.mul_le_mul_left 2 ((length_properRulesToCNFRules_le rules).trans ?_))
  have hlen : rules.length ≤ (toProper g).rules.card := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card fun r hr => hrules r (List.mem_toFinset.mp hr)
  have hsum := List.sum_le_length_nsmul (rules.map fun r => 2 * r.output.length - 1) (2 * m - 1)
    (List.forall_mem_map.mpr fun r hr => by
      have := length_output_le_of_mem_toProper g hm (hrules r hr)
      omega)
  rw [List.length_map, smul_eq_mul] at hsum
  exact hsum.trans (Nat.mul_le_mul_right _ (hlen.trans (card_rules_toProper_le g hm)))

omit [DecidableEq T] [DecidableEq g.NT] in
/-- Every context-free grammar `g` with right-hand sides of length at most `m` has an equivalent
grammar in Chomsky normal form ([Sipser2013, Theorem 2.9]; [AutebertBerstelBoasson1997,
Theorem 3.1]) with at most `B = 2 * (p ^ 2 * 2 ^ m * (2 * m - 1))` rules, for `p` the number of
rules of `g`, and at most `3 * B + 1` nonterminals. -/
theorem exists_chomskyNormalFormGrammar_size_le (hm : ∀ r ∈ g.rules, r.output.length ≤ m) :
    ∃ G : ChomskyNormalFormGrammar T, G.toCFG.language = g.language ∧
      (∀ r ∈ G.rules, .nonterminal G.initial ∉ r.output) ∧
      G.rules.length ≤ 2 * (g.rules.card ^ 2 * 2 ^ m * (2 * m - 1)) ∧
      ∃ N : Finset G.NT, G.initial ∈ N ∧
        (∀ r ∈ G.rules, ∀ A, A = r.input ∨ .nonterminal A ∈ r.output → A ∈ N) ∧
        N.card ≤ 3 * (2 * (g.rules.card ^ 2 * 2 ^ m * (2 * m - 1))) + 1 := by
  classical
  let G := g.toChomskyNormalForm (toProper g).rules.toList
  have hlen : G.rules.length ≤ 2 * (g.rules.card ^ 2 * 2 ^ m * (2 * m - 1)) := by
    refine (length_rules_toChomskyNormalForm_le g hm (Finset.nodup_toList _)
      fun _ => Finset.mem_toList.mp).trans ?_
    rw [sq, Nat.mul_assoc g.rules.card g.rules.card]
    gcongr
    exact Finset.card_image_le
  exact ⟨G, g.language_toChomskyNormalForm fun _ => Finset.mem_toList,
    initial_notMem_output_toChomskyNormalForm g _, hlen, G.nonterminals,
    G.initial_mem_nonterminals,
    fun _ hr _ => ChomskyNormalFormGrammar.mem_nonterminals_of_mem_rules hr,
    G.card_nonterminals_le.trans (by gcongr)⟩

end Cslib.ForMathlib.ContextFreeGrammar
