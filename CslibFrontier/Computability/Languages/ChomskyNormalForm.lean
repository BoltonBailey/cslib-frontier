/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Computability.ContextFreeGrammar

/-!
# Grammars in Chomsky normal form

In Sipser's definition [Sipser, Definition 2.8][Sipser2013], a context-free grammar is in
Chomsky normal form when every rule has the form `A → B C` or `A → a`, where `B` and `C` are not
the start symbol `S`, except that the rule `S → ε` is permitted. Hopcroft, Motwani and Ullman's
normal form [Hopcroft2006] has no `ε`-rule and allows `S` on right-hand sides.
`Cslib.ChomskyNormalFormGrammar` covers both: its rules form a list, so that algorithms can
iterate over them, and a Boolean flag records the rule `S → ε`. Only when that flag is set must
`S` occur on no right-hand side; this is what keeps `ε` out of the languages of all the other
nonterminals. Sipser's form is the case in which `S` occurs on no right-hand side regardless.
`ChomskyNormalFormGrammar.toCFG` reads the grammar as a Mathlib `ContextFreeGrammar`, and every
statement about derivations and languages is made through it.

The design (rule constructors `leaf` and `node`, the field names `NT`, `initial` and `rules`, and
the embedding `toCFG`) follows Loitzl and Dvořák's Mathlib pull request
leanprover-community/mathlib4#19943, which was closed unmerged and had no `ε`-rule.

## Main definitions

* `Cslib.ChomskyNormalFormRule`: a rule `A → a` (`leaf`) or `A → B C` (`node`).
* `Cslib.ChomskyNormalFormGrammar`: a grammar in Chomsky normal form, with an optional `S → ε`.
* `Cslib.ChomskyNormalFormGrammar.toCFG`: the grammar as a Mathlib `ContextFreeGrammar`.

## Main results

* `Cslib.ChomskyNormalFormGrammar.derives_nil_iff`: only the start symbol derives `ε`, and only
  with the rule `S → ε`.
* `Cslib.ChomskyNormalFormGrammar.mem_language_nil_iff`: `ε` is in the language iff the grammar
  has the rule `S → ε`.
* `Cslib.ChomskyNormalFormGrammar.derives_iff_of_ne_nil`: a nonterminal `A` derives a nonempty
  word `w` iff `w = a` with a rule `A → a`, or `w = u v` with `u` and `v` nonempty and a rule
  `A → B C` such that `B` derives `u` and `C` derives `v`.

## References

* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
* [J. E. Hopcroft, R. Motwani and J. D. Ullman, *Introduction to Automata Theory, Languages,
  and Computation*][Hopcroft2006]
-/

public section

namespace Cslib

/-- A rule of a grammar in Chomsky normal form, over terminals `T` and nonterminals `N`. -/
inductive ChomskyNormalFormRule (T N : Type*)
  /-- The rule `A → a`. -/
  | leaf (A : N) (a : T)
  /-- The rule `A → B C`. -/
  | node (A B C : N)
deriving DecidableEq, Repr

namespace ChomskyNormalFormRule

variable {T N : Type*}

/-- The left-hand side of a rule. -/
@[expose] def input : ChomskyNormalFormRule T N → N
  | leaf A _ => A
  | node A _ _ => A

/-- The right-hand side of a rule. -/
@[expose] def output : ChomskyNormalFormRule T N → List (Symbol T N)
  | leaf _ a => [.terminal a]
  | node _ B C => [.nonterminal B, .nonterminal C]

/-- A rule in Chomsky normal form as a context-free rule. -/
@[expose] def toContextFreeRule (r : ChomskyNormalFormRule T N) : ContextFreeRule T N :=
  ⟨r.input, r.output⟩

@[simp] theorem input_toContextFreeRule (r : ChomskyNormalFormRule T N) :
    r.toContextFreeRule.input = r.input := rfl

@[simp] theorem output_toContextFreeRule (r : ChomskyNormalFormRule T N) :
    r.toContextFreeRule.output = r.output := rfl

end ChomskyNormalFormRule

/-- A context-free grammar in Chomsky normal form over terminals `T`: rules `A → a` and
`A → B C`, together with the rule `S → ε` for the start symbol `S` when `nilRule` is set. With
that rule, `S` occurs on no right-hand side. -/
structure ChomskyNormalFormGrammar (T : Type*) where
  /-- The type of nonterminals. -/
  NT : Type
  /-- The start symbol. -/
  initial : NT
  /-- The rules `A → a` and `A → B C`. -/
  rules : List (ChomskyNormalFormRule T NT)
  /-- Whether the grammar has the rule `initial → ε`. -/
  nilRule : Bool
  /-- With the rule `initial → ε`, the start symbol occurs on no right-hand side. -/
  initial_notMem_output :
    nilRule = true → ∀ r ∈ rules, Symbol.nonterminal initial ∉ r.output

namespace ChomskyNormalFormGrammar

variable {T : Type*} (G : ChomskyNormalFormGrammar T)

open Classical in
/-- A grammar in Chomsky normal form as a Mathlib `ContextFreeGrammar`. -/
noncomputable abbrev toCFG : ContextFreeGrammar T where
  NT := G.NT
  initial := G.initial
  rules := (G.rules.map ChomskyNormalFormRule.toContextFreeRule).toFinset ∪
    if G.nilRule then {⟨G.initial, []⟩} else ∅

@[simp] theorem toCFG_initial : G.toCFG.initial = G.initial := rfl

/-- The rules of `G.toCFG` are those of `G` and, with `nilRule`, the rule `initial → ε`. -/
theorem mem_toCFG_rules {r : ContextFreeRule T G.NT} :
    r ∈ G.toCFG.rules ↔
      (∃ r' ∈ G.rules, r'.toContextFreeRule = r) ∨ (G.nilRule = true ∧ r = ⟨G.initial, []⟩) := by
  classical
  cases h : G.nilRule <;> simp [toCFG, h, or_comm]

variable {G}

/-- Every rule `r ∈ G.rules` yields a one-step production in `G.toCFG`. -/
theorem produces_of_mem_rules {r : ChomskyNormalFormRule T G.NT} (hr : r ∈ G.rules) :
    G.toCFG.Produces [.nonterminal r.input] r.output :=
  ⟨r.toContextFreeRule, G.mem_toCFG_rules.mpr (.inl ⟨r, hr, rfl⟩), .input_output⟩

/-- Every symbol of a sentential form deriving `ε` is the start symbol, which then has the rule
`S → ε`. -/
theorem eq_initial_of_derives_nil {u : List (Symbol T G.NT)} (h : G.toCFG.Derives u []) :
    ∀ s ∈ u, s = .nonterminal G.initial ∧ G.nilRule = true := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => simp
  | head hp _ ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    have hmid : r.input = G.initial ∧ G.nilRule = true := by
      rcases G.mem_toCFG_rules.mp hr with ⟨r', hr', rfl⟩ | ⟨hn, rfl⟩
      · have ⟨s', hs'⟩ : ∃ s', s' ∈ r'.output := by cases r' <;> exact ⟨_, .head _⟩
        obtain ⟨rfl, hn⟩ := ih s' (by simp [hs'])
        exact absurd hs' (G.initial_notMem_output hn r' hr')
      · exact ⟨rfl, hn⟩
    intro s hs
    simp only [List.mem_append, List.mem_singleton] at hs ih
    grind

/-- A nonterminal derives `ε` exactly when it is the start symbol and the grammar has the rule
`S → ε`. -/
theorem derives_nil_iff {A : G.NT} :
    G.toCFG.Derives [.nonterminal A] [] ↔ G.nilRule = true ∧ A = G.initial :=
  ⟨fun h => let ⟨hs, hn⟩ := eq_initial_of_derives_nil h _ List.mem_cons_self
    ⟨hn, Symbol.nonterminal.inj hs⟩, fun ⟨hn, hA⟩ => hA ▸ ContextFreeGrammar.Produces.single
      ⟨⟨G.initial, []⟩, G.mem_toCFG_rules.mpr (.inr ⟨hn, rfl⟩), .input_output⟩⟩

/-- The empty word is in the language exactly when the grammar has the rule `S → ε`. -/
theorem mem_language_nil_iff : [] ∈ G.toCFG.language ↔ G.nilRule = true := by
  simpa [ContextFreeGrammar.mem_language_iff] using derives_nil_iff (G := G) (A := G.initial)

/-- A nonterminal `A` derives a nonempty word `w` exactly when `w` is a letter `a` with a rule
`A → a`, or `w = u ++ v` for nonempty `u` and `v` and a rule `A → B C` such that `B` derives `u`
and `C` derives `v`. -/
theorem derives_iff_of_ne_nil {A : G.NT} {w : List T} (hw : w ≠ []) :
    G.toCFG.Derives [.nonterminal A] (w.map .terminal) ↔
      (∃ a, w = [a] ∧ .leaf A a ∈ G.rules) ∨
      ∃ B C u v, .node A B C ∈ G.rules ∧ u ≠ [] ∧ v ≠ [] ∧ w = u ++ v ∧
        G.toCFG.Derives [.nonterminal B] (u.map .terminal) ∧
        G.toCFG.Derives [.nonterminal C] (v.map .terminal) := by
  rw [ContextFreeGrammar.derives_nonterminal_iff]
  constructor
  · rintro (h | ⟨r, hr, rfl, hd⟩)
    · cases w <;> simp at h
    rcases G.mem_toCFG_rules.mp hr with ⟨r', hr', rfl⟩ | ⟨-, rfl⟩
    · cases r' with
      | leaf A a =>
        have hw' := (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hd
        exact .inl ⟨a, List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj) hw', hr'⟩
      | node A B C =>
        obtain ⟨x, y, hx, hy, hxy⟩ :=
          (show G.toCFG.Derives ([.nonterminal B] ++ [.nonterminal C]) _ from hd).append_split
        obtain ⟨u, v, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
        refine .inr ⟨B, C, u, v, hr', ?_, ?_, rfl, hx, hy⟩ <;>
        · rintro rfl
          obtain ⟨hn, rfl⟩ := derives_nil_iff.mp ‹G.toCFG.Derives [.nonterminal _] []›
          exact G.initial_notMem_output hn _ hr' (by simp [ChomskyNormalFormRule.output])
    · exact absurd
        (List.map_eq_nil_iff.mp (ContextFreeGrammar.derives_map_terminal_iff (w := []).mp hd)) hw
  · rintro (⟨a, rfl, ha⟩ | ⟨B, C, u, v, hr, -, -, rfl, hu, hv⟩)
    · exact .inr ⟨_, G.mem_toCFG_rules.mpr (.inl ⟨_, ha, rfl⟩), rfl, .refl _⟩
    · exact .inr ⟨_, G.mem_toCFG_rules.mpr (.inl ⟨_, hr, rfl⟩), rfl,
        by simpa [List.map_append, ChomskyNormalFormRule.output] using hu.append hv⟩

end ChomskyNormalFormGrammar

end Cslib
