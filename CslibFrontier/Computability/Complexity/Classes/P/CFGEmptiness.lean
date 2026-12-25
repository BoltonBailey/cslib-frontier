/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Languages.Emptiness
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Tactic.PolyTime

/-!
# Emptiness of context-free grammars is in P

Deciding whether a given context-free grammar generates the empty language takes polynomial time.
The grammar is the input: a `Cslib.Language.ListGrammar`, encoded as its initial nonterminal and the
list of its rules, with nonterminals in binary and terminals under any injective binary encoding.
The machine runs the marking procedure `Cslib.ForMathlib.ContextFreeGrammar.generatingNTs`.

The marking procedure and decidability of `E_CFG` are Theorem 4.8 in [Sipser2013] (3rd ed., §4.1,
p. 199), which proves decidability without a resource bound (formalized in
`CslibFrontier.Computability.Languages.Emptiness`). This module proves an independent native
polynomial-time strengthening on deterministic multi-tape Turing machines for encoded `ListGrammar`
values (without a string parser for Sipser's convention rejecting malformed strings).

## Main definitions

* `Cslib.Language.encSymbol`, `Cslib.Language.encRule`, `Cslib.Language.encListGrammar`: binary
  encodings of grammar symbols, rules and grammars.
* `Cslib.Complexity.cfgEmptiness`, `Cslib.Complexity.cfgNonemptiness`: the grammars generating the
  empty language, and the grammars generating at least one word.

## Main results

* `Cslib.ForMathlib.ContextFreeGrammar.computableInPolyTime_generatingNTs`: the marking procedure
  runs in polynomial time.
* `Cslib.Complexity.cfgEmptiness_mem_P`, `Cslib.Complexity.cfgNonemptiness_mem_P`: both problems are
  in `P`.

## References

* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013] (3rd ed., §4.1,
  Theorem 4.8, p. 199; decidability by marking, without a polynomial-time bound)
-/

public section

open Turing.MultiTapeTM

namespace Cslib.Language

/-- A grammar symbol is encoded as a tag followed by the encoding of the terminal or nonterminal. -/
@[expose] def encSymbol {T N : Type} (encT : T ↪ List Bool) (encN : N ↪ List Bool) :
    Symbol T N ↪ List Bool :=
  Cslib.ForMathlib.Symbol.equivSum.toEmbedding.trans (encSum encT encN)

/-- A rule is encoded as its left-hand side followed by the list of symbols of its right-hand
side. -/
enc_structure encRule (T : Type) (encT : T ↪ List Bool) : ContextFreeRule T ℕ where
  input : encNat, output : (encList (encSymbol encT encNat))

/-- A grammar is encoded as its initial nonterminal followed by the list of its rules. -/
enc_structure encListGrammar (T : Type) (encT : T ↪ List Bool) : ListGrammar T where
  initial : encNat, rules : (encList (encRule T encT))

end Cslib.Language

namespace Cslib.ForMathlib.ContextFreeGrammar

open Cslib.Language ComputableInPolyTime

variable {T : Type} (encT : T ↪ List Bool)

private theorem computableInPolyTime_isMarked :
    ComputableInPolyTime (fun p : List ℕ × Symbol T ℕ => isMarked p.1 p.2)
      (encProd (encList encNat) (encSymbol encT encNat)) encBool := by
  have hsum : ComputableInPolyTime (Cslib.ForMathlib.Symbol.equivSum (T := T) (N := ℕ))
      (encSymbol encT encNat) (encSum encT encNat) :=
    (id' (encIn := encSymbol encT encNat)).of_enc_eq fun _ => rfl
  refine (sumElimWithInput (left := fun _ _ => true)
    (right := fun (p : List ℕ × Symbol T ℕ) A => decide (A ∈ p.1))
    (hsum.comp (snd _ _)) (const true) (by fun_prop)).of_enc_eq ?_
  rintro ⟨M, a | A⟩ <;> rfl

private theorem computableInPolyTime_generatingRound :
    ComputableInPolyTime (fun p : List (ContextFreeRule T ℕ) × List ℕ => generatingRound p.1 p.2)
      (encProd (encList (encRule T encT)) (encList encNat)) (encList encNat) := by
  have hmarked := computableInPolyTime_isMarked encT
  have houtput := encRule_output_polyTime T encT (id' (encIn := encRule T encT))
  have hinput := encRule_input_polyTime T encT (id' (encIn := encRule T encT))
  unfold generatingRound
  polytime

/-- Rounds only produce left-hand sides of rules, so the marks stay short. -/
private theorem length_encList_iterate_le (rules : List (ContextFreeRule T ℕ)) (k : ℕ) :
    (encList encNat ((generatingRound rules)^[k] [])).length ≤
      (encList encNat (rules.map ContextFreeRule.input)).length := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Function.iterate_succ_apply', generatingRound]
    have h := (List.filter_sublist (l := rules) (p := fun r =>
      r.output.all (isMarked ((generatingRound rules)^[k] [])))).map ContextFreeRule.input
    rw [length_encList, length_encList]
    exact (h.map fun a => 2 * (encNat a).length + 1).sum_le_sum fun _ _ => Nat.zero_le _

/-- **The generating nonterminals of a context-free grammar are computable in polynomial time**
in the encoded rule list, implementing the marking procedure of `generatingNTs`. -/
theorem computableInPolyTime_generatingNTs :
    ComputableInPolyTime (generatingNTs : List (ContextFreeRule T ℕ) → List ℕ)
      (encList (encRule T encT)) (encList encNat) := by
  have hheads : ComputableInPolyTime
      (fun rules : List (ContextFreeRule T ℕ) => rules.map ContextFreeRule.input)
      (encList (encRule T encT)) (encList encNat) :=
    mapWithInput id' (encRule_input_polyTime T encT (snd _ _))
  exact iterateWith id' (length_list _) (const []) (computableInPolyTime_generatingRound encT)
    hheads.polyBounded_length fun rules k _ => length_encList_iterate_le rules k

end Cslib.ForMathlib.ContextFreeGrammar

namespace Cslib.Complexity

open Cslib.Language Cslib.ForMathlib.ContextFreeGrammar

variable {T : Type}

/-- The context-free grammars with terminals `T` that generate the empty language. -/
@[expose] def cfgEmptiness (T : Type) : Set (ListGrammar T) :=
  {G | G.toGrammar.language = 0}

/-- The context-free grammars with terminals `T` that generate at least one word. -/
@[expose] def cfgNonemptiness (T : Type) : Set (ListGrammar T) :=
  {G | (G.toGrammar.language : Set (List T)).Nonempty}

/-- Emptiness is the complement of nonemptiness. -/
theorem compl_cfgNonemptiness : (cfgNonemptiness T)ᶜ = cfgEmptiness T := by
  ext G
  exact Set.not_nonempty_iff_eq_empty

/-- **Nonemptiness of context-free grammars is in `P`**, for any injective binary encoding of the
terminals, strengthening the marking decidability procedure of [Sipser2013] (3rd ed., §4.1,
Theorem 4.8, p. 199). -/
theorem cfgNonemptiness_mem_P (encT : T ↪ List Bool) :
    cfgNonemptiness T ∈ P (encListGrammar T encT) := by
  refine ⟨fun G => decide (G.initial ∈ generatingNTs G.rules), ?_, fun G => ?_⟩
  · exact .decide_mem ((computableInPolyTime_generatingNTs encT).comp
      (encListGrammar_rules_polyTime T encT .id')) (encListGrammar_initial_polyTime T encT .id')
  · rw [decide_eq_true_iff]
    exact G.language_nonempty_iff

/-- **Emptiness of context-free grammars is in `P`**, for any injective binary encoding of the
terminals. This is an independent native polynomial-time strengthening of the marking procedure for
`E_CFG` in [Sipser2013] (3rd ed., §4.1, Theorem 4.8, p. 199, which proves decidability without a
resource bound), operating on encoded `ListGrammar` values. -/
theorem cfgEmptiness_mem_P (encT : T ↪ List Bool) :
    cfgEmptiness T ∈ P (encListGrammar T encT) := by
  rw [← compl_cfgNonemptiness]
  exact compl_mem_P (cfgNonemptiness_mem_P encT)

end Cslib.Complexity
