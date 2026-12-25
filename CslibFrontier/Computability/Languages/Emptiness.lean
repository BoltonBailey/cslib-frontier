/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.LinearGrammar
public import Mathlib.Computability.RE

/-!
# Emptiness of context-free languages

A nonterminal of a context-free grammar is *generating* if it derives a word of terminals. The
generating nonterminals are found by marking: starting from no marks, each round marks the left-hand
sides of all rules whose right-hand side contains only terminals and marked nonterminals. A round
that does not enlarge the set of applicable rules changes nothing from then on, so as many rounds as
there are rules suffice. The language of the grammar is empty iff its initial nonterminal is not
marked. This implements the marking decision procedure for `E_CFG` in [Sipser2013] (3rd ed.,
§4.1, Theorem 4.8, p. 199, without a resource bound) on typed `ListGrammar` values (with no string
parser for malformed encodings); `CslibFrontier.Computability.Complexity.Classes.P.CFGEmptiness`
gives an independent native polynomial-time strengthening.

## Main definitions

* `Cslib.ForMathlib.ContextFreeGrammar.generatingRound`: one round of marking.
* `Cslib.ForMathlib.ContextFreeGrammar.generatingNTs`: the marked nonterminals after as many rounds
  as there are rules.

## Main results

* `Cslib.ForMathlib.ContextFreeGrammar.mem_generatingNTs_iff`: the marked nonterminals are exactly
  the ones deriving a word of terminals.
* `Cslib.ForMathlib.ContextFreeGrammar.language_nonempty_iff`,
  `Cslib.ForMathlib.ContextFreeGrammar.language_eq_zero_iff`: the language of a grammar is nonempty
  iff its initial nonterminal is marked, and empty iff it is not.
* `Cslib.Language.ListGrammar.computablePred_language_eq_zero`,
  `Cslib.Language.ListGrammar.computablePred_language_nonempty`: emptiness and nonemptiness of the
  language of a context-free grammar are decidable, with the grammar as input.

## References

* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013] (3rd ed., §4.1,
  Theorem 4.8, p. 199)
-/

public section

namespace Cslib.ForMathlib.ContextFreeGrammar

open _root_.ContextFreeGrammar

variable {T N : Type*} [DecidableEq N]

/-- Whether a symbol is a terminal or a nonterminal listed in `M`. -/
@[expose] def isMarked (M : List N) : Symbol T N → Bool
  | .terminal _ => true
  | .nonterminal A => decide (A ∈ M)

/-- One round of marking: the left-hand sides of the rules whose right-hand side contains only
terminals and nonterminals in `M`. -/
@[expose] def generatingRound (rules : List (ContextFreeRule T N)) (M : List N) : List N :=
  (rules.filter fun r => r.output.all (isMarked M)).map ContextFreeRule.input

/-- The nonterminals marked after as many rounds as there are rules, starting from no marks. -/
@[expose] def generatingNTs (rules : List (ContextFreeRule T N)) : List N :=
  (generatingRound rules)^[rules.length] []

/-! ### The marking reaches a fixed point -/

private theorem all_isMarked_mono {M M' : List N} (h : M ⊆ M') {u : List (Symbol T N)}
    (hu : u.all (isMarked M) = true) : u.all (isMarked M') = true := by
  rw [List.all_eq_true] at hu ⊢
  rintro (a | A) hs
  · rfl
  · exact decide_eq_true (h (of_decide_eq_true (hu _ hs)))

private theorem filter_sublist_filter (rules : List (ContextFreeRule T N)) {M M' : List N}
    (h : M ⊆ M') : (rules.filter fun r => r.output.all (isMarked M)).Sublist
      (rules.filter fun r => r.output.all (isMarked M')) :=
  List.monotone_filter_right rules fun _ => all_isMarked_mono h

private theorem generatingRound_mono (rules : List (ContextFreeRule T N)) {M M' : List N}
    (h : M ⊆ M') : generatingRound rules M ⊆ generatingRound rules M' :=
  List.map_subset _ (filter_sublist_filter rules h).subset

private theorem iterate_subset_succ (rules : List (ContextFreeRule T N)) (k : ℕ) :
    (generatingRound rules)^[k] [] ⊆ (generatingRound rules)^[k + 1] [] := by
  induction k with
  | zero => exact List.nil_subset _
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ (k + 1)]
    exact generatingRound_mono rules ih

/-- After `k` rounds, more than `k` rules are applicable or the marks are closed under rounds. -/
private theorem lt_length_or_subset (rules : List (ContextFreeRule T N)) (k : ℕ) :
    k < (rules.filter fun r => r.output.all (isMarked ((generatingRound rules)^[k] []))).length ∨
      generatingRound rules ((generatingRound rules)^[k] []) ⊆ (generatingRound rules)^[k] [] := by
  induction k with
  | zero =>
    refine (Nat.eq_zero_or_pos _).symm.imp id fun h => ?_
    rw [Function.iterate_zero_apply] at h ⊢
    rw [generatingRound, List.length_eq_zero_iff.mp h]
    exact List.nil_subset _
  | succ k ih =>
    have hsub := filter_sublist_filter rules (iterate_subset_succ rules k)
    rcases ih with ih | ih
    · rcases hsub.length_le.eq_or_lt with heq | hlt
      · right
        conv_rhs => rw [Function.iterate_succ_apply']
        rw [generatingRound, ← hsub.eq_of_length heq]
        exact fun _ h => h
      · exact .inl (by omega)
    · right
      conv_rhs => rw [Function.iterate_succ_apply']
      refine generatingRound_mono rules ?_
      rwa [Function.iterate_succ_apply']

/-- A further round marks no new nonterminal. -/
theorem generatingRound_generatingNTs_subset (rules : List (ContextFreeRule T N)) :
    generatingRound rules (generatingNTs rules) ⊆ generatingNTs rules :=
  (lt_length_or_subset rules rules.length).resolve_left (List.length_filter_le _ _).not_gt

/-! ### The marked nonterminals are the generating ones -/

variable {g : ContextFreeGrammar T} [DecidableEq g.NT] {rules : List (ContextFreeRule T g.NT)}

/-- If the marked nonterminals derive words of terminals, so does a word of marked symbols. -/
private theorem exists_derives_of_all_isMarked {M : List g.NT}
    (hM : ∀ A ∈ M, ∃ w : List T, g.Derives [.nonterminal A] (w.map .terminal))
    {u : List (Symbol T g.NT)} (hu : u.all (isMarked M) = true) :
    ∃ w : List T, g.Derives u (w.map .terminal) := by
  induction u with
  | nil => exact ⟨[], .refl _⟩
  | cons s u ih =>
    rw [List.all_cons, Bool.and_eq_true] at hu
    obtain ⟨v, hv⟩ := ih hu.2
    obtain ⟨w, hw⟩ : ∃ w : List T, g.Derives [s] (w.map .terminal) := by
      cases s with
      | terminal a => exact ⟨[a], .refl _⟩
      | nonterminal A => exact hM A (of_decide_eq_true hu.1)
    exact ⟨w ++ v, by simpa using hw.append hv⟩

private theorem exists_derives_of_mem_iterate (hrules : ∀ r ∈ rules, r ∈ g.rules) (k : ℕ) :
    ∀ A ∈ (generatingRound rules)^[k] [],
      ∃ w : List T, g.Derives [.nonterminal A] (w.map .terminal) := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro A hA
    rw [Function.iterate_succ_apply', generatingRound] at hA
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hA
    obtain ⟨hr, hout⟩ := List.mem_filter.mp hr
    obtain ⟨w, hw⟩ := exists_derives_of_all_isMarked ih hout
    exact ⟨w, (produces_nonterminal_iff.mpr ⟨r, hrules r hr, rfl, rfl⟩).trans_derives hw⟩

/-- Marks closed under rounds are inherited backwards along derivations. -/
private theorem all_isMarked_of_derives (hrules : ∀ r ∈ g.rules, r ∈ rules) {M : List g.NT}
    (hM : generatingRound rules M ⊆ M) {u v : List (Symbol T g.NT)} (h : g.Derives u v)
    (hv : v.all (isMarked M) = true) : u.all (isMarked M) = true := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hv
  | head hp _ ih =>
    obtain ⟨r, hr, hrw⟩ := hp
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    simp only [List.all_append, Bool.and_eq_true] at ih ⊢
    refine ⟨⟨ih.1.1, ?_⟩, ih.2⟩
    have : r.input ∈ M :=
      hM (List.mem_map_of_mem (List.mem_filter.mpr ⟨hrules r hr, ih.1.2⟩))
    simpa [isMarked] using this

/-- **Correctness of the marking procedure**: a nonterminal is marked iff it derives a word of
terminals (the marking invariant behind Theorem 4.8 in [Sipser2013], 3rd ed., §4.1, p. 199). -/
theorem mem_generatingNTs_iff (hrules : ∀ r, r ∈ rules ↔ r ∈ g.rules) {A : g.NT} :
    A ∈ generatingNTs rules ↔ ∃ w : List T, g.Derives [.nonterminal A] (w.map .terminal) := by
  refine ⟨exists_derives_of_mem_iterate (fun r => (hrules r).mp) _ A, fun ⟨w, hw⟩ => ?_⟩
  have := all_isMarked_of_derives (fun r => (hrules r).mpr)
    (generatingRound_generatingNTs_subset rules) hw (by simp [isMarked])
  simpa [isMarked] using this

/-- The language of a context-free grammar is nonempty iff its initial nonterminal is marked. -/
theorem language_nonempty_iff (hrules : ∀ r, r ∈ rules ↔ r ∈ g.rules) :
    (g.language : Set (List T)).Nonempty ↔ g.initial ∈ generatingNTs rules :=
  (mem_generatingNTs_iff hrules).symm

/-- The language of a context-free grammar is empty iff its initial nonterminal is not marked. -/
theorem language_eq_zero_iff (hrules : ∀ r, r ∈ rules ↔ r ∈ g.rules) :
    g.language = 0 ↔ g.initial ∉ generatingNTs rules := by
  rw [← language_nonempty_iff hrules]
  exact Set.not_nonempty_iff_eq_empty.symm

end Cslib.ForMathlib.ContextFreeGrammar

namespace Cslib.Language.ListGrammar

open Cslib.ForMathlib.ContextFreeGrammar

variable {T : Type*}

/-- The language of a grammar given by a list of rules is nonempty iff its initial nonterminal is
marked. -/
theorem language_nonempty_iff (G : ListGrammar T) :
    (G.toGrammar.language : Set (List T)).Nonempty ↔ G.initial ∈ generatingNTs G.rules :=
  Cslib.ForMathlib.ContextFreeGrammar.language_nonempty_iff (g := G.toGrammar) (by simp)

/-- The language of a grammar given by a list of rules is empty iff its initial nonterminal is not
marked. -/
theorem language_eq_zero_iff (G : ListGrammar T) :
    G.toGrammar.language = 0 ↔ G.initial ∉ generatingNTs G.rules :=
  Cslib.ForMathlib.ContextFreeGrammar.language_eq_zero_iff (g := G.toGrammar) (by simp)

instance (G : ListGrammar T) : Decidable (G.toGrammar.language = 0) :=
  decidable_of_iff _ G.language_eq_zero_iff.symm

instance (G : ListGrammar T) : Decidable (G.toGrammar.language : Set (List T)).Nonempty :=
  decidable_of_iff _ G.language_nonempty_iff.symm

/-! ### Computability -/

variable [Primcodable T]

private theorem primrec₂_isMarked : Primrec₂ (isMarked : List ℕ → Symbol T ℕ → Bool) := by
  have hmem : PrimrecRel fun (M : List ℕ) (A : ℕ) => ∃ a ∈ M, a = A :=
    PrimrecRel.exists_mem_list Primrec.eq
  have hdec : Primrec₂ fun (M : List ℕ) (A : ℕ) => decide (A ∈ M) :=
    hmem.decide.of_eq fun M A => by simp
  refine (Primrec.sumCasesOn
    (f := fun p : List ℕ × Symbol T ℕ => Cslib.ForMathlib.Symbol.equivSum p.2)
    (g := fun _ _ => true) (h := fun p A => decide (A ∈ p.1))
    (Primrec.of_equiv.comp .snd) (Primrec.const true).to₂
    (hdec.comp (Primrec.fst.comp .fst) .snd).to₂).of_eq ?_
  rintro ⟨M, a | A⟩ <;> rfl

private theorem primrec_generatingNTs :
    Primrec (generatingNTs : List (ContextFreeRule T ℕ) → List ℕ) := by
  have hprod : Primrec (Cslib.ForMathlib.ContextFreeRule.equivProd (T := T) (N := ℕ)) :=
    Primrec.of_equiv
  have hall : PrimrecRel fun (r : ContextFreeRule T ℕ) (M : List ℕ) =>
      r.output.all (isMarked M) = true :=
    ⟨inferInstance, (Primrec.list_all (Primrec.snd.comp (hprod.comp .fst))
      (primrec₂_isMarked.comp (Primrec.snd.comp .fst) .snd).to₂).of_eq fun p =>
        Bool.decide_eq_true.symm⟩
  have hround : Primrec₂ (generatingRound : List (ContextFreeRule T ℕ) → List ℕ → List ℕ) :=
    (Primrec.list_map hall.listFilter (Primrec.fst.comp (hprod.comp .snd)).to₂).of_eq fun p => by
      simp only [generatingRound, Bool.decide_eq_true]
      rfl
  exact Primrec.nat_iterate Primrec.list_length (.const [])
    (hround.comp .fst .snd).to₂

/-- **Nonemptiness of context-free languages is decidable**, with the grammar as input. -/
theorem computablePred_language_nonempty : ComputablePred fun G : ListGrammar T =>
    (G.toGrammar.language : Set (List T)).Nonempty := by
  have hG : Primrec (equivProd (T := T)) := Primrec.of_equiv
  have hmem : PrimrecRel fun (M : List ℕ) (A : ℕ) => ∃ a ∈ M, a = A :=
    PrimrecRel.exists_mem_list Primrec.eq
  refine ((hmem.comp (primrec_generatingNTs.comp (Primrec.snd.comp hG))
    (Primrec.fst.comp hG)).computablePred).of_eq fun G => ?_
  rw [language_nonempty_iff]
  simp [equivProd]

/-- **Emptiness of context-free languages is decidable** (`E_CFG` in [Sipser2013], 3rd ed., §4.1,
Theorem 4.8, p. 199), with the typed `ListGrammar T` grammar as input. -/
theorem computablePred_language_eq_zero :
    ComputablePred fun G : ListGrammar T => G.toGrammar.language = 0 :=
  computablePred_language_nonempty.not.of_eq fun G => by
    rw [language_nonempty_iff, language_eq_zero_iff]

end Cslib.Language.ListGrammar
