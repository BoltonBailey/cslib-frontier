/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.ContextSensitive.Grammar
public import CslibFrontier.Computability.Languages.PhraseStructure.Rewriting

/-!
# Phrase-structure grammars, Kuroda normal form, and grammar transformations

Extends `Cslib.Language.PhraseStructureGrammar`
(`CslibFrontier.Computability.Languages.PhraseStructure`) and the noncontracting /
context-sensitive grammar predicates
(`CslibFrontier.Computability.Languages.ContextSensitive.Grammar`) with additional classical
constructions from Mateescu and Salomaa, *Aspects of Classical Language Theory*
[MateescuSalomaa1997]:

* **Kuroda normal form** (`IsKurodaRule`, `IsKurodaNormalForm`): rules of the forms `A → a`,
  `A → B C`, and `A B → C D`.
* **Type-0 language family** (`Cslib.ForMathlib.Language.IsType0`) and embeddings from
  `ContextFree`, `Cslib.Language.IsNoncontracting`, and `Cslib.Language.IsContextSensitive`.
* **Grammar transformations** (`withoutNil`, `addNilRule`, `terminalSeparated`,
  `reverse`, `union`) and finite-nonterminal restriction (`exists_finiteNT_equiv`).

## Main definitions

* `Cslib.ForMathlib.Symbol.equivSum`: equivalence between `Symbol T N` and `T ⊕ N`.
* `Cslib.Language.PhraseStructureGrammar.IsKurodaRule`,
  `Cslib.Language.PhraseStructureGrammar.IsKurodaNormalForm`: Kuroda normal-form predicates.
* `Cslib.Language.PhraseStructureGrammar.usedTerminals`,
  `Cslib.Language.PhraseStructureGrammar.usedNonterminals`: finite sets of terminals and
  nonterminals occurring in a grammar.
* `Cslib.ForMathlib.Language.IsType0`: the family of phrase-structure (type-0) languages.
* `Cslib.Language.PhraseStructureGrammar.withoutNil`,
  `Cslib.Language.PhraseStructureGrammar.addNilRule`,
  `Cslib.Language.PhraseStructureGrammar.terminalSeparated`,
  `Cslib.Language.PhraseStructureGrammar.reverse`,
  `Cslib.Language.PhraseStructureGrammar.union`: standard language-preserving grammar
  transformations.

## Main results

* `Cslib.ForMathlib.Language.IsContextFree.isType0`, `Cslib.Language.IsNoncontracting.isType0`,
  `Cslib.Language.IsContextSensitive.isType0`: Chomsky hierarchy inclusions into `IsType0`.
* `Cslib.Language.PhraseStructureGrammar.language_terminalSeparated`,
  `Cslib.Language.PhraseStructureGrammar.language_reverse`,
  `Cslib.Language.PhraseStructureGrammar.language_union`: language preservation for terminal
  separation, reversal, and disjoint union.
* `Cslib.ForMathlib.Language.IsType0.reverse`, `Cslib.ForMathlib.Language.IsType0.add`,
  `Cslib.Language.IsNoncontracting.reverse`, `Cslib.Language.IsContextSensitive.reverse`,
  `Cslib.Language.IsContextSensitive.add`: closure under reversal and union.

## References

* [A. Mateescu and A. Salomaa, *Aspects of Classical Language Theory*, Handbook of Formal
  Languages, Vol. 1, Chapter 4, pp. 175–251][MateescuSalomaa1997]
-/

public section

/-- Equivalence between `Symbol T N` and `T ⊕ N`. -/
@[expose] def Cslib.ForMathlib.Symbol.equivSum {T N : Type*} : Symbol T N ≃ T ⊕ N where
  toFun
    | .terminal a => .inl a
    | .nonterminal n => .inr n
  invFun
    | .inl a => .terminal a
    | .inr n => .nonterminal n
  left_inv s := by cases s <;> rfl
  right_inv x := by cases x <;> rfl

namespace Cslib.Language

open Cslib.PostCorrespondence

/-- Mapping nonterminals preserves context-sensitive rules. -/
theorem IsContextSensitiveRule.mapNT {T NT₁ NT₂ : Type*} {d : Domino (Symbol T NT₁)}
    (h : IsContextSensitiveRule d) (f : NT₁ → NT₂) :
    IsContextSensitiveRule (d.map (Symbol.mapNT f)) := by
  obtain ⟨u, A, v, w, hw, htop, hbot⟩ := h
  exact ⟨u.map (Symbol.mapNT f), f A, v.map (Symbol.mapNT f), w.map (Symbol.mapNT f),
    by simp [hw], by simp [Domino.map, htop], by simp [Domino.map, hbot]⟩

end Cslib.Language

namespace Cslib.Language.PhraseStructureGrammar

open Cslib.PostCorrespondence Relation

variable {T : Type*} (G : PhraseStructureGrammar T)

theorem derives_append_left {u v : List (Symbol T G.NT)} (h : G.Derives u v)
    (w : List (Symbol T G.NT)) : G.Derives (w ++ u) (w ++ v) :=
  reflTransGen_rewrites_append_left h w

theorem derives_append_right {u v : List (Symbol T G.NT)} (h : G.Derives u v)
    (w : List (Symbol T G.NT)) : G.Derives (u ++ w) (v ++ w) :=
  reflTransGen_rewrites_append_right h w

private theorem isEpsRule_iff {G : PhraseStructureGrammar T} {d : Domino (Symbol T G.NT)} :
    G.IsEpsRule d ↔ d = ⟨[Symbol.nonterminal G.initial], []⟩ := by
  cases d
  simp [IsEpsRule]

/-! ### Kuroda normal-form predicates -/

/-- A rule is in Kuroda normal form if it has the form `A → a`, `A → B C`, or `A B → C D`
[MateescuSalomaa1997]. -/
@[expose] def IsKurodaRule {NT : Type*} (d : Domino (Symbol T NT)) : Prop :=
  (∃ A a, d = ⟨[Symbol.nonterminal A], [Symbol.terminal a]⟩) ∨
  (∃ A B C, d = ⟨[Symbol.nonterminal A], [Symbol.nonterminal B, Symbol.nonterminal C]⟩) ∨
  (∃ A B C D,
    d = ⟨[Symbol.nonterminal A, Symbol.nonterminal B],
      [Symbol.nonterminal C, Symbol.nonterminal D]⟩)

/-- A grammar is in Kuroda normal form if every rule is in Kuroda normal form
[MateescuSalomaa1997]. -/
@[expose] def IsKurodaNormalForm : Prop :=
  ∀ d ∈ G.rules, IsKurodaRule d

/-- Every grammar in Kuroda normal form is noncontracting and has no erasing rules. -/
theorem IsKurodaNormalForm.length_le {G : PhraseStructureGrammar T}
    (h : G.IsKurodaNormalForm) {d : Domino (Symbol T G.NT)} (hd : d ∈ G.rules) :
    d.top.length ≤ d.bottom.length := by
  rcases h d hd with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> simp

theorem IsKurodaNormalForm.isNoncontracting {G : PhraseStructureGrammar T}
    (h : G.IsKurodaNormalForm) : G.IsNoncontracting :=
  ⟨fun d hd => .inl (h.length_le hd), fun ⟨d, hd, htop, hbot⟩ => by
    have := h.length_le hd
    simp [htop, hbot] at this⟩

/-- A grammar whose rules are all length-nondecreasing cannot derive the empty word. -/
theorem nil_notMem_language_of_length_le
    (hlen : ∀ d ∈ G.rules, d.top.length ≤ d.bottom.length) : [] ∉ G.language := by
  have hnc : G.IsNoncontracting :=
    ⟨fun d hd => .inl (hlen d hd), fun ⟨d, hd, htop, hbot⟩ => by
      have := hlen d hd
      simp [htop, hbot] at this⟩
  rw [hnc.mem_language_nil_iff]
  intro hmem
  have := hlen _ hmem
  simp at this

/-! ### Used terminals and nonterminals -/

/-- The finite set of terminal symbols occurring in a grammar's rules. -/
@[expose] def usedTerminals [DecidableEq T] : Finset T :=
  G.rules.biUnion fun d =>
    ((d.top ++ d.bottom).filterMap fun s =>
      match s with | .terminal a => some a | .nonterminal _ => none).toFinset

/-- The finite set of nonterminals occurring in a grammar (including its start symbol). -/
@[expose] def usedNonterminals [DecidableEq G.NT] : Finset G.NT :=
  insert G.initial <|
    G.rules.biUnion fun d =>
      ((d.top ++ d.bottom).filterMap fun s =>
        match s with | .nonterminal n => some n | .terminal _ => none).toFinset

theorem mem_usedTerminals_of_rule_top [DecidableEq T] {d : Domino (Symbol T G.NT)}
    (hd : d ∈ G.rules) {a : T} (ha : Symbol.terminal a ∈ d.top) : a ∈ G.usedTerminals := by
  simp only [usedTerminals, Finset.mem_biUnion, List.mem_toFinset, List.mem_filterMap]
  exact ⟨d, hd, .terminal a, List.mem_append_left _ ha, rfl⟩

theorem mem_usedTerminals_of_rule_bottom [DecidableEq T] {d : Domino (Symbol T G.NT)}
    (hd : d ∈ G.rules) {a : T} (ha : Symbol.terminal a ∈ d.bottom) : a ∈ G.usedTerminals := by
  simp only [usedTerminals, Finset.mem_biUnion, List.mem_toFinset, List.mem_filterMap]
  exact ⟨d, hd, .terminal a, List.mem_append_right _ ha, rfl⟩

theorem mem_usedNonterminals_initial [DecidableEq G.NT] : G.initial ∈ G.usedNonterminals :=
  Finset.mem_insert_self _ _

theorem mem_usedNonterminals_of_rule_top [DecidableEq G.NT] {d : Domino (Symbol T G.NT)}
    (hd : d ∈ G.rules) {n : G.NT} (hn : Symbol.nonterminal n ∈ d.top) :
    n ∈ G.usedNonterminals := by
  simp only [usedNonterminals, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset,
    List.mem_filterMap]
  exact .inr ⟨d, hd, .nonterminal n, List.mem_append_left _ hn, rfl⟩

theorem mem_usedNonterminals_of_rule_bottom [DecidableEq G.NT] {d : Domino (Symbol T G.NT)}
    (hd : d ∈ G.rules) {n : G.NT} (hn : Symbol.nonterminal n ∈ d.bottom) :
    n ∈ G.usedNonterminals := by
  simp only [usedNonterminals, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset,
    List.mem_filterMap]
  exact .inr ⟨d, hd, .nonterminal n, List.mem_append_right _ hn, rfl⟩

theorem derives_usedTerminals [DecidableEq T] {u : List (Symbol T G.NT)}
    (h : G.Derives [Symbol.nonterminal G.initial] u) :
    ∀ a, Symbol.terminal a ∈ u → a ∈ G.usedTerminals := by
  induction h with
  | refl =>
    intro a ha
    simp at ha
  | tail _ hstep ih =>
    obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
    intro a ha
    simp only [List.mem_append] at ha
    rcases ha with (ha | ha) | ha
    · exact ih a (by simp [ha])
    · exact G.mem_usedTerminals_of_rule_bottom hd ha
    · exact ih a (by simp [ha])

theorem derives_usedNonterminals [DecidableEq G.NT] {u : List (Symbol T G.NT)}
    (h : G.Derives [Symbol.nonterminal G.initial] u) :
    ∀ n, Symbol.nonterminal n ∈ u → n ∈ G.usedNonterminals := by
  induction h with
  | refl =>
    intro n hn
    obtain rfl := Symbol.nonterminal.inj (List.mem_singleton.mp hn)
    exact G.mem_usedNonterminals_initial
  | tail _ hstep ih =>
    obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
    intro n hn
    simp only [List.mem_append] at hn
    rcases hn with (hn | hn) | hn
    · exact ih n (by simp [hn])
    · exact G.mem_usedNonterminals_of_rule_bottom hd hn
    · exact ih n (by simp [hn])

/-- Every phrase-structure grammar has an equivalent grammar with a finite nonterminal type
(preserving noncontractingness). -/
theorem exists_finiteNT_equiv (G : PhraseStructureGrammar T) :
    ∃ G' : PhraseStructureGrammar T,
      Finite G'.NT ∧ G'.language = G.language ∧ (G.IsNoncontracting → G'.IsNoncontracting) := by
  classical
  let subNT := {n : G.NT // n ∈ G.usedNonterminals}
  let lift : Symbol T subNT → Symbol T G.NT := Symbol.mapNT Subtype.val
  let restrictSym (s : Symbol T G.NT) : Symbol T subNT :=
    match s with
    | .terminal a => .terminal a
    | .nonterminal n =>
      if h : n ∈ G.usedNonterminals then .nonterminal ⟨n, h⟩
      else .nonterminal ⟨G.initial, G.mem_usedNonterminals_initial⟩
  have hlift_rest : ∀ d ∈ G.rules, (d.map restrictSym).map lift = d := by
    intro d hd
    have hl : ∀ {l : List (Symbol T G.NT)},
        (∀ n, Symbol.nonterminal n ∈ l → n ∈ G.usedNonterminals) →
        (l.map restrictSym).map lift = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons s l ih =>
        rw [List.map_cons, List.map_cons, ih fun n hn => hl n (List.mem_cons_of_mem _ hn)]
        cases s with
        | terminal a => rfl
        | nonterminal n => simp [restrictSym, lift, hl n List.mem_cons_self]
    cases d with
    | mk t b =>
      simp only [Domino.map, Domino.mk.injEq]
      exact ⟨hl fun n hn => G.mem_usedNonterminals_of_rule_top hd hn,
        hl fun n hn => G.mem_usedNonterminals_of_rule_bottom hd hn⟩
  let G' : PhraseStructureGrammar T :=
    { NT := subNT
      initial := ⟨G.initial, G.mem_usedNonterminals_initial⟩
      rules := G.rules.image (Domino.map restrictSym)
      hasNonterminal := by
        intro d hd
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨n, hn⟩ := G.hasNonterminal e he
        exact ⟨⟨n, G.mem_usedNonterminals_of_rule_top he hn⟩,
          List.mem_map.mpr ⟨.nonterminal n, hn, by
            simp [restrictSym, G.mem_usedNonterminals_of_rule_top he hn]⟩⟩ }
  have hrules_map : (fun e => ∃ d, d ∈ G'.rules ∧ e = d.map lift) = (· ∈ G.rules) := by
    funext e
    simp only [G', Finset.mem_image, eq_iff_iff]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      rwa [hlift_rest d hd]
    · intro he
      exact ⟨e.map restrictSym, ⟨e, he, rfl⟩, (hlift_rest e he).symm⟩
  refine ⟨G', inferInstance, ?_, ?_⟩
  · ext w
    have hmap := reflTransGen_rewrites_map_iff (R := (· ∈ G'.rules))
      (Symbol.mapNT_injective Subtype.val_injective)
      (u := [Symbol.nonterminal G'.initial]) (v := w.map Symbol.terminal)
    rw [hrules_map] at hmap
    simpa only [mem_language_iff, Derives, Produces, lift, Symbol.map_mapNT_terminal,
      List.map_singleton, Symbol.mapNT_nonterminal] using hmap.symm
  · intro hnc
    refine ⟨fun d hd => ?_, fun ⟨d₀, hd₀, heps₀⟩ d hd => ?_⟩
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      rcases hnc.1 e he with hlen | heps
      · exact .inl (by simpa using hlen)
      · obtain rfl := isEpsRule_iff.mp heps
        exact .inr ⟨by simp [Domino.map, restrictSym, G', G.mem_usedNonterminals_initial],
          by simp [Domino.map]⟩
    · obtain rfl := isEpsRule_iff.mp heps₀
      obtain ⟨e₀, he₀, heq₀⟩ := Finset.mem_image.mp hd₀
      have he₀_eq : e₀ = ⟨[Symbol.nonterminal G.initial], []⟩ := by
        have := congrArg (Domino.map lift) heq₀
        rw [hlift_rest e₀ he₀] at this
        simpa [Domino.map, lift, G'] using this
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      intro hmem
      obtain ⟨s, hs, hs_eq⟩ := List.mem_map.mp hmem
      cases s with
      | terminal _ => simp [restrictSym] at hs_eq
      | nonterminal n =>
        have hn := G.mem_usedNonterminals_of_rule_bottom he hs
        simp only [restrictSym, hn, ↓reduceDIte, Symbol.nonterminal.injEq] at hs_eq
        have hneq : n = G.initial := congrArg Subtype.val hs_eq
        exact hnc.2 ⟨e₀, he₀, isEpsRule_iff.mpr he₀_eq⟩ e he (hneq ▸ hs)

/-! ### Shared branch-isolation and first-step helpers -/

private theorem eq_singleton_of_rewrites_singleton {α : Type*} {a : α} {p t s : List α}
    (ht : t ≠ []) (heq : [a] = p ++ t ++ s) : p = [] ∧ t = [a] ∧ s = [] := by
  have hlen := congrArg List.length heq
  have hpos := List.length_pos_iff.mpr ht
  simp only [List.length_append, List.length_singleton] at hlen
  have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
  have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
  subst hp
  subst hs
  simp only [List.nil_append, List.append_nil] at heq
  exact ⟨rfl, heq.symm, rfl⟩

private theorem derives_mapNT_iff_of_isolated {G G' : PhraseStructureGrammar T}
    {f : G.NT → G'.NT} (hf : Function.Injective f)
    (hmem : ∀ d ∈ G.rules, d.map (Symbol.mapNT f) ∈ G'.rules)
    (hisol : ∀ d ∈ G'.rules,
      (∃ e ∈ G.rules, d = e.map (Symbol.mapNT f)) ∨
        ∃ n : G'.NT, Symbol.nonterminal n ∈ d.top ∧ n ∉ Set.range f)
    (u v : List (Symbol T G.NT)) :
    G'.Derives (u.map (Symbol.mapNT f)) (v.map (Symbol.mapNT f)) ↔ G.Derives u v := by
  constructor
  · intro h
    have hsub : ReflTransGen (Rewrites fun e => ∃ d, d ∈ G.rules ∧ e = d.map (Symbol.mapNT f))
        (u.map (Symbol.mapNT f)) (v.map (Symbol.mapNT f)) := by
      suffices ∀ a b, G'.Derives a b → (∀ s ∈ a, s ∈ Set.range (Symbol.mapNT (T := T) f)) →
          ReflTransGen (Rewrites fun e => ∃ d, d ∈ G.rules ∧ e = d.map (Symbol.mapNT f)) a b from
        this _ _ h fun s hs => by
          obtain ⟨x, -, rfl⟩ := List.mem_map.mp hs
          exact ⟨x, rfl⟩
      intro a b hab ha
      induction hab using ReflTransGen.head_induction_on with
      | refl => exact .refl
      | head hstep _ ih =>
        obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
        rcases hisol d hd with ⟨e, he, rfl⟩ | ⟨n, hn, hnotf⟩
        · refine ReflTransGen.head ⟨p, e.map (Symbol.mapNT f), s, ⟨e, he, rfl⟩, rfl, rfl⟩ (ih ?_)
          intro y hy
          simp only [List.mem_append] at hy
          rcases hy with (hy | hy) | hy
          · exact ha y (by simp [hy])
          · obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
            exact ⟨z, rfl⟩
          · exact ha y (by simp [hy])
        · exact absurd (ha _ (by simp [hn])) (Symbol.nonterminal_notMem_range_mapNT hnotf)
    exact (reflTransGen_rewrites_map_iff (Symbol.mapNT_injective hf)).mp hsub
  · exact reflTransGen_rewrites_map (Symbol.mapNT f) hmem

/-! ### Removing and adding `S → []` -/

/-- Removing `S → []` from a noncontracting grammar removes `[]` from its language and yields a
grammar with no erasing rules. -/
noncomputable abbrev withoutNil : PhraseStructureGrammar T where
  NT := G.NT
  initial := G.initial
  rules := open scoped Classical in G.rules.erase ⟨[Symbol.nonterminal G.initial], []⟩
  hasNonterminal := by
    classical
    intro d hd
    exact G.hasNonterminal d (Finset.mem_of_mem_erase hd)

private theorem mem_withoutNil_rules {d : Domino (Symbol T G.NT)} :
    d ∈ G.withoutNil.rules ↔ d ∈ G.rules ∧ d ≠ ⟨[Symbol.nonterminal G.initial], []⟩ := by
  classical
  change d ∈ G.rules.erase _ ↔ _
  simp [and_comm]

theorem withoutNil_length_le {G : PhraseStructureGrammar T} (h : G.IsNoncontracting) :
    ∀ d ∈ G.withoutNil.rules, d.top.length ≤ d.bottom.length := by
  intro d hd
  obtain ⟨hmem, hne⟩ := G.mem_withoutNil_rules.mp hd
  exact (h.1 d hmem).resolve_right (mt isEpsRule_iff.mp hne)

theorem language_withoutNil {G : PhraseStructureGrammar T} (h : G.IsNoncontracting) :
    G.withoutNil.language = G.language \ {[]} := by
  ext w
  constructor
  · intro hw
    have hsub : G.Derives [Symbol.nonterminal G.initial] (w.map Symbol.terminal) :=
      reflTransGen_rewrites_mono (fun d hd => (G.mem_withoutNil_rules.mp hd).1) hw
    refine ⟨hsub, ?_⟩
    intro hnil
    change w = [] at hnil
    subst hnil
    exact G.withoutNil.nil_notMem_language_of_length_le (withoutNil_length_le h) hw
  · rintro ⟨hw, hne⟩
    have hwne : w ≠ [] := fun h0 => hne h0
    have hnc := h.derives_noncontracting_of_ne_nil (by simp [hwne]) hw
    exact ReflTransGen.mono (fun _ _ hstep => hstep.mono fun d ⟨hd, hlen⟩ =>
      G.mem_withoutNil_rules.mpr ⟨hd, fun h0 => by subst h0; simp at hlen⟩) _ _ hnc

/-- Add the erasing rule `G.initial → []` to a grammar whose start symbol occurs on no right-hand
side. -/
noncomputable abbrev addNilRule : PhraseStructureGrammar T where
  NT := G.NT
  initial := G.initial
  rules := open scoped Classical in insert ⟨[Symbol.nonterminal G.initial], []⟩ G.rules
  hasNonterminal := by
    classical
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact ⟨G.initial, List.mem_cons_self⟩
    · exact G.hasNonterminal d hd

private theorem mem_addNilRule_rules {d : Domino (Symbol T G.NT)} :
    d ∈ G.addNilRule.rules ↔ d = ⟨[Symbol.nonterminal G.initial], []⟩ ∨ d ∈ G.rules := by
  classical
  change d ∈ insert _ G.rules ↔ _
  exact Finset.mem_insert

theorem language_addNilRule (hno : ∀ d ∈ G.rules, Symbol.nonterminal G.initial ∉ d.bottom) :
    G.addNilRule.language = insert [] G.language := by
  ext w
  constructor
  · intro h
    rcases ReflTransGen.cases_head h with heq | ⟨u, ⟨p, d, s, hd, heq, rfl⟩, hrest⟩
    · cases w <;> simp at heq
    · obtain ⟨_, hn⟩ := G.addNilRule.hasNonterminal d hd
      obtain ⟨rfl, _, rfl⟩ := eq_singleton_of_rewrites_singleton (List.ne_nil_of_mem hn) heq
      rcases G.mem_addNilRule_rules.mp hd with rfl | hd
      · have hnil := (G.addNilRule.derives_map_terminal_iff (w := [])).mp hrest
        rw [List.map_nil] at hnil
        exact .inl (List.map_eq_nil_iff.mp hnil)
      · right
        suffices ∀ u v, G.addNilRule.Derives u v → Symbol.nonterminal G.initial ∉ u →
            G.Derives u v from
          ReflTransGen.head ⟨[], d, [], hd, heq, rfl⟩ (this _ _ hrest (by simpa using hno d hd))
        intro u v huv hu
        induction huv using ReflTransGen.head_induction_on with
        | refl => exact .refl
        | head hst _ ih =>
          obtain ⟨p', d', s', hd', rfl, rfl⟩ := hst
          rcases G.mem_addNilRule_rules.mp hd' with rfl | hd'
          · exact absurd (by simp) hu
          · have hu' : Symbol.nonterminal G.initial ∉ p' ++ d'.bottom ++ s' := by
              simp only [List.mem_append, not_or] at hu ⊢
              exact ⟨⟨hu.1.1, hno d' hd'⟩, hu.2⟩
            exact ReflTransGen.head ⟨p', d', s', hd', rfl, rfl⟩ (ih hu')
  · rintro (rfl | hw)
    · exact ReflTransGen.single ⟨[], _, [], G.mem_addNilRule_rules.mpr (.inl rfl), rfl, rfl⟩
    · exact reflTransGen_rewrites_mono (fun _ hd => G.mem_addNilRule_rules.mpr (.inr hd)) hw

theorem IsContextSensitive.addNilRule {G : PhraseStructureGrammar T}
    (h : G.IsContextSensitive) (hno : ∀ d ∈ G.rules, Symbol.nonterminal G.initial ∉ d.bottom) :
    G.addNilRule.IsContextSensitive := by
  refine ⟨fun d hd => ?_, fun _ d hd => ?_⟩
  · rcases G.mem_addNilRule_rules.mp hd with rfl | hd
    · exact .inr ⟨rfl, rfl⟩
    · exact h.1 d hd
  · rcases G.mem_addNilRule_rules.mp hd with rfl | hd
    · exact List.not_mem_nil
    · exact hno d hd

/-! ### Terminal separation -/

open Classical in
private abbrev TermSepNT (G : PhraseStructureGrammar T) : Type :=
  G.NT ⊕ Fin G.usedTerminals.card

open Classical in
private noncomputable def sepSym (G : PhraseStructureGrammar T) :
    Symbol T G.NT → Symbol T (TermSepNT G)
  | .nonterminal n => .nonterminal (.inl n)
  | .terminal a =>
    if h : a ∈ G.usedTerminals then .nonterminal (.inr (G.usedTerminals.equivFin ⟨a, h⟩))
    else .terminal a

open Classical in
private noncomputable def unsepSym (G : PhraseStructureGrammar T) :
    Symbol T (TermSepNT G) → Symbol T G.NT
  | .terminal a => .terminal a
  | .nonterminal (.inl n) => .nonterminal n
  | .nonterminal (.inr i) => .terminal (G.usedTerminals.equivFin.symm i).val

private theorem unsepSym_sepSym (G : PhraseStructureGrammar T) (s : Symbol T G.NT) :
    G.unsepSym (G.sepSym s) = s := by
  classical
  cases s with
  | nonterminal _ => rfl
  | terminal a =>
    simp only [sepSym]
    split_ifs with h
    · simp [unsepSym]
    · rfl

open Classical in
/-- Terminal-separated grammar: every original rule becomes purely nonterminal (on all terminals
appearing in `G.rules`), accompanied by one rule `T_a → a` per used terminal `a`. -/
noncomputable def terminalSeparated (G : PhraseStructureGrammar T) : PhraseStructureGrammar T where
  NT := TermSepNT G
  initial := .inl G.initial
  rules := G.rules.image (Domino.map G.sepSym) ∪
    (Finset.univ : Finset (Fin G.usedTerminals.card)).image fun i =>
      ⟨[Symbol.nonterminal (.inr i)], [Symbol.terminal (G.usedTerminals.equivFin.symm i).val]⟩
  hasNonterminal := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨n, hn⟩ := G.hasNonterminal e he
      exact ⟨.inl n, List.mem_map_of_mem hn⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨.inr i, List.mem_cons_self⟩

open Classical in
private theorem mem_terminalSeparated_rules (G : PhraseStructureGrammar T)
    {d : Domino (Symbol T (TermSepNT G))} :
    d ∈ G.terminalSeparated.rules ↔
      (∃ e ∈ G.rules, d = e.map G.sepSym) ∨
        ∃ i : Fin G.usedTerminals.card,
          d = ⟨[Symbol.nonterminal (.inr i)],
            [Symbol.terminal (G.usedTerminals.equivFin.symm i).val]⟩ := by
  change d ∈ G.rules.image (Domino.map G.sepSym) ∪ Finset.univ.image _ ↔ _
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

theorem terminalSeparated_rules_pure (G : PhraseStructureGrammar T)
    {d : Domino (Symbol T G.terminalSeparated.NT)} (hd : d ∈ G.terminalSeparated.rules) :
    (∃ A a, d = ⟨[Symbol.nonterminal A], [Symbol.terminal a]⟩) ∨
      ((∀ s ∈ d.top, ∃ n, s = Symbol.nonterminal n) ∧
        (∀ s ∈ d.bottom, ∃ n, s = Symbol.nonterminal n)) := by
  dsimp only [terminalSeparated] at d hd ⊢
  rcases G.mem_terminalSeparated_rules.mp hd with ⟨e, he, rfl⟩ | ⟨i, rfl⟩
  · right
    constructor
    · intro s hs
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
      cases x with
      | nonterminal n => exact ⟨.inl n, rfl⟩
      | terminal a =>
        open Classical in
        have ha := G.mem_usedTerminals_of_rule_top he hx
        exact open Classical in ⟨.inr (G.usedTerminals.equivFin ⟨a, ha⟩), by simp [sepSym, ha]⟩
    · intro s hs
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs
      cases x with
      | nonterminal n => exact ⟨.inl n, rfl⟩
      | terminal a =>
        open Classical in
        have ha := G.mem_usedTerminals_of_rule_bottom he hx
        exact open Classical in ⟨.inr (G.usedTerminals.equivFin ⟨a, ha⟩), by simp [sepSym, ha]⟩
  · exact .inl ⟨.inr i, (open Classical in (G.usedTerminals.equivFin.symm i).val), rfl⟩

theorem terminalSeparated_length_le (G : PhraseStructureGrammar T)
    (hlen : ∀ d ∈ G.rules, d.top.length ≤ d.bottom.length) :
    ∀ d ∈ G.terminalSeparated.rules, d.top.length ≤ d.bottom.length := by
  intro d hd
  dsimp only [terminalSeparated] at d hd ⊢
  rcases G.mem_terminalSeparated_rules.mp hd with ⟨e, he, rfl⟩ | ⟨i, rfl⟩
  · simpa only [Domino.map_top, Domino.map_bottom, List.length_map] using hlen e he
  · exact le_refl 1

theorem language_terminalSeparated (G : PhraseStructureGrammar T) :
    G.terminalSeparated.language = G.language := by
  classical
  let G' : PhraseStructureGrammar T :=
    { NT := TermSepNT G
      initial := .inl G.initial
      rules := G.rules.image (Domino.map G.sepSym) ∪
        (Finset.univ : Finset (Fin G.usedTerminals.card)).image fun i =>
          ⟨[Symbol.nonterminal (.inr i)], [Symbol.terminal (G.usedTerminals.equivFin.symm i).val]⟩
      hasNonterminal := G.terminalSeparated.hasNonterminal }
  change G'.language = G.language
  ext w
  constructor
  · intro h
    suffices ∀ v, G'.Derives [Symbol.nonterminal (.inl G.initial)] v →
        G.Derives [Symbol.nonterminal G.initial] (v.map G.unsepSym) by
      simpa [List.map_map, Function.comp_def, unsepSym] using this (w.map Symbol.terminal) h
    intro v hv
    induction hv with
    | refl => exact .refl
    | tail _ hstep ih =>
      obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
      rcases G.mem_terminalSeparated_rules.mp hd with ⟨e, he, rfl⟩ | ⟨i, rfl⟩
      · have htop : (e.top.map G.sepSym).map G.unsepSym = e.top := by
          simp [List.map_map, Function.comp_def, G.unsepSym_sepSym]
        have hbot : (e.bottom.map G.sepSym).map G.unsepSym = e.bottom := by
          simp [List.map_map, Function.comp_def, G.unsepSym_sepSym]
        exact ih.tail ⟨p.map G.unsepSym, e, s.map G.unsepSym, he,
          by simp [htop], by simp [hbot]⟩
      · simpa [unsepSym] using ih
  · intro h
    have h1 : G'.Derives
        ([Symbol.nonterminal G.initial].map G.sepSym) ((w.map Symbol.terminal).map G.sepSym) :=
      reflTransGen_rewrites_map G.sepSym
        (fun d hd => G.mem_terminalSeparated_rules.mpr (.inl ⟨d, hd, rfl⟩)) h
    have h2 : G'.Derives ((w.map Symbol.terminal).map G.sepSym) (w.map Symbol.terminal) := by
      clear h h1
      induction w with
      | nil => exact .refl
      | cons a w ih =>
        simp only [List.map_cons, sepSym]
        split_ifs with ha
        · let i := G.usedTerminals.equivFin ⟨a, ha⟩
          refine ReflTransGen.head ⟨[], ⟨[Symbol.nonterminal (.inr i)], [Symbol.terminal a]⟩,
            (w.map Symbol.terminal).map G.sepSym,
            G.mem_terminalSeparated_rules.mpr (.inr ⟨i, by simp [i]⟩), rfl, rfl⟩ ?_
          simpa only [Derives, List.nil_append, List.singleton_append] using
            G'.derives_append_left ih [Symbol.terminal a]
        · exact G'.derives_append_left ih [Symbol.terminal a]
    exact h1.trans h2

/-! ### Grammar reversal (mirror image) -/

/-- Reverse both sides of every production rule. -/
noncomputable abbrev reverse : PhraseStructureGrammar T where
  NT := G.NT
  initial := G.initial
  rules := open scoped Classical in G.rules.image Domino.reverse
  hasNonterminal := by
    classical
    intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨n, hn⟩ := G.hasNonterminal e he
    exact ⟨n, List.mem_reverse.mpr hn⟩

private theorem mem_reverse_rules {d : Domino (Symbol T G.NT)} :
    d ∈ G.reverse.rules ↔ ∃ e ∈ G.rules, d = e.reverse := by
  classical
  change d ∈ G.rules.image Domino.reverse ↔ _
  simp only [Finset.mem_image, eq_comm]

theorem language_reverse : G.reverse.language = G.language.reverse := by
  ext w
  change G.reverse.Derives [Symbol.nonterminal G.initial] (w.map Symbol.terminal) ↔
    G.Derives [Symbol.nonterminal G.initial] (w.reverse.map Symbol.terminal)
  have hrules : (fun e : Domino (Symbol T G.NT) => e ∈ G.reverse.rules) =
      (fun e => e.reverse ∈ G.rules) := by
    funext e
    rw [eq_iff_iff, G.mem_reverse_rules]
    exact ⟨fun ⟨d, hd, hde⟩ => by simpa [hde] using hd, fun h => ⟨e.reverse, h, by simp⟩⟩
  have hrev := reflTransGen_rewrites_reverse_iff (R := (· ∈ G.rules))
    (u := [Symbol.nonterminal G.initial]) (v := w.reverse.map Symbol.terminal)
  simpa only [Produces, Derives, hrules, List.reverse_singleton, ← List.map_reverse,
    List.reverse_reverse] using hrev

private theorem mem_reverse_nil_iff {G : PhraseStructureGrammar T} :
    ⟨[Symbol.nonterminal G.initial], []⟩ ∈ G.reverse.rules ↔
      ⟨[Symbol.nonterminal G.initial], []⟩ ∈ G.rules := by
  rw [mem_reverse_rules]
  constructor
  · rintro ⟨e, he, heq⟩
    have hrev := congrArg Domino.reverse heq
    rw [Domino.reverse_reverse] at hrev
    simp only [Domino.reverse, List.reverse_singleton, List.reverse_nil] at hrev
    exact hrev ▸ he
  · intro h
    exact ⟨_, h, by simp [Domino.reverse]⟩

theorem IsNoncontracting.reverse {G : PhraseStructureGrammar T} (h : G.IsNoncontracting) :
    G.reverse.IsNoncontracting := by
  refine ⟨fun d hd => ?_, fun ⟨d₀, hd₀, heps₀⟩ d hd => ?_⟩
  · obtain ⟨e, he, rfl⟩ := G.mem_reverse_rules.mp hd
    rcases h.1 e he with hlen | heps
    · exact .inl (by simpa using hlen)
    · obtain rfl := isEpsRule_iff.mp heps
      exact .inr ⟨by simp [Domino.reverse], by simp [Domino.reverse]⟩
  · obtain rfl := isEpsRule_iff.mp heps₀
    obtain ⟨e, he, rfl⟩ := G.mem_reverse_rules.mp hd
    simpa [Domino.reverse] using
      h.2 ⟨_, mem_reverse_nil_iff.mp hd₀, ⟨rfl, rfl⟩⟩ e he

theorem IsContextSensitive.reverse {G : PhraseStructureGrammar T} (h : G.IsContextSensitive) :
    G.reverse.IsContextSensitive := by
  refine ⟨fun d hd => ?_, fun ⟨d₀, hd₀, heps₀⟩ d hd => ?_⟩
  · obtain ⟨e, he, rfl⟩ := G.mem_reverse_rules.mp hd
    rcases h.1 e he with ⟨u, A, v, w, hw, htop, hbot⟩ | heps
    · exact .inl ⟨v.reverse, A, u.reverse, w.reverse, by simpa using hw,
        by simp [Domino.reverse, htop, List.append_assoc],
        by simp [Domino.reverse, hbot, List.append_assoc]⟩
    · obtain rfl := isEpsRule_iff.mp heps
      exact .inr ⟨by simp [Domino.reverse], by simp [Domino.reverse]⟩
  · obtain rfl := isEpsRule_iff.mp heps₀
    obtain ⟨e, he, rfl⟩ := G.mem_reverse_rules.mp hd
    simpa [Domino.reverse] using
      h.2 ⟨_, mem_reverse_nil_iff.mp hd₀, ⟨rfl, rfl⟩⟩ e he

/-! ### Disjoint union of grammars -/

/-- Disjoint union of two grammars with a fresh start symbol `none`. -/
noncomputable abbrev union (G₁ G₂ : PhraseStructureGrammar T) : PhraseStructureGrammar T where
  NT := Option (G₁.NT ⊕ G₂.NT)
  initial := none
  rules := open scoped Classical in
    insert ⟨[Symbol.nonterminal none], [Symbol.nonterminal (some (.inl G₁.initial))]⟩ <|
    insert ⟨[Symbol.nonterminal none], [Symbol.nonterminal (some (.inr G₂.initial))]⟩ <|
      G₁.rules.image (Domino.map (Symbol.mapNT (some ∘ Sum.inl))) ∪
      G₂.rules.image (Domino.map (Symbol.mapNT (some ∘ Sum.inr)))
  hasNonterminal := by
    classical
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact ⟨none, List.mem_cons_self⟩
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact ⟨none, List.mem_cons_self⟩
      · rcases Finset.mem_union.mp hd with hd | hd
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
          obtain ⟨n, hn⟩ := G₁.hasNonterminal e he
          exact ⟨some (.inl n), List.mem_map_of_mem hn⟩
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
          obtain ⟨n, hn⟩ := G₂.hasNonterminal e he
          exact ⟨some (.inr n), List.mem_map_of_mem hn⟩

private theorem mem_union_rules {G₁ G₂ : PhraseStructureGrammar T}
    {d : Domino (Symbol T (Option (G₁.NT ⊕ G₂.NT)))} :
    d ∈ (G₁.union G₂).rules ↔
      d = ⟨[Symbol.nonterminal none], [Symbol.nonterminal (some (.inl G₁.initial))]⟩ ∨
      d = ⟨[Symbol.nonterminal none], [Symbol.nonterminal (some (.inr G₂.initial))]⟩ ∨
      (∃ e ∈ G₁.rules, d = e.map (Symbol.mapNT (some ∘ Sum.inl))) ∨
      (∃ e ∈ G₂.rules, d = e.map (Symbol.mapNT (some ∘ Sum.inr))) := by
  classical
  change d ∈ insert _ (insert _ (G₁.rules.image _ ∪ G₂.rules.image _)) ↔ _
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, eq_comm]

theorem union_initial_notMem_bottom (G₁ G₂ : PhraseStructureGrammar T) :
    ∀ d ∈ (G₁.union G₂).rules, Symbol.nonterminal (G₁.union G₂).initial ∉ d.bottom := by
  intro d hd
  rcases mem_union_rules.mp hd with rfl | rfl | ⟨e, -, rfl⟩ | ⟨e, -, rfl⟩
  · simp
  · simp
  · intro hmem
    obtain ⟨s, -, hs⟩ := List.mem_map.mp hmem
    cases s <;> simp at hs
  · intro hmem
    obtain ⟨s, -, hs⟩ := List.mem_map.mp hmem
    cases s <;> simp at hs

theorem language_union (G₁ G₂ : PhraseStructureGrammar T) :
    (G₁.union G₂).language = G₁.language + G₂.language := by
  let fL : G₁.NT → Option (G₁.NT ⊕ G₂.NT) := some ∘ Sum.inl
  let fR : G₂.NT → Option (G₁.NT ⊕ G₂.NT) := some ∘ Sum.inr
  have hL := derives_mapNT_iff_of_isolated (G := G₁) (G' := G₁.union G₂) (f := fL)
    ((Option.some_injective _).comp Sum.inl_injective)
    (fun d hd => mem_union_rules.mpr (.inr (.inr (.inl ⟨d, hd, rfl⟩))))
    (fun d hd => by
      rcases mem_union_rules.mp hd with rfl | rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact .inr ⟨none, List.mem_cons_self, by simp [fL]⟩
      · exact .inr ⟨none, List.mem_cons_self, by simp [fL]⟩
      · exact .inl ⟨e, he, rfl⟩
      · obtain ⟨n, hn⟩ := G₂.hasNonterminal e he
        exact .inr ⟨some (.inr n), List.mem_map.mpr ⟨.nonterminal n, hn, rfl⟩, by simp [fL]⟩)
  have hR := derives_mapNT_iff_of_isolated (G := G₂) (G' := G₁.union G₂) (f := fR)
    ((Option.some_injective _).comp Sum.inr_injective)
    (fun d hd => mem_union_rules.mpr (.inr (.inr (.inr ⟨d, hd, rfl⟩))))
    (fun d hd => by
      rcases mem_union_rules.mp hd with rfl | rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · exact .inr ⟨none, List.mem_cons_self, by simp [fR]⟩
      · exact .inr ⟨none, List.mem_cons_self, by simp [fR]⟩
      · obtain ⟨n, hn⟩ := G₁.hasNonterminal e he
        exact .inr ⟨some (.inl n), List.mem_map.mpr ⟨.nonterminal n, hn, rfl⟩, by simp [fR]⟩
      · exact .inl ⟨e, he, rfl⟩)
  ext w
  constructor
  · intro h
    rcases ReflTransGen.cases_head h with heq | ⟨u, ⟨p, d, s, hd, heq, rfl⟩, hrest⟩
    · cases w <;> simp at heq
    · obtain ⟨_, hn⟩ := (G₁.union G₂).hasNonterminal d hd
      obtain ⟨rfl, htop, rfl⟩ := eq_singleton_of_rewrites_singleton (List.ne_nil_of_mem hn) heq
      rcases mem_union_rules.mp hd with rfl | rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
      · rw [List.nil_append, List.append_nil, ← Symbol.map_mapNT_terminal fL w] at hrest
        exact .inl ((hL [.nonterminal G₁.initial] (w.map .terminal)).mp hrest)
      · rw [List.nil_append, List.append_nil, ← Symbol.map_mapNT_terminal fR w] at hrest
        exact .inr ((hR [.nonterminal G₂.initial] (w.map .terminal)).mp hrest)
      · obtain ⟨m, hm⟩ := G₁.hasNonterminal e he
        have : Symbol.nonterminal (fL m) ∈
            ([Symbol.nonterminal none] : List (Symbol T (Option (G₁.NT ⊕ G₂.NT)))) :=
          htop ▸ List.mem_map.mpr ⟨.nonterminal m, hm, rfl⟩
        simp [fL] at this
      · obtain ⟨m, hm⟩ := G₂.hasNonterminal e he
        have : Symbol.nonterminal (fR m) ∈
            ([Symbol.nonterminal none] : List (Symbol T (Option (G₁.NT ⊕ G₂.NT)))) :=
          htop ▸ List.mem_map.mpr ⟨.nonterminal m, hm, rfl⟩
        simp [fR] at this
  · rintro (hw | hw)
    · refine ReflTransGen.head ⟨[], _, [], mem_union_rules.mpr (.inl rfl), rfl, rfl⟩ ?_
      rw [← Symbol.map_mapNT_terminal fL w]
      exact (hL [.nonterminal G₁.initial] (w.map .terminal)).mpr hw
    · refine ReflTransGen.head ⟨[], _, [], mem_union_rules.mpr (.inr (.inl rfl)), rfl, rfl⟩ ?_
      rw [← Symbol.map_mapNT_terminal fR w]
      exact (hR [.nonterminal G₂.initial] (w.map .terminal)).mpr hw

theorem IsContextSensitive.union {G₁ G₂ : PhraseStructureGrammar T}
    (h₁ : G₁.IsContextSensitive) (h₂ : G₂.IsContextSensitive)
    (hno₁ : ⟨[Symbol.nonterminal G₁.initial], []⟩ ∉ G₁.rules)
    (hno₂ : ⟨[Symbol.nonterminal G₂.initial], []⟩ ∉ G₂.rules) :
    (G₁.union G₂).IsContextSensitive := by
  refine ⟨fun d hd => ?_, fun _ => G₁.union_initial_notMem_bottom G₂⟩
  rcases mem_union_rules.mp hd with rfl | rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
  · exact .inl ⟨[], none, [], [Symbol.nonterminal (some (.inl G₁.initial))], by simp, rfl, rfl⟩
  · exact .inl ⟨[], none, [], [Symbol.nonterminal (some (.inr G₂.initial))], by simp, rfl, rfl⟩
  · exact .inl (((h₁.1 e he).resolve_right (fun heps => hno₁ (isEpsRule_iff.mp heps ▸ he))).mapNT
      (some ∘ Sum.inl))
  · exact .inl (((h₂.1 e he).resolve_right (fun heps => hno₂ (isEpsRule_iff.mp heps ▸ he))).mapNT
      (some ∘ Sum.inr))

end Cslib.Language.PhraseStructureGrammar

/-! ### Language classes and Chomsky hierarchy embeddings -/

namespace Cslib.ForMathlib.Language

open Cslib.Language

variable {T : Type*}

/-- A language is type 0 (phrase-structure) if it is generated by some phrase-structure grammar
[MateescuSalomaa1997]. -/
@[expose] def IsType0 (L : Language T) : Prop :=
  ∃ G : PhraseStructureGrammar T, G.language = L

theorem IsType0.reverse {L : Language T} (h : IsType0 L) : IsType0 L.reverse :=
  let ⟨G, hL⟩ := h
  ⟨G.reverse, hL ▸ G.language_reverse⟩

theorem IsType0.add {L₁ L₂ : Language T} (h₁ : IsType0 L₁) (h₂ : IsType0 L₂) :
    IsType0 (L₁ + L₂) := by
  obtain ⟨G₁, rfl⟩ := h₁
  obtain ⟨G₂, rfl⟩ := h₂
  exact ⟨G₁.union G₂, G₁.language_union G₂⟩

/-- Every context-free language is type 0 (phrase-structure) [MateescuSalomaa1997]. -/
theorem IsContextFree.isType0 {L : Language T} (h : L.IsContextFree) : IsType0 L :=
  let ⟨g, hg⟩ := h
  ⟨g.toPhraseStructureGrammar, hg ▸ g.toPhraseStructureGrammar_language⟩

end Cslib.ForMathlib.Language

namespace Cslib.Language

variable {T : Type*}

theorem IsNoncontracting.isType0 {L : _root_.Language T} (h : IsNoncontracting L) :
    Cslib.ForMathlib.Language.IsType0 L :=
  let ⟨G, _, hL⟩ := h
  ⟨G, hL⟩

theorem IsContextSensitive.isType0 {L : _root_.Language T} (h : IsContextSensitive L) :
    Cslib.ForMathlib.Language.IsType0 L :=
  h.isNoncontracting.isType0

theorem IsNoncontracting.reverse {L : _root_.Language T} (h : IsNoncontracting L) :
    IsNoncontracting L.reverse :=
  let ⟨G, hG, hL⟩ := h
  ⟨G.reverse, hG.reverse, hL ▸ G.language_reverse⟩

theorem IsContextSensitive.reverse {L : _root_.Language T} (h : IsContextSensitive L) :
    IsContextSensitive L.reverse :=
  let ⟨G, hG, hL⟩ := h
  ⟨G.reverse, hG.reverse, hL ▸ G.language_reverse⟩

theorem IsContextSensitive.add {L₁ L₂ : _root_.Language T}
    (h₁ : IsContextSensitive L₁) (h₂ : IsContextSensitive L₂) :
    IsContextSensitive (L₁ + L₂) := by
  obtain ⟨G₁, hG₁, rfl⟩ := h₁
  obtain ⟨G₂, hG₂, rfl⟩ := h₂
  have hcs (G : PhraseStructureGrammar T) (hG : G.IsContextSensitive) :
      G.withoutNil.IsContextSensitive ∧
        ⟨[Symbol.nonterminal G.withoutNil.initial], []⟩ ∉ G.withoutNil.rules := by
    refine ⟨⟨fun d hd => ?_, fun ⟨d, hd, htop, hbot⟩ =>
        ((G.mem_withoutNil_rules.mp hd).2 (by cases d; simp_all)).elim⟩,
      fun hnil => (G.mem_withoutNil_rules.mp hnil).2 rfl⟩
    obtain ⟨hmem, hne⟩ := G.mem_withoutNil_rules.mp hd
    exact .inl ((hG.1 d hmem).resolve_right fun ⟨htop, hbot⟩ => hne (by cases d; simp_all))
  obtain ⟨hcs₁, hno₁⟩ := hcs G₁ hG₁
  obtain ⟨hcs₂, hno₂⟩ := hcs G₂ hG₂
  have hu := hcs₁.union hcs₂ hno₁ hno₂
  have hlu : (G₁.withoutNil.union G₂.withoutNil).language = (G₁.language + G₂.language) \ {[]} := by
    rw [PhraseStructureGrammar.language_union,
      PhraseStructureGrammar.language_withoutNil hG₁.isNoncontracting,
      PhraseStructureGrammar.language_withoutNil hG₂.isNoncontracting]
    ext w
    change (w ∈ G₁.language ∧ w ≠ []) ∨ (w ∈ G₂.language ∧ w ≠ []) ↔
      (w ∈ G₁.language ∨ w ∈ G₂.language) ∧ w ≠ []
    tauto
  by_cases hnil : ([] : List T) ∈ G₁.language + G₂.language
  · refine ⟨(G₁.withoutNil.union G₂.withoutNil).addNilRule,
      hu.addNilRule (G₁.withoutNil.union_initial_notMem_bottom G₂.withoutNil), ?_⟩
    rw [(G₁.withoutNil.union G₂.withoutNil).language_addNilRule
      (G₁.withoutNil.union_initial_notMem_bottom G₂.withoutNil), hlu]
    ext w
    change w = [] ∨ (w ∈ G₁.language + G₂.language ∧ w ≠ []) ↔ w ∈ G₁.language + G₂.language
    by_cases hw : w = [] <;> simp [hw, hnil]
  · refine ⟨G₁.withoutNil.union G₂.withoutNil, hu, ?_⟩
    rw [hlu]
    ext w
    exact ⟨fun hw => hw.1, fun hw => ⟨hw, fun h0 => hnil (h0 ▸ hw)⟩⟩

end Cslib.Language
