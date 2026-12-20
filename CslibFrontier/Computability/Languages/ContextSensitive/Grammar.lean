/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.PhraseStructure
import Cslib.Foundations.Relation.Preserves

/-!
# Noncontracting and context-sensitive grammars

This module defines the noncontracting (length-increasing) and context-sensitive restrictions on
`Cslib.Language.PhraseStructureGrammar` together with the empty-word (`ε`) convention
[Mateescu and Salomaa][MateescuSalomaa1997].

Under that convention, every rule of a noncontracting grammar satisfies `|α| ≤ |β|`, and every
rule of a context-sensitive grammar has the form `u A v → u w v` with `w ≠ []`, except that the
start-erasing rule `S → ε` is permitted provided the start symbol `S` appears on no right-hand
side. Consequently, `S → ε` can only be applied as the sole step of a derivation of the empty
word, and every derivation of a nonempty word uses only length-nondecreasing rules and stays
within the target word's length.

## Main definitions

* `Cslib.Language.PhraseStructureGrammar.IsEpsRule`: the start-erasing rule `S → ε`.
* `Cslib.Language.PhraseStructureGrammar.IsNoncontracting`: noncontracting
  (monotonic / length-increasing) grammars under the `S → ε` convention.
* `Cslib.Language.IsContextSensitiveRule`,
  `Cslib.Language.PhraseStructureGrammar.IsContextSensitive`: context-sensitive rules
  `u A v → u w v` (`w ≠ []`) and context-sensitive grammars under the `S → ε` convention.
* `Cslib.Language.IsNoncontracting`, `Cslib.Language.IsContextSensitive`: the corresponding
  language classes.

## Main results

* `Cslib.Language.PhraseStructureGrammar.IsContextSensitive.isNoncontracting`: every
  context-sensitive grammar is noncontracting.
* `Cslib.Language.PhraseStructureGrammar.IsNoncontracting.mem_language_nil_iff`: a noncontracting
  grammar generates `[]` iff `S → ε` is among its rules.
* `Cslib.Language.PhraseStructureGrammar.IsNoncontracting.derives_noncontracting_of_ne_nil`: every
  derivation from `[S]` to a nonempty word uses only rules with `|α| ≤ |β|`, so every
  intermediate sentential form has length between `1` and the target word's length.
* `Cslib.Language.PhraseStructureGrammar.IsNoncontracting.mapTerminals`: injective terminal
  renaming preserves `IsNoncontracting`.

## References

* [A. Mateescu and A. Salomaa, *Aspects of Classical Language Theory*,
  Handbook of Formal Languages, Vol. 1, Ch. 4][MateescuSalomaa1997]
-/

public section

namespace Cslib.Language

open Cslib.PostCorrespondence Relation Cslib.ForMathlib.Symbol

/-- A context-sensitive production: `u A v → u w v` with a nonterminal `A` and nonempty `w`. -/
@[expose] def IsContextSensitiveRule {T N : Type*} (d : Domino (Symbol T N)) : Prop :=
  ∃ (u : List (Symbol T N)) (A : N) (v w : List (Symbol T N)), w ≠ [] ∧
    d.top = u ++ [Symbol.nonterminal A] ++ v ∧
    d.bottom = u ++ w ++ v

theorem IsContextSensitiveRule.length_le {T N : Type*} {d : Domino (Symbol T N)}
    (h : IsContextSensitiveRule d) : d.top.length ≤ d.bottom.length := by
  obtain ⟨u, A, v, w, hw, htop, hbot⟩ := h
  have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
  rw [htop, hbot]
  simp only [List.length_append, List.length_singleton]
  omega

namespace PhraseStructureGrammar

variable {T : Type*} (G : PhraseStructureGrammar T)

/-- The start-erasing production `S → ε`. -/
@[expose] def IsEpsRule (d : Domino (Symbol T G.NT)) : Prop :=
  d.top = [Symbol.nonterminal G.initial] ∧ d.bottom = []

/-- `G` is noncontracting (length-increasing) under the `ε` convention: every rule satisfies
`|α| ≤ |β|`, except possibly `S → ε` when `S` occurs on no right-hand side. -/
@[expose] def IsNoncontracting : Prop :=
  (∀ d ∈ G.rules, d.top.length ≤ d.bottom.length ∨ G.IsEpsRule d) ∧
  ((∃ d ∈ G.rules, G.IsEpsRule d) → ∀ d ∈ G.rules, Symbol.nonterminal G.initial ∉ d.bottom)

/-- `G` is context-sensitive under the `ε` convention: every rule has the form `u A v → u w v`
with `w ≠ []`, except possibly `S → ε` when `S` occurs on no right-hand side. -/
@[expose] def IsContextSensitive : Prop :=
  (∀ d ∈ G.rules, IsContextSensitiveRule d ∨ G.IsEpsRule d) ∧
  ((∃ d ∈ G.rules, G.IsEpsRule d) → ∀ d ∈ G.rules, Symbol.nonterminal G.initial ∉ d.bottom)

variable {G}

/-- Every context-sensitive grammar is noncontracting. -/
theorem IsContextSensitive.isNoncontracting (hG : G.IsContextSensitive) :
    G.IsNoncontracting :=
  ⟨fun d hd => (hG.1 d hd).imp IsContextSensitiveRule.length_le id, hG.2⟩

/-- Injective terminal renaming preserves `IsNoncontracting`. -/
theorem IsNoncontracting.mapTerminals {T₁ T₂ : Type*} {f : T₁ → T₂} (hf : Function.Injective f)
    {G : PhraseStructureGrammar T₁} (hG : G.IsNoncontracting) :
    (G.mapTerminals f).IsNoncontracting := by
  classical
  refine ⟨fun d hd => ?_, fun ⟨d, hd, htop, hbot⟩ d' hd' => ?_⟩
  · obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.mp hd
    rcases hG.1 d₀ hd₀ with hlen | ⟨ht, hb⟩
    · exact Or.inl (by simpa [Domino.map] using hlen)
    · exact Or.inr ⟨by simp [Domino.map, ht], by simp [Domino.map, hb]⟩
  · obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_image.mp hd'
    have hd₀_eps : G.IsEpsRule d₀ :=
      ⟨List.map_injective_iff.mpr (mapTerm_injective hf) (by simpa [Domino.map] using htop),
        List.map_eq_nil_iff.mp hbot⟩
    intro hmem
    obtain ⟨x, hx, hxEq⟩ := List.mem_map.mp hmem
    have : x = .nonterminal G.initial := mapTerm_injective hf hxEq
    exact hG.2 ⟨d₀, hd₀, hd₀_eps⟩ d₁ hd₁ (this ▸ hx)

/-- The empty word cannot be rewritten by any rule, since every left-hand side contains a
nonterminal. -/
theorem not_produces_nil (v : List (Symbol T G.NT)) : ¬ G.Produces [] v := by
  rintro ⟨p, d, s, hd, heq, -⟩
  obtain ⟨_, hn⟩ := G.hasNonterminal d hd
  have hpos := List.length_pos_of_mem hn
  have hlen := congrArg List.length heq
  simp only [List.length_nil, List.length_append] at hlen
  omega

/-- The empty word derives only itself. -/
theorem derives_nil_iff {v : List (Symbol T G.NT)} : G.Derives [] v ↔ v = [] := by
  constructor
  · intro h
    cases h using ReflTransGen.head_induction_on with
    | refl => rfl
    | head hstep _ _ => exact absurd hstep (not_produces_nil _)
  · rintro rfl
    exact ReflTransGen.refl

/-- One-step rewriting restricted to rules with `|α| ≤ |β|`. -/
@[expose] def ProducesNoncontracting (G : PhraseStructureGrammar T) :
    List (Symbol T G.NT) → List (Symbol T G.NT) → Prop :=
  Rewrites fun d => d ∈ G.rules ∧ d.top.length ≤ d.bottom.length

/-- Noncontracting steps do not decrease word length. -/
theorem ProducesNoncontracting.length_le {u v : List (Symbol T G.NT)}
    (h : G.ProducesNoncontracting u v) : u.length ≤ v.length := by
  obtain ⟨p, d, s, hd, rfl, rfl⟩ := h
  simp only [List.length_append]
  have := hd.2
  omega

/-- Multi-step noncontracting derivations do not decrease word length. -/
theorem reflTransGen_producesNoncontracting_length_le {u v : List (Symbol T G.NT)}
    (h : ReflTransGen G.ProducesNoncontracting u v) : u.length ≤ v.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact ih.trans hstep.length_le

/-- If the start symbol occurs on no right-hand side, rewriting `[S]` removes it. -/
private theorem initial_notMem_of_first_produces
    (hno : ∀ d ∈ G.rules, Symbol.nonterminal G.initial ∉ d.bottom)
    {v : List (Symbol T G.NT)} (h : G.Produces [Symbol.nonterminal G.initial] v) :
    Symbol.nonterminal G.initial ∉ v := by
  obtain ⟨p, d, s, hd, heq, rfl⟩ := h
  obtain ⟨_, hn⟩ := G.hasNonterminal d hd
  have hpos := List.length_pos_of_mem hn
  have hlen := congrArg List.length heq
  simp only [List.length_append, List.length_singleton] at hlen
  have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
  have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
  simpa only [hp, hs, List.nil_append, List.append_nil] using hno d hd

/-- If the start symbol occurs on no right-hand side, rewriting preserves its absence. -/
private theorem initial_notMem_of_produces
    (hno : ∀ d ∈ G.rules, Symbol.nonterminal G.initial ∉ d.bottom)
    {u v : List (Symbol T G.NT)} (h : G.Produces u v) (hu : Symbol.nonterminal G.initial ∉ u) :
    Symbol.nonterminal G.initial ∉ v := by
  obtain ⟨p, d, s, hd, rfl, rfl⟩ := h
  simp only [List.mem_append, not_or] at hu ⊢
  exact ⟨⟨hu.1.1, hno d hd⟩, hu.2⟩

/-- If the start symbol occurs on no right-hand side, derivations preserve its absence. -/
private theorem initial_notMem_of_derives
    (hno : ∀ d ∈ G.rules, Symbol.nonterminal G.initial ∉ d.bottom)
    {u v : List (Symbol T G.NT)} (h : G.Derives u v) (hu : Symbol.nonterminal G.initial ∉ u) :
    Symbol.nonterminal G.initial ∉ v :=
  (Relation.preserves_reflTransGen_iff (r := G.Produces)
    (P := (Symbol.nonterminal G.initial ∉ ·))).mpr
    (fun _ _ => initial_notMem_of_produces hno) h hu

/-- In a noncontracting grammar, any step from a start-free word uses a length-nondecreasing
rule. -/
private theorem IsNoncontracting.producesNoncontracting_of_initial_notMem (hG : G.IsNoncontracting)
    {u v : List (Symbol T G.NT)} (h : G.Produces u v) (hu : Symbol.nonterminal G.initial ∉ u) :
    G.ProducesNoncontracting u v := by
  obtain ⟨p, d, s, hd, rfl, rfl⟩ := h
  rcases hG.1 d hd with hlen | heps
  · exact ⟨p, d, s, ⟨hd, hlen⟩, rfl, rfl⟩
  · exact absurd (by simp [heps.1]) hu

/-- In a noncontracting grammar, every derivation from a start-free word is noncontracting. -/
private theorem IsNoncontracting.derives_noncontracting_of_initial_notMem (hG : G.IsNoncontracting)
    {u v : List (Symbol T G.NT)} (h : G.Derives u v)
    (hu : Symbol.nonterminal G.initial ∉ u) :
    ReflTransGen G.ProducesNoncontracting u v := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail b c hprev hstep ih =>
    by_cases heps : ∃ d ∈ G.rules, G.IsEpsRule d
    · have hb := initial_notMem_of_derives (hG.2 heps) hprev hu
      exact ih.tail (hG.producesNoncontracting_of_initial_notMem hstep hb)
    · obtain ⟨p, d, s, hd, rfl, rfl⟩ := hstep
      have hlen : d.top.length ≤ d.bottom.length :=
        (hG.1 d hd).resolve_right fun h => heps ⟨d, hd, h⟩
      exact ih.tail ⟨p, d, s, ⟨hd, hlen⟩, rfl, rfl⟩

private theorem IsNoncontracting.derives_noncontracting_after_first (hG : G.IsNoncontracting)
    {b v : List (Symbol T G.NT)} (hstep : G.Produces [Symbol.nonterminal G.initial] b)
    (hrest : G.Derives b v) :
    ReflTransGen G.ProducesNoncontracting b v := by
  by_cases hE : ∃ d' ∈ G.rules, G.IsEpsRule d'
  · exact hG.derives_noncontracting_of_initial_notMem hrest
      (initial_notMem_of_first_produces (hG.2 hE) hstep)
  · refine ReflTransGen.mono (fun _ _ hs => ?_) _ _ hrest
    obtain ⟨p', d', s', hd', rfl, rfl⟩ := hs
    exact ⟨p', d', s', ⟨hd', (hG.1 d' hd').resolve_right fun h => hE ⟨d', hd', h⟩⟩, rfl, rfl⟩

/-- Under the `ε` convention, a noncontracting grammar generates the empty word if and only if
`S → ε` is one of its rules. -/
theorem IsNoncontracting.mem_language_nil_iff (hG : G.IsNoncontracting) :
    [] ∈ G.language ↔ ⟨[Symbol.nonterminal G.initial], []⟩ ∈ G.rules := by
  constructor
  · intro h
    rcases ReflTransGen.cases_head h with hnil | ⟨b, hstep, hrest⟩
    · simp at hnil
    · obtain ⟨p, d, s, hd, heq, rfl⟩ := hstep
      rcases hG.1 d hd with hlen | heps
      · have hpos : 0 < (p ++ d.bottom ++ s).length := by
          have h1 := congrArg List.length heq
          simp only [List.length_singleton, List.length_append] at h1 ⊢
          omega
        have hnc := hG.derives_noncontracting_after_first ⟨p, d, s, hd, heq, rfl⟩ hrest
        have := reflTransGen_producesNoncontracting_length_le hnc
        simp only [List.map_nil, List.length_nil] at this
        omega
      · cases d with
        | mk top bot =>
          simp only [IsEpsRule] at heps
          rcases heps with ⟨rfl, rfl⟩
          exact hd
  · intro hmem
    exact ReflTransGen.single ⟨[], ⟨[Symbol.nonterminal G.initial], []⟩, [], hmem, rfl, rfl⟩

/-- Every derivation in a noncontracting grammar from `[S]` to a nonempty word uses only
length-nondecreasing rules (`|α| ≤ |β|`). -/
theorem IsNoncontracting.derives_noncontracting_of_ne_nil (hG : G.IsNoncontracting)
    {v : List (Symbol T G.NT)} (hv : v ≠ [])
    (h : G.Derives [Symbol.nonterminal G.initial] v) :
    ReflTransGen G.ProducesNoncontracting [Symbol.nonterminal G.initial] v := by
  rcases ReflTransGen.cases_head h with rfl | ⟨b, hstep, hrest⟩
  · exact ReflTransGen.refl
  · obtain ⟨p, d, s, hd, heq, rfl⟩ := hstep
    rcases hG.1 d hd with hlen | heps
    · exact ReflTransGen.head ⟨p, d, s, ⟨hd, hlen⟩, heq, rfl⟩
        (hG.derives_noncontracting_after_first ⟨p, d, s, hd, heq, rfl⟩ hrest)
    · have hlen := congrArg List.length heq
      rw [heps.1] at hlen
      simp only [List.length_singleton, List.length_append] at hlen
      have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
      have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hp, hs, heps.2, List.nil_append, List.append_nil] at hrest
      exact absurd (derives_nil_iff.mp hrest) hv

/-- The `r`-th production rule of `G` under the canonical finite enumeration `G.rules.equivFin`. -/
@[expose] noncomputable def ruleOf (G : PhraseStructureGrammar T) (r : Fin G.rules.card) :
    Domino (Symbol T G.NT) :=
  (G.rules.equivFin.symm r).val

/-- Every indexed rule `G.ruleOf r` belongs to `G.rules`. -/
theorem ruleOf_mem (G : PhraseStructureGrammar T) (r : Fin G.rules.card) :
    G.ruleOf r ∈ G.rules :=
  (G.rules.equivFin.symm r).property

end PhraseStructureGrammar

/-- The class of languages generated by noncontracting grammars (under the `S → ε` convention). -/
@[expose] def IsNoncontracting {T : Type*} (L : _root_.Language T) : Prop :=
  ∃ G : PhraseStructureGrammar T, G.IsNoncontracting ∧ G.language = L

/-- The class of context-sensitive languages (under the `S → ε` convention). -/
@[expose] def IsContextSensitive {T : Type*} (L : _root_.Language T) : Prop :=
  ∃ G : PhraseStructureGrammar T, G.IsContextSensitive ∧ G.language = L

/-- Every context-sensitive language is noncontracting. -/
theorem IsContextSensitive.isNoncontracting {T : Type*} {L : _root_.Language T}
    (h : IsContextSensitive L) : IsNoncontracting L :=
  let ⟨G, hG, hL⟩ := h
  ⟨G, hG.isNoncontracting, hL⟩

/-! ### Boundary witnesses for the `ε` convention -/

/-- A context-sensitive grammar accepting `{[], [false, true]}` via `S → ε` with `S` absent from
all right-hand sides. -/
private example : IsContextSensitive ({[], [false, true]} : _root_.Language Bool) := by
  let G : PhraseStructureGrammar Bool := {
    NT := Unit
    initial := ()
    rules := {⟨[.nonterminal ()], []⟩, ⟨[.nonterminal ()], [.terminal false, .terminal true]⟩}
    hasNonterminal := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> exact ⟨(), by simp⟩
  }
  refine ⟨G, ⟨fun d hd => ?_, fun _ d hd => ?_⟩, ?_⟩
  · simp only [G, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨[], (), [], [.terminal false, .terminal true], by simp, rfl, rfl⟩
  · simp only [G, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> simp [G]
  · ext w
    constructor
    · intro hw
      rcases ReflTransGen.cases_head hw with hnil | ⟨_, ⟨p, d, s, hd, heq, rfl⟩, hrest⟩
      · have : Symbol.nonterminal () ∈ w.map Symbol.terminal := by rw [← hnil]; simp [G]
        obtain ⟨_, -, h⟩ := List.mem_map.mp this
        cases h
      · have hlen := congrArg List.length heq
        simp only [G, Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · simp only [List.length_singleton, List.length_append] at hlen
          have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
          have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
          subst hp hs
          simp only [List.append_nil] at hrest
          have hnil := PhraseStructureGrammar.derives_nil_iff.mp hrest
          rw [show w = [] by simpa using hnil.symm]
          exact Set.mem_insert _ _
        · simp only [List.length_singleton, List.length_append] at hlen
          have hp : p = [] := List.length_eq_zero_iff.mp (by omega)
          have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
          subst hp hs
          simp only [List.nil_append, List.append_nil] at hrest
          have hrest' : G.Derives (([false, true] : List Bool).map Symbol.terminal)
              (w.map Symbol.terminal) := hrest
          have heqw := G.derives_map_terminal_iff.mp hrest'
          rw [show w = [false, true] from
            List.map_injective_iff.mpr (fun (_ _ : Bool) h => Symbol.terminal.inj h) heqw]
          exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · intro hw
      change w = [] ∨ w = [false, true] at hw
      rcases hw with rfl | rfl
      · exact ReflTransGen.single ⟨[], ⟨[.nonterminal ()], []⟩, [], by simp [G], rfl, rfl⟩
      · exact ReflTransGen.single
          ⟨[], ⟨[.nonterminal ()], [.terminal false, .terminal true]⟩, [], by simp [G], rfl, rfl⟩

/-- A context-sensitive grammar over `Bool` exercising a non-empty left context
(`A B → A true`, with `S → A B` and `A → false`), generating `{[false, true]}`. -/
private example : IsContextSensitive ({[false, true]} : _root_.Language Bool) := by
  let r1 : Domino (Symbol Bool (Fin 3)) := ⟨[.nonterminal 0], [.nonterminal 1, .nonterminal 2]⟩
  let r2 : Domino (Symbol Bool (Fin 3)) :=
    ⟨[.nonterminal 1, .nonterminal 2], [.nonterminal 1, .terminal true]⟩
  let r3 : Domino (Symbol Bool (Fin 3)) := ⟨[.nonterminal 1], [.terminal false]⟩
  let G : PhraseStructureGrammar Bool := {
    NT := Fin 3, initial := 0, rules := {r1, r2, r3}
    hasNonterminal := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact ⟨0, by simp [r1]⟩
      · exact ⟨1, by simp [r2]⟩
      · exact ⟨1, by simp [r3]⟩
  }
  refine ⟨G, ⟨fun d hd => ?_, fun ⟨d, hd, _, hbot⟩ => ?_⟩, ?_⟩
  · simp only [G, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact Or.inl ⟨[], 0, [], [.nonterminal 1, .nonterminal 2], by simp, rfl, rfl⟩
    · exact Or.inl ⟨[.nonterminal 1], 2, [], [.terminal true], by simp, rfl, rfl⟩
    · exact Or.inl ⟨[], 1, [], [.terminal false], by simp, rfl, rfl⟩
  · simp only [G, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> cases hbot
  · ext w
    constructor
    · intro hw
      let Reach : List (Symbol Bool (Fin 3)) → Prop := fun u =>
        u = [.nonterminal 0] ∨ u = [.nonterminal 1, .nonterminal 2] ∨
        u = [.terminal false, .nonterminal 2] ∨ u = [.nonterminal 1, .terminal true] ∨
        u = [.terminal false, .terminal true]
      have hreach : ∀ u, G.Derives [.nonterminal 0] u → Reach u := by
        intro u hu
        induction hu with
        | refl => exact Or.inl rfl
        | tail _ hstep ih =>
          obtain ⟨p, d, s, hd, heq, rfl⟩ := hstep
          simp only [G, Finset.mem_insert, Finset.mem_singleton] at hd
          rcases p with _ | ⟨x, _ | ⟨y, ps⟩⟩ <;>
            rcases hd with rfl | rfl | rfl <;>
            rcases ih with h | h | h | h | h <;>
            simp [r1, r2, r3] at heq h <;>
            simp_all [Reach, r1, r2, r3]
      have hnoNT : ∀ n : Fin 3, Symbol.nonterminal n ∉ w.map Symbol.terminal := fun n h => by
        obtain ⟨_, -, hb⟩ := List.mem_map.mp h
        cases hb
      rcases hreach _ hw with h | h | h | h | h
      · exact absurd (by rw [h]; simp) (hnoNT 0)
      · exact absurd (by rw [h]; simp) (hnoNT 1)
      · exact absurd (by rw [h]; simp) (hnoNT 2)
      · exact absurd (by rw [h]; simp) (hnoNT 1)
      · exact List.map_injective_iff.mpr (fun _ _ he => Symbol.terminal.inj he)
          (h : w.map Symbol.terminal = ([false, true] : List Bool).map Symbol.terminal)
    · rintro rfl
      exact ReflTransGen.head ⟨[], r1, [], by simp [G], rfl, rfl⟩
        (ReflTransGen.head ⟨[], r2, [], by simp [G], rfl, rfl⟩
          (ReflTransGen.single ⟨[], r3, [.terminal true], by simp [G], rfl, rfl⟩))

/-- Failing witness for the `ε` convention: a grammar with both `S → ε` and `S` on a right-hand
side (`S → S S`) is not noncontracting. -/
private example : ∃ G : PhraseStructureGrammar Unit, ¬ G.IsNoncontracting := by
  let G : PhraseStructureGrammar Unit := {
    NT := Unit
    initial := ()
    rules := {⟨[.nonterminal ()], []⟩, ⟨[.nonterminal ()], [.nonterminal (), .nonterminal ()]⟩}
    hasNonterminal := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl <;> exact ⟨(), by simp⟩
  }
  refine ⟨G, fun hG => ?_⟩
  exact hG.2 ⟨⟨[.nonterminal ()], []⟩, by simp [G], by simp [G, PhraseStructureGrammar.IsEpsRule]⟩
    ⟨[.nonterminal ()], [.nonterminal (), .nonterminal ()]⟩ (by simp [G]) (by simp [G])

end Cslib.Language
