/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Computability.GrowingGrammar
public import CslibFrontier.Foundations.Computability.WordRewrite
public import Mathlib.Computability.ContextFreeGrammar

/-!
# Phrase-structure (Chomsky type-0) grammars

This module defines finite phrase-structure (Chomsky type-0) grammars over
`Cslib.PostCorrespondence.Domino (Symbol T NT)` together with symbol-lifting maps
(`Cslib.ForMathlib.Symbol.mapNT`, `Cslib.ForMathlib.Symbol.mapTerm`), terminal renaming
(`Cslib.Language.PhraseStructureGrammar.mapTerminals`), and faithful embeddings from Mathlib's
`ContextFreeGrammar` and Frontier's `Cslib.GrowingGrammar`.

## Main definitions

* `Cslib.ForMathlib.Symbol.mapNT`, `Cslib.ForMathlib.Symbol.mapTerm`: functorial lifting of
  nonterminal and terminal maps on `Symbol T N`.
* `Cslib.ForMathlib.ContextFreeRule.toDomino`, `Cslib.PostCorrespondence.Domino.IsContextFree`:
  embedding context-free rules into `Domino` rules and recognizing context-free rules.
* `Cslib.Language.PhraseStructureGrammar`: phrase-structure (type-0) grammars.
* `Cslib.Language.PhraseStructureGrammar.Produces`,
  `Cslib.Language.PhraseStructureGrammar.Derives`,
  `Cslib.Language.PhraseStructureGrammar.language`: one-step rewriting, derivations, and generated
  language.
* `Cslib.Language.PhraseStructureGrammar.mapTerminals`: renaming terminals along a map `T₁ → T₂`.

## Main results

* `Cslib.PostCorrespondence.Domino.not_rewrites_map_terminal`,
  `Cslib.Language.PhraseStructureGrammar.derives_map_terminal_iff`: pure terminal words derive
  only themselves.
* `Cslib.Language.PhraseStructureGrammar.mem_mapTerminals_language_iff`: injective terminal
  renaming preserves language membership.
* `Cslib.ForMathlib.ContextFreeGrammar.toPhraseStructureGrammar_language`: phrase-structure
  embedding preserves `ContextFreeGrammar.language`.
* `Cslib.GrowingGrammar.toPhraseStructureGrammar_language`: phrase-structure embedding preserves
  `Cslib.GrowingGrammar.language`.
-/

public section

open Cslib Cslib.PostCorrespondence

variable {T T₁ T₂ N N₁ N₂ : Type*}

/-! ### Symbol lifting and context-free dominoes -/

namespace Cslib.ForMathlib.Symbol

/-- Lift a map on nonterminals to `Symbol T N`, leaving terminals unchanged. -/
@[expose] def mapNT (f : N₁ → N₂) : Symbol T N₁ → Symbol T N₂
  | .terminal a => .terminal a
  | .nonterminal A => .nonterminal (f A)

@[simp] theorem mapNT_terminal (f : N₁ → N₂) (a : T) :
    mapNT f (.terminal a) = .terminal a := rfl

@[simp] theorem mapNT_nonterminal (f : N₁ → N₂) (A : N₁) :
    mapNT (T := T) f (.nonterminal A) = .nonterminal (f A) := rfl

theorem mapNT_injective {f : N₁ → N₂} (hf : Function.Injective f) :
    Function.Injective (mapNT (T := T) f) := by
  rintro (a | A) (b | B) h
  · exact congrArg _root_.Symbol.terminal (_root_.Symbol.terminal.inj h)
  · cases h
  · cases h
  · exact congrArg _root_.Symbol.nonterminal (hf (_root_.Symbol.nonterminal.inj h))

theorem map_mapNT_terminal (f : N₁ → N₂) (w : List T) :
    (w.map _root_.Symbol.terminal).map (mapNT f) = w.map _root_.Symbol.terminal := by
  simp [List.map_map, Function.comp_def, mapNT]

theorem nonterminal_notMem_range_mapNT {f : N₁ → N₂} {B : N₂} (hB : B ∉ Set.range f) :
    _root_.Symbol.nonterminal (T := T) B ∉ Set.range (mapNT f) := by
  rintro ⟨a | A, h⟩
  · cases h
  · exact hB ⟨A, _root_.Symbol.nonterminal.inj h⟩

/-- Lift a map on terminals to `Symbol T N`, leaving nonterminals unchanged. -/
@[expose] def mapTerm (f : T₁ → T₂) : Symbol T₁ N → Symbol T₂ N
  | .terminal a => .terminal (f a)
  | .nonterminal A => .nonterminal A

@[simp] theorem mapTerm_terminal (f : T₁ → T₂) (a : T₁) :
    mapTerm (N := N) f (.terminal a) = .terminal (f a) := rfl

@[simp] theorem mapTerm_nonterminal (f : T₁ → T₂) (A : N) :
    mapTerm f (.nonterminal A) = .nonterminal A := rfl

theorem mapTerm_injective {f : T₁ → T₂} (hf : Function.Injective f) :
    Function.Injective (mapTerm (N := N) f) := by
  rintro (a | A) (b | B) h
  · exact congrArg _root_.Symbol.terminal (hf (_root_.Symbol.terminal.inj h))
  · cases h
  · cases h
  · exact congrArg _root_.Symbol.nonterminal (_root_.Symbol.nonterminal.inj h)

theorem map_mapTerm_terminal (f : T₁ → T₂) (w : List T₁) :
    (w.map (_root_.Symbol.terminal (N := N))).map (mapTerm f) =
      (w.map f).map _root_.Symbol.terminal := by
  simp [List.map_map, Function.comp_def, mapTerm]

end Cslib.ForMathlib.Symbol

namespace Cslib.PostCorrespondence.Domino

/-- A rewrite rule over `Symbol T N` is context-free when its left-hand side is a single
nonterminal. -/
@[expose] def IsContextFree (d : Domino (Symbol T N)) : Prop :=
  ∃ A : N, d.top = [.nonterminal A]

theorem IsContextFree.mapNT {d : Domino (Symbol T N₁)} (h : d.IsContextFree)
    (f : N₁ → N₂) : (d.map (Cslib.ForMathlib.Symbol.mapNT f)).IsContextFree := by
  obtain ⟨A, hA⟩ := h
  exact ⟨f A, by simp [Domino.map, hA]⟩

/-- A `Domino` whose left-hand side contains a nonterminal cannot rewrite a terminal word. -/
theorem not_rewrites_map_terminal {d : Domino (Symbol T N)}
    (hd : ∃ n : N, Symbol.nonterminal n ∈ d.top) {w : List T} {v : List (Symbol T N)} :
    ¬ d.Rewrites (w.map Symbol.terminal) v := by
  rintro ⟨p, s, hu, -⟩
  obtain ⟨n, hn⟩ := hd
  have hmem : Symbol.nonterminal n ∈ w.map Symbol.terminal := by
    rw [hu]
    simp [hn]
  simp at hmem

end Cslib.PostCorrespondence.Domino

namespace Cslib.ForMathlib.ContextFreeRule

/-- View a Mathlib `ContextFreeRule` as a `Domino` over `Symbol T N`. -/
@[expose] def toDomino (r : ContextFreeRule T N) : Domino (Symbol T N) :=
  ⟨[.nonterminal r.input], r.output⟩

@[simp] theorem toDomino_top (r : ContextFreeRule T N) :
    (toDomino r).top = [.nonterminal r.input] := rfl

@[simp] theorem toDomino_bottom (r : ContextFreeRule T N) :
    (toDomino r).bottom = r.output := rfl

/-- Single-step rewriting by `toDomino r` coincides with `ContextFreeRule.Rewrites`. -/
theorem toDomino_rewrites_iff (r : ContextFreeRule T N) {u v : List (Symbol T N)} :
    (toDomino r).Rewrites u v ↔ r.Rewrites u v := by
  rw [Domino.Rewrites, _root_.ContextFreeRule.rewrites_iff]
  rfl

theorem toDomino_isContextFree (r : ContextFreeRule T N) :
    (toDomino r).IsContextFree :=
  ⟨r.input, rfl⟩

end Cslib.ForMathlib.ContextFreeRule

/-! ### Phrase-structure (Chomsky type-0) grammars -/

namespace Cslib.Language

open Cslib.ForMathlib.Symbol

/-- A phrase-structure (Chomsky type-0) grammar over terminal alphabet `T`, reusing
`Cslib.PostCorrespondence.Domino` for string-rewriting rules. Every left-hand side contains at
least one nonterminal. -/
structure PhraseStructureGrammar (T : Type*) where
  /-- The nonterminal alphabet. -/
  NT : Type
  /-- The start nonterminal. -/
  initial : NT
  /-- The finite set of rewriting rules. -/
  rules : Finset (Domino (Symbol T NT))
  /-- Every rule's left-hand side contains at least one nonterminal. -/
  hasNonterminal : ∀ d ∈ rules, ∃ n : NT, Symbol.nonterminal n ∈ d.top

namespace PhraseStructureGrammar

variable (G : PhraseStructureGrammar T)

/-- One rewriting step of a phrase-structure grammar. -/
@[expose] def Produces : List (Symbol T G.NT) → List (Symbol T G.NT) → Prop :=
  Rewrites (· ∈ G.rules)

/-- Multi-step derivation in a phrase-structure grammar. -/
abbrev Derives : List (Symbol T G.NT) → List (Symbol T G.NT) → Prop :=
  Relation.ReflTransGen G.Produces

/-- The language generated by a phrase-structure grammar. -/
@[expose] def language : _root_.Language T :=
  {w | G.Derives [.nonterminal G.initial] (w.map Symbol.terminal)}

@[simp] theorem mem_language_iff (w : List T) :
    w ∈ G.language ↔ G.Derives [.nonterminal G.initial] (w.map Symbol.terminal) :=
  Iff.rfl

/-- A word of terminals derives only itself in a phrase-structure grammar. -/
theorem derives_map_terminal_iff {w : List T} {v : List (Symbol T G.NT)} :
    G.Derives (w.map Symbol.terminal) v ↔ v = w.map Symbol.terminal := by
  refine ⟨fun h => ?_, fun h => h ▸ .refl⟩
  cases h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head hp _ =>
    obtain ⟨d, hd, hrew⟩ := rewrites_iff_exists_domino.mp hp
    exact (Domino.not_rewrites_map_terminal (G.hasNonterminal d hd) hrew).elim

open Classical in
/-- Rename the terminal alphabet of a phrase-structure grammar along `f : T₁ → T₂`. -/
noncomputable abbrev mapTerminals (f : T₁ → T₂) (G : PhraseStructureGrammar T₁) :
    PhraseStructureGrammar T₂ where
  NT := G.NT
  initial := G.initial
  rules := G.rules.image (Domino.map (mapTerm f))
  hasNonterminal := by
    intro d hd
    obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨n, hn⟩ := G.hasNonterminal d₀ hd₀
    exact ⟨n, List.mem_map.mpr ⟨.nonterminal n, hn, rfl⟩⟩

/-- Injective terminal renaming preserves membership in the generated language. -/
theorem mem_mapTerminals_language_iff {f : T₁ → T₂} (hf : Function.Injective f)
    (G : PhraseStructureGrammar T₁) {w : List T₁} :
    w.map f ∈ (G.mapTerminals f).language ↔ w ∈ G.language := by
  classical
  have hinj := mapTerm_injective (N := G.NT) hf
  constructor
  · intro hder
    have hback : ∀ u v, (G.mapTerminals f).Derives (u.map (mapTerm f)) v →
        ∃ v₀, v = v₀.map (mapTerm f) ∧ G.Derives u v₀ := by
      intro u v h
      induction h with
      | refl => exact ⟨u, rfl, .refl⟩
      | @tail _ _ _ hstep ih =>
        obtain ⟨u₀, rfl, hder₀⟩ := ih
        obtain ⟨d, hd, hrew⟩ := rewrites_iff_exists_domino.mp hstep
        obtain ⟨d₀, hd₀, rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨v₀, hv₀, rfl⟩ := (Domino.rewrites_map_iff hinj).mp hrew
        exact ⟨v₀, rfl, hder₀.tail (rewrites_iff_exists_domino.mpr ⟨d₀, hd₀, hv₀⟩)⟩
    obtain ⟨v₀, hv₀, hder₀⟩ := hback [.nonterminal G.initial] _ hder
    rw [← map_mapTerm_terminal f w] at hv₀
    have hv : w.map Symbol.terminal = v₀ := List.map_injective_iff.mpr hinj hv₀
    rwa [mem_language_iff, hv]
  · intro hder
    have hlift : (G.mapTerminals f).Derives ([.nonterminal G.initial].map (mapTerm f))
        ((w.map Symbol.terminal).map (mapTerm f)) := by
      refine Relation.ReflTransGen.lift (List.map (mapTerm f)) (fun _ _ h => ?_) _ _ hder
      obtain ⟨d, hd, hrew⟩ := rewrites_iff_exists_domino.mp h
      exact rewrites_iff_exists_domino.mpr
        ⟨d.map (mapTerm f), Finset.mem_image_of_mem _ hd, hrew.map (mapTerm f)⟩
    rw [map_mapTerm_terminal] at hlift
    exact hlift

end PhraseStructureGrammar

end Cslib.Language

/-! ### Embeddings of `ContextFreeGrammar` and `GrowingGrammar` -/

namespace Cslib.ForMathlib.ContextFreeGrammar

open Cslib.Language Cslib.ForMathlib.ContextFreeRule

open Classical in
/-- Embed a Mathlib `ContextFreeGrammar` as a `PhraseStructureGrammar`. -/
noncomputable abbrev toPhraseStructureGrammar (g : ContextFreeGrammar T) :
    PhraseStructureGrammar T where
  NT := g.NT
  initial := g.initial
  rules := g.rules.image toDomino
  hasNonterminal := by
    intro d hd
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hd
    exact ⟨r.input, List.mem_singleton_self _⟩

@[simp] theorem toPhraseStructureGrammar_produces_iff (g : ContextFreeGrammar T)
    {u v : List (Symbol T g.NT)} :
    (toPhraseStructureGrammar g).Produces u v ↔ g.Produces u v := by
  classical
  rw [PhraseStructureGrammar.Produces, rewrites_iff_exists_domino,
    _root_.ContextFreeGrammar.Produces]
  constructor
  · rintro ⟨d, hd, hrew⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
    exact ⟨r, hr, (toDomino_rewrites_iff r).mp hrew⟩
  · rintro ⟨r, hr, hrew⟩
    exact ⟨toDomino r, Finset.mem_image_of_mem _ hr, (toDomino_rewrites_iff r).mpr hrew⟩

theorem toPhraseStructureGrammar_derives_iff (g : ContextFreeGrammar T)
    {u v : List (Symbol T g.NT)} :
    (toPhraseStructureGrammar g).Derives u v ↔ g.Derives u v := by
  have h : (toPhraseStructureGrammar g).Produces = g.Produces := by
    funext u v
    exact propext (toPhraseStructureGrammar_produces_iff g)
  simp only [PhraseStructureGrammar.Derives, _root_.ContextFreeGrammar.Derives, h]

/-- The phrase-structure embedding preserves `ContextFreeGrammar.language`. -/
@[simp] theorem toPhraseStructureGrammar_language (g : ContextFreeGrammar T) :
    (toPhraseStructureGrammar g).language = g.language := by
  ext w
  exact toPhraseStructureGrammar_derives_iff g

end Cslib.ForMathlib.ContextFreeGrammar

namespace Cslib.GrowingGrammar

open Cslib.Language

open Classical in
/-- Embed a `Cslib.GrowingGrammar` as a `PhraseStructureGrammar`. -/
noncomputable abbrev toPhraseStructureGrammar (G : GrowingGrammar T) :
    PhraseStructureGrammar T where
  NT := G.NT
  initial := G.initial
  rules := G.rules.toFinset
  hasNonterminal := by
    intro d hd
    exact G.hasNonterminal d (List.mem_toFinset.mp hd)

@[simp] theorem toPhraseStructureGrammar_produces_iff (G : GrowingGrammar T)
    {u v : List (Symbol T G.NT)} :
    G.toPhraseStructureGrammar.Produces u v ↔ G.Produces u v := by
  classical
  simp [PhraseStructureGrammar.Produces, GrowingGrammar.Produces, rewrites_iff_exists_domino]

/-- The phrase-structure embedding preserves `Cslib.GrowingGrammar.language`. -/
@[simp] theorem toPhraseStructureGrammar_language (G : GrowingGrammar T) :
    G.toPhraseStructureGrammar.language = G.language := by
  have h : G.toPhraseStructureGrammar.Produces = G.Produces := by
    funext u v
    exact propext (G.toPhraseStructureGrammar_produces_iff)
  ext w
  change G.toPhraseStructureGrammar.Derives _ _ ↔ _
  simp only [PhraseStructureGrammar.Derives, GrowingGrammar.language, h]
  rfl

end Cslib.GrowingGrammar
