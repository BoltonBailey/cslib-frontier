/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Foundations.Semantics.LTS.Relation
public import CslibFrontier.Computability.Languages.PhraseStructure

/-!
# Labeled derivation steps for grammars with controlled derivations

This module provides the shared foundation for regulated rewriting
[Dassow, Păun, and Salomaa][DassowPaunSalomaa1997] over Chomsky phrase-structure
grammars (`Cslib.Language.PhraseStructureGrammar`, defined in
`CslibFrontier.Computability.Languages.PhraseStructure`) and Mathlib's `ContextFreeGrammar`:

* `Cslib.Language.LabeledGrammar`: a grammar equipped with a finite label alphabet `Label` indexing
  its rules.
* `Cslib.Language.LabeledGrammar.acLTS`: the labeled transition system (`Cslib.LTS`) of single
  derivation steps with appearance-checking set `F : Set G.Label`. A label `ℓ` either rewrites a
  matching occurrence of `(G.rule ℓ).top`, or—when `ℓ ∈ F` and `(G.rule ℓ).top` does not occur as
  an infix of the current sentential form—leaves the word unchanged.
* `Cslib.Language.LabeledGrammar.controlledLanguage`: the terminal language generated along
  control words belonging to an arbitrary control language `C : Language G.Label`.

When the control language is unconstrained (`C = ⊤`) and appearance checking is disabled
(`F = ∅`), multistep transitions in `G.acLTS ∅` reduce via `Cslib.LTS.reflTransGen_unlabelledTr_iff`
to the underlying phrase-structure derivation relation, and for a `ContextFreeGrammar` to Mathlib's
`ContextFreeGrammar.Derives` and `ContextFreeGrammar.language`.

Control regimes that restrict rule sequences (`RegularControl`), context conditions on sentential
forms (`RandomContext`), and parallel rule applications (`Parallel`) are developed in separate
sibling modules.

## Main definitions

* `Cslib.Language.LabeledGrammar`, `Cslib.Language.LabeledGrammar.acLTS`,
  `Cslib.Language.LabeledGrammar.ControlledDerives`,
  `Cslib.Language.LabeledGrammar.controlledLanguage`: labeled derivation steps and controlled
  languages.

## Main results

* `Cslib.Language.LabeledGrammar.controlledDerives_top_empty_iff`,
  `Cslib.Language.LabeledGrammar.controlledLanguage_top_empty`: unconstrained controlled derivation
  without appearance checking coincides with the underlying grammar's derivation and language.
* `Cslib.ForMathlib.ContextFreeGrammar.toLabeledGrammar_controlledLanguage_top_empty`: unconstrained
  labeled derivation of a `ContextFreeGrammar` reproduces `ContextFreeGrammar.language`.

## References

* [J. Dassow and G. Păun, *Regulated Rewriting in Formal Language Theory*][DassowPaun1989]
* [J. Dassow, G. Păun, and A. Salomaa, *Grammars with Controlled Derivations*, Handbook of Formal
  Languages, Vol. 2, Ch. 3, pp. 101–154][DassowPaunSalomaa1997]
-/

public section

open Cslib Cslib.PostCorrespondence

variable {T : Type*}

/-! ### Labeled grammars and labeled derivation LTS -/

namespace Cslib.Language

/-- A phrase-structure grammar with a finite alphabet of rule labels
[Dassow, Păun, and Salomaa][DassowPaunSalomaa1997]. Distinct labels may map to the
same underlying rewrite rule. -/
structure LabeledGrammar (T : Type*) where
  /-- The nonterminal alphabet. -/
  NT : Type
  /-- The start nonterminal. -/
  initial : NT
  /-- The alphabet of rule labels. -/
  Label : Type
  /-- The label alphabet is finite. -/
  finiteLabel : Finite Label
  /-- The rewrite rule attached to each label. -/
  rule : Label → Domino (Symbol T NT)
  /-- Every rule's left-hand side contains at least one nonterminal. -/
  hasNonterminal : ∀ ℓ, ∃ n : NT, Symbol.nonterminal n ∈ (rule ℓ).top

namespace LabeledGrammar

variable (G : LabeledGrammar T)

/-- A labeled grammar is context-free when every labeled rule has a single nonterminal on its
left-hand side. -/
@[expose] def IsContextFree : Prop :=
  ∀ ℓ, (G.rule ℓ).IsContextFree

open Classical in
/-- The underlying unlabeled phrase-structure grammar obtained by forgetting rule labels. -/
noncomputable abbrev toPhraseStructureGrammar : PhraseStructureGrammar T where
  NT := G.NT
  initial := G.initial
  rules := @Finset.image G.Label _ (Classical.decEq _) G.rule
    (@Finset.univ G.Label (@Fintype.ofFinite G.Label G.finiteLabel))
  hasNonterminal := by
    intro d hd
    obtain ⟨ℓ, -, hℓ⟩ :=
      (@Finset.mem_image G.Label _ (Classical.decEq _) G.rule
        (@Finset.univ G.Label (@Fintype.ofFinite G.Label G.finiteLabel)) d).mp hd
    exact hℓ ▸ G.hasNonterminal ℓ

theorem mem_toPhraseStructureGrammar_rules {d : Domino (Symbol T G.NT)} :
    d ∈ G.toPhraseStructureGrammar.rules ↔ ∃ ℓ, G.rule ℓ = d := by
  change d ∈ @Finset.image G.Label _ (Classical.decEq _) G.rule
    (@Finset.univ G.Label (@Fintype.ofFinite G.Label G.finiteLabel)) ↔ _
  rw [@Finset.mem_image G.Label _ (Classical.decEq _) G.rule
    (@Finset.univ G.Label (@Fintype.ofFinite G.Label G.finiteLabel)) d]
  simp only [Finset.mem_univ, true_and]

/-- The labeled transition system of single derivation steps with appearance-checking set
`F : Set G.Label`. A rule labeled `ℓ` either applies normally or, if `ℓ ∈ F` and its left-hand
side does not occur in the current sentential form, is skipped without modifying the word. -/
@[expose] def acLTS (F : Set G.Label) : LTS (List (Symbol T G.NT)) G.Label where
  Tr u ℓ v := (G.rule ℓ).Rewrites u v ∨ (ℓ ∈ F ∧ ¬ (G.rule ℓ).top.IsInfix u ∧ v = u)

/-- Plain labeled derivation steps without appearance checking (`F = ∅`). -/
abbrev lts : LTS (List (Symbol T G.NT)) G.Label :=
  G.acLTS ∅

@[simp] theorem lts_tr_iff (u v : List (Symbol T G.NT)) (ℓ : G.Label) :
    G.lts.Tr u ℓ v ↔ (G.rule ℓ).Rewrites u v := by
  simp [lts, acLTS]

/-- `G.ControlledDerives C F u v` holds when `u` derives `v` along some control word `π ∈ C` using
appearance-checking set `F`. -/
@[expose] def ControlledDerives (C : _root_.Language G.Label) (F : Set G.Label)
    (u v : List (Symbol T G.NT)) : Prop :=
  ∃ π ∈ C, (G.acLTS F).MTr u π v

/-- The language generated by `G` under control language `C` and appearance-checking set `F`. -/
@[expose] def controlledLanguage (C : _root_.Language G.Label) (F : Set G.Label) :
    _root_.Language T :=
  {w | G.ControlledDerives C F [.nonterminal G.initial] (w.map Symbol.terminal)}

@[simp] theorem mem_controlledLanguage_iff (C : _root_.Language G.Label) (F : Set G.Label)
    (w : List T) :
    w ∈ G.controlledLanguage C F ↔
      G.ControlledDerives C F [.nonterminal G.initial] (w.map Symbol.terminal) :=
  Iff.rfl

/-- Enlarging the appearance-checking set preserves multistep transitions. -/
theorem acLTS_mtr_mono {F₁ F₂ : Set G.Label} (hF : F₁ ⊆ F₂) {u v : List (Symbol T G.NT)}
    {π : List G.Label} (h : (G.acLTS F₁).MTr u π v) : (G.acLTS F₂).MTr u π v := by
  induction h with
  | refl => exact .refl
  | stepL htr _ ih =>
    refine .stepL ?_ ih
    rcases htr with hrew | ⟨hmem, hni, rfl⟩
    · exact Or.inl hrew
    · exact Or.inr ⟨hF hmem, hni, rfl⟩

/-- Controlled languages are monotone in both the control language and the appearance-checking
set. -/
theorem controlledLanguage_mono {C₁ C₂ : _root_.Language G.Label} {F₁ F₂ : Set G.Label}
    (hC : C₁ ≤ C₂) (hF : F₁ ⊆ F₂) :
    G.controlledLanguage C₁ F₁ ≤ G.controlledLanguage C₂ F₂ := by
  rintro w ⟨π, hπ, hmtr⟩
  exact ⟨π, hC hπ, G.acLTS_mtr_mono hF hmtr⟩

/-- Forgetting labels from `G.lts` recovers the one-step relation of
`G.toPhraseStructureGrammar`. -/
theorem lts_unlabelledTr_iff (u v : List (Symbol T G.NT)) :
    G.lts.UnlabelledTr u v ↔ G.toPhraseStructureGrammar.Produces u v := by
  rw [LTS.UnlabelledTr, PhraseStructureGrammar.Produces, rewrites_iff_exists_domino]
  constructor
  · rintro ⟨ℓ, htr⟩
    exact ⟨G.rule ℓ, G.mem_toPhraseStructureGrammar_rules.mpr ⟨ℓ, rfl⟩,
      (G.lts_tr_iff u v ℓ).mp htr⟩
  · rintro ⟨d, hd, hrew⟩
    obtain ⟨ℓ, rfl⟩ := G.mem_toPhraseStructureGrammar_rules.mp hd
    exact ⟨ℓ, (G.lts_tr_iff u v ℓ).mpr hrew⟩

/-- Unconstrained controlled derivation (`C = ⊤`, `F = ∅`) coincides with the underlying
phrase-structure derivation relation. -/
theorem controlledDerives_top_empty_iff (u v : List (Symbol T G.NT)) :
    G.ControlledDerives ⊤ ∅ u v ↔ G.toPhraseStructureGrammar.Derives u v := by
  have hrel : G.lts.UnlabelledTr = G.toPhraseStructureGrammar.Produces := by
    funext x y
    exact propext (G.lts_unlabelledTr_iff x y)
  change (∃ π ∈ (⊤ : _root_.Language G.Label), G.lts.MTr u π v) ↔
    Relation.ReflTransGen G.toPhraseStructureGrammar.Produces u v
  rw [← hrel, LTS.reflTransGen_unlabelledTr_iff]
  constructor
  · rintro ⟨π, -, hmtr⟩
    exact ⟨π, hmtr⟩
  · rintro ⟨π, hmtr⟩
    exact ⟨π, trivial, hmtr⟩

/-- Unconstrained control without appearance checking reduces to the underlying phrase-structure
grammar's language. -/
@[simp] theorem controlledLanguage_top_empty :
    G.controlledLanguage ⊤ ∅ = G.toPhraseStructureGrammar.language := by
  ext w
  exact G.controlledDerives_top_empty_iff _ _

end LabeledGrammar

/-- Equip a `PhraseStructureGrammar` with canonical finite rule labels `Fin G.rules.card`. -/
noncomputable abbrev PhraseStructureGrammar.toLabeledGrammar
    (G : PhraseStructureGrammar T) : LabeledGrammar T where
  NT := G.NT
  initial := G.initial
  Label := Fin G.rules.card
  finiteLabel := inferInstance
  rule ℓ := (G.rules.equivFin.symm ℓ).val
  hasNonterminal ℓ := G.hasNonterminal _ (G.rules.equivFin.symm ℓ).property

@[simp] theorem PhraseStructureGrammar.toLabeledGrammar_toPhraseStructureGrammar
    (G : PhraseStructureGrammar T) :
    G.toLabeledGrammar.toPhraseStructureGrammar = G := by
  cases G with
  | mk NT initial rules hasNT =>
    simp only [PhraseStructureGrammar.mk.injEq, heq_eq_eq, true_and]
    ext d
    change d ∈ (PhraseStructureGrammar.mk NT initial rules
      hasNT).toLabeledGrammar.toPhraseStructureGrammar.rules ↔ d ∈ rules
    rw [LabeledGrammar.mem_toPhraseStructureGrammar_rules]
    constructor
    · rintro ⟨ℓ, rfl⟩
      exact (rules.equivFin.symm ℓ).property
    · intro hd
      exact ⟨rules.equivFin ⟨d, hd⟩, by simp⟩

/-- Unconstrained labeled derivation on a `PhraseStructureGrammar` recovers its original
language. -/
@[simp] theorem PhraseStructureGrammar.toLabeledGrammar_controlledLanguage_top_empty
    (G : PhraseStructureGrammar T) :
    G.toLabeledGrammar.controlledLanguage ⊤ ∅ = G.language := by
  rw [LabeledGrammar.controlledLanguage_top_empty,
    G.toLabeledGrammar_toPhraseStructureGrammar]

end Cslib.Language

/-! ### Labeled embedding of `ContextFreeGrammar` -/

namespace Cslib.ForMathlib.ContextFreeGrammar

open Cslib.Language

/-- Equip a Mathlib `ContextFreeGrammar` with canonical finite rule labels `Fin g.rules.card`. -/
noncomputable abbrev toLabeledGrammar (g : ContextFreeGrammar T) : LabeledGrammar T where
  NT := g.NT
  initial := g.initial
  Label := Fin g.rules.card
  finiteLabel := inferInstance
  rule ℓ := Cslib.ForMathlib.ContextFreeRule.toDomino (g.rules.equivFin.symm ℓ).val
  hasNonterminal ℓ := ⟨(g.rules.equivFin.symm ℓ).val.input, List.mem_singleton_self _⟩

theorem toLabeledGrammar_isContextFree (g : ContextFreeGrammar T) :
    (toLabeledGrammar g).IsContextFree :=
  fun ℓ => Cslib.ForMathlib.ContextFreeRule.toDomino_isContextFree (g.rules.equivFin.symm ℓ).val

@[simp] theorem toLabeledGrammar_toPhraseStructureGrammar (g : ContextFreeGrammar T) :
    (toLabeledGrammar g).toPhraseStructureGrammar =
      Cslib.ForMathlib.ContextFreeGrammar.toPhraseStructureGrammar g := by
  classical
  simp only [PhraseStructureGrammar.mk.injEq, heq_eq_eq, true_and]
  ext d
  change d ∈ (toLabeledGrammar g).toPhraseStructureGrammar.rules ↔
    d ∈ (Cslib.ForMathlib.ContextFreeGrammar.toPhraseStructureGrammar g).rules
  rw [LabeledGrammar.mem_toPhraseStructureGrammar_rules, Finset.mem_image]
  constructor
  · rintro ⟨ℓ, rfl⟩
    exact ⟨(g.rules.equivFin.symm ℓ).val, (g.rules.equivFin.symm ℓ).property, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨g.rules.equivFin ⟨r, hr⟩, by simp⟩

/-- Unconstrained labeled derivation on a Mathlib `ContextFreeGrammar` reduces to
`ContextFreeGrammar.language`. -/
@[simp] theorem toLabeledGrammar_controlledLanguage_top_empty (g : ContextFreeGrammar T) :
    (toLabeledGrammar g).controlledLanguage ⊤ ∅ = g.language := by
  rw [LabeledGrammar.controlledLanguage_top_empty,
    toLabeledGrammar_toPhraseStructureGrammar,
    Cslib.ForMathlib.ContextFreeGrammar.toPhraseStructureGrammar_language]

end Cslib.ForMathlib.ContextFreeGrammar
