/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Languages.LanguageHom
public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.DFA
import CslibFrontier.Computability.Languages.ChomskyNormalForm.Conversion
import CslibFrontier.Computability.Languages.RightLinearGrammar
import CslibFrontier.Foundations.Computability.ContextFreeParseTree
import CslibFrontier.Foundations.Data.List.Forall2
import Cslib.Computability.Languages.RegularLanguage

/-!
# Context-free grammar forms

A context-free grammar form `F` is a master context-free grammar generating a family of grammars
and a corresponding grammatical family of languages by substituting its nonterminals and terminals
[Păun and Salomaa, Chapter 12][PaunSalomaa1997]. This module formalizes the two classical
interpretation mechanisms over Mathlib's `ContextFreeGrammar`:

* **Strict (`s`-) interpretations** (`Cslib.GrammarForm.StrictInterpretation`), introduced by
  [Maurer, Salomaa and Wood][MaurerSalomaaWood1980] (see also [Wood][Wood1980]): a disjoint
  finite letter substitution maps each nonterminal of `F` to a finite set of nonterminals of `G`
  and each terminal of `F` to a finite set of single terminals of `G`, with pairwise disjoint
  images across distinct nonterminals and across distinct terminals.
* **General (`g`-) interpretations** (`Cslib.GrammarForm.GeneralInterpretation`), introduced by
  [Cremers and Ginsburg][CremersGinsburg1975]: nonterminals still map to pairwise disjoint finite
  sets of nonterminals, while each terminal of `F` maps to an arbitrary finite set of terminal
  words (which may overlap across terminals and may include the empty word).

The corresponding language families over a target alphabet `T` are `strictLanguageFamily F T`
($\mathcal{L}_s(F)$) and `generalLanguageFamily F T` ($\mathcal{L}_g(F)$). Because Mathlib's
`ContextFreeGrammar T` allows an arbitrary terminal type `T` with finitely many rules whereas
`Language.IsRegular` allows regular languages over infinite alphabets, the exact characterizations
track alphabet finiteness explicitly: over an arbitrary `T`, the canonical right-linear form
`S → a S | ε` generates exactly the regular languages supported on a finite sub-alphabet of `T`,
specializing under `[Finite T]` to the full class of regular languages. Similarly, the `↔`
characterization of `FIN`-complete forms under general interpretation requires `[Nonempty T]` in
the forward direction (over an empty alphabet every language is finite). Over any alphabet `T`
(finite or infinite), the Chomsky normal form grammar forms `S → S S | a | ε` and `S → S S | a`
characterize the context-free languages and (under strict interpretation of `S → S S | a`) the
`ε`-free context-free languages.

This module focuses on context-free grammar forms over Mathlib's `ContextFreeGrammar`; L-forms
(over `0L`, `EOL`, and `ET0L` systems), regulated or phrase-structure grammar forms (over
controlled and phrase-structure grammars), and the characterization of all `REG`-complete forms are
left to follow-up modules.

## Main definitions

* `Cslib.GrammarForm.StrictInterpretation`: strict (`s`-) interpretation of a grammar form via a
  disjoint finite letter substitution.
* `Cslib.GrammarForm.GeneralInterpretation`: general (`g`-) interpretation via a disjoint finite
  nonterminal substitution and a finite word substitution on terminals.
* `Cslib.GrammarForm.strictLanguageFamily`, `Cslib.GrammarForm.generalLanguageFamily`: the
  grammatical families $\mathcal{L}_s(F, T)$ and $\mathcal{L}_g(F, T)$.
* `Cslib.GrammarForm.rightLinearForm`: the canonical right-linear form `S → a S | ε`.
* `Cslib.GrammarForm.singleLetterForm`: the one-rule finite form `S → a`.
* `Cslib.GrammarForm.cnfForm`, `Cslib.GrammarForm.cnfFormPos`: the Chomsky normal form grammar
  forms `S → S S | a | ε` and `S → S S | a`.

## Main results

* `Cslib.GrammarForm.strictLanguageFamily_subset_generalLanguageFamily`,
  `Cslib.GrammarForm.strictLanguageFamily_mono`,
  `Cslib.GrammarForm.generalLanguageFamily_mono`: basic inclusion and monotonicity laws.
* `Cslib.GrammarForm.GeneralInterpretation.language_le_subst`,
  `Cslib.GrammarForm.StrictInterpretation.language_le_letterSubst`: derivation simulation and
  language containment under the witnessing finite `Language.subst`.
* `Cslib.GrammarForm.generalLanguageFamily_eq_finite_iff`: over any nonempty alphabet, a grammar
  form generates exactly the finite languages under `g`-interpretation iff its own language is
  finite and contains a nonempty word [Cremers and Ginsburg][CremersGinsburg1975].
* `Cslib.GrammarForm.strictLanguageFamily_singleLetterForm_ssubset_generalLanguageFamily`:
  strict separation $\mathcal{L}_s(S \to a) \subsetneq \mathcal{L}_g(S \to a) = \mathrm{FIN}$.
* `Cslib.GrammarForm.strictLanguageFamily_rightLinearForm`,
  `Cslib.GrammarForm.generalLanguageFamily_rightLinearForm`: over any finite alphabet, both the
  strict and general families of the canonical right-linear form `S → a S | ε` equal the regular
  languages [Maurer, Salomaa and Wood][MaurerSalomaaWood1980].
* `Cslib.GrammarForm.strictLanguageFamily_cnfForm`,
  `Cslib.GrammarForm.generalLanguageFamily_cnfForm`,
  `Cslib.GrammarForm.generalLanguageFamily_cnfFormPos`,
  `Cslib.GrammarForm.strictLanguageFamily_cnfFormPos`: context-free completeness of the canonical
  Chomsky normal form grammar forms `cnfForm` and `cnfFormPos`.

## References

* [A. B. Cremers and S. Ginsburg, *Context-Free Grammar Forms*][CremersGinsburg1975]
* [H. A. Maurer, A. Salomaa and D. Wood, *Context-Free Grammar Forms with Strict
  Interpretations*][MaurerSalomaaWood1980]
* [G. Păun and A. Salomaa, *Families Generated by Grammars and L Systems*][PaunSalomaa1997]
* [D. Wood, *Grammar and L Forms: An Introduction*][Wood1980]
-/

public section

namespace Cslib.GrammarForm

open Function

/-! ### Strict and general interpretations -/

/-- Single-symbol matching under a strict interpretation: nonterminals map to nonterminals in
`ntSub` and terminals map to single terminals in `termSub`. -/
def SymbolStrictMatch {T_F T N_F N : Type*}
    (ntSub : N_F → Finset N) (termSub : T_F → Finset T) :
    Symbol T_F N_F → Symbol T N → Prop
  | .nonterminal A, .nonterminal A' => A' ∈ ntSub A
  | .terminal a, .terminal a' => a' ∈ termSub a
  | _, _ => False

@[simp] theorem symbolStrictMatch_nonterminal_nonterminal {T_F T N_F N : Type*}
    {ntSub : N_F → Finset N} {termSub : T_F → Finset T} {A : N_F} {A' : N} :
    SymbolStrictMatch ntSub termSub (.nonterminal A) (.nonterminal A') ↔ A' ∈ ntSub A := Iff.rfl

@[simp] theorem symbolStrictMatch_terminal_terminal {T_F T N_F N : Type*}
    {ntSub : N_F → Finset N} {termSub : T_F → Finset T} {a : T_F} {a' : T} :
    SymbolStrictMatch ntSub termSub (.terminal a) (.terminal a') ↔ a' ∈ termSub a := Iff.rfl

@[simp] theorem symbolStrictMatch_nonterminal_terminal {T_F T N_F N : Type*}
    {ntSub : N_F → Finset N} {termSub : T_F → Finset T} {A : N_F} {a' : T} :
    SymbolStrictMatch ntSub termSub (.nonterminal A) (.terminal a') ↔ False := Iff.rfl

@[simp] theorem symbolStrictMatch_terminal_nonterminal {T_F T N_F N : Type*}
    {ntSub : N_F → Finset N} {termSub : T_F → Finset T} {a : T_F} {A' : N} :
    SymbolStrictMatch ntSub termSub (.terminal a) (.nonterminal A') ↔ False := Iff.rfl

/-- A strict (`s`-) interpretation of a context-free grammar form `F` by a grammar `G` via a
disjoint finite letter substitution `(ntSub, termSub)`
[Maurer, Salomaa and Wood][MaurerSalomaaWood1980]. -/
structure StrictInterpretation {T T_F : Type*}
    (G : ContextFreeGrammar T) (F : ContextFreeGrammar T_F) where
  /-- Disjoint finite nonterminal substitution. -/
  ntSub : F.NT → Finset G.NT
  /-- Disjoint finite letter substitution on terminals. -/
  termSub : T_F → Finset T
  /-- Distinct nonterminals of `F` have disjoint images. -/
  nt_disjoint : Pairwise (Disjoint on ntSub)
  /-- Distinct terminals of `F` have disjoint images. -/
  term_disjoint : Pairwise (Disjoint on termSub)
  /-- The initial nonterminal of `G` interprets the initial nonterminal of `F`. -/
  initial_mem : G.initial ∈ ntSub F.initial
  /-- Every rule of `G` is obtained from some rule of `F` by applying `(ntSub, termSub)`. -/
  rules_mem : ∀ r ∈ G.rules, ∃ r₀ ∈ F.rules,
    r.input ∈ ntSub r₀.input ∧ List.Forall₂ (SymbolStrictMatch ntSub termSub) r₀.output r.output

/-- Single-symbol matching under a general interpretation: a nonterminal maps to a singleton
nonterminal word and a terminal maps to a finite terminal word. -/
def SymbolGeneralMatch {T_F T N_F N : Type*}
    (ntSub : N_F → Finset N) (termSub : T_F → Finset (List T)) :
    Symbol T_F N_F → List (Symbol T N) → Prop
  | .nonterminal A, piece => ∃ A' ∈ ntSub A, piece = [.nonterminal A']
  | .terminal a, piece => ∃ w ∈ termSub a, piece = w.map .terminal

@[simp] theorem symbolGeneralMatch_nonterminal {T_F T N_F N : Type*}
    {ntSub : N_F → Finset N} {termSub : T_F → Finset (List T)} {A : N_F}
    {piece : List (Symbol T N)} :
    SymbolGeneralMatch ntSub termSub (.nonterminal A) piece ↔
      ∃ A' ∈ ntSub A, piece = [.nonterminal A'] := Iff.rfl

@[simp] theorem symbolGeneralMatch_terminal {T_F T N_F N : Type*}
    {ntSub : N_F → Finset N} {termSub : T_F → Finset (List T)} {a : T_F}
    {piece : List (Symbol T N)} :
    SymbolGeneralMatch ntSub termSub (.terminal a) piece ↔
      ∃ w ∈ termSub a, piece = w.map .terminal := Iff.rfl

/-- Sentential-form matching under a general interpretation: each symbol of `u₀` expands to a
matching piece whose concatenation equals `u`. -/
def GeneralOutputMatch {T_F T N_F N : Type*}
    (ntSub : N_F → Finset N) (termSub : T_F → Finset (List T))
    (u₀ : List (Symbol T_F N_F)) (u : List (Symbol T N)) : Prop :=
  ∃ parts : List (List (Symbol T N)),
    List.Forall₂ (SymbolGeneralMatch ntSub termSub) u₀ parts ∧ u = parts.flatten

theorem generalOutputMatch_iff {T_F T N_F N : Type*}
    {ntSub : N_F → Finset N} {termSub : T_F → Finset (List T)}
    {u₀ : List (Symbol T_F N_F)} {u : List (Symbol T N)} :
    GeneralOutputMatch ntSub termSub u₀ u ↔
      ∃ parts : List (List (Symbol T N)),
        List.Forall₂ (SymbolGeneralMatch ntSub termSub) u₀ parts ∧ u = parts.flatten := Iff.rfl

/-- A general (`g`-) interpretation of a context-free grammar form `F` by a grammar `G`:
nonterminals map to pairwise disjoint finite sets of nonterminals, and terminals map to finite
sets of terminal words [Cremers and Ginsburg][CremersGinsburg1975]. -/
structure GeneralInterpretation {T T_F : Type*}
    (G : ContextFreeGrammar T) (F : ContextFreeGrammar T_F) where
  /-- Disjoint finite nonterminal substitution. -/
  ntSub : F.NT → Finset G.NT
  /-- Finite word substitution on terminals. -/
  termSub : T_F → Finset (List T)
  /-- Distinct nonterminals of `F` have disjoint images. -/
  nt_disjoint : Pairwise (Disjoint on ntSub)
  /-- The initial nonterminal of `G` interprets the initial nonterminal of `F`. -/
  initial_mem : G.initial ∈ ntSub F.initial
  /-- Every rule of `G` is obtained from some rule of `F` by applying `(ntSub, termSub)`. -/
  rules_mem : ∀ r ∈ G.rules, ∃ r₀ ∈ F.rules,
    r.input ∈ ntSub r₀.input ∧ GeneralOutputMatch ntSub termSub r₀.output r.output

/-- Image of a language under a finite letter substitution `termSub : T_F → Finset T`, expressed
via `Language.subst` sending each letter `a` to the singleton-word language
`{[b] | b ∈ termSub a}`. -/
def letterSubstLanguage {T_F T : Type*} (termSub : T_F → Finset T) (L : Language T_F) :
    Language T :=
  Language.subst (fun a => ((fun b => [b]) '' (termSub a : Set T) : Language T)) L

theorem letterSubstLanguage_eq_subst {T_F T : Type*}
    (termSub : T_F → Finset T) (L : Language T_F) :
    letterSubstLanguage termSub L =
      Language.subst (fun a => ((fun b => [b]) '' (termSub a : Set T) : Language T)) L := by
  rfl

@[simp] theorem mem_letterSubstLanguage_iff {T_F T : Type*}
    {termSub : T_F → Finset T} {L : Language T_F} {w : List T} :
    w ∈ letterSubstLanguage termSub L ↔
      ∃ w₀ ∈ L, List.Forall₂ (fun a a' => a' ∈ termSub a) w₀ w := by
  let τ : T_F → Language T := fun a => (fun b => [b]) '' (termSub a : Set T)
  change w ∈ Language.subst τ L ↔ _
  rw [Language.mem_subst]
  refine exists_congr fun w₀ => and_congr_right fun hw₀ => ?_
  clear hw₀
  rw [Language.mem_substWord_iff]
  constructor
  · rintro ⟨parts, hparts, rfl⟩
    induction hparts with
    | nil => exact .nil
    | cons h _ ih =>
      obtain ⟨b, hb, rfl⟩ := h
      exact .cons hb ih
  · intro hrel
    refine ⟨w.map (fun b => [b]), ?_, by simp [← List.flatMap_def]⟩
    rw [List.forall₂_map_right_iff]
    exact hrel.imp fun _ b hb => ⟨b, hb, rfl⟩

/-- The grammatical family $\mathcal{L}_s(F, T)$ of languages over `T` generated by strict
interpretations of the grammar form `F`. -/
def strictLanguageFamily {T_F : Type*} (F : ContextFreeGrammar T_F) (T : Type*) :
    Set (Language T) :=
  {L | ∃ G : ContextFreeGrammar T, Nonempty (StrictInterpretation G F) ∧ G.language = L}

@[simp] theorem mem_strictLanguageFamily_iff {T_F T : Type*}
    {F : ContextFreeGrammar T_F} {L : Language T} :
    L ∈ strictLanguageFamily F T ↔
      ∃ G : ContextFreeGrammar T, Nonempty (StrictInterpretation G F) ∧ G.language = L := Iff.rfl

/-- The grammatical family $\mathcal{L}_g(F, T)$ of languages over `T` generated by general
interpretations of the grammar form `F`. -/
def generalLanguageFamily {T_F : Type*} (F : ContextFreeGrammar T_F) (T : Type*) :
    Set (Language T) :=
  {L | ∃ G : ContextFreeGrammar T, Nonempty (GeneralInterpretation G F) ∧ G.language = L}

@[simp] theorem mem_generalLanguageFamily_iff {T_F T : Type*}
    {F : ContextFreeGrammar T_F} {L : Language T} :
    L ∈ generalLanguageFamily F T ↔
      ∃ G : ContextFreeGrammar T, Nonempty (GeneralInterpretation G F) ∧ G.language = L := Iff.rfl

/-! ### Preorder laws and family inclusions -/

private theorem pairwise_disjoint_biUnion {α β γ : Type*} [DecidableEq γ]
    {f : β → Finset γ} {g : α → Finset β}
    (hf : Pairwise (Disjoint on f)) (hg : Pairwise (Disjoint on g)) :
    Pairwise (Disjoint on fun a => (g a).biUnion f) := by
  intro a₁ a₂ hne
  dsimp only [onFun]
  rw [Finset.disjoint_left]
  intro c hc₁ hc₂
  obtain ⟨b₁, hb₁, hcb₁⟩ := Finset.mem_biUnion.mp hc₁
  obtain ⟨b₂, hb₂, hcb₂⟩ := Finset.mem_biUnion.mp hc₂
  have hb : b₁ = b₂ := by
    by_contra h
    exact Finset.disjoint_left.mp (hf h) hcb₁ hcb₂
  exact Finset.disjoint_left.mp (hg hne) hb₁ (hb ▸ hb₂)

/-- Every grammar is a strict interpretation of itself. -/
def StrictInterpretation.refl {T : Type*} (G : ContextFreeGrammar T) :
    StrictInterpretation G G where
  ntSub A := {A}
  termSub a := {a}
  nt_disjoint _ _ h := by simpa only [onFun, Finset.disjoint_singleton] using h
  term_disjoint _ _ h := by simpa only [onFun, Finset.disjoint_singleton] using h
  initial_mem := Finset.mem_singleton_self _
  rules_mem r hr := ⟨r, hr, Finset.mem_singleton_self _, List.forall₂_same.mpr fun s _ => by
    cases s with
    | terminal _ => exact Finset.mem_singleton_self _
    | nonterminal _ => exact Finset.mem_singleton_self _⟩

@[simp] theorem StrictInterpretation.refl_ntSub {T : Type*} (G : ContextFreeGrammar T) (A : G.NT) :
    (StrictInterpretation.refl G).ntSub A = {A} := by rfl

@[simp] theorem StrictInterpretation.refl_termSub {T : Type*} (G : ContextFreeGrammar T) (a : T) :
    (StrictInterpretation.refl G).termSub a = {a} := by rfl

open Classical in
/-- Strict interpretations compose transitively. -/
noncomputable def StrictInterpretation.trans {T₁ T₂ T₃ : Type*}
    {G₁ : ContextFreeGrammar T₁} {G₂ : ContextFreeGrammar T₂} {G₃ : ContextFreeGrammar T₃}
    (μ₁ : StrictInterpretation G₁ G₂) (μ₂ : StrictInterpretation G₂ G₃) :
    StrictInterpretation G₁ G₃ where
  ntSub A := (μ₂.ntSub A).biUnion μ₁.ntSub
  termSub a := (μ₂.termSub a).biUnion μ₁.termSub
  nt_disjoint := pairwise_disjoint_biUnion μ₁.nt_disjoint μ₂.nt_disjoint
  term_disjoint := pairwise_disjoint_biUnion μ₁.term_disjoint μ₂.term_disjoint
  initial_mem := Finset.mem_biUnion.mpr ⟨G₂.initial, μ₂.initial_mem, μ₁.initial_mem⟩
  rules_mem r₁ hr₁ := by
    obtain ⟨r₂, hr₂, hin₁, hout₁⟩ := μ₁.rules_mem r₁ hr₁
    obtain ⟨r₃, hr₃, hin₂, hout₂⟩ := μ₂.rules_mem r₂ hr₂
    have : Trans (SymbolStrictMatch μ₂.ntSub μ₂.termSub)
        (SymbolStrictMatch μ₁.ntSub μ₁.termSub)
        (SymbolStrictMatch (fun A => (μ₂.ntSub A).biUnion μ₁.ntSub)
          (fun a => (μ₂.termSub a).biUnion μ₁.termSub)) := ⟨fun {s₃ s₂ s₁} h₂ h₁ => by
      cases s₃ <;> cases s₂ <;> cases s₁ <;>
        simp_all only [symbolStrictMatch_nonterminal_nonterminal,
          symbolStrictMatch_terminal_terminal, symbolStrictMatch_nonterminal_terminal,
          symbolStrictMatch_terminal_nonterminal, Finset.mem_biUnion]
      · exact ⟨_, h₂, h₁⟩
      · exact ⟨_, h₂, h₁⟩⟩
    exact ⟨r₃, hr₃, Finset.mem_biUnion.mpr ⟨r₂.input, hin₂, hin₁⟩, hout₂.trans hout₁⟩

@[simp] theorem StrictInterpretation.mem_trans_ntSub {T₁ T₂ T₃ : Type*}
    {G₁ : ContextFreeGrammar T₁} {G₂ : ContextFreeGrammar T₂} {G₃ : ContextFreeGrammar T₃}
    (μ₁ : StrictInterpretation G₁ G₂) (μ₂ : StrictInterpretation G₂ G₃)
    {A : G₃.NT} {A' : G₁.NT} :
    A' ∈ (μ₁.trans μ₂).ntSub A ↔ ∃ B ∈ μ₂.ntSub A, A' ∈ μ₁.ntSub B := by
  classical
  exact Finset.mem_biUnion

@[simp] theorem StrictInterpretation.mem_trans_termSub {T₁ T₂ T₃ : Type*}
    {G₁ : ContextFreeGrammar T₁} {G₂ : ContextFreeGrammar T₂} {G₃ : ContextFreeGrammar T₃}
    (μ₁ : StrictInterpretation G₁ G₂) (μ₂ : StrictInterpretation G₂ G₃)
    {a : T₃} {a' : T₁} :
    a' ∈ (μ₁.trans μ₂).termSub a ↔ ∃ b ∈ μ₂.termSub a, a' ∈ μ₁.termSub b := by
  classical
  exact Finset.mem_biUnion

/-- Every strict interpretation induces a general interpretation by viewing each terminal letter as
a one-letter word. -/
def StrictInterpretation.toGeneral {T T_F : Type*}
    {G : ContextFreeGrammar T} {F : ContextFreeGrammar T_F}
    (μ : StrictInterpretation G F) : GeneralInterpretation G F where
  ntSub := μ.ntSub
  termSub a := (μ.termSub a).map ⟨fun t => [t], fun _ _ h => List.singleton_inj.mp h⟩
  nt_disjoint := μ.nt_disjoint
  initial_mem := μ.initial_mem
  rules_mem r hr := by
    obtain ⟨r₀, hr₀, hin, hout⟩ := μ.rules_mem r hr
    refine ⟨r₀, hr₀, hin, r.output.map (fun s => [s]), ?_, by simp [← List.flatMap_def]⟩
    rw [List.forall₂_map_right_iff]
    refine hout.imp fun s₀ s hs => ?_
    cases s₀ with
    | nonterminal A =>
      cases s with
      | nonterminal A' => exact ⟨A', hs, rfl⟩
      | terminal _ => exact hs.elim
    | terminal a =>
      cases s with
      | nonterminal _ => exact hs.elim
      | terminal a' => exact ⟨[a'], Finset.mem_map.mpr ⟨a', hs, rfl⟩, rfl⟩

@[simp] theorem StrictInterpretation.toGeneral_ntSub {T T_F : Type*}
    {G : ContextFreeGrammar T} {F : ContextFreeGrammar T_F}
    (μ : StrictInterpretation G F) : μ.toGeneral.ntSub = μ.ntSub := by rfl

@[simp] theorem StrictInterpretation.mem_toGeneral_termSub {T T_F : Type*}
    {G : ContextFreeGrammar T} {F : ContextFreeGrammar T_F}
    (μ : StrictInterpretation G F) {a : T_F} {w : List T} :
    w ∈ μ.toGeneral.termSub a ↔ ∃ a' ∈ μ.termSub a, [a'] = w := by
  exact Finset.mem_map

/-- Every grammar is a general interpretation of itself. -/
def GeneralInterpretation.refl {T : Type*} (G : ContextFreeGrammar T) :
    GeneralInterpretation G G :=
  (StrictInterpretation.refl G).toGeneral

@[simp] theorem GeneralInterpretation.refl_ntSub {T : Type*} (G : ContextFreeGrammar T) (A : G.NT) :
    (GeneralInterpretation.refl G).ntSub A = {A} := by rfl

@[simp] theorem GeneralInterpretation.refl_termSub {T : Type*} (G : ContextFreeGrammar T) (a : T) :
    (GeneralInterpretation.refl G).termSub a = {[a]} := by
  ext w
  simp [GeneralInterpretation.refl, eq_comm]

private theorem generalOutputMatch_nil {T_F T N_F N : Type*}
    {ntSub : N_F → Finset N} {termSub : T_F → Finset (List T)} :
    GeneralOutputMatch ntSub termSub [] [] :=
  ⟨[], .nil, rfl⟩

private theorem generalOutputMatch_append {T_F T N_F N : Type*}
    {ntSub : N_F → Finset N} {termSub : T_F → Finset (List T)}
    {u₀ v₀ : List (Symbol T_F N_F)} {u v : List (Symbol T N)}
    (hu : GeneralOutputMatch ntSub termSub u₀ u) (hv : GeneralOutputMatch ntSub termSub v₀ v) :
    GeneralOutputMatch ntSub termSub (u₀ ++ v₀) (u ++ v) := by
  obtain ⟨pu, hpu, rfl⟩ := hu
  obtain ⟨pv, hpv, rfl⟩ := hv
  exact ⟨pu ++ pv, List.rel_append hpu hpv, by simp⟩

private theorem generalOutputMatch_singleton_nonterminal {T_F T N_F N : Type*}
    {ntSub : N_F → Finset N} {termSub : T_F → Finset (List T)}
    {A : N_F} {A' : N} (h : A' ∈ ntSub A) :
    GeneralOutputMatch ntSub termSub [.nonterminal A] [.nonterminal A'] :=
  ⟨[[.nonterminal A']], .cons ⟨A', h, rfl⟩ .nil, by simp⟩

private theorem generalOutputMatch_singleton_terminal {T_F T N_F N : Type*}
    {ntSub : N_F → Finset N} {termSub : T_F → Finset (List T)}
    {a : T_F} {w : List T} (h : w ∈ termSub a) :
    GeneralOutputMatch ntSub termSub [.terminal a] (w.map .terminal) :=
  ⟨[w.map .terminal], .cons ⟨w, h, rfl⟩ .nil, by simp⟩

private theorem generalOutputMatch_map_terminal_iff {T_F T N_F N : Type*}
    {ntSub : N_F → Finset N} {termSub : T_F → Finset (List T)}
    {u₀ : List (Symbol T_F N_F)} {w : List T} :
    GeneralOutputMatch ntSub termSub u₀ (w.map .terminal) ↔
      ∃ w₀ : List T_F, u₀ = w₀.map .terminal ∧
        ∃ parts : List (List T), List.Forall₂ (fun a p => p ∈ termSub a) w₀ parts ∧
          w = parts.flatten := by
  constructor
  · rintro ⟨parts, hparts, hw⟩
    induction hparts generalizing w with
    | nil => exact ⟨[], rfl, [], .nil, List.map_eq_nil_iff.mp hw⟩
    | @cons s₀ piece u₀' parts' hs hrest ih =>
      cases s₀ with
      | nonterminal A =>
        obtain ⟨A', -, rfl⟩ := hs
        have hmem : Symbol.nonterminal A' ∈ w.map (Symbol.terminal (N := N)) := by
          rw [hw]
          simp
        simp at hmem
      | terminal a =>
        obtain ⟨p, hp, rfl⟩ := hs
        rw [List.flatten_cons] at hw
        obtain ⟨w₁, w₂, hw_eq, hw₁, hw₂⟩ := List.map_eq_append_iff.mp hw
        have hp_eq : w₁ = p := List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj) hw₁
        obtain ⟨w₀', rfl, tparts, htparts, rfl⟩ := ih hw₂
        exact ⟨a :: w₀', rfl, p :: tparts, .cons hp htparts, by simp [hw_eq, hp_eq]⟩
  · rintro ⟨w₀, rfl, tparts, htparts, rfl⟩
    refine ⟨tparts.map (List.map .terminal), ?_, ?_⟩
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact htparts.imp fun a p hp => ⟨p, hp, rfl⟩
    · simp [List.map_flatten]

open Classical in
private theorem generalOutputMatch_trans {T₁ T₂ T₃ N₁ N₂ N₃ : Type*}
    {nt₁ : N₂ → Finset N₁} {term₁ : T₂ → Finset (List T₁)}
    {nt₂ : N₃ → Finset N₂} {term₂ : T₃ → Finset (List T₂)}
    {u₃ : List (Symbol T₃ N₃)} {u₂ : List (Symbol T₂ N₂)} {u₁ : List (Symbol T₁ N₁)}
    (h₂ : GeneralOutputMatch nt₂ term₂ u₃ u₂) (h₁ : GeneralOutputMatch nt₁ term₁ u₂ u₁) :
    GeneralOutputMatch (fun A => (nt₂ A).biUnion nt₁)
      (fun a => (term₂ a).biUnion fun w₂ =>
        (Language.substWord_finite (fun b => (term₁ b).finite_toSet) w₂).toFinset) u₃ u₁ := by
  obtain ⟨parts, hparts, rfl⟩ := h₂
  induction hparts generalizing u₁ with
  | nil =>
    obtain ⟨p₁, hp₁, rfl⟩ := h₁
    cases hp₁
    exact generalOutputMatch_nil
  | @cons s₃ piece u₃' parts' hs hrest ih =>
    rw [List.flatten_cons] at h₁
    obtain ⟨p₁, hp₁, rfl⟩ := h₁
    obtain ⟨q₁, q₂, rfl, -, hq₁, hq₂⟩ := hp₁.flip.split_right
    rw [List.flatten_append, ← List.singleton_append]
    refine generalOutputMatch_append ?_ (ih ⟨q₂, hq₂.flip, rfl⟩)
    cases s₃ with
    | nonterminal A₃ =>
      obtain ⟨A₂, hA₂, rfl⟩ := hs
      cases hq₁.flip with
      | cons hA₁ hnil =>
        cases hnil
        obtain ⟨A₁, hA₁', rfl⟩ := hA₁
        exact generalOutputMatch_singleton_nonterminal (Finset.mem_biUnion.mpr ⟨A₂, hA₂, hA₁'⟩)
    | terminal a₃ =>
      obtain ⟨w₂, hw₂, rfl⟩ := hs
      have hterm : ∀ {l : List T₂} {ps : List (List (Symbol T₁ N₁))},
          List.Forall₂ (SymbolGeneralMatch nt₁ term₁) (l.map .terminal) ps →
          ∃ tparts : List (List T₁),
            List.Forall₂ (fun b p => p ∈ term₁ b) l tparts ∧
              ps.flatten = tparts.flatten.map .terminal := by
        intro l ps hps
        induction l generalizing ps with
        | nil =>
          cases hps
          exact ⟨[], .nil, rfl⟩
        | cons b l' ihl =>
          cases hps with
          | cons hb hps' =>
            obtain ⟨u, hu, rfl⟩ := hb
            obtain ⟨tparts, htparts, hflat⟩ := ihl hps'
            exact ⟨u :: tparts, .cons hu htparts, by simp [hflat]⟩
      obtain ⟨tparts, htparts, hflat⟩ := hterm hq₁.flip
      rw [hflat]
      refine generalOutputMatch_singleton_terminal (Finset.mem_biUnion.mpr ⟨w₂, hw₂, ?_⟩)
      exact (Set.Finite.mem_toFinset _).mpr (Language.mem_substWord_iff.mpr ⟨tparts, htparts, rfl⟩)

open Classical in
/-- General interpretations compose transitively. -/
noncomputable def GeneralInterpretation.trans {T₁ T₂ T₃ : Type*}
    {G₁ : ContextFreeGrammar T₁} {G₂ : ContextFreeGrammar T₂} {G₃ : ContextFreeGrammar T₃}
    (μ₁ : GeneralInterpretation G₁ G₂) (μ₂ : GeneralInterpretation G₂ G₃) :
    GeneralInterpretation G₁ G₃ where
  ntSub A := (μ₂.ntSub A).biUnion μ₁.ntSub
  termSub a := (μ₂.termSub a).biUnion fun w₂ =>
    (Language.substWord_finite (fun b => (μ₁.termSub b).finite_toSet) w₂).toFinset
  nt_disjoint := pairwise_disjoint_biUnion μ₁.nt_disjoint μ₂.nt_disjoint
  initial_mem := Finset.mem_biUnion.mpr ⟨G₂.initial, μ₂.initial_mem, μ₁.initial_mem⟩
  rules_mem r₁ hr₁ := by
    obtain ⟨r₂, hr₂, hin₁, hout₁⟩ := μ₁.rules_mem r₁ hr₁
    obtain ⟨r₃, hr₃, hin₂, hout₂⟩ := μ₂.rules_mem r₂ hr₂
    exact ⟨r₃, hr₃, Finset.mem_biUnion.mpr ⟨r₂.input, hin₂, hin₁⟩,
      generalOutputMatch_trans hout₂ hout₁⟩

@[simp] theorem GeneralInterpretation.mem_trans_ntSub {T₁ T₂ T₃ : Type*}
    {G₁ : ContextFreeGrammar T₁} {G₂ : ContextFreeGrammar T₂} {G₃ : ContextFreeGrammar T₃}
    (μ₁ : GeneralInterpretation G₁ G₂) (μ₂ : GeneralInterpretation G₂ G₃)
    {A : G₃.NT} {A' : G₁.NT} :
    A' ∈ (μ₁.trans μ₂).ntSub A ↔ ∃ B ∈ μ₂.ntSub A, A' ∈ μ₁.ntSub B := by
  classical
  exact Finset.mem_biUnion

@[simp] theorem GeneralInterpretation.mem_trans_termSub {T₁ T₂ T₃ : Type*}
    {G₁ : ContextFreeGrammar T₁} {G₂ : ContextFreeGrammar T₂} {G₃ : ContextFreeGrammar T₃}
    (μ₁ : GeneralInterpretation G₁ G₂) (μ₂ : GeneralInterpretation G₂ G₃)
    {a : T₃} {w : List T₁} :
    w ∈ (μ₁.trans μ₂).termSub a ↔
      w ∈ Language.subst (fun b => (μ₁.termSub b : Set (List T₁)))
        (μ₂.termSub a : Set (List T₂)) := by
  classical
  let τ : T₂ → Language T₁ := fun b => (μ₁.termSub b : Set (List T₁))
  let L₂ : Language T₂ := (μ₂.termSub a : Set (List T₂))
  change w ∈ (μ₁.trans μ₂).termSub a ↔ w ∈ Language.subst τ L₂
  rw [Language.mem_subst]
  simp only [GeneralInterpretation.trans, Finset.mem_biUnion]
  exact exists_congr fun _ => and_congr_right fun _ => Set.Finite.mem_toFinset _

/-- The strict grammatical family is always included in the general grammatical family. -/
theorem strictLanguageFamily_subset_generalLanguageFamily {T_F T : Type*}
    (F : ContextFreeGrammar T_F) :
    strictLanguageFamily F T ⊆ generalLanguageFamily F T := by
  rintro L ⟨G, ⟨μ⟩, rfl⟩
  exact ⟨G, ⟨μ.toGeneral⟩, rfl⟩

/-- Monotonicity of strict grammatical families under strict interpretation. -/
theorem strictLanguageFamily_mono {T₁ T₂ T : Type*}
    {F₁ : ContextFreeGrammar T₁} {F₂ : ContextFreeGrammar T₂}
    (h : Nonempty (StrictInterpretation F₁ F₂)) :
    strictLanguageFamily F₁ T ⊆ strictLanguageFamily F₂ T := by
  obtain ⟨μ⟩ := h
  rintro L ⟨G, ⟨ν⟩, rfl⟩
  exact ⟨G, ⟨ν.trans μ⟩, rfl⟩

/-- Monotonicity of general grammatical families under general interpretation. -/
theorem generalLanguageFamily_mono {T₁ T₂ T : Type*}
    {F₁ : ContextFreeGrammar T₁} {F₂ : ContextFreeGrammar T₂}
    (h : Nonempty (GeneralInterpretation F₁ F₂)) :
    generalLanguageFamily F₁ T ⊆ generalLanguageFamily F₂ T := by
  obtain ⟨μ⟩ := h
  rintro L ⟨G, ⟨ν⟩, rfl⟩
  exact ⟨G, ⟨ν.trans μ⟩, rfl⟩

/-- Every language in the general grammatical family of a context-free grammar form is
context-free. -/
theorem generalLanguageFamily_subset_isContextFree {T_F T : Type*}
    (F : ContextFreeGrammar T_F) :
    generalLanguageFamily F T ⊆ {L : Language T | L.IsContextFree} := by
  rintro L ⟨G, -, rfl⟩
  exact ⟨G, rfl⟩

/-! ### Derivation simulation and substitution containment -/

private theorem generalOutputMatch_split_nonterminal {T_F T N_F N : Type*}
    {ntSub : N_F → Finset N} {termSub : T_F → Finset (List T)}
    {u₀ : List (Symbol T_F N_F)} {p q : List (Symbol T N)} {B' : N}
    (h : GeneralOutputMatch ntSub termSub u₀ (p ++ [.nonterminal B'] ++ q)) :
    ∃ p₀ A₀ q₀, u₀ = p₀ ++ [.nonterminal A₀] ++ q₀ ∧ B' ∈ ntSub A₀ ∧
      GeneralOutputMatch ntSub termSub p₀ p ∧ GeneralOutputMatch ntSub termSub q₀ q := by
  obtain ⟨parts, hparts, hflat⟩ := h
  induction hparts generalizing p with
  | nil => simp at hflat
  | @cons s₀ piece u₀' parts' hs hrest ih =>
    rw [List.flatten_cons] at hflat
    cases s₀ with
    | nonterminal A₀ =>
      obtain ⟨A', hA', rfl⟩ := hs
      cases p with
      | nil =>
        simp only [List.nil_append, List.singleton_append, List.cons.injEq,
          Symbol.nonterminal.injEq] at hflat
        obtain ⟨rfl, rfl⟩ := hflat
        exact ⟨[], A₀, u₀', rfl, hA', generalOutputMatch_nil, ⟨parts', hrest, rfl⟩⟩
      | cons x p' =>
        simp only [List.cons_append, List.cons.injEq] at hflat
        obtain ⟨rfl, hflat'⟩ := hflat
        obtain ⟨p₀, A₁, q₀, rfl, hB', hp₀, hq₀⟩ := ih hflat'
        exact ⟨.nonterminal A₀ :: p₀, A₁, q₀, rfl, hB',
          generalOutputMatch_append (generalOutputMatch_singleton_nonterminal hA') hp₀, hq₀⟩
    | terminal a₀ =>
      obtain ⟨w, hw, rfl⟩ := hs
      rw [List.append_assoc, List.append_eq_append_iff] at hflat
      rcases hflat with ⟨_ | ⟨x, c⟩, hp_eq, hc⟩ | ⟨c, hp_eq, hc⟩
      · rw [List.append_nil] at hp_eq
        obtain ⟨p₀, A₁, q₀, rfl, hB', hp₀, hq₀⟩ := ih (p := []) (by simpa using hc)
        refine ⟨.terminal a₀ :: p₀, A₁, q₀, rfl, hB', ?_, hq₀⟩
        rw [← hp_eq]
        simpa only [List.singleton_append, List.append_nil] using
          generalOutputMatch_append (generalOutputMatch_singleton_terminal hw) hp₀
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hc
        obtain ⟨rfl, -⟩ := hc
        have hmem : Symbol.nonterminal B' ∈ w.map (Symbol.terminal (N := N)) := by
          rw [hp_eq]
          simp
        simp at hmem
      · obtain ⟨p₀, A₁, q₀, rfl, hB', hp₀, hq₀⟩ := ih (by simpa [List.append_assoc] using hc.symm)
        exact ⟨.terminal a₀ :: p₀, A₁, q₀, rfl, hB',
          hp_eq.symm ▸ generalOutputMatch_append (generalOutputMatch_singleton_terminal hw) hp₀,
          hq₀⟩

/-- One derivation step in a general interpretation lifts to a matching derivation step in the
grammar form. -/
theorem GeneralInterpretation.produces_simulation {T T_F : Type*}
    {G : ContextFreeGrammar T} {F : ContextFreeGrammar T_F}
    (μ : GeneralInterpretation G F) {u₀ : List (Symbol T_F F.NT)} {u v : List (Symbol T G.NT)}
    (hu : GeneralOutputMatch μ.ntSub μ.termSub u₀ u) (huv : G.Produces u v) :
    ∃ v₀, F.Produces u₀ v₀ ∧ GeneralOutputMatch μ.ntSub μ.termSub v₀ v := by
  obtain ⟨r, hr, hrw⟩ := huv
  obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
  obtain ⟨p₀, A₀, q₀, rfl, hA₀, hp₀, hq₀⟩ := generalOutputMatch_split_nonterminal hu
  obtain ⟨r₀, hr₀, hrin, hrout⟩ := μ.rules_mem r hr
  have hAeq : A₀ = r₀.input := by
    by_contra hne
    exact Finset.disjoint_left.mp (μ.nt_disjoint hne) hA₀ hrin
  subst hAeq
  refine ⟨p₀ ++ r₀.output ++ q₀, ⟨r₀, hr₀, ContextFreeRule.rewrites_of_exists_parts r₀ p₀ q₀⟩, ?_⟩
  exact generalOutputMatch_append (generalOutputMatch_append hp₀ hrout) hq₀

/-- Multi-step derivations in a general interpretation simulate derivations in the grammar form. -/
theorem GeneralInterpretation.derives_simulation {T T_F : Type*}
    {G : ContextFreeGrammar T} {F : ContextFreeGrammar T_F}
    (μ : GeneralInterpretation G F) {u₀ : List (Symbol T_F F.NT)} {u v : List (Symbol T G.NT)}
    (hu : GeneralOutputMatch μ.ntSub μ.termSub u₀ u) (huv : G.Derives u v) :
    ∃ v₀, F.Derives u₀ v₀ ∧ GeneralOutputMatch μ.ntSub μ.termSub v₀ v := by
  induction huv with
  | refl => exact ⟨u₀, .refl _, hu⟩
  | tail _ hstep ih =>
    obtain ⟨w₀, hdw₀, hmw₀⟩ := ih
    obtain ⟨v₀, hstep₀, hmv₀⟩ := μ.produces_simulation hmw₀ hstep
    exact ⟨v₀, hdw₀.trans_produces hstep₀, hmv₀⟩

/-- The language of a general interpretation is contained in the substituted language of the
grammar form. -/
theorem GeneralInterpretation.language_le_subst {T T_F : Type*}
    {G : ContextFreeGrammar T} {F : ContextFreeGrammar T_F}
    (μ : GeneralInterpretation G F) :
    G.language ≤ Language.subst (fun a => (μ.termSub a : Set (List T))) F.language := by
  intro w hw
  obtain ⟨v₀, hder, hmatch⟩ := μ.derives_simulation
    (generalOutputMatch_singleton_nonterminal μ.initial_mem) hw
  obtain ⟨w₀, rfl, parts, hparts, rfl⟩ := generalOutputMatch_map_terminal_iff.mp hmatch
  exact Language.mem_subst.mpr ⟨w₀, hder, Language.mem_substWord_iff.mpr ⟨parts, hparts, rfl⟩⟩

/-- The language of a strict interpretation is contained in the letter-substituted language of the
grammar form. -/
theorem StrictInterpretation.language_le_letterSubst {T T_F : Type*}
    {G : ContextFreeGrammar T} {F : ContextFreeGrammar T_F}
    (μ : StrictInterpretation G F) :
    G.language ≤ letterSubstLanguage μ.termSub F.language := by
  have hsub : (fun a => (μ.toGeneral.termSub a : Set (List T))) =
      fun a => (fun b => [b]) '' (μ.termSub a : Set T) := by
    ext a w
    simp
  simpa only [letterSubstLanguage, hsub] using μ.toGeneral.language_le_subst

/-- Every word generated by a strict interpretation has the same length as some word of the
grammar form. -/
theorem StrictInterpretation.mem_language_exists_same_length {T T_F : Type*}
    {G : ContextFreeGrammar T} {F : ContextFreeGrammar T_F}
    (μ : StrictInterpretation G F) {w : List T} (hw : w ∈ G.language) :
    ∃ w₀ ∈ F.language, w.length = w₀.length := by
  obtain ⟨w₀, hw₀, hrel⟩ := mem_letterSubstLanguage_iff.mp (μ.language_le_letterSubst hw)
  exact ⟨w₀, hw₀, hrel.length_eq.symm⟩

/-! ### Finite-language grammar forms under general interpretation -/

/-- If a grammar form generates a finite language, every language in its general grammatical family
is finite. -/
theorem generalLanguageFamily_subset_finite {T_F T : Type*}
    {F : ContextFreeGrammar T_F} (hF : (F.language : Set (List T_F)).Finite) :
    generalLanguageFamily F T ⊆ {L : Language T | (L : Set (List T)).Finite} := by
  rintro L ⟨G, ⟨μ⟩, rfl⟩
  exact (Language.subst_finite (fun a => (μ.termSub a).finite_toSet) hF).subset μ.language_le_subst

private theorem derives_terminal_of_embed_sum {T : Type*} {G₁ G₂ : ContextFreeGrammar T}
    {R : Finset (ContextFreeRule T (G₁.NT ⊕ G₂.NT))} {init : G₁.NT ⊕ G₂.NT}
    (hR : ∀ r', r' ∈ R ↔
      (∃ r ∈ G₁.rules, r.map id Sum.inl = r') ∨ (∃ r ∈ G₂.rules, r.map id Sum.inr = r')) :
    (∀ (u : List (Symbol T G₁.NT)) (w : List T),
        (⟨G₁.NT ⊕ G₂.NT, init, R⟩ : ContextFreeGrammar T).Derives
          (u.map (Symbol.map id Sum.inl)) (w.map .terminal) ↔ G₁.Derives u (w.map .terminal)) ∧
    (∀ (u : List (Symbol T G₂.NT)) (w : List T),
        (⟨G₁.NT ⊕ G₂.NT, init, R⟩ : ContextFreeGrammar T).Derives
          (u.map (Symbol.map id Sum.inr)) (w.map .terminal) ↔ G₂.Derives u (w.map .terminal)) := by
  refine ⟨fun u w => ContextFreeGrammar.derives_map_terminal_iff_of_closed
      (g₁ := G₁) (g₂ := ⟨_, init, R⟩) (h := Sum.inl) Sum.inl_injective
      (fun r hr => (hR _).mpr (Or.inl ⟨r, hr, rfl⟩))
      (fun r' hr' _ hx => ((hR r').mp hr').resolve_right fun ⟨_, _, heq⟩ => by cases heq ▸ hx),
    fun u w => ContextFreeGrammar.derives_map_terminal_iff_of_closed
      (g₁ := G₂) (g₂ := ⟨_, init, R⟩) (h := Sum.inr) Sum.inr_injective
      (fun r hr => (hR _).mpr (Or.inr ⟨r, hr, rfl⟩))
      (fun r' hr' _ hx => ((hR r').mp hr').resolve_left fun ⟨_, _, heq⟩ => by cases heq ▸ hx)⟩

private theorem generalOutputMatch_map_nt {T_F T N_F N₁ N₂ : Type*}
    {nt₁ : N_F → Finset N₁} {term₁ : T_F → Finset (List T)}
    {nt₂ : N_F → Finset N₂} {term₂ : T_F → Finset (List T)}
    (h : N₁ → N₂) (hnt : ∀ A x, x ∈ nt₁ A → h x ∈ nt₂ A)
    (hterm : ∀ a w, w ∈ term₁ a → w ∈ term₂ a)
    {u₀ : List (Symbol T_F N_F)} {u : List (Symbol T N₁)}
    (hm : GeneralOutputMatch nt₁ term₁ u₀ u) :
    GeneralOutputMatch nt₂ term₂ u₀ (u.map (Symbol.map id h)) := by
  obtain ⟨parts, hparts, rfl⟩ := hm
  refine ⟨parts.map (List.map (Symbol.map id h)), ?_, by simp [List.map_flatten]⟩
  rw [List.forall₂_map_right_iff]
  refine hparts.imp fun s₀ p hs => ?_
  cases s₀ with
  | nonterminal A =>
    obtain ⟨x, hx, rfl⟩ := hs
    exact ⟨h x, hnt A x hx, rfl⟩
  | terminal a =>
    obtain ⟨w, hw, rfl⟩ := hs
    exact ⟨w, hterm a w hw, by simp [Symbol.map]⟩

/-- A rule-level general interpretation of `F` realizing a sentential form `α` as a language `L`
via a finite family of sentential forms `outs`. -/
private def Realizes {T_F T : Type*} (F : ContextFreeGrammar T_F)
    (α : List (Symbol T_F F.NT)) (L : Language T) : Prop :=
  ∃ (G : ContextFreeGrammar T) (ntSub : F.NT → Finset G.NT) (termSub : T_F → Finset (List T))
    (outs : Finset (List (Symbol T G.NT))),
    Pairwise (Disjoint on ntSub) ∧
    (∀ r ∈ G.rules, ∃ r₀ ∈ F.rules,
      r.input ∈ ntSub r₀.input ∧ GeneralOutputMatch ntSub termSub r₀.output r.output) ∧
    (∀ u ∈ outs, GeneralOutputMatch ntSub termSub α u) ∧
    (∀ w : List T, (∃ u ∈ outs, G.Derives u (w.map .terminal)) ↔ w ∈ L)

private theorem realizes_nil {T_F T : Type*} (F : ContextFreeGrammar T_F) :
    Realizes F [] (1 : Language T) := by
  refine ⟨⟨Unit, (), ∅⟩, fun _ => ∅, fun _ => ∅, {[]}, fun _ _ _ => Finset.disjoint_empty_left _,
    fun _ hr => (Finset.notMem_empty _ hr).elim,
    fun u hu => (Finset.mem_singleton.mp hu) ▸ generalOutputMatch_nil, fun w => ?_⟩
  simp only [Finset.mem_singleton, exists_eq_left, Language.mem_one]
  rw [← List.map_nil (f := Symbol.terminal), ContextFreeGrammar.derives_map_terminal_iff,
    List.map_nil, List.map_eq_nil_iff]

private theorem realizes_terminal {T_F T : Type*} (F : ContextFreeGrammar T_F)
    (a : T_F) (S : Finset (List T)) :
    Realizes F [.terminal a] (S : Set (List T)) := by
  classical
  refine ⟨⟨Unit, (), ∅⟩, fun _ => ∅, fun _ => S, S.image (List.map .terminal),
    fun _ _ _ => Finset.disjoint_empty_left _, fun _ hr => (Finset.notMem_empty _ hr).elim,
    fun u hu => ?_, fun w => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
    exact generalOutputMatch_singleton_terminal hv
  · simp only [Finset.mem_image, exists_exists_and_eq_and]
    refine ⟨fun ⟨v, hv, hd⟩ => ?_, fun hw => ⟨w, hw, .refl _⟩⟩
    have hvw := List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj)
      (ContextFreeGrammar.derives_map_terminal_iff.mp hd)
    exact hvw ▸ hv

private theorem realizes_append {T_F T : Type*} {F : ContextFreeGrammar T_F}
    {α β : List (Symbol T_F F.NT)} {L₁ L₂ : Language T}
    (h₁ : Realizes F α L₁) (h₂ : Realizes F β L₂) :
    Realizes F (α ++ β) (L₁ * L₂) := by
  classical
  obtain ⟨G₁, nt₁, t₁, outs₁, hd₁, hr₁, ho₁, hL₁⟩ := h₁
  obtain ⟨G₂, nt₂, t₂, outs₂, hd₂, hr₂, ho₂, hL₂⟩ := h₂
  let G : ContextFreeGrammar T := ⟨G₁.NT ⊕ G₂.NT, .inl G₁.initial,
    G₁.rules.image (ContextFreeRule.map id .inl) ∪ G₂.rules.image (ContextFreeRule.map id .inr)⟩
  let ntSub (A : F.NT) : Finset (G₁.NT ⊕ G₂.NT) :=
    (nt₁ A).map ⟨.inl, Sum.inl_injective⟩ ∪ (nt₂ A).map ⟨.inr, Sum.inr_injective⟩
  let termSub (a : T_F) : Finset (List T) := t₁ a ∪ t₂ a
  let outs : Finset (List (Symbol T G.NT)) :=
    (outs₁ ×ˢ outs₂).image fun p => p.1.map (Symbol.map id .inl) ++ p.2.map (Symbol.map id .inr)
  have hdisj : Pairwise (Disjoint on ntSub) := fun A B hAB =>
    Finset.disjoint_left.mpr fun x hxA hxB => by
      simp only [ntSub, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hxA hxB
      rcases hxA with ⟨y, hyA, rfl⟩ | ⟨y, hyA, rfl⟩ <;>
        rcases hxB with ⟨z, hzB, heq⟩ | ⟨z, hzB, heq⟩
      · exact Finset.disjoint_left.mp (hd₁ hAB) hyA (Sum.inl_injective heq ▸ hzB)
      · cases heq
      · cases heq
      · exact Finset.disjoint_left.mp (hd₂ hAB) hyA (Sum.inr_injective heq ▸ hzB)
  have hlift₁ {u₀ u} := generalOutputMatch_map_nt (nt₂ := ntSub) (term₂ := termSub) Sum.inl
    (fun _ _ hx =>
      Finset.mem_union_left _ (Finset.mem_map_of_mem ⟨Sum.inl, Sum.inl_injective⟩ hx))
    (fun _ _ => Finset.mem_union_left _) (u₀ := u₀) (u := u)
  have hlift₂ {u₀ u} := generalOutputMatch_map_nt (nt₂ := ntSub) (term₂ := termSub) Sum.inr
    (fun _ _ hx =>
      Finset.mem_union_right _ (Finset.mem_map_of_mem ⟨Sum.inr, Sum.inr_injective⟩ hx))
    (fun _ _ => Finset.mem_union_right _) (u₀ := u₀) (u := u)
  obtain ⟨hder₁, hder₂⟩ := derives_terminal_of_embed_sum (G₁ := G₁) (G₂ := G₂)
    (R := G.rules) (init := .inl G₁.initial) fun r' => by
      simp only [G, Finset.mem_union, Finset.mem_image]
  refine ⟨G, ntSub, termSub, outs, hdisj, fun r' hr' => ?_, fun u hu => ?_, fun w => ?_⟩
  · rcases Finset.mem_union.mp hr' with h | h
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨r₀, hr₀, hin, hout⟩ := hr₁ r hr
      exact ⟨r₀, hr₀, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨r.input, hin, rfl⟩), hlift₁ hout⟩
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨r₀, hr₀, hin, hout⟩ := hr₂ r hr
      exact ⟨r₀, hr₀, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨r.input, hin, rfl⟩),
        hlift₂ hout⟩
  · obtain ⟨⟨u₁, u₂⟩, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hp
    exact generalOutputMatch_append (hlift₁ (ho₁ u₁ hu₁)) (hlift₂ (ho₂ u₂ hu₂))
  · rw [Language.mem_mul]
    constructor
    · rintro ⟨_, hu, hd⟩
      obtain ⟨⟨u₁, u₂⟩, hp, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hp
      obtain ⟨x, y, hx, hy, hxy⟩ := Cslib.ForMathlib.ContextFreeGrammar.derives_append_iff.mp hd
      obtain ⟨w₁, w₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
      exact ⟨w₁, (hL₁ w₁).mp ⟨u₁, hu₁, (hder₁ u₁ w₁).mp hx⟩,
        w₂, (hL₂ w₂).mp ⟨u₂, hu₂, (hder₂ u₂ w₂).mp hy⟩, rfl⟩
    · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
      obtain ⟨u₁, hu₁, hd₁⟩ := (hL₁ w₁).mpr hw₁
      obtain ⟨u₂, hu₂, hd₂⟩ := (hL₂ w₂).mpr hw₂
      refine ⟨u₁.map (Symbol.map id .inl) ++ u₂.map (Symbol.map id .inr),
        Finset.mem_image.mpr ⟨(u₁, u₂), Finset.mem_product.mpr ⟨hu₁, hu₂⟩, rfl⟩, ?_⟩
      rw [List.map_append]
      exact ((hder₁ u₁ w₁).mpr hd₁).append ((hder₂ u₂ w₂).mpr hd₂)

private theorem mem_generalLanguageFamily_of_realizes {T_F T : Type*}
    {F : ContextFreeGrammar T_F} {A : F.NT} {rhs : List (Symbol T_F F.NT)} {L : Language T}
    (hr : ⟨A, rhs⟩ ∈ F.rules) (h : Realizes F rhs L) :
    L ∈ generalLanguageFamily ⟨F.NT, A, F.rules⟩ T := by
  classical
  obtain ⟨G, ntSub, termSub, outs, hdisj, hrules, houts, hL⟩ := h
  let G' : ContextFreeGrammar T := ⟨Option G.NT, none,
    outs.image (fun u => ⟨none, u.map (Symbol.map id some)⟩) ∪
      G.rules.image (ContextFreeRule.map id some)⟩
  let ntSub' (B : F.NT) : Finset (Option G.NT) :=
    (ntSub B).map ⟨some, Option.some_injective _⟩ ∪ if B = A then {none} else ∅
  have hlift {u₀ u} (hm : GeneralOutputMatch ntSub termSub u₀ u) :
      GeneralOutputMatch ntSub' termSub u₀ (u.map (Symbol.map id some)) :=
    generalOutputMatch_map_nt some (fun B x hx => Finset.mem_union_left _
      (Finset.mem_map_of_mem ⟨some, Option.some_injective _⟩ hx)) (fun _ _ hw => hw) hm
  have hμ : GeneralInterpretation G' ⟨F.NT, A, F.rules⟩ := by
    refine ⟨ntSub', termSub, fun B C hBC => ?_, by simp [G', ntSub'], fun r' hr' => ?_⟩
    · rw [onFun, Finset.disjoint_left]
      intro x hxB hxC
      cases x with
      | none =>
        simp only [ntSub', Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
          reduceCtorEq, and_false, exists_false, false_or] at hxB hxC
        split_ifs at hxB hxC <;> simp_all
      | some y =>
        simp only [ntSub', Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
          Option.some.injEq, exists_eq_right] at hxB hxC
        have hB : y ∈ ntSub B := hxB.resolve_right (by split_ifs <;> simp)
        have hC : y ∈ ntSub C := hxC.resolve_right (by split_ifs <;> simp)
        exact Finset.disjoint_left.mp (hdisj hBC) hB hC
    · rcases Finset.mem_union.mp hr' with hrt | hsub
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hrt
        exact ⟨⟨A, rhs⟩, hr, by simp [ntSub'], hlift (houts u hu)⟩
      · obtain ⟨r, hrG, rfl⟩ := Finset.mem_image.mp hsub
        obtain ⟨r₀, hr₀, hin, hout⟩ := hrules r hrG
        exact ⟨r₀, hr₀, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨r.input, hin, rfl⟩),
          hlift hout⟩
  have hder {u : List (Symbol T G.NT)} {w : List T} :
      G'.Derives (u.map (Symbol.map id some)) (w.map .terminal) ↔
      G.Derives u (w.map .terminal) :=
    ContextFreeGrammar.derives_map_terminal_iff_of_closed (g₁ := G) (g₂ := G') (h := some)
      (Option.some_injective _)
      (fun r hrG => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hrG))
      (fun r' hr' _ hx => by
        rcases Finset.mem_union.mp hr' with hrt | hsub
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hrt
          cases hx
        · exact Finset.mem_image.mp hsub)
  refine ⟨G', ⟨hμ⟩, Language.ext fun w => ?_⟩
  rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff, ← hL w]
  constructor
  · rintro (heq | ⟨r', hr', hin, hd⟩)
    · cases w <;> simp at heq
    · rcases Finset.mem_union.mp hr' with hrt | hsub
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hrt
        exact ⟨u, hu, hder.mp hd⟩
      · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hsub
        cases hin
  · rintro ⟨u, hu, hd⟩
    exact Or.inr ⟨⟨none, u.map (Symbol.map id some)⟩,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu), rfl, hder.mpr hd⟩

private theorem realizes_nonterminal_of_mem {T_F T : Type*}
    {F : ContextFreeGrammar T_F} {A : F.NT} {L : Language T}
    (h : L ∈ generalLanguageFamily ⟨F.NT, A, F.rules⟩ T) :
    Realizes F [.nonterminal A] L := by
  obtain ⟨G, ⟨μ⟩, rfl⟩ := h
  refine ⟨G, μ.ntSub, μ.termSub, {[.nonterminal G.initial]}, μ.nt_disjoint, μ.rules_mem,
    fun u hu =>
      (Finset.mem_singleton.mp hu) ▸ generalOutputMatch_singleton_nonterminal μ.initial_mem,
    fun w => by simp [ContextFreeGrammar.mem_language_iff]⟩

mutual
  private theorem realizes_one_of_parseTree {T_F T : Type*} {F : ContextFreeGrammar T_F}
      {s : Symbol T_F F.NT} {w : List T_F} :
      ContextFreeGrammar.ParseTree F s w → Realizes F [s] (1 : Language T)
    | .leaf a => by
      simpa [Language.one_def] using realizes_terminal F a {[]}
    | .node hr children =>
      realizes_nonterminal_of_mem
        (mem_generalLanguageFamily_of_realizes hr (realizes_one_of_parseForest children))

  private theorem realizes_one_of_parseForest {T_F T : Type*} {F : ContextFreeGrammar T_F}
      {α : List (Symbol T_F F.NT)} {w : List T_F} :
      ContextFreeGrammar.ParseForest F α w → Realizes F α (1 : Language T)
    | .nil => realizes_nil F
    | .cons head tail => by
      simpa using realizes_append (realizes_one_of_parseTree head)
        (realizes_one_of_parseForest tail)
end

mutual
  private theorem realizes_finset_of_parseTree {T_F T : Type*} {F : ContextFreeGrammar T_F}
      (S : Finset (List T)) {s : Symbol T_F F.NT} {w : List T_F} :
      ContextFreeGrammar.ParseTree F s w → w ≠ [] → Realizes F [s] (S : Set (List T))
    | .leaf a, _ => realizes_terminal F a S
    | .node hr children, hw =>
      realizes_nonterminal_of_mem
        (mem_generalLanguageFamily_of_realizes hr (realizes_finset_of_parseForest S children hw))

  private theorem realizes_finset_of_parseForest {T_F T : Type*} {F : ContextFreeGrammar T_F}
      (S : Finset (List T)) {α : List (Symbol T_F F.NT)} {w : List T_F} :
      ContextFreeGrammar.ParseForest F α w → w ≠ [] → Realizes F α (S : Set (List T))
    | .nil, hw => (hw rfl).elim
    | @ContextFreeGrammar.ParseForest.cons _ _ _ _ u v head tail, hw => by
      let L : Language T := (S : Set (List T))
      change Realizes F ([_] ++ _) L
      by_cases hu : u = []
      · have hv : v ≠ [] := fun h => hw (by simp [hu, h])
        rw [← one_mul L]
        exact realizes_append (realizes_one_of_parseTree head)
          (realizes_finset_of_parseForest S tail hv)
      · rw [← mul_one L]
        exact realizes_append (realizes_finset_of_parseTree S head hu)
          (realizes_one_of_parseForest tail)
end

/-- Any context-free grammar form whose language contains a nonempty word generates all finite
languages under general interpretation. -/
theorem finite_subset_generalLanguageFamily {T_F T : Type*}
    {F : ContextFreeGrammar T_F} (hF : ∃ w ∈ F.language, w ≠ []) :
    {L : Language T | (L : Set (List T)).Finite} ⊆ generalLanguageFamily F T := by
  intro L hL
  obtain ⟨S, hS⟩ := hL.exists_finset_coe
  obtain ⟨w₀, hw₀, hw₀_ne⟩ := hF
  obtain ⟨t⟩ := ContextFreeGrammar.nonempty_parseTree_initial_iff_mem_language.mpr hw₀
  cases t with
  | node hr children =>
    simpa only [hS] using mem_generalLanguageFamily_of_realizes hr
      (realizes_finset_of_parseForest S children hw₀_ne)

/-- A grammar form with a finite language containing a nonempty word generates exactly the finite
languages under general interpretation over any terminal alphabet (including empty alphabets). -/
theorem generalLanguageFamily_eq_finite_of_finite_of_exists_ne_nil {T_F T : Type*}
    {F : ContextFreeGrammar T_F} (hfin : (F.language : Set (List T_F)).Finite)
    (hne : ∃ w ∈ F.language, w ≠ []) :
    generalLanguageFamily F T = {L : Language T | (L : Set (List T)).Finite} :=
  Set.Subset.antisymm (generalLanguageFamily_subset_finite hfin)
    (finite_subset_generalLanguageFamily hne)

private theorem infinite_image_length_of_contextFreeGrammar {T_F : Type*}
    {F : ContextFreeGrammar T_F} (hinf : (F.language : Set (List T_F)).Infinite) :
    (List.length '' (F.language : Set (List T_F))).Infinite := by
  classical
  obtain ⟨S, hS⟩ := F.exists_finset_terminal
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have hsub : ∀ w ∈ (F.language : Set (List T_F)),
      w ∈ ⋃ n ∈ Finset.range (N + 1),
        ((Fintype.piFinset (fun _ : Fin n => S)).image List.ofFn : Set (List T_F)) := by
    intro w hw
    have hlen : w.length ≤ N := hN ⟨w, hw, rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨w.length, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨fun i => w[i], ?_, List.ofFn_getElem⟩
    simp only [Fintype.mem_piFinset]
    intro i
    exact hS w hw _ (List.getElem_mem _)
  exact hinf (((Finset.range (N + 1)).finite_toSet.biUnion
    fun _ _ => Finset.finite_toSet _).subset hsub)

open Classical in
private noncomputable abbrev collapseTerminalsGrammar {T_F T : Type*}
    (F : ContextFreeGrammar T_F) (t₀ : T) : ContextFreeGrammar T where
  NT := F.NT
  initial := F.initial
  rules := F.rules.image (ContextFreeRule.map (fun _ => t₀) id)

open Classical in
private noncomputable def collapseTerminalsInterpretation {T_F T : Type*}
    (F : ContextFreeGrammar T_F) (t₀ : T) :
    GeneralInterpretation (collapseTerminalsGrammar F t₀) F where
  ntSub A := {A}
  termSub _ := {[t₀]}
  nt_disjoint _ _ h := by simpa only [onFun, Finset.disjoint_singleton] using h
  initial_mem := Finset.mem_singleton_self _
  rules_mem r hr := by
    obtain ⟨r₀, hr₀, rfl⟩ := Finset.mem_image.mp hr
    refine ⟨r₀, hr₀, Finset.mem_singleton_self _,
      (r₀.output.map (Symbol.map (fun _ => t₀) id)).map (fun s => [s]), ?_,
      by dsimp [ContextFreeRule.map]; rw [← List.flatMap_def, List.flatMap_singleton']⟩
    rw [List.forall₂_map_right_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.mpr fun s _ => ?_
    cases s with
    | terminal _ => exact ⟨[t₀], Finset.mem_singleton_self _, rfl⟩
    | nonterminal A => exact ⟨A, Finset.mem_singleton_self _, rfl⟩

/-- **Finite-language form characterization** [Cremers and Ginsburg][CremersGinsburg1975]:
over any nonempty terminal alphabet `T`, a context-free grammar form `F` generates exactly the
finite languages under general interpretation if and only if `F.language` is finite and contains
at least one nonempty word. -/
theorem generalLanguageFamily_eq_finite_iff {T_F T : Type*} [Nonempty T]
    {F : ContextFreeGrammar T_F} :
    generalLanguageFamily F T = {L : Language T | (L : Set (List T)).Finite} ↔
      (F.language : Set (List T_F)).Finite ∧ ∃ w ∈ F.language, w ≠ [] := by
  constructor
  · intro hEq
    obtain ⟨t₀⟩ := ‹Nonempty T›
    have hfin : (F.language : Set (List T_F)).Finite := by
      by_contra hinf
      let G := collapseTerminalsGrammar F t₀
      have hGfin : (G.language : Set (List T)).Finite := by
        have hmem : G.language ∈ generalLanguageFamily F T :=
          ⟨G, ⟨collapseTerminalsInterpretation F t₀⟩, rfl⟩
        rw [hEq] at hmem
        exact hmem
      have hlang : G.language = Language.map (fun _ => t₀) F.language :=
        ContextFreeGrammar.language_eq_map Function.injective_id rfl fun _ => by
          classical exact Finset.mem_image
      have hlen_eq : List.length '' (G.language : Set (List T)) =
          List.length '' (F.language : Set (List T_F)) := by
        rw [hlang]
        let FL : Set (List T_F) := F.language
        change List.length '' (List.map (fun _ => t₀) '' FL) = List.length '' FL
        rw [← Set.image_comp]
        simp
      exact infinite_image_length_of_contextFreeGrammar hinf (hlen_eq ▸ hGfin.image List.length)
    have hne : ∃ w ∈ F.language, w ≠ [] := by
      have hsing : ({[t₀]} : Language T) ∈ generalLanguageFamily F T := by
        rw [hEq]
        exact Set.finite_singleton [t₀]
      obtain ⟨G, ⟨μ⟩, hG⟩ := hsing
      have ht₀ : [t₀] ∈ G.language := by rw [hG]; rfl
      obtain ⟨w₀, hw₀, hw₀_sub⟩ := Language.mem_subst.mp (μ.language_le_subst ht₀)
      obtain ⟨parts, hparts, hflat⟩ := Language.mem_substWord_iff.mp hw₀_sub
      refine ⟨w₀, hw₀, fun h => ?_⟩
      subst h
      cases hparts
      simp at hflat
    exact ⟨hfin, hne⟩
  · rintro ⟨hfin, hne⟩
    exact generalLanguageFamily_eq_finite_of_finite_of_exists_ne_nil hfin hne

/-! ### Strict versus general separation on the one-rule form `S → a` -/

/-- The one-rule context-free grammar form `S → a` over a one-letter alphabet. -/
abbrev singleLetterForm : ContextFreeGrammar Unit where
  NT := Unit
  initial := ()
  rules := {⟨(), [.terminal ()]⟩}

@[simp] theorem singleLetterForm_language :
    singleLetterForm.language = ({[()]} : Language Unit) := by
  ext w
  rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff]
  constructor
  · rintro (h | ⟨r, hr, -, hd⟩)
    · cases w <;> simp at h
    · have hr' : r = ⟨(), [.terminal ()]⟩ := Finset.mem_singleton.mp hr
      subst hr'
      have hwa := (ContextFreeGrammar.derives_map_terminal_iff (w := [()])).mp hd
      exact List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj) hwa
  · intro hw
    have hw' : w = [()] := hw
    subst hw'
    exact Or.inr ⟨⟨(), [.terminal ()]⟩, Finset.mem_singleton_self _, rfl, .refl _⟩

/-- Under general interpretation, `S → a` generates all finite languages. -/
theorem generalLanguageFamily_singleLetterForm (T : Type*) :
    generalLanguageFamily singleLetterForm T = {L : Language T | (L : Set (List T)).Finite} :=
  generalLanguageFamily_eq_finite_of_finite_of_exists_ne_nil
    (by rw [singleLetterForm_language]; exact Set.finite_singleton _)
    ⟨[()], by rw [singleLetterForm_language]; rfl, by simp⟩

/-- Under strict interpretation, `S → a` generates exactly the finite languages of length-1
words. -/
theorem strictLanguageFamily_singleLetterForm (T : Type*) :
    strictLanguageFamily singleLetterForm T =
      {L : Language T | (L : Set (List T)).Finite ∧ ∀ w ∈ L, w.length = 1} := by
  classical
  ext L
  constructor
  · rintro ⟨G, ⟨μ⟩, rfl⟩
    refine ⟨generalLanguageFamily_subset_finite
      (by rw [singleLetterForm_language]; exact Set.finite_singleton _)
      ⟨G, ⟨μ.toGeneral⟩, rfl⟩, fun w hw => ?_⟩
    obtain ⟨w₀, hw₀, hlen⟩ := μ.mem_language_exists_same_length hw
    rw [singleLetterForm_language] at hw₀
    have hw₀' : w₀ = [()] := hw₀
    simpa [hw₀'] using hlen
  · rintro ⟨hfin, hlen1⟩
    obtain ⟨S, hS⟩ := hfin.exists_finset_coe
    let letters : Finset T := S.biUnion fun w => match w with | [a] => {a} | _ => ∅
    let G : ContextFreeGrammar T := ⟨Unit, (), letters.image fun a => ⟨(), [.terminal a]⟩⟩
    have hμ : StrictInterpretation G singleLetterForm := by
      refine ⟨fun _ => {()}, fun _ => letters,
        fun _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim, Finset.mem_singleton_self (),
        fun r hr => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
      exact ⟨⟨(), [.terminal ()]⟩, Finset.mem_singleton_self _, Finset.mem_singleton_self _,
        .cons ha .nil⟩
    refine ⟨G, ⟨hμ⟩, Language.ext fun w => ?_⟩
    rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff]
    constructor
    · rintro (h | ⟨r, hr, -, hd⟩)
      · cases w <;> simp at h
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
        have hwa := (ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hd
        have hw_eq : w = [a] := List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj) hwa
        obtain ⟨u, huS, hua⟩ := Finset.mem_biUnion.mp ha
        cases u with
        | nil => simp at hua
        | cons x xs =>
          cases xs with
          | nil =>
            have hx : a = x := Finset.mem_singleton.mp hua
            rw [hw_eq, hx, ← hS]
            exact huS
          | cons _ _ => simp at hua
    · intro hw
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (hlen1 w hw)
      have ha : a ∈ letters := Finset.mem_biUnion.mpr
        ⟨[a], by rwa [← hS] at hw, Finset.mem_singleton_self _⟩
      exact Or.inr ⟨⟨(), [.terminal a]⟩, Finset.mem_image_of_mem _ ha, rfl, .refl _⟩

/-- Strict interpretation is strictly weaker than general interpretation already on `S → a`, over
every terminal alphabet `T` (witnessed by `{[]}`). -/
theorem strictLanguageFamily_singleLetterForm_ssubset_generalLanguageFamily (T : Type*) :
    strictLanguageFamily singleLetterForm T ⊂ generalLanguageFamily singleLetterForm T := by
  refine ⟨strictLanguageFamily_subset_generalLanguageFamily singleLetterForm, ?_⟩
  intro hsub
  have hmem : (1 : Language T) ∈ strictLanguageFamily singleLetterForm T :=
    hsub (by rw [generalLanguageFamily_singleLetterForm]; exact Set.finite_singleton [])
  rw [strictLanguageFamily_singleLetterForm] at hmem
  have h0 := hmem.2 [] Language.nil_mem_one
  simp at h0

/-! ### Regular completeness of the right-linear grammar form `S → a S | ε` -/

/-- The canonical right-linear grammar form `S → a S | ε` over a one-letter alphabet. -/
abbrev rightLinearForm : ContextFreeGrammar Unit where
  NT := Unit
  initial := ()
  rules := {⟨(), [.terminal (), .nonterminal ()]⟩, ⟨(), []⟩}

private theorem isRightLinear_of_generalInterpretation_rightLinearForm {T : Type*}
    {G : ContextFreeGrammar T} (μ : GeneralInterpretation G rightLinearForm) :
    Cslib.ForMathlib.ContextFreeGrammar.IsRightLinear G := by
  intro r hr
  obtain ⟨r₀, hr₀, -, ⟨parts, hparts, hflat⟩⟩ := μ.rules_mem r hr
  simp only [rightLinearForm, Finset.mem_insert, Finset.mem_singleton] at hr₀
  rcases hr₀ with rfl | rfl
  · cases hparts with
    | cons h1 hrest =>
      cases hrest with
      | cons h2 hnil =>
        cases hnil
        obtain ⟨w, -, rfl⟩ := h1
        obtain ⟨B, -, rfl⟩ := h2
        exact Or.inr ⟨w, B, by simpa using hflat⟩
  · cases hparts
    exact Or.inl ⟨[], by simpa using hflat⟩

open Cslib.ForMathlib.ContextFreeGrammar (ofDFA mem_ofDFA_rules ofDFA_language) in
/-- Over any alphabet `T`, the strict grammatical family of `S → a S | ε` consists precisely of
the regular languages supported on a finite subset of `T`. -/
theorem mem_strictLanguageFamily_rightLinearForm_iff {T : Type*} {L : Language T} :
    L ∈ strictLanguageFamily rightLinearForm T ↔
      L.IsRegular ∧ ∃ S : Finset T, ∀ w ∈ L, ∀ a ∈ w, a ∈ S := by
  constructor
  · intro h
    obtain ⟨G, ⟨μ⟩, rfl⟩ := strictLanguageFamily_subset_generalLanguageFamily rightLinearForm h
    exact ⟨(isRightLinear_of_generalInterpretation_rightLinearForm μ).isRegular,
      G.exists_finset_terminal⟩
  · rintro ⟨hreg, S, hS⟩
    obtain ⟨State, _, M, rfl⟩ := hreg
    let G := ofDFA M S
    have hrl1 : ⟨(), [.terminal (), .nonterminal ()]⟩ ∈ rightLinearForm.rules := by
      simp [rightLinearForm]
    have hrl2 : ⟨(), []⟩ ∈ rightLinearForm.rules := by
      simp [rightLinearForm]
    have hμ : StrictInterpretation G rightLinearForm := by
      classical
      refine ⟨fun _ => Finset.univ, fun _ => S,
        fun _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim, Finset.mem_univ _, fun r hr => ?_⟩
      rcases (mem_ofDFA_rules M S).mp hr with ⟨q, a, ha, rfl⟩ | ⟨q, _, rfl⟩
      · exact ⟨⟨(), [.terminal (), .nonterminal ()]⟩, hrl1, Finset.mem_univ _,
          .cons ha (.cons (Finset.mem_univ _) .nil)⟩
      · exact ⟨⟨(), []⟩, hrl2, Finset.mem_univ _, .nil⟩
    refine ⟨G, ⟨hμ⟩, Language.ext fun w => ?_⟩
    rw [ofDFA_language]
    exact ⟨And.right, fun hw => ⟨hS w hw, hw⟩⟩

/-- Over any alphabet `T`, the general grammatical family of `S → a S | ε` coincides with the
regular languages supported on a finite subset of `T`. -/
theorem mem_generalLanguageFamily_rightLinearForm_iff {T : Type*} {L : Language T} :
    L ∈ generalLanguageFamily rightLinearForm T ↔
      L.IsRegular ∧ ∃ S : Finset T, ∀ w ∈ L, ∀ a ∈ w, a ∈ S := by
  constructor
  · rintro ⟨G, ⟨μ⟩, rfl⟩
    exact ⟨(isRightLinear_of_generalInterpretation_rightLinearForm μ).isRegular,
      G.exists_finset_terminal⟩
  · intro h
    exact strictLanguageFamily_subset_generalLanguageFamily rightLinearForm
      (mem_strictLanguageFamily_rightLinearForm_iff.mpr h)

/-- Over any alphabet `T` (finite or infinite), the strict and general grammatical families of
`S → a S | ε` are equal. -/
theorem strictLanguageFamily_rightLinearForm_eq_generalLanguageFamily (T : Type*) :
    strictLanguageFamily rightLinearForm T = generalLanguageFamily rightLinearForm T := by
  ext L
  rw [mem_strictLanguageFamily_rightLinearForm_iff, mem_generalLanguageFamily_rightLinearForm_iff]

/-- **Regular completeness of `S → a S | ε` under strict interpretation**
[Maurer, Salomaa and Wood][MaurerSalomaaWood1980]: over any finite alphabet `T`, the strict
grammatical family of `S → a S | ε` is the class of all regular languages over `T`. -/
theorem strictLanguageFamily_rightLinearForm (T : Type*) [Finite T] :
    strictLanguageFamily rightLinearForm T = {L : Language T | L.IsRegular} := by
  have : Fintype T := Fintype.ofFinite T
  ext L
  rw [mem_strictLanguageFamily_rightLinearForm_iff]
  exact ⟨And.left, fun h => ⟨h, Finset.univ, fun _ _ _ _ => Finset.mem_univ _⟩⟩

/-- **Regular completeness of `S → a S | ε` under general interpretation**
[Cremers and Ginsburg][CremersGinsburg1975]: over any finite alphabet `T`, the general
grammatical family of `S → a S | ε` is the class of all regular languages over `T`. -/
theorem generalLanguageFamily_rightLinearForm (T : Type*) [Finite T] :
    generalLanguageFamily rightLinearForm T = {L : Language T | L.IsRegular} := by
  rw [← strictLanguageFamily_rightLinearForm_eq_generalLanguageFamily,
    strictLanguageFamily_rightLinearForm]

/-! ### Context-free completeness of the Chomsky normal form grammar forms -/

/-- The `ε`-free Chomsky normal form grammar form `S → S S | a`. -/
abbrev cnfFormPos : ContextFreeGrammar Unit where
  NT := Unit
  initial := ()
  rules := {⟨(), [.nonterminal (), .nonterminal ()]⟩, ⟨(), [.terminal ()]⟩}

/-- The Chomsky normal form grammar form `S → S S | a | ε`. -/
abbrev cnfForm : ContextFreeGrammar Unit where
  NT := Unit
  initial := ()
  rules := {⟨(), [.nonterminal (), .nonterminal ()]⟩, ⟨(), [.terminal ()]⟩, ⟨(), []⟩}

open Classical in
private noncomputable def cnfNonterminals {T : Type*}
    (G : ChomskyNormalFormGrammar T) : Finset G.NT :=
  insert G.initial (G.rules.toFinset.biUnion fun r =>
    match r with
    | .leaf A _ => {A}
    | .node A B C => {A, B, C})

open Classical in
private noncomputable def cnfTerminals {T : Type*}
    (G : ChomskyNormalFormGrammar T) : Finset T :=
  G.rules.toFinset.biUnion fun r =>
    match r with
    | .leaf _ a => {a}
    | .node _ _ _ => ∅

open Classical in
private noncomputable def strictInterpretationOfCNF {T : Type*}
    (G : ChomskyNormalFormGrammar T) :
    StrictInterpretation G.toCFG cnfForm where
  ntSub _ := cnfNonterminals G
  termSub _ := cnfTerminals G
  nt_disjoint _ _ h := (h rfl).elim
  term_disjoint _ _ h := (h rfl).elim
  initial_mem := Finset.mem_insert_self _ _
  rules_mem r hr := by
    have h1 : ⟨(), [.nonterminal (), .nonterminal ()]⟩ ∈ cnfForm.rules := by simp [cnfForm]
    have h2 : ⟨(), [.terminal ()]⟩ ∈ cnfForm.rules := by simp [cnfForm]
    have h3 : ⟨(), []⟩ ∈ cnfForm.rules := by simp [cnfForm]
    rcases G.mem_toCFG_rules.mp hr with ⟨r', hr', rfl⟩ | ⟨-, rfl⟩
    · cases r' with
      | leaf A a =>
        have hA : A ∈ cnfNonterminals G := Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨.leaf A a, List.mem_toFinset.mpr hr', Finset.mem_singleton_self _⟩)
        have ha : a ∈ cnfTerminals G := Finset.mem_biUnion.mpr
          ⟨.leaf A a, List.mem_toFinset.mpr hr', Finset.mem_singleton_self _⟩
        exact ⟨⟨(), [.terminal ()]⟩, h2, hA, .cons ha .nil⟩
      | node A B C =>
        have hmem : ∀ X ∈ ({A, B, C} : Finset G.NT), X ∈ cnfNonterminals G := fun X hX =>
          Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨.node A B C, List.mem_toFinset.mpr hr', hX⟩)
        exact ⟨⟨(), [.nonterminal (), .nonterminal ()]⟩, h1,
          hmem A (by simp), .cons (hmem B (by simp)) (.cons (hmem C (by simp)) .nil)⟩
    · exact ⟨⟨(), []⟩, h3, Finset.mem_insert_self _ _, .nil⟩

private noncomputable def strictInterpretationOfCNFPos {T : Type*}
    (G : ChomskyNormalFormGrammar T) (h : G.nilRule = false) :
    StrictInterpretation G.toCFG cnfFormPos where
  ntSub := (strictInterpretationOfCNF G).ntSub
  termSub := (strictInterpretationOfCNF G).termSub
  nt_disjoint := (strictInterpretationOfCNF G).nt_disjoint
  term_disjoint := (strictInterpretationOfCNF G).term_disjoint
  initial_mem := (strictInterpretationOfCNF G).initial_mem
  rules_mem r hr := by
    have h1 : ⟨(), [.nonterminal (), .nonterminal ()]⟩ ∈ cnfFormPos.rules := by simp [cnfFormPos]
    have h2 : ⟨(), [.terminal ()]⟩ ∈ cnfFormPos.rules := by simp [cnfFormPos]
    rcases G.mem_toCFG_rules.mp hr with ⟨r', hr', rfl⟩ | ⟨hn, rfl⟩
    · obtain ⟨r₀, hr₀, hin, hout⟩ := (strictInterpretationOfCNF G).rules_mem _ hr
      simp only [cnfForm, Finset.mem_insert, Finset.mem_singleton] at hr₀
      rcases hr₀ with rfl | rfl | rfl
      · exact ⟨⟨(), [.nonterminal (), .nonterminal ()]⟩, h1, hin, hout⟩
      · exact ⟨⟨(), [.terminal ()]⟩, h2, hin, hout⟩
      · cases r' <;> cases hout
    · simp [h] at hn

open Classical in
private noncomputable def generalInterpretationOfCNFPos {T : Type*}
    (G : ChomskyNormalFormGrammar T) :
    GeneralInterpretation G.toCFG cnfFormPos where
  ntSub := (strictInterpretationOfCNF G).toGeneral.ntSub
  termSub _ := insert [] ((strictInterpretationOfCNF G).toGeneral.termSub ())
  nt_disjoint := (strictInterpretationOfCNF G).toGeneral.nt_disjoint
  initial_mem := (strictInterpretationOfCNF G).toGeneral.initial_mem
  rules_mem r hr := by
    have h1 : ⟨(), [.nonterminal (), .nonterminal ()]⟩ ∈ cnfFormPos.rules := by simp [cnfFormPos]
    have h2 : ⟨(), [.terminal ()]⟩ ∈ cnfFormPos.rules := by simp [cnfFormPos]
    let μ := (strictInterpretationOfCNF G).toGeneral
    rcases G.mem_toCFG_rules.mp hr with ⟨r', hr', rfl⟩ | ⟨-, rfl⟩
    · obtain ⟨r₀, hr₀, hin, ⟨parts, hparts, hflat⟩⟩ := μ.rules_mem _ hr
      simp only [cnfForm, Finset.mem_insert, Finset.mem_singleton] at hr₀
      rcases hr₀ with rfl | rfl | rfl
      · refine ⟨⟨(), [.nonterminal (), .nonterminal ()]⟩, h1, hin,
          parts, hparts.imp fun s p hs => ?_, hflat⟩
        cases s with
        | nonterminal _ => exact hs
        | terminal _ =>
          obtain ⟨w, hw, rfl⟩ := hs
          exact ⟨w, Finset.mem_insert_of_mem hw, rfl⟩
      · refine ⟨⟨(), [.terminal ()]⟩, h2, hin,
          parts, hparts.imp fun s p hs => ?_, hflat⟩
        cases s with
        | nonterminal _ => exact hs
        | terminal _ =>
          obtain ⟨w, hw, rfl⟩ := hs
          exact ⟨w, Finset.mem_insert_of_mem hw, rfl⟩
      · cases hparts
        cases r' <;> simp [ChomskyNormalFormRule.toContextFreeRule,
          ChomskyNormalFormRule.output] at hflat
    · exact ⟨⟨(), [.terminal ()]⟩, h2, μ.initial_mem,
        generalOutputMatch_singleton_terminal (ntSub := μ.ntSub)
          (termSub := fun _ => insert [] (μ.termSub ())) (w := []) (Finset.mem_insert_self _ _)⟩

private def cnfFormPosCNF : ChomskyNormalFormGrammar Unit where
  NT := Unit
  initial := ()
  rules := [.node () () (), .leaf () ()]
  nilRule := false
  initial_notMem_output h := by cases h

/-- No strict interpretation of `cnfFormPos` (`S → S S | a`) can generate the empty word. -/
theorem notMem_nil_of_strictInterpretation_cnfFormPos {T : Type*}
    {G : ContextFreeGrammar T} (μ : StrictInterpretation G cnfFormPos) :
    [] ∉ G.language := by
  intro hnil
  obtain ⟨w₀, hw₀, hlen⟩ := μ.mem_language_exists_same_length hnil
  have hw₀_nil : w₀ = [] := List.length_eq_zero_iff.mp hlen.symm
  subst hw₀_nil
  have hrules : cnfFormPosCNF.toCFG.rules = cnfFormPos.rules := by
    ext r
    rw [ChomskyNormalFormGrammar.mem_toCFG_rules]
    simp only [cnfFormPosCNF, Bool.false_eq_true, false_and, or_false]
    constructor
    · rintro ⟨r', hr', rfl⟩
      rcases List.mem_cons.mp hr' with rfl | hr'
      · exact Finset.mem_insert_self _ _
      · rw [List.mem_singleton.mp hr']
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · intro hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact ⟨.node () () (), List.mem_cons_self, rfl⟩
      · exact ⟨.leaf () (), List.mem_cons_of_mem _ List.mem_cons_self,
          (Finset.mem_singleton.mp hr).symm⟩
  have hcfg : cnfFormPosCNF.toCFG = cnfFormPos :=
    congrArg (ContextFreeGrammar.mk Unit ()) hrules
  rw [← hcfg, ChomskyNormalFormGrammar.mem_language_nil_iff] at hw₀
  cases hw₀

/-- Under strict interpretation, the Chomsky normal form grammar form `S → S S | a | ε` generates
all context-free languages over any alphabet `T`. -/
theorem strictLanguageFamily_cnfForm (T : Type*) :
    strictLanguageFamily cnfForm T = {L : Language T | L.IsContextFree} := by
  refine Set.Subset.antisymm
    ((strictLanguageFamily_subset_generalLanguageFamily cnfForm).trans
      (generalLanguageFamily_subset_isContextFree cnfForm)) ?_
  intro L hL
  obtain ⟨G, hG⟩ := Language.isContextFree_iff_exists_chomskyNormalFormGrammar.mp hL
  exact ⟨G.toCFG, ⟨strictInterpretationOfCNF G⟩, hG⟩

/-- Under general interpretation, the Chomsky normal form grammar form `S → S S | a | ε` generates
all context-free languages over any alphabet `T`. -/
theorem generalLanguageFamily_cnfForm (T : Type*) :
    generalLanguageFamily cnfForm T = {L : Language T | L.IsContextFree} :=
  Set.Subset.antisymm (generalLanguageFamily_subset_isContextFree cnfForm)
    (strictLanguageFamily_cnfForm T ▸ strictLanguageFamily_subset_generalLanguageFamily cnfForm)

/-- Under general interpretation, the `ε`-free Chomsky normal form grammar form `S → S S | a`
generates all context-free languages over any alphabet `T`. -/
theorem generalLanguageFamily_cnfFormPos (T : Type*) :
    generalLanguageFamily cnfFormPos T = {L : Language T | L.IsContextFree} := by
  refine Set.Subset.antisymm (generalLanguageFamily_subset_isContextFree cnfFormPos) ?_
  intro L hL
  obtain ⟨G, hG⟩ := Language.isContextFree_iff_exists_chomskyNormalFormGrammar.mp hL
  exact ⟨G.toCFG, ⟨generalInterpretationOfCNFPos G⟩, hG⟩

/-- Under strict interpretation, the `ε`-free Chomsky normal form grammar form `S → S S | a`
generates precisely the `ε`-free context-free languages over any alphabet `T`. -/
theorem strictLanguageFamily_cnfFormPos (T : Type*) :
    strictLanguageFamily cnfFormPos T = {L : Language T | L.IsContextFree ∧ [] ∉ L} := by
  ext L
  constructor
  · rintro ⟨G, ⟨μ⟩, rfl⟩
    exact ⟨⟨G, rfl⟩, notMem_nil_of_strictInterpretation_cnfFormPos μ⟩
  · rintro ⟨hL, hnil⟩
    obtain ⟨G, hG⟩ := Language.isContextFree_iff_exists_chomskyNormalFormGrammar.mp hL
    have hnilRule : G.nilRule = false := by
      cases h : G.nilRule
      · rfl
      · exact (hnil (hG ▸ ChomskyNormalFormGrammar.mem_language_nil_iff.mpr h)).elim
    exact ⟨G.toCFG, ⟨strictInterpretationOfCNFPos G hnilRule⟩, hG⟩

/-! ### Boundary and non-vacuity witnesses -/

/-- Over an infinite alphabet (`ℕ`), the universal language is regular (`IsRegular.top`) yet does
not belong to `generalLanguageFamily rightLinearForm ℕ`, showing that `[Finite T]` cannot be
dropped from `strictLanguageFamily_rightLinearForm` or `generalLanguageFamily_rightLinearForm`. -/
private example :
    (⊤ : Language ℕ).IsRegular ∧ (⊤ : Language ℕ) ∉ generalLanguageFamily rightLinearForm ℕ := by
  refine ⟨Cslib.Language.IsRegular.top, fun h => ?_⟩
  obtain ⟨-, S, hS⟩ := mem_generalLanguageFamily_rightLinearForm_iff.mp h
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset S
  exact hn (hS [n] trivial n List.mem_cons_self)

/-- Over the empty alphabet, the form `S → ε` generates all finite languages under general
interpretation even though its language `{[]}` contains no nonempty word, showing that
`[Nonempty T]` is necessary for the forward direction of `generalLanguageFamily_eq_finite_iff`. -/
private example :
    let nilForm : ContextFreeGrammar Empty := ⟨Unit, (), {⟨(), []⟩}⟩
    generalLanguageFamily nilForm Empty =
      {L : Language Empty | (L : Set (List Empty)).Finite} ∧
      ¬∃ w ∈ nilForm.language, w ≠ [] := by
  intro nilForm
  have hnil : nilForm.language = (1 : Language Empty) := by
    ext w
    rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff]
    cases w with
    | nil =>
      simp only [Language.mem_one, List.map_nil, nilForm, Finset.mem_singleton, exists_eq_left,
        true_and, iff_true]
      exact Or.inr (.refl _)
    | cons a _ => exact Empty.elim a
  refine ⟨Set.Subset.antisymm (generalLanguageFamily_subset_finite
    (by rw [hnil]; exact Set.finite_singleton [])) fun L _ => ?_, fun ⟨w, _, hw⟩ => ?_⟩
  · by_cases h0 : [] ∈ L
    · have hL : L = 1 := by
        ext w
        cases w with
        | nil => simpa [Language.mem_one] using h0
        | cons a _ => exact Empty.elim a
      exact ⟨nilForm, ⟨GeneralInterpretation.refl nilForm⟩, hnil.trans hL.symm⟩
    · have hL : L = 0 := by
        ext w
        cases w with
        | nil => simpa using h0
        | cons a _ => exact Empty.elim a
      let G0 : ContextFreeGrammar Empty := ⟨Unit, (), ∅⟩
      have hμ : GeneralInterpretation G0 nilForm :=
        ⟨fun _ => {()}, Empty.elim, fun _ _ h => (h rfl).elim,
          Finset.mem_singleton_self _, fun _ hr => by simp [G0] at hr⟩
      refine ⟨G0, ⟨hμ⟩, ?_⟩
      rw [hL]
      exact ContextFreeGrammar.language_eq_zero_of_forall_input_ne_initial
        (fun _ hr => by simp [G0] at hr)
  · cases w with
    | nil => exact hw rfl
    | cons a _ => exact Empty.elim a

end Cslib.GrammarForm
