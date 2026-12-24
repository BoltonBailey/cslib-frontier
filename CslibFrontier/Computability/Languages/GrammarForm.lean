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
  refine exists_congr fun w₀ => and_congr_right fun _ => ?_
  rw [Language.mem_substWord_iff]
  let rec hfor : ∀ {l : List T_F} {ps : List (List T)},
      List.Forall₂ (fun a y => y ∈ τ a) l ps →
      List.Forall₂ (fun a a' => a' ∈ termSub a) l ps.flatten
    | _, _, .nil => .nil
    | _, _, .cons ⟨_, hb, rfl⟩ hrest => .cons hb (hfor hrest)
  exact ⟨fun ⟨_, hparts, hw⟩ => hw ▸ hfor hparts,
    fun hrel => ⟨w.map (fun b => [b]),
      List.forall₂_map_right_iff.mpr (hrel.imp fun _ b hb => ⟨b, hb, rfl⟩),
      by simp [← List.flatMap_def]⟩⟩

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
    Pairwise (Disjoint on fun a => (g a).biUnion f) := fun _ _ hne =>
  Finset.disjoint_left.mpr fun _ hc₁ hc₂ => by
    obtain ⟨b₁, hb₁, hcb₁⟩ := Finset.mem_biUnion.mp hc₁
    obtain ⟨b₂, hb₂, hcb₂⟩ := Finset.mem_biUnion.mp hc₂
    have hb : b₁ = b₂ := by_contra fun h => Finset.disjoint_left.mp (hf h) hcb₁ hcb₂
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
    cases s <;> exact Finset.mem_singleton_self _⟩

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
    refine ⟨r₀, hr₀, hin, r.output.map (fun s => [s]),
      List.forall₂_map_right_iff.mpr (hout.imp fun s₀ s hs => ?_), by simp [← List.flatMap_def]⟩
    cases s₀ <;> cases s
    · exact ⟨_, Finset.mem_map.mpr ⟨_, hs, rfl⟩, rfl⟩
    · exact hs.elim
    · exact hs.elim
    · exact ⟨_, hs, rfl⟩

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
    | @cons s₀ piece u₀' parts' hs _ ih =>
      cases s₀ with
      | nonterminal A =>
        obtain ⟨A', -, rfl⟩ := hs
        exact absurd (by simp [hw] : Symbol.nonterminal A' ∈ w.map (Symbol.terminal (N := N)))
          (by simp)
      | terminal a =>
        obtain ⟨p, hp, rfl⟩ := hs
        obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := List.map_eq_append_iff.mp (List.flatten_cons ▸ hw)
        obtain rfl := List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj) hw₁
        obtain ⟨w₀', rfl, tparts, htparts, rfl⟩ := ih hw₂
        exact ⟨a :: w₀', rfl, w₁ :: tparts, .cons hp htparts, rfl⟩
  · rintro ⟨w₀, rfl, tparts, htparts, rfl⟩
    exact ⟨tparts.map (List.map .terminal), List.forall₂_map_left_iff.mpr
      (List.forall₂_map_right_iff.mpr (htparts.imp fun _ p hp => ⟨p, hp, rfl⟩)),
      by simp [List.map_flatten]⟩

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
    exact ⟨[], .nil, rfl⟩
  | @cons s₃ piece u₃' parts' hs _ ih =>
    obtain ⟨p₁, hp₁, rfl⟩ := List.flatten_cons ▸ h₁
    obtain ⟨q₁, q₂, rfl, -, hq₁, hq₂⟩ := hp₁.flip.split_right
    rw [List.flatten_append, ← List.singleton_append]
    refine generalOutputMatch_append ?_ (ih ⟨q₂, hq₂.flip, rfl⟩)
    cases s₃ with
    | nonterminal A₃ =>
      obtain ⟨A₂, hA₂, rfl⟩ := hs
      rcases hq₁.flip with _ | ⟨⟨A₁, hA₁, rfl⟩, _ | _⟩
      exact generalOutputMatch_singleton_nonterminal (Finset.mem_biUnion.mpr ⟨A₂, hA₂, hA₁⟩)
    | terminal a₃ =>
      obtain ⟨w₂, hw₂, rfl⟩ := hs
      let rec hterm : ∀ {l : List T₂} {ps : List (List (Symbol T₁ N₁))},
          List.Forall₂ (fun b p => ∃ u ∈ term₁ b, p = u.map Symbol.terminal) l ps →
          ∃ tparts, List.Forall₂ (fun b u => u ∈ term₁ b) l tparts ∧
            ps.flatten = tparts.flatten.map Symbol.terminal
        | _, _, .nil => ⟨[], .nil, rfl⟩
        | _, _, .cons ⟨u, hu, rfl⟩ hrest =>
          let ⟨tparts, htparts, hflat⟩ := hterm hrest
          ⟨u :: tparts, .cons hu htparts, by simp [hflat]⟩
      obtain ⟨tparts, htparts, hflat⟩ := hterm (List.forall₂_map_left_iff.mp hq₁.flip)
      exact hflat ▸ generalOutputMatch_singleton_terminal (Finset.mem_biUnion.mpr ⟨w₂, hw₂,
        (Set.Finite.mem_toFinset _).mpr (Language.mem_substWord_iff.mpr ⟨tparts, htparts, rfl⟩)⟩)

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
    strictLanguageFamily F T ⊆ generalLanguageFamily F T :=
  fun _ ⟨G, ⟨μ⟩, h⟩ => ⟨G, ⟨μ.toGeneral⟩, h⟩

/-- Monotonicity of strict grammatical families under strict interpretation. -/
theorem strictLanguageFamily_mono {T₁ T₂ T : Type*}
    {F₁ : ContextFreeGrammar T₁} {F₂ : ContextFreeGrammar T₂}
    (h : Nonempty (StrictInterpretation F₁ F₂)) :
    strictLanguageFamily F₁ T ⊆ strictLanguageFamily F₂ T :=
  let ⟨μ⟩ := h
  fun _ ⟨G, ⟨ν⟩, hG⟩ => ⟨G, ⟨ν.trans μ⟩, hG⟩

/-- Monotonicity of general grammatical families under general interpretation. -/
theorem generalLanguageFamily_mono {T₁ T₂ T : Type*}
    {F₁ : ContextFreeGrammar T₁} {F₂ : ContextFreeGrammar T₂}
    (h : Nonempty (GeneralInterpretation F₁ F₂)) :
    generalLanguageFamily F₁ T ⊆ generalLanguageFamily F₂ T :=
  let ⟨μ⟩ := h
  fun _ ⟨G, ⟨ν⟩, hG⟩ => ⟨G, ⟨ν.trans μ⟩, hG⟩

/-- Every language in the general grammatical family of a context-free grammar form is
context-free. -/
theorem generalLanguageFamily_subset_isContextFree {T_F T : Type*}
    (F : ContextFreeGrammar T_F) :
    generalLanguageFamily F T ⊆ {L : Language T | L.IsContextFree} :=
  fun _ ⟨G, _, h⟩ => ⟨G, h⟩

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
        obtain ⟨rfl, rfl⟩ : B' = A' ∧ q = parts'.flatten := by simpa using hflat
        exact ⟨[], A₀, u₀', rfl, hA', ⟨[], .nil, rfl⟩, ⟨parts', hrest, rfl⟩⟩
      | cons x p' =>
        obtain ⟨rfl, hflat'⟩ : x = .nonterminal A' ∧ p' ++ [.nonterminal B'] ++ q =
            parts'.flatten := by simpa using hflat
        obtain ⟨p₀, A₁, q₀, rfl, hB', hp₀, hq₀⟩ := ih hflat'
        exact ⟨.nonterminal A₀ :: p₀, A₁, q₀, rfl, hB',
          generalOutputMatch_append (generalOutputMatch_singleton_nonterminal hA') hp₀, hq₀⟩
    | terminal a₀ =>
      obtain ⟨w, hw, rfl⟩ := hs
      rw [List.append_assoc, List.append_eq_append_iff] at hflat
      have hcut : ∃ c, p = w.map .terminal ++ c ∧ parts'.flatten = c ++ [.nonterminal B'] ++ q := by
        rcases hflat with ⟨_ | ⟨_, _⟩, hp_eq, hc⟩ | ⟨c, hp_eq, hc⟩
        · exact ⟨[], by simpa using hp_eq.symm, by simpa using hc.symm⟩
        · exact absurd (by simp [hp_eq, (by simpa using hc : Symbol.nonterminal B' = _ ∧ _).1] :
            Symbol.nonterminal B' ∈ w.map (Symbol.terminal (N := N))) (by simp)
        · exact ⟨c, hp_eq, by simpa [List.append_assoc] using hc⟩
      obtain ⟨c, rfl, hc⟩ := hcut
      obtain ⟨p₀, A₁, q₀, rfl, hB', hp₀, hq₀⟩ := ih hc.symm
      exact ⟨.terminal a₀ :: p₀, A₁, q₀, rfl, hB',
        generalOutputMatch_append (generalOutputMatch_singleton_terminal hw) hp₀, hq₀⟩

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
  obtain rfl : A₀ = r₀.input :=
    by_contra fun hne => Finset.disjoint_left.mp (μ.nt_disjoint hne) hA₀ hrin
  exact ⟨p₀ ++ r₀.output ++ q₀, ⟨r₀, hr₀, ContextFreeRule.rewrites_of_exists_parts r₀ p₀ q₀⟩,
    generalOutputMatch_append (generalOutputMatch_append hp₀ hrout) hq₀⟩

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
    generalLanguageFamily F T ⊆ {L : Language T | (L : Set (List T)).Finite} :=
  fun _ ⟨_, ⟨μ⟩, h⟩ => h ▸
    (Language.subst_finite (fun a => (μ.termSub a).finite_toSet) hF).subset μ.language_le_subst

open Classical in
private noncomputable def treeOutputs {T_F T : Type*} {F : ContextFreeGrammar T_F}
    (S : Finset (List T)) {s : Symbol T_F F.NT} {w : List T_F}
    (t : ContextFreeGrammar.ParseTree F s w) (active : Bool) (p : List Bool) :
    Finset (List (Symbol T (List Bool × F.NT))) :=
  match t with
  | .leaf _ => if active then S.image (List.map .terminal) else {[]}
  | .node (A := A) _ _ => {[.nonterminal (p, A)]}

open Classical in
private noncomputable def forestOutputs {T_F T : Type*} {F : ContextFreeGrammar T_F}
    (S : Finset (List T)) {α : List (Symbol T_F F.NT)} {w : List T_F} :
    ContextFreeGrammar.ParseForest F α w → Bool → List Bool →
      Finset (List (Symbol T (List Bool × F.NT)))
  | .nil, _, _ => {[]}
  | @ContextFreeGrammar.ParseForest.cons _ _ _ _ u _ head tail, active, p =>
    (treeOutputs S head (active && decide (u ≠ [])) (p ++ [false]) ×ˢ
      forestOutputs S tail (active && decide (u = [])) (p ++ [true])).image fun q => q.1 ++ q.2

open Classical in
mutual
  private noncomputable def treeRules {T_F T : Type*} {F : ContextFreeGrammar T_F}
      (S : Finset (List T)) {s : Symbol T_F F.NT} {w : List T_F} :
      ContextFreeGrammar.ParseTree F s w → Bool → List Bool →
        Finset (ContextFreeRule T (List Bool × F.NT))
    | .leaf _, _, _ => ∅
    | .node (A := A) _ children, active, p =>
      (forestOutputs S children active (p ++ [false])).image (⟨(p, A), ·⟩) ∪
        forestRules S children active (p ++ [false])

  private noncomputable def forestRules {T_F T : Type*} {F : ContextFreeGrammar T_F}
      (S : Finset (List T)) {α : List (Symbol T_F F.NT)} {w : List T_F} :
      ContextFreeGrammar.ParseForest F α w → Bool → List Bool →
        Finset (ContextFreeRule T (List Bool × F.NT))
    | .nil, _, _ => ∅
    | @ContextFreeGrammar.ParseForest.cons _ _ _ _ u _ head tail, active, p =>
      treeRules S head (active && decide (u ≠ [])) (p ++ [false]) ∪
        forestRules S tail (active && decide (u = [])) (p ++ [true])
end

private theorem forestOutputs_match {T_F T : Type*} {F : ContextFreeGrammar T_F}
    (S : Finset (List T)) {α : List (Symbol T_F F.NT)} {w : List T_F} :
    (f : ContextFreeGrammar.ParseForest F α w) →
    ∀ (active : Bool) (p : List Bool) (addrs : Finset (List Bool)) {u},
      u ∈ forestOutputs S f active p →
      (∀ q B, Symbol.nonterminal (q, B) ∈ u → q ∈ addrs) →
      GeneralOutputMatch (fun A => by classical exact addrs.image (·, A))
        (fun _ => by classical exact insert ([] : List T) S) α u
  | .nil, _, _, _, _, hu, _ => Finset.mem_singleton.mp hu ▸ ⟨[], .nil, rfl⟩
  | .cons head tail, active, p, addrs, u, hu, ha => by
    classical
    obtain ⟨⟨u₁, u₂⟩, hprod, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_product.mp hprod
    refine generalOutputMatch_append (u₀ := [_]) ?_
      (forestOutputs_match S tail _ (p ++ [true]) addrs hu₂ fun q B h =>
        ha q B (List.mem_append_right _ h))
    cases head with
    | leaf _ =>
      simp only [treeOutputs] at hu₁
      split_ifs at hu₁
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu₁
        exact generalOutputMatch_singleton_terminal (Finset.mem_insert_of_mem hv)
      · exact Finset.mem_singleton.mp hu₁ ▸
          generalOutputMatch_singleton_terminal (w := []) (Finset.mem_insert_self _ _)
    | node _ _ =>
      obtain rfl := Finset.mem_singleton.mp hu₁
      exact generalOutputMatch_singleton_nonterminal
        (Finset.mem_image_of_mem _
          (ha (p ++ [false]) _ (List.mem_append_left _ List.mem_cons_self)))

mutual
  private theorem treeRules_spec {T_F T : Type*} {F : ContextFreeGrammar T_F}
      (S : Finset (List T)) {s : Symbol T_F F.NT} {w : List T_F} :
      (t : ContextFreeGrammar.ParseTree F s w) →
      ∀ (active : Bool) (p : List Bool) {r}, r ∈ treeRules S t active p →
        p <+: r.input.1 ∧ ∃ r₀ ∈ F.rules, r.input.2 = r₀.input ∧
          ∀ (addrs : Finset (List Bool)),
            (∀ q B, Symbol.nonterminal (q, B) ∈ r.output → q ∈ addrs) →
            GeneralOutputMatch (fun A => by classical exact addrs.image (·, A))
              (fun _ => by classical exact insert ([] : List T) S) r₀.output r.output
    | .leaf _, _, _, _, hr => (Finset.notMem_empty _ hr).elim
    | .node hr₀ children, active, p, r, hr => by
      classical
      rcases Finset.mem_union.mp hr with hroot | hsub
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hroot
        exact ⟨List.prefix_refl p, _, hr₀, rfl, fun addrs ha =>
          forestOutputs_match S children active (p ++ [false]) addrs hu ha⟩
      · obtain ⟨hpre, hrest⟩ := forestRules_spec S children active (p ++ [false]) hsub
        exact ⟨(List.prefix_append p [false]).trans hpre, hrest⟩

  private theorem forestRules_spec {T_F T : Type*} {F : ContextFreeGrammar T_F}
      (S : Finset (List T)) {α : List (Symbol T_F F.NT)} {w : List T_F} :
      (f : ContextFreeGrammar.ParseForest F α w) →
      ∀ (active : Bool) (p : List Bool) {r}, r ∈ forestRules S f active p →
        p <+: r.input.1 ∧ ∃ r₀ ∈ F.rules, r.input.2 = r₀.input ∧
          ∀ (addrs : Finset (List Bool)),
            (∀ q B, Symbol.nonterminal (q, B) ∈ r.output → q ∈ addrs) →
            GeneralOutputMatch (fun A => by classical exact addrs.image (·, A))
              (fun _ => by classical exact insert ([] : List T) S) r₀.output r.output
    | .nil, _, _, _, hr => (Finset.notMem_empty _ hr).elim
    | .cons head tail, active, p, r, hr => by
      classical
      rcases Finset.mem_union.mp hr with hH | hT
      · obtain ⟨hpre, hrest⟩ := treeRules_spec S head _ (p ++ [false]) hH
        exact ⟨(List.prefix_append p [false]).trans hpre, hrest⟩
      · obtain ⟨hpre, hrest⟩ := forestRules_spec S tail _ (p ++ [true]) hT
        exact ⟨(List.prefix_append p [true]).trans hpre, hrest⟩
end

mutual
  private theorem tree_derives_iff {T_F T : Type*} {F : ContextFreeGrammar T_F}
      (S : Finset (List T)) (R : Finset (ContextFreeRule T (List Bool × F.NT)))
      {s : Symbol T_F F.NT} {w : List T_F} :
      (t : ContextFreeGrammar.ParseTree F s w) →
      ∀ (active : Bool) (p : List Bool),
        (active = true → w ≠ []) →
        (∀ r, p <+: r.input.1 → (r ∈ R ↔ r ∈ treeRules S t active p)) →
        ∀ v : List T, (∃ u ∈ treeOutputs S t active p,
          (⟨List Bool × F.NT, ([], F.initial), R⟩ : ContextFreeGrammar T).Derives
            u (v.map .terminal)) ↔ (if active then v ∈ S else v = [])
    | .leaf _, active, _, _, _, v => by
      classical
      cases active with
      | false =>
        simp only [treeOutputs, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton,
          exists_eq_left]
        rw [← List.map_nil (f := Symbol.terminal), ContextFreeGrammar.derives_map_terminal_iff,
          List.map_nil, List.map_eq_nil_iff]
      | true =>
        simp only [treeOutputs, ↓reduceIte, Finset.mem_image, exists_exists_and_eq_and]
        exact ⟨fun ⟨_, hv', hd⟩ =>
          List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj)
            (ContextFreeGrammar.derives_map_terminal_iff.mp hd) ▸ hv',
          fun hv => ⟨v, hv, .refl _⟩⟩
    | .node (A := A) _ children, active, p, hw, hmatch, v => by
      classical
      simp only [treeOutputs, Finset.mem_singleton, exists_eq_left]
      rw [ContextFreeGrammar.derives_nonterminal_iff, or_iff_right (by cases v <;> simp)]
      have hstep : (∃ r ∈ R, r.input = (p, A) ∧
          (⟨List Bool × F.NT, ([], F.initial), R⟩ : ContextFreeGrammar T).Derives
            r.output (v.map .terminal)) ↔
          ∃ u ∈ forestOutputs S children active (p ++ [false]),
            (⟨List Bool × F.NT, ([], F.initial), R⟩ : ContextFreeGrammar T).Derives
              u (v.map .terminal) := by
        refine ⟨fun ⟨r, hr, hri, hd⟩ => ?_, fun ⟨u, hu, hd⟩ =>
          ⟨⟨(p, A), u⟩, (hmatch _ (List.prefix_refl p)).mpr
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)), rfl, hd⟩⟩
        rcases Finset.mem_union.mp ((hmatch r (hri ▸ List.prefix_refl p)).mp hr) with hroot | hsub
        · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hroot
          exact ⟨u, hu, hd⟩
        · have hlen := (forestRules_spec S children active (p ++ [false]) hsub).1.length_le
          simp [hri] at hlen
      rw [hstep]
      refine forest_derives_iff S R children active (p ++ [false]) hw (fun r hr => ?_) v
      rw [hmatch r ((List.prefix_append p [false]).trans hr), treeRules, Finset.mem_union,
        or_iff_right]
      intro hroot
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp hroot
      have hlen := hr.length_le
      simp at hlen

  private theorem forest_derives_iff {T_F T : Type*} {F : ContextFreeGrammar T_F}
      (S : Finset (List T)) (R : Finset (ContextFreeRule T (List Bool × F.NT)))
      {α : List (Symbol T_F F.NT)} {w : List T_F} :
      (f : ContextFreeGrammar.ParseForest F α w) →
      ∀ (active : Bool) (p : List Bool),
        (active = true → w ≠ []) →
        (∀ r, p <+: r.input.1 → (r ∈ R ↔ r ∈ forestRules S f active p)) →
        ∀ v : List T, (∃ u ∈ forestOutputs S f active p,
          (⟨List Bool × F.NT, ([], F.initial), R⟩ : ContextFreeGrammar T).Derives
            u (v.map .terminal)) ↔ (if active then v ∈ S else v = [])
    | .nil, false, _, _, _, v => by
      simp only [forestOutputs, Finset.mem_singleton, exists_eq_left, Bool.false_eq_true,
        ↓reduceIte]
      rw [← List.map_nil (f := Symbol.terminal), ContextFreeGrammar.derives_map_terminal_iff,
        List.map_nil, List.map_eq_nil_iff]
    | .nil, true, _, hw, _, _ => (hw rfl rfl).elim
    | @ContextFreeGrammar.ParseForest.cons _ _ _ _ u₁ u₂ head tail, active, p, hw, hmatch, v => by
      classical
      have hdisj {x} (h₁ : p ++ [false] <+: x) (h₂ : p ++ [true] <+: x) : False := by
        obtain ⟨a, ha⟩ := h₁
        obtain ⟨b, hb⟩ := h₂
        cases List.append_cancel_left (by simpa [List.append_assoc] using ha.trans hb.symm :
          p ++ (false :: a) = p ++ (true :: b))
      have hH := tree_derives_iff S R head (active && decide (u₁ ≠ [])) (p ++ [false])
        (by simp) (fun r hr => by
          rw [hmatch r ((List.prefix_append p [false]).trans hr), forestRules, Finset.mem_union,
            or_iff_left]
          exact fun hT => hdisj hr (forestRules_spec S tail _ (p ++ [true]) hT).1)
      have hT := forest_derives_iff S R tail (active && decide (u₁ = [])) (p ++ [true])
        (fun h => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          intro hu₂
          exact hw h.1 (by simp [h.2, hu₂]))
        (fun r hr => by
          rw [hmatch r ((List.prefix_append p [true]).trans hr), forestRules, Finset.mem_union,
            or_iff_right]
          exact fun hH' => hdisj (treeRules_spec S head _ (p ++ [false]) hH').1 hr)
      have hsplit : (∃ u ∈ forestOutputs S (.cons head tail) active p,
          (⟨List Bool × F.NT, ([], F.initial), R⟩ : ContextFreeGrammar T).Derives
            u (v.map .terminal)) ↔
          ∃ v₁ v₂ : List T, v = v₁ ++ v₂ ∧
            (if active && decide (u₁ ≠ []) then v₁ ∈ S else v₁ = []) ∧
            (if active && decide (u₁ = []) then v₂ ∈ S else v₂ = []) := by
        constructor
        · rintro ⟨_, hu, hd⟩
          obtain ⟨⟨x₁, x₂⟩, hprod, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hprod
          obtain ⟨y₁, y₂, hy₁, hy₂, hxy⟩ :=
            Cslib.ForMathlib.ContextFreeGrammar.derives_append_iff.mp hd
          obtain ⟨v₁, v₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hxy
          exact ⟨v₁, v₂, rfl, (hH v₁).mp ⟨x₁, hx₁, hy₁⟩, (hT v₂).mp ⟨x₂, hx₂, hy₂⟩⟩
        · rintro ⟨v₁, v₂, rfl, hv₁, hv₂⟩
          obtain ⟨x₁, hx₁, hd₁⟩ := (hH v₁).mpr hv₁
          obtain ⟨x₂, hx₂, hd₂⟩ := (hT v₂).mpr hv₂
          exact ⟨x₁ ++ x₂, Finset.mem_image.mpr ⟨(x₁, x₂), Finset.mem_product.mpr ⟨hx₁, hx₂⟩, rfl⟩,
            List.map_append ▸ hd₁.append hd₂⟩
      rw [hsplit]
      cases active <;> by_cases hu₁ : u₁ = [] <;> simp [hu₁]
end

/-- Any context-free grammar form whose language contains a nonempty word generates all finite
languages under general interpretation. -/
theorem finite_subset_generalLanguageFamily {T_F T : Type*}
    {F : ContextFreeGrammar T_F} (hF : ∃ w ∈ F.language, w ≠ []) :
    {L : Language T | (L : Set (List T)).Finite} ⊆ generalLanguageFamily F T := by
  classical
  intro L hL
  obtain ⟨S, hS⟩ := hL.exists_finset_coe
  obtain ⟨w₀, hw₀, hw₀_ne⟩ := hF
  obtain ⟨t⟩ := ContextFreeGrammar.nonempty_parseTree_initial_iff_mem_language.mpr hw₀
  cases t with
  | node hr children =>
    let R := treeRules S (.node hr children) true []
    let addrs : Finset (List Bool) := insert [] (R.biUnion fun r =>
      insert r.input.1 (r.output.filterMap fun | .nonterminal q => some q.1 | _ => none).toFinset)
    refine ⟨⟨List Bool × F.NT, ([], F.initial), R⟩, ⟨⟨fun A => addrs.image (·, A),
      fun _ => insert ([] : List T) S, fun A B hAB => Finset.disjoint_left.mpr fun _ hA hB => by
        simp only [Finset.mem_image] at hA hB
        grind,
      Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _), fun r hrR =>
        let ⟨_, r₀, hr₀, hin, hout⟩ := treeRules_spec S (.node hr children) true [] hrR
        ⟨r₀, hr₀, Finset.mem_image.mpr ⟨r.input.1, Finset.mem_insert_of_mem
          (Finset.mem_biUnion.mpr ⟨r, hrR, Finset.mem_insert_self _ _⟩), Prod.ext rfl hin.symm⟩,
          hout addrs fun q B hq => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨r, hrR,
            Finset.mem_insert_of_mem (List.mem_toFinset.mpr
              (List.mem_filterMap.mpr ⟨.nonterminal (q, B), hq, rfl⟩))⟩)⟩⟩⟩,
      Language.ext fun v => by
        rw [← hS]
        change _ ↔ v ∈ S
        simpa [ContextFreeGrammar.mem_language_iff, treeOutputs] using
          tree_derives_iff S R (.node hr children) true [] (fun _ => hw₀_ne) (fun _ _ => Iff.rfl) v⟩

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
  refine hinf (((Finset.range (N + 1)).finite_toSet.biUnion fun n _ =>
    Finset.finite_toSet ((Fintype.piFinset fun _ : Fin n => S).image List.ofFn)).subset
    fun w hw => Set.mem_iUnion₂.mpr ⟨w.length, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (hN ⟨w, hw, rfl⟩)), Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨fun i => w[i], Fintype.mem_piFinset.mpr fun i => hS w hw _ (List.getElem_mem _),
          List.ofFn_getElem⟩)⟩)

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
      (r₀.output.map (Symbol.map (fun _ => t₀) id)).map (fun s => [s]),
      List.forall₂_map_right_iff.mpr (List.forall₂_map_right_iff.mpr
        (List.forall₂_same.mpr fun s _ => by
          cases s <;> exact ⟨_, Finset.mem_singleton_self _, rfl⟩)),
      by
        dsimp only [ContextFreeRule.map]
        rw [← List.flatMap_def, List.flatMap_singleton']⟩

/-- **Finite-language form characterization** [Cremers and Ginsburg][CremersGinsburg1975]:
over any nonempty terminal alphabet `T`, a context-free grammar form `F` generates exactly the
finite languages under general interpretation if and only if `F.language` is finite and contains
at least one nonempty word. -/
theorem generalLanguageFamily_eq_finite_iff {T_F T : Type*} [Nonempty T]
    {F : ContextFreeGrammar T_F} :
    generalLanguageFamily F T = {L : Language T | (L : Set (List T)).Finite} ↔
      (F.language : Set (List T_F)).Finite ∧ ∃ w ∈ F.language, w ≠ [] := by
  refine ⟨fun hEq => ?_, fun ⟨hfin, hne⟩ =>
    generalLanguageFamily_eq_finite_of_finite_of_exists_ne_nil hfin hne⟩
  obtain ⟨t₀⟩ := ‹Nonempty T›
  refine ⟨by_contra fun hinf => ?_, ?_⟩
  · have hGfin : ((collapseTerminalsGrammar F t₀).language : Set (List T)).Finite :=
      Set.mem_ofPred.mp (hEq ▸ (⟨_, ⟨collapseTerminalsInterpretation F t₀⟩, rfl⟩ :
        (collapseTerminalsGrammar F t₀).language ∈ generalLanguageFamily F T))
    have hlang : (collapseTerminalsGrammar F t₀).language = Language.map (fun _ => t₀) F.language :=
      ContextFreeGrammar.language_eq_map Function.injective_id rfl fun _ => by
        classical exact Finset.mem_image
    have hlen : List.length '' ((collapseTerminalsGrammar F t₀).language : Set (List T)) =
        List.length '' (F.language : Set (List T_F)) := by
      rw [hlang]
      let FL : Set (List T_F) := F.language
      change List.length '' (List.map (fun _ => t₀) '' FL) = List.length '' FL
      rw [← Set.image_comp]
      simp
    exact infinite_image_length_of_contextFreeGrammar hinf (hlen ▸ hGfin.image List.length)
  · obtain ⟨G, ⟨μ⟩, hG⟩ : ({[t₀]} : Language T) ∈ generalLanguageFamily F T :=
      hEq ▸ Set.finite_singleton [t₀]
    obtain ⟨w₀, hw₀, hw₀_sub⟩ :=
      Language.mem_subst.mp (μ.language_le_subst (hG ▸ rfl : [t₀] ∈ G.language))
    obtain ⟨parts, hparts, hflat⟩ := Language.mem_substWord_iff.mp hw₀_sub
    exact ⟨w₀, hw₀, fun h => by
      subst h
      cases hparts
      simp at hflat⟩

/-! ### Strict versus general separation on the one-rule form `S → a` -/

private theorem mem_language_unit_terminals {T : Type*} [DecidableEq T] (letters : Finset T)
    (w : List T) :
    w ∈ (⟨Unit, (), letters.image fun a => ⟨(), [.terminal a]⟩⟩ : ContextFreeGrammar T).language ↔
      ∃ a ∈ letters, w = [a] := by
  rw [ContextFreeGrammar.mem_language_iff, ContextFreeGrammar.derives_nonterminal_iff]
  refine ⟨fun h => ?_, fun ⟨a, ha, hw⟩ =>
    hw ▸ Or.inr ⟨_, Finset.mem_image_of_mem _ ha, rfl, .refl _⟩⟩
  rcases h with h | ⟨_, hr, -, hd⟩
  · cases w <;> simp at h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨a, ha, List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj)
      ((ContextFreeGrammar.derives_map_terminal_iff (w := [a])).mp hd)⟩

/-- The one-rule context-free grammar form `S → a` over a one-letter alphabet. -/
abbrev singleLetterForm : ContextFreeGrammar Unit where
  NT := Unit
  initial := ()
  rules := {⟨(), [.terminal ()]⟩}

@[simp] theorem singleLetterForm_language :
    singleLetterForm.language = ({[()]} : Language Unit) :=
  Language.ext fun w => by
    change w ∈ singleLetterForm.language ↔ w = [()]
    simpa [singleLetterForm, Unique.exists_iff] using
      mem_language_unit_terminals ({()} : Finset Unit) w

/-- Under general interpretation, `S → a` generates all finite languages. -/
theorem generalLanguageFamily_singleLetterForm (T : Type*) :
    generalLanguageFamily singleLetterForm T = {L : Language T | (L : Set (List T)).Finite} :=
  generalLanguageFamily_eq_finite_of_finite_of_exists_ne_nil
    (singleLetterForm_language ▸ Set.finite_singleton _)
    ⟨[()], singleLetterForm_language ▸ rfl, by simp⟩

/-- Under strict interpretation, `S → a` generates exactly the finite languages of length-1
words. -/
theorem strictLanguageFamily_singleLetterForm (T : Type*) :
    strictLanguageFamily singleLetterForm T =
      {L : Language T | (L : Set (List T)).Finite ∧ ∀ w ∈ L, w.length = 1} := by
  classical
  ext L
  refine ⟨fun ⟨G, ⟨μ⟩, hL⟩ => hL ▸ ⟨generalLanguageFamily_subset_finite
      (singleLetterForm_language ▸ Set.finite_singleton _) ⟨G, ⟨μ.toGeneral⟩, rfl⟩, fun w hw => by
      obtain ⟨w₀, hw₀, hlen⟩ := μ.mem_language_exists_same_length hw
      rw [singleLetterForm_language] at hw₀
      exact hlen.trans (congrArg List.length hw₀)⟩,
    fun ⟨hfin, hlen1⟩ => ?_⟩
  obtain ⟨S, hS⟩ := hfin.exists_finset_coe
  let letters : Finset T := (S.toList.filterMap fun | [a] => some a | _ => none).toFinset
  have hmem_letters {a} : a ∈ letters ↔ [a] ∈ L := by
    rw [← hS]
    change a ∈ letters ↔ [a] ∈ S
    simp only [letters, List.mem_toFinset, List.mem_filterMap, Finset.mem_toList]
    exact ⟨fun ⟨u, hu, hua⟩ => by rcases u with _ | ⟨x, _ | _⟩ <;> simp_all,
      fun h => ⟨[a], h, rfl⟩⟩
  refine ⟨⟨Unit, (), letters.image fun a => ⟨(), [.terminal a]⟩⟩,
    ⟨⟨fun _ => {()}, fun _ => letters, fun _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim,
      Finset.mem_singleton_self (), fun r hr =>
        let ⟨_, ha, hreq⟩ := Finset.mem_image.mp hr
        hreq ▸ ⟨⟨(), [.terminal ()]⟩, Finset.mem_singleton_self _, Finset.mem_singleton_self _,
          .cons ha .nil⟩⟩⟩, Language.ext fun w => by
      rw [mem_language_unit_terminals]
      exact ⟨fun ⟨a, ha, hw⟩ => hw ▸ hmem_letters.mp ha, fun hw =>
        let ⟨a, ha⟩ := List.length_eq_one_iff.mp (hlen1 w hw)
        ⟨a, hmem_letters.mpr (ha ▸ hw), ha⟩⟩⟩

/-- Strict interpretation is strictly weaker than general interpretation already on `S → a`, over
every terminal alphabet `T` (witnessed by `{[]}`). -/
theorem strictLanguageFamily_singleLetterForm_ssubset_generalLanguageFamily (T : Type*) :
    strictLanguageFamily singleLetterForm T ⊂ generalLanguageFamily singleLetterForm T := by
  refine ⟨strictLanguageFamily_subset_generalLanguageFamily singleLetterForm, fun hsub => ?_⟩
  have hmem : (1 : Language T) ∈ strictLanguageFamily singleLetterForm T :=
    hsub (generalLanguageFamily_singleLetterForm T ▸ Set.finite_singleton [])
  rw [strictLanguageFamily_singleLetterForm] at hmem
  simpa using hmem.2 [] Language.nil_mem_one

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
  · rcases hparts with _ | ⟨⟨w, -, rfl⟩, _ | ⟨⟨B, -, rfl⟩, _ | _⟩⟩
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
  · rintro ⟨⟨State, _, M, rfl⟩, S, hS⟩
    have hμ : StrictInterpretation (ofDFA M S) rightLinearForm := by
      classical
      refine ⟨fun _ => Finset.univ, fun _ => S, fun _ _ h => (h rfl).elim,
        fun _ _ h => (h rfl).elim, Finset.mem_univ _, fun r hr => ?_⟩
      rcases (mem_ofDFA_rules M S).mp hr with ⟨_, _, ha, rfl⟩ | ⟨_, _, rfl⟩
      · exact ⟨⟨(), [.terminal (), .nonterminal ()]⟩, by simp [rightLinearForm], Finset.mem_univ _,
          .cons ha (.cons (Finset.mem_univ _) .nil)⟩
      · exact ⟨⟨(), []⟩, by simp [rightLinearForm], Finset.mem_univ _, .nil⟩
    exact ⟨ofDFA M S, ⟨hμ⟩, Language.ext fun w => by
      rw [ofDFA_language]
      exact ⟨And.right, fun hw => ⟨hS w hw, hw⟩⟩⟩

/-- Over any alphabet `T`, the general grammatical family of `S → a S | ε` coincides with the
regular languages supported on a finite subset of `T`. -/
theorem mem_generalLanguageFamily_rightLinearForm_iff {T : Type*} {L : Language T} :
    L ∈ generalLanguageFamily rightLinearForm T ↔
      L.IsRegular ∧ ∃ S : Finset T, ∀ w ∈ L, ∀ a ∈ w, a ∈ S :=
  ⟨fun ⟨G, ⟨μ⟩, h⟩ => h ▸ ⟨(isRightLinear_of_generalInterpretation_rightLinearForm μ).isRegular,
      G.exists_finset_terminal⟩,
    fun h => strictLanguageFamily_subset_generalLanguageFamily rightLinearForm
      (mem_strictLanguageFamily_rightLinearForm_iff.mpr h)⟩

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
    rcases G.mem_toCFG_rules.mp hr with ⟨r', hr', rfl⟩ | ⟨-, rfl⟩
    · cases r' with
      | leaf A a =>
        exact ⟨⟨(), [.terminal ()]⟩, by simp [cnfForm],
          Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨.leaf A a, List.mem_toFinset.mpr hr', Finset.mem_singleton_self _⟩),
          .cons (Finset.mem_biUnion.mpr
            ⟨.leaf A a, List.mem_toFinset.mpr hr', Finset.mem_singleton_self _⟩) .nil⟩
      | node A B C =>
        have hmem X (hX : X ∈ ({A, B, C} : Finset G.NT)) : X ∈ cnfNonterminals G :=
          Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
            ⟨.node A B C, List.mem_toFinset.mpr hr', hX⟩)
        exact ⟨⟨(), [.nonterminal (), .nonterminal ()]⟩, by simp [cnfForm],
          hmem A (by simp), .cons (hmem B (by simp)) (.cons (hmem C (by simp)) .nil)⟩
    · exact ⟨⟨(), []⟩, by simp [cnfForm], Finset.mem_insert_self _ _, .nil⟩

private noncomputable def strictInterpretationOfCNFPos {T : Type*}
    (G : ChomskyNormalFormGrammar T) (h : G.nilRule = false) :
    StrictInterpretation G.toCFG cnfFormPos where
  ntSub := (strictInterpretationOfCNF G).ntSub
  termSub := (strictInterpretationOfCNF G).termSub
  nt_disjoint := (strictInterpretationOfCNF G).nt_disjoint
  term_disjoint := (strictInterpretationOfCNF G).term_disjoint
  initial_mem := (strictInterpretationOfCNF G).initial_mem
  rules_mem r hr := by
    rcases G.mem_toCFG_rules.mp hr with ⟨r', hr', rfl⟩ | ⟨hn, rfl⟩
    · obtain ⟨r₀, hr₀, hin, hout⟩ := (strictInterpretationOfCNF G).rules_mem _ hr
      simp only [cnfForm, Finset.mem_insert, Finset.mem_singleton] at hr₀
      rcases hr₀ with rfl | rfl | rfl
      · exact ⟨⟨(), [.nonterminal (), .nonterminal ()]⟩, by simp [cnfFormPos], hin, hout⟩
      · exact ⟨⟨(), [.terminal ()]⟩, by simp [cnfFormPos], hin, hout⟩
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
    let μ := (strictInterpretationOfCNF G).toGeneral
    rcases G.mem_toCFG_rules.mp hr with ⟨r', hr', rfl⟩ | ⟨-, rfl⟩
    · obtain ⟨r₀, hr₀, hin, ⟨parts, hparts, hflat⟩⟩ := μ.rules_mem _ hr
      have hwiden {u₀} (hp : List.Forall₂ (SymbolGeneralMatch μ.ntSub μ.termSub) u₀ parts) :
          GeneralOutputMatch μ.ntSub (fun _ => insert [] (μ.termSub ())) u₀ _ :=
        ⟨parts, hp.imp fun s _ hs => by
          cases s with
          | nonterminal _ => exact hs
          | terminal _ =>
            obtain ⟨w, hw, rfl⟩ := hs
            exact ⟨w, Finset.mem_insert_of_mem hw, rfl⟩, hflat⟩
      simp only [cnfForm, Finset.mem_insert, Finset.mem_singleton] at hr₀
      rcases hr₀ with rfl | rfl | rfl
      · exact ⟨⟨(), [.nonterminal (), .nonterminal ()]⟩, by simp [cnfFormPos], hin, hwiden hparts⟩
      · exact ⟨⟨(), [.terminal ()]⟩, by simp [cnfFormPos], hin, hwiden hparts⟩
      · cases hparts
        cases r' <;> simp [ChomskyNormalFormRule.toContextFreeRule,
          ChomskyNormalFormRule.output] at hflat
    · exact ⟨⟨(), [.terminal ()]⟩, by simp [cnfFormPos], μ.initial_mem,
        generalOutputMatch_singleton_terminal (ntSub := μ.ntSub)
          (termSub := fun _ => insert [] (μ.termSub ())) (w := []) (Finset.mem_insert_self _ _)⟩

/-- No strict interpretation of `cnfFormPos` (`S → S S | a`) can generate the empty word. -/
theorem notMem_nil_of_strictInterpretation_cnfFormPos {T : Type*}
    {G : ContextFreeGrammar T} (μ : StrictInterpretation G cnfFormPos) :
    [] ∉ G.language := by
  intro hnil
  obtain ⟨w₀, hw₀, hlen⟩ := μ.mem_language_exists_same_length hnil
  obtain rfl : w₀ = [] := List.length_eq_zero_iff.mp hlen.symm
  have hge {u v} (h : cnfFormPos.Derives u v) : u.length ≤ v.length := by
    induction h with
    | refl => exact le_rfl
    | tail _ hstep ih =>
      obtain ⟨r, hr, hrw⟩ := hstep
      obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
      simp only [cnfFormPos, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;>
        simp only [List.length_append, List.length_cons, List.length_nil] at ih ⊢ <;> omega
  exact absurd (hge hw₀) (by simp)

/-- Under strict interpretation, the Chomsky normal form grammar form `S → S S | a | ε` generates
all context-free languages over any alphabet `T`. -/
theorem strictLanguageFamily_cnfForm (T : Type*) :
    strictLanguageFamily cnfForm T = {L : Language T | L.IsContextFree} := by
  refine Set.Subset.antisymm
    ((strictLanguageFamily_subset_generalLanguageFamily cnfForm).trans
      (generalLanguageFamily_subset_isContextFree cnfForm)) fun L hL => ?_
  obtain ⟨G, hG, -⟩ := Language.isContextFree_iff_exists_chomskyNormalFormGrammar.mp hL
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
  refine Set.Subset.antisymm (generalLanguageFamily_subset_isContextFree cnfFormPos) fun L hL => ?_
  obtain ⟨G, hG, -⟩ := Language.isContextFree_iff_exists_chomskyNormalFormGrammar.mp hL
  exact ⟨G.toCFG, ⟨generalInterpretationOfCNFPos G⟩, hG⟩

/-- Under strict interpretation, the `ε`-free Chomsky normal form grammar form `S → S S | a`
generates precisely the `ε`-free context-free languages over any alphabet `T`. -/
theorem strictLanguageFamily_cnfFormPos (T : Type*) :
    strictLanguageFamily cnfFormPos T = {L : Language T | L.IsContextFree ∧ [] ∉ L} := by
  ext L
  refine ⟨fun ⟨G, ⟨μ⟩, h⟩ => h ▸ ⟨⟨G, rfl⟩, notMem_nil_of_strictInterpretation_cnfFormPos μ⟩,
    fun ⟨hL, hnil⟩ => ?_⟩
  obtain ⟨G, hG, -⟩ := Language.isContextFree_iff_exists_chomskyNormalFormGrammar.mp hL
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
    (hnil ▸ Set.finite_singleton [])) fun L _ => ?_,
    fun ⟨w, _, hw⟩ => by cases w with | nil => exact hw rfl | cons a _ => exact a.elim⟩
  by_cases h0 : [] ∈ L
  · exact ⟨nilForm, ⟨GeneralInterpretation.refl nilForm⟩,
      hnil.trans (Language.ext fun
        | [] => by simpa [Language.mem_one] using h0
        | a :: _ => a.elim).symm⟩
  · let G0 : ContextFreeGrammar Empty := ⟨Unit, (), ∅⟩
    have hμ : GeneralInterpretation G0 nilForm :=
      ⟨fun _ => {()}, Empty.elim, fun _ _ h => (h rfl).elim,
        Finset.mem_singleton_self _, fun _ hr => by simp [G0] at hr⟩
    refine ⟨G0, ⟨hμ⟩, (ContextFreeGrammar.language_eq_zero_of_forall_input_ne_initial
      fun _ hr => by simp [G0] at hr).trans (Language.ext fun
        | [] => by simpa using h0
        | a :: _ => a.elim).symm⟩

end Cslib.GrammarForm
