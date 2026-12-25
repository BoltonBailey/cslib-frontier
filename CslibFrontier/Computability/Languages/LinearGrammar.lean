/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import Cslib.Computability.Languages.LanguageHom
public import CslibFrontier.Foundations.Computability.SymbolPrimcodable
public import Mathlib.Computability.Primrec.List
import CslibFrontier.Computability.Languages.ContextFreeLanguage

/-!
# Linear context-free grammars and grammars presented by lists of rules

A context-free grammar is *linear* when the right-hand side of every rule contains at most one
nonterminal (`ContextFreeGrammar.IsLinear`, counted by `Cslib.Language.nonterminalCount`; both
moved here from `CslibFrontier.Computability.Languages.ControlledGrammar.Parallel`). This file also
describes the terminal words derived from a right-hand side `u B v` with terminal words `u`, `v`.

Decision problems take grammars as input, but `ContextFreeGrammar T` carries its type of
nonterminals as a field and has no `Primcodable` instance. `Cslib.Language.ListGrammar T` presents
a grammar by its initial nonterminal and a list of rules over the nonterminals `ℕ`. Its
`Primcodable` instance encodes the initial nonterminal and the list of rules, each rule as its
left-hand side and its right-hand side, with symbols encoded as `T ⊕ ℕ`
(`Cslib.ForMathlib.Symbol.equivSum`; the symbol encoding lives in
`CslibFrontier.Foundations.Computability.SymbolPrimcodable`).

## Main definitions

* `Cslib.Language.nonterminalCount`: the number of nonterminal occurrences in a sentential form.
* `ContextFreeGrammar.IsLinear`: context-free grammars whose rule right-hand sides contain at
  most one nonterminal.
* `Cslib.Language.ListGrammar`, `Cslib.Language.ListGrammar.toGrammar`: context-free grammars
  over the nonterminals `ℕ` presented by a list of rules, with a `Primcodable` instance.
* `Cslib.Language.ListGrammar.linRule`, `Cslib.Language.ListGrammar.termRule`: linear and
  terminal rules over the nonterminals `ℕ`.
* `Cslib.Language.ListGrammar.mapHom`: the image of a grammar under a homomorphism.

## Main results

* `Cslib.ForMathlib.ContextFreeGrammar.derives_terminal_nonterminal_terminal_iff`: a sentential
  form `u B v` with terminal words `u`, `v` derives a terminal word `w` iff `w = u x v` with `B`
  deriving `x`.
* `Cslib.Language.ListGrammar.derives_nonterminal_map_terminal_iff`: a nonterminal derives a
  terminal word iff the right-hand side of one of its rules does.
* `Cslib.Language.ListGrammar.derives_linRule`,
  `Cslib.Language.ListGrammar.derives_termRule`: terminal derivations from linear and terminal
  rules.
* `Cslib.Language.ListGrammar.primrec₂_linRule`, `Cslib.Language.ListGrammar.primrec_termRule`:
  building linear and terminal rules is primitive recursive.
* `Cslib.Language.ListGrammar.language_mapHom`, `Cslib.Language.ListGrammar.isLinear_mapHom`,
  `Cslib.Language.ListGrammar.primrec_mapHom`: the image grammar `G.mapHom φ` generates the image
  under `φ` of the language of `G`, is linear when `G` is, and is computed primitive recursively
  from `G` when `φ` is primitive recursive on letters.
-/

public section

namespace Cslib.Language

variable {T N : Type*}

/-- Number of nonterminal occurrences in a sentential form. -/
@[expose] def nonterminalCount (u : List (Symbol T N)) : ℕ :=
  u.countP fun | .nonterminal _ => true | .terminal _ => false

@[simp] theorem nonterminalCount_nil : nonterminalCount ([] : List (Symbol T N)) = 0 := rfl

@[simp] theorem nonterminalCount_append (u v : List (Symbol T N)) :
    nonterminalCount (u ++ v) = nonterminalCount u + nonterminalCount v :=
  List.countP_append

@[simp] theorem nonterminalCount_terminal (a : T) :
    nonterminalCount ([Symbol.terminal a] : List (Symbol T N)) = 0 := rfl

@[simp] theorem nonterminalCount_nonterminal (A : N) :
    nonterminalCount ([Symbol.nonterminal A] : List (Symbol T N)) = 1 := rfl

@[simp] theorem nonterminalCount_cons_terminal (a : T) (u : List (Symbol T N)) :
    nonterminalCount (.terminal a :: u) = nonterminalCount u := by
  simp [nonterminalCount]

@[simp] theorem nonterminalCount_cons_nonterminal (A : N) (u : List (Symbol T N)) :
    nonterminalCount (.nonterminal A :: u) = nonterminalCount u + 1 := by
  simp [nonterminalCount]

@[simp] theorem nonterminalCount_replicate_terminal (n : ℕ) (a : T) :
    nonterminalCount (List.replicate n (Symbol.terminal a : Symbol T N)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, nonterminalCount_cons_terminal, ih]

@[simp] theorem nonterminalCount_map_terminal (w : List T) :
    nonterminalCount (w.map (Symbol.terminal : T → Symbol T N)) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.map_cons, nonterminalCount_cons_terminal, ih]

end Cslib.Language

open Cslib.Language in
/-- A context-free grammar is linear when every rule right-hand side has at most one nonterminal. -/
@[expose] def ContextFreeGrammar.IsLinear {T : Type*} (g : ContextFreeGrammar T) : Prop :=
  ∀ r ∈ g.rules, nonterminalCount r.output ≤ 1

namespace Cslib.ForMathlib.ContextFreeGrammar

open _root_.ContextFreeGrammar (derives_map_terminal_iff)

variable {T : Type*}

/-- A terminal word `u` followed by a nonterminal `B` and a terminal word `v` derives the terminal
word `w` iff `w = u x v` with `B` deriving `x`. -/
theorem derives_terminal_nonterminal_terminal_iff {g : ContextFreeGrammar T} {u v w : List T}
    {B : g.NT} :
    g.Derives (u.map .terminal ++ .nonterminal B :: v.map .terminal) (w.map .terminal) ↔
      ∃ x, w = u ++ x ++ v ∧ g.Derives [.nonterminal B] (x.map .terminal) := by
  constructor
  · intro h
    rw [← List.singleton_append, derives_append_iff] at h
    obtain ⟨y, z, hy, hz, hw⟩ := h
    rw [derives_append_iff] at hz
    obtain ⟨z₁, z₂, hz₁, hz₂, rfl⟩ := hz
    rw [derives_map_terminal_iff] at hy hz₂
    subst hy hz₂
    obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ := List.map_eq_append_iff.mp hw
    obtain ⟨x, v', rfl, rfl, hv⟩ := List.map_eq_append_iff.mp hw₂
    obtain rfl := List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj) hw₁
    obtain rfl := List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj) hv
    exact ⟨x, by simp, hz₁⟩
  · rintro ⟨x, rfl, hx⟩
    have h := (hx.append_right (v.map .terminal)).append_left (u.map .terminal)
    simpa only [List.singleton_append, List.map_append, List.append_assoc] using h

end Cslib.ForMathlib.ContextFreeGrammar

namespace Cslib.Language

/-- A context-free grammar over the terminals `T` and the nonterminals `ℕ`, presented by its initial
nonterminal and a list of rules. -/
structure ListGrammar (T : Type*) where
  /-- The initial nonterminal. -/
  initial : ℕ
  /-- The rules. -/
  rules : List (ContextFreeRule T ℕ)

namespace ListGrammar

variable {T : Type*}

/-- The context-free grammar presented by `G`: nonterminals `ℕ`, initial nonterminal `G.initial`,
and the rules of `G.rules`. -/
noncomputable abbrev toGrammar (G : ListGrammar T) : ContextFreeGrammar T where
  NT := ℕ
  initial := G.initial
  rules := by classical exact G.rules.toFinset

/-- A nonterminal `A` of `G` derives a terminal word `w` iff the right-hand side of some rule of
`G` with left-hand side `A` derives `w`. -/
theorem derives_nonterminal_map_terminal_iff {G : ListGrammar T} {A : ℕ} {w : List T} :
    G.toGrammar.Derives [.nonterminal A] (w.map .terminal) ↔
      ∃ r ∈ G.rules, r.input = A ∧ G.toGrammar.Derives r.output (w.map .terminal) := by
  rw [_root_.ContextFreeGrammar.derives_nonterminal_iff]
  simp only [List.mem_toFinset]
  refine or_iff_right fun h => ?_
  cases w with
  | nil => simp at h
  | cons => simp at h

/-- The rule `A → u B v`. -/
@[expose] def linRule (A : ℕ) (u : List T) (B : ℕ) (v : List T) : ContextFreeRule T ℕ :=
  ⟨A, u.map .terminal ++ .nonterminal B :: v.map .terminal⟩

/-- The rule `A → w`. -/
@[expose] def termRule (A : ℕ) (w : List T) : ContextFreeRule T ℕ :=
  ⟨A, w.map .terminal⟩

/-- A linear rule `A → u B v` derives `w` iff `w = u ++ x ++ v` with `B` deriving `x`. -/
theorem derives_linRule {G : ListGrammar T} {A B : ℕ} {u v w : List T} :
    G.toGrammar.Derives (linRule A u B v).output (w.map .terminal) ↔
      ∃ x, w = u ++ x ++ v ∧ G.toGrammar.Derives [.nonterminal B] (x.map .terminal) :=
  _root_.Cslib.ForMathlib.ContextFreeGrammar.derives_terminal_nonterminal_terminal_iff

/-- A terminal rule `A → u` derives `w` iff `w = u`. -/
theorem derives_termRule {G : ListGrammar T} {A : ℕ} {u w : List T} :
    G.toGrammar.Derives (termRule A u).output (w.map .terminal) ↔ w = u :=
  (_root_.ContextFreeGrammar.derives_map_terminal_iff (w := u)).trans
    ⟨fun h => List.map_injective_iff.mpr (fun _ _ => Symbol.terminal.inj) h, fun h => h ▸ rfl⟩

/-- Context-free rules as pairs of a left-hand side and a right-hand side. -/
@[expose] def _root_.Cslib.ForMathlib.ContextFreeRule.equivProd {N : Type*} :
    ContextFreeRule T N ≃ N × List (Symbol T N) where
  toFun r := (r.input, r.output)
  invFun p := ⟨p.1, p.2⟩

/-- `ListGrammar T` as pairs of an initial nonterminal and a list of rules. -/
@[expose] def equivProd : ListGrammar T ≃ ℕ × List (ContextFreeRule T ℕ) where
  toFun G := (G.initial, G.rules)
  invFun p := ⟨p.1, p.2⟩

/-- Rules are encoded as pairs of a left-hand side and a right-hand side. -/
instance [Primcodable T] {N : Type*} [Primcodable N] : Primcodable (ContextFreeRule T N) :=
  Primcodable.ofEquiv _ Cslib.ForMathlib.ContextFreeRule.equivProd

/-- Grammars are encoded as pairs of the initial nonterminal and the list of rules. -/
instance [Primcodable T] : Primcodable (ListGrammar T) := Primcodable.ofEquiv _ equivProd

section Primrec

variable [Primcodable T]

/-- Building a rule from its sides is primitive recursive. -/
theorem _root_.Cslib.ForMathlib.ContextFreeRule.primrec₂_mk {N : Type*} [Primcodable N] :
    Primrec₂ (ContextFreeRule.mk : N → List (Symbol T N) → ContextFreeRule T N) :=
  Primrec.of_equiv_symm

/-- Building a grammar from its initial nonterminal and rules is primitive recursive. -/
theorem primrec₂_mk : Primrec₂ (ListGrammar.mk : ℕ → List (ContextFreeRule T ℕ) → _) :=
  Primrec.of_equiv_symm

/-- Building a linear rule `A → u B v` from `u` and `v` is primitive recursive. -/
theorem primrec₂_linRule (A B : ℕ) : Primrec₂ fun u v : List T => linRule A u B v :=
  have ht := (_root_.Cslib.ForMathlib.Symbol.primrec_terminal (N := ℕ) (T := T)).comp Primrec.snd
  _root_.Cslib.ForMathlib.ContextFreeRule.primrec₂_mk.comp (Primrec.const A)
    (Primrec.list_append.comp (Primrec.list_map Primrec.fst ht.to₂)
      (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_map Primrec.snd ht.to₂)))

/-- Building a terminal rule `A → u` from `u` is primitive recursive. -/
theorem primrec_termRule (A : ℕ) : Primrec fun u : List T => termRule A u :=
  _root_.Cslib.ForMathlib.ContextFreeRule.primrec₂_mk.comp (Primrec.const A)
    (Primrec.list_map Primrec.id
      ((_root_.Cslib.ForMathlib.Symbol.primrec_terminal (N := ℕ)).comp Primrec.snd).to₂)

end Primrec

/-! ### Homomorphic images -/

variable {U : Type*}

/-- The image of `G` under the homomorphism `φ`: every terminal `a` in a rule right-hand side is
replaced by the terminals of `φ [a]` (`substSym`). -/
def mapHom (φ : _root_.Language.Hom T U) (G : ListGrammar T) : ListGrammar U :=
  ⟨G.initial, G.rules.map fun r => ⟨r.input, r.output.flatMap (substSym φ)⟩⟩

/-- The image grammar `G.mapHom φ` generates the image under `φ` of the language of `G`. -/
theorem language_mapHom (φ : _root_.Language.Hom T U) (G : ListGrammar T) :
    (G.mapHom φ).toGrammar.language = G.toGrammar.language.image φ := by
  classical
  rw [← language_mapHomGrammar]
  simp only [mapHomGrammar, toGrammar, mapHom, List.toFinset_map]
  congr!

/-- The image of a linear grammar under a homomorphism is linear. -/
theorem isLinear_mapHom (φ : _root_.Language.Hom T U) {G : ListGrammar T}
    (hG : G.toGrammar.IsLinear) : (G.mapHom φ).toGrammar.IsLinear := by
  classical
  have hcount : ∀ u : List (Symbol T ℕ), nonterminalCount (u.flatMap (substSym φ)) =
      nonterminalCount u := by
    intro u
    induction u with
    | nil => rfl
    | cons s u ih => cases s <;> simp [substSym, ih]
  intro r hr
  obtain ⟨r', hr', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
  exact (hcount _).trans_le (hG r' (List.mem_toFinset.mpr hr'))

variable [Primcodable T] [Primcodable U]

/-- The image grammar under a homomorphism that is primitive recursive on letters is computed
primitive recursively. -/
theorem primrec_mapHom {φ : _root_.Language.Hom T U} (hφ : Primrec fun a => φ [a]) :
    Primrec (mapHom φ) := by
  have hs : Primrec (substSym (N := ℕ) φ) := by
    refine (Primrec.sumCasesOn Primrec.of_equiv
      (Primrec.list_map (hφ.comp Primrec.snd)
        ((Cslib.ForMathlib.Symbol.primrec_terminal).comp Primrec.snd).to₂).to₂
      (Primrec.list_cons.comp (Primrec.of_equiv_symm.comp (Primrec.sumInr.comp Primrec.snd))
        (Primrec.const [])).to₂).of_eq fun s => ?_
    cases s <;> rfl
  have hG : Primrec (equivProd : ListGrammar T ≃ _) := Primrec.of_equiv
  have hr : Primrec (Cslib.ForMathlib.ContextFreeRule.equivProd : ContextFreeRule T ℕ ≃ _) :=
    Primrec.of_equiv
  exact primrec₂_mk.comp (Primrec.fst.comp hG) (Primrec.list_map (Primrec.snd.comp hG)
    (Cslib.ForMathlib.ContextFreeRule.primrec₂_mk.comp (Primrec.fst.comp (hr.comp Primrec.snd))
      (Primrec.list_flatMap (Primrec.snd.comp (hr.comp Primrec.snd))
        (hs.comp Primrec.snd).to₂)).to₂)

end ListGrammar

end Cslib.Language
