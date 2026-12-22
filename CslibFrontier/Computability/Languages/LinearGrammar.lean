/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Computability.SymbolPrimcodable
public import Mathlib.Computability.Primrec.List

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

## Main results

* `Cslib.ForMathlib.ContextFreeGrammar.derives_terminal_nonterminal_terminal_iff`: a sentential
  form `u B v` with terminal words `u`, `v` derives a terminal word `w` iff `w = u x v` with `B`
  deriving `x`.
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

variable [Primcodable T]

/-- Building a rule from its sides is primitive recursive. -/
theorem _root_.Cslib.ForMathlib.ContextFreeRule.primrec₂_mk {N : Type*} [Primcodable N] :
    Primrec₂ (ContextFreeRule.mk : N → List (Symbol T N) → ContextFreeRule T N) :=
  Primrec.of_equiv_symm

/-- Building a grammar from its initial nonterminal and rules is primitive recursive. -/
theorem primrec₂_mk : Primrec₂ (ListGrammar.mk : ℕ → List (ContextFreeRule T ℕ) → _) :=
  Primrec.of_equiv_symm

end ListGrammar

end Cslib.Language
