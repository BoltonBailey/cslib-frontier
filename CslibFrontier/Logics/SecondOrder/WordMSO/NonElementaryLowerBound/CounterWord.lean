/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Automata.DA.Basic
public import Cslib.Computability.Automata.EpsilonNA.Basic
public import CslibFrontier.Foundations.Data.Nat.LogStar
public import Mathlib.Computability.DFA
import Cslib.Computability.Automata.DA.ToNA
import Cslib.Computability.Automata.EpsilonNA.ToNA

/-!
# Fooling-set lower bounds and counter-tree word encodings

General Glaister–Shallit fooling-set state lower bounds for NFAs, ε-NFAs, and DFAs, together with
the five-letter counter alphabet `CounterSym` and recursive level-`k` counter-tree encodings
`encWord k x` of `Nat.twoTower (k + 1)` distinct values [Stockmeyer–Meyer][StockmeyerMeyer1973],
[Reinhardt][Reinhardt2002], [Glaister–Shallit][GlaisterShallit1996].
-/

public section

namespace Cslib.Automata

open Acceptor

/-- **Fooling-set lower bound for NFAs** ([Glaister–Shallit][GlaisterShallit1996]): if pairs
`(u i, v i)` satisfy `u i ++ v i ∈ Acceptor.language na` for every `i : ι`, and for every `i ≠ j`
at least one of `u i ++ v j` or `u j ++ v i` is rejected, then every finite-state NFA recognizing
the language has at least `Fintype.card ι` states. -/
theorem NA.FinAcc.card_le_of_foolingSet {Q Sym ι : Type*} [Fintype ι] [Fintype Q]
    (na : NA.FinAcc Q Sym) (u v : ι → List Sym)
    (hdiag : ∀ i, u i ++ v i ∈ language na)
    (hoff : ∀ i j, i ≠ j → u i ++ v j ∉ language na ∨ u j ++ v i ∉ language na) :
    Fintype.card ι ≤ Fintype.card Q := by
  have hmid : ∀ i, ∃ q : Q, (∃ s ∈ na.start, na.MTr s (u i) q) ∧
      (∃ s' ∈ na.accept, na.MTr q (v i) s') := fun i => by
    obtain ⟨s, hs, s', hs', hm⟩ := hdiag i
    obtain ⟨q, h1, h2⟩ := LTS.MTr.split hm
    exact ⟨q, ⟨s, hs, h1⟩, ⟨s', hs', h2⟩⟩
  choose mid hmid_left hmid_right using hmid
  refine Fintype.card_le_of_injective mid fun i j hij => ?_
  by_contra hne
  obtain ⟨s₁, hs₁, hm₁⟩ := hmid_left i
  obtain ⟨t₂, ht₂, hn₂⟩ := hmid_right j
  obtain ⟨s₂, hs₂, hm₂⟩ := hmid_left j
  obtain ⟨t₁, ht₁, hn₁⟩ := hmid_right i
  exact (hoff i j hne).elim
    (fun hbad => hbad ⟨s₁, hs₁, t₂, ht₂, hm₁.comp _ (hij ▸ hn₂)⟩)
    (fun hbad => hbad ⟨s₂, hs₂, t₁, ht₁, hm₂.comp _ (hij.symm ▸ hn₁)⟩)

/-- **Fooling-set lower bound for ε-NFAs**: transferred to `NA.FinAcc` with the same state
type via `εNA.FinAcc.toNAFinAcc`. -/
theorem εNA.FinAcc.card_le_of_foolingSet {Q Sym ι : Type*} [Fintype ι] [Fintype Q]
    (enfa : εNA.FinAcc Q Sym) (u v : ι → List Sym)
    (hdiag : ∀ i, u i ++ v i ∈ language enfa)
    (hoff : ∀ i j, i ≠ j → u i ++ v j ∉ language enfa ∨ u j ++ v i ∉ language enfa) :
    Fintype.card ι ≤ Fintype.card Q := by
  rw [← εNA.FinAcc.toNAFinAcc_language_eq (a := enfa)] at hdiag hoff
  exact NA.FinAcc.card_le_of_foolingSet enfa.toNAFinAcc u v hdiag hoff

/-- **Fooling-set lower bound for DFAs** (`DA.FinAcc`): transferred to `NA.FinAcc` via
`DA.FinAcc.toNAFinAcc`. -/
theorem DA.FinAcc.card_le_of_foolingSet {Q Sym ι : Type*} [Fintype ι] [Fintype Q]
    (dfa : DA.FinAcc Q Sym) (u v : ι → List Sym)
    (hdiag : ∀ i, u i ++ v i ∈ language dfa)
    (hoff : ∀ i j, i ≠ j → u i ++ v j ∉ language dfa ∨ u j ++ v i ∉ language dfa) :
    Fintype.card ι ≤ Fintype.card Q := by
  rw [← DA.FinAcc.toNAFinAcc_language_eq (a := dfa)] at hdiag hoff
  exact NA.FinAcc.card_le_of_foolingSet dfa.toNAFinAcc u v hdiag hoff

/-- **Fooling-set lower bound for Mathlib `DFA`s.** -/
theorem dfa_card_le_of_foolingSet {Q Sym ι : Type*} [Fintype ι] [Fintype Q]
    (dfa : DFA Sym Q) (u v : ι → List Sym)
    (hdiag : ∀ i, u i ++ v i ∈ dfa.accepts)
    (hoff : ∀ i j, i ≠ j → u i ++ v j ∉ dfa.accepts ∨ u j ++ v i ∉ dfa.accepts) :
    Fintype.card ι ≤ Fintype.card Q :=
  DA.FinAcc.card_le_of_foolingSet ⟨⟨⟨dfa.step⟩, dfa.start⟩, dfa.accept⟩ u v hdiag hoff

end Cslib.Automata

namespace Cslib.Logic.WordMSO

/-- Fixed five-letter alphabet for the Stockmeyer–Meyer / Reinhardt counter languages: binary
digits `0` and `1`, chunk separator `|`, unary level-tag `a`, and outer/middle delimiter `#`. -/
inductive CounterSym : Type
  | bit0 : CounterSym
  | bit1 : CounterSym
  | bar  : CounterSym
  | mark : CounterSym
  | hash : CounterSym
  deriving DecidableEq

instance : Fintype CounterSym where
  elems := {.bit0, .bit1, .bar, .mark, .hash}
  complete x := by cases x <;> decide

/-- Binary digit symbol for a Boolean. -/
@[expose] def bitSym : Bool → CounterSym
  | false => .bit0
  | true  => .bit1

/-- `bitSym` is injective. -/
theorem bitSym_inj {b₁ b₂ : Bool} (h : bitSym b₁ = bitSym b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> first | rfl | cases h

/-- No binary digit symbol equals `.mark`. -/
@[simp] theorem bitSym_ne_mark (b : Bool) : bitSym b ≠ .mark := by cases b <;> decide

/-- No binary digit symbol equals `.bar`. -/
@[simp] theorem bitSym_ne_bar (b : Bool) : bitSym b ≠ .bar := by cases b <;> decide

/-- No binary digit symbol equals `.hash`. -/
@[simp] theorem bitSym_ne_hash (b : Bool) : bitSym b ≠ .hash := by cases b <;> decide

/-- Canonical word encoding of `x : Fin (Nat.twoTower (k + 1))` at level `k`. At `k = 0` it is a
single bit; at `k + 1` it lists all `Nat.twoTower (k + 1)` addresses `i` in order, each prefixed
by the level-`(k + 1)` header `[bar] ++ replicate (k + 1) mark ++ [bitSym (x.testBit i)]`. -/
@[expose] def encWord : (k : ℕ) → Fin (Nat.twoTower (k + 1)) → List CounterSym
  | 0, x => [bitSym (x.val.testBit 0)]
  | k + 1, x => (List.finRange (Nat.twoTower (k + 1))).flatMap fun i =>
      [.bar] ++ List.replicate (k + 1) .mark ++ [bitSym (x.val.testBit i.val)] ++ encWord k i

/-- Left fooling word `[#] ++ encWord k u ++ [#]`. -/
@[expose] def counterLeft (k : ℕ) (u : Fin (Nat.twoTower (k + 1))) : List CounterSym :=
  [.hash] ++ encWord k u ++ [.hash]

/-- Right fooling word `encWord k v ++ [#]`. -/
@[expose] def counterRight (k : ℕ) (v : Fin (Nat.twoTower (k + 1))) : List CounterSym :=
  encWord k v ++ [.hash]

end Cslib.Logic.WordMSO
