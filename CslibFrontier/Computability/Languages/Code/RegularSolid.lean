/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.CommaFree
public import CslibFrontier.Computability.Languages.Code.RegularFreeness

/-!
# Deciding solid and comma-free codes for regular languages

Table 9.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, p. 576] lists the
class `L_solid` of solid codes and the classes `L_inter_n` of intercodes of index `n` as
decidable for regular languages. The intercodes of index `1` are the comma-free codes
[JurgensenKonstantinidis1997, p. 554]. This module proves the solid-code entry and the `n = 1`
case of the intercode entry: for a finite DFA `M` over a finite alphabet, it is decidable whether
`M.accepts` is overlap-free, a solid code, or comma-free.

Solid codes are the overlap-free infix codes of nonempty words. Overlap-freeness fails exactly
when some words `u₁ u₂` and `u₂ u₃` with nonempty `u₁, u₂, u₃` are accepted; this is a
reachability condition on `M` and the product `M.inter M` (`isOverlapFree_accepts_iff`).
Comma-free codes are the infix codes of nonempty words without straddling occurrences
`w₁ v₁, v₁ v₂, v₂ w₂` (`isCommaFree_iff_straddle`); the straddling pattern is again a nested
reachability condition (`isCommaFree_accepts_iff`).

The overlap-free predicate admits `[]`; the solid and comma-free predicates exclude it. The
source assumes an alphabet with `|X| > 1` [JurgensenKonstantinidis1997, p. 522]; the results here
hold for every finite alphabet.

## Main results

* `Cslib.Language.isOverlapFree_accepts_iff`, `Cslib.Language.isCommaFree_accepts_iff`:
  automaton characterizations.
* `Cslib.Language.instDecidableIsOverlapFreeAccepts`,
  `Cslib.Language.instDecidableIsSolidAccepts`, `Cslib.Language.instDecidableIsCommaFreeAccepts`:
  the decision procedures.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open DFA
open Cslib.ForMathlib.DFA (ReachesFrom evalFrom_inter)

variable {α : Type*} {σ : Type*} (M : DFA α σ)

/-- `M.accepts` is overlap-free iff, after a nonempty word `u₁`, no nonempty word `u₂` leads both
`M` (continuing after `u₁`) and a fresh copy of `M` to states such that the first accepts and the
second reaches acceptance through a nonempty word `u₃`. -/
theorem isOverlapFree_accepts_iff :
    IsOverlapFree M.accepts ↔ ∀ a : α, ∀ p : σ, ReachesFrom M (M.step M.start a) (· = p) →
      ∀ b : α, ¬ReachesFrom (M.inter M) (M.step p b, M.step M.start b)
        (fun s => s.1 ∈ M.accept ∧ ∃ c : α, ReachesFrom M (M.step s.2 c) (· ∈ M.accept)) := by
  constructor
  · rintro h a _ ⟨s, rfl⟩ b ⟨v, hv⟩
    rw [evalFrom_inter] at hv
    obtain ⟨h₁, c, t, h₂⟩ := hv
    refine h (a :: s) (b :: v) (c :: t) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      (List.cons_ne_nil _ _) ?_ ?_
    · change M.evalFrom M.start _ ∈ M.accept
      simpa only [evalFrom_of_append, evalFrom_cons] using h₁
    · change M.evalFrom M.start _ ∈ M.accept
      simpa only [evalFrom_of_append, evalFrom_cons] using h₂
  · intro h u₁ u₂ u₃ h₁ h₂ h₃ hx hy
    obtain ⟨a, s, rfl⟩ := List.exists_cons_of_ne_nil h₁
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil h₂
    obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil h₃
    replace hx : M.evalFrom M.start ((a :: s) ++ (b :: v)) ∈ M.accept := hx
    replace hy : M.evalFrom M.start ((b :: v) ++ (c :: t)) ∈ M.accept := hy
    simp only [evalFrom_of_append, evalFrom_cons] at hx hy
    refine h a _ ⟨s, rfl⟩ b ⟨v, ?_⟩
    rw [evalFrom_inter]
    exact ⟨hx, c, t, hy⟩

/-- `M.accepts` is comma-free iff it excludes the empty word, is infix-free, and has no straddling
occurrence `w₁ v₁, v₁ v₂, v₂ w₂` of accepted words with nonempty `w₁, v₁, v₂, w₂`. The straddle is
read by three overlapping runs of `M`: on `w₁ v₁`, on `v₁ v₂` and on `v₂ w₂`. -/
theorem isCommaFree_accepts_iff :
    IsCommaFree M.accepts ↔ M.start ∉ M.accept ∧ IsInfixFree M.accepts ∧
      ∀ a : α, ∀ p : σ, ReachesFrom M (M.step M.start a) (· = p) →
        ∀ b : α, ¬ReachesFrom (M.inter M) (M.step p b, M.step M.start b)
          (fun s => s.1 ∈ M.accept ∧
            ∃ c : α, ReachesFrom (M.inter M) (M.step s.2 c, M.step M.start c)
              (fun t => t.1 ∈ M.accept ∧
                ∃ d : α, ReachesFrom M (M.step t.2 d) (· ∈ M.accept))) := by
  refine isCommaFree_iff_straddle.trans ?_
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro h a _ ⟨s, rfl⟩ b ⟨v, hv⟩
    rw [evalFrom_inter] at hv
    obtain ⟨h₁, c, t, ht⟩ := hv
    rw [evalFrom_inter] at ht
    obtain ⟨h₂, d, x, h₃⟩ := ht
    refine h (a :: s) (b :: v) (c :: t) (d :: x) (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
      (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) ?_ ?_ ?_
    all_goals
      change M.evalFrom M.start _ ∈ M.accept
      simpa only [evalFrom_of_append, evalFrom_cons] using ‹_›
  · intro h w₁ v₁ v₂ w₂ h₁ h₂ h₃ h₄ hx hy hz
    obtain ⟨a, s, rfl⟩ := List.exists_cons_of_ne_nil h₁
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil h₂
    obtain ⟨c, t, rfl⟩ := List.exists_cons_of_ne_nil h₃
    obtain ⟨d, x, rfl⟩ := List.exists_cons_of_ne_nil h₄
    replace hx : M.evalFrom M.start ((a :: s) ++ (b :: v)) ∈ M.accept := hx
    replace hy : M.evalFrom M.start ((b :: v) ++ (c :: t)) ∈ M.accept := hy
    replace hz : M.evalFrom M.start ((c :: t) ++ (d :: x)) ∈ M.accept := hz
    simp only [evalFrom_of_append, evalFrom_cons] at hx hy hz
    refine h a _ ⟨s, rfl⟩ b ⟨v, ?_⟩
    rw [evalFrom_inter]
    refine ⟨hx, c, t, ?_⟩
    rw [evalFrom_inter]
    exact ⟨hy, d, x, hz⟩

variable [Fintype α] [Fintype σ] [DecidableEq σ] [DecidablePred (· ∈ M.accept)]

/-- It is decidable whether a regular language is overlap-free. The predicate admits `[]`. -/
instance instDecidableIsOverlapFreeAccepts : Decidable (IsOverlapFree M.accepts) :=
  decidable_of_iff _ (isOverlapFree_accepts_iff M).symm

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is a
solid code. -/
instance instDecidableIsSolidAccepts : Decidable (IsSolid M.accepts) :=
  decidable_of_iff (M.start ∉ M.accept ∧ IsInfixFree M.accepts ∧ IsOverlapFree M.accepts) Iff.rfl

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is
comma-free, that is, an intercode of index `1` (the `n = 1` case of the `L_inter_n` row). -/
instance instDecidableIsCommaFreeAccepts : Decidable (IsCommaFree M.accepts) :=
  decidable_of_iff _ (isCommaFree_accepts_iff M).symm

end Cslib.Language
