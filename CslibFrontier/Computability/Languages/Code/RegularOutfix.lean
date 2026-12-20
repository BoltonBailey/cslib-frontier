/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.RegularFreeness

/-!
# Deciding bifix and outfix codes for regular languages

Table 9.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, p. 576] lists the
classes of bifix codes and outfix codes as decidable for regular languages. For a finite DFA `M`
over a finite alphabet this module decides whether `M.accepts` is biprefix (from the prefix and
suffix decision procedures) and whether it is outfix-free. Both predicates admit `{[]}`; for
the table's convention of codes in `X⁺`, also require `M.start ∉ M.accept`. The source assumes
an alphabet with `|X| > 1` [JurgensenKonstantinidis1997, p. 522]; the results here hold for
every finite alphabet, including empty and unary ones.

`M.accepts` fails to be outfix-free exactly when it contains words `u w` and `u v w` with `v`
nonempty. In automaton terms: from a state `p` reachable from the start state, some nonempty word
leads to a state `q` such that a common word `w` leads both `p` and `q` to accepting states
(`isOutfixFree_accepts_iff`).

## Main results

* `Cslib.Language.isOutfixFree_accepts_iff`: the product-automaton characterization.
* `Cslib.Language.instDecidableIsBiprefixAccepts` and
  `Cslib.Language.instDecidableIsOutfixFreeAccepts`: the two decision procedures.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open DFA
open Cslib.ForMathlib.DFA (ReachesFrom evalFrom_inter)

variable {α : Type*} {σ : Type*} (M : DFA α σ)

/-- `M.accepts` is outfix-free iff no state `p` reachable from the start state reaches, through a
nonempty word, a state `q` such that some word leads both `p` and `q` to accepting states. -/
theorem isOutfixFree_accepts_iff :
    IsOutfixFree M.accepts ↔ ∀ p : σ, ReachesFrom M M.start (· = p) → ∀ a : α, ∀ q : σ,
      ReachesFrom M (M.step p a) (· = q) →
      ¬ReachesFrom (M.inter M) (p, q) (fun s => s.1 ∈ M.accept ∧ s.2 ∈ M.accept) := by
  constructor
  · rintro h _ ⟨u, rfl⟩ a _ ⟨v, rfl⟩ ⟨w, hw⟩
    rw [evalFrom_inter] at hw
    have hx : u ++ w ∈ M.accepts := by
      rw [mem_accepts, eval, evalFrom_of_append]
      exact hw.1
    have hy : u ++ a :: v ++ w ∈ M.accepts := by
      rw [mem_accepts, eval, evalFrom_of_append, evalFrom_of_append, evalFrom_cons]
      exact hw.2
    have := congrArg List.length (h _ hx _ hy ⟨u, a :: v, w, rfl, rfl⟩)
    simp at this
    omega
  · rintro h x hx y hy ⟨u, v, w, rfl, rfl⟩
    rcases v with _ | ⟨a, v⟩
    · simp
    · replace hx : M.eval (u ++ w) ∈ M.accept := hx
      replace hy : M.eval (u ++ a :: v ++ w) ∈ M.accept := hy
      rw [eval, evalFrom_of_append] at hx
      rw [eval, evalFrom_of_append, evalFrom_of_append, evalFrom_cons] at hy
      refine (h _ ⟨u, rfl⟩ a _ ⟨v, rfl⟩ ⟨w, ?_⟩).elim
      rw [evalFrom_inter]
      exact ⟨hx, hy⟩

variable [Fintype α] [Fintype σ] [DecidableEq σ] [DecidablePred (· ∈ M.accept)]

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is a
biprefix language. The predicate admits `{[]}`. -/
instance instDecidableIsBiprefixAccepts : Decidable (IsBiprefix M.accepts) :=
  instDecidableAnd (dp := instDecidableIsPrefixFreeAccepts M)
    (dq := instDecidableIsSuffixFreeAccepts M)

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is
outfix-free. The predicate admits `{[]}`. -/
instance instDecidableIsOutfixFreeAccepts : Decidable (IsOutfixFree M.accepts) :=
  decidable_of_iff _ (isOutfixFree_accepts_iff M).symm

end Cslib.Language
