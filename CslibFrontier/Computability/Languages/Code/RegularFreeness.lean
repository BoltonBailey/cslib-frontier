/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Hierarchy
public import CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid
public import Mathlib.Data.Fintype.Prod

/-!
# Deciding prefix, suffix and infix codes for regular languages

Table 9.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, p. 576] lists the
classes of prefix codes, suffix codes and infix codes as decidable for regular languages. This
module proves these three entries: for a finite DFA `M` over a finite alphabet, it is decidable
whether `M.accepts` is prefix-free, suffix-free or infix-free. These predicates admit
`{[]}`; for the table's convention of codes in `X⁺`, also require `M.start ∉ M.accept`. The
source assumes an alphabet with `|X| > 1` [JurgensenKonstantinidis1997, p. 522]; the results here
hold for every finite alphabet, including empty and unary ones.

Each property fails exactly when some pattern of states can be reached, so the decision
procedures quantify over the finitely many states and use decidable reachability
(`Cslib.ForMathlib.DFA.ReachesFrom`). For instance, `M.accepts` is prefix-free exactly when no
accepting state that can be reached from the start state can reach an accepting state again
through a nonempty word (`isPrefixFree_accepts_iff`). Suffix and infix conditions run two copies
of `M` in parallel (`Cslib.ForMathlib.DFA.evalFrom_inter`).

## Main results

* `Cslib.Language.isPrefixFree_accepts_iff`, `Cslib.Language.isSuffixFree_accepts_iff`,
  `Cslib.Language.isInfixFree_accepts_iff`: automaton characterizations.
* `Cslib.Language.instDecidableIsPrefixFreeAccepts`,
  `Cslib.Language.instDecidableIsSuffixFreeAccepts`,
  `Cslib.Language.instDecidableIsInfixFreeAccepts`: the three decidability results.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open InformationTheory DFA
open Cslib.ForMathlib.DFA (ReachesFrom evalFrom_inter)

variable {α : Type*} {σ : Type*} (M : DFA α σ)

private theorem eval_append' (x y : List α) : M.eval (x ++ y) = M.evalFrom (M.eval x) y :=
  M.evalFrom_of_append _ _ _

/-- `M.accepts` is prefix-free iff no accepting state reachable from the start state reaches an
accepting state through a nonempty word. -/
theorem isPrefixFree_accepts_iff :
    IsPrefixFree M.accepts ↔ ∀ q : σ, ReachesFrom M M.start (· = q) → q ∈ M.accept →
      ∀ a : α, ¬ ReachesFrom M (M.step q a) (· ∈ M.accept) := by
  constructor
  · rintro h _ ⟨u, rfl⟩ hu a ⟨v, hv⟩
    have hy : u ++ a :: v ∈ M.accepts := by
      rw [mem_accepts, eval_append']
      exact hv
    have := congrArg List.length (h u hu _ hy (List.prefix_append _ _))
    simp at this
  · rintro h x hx y hy ⟨t, rfl⟩
    rcases t with _ | ⟨a, v⟩
    · simp
    · replace hy : M.eval (x ++ a :: v) ∈ M.accept := hy
      rw [eval_append'] at hy
      exact (h _ ⟨x, rfl⟩ hx a ⟨v, hy⟩).elim

/-- `M.accepts` is suffix-free iff no state `p` reachable through a nonempty word has a word that
leads both the start state and `p` to accepting states. -/
theorem isSuffixFree_accepts_iff :
    IsSuffixFree M.accepts ↔ ∀ a : α, ∀ p : σ, ReachesFrom M (M.step M.start a) (· = p) →
      ¬ ReachesFrom (M.inter M) (M.start, p) (fun s => s.1 ∈ M.accept ∧ s.2 ∈ M.accept) := by
  constructor
  · rintro h a _ ⟨u, rfl⟩ ⟨x, hx⟩
    rw [evalFrom_inter] at hx
    have hy : (a :: u) ++ x ∈ M.accepts := by
      rw [mem_accepts, eval_append']
      exact hx.2
    have := congrArg List.length (h x hx.1 _ hy (List.suffix_append _ _))
    simp at this
    omega
  · rintro h x hx y hy ⟨t, rfl⟩
    rcases t with _ | ⟨a, u⟩
    · simp
    · replace hy : M.eval (a :: u ++ x) ∈ M.accept := hy
      rw [eval_append'] at hy
      refine (h a _ ⟨u, rfl⟩ ⟨x, ?_⟩).elim
      rw [evalFrom_inter]
      exact ⟨hx, hy⟩

/-- `M.accepts` is infix-free iff it is prefix-free and there is no accepted word that occurs
after a nonempty prefix of another accepted word. The latter condition is tested by running two
copies of `M` on the occurrence and checking whether the later copy can still reach acceptance. -/
theorem isInfixFree_accepts_iff :
    IsInfixFree M.accepts ↔ IsPrefixFree M.accepts ∧
      ∀ a : α, ∀ p : σ, ReachesFrom M (M.step M.start a) (· = p) →
        ¬ ReachesFrom (M.inter M) (M.start, p)
          (fun (first, second) => first ∈ M.accept ∧ ReachesFrom M second (· ∈ M.accept)) := by
  constructor
  · intro h
    refine ⟨h.isBiprefix.1, ?_⟩
    rintro a _ ⟨s, rfl⟩ ⟨x, hx⟩
    rw [evalFrom_inter] at hx
    obtain ⟨hx, t, ht⟩ := hx
    have hy : (a :: s) ++ x ++ t ∈ M.accepts := by
      rw [mem_accepts, eval_append', eval_append']
      exact ht
    have heq := congrArg List.length (h x hx _ hy ⟨a :: s, t, rfl⟩)
    simp only [List.length_append, List.length_cons] at heq
    omega
  · rintro ⟨hprefix, h⟩ x hx y hy ⟨s, t, rfl⟩
    rcases s with _ | ⟨a, s⟩
    · exact hprefix x hx _ hy (by simp)
    · replace hy : M.eval ((a :: s) ++ x ++ t) ∈ M.accept := hy
      rw [eval_append', eval_append'] at hy
      refine (h a _ ⟨s, rfl⟩ ⟨x, ?_⟩).elim
      rw [evalFrom_inter]
      exact ⟨hx, t, hy⟩

variable [Fintype α] [Fintype σ] [DecidableEq σ] [DecidablePred (· ∈ M.accept)]

/-- Jürgensen–Konstantinidis, Table 9.1: it is decidable whether a regular language is a prefix
code (prefix-free). -/
instance instDecidableIsPrefixFreeAccepts : Decidable (IsPrefixFree M.accepts) :=
  decidable_of_iff _ (isPrefixFree_accepts_iff M).symm

/-- Jürgensen–Konstantinidis, Table 9.1: it is decidable whether a regular language is a suffix
code (suffix-free). -/
instance instDecidableIsSuffixFreeAccepts : Decidable (IsSuffixFree M.accepts) :=
  decidable_of_iff _ (isSuffixFree_accepts_iff M).symm

/-- Jürgensen–Konstantinidis, Table 9.1: it is decidable whether a regular language is an infix
code (infix-free). -/
instance instDecidableIsInfixFreeAccepts : Decidable (IsInfixFree M.accepts) :=
  decidable_of_iff _ (isInfixFree_accepts_iff M).symm

end Cslib.Language
