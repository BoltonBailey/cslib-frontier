/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.PSCodes
public import CslibFrontier.Computability.Languages.Code.RegularFreeness

/-!
# Deciding bifix, 4-ps, outfix and uniform codes for regular languages

Table 9.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, p. 576] lists the
classes of bifix codes, 4-ps-codes and outfix codes as decidable for regular languages, and the
class of uniform codes as "always" decidable. For a finite DFA `M` over a finite alphabet this
module decides whether `M.accepts` is biprefix (from the prefix and suffix decision procedures),
a 4-ps-code (prefix-free or suffix-free, `isNPSCode_iff_of_four_le`), outfix-free, or uniform
(all its words have the same length). The predicates admit `{[]}`; for the table's convention
of codes in `X⁺`, also require `M.start ∉ M.accept`. The source assumes an alphabet with
`|X| > 1` [JurgensenKonstantinidis1997, p. 522]; the results here hold for every finite alphabet,
including empty and unary ones.

`M.accepts` fails to be outfix-free exactly when it contains words `u w` and `u v w` with `v`
nonempty. In automaton terms: from a state `p` reachable from the start state, some nonempty word
leads to a state `q` such that a common word `w` leads both `p` and `q` to accepting states
(`isOutfixFree_accepts_iff`).

`M.accepts` fails to be uniform exactly when it contains words `w` and `v a t` with
`|w| = |v|`. The automaton `zipDFA M` runs two copies of `M` on a word of letter pairs, so it
reads `w` and `v` simultaneously (`exists_forall_length_eq_accepts_iff`).

## Main results

* `Cslib.Language.isOutfixFree_accepts_iff`,
  `Cslib.Language.exists_forall_length_eq_accepts_iff`: the automaton characterizations.
* `Cslib.Language.instDecidableIsBiprefixAccepts`,
  `Cslib.Language.instDecidableIsNPSCodeAccepts`,
  `Cslib.Language.instDecidableIsOutfixFreeAccepts` and
  `Cslib.Language.decidableExistsForallLengthEqAccepts`: the decision procedures. The last is a
  `def`, not an instance, since an instance on `∃ n, …` would be tried for every
  `Decidable (∃ n : ℕ, _)` goal.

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

/-- Two copies of `M` running side by side on a word of letter pairs: the first copy reads the
first components and the second copy the second components. -/
@[expose] def zipDFA : DFA (α × α) (σ × σ) where
  step s ab := (M.step s.1 ab.1, M.step s.2 ab.2)
  start := (M.start, M.start)
  accept := {s | s.1 ∈ M.accept ∧ s.2 ∈ M.accept}

/-- `zipDFA M` runs `M` on the first components and, independently, on the second. -/
theorem evalFrom_zipDFA (p q : σ) (l : List (α × α)) :
    (zipDFA M).evalFrom (p, q) l =
      (M.evalFrom p (l.map Prod.fst), M.evalFrom q (l.map Prod.snd)) := by
  induction l generalizing p q with
  | nil => rfl
  | cons ab l ih => exact ih _ _

/-- All words of `M.accepts` have the same length iff no word of letter pairs leads the first copy
of `M` to acceptance and the second copy to a state that accepts some nonempty word. -/
theorem exists_forall_length_eq_accepts_iff :
    (∃ n, ∀ w ∈ M.accepts, w.length = n) ↔ ¬ReachesFrom (zipDFA M) (M.start, M.start)
      (fun s => s.1 ∈ M.accept ∧ ∃ a : α, ReachesFrom M (M.step s.2 a) (· ∈ M.accept)) := by
  constructor
  · rintro ⟨n, hn⟩ ⟨l, hl⟩
    rw [evalFrom_zipDFA] at hl
    obtain ⟨hw, a, t, hv⟩ := hl
    have hv' : l.map Prod.snd ++ a :: t ∈ M.accepts := by
      rw [mem_accepts, eval, evalFrom_of_append, evalFrom_cons]
      exact hv
    have h₁ := hn _ hw
    have h₂ := hn _ hv'
    simp only [List.length_map, List.length_append, List.length_cons] at h₁ h₂
    omega
  · intro h
    have hle : ∀ w ∈ M.accepts, ∀ v ∈ M.accepts, v.length ≤ w.length := by
      intro w hw v hv
      by_contra hlt
      obtain ⟨a, t, ht⟩ := List.exists_cons_of_ne_nil (l := v.drop w.length)
        (by rw [Ne, List.drop_eq_nil_iff]; omega)
      refine h ⟨w.zip (v.take w.length), ?_⟩
      rw [evalFrom_zipDFA, List.map_fst_zip (by simp; omega), List.map_snd_zip (by simp)]
      refine ⟨hw, a, t, ?_⟩
      rw [← evalFrom_cons, ← ht, ← evalFrom_of_append, List.take_append_drop]
      exact hv
    by_cases hK : ∃ w, w ∈ M.accepts
    · obtain ⟨w, hw⟩ := hK
      exact ⟨w.length, fun v hv => le_antisymm (hle w hw v hv) (hle v hv w hw)⟩
    · exact ⟨0, fun w hw => (hK ⟨w, hw⟩).elim⟩

variable [Fintype α] [Fintype σ] [DecidableEq σ] [DecidablePred (· ∈ M.accept)]

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is a
biprefix language. The predicate admits `{[]}`. -/
instance instDecidableIsBiprefixAccepts : Decidable (IsBiprefix M.accepts) :=
  instDecidableAnd (dp := instDecidableIsPrefixFreeAccepts M)
    (dq := instDecidableIsSuffixFreeAccepts M)

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is a
4-ps-code, and more generally an `n`-ps-code for `n ≥ 4`. The predicate admits `{[]}`. -/
instance instDecidableIsNPSCodeAccepts (n : ℕ) : Decidable (IsNPSCode (n + 4) M.accepts) :=
  decidable_of_iff _ (isNPSCode_iff_of_four_le (by omega)).symm

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is
outfix-free. The predicate admits `{[]}`. -/
instance instDecidableIsOutfixFreeAccepts : Decidable (IsOutfixFree M.accepts) :=
  decidable_of_iff _ (isOutfixFree_accepts_iff M).symm

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is
uniform, that is, whether all of its words have the same length (the class `L_u`, p. 554). The
table lists this class as "always" decidable; this is the instance for regular languages. The
predicate admits `{[]}` and the empty language. -/
def decidableExistsForallLengthEqAccepts :
    Decidable (∃ n, ∀ w ∈ M.accepts, w.length = n) :=
  decidable_of_iff _ (exists_forall_length_eq_accepts_iff M).symm

end Cslib.Language
