/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.PSCodes
public import CslibFrontier.Computability.Languages.Code.RegularTransMonoid

/-!
# Deciding 2-ps-codes and 3-ps-codes for regular languages

Table 9.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, p. 576] lists the
classes `𝓛_{2-ps}` and `𝓛_{3-ps}` of `2`- and `3`-ps-codes (defined on pp. 550–551) as decidable
for regular languages, citing [49]. This module proves these two entries: for a finite DFA `M`
over a finite alphabet, it is decidable whether `M.accepts` is a `2`-ps-code or a `3`-ps-code.
The case `n ≥ 4` is `instDecidableIsNPSCodeAccepts`. The table gives no procedure; the
procedures here are this formalization's own.

Both properties fail exactly when a few words, related by concatenation, lie in `M.accepts`
(`isNPSCode_two_iff_forall_wordPow`, `isNPSCode_three_iff_forall_append`). Whether a word lies in
`M.accepts` depends only on its image in the transition monoid `M.TransMonoid`, so the decision
procedures quantify over the finitely many pairs of a transition and a flag telling whether the
word is nonempty (`wordTransFinset`). The condition for `2`-ps-codes also involves the powers
`(ab)ᵏ`; the states reached on them form the orbit of `M.start` under one transition, which is
explored by a one-letter automaton (`iterateDFA`). These helpers live in
`CslibFrontier.Computability.Languages.Code.RegularTransMonoid`.

`IsNPSCode` admits `{[]}`; for the table's convention of codes in `X⁺`, also require
`M.start ∉ M.accept`. The source assumes an alphabet with `|X| > 1`
[JurgensenKonstantinidis1997, p. 522]; the results here hold for every finite alphabet,
including empty and unary ones.

## Main results

* `Cslib.Language.isNPSCode_two_accepts_iff`, `Cslib.Language.isNPSCode_three_accepts_iff`:
  the characterizations through the transition monoid.
* `Cslib.Language.instDecidableIsNPSCodeTwoAccepts`,
  `Cslib.Language.instDecidableIsNPSCodeThreeAccepts`: the decision procedures.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open DFA
open Cslib.ForMathlib.DFA (ReachesFrom)

variable {α σ : Type*}

private theorem append_ne_nil_iff_or (x y : List α) :
    x ++ y ≠ [] ↔ (decide (x ≠ []) || decide (y ≠ [])) = true := by
  by_cases hx : x = [] <;> simp [hx]

variable [Fintype α] [Fintype σ] [DecidableEq σ] (M : DFA α σ)

/-- `M.accepts` is a `2`-ps-code iff for no transitions `A`, `B` of words `a`, `b` with `ab`
nonempty does the orbit of `M.start` under `A * B` contain a state `s` such that both `A` and
`A * B * A` lead `s` to acceptance. This is `isNPSCode_two_iff_forall_wordPow` read in the
transition monoid, where `s` is the state reached on `(ab)ᵏ`. -/
theorem isNPSCode_two_accepts_iff :
    IsNPSCode 2 M.accepts ↔ ∀ a A, (a, A) ∈ wordTransFinset M → ∀ b B,
      (b, B) ∈ wordTransFinset M → (a || b) = true →
        ¬ReachesFrom (iterateDFA (A * B).val M.start) M.start
          (fun s => A.val s ∈ M.accept ∧ A.val ((A * B).val s) ∈ M.accept) := by
  have key : ∀ (a b : List α) (k : ℕ),
      Combinatorics.Words.wordPow (a ++ b) k ++ a ∈ M.accepts ↔
        (M.wordToTrans a).val ((M.wordToTrans (a ++ b)).val^[k] M.start) ∈ M.accept := by
    intro a b k
    change M.evalFrom M.start (Combinatorics.Words.wordPow (a ++ b) k ++ a) ∈ M.accept ↔ _
    rw [evalFrom_of_append, evalFrom_wordPow M]
    rfl
  refine (isNPSCode_two_iff_forall_wordPow (L := M.accepts)).trans ?_
  constructor
  · intro h a A hA b B hB hab hr
    obtain ⟨x, rfl, rfl⟩ := (mem_wordTransFinset_iff M a A).mp hA
    obtain ⟨y, rfl, rfl⟩ := (mem_wordTransFinset_iff M b B).mp hB
    rw [reachesFrom_iterateDFA_iff, ← M.wordToTrans_append] at hr
    obtain ⟨k, h1, h2⟩ := hr
    refine h x y ((append_ne_nil_iff_or x y).mpr hab) k ((key x y k).mpr h1)
      ((key x y (k + 1)).mpr ?_)
    rwa [Function.iterate_succ_apply']
  · intro h x y hxy k h1 h2
    refine h _ _ ((mem_wordTransFinset_iff M _ _).mpr ⟨x, rfl, rfl⟩) _ _
      ((mem_wordTransFinset_iff M _ _).mpr ⟨y, rfl, rfl⟩) ((append_ne_nil_iff_or x y).mp hxy) ?_
    rw [reachesFrom_iterateDFA_iff, ← M.wordToTrans_append]
    refine ⟨k, (key x y k).mp h1, ?_⟩
    have := (key x y (k + 1)).mp h2
    rwa [Function.iterate_succ_apply'] at this

/-- `M.accepts` is a `3`-ps-code iff it is a `2`-ps-code and for no transitions `X`, `Y`, `Z` of
words `x`, `y`, `z` (with nonemptiness flags `a`, `b`, `c`) does one of the patterns of
`isNPSCode_three_iff_forall_append` occur, membership of `xyz` in `M.accepts` being read off as
`(X * Y * Z).val M.start ∈ M.accept`. -/
theorem isNPSCode_three_accepts_iff :
    IsNPSCode 3 M.accepts ↔ IsNPSCode 2 M.accepts ∧ ∀ a X, (a, X) ∈ wordTransFinset M →
      ∀ b Y, (b, Y) ∈ wordTransFinset M → ∀ c Z, (c, Z) ∈ wordTransFinset M →
        ((a || b) = true → (b || c) = true → X.val M.start ∈ M.accept →
          Z.val M.start ∈ M.accept → (X * Y * Z).val M.start ∉ M.accept) ∧
        (a = true → c = true → Y.val M.start ∈ M.accept →
          (X * Y * Z).val M.start ∈ M.accept →
            (X * Y).val M.start ∉ M.accept ∧ (Y * Z).val M.start ∉ M.accept) ∧
        (a = true → c = true → (X * Y).val M.start ∈ M.accept →
          (Y * Z).val M.start ∈ M.accept →
            Y.val M.start ∉ M.accept ∧ (X * Y * Z).val M.start ∉ M.accept) := by
  refine (isNPSCode_three_iff_forall_append (L := M.accepts)).trans ?_
  refine and_congr_right fun _ => ⟨fun h a X hX b Y hY c Z hZ => ?_, fun h x y z => ?_⟩
  · obtain ⟨x, rfl, rfl⟩ := (mem_wordTransFinset_iff M a X).mp hX
    obtain ⟨y, rfl, rfl⟩ := (mem_wordTransFinset_iff M b Y).mp hY
    obtain ⟨z, rfl, rfl⟩ := (mem_wordTransFinset_iff M c Z).mp hZ
    simp only [← M.wordToTrans_append, ← M.mem_accepts_iff_wordToTrans, ← append_ne_nil_iff_or,
      decide_eq_true_eq]
    exact h x y z
  · have := h _ _ ((mem_wordTransFinset_iff M _ _).mpr ⟨x, rfl, rfl⟩) _ _
      ((mem_wordTransFinset_iff M _ _).mpr ⟨y, rfl, rfl⟩) _ _
      ((mem_wordTransFinset_iff M _ _).mpr ⟨z, rfl, rfl⟩)
    simp only [← M.wordToTrans_append, ← M.mem_accepts_iff_wordToTrans, ← append_ne_nil_iff_or,
      decide_eq_true_eq] at this
    exact this

variable [DecidablePred (· ∈ M.accept)]

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is a
`2`-ps-code. The predicate admits `{[]}`. -/
instance instDecidableIsNPSCodeTwoAccepts : Decidable (IsNPSCode 2 M.accepts) :=
  decidable_of_iff _ (isNPSCode_two_accepts_iff M).symm

-- The nested quantifiers of `isNPSCode_three_accepts_iff` exceed the default instance size limit.
set_option synthInstance.maxSize 1024 in
/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is a
`3`-ps-code. The predicate admits `{[]}`. -/
instance instDecidableIsNPSCodeThreeAccepts : Decidable (IsNPSCode 3 M.accepts) :=
  decidable_of_iff _ (isNPSCode_three_accepts_iff M).symm

end Cslib.Language
