/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.NCodes
public import CslibFrontier.Computability.Languages.Code.RegularTransMonoid

/-!
# Deciding 2-codes for regular languages

Table 9.1 of Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §9, p. 576] lists the
class `𝓛_{2-code}` of `2`-codes (defined on p. 549) as decidable for regular languages, citing
[48]. This module proves that entry: for a finite DFA `M` over a finite alphabet, it is decidable
whether `M.accepts` is a `2`-code. The table gives no procedure; the procedure here is this
formalization's own.

By the characterization on p. 549 (`isNCode_two_iff_primitive`), a language without the empty
word is a `2`-code iff it contains at most one power of each primitive word. Equivalently
(`isNCode_two_iff_wordPow`), no nonempty word `w` has two positive powers `wᵐ`, `wⁿ` with
`m < n` in the language. Whether `wᵏ` lies in `M.accepts` depends only on the transition `T` of
`w` in the transition monoid `M.TransMonoid`: it holds iff `T.val^[k] M.start` is accepting. The
procedure therefore ranges over the finitely many transitions of nonempty words
(`wordTransFinset`) and, for each, explores the orbit of `M.start` under `T.val` twice with the
one-letter automaton `iterateDFA`: once for an accepting state `T.val^[m] M.start` with `m > 0`,
and once more from there for a later accepting state.

The source assumes an alphabet with `|X| > 1` [JurgensenKonstantinidis1997, p. 522]; the results
here hold for every finite alphabet. As in the chapter, a `2`-code does not contain the empty
word.

## Main results

* `Cslib.Language.isNCode_two_accepts_iff`: the characterization through the transition monoid.
* `Cslib.Language.instDecidableIsNCodeTwoAccepts`: the decision procedure.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

public section

namespace Cslib.Language

open DFA Cslib.Combinatorics.Words
open Cslib.ForMathlib.DFA (ReachesFrom)

variable {α σ : Type*} [Fintype α] [Fintype σ] [DecidableEq σ] (M : DFA α σ)

/-- `M.accepts` is a `2`-code iff `M.start` is not accepting and, for no transition `T` of a
nonempty word `w`, the orbit of `M.start` under `T` contains an accepting state `T^[m] M.start`
with `m > 0` followed by a later accepting state `T^[n] M.start` with `n > m`. This is
`isNCode_two_iff_wordPow` read in the transition monoid, where `T^[k] M.start` is the state
reached on `wᵏ`. -/
theorem isNCode_two_accepts_iff :
    IsNCode 2 (M.accepts : Set (List α)) ↔ M.start ∉ M.accept ∧
      ∀ T, (true, T) ∈ wordTransFinset M →
        ¬ReachesFrom (iterateDFA T.val M.start) (T.val M.start)
          (fun s => s ∈ M.accept ∧
            ReachesFrom (iterateDFA T.val M.start) (T.val s) (· ∈ M.accept)) := by
  have key (w : List α) (k : ℕ) :
      wordPow w k ∈ M.accepts ↔ (M.wordToTrans w).val^[k] M.start ∈ M.accept := by
    change M.evalFrom M.start (wordPow w k) ∈ M.accept ↔ _
    rw [evalFrom_wordPow]
    rfl
  refine isNCode_two_iff_wordPow.trans ?_
  refine and_congr Iff.rfl ⟨fun h T hT hr => ?_, fun h w hw m n hm hmn hwm hwn => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := (mem_wordTransFinset_iff M true T).mp hT
    obtain ⟨i, hi, hr⟩ := (reachesFrom_iterateDFA_iff _ _ _ _).mp hr
    obtain ⟨d, hd⟩ := (reachesFrom_iterateDFA_iff _ _ _ _).mp hr
    refine h w (by simpa using hw) (i + 1) (d + 1 + (i + 1)) (by omega) (by omega)
      ((key w _).mpr (by rwa [Function.iterate_succ_apply])) ((key w _).mpr ?_)
    rwa [Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_succ_apply]
  · refine h _ ((mem_wordTransFinset_iff M true _).mpr ⟨w, by simpa using hw, rfl⟩) ?_
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    have h1 := (key w _).mp hwm
    have h2 := (key w _).mp hwn
    rw [Nat.zero_add, Function.iterate_succ_apply] at h1
    rw [show 0 + i + 1 + d + 1 = d + 1 + (i + 1) by omega, Function.iterate_add_apply,
      Function.iterate_succ_apply, Function.iterate_succ_apply] at h2
    exact (reachesFrom_iterateDFA_iff _ _ _ _).mpr
      ⟨i, h1, (reachesFrom_iterateDFA_iff _ _ _ _).mpr ⟨d, h2⟩⟩

variable [DecidablePred (· ∈ M.accept)]

/-- **[JurgensenKonstantinidis1997, Table 9.1]** It is decidable whether a regular language is a
`2`-code. The table cites [48]; this procedure is our own. -/
instance instDecidableIsNCodeTwoAccepts : Decidable (IsNCode 2 (M.accepts : Set (List α))) :=
  decidable_of_iff _ (isNCode_two_accepts_iff M).symm

end Cslib.Language
