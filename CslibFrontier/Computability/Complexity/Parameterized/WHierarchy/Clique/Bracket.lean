/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Foundations.Data.Nat.LeastGreatest

/-!
# Brackets of selected positions

Fix `kk` positions `u 0 < u 1 < ⋯ < u (kk - 1)` of an input of length `n`; the input with those
positions set is the input with weight `kk` they select. A *bracket* is a list of pairs `(j, s)`,
read as "the `j`-th selected position is `s`". This file shows that brackets of bounded size
describe enough of the selected input for evaluating circuits of small depth, which is the core
of the reduction from weft-one circuits to `Clique`. Brackets, as lists of pairs, are this
library's formulation. Certifying an unselected position by the consecutive selected positions
around it follows the classical gap technique of the standard proof [DowneyFellows1999]
[FlumGrohe2006]; the locators have not been checked.

`know kk P s` is what the bracket `P` tells about position `s`: `some true` when `P` names `s`,
`some false` when `P` names two consecutive selected positions around `s` (or the first selected
position after `s`, or the last before it), and `none` otherwise. When the bracket is correct
these answers are right (`know_sound`). For every set `S` of positions there is a set of at most
`2 * S.card` indices whose correct bracket knows every position of `S` (`exists_cover`).

Two brackets are *consistent* (`consistent`) when their pairs are pairwise compatible
(`pairOk`): equal indices name equal positions, and indices and positions are in the same order.

## Main definitions

* `Cslib.Complexity.WCS.ToClique.know`: what a bracket tells about a position.
* `Cslib.Complexity.WCS.ToClique.pairOk`, `Cslib.Complexity.WCS.ToClique.consistent`:
  compatibility of pairs and consistency of brackets.

## Main results

* `Cslib.Complexity.WCS.ToClique.know_sound`: a correct bracket answers correctly.
* `Cslib.Complexity.WCS.ToClique.exists_cover`: few indices let a correct bracket know every
  position of a set.
* `Cslib.Complexity.WCS.ToClique.computableInPolyTime_know`,
  `Cslib.Complexity.WCS.ToClique.computableInPolyTime_consistent`: both tests are
  polynomial-time.

## References

* [R. G. Downey, M. R. Fellows, *Parameterized Complexity*][DowneyFellows1999]
* [J. Flum, M. Grohe, *Parameterized Complexity Theory*][FlumGrohe2006]
-/

@[expose] public section

namespace Cslib.Complexity.WCS.ToClique

open Turing.MultiTapeTM

/-! ### What a bracket knows -/

/-- What the bracket `P` tells about position `s` when `kk` positions are selected: `some true`
when `P` names `s`, `some false` when `P` shows that `s` is not selected, and `none`
otherwise. -/
def know (kk : ℕ) (P : List (ℕ × ℕ)) (s : ℕ) : Option Bool :=
  if P.any (fun p => p.2 == s) then some true
  else if kk = 0 then some false
  else if P.any (fun p => p.1 == 0 && decide (s < p.2)) then some false
  else if P.any (fun p => p.1 + 1 == kk && decide (p.2 < s)) then some false
  else if P.any (fun p => P.any fun q => q.1 == p.1 + 1 && decide (p.2 < s) && decide (s < q.2))
    then some false
  else none

/-- **A correct bracket answers correctly.** If the `kk` selected positions `u 0 < ⋯ < u (kk - 1)`
increase and every pair of `P` is correct, every answer of `know kk P` is right. -/
theorem know_sound {kk : ℕ} {u : ℕ → ℕ} (hu : StrictMonoOn u (Set.Iio kk))
    {P : List (ℕ × ℕ)} (hP : ∀ p ∈ P, p.1 < kk ∧ p.2 = u p.1) {s : ℕ} {b : Bool}
    (h : know kk P s = some b) : b = decide (∃ i < kk, u i = s) := by
  have hlt {i j} (hi : i < kk) (hj : j < kk) (h : u i < u j) : i < j := (hu.lt_iff_lt hi hj).1 h
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  unfold know at h
  split_ifs at h with h₁ h₂ h₃ h₄ h₅ <;> cases h <;>
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at * <;>
    grind

/-- **Two indices suffice for one position.** For every position `s` there are at most two
indices whose correct pairs make `know kk P s` defined. -/
theorem exists_pair_know (kk : ℕ) (u : ℕ → ℕ) (s : ℕ) :
    ∃ J : Finset ℕ, J.card ≤ 2 ∧ (∀ j ∈ J, j < kk) ∧
      ∀ P : List (ℕ × ℕ), (∀ j ∈ J, (j, u j) ∈ P) → know kk P s ≠ none := by
  suffices ∃ J : Finset ℕ, J.card ≤ 2 ∧ (∀ j ∈ J, j < kk) ∧
      ((∃ i ∈ J, u i = s) ∨ kk = 0 ∨ (0 ∈ J ∧ s < u 0) ∨
        (kk - 1 ∈ J ∧ u (kk - 1) < s) ∨ (∃ j ∈ J, j + 1 ∈ J ∧ u j < s ∧ s < u (j + 1))) by
    obtain ⟨J, hcard, hlt, h⟩ := this
    refine ⟨J, hcard, hlt, fun P hP => ?_⟩
    unfold know
    split_ifs <;> simp only [ne_eq, reduceCtorEq, not_false_eq_true, not_true_eq_false]
    grind [List.any_eq_true]
  by_cases hhit : ∃ i < kk, u i = s
  · obtain ⟨i, hi, rfl⟩ := hhit
    exact ⟨{i}, by simp, by simpa using hi, by simp⟩
  rcases Nat.eq_zero_or_pos kk with rfl | hk
  · exact ⟨∅, by simp, by simp, by simp⟩
  by_cases hlow : s < u 0
  · exact ⟨{0}, by simp, by simpa using hk, by simp [hlow]⟩
  by_cases hhigh : u (kk - 1) < s
  · exact ⟨{kk - 1}, by simp, by grind, by simp [hhigh]⟩
  obtain ⟨j₁, -, hj₁_lt, hj₀_le, hj₁_gt⟩ := Nat.exists_not_and_succ (P := (s < u ·))
    (Nat.zero_le (kk - 1)) hlow (by grind)
  exact ⟨{j₁, j₁ + 1}, Finset.card_le_two, by grind, by grind⟩

/-- **Covering a set of positions.** For every set `S` of positions there is a set of at most
`2 * S.card` indices whose correct pairs make `know kk P s` defined for every `s ∈ S`. -/
theorem exists_cover (kk : ℕ) (u : ℕ → ℕ) (S : Finset ℕ) :
    ∃ J : Finset ℕ, J.card ≤ 2 * S.card ∧ (∀ j ∈ J, j < kk) ∧
      ∀ P : List (ℕ × ℕ), (∀ j ∈ J, (j, u j) ∈ P) → ∀ s ∈ S, know kk P s ≠ none := by
  classical
  choose J hJcard hJlt hJknow using fun s => exists_pair_know kk u s
  exact ⟨S.biUnion J,
    (Finset.card_biUnion_le_card_mul S J 2 fun s _ => hJcard s).trans_eq (mul_comm _ _),
    fun j hj => (Finset.mem_biUnion.1 hj).elim fun s hs => hJlt s j hs.2,
    fun P hP s hs => hJknow s P fun j hj => hP j (Finset.mem_biUnion.2 ⟨s, hs, hj⟩)⟩

/-! ### Consistency -/

/-- Two pairs are compatible: equal indices name equal positions, and indices and positions are
in the same order. -/
def pairOk (p q : ℕ × ℕ) : Bool :=
  ((p.1 == q.1) == (p.2 == q.2)) && (decide (p.1 < q.1) == decide (p.2 < q.2))

theorem pairOk_iff (p q : ℕ × ℕ) :
    pairOk p q = true ↔ (p.1 = q.1 ↔ p.2 = q.2) ∧ (p.1 < q.1 ↔ p.2 < q.2) := by
  grind [pairOk]

/-- Two brackets are consistent when all their pairs are compatible. -/
def consistent (P Q : List (ℕ × ℕ)) : Bool :=
  P.all fun p => Q.all fun q => pairOk p q

theorem pairOk_comm (p q : ℕ × ℕ) : pairOk p q = pairOk q p :=
  Bool.eq_iff_iff.2 (by grind [pairOk_iff])

theorem consistent_iff {P Q : List (ℕ × ℕ)} :
    consistent P Q = true ↔ ∀ p ∈ P, ∀ q ∈ Q, pairOk p q = true := by
  simp only [consistent, List.all_eq_true]

theorem consistent_comm (P Q : List (ℕ × ℕ)) : consistent P Q = consistent Q P :=
  Bool.eq_iff_iff.2 (by grind [consistent_iff, pairOk_comm])

/-! ### Polynomial time -/

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- `know` is polynomial-time, with the count, the pairs and the position in unary. -/
theorem computableInPolyTime_know {kk s : γ → ℕ} {P : γ → List (ℕ × ℕ)}
    (hkk : ComputableInPolyTime kk encIn encUnary)
    (hP : ComputableInPolyTime P encIn (encList (encProd encUnary encUnary)))
    (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun a => know (kk a) (P a) (s a)) encIn (encSilentOption encBool) := by
  simp only [know, show ∀ n : ℕ, (n = 0) = ((n == 0) = true) from fun _ => propext beq_iff_eq.symm]
  fun_prop

/-- Consistency of brackets is polynomial-time, with the pairs in unary. -/
theorem computableInPolyTime_consistent {P Q : γ → List (ℕ × ℕ)}
    (hP : ComputableInPolyTime P encIn (encList (encProd encUnary encUnary)))
    (hQ : ComputableInPolyTime Q encIn (encList (encProd encUnary encUnary))) :
    ComputableInPolyTime (fun a => consistent (P a) (Q a)) encIn encBool := by
  fun_prop [consistent, pairOk]

end Cslib.Complexity.WCS.ToClique
