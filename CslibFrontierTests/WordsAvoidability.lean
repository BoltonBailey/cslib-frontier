/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module

import CslibFrontier.Foundations.Combinatorics.Words.SquareFree
import CslibFrontier.Foundations.Combinatorics.Words.Avoidability
import CslibFrontier.Foundations.Combinatorics.Words.Zimin
import Mathlib.Tactic.IntervalCases

/-!
# Combinatorics on words: checked client instances

Exercises the public module interface of `SquareFree`, `Avoidability`, and `Zimin` under ordinary
`import` (without `import all`):
* Positive and negative instances of `IsSquareFree`, `leechWord_zero`, `leechWord_succ`,
  `IsSquareFree.flatMap_leechBlock`, and `exists_isSquareFree_length`.
* Positive and negative instances of `Reflects`, `IsUnavoidableFor` (via `isUnavoidableFor_iff` on
  languages other than `Set.univ`), `IsUnavoidable` (via `isUnavoidable_iff`), and `IsAvoidable`.
* Non-adjacent alternating-chain witness (`HasAlternatingChain [2, 0, 1, 2, 1] 0 0` with
  `¬ ([0, 0] <:+: [2, 0, 1, 2, 1])`) contrasted with a free-letter witness (`IsFreeLetter` for `1`
  in the same word), and positive/negative `IsFreeSet` instances.
* Positive and negative instances of `IsFreeSetReducible` and `IsBEMReducible` (including a
  square-free avoidable word `[0, 1, 2, 0, 2, 1]` with no free letter) and the main `Zimin.lean`
  endpoints (`exists_reflects_ziminWord`, `isUnavoidable_iff_exists_reflects_ziminWord`,
  `isUnavoidable_iff_isFreeSetReducible`, `isUnavoidable_iff_isBEMReducible`,
  `IsUnavoidable.exists_isFreeLetter`, and `IsUnavoidable.length_le_two_pow_fintypeCard_sub_one`).
-/

set_option linter.privateModule false

open Cslib.Word

/-! ### Square-free words and Leech's morphism -/

/-- The `0`-th and `1`-st iterated Leech words unfold via `leechWord_zero` and `leechWord_succ`. -/
example : leechWord 0 = [0] := leechWord_zero

example : leechWord 1 = leechBlock 0 := by
  rw [leechWord_succ, leechWord_zero]
  simp

example : IsSquareFree (leechWord 1) := isSquareFree_leechWord 1

example : ∃ w : List (Fin 3), w.length = 100 ∧ IsSquareFree w :=
  exists_isSquareFree_length 100

/-- Positive concrete `IsSquareFree` instance: `[0, 1, 2, 0, 2, 1] : List (Fin 3)`. -/
private theorem isSquareFree_012021 : IsSquareFree ([0, 1, 2, 0, 2, 1] : List (Fin 3)) := by
  rw [isSquareFree_iff_forall_slice]
  intro i k hk hik
  have hk' : k ≤ 3 := by simp at hik; omega
  have hi' : i ≤ 4 := by simp at hik; omega
  interval_cases k <;> interval_cases i <;> simp at hik <;>
    first
    | (refine ⟨0, by omega, ?_⟩; simp only [Nat.add_zero, List.getElem_cons_zero,
        List.getElem_cons_succ]; decide)
    | (refine ⟨1, by omega, ?_⟩; simp only [List.getElem_cons_zero,
        List.getElem_cons_succ]; decide)

/-- Negative concrete `IsSquareFree` instances: a length-`2` square and a length-`4` square. -/
example : ¬ IsSquareFree ([0, 0] : List (Fin 3)) :=
  not_isSquareFree_of_pair_infix (List.infix_refl _)

example : ¬ IsSquareFree ([0, 1, 2, 1, 2] : List (Fin 3)) := by
  rw [isSquareFree_iff]
  push Not
  exact ⟨[1, 2], List.cons_ne_nil _ _, ⟨[0], [], rfl⟩⟩

/-! ### Reflection and avoidability interface -/

/-- Positive `Reflects` instance via a non-erasing substitution. -/
example : Reflects ([0, 1, 2, 1, 0] : List ℕ) [0, 1, 0] := by
  rw [reflects_iff]
  refine ⟨fun n ↦ if n = 0 then [0] else [1, 2, 1], ?_, ⟨[], [], by decide⟩⟩
  intro a _
  dsimp only
  split_ifs <;> exact List.cons_ne_nil _ _

/-- Negative `Reflects` instances: host word too short, and `[0, 0]` in a square-free word. -/
example : ¬ Reflects ([0, 1] : List ℕ) [0, 1, 2] := by
  intro h
  have := h.length_le
  simp at this

example : ¬ Reflects ([0, 1, 2, 0, 2, 1] : List (Fin 3)) ([0, 0] : List ℕ) := by
  intro h
  rcases reflects_iff.mp h with ⟨φ, hφ, hinf⟩
  have hsq : φ 0 ++ φ 0 <:+: ([0, 1, 2, 0, 2, 1] : List (Fin 3)) := by
    simpa [List.flatMap_cons, List.flatMap_nil] using hinf
  exact isSquareFree_iff.mp isSquareFree_012021 (φ 0) (hφ 0 (by simp)) hsq

/-- `IsUnavoidableFor` unfolds via `isUnavoidableFor_iff` on non-`Set.univ` languages. -/
example : IsUnavoidableFor ({([0, 1] : List (Fin 2)), [1, 0]} : Set (List (Fin 2))) [0, 0] := by
  rw [isUnavoidableFor_iff]
  exact ((Set.finite_singleton _).union (Set.finite_singleton _)).subset fun _ hv ↦ hv.1

/-- Over the infinite language of ternary square-free words, `[0, 0]` is not unavoidable. -/
example : ¬ IsUnavoidableFor {v : List (Fin 3) | IsSquareFree v} ([0, 0] : List ℕ) := by
  rw [isUnavoidableFor_iff]
  intro hfin
  refine infinite_setOf_isSquareFree (hfin.subset ?_)
  intro v hv
  refine ⟨hv, fun href ↦ ?_⟩
  rcases reflects_iff.mp href with ⟨φ, hφ, hinf⟩
  have hsq : φ 0 ++ φ 0 <:+: v := by
    simpa [List.flatMap_cons, List.flatMap_nil] using hinf
  exact isSquareFree_iff.mp hv (φ 0) (hφ 0 (by simp)) hsq

/-- `IsUnavoidable` unfolds via `isUnavoidable_iff` for external importers. -/
example : IsUnavoidableFor (Set.univ : Set (List (Fin 3))) (ziminWord 2) :=
  isUnavoidable_iff.mp (isUnavoidable_ziminWord 2) 3

/-- Positive and negative `IsUnavoidable` / `IsAvoidable` instances. -/
example : IsUnavoidable ([0, 1, 0] : List ℕ) := by
  have h : ziminWord 2 = [0, 1, 0] := by
    rw [ziminWord_succ, ziminWord_succ, ziminWord_zero]
    rfl
  simpa [h] using isUnavoidable_ziminWord 2

example : IsAvoidable ([0, 0] : List ℕ) :=
  isAvoidable_of_pair_infix (List.infix_refl _)

/-! ### Alternating chains, free letters, and free sets -/

/-- Non-adjacent alternating-chain witness: in `w = [2, 0, 1, 2, 1]`, `[0, 0]` is not a factor,
yet `HasAlternatingChain w 0 0` holds via `0 → 2` (shared right neighbor `1`) and `[2, 0] <:+: w`,
so `0` is not a free letter. -/
private theorem not_pair_00_20121 : ¬ (([0, 0] : List ℕ) <:+: [2, 0, 1, 2, 1]) := by
  decide

private theorem hasAlternatingChain_00_20121 :
    HasAlternatingChain ([2, 0, 1, 2, 1] : List ℕ) 0 0 := by
  rw [hasAlternatingChain_iff_reflTransGen]
  refine ⟨2, Relation.ReflTransGen.single ?_, ⟨[], [1, 2, 1], rfl⟩⟩
  rw [sameRightNeighbor_iff]
  exact ⟨1, ⟨[2], [2, 1], rfl⟩, ⟨[2, 0, 1], [], rfl⟩⟩

example : ¬ (([0, 0] : List ℕ) <:+: [2, 0, 1, 2, 1]) ∧
    HasAlternatingChain ([2, 0, 1, 2, 1] : List ℕ) 0 0 ∧
    ¬ IsFreeLetter ([2, 0, 1, 2, 1] : List ℕ) 0 :=
  ⟨not_pair_00_20121, hasAlternatingChain_00_20121,
    fun h ↦ (isFreeLetter_iff.mp h).2 hasAlternatingChain_00_20121⟩

/-- Free-letter witness in the same word `[2, 0, 1, 2, 1]`: `1` has unique right neighbor `2`
(which only follows `1`) and `[1, 1]` does not occur, so `IsFreeLetter [2, 0, 1, 2, 1] 1`. -/
private theorem isFreeLetter_1_20121 : IsFreeLetter ([2, 0, 1, 2, 1] : List ℕ) 1 := by
  rw [isFreeLetter_iff]
  refine ⟨by decide, fun hchain ↦ ?_⟩
  rcases hasAlternatingChain_iff_reflTransGen.mp hchain with ⟨b, h1b, hb1⟩
  have hpair : ∀ {a d : ℕ}, ([a, d] : List ℕ) <:+: [2, 0, 1, 2, 1] →
      (a = 2 ∧ d = 0) ∨ (a = 0 ∧ d = 1) ∨ (a = 1 ∧ d = 2) ∨ (a = 2 ∧ d = 1) := by
    intro a d ⟨s, t, hst⟩
    have hlen := congrArg List.length hst
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    rcases s with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | s⟩⟩⟩ <;>
      simp only [List.nil_append, List.cons_append, List.cons.injEq,
        List.length_cons] at hst hlen <;> omega
  have hb_eq : ∀ u : ℕ, Relation.ReflTransGen (SameRightNeighbor [2, 0, 1, 2, 1]) 1 u → u = 1 := by
    intro u hu
    induction hu with
    | refl => rfl
    | @tail u₁ u₂ _ hstep ih =>
      subst ih
      rcases sameRightNeighbor_iff.mp hstep with ⟨c, h1c, hu₂c⟩
      have hc := hpair h1c
      have hu := hpair hu₂c
      omega
  rw [hb_eq b h1b] at hb1
  exact absurd hb1 (by decide)

/-- Positive and negative `IsFreeSet` instances on `[0, 1, 2] : List ℕ`. -/
private theorem isFreeSet_02_012 : IsFreeSet ([0, 1, 2] : List ℕ) {0, 2} := by
  rw [isFreeSet_iff]
  intro x hx y hy hchain
  rcases hasAlternatingChain_iff_reflTransGen.mp hchain with ⟨b, hxb, hby⟩
  have hpair : ∀ {a d : ℕ}, ([a, d] : List ℕ) <:+: [0, 1, 2] →
      (a = 0 ∧ d = 1) ∨ (a = 1 ∧ d = 2) := by
    intro a d ⟨s, t, hst⟩
    have hlen := congrArg List.length hst
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    rcases s with _ | ⟨_, _ | s⟩ <;>
      simp only [List.nil_append, List.cons_append, List.cons.injEq,
        List.length_cons] at hst hlen <;> omega
  have hxb_eq : ∀ u : ℕ, Relation.ReflTransGen (SameRightNeighbor [0, 1, 2]) x u → x = u := by
    intro u hu
    induction hu with
    | refl => rfl
    | @tail u₁ u₂ _ hstep ih =>
      rcases sameRightNeighbor_iff.mp hstep with ⟨c, h1, h2⟩
      have hc1 := hpair h1
      have hc2 := hpair h2
      omega
  rw [← hxb_eq b hxb] at hby
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact absurd hby (by decide)

example : ¬ IsFreeSet ([0, 1, 2] : List ℕ) {0, 1} := by
  intro h
  exact h.not_pair_infix (by simp) (by simp) ⟨[], [2], rfl⟩

/-! ### Reducibility and `Zimin.lean` headline endpoints -/

/-- Positive `IsFreeSetReducible` instance using a multi-letter free set `{0, 2}` on `[0, 1, 2]`. -/
private theorem isFreeSetReducible_012 : IsFreeSetReducible ([0, 1, 2] : List ℕ) := by
  refine IsFreeSetReducible.delete_freeSet isFreeSet_02_012 ?_
  have hdel : deleteLetters ({0, 2} : Set ℕ) [0, 1, 2] = [1] := by
    rw [deleteLetters_cons_of_mem (by simp), deleteLetters_cons_of_not_mem (by simp),
      deleteLetters_cons_of_mem (by simp), deleteLetters_nil]
  rw [hdel]
  have h1 : IsFreeSet ([1] : List ℕ) {1} := by
    rw [isFreeSet_iff]
    intro x _ y _ hchain
    rcases hasAlternatingChain_iff_reflTransGen.mp hchain with ⟨b, _, hby⟩
    have := hby.length_le
    simp at this
  refine IsFreeSetReducible.delete_freeSet h1 ?_
  rw [deleteLetters_cons_of_mem (by simp), deleteLetters_nil]
  exact IsFreeSetReducible.nil

/-- Positive `IsBEMReducible` instance on `[2, 0, 1, 2, 1]`, reducing via `delete_freeLetter`. -/
private theorem isBEMReducible_20121 : IsBEMReducible ([2, 0, 1, 2, 1] : List ℕ) := by
  refine IsBEMReducible.delete_freeLetter isFreeLetter_1_20121 ?_
  have hdel1 : deleteLetter 1 ([2, 0, 1, 2, 1] : List ℕ) = [2, 0, 2] := by
    rw [deleteLetter_eq_filter]; decide
  rw [hdel1]
  have h2_free : IsFreeLetter ([2, 0, 2] : List ℕ) 2 := by
    rw [isFreeLetter_iff]
    refine ⟨by decide, fun hchain ↦ ?_⟩
    rcases hasAlternatingChain_iff_reflTransGen.mp hchain with ⟨b, h2b, hb2⟩
    have hpair : ∀ {a d : ℕ}, ([a, d] : List ℕ) <:+: [2, 0, 2] →
        (a = 2 ∧ d = 0) ∨ (a = 0 ∧ d = 2) := by
      intro a d ⟨s, t, hst⟩
      have hlen := congrArg List.length hst
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      rcases s with _ | ⟨_, _ | s⟩ <;>
        simp only [List.nil_append, List.cons_append, List.cons.injEq,
          List.length_cons] at hst hlen <;> omega
    have hstep_eq : ∀ u : ℕ, Relation.ReflTransGen (SameRightNeighbor [2, 0, 2]) 2 u → u = 2 := by
      intro u hu
      induction hu with
      | refl => rfl
      | @tail u₁ u₂ _ hstep ih =>
        subst ih
        rcases sameRightNeighbor_iff.mp hstep with ⟨c, h2c, hu₂c⟩
        have hc := hpair h2c
        have hu := hpair hu₂c
        omega
    rw [hstep_eq b h2b] at hb2
    exact absurd hb2 (by decide)
  refine IsBEMReducible.delete_freeLetter h2_free ?_
  have hdel2 : deleteLetter 2 ([2, 0, 2] : List ℕ) = [0] := by
    rw [deleteLetter_eq_filter]; decide
  rw [hdel2]
  have h0_free : IsFreeLetter ([0] : List ℕ) 0 := by
    rw [isFreeLetter_iff]
    refine ⟨by simp, fun hchain ↦ ?_⟩
    rcases hasAlternatingChain_iff_reflTransGen.mp hchain with ⟨b, _, hb0⟩
    have := hb0.length_le
    simp at this
  refine IsBEMReducible.delete_freeLetter h0_free ?_
  rw [deleteLetter_cons_eq, deleteLetter_nil]
  exact IsBEMReducible.nil

/-- Exercising the four-way equivalence on `[2, 0, 1, 2, 1]` and `[0, 1, 2]`. -/
example : IsUnavoidable ([2, 0, 1, 2, 1] : List ℕ) :=
  isUnavoidable_iff_isBEMReducible.mpr isBEMReducible_20121

example : ∃ k : ℕ, Reflects (ziminWord k) ([2, 0, 1, 2, 1] : List ℕ) :=
  (isUnavoidable_iff_isBEMReducible.mpr isBEMReducible_20121).exists_reflects_ziminWord

example : IsUnavoidable ([0, 1, 2] : List ℕ) ∧ IsBEMReducible ([0, 1, 2] : List ℕ) ∧
    ∃ k : ℕ, Reflects (ziminWord k) ([0, 1, 2] : List ℕ) :=
  let hu := isUnavoidable_iff_isFreeSetReducible.mpr isFreeSetReducible_012
  ⟨hu, isUnavoidable_iff_isBEMReducible.mp hu,
    isUnavoidable_iff_exists_reflects_ziminWord.mp hu⟩

/-- Negative `IsFreeSetReducible` / `IsBEMReducible` / `IsUnavoidable` instance without any
adjacent repeated letter: in the square-free word `w = [0, 1, 2, 0, 2, 1] : List (Fin 3)`, every
letter has an alternating chain back to itself, so `w` has no free letter and is avoidable. -/
private theorem not_isUnavoidable_012021 :
    ¬ IsUnavoidable ([0, 1, 2, 0, 2, 1] : List (Fin 3)) := by
  intro hu
  obtain ⟨x, hx⟩ := hu.exists_isFreeLetter (List.cons_ne_nil _ _)
  have h02 : SameRightNeighbor ([0, 1, 2, 0, 2, 1] : List (Fin 3)) 0 2 :=
    sameRightNeighbor_iff.mpr ⟨1, ⟨[], [2, 0, 2, 1], rfl⟩, ⟨[0, 1, 2, 0], [], rfl⟩⟩
  have h10 : SameRightNeighbor ([0, 1, 2, 0, 2, 1] : List (Fin 3)) 1 0 :=
    sameRightNeighbor_iff.mpr ⟨2, ⟨[0], [0, 2, 1], rfl⟩, ⟨[0, 1, 2], [1], rfl⟩⟩
  have h01 : SameRightNeighbor ([0, 1, 2, 0, 2, 1] : List (Fin 3)) 0 1 :=
    sameRightNeighbor_iff.mpr ⟨2, ⟨[0, 1, 2], [1], rfl⟩, ⟨[0], [0, 2, 1], rfl⟩⟩
  have h20 : SameRightNeighbor ([0, 1, 2, 0, 2, 1] : List (Fin 3)) 2 0 :=
    sameRightNeighbor_iff.mpr ⟨1, ⟨[0, 1, 2, 0], [], rfl⟩, ⟨[], [2, 0, 2, 1], rfl⟩⟩
  have hchain : HasAlternatingChain ([0, 1, 2, 0, 2, 1] : List (Fin 3)) x x := by
    rw [hasAlternatingChain_iff_reflTransGen]
    rcases x with ⟨_ | _ | _ | k, hk⟩
    · exact ⟨2, Relation.ReflTransGen.single h02, ⟨[0, 1], [2, 1], rfl⟩⟩
    · exact ⟨0, Relation.ReflTransGen.single h10, ⟨[], [2, 0, 2, 1], rfl⟩⟩
    · exact ⟨1, (Relation.ReflTransGen.single h20).tail h01, ⟨[0], [0, 2, 1], rfl⟩⟩
    · omega
  exact (isFreeLetter_iff.mp hx).2 hchain

example : IsAvoidable ([0, 1, 2, 0, 2, 1] : List (Fin 3)) ∧
    ¬ IsFreeSetReducible ([0, 1, 2, 0, 2, 1] : List (Fin 3)) ∧
    ¬ IsBEMReducible ([0, 1, 2, 0, 2, 1] : List (Fin 3)) :=
  ⟨isAvoidable_iff.mpr not_isUnavoidable_012021,
    fun h ↦ not_isUnavoidable_012021 (isUnavoidable_iff_isFreeSetReducible.mpr h),
    fun h ↦ not_isUnavoidable_012021 (isUnavoidable_iff_isBEMReducible.mpr h)⟩

/-- Length-bound endpoint: any ternary pattern of length `8` exceeds `2 ^ 3 - 1 = 7` and is
therefore avoidable. -/
example (w : List (Fin 3)) (hw : w.length = 8) : IsAvoidable w := by
  rw [isAvoidable_iff]
  intro hu
  have hle := hu.length_le_two_pow_fintypeCard_sub_one
  simp [hw] at hle
