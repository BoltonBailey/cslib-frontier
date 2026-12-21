/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Data.Finset.Markov
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Few subsets meet a fixed set in few points

A uniformly random subset `x` of a finite set `S` meets a fixed `K ⊆ S` in about `#K / 2` points.
Weighting each subset `x` by `2 ^ #(K \ x)` gives total weight `3 ^ #K 2 ^ #(S \ K)`
(`Cslib.sum_powerset_two_pow_card_sdiff`), and every subset meeting `K` in at most `j` points has
weight at least `2 ^ (#K - j)`. So at most a `(3 / 4) ^ #K 2 ^ j` fraction of the subsets of `S`
meet `K` in at most `j` points (`Cslib.two_pow_mul_card_filter_card_inter_le`); for instance at
most a `(27 / 32) ^ r / 2` fraction meet a set of `3 r` points in fewer than `r` points. Weighting
by `2 ^ #x` instead bounds the subsets missing at most `j` points of `S`
(`Cslib.two_pow_mul_card_filter_card_sdiff_le`). This is the exponential-moment (Chernoff) bound
with the single weight `2` [Alon and Spencer, Appendix A][AlonSpencer2016], stated by counting; for
the subsets of `K` itself, Hoeffding's bound for fair coins
(`Cslib.BitString.card_filter_le_card_filter_sub_half_le`) is sharper.

A family of sets for which many points of `S` are avoided by most of its members inside `S` is
therefore small (`Cslib.four_mul_sum_card_filter_notMem_le`): by Markov's inequality, many of its
members meet the avoided points in few points, or miss few points of `S`. This is the counting
step of Razborov's corruption bound for disjointness [Razborov1992].

## Main results

* `Cslib.two_pow_mul_card_filter_card_inter_le`: few subsets of `S` meet `K` in few points.
* `Cslib.two_pow_mul_card_filter_card_sdiff_le`: few subsets of `S` miss few of its points.
* `Cslib.four_mul_sum_card_filter_notMem_le`: families avoiding many points are small.

## References

* [N. Alon and J. H. Spencer, *The Probabilistic Method*][AlonSpencer2016]
* [A. A. Razborov, *On the distributional complexity of disjointness*][Razborov1992]
-/

public section

namespace Cslib

open Finset

variable {U : Type*} [DecidableEq U]

/-- Weighting each subset `x` of `S` by `2 ^ #(K \ x)` gives total weight `3 ^ #K 2 ^ #(S \ K)`. -/
theorem sum_powerset_two_pow_card_sdiff {K S : Finset U} (hKS : K ⊆ S) :
    ∑ x ∈ S.powerset, 2 ^ #(K \ x) = 3 ^ #K * 2 ^ (#S - #K) := by
  have h := prod_add (fun _ => (1 : ℕ)) (fun i => if i ∈ K then 2 else 1) S
  simp only [prod_const_one, one_mul, mul_one, apply_ite (1 + ·), prod_ite, prod_const,
    filter_mem_eq_inter, inter_eq_right.mpr hKS, ← sdiff_eq_filter, card_sdiff_of_subset hKS,
    sdiff_inter_right_comm] at h
  exact h.symm

/-- Few subsets of `S` meet `K ⊆ S` in at most `j` points: `2 ^ (#K - j)` times their number is at
most `3 ^ #K 2 ^ #(S \ K)`. -/
theorem two_pow_mul_card_filter_card_inter_le {K S : Finset U} (hKS : K ⊆ S) (j : ℕ) :
    2 ^ (#K - j) * #{x ∈ S.powerset | #(K ∩ x) ≤ j} ≤ 3 ^ #K * 2 ^ (#S - #K) :=
  sum_powerset_two_pow_card_sdiff hKS ▸ mul_card_filter_le_sum _ _ _ fun x _ hx =>
    Nat.pow_le_pow_right two_pos (Nat.sub_le_of_le_add <|
      (card_sdiff_add_card_inter K x).symm.trans_le (Nat.add_le_add_left hx _))

/-- Few subsets of `S` miss at most `j` of its points: `2 ^ (#S - j)` times their number is at
most `3 ^ #S`. -/
theorem two_pow_mul_card_filter_card_sdiff_le (S : Finset U) (j : ℕ) :
    2 ^ (#S - j) * #{x ∈ S.powerset | #(S \ x) ≤ j} ≤ 3 ^ #S := by
  have h : ∑ x ∈ S.powerset, 2 ^ #x = 3 ^ #S := by simpa using sum_pow_mul_eq_add_pow (2 : ℕ) 1 S
  exact h ▸ mul_card_filter_le_sum _ _ _ fun x hx hj => Nat.pow_le_pow_right two_pos
    (Nat.sub_le_of_le_add <| (card_sdiff_add_card_eq_card (mem_powerset.mp hx)).symm.trans_le
      (Nat.add_comm j #x ▸ Nat.add_le_add_right hj #x))

/-! ### Families of sets that avoid many points -/

private theorem sum_card_filter_comm {α β : Type*} (s : Finset α) (t : Finset β)
    (p : α → β → Prop) [∀ a b, Decidable (p a b)] :
    ∑ a ∈ s, #{b ∈ t | p a b} = ∑ b ∈ t, #{a ∈ s | p a b} := by
  simp only [card_filter]
  exact sum_comm

private theorem mul_card_le_sum_add_filter {α : Type*} {s t : Finset α} (hst : s ⊆ t)
    (f : α → ℕ) (m : ℕ) :
    (m + 1) * #s ≤ ∑ x ∈ s, f x + (m + 1) * #{x ∈ t | f x ≤ m} := by
  have h1 := mul_card_filter_le_sum s (fun x => m + 1 ≤ f x) f fun _ _ => id
  have h2 := card_filter_add_card_filter_not (s := s) (fun x => m + 1 ≤ f x)
  have h3 : #{x ∈ s | ¬m + 1 ≤ f x} ≤ #{x ∈ t | f x ≤ m} :=
    card_le_card fun x hx => mem_filter.mpr ⟨hst (mem_filter.mp hx).1, by grind⟩
  nlinarith

/-- If `S` contains at least `3 * r` points `i` with `4 * #{x ∈ AS | i ∈ x} ≤ #AS`, where
`AS = A.filter (· ⊆ S)`, then `#AS * 32 ^ r ≤ 2 * 27 ^ r * 2 ^ #S`. -/
private theorem card_filter_subset_mul_pow_le (A : Finset (Finset U)) (S : Finset U) {r : ℕ}
    (hbad : 3 * r ≤ #{i ∈ S | 4 * #{x ∈ A.filter (· ⊆ S) | i ∈ x} ≤ #(A.filter (· ⊆ S))}) :
    #(A.filter (· ⊆ S)) * 32 ^ r ≤ 2 * 27 ^ r * 2 ^ #S := by
  set AS := A.filter (· ⊆ S)
  have hASsub : AS ⊆ S.powerset := fun x hx => mem_powerset.mpr (mem_filter.mp hx).2
  rcases r with _ | r
  · exact (Nat.mul_le_mul_right _
      ((card_le_card hASsub).trans_eq (card_powerset S))).trans (by omega)
  set m := r + 1 with hm
  obtain ⟨K, hKbad, hKcard⟩ := exists_subset_card_eq hbad
  have hKS : K ⊆ S := hKbad.trans (filter_subset _ _)
  have h4sum : 4 * ∑ x ∈ AS, #(K ∩ x) ≤ 3 * m * #AS := by
    rw [← show ∑ i ∈ K, #{x ∈ AS | i ∈ x} = ∑ x ∈ AS, #(K ∩ x) by
      simpa only [filter_mem_eq_inter] using sum_card_filter_comm K AS (· ∈ ·), mul_sum]
    exact (sum_le_sum fun i hi => (mem_filter.mp (hKbad hi)).2).trans_eq
      (by rw [sum_const, hKcard, smul_eq_mul])
  have hmarkov := mul_card_le_sum_add_filter hASsub (fun x => #(K ∩ x)) r
  have hcount := two_pow_mul_card_filter_card_inter_le hKS r
  rw [hKcard, show 3 * m - r = 2 * m + 1 by omega] at hcount
  have h1 := Nat.mul_le_mul_right (2 ^ (3 * m)) (Nat.mul_le_mul_left (2 ^ (2 * m + 1))
    (show #AS ≤ 4 * #{x ∈ S.powerset | #(K ∩ x) ≤ r} by nlinarith))
  have h2 := Nat.mul_le_mul_right (2 ^ (3 * m)) hcount
  rw [mul_assoc (3 ^ (3 * m)), ← pow_add, Nat.sub_add_cancel (hKcard ▸ card_le_card hKS)] at h2
  rw [show (32 : ℕ) ^ m = 2 ^ (2 * m) * 2 ^ (3 * m) by simp only [pow_mul, ← mul_pow]; norm_num,
    show (27 : ℕ) ^ m = 3 ^ (3 * m) by simp only [pow_mul]; norm_num]
  rw [pow_succ'] at h1 h2
  linarith

/-- In `ℝ`, the subsets of `S` missing at most `j` points number at most
`2 ^ #S * (2 ^ j * (3 / 4) ^ #S)`. -/
private theorem card_filter_card_sdiff_le_real (S : Finset U) (j : ℕ) :
    (#{x ∈ S.powerset | #(S \ x) ≤ j} : ℝ) ≤ 2 ^ #S * (2 ^ j * (3 / 4) ^ #S) := by
  have hcount : (2 : ℝ) ^ #S * #{x ∈ S.powerset | #(S \ x) ≤ j} ≤ 2 ^ j * 3 ^ #S := by
    have hpow : 2 ^ #S ≤ 2 ^ j * 2 ^ (#S - j) :=
      pow_add 2 j (#S - j) ▸ Nat.pow_le_pow_right two_pos (by omega)
    exact_mod_cast (Nat.mul_le_mul_right _ hpow).trans
      ((Nat.mul_assoc (2 ^ j) (2 ^ (#S - j)) _).symm ▸
        Nat.mul_le_mul_left _ (two_pow_mul_card_filter_card_sdiff_le S j))
  refine le_of_mul_le_mul_left (hcount.trans_eq ?_) (by positivity)
  calc (2 : ℝ) ^ j * 3 ^ #S = 2 ^ j * (2 * 2 * (3 / 4)) ^ #S := by norm_num
    _ = 2 ^ #S * (2 ^ #S * (2 ^ j * (3 / 4) ^ #S)) := by simp only [mul_pow]; ring

private theorem sum_avoid_le_card_mul (A : Finset (Finset U)) (S bad : Finset U) :
    ∑ i ∈ bad, #{x ∈ A | x ⊆ S ∧ i ∉ x} ≤ #bad * #(A.filter (· ⊆ S)) :=
  (sum_le_sum fun i _ =>
    filter_filter (· ⊆ S) (i ∉ ·) A ▸ card_filter_le (A.filter (· ⊆ S)) (i ∉ ·)).trans_eq
    (by rw [sum_const, smul_eq_mul])

/-- If `4 * #bad ≤ j + 1`, then `4` times the sum of avoidance counts over `bad` is at most the
sum over `S` plus `(j + 1) * #{x ∈ S.powerset | #(S \ x) ≤ j}`. -/
private theorem four_mul_sum_bad_le_sum_add (A : Finset (Finset U)) (S : Finset U) {j : ℕ}
    {bad : Finset U} (hbad : 4 * #bad ≤ j + 1) :
    4 * ∑ i ∈ bad, #{x ∈ A | x ⊆ S ∧ i ∉ x} ≤
      ∑ i ∈ S, #{x ∈ A | x ⊆ S ∧ i ∉ x} + (j + 1) * #{x ∈ S.powerset | #(S \ x) ≤ j} := by
  set AS := A.filter (· ⊆ S) with hAS
  have hS : ∑ i ∈ S, #{x ∈ A | x ⊆ S ∧ i ∉ x} = ∑ x ∈ AS, #(S \ x) := by
    simpa only [hAS, ← filter_filter, ← sdiff_eq_filter] using sum_card_filter_comm S AS (· ∉ ·)
  have hm := mul_card_le_sum_add_filter (s := AS) (t := S.powerset)
    (fun x hx => mem_powerset.mpr (mem_filter.mp hx).2) (fun x => #(S \ x)) j
  have hav := sum_avoid_le_card_mul A S bad
  rw [hS]
  nlinarith

/-- **A family of sets that avoid many points is small.** Let `A` be a family of sets and `S` a
finite set, and call a point `i ∈ S` *bad* if the members of `A` inside `S` containing `i` are
fewer than a third of those avoiding it. Then the pairs of a member of `A` inside `S` and a bad
point it avoids are at most a quarter of the pairs of a member inside `S` and a point of `S` it
avoids, up to `2 ^ #S (8 #S (27 / 32) ^ r + (j + 1) 2 ^ j (3 / 4) ^ #S)`, which is a small
fraction of `#S 2 ^ #S` when `#S ≥ 48 r` and `j = 12 r`. If at least `3 r` points are bad, at
least a quarter of the members of `A` inside `S` meet a set `K` of `3 r` bad points in fewer than
`r` points, by Markov's inequality, and few subsets of `S` do
(`two_pow_mul_card_filter_card_inter_le`). Otherwise, the bad points are fewer than `(j + 1) / 4`
and most members inside `S` avoid more than `j` points, unless few subsets of `S` miss at most `j`
points (`two_pow_mul_card_filter_card_sdiff_le`). This is the key counting step of the
corruption bound for disjointness (`Cslib.Communication.Disjointness.corrupted_hardDist`)
[Razborov1992]. -/
theorem four_mul_sum_card_filter_notMem_le (A : Finset (Finset U)) (S : Finset U) {r j : ℕ}
    (hrj : 12 * r ≤ j + 1) :
    4 * ∑ i ∈ S with 3 * #{x ∈ A | i ∈ x ∧ x ⊆ S} < #{x ∈ A | x ⊆ S ∧ i ∉ x},
        (#{x ∈ A | x ⊆ S ∧ i ∉ x} : ℝ) ≤
      ∑ i ∈ S, (#{x ∈ A | x ⊆ S ∧ i ∉ x} : ℝ) +
        2 ^ #S * (8 * #S * (27 / 32) ^ r + (j + 1) * 2 ^ j * (3 / 4) ^ #S) := by
  set AS := A.filter (· ⊆ S) with hAS
  set bad := S.filter fun i => 3 * #{x ∈ A | i ∈ x ∧ x ⊆ S} < #{x ∈ A | x ⊆ S ∧ i ∉ x}
  have hpos : (0 : ℝ) ≤ ∑ i ∈ S, (#{x ∈ A | x ⊆ S ∧ i ∉ x} : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  by_cases hbad : 3 * r ≤ #bad
  · have hsmall : #AS * 32 ^ r ≤ 2 * 27 ^ r * 2 ^ #S := by
      refine card_filter_subset_mul_pow_le A S (hbad.trans (card_le_card fun i hi => ?_))
      obtain ⟨hiS, hlt⟩ := mem_filter.mp hi
      have h1 : #{x ∈ A | i ∈ x ∧ x ⊆ S} = #{x ∈ AS | i ∈ x} := by
        simp only [hAS, filter_filter, and_comm]
      have h2 : #{x ∈ A | x ⊆ S ∧ i ∉ x} = #{x ∈ AS | i ∉ x} := by rw [hAS, filter_filter]
      have h3 := card_filter_add_card_filter_not (s := AS) (i ∈ ·)
      exact mem_filter.mpr ⟨hiS, by simp only [← hAS]; omega⟩
    have hNr : (#AS : ℝ) ≤ 2 * (27 / 32) ^ r * 2 ^ #S := by
      rw [div_pow, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact_mod_cast hsmall
    have h1 := (Nat.cast_le (α := ℝ)).mpr <|
      (sum_avoid_le_card_mul A S bad).trans
        (Nat.mul_le_mul_right _ (card_le_card (filter_subset _ S)))
    push_cast at h1
    nlinarith [Nat.cast_nonneg (α := ℝ) #S,
      show (0 : ℝ) ≤ 2 ^ #S * ((j + 1) * 2 ^ j * (3 / 4) ^ #S) by positivity]
  · have hmainR := (Nat.cast_le (α := ℝ)).mpr
      (four_mul_sum_bad_le_sum_add A S (j := j) (bad := bad) (by omega))
    push_cast at hmainR
    nlinarith [card_filter_card_sdiff_le_real S j, Nat.cast_nonneg (α := ℝ) j,
      show (0 : ℝ) ≤ 2 ^ #S * (8 * #S * (27 / 32) ^ r) by positivity]

end Cslib
