/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Nat.Choose.Central -- shake: keep
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Nat.Choose.Sum

/-!
# Most sets are not much larger than half

The middle binomial coefficient is at most `2 ^ n / sqrt (n + 1)`:
`C(n, ⌊n/2⌋)² (n + 1) ≤ 4 ^ n` (`choose_half_sq_mul_le`). So the sets of at most `n / 2 + t` of `n`
elements, which are those of fewer than `n / 2` elements (at most half of all sets, by
complementation) and those of between `n / 2` and `n / 2 + t` elements (at most `t + 1` middle
binomial coefficients), are at most `6 / 10` of all sets when `100 (t + 1)² ≤ n + 1`
(`ten_mul_card_filter_card_le_le`). This is the counting step of Smolensky's lower bound
[Smolensky1987].

## Main results

* `Nat.centralBinom_sq_mul_le`: `C(2m, m)² (2m + 1) ≤ 16 ^ m`.
* `Cslib.two_pow_succ_le_centralBinom`: `2 ^ (B + 1) ≤ B.centralBinom` for `B ≥ 3`.
* `Cslib.choose_half_sq_mul_le`: `C(n, ⌊n/2⌋)² (n + 1) ≤ 4 ^ n`.
* `Cslib.choose_le_choose_of_le_of_le_half`: `C(n, k) ≤ C(n, a)` for `k ≤ a ≤ n / 2`, binomial
  coefficients below half increase.
* `Cslib.ten_mul_card_filter_card_le_le`: few sets are much larger than half.
* `Cslib.four_mul_two_pow_le_mul_choose_sub`: `4 · 2 ^ n ≤ 5 (n + 1) C(n, ⌈n/2⌉ - s)` when
  `1 ≤ s` and `100 s² ≤ n + 1`, a binomial coefficient near the middle is large.

## References

* [R. Smolensky, *Algebraic methods in the theory of lower bounds for Boolean circuit
  complexity*][Smolensky1987]
-/

public section

namespace Cslib

open Finset

/-- `2 ^ (B + 1) ≤ B.centralBinom` for `B ≥ 3`. -/
theorem two_pow_succ_le_centralBinom {B : ℕ} (hB : 3 ≤ B) : 2 ^ (B + 1) ≤ B.centralBinom := by
  induction B, hB using Nat.le_induction with
  | base => decide
  | succ B _ ih =>
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos B)
    rw [Nat.succ_mul_centralBinom_succ, pow_succ', ← mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

/-- The middle binomial coefficient satisfies `C(n, ⌊n/2⌋)² (n + 1) ≤ 4^n`. -/
theorem choose_half_sq_mul_le (n : ℕ) :
    n.choose (n / 2) ^ 2 * (n + 1) ≤ 4 ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [Nat.mul_div_right _ zero_lt_two, ← Nat.centralBinom_eq_two_mul_choose, pow_mul]
    simpa using Nat.centralBinom_sq_mul_le m
  · have hcentral := Nat.centralBinom_sq_mul_le (m + 1)
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.mul_succ 2 m, Nat.choose_succ_succ',
      Nat.choose_symm_half, ← two_mul, show (16 : ℕ) = 4 ^ 2 by rfl, ← pow_mul,
      Nat.mul_succ 2 m, pow_succ' 4] at hcentral
    rw [show (2 * m + 1) / 2 = m by omega]
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ hcentral) (by decide : 0 < 4)
    rw [mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)

/-- Complementation shows that at most half of all subsets have fewer than
`n / 2` elements. -/
theorem two_mul_card_small_le (n : ℕ) :
    2 * (univ.filter fun S : Finset (Fin n) => 2 * S.card < n).card ≤ 2 ^ n := by
  set A := univ.filter fun S : Finset (Fin n) => 2 * S.card < n
  have hdisj : Disjoint A (A.map ⟨(·ᶜ), compl_injective⟩) := disjoint_right.2 fun _ h => by
    obtain ⟨T, hT, rfl⟩ := mem_map.1 h
    simp only [A, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk] at hT ⊢
    finset_card
  finset_card [show Fintype.card (Finset (Fin n)) = 2 ^ n by simp]

private lemma card_filter_card_eq_le {n : ℕ} (X : Finset (Finset (Fin n))) (k : ℕ) :
    (X.filter fun S => S.card = k).card ≤ n.choose k := by
  simpa [card_powersetCard] using card_le_card (t := powersetCard k (univ : Finset (Fin n)))
    fun S hS => mem_powersetCard.2 ⟨subset_univ S, (mem_filter.1 hS).2⟩

/-- Subsets of size between `n / 2` and `n / 2 + t` number at most
`(t + 1) · C(n, ⌊n/2⌋)`. -/
theorem card_middle_le (n t : ℕ) :
    (univ.filter fun S : Finset (Fin n) =>
      n ≤ 2 * S.card ∧ S.card ≤ n / 2 + t).card ≤ (t + 1) * n.choose (n / 2) := by
  calc _ ≤ n.choose (n / 2) * (Icc ((n + 1) / 2) (n / 2 + t)).card :=
        card_le_mul_card_image_of_maps_to
          (fun S hS => by
            have := (mem_filter.1 hS).2
            exact mem_Icc.2 (by omega))
          _ fun b _ => (card_filter_card_eq_le _ b).trans (Nat.choose_le_middle b n)
    _ ≤ (t + 1) * n.choose (n / 2) := by
        rw [Nat.card_Icc, Nat.mul_comm]
        exact Nat.mul_le_mul_right _ (by omega)

/-- When `100 (t + 1)² ≤ n + 1`, at most `6/10` of the subsets of `Fin n` have
at most `n / 2 + t` elements. -/
theorem ten_mul_card_filter_card_le_le (n t : ℕ) (h : 100 * (t + 1) ^ 2 ≤ n + 1) :
    10 * (univ.filter fun S : Finset (Fin n) => S.card ≤ n / 2 + t).card ≤ 6 * 2 ^ n := by
  have hsub : (univ.filter fun S : Finset (Fin n) => S.card ≤ n / 2 + t) ⊆
      (univ.filter fun S : Finset (Fin n) => 2 * S.card < n) ∪
      (univ.filter fun S : Finset (Fin n) => n ≤ 2 * S.card ∧ S.card ≤ n / 2 + t) := fun S hS => by
    simp only [mem_union, mem_filter, mem_univ, true_and] at hS ⊢
    omega
  have hmid : 10 * ((t + 1) * n.choose (n / 2)) ≤ 2 ^ n := by
    rw [← pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) two_ne_zero,
      mul_pow, mul_pow, ← mul_assoc, pow_right_comm]
    exact (Nat.mul_le_mul_right _ h).trans (Nat.mul_comm _ _ ▸ choose_half_sq_mul_le n)
  have := (card_le_card hsub).trans (card_union_le _ _)
  have := two_mul_card_small_le n
  have := card_middle_le n t
  omega

/-- Below `n / 2`, the binomial coefficients `C(n, k)` increase with `k`. -/
theorem choose_le_choose_of_le_of_le_half {n k a : ℕ} (hka : k ≤ a) (ha : a ≤ n / 2) :
    n.choose k ≤ n.choose a := by
  induction hka using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ j hj ih => exact (Nat.choose_le_succ_of_lt_half_left (by omega)).trans ih

/-- **A binomial coefficient near the middle is large**: when `1 ≤ s` and
`100 s² ≤ n + 1`, the coefficient `C(n, ⌈n/2⌉ - s)` is at least `4 · 2 ^ n / (5 (n + 1))`. The
sets of at most `⌈n/2⌉ - s` elements are the complements of the sets of more than `n / 2 + s - 1`
elements, so they are at least `4 / 10` of all sets (`ten_mul_card_filter_card_le_le`), and each
of their sizes contributes at most `C(n, ⌈n/2⌉ - s)` of them. -/
theorem four_mul_two_pow_le_mul_choose_sub {n s : ℕ} (hs : 1 ≤ s) (h : 100 * s ^ 2 ≤ n + 1) :
    4 * 2 ^ n ≤ 5 * (n + 1) * n.choose ((n + 1) / 2 - s) := by
  set a := (n + 1) / 2 - s
  set A := univ.filter fun S : Finset (Fin n) => S.card ≤ a
  have hL := ten_mul_card_filter_card_le_le n (s - 1) (by rwa [Nat.sub_add_cancel hs])
  have hcompl : (univ.filter fun S : Finset (Fin n) => ¬S.card ≤ n / 2 + (s - 1)).map
      ⟨(·ᶜ), compl_injective⟩ ⊆ A := fun _ hS => by
    obtain ⟨T, hT, rfl⟩ := mem_map.1 hS
    simp only [A, mem_filter, mem_univ, true_and, Function.Embedding.coeFn_mk] at hT ⊢
    finset_card
  have hA : A.card ≤ (a + 1) * n.choose a := by
    rw [mul_comm, ← card_range (a + 1)]
    exact card_le_mul_card_image_of_maps_to (f := card)
      (fun S hS => mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hS).2)) _ fun k hk =>
      (card_filter_card_eq_le A k).trans
        (choose_le_choose_of_le_of_le_half (Nat.lt_succ_iff.1 (mem_range.1 hk)) (by omega))
  have h4 : 4 * 2 ^ n ≤ 10 * A.card := by
    finset_card [show Fintype.card (Finset (Fin n)) = 2 ^ n by simp]
  have := Nat.one_le_pow 2 s hs
  exact (h4.trans (Nat.mul_le_mul_left 10 hA)).trans
    (mul_assoc 10 (a + 1) _ ▸ Nat.mul_le_mul_right _ (by omega))

end Cslib
