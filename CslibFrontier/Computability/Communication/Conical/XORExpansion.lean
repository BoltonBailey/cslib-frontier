/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
import CslibFrontier.Computability.Communication.Conical.XORCount
import CslibFrontier.Computability.Communication.Conical.XORTriple
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith

/-!
# Sparse expanding systems of triples

This original finite argument chooses one variable per block from three disjoint blocks.
If a collection of rows has too few variables, all those variables lie in a set of the
threshold size. Counting pairs of a row collection and a containing set gives a union
bound. Summing its geometric majorant leaves positive probability of no failures.

## Main results

* `exists_expanding_triples` gives linearly many rows and expansion for all nonempty
  collections of at most a fixed positive fraction of the block size.
-/

public section

namespace Cslib.Communication.Conical

open Finset
open scoped BigOperators

variable {m n : ℕ}

/-- Count pairs consisting of `s` rows and a set of `k` variables containing those rows. -/
private def badPairs (T : Fin m → Finset (Fin (3 * n))) (s k : ℕ) : ℝ :=
  ∑ S ∈ powersetCard s (univ : Finset (Fin m)),
    ∑ K ∈ powersetCard k (univ : Finset (Fin (3 * n))),
      if S.biUnion T ⊆ K then (1 : ℝ) else 0

private theorem badPairs_nonneg (T : Fin m → Finset (Fin (3 * n))) (s k : ℕ) :
    0 ≤ badPairs T s k := by
  refine sum_nonneg fun S _ => sum_nonneg fun K _ => ?_
  split <;> simp

private theorem one_le_badPairs {T : Fin m → Finset (Fin (3 * n))}
    {S : Finset (Fin m)} {k : ℕ} (h : (S.biUnion T).card ≤ k) (hk : k ≤ 3 * n) :
    1 ≤ badPairs T S.card k := by
  obtain ⟨K, hSK, hK, heq⟩ := exists_subsuperset_card_eq (subset_univ _) h
    (by simpa using hk)
  have hS : S ∈ powersetCard S.card univ := mem_powersetCard.mpr ⟨subset_univ _, rfl⟩
  have hK' : K ∈ powersetCard k univ := mem_powersetCard.mpr ⟨hK, heq⟩
  unfold badPairs
  refine le_trans ?_ (single_le_sum (fun S _ => sum_nonneg fun K _ => ?_) hS)
  · refine le_trans ?_ (single_le_sum (fun K _ => ?_) hK')
    · simp [hSK]
    · split <;> simp
  · split <;> simp

private theorem expect_badPairs_le {Ω : Type} [Fintype Ω]
    (T : Ω → Fin m → Finset (Fin (3 * n)))
    (h : ∀ (S : Finset (Fin m)) (K : Finset (Fin (3 * n))),
      (𝔼 f, if S.biUnion (T f) ⊆ K then (1 : ℝ) else 0) ≤
      ((K.card : ℝ) / n) ^ (3 * S.card)) (s k : ℕ) :
    (𝔼 f, badPairs (T f) s k) ≤
      (m.choose s : ℝ) * ((3 * n).choose k : ℝ) * ((k : ℝ) / n) ^ (3 * s) := by
  simp only [badPairs, expect_sum_comm]
  calc
    _ ≤ ∑ _S ∈ powersetCard s (univ : Finset (Fin m)),
          ∑ _K ∈ powersetCard k (univ : Finset (Fin (3 * n))),
            ((k : ℝ) / n) ^ (3 * s) := by
      refine sum_le_sum fun S hS => sum_le_sum fun K hK => ?_
      simpa only [(mem_powersetCard.mp hS).2, (mem_powersetCard.mp hK).2] using h S K
    _ = _ := by simp [card_powersetCard, mul_assoc]

private theorem geometric_bound (N : ℕ) :
    (∑ i ∈ range N, ((1 : ℝ) / 4) ^ (i + 1)) < 1 := by
  simp only [pow_succ, ← Finset.sum_mul]
  linarith [geom_sum_mul_neg ((1 : ℝ) / 4) N, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) N]

/-- For any fixed row density, choose a system of triples in which every sufficiently
small nonempty collection of rows uses strictly more than five thirds as many variables. -/
theorem exists_expanding_triples (D : ℕ) (hD : 1 ≤ D) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ∃ T : Fin (D * n) → Finset (Fin (3 * n)), (∀ i, (T i).card = 3) ∧
        ∀ S : Finset (Fin (D * n)), 0 < S.card → C * S.card ≤ n →
          5 * S.card / 3 < (S.biUnion T).card := by
  obtain ⟨C, hC, hcount⟩ := xor_count_bound D hD
  refine ⟨C, hC, ?_⟩
  intro n hn
  let : NeZero n := ⟨Nat.one_le_iff_ne_zero.mp hn⟩
  let T (f : Fin (D * n) → Fin 3 → Fin n) := tripleSet f
  let Z (f : Fin (D * n) → Fin 3 → Fin n) (i : ℕ) :=
    badPairs (T f) (i + 1) (5 * (i + 1) / 3)
  have hsmall : (𝔼 f, ∑ i ∈ range (n / C), Z f i) < 1 := by
    rw [expect_sum_comm]
    refine lt_of_le_of_lt ?_ (geometric_bound (n / C))
    refine sum_le_sum fun i hi => ?_
    have hsize : C * (i + 1) ≤ n := by
      rw [Nat.mul_comm C]
      exact (Nat.le_div_iff_mul_le hC).mp (mem_range.mp hi)
    exact (expect_badPairs_le T (tripleSet_expect_le hn) _ _).trans
      (hcount n (i + 1) (by omega) hsize)
  obtain ⟨f, _, hf⟩ := exists_lt_of_expect_lt univ_nonempty hsmall
  refine ⟨T f, tripleSet_card f, ?_⟩
  intro S hs hsmallS
  by_contra! hbad
  have hsn : S.card ≤ n := (Nat.le_mul_of_pos_left _ hC).trans hsmallS
  have hdiv : S.card ≤ n / C := (Nat.le_div_iff_mul_le hC).mpr (by rwa [Nat.mul_comm])
  have hi : S.card - 1 ∈ range (n / C) := mem_range.mpr (by omega)
  have hle := single_le_sum (f := Z f) (fun _ _ => badPairs_nonneg _ _ _) hi
  have hlow : 1 ≤ Z f (S.card - 1) := by
    unfold Z
    rw [Nat.sub_add_cancel hs]
    exact one_le_badPairs hbad (by omega)
  exact (not_le_of_gt hf) (hlow.trans hle)

end Cslib.Communication.Conical
