/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Sunflower
public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Choose.Basic

import CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin.SliceRank
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Naslund–Sawin exponential `3`-sunflower-free set-family bounds

Pure-algebraic, zero-`Real`, zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization of the Naslund–Sawin uniform and general `3`-sunflower-free upper bounds on
`¬ Cslib.ContainsSunflower 3 ℱ` ([NaslundSawin2017]), paired with coordinate-disjoint product powers
and an explicit `3 ^ m` `(2 * m)`-uniform `3`-sunflower-free family on `Fin (3 * m)`.

## Main results

* `Cslib.Combinatorics.SliceRankMethod.card_uniform_threeSunflowerFree_le`,
  `Cslib.Combinatorics.SliceRankMethod.card_uniform_threeSunflowerFree_cube_le`: Naslund–Sawin
  uniform `3`-sunflower-free bounds `#ℱ ≤ 3 * ∑_{j ≤ n/3} C(n, j)` and
  `4 ^ n * #ℱ ^ 3 ≤ 27 * 27 ^ n` (base `3 / 2^(2/3) ≈ 1.8899 < 2`).
* `Cslib.Combinatorics.SliceRankMethod.card_threeSunflowerFree_cube_le`: general `3`-sunflower-free
  bound `4 ^ n * #ℱ ^ 3 ≤ 27 * (n + 1) ^ 3 * 27 ^ n`.
* `Cslib.Combinatorics.SliceRankMethod.exists_uniform_threeSunflowerFree_pow`,
  `Cslib.Combinatorics.SliceRankMethod.exists_threeSunflowerFree_three_pow`: general uniform product
  powers and explicit `3 ^ m` lower-bound families.

## References

* E. Naslund and W. F. Sawin, *Upper bounds for sunflower-free sets*, Forum of Mathematics, Sigma
  (2017) [NaslundSawin2017].
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SliceRankMethod

open Finset
open scoped BigOperators

private theorem not_containsSunflower_three_iff {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) :
    ¬ Cslib.ContainsSunflower 3 ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, ∀ C ∈ ℱ,
        A ≠ B → B ≠ C → A ≠ C → ¬ (A ∩ B = B ∩ C ∧ B ∩ C = A ∩ C) := by
  constructor
  · intro hℱ A hA B hB C hC hAB hBC hAC ⟨hI1, hI2⟩
    refine hℱ ⟨{A, B, C}, ?_, ?_, A ∩ B, ?_, ?_⟩
    · intro X hX
      simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl <;> assumption
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp only [mem_singleton]
        exact hBC
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hAB, hAC⟩
    · intro X hX
      simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact inter_subset_left
      · exact inter_subset_right
      · exact hI1 ▸ inter_subset_right
    · intro X hX Y hY hXY
      simp only [mem_coe, mem_insert, mem_singleton] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hXY
        | rfl
        | exact inter_comm _ _
        | exact hI1.symm
        | exact (inter_comm _ _).trans hI1.symm
        | exact (hI1.trans hI2).symm
        | exact (inter_comm _ _).trans (hI1.trans hI2).symm
  · rintro h ⟨S, hSℱ, hScard, K, hK⟩
    obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := card_eq_three.mp hScard
    have hAS : A ∈ ({A, B, C} : Finset (Finset α)) := by simp only [mem_insert, true_or]
    have hBS : B ∈ ({A, B, C} : Finset (Finset α)) := by simp only [mem_insert, true_or, or_true]
    have hCS : C ∈ ({A, B, C} : Finset (Finset α)) := by
      simp only [mem_insert, mem_singleton, or_true]
    exact h A (hSℱ hAS) B (hSℱ hBS) C (hSℱ hCS) hAB hBC hAC
      ⟨(hK.2 (mem_coe.mpr hAS) (mem_coe.mpr hBS) hAB).trans
          (hK.2 (mem_coe.mpr hBS) (mem_coe.mpr hCS) hBC).symm,
        (hK.2 (mem_coe.mpr hBS) (mem_coe.mpr hCS) hBC).trans
          (hK.2 (mem_coe.mpr hAS) (mem_coe.mpr hCS) hAC).symm⟩

private def indQ {n : ℕ} (A : Finset (Fin n)) (i : Fin n) : ℚ :=
  if i ∈ A then 1 else 0

private theorem sunflower_indicator_tensor_diag {n k : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ¬ Cslib.ContainsSunflower 3 ℱ) (hunif : ∀ A ∈ ℱ, #A = k) (f : Fin 3 → ℱ) :
    (∏ i : Fin n, (2 - (indQ (f 0).val i + indQ (f 1).val i + indQ (f 2).val i))) ≠ 0 ↔
      ∀ a b : Fin 3, f a = f b := by
  constructor
  · intro hne a b
    by_contra hab
    have hprod_ne (i : Fin n) :
        2 - (indQ (f 0).val i + indQ (f 1).val i + indQ (f 2).val i) ≠ 0 :=
      fun hi0 => hne (prod_eq_zero (mem_univ i) hi0)
    have htwo : ∀ {x y z : Fin 3}, f x = f y → f x ≠ f z →
        (∀ i : Fin n, indQ (f 0).val i + indQ (f 1).val i + indQ (f 2).val i =
          indQ (f x).val i + indQ (f y).val i + indQ (f z).val i) → False := by
      intro x y z heq hdiff hsum_eq
      obtain ⟨i, hiA, hiC⟩ := not_subset.mp fun hsub => hdiff (Subtype.ext
        (eq_of_subset_of_card_le hsub (by rw [hunif _ (f x).property, hunif _ (f z).property])))
      apply hprod_ne i
      rw [hsum_eq i, heq]
      have hiB : i ∈ (f y).val := heq ▸ hiA
      simp only [indQ, ite_eq_left hiB, ite_eq_right hiC]
      norm_num
    by_cases h01 : f 0 = f 1
    · by_cases h02 : f 0 = f 2
      · exact hab (by fin_cases a <;> fin_cases b <;> simp [← h01, ← h02])
      · exact htwo h01 h02 fun _ => rfl
    · by_cases h02 : f 0 = f 2
      · exact htwo h02 h01 fun _ => by ring
      · by_cases h12 : f 1 = f 2
        · exact htwo h12 (Ne.symm h01) fun _ => by ring
        · have hpetal (i : Fin n) :
              ((i ∈ (f 0).val ∧ i ∈ (f 1).val) ↔ (i ∈ (f 1).val ∧ i ∈ (f 2).val)) ∧
                ((i ∈ (f 1).val ∧ i ∈ (f 2).val) ↔ (i ∈ (f 0).val ∧ i ∈ (f 2).val)) := by
            have hni := hprod_ne i
            dsimp only [indQ] at hni
            by_cases h0 : i ∈ (f 0).val <;> by_cases h1 : i ∈ (f 1).val <;>
              by_cases h2 : i ∈ (f 2).val <;>
              simp only [h0, h1, h2, ite_true, ite_false, and_self, and_true, true_and,
                and_false] at hni ⊢ <;> norm_num at hni
          exact (not_containsSunflower_three_iff ℱ).mp hℱ
            (f 0).val (f 0).property (f 1).val (f 1).property (f 2).val (f 2).property
            (fun hv => h01 (Subtype.ext hv)) (fun hv => h12 (Subtype.ext hv))
            (fun hv => h02 (Subtype.ext hv))
            ⟨ext fun i => by simpa only [mem_inter] using (hpetal i).1,
             ext fun i => by simpa only [mem_inter] using (hpetal i).2⟩
  · intro hall
    rw [← hall 0 1, ← hall 0 2]
    refine prod_ne_zero_iff.mpr fun i _ => ?_
    by_cases hi : i ∈ (f 0).val <;> simp only [indQ, hi, ite_true, ite_false] <;> norm_num

private theorem sunflower_indicator_tensor_sliceRank_le {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    HasOrderSliceRankLe ℚ 3
      (fun f : Fin 3 → ℱ =>
        ∏ i : Fin n, (2 - (indQ (f 0).val i + indQ (f 1).val i + indQ (f 2).val i)))
      (3 * ∑ j ∈ range (n / 3 + 1), n.choose j) := by
  let M : Finset (Finset (Fin n)) := univ.filter fun J => #J ≤ n / 3
  let lbl (σ : Fin n → Fin 4) (j : Fin 3) : Finset (Fin n) :=
    univ.filter fun i => σ i = ⟨j.val + 1, by omega⟩
  let basis (_ : Fin 3) (J : Finset (Fin n)) (X : ℱ) : ℚ := ∏ i ∈ J, indQ X.val i
  let coef (σ : Fin n → Fin 4) : ℚ := ∏ i : Fin n, if σ i = 0 then 2 else -1
  have hcov : ∀ σ ∈ (univ : Finset (Fin n → Fin 4)), ∃ j : Fin 3, lbl σ j ∈ M := by
    intro σ _
    have hsum_le : ∑ j : Fin 3, #(lbl σ j) ≤ n := by
      have hdisj : ((univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint (lbl σ) :=
        fun j₁ _ j₂ _ hne => disjoint_filter.mpr fun _ _ h1 h2 => by
          have hv := congr_arg Fin.val (h1.symm.trans h2)
          dsimp only at hv
          exact hne (Fin.ext (by omega))
      rw [← card_biUnion hdisj]
      simpa only [card_univ, Fintype.card_fin] using
        card_le_univ ((univ : Finset (Fin 3)).biUnion (lbl σ))
    rw [Fin.sum_univ_three] at hsum_le
    by_cases h0 : #(lbl σ 0) ≤ n / 3
    · exact ⟨0, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
    · by_cases h1 : #(lbl σ 1) ≤ n / 3
      · exact ⟨1, mem_filter.mpr ⟨mem_univ _, h1⟩⟩
      · exact ⟨2, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
  have hT_exp : ∀ f : Fin 3 → ℱ,
      (∏ i : Fin n, (2 - (indQ (f 0).val i + indQ (f 1).val i + indQ (f 2).val i))) =
        ∑ σ ∈ (univ : Finset (Fin n → Fin 4)), coef σ * ∏ j : Fin 3, basis j (lbl σ j) (f j) := by
    intro f
    let term (i : Fin n) (s : Fin 4) : ℚ :=
      match s with
      | 0 => 2
      | 1 => -indQ (f 0).val i
      | 2 => -indQ (f 1).val i
      | 3 => -indQ (f 2).val i
    have hfac (i : Fin n) :
        2 - (indQ (f 0).val i + indQ (f 1).val i + indQ (f 2).val i) = ∑ s : Fin 4, term i s := by
      rw [Fin.sum_univ_four]
      dsimp only [term]
      ring
    simp_rw [hfac]
    rw [Fintype.prod_sum term]
    refine sum_congr rfl fun σ _ => ?_
    dsimp only [coef, basis, lbl, term]
    rw [Fin.prod_univ_three]
    change _ = (∏ i : Fin n, if σ i = 0 then (2 : ℚ) else -1) *
      ((∏ i ∈ univ.filter (fun i => σ i = 1), indQ (f 0).val i) *
        (∏ i ∈ univ.filter (fun i => σ i = 2), indQ (f 1).val i) *
        (∏ i ∈ univ.filter (fun i => σ i = 3), indQ (f 2).val i))
    simp_rw [prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    generalize σ i = s
    fin_cases s <;> norm_num
  have hsr := hasOrderSliceRankLe_of_covered_sum univ M coef lbl basis hcov hT_exp
  rwa [card_filter_card_le_eq_sum_choose, Fintype.card_fin] at hsr

/-- **Naslund–Sawin (2017) Uniform `3`-Sunflower-Free Bound** (`∀ n k : ℕ`), stated directly on
`¬ Cslib.ContainsSunflower 3 ℱ`. -/
theorem card_uniform_threeSunflowerFree_le {n k : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ¬ Cslib.ContainsSunflower 3 ℱ) (hunif : ∀ A ∈ ℱ, #A = k) :
    #ℱ ≤ 3 * ∑ j ∈ range (n / 3 + 1), n.choose j := by
  have hle := (hasOrderSliceRankLe_diagonal_iff ℚ (by decide : 2 ≤ 3)
    (sunflower_indicator_tensor_diag hℱ hunif) _).mp (sunflower_indicator_tensor_sliceRank_le ℱ)
  rwa [Fintype.card_coe] at hle

/-- **Division-free Naslund–Sawin uniform cube bound**
(`(27 / 4)^(1/3) = 3 / 2^(2/3) ≈ 1.8899 < 2`). -/
theorem card_uniform_threeSunflowerFree_cube_le {n k : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ¬ Cslib.ContainsSunflower 3 ℱ) (hunif : ∀ A ∈ ℱ, #A = k) :
    4 ^ n * #ℱ ^ 3 ≤ 27 * 27 ^ n := by
  have hle := card_uniform_threeSunflowerFree_le hℱ hunif
  have hc : (∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3 * 4 ^ n ≤ 27 ^ n := by
    simpa only [card_filter_powerset_card_le_eq_sum_choose, card_univ, Fintype.card_fin] using
      card_filter_card_le_third_pow_three_mul_four_pow_le (univ : Finset (Fin n))
  calc 4 ^ n * #ℱ ^ 3
      ≤ 4 ^ n * (3 * ∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 3)
    _ = 27 * ((∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3 * 4 ^ n) := by ring
    _ ≤ 27 * 27 ^ n := Nat.mul_le_mul_left 27 hc

/-- **Division-free Naslund–Sawin general `3`-sunflower-free bound** (`∀ n : ℕ`). -/
theorem card_threeSunflowerFree_cube_le {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ¬ Cslib.ContainsSunflower 3 ℱ) :
    4 ^ n * #ℱ ^ 3 ≤ 27 * (n + 1) ^ 3 * 27 ^ n := by
  let layer (k : ℕ) : Finset (Finset (Fin n)) := ℱ.filter fun A => #A = k
  have hmaps : ∀ A ∈ ℱ, #A ∈ range (n + 1) := fun A _ =>
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_univ A).trans_eq (Fintype.card_fin n)))
  obtain ⟨k₀, _, hk₀_max⟩ :=
    exists_max_image (range (n + 1)) (fun k => #(layer k)) ⟨0, mem_range.mpr (Nat.zero_lt_succ n)⟩
  have hℱ_le : #ℱ ≤ (n + 1) * #(layer k₀) := by
    rw [card_eq_sum_card_fiberwise hmaps]
    exact (sum_le_sum fun k hk => hk₀_max k hk).trans_eq
      (by rw [sum_const, card_range, smul_eq_mul])
  have hlayer_sf : ¬ Cslib.ContainsSunflower 3 (layer k₀) := fun ⟨S, hS, hcard, K, hK⟩ =>
    hℱ ⟨S, hS.trans (filter_subset _ _), hcard, K, hK⟩
  have hcube0 :=
    card_uniform_threeSunflowerFree_cube_le hlayer_sf (fun _ hA => (mem_filter.mp hA).2)
  calc 4 ^ n * #ℱ ^ 3
      ≤ 4 ^ n * ((n + 1) * #(layer k₀)) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℱ_le 3)
    _ = (n + 1) ^ 3 * (4 ^ n * #(layer k₀) ^ 3) := by ring
    _ ≤ (n + 1) ^ 3 * (27 * 27 ^ n) := Nat.mul_le_mul_left _ hcube0
    _ = 27 * (n + 1) ^ 3 * 27 ^ n := by ring

private def finsetDisjUnion {n₁ n₂ : ℕ} (A : Finset (Fin n₁)) (B : Finset (Fin n₂)) :
    Finset (Fin (n₁ + n₂)) :=
  (A.disjSum B).map finSumFinEquiv.toEmbedding

private theorem mem_finsetDisjUnion_left {n₁ n₂ : ℕ} (A : Finset (Fin n₁)) (B : Finset (Fin n₂))
    (i : Fin n₁) : Fin.castAdd n₂ i ∈ finsetDisjUnion A B ↔ i ∈ A := by
  rw [finsetDisjUnion, ← finSumFinEquiv_apply_left, mem_map_equiv]
  simp only [Equiv.symm_apply_apply, mem_disjSum, Sum.inl.injEq, reduceCtorEq, exists_eq_right,
    and_false, exists_false, or_false]

private theorem mem_finsetDisjUnion_right {n₁ n₂ : ℕ} (A : Finset (Fin n₁)) (B : Finset (Fin n₂))
    (j : Fin n₂) : Fin.natAdd n₁ j ∈ finsetDisjUnion A B ↔ j ∈ B := by
  rw [finsetDisjUnion, ← finSumFinEquiv_apply_right, mem_map_equiv]
  simp only [Equiv.symm_apply_apply, mem_disjSum, reduceCtorEq, Sum.inr.injEq, and_false,
    exists_false, exists_eq_right, false_or]

private theorem finsetDisjUnion_inter_eq {n₁ n₂ : ℕ} {A₁ A₂ A₃ A₄ : Finset (Fin n₁)}
    {B₁ B₂ B₃ B₄ : Finset (Fin n₂)}
    (h : finsetDisjUnion A₁ B₁ ∩ finsetDisjUnion A₂ B₂ =
      finsetDisjUnion A₃ B₃ ∩ finsetDisjUnion A₄ B₄) :
    A₁ ∩ A₂ = A₃ ∩ A₄ ∧ B₁ ∩ B₂ = B₃ ∩ B₄ :=
  ⟨ext fun i => by simpa only [mem_inter, mem_finsetDisjUnion_left] using
      Finset.ext_iff.mp h (Fin.castAdd n₂ i),
   ext fun j => by simpa only [mem_inter, mem_finsetDisjUnion_right] using
      Finset.ext_iff.mp h (Fin.natAdd n₁ j)⟩

private theorem uniform_threeSunflowerFree_eq_of_petal_eq {n d : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ¬ Cslib.ContainsSunflower 3 ℱ) (hunif : ∀ X ∈ ℱ, #X = d)
    {X₁ X₂ X₃ : Finset (Fin n)} (h₁ : X₁ ∈ ℱ) (h₂ : X₂ ∈ ℱ) (h₃ : X₃ ∈ ℱ)
    (h12 : X₁ ∩ X₂ = X₂ ∩ X₃) (h23 : X₂ ∩ X₃ = X₁ ∩ X₃) : X₁ = X₂ ∧ X₂ = X₃ := by
  have hsub_eq : ∀ {U V}, U ∈ ℱ → V ∈ ℱ → U ⊆ V → U = V :=
    fun hU hV hsub => eq_of_subset_of_card_le hsub (by rw [hunif _ hU, hunif _ hV])
  by_cases hX12 : X₁ = X₂
  · subst hX12
    exact ⟨rfl, hsub_eq h₁ h₃ (inter_eq_left.mp (by simpa only [inter_self] using h12.symm))⟩
  · by_cases hX23 : X₂ = X₃
    · subst hX23
      have hsub : X₂ ⊆ X₁ := by
        rw [inter_comm X₁ X₂] at h12
        exact inter_eq_left.mp (by simpa only [inter_self] using h12)
      exact absurd (hsub_eq h₂ h₁ hsub).symm hX12
    · by_cases hX13 : X₁ = X₃
      · subst hX13
        have hsub : X₁ ⊆ X₂ := by
          rw [inter_comm X₂ X₁] at h23
          exact inter_eq_left.mp (by simpa only [inter_self] using h23)
        exact absurd (hsub_eq h₁ h₂ hsub) hX12
      · exact absurd ⟨h12, h23⟩
          ((not_containsSunflower_three_iff ℱ).mp hℱ X₁ h₁ X₂ h₂ X₃ h₃ hX12 hX23 hX13)

/-- Coordinate-disjoint product powers of a uniform `3`-sunflower-free family: given a `d`-uniform
family `ℬ` of `c` subsets of `Fin b` with `¬ Cslib.ContainsSunflower 3 ℬ`, constructs for every
`m : ℕ` a `(d * m)`-uniform family `ℱ` of `c ^ m` subsets of `Fin (b * m)` with
`¬ Cslib.ContainsSunflower 3 ℱ`. -/
theorem exists_uniform_threeSunflowerFree_pow {b d c : ℕ}
    {ℬ : Finset (Finset (Fin b))} (hℬ_sf : ¬ Cslib.ContainsSunflower 3 ℬ)
    (hℬ_unif : ∀ X ∈ ℬ, #X = d) (hℬ_card : #ℬ = c) (m : ℕ) :
    ∃ ℱ : Finset (Finset (Fin (b * m))),
      ¬ Cslib.ContainsSunflower 3 ℱ ∧ (∀ X ∈ ℱ, #X = d * m) ∧ #ℱ = c ^ m := by
  induction m with
  | zero =>
    refine ⟨{∅}, fun ⟨S, hS, hcard, _⟩ => ?_,
      fun X hX => by rw [mem_singleton.mp hX, card_empty, mul_zero],
      by simp only [card_singleton, pow_zero]⟩
    have hle : #S ≤ 1 := (card_le_card hS).trans (by simp only [card_singleton, le_refl])
    omega
  | succ m ih =>
    obtain ⟨ℱ, hℱ_sf, hℱ_unif, hℱ_card⟩ := ih
    let f : Finset (Fin (b * m)) × Finset (Fin b) → Finset (Fin (b * m + b)) :=
      fun q => finsetDisjUnion q.1 q.2
    have hf_inj : Function.Injective f := fun q₁ q₂ hEq => Prod.ext
      (ext fun i => by
        simpa only [f, mem_finsetDisjUnion_left] using Finset.ext_iff.mp hEq (Fin.castAdd b i))
      (ext fun j => by
        simpa only [f, mem_finsetDisjUnion_right] using
          Finset.ext_iff.mp hEq (Fin.natAdd (b * m) j))
    refine ⟨(ℱ ×ˢ ℬ).image f, ?_, ?_, ?_⟩
    · rw [not_containsSunflower_three_iff]
      intro U₁ hU₁ U₂ hU₂ U₃ hU₃ h12_ne _ _ ⟨hI12, hI23⟩
      rcases mem_image.mp hU₁ with ⟨q₁, hq₁, rfl⟩
      rcases mem_image.mp hU₂ with ⟨q₂, hq₂, rfl⟩
      rcases mem_image.mp hU₃ with ⟨q₃, hq₃, rfl⟩
      obtain ⟨hA_pet1, hB_pet1⟩ := finsetDisjUnion_inter_eq hI12
      obtain ⟨hA_pet2, hB_pet2⟩ := finsetDisjUnion_inter_eq hI23
      obtain ⟨hAeq12, _⟩ := uniform_threeSunflowerFree_eq_of_petal_eq hℱ_sf hℱ_unif
        (mem_product.mp hq₁).1 (mem_product.mp hq₂).1 (mem_product.mp hq₃).1 hA_pet1 hA_pet2
      obtain ⟨hBeq12, _⟩ := uniform_threeSunflowerFree_eq_of_petal_eq hℬ_sf hℬ_unif
        (mem_product.mp hq₁).2 (mem_product.mp hq₂).2 (mem_product.mp hq₃).2 hB_pet1 hB_pet2
      exact h12_ne (congr_arg f (Prod.ext hAeq12 hBeq12))
    · intro X hX
      rcases mem_image.mp hX with ⟨q, hq, rfl⟩
      dsimp only [f]
      rw [finsetDisjUnion, card_map, card_disjSum, hℱ_unif q.1 (mem_product.mp hq).1,
        hℬ_unif q.2 (mem_product.mp hq).2, Nat.mul_succ]
    · rw [card_image_of_injective _ hf_inj, card_product, hℱ_card, hℬ_card, pow_succ]

/-- **Explicit `3 ^ m` `(2 * m)`-uniform `3`-sunflower-free family on `Fin (3 * m)`**
(base `3^(1/3) ≈ 1.4422`, improving on the `2 ^ m` graph family on `Fin (2 * m)` from
`Cslib.Sunflower.graphFamily` whose base is `2^(1/2) ≈ 1.4142`). -/
theorem exists_threeSunflowerFree_three_pow (m : ℕ) :
    ∃ 𝒢 : Finset (Finset (Fin (3 * m))),
      ¬ Cslib.ContainsSunflower 3 𝒢 ∧ (∀ X ∈ 𝒢, #X = 2 * m) ∧ #𝒢 = 3 ^ m := by
  let base₃ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
  exact exists_uniform_threeSunflowerFree_pow
    ((not_containsSunflower_three_iff base₃).mpr (by decide)) (by decide) (by decide) m

end Cslib.Combinatorics.SliceRankMethod
