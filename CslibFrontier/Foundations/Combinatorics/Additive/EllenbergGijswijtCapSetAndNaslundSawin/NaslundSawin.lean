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
    refine hℱ ⟨{A, B, C}, by simp [insert_subset_iff, hA, hB, hC],
      by simp [card_insert_of_notMem, hAB, hAC, hBC], A ∩ B, fun X hX =>
      (by simpa [mem_insert, mem_singleton] using hX : X = A ∨ X = B ∨ X = C).elim
        (·.symm ▸ inter_subset_left)
        fun h => h.elim (·.symm ▸ inter_subset_right) (·.symm ▸ hI1 ▸ inter_subset_right),
      fun X hX Y hY hXY => by
        simp only [mem_coe, mem_insert, mem_singleton] at hX hY
        rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
          first | exact absurd rfl hXY | rfl | exact inter_comm _ _ | exact hI1.symm |
            exact (inter_comm _ _).trans hI1.symm | exact (hI1.trans hI2).symm |
            exact (inter_comm _ _).trans (hI1.trans hI2).symm⟩
  · rintro h ⟨S, hSℱ, hScard, K, hK⟩
    obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := card_eq_three.mp hScard
    have ⟨hA, hB, hC⟩ : A ∈ ℱ ∧ B ∈ ℱ ∧ C ∈ ℱ := by simpa [insert_subset_iff] using hSℱ
    exact h A hA B hB C hC hAB hBC hAC
      ⟨(hK.right (by simp) (by simp) hAB).trans (hK.right (by simp) (by simp) hBC).symm,
       (hK.right (by simp) (by simp) hBC).trans (hK.right (by simp) (by simp) hAC).symm⟩

private theorem uniform_threeSunflowerFree_eq_of_petal_eq {n d : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ¬ Cslib.ContainsSunflower 3 ℱ) (hunif : ∀ X ∈ ℱ, #X = d)
    {X₁ X₂ X₃ : Finset (Fin n)} (h₁ : X₁ ∈ ℱ) (h₂ : X₂ ∈ ℱ) (h₃ : X₃ ∈ ℱ)
    (h12 : X₁ ∩ X₂ = X₂ ∩ X₃) (h23 : X₂ ∩ X₃ = X₁ ∩ X₃) : X₁ = X₂ ∧ X₂ = X₃ := by
  have hs {U V} (hU : U ∈ ℱ) (hV : V ∈ ℱ) (h : U ⊆ V) : U = V :=
    eq_of_subset_of_card_le h (by rw [hunif _ hU, hunif _ hV])
  by_cases h1 : X₁ = X₂
  · exact ⟨h1, hs h₂ h₃ (inter_eq_left.mp (by rw [← h12, h1, inter_self]))⟩
  · by_cases h2 : X₂ = X₃
    · exact absurd (hs h₂ h₁ (inter_eq_left.mp (by rw [inter_comm, h12, h2, inter_self]))).symm h1
    · by_cases h3 : X₁ = X₃
      · exact absurd (hs h₁ h₂ (inter_eq_left.mp (by rw [h3, inter_comm, h23, h3, inter_self]))) h1
      · exact absurd ⟨h12, h23⟩ ((not_containsSunflower_three_iff ℱ).mp hℱ _ h₁ _ h₂ _ h₃ h1 h2 h3)

private def indQ {n : ℕ} (A : Finset (Fin n)) (i : Fin n) : ℚ :=
  if i ∈ A then 1 else 0

private theorem sunflower_indicator_tensor_diag {n k : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ¬ Cslib.ContainsSunflower 3 ℱ) (hunif : ∀ A ∈ ℱ, #A = k) (f : Fin 3 → ℱ) :
    (∏ i : Fin n, (2 - (indQ (f 0).val i + indQ (f 1).val i + indQ (f 2).val i))) ≠ 0 ↔
      ∀ a b : Fin 3, f a = f b := by
  rw [prod_ne_zero_iff]
  refine ⟨fun h => ?_, fun hall i _ => ?_⟩
  · have hp (i : Fin n) :
        ((i ∈ (f 0).val ∧ i ∈ (f 1).val) ↔ (i ∈ (f 1).val ∧ i ∈ (f 2).val)) ∧
        ((i ∈ (f 1).val ∧ i ∈ (f 2).val) ↔ (i ∈ (f 0).val ∧ i ∈ (f 2).val)) := by
      have hi := h i (mem_univ i)
      dsimp only [indQ] at hi
      by_cases h0 : i ∈ (f 0).val <;> by_cases h1 : i ∈ (f 1).val <;>
        by_cases h2 : i ∈ (f 2).val <;>
        simp only [h0, h1, h2, ↓reduceIte] at hi <;>
        first | tauto | norm_num at hi
    obtain ⟨h01, h12⟩ := uniform_threeSunflowerFree_eq_of_petal_eq hℱ hunif
      (f 0).prop (f 1).prop (f 2).prop
      (ext fun i => by simpa only [mem_inter] using (hp i).left)
      (ext fun i => by simpa only [mem_inter] using (hp i).right)
    exact fun a b => Subtype.ext (by fin_cases a <;> fin_cases b <;> simp [h01, h12])
  · rw [← hall 0 1, ← hall 0 2]
    by_cases hi : i ∈ (f 0).val <;> simp only [indQ, hi, ite_true, ite_false] <;> norm_num

private theorem sunflower_indicator_tensor_sliceRank_le {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    HasOrderSliceRankLe ℚ 3
      (fun f : Fin 3 → ℱ =>
        ∏ i : Fin n, (2 - (indQ (f 0).val i + indQ (f 1).val i + indQ (f 2).val i)))
      (3 * ∑ j ∈ range (n / 3 + 1), n.choose j) := by
  let M : Finset (Finset (Fin n)) := univ.filter fun J => #J ≤ n / 3
  let lbl (σ : Fin n → Fin 4) (j : Fin 3) : Finset (Fin n) := univ.filter fun i => σ i = j.succ
  let basis (_ : Fin 3) (J : Finset (Fin n)) (X : ℱ) : ℚ := ∏ i ∈ J, indQ X.val i
  let coef (σ : Fin n → Fin 4) : ℚ := ∏ i : Fin n, if σ i = 0 then 2 else -1
  have hcov (σ : Fin n → Fin 4) (_ : σ ∈ univ) : ∃ j : Fin 3, lbl σ j ∈ M := by
    have hf := card_eq_sum_card_fiberwise (f := σ) (s := univ) (t := univ) fun _ _ => mem_univ _
    simp only [Fin.sum_univ_four, card_univ, Fintype.card_fin] at hf
    by_contra! h
    have ⟨h0, h1, h2⟩ := And.intro (h 0) (And.intro (h 1) (h 2))
    simp only [M, lbl, mem_filter, mem_univ, true_and, not_le,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc] at h0 h1 h2
    omega
  have hT_exp (f : Fin 3 → ℱ) :
      (∏ i : Fin n, (2 - (indQ (f 0).val i + indQ (f 1).val i + indQ (f 2).val i))) =
        ∑ σ ∈ (univ : Finset (Fin n → Fin 4)), coef σ * ∏ j : Fin 3, basis j (lbl σ j) (f j) := by
    have hfac (i : Fin n) : 2 - (indQ (f 0).val i + indQ (f 1).val i + indQ (f 2).val i) =
        ∑ s : Fin 4, ![2, -indQ (f 0).val i, -indQ (f 1).val i, -indQ (f 2).val i] s := by
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    simp_rw [hfac]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [coef, basis, lbl, Fin.prod_univ_three, prod_filter, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    generalize σ i = s
    fin_cases s <;> norm_num
  simpa only [M, card_filter_card_le_eq_sum_choose, Fintype.card_fin] using
    hasOrderSliceRankLe_of_covered_sum univ M coef lbl basis hcov hT_exp

/-- **Naslund–Sawin (2017) Uniform `3`-Sunflower-Free Bound** (`∀ n k : ℕ`), stated directly on
`¬ Cslib.ContainsSunflower 3 ℱ`. -/
theorem card_uniform_threeSunflowerFree_le {n k : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ¬ Cslib.ContainsSunflower 3 ℱ) (hunif : ∀ A ∈ ℱ, #A = k) :
    #ℱ ≤ 3 * ∑ j ∈ range (n / 3 + 1), n.choose j := by
  simpa only [Fintype.card_coe] using
    (hasOrderSliceRankLe_diagonal_iff ℚ (by decide : 2 ≤ 3)
      (sunflower_indicator_tensor_diag hℱ hunif) _).mp (sunflower_indicator_tensor_sliceRank_le ℱ)

/-- **Division-free Naslund–Sawin uniform cube bound**
(`(27 / 4)^(1/3) = 3 / 2^(2/3) ≈ 1.8899 < 2`). -/
theorem card_uniform_threeSunflowerFree_cube_le {n k : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ¬ Cslib.ContainsSunflower 3 ℱ) (hunif : ∀ A ∈ ℱ, #A = k) :
    4 ^ n * #ℱ ^ 3 ≤ 27 * 27 ^ n := by
  have hc : (∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3 * 4 ^ n ≤ 27 ^ n := by
    simpa only [card_filter_powerset_card_le_eq_sum_choose, card_univ, Fintype.card_fin] using
      card_filter_card_le_third_pow_three_mul_four_pow_le (univ : Finset (Fin n))
  exact (Nat.mul_le_mul_left (4 ^ n) (Nat.pow_le_pow_left
    (card_uniform_threeSunflowerFree_le hℱ hunif) 3)).trans <| (by ring : 4 ^ n *
      (3 * ∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3 =
      27 * ((∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3 * 4 ^ n)) ▸ Nat.mul_le_mul_left 27 hc

/-- **Division-free Naslund–Sawin general `3`-sunflower-free bound** (`∀ n : ℕ`). -/
theorem card_threeSunflowerFree_cube_le {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ¬ Cslib.ContainsSunflower 3 ℱ) :
    4 ^ n * #ℱ ^ 3 ≤ 27 * (n + 1) ^ 3 * 27 ^ n := by
  let layer k := ℱ.filter fun A => #A = k
  obtain ⟨k₀, _, hk₀⟩ := exists_max_image (range (n + 1)) (fun k => #(layer k))
    ⟨0, mem_range.mpr (Nat.zero_lt_succ n)⟩
  have hℱ_le : #ℱ ≤ (n + 1) * #(layer k₀) := by
    rw [card_eq_sum_card_fiberwise fun A _ =>
      mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ A))]
    exact (sum_le_sum hk₀).trans_eq (by simp)
  have hcube := card_uniform_threeSunflowerFree_cube_le (k := k₀) (ℱ := layer k₀)
    (fun ⟨S, hS, hc, K, hK⟩ => hℱ ⟨S, hS.trans (filter_subset _ _), hc, K, hK⟩)
    fun _ hA => (mem_filter.mp hA).right
  exact (Nat.mul_le_mul_left (4 ^ n) (Nat.pow_le_pow_left hℱ_le 3)).trans <|
    (by ring : 4 ^ n * ((n + 1) * #(layer k₀)) ^ 3 = (n + 1) ^ 3 * (4 ^ n * #(layer k₀) ^ 3)) ▸
      (Nat.mul_le_mul_left _ hcube).trans_eq (by ring)

private def finsetDisjUnion {n₁ n₂ : ℕ} (A : Finset (Fin n₁)) (B : Finset (Fin n₂)) :
    Finset (Fin (n₁ + n₂)) :=
  (A.disjSum B).map finSumFinEquiv.toEmbedding

private theorem finsetDisjUnion_inter_eq {n₁ n₂ : ℕ} {A₁ A₂ A₃ A₄ : Finset (Fin n₁)}
    {B₁ B₂ B₃ B₄ : Finset (Fin n₂)}
    (h : finsetDisjUnion A₁ B₁ ∩ finsetDisjUnion A₂ B₂ =
      finsetDisjUnion A₃ B₃ ∩ finsetDisjUnion A₄ B₄) :
    A₁ ∩ A₂ = A₃ ∩ A₄ ∧ B₁ ∩ B₂ = B₃ ∩ B₄ :=
  ⟨ext fun i => by simpa [finsetDisjUnion, ← finSumFinEquiv_apply_left] using
      Finset.ext_iff.mp h (Fin.castAdd n₂ i),
   ext fun j => by simpa [finsetDisjUnion, ← finSumFinEquiv_apply_right] using
      Finset.ext_iff.mp h (Fin.natAdd n₁ j)⟩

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
    exact ⟨{∅}, fun ⟨S, hS, hc, _⟩ =>
      absurd (hc ▸ (card_le_card hS).trans_eq (card_singleton _)) (by decide),
      fun X hX => by simp [mem_singleton.mp hX], by simp⟩
  | succ m ih =>
    obtain ⟨ℱ, hℱ_sf, hℱ_unif, hℱ_card⟩ := ih
    let f (q : Finset (Fin (b * m)) × Finset (Fin b)) := finsetDisjUnion q.fst q.snd
    have hf_inj : Function.Injective f := fun ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ h => Prod.ext_iff.mpr (by
      simpa only [inter_self] using finsetDisjUnion_inter_eq (show finsetDisjUnion A₁ B₁ ∩
        finsetDisjUnion A₁ B₁ = finsetDisjUnion A₂ B₂ ∩ finsetDisjUnion A₂ B₂ by simpa [f] using h))
    refine ⟨(ℱ ×ˢ ℬ).image f, (not_containsSunflower_three_iff _).mpr ?_, ?_, ?_⟩
    · rintro _ hU₁ _ hU₂ _ hU₃ h12_ne _ _ ⟨hI12, hI23⟩
      obtain ⟨⟨⟨A₁, B₁⟩, hq₁, rfl⟩, ⟨⟨A₂, B₂⟩, hq₂, rfl⟩, ⟨⟨A₃, B₃⟩, hq₃, rfl⟩⟩ :=
        And.intro (mem_image.mp hU₁) (And.intro (mem_image.mp hU₂) (mem_image.mp hU₃))
      obtain ⟨hA₁, hB₁⟩ := finsetDisjUnion_inter_eq hI12
      obtain ⟨hA₂, hB₂⟩ := finsetDisjUnion_inter_eq hI23
      simp only [mem_product] at hq₁ hq₂ hq₃
      exact h12_ne (congrArg f (Prod.ext
        (uniform_threeSunflowerFree_eq_of_petal_eq hℱ_sf hℱ_unif
          hq₁.left hq₂.left hq₃.left hA₁ hA₂).left
        (uniform_threeSunflowerFree_eq_of_petal_eq hℬ_sf hℬ_unif
          hq₁.right hq₂.right hq₃.right hB₁ hB₂).left))
    · exact fun _ hX => (mem_image.mp hX).elim fun ⟨A, B⟩ ⟨hq, he⟩ => by
        simp [← he, f, finsetDisjUnion, hℱ_unif A (mem_product.mp hq).left,
          hℬ_unif B (mem_product.mp hq).right, Nat.mul_succ]
    · rw [card_image_of_injective _ hf_inj, card_product, hℱ_card, hℬ_card, pow_succ]

/-- **Explicit `3 ^ m` `(2 * m)`-uniform `3`-sunflower-free family on `Fin (3 * m)`**
(base `3^(1/3) ≈ 1.4422`, improving on the `2 ^ m` graph family on `Fin (2 * m)` from
`Cslib.Sunflower.graphFamily` whose base is `2^(1/2) ≈ 1.4142`). -/
theorem exists_threeSunflowerFree_three_pow (m : ℕ) :
    ∃ 𝒢 : Finset (Finset (Fin (3 * m))),
      ¬ Cslib.ContainsSunflower 3 𝒢 ∧ (∀ X ∈ 𝒢, #X = 2 * m) ∧ #𝒢 = 3 ^ m :=
  exists_uniform_threeSunflowerFree_pow (ℬ := {{0, 1}, {1, 2}, {0, 2}})
    ((not_containsSunflower_three_iff _).mpr (by decide)) (by decide) (by decide) m

end Cslib.Combinatorics.SliceRankMethod
