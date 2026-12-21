/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin

/-!
# Dyson–Mann Schnirelmann Density Theorem and Periodic Sharpness

Proves the unified Dyson–Mann (1942/1945) and binary/`k`-fold Mann Schnirelmann density bounds
`σ(A + B) ≥ min(1, σ(A) + σ(B))` and finite additive-basis cover in exact division-free `ℕ`
(without `Real` imports), together with periodic sharpness on `Icc 1 (d * k)`.

## Main results

* `Cslib.Combinatorics.Additive.dyson_mann_schnirelmann_unified`: unified Dyson–Mann density bound.
* `Cslib.Combinatorics.Additive.mann_schnirelmann_density`: binary Mann Schnirelmann bound.
* `Cslib.Combinatorics.Additive.mann_schnirelmann_kFold_and_cover`: `k`-fold Mann bound and finite
  additive-basis cover.
* `Cslib.Combinatorics.Additive.exists_mann_schnirelmann_periodic_exact`: unit-exact periodic
  sharpness realizing both branches of `min d (r + s)`.

## References

* H. B. Mann, *A proof of the fundamental theorem on the density of sums of sets of positive
  integers*, Ann. of Math. (2) 43 (1942), 523–527.
* F. J. Dyson, *A theorem on the densities of sets of integers*, J. London Math. Soc. 20 (1945),
  8–14.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive

open Finset
open scoped BigOperators Pointwise

private theorem card_inter_Icc_sub_split {S T : Finset ℕ} (hST : S ⊆ T) (u : ℕ) :
    #(T ∩ Icc 1 u) = #(S ∩ Icc 1 u) + #((T \ S) ∩ Icc 1 u) := by
  rw [← card_union_of_disjoint
    (disjoint_sdiff_self_right.mono inter_subset_left inter_subset_left),
    ← union_inter_distrib_right, union_sdiff_of_subset hST]

private theorem dyson_mann_transform_density {m p q e : ℕ} (hpq : p ≤ q) {A B : Finset ℕ}
    (hA0 : 0 ∈ A)
    (hden : ∀ t ∈ Icc 1 m, p * t ≤ q * (#(A ∩ Icc 1 t) + #(B ∩ Icc 1 t)))
    (hmin_e : ∀ a ∈ A, a < e → ∀ b ∈ B, 1 ≤ b → a + b ≤ m → a + b ∈ A)
    (hih_closed : ∀ u < m, (∀ a ∈ A, ∀ b ∈ B, 1 ≤ b → a + b ≤ u → a + b ∈ A) →
      p * u ≤ q * #(A ∩ Icc 1 u)) :
    let A' := A ∪ B.image (· + e)
    let B' := B.filter (· + e ∈ A)
    ∀ t ∈ Icc 1 m, p * t ≤ q * (#(A' ∩ Icc 1 t) + #(B' ∩ Icc 1 t)) := by
  intro A' B' t htIcc
  obtain ⟨ht1, htm⟩ := mem_Icc.mp htIcc
  have hA_split := card_inter_Icc_sub_split (S := A) (T := A') subset_union_left t
  have hshift (u : ℕ) (hbnd : ∀ b ∈ (B \ B') ∩ Icc 1 u, b + e ≤ t) :
      #((B \ B') ∩ Icc 1 u) ≤ #((A' \ A) ∩ Icc 1 t) :=
    card_le_card_of_injOn (· + e) (fun b hb => by
      have := hbnd b (mem_coe.mp hb)
      have := mem_image_of_mem (· + e) (by grind : b ∈ B)
      grind) (add_left_injective e).injOn
  set T₂ := ((B \ B') ∩ Icc 1 t).filter (t < · + e)
  rcases T₂.eq_empty_or_nonempty with hT₂emp | hT₂ne
  · have hsh := hshift t fun b hb => by_contra fun hgt =>
      notMem_empty b (hT₂emp ▸ mem_filter.mpr ⟨hb, by omega⟩)
    have hBt : #(B ∩ Icc 1 t) = #(B' ∩ Icc 1 t) + #((B \ B') ∩ Icc 1 t) :=
      card_inter_Icc_sub_split (filter_subset _ B) t
    exact (hden t htIcc).trans (Nat.mul_le_mul_left q (by omega))
  · set b₀ := T₂.min' hT₂ne
    have hb_mem := min'_mem T₂ hT₂ne
    have hsh := hshift (b₀ - 1) fun b hb =>
      by_contra fun _ => absurd (min'_le T₂ b (by grind)) (by grind)
    have hBm₀ : #(B ∩ Icc 1 (b₀ - 1)) = #(B' ∩ Icc 1 (b₀ - 1)) + #((B \ B') ∩ Icc 1 (b₀ - 1)) :=
      card_inter_Icc_sub_split (filter_subset _ B) (b₀ - 1)
    have hB'_mono : #(B' ∩ Icc 1 (b₀ - 1)) ≤ #(B' ∩ Icc 1 t) :=
      card_le_card (inter_subset_inter Subset.rfl (Icc_subset_Icc_right (by grind)))
    have hden_m₀ : p * (b₀ - 1) ≤ q * (#(A ∩ Icc 1 (b₀ - 1)) + #(B ∩ Icc 1 (b₀ - 1))) :=
      (Nat.eq_zero_or_pos _).elim (fun h => by grind) fun h => hden _ (mem_Icc.mpr ⟨h, by grind⟩)
    have hAk : #(A ∩ Icc 1 (t - b₀)) + 1 ≤ #(A ∩ Icc b₀ t) :=
      (card_insert_of_notMem (a := 0) (by simp)).symm.trans_le <|
        card_le_card_of_injOn (· + b₀) (fun a ha => mem_inter.mpr
          ⟨hmin_e a (by grind) (by grind) b₀ (by grind) (by grind) (by grind),
            mem_Icc.mpr (by grind)⟩) (add_left_injective b₀).injOn
    have hsplit_At : #(A ∩ Icc 1 t) = #(A ∩ Icc 1 (b₀ - 1)) + #(A ∩ Icc b₀ t) := by
      rw [← card_union_of_disjoint (disjoint_left.mpr fun _ _ _ => by grind)]
      exact congrArg card (Finset.ext fun _ => by grind)
    have hpk := hih_closed (t - b₀) (by grind) fun u hu v hv h1 huv =>
      hmin_e u hu (by grind) v hv h1 (by grind)
    have hb₀ : 1 ≤ b₀ ∧ b₀ ≤ t := mem_Icc.mp (mem_inter.mp (mem_filter.mp hb_mem).1).2
    calc p * t = p * (b₀ - 1) + p * (t - b₀) + p := by
          rw [← Nat.mul_add, ← Nat.mul_add_one, show b₀ - 1 + (t - b₀) + 1 = t by omega]
      _ ≤ q * (#(A ∩ Icc 1 (b₀ - 1)) + #(B ∩ Icc 1 (b₀ - 1)) + #(A ∩ Icc 1 (t - b₀)) + 1) := by
          rw [Nat.mul_add_one, Nat.mul_add]
          omega
      _ ≤ _ := Nat.mul_le_mul_left q (by omega)

/-- **Unified Dyson–Mann Schnirelmann Theorem (1942/1945)** in exact division-free `ℕ`: if
`0 ∈ A`, `0 ∈ B`, `p ≤ q`, and `p * m ≤ q * (#(A ∩ Icc 1 m) + #(B ∩ Icc 1 m))` for all
`m ∈ Icc 1 n`, then `p * m ≤ q * #((A + B) ∩ Icc 1 m)` for all `m ∈ Icc 1 n`. -/
theorem dyson_mann_schnirelmann_unified {n p q : ℕ} (hpq : p ≤ q) {A B : Finset ℕ}
    (hA0 : 0 ∈ A) (hB0 : 0 ∈ B)
    (hden : ∀ m ∈ Icc 1 n, p * m ≤ q * (#(A ∩ Icc 1 m) + #(B ∩ Icc 1 m))) :
    ∀ m ∈ Icc 1 n, p * m ≤ q * #((A + B) ∩ Icc 1 m) := by
  suffices ∀ m : ℕ, ∀ {A B : Finset ℕ}, 0 ∈ A → 0 ∈ B →
      (∀ t ∈ Icc 1 m, p * t ≤ q * (#(A ∩ Icc 1 t) + #(B ∩ Icc 1 t))) →
      p * m ≤ q * #((A + B) ∩ Icc 1 m) from
    fun m hm => this m hA0 hB0 fun t ht => hden t (Icc_subset_Icc_right (mem_Icc.mp hm).2 ht)
  intro m
  induction m using Nat.strong_induction_on with | ind m ihN =>
  intro A B
  induction hbn : #(B ∩ Icc 1 m) using Nat.strong_induction_on generalizing A B with | ind bn ihB =>
  intro hA0 hB0 hden
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · simp
  rcases (B ∩ Icc 1 m).eq_empty_or_nonempty with hBemp | ⟨b₁, hb₁⟩
  · exact (show p * m ≤ q * #(A ∩ Icc 1 m) by
        simpa only [hBemp, card_empty, add_zero] using hden m (mem_Icc.mpr ⟨hm1, le_rfl⟩)).trans
      (Nat.mul_le_mul_left q (card_le_card (inter_subset_inter (subset_add_left A hB0) Subset.rfl)))
  · set D := A.filter fun a => ∃ b ∈ B ∩ Icc 1 m, a + b ∉ A
    have hDne : D.Nonempty := ⟨A.max' ⟨0, hA0⟩, mem_filter.mpr ⟨max'_mem A _, b₁, hb₁, fun h =>
      not_lt.mpr (le_max' A _ h) (by grind)⟩⟩
    set e := D.min' hDne
    obtain ⟨heA, b₀, hb₀Icc, heb₀_notA⟩ := mem_filter.mp (min'_mem D hDne)
    have hmin_e : ∀ a ∈ A, a < e → ∀ b ∈ B, 1 ≤ b → a + b ≤ m → a + b ∈ A :=
      fun a ha hale b hb hb1 hab => by_contra fun hnot => not_le.mpr hale (min'_le D a (by grind))
    set A' := A ∪ B.image (· + e)
    set B' := B.filter (· + e ∈ A)
    have hAB'_sub : A' + B' ⊆ A + B := add_subset_iff.mpr fun u hu v hv =>
      (mem_union.mp hu).elim (fun huA => mem_add.mpr ⟨u, huA, v, (mem_filter.mp hv).1, rfl⟩)
        fun huBe => (mem_image.mp huBe).elim fun b hb =>
          mem_add.mpr ⟨v + e, (mem_filter.mp hv).2, b, hb.1, by omega⟩
    have hB'_lt : #(B' ∩ Icc 1 m) < bn := hbn ▸ card_lt_card
      ⟨inter_subset_inter (filter_subset _ _) Subset.rfl, fun hsub =>
        heb₀_notA <| Nat.add_comm b₀ e ▸ (mem_filter.mp (mem_inter.mp (hsub hb₀Icc)).1).2⟩
    refine (ihB #(B' ∩ Icc 1 m) hB'_lt rfl (subset_union_left hA0)
        (mem_filter.mpr ⟨hB0, by simpa only [zero_add] using heA⟩)
        (dyson_mann_transform_density hpq hA0 hden hmin_e fun u hu hcl => ?_)).trans
      (Nat.mul_le_mul_left q (card_le_card (inter_subset_inter hAB'_sub Subset.rfl)))
    exact (ihN u hu hA0 hB0 fun t ht => hden t (Icc_subset_Icc_right hu.le ht)).trans
      (Nat.mul_le_mul_left q (card_le_card fun _ hx => by
        obtain ⟨⟨a, ha, b, hb, rfl⟩, hIcc⟩ := (mem_inter.mp hx).imp mem_add.mp id
        exact mem_inter.mpr ⟨if hb0 : b = 0 then by simpa only [hb0, add_zero] using ha
          else hcl a ha b hb (by omega) (mem_Icc.mp hIcc).2, hIcc⟩))

/-- **Mann's Schnirelmann Density Theorem (1942)** (`σ(A + B) ≥ min(1, σ(A) + σ(B))`) in exact
division-free `ℕ`. -/
theorem mann_schnirelmann_density {n pA pB q : ℕ} {A B : Finset ℕ}
    (hA0 : 0 ∈ A) (hB0 : 0 ∈ B)
    (hA : ∀ m ∈ Icc 1 n, pA * m ≤ q * #(A ∩ Icc 1 m))
    (hB : ∀ m ∈ Icc 1 n, pB * m ≤ q * #(B ∩ Icc 1 m)) :
    ∀ m ∈ Icc 1 n, min q (pA + pB) * m ≤ q * #((A + B) ∩ Icc 1 m) := by
  refine dyson_mann_schnirelmann_unified (Nat.min_le_left q (pA + pB)) hA0 hB0 fun m hm =>
    (Nat.mul_le_mul_right m (Nat.min_le_right q _)).trans ?_
  rw [Nat.add_mul, Nat.mul_add]
  exact Nat.add_le_add (hA m hm) (hB m hm)

private theorem zero_mem_sum_fin {A : Finset ℕ} (h0 : 0 ∈ A) : ∀ k : ℕ, 0 ∈ (∑ _ : Fin k, A)
  | 0 => by
    simp only [univ_eq_empty, sum_empty]
    exact Finset.zero_mem_zero
  | k + 1 => Fin.sum_univ_castSucc (fun _ : Fin (k + 1) => A) ▸
      mem_add.mpr ⟨0, zero_mem_sum_fin h0 k, 0, h0, zero_add 0⟩

/-- **`k`-fold Mann–Schnirelmann density & finite additive-basis theorem:** for the `k`-fold
Minkowski sumset `∑ _ : Fin k, A`, `σ(∑ _ : Fin k, A) ≥ min(1, k * σ(A))`, and
`Icc 0 n ⊆ ∑ _ : Fin k, A` whenever `1 ≤ q ≤ k * p`. -/
theorem mann_schnirelmann_kFold_and_cover {n k p q : ℕ} {A : Finset ℕ}
    (hA0 : 0 ∈ A) (hA : ∀ m ∈ Icc 1 n, p * m ≤ q * #(A ∩ Icc 1 m)) :
    (∀ m ∈ Icc 1 n, min q (k * p) * m ≤ q * #(((∑ _ : Fin k, A) : Finset ℕ) ∩ Icc 1 m)) ∧
      (1 ≤ q → q ≤ k * p → Icc 0 n ⊆ (∑ _ : Fin k, A)) := by
  let rec hden_k : ∀ j : ℕ, ∀ m ∈ Icc 1 n,
      min q (j * p) * m ≤ q * #(((∑ _ : Fin j, A) : Finset ℕ) ∩ Icc 1 m)
    | 0, _, _ => by simp
    | j + 1, m, hm => by
      rw [Fin.sum_univ_castSucc, ← show min q (min q (j * p) + p) = min q ((j + 1) * p) by grind]
      exact mann_schnirelmann_density (zero_mem_sum_fin hA0 j) hA0 (hden_k j) hA m hm
  refine ⟨hden_k k, fun hq1 hq_le x hx => ?_⟩
  rcases Nat.eq_zero_or_pos x with rfl | hxpos
  · exact zero_mem_sum_fin hA0 k
  · have hdx := hden_k k x (mem_Icc.mpr ⟨hxpos, (mem_Icc.mp hx).2⟩)
    rw [Nat.min_eq_left hq_le] at hdx
    have := Nat.le_of_mul_le_mul_left hdx hq1
    exact (mem_inter.mp ((eq_of_subset_of_card_le
        (inter_subset_right (s₁ := ∑ _ : Fin k, A) (s₂ := Icc 1 x)) <| by
      rw [Nat.card_Icc]
      omega) ▸ mem_Icc.mpr ⟨hxpos, le_rfl⟩)).1

private def periodicSet (d t k : ℕ) : Finset ℕ :=
  insert 0 ((Icc 1 (d * k)).filter fun x => 1 ≤ x % d ∧ x % d ≤ t)

private theorem card_filter_mod_Icc {d t : ℕ} (htd : t < d) :
    ∀ m : ℕ, #((Icc 1 m).filter fun x => 1 ≤ x % d ∧ x % d ≤ t) = (m / d) * t + min t (m % d)
  | 0 => by simp
  | m + 1 => by
    have hm := Nat.div_add_mod m d
    have hs := Nat.div_add_mod (m + 1) d
    have hlt := Nat.mod_lt m (by omega : 0 < d)
    have hins : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := Finset.ext fun _ => by grind
    rw [hins, filter_insert, Nat.succ_div]
    rw [Nat.succ_div] at hs
    by_cases hdvd : d ∣ m + 1
    · have h0 := Nat.mod_eq_zero_of_dvd hdvd
      simp only [hdvd, ite_true, h0, add_zero, Nat.mul_add, mul_one] at hs
      simp only [hdvd, ite_true, h0, Nat.le_zero, one_ne_zero, false_and, ite_false,
        card_filter_mod_Icc htd m, Nat.add_mul, one_mul, Nat.min_zero, add_zero]
      omega
    · simp only [hdvd, ite_false, add_zero] at hs ⊢
      split_ifs <;> simp [card_filter_mod_Icc htd m] <;> omega

private theorem periodicSet_density {d t k : ℕ} (htd : t < d) :
    ∀ m ∈ Icc 1 (d * k), t * m ≤ d * #(periodicSet d t k ∩ Icc 1 m) := by
  intro m hm
  rw [show periodicSet d t k ∩ Icc 1 m = (Icc 1 m).filter fun x => 1 ≤ x % d ∧ x % d ≤ t from
    Finset.ext fun _ => by grind [periodicSet], card_filter_mod_Icc htd m, Nat.mul_add]
  have hrem : t * (m % d) ≤ d * min t (m % d) := by
    rw [← Nat.mul_min_mul_left]
    exact le_min (Nat.mul_comm t d ▸ Nat.mul_le_mul_left t (Nat.mod_lt m (by omega)).le)
      (Nat.mul_le_mul_right (m % d) htd.le)
  have := congrArg (t * ·) (Nat.div_add_mod m d)
  grind

/-- Unit-exact attainment of Mann's Schnirelmann bound at `N = d * k` for all `r ≤ d` and `s ≤ d`
(realized by periodic sets when `r + s < d` and by `Icc 0 (d * k)` when `d ≤ r + s`, exercising
both branches of `min d (r + s)`). -/
theorem exists_mann_schnirelmann_periodic_exact {d r s k : ℕ}
    (hr : r ≤ d) (hs : s ≤ d) :
    ∃ A B : Finset ℕ,
      0 ∈ A ∧ 0 ∈ B ∧
      (∀ m ∈ Icc 1 (d * k), r * m ≤ d * #(A ∩ Icc 1 m)) ∧
      (∀ m ∈ Icc 1 (d * k), s * m ≤ d * #(B ∩ Icc 1 m)) ∧
      d * #((A + B) ∩ Icc 1 (d * k)) = min d (r + s) * (d * k) := by
  by_cases hrs : r + s < d
  · refine ⟨periodicSet d r k, periodicSet d s k, mem_insert_self 0 _, mem_insert_self 0 _,
      periodicSet_density (by omega), periodicSet_density (by omega), ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hlb := mann_schnirelmann_density (A := periodicSet d r k) (B := periodicSet d s k)
        (mem_insert_self 0 _) (mem_insert_self 0 _)
        (periodicSet_density (by omega : r < d) (k := k))
        (periodicSet_density (by omega : s < d) (k := k))
        (d * k) (mem_Icc.mpr ⟨Nat.mul_pos (by omega) hk, le_rfl⟩)
      have hsub : (periodicSet d r k + periodicSet d s k) ∩ Icc 1 (d * k) ⊆
          (Icc 1 (d * k)).filter fun x => 1 ≤ x % d ∧ x % d ≤ r + s := fun _ hx => by
        obtain ⟨⟨a, haA, b, hbB, rfl⟩, hxIcc⟩ := (mem_inter.mp hx).imp mem_add.mp id
        have ha : a % d ≤ r := by grind [periodicSet]
        have hb : b % d ≤ s := by grind [periodicSet]
        rw [mem_filter, Nat.add_mod, Nat.mod_eq_of_lt (by omega)]
        grind [periodicSet]
      have hcard := (card_le_card hsub).trans_eq (card_filter_mod_Icc hrs (d * k))
      rw [Nat.mul_div_right k (by omega), Nat.mul_mod_right, Nat.min_zero, add_zero] at hcard
      have := Nat.mul_le_mul_left d hcard
      rw [Nat.min_eq_right hrs.le] at hlb ⊢
      grind
  · have h0 : 0 ∈ Icc 0 (d * k) := mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
    have hden {t : ℕ} (ht : t ≤ d) : ∀ m ∈ Icc 1 (d * k), t * m ≤ d * #(Icc 0 (d * k) ∩ Icc 1 m) :=
      fun m hm => by
        rw [inter_eq_right.mpr (Icc_subset_Icc (Nat.zero_le 1) (mem_Icc.mp hm).2),
          Nat.card_Icc, Nat.add_sub_cancel]
        exact Nat.mul_le_mul_right m ht
    refine ⟨Icc 0 (d * k), Icc 0 (d * k), h0, h0, hden hr, hden hs, ?_⟩
    rw [inter_eq_right.mpr ((Icc_subset_Icc (Nat.zero_le 1) le_rfl).trans (subset_add_left _ h0)),
      Nat.card_Icc, Nat.add_sub_cancel, Nat.min_eq_left (by omega : d ≤ r + s)]

end Cslib.Combinatorics.Additive
