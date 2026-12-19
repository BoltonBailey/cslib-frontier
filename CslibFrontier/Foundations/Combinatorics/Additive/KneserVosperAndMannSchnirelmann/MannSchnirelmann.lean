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
import Mathlib.Tactic.Ring.RingNF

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

private theorem card_inter_Icc_split (S : Finset ℕ) {g₁ g₂ : ℕ} (hle : g₁ ≤ g₂) :
    #(S ∩ Icc 1 g₂) = #(S ∩ Icc 1 g₁) + #(S ∩ Icc (g₁ + 1) g₂) := by
  have hdisj : Disjoint (S ∩ Icc 1 g₁) (S ∩ Icc (g₁ + 1) g₂) :=
    disjoint_left.mpr fun x h₁ h₂ => by
      simp only [mem_inter, mem_Icc] at h₁ h₂
      omega
  rw [← card_union_of_disjoint hdisj]
  congr 1
  ext x
  simp only [mem_union, mem_inter, mem_Icc]
  grind

private theorem card_inter_Icc_zero_split {S : Finset ℕ} (h0 : 0 ∈ S) (m : ℕ) :
    #(S ∩ Icc 0 m) = 1 + #(S ∩ Icc 1 m) := by
  have hins : S ∩ Icc 0 m = insert 0 (S ∩ Icc 1 m) := by
    ext x
    simp only [mem_inter, mem_Icc, mem_insert]
    grind
  rw [hins, card_insert_of_notMem (by simp), Nat.add_comm]

private theorem card_inter_Icc_sub_split {S T : Finset ℕ} (hST : S ⊆ T) (u : ℕ) :
    #(T ∩ Icc 1 u) = #(S ∩ Icc 1 u) + #((T \ S) ∩ Icc 1 u) := by
  rw [← card_union_of_disjoint
    (disjoint_sdiff_self_right.mono inter_subset_left inter_subset_left),
    ← union_inter_distrib_right, union_sdiff_of_subset hST]

private theorem add_mul_mem_of_closed {A : Finset ℕ} {b N : ℕ}
    (hclosed : ∀ a ∈ A, a + b ≤ N → a + b ∈ A) :
    ∀ k : ℕ, ∀ {a : ℕ}, a ∈ A → a + k * b ≤ N → a + k * b ∈ A
  | 0, _, ha, _ => by simpa only [zero_mul, add_zero] using ha
  | k + 1, a, ha, hle => by
    have hprev := add_mul_mem_of_closed hclosed k ha
      ((Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.le_succ k)) a).trans hle)
    rw [show a + (k + 1) * b = (a + k * b) + b by ring] at hle ⊢
    exact hclosed _ hprev hle

private theorem add_inter_Icc_eq_left {A B : Finset ℕ} {k : ℕ} (hB0 : 0 ∈ B)
    (hclosed : ∀ a ∈ A, ∀ b ∈ B, 1 ≤ b → a + b ≤ k → a + b ∈ A) :
    (A + B) ∩ Icc 1 k = A ∩ Icc 1 k := by
  refine Subset.antisymm (fun x hx => ?_) (inter_subset_inter (subset_add_left A hB0) Subset.rfl)
  obtain ⟨hxAB, hxIcc⟩ := mem_inter.mp hx
  obtain ⟨u, huA, v, hvB, rfl⟩ := mem_add.mp hxAB
  rcases Nat.eq_zero_or_pos v with rfl | hv1
  · simpa only [add_zero] using mem_inter.mpr ⟨huA, hxIcc⟩
  · exact mem_inter.mpr ⟨hclosed u huA v hvB hv1 (mem_Icc.mp hxIcc).2, hxIcc⟩

private theorem dyson_mann_closed_step {m p q : ℕ} (hpq : p ≤ q) {A B : Finset ℕ}
    (hA0 : 0 ∈ A)
    (hden : ∀ t ∈ Icc 1 m, p * t ≤ q * (#(A ∩ Icc 1 t) + #(B ∩ Icc 1 t)))
    (hclosed : ∀ a ∈ A, ∀ b ∈ B, 1 ≤ b → a + b ≤ m → a + b ∈ A)
    (hih : ∀ u < m, p * u ≤ q * #(A ∩ Icc 1 u)) :
    p * m ≤ q * #(A ∩ Icc 1 m) := by
  set Gaps := Icc 1 m \ A
  rcases Gaps.eq_empty_or_nonempty with hGemp | hGne
  · rw [inter_eq_right.mpr (sdiff_eq_empty_iff_subset.mp hGemp), Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul_right m hpq
  · set g := Gaps.max' hGne
    have ⟨⟨hg1, hgm⟩, hg_notA⟩ : (1 ≤ g ∧ g ≤ m) ∧ g ∉ A := by
      simpa only [Gaps, mem_sdiff, mem_Icc] using max'_mem Gaps hGne
    have htail : #(A ∩ Icc (g + 1) m) = m - g := by
      rw [inter_eq_right.mpr fun x hx => by_contra fun hxA => by
        have := le_max' Gaps x (mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by grind, (mem_Icc.mp hx).2⟩, hxA⟩)
        grind, Nat.card_Icc, Nat.succ_sub_succ_eq_sub]
    suffices hpg : p * g ≤ q * #(A ∩ Icc 1 g) by
      rw [card_inter_Icc_split A hgm, htail, Nat.mul_add,
        show p * m = p * g + p * (m - g) by rw [← Nat.mul_add, Nat.add_sub_cancel' hgm]]
      exact Nat.add_le_add hpg (Nat.mul_le_mul_right (m - g) hpq)
    rcases (B ∩ Icc 1 g).eq_empty_or_nonempty with hBg_emp | hBg_ne
    · simpa only [hBg_emp, card_empty, add_zero] using hden g (mem_Icc.mpr ⟨hg1, hgm⟩)
    · set b := (B ∩ Icc 1 g).min' hBg_ne
      have ⟨hbB, hb1, hbg⟩ : b ∈ B ∧ 1 ≤ b ∧ b ≤ g := by
        simpa only [mem_inter, mem_Icc] using min'_mem (B ∩ Icc 1 g) hBg_ne
      have hb2 : 2 ≤ b := by_contra fun h => hg_notA <| by
        simpa only [mul_one, zero_add] using add_mul_mem_of_closed
          (fun a ha hle => hclosed a ha 1 ((show b = 1 by omega) ▸ hbB) le_rfl hle) g hA0
          (by simpa only [mul_one, zero_add] using hgm)
      have hden_b1 : p * (b - 1) ≤ q * #(A ∩ Icc 1 (b - 1)) := by
        have hBb1 : B ∩ Icc 1 (b - 1) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
          have ⟨hxB, hx1, _⟩ : x ∈ B ∧ 1 ≤ x ∧ x ≤ b - 1 := by
            simpa only [mem_inter, mem_Icc] using hx
          have := min'_le (B ∩ Icc 1 g) x (mem_inter.mpr ⟨hxB, mem_Icc.mpr ⟨hx1, by omega⟩⟩)
          omega
        simpa only [hBb1, card_empty, add_zero] using
          hden (b - 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      have hblock : 1 + #(A ∩ Icc 1 (b - 1)) ≤ #(A ∩ Icc (g - b + 1) g) := by
        rw [← card_inter_Icc_zero_split hA0 (b - 1)]
        refine card_le_card_of_injOn (fun a => a + ((g - a) / b) * b) (fun a ha => ?_)
          (fun a₁ ha₁ a₂ ha₂ heq => ?_)
        · obtain ⟨haA, _, ha_lt⟩ : a ∈ A ∧ 0 ≤ a ∧ a ≤ b - 1 := by
            simpa only [mem_coe, mem_inter, mem_Icc] using ha
          have h1 := Nat.div_mul_le_self (g - a) b
          have h2 : g - a < ((g - a) / b) * b + b :=
            Nat.succ_mul _ b ▸ Nat.mul_comm b _ ▸ Nat.lt_mul_div_succ (g - a) (by omega)
          have hmem : a + ((g - a) / b) * b ∈ Icc (g - b + 1) g := mem_Icc.mpr ⟨by omega, by omega⟩
          exact mem_coe.mpr (mem_inter.mpr ⟨add_mul_mem_of_closed
            (fun u hu hle => hclosed u hu b hbB hb1 hle) ((g - a) / b) haA (by omega), hmem⟩)
        · have hlt {a : ℕ} (ha : a ∈ (↑(A ∩ Icc 0 (b - 1)) : Set ℕ)) : a < b :=
            Nat.lt_of_le_pred hb1 (mem_Icc.mp (mem_inter.mp (mem_coe.mp ha)).2).2
          have hm := congrArg (· % b) heq
          rwa [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (hlt ha₁), Nat.mod_eq_of_lt (hlt ha₂)] at hm
      have hqb : q + q * #(A ∩ Icc 1 (b - 1)) ≤ q * #(A ∩ Icc (g - b + 1) g) := by
        simpa only [Nat.mul_add, mul_one] using Nat.mul_le_mul_left q hblock
      have hpgb := hih (g - b) (by omega)
      rw [card_inter_Icc_split A (Nat.sub_le g b), Nat.mul_add,
        show p * g = p * (g - b) + p * (b - 1) + p by
          rw [← Nat.mul_add, ← Nat.mul_add_one, add_assoc, Nat.sub_add_cancel hb1,
            Nat.sub_add_cancel hbg]]
      omega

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
  have hA_split : #(A' ∩ Icc 1 t) = #(A ∩ Icc 1 t) + #((A' \ A) ∩ Icc 1 t) :=
    card_inter_Icc_sub_split subset_union_left t
  have hshift (u : ℕ) (hbnd : ∀ b ∈ (B \ B') ∩ Icc 1 u, b + e ≤ t) :
      #((B \ B') ∩ Icc 1 u) ≤ #((A' \ A) ∩ Icc 1 t) :=
    card_le_card_of_injOn (· + e) (fun b hb => by
      have ⟨⟨hbB, hbB'⟩, hb1, _⟩ : (b ∈ B ∧ b ∉ B') ∧ 1 ≤ b ∧ b ≤ u := by
        simpa only [mem_coe, mem_inter, mem_sdiff, mem_Icc] using hb
      exact mem_coe.mpr (mem_inter.mpr ⟨mem_sdiff.mpr ⟨subset_union_right
        (mem_image.mpr ⟨b, hbB, rfl⟩), fun h => hbB' (mem_filter.mpr ⟨hbB, h⟩)⟩,
        mem_Icc.mpr ⟨show 1 ≤ b + e by omega, hbnd b (mem_coe.mp hb)⟩⟩))
      (add_left_injective e).injOn
  set T₂ := ((B \ B') ∩ Icc 1 t).filter (t < · + e)
  rcases T₂.eq_empty_or_nonempty with hT₂emp | hT₂ne
  · have hsh := hshift t fun b hb => by_contra fun hgt =>
      notMem_empty b (hT₂emp ▸ mem_filter.mpr ⟨hb, by omega⟩)
    have hBt : #(B ∩ Icc 1 t) = #(B' ∩ Icc 1 t) + #((B \ B') ∩ Icc 1 t) :=
      card_inter_Icc_sub_split (filter_subset _ B) t
    exact (hden t htIcc).trans (Nat.mul_le_mul_left q (by omega))
  · set b_star := T₂.min' hT₂ne
    have ⟨⟨⟨hbB, _⟩, hb1, hbt⟩, ht_lt⟩ :
        ((b_star ∈ B ∧ b_star ∉ B') ∧ 1 ≤ b_star ∧ b_star ≤ t) ∧ t < b_star + e := by
      simpa only [T₂, mem_filter, mem_inter, mem_sdiff, mem_Icc] using min'_mem T₂ hT₂ne
    set m₀ := b_star - 1
    set k := t - b_star
    have hsh := hshift m₀ fun b hb => by_contra fun hgt => by
      have ⟨hbs, hb1', hbm₀⟩ : b ∈ B \ B' ∧ 1 ≤ b ∧ b ≤ m₀ := by
        simpa only [mem_inter, mem_Icc] using hb
      have := min'_le T₂ b
        (mem_filter.mpr ⟨mem_inter.mpr ⟨hbs, mem_Icc.mpr ⟨hb1', by omega⟩⟩, by omega⟩)
      omega
    have hBm₀ : #(B ∩ Icc 1 m₀) = #(B' ∩ Icc 1 m₀) + #((B \ B') ∩ Icc 1 m₀) :=
      card_inter_Icc_sub_split (filter_subset _ B) m₀
    have hB'_mono : #(B' ∩ Icc 1 m₀) ≤ #(B' ∩ Icc 1 t) :=
      card_le_card (inter_subset_inter Subset.rfl (Icc_subset_Icc_right (by omega)))
    have hden_m₀ : p * m₀ ≤ q * (#(A ∩ Icc 1 m₀) + #(B ∩ Icc 1 m₀)) :=
      (Nat.eq_zero_or_pos m₀).elim (fun h0 => by simp [h0])
        (fun h1 => hden m₀ (mem_Icc.mpr ⟨h1, by omega⟩))
    have hAk : 1 + #(A ∩ Icc 1 k) ≤ #(A ∩ Icc (m₀ + 1) t) := by
      rw [← card_inter_Icc_zero_split hA0 k]
      refine card_le_card_of_injOn (· + b_star) (fun a ha => ?_) (add_left_injective b_star).injOn
      have ⟨haA, _, hak⟩ : a ∈ A ∧ 0 ≤ a ∧ a ≤ k := by
        simpa only [mem_coe, mem_inter, mem_Icc] using ha
      exact mem_coe.mpr (mem_inter.mpr ⟨hmin_e a haA (by omega) b_star hbB hb1 (by omega),
        mem_Icc.mpr (show m₀ + 1 ≤ a + b_star ∧ a + b_star ≤ t by omega)⟩)
    have hsplit_At := card_inter_Icc_split A (show m₀ ≤ t by omega)
    have hpk := hih_closed k (by omega) fun u hu v hv hv1 huv =>
      hmin_e u hu (by omega) v hv hv1 (by omega)
    have hq_comb : q * (#(A ∩ Icc 1 m₀) + #(B ∩ Icc 1 m₀)) + q * #(A ∩ Icc 1 k) + q ≤
        q * (#(A' ∩ Icc 1 t) + #(B' ∩ Icc 1 t)) := by
      simpa only [Nat.mul_add, mul_one] using Nat.mul_le_mul_left q
        (show #(A ∩ Icc 1 m₀) + #(B ∩ Icc 1 m₀) + #(A ∩ Icc 1 k) + 1 ≤
          #(A' ∩ Icc 1 t) + #(B' ∩ Icc 1 t) by omega)
    rw [show p * t = p * m₀ + p * k + p by
      rw [show t = m₀ + k + 1 by omega]
      ring]
    omega

/-- **Unified Dyson–Mann Schnirelmann Theorem (1942/1945)** in exact division-free `ℕ`: if
`0 ∈ A`, `0 ∈ B`, `p ≤ q`, and `p * m ≤ q * (#(A ∩ Icc 1 m) + #(B ∩ Icc 1 m))` for all
`m ∈ Icc 1 n`, then `p * m ≤ q * #((A + B) ∩ Icc 1 m)` for all `m ∈ Icc 1 n`. -/
theorem dyson_mann_schnirelmann_unified {n p q : ℕ} (hpq : p ≤ q) {A B : Finset ℕ}
    (hA0 : 0 ∈ A) (hB0 : 0 ∈ B)
    (hden : ∀ m ∈ Icc 1 n, p * m ≤ q * (#(A ∩ Icc 1 m) + #(B ∩ Icc 1 m))) :
    ∀ m ∈ Icc 1 n, p * m ≤ q * #((A + B) ∩ Icc 1 m) := by
  suffices hmain : ∀ m : ℕ, ∀ {A B : Finset ℕ}, 0 ∈ A → 0 ∈ B →
      (∀ t ∈ Icc 1 m, p * t ≤ q * (#(A ∩ Icc 1 t) + #(B ∩ Icc 1 t))) →
      p * m ≤ q * #((A + B) ∩ Icc 1 m) from
    fun m hm => hmain m hA0 hB0 fun t ht => hden t (Icc_subset_Icc_right (mem_Icc.mp hm).2 ht)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ihN =>
    intro A B hA0 hB0 hden
    suffices hinner : ∀ bn : ℕ, ∀ {A B : Finset ℕ}, 0 ∈ A → 0 ∈ B → #(B ∩ Icc 1 m) = bn →
        (∀ t ∈ Icc 1 m, p * t ≤ q * (#(A ∩ Icc 1 t) + #(B ∩ Icc 1 t))) →
        p * m ≤ q * #((A + B) ∩ Icc 1 m) from hinner #(B ∩ Icc 1 m) hA0 hB0 rfl hden
    clear hA0 hB0 hden A B
    intro bn
    induction bn using Nat.strong_induction_on with
    | ind bn ihB =>
      intro A B hA0 hB0 hbn hden
      have hih_closed (u : ℕ) (hu : u < m)
          (hcl : ∀ a ∈ A, ∀ b ∈ B, 1 ≤ b → a + b ≤ u → a + b ∈ A) :
          p * u ≤ q * #(A ∩ Icc 1 u) := by
        have h := ihN u hu hA0 hB0 fun t ht => hden t (Icc_subset_Icc_right hu.le ht)
        rwa [add_inter_Icc_eq_left hB0 hcl] at h
      set D := (A ∩ Icc 0 m).filter fun a => ∃ b ∈ B ∩ Icc 1 m, a + b ≤ m ∧ a + b ∉ A
      have hmemD {a b : ℕ} (ha : a ∈ A) (hb : b ∈ B) (hb1 : 1 ≤ b) (hab : a + b ≤ m)
          (hnot : a + b ∉ A) : a ∈ D := mem_filter.mpr
        ⟨mem_inter.mpr ⟨ha, mem_Icc.mpr ⟨Nat.zero_le a, by omega⟩⟩,
          b, mem_inter.mpr ⟨hb, mem_Icc.mpr ⟨hb1, by omega⟩⟩, hab, hnot⟩
      rcases D.eq_empty_or_nonempty with hDemp | hDne
      · have hcl : ∀ a ∈ A, ∀ b ∈ B, 1 ≤ b → a + b ≤ m → a + b ∈ A :=
          fun a ha b hb hb1 hab => by_contra fun hnot =>
            notMem_empty a (hDemp ▸ hmemD ha hb hb1 hab hnot)
        exact (dyson_mann_closed_step hpq hA0 hden hcl fun u hu =>
            hih_closed u hu fun a ha b hb hb1 hab => hcl a ha b hb hb1 (by omega)).trans
          (Nat.mul_le_mul_left q <|
            card_le_card (inter_subset_inter (subset_add_left A hB0) Subset.rfl))
      · set e := D.min' hDne
        obtain ⟨heAIcc, b₀, hb₀Icc, _, heb₀_notA⟩ := mem_filter.mp (min'_mem D hDne)
        have hmin_e : ∀ a ∈ A, a < e → ∀ b ∈ B, 1 ≤ b → a + b ≤ m → a + b ∈ A :=
          fun a ha hale b hb hb1 hab => by_contra fun hnot => by
            have := min'_le D a (hmemD ha hb hb1 hab hnot)
            omega
        set A' := A ∪ B.image (· + e)
        set B' := B.filter (· + e ∈ A)
        have hAB'_sub : A' + B' ⊆ A + B := fun z hz => by
          obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hz
          obtain ⟨hvB, hveA⟩ := mem_filter.mp hv
          rcases mem_union.mp hu with huA | huBe
          · exact mem_add.mpr ⟨u, huA, v, hvB, rfl⟩
          · obtain ⟨b, hbB, rfl⟩ := mem_image.mp huBe
            exact mem_add.mpr ⟨v + e, hveA, b, hbB, by omega⟩
        have hB'_lt : #(B' ∩ Icc 1 m) < bn := hbn ▸ card_lt_card
          ⟨inter_subset_inter (filter_subset _ _) Subset.rfl, fun hsub =>
            heb₀_notA <| Nat.add_comm b₀ e ▸ (mem_filter.mp (mem_inter.mp (hsub hb₀Icc)).1).2⟩
        exact (ihB #(B' ∩ Icc 1 m) hB'_lt (subset_union_left hA0)
            (mem_filter.mpr ⟨hB0, by simpa only [zero_add] using (mem_inter.mp heAIcc).1⟩) rfl
            (dyson_mann_transform_density hpq hA0 hden hmin_e hih_closed)).trans
          (Nat.mul_le_mul_left q (card_le_card (inter_subset_inter hAB'_sub Subset.rfl)))

/-- **Mann's Schnirelmann Density Theorem (1942)** (`σ(A + B) ≥ min(1, σ(A) + σ(B))`) in exact
division-free `ℕ`. -/
theorem mann_schnirelmann_density {n pA pB q : ℕ} {A B : Finset ℕ}
    (hA0 : 0 ∈ A) (hB0 : 0 ∈ B)
    (hA : ∀ m ∈ Icc 1 n, pA * m ≤ q * #(A ∩ Icc 1 m))
    (hB : ∀ m ∈ Icc 1 n, pB * m ≤ q * #(B ∩ Icc 1 m)) :
    ∀ m ∈ Icc 1 n, min q (pA + pB) * m ≤ q * #((A + B) ∩ Icc 1 m) := by
  refine dyson_mann_schnirelmann_unified (Nat.min_le_left q (pA + pB)) hA0 hB0 fun m hm => ?_
  have hAm := hA m hm
  have hBm := hB m hm
  have hle : min q (pA + pB) * m ≤ (pA + pB) * m := Nat.mul_le_mul_right m (Nat.min_le_right q _)
  rw [Nat.add_mul] at hle
  rw [Nat.mul_add]
  omega

private theorem zero_mem_sum_fin {A : Finset ℕ} (h0 : 0 ∈ A) : ∀ k : ℕ, 0 ∈ (∑ _ : Fin k, A)
  | 0 => by
    simp only [univ_eq_empty, sum_empty]
    exact Finset.zero_mem_zero
  | k + 1 => by
    rw [Fin.sum_univ_castSucc]
    exact mem_add.mpr ⟨0, zero_mem_sum_fin h0 k, 0, h0, zero_add 0⟩

/-- **`k`-fold Mann–Schnirelmann density & finite additive-basis theorem:** for the `k`-fold
Minkowski sumset `∑ _ : Fin k, A`, `σ(∑ _ : Fin k, A) ≥ min(1, k * σ(A))`, and
`Icc 0 n ⊆ ∑ _ : Fin k, A` whenever `1 ≤ q ≤ k * p`. -/
theorem mann_schnirelmann_kFold_and_cover {n k p q : ℕ} {A : Finset ℕ}
    (hA0 : 0 ∈ A) (hA : ∀ m ∈ Icc 1 n, p * m ≤ q * #(A ∩ Icc 1 m)) :
    (∀ m ∈ Icc 1 n, min q (k * p) * m ≤ q * #(((∑ _ : Fin k, A) : Finset ℕ) ∩ Icc 1 m)) ∧
      (1 ≤ q → q ≤ k * p → Icc 0 n ⊆ (∑ _ : Fin k, A)) := by
  have hden_k : ∀ j : ℕ, ∀ m ∈ Icc 1 n,
      min q (j * p) * m ≤ q * #(((∑ _ : Fin j, A) : Finset ℕ) ∩ Icc 1 m) := by
    intro j
    induction j with
    | zero =>
      intro m _
      simp
    | succ j ih =>
      intro m hm
      rw [Fin.sum_univ_castSucc]
      have hstep := mann_schnirelmann_density (zero_mem_sum_fin hA0 j) hA0 ih hA m hm
      have hmin : min q (min q (j * p) + p) = min q ((j + 1) * p) := by
        rw [Nat.succ_mul]
        omega
      rwa [hmin] at hstep
  refine ⟨hden_k k, fun hq1 hq_le x hx => ?_⟩
  rcases Nat.eq_zero_or_pos x with rfl | hxpos
  · exact zero_mem_sum_fin hA0 k
  · have hdx := hden_k k x (mem_Icc.mpr ⟨hxpos, (mem_Icc.mp hx).2⟩)
    rw [Nat.min_eq_left hq_le] at hdx
    have hx_le := Nat.le_of_mul_le_mul_left hdx hq1
    have hcard : #(Icc 1 x) ≤ #(((∑ _ : Fin k, A) : Finset ℕ) ∩ Icc 1 x) := by
      rw [Nat.card_Icc]
      omega
    have heq : ((∑ _ : Fin k, A) : Finset ℕ) ∩ Icc 1 x = Icc 1 x :=
      eq_of_subset_of_card_le inter_subset_right hcard
    exact (mem_inter.mp (heq ▸ mem_Icc.mpr ⟨hxpos, le_rfl⟩)).1

private def periodicSet (d t k : ℕ) : Finset ℕ :=
  insert 0 ((Icc 1 (d * k)).filter fun x => 1 ≤ x % d ∧ x % d ≤ t)

private theorem card_filter_mod_Icc {d t : ℕ} (htd : t < d) :
    ∀ m : ℕ, #((Icc 1 m).filter fun x => 1 ≤ x % d ∧ x % d ≤ t) = (m / d) * t + min t (m % d)
  | 0 => by simp
  | m + 1 => by
    have hd : 0 < d := by omega
    have hins : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : m + 1 ∉ Icc 1 m := by simp
    have hdiv_m := Nat.div_add_mod m d
    have hdiv_s := Nat.div_add_mod (m + 1) d
    have hmod_m := Nat.mod_lt m hd
    have hmod_s := Nat.mod_lt (m + 1) hd
    rw [hins, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (fun hm => hnot (mem_filter.mp hm).1), card_filter_mod_Icc htd m]
      have hq : (m + 1) / d = m / d :=
        Nat.succ_div_of_not_dvd (a := m) (b := d) fun hdvd => by
          have := Nat.mod_eq_zero_of_dvd hdvd
          omega
      rw [hq] at hdiv_s ⊢
      omega
    · rw [card_filter_mod_Icc htd m]
      by_cases h0 : (m + 1) % d = 0
      · have hq : (m + 1) / d = m / d + 1 := Nat.succ_div_of_dvd (Nat.dvd_of_mod_eq_zero h0)
        rw [hq, h0] at hdiv_s ⊢
        rw [Nat.add_mul, one_mul]
        have : d * (m / d + 1) = d * (m / d) + d := by ring
        omega
      · have hq : (m + 1) / d = m / d :=
          Nat.succ_div_of_not_dvd (fun hdvd => h0 (Nat.mod_eq_zero_of_dvd hdvd))
        rw [hq] at hdiv_s ⊢
        omega

private theorem periodicSet_density {d t k : ℕ} (htd : t < d) :
    ∀ m ∈ Icc 1 (d * k), t * m ≤ d * #(periodicSet d t k ∩ Icc 1 m) := by
  intro m hm
  have hmdk := (mem_Icc.mp hm).2
  have hsub : periodicSet d t k ∩ Icc 1 m = (Icc 1 m).filter fun x => 1 ≤ x % d ∧ x % d ≤ t := by
    ext x
    simp only [periodicSet, mem_inter, mem_insert, mem_filter, mem_Icc]
    grind
  rw [hsub, card_filter_mod_Icc htd m, Nat.mul_add]
  have hm_div := Nat.div_add_mod m d
  have hrem_lt := Nat.mod_lt m (by omega : 0 < d)
  have htm : t * m = d * ((m / d) * t) + t * (m % d) := by
    conv_lhs => rw [← hm_div]
    ring
  have hrem : t * (m % d) ≤ d * min t (m % d) := by
    by_cases htr : t ≤ m % d
    · rw [Nat.min_eq_left htr, Nat.mul_comm d t]
      exact Nat.mul_le_mul_left t hrem_lt.le
    · rw [Nat.min_eq_right (by omega)]
      exact Nat.mul_le_mul_right (m % d) htd.le
  omega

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
  · set A := periodicSet d r k
    set B := periodicSet d s k
    have h0A : 0 ∈ A := mem_insert_self 0 _
    have h0B : 0 ∈ B := mem_insert_self 0 _
    have hdenA := periodicSet_density (by omega : r < d) (k := k)
    have hdenB := periodicSet_density (by omega : s < d) (k := k)
    refine ⟨A, B, h0A, h0B, hdenA, hdenB, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hlb := mann_schnirelmann_density h0A h0B hdenA hdenB (d * k)
        (mem_Icc.mpr ⟨Nat.mul_pos (by omega) hk, le_rfl⟩)
      have hmod_of {t x : ℕ} (hx : x ∈ periodicSet d t k) :
          (x = 0 ∧ x % d = 0) ∨ (1 ≤ x % d ∧ x % d ≤ t) :=
        (mem_insert.mp hx).elim (fun h => Or.inl ⟨h, h ▸ Nat.zero_mod d⟩)
          (fun h => Or.inr (mem_filter.mp h).2)
      have hsub : (A + B) ∩ Icc 1 (d * k) ⊆
          (Icc 1 (d * k)).filter fun x => 1 ≤ x % d ∧ x % d ≤ r + s := fun x hx => by
        obtain ⟨hxAB, hxIcc⟩ := mem_inter.mp hx
        obtain ⟨a, haA, b, hbB, rfl⟩ := mem_add.mp hxAB
        have ha := hmod_of haA
        have hb := hmod_of hbB
        have hlt : a % d + b % d < d := by rcases ha with _ | _ <;> rcases hb with _ | _ <;> omega
        refine mem_filter.mpr ⟨hxIcc, ?_⟩
        rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]
        rcases ha with ⟨rfl, _⟩ | _ <;> rcases hb with ⟨rfl, _⟩ | _ <;> grind
      have hcard := (card_le_card hsub).trans_eq (card_filter_mod_Icc hrs (d * k))
      rw [Nat.mul_div_right k (by omega), Nat.mul_mod_right, Nat.min_zero, add_zero] at hcard
      have hub := Nat.mul_le_mul_left d hcard
      rw [Nat.min_eq_right hrs.le, show (r + s) * (d * k) = d * (k * (r + s)) by ring] at hlb ⊢
      omega
  · have h0 : 0 ∈ Icc 0 (d * k) := mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩
    have hden {t : ℕ} (ht : t ≤ d) : ∀ m ∈ Icc 1 (d * k), t * m ≤ d * #(Icc 0 (d * k) ∩ Icc 1 m) :=
      fun m hm => by
        rw [inter_eq_right.mpr (Icc_subset_Icc (Nat.zero_le 1) (mem_Icc.mp hm).2),
          Nat.card_Icc, Nat.add_sub_cancel]
        exact Nat.mul_le_mul_right m ht
    refine ⟨Icc 0 (d * k), Icc 0 (d * k), h0, h0, hden hr, hden hs, ?_⟩
    have hsub : Icc 1 (d * k) ⊆ Icc 0 (d * k) + Icc 0 (d * k) :=
      (Icc_subset_Icc (Nat.zero_le 1) le_rfl).trans (subset_add_left _ h0)
    rw [inter_eq_right.mpr hsub, Nat.card_Icc, Nat.add_sub_cancel,
      Nat.min_eq_left (by omega : d ≤ r + s)]

end Cslib.Combinatorics.Additive
