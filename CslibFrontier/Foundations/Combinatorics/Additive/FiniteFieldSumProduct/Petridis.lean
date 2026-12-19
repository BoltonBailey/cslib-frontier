/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Relative Petridis / Katz–Shen Large-Subset Two-Summand Plünnecke Lemma

Strictly zero-`Real` (`assert_not_exists Real`), division-free `ℕ` formalization of the relative
Petridis / Katz–Shen large-subset two-summand Plünnecke–Petridis inequality.

## Main results

* `Cslib.Combinatorics.Additive.petridis_katz_shen_subset_mul` (and its `@[to_additive]` pair
  `Cslib.Combinatorics.Additive.petridis_katz_shen_subset_add`).

## References

* N. H. Katz and C.-Y. Shen, *A slight improvement to Garaev's sum product estimate*, Proc. Amer.
  Math. Soc. (2008).
* G. Petridis, *New proofs of Plünnecke-type estimates for product sets in groups*, Combinatorica
  (2012).
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive

open Finset
open scoped Pointwise

universe u

private lemma exists_min_ratio {α : Type*} (S : Finset α) (hS : S.Nonempty)
    (f g : α → ℕ) (hg : ∀ x ∈ S, 0 < g x) :
    ∃ x ∈ S, ∀ y ∈ S, f x * g y ≤ f y * g x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hS not_nonempty_empty
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, mem_singleton_self a, fun y hy => by rw [mem_singleton.1 hy]⟩
    · obtain ⟨x, hx, hxmin⟩ := ih hs fun z hz => hg z (mem_insert_of_mem hz)
      by_cases hcmp : f a * g x ≤ f x * g a
      · exact ⟨a, mem_insert_self a s, fun y hy => (mem_insert.1 hy).elim (fun h => h ▸ le_rfl)
          fun hys => by nlinarith [hg x (mem_insert_of_mem hx), hxmin y hys]⟩
      · exact ⟨x, mem_insert_of_mem hx, fun y hy =>
          (mem_insert.1 hy).elim (fun h => by subst h; omega) (hxmin y)⟩

@[to_additive]
private lemma petridis_relative_mul {G : Type u} [CommMonoid G] [IsCancelMul G] [DecidableEq G]
    {X B M N : Finset G} (hmin : ∀ U, U ⊆ X → U.Nonempty → #(X * B) * #U ≤ #(U * B) * #X)
    (hMN : M * B ⊆ N) (C : Finset G) :
    #((X * B * C) \ N) * #X ≤ #(X * B) * #((X * C) \ M) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | insert c C _ ih =>
    let U : Finset G := X.filter fun x => x * c ∈ X * C ∨ x * c ∈ M
    have hUX : U ⊆ X := filter_subset _ X
    have hunion : (X * insert c C) \ M = ((X * C) \ M) ∪ (X \ U).image (· * c) := by
      ext y
      simp only [mem_sdiff, mem_union, mem_image, mem_mul, mem_insert, U, mem_filter]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨x, hx, d, hdc | hd, rfl⟩, hyM⟩
        · subst hdc
          by_cases hxc : x * d ∈ X * C
          · exact Or.inl ⟨mem_mul.1 hxc, hyM⟩
          · exact Or.inr ⟨x, ⟨hx, fun h => h.2.elim (fun h1 => hxc (mem_mul.2 h1)) hyM⟩, rfl⟩
        · exact Or.inl ⟨⟨x, hx, d, hd, rfl⟩, hyM⟩
      · rintro (⟨⟨x, hx, d, hd, rfl⟩, hyM⟩ | ⟨x, ⟨hx, hnot⟩, rfl⟩)
        · exact ⟨⟨x, hx, d, Or.inr hd, rfl⟩, hyM⟩
        · exact ⟨⟨x, hx, c, Or.inl rfl, rfl⟩, fun hM => hnot ⟨hx, Or.inr hM⟩⟩
    have hdisj : Disjoint ((X * C) \ M) ((X \ U).image (· * c)) :=
      disjoint_left.2 fun _ hy1 hy2 => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy2
        exact (mem_sdiff.1 hx).2 (mem_filter.2 ⟨(mem_sdiff.1 hx).1, Or.inl (mem_sdiff.1 hy1).1⟩)
    have hsub : (X * B * insert c C) \ N ⊆
        ((X * B * C) \ N) ∪ ((X * B) \ (U * B)).image (· * c) := fun z hz => by
      obtain ⟨hz1, hzN⟩ := mem_sdiff.1 hz
      obtain ⟨w, hw, d, hd, rfl⟩ := mem_mul.1 hz1
      rcases mem_insert.1 hd with hdc | hdC
      · subst hdc
        by_cases hwUB : w ∈ U * B
        · obtain ⟨u, hu, b, hb, rfl⟩ := mem_mul.1 hwUB
          rcases (mem_filter.1 hu).2 with hucC | hucM
          · obtain ⟨x', hx', c', hc', hEq⟩ := mem_mul.1 hucC
            refine mem_union_left _ (mem_sdiff.2 ⟨?_, hzN⟩)
            rw [mul_right_comm u b d, ← hEq, mul_right_comm x' c' b]
            exact mul_mem_mul (mul_mem_mul hx' hb) hc'
          · exact absurd (mul_right_comm u b d ▸ hMN (mul_mem_mul hucM hb)) hzN
        · exact mem_union_right _ (mem_image.2 ⟨w, mem_sdiff.2 ⟨hw, hwUB⟩, rfl⟩)
      · exact mem_union_left _ (mem_sdiff.2 ⟨mul_mem_mul hw hdC, hzN⟩)
    have hcard_lhs : #((X * B * insert c C) \ N) ≤ #((X * B * C) \ N) + (#(X * B) - #(U * B)) :=
      ((card_le_card hsub).trans (card_union_le _ _)).trans_eq <| by
        rw [card_image_of_injective _ (mul_left_injective c),
          card_sdiff_of_subset (mul_subset_mul_right hUX)]
    have hstep : (#(X * B) - #(U * B)) * #X ≤ #(X * B) * (#X - #U) :=
      (Nat.sub_mul _ _ _).trans_le <| (Nat.mul_sub _ _ _).symm ▸ Nat.sub_le_sub_left
        (U.eq_empty_or_nonempty.elim (fun hU0 => by simp [hU0]) (hmin U hUX)) _
    rw [hunion, card_union_of_disjoint hdisj, card_image_of_injective _ (mul_left_injective c),
      card_sdiff_of_subset hUX, Nat.mul_add]
    exact ((Nat.mul_le_mul_right _ hcard_lhs).trans_eq (Nat.add_mul _ _ _)).trans
      (Nat.add_le_add ih hstep)

/-- **Relative Petridis / Katz–Shen large-subset two-summand Plünnecke lemma** in exact `ℕ`. -/
@[to_additive
/-- **Relative Petridis / Katz–Shen large-subset two-summand Plünnecke lemma** in exact `ℕ`. -/]
theorem petridis_katz_shen_subset_mul {G : Type u} [CommMonoid G] [IsCancelMul G] [DecidableEq G]
    (X B₁ B₂ : Finset G) (r s : ℕ) :
    ∃ X' : Finset G, X' ⊆ X ∧ (s - r) * #X ≤ s * #X' ∧
      r * #X * #(X' * B₁ * B₂) ≤ s * #(X * B₁) * #(X' * B₂) := by
  classical
  suffices hstrong : ∀ m : ℕ, ∀ S : Finset G, S ⊆ X → #(X \ S) = m →
      r * #X * #(S * B₁ * B₂) ≤ s * #(X * B₁) * #(S * B₂) →
      ∃ X' : Finset G, X' ⊆ X ∧ (s - r) * #X ≤ s * #X' ∧
        r * #X * #(X' * B₁ * B₂) ≤ s * #(X * B₁) * #(X' * B₂) from
    hstrong #X ∅ (empty_subset X) (by simp) (by simp)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hSX hm hinv
    by_cases hdone : s * #(X \ S) ≤ r * #X
    · refine ⟨S, hSX, ?_, hinv⟩
      have hmul : s * #(X \ S) + s * #S = s * #X := by
        rw [← Nat.mul_add, card_sdiff_add_card_eq_card hSX]
      rw [Nat.sub_mul]
      omega
    · have hgt : r * #X < s * #(X \ S) := Nat.lt_of_not_ge hdone
      have hXS_pos : 0 < #(X \ S) := Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hgt)
      let 𝒮 : Finset (Finset G) := (X \ S).powerset.filter Finset.Nonempty
      have hXS_mem : X \ S ∈ 𝒮 :=
        mem_filter.2 ⟨mem_powerset_self (X \ S), card_pos.1 hXS_pos⟩
      obtain ⟨Z, hZ𝒮, hZmin⟩ := exists_min_ratio 𝒮 ⟨X \ S, hXS_mem⟩
        (fun U => #(U * B₁)) Finset.card fun U hU => (mem_filter.1 hU).2.card_pos
      have hZXS : Z ⊆ X \ S := mem_powerset.1 (mem_filter.1 hZ𝒮).1
      have hZne : Z.Nonempty := (mem_filter.1 hZ𝒮).2
      have hZratio : r * #X * #(Z * B₁) ≤ s * #(X * B₁) * #Z := Nat.le_of_mul_le_mul_right
        (by
          have := Nat.mul_le_mul hgt.le ((hZmin (X \ S) hXS_mem).trans
            (Nat.mul_le_mul_right #Z (card_le_card (mul_subset_mul_right sdiff_subset))))
          linarith) hXS_pos
      have hrel := petridis_relative_mul (fun U hUZ hUne =>
          hZmin U (mem_filter.2 ⟨mem_powerset.2 (hUZ.trans hZXS), hUne⟩))
        (by rw [mul_assoc, mul_comm B₂ B₁, ← mul_assoc] : (S * B₂) * B₁ ⊆ S * B₁ * B₂) B₂
      have hstep : r * #X * #((Z * B₁ * B₂) \ (S * B₁ * B₂)) ≤
          s * #(X * B₁) * #((Z * B₂) \ (S * B₂)) := Nat.le_of_mul_le_mul_right
        (by
          have := Nat.mul_le_mul_left (r * #X) hrel
          have := Nat.mul_le_mul_right #((Z * B₂) \ (S * B₂)) hZratio
          linarith) hZne.card_pos
      have hcard_lt : #(X \ (S ∪ Z)) < m := hm ▸ card_lt_card
        ⟨sdiff_subset_sdiff Subset.rfl subset_union_left, fun hsub =>
          let ⟨z, hz⟩ := hZne
          (mem_sdiff.1 (hsub (hZXS hz))).2 (mem_union_right S hz)⟩
      have hinv' : r * #X * #((S ∪ Z) * B₁ * B₂) ≤ s * #(X * B₁) * #((S ∪ Z) * B₂) := by
        rw [union_mul, union_mul, union_mul, union_comm (S * B₁ * B₂), ← card_sdiff_add_card,
          union_comm (S * B₂), ← card_sdiff_add_card, Nat.mul_add, Nat.mul_add]
        exact Nat.add_le_add hstep hinv
      exact ih #(X \ (S ∪ Z)) hcard_lt (S ∪ Z)
        (union_subset hSX (hZXS.trans sdiff_subset)) rfl hinv'

end Cslib.Combinatorics.Additive
