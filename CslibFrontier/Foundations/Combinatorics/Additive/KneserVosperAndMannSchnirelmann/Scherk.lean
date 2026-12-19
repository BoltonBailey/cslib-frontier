/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Combinatorics.Additive.ETransform
import Mathlib.Tactic.Abel

/-!
# Scherk's Unique-Sum Theorem

Proves Scherk's (1955) theorem over any abelian group `G`: if `a₀ + b₀` has the unique
representation `(a₀, b₀)` in `A ×ˢ B`, then `#A + #B ≤ #(A + B) + 1`, via induction on `#B`
using Mathlib's `Finset.addDysonETransform`.

## Main results

* `Cslib.Combinatorics.Additive.scherk_card_add_le_of_unique_add`: Scherk's unique-sum bound.

## References

* P. Scherk, *Distinct elements in a set of sums*, Amer. Math. Monthly 62 (1955), 46–47.
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive

open Finset
open scoped Pointwise

universe u

private theorem scherk_zero_aux {G : Type u} [AddCommGroup G] [DecidableEq G] :
    ∀ m : ℕ, ∀ {A B : Finset G}, 0 ∈ A → 0 ∈ B → #B = m →
      (∀ a ∈ A, ∀ b ∈ B, a + b = 0 → a = 0 ∧ b = 0) →
      #A + #B ≤ #(A + B) + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro A B h0A h0B hm huniq
    by_cases hall : ∀ e ∈ A, e +ᵥ B ⊆ A
    · have hBsub : B ⊆ {0} := fun b hbB => by
        have hstab : b ∈ AddAction.stabilizer G A :=
          AddAction.mem_stabilizer_finset'.mpr fun a haA => by
            simpa only [vadd_eq_add, add_comm] using hall a haA (vadd_mem_vadd_finset hbB)
        have hnegb_A : -b ∈ A := by
          simpa only [vadd_eq_add, add_zero] using
            AddAction.mem_stabilizer_finset'.mp ((AddAction.stabilizer G A).neg_mem hstab) h0A
        exact mem_singleton.mpr (huniq (-b) hnegb_A b hbB (neg_add_cancel b)).2
      have hBeq0 : B = {0} := Subset.antisymm hBsub (singleton_subset_iff.mpr h0B)
      rw [hBeq0, add_comm A {0}, card_singleton_add, card_singleton]
    · push Not at hall
      obtain ⟨e, heA, hnot_sub⟩ := hall
      set p := Finset.addDysonETransform e (A, B)
      have hsum_eq : #p.1 + #p.2 = #A + #B := Finset.addDysonETransform.card e (A, B)
      have hsub_AB : p.1 + p.2 ⊆ A + B := Finset.addDysonETransform.subset e (A, B)
      have h0A' : 0 ∈ p.1 := subset_union_left h0A
      have h0B' : 0 ∈ p.2 :=
        mem_inter.mpr ⟨h0B, mem_vadd_finset.mpr ⟨e, heA, neg_add_cancel e⟩⟩
      have hB'lt : #p.2 < m := hm ▸ card_lt_card ⟨inter_subset_left, fun hsub =>
        hnot_sub (vadd_finset_subset_iff.mpr (hsub.trans inter_subset_right))⟩
      have huniq' : ∀ u ∈ p.1, ∀ v ∈ p.2, u + v = 0 → u = 0 ∧ v = 0 := by
        intro u hu v hv huv
        obtain ⟨hvB, hvnegA⟩ := mem_inter.mp hv
        obtain ⟨a₁, ha₁A, hnea₁⟩ := mem_vadd_finset.mp hvnegA
        rw [vadd_eq_add] at hnea₁
        rcases mem_union.mp hu with huA | hueB
        · exact huniq u huA v hvB huv
        · obtain ⟨b₂, hb₂B, rfl⟩ := mem_vadd_finset.mp hueB
          rw [vadd_eq_add] at huv ⊢
          have ha₁b₂ : a₁ + b₂ = 0 := by
            have h1 : a₁ + b₂ = (e + b₂) + (-e + a₁) := by abel
            rw [h1, hnea₁, huv]
          obtain ⟨ha₁0, hb₂0⟩ := huniq a₁ ha₁A b₂ hb₂B ha₁b₂
          have hev : e + v = 0 := by rw [← hnea₁, add_neg_cancel_left, ha₁0]
          obtain ⟨he0, hv0⟩ := huniq e heA v hvB hev
          exact ⟨by rw [he0, hb₂0, add_zero], hv0⟩
      have hih := ih #p.2 hB'lt h0A' h0B' rfl huniq'
      have hAB'_le : #(p.1 + p.2) ≤ #(A + B) := card_le_card hsub_AB
      omega

/-- **Scherk's Theorem (1955):** in any abelian group `G`, if `a₀ + b₀` has the unique
representation `(a₀, b₀)` in `A ×ˢ B`, then `#A + #B ≤ #(A + B) + 1`. -/
theorem scherk_card_add_le_of_unique_add {G : Type u} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} {a₀ b₀ : G} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B)
    (huniq : ∀ a ∈ A, ∀ b ∈ B, a + b = a₀ + b₀ → a = a₀ ∧ b = b₀) :
    #A + #B ≤ #(A + B) + 1 := by
  set A₁ := (-a₀) +ᵥ A
  set B₁ := (-b₀) +ᵥ B
  have h0A₁ : 0 ∈ A₁ := mem_vadd_finset.mpr ⟨a₀, ha₀, neg_add_cancel a₀⟩
  have h0B₁ : 0 ∈ B₁ := mem_vadd_finset.mpr ⟨b₀, hb₀, neg_add_cancel b₀⟩
  have hAB₁_eq : A₁ + B₁ = (-(a₀ + b₀)) +ᵥ (A + B) := by
    simp only [A₁, B₁, ← singleton_add, neg_add, ← singleton_add_singleton]
    abel
  have huniq₁ : ∀ u ∈ A₁, ∀ v ∈ B₁, u + v = 0 → u = 0 ∧ v = 0 := by
    rintro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := mem_vadd_finset.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_vadd_finset.mp hv
    rw [vadd_eq_add, vadd_eq_add] at huv ⊢
    have hab : a + b = a₀ + b₀ := by
      have h1 : a + b = (a₀ + b₀) + ((-a₀ + a) + (-b₀ + b)) := by abel
      rw [h1, huv, add_zero]
    obtain ⟨ha_eq, hb_eq⟩ := huniq a ha b hb hab
    rw [ha_eq, hb_eq]
    exact ⟨neg_add_cancel a₀, neg_add_cancel b₀⟩
  have hres := scherk_zero_aux #B₁ h0A₁ h0B₁ rfl huniq₁
  rw [hAB₁_eq, card_vadd_finset, card_vadd_finset, card_vadd_finset] at hres
  exact hres

end Cslib.Combinatorics.Additive
