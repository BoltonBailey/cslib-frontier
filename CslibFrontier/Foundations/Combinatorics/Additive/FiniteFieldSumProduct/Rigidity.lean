/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Subfield.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
import Mathlib.Algebra.Ring.Action.Pointwise.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Subfield-Coset Sum–Product Rigidity over Fields

Strictly zero-`Real` (`assert_not_exists Real`), purely algebraic characterization of finite subsets
`A` of a field `F` achieving equality `max (#(A + A)) (#(A * A)) = #A` (nonzero dilates of finite
subfields, plus sets of cardinality at most `1`) and its specialization to prime fields `ZMod p`.

## Main results

* `Cslib.Combinatorics.Additive.max_card_add_card_mul_eq_iff`
* `Cslib.Combinatorics.Additive.max_card_add_card_mul_eq_iff_zmod`
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive

open Finset
open scoped Pointwise

universe u

@[local simp]
private lemma card_mul_smul_finset₀ {F : Type u} [Field F] [DecidableEq F]
    {u : F} (hu : u ≠ 0) (A : Finset F) :
    #(u • A * (u • A)) = #(A * A) := by
  rw [smul_mul_smul_comm, card_smul_finset₀ (mul_ne_zero hu hu)]

private lemma zero_mem_of_max_card_add_mul_eq {F : Type u} [Field F] [DecidableEq F]
    {A : Finset F} (hA2 : 2 ≤ #A) (hAdd_eq : #(A + A) = #A) (hMul_le : #(A * A) ≤ #A) :
    (0 : F) ∈ A := by
  by_contra h0not
  obtain ⟨u, huA⟩ := card_pos.1 (by omega : 0 < #A)
  have hu0 : u ≠ 0 := fun h => h0not (h ▸ huA)
  have hinv : u⁻¹ ≠ 0 := inv_ne_zero hu0
  let G : Finset F := u⁻¹ • A
  have hG_card : #G = #A := card_smul_finset₀ hinv A
  have h1G : (1 : F) ∈ G := mem_smul_finset.2 ⟨u, huA, inv_mul_cancel₀ hu0⟩
  have hGG_eq : G * G = G := (eq_of_subset_of_card_le
    (fun x hx => by simpa using mul_mem_mul h1G hx) (by simp [G, hinv, hG_card, hMul_le])).symm
  have hadd_trans (g : F) (hg : g ∈ G) : G.image (g + ·) = G + G :=
    eq_of_subset_of_card_le
      (fun _ hz => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        exact add_mem_add hg hx)
      (by rw [card_image_of_injective G (add_right_injective g), ← smul_add, card_smul_finset₀ hinv,
        hAdd_eq, hG_card])
  let H : Finset F := G.image (· - 1)
  have hH_mem (x : F) : x ∈ H ↔ 1 + x ∈ G :=
    ⟨fun h => by
      obtain ⟨g, hg, hEq⟩ := mem_image.1 h
      exact (show 1 + x = g by linear_combination -hEq) ▸ hg,
     fun h => mem_image.2 ⟨1 + x, h, add_sub_cancel_left 1 x⟩⟩
  have hH_add {x y : F} (hx : x ∈ H) (hy : y ∈ H) : x + y ∈ H := by
    obtain ⟨g, hgG, hgEq⟩ :=
      mem_image.1 (hadd_trans 1 h1G ▸ add_mem_add ((hH_mem x).1 hx) ((hH_mem y).1 hy))
    exact (hH_mem _).2 ((show 1 + (x + y) = g by linear_combination -hgEq) ▸ hgG)
  have hH_neg {x : F} (hx : x ∈ H) : -x ∈ H := by
    obtain ⟨g, hgG, hgEq⟩ :=
      mem_image.1 (hadd_trans (1 + x) ((hH_mem x).1 hx) ▸ add_mem_add h1G h1G)
    exact (hH_mem _).2 ((show 1 + (-x) = g by linear_combination -hgEq) ▸ hgG)
  have hH_mul {k h : F} (hk : k ∈ H) (hh : h ∈ H) : k * h ∈ H := by
    have hprod : k + h + k * h ∈ H := (hH_mem _).2 <|
      (show 1 + (k + h + k * h) = (1 + k) * (1 + h) by ring) ▸
        (hGG_eq ▸ mul_mem_mul ((hH_mem k).1 hk) ((hH_mem h).1 hh))
    exact (show k + h + k * h + -(k + h) = k * h by ring) ▸ hH_add hprod (hH_neg (hH_add hk hh))
  have hH_card : #H = #A := (card_image_of_injective G sub_left_injective).trans hG_card
  obtain ⟨k, hkH, hk0⟩ := exists_mem_ne (by omega : 1 < #H) 0
  obtain ⟨h₁, hh₁, heq⟩ := surjOn_of_injOn_of_card_le (k * ·) (fun _ => hH_mul hkH)
    (mul_right_injective₀ hk0).injOn le_rfl hkH
  have h1H : (1 : F) ∈ H := (mul_left_cancel₀ hk0 (by simpa using heq) : h₁ = 1) ▸ hh₁
  exact ((zero_mem_smul_finset_iff hinv).not.2 h0not) (by simpa using (hH_mem (-1)).1 (hH_neg h1H))

/-- **Exact subfield-coset sum–product rigidity characterization** over every field `F`. -/
theorem max_card_add_card_mul_eq_iff (F : Type u) [Field F] [DecidableEq F]
    (A : Finset F) :
    max (#(A + A)) (#(A * A)) = #A ↔
      #A ≤ 1 ∨ ∃ (K : Subfield F) (u : F), u ≠ 0 ∧ ∀ x : F, x ∈ A ↔ ∃ y : F, y ∈ K ∧ u * y = x := by
  refine ⟨fun hmax => ?_, ?_⟩
  · by_cases hle1 : #A ≤ 1
    · exact Or.inl hle1
    · right
      have hAdd_le : #(A + A) ≤ #A := (le_max_left _ _).trans_eq hmax
      have hMul_le : #(A * A) ≤ #A := (le_max_right _ _).trans_eq hmax
      have h0A : (0 : F) ∈ A := zero_mem_of_max_card_add_mul_eq (by omega)
        (le_antisymm hAdd_le (A.card_le_card_add_left (card_pos.1 (by omega)))) hMul_le
      obtain ⟨u, huA, hu0⟩ := exists_mem_ne (by omega : 1 < #A) 0
      have hinv : u⁻¹ ≠ 0 := inv_ne_zero hu0
      let S : Finset F := u⁻¹ • A
      have hS_card : #S = #A := card_smul_finset₀ hinv A
      have h0S : (0 : F) ∈ S := mem_smul_finset.2 ⟨0, h0A, mul_zero _⟩
      have h1S : (1 : F) ∈ S := mem_smul_finset.2 ⟨u, huA, inv_mul_cancel₀ hu0⟩
      have hSS_add : S + S = S := (eq_of_subset_of_card_le
        (fun x hx => by simpa using add_mem_add h0S hx)
        (by simp [S, ← smul_add, card_smul_finset₀ hinv, hAdd_le])).symm
      have hSS_mul : S * S = S := (eq_of_subset_of_card_le
        (fun x hx => by simpa using mul_mem_mul h1S hx) (by simp [S, hinv, hS_card, hMul_le])).symm
      let K : Subfield F :=
        { carrier := (S : Set F), zero_mem' := h0S, one_mem' := h1S,
          add_mem' := fun hx hy => hSS_add ▸ add_mem_add hx hy,
          neg_mem' := fun {x} hx =>
            let ⟨y, hy, hxy⟩ := surjOn_of_injOn_of_card_le (x + ·)
              (fun _ hy => hSS_add ▸ add_mem_add hx hy) (add_right_injective x).injOn le_rfl h0S
            (show y = -x by linear_combination hxy) ▸ hy,
          mul_mem' := fun hx hy => hSS_mul ▸ mul_mem_mul hx hy,
          inv_mem' := fun {x} hx => if hx0 : x = 0 then by simpa [hx0] using h0S else
            let ⟨y, hy, hxy⟩ := surjOn_of_injOn_of_card_le (x * ·)
              (fun _ hy => hSS_mul ▸ mul_mem_mul hx hy) (mul_right_injective₀ hx0).injOn le_rfl h1S
            (mul_left_cancel₀ hx0 (by simpa [mul_inv_cancel₀ hx0] using hxy) : y = x⁻¹) ▸ hy }
      refine ⟨K, u, hu0, fun x => ⟨fun hxA => ⟨u⁻¹ * x, mem_smul_finset.2 ⟨x, hxA, rfl⟩,
        by rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]⟩, fun ⟨y, hyS, hy⟩ => by
          obtain ⟨a, haA, rfl⟩ := mem_smul_finset.1 hyS
          simpa [← hy, ← mul_assoc, mul_inv_cancel₀ hu0] using haA⟩⟩
  · rintro (hle1 | ⟨K, u, hu0, hAK⟩)
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hle1 with h0 | h1
      · simp [card_eq_zero.1 h0]
      · obtain ⟨a, rfl⟩ := card_eq_one.1 h1
        simp
    · have hadd : A + A = A := ext fun x => by
        rw [mem_add, hAK x]
        refine ⟨fun ⟨_, ha, _, hb, hEq⟩ => ?_, fun ⟨y, hy, hEq⟩ =>
          ⟨0, (hAK 0).2 ⟨0, K.zero_mem, mul_zero u⟩, u * y, (hAK _).2 ⟨y, hy, rfl⟩,
            by simp [hEq]⟩⟩
        obtain ⟨ya, hya, rfl⟩ := (hAK _).1 ha
        obtain ⟨yb, hyb, rfl⟩ := (hAK _).1 hb
        exact ⟨ya + yb, K.add_mem hya hyb, by linear_combination hEq⟩
      have hmul : A * A = u • A := ext fun x => by
        rw [mem_mul, mem_smul_finset]
        refine ⟨fun ⟨_, ha, _, hb, hEq⟩ => ?_, fun ⟨_, ha, hEq⟩ => ?_⟩
        · obtain ⟨ya, hya, rfl⟩ := (hAK _).1 ha
          obtain ⟨yb, hyb, rfl⟩ := (hAK _).1 hb
          exact ⟨u * (ya * yb), (hAK _).2 ⟨ya * yb, K.mul_mem hya hyb, rfl⟩,
            by linear_combination hEq⟩
        · obtain ⟨y, hy, rfl⟩ := (hAK _).1 ha
          exact ⟨u, (hAK u).2 ⟨1, K.one_mem, mul_one u⟩, u * y, (hAK _).2 ⟨y, hy, rfl⟩, hEq⟩
      rw [hadd, hmul, card_smul_finset₀ hu0, max_self]

/-- **Prime-field sum–product rigidity**: in `ZMod p`, `max (#(A + A)) (#(A * A)) = #A` iff
`#A ≤ 1 ∨ A = Finset.univ`. -/
theorem max_card_add_card_mul_eq_iff_zmod {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)) :
    max (#(A + A)) (#(A * A)) = #A ↔ #A ≤ 1 ∨ A = univ := by
  rw [max_card_add_card_mul_eq_iff (ZMod p) A]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨K, u, hu0, hAK⟩
    ext x
    simp only [mem_univ, iff_true]
    exact (hAK x).2 ⟨u⁻¹ * x, by simpa [ZMod.natCast_zmod_val] using natCast_mem K (u⁻¹ * x).val,
      by rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]⟩
  · rintro rfl
    exact ⟨⊤, 1, one_ne_zero, fun x => by simp⟩

end Cslib.Combinatorics.Additive
