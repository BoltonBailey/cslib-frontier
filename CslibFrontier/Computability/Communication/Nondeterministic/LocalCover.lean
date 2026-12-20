/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Nondeterministic.CoverNumber
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Foundations.Combinatorics.SetFamily.PrivateIntersections
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The cost of limiting the local loads of a rectangle cover

In a cover of the `z`-entries of a Boolean function, each party sees a list of
possible witnesses. The local loads are the lengths of these lists, namely the
number of rectangles containing the given row or column on the corresponding side.
The total number of witnesses determines the fixed-length witness cost.

Pick one private entry per rectangle in an irredundant cover and assign it to one
rectangle of a minimum unrestricted cover. Among entries assigned to the same
rectangle, all cross pairs have value `z`. Thus every row list meets every column
list, and each chosen row and column meet in exactly their private witness.
The private intersection bounds control the size of each group separately.

## Main results

* `IsCover.card_le_mul_coverNumberFun_of_private`: if row and column loads are bounded by
  `a` and `b`, an irredundant cover has at most `(a+b-1) * choose (a+b-2) (a-1)` times
  the minimum unrestricted size. When both loads are at most two, the factor is four.
* `IsCover.exists_subcover_card_le_of_local`: every finite cover admits a subcover
  satisfying these bounds. Deleting rectangles can only decrease the local loads.
* `IsCover.exists_subcover_card_le_mul_four_pow`: a common local bound `k` costs
  at most a factor of `k * 4 ^ k` in the number of witnesses.

These are original bounds. The domain may be any product of sets, even infinite.
-/

public section

namespace Cslib.Communication.Nondeterministic

open Finset Cslib.ForMathlib.Finset

private theorem IsCover.exists_private_subcover {X Y κ : Type*} [Finite κ]
    {C : κ → Set X × Set Y} {z : Bool} {S : Set X} {T : Set Y} {R : X → Y → Bool → Prop}
    (hC : IsCover z R S T C) :
    ∃ s : Finset κ, IsCover z R S T (fun i : s => C i.val) ∧
      ∀ i : s, ∃ x : S, ∃ y : T, ∀ j : s, x.val ∈ (C j).1 ∧ y.val ∈ (C j).2 ↔ j = i := by
  classical
  have := Fintype.ofFinite κ
  let covers (s : Finset κ) := IsCover z R S T (fun i : s => C i.val)
  have hall : covers univ := by
    refine ⟨fun i => hC.1 i.val, fun x hx y hy hxy => ?_⟩
    obtain ⟨i, hi⟩ := hC.2 x hx y hy hxy
    exact ⟨⟨i, mem_univ i⟩, hi⟩
  obtain ⟨s, hs, hmin⟩ := exists_min_image (univ.powerset.filter covers) card
    ⟨univ, mem_filter.mpr ⟨mem_powerset.mpr (subset_refl _), hall⟩⟩
  have hcov := (mem_filter.mp hs).2
  refine ⟨s, hcov, fun i => ?_⟩
  by_contra h
  have herase : covers (s.erase i.val) := by
    refine ⟨fun j => hC.1 j.val, fun x hx y hy hxy => ?_⟩
    by_contra hno
    apply h
    refine ⟨⟨x, hx⟩, ⟨y, hy⟩, ?_⟩
    have hu (j : s) (hj : x ∈ (C j).1 ∧ y ∈ (C j).2) : j = i := by
      by_contra hji
      exact hno ⟨⟨j.val, mem_erase.mpr ⟨fun e => hji (Subtype.ext e), j.prop⟩⟩, hj⟩
    obtain ⟨k, hk⟩ := hcov.2 x hx y hy hxy
    refine fun j => ⟨hu j, fun hj => ?_⟩
    rwa [hj, ← hu k hk]
  have hle := hmin _ (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), herase⟩)
  exact (card_erase_lt_of_mem i.prop).not_ge hle

variable {X Y κ : Type*} [Fintype κ] {C : κ → Set X × Set Y}
  {z : Bool} {S : Set X} {T : Set Y} {f : X → Y → Bool} {a b : ℕ}

open Classical in
/-- **Private entries bound the total number of local witnesses.** If each rectangle
contains a pair in no other rectangle, the cover size is at most
`(a+b-1) * choose (a+b-2) (a-1)` times the unrestricted minimum. If both local bounds
are at most two, four suffices in place of this coefficient. -/
theorem IsCover.card_le_mul_coverNumberFun_of_private
    (hC : IsCover z (fun x y b => f x y = b) S T C)
    (ha : ∀ x ∈ S, #{i | x ∈ (C i).1} ≤ a)
    (hb : ∀ y ∈ T, #{i | y ∈ (C i).2} ≤ b)
    (hp : ∀ i, ∃ x : S, ∃ y : T, ∀ j, x.val ∈ (C j).1 ∧ y.val ∈ (C j).2 ↔ j = i) :
    (Fintype.card κ : ℕ∞) ≤ ↑((a + b - 1) * (a + b - 2).choose (a - 1)) *
      coverNumberFun z f S T ∧
      (a ≤ 2 → b ≤ 2 → (Fintype.card κ : ℕ∞) ≤ 4 * coverNumberFun z f S T) := by
  classical
  choose x y hxy using hp
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hC.coverNumberFun_le)
  obtain ⟨D, hD⟩ := coverNumberFun_le_iff.mp hr.ge
  obtain ⟨hmono, hcov⟩ := isCover_fun_iff.mp hD
  have hval (i : κ) : f (x i) (y i) = z := by
    obtain ⟨hx, hy⟩ := (hxy i i).mpr rfl
    exact hC.1 i _ (x i).prop hx _ (y i).prop hy
  choose g hg using fun i => hcov _ (x i).prop _ (y i).prop (hval i)
  let A (i : κ) := univ.filter fun j => (x i).val ∈ (C j).1
  let B (i : κ) := univ.filter fun j => (y i).val ∈ (C j).2
  have hdiag (i : κ) : A i ∩ B i = {i} := by
    ext j
    simp [A, B, hxy]
  have hcross (w : Fin r) (i) (hi : i ∈ univ.filter fun j => g j = w)
      (j) (hj : j ∈ univ.filter fun k => g k = w) : ¬ Disjoint (A i) (B j) := by
    have hx : (x i).val ∈ (D w).1 := (mem_filter.mp hi).2 ▸ (hg i).1
    have hy : (y j).val ∈ (D w).2 := (mem_filter.mp hj).2 ▸ (hg j).2
    obtain ⟨v, hvx, hvy⟩ := (isCover_fun_iff.mp hC).2 _ (x i).prop _ (y j).prop
      (hmono w _ (x i).prop hx _ (y j).prop hy)
    exact not_disjoint_iff.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hvx⟩,
      mem_filter.mpr ⟨mem_univ _, hvy⟩⟩
  have bound (k : ℕ) (hk : ∀ w, #{i | g i = w} ≤ k) :
      (Fintype.card κ : ℕ∞) ≤ k * coverNumberFun z f S T := by
    have H := card_le_mul_card_image_of_maps_to (s := univ) (f := g)
      (fun i _ => mem_univ _) k (fun w _ => hk w)
    rw [card_univ, card_univ, Fintype.card_fin] at H
    rw [← hr]
    exact_mod_cast H
  constructor
  · exact bound _ fun w => card_le_mul_choose_of_private_inter
      (fun i _ => ha _ (x i).prop) (fun i _ => hb _ (y i).prop)
      (fun i _ => hdiag i) (hcross w)
  intro ha2 hb2
  exact bound 4 fun w => card_le_four_of_private_inter
    (fun i _ => (ha _ (x i).prop).trans ha2) (fun i _ => (hb _ (y i).prop).trans hb2)
    (fun i _ => hdiag i) (hcross w)

open Classical in
/-- **Prune a locally bounded cover without changing its rectangles.** The resulting
subfamily satisfies both size bounds for private entries, relative to the least possible
number of rectangles in any cover of the same value on the same domain. -/
theorem IsCover.exists_subcover_card_le_of_local
    (hC : IsCover z (fun x y b => f x y = b) S T C)
    (ha : ∀ x ∈ S, #{i | x ∈ (C i).1} ≤ a)
    (hb : ∀ y ∈ T, #{i | y ∈ (C i).2} ≤ b) :
    ∃ s : Finset κ, IsCover z (fun x y b => f x y = b) S T (fun i : s => C i.val) ∧
      (∀ x ∈ S, #{i : s | x ∈ (C i.val).1} ≤ a) ∧
      (∀ y ∈ T, #{i : s | y ∈ (C i.val).2} ≤ b) ∧
      (#s : ℕ∞) ≤ ↑((a + b - 1) * (a + b - 2).choose (a - 1)) * coverNumberFun z f S T ∧
      (a ≤ 2 → b ≤ 2 → (#s : ℕ∞) ≤ 4 * coverNumberFun z f S T) := by
  classical
  obtain ⟨s, hs, hp⟩ := hC.exists_private_subcover
  have hsub (P : κ → Prop) : #{i : s | P i.val} ≤ #{i | P i} :=
    card_le_card_of_injOn Subtype.val
      (fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩) Subtype.val_injective.injOn
  have ha' (x) (hx : x ∈ S) := (hsub _).trans (ha x hx)
  have hb' (y) (hy : y ∈ T) := (hsub _).trans (hb y hy)
  refine ⟨s, hs, ha', hb', ?_⟩
  simpa only [Fintype.card_coe] using hs.card_le_mul_coverNumberFun_of_private ha' hb' hp

open Classical in
/-- For a common load limit `k`, pruning needs at most `k * 4 ^ k` times the minimum
unrestricted number of witnesses. This also holds for zero load, when the empty family
already covers all the required pairs. -/
theorem IsCover.exists_subcover_card_le_mul_four_pow {k : ℕ}
    (hC : IsCover z (fun x y b => f x y = b) S T C)
    (ha : ∀ x ∈ S, #{i | x ∈ (C i).1} ≤ k)
    (hb : ∀ y ∈ T, #{i | y ∈ (C i).2} ≤ k) :
    ∃ s : Finset κ, IsCover z (fun x y b => f x y = b) S T (fun i : s => C i.val) ∧
      (∀ x ∈ S, #{i : s | x ∈ (C i.val).1} ≤ k) ∧
      (∀ y ∈ T, #{i : s | y ∈ (C i.val).2} ≤ k) ∧
      (#s : ℕ∞) ≤ ↑(k * 4 ^ k) * coverNumberFun z f S T := by
  obtain ⟨s, hs, ha', hb', hsize, -⟩ := hC.exists_subcover_card_le_of_local ha hb
  have hfactor : (k + k - 1) * (k + k - 2).choose (k - 1) ≤ k * 4 ^ k := by
    cases k with
    | zero => simp
    | succ k =>
      rw [show k + 1 + (k + 1) - 2 = k + k by omega,
        show k + 1 + (k + 1) - 1 = k + k + 1 by omega, Nat.add_sub_cancel,
        Nat.add_one_mul_choose_eq (k + k) k, mul_comm _ (k + 1), show 4 = 2 ^ 2 by rfl, ← pow_mul]
      exact Nat.mul_le_mul_left _ ((Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
  exact ⟨s, hs, ha', hb', hsize.trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hfactor) zero_le)⟩

end Cslib.Communication.Nondeterministic
