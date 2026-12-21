/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic.Ring

/-!
# The sunflower lemma

A family of sets is a *sunflower* with core `K` when every member contains `K` and any two distinct
members intersect in `K`. The Erdős–Rado sunflower lemma says that a family of more than
`(p - 1) ^ w * w!` sets, each of at most `w` elements, contains a sunflower with `p` petals
[Erdős and Rado][ErdosRado1960].

The proof takes a maximal subfamily of pairwise disjoint sets. If it has `p` members, it is a
sunflower with empty core. Otherwise its union is small and meets every nonempty set of the family,
so some point lies in many sets; removing that point from them and applying the lemma for size
`w - 1` gives a sunflower, and putting the point back gives one for the family.

## Main definitions

* `Cslib.IsSunflower`, `Cslib.ContainsSunflower`.
* `Cslib.sunflowerBound`: `(p - 1) ^ w * w!`.

## Main results

* `Cslib.containsSunflower_of_forall_card_le`: the sunflower lemma.

## References

* [P. Erdős, R. Rado, *Intersection theorems for systems of sets*][ErdosRado1960]
-/

@[expose] public section

namespace Cslib

open Finset

variable {α : Type*} [DecidableEq α]

/-- `S` is a sunflower with core `K`: every member of `S` contains `K`, and any two distinct
members of `S` intersect in `K`. -/
def IsSunflower (S : Finset (Finset α)) (K : Finset α) : Prop :=
  (∀ s ∈ S, K ⊆ s) ∧ (S : Set (Finset α)).Pairwise fun s t => s ∩ t = K

/-- `F` contains a sunflower with `p` petals. -/
def ContainsSunflower (p : ℕ) (F : Finset (Finset α)) : Prop :=
  ∃ S ⊆ F, S.card = p ∧ ∃ K, IsSunflower S K

/-- The bound of the sunflower lemma for sets of size at most `w`: `(p - 1) ^ w * w!`. -/
def sunflowerBound (p w : ℕ) : ℕ := (p - 1) ^ w * w.factorial

/-- The sunflower bound is positive when `2 ≤ p`. -/
theorem sunflowerBound_pos {p : ℕ} (hp : 2 ≤ p) (w : ℕ) : 0 < sunflowerBound p w :=
  Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos w)

/-- A subfamily of a sunflower with core `K` is a sunflower with core `K`. -/
theorem IsSunflower.mono {S T : Finset (Finset α)} {K : Finset α} (h : IsSunflower T K)
    (hST : S ⊆ T) : IsSunflower S K :=
  ⟨fun s hs => h.1 s (hST hs), h.2.mono (coe_subset.2 hST)⟩

/-- The core of a sunflower is contained in every petal. -/
theorem IsSunflower.subset_of_mem {S : Finset (Finset α)} {K s : Finset α} (h : IsSunflower S K)
    (hs : s ∈ S) : K ⊆ s :=
  h.1 s hs

/-- Pairwise disjoint sets form a sunflower with empty core. -/
theorem isSunflower_empty_of_pairwise_disjoint {S : Finset (Finset α)}
    (h : (S : Set (Finset α)).Pairwise Disjoint) : IsSunflower S ∅ :=
  ⟨fun _ _ => empty_subset _, h.mono' fun _ _ hd => disjoint_iff_inter_eq_empty.1 hd⟩

/-- Adding a point to every member and to the core of a sunflower gives a sunflower. -/
theorem IsSunflower.image_insert {S : Finset (Finset α)} {K : Finset α} (h : IsSunflower S K)
    (x : α) : IsSunflower (S.image (insert x)) (insert x K) := by
  refine ⟨forall_mem_image.2 fun s hs => insert_subset_insert x (h.subset_of_mem hs), ?_⟩
  rw [coe_image]
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne
  rw [← insert_inter_distrib, h.2 hs ht (ne_of_apply_ne _ hne)]

private theorem containsSunflower_aux {p : ℕ} (hp : 2 ≤ p) :
    ∀ (w : ℕ) (F : Finset (Finset α)), (∀ s ∈ F, s.card ≤ w) →
      sunflowerBound p w < F.card → ContainsSunflower p F
  | 0, F, hF, hlarge => by
    obtain ⟨s, hs, t, ht, hne⟩ := one_lt_card.1
      (by simpa only [sunflowerBound, pow_zero, Nat.factorial_zero, mul_one] using hlarge)
    exact absurd (by grind [card_eq_zero]) hne
  | w + 1, F, hF, hlarge => by
    classical
    -- A maximal subfamily of pairwise disjoint sets.
    obtain ⟨D, hDmax⟩ := (F.powerset.filter fun D : Finset (Finset α) =>
      (D : Set (Finset α)).Pairwise Disjoint).exists_maximal ⟨∅, by simp⟩
    have ⟨hDF, hD⟩ : D ⊆ F ∧ (D : Set (Finset α)).Pairwise Disjoint := by
      simpa only [mem_filter, mem_powerset] using hDmax.1
    by_cases hpD : p ≤ D.card
    · obtain ⟨S, hSD, hS⟩ := exists_subset_card_eq hpD
      exact ⟨S, hSD.trans hDF, hS, ∅, isSunflower_empty_of_pairwise_disjoint (hD.mono hSD)⟩
    -- Every set of `F` disjoint from `U := D.biUnion id` lies in `D`.
    set U := D.biUnion id
    have hmemD : ∀ s ∈ F, Disjoint s U → s ∈ D := fun s hs hdisj =>
      hDmax.2 (mem_filter.2 ⟨mem_powerset.2 (insert_subset hs hDF),
        coe_insert s D ▸ hD.insert fun t ht _ =>
          have h := hdisj.mono_right (subset_biUnion_of_mem id ht)
          ⟨h, h.symm⟩⟩)
        (subset_insert s D) (mem_insert_self s D)
    -- Some point of `U` lies in more than `sunflowerBound p w` sets of `F`.
    set B := sunflowerBound p w
    obtain ⟨x, -, hx⟩ : ∃ x ∈ U, B < (F.filter (x ∈ ·)).card := by
      by_contra! h
      have hcover : F.erase ∅ ⊆ U.biUnion fun x => F.filter (x ∈ ·) := fun s hs => by
        obtain ⟨hs0, hsF⟩ := mem_erase.1 hs
        obtain ⟨x, hxs, hxU⟩ := not_disjoint_iff.1 fun hd =>
          hs0 (disjoint_self.1 (hd.mono_right (subset_biUnion_of_mem id (hmemD s hsF hd))))
        exact mem_biUnion.2 ⟨x, hxU, mem_filter.2 ⟨hsF, hxs⟩⟩
      have hU : U.card ≤ (D.erase ∅).card * (w + 1) :=
        card_biUnion_le.trans <| (sum_erase _ card_empty).symm.trans_le <|
          (sum_le_card_nsmul _ _ _ fun s hs => hF s (hDF (mem_of_mem_erase hs))).trans_eq
            (smul_eq_mul _ _)
      have hUB : (F.erase ∅).card ≤ (D.erase ∅).card * ((w + 1) * B) :=
        ((card_le_card hcover).trans (card_biUnion_le_card_mul _ _ _ h)).trans
          ((Nat.mul_le_mul_right B hU).trans_eq (Nat.mul_assoc _ _ _))
      have hDk : F.card ≤ D.card * ((w + 1) * B) := by
        by_cases hE : ∅ ∈ F
        · rw [← card_erase_add_one hE, ← card_erase_add_one (hmemD ∅ hE (disjoint_empty_left U)),
            Nat.add_mul, one_mul]
          have : 1 ≤ (w + 1) * B := Nat.mul_pos w.succ_pos (sunflowerBound_pos hp w)
          omega
        · rw [erase_eq_of_notMem hE] at hUB
          exact hUB.trans (Nat.mul_le_mul_right _ card_erase_le)
      have hsucc : sunflowerBound p (w + 1) = (p - 1) * ((w + 1) * B) := by
        simp only [B, sunflowerBound, pow_succ, Nat.factorial_succ]
        ring
      have := hDk.trans (Nat.mul_le_mul_right ((w + 1) * B) (show D.card ≤ p - 1 by omega))
      omega
    -- Remove `x`, apply the lemma for size `w`, and put `x` back.
    obtain ⟨S, hSG, hS, K, hSK⟩ := containsSunflower_aux hp w ((F.filter (x ∈ ·)).image (·.erase x))
      (forall_mem_image.2 fun t ht =>
        Nat.lt_succ_iff.1 ((card_erase_lt_of_mem (mem_filter.1 ht).2).trans_le
          (hF t (mem_filter.1 ht).1)))
      (by
        rwa [card_image_of_injOn
          (Set.LeftInvOn.injOn (f₁' := insert x) fun s hs => insert_erase (mem_filter.1 hs).2)])
    refine ⟨S.image (insert x), forall_mem_image.2 fun s hs => ?_,
      (card_image_of_injOn (Set.LeftInvOn.injOn (f₁' := (·.erase x)) fun s hs => ?_)).trans hS,
      insert x K, hSK.image_insert x⟩
    · obtain ⟨t, ht, rfl⟩ := mem_image.1 (hSG hs)
      simpa only [insert_erase (mem_filter.1 ht).2] using (mem_filter.1 ht).1
    · obtain ⟨u, -, rfl⟩ := mem_image.1 (hSG hs)
      exact erase_insert (notMem_erase x u)

/-- **The sunflower lemma** [Erdős and Rado][ErdosRado1960]. A family of more than
`(p - 1) ^ w * w!` sets of at most `w` elements contains a sunflower with `p` petals. -/
theorem containsSunflower_of_forall_card_le (p w : ℕ) (F : Finset (Finset α))
    (hF : ∀ s ∈ F, s.card ≤ w) (hlarge : sunflowerBound p w < F.card) :
    ContainsSunflower p F := by
  rcases Nat.lt_or_ge p 2 with hp | hp
  · -- At most one petal: any `p` sets with empty core will do.
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (show p ≤ F.card by omega)
    exact ⟨S, hS, hcard, ∅, isSunflower_empty_of_pairwise_disjoint fun s hs t ht hne =>
      absurd (card_le_one.1 (show S.card ≤ 1 by omega) s hs t ht) hne⟩
  exact containsSunflower_aux hp w F hF hlarge

end Cslib
