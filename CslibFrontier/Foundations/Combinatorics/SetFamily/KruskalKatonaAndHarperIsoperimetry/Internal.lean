/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card

import Mathlib.Data.Finset.Range

/-!
# Strict-Order Rank and Initial-Segment Helpers

Internal Layer-A rank-counting and initial-segment infrastructure for finite strict total orders on
a `Finset`, shared privately by the colexicographic Kruskal–Katona module and Harper's vertex
isoperimetry module.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.KruskalKatonaAndHarper.Internal

/-- The strict lower-rank of `a ∈ L` under an irreflexive relation `r` is strictly less than
`L.card`. -/
theorem rank_lt_card {α : Type*} (L : Finset α) (r : α → α → Prop) [DecidableRel r]
    (hirr : ∀ a, ¬ r a a) {a : α} (ha : a ∈ L) :
    (L.filter fun b => r b a).card < L.card :=
  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ L, fun h => by
    have ha' : a ∈ L.filter fun b => r b a := by rw [h]; exact ha
    exact hirr a (Finset.mem_filter.mp ha').right⟩)

/-- Strict monotonicity of lower-rank under an irreflexive transitive relation `r`. -/
theorem rank_lt_rank {α : Type*} (L : Finset α) (r : α → α → Prop) [DecidableRel r]
    (hirr : ∀ a, ¬ r a a) (htrans : ∀ a b c, r a b → r b c → r a c)
    {a b : α} (ha : a ∈ L) (hab : r a b) :
    (L.filter fun c => r c a).card < (L.filter fun c => r c b).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun c hc => ?_, fun h => ?_⟩)
  · rw [Finset.mem_filter] at hc ⊢
    exact ⟨hc.left, htrans c a b hc.right hab⟩
  · have ha' : a ∈ L.filter fun c => r c b := Finset.mem_filter.mpr ⟨ha, hab⟩
    rw [← h, Finset.mem_filter] at ha'
    exact hirr a ha'.right

/-- Initial segments defined by lower-rank `< m` are downward closed under transitive `r`. -/
theorem filter_rank_lt_downward {α : Type*} (L : Finset α) (r : α → α → Prop) [DecidableRel r]
    (htrans : ∀ a b c, r a b → r b c → r a c) {m : ℕ} {a b : α}
    (ha : a ∈ L.filter fun x => (L.filter fun y => r y x).card < m)
    (hb : b ∈ L) (hba : r b a) :
    b ∈ L.filter fun x => (L.filter fun y => r y x).card < m := by
  refine Finset.mem_filter.mpr ⟨hb, lt_of_le_of_lt ?_ (Finset.mem_filter.mp ha).right⟩
  refine Finset.card_le_card fun c hc => ?_
  rw [Finset.mem_filter] at hc ⊢
  exact ⟨hc.left, htrans c b a hc.right hba⟩

/-- Lower-rank initial segments are monotone in the size parameter `m`. -/
theorem filter_rank_lt_mono {α : Type*} (L : Finset α) (r : α → α → Prop) [DecidableRel r]
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    (L.filter fun a => (L.filter fun b => r b a).card < m₁) ⊆
      (L.filter fun a => (L.filter fun b => r b a).card < m₂) := fun _ ha =>
  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).left,
    lt_of_lt_of_le (Finset.mem_filter.mp ha).right h⟩

/-- Once `m ≥ L.card`, the lower-rank initial segment recovers all of `L`. -/
theorem filter_rank_lt_eq_self {α : Type*} (L : Finset α) (r : α → α → Prop) [DecidableRel r]
    (hirr : ∀ a, ¬ r a a) {m : ℕ} (hm : L.card ≤ m) :
    (L.filter fun a => (L.filter fun b => r b a).card < m) = L :=
  Finset.filter_true_of_mem fun _ ha => lt_of_lt_of_le (rank_lt_card L r hirr ha) hm

/-- The first `m` elements of `L` under a strict total order `r` have cardinality
`min m L.card`. -/
theorem card_filter_rank_lt {α : Type*} (L : Finset α)
    (r : α → α → Prop) [DecidableRel r]
    (hirr : ∀ a, ¬ r a a) (htrans : ∀ a b c, r a b → r b c → r a c)
    (htot : ∀ a b, a ≠ b → r a b ∨ r b a) (m : ℕ) :
    (L.filter fun a => (L.filter fun b => r b a).card < m).card = min m L.card := by
  let rk : α → ℕ := fun a => (L.filter fun b => r b a).card
  have hrk_inj : Set.InjOn rk L := fun a ha b hb hEq => by
    by_contra hne
    rcases htot a b hne with hab | hba
    · exact (rank_lt_rank L r hirr htrans ha hab).ne hEq
    · exact (rank_lt_rank L r hirr htrans hb hba).ne hEq.symm
  have himg_eq : L.image rk = Finset.range L.card :=
    Finset.eq_of_subset_of_card_le
      (fun _ hk => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
        exact Finset.mem_range.mpr (rank_lt_card L r hirr ha))
      (by rw [Finset.card_range, Finset.card_image_of_injOn hrk_inj])
  have hfilt_img : (L.filter fun a => rk a < m).image rk = Finset.range (min m L.card) := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, lt_min_iff]
    refine ⟨fun ⟨a, ⟨ha, hlt⟩, hEq⟩ => hEq ▸ ⟨hlt, rank_lt_card L r hirr ha⟩, fun ⟨hkm, hkL⟩ => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (himg_eq ▸ Finset.mem_range.mpr hkL)
    exact ⟨a, ⟨ha, hkm⟩, rfl⟩
  rw [← Finset.card_image_of_injOn (hrk_inj.mono (Finset.filter_subset _ L)), hfilt_img,
    Finset.card_range]

/-- Every downward-closed subset `S ⊆ L` under a strict total order `r` equals the initial segment
of `L` of cardinality `S.card`. -/
theorem eq_filter_rank_lt_of_downward {α : Type*} (L : Finset α) {S : Finset α}
    (r : α → α → Prop) [DecidableRel r]
    (hirr : ∀ a, ¬ r a a) (htrans : ∀ a b c, r a b → r b c → r a c)
    (htot : ∀ a b, a ≠ b → r a b ∨ r b a)
    (hSL : S ⊆ L) (hdown : ∀ a ∈ S, ∀ b ∈ L, r b a → b ∈ S) :
    S = L.filter fun a => (L.filter fun b => r b a).card < S.card := by
  let I := L.filter fun a => (L.filter fun b => r b a).card < S.card
  have hcard : I.card = S.card := by
    rw [card_filter_rank_lt L r hirr htrans htot S.card, min_eq_left (Finset.card_le_card hSL)]
  have htot_sub : S ⊆ I ∨ I ⊆ S := by
    by_contra hnot
    rw [not_or, Finset.not_subset, Finset.not_subset] at hnot
    obtain ⟨⟨a, haS, haI⟩, ⟨b, hbI, hbS⟩⟩ := hnot
    rcases htot a b (fun h => haI (h ▸ hbI)) with hab | hba
    · exact haI (filter_rank_lt_downward L r htrans hbI (hSL haS) hab)
    · exact hbS (hdown a haS b (Finset.mem_filter.mp hbI).left hba)
  rcases htot_sub with h | h
  · exact Finset.eq_of_subset_of_card_le h hcard.le
  · exact (Finset.eq_of_subset_of_card_le h hcard.ge).symm

end Cslib.Combinatorics.KruskalKatonaAndHarper.Internal
