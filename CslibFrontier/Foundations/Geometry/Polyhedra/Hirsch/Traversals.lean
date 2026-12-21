/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Crossing

/-!
# Continuous interval trimming and traversal break counting

Provides the one-dimensional continuous-path primitives used to count how many breakpoints a
piecewise-linear path must accumulate when traversing ordered disjoint subintervals:

* `Cslib.Polyhedra.Hirsch.trim`: any continuous map whose endpoints span `[lo, hi]` restricts to a
  subinterval mapping onto `[lo, hi]` with endpoints hitting `lo` and `hi`.
* `Cslib.Polyhedra.Hirsch.breaks`, `breaks_mono`, `breaks_split`, `breaks_split_lt`: counting
  breakpoints from a finite cut set inside an open parameter interval `(a, b)`.
* `Cslib.Polyhedra.Hirsch.count_traversals`: traversing `count` ordered disjoint intervals each
  requiring at least `cost` breaks forces at least `count * cost` breaks in total.

## Main definitions

* `Cslib.Polyhedra.Hirsch.breaks`: number of elements of `cuts` strictly inside `(a, b)`.

## Main results

* `Cslib.Polyhedra.Hirsch.trim`: subinterval trimming for continuous maps spanning `[lo, hi]`.
* `Cslib.Polyhedra.Hirsch.breaks_mono`, `Cslib.Polyhedra.Hirsch.breaks_split`,
  `Cslib.Polyhedra.Hirsch.breaks_split_lt`: monotonicity and superadditivity of break counts.
* `Cslib.Polyhedra.Hirsch.count_traversals`: additive lower bound across ordered disjoint
  subintervals.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Traversals` of [OpenAI2026Hirsch] (source revision `3344da5`).
The directed helper `trim_forward` is `private`.

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch

variable {a b lo hi : ℝ} {read : ℝ → ℝ}

private theorem trim_forward (hc : Continuous read) (hab : a ≤ b)
    (hl : lo < hi) (ha : read a ≤ lo) (hb : hi ≤ read b) :
    ∃ s t, a ≤ s ∧ s < t ∧ t ≤ b ∧ read s = lo ∧ read t = hi ∧
      MapsTo read (Icc s t) (Icc lo hi) := by
  have compact (u v target : ℝ) : IsCompact (Icc u v ∩ read ⁻¹' {target}) :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨t, ⟨⟨hat, htb⟩, (ht : read t = hi)⟩, hmin⟩ := (compact a b hi).exists_isLeast
    (intermediate_value_Icc hab hc.continuousOn ⟨ha.trans hl.le, hb⟩)
  obtain ⟨s, ⟨⟨has, hst⟩, (hs : read s = lo)⟩, hmax⟩ := (compact a t lo).exists_isGreatest
    (intermediate_value_Icc hat hc.continuousOn ⟨ha, ht ▸ hl.le⟩)
  refine ⟨s, t, has, lt_of_le_of_ne hst (by grind), htb, hs, ht, fun u ⟨hsu, hut⟩ => ⟨?_, ?_⟩⟩
  · by_contra! hn
    obtain ⟨v, ⟨huv, hvt⟩, hv⟩ := intermediate_value_Icc hut hc.continuousOn ⟨hn.le, ht ▸ hl.le⟩
    grind [hmax ⟨⟨(has.trans hsu).trans huv, hvt⟩, hv⟩]
  · by_contra! hn
    obtain ⟨v, ⟨hsv, hvu⟩, hv⟩ := intermediate_value_Icc hsu hc.continuousOn ⟨hs ▸ hl.le, hn.le⟩
    grind [hmin ⟨⟨has.trans hsv, (hvu.trans hut).trans htb⟩, hv⟩]

/-- If a continuous map `read` spans `[lo, hi]` between `a` and `b`, there is a subinterval
`[s, t] ⊆ [a, b]` on which `read` maps into `[lo, hi]` with endpoints hitting `lo` and `hi`. -/
theorem trim (hc : Continuous read) (hab : a ≤ b) (hl : lo < hi)
    (hspan : Spans (read a) (read b) lo hi) :
    ∃ s t, a ≤ s ∧ s < t ∧ t ≤ b ∧
      ((read s = lo ∧ read t = hi) ∨ (read s = hi ∧ read t = lo)) ∧
      MapsTo read (Icc s t) (Icc lo hi) := by
  rcases le_total (read a) (read b) with hle | hle
  · obtain ⟨s, t, hs, hst, ht, hf, hg, hm⟩ :=
      trim_forward hc hab hl (by grind [Spans]) (by grind [Spans])
    exact ⟨s, t, hs, hst, ht, Or.inl ⟨hf, hg⟩, hm⟩
  · obtain ⟨s, t, hs, hst, ht, hf, hg, hm⟩ := trim_forward hc.neg hab (neg_lt_neg hl)
      (by simp only [Pi.neg_apply]; grind [Spans]) (by simp only [Pi.neg_apply]; grind [Spans])
    exact ⟨s, t, hs, hst, ht, Or.inr ⟨neg_inj.mp hf, neg_inj.mp hg⟩,
      fun u hu => ⟨neg_le_neg_iff.mp (hm hu).2, neg_le_neg_iff.mp (hm hu).1⟩⟩

/-- Number of breakpoints from `cuts` strictly inside the open interval `(a, b)`. -/
def breaks (cuts : Finset ℝ) (a b : ℝ) : ℕ := (cuts.filter (· ∈ Ioo a b)).card

/-- Break counts are monotone with respect to interval inclusion. -/
theorem breaks_mono (cuts : Finset ℝ) {s t : ℝ} (hs : a ≤ s) (ht : t ≤ b) :
    breaks cuts s t ≤ breaks cuts a b :=
  Finset.card_le_card fun _ h => by simp only [Finset.mem_filter, mem_Ioo] at h ⊢; grind

private theorem breaks_union_card (cuts : Finset ℝ) (a u b : ℝ) :
    breaks cuts a u + breaks cuts u b =
      (cuts.filter (· ∈ Ioo a u) ∪ cuts.filter (· ∈ Ioo u b)).card :=
  (Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h₁ h₂ => by
    simp only [Finset.mem_filter, mem_Ioo] at h₁ h₂; grind)).symm

private theorem breaks_union_subset (cuts : Finset ℝ) {u : ℝ} (hu : u ∈ Icc a b) :
    cuts.filter (· ∈ Ioo a u) ∪ cuts.filter (· ∈ Ioo u b) ⊆ cuts.filter (· ∈ Ioo a b) :=
  fun _ h => by simp only [Finset.mem_union, Finset.mem_filter, mem_Ioo] at h ⊢; grind

/-- Splitting `[a, b]` at `u ∈ [a, b]` cannot increase the sum of strict interior break counts. -/
theorem breaks_split (cuts : Finset ℝ) {u : ℝ} (hu : u ∈ Icc a b) :
    breaks cuts a u + breaks cuts u b ≤ breaks cuts a b :=
  breaks_union_card cuts a u b ▸ Finset.card_le_card (breaks_union_subset cuts hu)

/-- Splitting `(a, b)` at a breakpoint `u ∈ cuts ∩ (a, b)` strictly decreases the sum of interior
break counts. -/
theorem breaks_split_lt (cuts : Finset ℝ) {u : ℝ} (hu : u ∈ Ioo a b) (hm : u ∈ cuts) :
    breaks cuts a u + breaks cuts u b < breaks cuts a b :=
  breaks_union_card cuts a u b ▸ Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset (breaks_union_subset cuts ⟨hu.1.le, hu.2.le⟩)).mpr
      ⟨u, Finset.mem_filter.mpr ⟨hm, hu⟩, by simp⟩)

/-- If a continuous map `read` spans `count` ordered disjoint intervals `[left i, right i]` on
`[a, b]`, and spanning any one of them requires at least `cost` breaks, then `[a, b]` contains at
least `count * cost` breaks. -/
theorem count_traversals (cuts : Finset ℝ) (hc : Continuous read) (cost : ℕ)
    {count : ℕ} (left right : Fin count → ℝ) (hw : ∀ idx, left idx < right idx)
    (ho : ∀ first last, first < last → right first ≤ left last)
    (hab : a ≤ b) (hs : ∀ idx, Spans (read a) (read b) (left idx) (right idx))
    (hb : ∀ idx s t, a ≤ s → s ≤ t → t ≤ b →
      Spans (read s) (read t) (left idx) (right idx) → cost ≤ breaks cuts s t) :
    count * cost ≤ breaks cuts a b := by
  simp only [Spans] at hs hb
  induction count generalizing a b with
  | zero => simp
  | succ count ih =>
    have hrest : ∀ f l : Fin count, f < l → right f.succ ≤ left l.succ :=
      fun _ _ h => ho _ _ (Fin.succ_lt_succ_iff.mpr h)
    rcases le_total (read a) (read b) with hle | hle
    · simp only [min_eq_left hle, max_eq_right hle] at hs
      obtain ⟨u, hu, he⟩ :=
        intermediate_value_Icc hab hc.continuousOn ⟨(hs 0).1.trans (hw 0).le, (hs 0).2⟩
      have hf := hb 0 a u le_rfl hu.1 hu.2 ⟨min_le_of_left_le (hs 0).1, le_max_of_le_right he.ge⟩
      have hl := ih (left ∘ Fin.succ) (right ∘ Fin.succ) (fun _ => hw _) hrest hu.2
        (fun i => ⟨min_le_of_left_le (he.trans_le (ho 0 i.succ (Fin.succ_pos i))),
          le_max_of_le_right (hs i.succ).2⟩) (fun i s t h => hb i.succ s t (hu.1.trans h))
      linarith [hf, hl, breaks_split cuts hu, Nat.succ_mul count cost]
    · simp only [min_eq_right hle, max_eq_left hle] at hs
      obtain ⟨u, hu, he⟩ :=
        intermediate_value_Icc' hab hc.continuousOn ⟨(hs 0).1.trans (hw 0).le, (hs 0).2⟩
      have hf := hb 0 u b hu.1 hu.2 le_rfl ⟨min_le_of_right_le (hs 0).1, le_max_of_le_left he.ge⟩
      have hl := ih (left ∘ Fin.succ) (right ∘ Fin.succ) (fun _ => hw _) hrest hu.1
        (fun i => ⟨min_le_of_right_le (he.trans_le (ho 0 i.succ (Fin.succ_pos i))),
          le_max_of_le_left (hs i.succ).2⟩)
        (fun i s t h₁ h₂ h₃ => hb i.succ s t h₁ h₂ (h₃.trans hu.2))
      linarith [hf, hl, breaks_split cuts hu, Nat.succ_mul count cost]

end Cslib.Polyhedra.Hirsch
