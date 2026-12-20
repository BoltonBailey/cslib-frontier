/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Set.UnorderedInterval
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Uniform band arithmetic, empty-gap refinement, and grid counting

This module provides uniform time-band row characterizations, empty-gap refinement lemmas, and
band-occupancy / gap-vertex counting bounds on uniform child and parent grids.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.uniformBandFirst`,
  `Cslib.DataStructure.SplayTree.Geometry.uniformBandLast`: first and last positive rows of uniform
  time band `u`.
* `Cslib.DataStructure.SplayTree.Geometry.SameEmptyGap`: equivalence on empty columns sharing a
  maximal empty run in row/time band `r`.
* `Cslib.DataStructure.SplayTree.Geometry.uniformGapSlots`: available `(timeBand, gapIndex)`
  slots across `b` uniform time bands.
* `Cslib.DataStructure.SplayTree.Geometry.representativesInKeyBand`: points whose target lies in
  uniform key band `K`.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.uniformTimeBand_eq_iff`,
  `Cslib.DataStructure.SplayTree.Geometry.uniformBandLast_lt_first`: time-band row
  characterizations.
* `Cslib.DataStructure.SplayTree.Geometry.sameEmptyGap_iff_no_occupied_between`,
  `Cslib.DataStructure.SplayTree.Geometry.sameEmptyGap_of_image_refinement`,
  `Cslib.DataStructure.SplayTree.Geometry.sameEmptyGap_of_sourceVertex_eq`: empty-gap
  characterization, coarsening refinement, and source-vertex extraction.
* `sum_card_child_vertices_in_occupied_parent_cells_le_of_child_bands`: child vertex counts
  summed across occupied parent cells.
* `Cslib.DataStructure.SplayTree.Geometry.card_uniformGapSlots_le`: slot count bound `b + O.card`.
* `Cslib.DataStructure.SplayTree.Geometry.mul_card_image_parent_keyBand_le`: parent-vs-child band
  count bound.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

/-! ### Uniform time-band row bounds -/

/-- First positive integer row `u * D + 1` belonging to time band `u`. -/
@[expose] def uniformBandFirst (D u : ℕ) : ℤ := (u * D + 1 : ℕ)

/-- Last positive integer row `(u + 1) * D` belonging to time band `u`. -/
@[expose] def uniformBandLast (D u : ℕ) : ℤ := ((u + 1) * D : ℕ)

/-- A positive row `t` lies in uniform time band `u` iff `t` falls in
`[uniformBandFirst D u, uniformBandLast D u]`. -/
theorem uniformTimeBand_eq_iff {D u : ℕ} (hD : 0 < D) {t : ℤ} (ht : 0 < t) :
    uniformTimeBand D t = u ↔ uniformBandFirst D u ≤ t ∧ t ≤ uniformBandLast D u := by
  dsimp only [uniformTimeBand, uniformBandFirst, uniformBandLast]
  rw [Nat.div_eq_iff hD, Nat.add_mul, one_mul]
  omega

theorem uniformBandLast_lt_first {D u v : ℕ} (huv : u < v) :
    uniformBandLast D u < uniformBandFirst D v :=
  Int.ofNat_lt.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_right D huv))

/-! ### Empty-gap characterization and refinement -/

private theorem mem_occupiedColumns {α β : Type*} [DecidableEq α] [DecidableEq β]
    {occupied : Finset (α × β)} {r : β} {x : α} :
    x ∈ occupiedColumns occupied r ↔ (x, r) ∈ occupied := by
  simp only [occupiedColumns, Finset.mem_image, Finset.mem_filter, Prod.exists]
  grind

private theorem injOn_fst_filter_snd_eq {α β : Type*} [DecidableEq β]
    (occupied : Finset (α × β)) (r : β) :
    Set.InjOn Prod.fst (↑(occupied.filter fun q => q.2 = r) : Set (α × β)) :=
  fun _ hp _ hq h =>
    Prod.ext h ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)

theorem gapIndex_mono {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (r : β) : Monotone (gapIndex occupied r) :=
  Finset.orderedRank_mono _

/-- Two empty bands `x` and `y` in row `r` belong to the same maximal empty run. -/
@[expose] def SameEmptyGap {α β : Type*} [LinearOrder α] [DecidableEq β]
    (occupied : Finset (α × β)) (r : β) (x y : α) : Prop :=
  (x, r) ∉ occupied ∧ (y, r) ∉ occupied ∧ gapIndex occupied r x = gapIndex occupied r y

/-- Two columns belong to the same empty gap iff every intervening column in band `r` is
unoccupied. -/
theorem sameEmptyGap_iff_no_occupied_between {α β : Type*}
    [LinearOrder α] [DecidableEq β] (occupied : Finset (α × β)) (r : β) (x y : α) :
    SameEmptyGap occupied r x y ↔ ∀ z ∈ Set.uIcc x y, (z, r) ∉ occupied := by
  wlog hxy : x ≤ y generalizing x y
  · simpa only [SameEmptyGap, Set.uIcc_comm, eq_comm, and_left_comm] using
      this y x (le_of_not_ge hxy)
  refine ⟨fun ⟨_, hy, hgap⟩ z hz hzO => ?_, fun hno => ⟨hno x Set.left_mem_uIcc,
      hno y Set.right_mem_uIcc, (Finset.orderedRank_eq_iff_disjoint_Ico hxy).mpr
        (Set.disjoint_left.mpr fun z hzO hzx =>
          hno z (Set.mem_uIcc_of_le hzx.1 hzx.2.le) (mem_occupiedColumns.mp hzO))⟩⟩
  rw [Set.uIcc_of_le hxy] at hz
  rcases eq_or_lt_of_le hz.2 with rfl | hlt
  · exact hy hzO
  · exact Set.disjoint_left.mp ((Finset.orderedRank_eq_iff_disjoint_Ico hxy).mp hgap)
      (mem_occupiedColumns.mpr hzO) ⟨hz.1, hlt⟩

/-- Coarsening an occupied-cell image preserves empty gaps downward onto each child row. -/
theorem sameEmptyGap_of_image_refinement {α β γ δ : Type*}
    [LinearOrder α] [DecidableEq β] [LinearOrder γ] [DecidableEq δ]
    (occupied : Finset (α × β)) (f : α → γ) (g : β → δ) (hf : Monotone f)
    {r : β} {x y : α}
    (hgap : SameEmptyGap (occupied.image fun p => (f p.1, g p.2)) (g r) (f x) (f y)) :
    SameEmptyGap occupied r x y :=
  (sameEmptyGap_iff_no_occupied_between occupied r x y).mpr fun z hz hzO =>
    (sameEmptyGap_iff_no_occupied_between _ (g r) (f x) (f y)).mp hgap (f z)
      (hf.image_uIcc_subset ⟨z, hz, rfl⟩) (Finset.mem_image.mpr ⟨(z, r), hzO, rfl⟩)

/-- Points sharing a `sourceVertex` with unoccupied `sourceCell`s belong to the same empty gap in
their common source time band. -/
theorem sameEmptyGap_of_sourceVertex_eq {n : ℕ} {X : List (Fin n)} {G : History n}
    {W : ℕ} {p q : Point n}
    (hp : sourceCell G W p ∉ uniformOccupied X W)
    (hq : sourceCell G W q ∉ uniformOccupied X W)
    (hparent : sourceVertex X W G p = sourceVertex X W G q) :
    SameEmptyGap (uniformOccupied X W) (sourceBand G W p)
      (uniformKeyBand W p.1) (uniformKeyBand W q.1) := by
  have hrow : sourceBand G W p = sourceBand G W q := congrArg Prod.fst hparent
  exact ⟨hp, by simpa only [sourceCell, hrow] using hq,
    by simpa only [sourceVertex, hrow] using congrArg Prod.snd hparent⟩

/-! ### Child-vertex, gap-slot, and parent-band counting -/

private theorem mem_childBandRange {d u H : ℕ} (hd : 0 < d) :
    u ∈ Finset.Ico (H * d) ((H + 1) * d) ↔ u / d = H := by
  rw [Finset.mem_Ico, Nat.div_eq_iff hd, Nat.add_mul]
  omega

private theorem gapIndex_bounds_in_childBandRange (O : Finset (ℕ × ℕ))
    {d j K u : ℕ} (hd : 0 < d) (hj : j / d = K) :
    gapIndex O u (K * d) ≤ gapIndex O u j ∧
      gapIndex O u j ≤ gapIndex O u (K * d) +
        (O.filter fun q => q.2 = u ∧ q.1 / d = K).card := by
  obtain ⟨hstart, hend⟩ := Finset.mem_Ico.mp ((mem_childBandRange hd).mpr hj)
  refine ⟨gapIndex_mono O u hstart, ?_⟩
  have hcard (x : ℕ) : gapIndex O u x = (O.filter fun p => p.2 = u ∧ p.1 < x).card := by
    change ((occupiedColumns O u).filter (· < x)).card = _
    rw [occupiedColumns, Finset.filter_image,
      Finset.card_image_of_injOn ((injOn_fst_filter_snd_eq O u).mono (Finset.filter_subset _ _)),
      Finset.filter_filter]
  rw [hcard, hcard]
  refine (Finset.card_le_card fun q hq => ?_).trans (Finset.card_union_le _ _)
  simp only [Finset.mem_union, Finset.mem_filter] at hq ⊢
  by_cases hqstart : q.1 < K * d
  · exact .inl ⟨hq.1, hq.2.1, hqstart⟩
  · exact .inr ⟨hq.1, hq.2.1, (mem_childBandRange hd).mp
      (Finset.mem_Ico.mpr ⟨le_of_not_gt hqstart, hq.2.2.trans hend⟩)⟩

private theorem card_child_vertices_in_parent_cell_le_of_child_bands {α : Type*}
    (O : Finset (ℕ × ℕ)) (E : Finset α) (key time : α → ℕ) (Q : ℕ × ℕ)
    {d : ℕ} (hd : 0 < d) :
    (((E.filter fun p => (key p / d, time p / d) = Q).image
          fun p => (time p, gapIndex O (time p) (key p))).card) ≤
      d + (O.filter fun q => (q.1 / d, q.2 / d) = Q).card := by
  let V := (E.filter fun p => (key p / d, time p / d) = Q).image
    fun p => (time p, gapIndex O (time p) (key p))
  let U := Finset.Ico (Q.2 * d) ((Q.2 + 1) * d)
  have hrow (u : ℕ) : (V.filter fun v => v.1 = u).card ≤
      1 + (O.filter fun q => q.2 = u ∧ q.1 / d = Q.1).card := by
    have hc := Finset.card_le_card_of_injOn Prod.snd
      (s := V.filter fun v => v.1 = u)
      (t := Finset.Icc (gapIndex O u (Q.1 * d))
        (gapIndex O u (Q.1 * d) + (O.filter fun q => q.2 = u ∧ q.1 / d = Q.1).card))
      (fun v hv => by
        obtain ⟨hvV, hrow⟩ := Finset.mem_filter.mp hv
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hvV
        dsimp only at hrow
        subst hrow
        exact Finset.mem_Icc.mpr
          (gapIndex_bounds_in_childBandRange O hd (congrArg Prod.fst (Finset.mem_filter.mp hp).2)))
      (fun _ hv _ hw heq =>
        Prod.ext ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm) heq)
    rw [Nat.card_Icc] at hc
    omega
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := U) fun v hv => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hv
    exact (mem_childBandRange hd).mpr (congrArg Prod.snd (Finset.mem_filter.mp hp).2)]
  refine (Finset.sum_le_sum fun u _ => hrow u).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, mul_one,
    Finset.card_eq_sum_card_fiberwise (t := U) (f := Prod.snd) fun _ hq =>
      (mem_childBandRange hd).mpr (congrArg Prod.snd (Finset.mem_filter.mp hq).2)]
  congr 1
  · rw [Nat.card_Ico, Nat.add_mul]
    omega
  · refine Finset.sum_congr rfl fun u hu => congrArg Finset.card (Finset.ext fun q => ?_)
    have := (mem_childBandRange hd).mp hu
    simp only [Finset.mem_filter, Prod.ext_iff]
    grind

/-- Summing the counts across occupied parent cells charges every occupied child cell once. The
source labels need not come from a run. -/
theorem sum_card_child_vertices_in_occupied_parent_cells_le_of_child_bands {α : Type*}
    (O : Finset (ℕ × ℕ)) (E : Finset α) (key time : α → ℕ) {d : ℕ} [NeZero d] :
    (∑ Q ∈ O.image (fun q => (q.1 / d, q.2 / d)),
      ((E.filter fun p => (key p / d, time p / d) = Q).image
        fun p => (time p, gapIndex O (time p) (key p))).card) ≤
      d * (O.image fun q => (q.1 / d, q.2 / d)).card + O.card := by
  refine (Finset.sum_le_sum fun Q _ =>
    card_child_vertices_in_parent_cell_le_of_child_bands O E key time Q (NeZero.pos d)).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_card_fiberwise
    (fun _ hq => Finset.mem_image_of_mem (fun q : ℕ × ℕ => (q.1 / d, q.2 / d)) hq),
    Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]

/-- Available `(time band, gap index)` pairs. A row with `a` occupied cells has at most `a + 1`
gap indices, some possibly unattained. -/
@[expose] def uniformGapSlots (O : Finset (ℕ × ℕ)) (b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range b).biUnion fun u =>
    (Finset.range ((occupiedColumns O u).card + 1)).image fun g => (u, g)

/-- The number of available gap slots is at most one per time band plus one per occupied cell. -/
theorem card_uniformGapSlots_le (O : Finset (ℕ × ℕ)) (b : ℕ) :
    (uniformGapSlots O b).card ≤ b + O.card := by
  have h1 : (uniformGapSlots O b).card ≤ ∑ u ∈ Finset.range b, ((occupiedColumns O u).card + 1) :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ =>
      Finset.card_image_le.trans_eq (Finset.card_range _))
  simp only [occupiedColumns, Finset.card_image_of_injOn (injOn_fst_filter_snd_eq O _),
    Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Finset.card_range,
    Finset.sum_card_fiberwise_eq_card_filter O (Finset.range b) Prod.snd] at h1
  have := Finset.card_filter_le O fun q => q.2 ∈ Finset.range b
  omega

/-- Representatives with targets in one chosen parent key band. -/
@[expose] def representativesInKeyBand {n : ℕ} (W : ℕ) (E : Finset (Point n))
    (K : ℕ) : Finset (Point n) :=
  E.filter fun p => uniformKeyBand W p.1 = K

/-- Counting `d` matrix columns for each parent target band costs at most twice the child key
width. -/
theorem mul_card_image_parent_keyBand_le {n D d : ℕ} (hD : 0 < D) [NeZero d]
    (hfactor : d ≤ n ⌈/⌉ D) (E : Finset (Point n)) :
    d * (E.image (fun p => uniformKeyBand (D * d) p.1)).card ≤ 2 * (n ⌈/⌉ D) :=
  (Nat.mul_le_mul_left d <| (Finset.card_le_card (t := Finset.range (n ⌈/⌉ (D * d))) fun K hK => by
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hK
      exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.mul_pos hD (NeZero.pos d))).mpr
        (p.1.isLt.trans_le (Nat.le_ceilDiv_mul (Nat.mul_pos hD (NeZero.pos d)))))).trans_eq
    (Finset.card_range _)).trans (Nat.mul_ceilDiv_mul_le_two_mul_ceilDiv hD (NeZero.pos d) hfactor)

end Cslib.DataStructure.SplayTree.Geometry
