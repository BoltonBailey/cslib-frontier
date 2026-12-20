/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.MarcusTardos
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Floor.Div
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotIntervalBundling
import CslibFrontier.DataStructure.SplayTree.Geometry.UniformGridCounting
import CslibFrontier.Foundations.Data.Nat.CeilDiv

/-!
# Discard counts for a weakly visible history

Uses source contacts, Marcus–Tardos uniform cell bounds, and history row bounds to bound
discarded strictly visible points by coarse-grid occupancy: child vertices inside occupied parent
cells, source-vertex gap slots, and same-parent-band receipt discards.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.representativesInSourceCell`: points in a fixed coarse
  source cell.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.card_uniformOccupied_le`: Marcus–Tardos linear bound on
  `uniformOccupied X D` in terms of `max n X.length ⌈/⌉ D`.
* `sum_card_child_vertices_in_occupied_parent_cells_le_of_avoids`: child vertices used in occupied
  parent cell pieces are linear in child grid width under pattern avoidance.
* `Cslib.DataStructure.SplayTree.Geometry.card_representatives_in_parent_source_time_le_of_avoids`:
  empty-source receipts discarded within their parent time band are linear in child grid width.
* `Cslib.DataStructure.SplayTree.Geometry.card_image_sourceVertex_le`: bound on distinct parent
  source vertices by time bands plus occupied cells.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.PermutationPattern

/-! ### Marcus–Tardos uniform-occupancy bound -/

/-- Marcus–Tardos linear bound on the number of occupied `D × D` cells of `initialGrid X`. -/
theorem card_uniformOccupied_le {n k : ℕ} {X : List (Fin n)}
    {π : Equiv.Perm (Fin k)} {D : ℕ} (hD : 0 < D)
    (havoid : AvoidsPermutation π (initialGrid X)) :
    (uniformOccupied X D).card ≤
      permutationLinearConstant k * (max n X.length ⌈/⌉ D) := by
  classical
  let B := max n X.length ⌈/⌉ D
  have hproj (proj : ℕ × ℕ → ℕ)
      (hlt : ∀ p ∈ initialGrid X, proj (uniformKeyBand D p.1, uniformTimeBand D p.2) < B) :
      ((uniformOccupied X D).image proj).card ≤ B :=
    (Finset.card_le_card (t := Finset.range B) fun j hj => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      exact Finset.mem_range.mpr (hlt p hp)).trans_eq (Finset.card_range B)
  have hdiv {j : ℕ} (hj : j < max n X.length) : j / D < B :=
    (Nat.div_lt_iff_lt_mul hD).mpr (hj.trans_le (Nat.le_ceilDiv_mul hD))
  exact card_le_permutationLinearConstant_mul_of_card_le B
    (hproj Prod.fst fun p _ => hdiv (p.1.isLt.trans_le (le_max_left _ _)))
    (hproj Prod.snd fun p hp => hdiv <| by
      have := row_bounds_of_mem_initialGrid hp
      omega)
    (avoidsPermutation_image_monotone
      (uniformKeyBand_monotone D) (uniformTimeBand_monotone D) havoid)

/-! ### Source cells and discard counting -/

/-- All points of `E` in one source cell. -/
@[expose] def representativesInSourceCell {n : ℕ} (G : History n) (D : ℕ)
    (E : Finset (Point n)) (Q : ℕ × ℕ) : Finset (Point n) :=
  E.filter fun p => sourceCell G D p = Q

private theorem sourceVertex_mem_uniformGapSlots {n D : ℕ}
    {X : List (Fin n)} {G : History n}
    {p : Point n} (hp : p ∈ strictlyVisible X G) (hD : 0 < D) :
    sourceVertex X D G p ∈ uniformGapSlots (uniformOccupied X D) (X.length ⌈/⌉ D) := by
  obtain ⟨k, hk, hrow, hrec⟩ := (mem_strictlyVisible.mp hp).2
  have hlt := (colHeightBelow_mem_of_pos hrec.2.1).2
  have hu : sourceBand G D p < X.length ⌈/⌉ D := (Nat.div_lt_iff_lt_mul hD).mpr
    ((by omega : (colHeightBelow G p.1 p.2 - 1).toNat < X.length).trans_le (Nat.le_ceilDiv_mul hD))
  exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_range.mpr hu, Finset.mem_image.mpr
    ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.orderedRank_le_card _ _)), rfl⟩⟩

/-- The number of coarse source vertices of any subset `E ⊆ strictlyVisible X G` is bounded by
the number of time bands and occupied cells. -/
theorem card_image_sourceVertex_le {n : ℕ} {X : List (Fin n)} {G : History n}
    {E : Finset (Point n)} (hE : E ⊆ strictlyVisible X G)
    {W : ℕ} (hW : 0 < W) :
    (E.image (sourceVertex X W G)).card ≤ X.length ⌈/⌉ W + (uniformOccupied X W).card :=
  (Finset.card_le_card fun _ hu => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    exact sourceVertex_mem_uniformGapSlots (hE hp) hW).trans (card_uniformGapSlots_le _ _)

/-- The total number of child vertices used in the occupied parent cell pieces is linear in the
child grid width. -/
theorem sum_card_child_vertices_in_occupied_parent_cells_le_of_avoids
    {n D d r : ℕ} [NeZero d] {X : List (Fin n)} (G : History n)
    (E : Finset (Point n)) {π : Equiv.Perm (Fin r)}
    (havoid : AvoidsPermutation π (initialGrid X))
    (hD : 0 < D) (hfactor : d ≤ max n X.length ⌈/⌉ D) :
    (∑ Q ∈ uniformOccupied X (D * d),
      ((representativesInSourceCell G (D * d) E Q).image
        (sourceVertex X D G)).card) ≤
      3 * permutationLinearConstant r * (max n X.length ⌈/⌉ D) := by
  have hsum : (∑ Q ∈ uniformOccupied X (D * d),
      ((representativesInSourceCell G (D * d) E Q).image (sourceVertex X D G)).card) ≤
      d * (uniformOccupied X (D * d)).card + (uniformOccupied X D).card := by
    rw [uniformOccupied_mul]
    unfold sourceVertex representativesInSourceCell sourceCell
    simpa only [uniformKeyBand_mul, sourceBand_mul] using
      sum_card_child_vertices_in_occupied_parent_cells_le_of_child_bands
        (uniformOccupied X D) E (fun p => uniformKeyBand D p.1) (sourceBand G D)
  have hc := card_uniformOccupied_le hD havoid (π := π)
  have hp := card_uniformOccupied_le (Nat.mul_pos hD (NeZero.pos d)) havoid (π := π)
  have hmul := Nat.mul_ceilDiv_mul_le_two_mul_ceilDiv hD (NeZero.pos d) hfactor
  have h1 := Nat.mul_le_mul_left d hp
  have h2 := Nat.mul_le_mul_left (permutationLinearConstant r) hmul
  linarith

/-- For originals avoiding a fixed pattern, the empty-source receipts discarded within their
parent time band cost at most a constant times the number of child bands. -/
theorem card_representatives_in_parent_source_time_le_of_avoids
    {n D d r : ℕ} [NeZero d] {X : List (Fin n)} {G : History n}
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E)
    {π : Equiv.Perm (Fin r)} (havoid : AvoidsPermutation π (initialGrid X))
    (hfactor : d ≤ max n X.length ⌈/⌉ D)
    (hempty : ∀ p ∈ E, sourceCell G (D * d) p ∉ uniformOccupied X (D * d))
    (hsame : ∀ p ∈ E, uniformTimeBand (D * d) p.2 = sourceBand G (D * d) p) :
    E.card ≤ 2 * (1 + permutationLinearConstant r) * (max n X.length ⌈/⌉ D) := by
  have hW := Nat.mul_pos hE.width_pos (NeZero.pos d)
  let f : Point n → ℕ × (ℕ × ℕ) := fun p => (sourceBand G D p % d, sourceVertex X (D * d) G p)
  let S := uniformGapSlots (uniformOccupied X (D * d)) (X.length ⌈/⌉ (D * d))
  have hinj : (↑E : Set (Point n)).InjOn f := fun p hp q hq hpq => by_contra fun hne => by
    have hparent : sourceVertex X (D * d) G p = sourceVertex X (D * d) G q := congrArg Prod.snd hpq
    have hpar : sourceBand G (D * d) p = sourceBand G (D * d) q := congrArg Prod.fst hparent
    have hdiv : sourceBand G D p / d = sourceBand G D q / d := by
      rwa [sourceBand_mul, sourceBand_mul] at hpar
    have hchild := Nat.ext_div_mod hdiv (congrArg Prod.fst hpq)
    have hgap := sameEmptyGap_of_sourceVertex_eq (hempty p hp) (hempty q hq) hparent
    have hnobar (a : Point n) (ha : a ∈ E)
        (ht : uniformTimeBand (D * d) a.2 = sourceBand G (D * d) p)
        (hkey : keyBetween p.1 q.1 (accessColAt X a)) : False := by
      obtain ⟨k, hk, hrow, _⟩ := (mem_strictlyVisible.mp (hE.subset_strictlyVisible ha)).2
      exact (sameEmptyGap_iff_no_occupied_between _ _ _ _).mp hgap _
        ((uniformKeyBand_monotone (D * d)).image_uIcc_subset ⟨accessColAt X a, hkey, rfl⟩)
        (Finset.mem_image.mpr ⟨(accessColAt X a, a.2),
          accessColAt_mem_initialGrid (by omega) (by omega), Prod.ext rfl ht⟩)
    rcases hE.rays_disjoint p hp q hq hne
        (child_vertex_eq_of_parent_vertex_eq (hempty p hp) (hempty q hq) hchild hparent) with h | h
    · exact hnobar q hq ((hsame q hq).trans (congrArg Prod.fst hparent).symm)
        ⟨(min_le_left _ _).trans h, (hE.rightward q hq).le.trans (le_max_right _ _)⟩
    · exact hnobar p hp (hsame p hp)
        ⟨(min_le_right _ _).trans h, (hE.rightward p hp).le.trans (le_max_left _ _)⟩
  have hcard : E.card ≤ d * (X.length ⌈/⌉ (D * d) + (uniformOccupied X (D * d)).card) :=
    ((Finset.card_le_card_of_injOn f (fun p hp => Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos d)),
          sourceVertex_mem_uniformGapSlots (hE.subset_strictlyVisible hp) hW⟩) hinj).trans_eq
      (by rw [Finset.card_product, Finset.card_range])).trans
      (Nat.mul_le_mul_left d (card_uniformGapSlots_le _ _))
  have hp := card_uniformOccupied_le hW havoid (π := π)
  have hmul := Nat.mul_ceilDiv_mul_le_two_mul_ceilDiv hE.width_pos (NeZero.pos d) hfactor
  have hlen : X.length ⌈/⌉ (D * d) ≤ max n X.length ⌈/⌉ (D * d) :=
    (Nat.ceilDiv_le_iff hW).mpr ((le_max_right n X.length).trans (Nat.le_ceilDiv_mul hW))
  have h1 := Nat.mul_le_mul_left d (Nat.add_le_add hlen hp)
  have h2 := Nat.mul_le_mul_left (1 + permutationLinearConstant r) hmul
  nlinarith

end Cslib.DataStructure.SplayTree.Geometry
