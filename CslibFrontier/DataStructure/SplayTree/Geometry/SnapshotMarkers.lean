/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
public import CslibFrontier.DataStructure.SplayTree.Geometry.SevenMarker
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotConflicts
import CslibFrontier.DataStructure.SplayTree.Geometry.UniformGridCounting
import CslibFrontier.Foundations.Data.Finset.CardCover
import CslibFrontier.Foundations.Data.Nat.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Prod.Lex.Basic

/-!
# Virtual marker rows, piece bounds, and disjoint-region sums

This module partitions a coarse rightward family by source time band, empty-gap index, and
contiguous key chunks, applies the seven-marker chunk bound per parent-key-band piece, and sums
the piece bounds across disjoint `(sourceVertex, parentKeyBand)` pairs sharing the fine-grid
touched-key budget (`sum_card_coarseMarkerPieces_le`).

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.sum_card_coarseMarkerPieces_le`: piece-summed
  seven-marker bound sharing the fine-grid touched-key budget.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.PermutationPattern

/-! ### Virtual row identifiers and gap regions -/

/-- Lexicographic identifier `(timeBand, gapIndex, chunkIndex)` for a virtual marker row. -/
private abbrev MarkerVirtualRowId := ℕ ×ₗ (ℕ ×ₗ ℕ)

/-- Time-band component of a `MarkerVirtualRowId`. -/
private def markerRowTime (r : MarkerVirtualRowId) : ℕ := (ofLex r).1

/-- Empty-gap index component of a `MarkerVirtualRowId`. -/
private def markerRowGap (r : MarkerVirtualRowId) : ℕ := (ofLex (ofLex r).2).1

/-- Ordered-chunk component of a `MarkerVirtualRowId`. -/
private def markerRowChunk (r : MarkerVirtualRowId) : ℕ := (ofLex (ofLex r).2).2

/-- Keys in `region` whose band `(uniformKeyBand D x, u)` is empty and has gap index `g`. -/
private def markerGapRegion {n : ℕ} (X : List (Fin n)) (D : ℕ)
    (region : Finset (Fin n)) (u g : ℕ) : Finset (Fin n) :=
  region.filter fun x => (uniformKeyBand D x, u) ∉ uniformOccupied X D ∧
    gapIndex (uniformOccupied X D) u (uniformKeyBand D x) = g

/-- If `region` is key-interval convex, then every `markerGapRegion` inside it is convex. -/
private theorem markerGapRegion_convex {n : ℕ} (X : List (Fin n)) (D : ℕ)
    {region : Finset (Fin n)}
    (hregion : ∀ a ∈ region, ∀ e ∈ region, ∀ x, keyBetween a e x → x ∈ region)
    (u g : ℕ) :
    ∀ a ∈ markerGapRegion X D region u g, ∀ e ∈ markerGapRegion X D region u g,
      ∀ x, keyBetween a e x → x ∈ markerGapRegion X D region u g := fun a ha e he x hax => by
  obtain ⟨haR, hae, hag⟩ := Finset.mem_filter.mp ha
  obtain ⟨heR, hee, heg⟩ := Finset.mem_filter.mp he
  have hno := (sameEmptyGap_iff_no_occupied_between (uniformOccupied X D) u _ _).mp
    ⟨hae, hee, hag.trans heg.symm⟩
  have hxgap := (sameEmptyGap_iff_no_occupied_between (uniformOccupied X D) u _ _).mpr fun z hz =>
    hno z (Set.uIcc_subset_uIcc_left
      ((uniformKeyBand_monotone D).image_uIcc_subset ⟨x, hax, rfl⟩) hz)
  exact Finset.mem_filter.mpr ⟨hregion a haR e heR x hax, hxgap.2.1, hxgap.2.2.symm.trans hag⟩

/-- Space-time boxes for different source vertices `(u, g)` are disjoint. -/
private theorem markerGapBox_vertex_unique {n : ℕ} {X : List (Fin n)} {D : ℕ}
    (hD : 0 < D) {region region' : Finset (Fin n)} {u g v h : ℕ} {x : Fin n} {t : ℤ}
    (hxu : x ∈ markerGapRegion X D region u g)
    (hxv : x ∈ markerGapRegion X D region' v h)
    (hulo : uniformBandFirst D u ≤ t) (huhi : t ≤ uniformBandLast D u)
    (hvlo : uniformBandFirst D v ≤ t) (hvhi : t ≤ uniformBandLast D v) :
    (u, g) = (v, h) := by
  have htu : 0 < t := lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.succ_pos _)) hulo
  have huv := ((uniformTimeBand_eq_iff hD htu).mpr ⟨hulo, huhi⟩).symm.trans
    ((uniformTimeBand_eq_iff hD htu).mpr ⟨hvlo, hvhi⟩)
  exact Prod.ext huv ((Finset.mem_filter.mp hxu).2.2.symm.trans
    (huv ▸ (Finset.mem_filter.mp hxv).2.2))

/-- Keys lying in uniform key band `K`. -/
private def uniformKeyRegion (n D K : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => uniformKeyBand D x = K

/-- Keys lying in one uniform key band form a convex region. -/
private theorem uniformKeyRegion_convex (n D K : ℕ) :
    ∀ a ∈ uniformKeyRegion n D K, ∀ e ∈ uniformKeyRegion n D K,
      ∀ x, keyBetween a e x → x ∈ uniformKeyRegion n D K := fun a ha e he x hx => by
  have h := (uniformKeyBand_monotone D).image_uIcc_subset ⟨x, hx, rfl⟩
  rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp he).2, Set.uIcc_self] at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

/-! ### Virtual marker rows and chunk geometry -/

/-- Exact keys touched in `G` during child time band `u` within the empty-gap region `(u, g)`
restricted to `region`. -/
private def markerTouchedKeys {n : ℕ} (X : List (Fin n)) (G : History n)
    (D : ℕ) (region : Finset (Fin n)) (u g : ℕ) : Finset (Fin n) :=
  touchedKeysInSlab G (uniformBandFirst D u) (uniformBandLast D u)
    (markerGapRegion X D region u g)

/-- Lexicographic virtual row identifier `(sourceTimeBand, gapIndex, chunkIndex)` for `p`. -/
private def markerVirtualRowId {n : ℕ} (X : List (Fin n)) (G : History n)
    (D k : ℕ) (region : Finset (Fin n)) (p : Point n) : MarkerVirtualRowId :=
  let v := sourceVertex X D G p
  toLex (v.1, toLex (v.2, Finset.orderedChunkIndex (markerTouchedKeys X G D region v.1 v.2) k p.1))

/-- Finite set of virtual row identifiers occupied by `E`. -/
private def markerVirtualRows {n : ℕ} (X : List (Fin n)) (G : History n)
    (D k : ℕ) (region : Finset (Fin n)) (E : Finset (Point n)) : Finset MarkerVirtualRowId :=
  E.image (markerVirtualRowId X G D k region)

/-- Subtype of virtual row identifiers occupied by `E`. -/
private abbrev MarkerVirtualRows {n : ℕ} (X : List (Fin n)) (G : History n) (D k : ℕ)
    (region : Finset (Fin n)) (E : Finset (Point n)) :=
  ↥(markerVirtualRows X G D k region E)

/-- Exact-key chunk assigned to virtual row `r`. -/
private def markerRowKeys {n : ℕ} (X : List (Fin n)) (G : History n) (D k : ℕ)
    (region : Finset (Fin n)) (r : MarkerVirtualRowId) : Finset (Fin n) :=
  Finset.orderedChunk (markerTouchedKeys X G D region (markerRowTime r) (markerRowGap r))
    k (markerRowChunk r)

/-- Representatives in `E` assigned to virtual row `r`. -/
private def markerRowGroups {n : ℕ} (X : List (Fin n)) (G : History n) (D k : ℕ)
    (region : Finset (Fin n)) (E : Finset (Point n)) (r : MarkerVirtualRowId) :
    Finset (Point n) :=
  E.filter fun p => markerVirtualRowId X G D k region p = r

private theorem markerRowKeys_order {n : ℕ} {X : List (Fin n)} {G : History n}
    {D k : ℕ} {region : Finset (Fin n)} {r s : MarkerVirtualRowId}
    (hrs : r < s) (ht : markerRowTime r = markerRowTime s)
    {x y : Fin n} (hx : x ∈ markerRowKeys X G D k region r)
    (hy : y ∈ markerRowKeys X G D k region s) : x < y := by
  have hrest : (ofLex r).2 < (ofLex s).2 :=
    (Prod.Lex.lt_iff.mp hrs).resolve_left (fun h => lt_irrefl _ (h.trans_eq ht.symm)) |>.2
  rcases Prod.Lex.lt_iff.mp hrest with hgap | ⟨hg, hchunk⟩
  · have hxg :=
      (Finset.mem_filter.mp (mem_touchedKeysInSlab.mp (Finset.mem_orderedChunk.mp hx).1).1).2.2
    have hyg :=
      (Finset.mem_filter.mp (mem_touchedKeysInSlab.mp (Finset.mem_orderedChunk.mp hy).1).1).2.2
    change markerRowGap r < markerRowGap s at hgap
    rw [← hxg, ← hyg, ht] at hgap
    exact (uniformKeyBand_monotone D).reflect_lt
      ((gapIndex_mono (uniformOccupied X D) (markerRowTime s)).reflect_lt hgap)
  · have hg' : markerRowGap r = markerRowGap s := hg
    exact Finset.orderedChunk_lt_of_index_lt hx
      (by simpa only [markerRowKeys, markerRowChunk, ht, hg'] using hy) hchunk

/-- The source-gap/chunk partition of an actual family supplies every local geometric field
required by the seven-marker conflict argument. -/
private theorem representativeChunkGeometry_markerVirtualRows {n : ℕ} {X : List (Fin n)}
    {G : History n} {D k : ℕ} {E : Finset (Point n)}
    (hE : IsCoarseRightwardFamily X D G E) {region : Finset (Fin n)}
    (hconvex : ∀ a ∈ region, ∀ e ∈ region, ∀ x, keyBetween a e x → x ∈ region)
    (hregion : ∀ p ∈ E, p.1 ∈ region) :
    RepresentativeChunkGeometry X G
      (fun r : MarkerVirtualRows X G D k region E => markerRowTime r.val)
      (uniformBandFirst D) (uniformBandLast D)
      (fun r => markerRowKeys X G D k region r.val)
      (fun r => markerRowGroups X G D k region E r.val)
      (fun r => markerGapRegion X D region (markerRowTime r.val) (markerRowGap r.val))
      k (fun r => markerRowChunk r.val) where
  band_order _ _ h := uniformBandLast_lt_first h
  strictlyVisible _ _ hp := hE.subset_strictlyVisible (Finset.mem_filter.mp hp).1
  rightward _ _ hp := hE.rightward _ (Finset.mem_filter.mp hp).1
  source_bounds _ _ hp := (uniformTimeBand_eq_iff hE.width_pos
      (strictlyVisible_strictRecord (hE.subset_strictlyVisible (Finset.mem_filter.mp hp).1)).2.1).mp
    (congrArg markerRowTime (Finset.mem_filter.mp hp).2)
  target_in_chunk _ p hp := by
    have hpE := (Finset.mem_filter.mp hp).1
    rw [← (Finset.mem_filter.mp hp).2]
    have hpos := (strictlyVisible_strictRecord (hE.subset_strictlyVisible hpE)).2.1
    have hb := (uniformTimeBand_eq_iff hE.width_pos hpos).mp rfl
    exact Finset.mem_orderedChunk_self k <| mem_touchedKeysInSlab.mpr
      ⟨Finset.mem_filter.mpr ⟨hregion p hpE, hE.source_empty p hpE, rfl⟩,
        colHeightBelow G p.1 p.2, hb.1, hb.2, (colHeightBelow_mem_of_pos hpos).1⟩
  rays_disjoint _ p hp q hq hpq := hE.rays_disjoint p (Finset.mem_filter.mp hp).1 q
    (Finset.mem_filter.mp hq).1 hpq (congrArg (fun r => (markerRowTime r, markerRowGap r))
      ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm))
  band_mono _ _ hrs := (Prod.Lex.toLex_le_toLex'.mp hrs).1
  first_pos u := Nat.cast_pos.mpr (Nat.succ_pos _)
  region_convex _ := markerGapRegion_convex X D hconvex _ _
  chunk_eq _ := rfl
  same_time_keys_order _ _ hrs ht _ hx _ hy := markerRowKeys_order hrs ht hx hy

/-- The number of constructed virtual rows is bounded by one per source vertex plus the total
touched-key budget divided by `k`. -/
private theorem card_markerVirtualRows_le {n : ℕ} {X : List (Fin n)} {G : History n}
    {D k : ℕ} (E : Finset (Point n)) (region : Finset (Fin n)) :
    (markerVirtualRows X G D k region E).card ≤
      (E.image (sourceVertex X D G)).card +
        (∑ v ∈ E.image (sourceVertex X D G),
          (markerTouchedKeys X G D region v.1 v.2).card) / k := by
  classical
  refine (Finset.card_le_sum_of_forall_exists
      (fun v => (((E.filter fun p => sourceVertex X D G p = v).image Prod.fst).image
        (Finset.orderedChunkIndex (markerTouchedKeys X G D region v.1 v.2) k)).image fun i =>
        toLex (v.1, toLex (v.2, i)))
      (fun r hr => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
        exact ⟨_, Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _
          (Finset.mem_image_of_mem _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, rfl⟩)))⟩)
      fun _ _ => Finset.card_image_le).trans (Finset.sum_card_image_orderedChunkIndex_le _ _ _ k)

/-! ### Marker piece estimates and disjoint-region sums -/

/-- Total touched keys across the child source vertices of `E` inside parent key band `K`. -/
private def markerPieceTouchedCount {n : ℕ} (X : List (Fin n)) (G : History n)
    (D d K : ℕ) (E : Finset (Point n)) : ℕ :=
  ∑ v ∈ E.image (sourceVertex X D G),
    (markerTouchedKeys X G D (uniformKeyRegion n (D * d) K) v.1 v.2).card

/-- Seven-marker count bound for a single coarse piece in parent key band `K`. -/
private theorem card_coarseMarkerPiece_le {n s : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (π : Equiv.Perm (Fin s))
    (havoid : AvoidsPermutation π (initialGrid X)) {D d k K : ℕ} [NeZero d] (hk : 0 < k)
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) (rule : MarkerLabelRule)
    (hregion : ∀ p ∈ E, uniformKeyBand (D * d) p.1 = K)
    (hlabel : ∀ p ∈ E, uniformKeyBand (D * d) (markerLabelKey X rule p) = K)
    (hsame : rule = .rawSame → ∀ p ∈ E,
      uniformKeyBand D (accessColAt X p) = uniformKeyBand D p.1)
    (hcross : rule = .rawCross → ∀ p ∈ E,
      uniformKeyBand D (accessColAt X p) < uniformKeyBand D p.1) :
    E.card ≤ markerPieceConstant s *
      ((E.image (sourceVertex X D G)).card + markerPieceTouchedCount X G D d K E / k +
        k * k * d * Multiscale.logFactor (s * 7 - 1) d) := by
  classical
  let R := uniformKeyRegion n (D * d) K
  let V := MarkerVirtualRows X G D k R E
  let groups (r : V) := markerRowGroups X G D k R E r.val
  let M := Σ r : V, ↥(groups r)
  let column : M → Fin d := fun m => localChildBand D d K (markerLabelKey X rule m.2.val)
  have hrule : (∀ m : M, column m = localChildBand D d K m.2.val.1) ∨
      (∀ m : M, column m = localChildBand D d K (accessColAt X m.2.val)) := by
    cases rule <;> [exact .inl fun _ => rfl; exact .inr fun _ => rfl; exact .inr fun _ => rfl]
  have hinj : Function.Injective fun m : M => (column m, m.1) := fun p q h => by
    have hr : p.1 = q.1 := congrArg Prod.snd h
    obtain ⟨hpE, hpr⟩ := Finset.mem_filter.mp p.2.property
    obtain ⟨hqE, hqr⟩ := Finset.mem_filter.mp q.2.property
    have hv : sourceVertex X D G p.2.val = sourceVertex X D G q.2.val :=
      congrArg (fun r => (markerRowTime r, markerRowGap r))
        (hpr.trans ((congrArg Subtype.val hr).trans hqr.symm))
    have hb := childBand_eq_of_localChildBand_eq (hlabel _ hpE) (hlabel _ hqE) (congrArg Prod.fst h)
    have heq : p.2.val = q.2.val := by
      cases rule
      · exact hE.key_band_inj _ hpE _ hqE hv hb
      · exact hE.key_band_inj _ hpE _ hqE hv
          ((hsame rfl _ hpE).symm.trans (hb.trans (hsame rfl _ hqE)))
      · exact by_contra fun hne => rawBand_ne_of_crossing (hcross rfl _ hpE) (hcross rfl _ hqE)
          (hE.rays_disjoint _ hpE _ hqE hne hv) hb
    exact Sigma.ext hr ((Subtype.heq_iff_coe_eq fun _ => by rw [hr]).mpr heq)
  have h := card_seven_markers_le hG (representativeChunkGeometry_markerVirtualRows (k := k) hE
    (uniformKeyRegion_convex n (D * d) K) fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hregion p hp⟩) hk
    (fun _ _ hab => Int.ofNat_le.mpr (Nat.mul_le_mul_right D (Nat.succ_le_succ hab)))
    (localChildBand_monotone D d K) column hrule hinj π havoid
  have hM : Fintype.card M = E.card := by
    simp only [M, Fintype.card_sigma, Fintype.card_coe]
    exact (Finset.sum_coe_sort _ fun r => (markerRowGroups X G D k R E r).card).trans
      (Finset.card_eq_sum_card_image (markerVirtualRowId X G D k R) E).symm
  have hV : Fintype.card V ≤
      (E.image (sourceVertex X D G)).card + markerPieceTouchedCount X G D d K E / k := by
    simpa only [V, MarkerVirtualRows, R, markerPieceTouchedCount, Fintype.card_coe] using
      card_markerVirtualRows_le (X := X) (G := G) (D := D) (k := k) E R
  have hlog : (Nat.log 2 d + 1) ^ (s * 7 - 1) ≤ Multiscale.logFactor (s * 7 - 1) d :=
    Nat.pow_le_pow_left
      (Nat.add_comm (Nat.log 2 d) 1 ▸ Nat.add_le_add_left (Nat.log_mono_right (by omega)) 1) _
  have hcoeff : columnPatternRectangularConstant (s * 2) (s * 7) ≤ markerPieceConstant s :=
    Nat.le_succ _
  rw [hM] at h
  change E.card ≤ markerPieceConstant s * Fintype.card V +
    k * k * (columnPatternRectangularConstant (s * 2) (s * 7) * d *
      (Nat.log 2 d + 1) ^ (s * 7 - 1)) at h
  refine (h.trans (by gcongr : _ ≤ markerPieceConstant s *
    ((E.image (sourceVertex X D G)).card + markerPieceTouchedCount X G D d K E / k) +
    k * k * (markerPieceConstant s * d * Multiscale.logFactor (s * 7 - 1) d))).trans_eq ?_
  simp only [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm]

/-- Sum the coarse marker piece estimate across disjoint pieces sharing the fine touched-key
budget. -/
theorem sum_card_coarseMarkerPieces_le {n s : ℕ} {ι : Type*}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (π : Equiv.Perm (Fin s))
    (havoid : AvoidsPermutation π (initialGrid X))
    {D d k : ℕ} (hD : 0 < D) [NeZero d] (hk : 0 < k)
    (I : Finset ι) (K : ι → ℕ) (E : ι → Finset (Point n)) (rule : ι → MarkerLabelRule)
    (hE : ∀ i ∈ I, IsCoarseRightwardFamily X D G (E i))
    (hregion : ∀ i ∈ I, ∀ p ∈ E i, uniformKeyBand (D * d) p.1 = K i)
    (hlabel : ∀ i ∈ I, ∀ p ∈ E i, uniformKeyBand (D * d) (markerLabelKey X (rule i) p) = K i)
    (hsame : ∀ i ∈ I, rule i = .rawSame → ∀ p ∈ E i,
      uniformKeyBand D (accessColAt X p) = uniformKeyBand D p.1)
    (hcross : ∀ i ∈ I, rule i = .rawCross → ∀ p ∈ E i,
      uniformKeyBand D (accessColAt X p) < uniformKeyBand D p.1)
    (hunique : ∀ i ∈ I, ∀ j ∈ I, ∀ v,
      v ∈ (E i).image (sourceVertex X D G) → v ∈ (E j).image (sourceVertex X D G) →
      K i = K j → i = j) :
    (∑ i ∈ I, (E i).card) ≤ markerPieceConstant s *
      ((∑ i ∈ I, ((E i).image (sourceVertex X D G)).card) + G.card / k +
        I.card * (k * k * d * Multiscale.logFactor (s * 7 - 1) d)) := by
  classical
  have hW : (∑ i ∈ I, markerPieceTouchedCount X G D d (K i) (E i)) ≤ G.card := by
    rw [show (∑ i ∈ I, markerPieceTouchedCount X G D d (K i) (E i)) =
        ∑ p ∈ I.sigma fun i => (E i).image (sourceVertex X D G),
          (touchedKeysInSlab G (uniformBandFirst D p.2.1) (uniformBandLast D p.2.1)
            (markerGapRegion X D (uniformKeyRegion n (D * d) (K p.1)) p.2.1 p.2.2)).card from
      Finset.sum_sigma' I _ _]
    refine sum_card_touchedKeysInSlab_le G _ _ _ _
      fun ⟨i, u⟩ hi ⟨j, v⟩ hj p _ hiLo hiHi hri hjLo hjHi hrj => ?_
    obtain rfl : u = v := markerGapBox_vertex_unique hD hri hrj hiLo hiHi hjLo hjHi
    exact Sigma.ext (hunique i (Finset.mem_sigma.mp hi).1 j (Finset.mem_sigma.mp hj).1 u
      (Finset.mem_sigma.mp hi).2 (Finset.mem_sigma.mp hj).2
      ((Finset.mem_filter.mp (Finset.mem_filter.mp hri).1).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_filter.mp hrj).1).2)) HEq.rfl
  have hquot : (∑ i ∈ I, markerPieceTouchedCount X G D d (K i) (E i) / k) ≤ G.card / k :=
    (Nat.sum_div_le_sum_div I _ k).trans (Nat.div_le_div_right hW)
  refine (Finset.sum_le_sum fun i hi => card_coarseMarkerPiece_le hG π havoid hk (hE i hi)
      (rule i) (hregion i hi) (hlabel i hi) (hsame i hi) (hcross i hi)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Nat.nsmul_eq_mul]
  gcongr

end Cslib.DataStructure.SplayTree.Geometry
