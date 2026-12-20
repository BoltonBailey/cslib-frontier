/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
public import CslibFrontier.DataStructure.SplayTree.Geometry.DatedBarrier
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.ColumnPattern
public import CslibFrontier.Foundations.Data.Finset.Rank
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Nat.Log
import CslibFrontier.DataStructure.SplayTree.Geometry.SevenMarker
import CslibFrontier.Foundations.Combinatorics.PermutationPattern.SlabCapture
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Conflict counting and seven-marker slab capture

This module packages chunk-indexed virtual-row geometry (`RepresentativeRowGeometry`,
`RepresentativeChunkGeometry`), proves virtual-row inner-outer conflict counting via deletion,
and proves the rectangular seven-marker bound `card_seven_markers_le` via slab capture.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.RepresentativeRowGeometry`: local properties of virtual
  rows of rightward strictly visible points.
* `Cslib.DataStructure.SplayTree.Geometry.RepresentativeChunkGeometry`: virtual-row geometry
  whose key sets are contiguous ordered chunks of touched keys.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.card_seven_markers_le`: rectangular seven-marker bound
  via slab capture and conflict deletion.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.PermutationPattern

/-! ### Conflict uniqueness and counting -/

/-- Two inner source slabs with the same target key cannot both conflict with an earlier outer
slab and the same inner key pair. The earlier receipt raw would lie inside the later conflict's
empty rectangle. -/
private theorem no_later_conflict_of_same_inner_keys {n : ℕ} {X : List (Fin n)} {G : History n}
    {pB pF qF : Point n}
    (hpB : accessColAt X pB < pB.1) (hpF : pF ∈ strictlyVisible X G)
    (hqF : qF ∈ strictlyVisible X G) (hpFr : accessColAt X pF < pF.1)
    (hBF : pB.1 < pF.1) (hdisj : RightRaysDisjoint X pB pF) (hkey : pF.1 = qF.1)
    {lo hi : ℤ} {a e : Fin n}
    (hsource : lo < colHeightBelow G pF.1 pF.2)
    (hsource_order : colHeightBelow G pF.1 pF.2 < colHeightBelow G qF.1 qF.2)
    (hsource_end : colHeightBelow G qF.1 qF.2 ≤ hi) (haB : a ≤ pB.1) (hFe : pF.1 ≤ e)
    (hempty : NoOriginalInSlab X lo hi a e) : False := by
  have hraw := raw_between_of_rightRaysDisjoint hpB hpFr hBF hdisj
  obtain ⟨_, i, hi_lt, hrow, _⟩ := (mem_strictlyVisible.mp hpF).2
  have hreceipt : pF.2 ≤ colHeightBelow G qF.1 qF.2 := by_contra fun h =>
    not_le_of_gt hsource_order (le_colHeightBelow_of_mem
      (hkey.symm ▸ (colHeightBelow_mem_of_pos (strictlyVisible_strictRecord hqF).2.1).1)
      (lt_of_not_ge h))
  exact hempty (accessColAt X pF, pF.2) (accessColAt_mem_initialGrid (by omega) (by omega))
    (hsource.trans (colHeightBelow_mem_of_pos (strictlyVisible_strictRecord hpF).2.1).2)
    (hreceipt.trans hsource_end)
    ((keyBetween_iff_of_le (haB.trans (hBF.le.trans hFe))).mpr
      ⟨haB.trans hraw.1, hraw.2.le.trans hFe⟩)

/-- Local properties of virtual rows of rightward strictly visible points. -/
structure RepresentativeRowGeometry {n : ℕ} {B V : Type*} [LinearOrder B]
    (X : List (Fin n)) (G : History n) (band : V → B)
    (first last : B → ℤ) (keys : V → Finset (Fin n))
    (groups : V → Finset (Point n)) : Prop where
  /-- Distinct bands have strictly ordered time slabs. -/
  band_order : ∀ i j, i < j → last i < first j
  /-- Every group member is strictly visible in `G` with respect to `X`. -/
  strictlyVisible : ∀ r p, p ∈ groups r → p ∈ strictlyVisible X G
  /-- Every group member is rightward relative to its row's access column. -/
  rightward : ∀ r p, p ∈ groups r → accessColAt X p < p.1
  /-- Every group member's previous date lies inside its virtual row's time band. -/
  source_bounds : ∀ r p, p ∈ groups r →
    first (band r) ≤ colHeightBelow G p.1 p.2 ∧ colHeightBelow G p.1 p.2 ≤ last (band r)
  /-- Every group member's target key lies in its virtual row's key chunk. -/
  target_in_chunk : ∀ r p, p ∈ groups r → p.1 ∈ keys r
  /-- Distinct members of the same group have disjoint rightward rays. -/
  rays_disjoint : ∀ r p, p ∈ groups r → ∀ q, q ∈ groups r → p ≠ q →
    RightRaysDisjoint X p q

/-- Identifying data of a representative conflict between an outer row, inner row, and inner key
pair. -/
private structure RepresentativeConflict (V : Type*) (n : ℕ) where
  /-- Outer virtual row whose chunk contains the bracketing and inner keys. -/
  outer : V
  /-- Inner virtual row whose strictly visible points hit `low` and `high`. -/
  inner : V
  /-- Smaller inner exact key. -/
  low : Fin n
  /-- Larger inner exact key. -/
  high : Fin n
  deriving DecidableEq

private instance {V : Type*} [Fintype V] (n : ℕ) : Fintype (RepresentativeConflict V n) :=
  Fintype.ofEquiv (V × V × Fin n × Fin n) {
    toFun := fun ⟨outer, inner, low, high⟩ => ⟨outer, inner, low, high⟩
    invFun := fun p => (p.outer, p.inner, p.low, p.high)
    left_inv := fun ⟨_, _, _, _⟩ => rfl
    right_inv := fun ⟨_, _, _, _⟩ => rfl }

/-- An outer chunk and inner source slab conflict if the inner pair is also in the outer chunk
and some outer bracket contains no original in the intervening half-open time slab. -/
private structure IsRepresentativeConflict {n : ℕ} {B V : Type*} [LT B]
    (X : List (Fin n)) (band : V → B) (last : B → ℤ)
    (keys : V → Finset (Fin n)) (groups : V → Finset (Point n))
    (c : RepresentativeConflict V n) : Prop where
  /-- The inner virtual row lies in a strictly later time band than the outer row. -/
  later : band c.outer < band c.inner
  /-- The inner key pair is strictly increasing. -/
  increasing : c.low < c.high
  /-- The lower inner key belongs to the outer row's key chunk. -/
  low_outer : c.low ∈ keys c.outer
  /-- The higher inner key belongs to the outer row's key chunk. -/
  high_outer : c.high ∈ keys c.outer
  /-- Some point in the inner group has target key `c.low`. -/
  low_inner : ∃ p ∈ groups c.inner, p.1 = c.low
  /-- Some point in the inner group has target key `c.high`. -/
  high_inner : ∃ p ∈ groups c.inner, p.1 = c.high
  /-- An outer bracket around `[c.low, c.high]` has no original in the intervening slab. -/
  bracket : ∃ a ∈ keys c.outer, ∃ e ∈ keys c.outer,
    a < c.low ∧ c.high < e ∧
      NoOriginalInSlab X (last (band c.outer)) (last (band c.inner)) a e

open scoped Classical in
/-- Finite set of all valid representative conflicts for this virtual row system. -/
private noncomputable def representativeConflicts {n : ℕ} {B V : Type*} [LT B] [Fintype V]
    (X : List (Fin n)) (band : V → B) (last : B → ℤ)
    (keys : V → Finset (Fin n)) (groups : V → Finset (Point n)) :
    Finset (RepresentativeConflict V n) :=
  Finset.univ.filter (IsRepresentativeConflict X band last keys groups)

private theorem mem_representativeConflicts {n : ℕ} {B V : Type*} [LT B] [Fintype V]
    {X : List (Fin n)} {band : V → B} {last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {c : RepresentativeConflict V n} :
    c ∈ representativeConflicts X band last keys groups ↔
      IsRepresentativeConflict X band last keys groups c := by
  classical
  simp [representativeConflicts]

private theorem not_two_conflicts_in_increasing_inner_bands {n : ℕ} {B V : Type*} [LinearOrder B]
    {X : List (Fin n)} {G : History n} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (geometry : RepresentativeRowGeometry X G band first last keys groups)
    {c d : RepresentativeConflict V n}
    (hc : IsRepresentativeConflict X band last keys groups c)
    (hd : IsRepresentativeConflict X band last keys groups d)
    (houter : c.outer = d.outer) (hlow : c.low = d.low) (hhigh : c.high = d.high)
    (hbands : band c.inner < band d.inner) : False := by
  obtain ⟨pB, hpB, hpBkey⟩ := hc.low_inner
  obtain ⟨pF, hpF, hpFkey⟩ := hc.high_inner
  obtain ⟨qF, hqF, hqFkey⟩ := hd.high_inner
  obtain ⟨a, _, e, _, halow, hhighe, hempty⟩ := hd.bracket
  have hpBF : pB.1 < pF.1 := hpBkey.symm ▸ hpFkey.symm ▸ hc.increasing
  exact no_later_conflict_of_same_inner_keys (lo := last (band d.outer)) (hi := last (band d.inner))
    (geometry.rightward c.inner pB hpB) (geometry.strictlyVisible c.inner pF hpF)
    (geometry.strictlyVisible d.inner qF hqF) (geometry.rightward c.inner pF hpF) hpBF
    (geometry.rays_disjoint c.inner pB hpB pF hpF fun heq => hpBF.ne (congrArg Prod.fst heq))
    (hpFkey.trans (hhigh.trans hqFkey.symm))
    ((houter ▸ geometry.band_order _ _ hc.later).trans_le (geometry.source_bounds c.inner pF hpF).1)
    ((geometry.source_bounds c.inner pF hpF).2.trans_lt
      ((geometry.band_order _ _ hbands).trans_le (geometry.source_bounds d.inner qF hqF).1))
    (geometry.source_bounds d.inner qF hqF).2
    (halow.trans_eq (hlow.symm.trans hpBkey.symm)).le
    ((hpFkey.trans hhigh).symm ▸ hhighe.le) hempty

/-! ### Seven-marker conflicts and chunk geometry -/

/-- A source-row system whose key sets are the ordered chunks of all touched keys in a convex
spatial region. -/
structure RepresentativeChunkGeometry {n : ℕ} {B V : Type*}
    [LinearOrder B] [LinearOrder V]
    (X : List (Fin n)) (G : History n) (band : V → B) (first last : B → ℤ)
    (keys : V → Finset (Fin n)) (groups : V → Finset (Point n))
    (region : V → Finset (Fin n)) (k : ℕ) (chunkIndex : V → ℕ) : Prop
    extends RepresentativeRowGeometry X G band first last keys groups where
  /-- Virtual rows map monotonically to time bands. -/
  band_mono : Monotone band
  /-- Every time band starts at a positive integer row. -/
  first_pos : ∀ D, 0 < first D
  /-- Each spatial region is key-interval convex. -/
  region_convex : ∀ r a, a ∈ region r → ∀ e, e ∈ region r →
    ∀ x, keyBetween a e x → x ∈ region r
  /-- Each row's key set is the `chunkIndex r`-th chunk of touched keys in its slab and region. -/
  chunk_eq : ∀ r, keys r = Finset.orderedChunk
    (touchedKeysInSlab G (first (band r)) (last (band r)) (region r)) k (chunkIndex r)
  /-- Earlier virtual rows within the same time band occupy strictly smaller keys. -/
  same_time_keys_order : ∀ r s, r < s → band r = band s →
    ∀ x ∈ keys r, ∀ y ∈ keys s, x < y

/-- The outer virtual row and inner exact key pair uniquely determine the inner virtual row. -/
private theorem representativeConflict_inner_unique {n : ℕ} {B V : Type*}
    [LinearOrder B] [LinearOrder V]
    {X : List (Fin n)} {G : History n} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry X G band first last keys groups region k chunkIndex)
    {c d : RepresentativeConflict V n}
    (hc : IsRepresentativeConflict X band last keys groups c)
    (hd : IsRepresentativeConflict X band last keys groups d)
    (houter : c.outer = d.outer) (hlow : c.low = d.low) (hhigh : c.high = d.high) :
    c.inner = d.inner := by
  rcases lt_trichotomy (band c.inner) (band d.inner) with hlt | heq | hgt
  · exact (not_two_conflicts_in_increasing_inner_bands geometry.toRepresentativeRowGeometry
      hc hd houter hlow hhigh hlt).elim
  · by_contra hne
    obtain ⟨_, hpF, hpFkey⟩ := hc.high_inner
    obtain ⟨_, hqF, hqFkey⟩ := hd.high_inner
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_irrefl _ (geometry.same_time_keys_order _ _ hlt heq _
        (hpFkey ▸ geometry.target_in_chunk _ _ hpF) _
        (hhigh.symm ▸ hqFkey ▸ geometry.target_in_chunk _ _ hqF))
    · exact lt_irrefl _ (geometry.same_time_keys_order _ _ hgt heq.symm _
        (hhigh.symm ▸ hqFkey ▸ geometry.target_in_chunk _ _ hqF) _
        (hpFkey ▸ geometry.target_in_chunk _ _ hpF))
  · exact (not_two_conflicts_in_increasing_inner_bands geometry.toRepresentativeRowGeometry
      hd hc houter.symm hlow.symm hhigh.symm hgt).elim

/-- A chunk of at most `k` exact keys contributes at most `k²` conflicts per virtual row. -/
private theorem card_representativeConflicts_le {n : ℕ} {B V : Type*}
    [LinearOrder B] [LinearOrder V] [Fintype V]
    {X : List (Fin n)} {G : History n} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry X G band first last keys groups region k chunkIndex)
    (hkeys : ∀ r, (keys r).card ≤ k) :
    (representativeConflicts X band last keys groups).card ≤ Fintype.card V * (k * k) := by
  classical
  let f : ↥(representativeConflicts X band last keys groups) → Σ r : V, (keys r) × (keys r) :=
    fun c => ⟨c.val.outer, ⟨c.val.low, (mem_representativeConflicts.mp c.property).low_outer⟩,
      ⟨c.val.high, (mem_representativeConflicts.mp c.property).high_outer⟩⟩
  have hf : Function.Injective f := fun c d h => by
    have houter : c.val.outer = d.val.outer := congrArg Sigma.fst h
    have hlow : c.val.low = d.val.low := congrArg (fun x => (x.2.1 : Fin n)) h
    have hhigh : c.val.high = d.val.high := congrArg (fun x => (x.2.2 : Fin n)) h
    have hinner := representativeConflict_inner_unique geometry
      (mem_representativeConflicts.mp c.property) (mem_representativeConflicts.mp d.property)
      houter hlow hhigh
    exact Subtype.ext <| match c.val, d.val, houter, hinner, hlow, hhigh with
      | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, rfl, rfl, rfl => rfl
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_coe, Fintype.card_sigma, Fintype.card_prod] at hcard
  have hsum : ∑ r : V, (keys r).card * (keys r).card ≤ ∑ _r : V, k * k :=
    Finset.sum_le_sum fun r _ => by gcongr <;> exact hkeys r
  simpa using hcard.trans hsum

private theorem seven_marker_disjoint_of_labels {n d : ℕ} {B V : Type*} [LinearOrder B]
    {X : List (Fin n)} {G : History n} {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (geometry : RepresentativeRowGeometry X G band first last keys groups)
    (rows : Fin 2 → V) (p : Fin 7 → Point n)
    (hmem : ∀ i, p i ∈ groups (rows (sevenColumnPattern i)))
    {keyBand : Fin n → Fin d} (labels : Fin 7 → Fin d) (hlabels : StrictMono labels)
    (hlabel : (∀ i, labels i = keyBand (p i).1) ∨
      (∀ i, labels i = keyBand (accessColAt X (p i)))) :
    ∀ i j, sevenColumnPattern i = sevenColumnPattern j → i ≠ j →
      RightRaysDisjoint X (p i) (p j) := fun i j hpat hij =>
  geometry.rays_disjoint _ _ (hmem i) _ (hpat ▸ hmem j) fun heq => hij (hlabels.injective <| by
    rcases hlabel with h | h <;> rw [h i, h j, heq])

private theorem promote_inner_key_to_outer_chunk {n : ℕ} {B V : Type*}
    [LinearOrder B] [LinearOrder V]
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G)
    {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry X G band first last keys groups region k chunkIndex)
    (rows : Fin 2 → V) (p : Fin 7 → Point n) (hbands : band (rows 0) < band (rows 1))
    (hA : (p 0).1 ∈ keys (rows 0)) (hE : (p 5).1 ∈ keys (rows 0))
    (hempty : NoOriginalInSlab X (last (band (rows 0))) (last (band (rows 1)))
      (p 0).1 (p 5).1)
    {x : Fin n} (hAx : (p 0).1 < x) (hxE : x < (p 5).1)
    (hxgroup : ∃ g ∈ groups (rows 1), g.1 = x) : x ∈ keys (rows 0) := by
  have hAchunk := geometry.chunk_eq (rows 0) ▸ hA
  have hEchunk := geometry.chunk_eq (rows 0) ▸ hE
  obtain ⟨hAreg, ta, htaLo, htaHi, hta⟩ :=
    mem_touchedKeysInSlab.mp (Finset.mem_orderedChunk.mp hAchunk).1
  obtain ⟨hEreg, te, hteLo, hteHi, hte⟩ :=
    mem_touchedKeysInSlab.mp (Finset.mem_orderedChunk.mp hEchunk).1
  obtain ⟨g, hg, hgkey⟩ := hxgroup
  have hsource := geometry.source_bounds _ _ hg
  exact (geometry.chunk_eq (rows 0)).symm ▸ Finset.mem_orderedChunk_of_between hAchunk hEchunk
    (mem_touchedKeysInSlab.mpr ⟨geometry.region_convex _ _ hAreg _ hEreg _
      ((keyBetween_iff_of_le (hAx.trans hxE).le).mpr ⟨hAx.le, hxE.le⟩),
      exists_touch_in_earlier_slab hG (geometry.first_pos _) hAx hxE
        hta hte htaLo hteLo htaHi hteHi
        (hgkey ▸ (colHeightBelow_mem_of_pos
          (strictlyVisible_strictRecord (geometry.strictlyVisible _ _ hg)).2.1).1)
        ((geometry.band_order _ _ hbands).trans_le hsource.1)
        fun q hq hlo hhi hbr => hempty q hq hlo (hhi.trans hsource.2) hbr⟩)
    hAx.le hxE.le

/-- An ordered seven-marker occurrence with no original in its outer bracket produces an actual
conflict. -/
private theorem seven_marker_conflict_of_no_original {n d : ℕ}
    {B V : Type*} [LinearOrder B] [LinearOrder V]
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G)
    {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry X G band first last keys groups region k chunkIndex)
    (rows : Fin 2 → V) (hrows : StrictMono rows)
    (p : Fin 7 → Point n) (hmem : ∀ i, p i ∈ groups (rows (sevenColumnPattern i)))
    {keyBand : Fin n → Fin d} (hkeyBand : Monotone keyBand)
    (labels : Fin 7 → Fin d) (hlabels : StrictMono labels)
    (hlabel : (∀ i, labels i = keyBand (p i).1) ∨
      (∀ i, labels i = keyBand (accessColAt X (p i))))
    (hempty : NoOriginalInSlab X (last (band (rows 0))) (last (band (rows 1)))
      (p 0).1 (p 5).1) :
    IsRepresentativeConflict X band last keys groups ⟨rows 0, rows 1, (p 2).1, (p 3).1⟩ := by
  obtain ⟨hAB, hBF, hFE, _, _⟩ := seven_marker_bracket_of_labels X p hkeyBand labels hlabels hlabel
    (fun i => geometry.rightward _ _ (hmem i))
    (seven_marker_disjoint_of_labels geometry.toRepresentativeRowGeometry
      rows p hmem labels hlabels hlabel)
  have hA := geometry.target_in_chunk _ _ (hmem 0)
  have hE := geometry.target_in_chunk _ _ (hmem 5)
  have hbands : band (rows 0) < band (rows 1) :=
    lt_of_le_of_ne (geometry.band_mono (hrows (by decide : (0 : Fin 2) < 1)).le)
      fun heq => not_lt_of_ge (hBF.trans hFE).le
        (geometry.same_time_keys_order _ _ (hrows (by decide)) heq _ hE _
          (geometry.target_in_chunk _ _ (hmem 2)))
  exact ⟨hbands, hBF,
    promote_inner_key_to_outer_chunk hG geometry rows p hbands hA hE hempty hAB (hBF.trans hFE)
      ⟨p 2, hmem 2, rfl⟩,
    promote_inner_key_to_outer_chunk hG geometry rows p hbands hA hE hempty (hAB.trans hBF) hFE
      ⟨p 3, hmem 3, rfl⟩,
    ⟨p 2, hmem 2, rfl⟩, ⟨p 3, hmem 3, rfl⟩, ⟨(p 0).1, hA, (p 5).1, hE, hAB, hFE, hempty⟩⟩

open scoped Classical in
/-- Designated marker deleted by a conflict, placed at the conflict's high inner key. -/
private noncomputable def representativeConflictHead {n : ℕ} {B V : Type*} [LT B] [Fintype V]
    {X : List (Fin n)} {band : V → B} {last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    (c : ↥(representativeConflicts X band last keys groups)) :
    Σ r : V, ↥(groups r) :=
  let hc := mem_representativeConflicts.mp c.property
  ⟨c.val.inner, Classical.choose hc.high_inner, (Classical.choose_spec hc.high_inner).1⟩

/-- Both target and raw marker-label rules satisfy the local capture-or-conflict dichotomy. -/
private theorem seven_marker_capture_or_conflict {n d : ℕ}
    {B V : Type*} [LinearOrder B] [LinearOrder V] [Fintype V]
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G)
    {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry X G band first last keys groups region k chunkIndex)
    {keyBand : Fin n → Fin d} (hkeyBand : Monotone keyBand)
    (column : (Σ r : V, ↥(groups r)) → Fin d)
    (hlabel : (∀ m, column m = keyBand m.2.val.1) ∨
      (∀ m, column m = keyBand (accessColAt X m.2.val))) :
    ColumnPatternSlabCaptureOrConflict sevenColumnPattern keyBand (last ∘ band)
      (initialGrid X) Sigma.fst column
      (fun c : ↥(representativeConflicts X band last keys groups) =>
        (c.val.outer, c.val.inner)) representativeConflictHead := by
  classical
  intro rows labels hrows hlabels hmem
  have hmarkers i : ∃ m : Σ r : V, ↥(groups r),
      column m = labels i ∧ m.1 = rows (sevenColumnPattern i) :=
    (Finset.mem_image.mp (hmem i)).imp fun m ⟨hm, hcol⟩ => ⟨hcol, (Finset.mem_filter.mp hm).2⟩
  choose m hmcol hmrow using hmarkers
  let p : Fin 7 → Point n := fun i => (m i).2.val
  have hp : ∀ i, p i ∈ groups (rows (sevenColumnPattern i)) := fun i => hmrow i ▸ (m i).2.property
  have hl : (∀ i, labels i = keyBand (p i).1) ∨
      (∀ i, labels i = keyBand (accessColAt X (p i))) :=
    hlabel.imp (fun h i => (hmcol i).symm.trans (h (m i)))
      (fun h i => (hmcol i).symm.trans (h (m i)))
  by_cases ho : ∃ q ∈ initialGrid X,
      last (band (rows 0)) < q.2 ∧ q.2 ≤ last (band (rows 1)) ∧ keyBetween (p 0).1 (p 5).1 q.1
  · obtain ⟨q, hq, hlo, hhi, hbr⟩ := ho
    have hb := seven_marker_bracket_band_contains X p hkeyBand labels hlabels hl
      (fun i => geometry.rightward _ _ (hp i))
      (seven_marker_disjoint_of_labels geometry.toRepresentativeRowGeometry
        rows p hp labels hlabels hl) hbr
    exact .inl ⟨q, hq, hb.1, hb.2, hlo, hhi⟩
  · let ci : ↥(representativeConflicts X band last keys groups) :=
      ⟨⟨rows 0, rows 1, (p 2).1, (p 3).1⟩, mem_representativeConflicts.mpr
        (seven_marker_conflict_of_no_original hG geometry rows hrows p hp hkeyBand labels hlabels hl
          fun q hq hlo hhi hbr => ho ⟨q, hq, hlo, hhi, hbr⟩)⟩
    have hhead : representativeConflictHead ci = m 3 :=
      Sigma.ext (hmrow 3).symm <| (Subtype.heq_iff_coe_eq fun _ => by
          rw [show (representativeConflictHead ci).1 = (m 3).1 from (hmrow 3).symm]).mpr <|
        by_contra fun hne => by
          have hkey : (representativeConflictHead ci).2.val.1 = (m 3).2.val.1 :=
            (Classical.choose_spec (mem_representativeConflicts.mp ci.property).high_inner).2
          rcases geometry.rays_disjoint (rows 1) _ (representativeConflictHead ci).2.property _
              (hmrow 3 ▸ (m 3).2.property) hne with h | h
          · exact not_le_of_gt
              (geometry.rightward (rows 1) _ (hmrow 3 ▸ (m 3).2.property)) (hkey ▸ h)
          · exact not_le_of_gt
              (geometry.rightward (rows 1) _ (representativeConflictHead ci).2.property)
              (hkey.symm ▸ h)
    exact .inr ⟨ci, ⟨0, rfl⟩, ⟨1, rfl⟩, 3, hhead ▸ hmcol 3, hhead ▸ hmrow 3⟩

/-- Seven-marker count bound for a chunk geometry of a weakly visible history. -/
theorem card_seven_markers_le {n d s : ℕ}
    {B V : Type*} [LinearOrder B] [LinearOrder V] [Fintype V]
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G)
    {band : V → B} {first last : B → ℤ}
    {keys : V → Finset (Fin n)} {groups : V → Finset (Point n)}
    {region : V → Finset (Fin n)} {k : ℕ} {chunkIndex : V → ℕ}
    (geometry : RepresentativeChunkGeometry X G band first last keys groups region k chunkIndex)
    (hk : 0 < k) (hlast : Monotone last)
    {keyBand : Fin n → Fin d} (hkeyBand : Monotone keyBand)
    (column : (Σ r : V, ↥(groups r)) → Fin d)
    (hlabel : (∀ m, column m = keyBand m.2.val.1) ∨
      (∀ m, column m = keyBand (accessColAt X m.2.val)))
    (hinj : Function.Injective fun m => (column m, m.1))
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X)) :
    Fintype.card (Σ r : V, ↥(groups r)) ≤
      (columnPatternRectangularConstant (s * 2) (s * 7) + 1) * Fintype.card V +
      (k * k) * (columnPatternRectangularConstant (s * 2) (s * 7) * d *
        (Nat.log 2 d + 1) ^ (s * 7 - 1)) := by
  classical
  exact card_markers_le_of_slab_capture_or_conflict π sevenColumnPattern
    hkeyBand (hlast.comp geometry.band_mono) havoid Sigma.fst column
    (fun c : ↥(representativeConflicts X band last keys groups) => (c.val.outer, c.val.inner))
    representativeConflictHead hinj
    (seven_marker_capture_or_conflict hG geometry hkeyBand column hlabel)
    (fun c heq => (mem_representativeConflicts.mp c.property).later.ne (congrArg band heq))
    (Nat.mul_pos hk hk)
    (by simpa only [Fintype.card_coe, Nat.mul_comm] using
      card_representativeConflicts_le geometry fun r =>
        geometry.chunk_eq r ▸ Finset.card_orderedChunk_le _ hk _)

end Cslib.DataStructure.SplayTree.Geometry
