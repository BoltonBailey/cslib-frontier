/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Paths

/-!
# Episode drivers, phase decompositions, and transfer crossing bounds

Bridges continuous `Broken` path break counts back to polygonal `CrossingBound`s and proves the
multiplicative episode-driver crossing theorem (`Cslib.Polyhedra.Hirsch.Driver.crossing`) at the
heart of the recursive nesting step in [OpenAI2026Hirsch]:

* `Cslib.Polyhedra.Hirsch.CrossingBound.links`, `CrossingBound.breaks`, `crossing_of_breaks`,
  `episodes_crossing`: equivalence between break bounds and crossing bounds, and aggregation over
  an `Episodes` sequence.
* `Cslib.Polyhedra.Hirsch.Transfer`, `transfer_of_chords`: lifting a crossing bound in an inner
  region to a reading transfer lower bound along a chord-preserving map.
* `Cslib.Polyhedra.Hirsch.Phases`, `Phases.alternative`, `Driver`, `Driver.crossing`: splitting
  each work window into early, late, band, or overlap cases to multiply crossing bounds by
  `windows`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Transfer`: break lower bound for spanning a reading interval inside a
  time phase.
* `Cslib.Polyhedra.Hirsch.Phases`, `Phases.overlapLeft`, `Phases.overlapRight`: early/late/band
  phase intervals with two overlap subintervals.
* `Cslib.Polyhedra.Hirsch.Driver`: bucketed reading family driving `windows` work intervals across
  a time span `[lo, hi]`.

## Main results

* `Cslib.Polyhedra.Hirsch.episodes_crossing`: `count` episodes of cost `cost + 1` force global
  crossing cost `count * cost + 1` across `[0, 1]`.
* `Cslib.Polyhedra.Hirsch.transfer_of_chords`: deriving `Transfer` from a length-`≤ 2` chord
  image into an inner crossing-bounded region.
* `Cslib.Polyhedra.Hirsch.Driver.crossing`: a `Driver` plus overlap crossing bounds `inner + 1`
  yields `CrossingBound region lo hi (windows * min cost inner + 1)`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Episode` of [OpenAI2026Hirsch] (source revision `3344da5`).
Dropped the source's unused `Admissibility` import and unused `[Fintype Coord]`/`[Fintype Inner]`
hypotheses.

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch

variable {Coord : Type*} {region : Set (Timed Coord)}
  {path : ℝ → Timed Coord} {cuts : Finset ℝ} {a b lo hi : ℝ} {cost : ℕ}

/-- A `CrossingBound` lower-bounds the length of any `Links` chain spanning `[lo, hi]`. -/
theorem CrossingBound.links (hc : CrossingBound region lo hi cost)
    {len : ℕ} {first last : Timed Coord} (hl : Links region len first last)
    (hs : Spans first.1 last.1 lo hi) : cost ≤ len :=
  hl.segments.elim fun _ ⟨hp, he, he'⟩ => hc _ _ hp (by rwa [he, he'])

/-- A `CrossingBound` of `cost + 1` forces at least `cost` interior breakpoints on any spanning
`Broken` path. -/
theorem CrossingBound.breaks (hc : CrossingBound region lo hi (cost + 1))
    (hp : Broken region path cuts a b) (hab : a ≤ b) (hs : Spans (path a).1 (path b).1 lo hi) :
    cost ≤ Cslib.Polyhedra.Hirsch.breaks cuts a b := by
  obtain ⟨len, hl, hh⟩ := links_of_breaks 1 hab (fun s t hs hst ht hz =>
    ⟨1, le_rfl, Links.cons ((hp.restrict hs ht).segment_subset hst hz) (Links.nil _)⟩)
  have he := hc.links hh hs
  omega

/-- Conversely, a break lower bound of `cost` on all spanning `Broken` paths implies a
`CrossingBound` of `cost + 1`. -/
theorem crossing_of_breaks (hw : lo < hi)
    (hc : ∀ path cuts a b, Broken region path cuts a b → a ≤ b →
      Spans (path a).1 (path b).1 lo hi → cost ≤ breaks cuts a b) :
    CrossingBound region lo hi (cost + 1) := fun len pts hs hspan => by
  have hpos : 0 < len := Nat.pos_of_ne_zero fun h0 => by
    have he : Fin.last len = 0 := Fin.ext h0
    simp only [Spans, he, min_self, max_self] at hspan
    linarith
  obtain ⟨path, cuts, a, b, h⟩ := hs.broken hpos
  obtain ⟨hab, hp, hl, hr, hn⟩ := h
  have := (hc path cuts a b hp hab (by rwa [hl, hr])).trans (Finset.card_filter_le _ _)
  omega

/-- Aggregating per-episode crossing bounds of `cost + 1` over `count` ordered episodes yields a
global crossing bound of `count * cost + 1` across `[0, 1]`. -/
theorem episodes_crossing {count : ℕ} (episodes : Episodes count)
    (hc : ∀ idx, CrossingBound region (episodes.left idx) (episodes.right idx) (cost + 1)) :
    CrossingBound region 0 1 (count * cost + 1) :=
  crossing_of_breaks zero_lt_one fun _ cuts _ _ hp hab hs =>
    count_traversals cuts hp.continuous.fst cost episodes.left episodes.right episodes.width
      (fun _ _ hh => (episodes.ordered hh).le) hab
      (fun idx => ⟨hs.1.trans (episodes.positive idx).le, (episodes.interior idx).le.trans hs.2⟩)
      fun idx _ _ hl hle hr hh => (hc idx).breaks (hp.restrict hl hr) hle hh

/-- Every `Broken` path staying in time phase `phase` whose `read` values span `[lo, hi]`
accumulates at least `cost` interior breakpoints. -/
def Transfer (region : Set (Timed Coord)) (read : Timed Coord → ℝ)
    (phase : Set ℝ) (lo hi : ℝ) (cost : ℕ) : Prop :=
  ∀ path cuts a b, Broken region path cuts a b → a ≤ b →
    MapsTo (fun t => (path t).1) (Icc a b) phase →
    Spans (read (path a)) (read (path b)) lo hi → cost ≤ breaks cuts a b

/-- A continuous reading and a map into an inner region carrying each valid segment to at most `2`
links transfer an inner crossing bound `2 * cost + 1` to `Transfer region read phase lo hi cost`. -/
theorem transfer_of_chords {Inner : Type*} {inner : Set (Timed Inner)}
    {read : Timed Coord → ℝ} (hc : Continuous read) (image : Timed Coord → Timed Inner)
    {phase : Set ℝ} {left right : ℝ} (hw : left < right) (hl : lo ≤ left) (hr : right ≤ hi)
    (start : ∀ pt ∈ region, read pt = left → (image pt).1 = 0)
    (finish : ∀ pt ∈ region, read pt = right → (image pt).1 = 1)
    (chords : ∀ first last, (∀ pt ∈ segment ℝ first last, pt ∈ region ∧ pt.1 ∈ phase ∧
      read pt ∈ Icc left right) → ∃ len ≤ 2, Links inner len (image first) (image last))
    (bound : CrossingBound inner 0 1 (2 * cost + 1)) : Transfer region read phase lo hi cost :=
  fun path cuts a b hp hab hphase hspan => by
  obtain ⟨s, t, hs, hst, h⟩ :=
    trim (hc.comp hp.continuous) hab hw ⟨hspan.1.trans hl, hr.trans hspan.2⟩
  obtain ⟨ht, hor, hm⟩ := h
  have hmap u (hu : u ∈ Icc s t) :
      path u ∈ region ∧ (path u).1 ∈ phase ∧ read (path u) ∈ Icc left right :=
    ⟨hp.inside (Icc_subset_Icc hs ht hu), hphase (Icc_subset_Icc hs ht hu), hm hu⟩
  obtain ⟨len, hlen, hlinks⟩ := links_of_breaks (path := image ∘ path) (cuts := cuts)
    (region := inner) 2 hst.le fun u v hu huv hv hz => chords _ _ fun pt hpt => by
      obtain ⟨w, hh, rfl⟩ := hp.chord u v (hs.trans hu) huv (hv.trans ht) hz hpt
      exact hmap w (Icc_subset_Icc hu hv hh)
  have hf := (hmap s (left_mem_Icc.mpr hst.le)).1
  have hg := (hmap t (right_mem_Icc.mpr hst.le)).1
  have := bound.links hlinks (by
    rcases hor with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · simp [Spans, start _ hf hx, finish _ hg hy]
    · simp [Spans, finish _ hf hx, start _ hg hy])
  have := breaks_mono cuts hs ht
  omega

/-- Phase thresholds `bandLeft < earlyEnd < lateStart < bandRight` splitting a time interval into
early, band, and late regimes with two overlap subintervals. -/
structure Phases where
  /-- Left endpoint of the band and left overlap. -/
  bandLeft : ℝ
  /-- Right endpoint of the early regime and left overlap. -/
  earlyEnd : ℝ
  /-- Left endpoint of the late regime and right overlap. -/
  lateStart : ℝ
  /-- Right endpoint of the band and right overlap. -/
  bandRight : ℝ
  /-- Positive width of the left overlap `[bandLeft, earlyEnd]`. -/
  early : bandLeft < earlyEnd
  /-- Separation between `earlyEnd` and `lateStart`. -/
  ordered : earlyEnd < lateStart
  /-- Positive width of the right overlap `[lateStart, bandRight]`. -/
  late : lateStart < bandRight

/-- Left endpoint of overlap interval `side` (`false` = left overlap, `true` = right overlap). -/
def Phases.overlapLeft (ph : Phases) (side : Bool) : ℝ :=
  if side then ph.lateStart else ph.bandLeft

/-- Right endpoint of overlap interval `side` (`false` = left overlap, `true` = right overlap). -/
def Phases.overlapRight (ph : Phases) (side : Bool) : ℝ :=
  if side then ph.bandRight else ph.earlyEnd

/-- Any time trace on `[a, b]` stays inside the early, late, or band regime, or else spans one of
the two overlap intervals. -/
theorem Phases.alternative (ph : Phases) (time : ℝ → ℝ) (a b : ℝ) :
    MapsTo time (Icc a b) (Iic ph.earlyEnd) ∨ MapsTo time (Icc a b) (Ici ph.lateStart) ∨
    MapsTo time (Icc a b) (Icc ph.bandLeft ph.bandRight) ∨
    ∃ side u v, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧
      Spans (time u) (time v) (ph.overlapLeft side) (ph.overlapRight side) := by
  rw [or_iff_not_imp_left, or_iff_not_imp_left, or_iff_not_imp_left]
  intro he hl hb
  simp only [MapsTo, mem_Iic, mem_Ici, mem_Icc, not_forall, not_le, not_and_or] at he hl hb
  obtain ⟨side, s, t, h⟩ : ∃ side s t, (s ∈ Icc a b ∧ t ∈ Icc a b) ∧
      time s ≤ ph.overlapLeft side ∧ ph.overlapRight side ≤ time t := by
    rcases hb with ⟨s, hs, hh | hh⟩
    · obtain ⟨t, ht, hv⟩ := he
      exact ⟨false, s, t, ⟨hs, ht⟩, hh.le, hv.le⟩
    · obtain ⟨t, ht, hv⟩ := hl
      exact ⟨true, t, s, ⟨ht, hs⟩, hv.le, hh.le⟩
  obtain ⟨⟨hs, ht⟩, hlo, hhi⟩ := h
  rcases le_total s t with hle | hle
  · exact ⟨side, s, t, hs.1, hle, ht.2, (min_le_left ..).trans hlo, hhi.trans (le_max_right ..)⟩
  · exact ⟨side, t, s, ht.1, hle, hs.2, (min_le_right ..).trans hlo, hhi.trans (le_max_left ..)⟩

/-- A bucketed family of continuous readings driving `windows` ordered work episodes across
`[lo, hi]` with `Transfer` bounds in the early, late, and band phases. -/
structure Driver (region : Set (Timed Coord)) (lo hi : ℝ) (buckets windows cost : ℕ) where
  /-- Phase decomposition for each bucket. -/
  phase : Fin buckets → Phases
  /-- Every bucket's band lies strictly inside `(lo, hi)`. -/
  contained : ∀ bucket, lo < (phase bucket).bandLeft ∧ (phase bucket).bandRight < hi
  /-- Continuous scalar reading for each bucket. -/
  read : Fin buckets → Timed Coord → ℝ
  /-- Continuity of each bucket reading. -/
  continuous : ∀ bucket, Continuous (read bucket)
  /-- Work episodes that must be spanned by some bucket's reading. -/
  work : Episodes windows
  /-- Every pair of endpoints at times `lo` and `hi` activates some bucket spanning all work
  episodes. -/
  anchors : ∀ first ∈ region, ∀ last ∈ region, first.1 = lo → last.1 = hi →
    ∃ bucket, ∀ idx, Spans (read bucket first) (read bucket last) (work.left idx) (work.right idx)
  /-- Transfer bound in the early phase. -/
  early : ∀ bucket idx, Transfer region (read bucket) (Icc lo (phase bucket).earlyEnd)
    (work.left idx) (work.right idx) cost
  /-- Transfer bound in the late phase. -/
  late : ∀ bucket idx, Transfer region (read bucket) (Icc (phase bucket).lateStart hi)
    (work.left idx) (work.right idx) cost
  /-- Transfer bound in the band phase. -/
  band : ∀ bucket idx,
    Transfer region (read bucket) (Icc (phase bucket).bandLeft (phase bucket).bandRight)
      (work.left idx) (work.right idx) cost

/-- Combining a `Driver` with crossing bounds `inner + 1` on every bucket's two overlap intervals
yields a crossing bound `windows * min cost inner + 1` across `[lo, hi]`. -/
theorem Driver.crossing {buckets windows inner : ℕ}
    (driver : Driver region lo hi buckets windows cost) (hw : lo < hi)
    (overlaps : ∀ bucket side, CrossingBound region
      ((driver.phase bucket).overlapLeft side) ((driver.phase bucket).overlapRight side)
      (inner + 1)) :
    CrossingBound region lo hi (windows * min cost inner + 1) := by
  refine crossing_of_breaks hw fun path cuts a b hp hab hs => ?_
  obtain ⟨s, t, hs, hst, h⟩ := trim hp.continuous.fst hab hw hs
  obtain ⟨ht, hor, hm⟩ := h
  have sub := hp.restrict hs ht
  have hf := sub.inside (left_mem_Icc.mpr hst.le)
  have hl := sub.inside (right_mem_Icc.mpr hst.le)
  obtain ⟨bucket, hh⟩ : ∃ bucket, ∀ idx, Spans (driver.read bucket (path s))
      (driver.read bucket (path t)) (driver.work.left idx) (driver.work.right idx) := by
    rcases hor with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact driver.anchors _ hf _ hl hx hy
    · obtain ⟨bucket, hh⟩ := driver.anchors _ hl _ hf hy hx
      exact ⟨bucket, fun idx => by simpa [Spans, min_comm, max_comm] using hh idx⟩
  refine (count_traversals cuts ((driver.continuous bucket).comp hp.continuous) _ _ _
    driver.work.width (fun _ _ h => (driver.work.ordered h).le) hst.le hh fun idx u v hu huv hv
    hspan => ?_).trans (breaks_mono cuts hs ht)
  have small := sub.restrict hu hv
  have time := hm.mono_left (Icc_subset_Icc hu hv)
  rcases (driver.phase bucket).alternative (fun t => (path t).1) u v with he | hl | hb | ho
  · exact (min_le_left _ _).trans
      (driver.early bucket idx _ _ _ _ small huv (fun _ h => ⟨(time h).1, he h⟩) hspan)
  · exact (min_le_left _ _).trans
      (driver.late bucket idx _ _ _ _ small huv (fun _ h => ⟨hl h, (time h).2⟩) hspan)
  · exact (min_le_left _ _).trans (driver.band bucket idx _ _ _ _ small huv hb hspan)
  · obtain ⟨side, x, y, hx, h'⟩ := ho
    obtain ⟨hxy, hy, he⟩ := h'
    exact (min_le_right _ _).trans
      (((overlaps bucket side).breaks (small.restrict hx hy) hxy he).trans
        (breaks_mono cuts hx hy))

end Cslib.Polyhedra.Hirsch
