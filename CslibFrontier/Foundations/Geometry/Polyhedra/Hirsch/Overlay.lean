/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Normalization

/-!
# Parabolic time-window overlay of blocking systems

Overlays an indexed family of time-rescaled copies of a unit-weight blocking system along a
well-separated set of centers (`Cslib.Polyhedra.Hirsch.Placement`) using tangent lines to a convex
parabola (`Placement.tangent`) and flanking blank barrier rows. Outside each copy's influence
interval its rows cannot be active (`Placement.copy_influence`), while inside its active window
decoding removes the parabolic shift and recovers an admissible point of the base blocking system
(`Placement.decode_admissible`).

## Main definitions

* `Cslib.Polyhedra.Hirsch.Placement`: positive axis speed together with `4`-separated center
  locations along the rescaled time axis.
* `Cslib.Polyhedra.Hirsch.Placement.axis`, `Cslib.Polyhedra.Hirsch.Placement.localTime`,
  `Cslib.Polyhedra.Hirsch.Placement.window`, `Cslib.Polyhedra.Hirsch.Placement.influence`,
  `Cslib.Polyhedra.Hirsch.Placement.gap`, `Cslib.Polyhedra.Hirsch.Placement.tangent`: rescaled
  time coordinates, local windows, influence neighborhoods, flanking barrier sites, and parabola
  tangents.
* `Cslib.Polyhedra.Hirsch.Placement.raw`, `Cslib.Polyhedra.Hirsch.Placement.Bounded`: unshifted
  copy right-hand sides and uniform magnitude bounds on `[-cap, cap]`.
* `Cslib.Polyhedra.Hirsch.Placement.Rows`, `Cslib.Polyhedra.Hirsch.Placement.height`,
  `Cslib.Polyhedra.Hirsch.Placement.overlay`: row index type, affine row heights, and overlaid
  blocking system.
* `Cslib.Polyhedra.Hirsch.Placement.shift`, `Cslib.Polyhedra.Hirsch.Placement.decode`: parabolic
  vertical shift and decoding map from overlay spacetime points back to a copy's local coordinates.

## Main results

* `Cslib.Polyhedra.Hirsch.Placement.bounded`: existence of a positive uniform bound on `raw` over
  `[-cap, cap]` for finite index and row sets.
* `Cslib.Polyhedra.Hirsch.Placement.unit`: overlaying a `UnitWeights` blocking system preserves
  `UnitWeights`.
* `Cslib.Polyhedra.Hirsch.Placement.copy_influence`: a copy row indexed by `idx` can be active
  only inside `place.influence idx`.
* `Cslib.Polyhedra.Hirsch.Placement.decode_admissible`: inside `place.window idx`, decoding maps
  admissible points of `place.overlay block bound` into admissible points of `block`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Overlay` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch

/-- A placement of `Index`-many copies along a rescaled time axis with `4`-separated centers. -/
structure Placement (Index : Type*) where
  /-- Positive scaling factor converting global time into rescaled axis coordinates. -/
  speed : ℝ
  /-- Positivity of the rescaling speed. -/
  positive : 0 < speed
  /-- Center of each copy along the rescaled time axis. -/
  center : Index → ℝ
  /-- Distinct copy centers are separated by distance at least `4` along the rescaled axis. -/
  separated : ∀ {first last}, first ≠ last → 4 ≤ |center first - center last|

namespace Placement

variable {Index Coord Row : Type*} (place : Placement Index)

/-- Affine rescaling `place.speed * (time - 1 / 4)` mapping global time onto the placement
axis. -/
def axis (time : ℝ) := place.speed * (time - 1 / 4)
/-- Local time coordinate for copy `idx`, mapping `place.window idx` onto `[0, 1]`. -/
def localTime (idx : Index) (time : ℝ) := 2 * (place.axis time - place.center idx) + 1 / 2
/-- Active time window of copy `idx`, where `place.axis time` lies within `1 / 4` of
`place.center idx`. -/
def window (idx : Index) := {time | |place.axis time - place.center idx| ≤ 1 / 4}
/-- Open influence interval of copy `idx`, where `place.axis time` lies strictly within `1` of
`place.center idx`. -/
def influence (idx : Index) := {time | |place.axis time - place.center idx| < 1}
/-- Flanking barrier site at `place.center idx ± 1` on the left (`false`) or right (`true`). -/
def gap (idx : Index) (side : Bool) := place.center idx + if side then 1 else -1
/-- Affine tangent `2 * site * place.axis time - site ^ 2` to the parabola `s ↦ s ^ 2` at
`site`. -/
def tangent (site time : ℝ) := 2 * site * place.axis time - site ^ 2

variable (block : Blocking Coord Row)

/-- Unshifted right-hand side of `block`'s `row` evaluated at copy `idx`'s local time. -/
def raw (idx : Index) (row : Row) (time : ℝ) :=
  block.slope row * place.localTime idx time + block.offset row

/-- Uniform bound `|place.raw block idx row time| ≤ bound` for all copies, rows, and
`|time| ≤ cap`. -/
def Bounded (cap bound : ℝ) : Prop :=
  ∀ idx row time, |time| ≤ cap → |place.raw block idx row time| ≤ bound

/-- For finite `Index` and `Row`, there exists a positive uniform bound on `place.raw` over
`[-cap, cap]`. -/
theorem bounded [Finite Index] [Finite Row] (cap : ℝ) :
    ∃ bound, 0 < bound ∧ place.Bounded block cap bound := by
  obtain ⟨bound, hb⟩ := (Set.finite_range fun p : Index × Row =>
    |2 * block.slope p.2 * place.speed| * cap + |place.raw block p.1 p.2 0|).bddAbove
  refine ⟨max 1 bound, zero_lt_one.trans_le (le_max_left ..), fun idx row time ht => ?_⟩
  have h1 : |place.raw block idx row time| ≤
      |2 * block.slope row * place.speed| * |time| + |place.raw block idx row 0| := by
    simpa only [show place.raw block idx row time =
      2 * block.slope row * place.speed * time + place.raw block idx row 0 by
        simp only [raw, localTime, axis]; ring, abs_mul] using
      abs_add_le (2 * block.slope row * place.speed * time) (place.raw block idx row 0)
  nlinarith [ht, abs_nonneg (2 * block.slope row * place.speed),
    hb (mem_range_self (idx, row)), le_max_right (1 : ℝ) bound]

/-- Row index type for the overlay system: copy rows (`Index × Row`) and flanking coordinate
barrier rows (`Index × Bool × Coord`). -/
abbrev Rows (Index Coord Row : Type*) := (Index × Row) ⊕ (Index × Bool × Coord)

/-- Time-affine right-hand side height of an overlay row, adding the scaled parabolic tangent
shift `8 * bound * place.tangent`. -/
def height (bound : ℝ) (row : Rows Index Coord Row) (time : ℝ) : ℝ :=
  match row with
  | .inl (idx, src) =>
    place.raw block idx src time + 8 * bound * place.tangent (place.center idx) time
  | .inr (idx, side, _) => 8 * bound * place.tangent (place.gap idx side) time

/-- Each overlay row's `height` is an affine function of `time`, determined by its values at
`0` and `1`. -/
private theorem affine (bound : ℝ) (row : Rows Index Coord Row) (time : ℝ) :
    (place.height block bound row 1 - place.height block bound row 0) * time +
      place.height block bound row 0 = place.height block bound row time := by
  rcases row with ⟨_, _⟩ | ⟨_, _, _⟩ <;> simp only [height, raw, localTime, tangent, axis] <;> ring

variable [Nonempty Index]

/-- Blocking system overlaying `Index`-many parabolic-shifted copies of `block` together with
flanking coordinate barrier rows. -/
def overlay (bound : ℝ) : Blocking Coord (Rows Index Coord Row) where
  coeff
    | .inl pair => block.coeff pair.2
    | .inr (_, _, coord) => LinearMap.proj coord
  slope row := place.height block bound row 1 - place.height block bound row 0
  offset row := place.height block bound row 0
  monotone := by
    rintro (pair | triple)
    · exact block.monotone _
    · exact fun _ _ hh => hh _
  positive := by
    rintro (pair | triple)
    · exact block.positive _
    · exact zero_lt_one
  individual idx := ⟨.inr (Classical.arbitrary _, false, idx), 1, one_pos, (one_smul _ _).symm⟩

/-- Overlaying a unit-weight blocking system yields a unit-weight blocking system. -/
theorem unit (hu : block.UnitWeights) (bound : ℝ) : (place.overlay block bound).UnitWeights :=
  Sum.rec (fun _ => hu _) fun _ => rfl

/-- Parabolic vertical shift `8 * bound * place.tangent (place.center idx) time` added to
copy `idx`. -/
def shift (bound : ℝ) (idx : Index) (time : ℝ) :=
  8 * bound * place.tangent (place.center idx) time

/-- Decode an overlay spacetime point into copy `idx`'s local time and shift-adjusted spatial
coordinates. -/
def decode (bound : ℝ) (idx : Index) (pt : Timed Coord) : Timed Coord :=
  (place.localTime idx pt.1, pt.2 - fun _ => place.shift bound idx pt.1)

/-- Explicit formula for the slack of a copy row `.inl (idx, row)`. -/
private theorem inl_slack (bound : ℝ) (idx : Index) (row : Row) (pt : Timed Coord) :
    (place.overlay block bound).slack (.inl (idx, row)) pt =
      block.coeff row pt.2 - (place.raw block idx row pt.1 + place.shift bound idx pt.1) := by
  simp only [Blocking.slack, overlay, affine]
  rfl

/-- Under `UnitWeights`, the slack of copy row `.inl (idx, row)` equals the slack of `row` at
the decoded point `place.decode bound idx pt`. -/
private theorem copy_slack (hu : block.UnitWeights) (bound : ℝ) (idx : Index) (row : Row)
    (pt : Timed Coord) :
    (place.overlay block bound).slack (.inl (idx, row)) pt =
      block.slack row (place.decode bound idx pt) := by
  rw [inl_slack]
  simp only [Blocking.slack, decode, map_sub, hu.constant, raw]; ring

/-- Explicit formula for the slack of a flanking barrier row `.inr (idx, side, coord)`. -/
private theorem blank_slack (bound : ℝ) (idx : Index) (side : Bool) (coord : Coord) (pt
    : Timed Coord) :
    (place.overlay block bound).slack (.inr (idx, side, coord)) pt =
      pt.2 coord - 8 * bound * place.tangent (place.gap idx side) pt.1 := by
  simp only [Blocking.slack, overlay, affine, LinearMap.proj_apply]
  rfl

variable {bound cap : ℝ} {pt : Timed Coord} {idx : Index}

/-- At any feasible point with `|pt.1| ≤ cap`, an active copy row for `idx` forces `pt.1` to
lie in `place.influence idx`. -/
theorem copy_influence (hu : block.UnitWeights) (hb : 0 < bound)
    (hm : place.Bounded block cap bound)
    (ht : |pt.1| ≤ cap) (hp : pt ∈ (place.overlay block bound).system.body) {row : Row}
    (ha : Sum.inl (idx, row) ∈ (place.overlay block bound).system.active pt) :
    pt.1 ∈ place.influence idx := by
  by_contra hn
  obtain ⟨side, hs⟩ : ∃ side, place.tangent (place.center idx) pt.1 + 1 ≤
      place.tangent (place.gap idx side) pt.1 :=
    (le_abs.mp (not_lt.mp (show ¬ |place.axis pt.1 - place.center idx| < 1 from hn))).elim
      (fun _ => ⟨true, by simp only [tangent, gap, ↓reduceIte]; linarith⟩)
      (fun _ => ⟨false, by simp only [tangent, gap, Bool.false_eq_true, ↓reduceIte]; linarith⟩)
  have hl (coord : Coord) : 8 * bound * place.tangent (place.gap idx side) pt.1 ≤ pt.2 coord :=
    sub_nonneg.mp <| place.blank_slack block bound idx side coord pt ▸
      ((place.overlay block bound).feasible _).mp hp _
  have he := place.inl_slack block bound idx row pt ▸ ((place.overlay block bound).tight _ _).mp ha
  simp only [shift] at he; nlinarith [hu.lower row hl, (abs_le.mp (hm idx row _ ht)).2]

/-- Inside `place.window idx` (with `|pt.1| ≤ cap`), every overlay row not belonging to copy
`idx` has strictly positive slack whenever `place.decode bound idx pt` is feasible. -/
private theorem strict_other (hu : block.UnitWeights) (hb : 0 < bound) (hm
    : place.Bounded block cap bound)
    (ht : |pt.1| ≤ cap) (hw : pt.1 ∈ place.window idx)
    (hp : place.decode bound idx pt ∈ block.system.body) (row : Rows Index Coord Row)
    (hn : ∀ src, row ≠ .inl (idx, src)) : 0 < (place.overlay block bound).slack row pt := by
  have hl (coord : Coord) : place.shift bound idx pt.1 - bound ≤ pt.2 coord := by
    obtain ⟨src, he⟩ := hu.individual coord
    have hh := (block.feasible _).mp hp src
    simp only [Blocking.slack, he] at hh; linarith [(abs_le.mp (hm idx src _ ht)).1,
      show 0 ≤ pt.2 coord - place.shift bound idx pt.1 - place.raw block idx src pt.1 from hh]
  have hd (site : ℝ) (hs : 1 ≤ |place.center idx - site|) :
      8 * bound * place.tangent site pt.1 + 4 * bound ≤ place.shift bound idx pt.1 := by
    have := abs_le.mp (show |place.axis pt.1 - place.center idx| ≤ 1 / 4 from hw)
    have hdom : place.tangent site pt.1 + 1 / 2 ≤ place.tangent (place.center idx) pt.1 := by
      rcases le_abs.mp hs with _ | _ <;> simp only [tangent] <;> nlinarith
    simp only [shift]; nlinarith
  rcases row with ⟨other, src⟩ | ⟨other, side, coord⟩
  · rw [inl_slack, shift]
    linarith [hd _ (le_trans (by norm_num) (place.separated fun h => hn src (h ▸ rfl))),
      hu.lower src hl, (abs_le.mp (hm other src _ ht)).2]
  · rw [blank_slack]
    have hsep : 1 ≤ |place.center idx - place.gap other side| := by
      rcases eq_or_ne idx other with rfl | h
      · cases side <;> simp [gap]
      · cases side <;> simp only [gap, Bool.false_eq_true, ↓reduceIte] <;> grind [place.separated h]
    linarith [hd _ hsep, hl coord]

/-- Inside `place.window idx` (with `|pt.1| ≤ cap`), decoding sends admissible points of the
overlay system into admissible points of `block`. -/
theorem decode_admissible [Finite Coord] (hu : block.UnitWeights) (hb : 0 < bound)
    (hm : place.Bounded block cap bound) (ht : |pt.1| ≤ cap) (hw : pt.1 ∈ place.window idx)
    {viable : Set Coord → Prop} {limit : ℕ}
    (hp : pt ∈ (place.overlay block bound).admissible viable limit) :
    place.decode bound idx pt ∈ block.admissible viable limit := by
  have hf : place.decode bound idx pt ∈ block.system.body := (block.feasible _).mpr fun row =>
    place.copy_slack block hu bound idx row pt ▸ ((place.overlay block bound).feasible _).mp hp.1 _
  refine block.admissible_of_tight hp hf (Set.ext fun normal => ⟨fun ⟨src, hs, h⟩ =>
    ⟨.inl (idx, src), ((place.overlay block bound).tight _ _).mpr <|
      (place.copy_slack block hu bound idx src pt).trans ((block.tight _ _).mp hs), h⟩, ?_⟩)
  rintro ⟨row, hr, rfl⟩
  obtain ⟨src, rfl⟩ : ∃ src, row = .inl (idx, src) := by
    by_contra! hn
    exact (place.strict_other block hu hb hm ht hw hf row hn).ne'
      (((place.overlay block bound).tight _ _).mp hr)
  exact ⟨src, (block.tight _ _).mpr <|
    (place.copy_slack block hu bound idx src pt).symm.trans
      (((place.overlay block bound).tight _ _).mp hr), rfl⟩

end Placement
end Cslib.Polyhedra.Hirsch
