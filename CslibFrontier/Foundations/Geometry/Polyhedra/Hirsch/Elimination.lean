/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Clock

/-!
# Linear elimination of the implicit clock in a coupler

Eliminates the implicit clock time and side readings from a `Cslib.Polyhedra.Hirsch.Coupler` by
combining each triple `(left, right, res)` of early clock row, late clock row, and resource row
with positive slope-cancellation weights (`Coupler.multiplier`). Proves that the resulting linear
functionals `Coupler.combined` exactly characterize resource feasibility (`Coupler.nonneg`,
`Coupler.feasible_of_combined`) and simultaneous tightness (`Coupler.zero_iff`), lift active
resource or clock rows to active triples, and enforce midpoint affinity of `time` and `read`
(`Coupler.affine_read`).

## Main definitions

* `Cslib.Polyhedra.Hirsch.Triple`, `Cslib.Polyhedra.Hirsch.Triple.side`,
  `Cslib.Polyhedra.Hirsch.Triple.res`: triples selecting an early clock row, a late clock row,
  and a resource row, with their projections.
* `Cslib.Polyhedra.Hirsch.Coupler.slope`, `Cslib.Polyhedra.Hirsch.Coupler.factor`,
  `Cslib.Polyhedra.Hirsch.Coupler.multiplier`, `Cslib.Polyhedra.Hirsch.Coupler.intercept`:
  triple slopes, elimination factor, positive side multipliers, and envelope intercepts.
* `Cslib.Polyhedra.Hirsch.Coupler.combined`, `Cslib.Polyhedra.Hirsch.Coupler.Active`: eliminated
  linear functional for a triple and simultaneous tightness predicate for its clock and resource
  rows.

## Main results

* `Cslib.Polyhedra.Hirsch.Coupler.mult_pos`: both elimination multipliers of any triple are
  strictly positive.
* `Cslib.Polyhedra.Hirsch.Coupler.nonneg`, `Cslib.Polyhedra.Hirsch.Coupler.feasible_of_combined`:
  `cp.resPt vec slacks` is feasible iff `cp.combined triple vec slacks ≥ 0` for every `triple`.
* `Cslib.Polyhedra.Hirsch.Coupler.zero_iff`: at a feasible resource point, `cp.combined` vanishes
  iff the triple is `Active`.
* `Cslib.Polyhedra.Hirsch.Coupler.active_of_resource`,
  `Cslib.Polyhedra.Hirsch.Coupler.active_of_clock`: extend an active resource row or active clock
  row to an `Active` triple.
* `Cslib.Polyhedra.Hirsch.Coupler.affine_read`: when the same clock rows stay tight at `first`,
  `last`, and their midpoint, both `cp.time` and `cp.read` are midpoint-affine.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Elimination` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch

variable {Coord Row Resource ResRow : Type*}

/-- A triple `(left, right, res)` pairing an early clock envelope row, a late clock envelope row,
and a resource row. -/
abbrev Triple (Row ResRow : Type*) := Option Row × Option Row × ResRow

/-- Selects the early (`false`) or late (`true`) clock row component of a `Triple`. -/
def Triple.side : Triple Row ResRow → Bool → Option Row
  | (left, right, _), side => if side then right else left

/-- Resource row component of a `Triple`. -/
def Triple.res : Triple Row ResRow → ResRow
  | (_, _, res) => res

namespace Coupler

variable (cp : Coupler Coord Row Resource ResRow) (triple : Triple Row ResRow)

/-- Time slope of side `side`'s envelope row chosen by `triple`. -/
def slope (side : Bool) := (cp.upper 0 side).slope (triple.side side)

/-- Elimination weight in `(0, 2)` cancelling the implicit clock time between the early, late,
and resource slopes of `triple`. -/
def factor := Readings.weight (cp.slope triple false) (cp.slope triple true)
  (cp.rho * cp.res.slope triple.res)

/-- Positive multiplier assigned to side `side` (`factor` for `false`, `2 - factor` for `true`)
in the eliminated combination for `triple`. -/
def multiplier (side : Bool) := if side then 2 - cp.factor triple else cp.factor triple

/-- Each side's elimination multiplier for any `triple` is strictly positive. -/
theorem mult_pos (side : Bool) : 0 < cp.multiplier triple side := by
  have hh := Readings.weights ((cp.upper 0 false).small (triple.side false))
    ((cp.upper 0 true).small (triple.side true)) (cp.resTune.slope triple.res)
  cases side
  · exact hh.1
  · exact sub_pos.mpr hh.2.1

/-- Constant intercept of side `side`'s envelope row chosen by `triple` at clock state `vec`. -/
def intercept (vec : Clocks Coord) (side : Bool) :=
  (cp.upper vec side).intercept (triple.side side)

/-- Linear functional obtained by eliminating the implicit clock time and readings across the
three rows of `triple`. -/
def combined (vec : Clocks Coord) (slacks : Vec Resource) :=
  cp.multiplier triple false * cp.intercept triple vec false +
  cp.multiplier triple true * cp.intercept triple vec true +
    cp.res.coeff triple.res slacks - cp.rho * cp.res.offset triple.res

variable [Fintype Row]

/-- Expands `upperSlack` on side `side` in terms of `intercept`, `slope`, `time`, and `read`. -/
private theorem upper_eq (vec : Clocks Coord) (side : Bool) :
    cp.upperSlack vec side (triple.side side) =
      cp.intercept triple vec side - cp.slope triple side * cp.time vec - cp.read vec side := rfl

/-- Expresses `cp.combined triple vec slacks` as a positively weighted sum of the two clock
envelope slacks and the rescaled resource slack. -/
private theorem expansion (vec : Clocks Coord) (slacks : Vec Resource) :
    cp.combined triple vec slacks =
      cp.multiplier triple false * cp.upperSlack vec false (triple.side false) +
      cp.multiplier triple true * cp.upperSlack vec true (triple.side true) +
      cp.rho * cp.res.slack triple.res (cp.resPt vec slacks) := by
  have hh := Readings.eliminate (res := cp.rho * cp.res.slope triple.res)
    (Readings.denom_pos (cp.upper 0 false) (cp.upper 0 true)
      (triple.side false) (triple.side true)).ne'
    (cp.intercept triple vec false) (cp.intercept triple vec true)
    (cp.res.coeff triple.res slacks - cp.rho * cp.res.offset triple.res)
    (cp.read vec false) (cp.read vec true)
  rw [upper_eq, upper_eq, resPt, cp.resTune.slack, Tuned.line_some, cp.time_eq]
  unfold combined multiplier factor slope
  simp only [Bool.false_eq_true, ↓reduceIte, Blocking.slice]
  linear_combination hh

/-- A `triple` is active at `(vec, slacks)` when both chosen clock rows attain zero
`upperSlack` and the resource row is active at `cp.resPt vec slacks`. -/
def Active (vec : Clocks Coord) (slacks : Vec Resource) : Prop :=
  (∀ side, cp.upperSlack vec side (triple.side side) = 0) ∧
    triple.res ∈ cp.res.system.active (cp.resPt vec slacks)

/-- Feasibility of `cp.resPt vec slacks` implies `0 ≤ cp.combined triple vec slacks` for every
`triple`. -/
theorem nonneg {vec : Clocks Coord} {slacks : Vec Resource}
    (hf : cp.resPt vec slacks ∈ cp.res.system.body) : 0 ≤ cp.combined triple vec slacks := by
  rw [cp.expansion]
  exact add_nonneg (add_nonneg (mul_nonneg (cp.mult_pos _ _).le (cp.upper_nonneg ..))
    (mul_nonneg (cp.mult_pos _ _).le (cp.upper_nonneg ..)))
    (mul_nonneg cp.resTune.positive.le ((cp.res.feasible _).mp hf _))

/-- At a feasible resource point, `cp.combined triple vec slacks = 0` iff `triple` is `Active`. -/
theorem zero_iff {vec : Clocks Coord} {slacks : Vec Resource}
    (hf : cp.resPt vec slacks ∈ cp.res.system.body) :
    cp.combined triple vec slacks = 0 ↔ cp.Active triple vec slacks := by
  have hh := fun side =>
    mul_nonneg (cp.mult_pos triple side).le (cp.upper_nonneg vec side (triple.side side))
  have hr := mul_nonneg cp.resTune.positive.le ((cp.res.feasible _).mp hf triple.res)
  rw [expansion, add_eq_zero_iff_of_nonneg_left (add_nonneg (hh false) (hh true)) hr,
    add_eq_zero_iff_of_nonneg_left (hh false) (hh true)]
  simp [Active, Bool.forall_bool, Blocking.tight, (cp.mult_pos triple _).ne',
    cp.resTune.positive.ne']

/-- If `cp.combined triple vec slacks ≥ 0` holds for every `triple`, then `cp.resPt vec slacks`
is feasible in the resource system. -/
theorem feasible_of_combined {vec : Clocks Coord} {slacks : Vec Resource}
    (hh : ∀ triple,
      0 ≤ cp.combined triple vec slacks) : cp.resPt vec slacks ∈ cp.res.system.body := by
  obtain ⟨left, hl⟩ := cp.upper_attained vec false
  obtain ⟨right, hr⟩ := cp.upper_attained vec true
  apply (cp.res.feasible _).mpr
  intro row
  have hv := hh (left, right, row)
  rw [expansion] at hv
  simpa [Triple.side, Triple.res, hl, hr, mul_nonneg_iff_of_pos_left cp.resTune.positive] using hv

/-- Any active row of the resource system extends to an `Active` triple by picking attaining
clock rows on both sides. -/
theorem active_of_resource {vec : Clocks Coord} {slacks : Vec Resource} {row : ResRow}
    (hr : row ∈ cp.res.system.active (cp.resPt vec slacks)) :
    ∃ triple, cp.Active triple vec slacks ∧ triple.res = row := by
  obtain ⟨left, hl⟩ := cp.upper_attained vec false
  obtain ⟨right, hh⟩ := cp.upper_attained vec true
  exact ⟨(left, right, row), ⟨by rintro (_ | _) <;> assumption, hr⟩, rfl⟩

/-- Given at least one `Active` triple, any active row of side `side`'s clock system can be
substituted into an `Active` triple on that side. -/
theorem active_of_clock {vec : Clocks Coord} {slacks : Vec Resource} {side : Bool} {row : Row}
    (ha : ∃ triple, cp.Active triple vec slacks)
    (hr : row ∈ (cp.clock side).system.active (cp.clockPt vec side)) :
    ∃ triple, cp.Active triple vec slacks ∧ triple.side side = some row := by
  obtain ⟨tr, hh, hres⟩ := ha
  have ht := (cp.clock_tight vec side row).mpr hr
  cases side
  · exact ⟨(some row, tr.2), ⟨by rintro (_ | _); exacts [ht, hh true], hres⟩, rfl⟩
  · exact ⟨(tr.1, some row, tr.2.2), ⟨by rintro (_ | _); exacts [hh false, ht], hres⟩, rfl⟩

/-- If both clock rows of `triple` remain tight at `first`, `last`, and their midpoint `mid`,
then `cp.time` and both `cp.read` values at `mid` are the midpoints of their endpoint values. -/
theorem affine_read {first mid last : Clocks Coord}
    (hav : mid = (1 / 2 : ℝ) • (first + last))
    (hf : ∀ side, cp.upperSlack first side (triple.side side) = 0)
    (hm : ∀ side, cp.upperSlack mid side (triple.side side) = 0)
    (hl : ∀ side, cp.upperSlack last side (triple.side side) = 0) :
    cp.time mid = (cp.time first + cp.time last) / 2 ∧
      ∀ side, cp.read mid side = (cp.read first side + cp.read last side) / 2 := by
  have hint : ∀ side, 2 * cp.intercept triple mid side =
      cp.intercept triple first side + cp.intercept triple last side := by
    intro side
    unfold intercept upper Tuned.upper
    dsimp only
    cases triple.side side <;> simp [hav, map_smul, map_add] <;> ring
  simp only [upper_eq] at hf hm hl
  have diff : ∀ side, 2 * cp.read mid side - cp.read first side - cp.read last side =
      -cp.slope triple side * (2 * cp.time mid - cp.time first - cp.time last) := by
    intro side
    linarith [hint side, hf side, hm side, hl side]
  have he : (1 + cp.slope triple false - cp.slope triple true) *
      (2 * cp.time mid - cp.time first - cp.time last) = 0 := by
    linarith [diff false, diff true, cp.time_eq first, cp.time_eq mid, cp.time_eq last]
  have hn :=
    Readings.denom_pos (cp.upper 0 false) (cp.upper 0 true) (triple.side false) (triple.side true)
  have hz := (mul_eq_zero.mp he).resolve_left hn.ne'
  refine ⟨by linarith, fun side => ?_⟩
  have hh := diff side
  rw [hz, mul_zero] at hh
  linarith

end Coupler
end Cslib.Polyhedra.Hirsch
