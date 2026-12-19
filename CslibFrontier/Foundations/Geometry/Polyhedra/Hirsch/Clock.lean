/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Overlay
public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Readings

/-!
# Tuned blocking systems and implicit clock couplers

Scales unit-weight blocking systems by a small coupling parameter `rho > 0`
(`Cslib.Polyhedra.Hirsch.Tuned`) so their time-varying right-hand sides have small slopes and
bounded offsets, turning spatial vectors into `Readings.Upper` envelopes. Pairs two tuned clock
systems with a tuned resource system into a `Cslib.Polyhedra.Hirsch.Coupler` that extracts a
continuous implicit time `Coupler.time`, clock readings `Coupler.read`, and corresponding spacetime
points `Coupler.clockPt` and `Coupler.resPt`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Tuned`: scaling conditions ensuring small slopes (`< 1 / 4`) and small
  right-hand sides (`≤ 1 / 32`) on `[-cap, cap]`.
* `Cslib.Polyhedra.Hirsch.Tuned.upper`, `Cslib.Polyhedra.Hirsch.Tuned.image`: induced affine
  upper-bound envelope (capped by `cap`) and scaled spacetime decoding map.
* `Cslib.Polyhedra.Hirsch.Coupler`: two tuned clock blocking systems paired with a tuned resource
  blocking system sharing common `(cap, rho)`.
* `Cslib.Polyhedra.Hirsch.Coupler.Clocks`, `Cslib.Polyhedra.Hirsch.Coupler.upper`,
  `Cslib.Polyhedra.Hirsch.Coupler.time`, `Cslib.Polyhedra.Hirsch.Coupler.read`: clock state pair,
  side envelopes, implicit fixed-point clock time, and side readings.
* `Cslib.Polyhedra.Hirsch.Coupler.clockPt`, `Cslib.Polyhedra.Hirsch.Coupler.resPt`,
  `Cslib.Polyhedra.Hirsch.Coupler.upperSlack`: induced clock and resource spacetime points and
  envelope slacks.

## Main results

* `Cslib.Polyhedra.Hirsch.tune`: every finite-row `UnitWeights` blocking system is `Tuned` for
  all sufficiently small positive `rho`.
* `Cslib.Polyhedra.Hirsch.Tuned.line_some`, `Cslib.Polyhedra.Hirsch.Tuned.line_none`,
  `Cslib.Polyhedra.Hirsch.Tuned.slack`: evaluation of envelope lines and their exact relation to
  blocking-system slacks at `Tuned.image`.
* `Cslib.Polyhedra.Hirsch.Tuned.lower`, `Cslib.Polyhedra.Hirsch.Tuned.upper_of_attained`,
  `Cslib.Polyhedra.Hirsch.Tuned.bound_mem`, `Cslib.Polyhedra.Hirsch.Tuned.image_feasible`:
  envelope range bounds within `1 / 32` of coordinate floors and feasibility of `Tuned.image`.
* `Cslib.Polyhedra.Hirsch.Coupler.time_eq`, `Cslib.Polyhedra.Hirsch.Coupler.continuous_time`,
  `Cslib.Polyhedra.Hirsch.Coupler.time_bound`: fixed-point identity, continuity, and `[-cap, cap]`
  bound for `Coupler.time`.
* `Cslib.Polyhedra.Hirsch.Coupler.upper_nonneg`, `Cslib.Polyhedra.Hirsch.Coupler.upper_attained`,
  `Cslib.Polyhedra.Hirsch.Coupler.clock_tight`: nonnegativity, attainment, and active-row
  equivalence for `Coupler.upperSlack`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Clock` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch

variable {Coord Row : Type*}

/-- Coupling-scale hypotheses on `block` ensuring unit weights, positive scale `rho`, rescaled
slopes in `(-1/4, 1/4)`, and rescaled slice right-hand sides bounded by `1/32` on `[-cap, cap]`. -/
structure Tuned (block : Blocking Coord Row) (cap rho : ℝ) : Prop where
  /-- The blocking system has unit total row weights. -/
  unit : block.UnitWeights
  /-- The coupling scale `rho` is strictly positive. -/
  positive : 0 < rho
  /-- Every rescaled row slope `rho * block.slope row` has magnitude strictly less than `1/4`. -/
  slope : ∀ row, |rho * block.slope row| < 1 / 4
  /-- Every rescaled slice right-hand side has magnitude at most `1/32` for `|time| ≤ cap`. -/
  rhs : ∀ row time, |time| ≤ cap → |rho * (block.slice time).rhs row| ≤ 1 / 32

/-- Any finite-row blocking system with `UnitWeights` admits a threshold `eps > 0` such that
every `rho ∈ (0, eps]` satisfies `Tuned block cap rho`. -/
theorem tune [Finite Row] {block : Blocking Coord Row} (hu : block.UnitWeights) (cap : ℝ) :
    ∃ eps > 0, ∀ rho : ℝ, 0 < rho → rho ≤ eps → Tuned block cap rho := by
  obtain ⟨bound, hb⟩ := (Set.finite_range
    (fun row => |block.slope row| * (1 + |cap|) + |block.offset row|)).bddAbove
  let val := max 1 bound
  have hv : 0 < val := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hh : ∀ row, |block.slope row| * (1 + |cap|) + |block.offset row| ≤ val :=
    fun row => (hb (mem_range_self row)).trans (le_max_right _ _)
  refine ⟨(1 / 32) / val, by positivity, fun rho hp hle => ⟨hu, hp, ?_, ?_⟩⟩
  · intro row
    have ht : |block.slope row| ≤ val := by
      nlinarith [hh row, abs_nonneg (block.offset row), abs_nonneg (block.slope row),
        abs_nonneg cap]
    rw [abs_mul, abs_of_pos hp]
    linarith [mul_le_mul_of_nonneg_left ht hp.le, (le_div_iff₀ hv).mp hle]
  · intro row time ht
    have hr : |(block.slice time).rhs row| ≤ val := calc
      _ ≤ |block.slope row * time| + |block.offset row| := abs_add_le _ _
      _ ≤ |block.slope row| * (1 + |cap|) + |block.offset row| := by
        rw [abs_mul]
        gcongr
        linarith [le_abs_self cap]
      _ ≤ _ := hh row
    rw [abs_mul, abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left hr hp.le).trans ((le_div_iff₀ hv).mp hle)

namespace Tuned

variable {block : Blocking Coord Row} {cap rho : ℝ} (tune : Tuned block cap rho)

/-- Affine upper-bound family on `Option Row` induced by `vec`, with `none` capping the
envelope at `cap` and `some row` giving `block.coeff row vec - rho * (block.slice t).rhs row`. -/
def upper (vec : Vec Coord) : Readings.Upper (Option Row) where
  slope row := row.elim 0 (fun src => rho * block.slope src)
  intercept row := row.elim cap (fun src => block.coeff src vec - rho * block.offset src)
  small := by rintro (_ | row); exacts [by norm_num, tune.slope row]

/-- Evaluation formula for the `some row` affine line of `tune.upper vec` at `time`. -/
theorem line_some (vec : Vec Coord) (time : ℝ) (row : Row) :
    (tune.upper vec).line time (some row) = block.coeff row vec - rho *
      (block.slice time).rhs row := by
  simp [Readings.Upper.line, upper, Blocking.slice]
  ring

/-- The cap line `none` of `tune.upper vec` evaluates identically to `cap`. -/
@[simp] theorem line_none (vec : Vec Coord) (time : ℝ) :
    (tune.upper vec).line time none = cap := by simp [Readings.Upper.line, upper]

/-- Spacetime point `(time, rho⁻¹ • (vec - reading))` obtained by shifting `vec` down by
`reading` and rescaling by `rho⁻¹`. -/
def image (vec : Vec Coord) (time reading : ℝ) : Timed Coord :=
  (time, rho⁻¹ • (vec - fun _ => reading))

/-- Scaling the blocking slack of `row` at `image vec time reading` by `rho` equals the gap
between the `some row` envelope line and `reading`. -/
theorem slack (vec : Vec Coord) (time reading : ℝ) (row : Row) :
    rho * block.slack row (image (rho := rho) vec time reading) =
      (tune.upper vec).line time (some row) - reading := by
  rw [line_some]
  simp only [Blocking.slack, image, map_smul, map_sub, tune.unit.constant, smul_eq_mul,
    Blocking.slice]
  field_simp [tune.positive.ne']
  ring

variable [Fintype Row]

/-- If every coordinate of `vec` is at least `floor ≤ cap` and `|time| ≤ cap`, then the
envelope bound is at least `floor - 1 / 32`. -/
theorem lower {vec : Vec Coord} {time floor : ℝ} (ht : |time| ≤ cap)
    (hf : ∀ idx, floor ≤ vec idx) (hc : floor ≤ cap) :
    floor - 1 / 32 ≤ (tune.upper vec).bound time := by
  apply Finset.le_inf' Finset.univ_nonempty
  rintro (_ | row) _
  · rw [line_none]
    linarith
  · rw [line_some]
    linarith [tune.unit.lower row hf, (abs_le.mp (tune.rhs row time ht)).2]

/-- If some coordinate of `vec` equals `floor` and `|time| ≤ cap`, then the envelope bound is
at most `floor + 1 / 32`. -/
theorem upper_of_attained {vec : Vec Coord} {time floor : ℝ} (ht : |time| ≤ cap)
    (hf : ∃ idx, vec idx = floor) : (tune.upper vec).bound time ≤ floor + 1 / 32 := by
  obtain ⟨idx, hi⟩ := hf
  obtain ⟨row, hr⟩ := tune.unit.individual idx
  apply (Finset.inf'_le (s := Finset.univ) _ (Finset.mem_univ (some row))).trans
  rw [line_some, hr, LinearMap.proj_apply, hi]
  linarith [(abs_le.mp (tune.rhs row time ht)).1]

/-- When all coordinates of `vec` are at least `1` and `1 ≤ cap`, the envelope maps
`[-cap, cap]` into `[0, cap]`. -/
theorem bound_mem {vec : Vec Coord} (hf : ∀ idx, 1 ≤ vec idx) (hc : 1 ≤ cap) :
    ∀ time ∈ Icc (-cap) cap, (tune.upper vec).bound time ∈ Icc 0 cap := by
  intro time ht
  exact ⟨(by norm_num : (0 : ℝ) ≤ 1 - 1 / 32).trans (tune.lower (abs_le.mpr ht) hf hc),
    (Finset.inf'_le (s := Finset.univ) _ (Finset.mem_univ none)).trans_eq (tune.line_none vec time)⟩

/-- Evaluating `image` at the envelope value `(tune.upper vec).bound time` always yields a
feasible point of `block.system.body`. -/
theorem image_feasible (vec : Vec Coord) (time : ℝ) :
    image (rho := rho) vec time ((tune.upper vec).bound time) ∈ block.system.body := by
  apply (block.feasible _).mpr
  intro row
  apply (mul_nonneg_iff_of_pos_left tune.positive).mp
  rw [tune.slack]
  exact sub_nonneg.mpr (Finset.inf'_le (s := Finset.univ) _ (Finset.mem_univ (some row)))

end Tuned

/-- Two tuned clock blocking systems (`false` = early, `true` = late) coupled to a tuned
resource blocking system at shared parameters `(cap, rho)`. -/
structure Coupler (Coord Row Resource ResRow : Type*) where
  /-- Early (`false`) and late (`true`) clock blocking systems. -/
  clock : Bool → Blocking Coord Row
  /-- Resource blocking system driven by the coupled clocks. -/
  res : Blocking Resource ResRow
  /-- Envelope cap and time-range bound shared by the tuned systems. -/
  cap : ℝ
  /-- Lower bound `1 ≤ cap` ensuring room for unit-floored clock vectors. -/
  cap_ge : 1 ≤ cap
  /-- Shared positive coupling scale `rho` for both clocks and the resource system. -/
  rho : ℝ
  /-- Tuning witness for each side's clock blocking system. -/
  clockTune : ∀ side, Tuned (clock side) cap rho
  /-- Tuning witness for the resource blocking system. -/
  resTune : Tuned res cap rho

namespace Coupler

variable {Resource ResRow : Type*} [Fintype Row] (cp : Coupler Coord Row Resource ResRow)

/-- Pair of spatial vectors indexing the early (`false`) and late (`true`) clock systems. -/
abbrev Clocks (Coord : Type*) := Bool → Vec Coord

/-- Affine upper-bound envelope of side `side` induced by the clock pair `vec`. -/
def upper (vec : Clocks Coord) (side : Bool) := (cp.clockTune side).upper (vec side)

/-- Implicit fixed-point clock time solving `t = read vec false - read vec true`. -/
def time (vec : Clocks Coord) := Readings.clock (cp.upper vec false) (cp.upper vec true)

/-- Envelope reading of side `side` evaluated at the implicit clock time `cp.time vec`. -/
def read (vec : Clocks Coord) (side : Bool) := (cp.upper vec side).bound (cp.time vec)

/-- Fixed-point equation `cp.time vec = cp.read vec false - cp.read vec true`. -/
theorem time_eq (vec : Clocks Coord) : cp.time vec = cp.read vec false - cp.read vec true :=
  (Readings.fixed_point _ _ _).mp rfl

/-- The implicit clock time `cp.time` depends continuously on the clock vector pair `vec`. -/
theorem continuous_time [Finite Coord] : Continuous cp.time := by
  let := Fintype.ofFinite Coord
  have hi : ∀ side row, Continuous (fun vec => (cp.upper vec side).intercept row) := by
    rintro side (_ | row)
    · exact continuous_const
    · exact (((cp.clock side).coeff row).continuous_of_finiteDimensional.comp
        (continuous_apply side)).sub continuous_const
  exact Readings.continuous_clock (hi false) (hi true)
    (fun _ => continuous_const) (fun _ => continuous_const)

/-- If all clock coordinates are at least `1`, then `|cp.time vec| ≤ cp.cap`. -/
theorem time_bound {vec : Clocks Coord} (hf : ∀ side idx, 1 ≤ vec side idx) :
    |cp.time vec| ≤ cp.cap :=
  abs_le.mpr (Readings.bounded _ _ (zero_le_one.trans cp.cap_ge)
    ((cp.clockTune false).bound_mem (hf false) cp.cap_ge)
    ((cp.clockTune true).bound_mem (hf true) cp.cap_ge))

/-- Decoded spacetime point in side `side`'s clock system at `(cp.time vec, cp.read vec side)`. -/
def clockPt (vec : Clocks Coord) (side : Bool) :=
  Tuned.image (rho := cp.rho) (vec side) (cp.time vec) (cp.read vec side)

/-- Decoded spacetime point in the resource system shifted by `-(read false + read true)`. -/
def resPt (vec : Clocks Coord) (slacks : Vec Resource) : Timed Resource :=
  Tuned.image (rho := cp.rho) slacks (cp.time vec) (-(cp.read vec false + cp.read vec true))

/-- Slack between the `row` line of side `side`'s envelope at `cp.time vec` and the reading
`cp.read vec side`. -/
def upperSlack (vec : Clocks Coord) (side : Bool) (row : Option Row) :=
  (cp.upper vec side).line (cp.time vec) row - cp.read vec side

/-- Every envelope row has nonnegative `upperSlack` at `cp.time vec`. -/
theorem upper_nonneg (vec : Clocks Coord) (side : Bool) (row : Option Row) :
    0 ≤ cp.upperSlack vec side row :=
  sub_nonneg.mpr (Finset.inf'_le (s := Finset.univ) _ (Finset.mem_univ row))

/-- On each side, at least one envelope row attains zero `upperSlack`. -/
theorem upper_attained (vec : Clocks Coord) (side : Bool) :
    ∃ row, cp.upperSlack vec side row = 0 := by
  obtain ⟨row, _, hr⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty ((cp.upper vec side).line (cp.time vec))
  exact ⟨row, sub_eq_zero.mpr hr.symm⟩

/-- A concrete clock row `some row` has zero `upperSlack` iff `row` is active at
`cp.clockPt vec side`. -/
theorem clock_tight (vec : Clocks Coord) (side : Bool) (row : Row) :
    cp.upperSlack vec side (some row) = 0 ↔
      row ∈ (cp.clock side).system.active (cp.clockPt vec side) := by
  rw [Blocking.tight, upperSlack, upper, ← Tuned.slack, mul_eq_zero]
  simp [cp.resTune.positive.ne', clockPt]

end Coupler
end Cslib.Polyhedra.Hirsch
