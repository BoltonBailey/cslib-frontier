/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.RedSlacks

/-!
# Coupled scheduler-clock machine blocking system

Assembles the coupled `Cslib.Polyhedra.Hirsch.Machine` blocking system (`Machine.block`) on the
disjoint join of one scheduler package (`sched`) and `2 * buckets` clock copies (`clock`), combining
three families of rows: uncolored ordinary scheduler rows (`Ordinary`), piecewise-affine clock floor
lower-bound rows (`FloorRow`), and eliminated coupler action rows (`Action`) indexed by a bucket,
coupler triple, and color-class row pick. Proves that each action row is monotone and positive and
that its spacetime slack equals `cp.combined` evaluated on the bucket's clocks and scaled chosen
scheduler slacks (`Machine.slack_eq`).

## Main definitions

* `Cslib.Polyhedra.Hirsch.Machine`: bundles scheduler and clock packages, client program, coloring,
  coupler, piecewise-affine floor profiles, and positive slack scaling factor.
* `Cslib.Polyhedra.Hirsch.Machine.Bucket`, `Cslib.Polyhedra.Hirsch.Machine.Slot`,
  `Cslib.Polyhedra.Hirsch.Machine.parts`, `Cslib.Polyhedra.Hirsch.Machine.prog`,
  `Cslib.Polyhedra.Hirsch.Machine.Coord`, `Cslib.Polyhedra.Hirsch.Machine.Point`: slot indexing,
  joined program, coordinates, and spacetime points of a machine.
* `Cslib.Polyhedra.Hirsch.Machine.Trip`, `Cslib.Polyhedra.Hirsch.Machine.Picks`,
  `Cslib.Polyhedra.Hirsch.Machine.Action`, `Cslib.Polyhedra.Hirsch.Machine.Action.trip`,
  `Cslib.Polyhedra.Hirsch.Machine.Action.picks`, `Cslib.Polyhedra.Hirsch.Machine.Ordinary`,
  `Cslib.Polyhedra.Hirsch.Machine.FloorRow`, `Cslib.Polyhedra.Hirsch.Machine.Row`: row index types
  for ordinary, floor, and action rows.
* `Cslib.Polyhedra.Hirsch.Machine.schedPt`, `Cslib.Polyhedra.Hirsch.Machine.clocks`,
  `Cslib.Polyhedra.Hirsch.Machine.minimum`, `Cslib.Polyhedra.Hirsch.Machine.floor`: projections to
  scheduler spacetime and bucket clocks, scaled minimum color-class slacks, and piecewise-affine
  clock floor envelope.
* `Cslib.Polyhedra.Hirsch.Machine.chosen`, `Cslib.Polyhedra.Hirsch.Machine.chosenVec`,
  `Cslib.Polyhedra.Hirsch.Machine.chosenMap`, `Cslib.Polyhedra.Hirsch.Machine.clockMap`,
  `Cslib.Polyhedra.Hirsch.Machine.normal`, `Cslib.Polyhedra.Hirsch.Machine.actSlope`,
  `Cslib.Polyhedra.Hirsch.Machine.actOffset`, `Cslib.Polyhedra.Hirsch.Machine.block`: action-row
  linear maps, slopes, offsets, and the assembled blocking system.

## Main results

* `Cslib.Polyhedra.Hirsch.Machine.chosen_group`: each chosen scheduler row lies in its action's
  color class.
* `Cslib.Polyhedra.Hirsch.Machine.normal_mono`, `Cslib.Polyhedra.Hirsch.Machine.normal_pos`:
  monotonicity and strict positivity on `1` of every action-row normal functional.
* `Cslib.Polyhedra.Hirsch.Machine.slack_eq`: spacetime slack of an action row equals
  `mach.cp.combined` on the bucket's clock coordinates and scaled chosen scheduler slacks.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Machine` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch

/-- Bundled data defining a coupled scheduler-clock machine blocking system over `buckets` bucket
pairs and piecewise-affine clock floor profiles. -/
structure Machine where
  /-- Scheduler blocking package occupying slot `none`. -/
  sched : Package
  /-- Template clock blocking package replicated at every slot `some (bucket, side)`. -/
  clock : Package
  /-- Client program whose coordinates label colored rows and coupler resources. -/
  client : Program
  /-- Number of bucket pairs (each carrying an early and late clock slot). -/
  buckets : ℕ
  /-- Coloring of `sched`'s rows into `buckets` copies of `client.Coord`. -/
  paint : Coloring sched client buckets
  /-- Row index type of the coupler's clock blocking systems. -/
  ClockRow : Type
  /-- Row index type of the coupler's resource blocking system. -/
  ResRow : Type
  [clockFinite : Fintype ClockRow]
  [resFinite : Fintype ResRow]
  /-- Coupler linking the early/late clock systems to the `client`-indexed resource system. -/
  cp : Coupler clock.prog.Coord ClockRow client.Coord ResRow
  /-- Finite nonempty index type of affine pieces defining each clock floor envelope. -/
  Piece : Type
  [pieceFinite : Fintype Piece]
  [pieceNonempty : Nonempty Piece]
  /-- Time slope of each piecewise-affine clock floor piece. -/
  slope : Fin buckets → Bool → Piece → ℝ
  /-- Constant intercept of each piecewise-affine clock floor piece. -/
  offset : Fin buckets → Bool → Piece → ℝ
  /-- Positive scaling factor converting scheduler slacks into coupler resource slacks. -/
  scale : ℝ
  /-- Positivity of the slack scaling factor `scale`. -/
  positive : 0 < scale

attribute [instance] Machine.clockFinite Machine.resFinite Machine.pieceFinite Machine.pieceNonempty

namespace Machine

variable (mach : Machine)

/-- Bucket index type `Fin mach.buckets`. -/
abbrev Bucket := Fin mach.buckets
/-- Slot index: `none` for the scheduler package, `some (bucket, side)` for a clock copy. -/
abbrev Slot := Option (mach.Bucket × Bool)
/-- Package assigned to each slot (`mach.sched` at `none`, `mach.clock` at every clock slot). -/
abbrev parts (slot : mach.Slot) : Package := Option.rec mach.sched (fun _ => mach.clock) slot
/-- Disjoint join of the programs across all machine slots. -/
abbrev prog := Program.join fun slot => (mach.parts slot).prog
/-- Coordinate index type of the joined machine packages. -/
abbrev Coord := Package.Coords mach.parts
/-- Spacetime point type `Timed mach.Coord` of the machine. -/
abbrev Point := Timed mach.Coord
/-- Coupler row triple `(left, right, res)` for `mach.cp`. -/
abbrev Trip := Triple mach.ClockRow mach.ResRow
/-- Color-class row picks in `bucket` over the coordinate support of resource row `tr.res`. -/
abbrev Picks (bucket : mach.Bucket) (tr : mach.Trip) :=
  mach.paint.Pick bucket (mach.cp.res.support tr.res)
/-- An action row index bundling a bucket, a coupler triple `tr`, and a `Picks` selection. -/
abbrev Action := Σ bucket, Σ tr, mach.Picks bucket tr

/-- Triple component of a `Machine.Action`. -/
def Action.trip : mach.Action → mach.Trip
  | ⟨_, tr, _⟩ => tr

/-- Pick component of a `Machine.Action`. -/
def Action.picks : (act : mach.Action) → mach.Picks act.1 (Action.trip mach act)
  | ⟨_, _, pick⟩ => pick
/-- Uncolored (ordinary) rows of `mach.sched`, carried directly into the machine system. -/
abbrev Ordinary := {row : mach.sched.Row // mach.paint.color row = none}
/-- Clock floor row index `(bucket, side, piece, coord)` enforcing a lower bound on one clock
coordinate. -/
abbrev FloorRow := mach.Bucket × Bool × mach.Piece × mach.clock.prog.Coord
/-- Disjoint union of ordinary scheduler rows, clock floor rows, and coupled action rows. -/
abbrev Row := mach.Ordinary ⊕ mach.FloorRow ⊕ mach.Action

/-- Projection of a machine spacetime point onto the scheduler slot `none`. -/
def schedPt : mach.Point →ₗ[ℝ] Timed mach.sched.prog.Coord :=
  Package.projectPoint mach.parts none

/-- Linear map extracting the early (`false`) and late (`true`) clock vectors of `bucket`. -/
def clocks (bucket : mach.Bucket) : Vec mach.Coord →ₗ[ℝ] Coupler.Clocks mach.clock.prog.Coord :=
  LinearMap.pi fun side => Package.project mach.parts (some (bucket, side))

/-- Vector of `mach.scale`-rescaled minimum color-class slacks in `bucket` at `pt`. -/
def minimum (bucket : mach.Bucket) (pt : mach.Point) : Vec mach.client.Coord :=
  mach.scale • mach.paint.minimum bucket (mach.schedPt pt)

/-- Piecewise-affine upper envelope of the floor pieces for `(bucket, side)` at `time`. -/
def floor (bucket : mach.Bucket) (side : Bool) (time : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun piece => mach.slope bucket side piece * time + mach.offset bucket side piece)

/-- Scheduler row chosen by `act` for client coordinate `idx` via `Coloring.picked`. -/
def chosen (act : mach.Action) (idx : mach.client.Coord) : mach.sched.Row :=
  mach.paint.picked act.1 (Action.picks mach act) idx

/-- Every scheduler row `mach.chosen act idx` belongs to `mach.paint.group act.1 idx`. -/
theorem chosen_group (act : mach.Action) (idx : mach.client.Coord) :
    mach.chosen act idx ∈ mach.paint.group act.1 idx := (mach.paint.picked _ _ _).property

/-- Vector of `mach.scale`-rescaled scheduler slacks along the rows chosen by `act` at `pt`. -/
def chosenVec (act : mach.Action) (pt : mach.Point) : Vec mach.client.Coord :=
  fun idx => mach.scale * mach.sched.block.slack (mach.chosen act idx) (mach.schedPt pt)

/-- Linear map evaluating the scheduler row functionals chosen by `act` on a machine vector. -/
def chosenMap (act : mach.Action) : Vec mach.Coord →ₗ[ℝ] Vec mach.client.Coord :=
  LinearMap.pi fun idx => (Package.combined mach.parts).coeff ⟨none, mach.chosen act idx⟩

/-- Spatial linear contribution of side `side`'s clock row in `act` (`0` for the cap `none`). -/
def clockMap (act : mach.Action) (side : Bool) : Vec mach.Coord →ₗ[ℝ] ℝ :=
  ((Action.trip mach act).side side).elim 0 fun row =>
    ((mach.cp.clock side).coeff row).comp (Package.project mach.parts (some (act.1, side)))

/-- Spatial row functional of action `act`, combining weighted clock maps with the scaled
resource functional applied to `chosenMap act`. -/
def normal (act : mach.Action) : Vec mach.Coord →ₗ[ℝ] ℝ :=
  mach.cp.multiplier (Action.trip mach act) false • mach.clockMap act false +
    mach.cp.multiplier (Action.trip mach act) true • mach.clockMap act true +
    mach.scale • (mach.cp.res.coeff (Action.trip mach act).res).comp (mach.chosenMap act)

/-- Time slope of action row `act` induced by the slopes of its chosen scheduler rows. -/
def actSlope (act : mach.Action) :=
  mach.scale *
    mach.cp.res.coeff (Action.trip mach act).res (mach.sched.block.slope ∘ mach.chosen act)

/-- Constant offset of action row `act` combining chosen scheduler offsets with the constant
term `-mach.cp.combined (Action.trip mach act) 0 0`. -/
def actOffset (act : mach.Action) :=
  mach.scale *
    mach.cp.res.coeff (Action.trip mach act).res (mach.sched.block.offset ∘ mach.chosen act) -
    mach.cp.combined (Action.trip mach act) 0 0

/-- Each side's clock contribution `mach.clockMap act side` is coordinatewise monotone. -/
private theorem clockMap_mono (act : mach.Action) (side : Bool) : Monotone
    (mach.clockMap act side) := by
  unfold clockMap
  cases (Action.trip mach act).side side with
  | none => exact monotone_const
  | some row => exact fun _ _ hh => (mach.cp.clock side).monotone row (fun _ => hh _)

/-- `mach.chosenMap act` is coordinatewise monotone. -/
private theorem chosenMap_mono (act : mach.Action) : Monotone (mach.chosenMap act) :=
  fun _ _ hh _ => (Package.combined mach.parts).monotone _ hh

/-- Every action-row spatial functional `mach.normal act` is coordinatewise monotone. -/
theorem normal_mono (act : mach.Action) : Monotone (mach.normal act) := by
  intro first last hh
  have hc := fun side => mul_le_mul_of_nonneg_left (mach.clockMap_mono act side hh)
    (mach.cp.mult_pos (Action.trip mach act) side).le
  exact add_le_add (add_le_add (hc false) (hc true))
    (mul_le_mul_of_nonneg_left (mach.cp.res.monotone _ (mach.chosenMap_mono act hh))
      mach.positive.le)

/-- Every action-row spatial functional evaluates strictly positively on the all-ones vector. -/
theorem normal_pos (act : mach.Action) : 0 < mach.normal act 1 := by
  have hc : ∀ side,
      0 ≤ mach.cp.multiplier (Action.trip mach act) side * mach.clockMap act side 1 := by
    intro side
    refine mul_nonneg (mach.cp.mult_pos _ _).le ?_
    simpa using mach.clockMap_mono act side (show (0 : Vec mach.Coord) ≤ 1 from zero_le_one)
  exact add_pos_of_nonneg_of_pos (add_nonneg (hc false) (hc true))
    (mul_pos mach.positive
      (mach.cp.res.strict_pos _ (fun _ => (Package.combined mach.parts).positive _)))

/-- Blocking system of `mach` combining ordinary scheduler rows, clock floor rows, and action
rows. -/
def block : Blocking mach.Coord mach.Row where
  coeff
    | .inl row => (Package.combined mach.parts).coeff ⟨none, row.val⟩
    | .inr (.inl (bucket, side, _, idx)) => LinearMap.proj ⟨some (bucket, side), idx⟩
    | .inr (.inr act) => mach.normal act
  slope
    | .inl row => mach.sched.block.slope row.val
    | .inr (.inl (bucket, side, piece, _)) => mach.slope bucket side piece
    | .inr (.inr act) => mach.actSlope act
  offset
    | .inl row => mach.sched.block.offset row.val
    | .inr (.inl (bucket, side, piece, _)) => mach.offset bucket side piece
    | .inr (.inr act) => mach.actOffset act
  monotone := by
    rintro (row | ⟨bucket, side, piece, idx⟩ | act)
    · exact (Package.combined mach.parts).monotone _
    · exact fun _ _ hh => hh _
    · exact mach.normal_mono act
  positive := by
    rintro (row | ⟨bucket, side, piece, idx⟩ | act)
    · exact (Package.combined mach.parts).positive _
    · exact zero_lt_one
    · exact mach.normal_pos act
  individual := by
    rintro ⟨_ | ⟨bucket, side⟩, idx⟩
    · obtain ⟨row, weight, hr, hw, he⟩ := mach.paint.ordinary idx
      refine ⟨.inl ⟨row, hr⟩, weight, hw, ?_⟩
      change (mach.sched.block.coeff row).comp _ = _
      rw [he]
      rfl
    · exact ⟨.inr (.inl (bucket, side, Classical.arbitrary _, idx)), 1, one_pos,
      (one_smul _ _).symm⟩

/-- Splits the coupler envelope intercept at `mach.clocks act.1 vec` into `mach.clockMap` plus
the zero-state intercept. -/
private theorem intercept_eq (act : mach.Action) (side : Bool) (vec : Vec mach.Coord) :
    mach.cp.intercept (Action.trip mach act) (mach.clocks act.1 vec) side =
      mach.clockMap act side vec + mach.cp.intercept (Action.trip mach act) 0 side := by
  unfold Coupler.intercept Coupler.upper Tuned.upper clockMap
  dsimp only
  cases (Action.trip mach act).side side with
  | none => simp
  | some row => simp [clocks, sub_eq_add_neg]

/-- Expresses `mach.chosenVec act pt` linearly in terms of `mach.chosenMap act pt.2` and the
chosen scheduler slopes and offsets. -/
private theorem chosen_eq (act : mach.Action) (pt : mach.Point) :
    mach.chosenVec act pt = mach.scale • (mach.chosenMap act pt.2 -
      (pt.1 • (mach.sched.block.slope ∘ mach.chosen act) +
        mach.sched.block.offset ∘ mach.chosen act)) := by
  funext idx
  change mach.scale * (_ - (_ * pt.1 + _)) = mach.scale * (_ - (pt.1 * _ + _))
  rw [mul_comm _ pt.1]
  rfl

/-- The spacetime slack of action row `act` in `mach.block` equals `mach.cp.combined` evaluated
on the bucket's clocks and `mach.chosenVec act pt`. -/
theorem slack_eq (act : mach.Action) (pt : mach.Point) :
    mach.block.slack (.inr (.inr act)) pt =
      mach.cp.combined (Action.trip mach act) (mach.clocks act.1 pt.2) (mach.chosenVec act pt) := by
  change mach.normal act pt.2 - (mach.actSlope act * pt.1 + mach.actOffset act) = _
  unfold normal actSlope actOffset Coupler.combined
  rw [intercept_eq, intercept_eq, chosen_eq]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_add,
    map_sub, map_smul, map_zero, smul_eq_mul]
  ring

end Machine
end Cslib.Polyhedra.Hirsch
