/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.ResourceTransfer

/-!
# Admissibility transfer to machine clocks and phase-driven freeness

Defines when a clock slot `(bucket, side)` sits strictly above its floor envelope (`Machine.Free`)
and introduces the target phase difference `Machine.phaseValue` between the early and late floors.
Proves the clock transfer theorem (`Machine.clock_transfer`) showing that any free clock slot at an
admissible machine point forces the bucket to be `Active` and transfers admissibility to
`mach.cp.clock side`, then deduces that inactive buckets track `phaseValue` within `1 / 16`
(`Machine.inactive_reading`) and that mid-band readings force freeness (`Machine.free_of_phase`).

## Main definitions

* `Cslib.Polyhedra.Hirsch.Machine.Free`: predicate that every clock coordinate of `(bucket, side)`
  strictly exceeds `mach.floor bucket side pt.1`.
* `Cslib.Polyhedra.Hirsch.Machine.phaseValue`: difference between the early (`false`) and late
  (`true`) floor envelopes of `bucket` at `time`.

## Main results

* `Cslib.Polyhedra.Hirsch.Machine.clock_transfer`: if `mach.clock.prog.Large limit`,
  `pt ∈ mach.region limit`, and `mach.Free pt bucket side`, then `mach.Active pt bucket` and
  `mach.clockImage bucket side pt` is admissible in `mach.cp.clock side`.
* `Cslib.Polyhedra.Hirsch.Machine.time_bound`: under `mach.Floors`, `|mach.reading bucket pt|` is
  bounded by `mach.cp.cap` for `pt.1 ∈ [0, 1]`.
* `Cslib.Polyhedra.Hirsch.Machine.inactive_reading`: when `bucket` is inactive at an admissible
  point in `[0, 1]`, `mach.reading bucket pt` stays within `1 / 16` of `mach.phaseValue`.
* `Cslib.Polyhedra.Hirsch.Machine.free_of_phase`: a clock reading in `[1 / 4, 3 / 4]` when
  `phaseValue` is `0` (`side = false`) or `1` (`side = true`) forces `mach.Free pt bucket side`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.ClockTransfer` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set Module

namespace Cslib.Polyhedra.Hirsch.Machine

variable (mach : Machine) {pt : mach.Point} {bucket : mach.Bucket} {side : Bool} {limit : ℕ}

/-- Predicate that every clock coordinate of `(bucket, side)` at `pt` lies strictly above its
piecewise-affine floor `mach.floor bucket side pt.1`. -/
def Free (pt : mach.Point) (bucket : mach.Bucket) (side : Bool) : Prop :=
  ∀ idx, mach.floor bucket side pt.1 < mach.clocks bucket pt.2 side idx

/-- When `(bucket, side)` is `Free`, embedding any direction `dir` (orthogonal to active clock
rows whenever `bucket` is active) into slot `some (bucket, side)` annihilates all active machine
rows. -/
private theorem clock_variation (hp : pt ∈ mach.block.system.body) (free : mach.Free pt bucket side)
    {dir : Vec mach.clock.prog.Coord}
    (hd : mach.Active pt bucket → dir ∈ ((mach.cp.clock side).slice 0).directions
      ((mach.cp.clock side).system.active (mach.clockImage bucket side pt))) :
    mach.embed (some (bucket, side)) dir ∈ (mach.block.slice 0).directions
      (mach.block.system.active pt) := by
  apply (InequalitySystem.mem_directions _).mpr
  rintro (row | ⟨other, tag, piece, idx⟩ | act) hr
  · change mach.sched.block.coeff row.val (mach.proj none (mach.embed (some (bucket, side)) dir)) =
    0
    rw [show mach.proj none (mach.embed (some (bucket, side)) dir) = 0 from
      Package.project_embed_ne _ (by simp) _, map_zero]
  · have hn : some (other, tag) ≠ some (bucket, side) := by
      intro he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      have hz := (mach.block.tight pt _).mp hr
      change mach.clocks other pt.2 tag idx - (mach.slope other tag piece * pt.1 +
        mach.offset other tag piece) = 0 at hz
      exact (free idx).not_ge ((sub_eq_zero.mp hz).le.trans
        (Finset.le_sup' (fun pos => mach.slope other tag pos * pt.1 + mach.offset other tag pos)
          (Finset.mem_univ piece)))
    exact congrFun (Package.project_embed_ne mach.parts hn dir) idx
  · change mach.normal act (mach.embed (some (bucket, side)) dir) = 0
    rw [normal_clock]
    split
    · rename_i he
      cases hh : (Action.trip mach act).side side with
      | none => simp
      | some row =>
        have ha := (mach.of_tight hp hr).1.1 side
        rw [hh, he, mach.cp.clock_tight] at ha
        have hz := (InequalitySystem.mem_directions _).mp (hd ⟨act, hr, he⟩) row ha
        exact mul_eq_zero_of_right _ hz
    · rfl

/-- At an admissible point `pt ∈ mach.region limit` with `mach.clock.prog.Large limit`, a free
clock slot `(bucket, side)` forces `mach.Active pt bucket` and places
`mach.clockImage bucket side pt` in `(mach.cp.clock side).admissible`. -/
theorem clock_transfer (large : mach.clock.prog.Large limit) (hp : pt ∈ mach.region limit)
    (free : mach.Free pt bucket side) :
    mach.Active pt bucket ∧ mach.clockImage bucket side pt ∈
      (mach.cp.clock side).admissible mach.clock.prog.viable limit := by
  obtain ⟨hf, usable, hv, hs, _, hd⟩ := hp
  let slot := some (bucket, side)
  let part := mach.insertCoord slot ⁻¹' usable
  let big := mach.block.nullspace (mach.block.system.active pt) usable
  have hact : mach.Active pt bucket := by
    by_contra hn
    have hh : finrank ℝ (supported part) ≤ finrank ℝ big :=
      mach.dim_embed (slot := slot) (fun dir hdir =>
        ⟨mach.embed_supported hdir, mach.clock_variation hf free (fun ha => (hn ha).elim)⟩)
    rw [finrank_supported] at hh
    exact (large part (hv slot)).not_ge (hh.trans hd)
  refine ⟨hact, (mach.cp.clockTune side).image_feasible _ _, part, hv slot, ?_, inferInstance, ?_⟩
  · intro row hr idx hi
    obtain ⟨act, ht, he⟩ := hact
    have ha := (mach.of_tight hf ht).1
    subst bucket
    obtain ⟨tr, htr, hside⟩ := mach.cp.active_of_clock ⟨(Action.trip mach act), ha⟩ hr
    obtain ⟨pick, ht'⟩ := mach.tight_of_active hf htr
    exact hs _ ht' ((mach.support_clock _ _ _ _).mpr ⟨rfl, row, hside, hi⟩)
  · apply le_trans _ hd
    exact mach.dim_embed (slot := slot) (fun dir hdir =>
      ⟨mach.embed_supported hdir.1, mach.clock_variation hf free (fun _ => hdir.2)⟩)

/-- Under `mach.Floors`, every feasible point with `pt.1 ∈ [0, 1]` has
`|mach.reading bucket pt| ≤ mach.cp.cap`. -/
theorem time_bound (floors : mach.Floors) (hp : pt ∈ mach.block.system.body)
    (hx : pt.1 ∈ Icc (0 : ℝ) 1) (bucket : mach.Bucket) : |mach.reading bucket pt| ≤ mach.cp.cap :=
  mach.cp.time_bound (fun side idx => (floors bucket side _ hx).1.trans (mach.floor_le hp _ _ idx))

/-- Under `mach.Floors`, the side-`side` coupler reading is at least
`mach.floor bucket side pt.1 - 1 / 32`. -/
private theorem lower (floors : mach.Floors) (hp : pt ∈ mach.block.system.body)
    (hx : pt.1 ∈ Icc (0 : ℝ) 1) (bucket : mach.Bucket) (side : Bool) :
    mach.floor bucket side pt.1 - 1 / 32 ≤ mach.cp.read (mach.clocks bucket pt.2) side :=
  (mach.cp.clockTune side).lower (mach.time_bound floors hp hx bucket)
    (mach.floor_le hp bucket side) (floors bucket side _ hx).2

/-- Under `mach.Floors`, if `(bucket, side)` is not `Free`, then its coupler reading is at most
`mach.floor bucket side pt.1 + 1 / 32`. -/
private theorem upper (floors : mach.Floors) (hp : pt ∈ mach.block.system.body)
    (hx : pt.1 ∈ Icc (0 : ℝ) 1) (hn : ¬mach.Free pt bucket side) :
    mach.cp.read (mach.clocks bucket pt.2) side ≤ mach.floor bucket side pt.1 + 1 / 32 := by
  unfold Free at hn
  push Not at hn
  obtain ⟨idx, hh⟩ := hn
  exact (mach.cp.clockTune side).upper_of_attained (mach.time_bound floors hp hx bucket)
    ⟨idx, le_antisymm hh (mach.floor_le hp _ _ _)⟩

/-- Target phase difference `mach.floor bucket false time - mach.floor bucket true time` between
the early and late clock floors of `bucket`. -/
def phaseValue (bucket : mach.Bucket) (time : ℝ) :=
  mach.floor bucket false time - mach.floor bucket true time

/-- If `bucket` is not `Active` at an admissible point in `[0, 1]`, neither clock slot can be
`Free`, forcing `mach.reading bucket pt` to lie within `1 / 16` of `mach.phaseValue bucket pt.1`. -/
theorem inactive_reading (floors : mach.Floors) (large : mach.clock.prog.Large limit)
    (hp : pt ∈ mach.region limit) (hx : pt.1 ∈ Icc (0 : ℝ) 1) (hn : ¬mach.Active pt bucket) :
    |mach.reading bucket pt - mach.phaseValue bucket pt.1| ≤ 1 / 16 := by
  have hl := mach.lower floors hp.1 hx bucket
  have hu := fun side => mach.upper floors hp.1 hx
    (show ¬mach.Free pt bucket side from fun hh => hn (mach.clock_transfer large hp hh).1)
  rw [reading, mach.cp.time_eq, phaseValue, abs_le]
  constructor <;> linarith [hl true, hl false, hu true, hu false]

/-- At a feasible point in `[0, 1]` under `mach.Floors`, a reading in `[1 / 4, 3 / 4]` together
with `phaseValue = 0` (`side = false`) or `1` (`side = true`) forces `mach.Free pt bucket side`. -/
theorem free_of_phase (floors : mach.Floors) (hp : pt ∈ mach.block.system.body)
    (hx : pt.1 ∈ Icc (0 : ℝ) 1) (hr : mach.reading bucket pt ∈ Icc (1 / 4) (3 / 4))
    (he : mach.phaseValue bucket pt.1 = if side then 1 else 0) : mach.Free pt bucket side := by
  by_contra hn
  have hl := mach.lower floors hp hx bucket (!side)
  have hu := mach.upper floors hp hx hn
  rw [reading, mach.cp.time_eq] at hr
  cases side <;> simp [phaseValue] at he hl <;> linarith [hr.1, hr.2]

end Cslib.Polyhedra.Hirsch.Machine
