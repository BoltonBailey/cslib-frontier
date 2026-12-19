/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Machine

/-!
# Machine action tightness, selected rows, and slack control

Defines the per-bucket clock reading (`Machine.reading`), decoded resource and clock spacetime
images (`Machine.resource`, `Machine.clockImage`), tight actions and active buckets
(`Machine.Tight`, `Machine.Active`), and the set of selected scheduler rows (`Machine.selected`).
Shows that feasible machine points yield feasible resource points (`Machine.feasible_resource`),
characterizes tight actions via active coupler triples and minimum-attaining picks
(`Machine.of_tight`, `Machine.tight_of_active`), links active buckets to touched buckets
(`Machine.active_iff`), and establishes uniform scheduler slack control (`Machine.controlled`) from
floor and coupler slack bounds.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Machine.reading`, `Cslib.Polyhedra.Hirsch.Machine.resource`,
  `Cslib.Polyhedra.Hirsch.Machine.clockImage`: implicit clock time and decoded resource/clock
  spacetime points associated with a bucket at `pt`.
* `Cslib.Polyhedra.Hirsch.Machine.Tight`, `Cslib.Polyhedra.Hirsch.Machine.Active`: predicates that
  an action row is active at `pt` and that some action in `bucket` is tight at `pt`.
* `Cslib.Polyhedra.Hirsch.Machine.selected`: scheduler rows that are either tight ordinary rows or
  chosen by some tight action on the support of its resource row.
* `Cslib.Polyhedra.Hirsch.Machine.Controlled`, `Cslib.Polyhedra.Hirsch.Machine.Floors`: uniform
  `tol`-slack control on scheduler rows over `t ∈ [0, 1]` and `[1, cp.cap]` floor bounds.

## Main results

* `Cslib.Polyhedra.Hirsch.Machine.continuous_reading`: continuity of `mach.reading bucket` in `pt`.
* `Cslib.Polyhedra.Hirsch.Machine.feasible_resource`, `Cslib.Polyhedra.Hirsch.Machine.floor_le`:
  feasibility of `mach.resource bucket pt` and coordinatewise clock lower bounds by `mach.floor`.
* `Cslib.Polyhedra.Hirsch.Machine.of_tight`, `Cslib.Polyhedra.Hirsch.Machine.tight_of_active`:
  equivalence between tight actions and active coupler triples attaining the minimum slacks on the
  resource row's support.
* `Cslib.Polyhedra.Hirsch.Machine.resource_selected`, `Cslib.Polyhedra.Hirsch.Machine.active_iff`:
  active resource row supports are represented in `mach.selected pt`, and a bucket is `Active` iff
  it is touched by `mach.selected pt`.
* `Cslib.Polyhedra.Hirsch.Machine.controlled`: derives `mach.Controlled tol` when `mach.Floors`
  holds and `bound < mach.scale * tol` for a coupler slack bound `bound`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Actions` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch.Machine

variable (mach : Machine) (pt : mach.Point)

/-- Implicit coupler clock time for `bucket` at machine spacetime point `pt`. -/
def reading (bucket : mach.Bucket) (pt : mach.Point) := mach.cp.time (mach.clocks bucket pt.2)

/-- Decoded spacetime point in the coupler's resource system for `bucket` using minimum slacks. -/
def resource (bucket : mach.Bucket) (pt : mach.Point) :=
  mach.cp.resPt (mach.clocks bucket pt.2) (mach.minimum bucket pt)

/-- Decoded spacetime point in side `side`'s clock system for `bucket` at `pt`. -/
def clockImage (bucket : mach.Bucket) (side : Bool) (pt : mach.Point) :=
  mach.cp.clockPt (mach.clocks bucket pt.2) side

/-- Predicate that action row `act` is active in `mach.block.system` at `pt`. -/
def Tight (act : mach.Action) := Sum.inr (.inr act) ∈ mach.block.system.active pt

/-- Predicate that some action row belonging to `bucket` is tight at `pt`. -/
def Active (bucket : mach.Bucket) := ∃ act, mach.Tight pt act ∧ act.1 = bucket

/-- Scheduler rows at `pt` that are either tight ordinary rows or chosen by a tight action on
the support of its resource row. -/
def selected : Set mach.sched.Row :=
  {row | (mach.paint.color row = none ∧ mach.sched.block.slack row (mach.schedPt pt) = 0) ∨
    ∃ act, mach.Tight pt act ∧
      ∃ idx ∈ mach.cp.res.support (Action.trip mach act).res, mach.chosen act idx = row}

/-- The bucket clock reading `mach.reading bucket` is a continuous function of `pt`. -/
theorem continuous_reading (bucket : mach.Bucket) : Continuous (mach.reading bucket) :=
  mach.cp.continuous_time.comp
    ((mach.clocks bucket).continuous_of_finiteDimensional.comp continuous_snd)

/-- For every action `act`, the minimum-slack vector is coordinatewise at most `chosenVec`. -/
private theorem min_le_chosen (act : mach.Action) : mach.minimum act.1 pt ≤ mach.chosenVec act pt :=
  fun idx => mul_le_mul_of_nonneg_left (mach.paint.minimum_le _ _ (mach.chosen_group act idx))
    mach.positive.le

/-- An action `act` is tight at `pt` iff its coupler `combined` value vanishes on `chosenVec`. -/
private theorem tight_iff (act : mach.Action) :
    mach.Tight pt act ↔
      mach.cp.combined (Action.trip mach act) (mach.clocks act.1 pt.2) (mach.chosenVec act pt) =
        0 := by
  rw [Tight, Blocking.tight, slack_eq]

/-- For any bucket and triple `tr`, some `pick` makes the action row slack equal `cp.combined`
at the minimum-slack vector `mach.minimum bucket pt`. -/
private theorem minimizing_action (bucket : mach.Bucket) (tr : mach.Trip) :
    ∃ pick : mach.Picks bucket tr,
      mach.block.slack (.inr (.inr ⟨bucket, tr, pick⟩)) pt =
        mach.cp.combined tr (mach.clocks bucket pt.2) (mach.minimum bucket pt) := by
  obtain ⟨pick, hp⟩ := mach.paint.minimizing bucket (mach.cp.res.support tr.res) (mach.schedPt pt)
  refine ⟨pick, ?_⟩
  rw [slack_eq]
  unfold Coupler.combined
  have hh : mach.cp.res.coeff tr.res (mach.chosenVec ⟨bucket, tr, pick⟩ pt) =
      mach.cp.res.coeff tr.res (mach.minimum bucket pt) := by
    apply mach.cp.res.local_eq
    intro idx hi
    exact congrArg (mach.scale * ·) (hp idx hi)
  dsimp only [Action.trip]
  rw [hh]

variable {pt}

/-- At any feasible machine point `pt`, `mach.resource bucket pt` is feasible in `mach.cp.res`. -/
theorem feasible_resource (hp : pt ∈ mach.block.system.body) (bucket : mach.Bucket) :
    mach.resource bucket pt ∈ mach.cp.res.system.body := by
  apply mach.cp.feasible_of_combined
  intro tr
  obtain ⟨pick, he⟩ := mach.minimizing_action pt bucket tr
  rw [← he]
  exact (mach.block.feasible pt).mp hp _

/-- At any feasible machine point `pt`, every clock coordinate of `(bucket, side)` is at least
`mach.floor bucket side pt.1`. -/
theorem floor_le (hp : pt ∈ mach.block.system.body) (bucket : mach.Bucket) (side : Bool)
    (idx : mach.clock.prog.Coord) :
    mach.floor bucket side pt.1 ≤ mach.clocks bucket pt.2 side idx := by
  obtain ⟨piece, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun piece => mach.slope bucket side piece * pt.1 + mach.offset bucket side piece)
  unfold floor
  rw [he]
  exact (mach.block.mem_slice pt).mpr hp (.inr (.inl (bucket, side, piece, idx)))

/-- A tight action at a feasible machine point forces its coupler triple to be `Active` at
`mach.minimum` and its chosen slacks to attain `mach.minimum` on the resource row's support. -/
theorem of_tight (hp : pt ∈ mach.block.system.body) {act : mach.Action} (ht : mach.Tight pt act) :
    mach.cp.Active (Action.trip mach act) (mach.clocks act.1 pt.2) (mach.minimum act.1 pt) ∧
      EqOn (mach.minimum act.1 pt) (mach.chosenVec act pt)
        (mach.cp.res.support (Action.trip mach act).res) := by
  have hf := mach.feasible_resource hp act.1
  have hh := mach.cp.nonneg (Action.trip mach act) hf
  have hz := (mach.tight_iff pt act).mp ht
  have hm := mach.min_le_chosen pt act
  have hle := mach.cp.res.monotone (Action.trip mach act).res hm
  have he : mach.cp.res.coeff (Action.trip mach act).res (mach.minimum act.1 pt) =
      mach.cp.res.coeff (Action.trip mach act).res (mach.chosenVec act pt) := by
    unfold Coupler.combined at hh hz
    linarith
  refine ⟨(mach.cp.zero_iff _ hf).mp ?_, mach.cp.res.eqOn_of_coeff_eq _ hm he⟩
  unfold Coupler.combined
  rw [he]
  exact hz

/-- Any `Active` coupler triple at `(clocks, minimum)` lifts to a `Tight` action via a
slack-minimizing pick. -/
theorem tight_of_active (hp : pt ∈ mach.block.system.body) {bucket : mach.Bucket} {tr : mach.Trip}
    (ha : mach.cp.Active tr (mach.clocks bucket pt.2) (mach.minimum bucket pt)) :
    ∃ pick, mach.Tight pt ⟨bucket, tr, pick⟩ := by
  obtain ⟨pick, he⟩ := mach.minimizing_action pt bucket tr
  exact ⟨pick,
    (mach.block.tight _ _).mpr
      (he.trans ((mach.cp.zero_iff _ (mach.feasible_resource hp _)).mpr ha))⟩

/-- The coordinate support of every active resource row at `mach.resource bucket pt` is
represented in `bucket` by `mach.selected pt`. -/
theorem resource_selected (hp : pt ∈ mach.block.system.body) {bucket : mach.Bucket} {row}
    (hr : row ∈ mach.cp.res.system.active (mach.resource bucket pt)) :
    mach.cp.res.support row ⊆ mach.paint.represented bucket (mach.selected pt) := by
  obtain ⟨tr, ha, rfl⟩ := mach.cp.active_of_resource hr
  obtain ⟨pick, ht⟩ := mach.tight_of_active hp ha
  intro idx hi
  exact ⟨_, Or.inr ⟨_, ht, idx, hi, rfl⟩, mach.chosen_group ⟨bucket, tr, pick⟩ idx⟩

/-- A bucket is `Active` at `pt` iff it belongs to `mach.paint.touched (mach.selected pt)`. -/
theorem active_iff {bucket : mach.Bucket} :
    mach.Active pt bucket ↔ bucket ∈ mach.paint.touched (mach.selected pt) := by
  constructor
  · rintro ⟨act, ht, rfl⟩
    obtain ⟨idx, hi⟩ := mach.cp.res.support_nonempty (Action.trip mach act).res
    exact ⟨idx, _, Or.inr ⟨act, ht, idx, hi, rfl⟩, mach.chosen_group act idx⟩
  · rintro ⟨idx, row, (⟨hn, _⟩ | ⟨act, ht, coord, _, rfl⟩), hr⟩
    · simp [Coloring.group, hn] at hr
    · exact ⟨act, ht,
      congrArg Prod.fst (Option.some.inj ((mach.chosen_group act coord).symm.trans hr))⟩

/-- Uniform scheduler slack control over `pt.1 ∈ [0, 1]`: every scheduler row has slack
`> -tol` and every row in `mach.selected pt` has slack `< tol`. -/
def Controlled (tol : ℝ) : Prop :=
  ∀ pt ∈ mach.block.system.body, pt.1 ∈ Icc (0 : ℝ) 1 →
    (∀ row, -tol < mach.sched.block.slack row (mach.schedPt pt)) ∧
      ∀ row ∈ mach.selected pt, mach.sched.block.slack row (mach.schedPt pt) < tol

/-- All clock floor envelopes lie inside `[1, mach.cp.cap]` throughout `time ∈ [0, 1]`. -/
def Floors : Prop := ∀ bucket side time, time ∈ Icc (0 : ℝ) 1 →
  mach.floor bucket side time ∈ Icc 1 mach.cp.cap

/-- Derives `mach.Controlled tol` from `mach.Floors` and a coupler resource-slack bound `bound`
satisfying `bound < mach.scale * tol`. -/
theorem controlled {bound tol : ℝ} (ht : 0 < tol) (hs : bound < mach.scale * tol)
    (hf : mach.Floors)
    (hb : ∀ vec slacks, (∀ side idx, 1 ≤ vec side idx) →
      mach.cp.resPt vec slacks ∈ mach.cp.res.system.body →
      (∀ idx, -bound ≤ slacks idx) ∧ ∀ row ∈ mach.cp.res.system.active (mach.cp.resPt vec slacks),
        ∀ idx ∈ mach.cp.res.support row, slacks idx ≤ bound) : mach.Controlled tol := by
  intro pt hp hx
  have hh := fun bucket => hb _ _ (fun side idx =>
    (hf bucket side _ hx).1.trans (mach.floor_le hp bucket side idx))
      (mach.feasible_resource hp bucket)
  constructor
  · intro row
    cases he : mach.paint.color row with
    | none =>
      exact (neg_neg_of_pos ht).trans_le ((mach.block.feasible pt).mp hp (.inl ⟨row, he⟩))
    | some pair =>
      obtain ⟨bucket, idx⟩ := pair
      have hmin := (hh bucket).1 idx
      change -bound ≤ mach.scale * mach.paint.minimum bucket (mach.schedPt pt) idx at hmin
      apply lt_of_lt_of_le _ (mach.paint.minimum_le bucket _ he)
      apply lt_of_mul_lt_mul_left _ mach.positive.le
      linarith
  · rintro row (⟨_, he⟩ | ⟨act, ha, idx, hi, rfl⟩)
    · rwa [he]
    · obtain ⟨ha', he⟩ := mach.of_tight hp ha
      have hu := ((hh act.1).2 _ ha'.2 idx hi).trans_lt hs
      rw [he hi] at hu
      exact lt_of_mul_lt_mul_left hu mach.positive.le

end Cslib.Polyhedra.Hirsch.Machine
