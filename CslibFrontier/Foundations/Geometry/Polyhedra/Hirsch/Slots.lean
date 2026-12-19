/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Actions

/-!
# Slot embeddings, action-row evaluations, and support decomposition

Provides coordinate insertion (`Machine.insertCoord`), slot projections (`Machine.proj`), and
injective slot embeddings (`Machine.embed`) for a `Cslib.Polyhedra.Hirsch.Machine`. Computes how
action-row functionals evaluate on scheduler-slot and clock-slot embedded vectors
(`Machine.normal_sched`, `Machine.normal_clock`), characterizes the scheduler and clock coordinate
supports of each action row (`Machine.support_sched`, `Machine.support_clock`), and proves that
selected scheduler rows are retained by the scheduler preimage of any active-support superset
(`Machine.selected_retained`).

## Main definitions

* `Cslib.Polyhedra.Hirsch.Machine.insertCoord`: embeds a coordinate of slot `slot` into
  `mach.Coord`.
* `Cslib.Polyhedra.Hirsch.Machine.proj`, `Cslib.Polyhedra.Hirsch.Machine.embed`: linear projection
  onto and zero-padded embedding from a single slot of `mach.parts`.

## Main results

* `Cslib.Polyhedra.Hirsch.Machine.embed_inj`, `Cslib.Polyhedra.Hirsch.Machine.embed_supported`,
  `Cslib.Polyhedra.Hirsch.Machine.dim_embed`: injectivity, support preservation, and subspace
  dimension monotonicity of slot embeddings.
* `Cslib.Polyhedra.Hirsch.Machine.normal_sched`, `Cslib.Polyhedra.Hirsch.Machine.normal_clock`:
  evaluation formulas for `mach.normal act` on vectors embedded in the scheduler slot or a clock
  slot.
* `Cslib.Polyhedra.Hirsch.Machine.support_sched`, `Cslib.Polyhedra.Hirsch.Machine.support_clock`:
  characterizations of the scheduler-slot and clock-slot coordinates in an action row's support.
* `Cslib.Polyhedra.Hirsch.Machine.selected_retained`: any coordinate superset `usable` covering the
  active rows at `pt` retains every scheduler row in `mach.selected pt`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Slots` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set Module

namespace Cslib.Polyhedra.Hirsch.Machine

variable (mach : Machine)

/-- Pairs a slot index `slot` with a coordinate `idx` of `mach.parts slot` in `mach.Coord`. -/
def insertCoord (slot : mach.Slot) (idx : (mach.parts slot).prog.Coord) : mach.Coord := ⟨slot, idx⟩

/-- Linear projection of a machine spatial vector onto `slot`. -/
abbrev proj (slot : mach.Slot) := Package.project mach.parts slot
/-- Linear zero-padded embedding of a spatial vector from `slot` into `Vec mach.Coord`. -/
abbrev embed (slot : mach.Slot) := Package.embed mach.parts slot

/-- Embedding a single slot into `Vec mach.Coord` is injective. -/
theorem embed_inj (slot : mach.Slot) : Function.Injective (mach.embed slot) :=
  Function.LeftInverse.injective (Package.project_embed mach.parts slot)

/-- Embedding a vector supported on `insertCoord slot ⁻¹' usable` lands in `supported usable`. -/
theorem embed_supported {usable : Set mach.Coord} {slot : mach.Slot} {dir}
    (hd : dir ∈ supported (mach.insertCoord slot ⁻¹' usable)) :
    mach.embed slot dir ∈ supported usable := by
  rintro ⟨other, idx⟩ hn
  change Package.project mach.parts other (Package.embed mach.parts slot dir) idx = 0
  by_cases he : other = slot
  · subst other
    rw [Package.project_embed]
    exact hd idx hn
  · rw [Package.project_embed_ne _ he]
    rfl

/-- If `mach.embed slot` maps subspace `small` into `big`, then
`finrank ℝ small ≤ finrank ℝ big`. -/
theorem dim_embed {slot : mach.Slot} {small : Submodule ℝ (Vec (mach.parts slot).prog.Coord)}
    {big : Submodule ℝ (Vec mach.Coord)} (hh : ∀ dir ∈ small, mach.embed slot dir ∈ big) :
    finrank ℝ small ≤ finrank ℝ big := by
  apply LinearMap.finrank_le_finrank_of_injective (f := (mach.embed slot).restrict hh)
  exact fun _ _ he => Subtype.ext (mach.embed_inj slot (congrArg Subtype.val he))

/-- Evaluates `mach.clockMap act side dir` by projecting `dir` onto slot `some (act.1, side)`. -/
private theorem clockMap_eq (act : mach.Action) (side : Bool) (dir : Vec mach.Coord) :
    mach.clockMap act side dir = ((Action.trip mach act).side side).elim 0
      (fun row => (mach.cp.clock side).coeff row (mach.proj (some (act.1, side)) dir)) := by
  unfold clockMap
  cases (Action.trip mach act).side side <;> rfl

/-- `mach.clockMap act side` vanishes on vectors embedded into any slot other than
`some (act.1, side)`. -/
private theorem clockMap_other (act : mach.Action) (side : Bool) {slot} (hn : some
    (act.1, side) ≠ slot)
    (dir : Vec (mach.parts slot).prog.Coord) : mach.clockMap act side (mach.embed slot dir) = 0 :=
      by
  rw [clockMap_eq,
    show mach.proj _ (mach.embed slot dir) = 0 from Package.project_embed_ne _ hn dir]
  cases (Action.trip mach act).side side <;> simp

/-- Evaluates `mach.chosenMap act dir` coordinatewise via the scheduler projection `proj none`. -/
private theorem chosenMap_eq (act : mach.Action) (dir : Vec mach.Coord) :
    mach.chosenMap act dir = fun idx =>
      mach.sched.block.coeff (mach.chosen act idx) (mach.proj none dir) := rfl

/-- Evaluates `mach.normal act` on a vector embedded into the scheduler slot `none`. -/
theorem normal_sched (act : mach.Action) (dir : Vec mach.sched.prog.Coord) :
    mach.normal act (mach.embed none dir) = mach.scale *
      mach.cp.res.coeff (Action.trip mach act).res
      (fun idx => mach.sched.block.coeff (mach.chosen act idx) dir) := by
  have hz := fun side => mach.clockMap_other act side (slot := none) (by simp) dir
  have he : mach.proj none (mach.embed none dir) = dir := Package.project_embed _ _ _
  simp [normal, hz, chosenMap_eq, he]

/-- Evaluates `mach.normal act` on a vector embedded into clock slot `some (bucket, side)`,
yielding `0` when `act.1 ≠ bucket`. -/
theorem normal_clock (act : mach.Action) (bucket : mach.Bucket) (side : Bool)
    (dir : Vec mach.clock.prog.Coord) :
    mach.normal act (mach.embed (some (bucket, side)) dir) =
      if act.1 = bucket then mach.cp.multiplier (Action.trip mach act) side *
        ((Action.trip mach act).side side).elim 0
          (fun row => (mach.cp.clock side).coeff row dir) else 0 := by
  let slot := some (bucket, side)
  have hn : mach.proj none (mach.embed slot dir) = 0 :=
    Package.project_embed_ne _ (by simp [slot]) _
  have hz : mach.chosenMap act (mach.embed slot dir) = 0 := by
    rw [chosenMap_eq, hn]
    ext
    simp
  have he := mach.clockMap_other act (!side) (slot := slot) (by cases side <;> simp [slot]) dir
  have hh : mach.normal act (mach.embed slot dir) =
      mach.cp.multiplier (Action.trip mach act) side *
        mach.clockMap act side (mach.embed slot dir) := by
    cases side <;> simp_all [normal]
  rw [hh]
  split
  · rename_i h
    subst bucket
    rw [clockMap_eq,
      show mach.proj slot (mach.embed slot dir) = dir from Package.project_embed _ _ _]
  · rename_i h
    rw [mach.clockMap_other act side (slot := slot) (by simp [slot, h]), mul_zero]

/-- Standard basis vector `Pi.single idx 1` in `Vec Index`. -/
private def single {Index : Type*} (idx : Index) : Vec Index :=
  open Classical in
  Pi.single idx 1

/-- Embedding a slot basis vector `single idx` produces `single (mach.insertCoord slot idx)`. -/
private theorem embed_single (slot : mach.Slot) (idx : (mach.parts slot).prog.Coord) :
    mach.embed slot (single idx) = single (mach.insertCoord slot idx) := by
  classical
  ext ⟨other, coord⟩
  change Package.project mach.parts other (Package.embed mach.parts slot (single idx)) coord = _
  by_cases he : other = slot
  · subst other
    rw [Package.project_embed]
    simp [single, insertCoord, Pi.single_apply]
  · rw [Package.project_embed_ne _ he]
    simp [single, insertCoord, he]

/-- A scheduler coordinate belongs to the support of action row `act` iff it belongs to the
support of `mach.chosen act coord` for some `coord` in the support of the action's resource row. -/
theorem support_sched (act : mach.Action) (idx : mach.sched.prog.Coord) :
    mach.insertCoord none idx ∈ mach.block.support (.inr (.inr act)) ↔
      ∃ coord ∈ mach.cp.res.support (Action.trip mach act).res,
        idx ∈ mach.sched.block.support (mach.chosen act coord) := by
  change mach.normal act (single (mach.insertCoord none idx)) ≠ 0 ↔ _
  rw [← embed_single, normal_sched, mul_ne_zero_iff_left mach.positive.ne']
  let vec := fun coord => mach.sched.block.weight (mach.chosen act coord) idx
  change mach.cp.res.coeff (Action.trip mach act).res vec ≠ 0 ↔ _
  constructor
  · intro he
    by_contra! hn
    apply he
    rw [← map_zero (mach.cp.res.coeff _)]
    exact mach.cp.res.local_eq _ (fun coord hc => not_ne_iff.mp (hn coord hc))
  · rintro ⟨coord, hc, hi⟩ he
    have hn : 0 ≤ vec := fun coord => mach.sched.block.weight_nonneg _ _
    have hz := mach.cp.res.eqOn_of_coeff_eq _ hn ((map_zero _).trans he.symm) hc
    exact hi hz.symm

/-- A clock coordinate at `(bucket, side)` belongs to the support of action row `act` iff
`act.1 = bucket` and the coordinate lies in the support of the action's clock row on `side`. -/
theorem support_clock (act : mach.Action) (bucket : mach.Bucket) (side : Bool)
    (idx : mach.clock.prog.Coord) :
    mach.insertCoord (some (bucket, side)) idx ∈ mach.block.support (.inr (.inr act)) ↔
      act.1 = bucket ∧
        ∃ row, (Action.trip mach act).side side = some row ∧
          idx ∈ (mach.cp.clock side).support row := by
  change mach.normal act (single (mach.insertCoord (some (bucket, side)) idx)) ≠ 0 ↔ _
  rw [← embed_single, normal_clock]
  by_cases he : act.1 = bucket
  · cases (Action.trip mach act).side side <;>
      simp [he, Blocking.support, single, (mach.cp.mult_pos _ _).ne']
  · simp [he]

/-- If `usable` contains the support of every active machine row at `pt`, then every row in
`mach.selected pt` is retained by `mach.insertCoord none ⁻¹' usable`. -/
theorem selected_retained {pt : mach.Point} {usable : Set mach.Coord}
    (hs : ∀ row ∈ mach.block.system.active pt, mach.block.support row ⊆ usable) :
    mach.selected pt ⊆ mach.sched.block.retained (mach.insertCoord none ⁻¹' usable) := by
  rintro row (⟨hn, hz⟩ | ⟨act, ht, idx, hi, rfl⟩) coord hc
  · let ordinary : mach.Row := .inl ⟨row, hn⟩
    apply hs ordinary ((mach.block.tight _ _).mpr hz)
    change mach.insertCoord none coord ∈ (Package.combined mach.parts).support ⟨none, row⟩
    rw [Package.support_combined]
    exact ⟨coord, hc, rfl⟩
  · exact hs _ ht ((mach.support_sched act coord).mpr ⟨idx, hi, hc⟩)

end Cslib.Polyhedra.Hirsch.Machine
