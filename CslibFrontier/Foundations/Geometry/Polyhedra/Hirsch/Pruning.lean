/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Assembly

/-!
# Sparsity pruning of assembled machine rows

Deletes redundant action rows from an assembled machine's blocking system in [OpenAI2026Hirsch]
without changing admissibility on `[0, 1]`. Because the three overlay window kinds have pairwise
disjoint influence zones (`Windows.disjoint`), every tight action at `time ∈ [0, 1]` can involve at
most one copy row across its three coupler components (`Assembly.sparse`). Pruning to ordinary rows,
floor rows, and sparse actions produces `Assembly.package` while preserving a full family of episode
`Drivers` (`Assembly.drivers`).

## Main definitions

* `Cslib.Polyhedra.Hirsch.Blocking.Covers`, `Cslib.Polyhedra.Hirsch.Blocking.prune`: row-subset
  coverage condition preserving single-coordinate rows and the resulting pruned `Blocking` system.
* `Cslib.Polyhedra.Hirsch.Assembly.copy`, `Cslib.Polyhedra.Hirsch.Assembly.sparse`,
  `Cslib.Polyhedra.Hirsch.Assembly.keep`: predicate detecting copy-row usage per `Kind`, sparsity
  (at most one kind uses a copy row), and the retained row subset of `asm.machine`.
* `Cslib.Polyhedra.Hirsch.Assembly.package`: pruned `Package` obtained by restricting
  `asm.machine.block` to `asm.keep`.

## Main results

* `Cslib.Polyhedra.Hirsch.Assembly.covers`: `asm.keep` satisfies `Blocking.Covers` for
  `asm.machine.block`.
* `Cslib.Polyhedra.Hirsch.Assembly.drivers`: lifts crossing bounds on `clock` and `res` to a full
  `Drivers` family on the pruned package `asm.package.region limit`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Pruning` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set

namespace Cslib.Polyhedra.Hirsch

namespace Blocking

variable {Coord Row : Type*} (block : Blocking Coord Row)

/-- A row subset `keep` covers `block` if every coordinate retains a positive multiple of its
projection row in `keep`. -/
def Covers (keep : Set Row) : Prop :=
  ∀ coord, ∃ row ∈ keep, ∃ weight : ℝ, 0 < weight ∧ block.coeff row = weight • LinearMap.proj coord

/-- Restricts `block` to a covering row subset `keep`. -/
def prune (keep : Set Row) (hc : block.Covers keep) : Blocking Coord keep where
  coeff row := block.coeff row
  slope row := block.slope row
  offset row := block.offset row
  monotone row := block.monotone row
  positive row := block.positive row
  individual coord := by
    obtain ⟨row, hr, hh⟩ := hc coord
    exact ⟨⟨row, hr⟩, hh⟩

/-- Every constant-time slice of a finite-row blocking system has nonempty feasible body. -/
private theorem slice_nonempty [Finite Row] (time : ℝ) : (block.slice time).body.Nonempty := by
  obtain ⟨val, hv⟩ :=
    (Set.finite_range (fun row => (block.slice time).rhs row / block.coeff row 1)).bddAbove
  refine ⟨val • 1, fun row => ?_⟩
  rw [map_smul, smul_eq_mul]
  exact (div_le_iff₀ (block.positive row)).mp (hv (mem_range_self row))

/-- If `keep` contains every row used on the time slice `pt.1`, admissibility in `block.prune keep`
implies admissibility in `block`. -/
private theorem unprune [Finite Coord] [Finite Row] {keep : Set Row} (hc : block.Covers keep)
    {pt : Timed Coord} {viable limit} (hu : (block.slice pt.1).used ⊆ keep)
    (hp : pt ∈ (block.prune keep hc).admissible viable limit) : pt ∈ block.admissible viable limit
      := by
  have hm := ((block.prune keep hc).mem_slice pt).mpr hp.1
  have hf :=
    InequalitySystem.deletion keep hu (block.slice_nonempty pt.1) (fun row hr => hm ⟨row, hr⟩)
  apply block.admissible_of_tight hp ((block.mem_slice pt).mp hf)
  ext normal
  constructor
  · rintro ⟨row, hr, rfl⟩
    have hh := hu ⟨pt.2, hf, (block.active_slice pt).symm.subset hr⟩
    exact ⟨⟨row, hh⟩, hr, rfl⟩
  · rintro ⟨row, hr, rfl⟩
    exact ⟨row.val, hr, rfl⟩

end Blocking

namespace Driver

variable {Coord : Type*} [Fintype Coord] {region sub : Set (Timed Coord)} {lo hi : ℝ}
  {buckets windows cost : ℕ}

/-- Restricts an episode `Driver` from `region` to a set `sub` that agrees with `region` on time
slice `[lo, hi]`. -/
private def restrict (dr : Driver region lo hi buckets windows cost) (hw : lo ≤ hi)
    (hs : ∀ pt ∈ sub, pt.1 ∈ Icc lo hi → pt ∈ region) : Driver sub lo hi buckets windows cost :=
  let aux {read phase left right} (hh : phase ⊆ Icc lo hi)
      (ht : Transfer region read phase left right cost) :
      Transfer sub read phase left right cost :=
    fun _ _ _ _ hp hab hm he =>
      ht _ _ _ _ ⟨hp.continuous, fun _ hu => hs _ (hp.inside hu) (hh (hm hu)), hp.chord⟩ hab hm he
  { phase := dr.phase
    contained := dr.contained
    read := dr.read
    continuous := dr.continuous
    work := dr.work
    anchors := fun first hf last hl he he' =>
      dr.anchors first (hs first hf (he.symm ▸ left_mem_Icc.mpr hw))
        last (hs last hl (he'.symm ▸ right_mem_Icc.mpr hw)) he he'
    early := fun bucket idx =>
      aux (Icc_subset_Icc le_rfl
        (((dr.phase bucket).ordered.trans (dr.phase bucket).late).trans (dr.contained bucket).2).le)
        (dr.early bucket idx)
    late := fun bucket idx =>
      aux (Icc_subset_Icc
        (((dr.contained bucket).1.trans (dr.phase bucket).early).trans
          (dr.phase bucket).ordered).le le_rfl)
        (dr.late bucket idx)
    band := fun bucket idx =>
      aux (Icc_subset_Icc (dr.contained bucket).1.le (dr.contained bucket).2.le)
        (dr.band bucket idx) }

end Driver

namespace Assembly

variable {clock res : Package} {count buckets labels windows : ℕ} [NeZero count]
  {ep : Episodes count} {sch : Schedule res.prog ep buckets labels}
  (asm : Assembly clock res sch windows)

/-- True when the coupler triple `tr` selects a copy row (`Sum.inl`) in the overlay of kind
`kind`. -/
def copy (tr : asm.machine.Trip) (kind : Kind) : Prop :=
  match kind with
  | none => ∃ idx row, tr.res = .inl (idx, row)
  | some side => ∃ idx row, tr.side side = some (.inl (idx, row))

/-- A coupler triple is sparse if at most one overlay `Kind` uses a copy row. -/
def sparse (tr : asm.machine.Trip) : Prop := {kind | asm.copy tr kind}.Subsingleton

/-- Retained rows of `asm.machine`: all ordinary and floor rows, plus actions whose coupler triple
is `sparse`. -/
def keep : Set asm.machine.Row :=
  { r | match r with
    | .inl _ => True
    | .inr (.inl _) => True
    | .inr (.inr act) => asm.sparse (Machine.Action.trip asm.machine act) }

/-- The retained row subset `asm.keep` covers every coordinate of `asm.machine.block`. -/
theorem covers : asm.machine.block.Covers asm.keep := by
  rintro ⟨_ | ⟨bucket, side⟩, idx⟩
  · obtain ⟨row, val, hr, hv, he⟩ := sch.paint.ordinary idx
    refine ⟨.inl ⟨row, hr⟩, True.intro, val, hv, ?_⟩
    change (sch.pkg.block.coeff row).comp _ = _
    rw [he]
    rfl
  · exact ⟨.inr (.inl (bucket, side, (0, false), idx)), True.intro, 1, one_pos, (one_smul _ _).symm⟩

/-- Every action that is tight at a feasible point with `pt.1 ∈ [0, 1]` has a `sparse` triple, by
disjointness of the overlay influence zones. -/
private theorem tight_sparse {pt : asm.machine.Point} (hp : pt ∈ asm.machine.block.system.body)
    (hx : pt.1 ∈ Icc (0 : ℝ) 1) {act : asm.machine.Action} (ht : asm.machine.Tight pt act) :
    asm.sparse (Machine.Action.trip asm.machine act) := by
  have ha := (asm.machine.of_tight hp ht).1
  have hb := asm.machine.time_bound asm.floor_bounds hp hx act.1
  have hit : ∀ kind, asm.copy (Machine.Action.trip asm.machine act) kind → ∃ idx,
      asm.machine.reading act.1 pt ∈ (Windows.place asm.lower.countPos kind).influence idx := by
    rintro (_ | side) ⟨idx, row, he⟩
    · have hr := ha.2
      rw [he] at hr
      exact ⟨idx, asm.lower.influence (pt := asm.machine.resource act.1 pt)
        hb (asm.machine.feasible_resource hp _) hr⟩
    · have hr := ha.1 side
      rw [he, Coupler.clock_tight] at hr
      exact ⟨idx, (asm.upper side).influence (pt := asm.machine.clockImage act.1 side pt)
        hb ((asm.tuneUpper side).image_feasible _ _) hr⟩
  intro first hf last hl
  obtain ⟨idx, hi⟩ := hit first hf
  obtain ⟨pos, hj⟩ := hit last hl
  exact (Prod.mk.inj (Windows.disjoint _ hi hj)).1

/-- Every row used on any time slice `time ∈ [0, 1]` belongs to `asm.keep`. -/
private theorem used {time : ℝ} (ht : time ∈ Icc (0 : ℝ) 1) :
    (asm.machine.block.slice time).used ⊆ asm.keep := by
  rintro (row | row | act) ⟨vec, hv, ha⟩
  · trivial
  · trivial
  · exact asm.tight_sparse ((asm.machine.block.mem_slice (time, vec)).mp hv) ht
      ((asm.machine.block.active_slice (time, vec)).subset ha)

/-- Pruned `Package` formed from `asm.machine.prog` and `asm.machine.block.prune asm.keep`. -/
def package : Package where
  prog := asm.machine.prog
  Row := asm.keep
  finiteRow := Fintype.ofFinite _
  block := asm.machine.block.prune asm.keep asm.covers

/-- Transfers crossing bounds on `clock` and `res` to a full `Drivers` family on the pruned package
region `asm.package.region limit`. -/
theorem drivers {limit cost : ℕ} (hc : clock.prog.Large limit) (hr : res.prog.Large limit)
    (hb : 4 * labels * res.size < buckets)
    (bc : CrossingBound (clock.region limit) 0 1 (2 * cost + 1))
    (br : CrossingBound (res.region limit) 0 1 (2 * cost + 1)) :
    Nonempty (Drivers (asm.package.region limit) ep buckets windows cost) := by
  refine ⟨fun idx => (asm.driver idx hc hr hb bc br).restrict (ep.width idx).le ?_⟩
  intro pt hp ht
  exact asm.machine.block.unprune asm.covers
    (asm.used (Icc_subset_Icc (ep.positive idx).le (ep.interior idx).le ht)) hp

end Assembly
end Cslib.Polyhedra.Hirsch
