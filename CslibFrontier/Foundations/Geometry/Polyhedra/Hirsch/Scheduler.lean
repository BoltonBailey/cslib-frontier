/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Restriction
public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Scales
public import CslibFrontier.Foundations.Geometry.Polyhedra.RegularSystem

/-!
# Row colorings, probe/anchor conditions, and schedules

Defines row colorings (`Cslib.Polyhedra.Hirsch.Coloring`) that assign package rows to bucketed
client coordinates while keeping uncolored ordinary rows for every package coordinate. Formulates
the local vertex-viability predicate `Coloring.Probe` and bucket-sparsity predicate
`Coloring.Anchor`, bundles them across episodes into `Cslib.Polyhedra.Hirsch.Schedule`, and proves
the linear lifting lemma `Coloring.lift` turning a probed near-feasible point into an injective
variation lift from client coordinates to package coordinates.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Coloring`: assignment of package rows to `Option (Fin buckets × Coord)`
  covering every `(bucket, coord)` pair and providing uncolored coordinate lower-bound rows.
* `Cslib.Polyhedra.Hirsch.Coloring.group`, `Cslib.Polyhedra.Hirsch.Coloring.represented`,
  `Cslib.Polyhedra.Hirsch.Coloring.touched`: color-class rows, represented client coordinates in a
  bucket, and buckets touched by a row set.
* `Cslib.Polyhedra.Hirsch.Coloring.Probe`, `Cslib.Polyhedra.Hirsch.Coloring.Anchor`: robust
  regularity/viability under `tol`-perturbations of restricted slices and uniform cap on touched
  buckets for `tol`-near-tight rows.
* `Cslib.Polyhedra.Hirsch.Coloring.variation`: linear map reading out the client coordinate of a
  row colored in `bucket` (and `0` otherwise).
* `Cslib.Polyhedra.Hirsch.Schedule`: full scheduler package pairing a `Coloring` with episode
  phase bands, probe/anchor guarantees, group-size bounds, and ancestor-closure span bounds.

## Main results

* `Cslib.Polyhedra.Hirsch.Coloring.lift`: under `Probe`, extracts a viable client request set
  containing `represented bucket selected` and an injective linear lift matching `variation` on
  `selected`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Scheduler` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set Module

namespace Cslib.Polyhedra.Hirsch

/-- A coloring of the rows of `pkg` by `buckets`-many copies of `client.Coord` (plus uncolored
ordinary rows) covering every `(bucket, coord)` pair and every coordinate of `pkg`. -/
structure Coloring (pkg : Package) (client : Program) (buckets : ℕ) where
  /-- Assigns each row of `pkg` either `none` (ordinary) or `some (bucket, idx)` (colored). -/
  color : pkg.Row → Option (Fin buckets × client.Coord)
  /-- Every `(bucket, idx)` pair is assigned to at least one row of `pkg`. -/
  covered : ∀ bucket idx, ∃ row, color row = some (bucket, idx)
  /-- Every coordinate of `pkg` has an uncolored (`none`) positive-weight coordinate row. -/
  ordinary : ∀ coord, ∃ row, ∃ weight : ℝ, color row = none ∧ 0 < weight ∧
    pkg.block.coeff row = weight • LinearMap.proj coord

namespace Coloring

variable {pkg : Package} {client : Program} {buckets : ℕ} (paint : Coloring pkg client buckets)

/-- Rows of `pkg` colored with `(bucket, idx)`. -/
def group (bucket : Fin buckets) (idx : client.Coord) : Set pkg.Row :=
  {row | paint.color row = some (bucket, idx)}

/-- Client coordinates represented in `bucket` by at least one row in `rows`. -/
def represented (bucket : Fin buckets) (rows : Set pkg.Row) : Set client.Coord :=
  {idx | ∃ row ∈ rows, row ∈ paint.group bucket idx}

/-- Buckets for which `rows` represents at least one client coordinate. -/
def touched (rows : Set pkg.Row) : Set (Fin buckets) :=
  {bucket | (paint.represented bucket rows).Nonempty}

/-- Local regularity and vertex-viability stability: every `tol`-perturbation of the time-`time`
slice restriction is regular, and extreme points of viable restrictions represent viable client
coordinate sets in `bucket`. -/
def Probe (bucket : Fin buckets) (time tol : ℝ) : Prop :=
  ∀ usable rhs, (∀ row, |rhs row - (pkg.block.slice time).rhs row| < tol) →
    let sys := pkg.block.restriction usable rhs
    sys.IsRegular ∧ (pkg.prog.viable usable → ∀ pt ∈ sys.body.extremePoints ℝ,
      client.viable (paint.represented bucket (Subtype.val '' sys.active pt)))

/-- Bucket-sparsity bound at `(time, tol)`: whenever every row slack exceeds `-tol`, the rows
with slack `< tol` touch at most `bound` buckets. -/
def Anchor (time tol : ℝ) (bound : ℕ) : Prop :=
  ∀ vec, (∀ row, -tol < pkg.block.slack row (time, vec)) →
    (paint.touched {row | pkg.block.slack row (time, vec) < tol}).ncard ≤ bound

/-- Linear functional on `Vec client.Coord` equal to `LinearMap.proj idx` if `row` is colored
`(bucket, idx)` and `0` otherwise. -/
def variation (bucket : Fin buckets) (row : pkg.Row) : Vec client.Coord →ₗ[ℝ] ℝ :=
  match paint.color row with
  | none => 0
  | some (other, idx) => if other = bucket then LinearMap.proj idx else 0

/-- On a row in `paint.group bucket idx`, `paint.variation bucket row` is `LinearMap.proj idx`. -/
private theorem variation_group {bucket : Fin buckets} {idx row} (hr
    : row ∈ paint.group bucket idx) :
    paint.variation bucket row = LinearMap.proj idx := by
  simp [variation, show paint.color row = _ from hr]

/-- Under `paint.Probe bucket pt.1 tol`, perturbs the restricted slice at a near-feasible point
`pt` to obtain a viable client request set extending `paint.represented bucket selected` together
with an injective linear lift matching `paint.variation bucket` on `selected`. -/
theorem lift {bucket : Fin buckets} {pt : Timed pkg.prog.Coord} {tol : ℝ}
    (ht : 0 < tol) (probe : paint.Probe bucket pt.1 tol)
    {usable : Set pkg.prog.Coord} (hv : pkg.prog.viable usable) (selected : Set pkg.Row)
    (hsub : selected ⊆ pkg.block.retained usable)
    (hf : ∀ row, -tol < pkg.block.slack row pt)
    (hs : ∀ row ∈ selected, pkg.block.slack row pt < tol) :
    ∃ requests : Set client.Coord, client.viable requests ∧
      paint.represented bucket selected ⊆ requests ∧
      ∃ lift : supported requests →ₗ[ℝ] supported usable, Function.Injective lift ∧
        ∀ dir row, row ∈ selected →
          pkg.block.coeff row (lift dir).val = paint.variation bucket row dir.val := by
  obtain ⟨rhs, hclose, hfeas, hact⟩ := pkg.block.perturb_restriction ht usable selected hf hs
  let sys := pkg.block.restriction usable rhs
  obtain ⟨reg, hviable⟩ := probe usable rhs hclose
  obtain ⟨best, hb, ha⟩ := InequalitySystem.complete_vertex (pkg.block.pointed usable rhs) hfeas
  let tight := sys.active best
  let requests := paint.represented bucket (Subtype.val '' tight)
  have hall : ∀ row (hr : row ∈ selected), (⟨row, hsub hr⟩ : pkg.block.retained usable) ∈ tight :=
    fun row hr => ha (hact _ hr)
  have hreq : paint.represented bucket selected ⊆ requests := by
    rintro idx ⟨row, hr, he⟩
    exact ⟨row, ⟨_, hall row hr, rfl⟩, he⟩
  let eval := sys.evaluation tight
  have heval : Function.Surjective eval := reg.surjective hb.1 Subset.rfl
  obtain ⟨inv, hinv⟩ := eval.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr heval)
  let values : supported requests →ₗ[ℝ] (tight → ℝ) :=
    LinearMap.pi fun row => (paint.variation bucket row.val.val).domRestrict _
  let lift := inv.comp values
  have he : ∀ dir (row : tight),
      pkg.block.coeff row.val.val (lift dir).val = paint.variation bucket row.val.val dir.val := by
    intro dir row
    exact congrFun (DFunLike.congr_fun hinv (values dir)) row
  refine ⟨requests, hviable hv best hb, hreq, lift, ?_, fun dir row hr => he dir ⟨_, hall row hr⟩⟩
  intro first last heq
  ext idx
  by_cases hi : idx ∈ requests
  · obtain ⟨_, ⟨row, hr, rfl⟩, hg⟩ := hi
    have hl := he first ⟨row, hr⟩
    have hu := he last ⟨row, hr⟩
    rw [heq, paint.variation_group hg] at hl
    rw [paint.variation_group hg] at hu
    exact hl.symm.trans hu
  · exact (first.property idx hi).trans (last.property idx hi).symm

end Coloring

/-- A scheduler package over `episodes` bundling a `Coloring`, per-episode phase bands, uniform
probe and anchor guarantees, color-group cardinality caps, and closure-span bounds. -/
structure Schedule (client : Program) {count : ℕ} (episodes : Episodes count)
    (buckets labels : ℕ) where
  /-- Underlying blocking package of the scheduler. -/
  pkg : Package
  /-- Coloring of `pkg`'s rows into `buckets` copies of `client.Coord`. -/
  paint : Coloring pkg client buckets
  /-- Phase-band timing data for each episode and bucket. -/
  phase : Fin count → Fin buckets → Phases
  /-- Each phase band `[bandLeft, bandRight]` lies strictly inside its episode interval. -/
  contained : ∀ idx bucket, episodes.left idx < (phase idx bucket).bandLeft ∧
    (phase idx bucket).bandRight < episodes.right idx
  /-- Positive slack tolerance governing the `Probe` and `Anchor` properties. -/
  tol : ℝ
  /-- Positivity of the slack tolerance `tol`. -/
  positive : 0 < tol
  /-- `Probe` holds uniformly across every episode and bucket phase band `[bandLeft, bandRight]`. -/
  probe : ∀ idx bucket time, time ∈ Icc (phase idx bucket).bandLeft (phase idx bucket).bandRight →
    paint.Probe bucket time tol
  /-- `Anchor` holds at both endpoints of every episode with bucket bound
`2 * labels * Fintype.card client.Coord`. -/
  anchor : ∀ idx time, time = episodes.left idx ∨ time = episodes.right idx →
    paint.Anchor time tol (2 * labels * Fintype.card client.Coord)
  /-- Every `(bucket, coord)` color class has at most `2 * labels` rows. -/
  groupBound : ∀ bucket coord, (paint.group bucket coord).ncard ≤ 2 * labels
  /-- Selecting one colored row per coordinate in `coords` yields a support whose `pkg`-closure
has size at most `5 * (client.closure coords).ncard`. -/
  spanBound : ∀ bucket (coords : Set client.Coord) (pick : client.Coord → pkg.Row),
    (∀ coord ∈ coords, pick coord ∈ paint.group bucket coord) →
      (pkg.prog.closure (⋃ coord ∈ coords, pkg.block.support (pick coord))).ncard ≤
        5 * (client.closure coords).ncard

end Cslib.Polyhedra.Hirsch
