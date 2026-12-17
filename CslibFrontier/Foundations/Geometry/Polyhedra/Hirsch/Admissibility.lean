/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Blocking

/-!
# Admissible spacetime loci and chord closure for blocking systems

Defines coordinate-supported subspaces and the admissibility predicate used to track low-dimensional
slice faces along piecewise-linear traversals of a `Cslib.Polyhedra.Hirsch.Blocking` system:

* `Cslib.Polyhedra.Hirsch.supported`, `Cslib.Polyhedra.Hirsch.finrank_supported`: vectors
  supported on a coordinate subset `usable`, with dimension equal to `usable.ncard`.
* `Cslib.Polyhedra.Hirsch.Blocking.support`, `Cslib.Polyhedra.Hirsch.Blocking.nullspace`,
  `Cslib.Polyhedra.Hirsch.Blocking.certified`, `Cslib.Polyhedra.Hirsch.Blocking.admissible`:
  support of a row functional and certified low-dimensional nullspaces on viable coordinate sets.
* `Cslib.Polyhedra.Hirsch.Blocking.thin_admissible`, `Cslib.Polyhedra.Hirsch.Blocking.exists_tight`,
  `Cslib.Polyhedra.Hirsch.Blocking.chord`, `Cslib.Polyhedra.Hirsch.Blocking.two_chords`:
  inclusion of `thin` in `admissible`, existence of active rows, and segment closure under
  active-set inclusion or midpoint dominance.

## Main definitions

* `Cslib.Polyhedra.Hirsch.supported`: subspace of spatial vectors vanishing outside `usable`.
* `Cslib.Polyhedra.Hirsch.Blocking.support`: coordinates on which a row functional is nonzero.
* `Cslib.Polyhedra.Hirsch.Blocking.nullspace`: intersection of `supported usable` with slice
  directions of `tight`.
* `Cslib.Polyhedra.Hirsch.Blocking.certified`, `Cslib.Polyhedra.Hirsch.Blocking.admissible`:
  certified active-row sets and the corresponding spacetime locus.

## Main results

* `Cslib.Polyhedra.Hirsch.finrank_supported`: dimension of `supported usable` equals `usable.ncard`.
* `Cslib.Polyhedra.Hirsch.Blocking.thin_admissible`: `thin limit ⊆ admissible viable limit` when
  `viable univ`.
* `Cslib.Polyhedra.Hirsch.Blocking.exists_tight`: every admissible point has at least one active
  row when every viable coordinate set has cardinality strictly exceeding `limit`.
* `Cslib.Polyhedra.Hirsch.Blocking.chord`, `Cslib.Polyhedra.Hirsch.Blocking.two_chords`: segment
  and midpoint-chord closure inside `admissible`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Admissibility` of [OpenAI2026Hirsch] (source revision `3344da5`).
The internal coordinate equivalence `supportedEquiv` is `private`.

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set Module

namespace Cslib.Polyhedra.Hirsch

variable {Coord Row : Type*}

/-- The subspace of spatial vectors vanishing outside `usable`. -/
def supported (usable : Set Coord) : Submodule ℝ (Vec Coord) where
  carrier := {vec | ∀ idx ∉ usable, vec idx = 0}
  zero_mem' := by simp
  add_mem' := fun hf hl idx hi => by simp [hf idx hi, hl idx hi]
  smul_mem' := fun _ _ hv idx hi => by simp [hv idx hi]

private def supportedEquiv (usable : Set Coord) : supported usable ≃ₗ[ℝ] (usable → ℝ) :=
  open Classical in
  { toFun := fun vec idx => vec.val idx.val
    invFun := fun vec =>
      ⟨fun idx => if hi : idx ∈ usable then vec ⟨idx, hi⟩ else 0, fun idx hi => by simp [hi]⟩
    left_inv := by
      intro vec
      ext idx
      by_cases hi : idx ∈ usable
      · simp [hi]
      · simp [hi, vec.property idx hi]
    right_inv := by
      intro vec
      ext idx
      simp
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

/-- The dimension of `supported usable` equals the cardinality of `usable`. -/
theorem finrank_supported [Finite Coord] (usable : Set Coord) :
    finrank ℝ (supported usable) = usable.ncard := by
  let := Fintype.ofFinite usable
  rw [(supportedEquiv usable).finrank_eq, finrank_pi, fintypeCard_eq_ncard]

namespace Blocking

variable (block : Blocking Coord Row)

/-- The set of coordinates on which `block.coeff row` has a nonzero coefficient. -/
def support (row : Row) : Set Coord :=
  open Classical in
  {idx | block.coeff row (Pi.single idx 1) ≠ 0}

/-- Spatial directions supported on `usable` that keep every row in `tight` tight in the time-`0`
slice. -/
def nullspace (tight : Set Row) (usable : Set Coord) : Submodule ℝ (Vec Coord) :=
  supported usable ⊓ (block.slice 0).directions tight

/-- A set of active rows is certified for `(viable, limit)` when it is supported on some viable
coordinate subset with a finite-dimensional restricted nullspace of dimension at most `limit`. -/
def certified (viable : Set Coord → Prop) (limit : ℕ) (tight : Set Row) : Prop :=
  ∃ usable, viable usable ∧ (∀ row ∈ tight, block.support row ⊆ usable) ∧
    FiniteDimensional ℝ (block.nullspace tight usable) ∧
    finrank ℝ (block.nullspace tight usable) ≤ limit

/-- Spacetime points of `block.system.body` whose active rows are certified for
`(viable, limit)`. -/
def admissible (viable : Set Coord → Prop) (limit : ℕ) : Set (Timed Coord) :=
  {pt ∈ block.system.body | block.certified viable limit (block.system.active pt)}

variable {viable : Set Coord → Prop} {limit : ℕ}

/-- Every `limit`-thin point is admissible whenever the full coordinate set `univ` is viable. -/
theorem thin_admissible (hv : viable univ) :
    block.thin limit ⊆ block.admissible viable limit := by
  rintro pt ⟨hp, hd⟩
  have htop : supported (univ : Set Coord) = ⊤ :=
    eq_top_iff.mpr fun _ _ _ h => (h (mem_univ _)).elim
  refine ⟨hp, univ, hv, fun _ _ => subset_univ _, ?_⟩
  rw [nullspace, htop, top_inf_eq]
  exact hd

/-- If every viable coordinate set has cardinality strictly larger than `limit`, then every
admissible point has at least one active row. -/
theorem exists_tight [Finite Coord] (hv : ∀ usable, viable usable → limit < usable.ncard)
    {pt : Timed Coord} (hp : pt ∈ block.admissible viable limit) :
    (block.system.active pt).Nonempty := by
  obtain ⟨_, usable, hu, _, _, hd⟩ := hp
  by_contra hn
  have he : block.nullspace (block.system.active pt) usable = supported usable := by
    simp [nullspace, InequalitySystem.directions, not_nonempty_iff_eq_empty.mp hn]
  rw [he, finrank_supported] at hd
  exact (hv usable hu).not_ge hd

/-- If two admissible points satisfy `active first ⊆ active last`, then the closed line segment
between them stays inside `admissible`. -/
theorem chord {first last : Timed Coord} (hf : first ∈ block.admissible viable limit)
    (hl : last ∈ block.admissible viable limit)
    (ha : block.system.active first ⊆ block.system.active last) :
    segment ℝ first last ⊆ block.admissible viable limit := by
  rw [← insert_endpoints_openSegment, insert_subset_iff, insert_subset_iff]
  refine ⟨hf, hl, fun pt hp => ⟨block.system.convex_body.segment_subset hf.1 hl.1
    (openSegment_subset_segment _ _ _ hp), ?_⟩⟩
  rw [InequalitySystem.active_openSegment hf.1 hl.1 hp, inter_eq_left.mpr ha]
  exact hf.2

/-- If three admissible points have `mid` at the midpoint time and dominating the midpoint spatial
vector, then both chords `[first, mid]` and `[mid, last]` stay inside `admissible`. -/
theorem two_chords {first mid last : Timed Coord} (hf : first ∈ block.admissible viable limit)
    (hm : mid ∈ block.admissible viable limit) (hl : last ∈ block.admissible viable limit)
    (ht : mid.1 = (first.1 + last.1) / 2)
    (hz : (1 / 2 : ℝ) • (first.2 + last.2) ≤ mid.2) :
    segment ℝ first mid ⊆ block.admissible viable limit ∧
      segment ℝ mid last ⊆ block.admissible viable limit := by
  let avg := (1 / 2 : ℝ) • first + (1 / 2 : ℝ) • last
  have ha : avg ∈ openSegment ℝ first last := ⟨_, _, by norm_num, by norm_num, by norm_num, rfl⟩
  have hb := block.system.convex_body.segment_subset hf.1 hl.1 (openSegment_subset_segment _ _ _ ha)
  have hs : block.system.active mid ⊆ block.system.active avg := by
    intro row hr
    apply le_antisymm _ (hb row)
    rw [← show block.system.normal row mid = _ from hr]
    change block.coeff row avg.2 - block.slope row * avg.1 ≤
      block.coeff row mid.2 - block.slope row * mid.1
    have he : avg.1 = mid.1 := by
      rw [ht]
      dsimp [avg]
      ring
    rw [he]
    exact sub_le_sub_right (block.monotone row (by simpa [avg, smul_add] using hz)) _
  rw [InequalitySystem.active_openSegment hf.1 hl.1 ha] at hs
  rw [segment_symm ℝ first mid]
  exact ⟨block.chord hm hf (hs.trans inter_subset_left),
    block.chord hm hl (hs.trans inter_subset_right)⟩

end Blocking
end Cslib.Polyhedra.Hirsch
