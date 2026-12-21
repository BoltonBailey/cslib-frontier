/-
Copyright (c) 2026 OpenAI, Andrew Barnes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Andrew Barnes
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.InequalitySystem

/-!
# Regular systems of linear inequalities

A system of linear inequalities is regular (`Cslib.Polyhedra.InequalitySystem.IsRegular`) when,
at every point of its body, the normals of the active rows can be given arbitrary values by a
single direction: they are linearly independent, and in particular no row is active without being
needed. For a regular system with finitely many rows on a finite-dimensional space, faces are
counted by active rows: the locus of `k` rows active at a common point has affine dimension
`dim - k`, the facets are exactly the walls of the rows that are active somewhere, and the body
is simple.

## Main definitions

* `Cslib.Polyhedra.InequalitySystem.IsRegular`: the active normals at every point of the body are
  linearly independent.
* `Cslib.Polyhedra.InequalitySystem.used`: the rows active at some point of the body.
* `Cslib.Polyhedra.InequalitySystem.wall`: the locus of a single row.

## Main results

* `Cslib.Polyhedra.InequalitySystem.finite_vertices`,
  `Cslib.Polyhedra.InequalitySystem.finite_facets`: finitely many rows give finitely many vertices
  and facets.
* `Cslib.Polyhedra.InequalitySystem.IsRegular.dim_locus`: a set of rows active at a common point
  has a locus of affine dimension `finrank - ncard`.
* `Cslib.Polyhedra.InequalitySystem.IsRegular.vertex_card`: the vertices are the points with
  `finrank` active rows.
* `Cslib.Polyhedra.InequalitySystem.IsRegular.facets_eq`,
  `Cslib.Polyhedra.InequalitySystem.IsRegular.ncard_facets`: the facets are the walls of the used
  rows, one for each.
* `Cslib.Polyhedra.InequalitySystem.IsRegular.isSimple`: the body of a regular system is simple.
* `Cslib.Polyhedra.InequalitySystem.first_contact`,
  `Cslib.Polyhedra.InequalitySystem.deletion`,
  `Cslib.Polyhedra.InequalitySystem.complete_vertex`: first contact along a falling direction,
  deletion of unused rows, and completion of a feasible point to a vertex in a pointed system.

## Implementation notes

This is a port of
[`Regular.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Regular.lean)
and
[`Completion.lean`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Completion.lean)
from the Lean formalization accompanying [OpenAI2026Hirsch] (source revision `3344da5`).
Statements are unchanged up to the following renaming (source names are in the namespace
`OAI.Geometry.Hirsch.System`):

| source | here |
|---|---|
| `Regular` | `IsRegular` |
| `Regular.facet_count` | `IsRegular.ncard_facets` |
| `Regular.simple` | `IsRegular.isSimple` |

All other declarations keep their source names under `Cslib.Polyhedra.InequalitySystem`, with
`dim` read as `affineDim`.

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set Module

namespace Cslib.Polyhedra.InequalitySystem

variable {Space Row : Type*} [AddCommGroup Space] [Module ℝ Space]
variable (sys : InequalitySystem Space Row)

/-- The linear map recording the values of the normals of a set of rows. -/
def evaluation (rows : Set Row) : Space →ₗ[ℝ] (rows → ℝ) :=
  LinearMap.pi fun row => sys.normal row

/-- The kernel of `evaluation rows` is `directions rows`. -/
theorem ker_evaluation (rows : Set Row) :
    (sys.evaluation rows).ker = sys.directions rows :=
  Submodule.ext fun _ => by simp [evaluation, mem_directions, funext_iff]

/-- A system is **regular** when at every point of its body some direction gives the normals of
the active rows any prescribed values; equivalently, the active normals at every point are
linearly independent. -/
def IsRegular : Prop :=
  ∀ point ∈ sys.body, ∀ values : Row → ℝ,
    ∃ dir, ∀ row ∈ sys.active point, sys.normal row dir = values row

/-- The rows **used** by a system: those active at some point of its body. -/
def used : Set Row := {row | ∃ point ∈ sys.body, row ∈ sys.active point}

/-- The **wall** of a row: the points of the body where it is tight. -/
def wall (row : Row) : Set Space := sys.locus {row}

variable {sys} {point : Space} {rows : Set Row}

/-- In a regular system, the normals of rows active at a common point can take any values. -/
theorem IsRegular.surjective (reg : sys.IsRegular) (hp : point ∈ sys.body)
    (hr : rows ⊆ sys.active point) : Function.Surjective (sys.evaluation rows) := fun values => by
  classical
  obtain ⟨dir, hd⟩ := reg point hp fun row => if hh : row ∈ rows then values ⟨row, hh⟩ else 0
  exact ⟨dir, funext fun row => by simpa [evaluation] using hd row (hr row.property)⟩

variable [Finite Row]

/-- A system with finitely many rows has finitely many vertices. -/
theorem finite_vertices (sys : InequalitySystem Space Row) :
    (sys.body.extremePoints ℝ).Finite :=
  (toFinite _).of_finite_image fun _ hf _ _ he => sub_eq_zero.mp <|
    (Submodule.mem_bot ℝ).mp ((vertex_iff hf.1).mp hf ▸ sub_mem_directions Subset.rfl he.subset)

/-- A system with finitely many rows has finitely many facets. -/
theorem finite_facets (sys : InequalitySystem Space Row) : (facets sys.body).Finite :=
  (finite_range sys.locus).subset fun _ hf =>
    (face_eq_locus hf.1 hf.2.1).elim fun _ ⟨_, he⟩ => ⟨_, he.symm⟩

/-- In a regular system, every set of rows active at a common point is exactly the set of rows
active at some point of the body. -/
theorem IsRegular.realize (reg : sys.IsRegular) (hp : point ∈ sys.body)
    (hr : rows ⊆ sys.active point) :
    ∃ other ∈ sys.body, sys.active other = rows := by
  classical
  obtain ⟨dir, hd⟩ := reg point hp fun row => if row ∈ rows then 0 else 1
  obtain ⟨_, _, hf, he⟩ := exists_pos_step (dir := dir) hp fun r hh =>
    (hd r hh).symm ▸ (by split_ifs <;> norm_num : (0 : ℝ) ≤ if r ∈ rows then 0 else 1)
  exact ⟨_, hf, he.trans <| Set.ext fun r => if hh : r ∈ sys.active point then
    by simp [hh, hd r hh] else by simp [hh, mt (@hr r) hh]⟩

/-- In a regular system, distinct used rows have distinct walls. -/
theorem IsRegular.injOn_wall (reg : sys.IsRegular) : InjOn sys.wall sys.used := by
  rintro first ⟨point, hp, hh⟩ last _ he
  obtain ⟨other, ho, heq⟩ := reg.realize hp (singleton_subset_iff.mpr hh)
  exact (mem_singleton_iff.mp (heq ▸ (he.subset ⟨ho, heq.symm.subset⟩).2 rfl)).symm

variable [FiniteDimensional ℝ Space]

/-- In a regular system, `k` rows active at a common point leave a space of directions of
dimension `finrank - k`. -/
theorem IsRegular.rank (reg : sys.IsRegular) (hp : point ∈ sys.body)
    (hr : rows ⊆ sys.active point) :
    rows.ncard + finrank ℝ (sys.directions rows) = finrank ℝ Space := by
  classical
  let := Fintype.ofFinite rows
  have he := (sys.evaluation rows).finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.mpr (reg.surjective hp hr), finrank_top, finrank_pi,
    fintypeCard_eq_ncard, ker_evaluation] at he

/-- In a regular system, the locus of `k` rows active at a common point has affine dimension
`finrank - k`. -/
theorem IsRegular.dim_locus (reg : sys.IsRegular) (hp : point ∈ sys.body)
    (hr : rows ⊆ sys.active point) :
    rows.ncard + affineDim (sys.locus rows) = finrank ℝ Space := by
  obtain ⟨_, ho, rfl⟩ := reg.realize hp hr
  rw [affineDim, vectorSpan_active ho]
  exact reg.rank ho Subset.rfl

/-- The nonempty body of a regular system is full-dimensional. -/
theorem IsRegular.dim_body (reg : sys.IsRegular) (hne : sys.body.Nonempty) :
    affineDim sys.body = finrank ℝ Space :=
  hne.elim fun _ hp => by simpa [locus] using reg.dim_locus hp (empty_subset _)

/-- In a regular system, the vertices are the points of the body with `finrank` active rows. -/
theorem IsRegular.vertex_card (reg : sys.IsRegular) (hp : point ∈ sys.body) :
    point ∈ sys.body.extremePoints ℝ ↔ (sys.active point).ncard = finrank ℝ Space := by
  simp [vertex_iff hp, ← Submodule.finrank_eq_zero, ← reg.rank hp Subset.rfl]

/-- In a regular system, the facets of the body are the walls of the used rows. -/
theorem IsRegular.facets_eq (reg : sys.IsRegular) :
    facets sys.body = sys.wall '' sys.used := by
  ext face
  refine ⟨fun ⟨hf, hne, hd⟩ => ?_, fun ⟨row, ⟨point, hp, hr⟩, heq⟩ => heq ▸
    ⟨sys.isPolytopeFace_locus _, ⟨point, hp, singleton_subset_iff.mpr hr⟩, by
      rw [reg.dim_body ⟨point, hp⟩]
      simpa [wall, Nat.add_comm] using reg.dim_locus hp (singleton_subset_iff.mpr hr)⟩⟩
  obtain ⟨point, hp, rfl⟩ := face_eq_locus hf hne
  obtain ⟨row, hr⟩ := ncard_eq_one.mp (show (sys.active point).ncard = 1 by
    linarith [reg.dim_locus (hf.1.subset hp) Subset.rfl, reg.dim_body ⟨point, hf.1.subset hp⟩])
  exact ⟨row, ⟨point, hf.1.subset hp, hr.symm ▸ rfl⟩, by simp [hr, wall]⟩

/-- In a regular system, the body has one facet for each used row. -/
theorem IsRegular.ncard_facets (reg : sys.IsRegular) :
    (facets sys.body).ncard = sys.used.ncard := by
  rw [reg.facets_eq, reg.injOn_wall.ncard_image]

/-- The body of a regular system is simple. -/
theorem IsRegular.isSimple (reg : sys.IsRegular) : IsSimple sys.body := by
  intro point hv
  have hs : sys.active point ⊆ sys.used := fun _ hr => ⟨point, hv.1, hr⟩
  rw [reg.facets_eq, show {f ∈ sys.wall '' sys.used | point ∈ f} = sys.wall '' sys.active point
      from Set.ext fun _ => ⟨fun ⟨⟨r, _, hr⟩, hp⟩ => ⟨r, (hr.symm.subset hp).2 rfl, hr⟩,
        fun ⟨r, hr, h⟩ => ⟨⟨r, hs hr, h⟩, h.subset ⟨hv.1, singleton_subset_iff.mpr hr⟩⟩⟩,
    (reg.injOn_wall.mono hs).ncard_image, (reg.vertex_card hv.1).mp hv, reg.dim_body ⟨point, hv.1⟩]

/-- Moving from a feasible point `pt` along a direction `dir` that strictly decreases at least one
normal hits a first contact point `pt + scale • dir ∈ sys.body` (`scale ≥ 0`) where some decreasing
row becomes active. -/
theorem first_contact {Space Row : Type*} [AddCommGroup Space] [Module ℝ Space] [Finite Row]
    {sys : InequalitySystem Space Row} {pt dir : Space}
    (hp : pt ∈ sys.body) (hn : ∃ row, sys.normal row dir < 0) :
    ∃ scale : ℝ, 0 ≤ scale ∧ pt + scale • dir ∈ sys.body ∧
      ∃ row ∈ sys.active (pt + scale • dir), sys.normal row dir < 0 := by
  let ratio row := (sys.normal row pt - sys.rhs row) / (-sys.normal row dir)
  obtain ⟨pivot, hf, hmin⟩ := exists_min_image {row | sys.normal row dir < 0} ratio (toFinite _) hn
  have hr : 0 ≤ ratio pivot := div_nonneg (sub_nonneg.mpr (hp pivot)) (neg_pos.mpr hf).le
  refine ⟨ratio pivot, hr, fun row => ?_, pivot, ?_, hf⟩
  · simp only [map_add, map_smul, smul_eq_mul]
    by_cases hl : sys.normal row dir < 0
    · linarith [(le_div_iff₀ (neg_pos.mpr hl)).mp (hmin row hl)]
    · linarith [hp row, mul_nonneg hr (le_of_not_gt hl)]
  · simp only [active, mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
    linarith [show ratio pivot * (-sys.normal pivot dir) = _ from
      div_mul_cancel₀ _ (neg_pos.mpr hf).ne']

/-- Deleting redundant (unused) rows does not enlarge a nonempty system's body: if `pt` satisfies
every row in a superset `used` of `sys.used`, then `pt ∈ sys.body`. -/
theorem deletion {Space Row : Type*} [AddCommGroup Space] [Module ℝ Space] [Finite Row]
    {sys : InequalitySystem Space Row} {pt : Space}
    (used : Set Row) (hu : sys.used ⊆ used) (hne : sys.body.Nonempty)
    (hp : ∀ row ∈ used, sys.rhs row ≤ sys.normal row pt) : pt ∈ sys.body := by
  by_contra hn
  obtain ⟨bad, hb⟩ : ∃ row, sys.normal row pt < sys.rhs row := by simpa [body] using hn
  obtain ⟨base, hf⟩ := hne
  obtain ⟨scale, _, hm, pivot, ht, hl⟩ := first_contact (dir := pt - base) hf
    ⟨bad, (map_sub (sys.normal bad) pt base).symm ▸ sub_neg.mpr (hb.trans_le (hf bad))⟩
  have hbad := hm bad
  have hpiv := hp pivot (hu ⟨_, hm, ht⟩)
  simp only [active, mem_ofPred_eq, map_add, map_smul, map_sub, smul_eq_mul] at hbad ht hl
  linarith [mul_lt_mul_of_neg_right (show scale < 1 by nlinarith [hf bad]) hl]

/-- In a pointed system (`sys.directions univ = ⊥`), every feasible point `pt` can be completed to a
vertex `best ∈ sys.body.extremePoints ℝ` preserving all active rows of `pt`. -/
theorem complete_vertex {Space Row : Type*} [AddCommGroup Space] [Module ℝ Space] [Finite Row]
    {sys : InequalitySystem Space Row} {pt : Space}
    (pointed : sys.directions univ = ⊥) (hp : pt ∈ sys.body) :
    ∃ best ∈ sys.body.extremePoints ℝ, sys.active pt ⊆ sys.active best := by
  obtain ⟨_, ⟨best, hb, rfl⟩, hmax⟩ := exists_max_image (sys.active '' sys.locus (sys.active pt))
    Set.ncard (toFinite _) ⟨_, pt, ⟨hp, Subset.rfl⟩, rfl⟩
  refine ⟨best, (vertex_iff hb.1).mpr (by_contra fun hn => ?_), hb.2⟩
  obtain ⟨dir, hd, hd'⟩ := (Submodule.ne_bot_iff _).mp hn
  obtain ⟨row, hr⟩ : ∃ row, sys.normal row dir ≠ 0 := by_contra fun hh => hd' <|
    (Submodule.mem_bot ℝ).mp (pointed ▸ sys.mem_directions.mpr fun r _ => by_contra (hh ⟨r, ·⟩))
  obtain ⟨shift, hshift, hf⟩ : ∃ s ∈ sys.directions (sys.active best), sys.normal row s < 0 :=
    (lt_or_gt_of_ne hr).elim (fun h => ⟨dir, hd, h⟩)
      fun h => ⟨-dir, Submodule.neg_mem _ hd, by simpa using h⟩
  obtain ⟨scale, _, hm, pivot, ht, hl⟩ := first_contact hb.1 ⟨row, hf⟩
  have hs : sys.active best ⊆ sys.active (best + scale • shift) :=
    fun idx hi => by simpa [active, sys.mem_directions.mp hshift idx hi] using hi
  exact (ncard_lt_ncard <| ssubset_iff_subset_ne.mpr
    ⟨hs, fun he => hl.ne (sys.mem_directions.mp hshift pivot (he.symm ▸ ht))⟩).not_ge
    (hmax _ ⟨_, ⟨hm, hb.2.trans hs⟩, rfl⟩)

end Cslib.Polyhedra.InequalitySystem
