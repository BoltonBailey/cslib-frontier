/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Admissibility

/-!
# Programs, blocking packages, and disjoint joins

Bundles coordinate viability and ancestor closure (`Cslib.Polyhedra.Hirsch.Program`) together with
a blocking system (`Cslib.Polyhedra.Hirsch.Package`), and defines indexed disjoint sums
(`Program.join`, `Package.join`) that add sizes and row counts while preserving row spans and
admissibility projections:

* `Cslib.Polyhedra.Hirsch.Program`, `Program.closure`, `Program.Large`, `Program.join`: finite
  coordinate sets equipped with viable subsets and reflexive ancestor relations.
* `Cslib.Polyhedra.Hirsch.Package`, `Package.size`, `Package.rows`, `Package.region`,
  `Package.span`, `Package.join`: a `Program` paired with a `Blocking` system on its coordinates.
* `Cslib.Polyhedra.Hirsch.Package.join_size`, `join_rows`, `join_span`, `join_admissible`:
  disjoint joins sum sizes and row counts, preserve every row's closure span, and project
  admissible points componentwise onto each factor.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Program`, `Program.closure`, `Program.Large`, `Program.join`: abstract
  viability and ancestor-closure programs and their disjoint union.
* `Cslib.Polyhedra.Hirsch.Package`, `Package.size`, `Package.rows`, `Package.region`,
  `Package.span`, `Package.Coords`, `Package.Rows`, `Package.project`, `Package.projectPoint`,
  `Package.embed`, `Package.combined`, `Package.join`: bundled blocking packages and their disjoint
  joins.

## Main results

* `Cslib.Polyhedra.Hirsch.Program.subset_closure`, `Program.join_large`, `Program.join_closure`:
  basic closure and largeness properties of `Program.join`.
* `Cslib.Polyhedra.Hirsch.Package.project_embed`, `Package.project_embed_ne`,
  `Package.support_combined`, `Package.join_size`, `Package.join_rows`, `Package.join_span`,
  `Package.join_admissible`: projection/embedding orthogonality, support preservation, size/row/span
  formulas, and componentwise admissibility projection for `Package.join`.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Programs` of [OpenAI2026Hirsch] (source revision `3344da5`).
Dropped the source's unused `Episode` and `Tracer` imports and wrote `Package.embed` in term mode.

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set Module

namespace Cslib.Polyhedra.Hirsch

/-- A finite coordinate set together with a viability predicate (holding on `univ`) and a reflexive
ancestor relation used to bound row spans. -/
structure Program where
  /-- Coordinate index type. -/
  Coord : Type
  [finite : Fintype Coord]
  /-- Viability predicate on coordinate subsets. -/
  viable : Set Coord → Prop
  /-- The full coordinate set is viable. -/
  allViable : viable univ
  /-- Ancestor set of each coordinate. -/
  ancestors : Coord → Set Coord
  /-- Every coordinate belongs to its own ancestor set. -/
  self_mem : ∀ idx, idx ∈ ancestors idx

attribute [instance] Program.finite

namespace Program

/-- Ancestor closure of a coordinate subset `support`. -/
def closure (prog : Program) (support : Set prog.Coord) : Set prog.Coord :=
  ⋃ idx ∈ support, prog.ancestors idx

/-- Every coordinate subset is contained in its ancestor closure. -/
theorem subset_closure (prog : Program) (support : Set prog.Coord) :
    support ⊆ prog.closure support :=
  fun idx hi => mem_iUnion₂.mpr ⟨idx, hi, prog.self_mem idx⟩

/-- A program is `Large limit` when every viable coordinate subset has cardinality strictly larger
than `limit`. -/
def Large (prog : Program) (limit : ℕ) : Prop :=
  ∀ usable, prog.viable usable → limit < usable.ncard

variable {Index : Type} [Fintype Index] (seq : Index → Program)

-- mono-type: Program bundles Coord in Type
/-- Disjoint union of an indexed family of programs. -/
abbrev join : Program where
  Coord := Σ idx, (seq idx).Coord
  viable usable := ∀ idx, (seq idx).viable (@Sigma.mk _ (fun i => (seq i).Coord) idx ⁻¹' usable)
  allViable idx := (seq idx).allViable
  ancestors idx := @Sigma.mk _ (fun i => (seq i).Coord) idx.1 '' (seq idx.1).ancestors idx.2
  self_mem idx := ⟨idx.2, (seq idx.1).self_mem _, rfl⟩

-- mono-type: Program.join bundles Coord in Type
/-- If any factor of `Program.join seq` is `Large limit`, then so is the join. -/
theorem join_large {limit : ℕ} (idx : Index) (hl : (seq idx).Large limit) :
    (join seq).Large limit := by
  intro usable hv
  apply (hl _ (hv idx)).trans_le
  rw [← ncard_image_of_injective _ (sigma_mk_injective (β := fun i => (seq i).Coord) (i := idx))]
  exact ncard_le_ncard (image_preimage_subset _ _)

-- mono-type: Program.join bundles Coord in Type
/-- Ancestor closure in `Program.join seq` commutes with embedding a factor's support. -/
theorem join_closure (idx : Index) (support : Set (seq idx).Coord) :
    (join seq).closure (@Sigma.mk _ (fun i => (seq i).Coord) idx '' support) =
      @Sigma.mk _ (fun i => (seq i).Coord) idx '' (seq idx).closure support := by
  ext coord
  simp only [closure, mem_iUnion, mem_image]
  constructor
  · rintro ⟨_, ⟨src, hs, rfl⟩, anc, ha, rfl⟩
    exact ⟨anc, ⟨src, hs, ha⟩, rfl⟩
  · rintro ⟨anc, ⟨src, hs, ha⟩, rfl⟩
    exact ⟨_, ⟨src, hs, rfl⟩, anc, ha, rfl⟩

end Program

/-- A `Program` equipped with a finite-row `Blocking` system on its coordinates. -/
structure Package where
  /-- Underlying viability and ancestor program. -/
  prog : Program
  /-- Row index type of the blocking system. -/
  Row : Type
  [finiteRow : Fintype Row]
  /-- Blocking system on `prog.Coord`. -/
  block : Blocking prog.Coord Row

attribute [instance] Package.finiteRow

namespace Package

/-- Number of spatial coordinates in `pkg`. -/
def size (pkg : Package) : ℕ := Fintype.card pkg.prog.Coord

/-- Number of inequality rows in `pkg`. -/
def rows (pkg : Package) : ℕ := Fintype.card pkg.Row

/-- Admissible spacetime region of `pkg` at nullspace dimension limit `limit`. -/
def region (pkg : Package) (limit : ℕ) : Set (Timed pkg.prog.Coord) :=
  pkg.block.admissible pkg.prog.viable limit

/-- Ancestor-closure span of a single row of `pkg`. -/
def span (pkg : Package) (row : pkg.Row) : ℕ :=
  (pkg.prog.closure (pkg.block.support row)).ncard

section Indexing

variable {Index : Type} (seq : Index → Package)

-- mono-type: Package bundles Coord in Type
/-- Disjoint union of the coordinate types of `seq`. -/
abbrev Coords := Σ idx, (seq idx).prog.Coord

-- mono-type: Package bundles Row in Type
/-- Disjoint union of the row types of `seq`. -/
abbrev Rows := Σ idx, (seq idx).Row

-- mono-type: Package bundles Coord in Type
/-- Spatial projection onto component `idx` of a disjoint package join. -/
def project (idx : Index) : Vec (Coords seq) →ₗ[ℝ] Vec (seq idx).prog.Coord :=
  LinearMap.funLeft ℝ ℝ (@Sigma.mk _ (fun i => (seq i).prog.Coord) idx)

-- mono-type: Package bundles Coord in Type
/-- Spacetime projection onto component `idx`, preserving the time coordinate. -/
def projectPoint (idx : Index) : Timed (Coords seq) →ₗ[ℝ] Timed (seq idx).prog.Coord :=
  LinearMap.prodMap LinearMap.id (project seq idx)

-- mono-type: Package bundles Coord in Type
/-- Spatial embedding of component `idx` into `Vec (Coords seq)` (zero on other components). -/
def embed (idx : Index) : Vec (seq idx).prog.Coord →ₗ[ℝ] Vec (Coords seq) :=
  open Classical in
  LinearMap.pi fun coord => (LinearMap.proj coord.2).comp
    ((LinearMap.proj coord.1).comp (LinearMap.single ℝ (fun i => Vec (seq i).prog.Coord) idx))

-- mono-type: Package bundles Coord in Type
/-- Projecting an embedded vector onto its own component recovers it. -/
theorem project_embed (idx : Index) (dir : Vec (seq idx).prog.Coord) :
    project seq idx (embed seq idx dir) = dir := by
  classical
  ext coord
  simp [project, embed]

-- mono-type: Package bundles Coord in Type
/-- Projecting an embedded vector onto a distinct component gives zero. -/
theorem project_embed_ne {idx other : Index} (hn : other ≠ idx) (dir : Vec (seq idx).prog.Coord) :
    project seq other (embed seq idx dir) = 0 := by
  classical
  ext coord
  simp [project, embed, hn]

-- mono-type: Package bundles Coord and Row in Type
/-- Block-diagonal blocking system combining the indexed family `seq`. -/
def combined : Blocking (Coords seq) (Rows seq) where
  coeff row := ((seq row.1).block.coeff row.2).comp (project seq row.1)
  slope row := (seq row.1).block.slope row.2
  offset row := (seq row.1).block.offset row.2
  monotone row := fun _ _ hh => (seq row.1).block.monotone row.2 (fun _ => hh _)
  positive row := (seq row.1).block.positive row.2
  individual := by
    rintro ⟨idx, coord⟩
    obtain ⟨row, weight, hw, he⟩ := (seq idx).block.individual coord
    refine ⟨⟨idx, row⟩, weight, hw, ?_⟩
    dsimp only
    rw [he]
    rfl

-- mono-type: Package bundles Coord and Row in Type
/-- The coordinate support of row `⟨idx, row⟩` in `combined seq` is the embedded support of
`row`. -/
theorem support_combined (idx : Index) (row : (seq idx).Row) :
    (combined seq).support ⟨idx, row⟩ =
      @Sigma.mk _ (fun i => (seq i).prog.Coord) idx '' (seq idx).block.support row := by
  classical
  let : DecidableEq (Coords seq) := Classical.typeDecidableEq _
  ext ⟨other, coord⟩
  by_cases he : other = idx
  · subst other
    have hh : project seq idx (Pi.single ⟨idx, coord⟩ 1) = Pi.single coord 1 := by
      ext target
      simp [project, Pi.single_apply]
    simp only [Blocking.support, combined, mem_ofPred_eq, LinearMap.comp_apply, mem_image,
      Sigma.mk.inj_iff, heq_eq_eq, true_and, exists_eq_right]
    exact not_congr (congrArg (fun dir => (seq idx).block.coeff row dir = 0) hh).to_iff
  · have hh : project seq idx (Pi.single ⟨other, coord⟩ 1) = 0 := by
      ext target
      simp [project, Ne.symm he]
    simp only [Blocking.support, combined, mem_ofPred_eq, LinearMap.comp_apply, mem_image,
      Sigma.mk.inj_iff, Ne.symm he, false_and, and_false, exists_false, iff_false, not_not]
    exact (congrArg ((seq idx).block.coeff row) hh).trans (map_zero _)

end Indexing

variable {Index : Type} [Fintype Index] (seq : Index → Package)

-- mono-type: Package bundles Coord and Row in Type
/-- Disjoint join of a finite indexed family of packages. -/
abbrev join : Package where
  prog := Program.join fun idx => (seq idx).prog
  Row := Rows seq
  block := combined seq

-- mono-type: Package.join bundles Coord in Type
/-- The coordinate size of `Package.join seq` is the sum of the component sizes. -/
theorem join_size : (join seq).size = ∑ idx, (seq idx).size := Fintype.card_sigma

-- mono-type: Package.join bundles Row in Type
/-- The row count of `Package.join seq` is the sum of the component row counts. -/
theorem join_rows : (join seq).rows = ∑ idx, (seq idx).rows := Fintype.card_sigma

-- mono-type: Package.join bundles Coord and Row in Type
/-- Row spans are unchanged by `Package.join`. -/
theorem join_span (idx : Index) (row : (seq idx).Row) :
    (join seq).span ⟨idx, row⟩ = (seq idx).span row := by
  unfold span join
  dsimp only
  rw [support_combined, Program.join_closure, ncard_image_of_injective _ sigma_mk_injective]

-- mono-type: Package.join bundles Coord and Row in Type
/-- Projecting an admissible point of `Package.join seq` onto any component yields an admissible
point of that component. -/
theorem join_admissible {limit : ℕ} {pt : Timed (Coords seq)}
    (hp : pt ∈ (join seq).region limit) (idx : Index) :
    projectPoint seq idx pt ∈ (seq idx).region limit := by
  obtain ⟨hf, usable, hv, hs, hd⟩ := hp
  let part := @Sigma.mk _ (fun i => (seq i).prog.Coord) idx ⁻¹' usable
  let tight := (seq idx).block.system.active (projectPoint seq idx pt)
  let small := (seq idx).block.nullspace tight part
  let big := (combined seq).nullspace ((combined seq).system.active pt) usable
  refine ⟨fun row => hf ⟨idx, row⟩, part, hv idx, ?_, ?_⟩
  · intro row hr coord hc
    apply hs ⟨idx, row⟩ hr
    change Sigma.mk idx coord ∈ (combined seq).support ⟨idx, row⟩
    rw [support_combined]
    exact ⟨coord, hc, rfl⟩
  have hm : ∀ dir ∈ small, embed seq idx dir ∈ big := by
    intro dir hh
    constructor
    · rintro ⟨other, coord⟩ hn
      change project seq other (embed seq idx dir) coord = 0
      by_cases he : other = idx
      · subst other
        rw [project_embed]
        exact hh.1 coord hn
      · rw [project_embed_ne seq he]
        rfl
    · apply (InequalitySystem.mem_directions _).mpr
      rintro ⟨other, row⟩ hr
      change (seq other).block.coeff row (project seq other (embed seq idx dir)) = 0
      by_cases he : other = idx
      · subst other
        rw [project_embed]
        exact (InequalitySystem.mem_directions _).mp hh.2 row hr
      · rw [project_embed_ne seq he, map_zero]
  have hi : Function.Injective ((embed seq idx).restrict hm) := by
    intro first last he
    apply Subtype.ext
    have hh := congrArg (fun v : big => project seq idx v.val) he
    simpa [project_embed] using hh
  exact ⟨inferInstance, (LinearMap.finrank_le_finrank_of_injective hi).trans hd.2⟩

end Package
end Cslib.Polyhedra.Hirsch
