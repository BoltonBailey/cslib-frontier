/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Stability

/-!
# Blocking systems, time slices, thin loci, and roof-capped polytopes

Models the time-varying monotone inequality systems (`Cslib.Polyhedra.Hirsch.Blocking`) that
underlie the finite-scale crossing construction of [OpenAI2026Hirsch]:

* `Cslib.Polyhedra.Hirsch.Blocking.slice`, `Cslib.Polyhedra.Hirsch.Blocking.system`: the spatial
  inequality system at fixed time `t` and the spacetime system on `Timed Coord = ℝ × Vec Coord`.
* `Cslib.Polyhedra.Hirsch.Blocking.thin`, `Cslib.Polyhedra.Hirsch.Blocking.thin_iff`: spacetime
  points whose time-slice active face has affine dimension at most `limit`.
* `Cslib.Polyhedra.Hirsch.Blocking.capped`, `Cslib.Polyhedra.Hirsch.Blocking.compact_capped`,
  `Cslib.Polyhedra.Hirsch.Blocking.strict_witnesses`,
  `Cslib.Polyhedra.Hirsch.Blocking.thin_of_capped`: capping a blocking system with a time slab
  `[-margin, 1 + margin]` and a coordinate-sum roof produces a compact, strictly feasible system
  whose low-dimensional faces lie in `thin (moves + 1)`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Vec`, `Cslib.Polyhedra.Hirsch.Timed`: spatial and spacetime vectors.
* `Cslib.Polyhedra.Hirsch.Blocking`: monotone, positive, coordinate-bounding time-varying
  inequality family.
* `Cslib.Polyhedra.Hirsch.Blocking.slice`, `Cslib.Polyhedra.Hirsch.Blocking.system`,
  `Cslib.Polyhedra.Hirsch.Blocking.thin`, `Cslib.Polyhedra.Hirsch.Blocking.capped`.

## Main results

* `Cslib.Polyhedra.Hirsch.Blocking.thin_iff`: characterization of `thin` via slice face dimension.
* `Cslib.Polyhedra.Hirsch.Blocking.strict_witnesses`,
  `Cslib.Polyhedra.Hirsch.Blocking.compact_capped`,
  `Cslib.Polyhedra.Hirsch.Blocking.thin_of_capped`: strict feasibility, compactness, and thinness
  of low-dimensional faces of the capped system.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Blocking` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set Module

namespace Cslib.Polyhedra.Hirsch

/-- Real coordinate vectors indexed by `Coord`. -/
abbrev Vec (Coord : Type*) := Coord → ℝ

/-- Spacetime points `(time, vec)` with a scalar time coordinate and a spatial vector. -/
abbrev Timed (Coord : Type*) := ℝ × Vec Coord

/-- A time-varying monotone linear inequality family `slope r * t + offset r ≤ coeff r x` whose
rows bound each coordinate individually from below. -/
structure Blocking (Coord Row : Type*) where
  /-- Spatial linear functional for each row. -/
  coeff : Row → Vec Coord →ₗ[ℝ] ℝ
  /-- Time slope for each row. -/
  slope : Row → ℝ
  /-- Constant offset for each row. -/
  offset : Row → ℝ
  /-- Every row functional is coordinatewise monotone. -/
  monotone : ∀ row, Monotone (coeff row)
  /-- Every row functional is strictly positive on the all-ones vector. -/
  positive : ∀ row, 0 < coeff row 1
  /-- Every coordinate has a positive-weight lower-bound row. -/
  individual : ∀ coord, ∃ row, ∃ weight : ℝ, 0 < weight ∧
    coeff row = weight • LinearMap.proj coord

namespace Blocking

variable {Coord Row : Type*} (block : Blocking Coord Row)

/-- The spatial inequality system obtained by fixing time to `time`. -/
def slice (time : ℝ) : InequalitySystem (Vec Coord) Row :=
  ⟨block.coeff, fun row => block.slope row * time + block.offset row⟩

/-- The combined spacetime inequality system `offset r ≤ coeff r x - slope r * t`. -/
def system : InequalitySystem (Timed Coord) Row :=
  ⟨fun row => (block.coeff row).comp (LinearMap.snd ℝ _ _) -
    block.slope row • LinearMap.fst ℝ _ _, block.offset⟩

/-- A spacetime point lies in `block.system.body` iff its spatial part lies in its time slice. -/
theorem mem_slice (pt : Timed Coord) :
    pt.2 ∈ (block.slice pt.1).body ↔ pt ∈ block.system.body := by
  simp [slice, system, InequalitySystem.body, le_sub_iff_add_le, add_comm]

/-- Active rows at a spacetime point coincide with active rows in its time slice. -/
theorem active_slice (pt : Timed Coord) :
    (block.slice pt.1).active pt.2 = block.system.active pt := by
  ext row
  simp [slice, system, InequalitySystem.active, sub_eq_iff_eq_add, add_comm]

/-- Spacetime points whose time-slice tangent space is finite-dimensional with dimension at most
`limit`. -/
def thin (limit : ℕ) : Set (Timed Coord) :=
  {pt ∈ block.system.body |
    FiniteDimensional ℝ ((block.slice pt.1).directions (block.system.active pt)) ∧
    finrank ℝ ((block.slice pt.1).directions (block.system.active pt)) ≤ limit}

/-- A point lies in `block.thin limit` iff its spatial part lies in a face of its time slice of
affine dimension at most `limit`. -/
theorem thin_iff [Finite Row] [Finite Coord] (limit : ℕ) (pt : Timed Coord) :
    pt ∈ block.thin limit ↔ ∃ face, IsPolytopeFace (block.slice pt.1).body face ∧
      pt.2 ∈ face ∧ affineDim face ≤ limit := by
  let sys := block.slice pt.1
  change pt ∈ block.system.body ∧
    FiniteDimensional ℝ (sys.directions (block.system.active pt)) ∧
    finrank ℝ (sys.directions (block.system.active pt)) ≤ limit ↔ _
  rw [← mem_slice, ← active_slice]
  constructor
  · rintro ⟨hp, _, hd⟩
    refine ⟨sys.locus (sys.active pt.2), sys.isPolytopeFace_locus _, ⟨hp, Subset.rfl⟩, ?_⟩
    rw [affineDim, InequalitySystem.vectorSpan_active hp]
    exact hd
  · rintro ⟨face, hf, hp, hd⟩
    have hm := hf.1.subset hp
    refine ⟨hm, inferInstance, ?_⟩
    rw [← InequalitySystem.vectorSpan_active hm]
    exact (Submodule.finrank_mono
      (vectorSpan_mono ℝ (InequalitySystem.locus_minimal hf.1 hp))).trans hd

variable [Fintype Coord]

/-- Cap `block.system` with a coordinate-sum roof `∑ idx, x idx ≤ roof` and a time slab
`-margin ≤ t ≤ 1 + margin`. -/
def capped (margin roof : ℝ) : InequalitySystem (Timed Coord) (Row ⊕ Option Bool) where
  normal
    | .inl row => block.system.normal row
    | .inr none => -(∑ idx, LinearMap.proj idx).comp (LinearMap.snd ℝ _ _)
    | .inr (some false) => LinearMap.fst ℝ _ _
    | .inr (some true) => -LinearMap.fst ℝ _ _
  rhs
    | .inl row => block.system.rhs row
    | .inr none => -roof
    | .inr (some false) => -margin
    | .inr (some true) => -(1 + margin)

/-- Membership in the body of the capped system. -/
theorem mem_capped {margin roof : ℝ} {pt : Timed Coord} :
    pt ∈ (block.capped margin roof).body ↔ pt ∈ block.system.body ∧
      pt.1 ∈ Icc (-margin) (1 + margin) ∧ ∑ idx, pt.2 idx ≤ roof := by
  constructor
  · intro hp
    refine ⟨fun row => hp (.inl row),
      ⟨hp (.inr (some false)), neg_le_neg_iff.mp (hp (.inr (some true)))⟩, ?_⟩
    simpa [LinearMap.sum_apply] using neg_le_neg_iff.mp (hp (.inr none))
  · rintro ⟨hp, ⟨hl, hu⟩, ht⟩ (row | (_ | (_ | _)))
    · exact hp row
    · simpa [capped, LinearMap.sum_apply] using neg_le_neg ht
    · exact hl
    · exact neg_le_neg hu

/-- For every `margin > 0`, there exist a roof and spatial vector strictly feasible for the capped
system at every time in `[0, 1]`. -/
theorem strict_witnesses [Finite Row] {margin : ℝ} (hm : 0 < margin) :
    ∃ roof vec, ∀ time ∈ Icc (0 : ℝ) 1,
      (Data.ofSystem (block.capped margin roof)).Strict (time, vec) := by
  obtain ⟨level, hl⟩ := (Set.finite_range
    (fun row => (|block.slope row| + block.offset row) / block.coeff row 1)).bddAbove
  let vec : Vec Coord := (level + 1) • 1
  refine ⟨(∑ idx, vec idx) + 1, vec, ?_⟩
  rintro time ⟨ht, hu⟩ (row | (_ | (_ | _)))
  · change block.offset row < block.coeff row vec - block.slope row * time
    have hc := (div_le_iff₀ (block.positive row)).mp (hl (mem_range_self row))
    have hs := (mul_le_mul_of_nonneg_right (le_abs_self (block.slope row)) ht).trans
      (mul_le_of_le_one_right (abs_nonneg _) hu)
    rw [show vec = _ from rfl, map_smul, smul_eq_mul]
    linarith [block.positive row]
  · change -((∑ idx, vec idx) + 1) < -(∑ idx, LinearMap.proj (R := ℝ) idx) vec
    simp only [LinearMap.sum_apply, LinearMap.proj_apply]
    linarith
  · change -margin < time
    linarith
  · change -(1 + margin) < -time
    linarith

/-- The body of the roof-and-time capped blocking system is compact. -/
theorem compact_capped (margin roof : ℝ) : IsCompact (block.capped margin roof).body := by
  classical
  choose row weight hw he using block.individual
  let lower := fun idx =>
    (block.offset (row idx) - |block.slope (row idx)| * (1 + margin)) / weight idx
  let upper := fun idx => roof - ∑ other ∈ Finset.univ.erase idx, lower other
  apply (isCompact_Icc (a := (-margin, lower)) (b := (1 + margin, upper))).of_isClosed_subset
    (block.capped margin roof).isClosed_body
  intro pt hp
  obtain ⟨hf, ht, hu⟩ := block.mem_capped.mp hp
  have hl : lower ≤ pt.2 := by
    intro idx
    apply (div_le_iff₀ (hw idx)).mpr
    have hh := (block.mem_slice pt).mpr hf (row idx)
    change block.slope (row idx) * pt.1 + block.offset (row idx) ≤ block.coeff (row idx) pt.2 at hh
    rw [he idx, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at hh
    have hab : |pt.1| ≤ 1 + margin := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hv := mul_le_mul_of_nonneg_left hab (abs_nonneg (block.slope (row idx)))
    rw [← abs_mul] at hv
    linarith [neg_abs_le (block.slope (row idx) * pt.1)]
  refine ⟨⟨ht.1, hl⟩, ht.2, fun idx => ?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ.erase idx) (fun other _ => hl other)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)] at hu
  change pt.2 idx ≤ roof - _
  linarith

/-- Any point on a face of dimension at most `moves` of the capped system lies in
`block.thin (moves + 1)` (adding at most one dimension for the coordinate-sum roof). -/
theorem thin_of_capped {margin roof : ℝ} {moves : ℕ} {rows : Set (Row ⊕ Option Bool)}
    {pt : Timed Coord} (hp : pt ∈ (block.capped margin roof).locus rows)
    (hd : (block.capped margin roof).lowDim moves rows) :
    pt ∈ block.thin (moves + 1) := by
  let dirs := (block.slice pt.1).directions (block.system.active pt)
  let sumLin : Vec Coord →ₗ[ℝ] ℝ := ∑ idx, LinearMap.proj idx
  let sumDir := sumLin.domRestrict dirs
  let embed := (LinearMap.inr ℝ ℝ (Vec Coord)).comp dirs.subtype
  have hmap : ∀ dir ∈ sumDir.ker, embed dir ∈ (block.capped margin roof).directions rows := by
    intro dir hz
    apply (InequalitySystem.mem_directions _).mpr
    rintro (row | (_ | (_ | _))) hr
    · have ha : row ∈ block.system.active pt := hp.2 hr
      have hh := ((block.slice pt.1).mem_directions.mp dir.property) row ha
      change block.coeff row dir.val - block.slope row * 0 = 0
      simpa [slice] using hh
    · change -sumLin dir.val = 0
      exact neg_eq_zero.mpr hz
    · rfl
    · exact neg_zero
  have hi : Function.Injective (embed.restrict hmap) := by
    intro first last he
    exact Subtype.ext (Subtype.ext (congrArg (fun v => v.val.2) he))
  have hk := (LinearMap.finrank_le_finrank_of_injective hi).trans hd
  have hr : finrank ℝ sumDir.range ≤ 1 := by simpa using sumDir.range.finrank_le
  have he := sumDir.finrank_range_add_finrank_ker
  refine ⟨(block.mem_capped.mp hp.1).1, inferInstance, ?_⟩
  change finrank ℝ dirs ≤ moves + 1
  omega

end Blocking
end Cslib.Polyhedra.Hirsch
