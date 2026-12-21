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
  simp only [thin, mem_ofPred_eq]
  rw [← mem_slice, ← active_slice]
  refine ⟨fun ⟨hp, _, hd⟩ => ⟨_, (block.slice pt.1).isPolytopeFace_locus _, ⟨hp, Subset.rfl⟩, ?_⟩,
    fun ⟨face, hf, hp, hd⟩ => ⟨hf.1.subset hp, inferInstance, ?_⟩⟩
  · rwa [affineDim, InequalitySystem.vectorSpan_active hp]
  · rw [← InequalitySystem.vectorSpan_active (hf.1.subset hp)]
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
      pt.1 ∈ Icc (-margin) (1 + margin) ∧ ∑ idx, pt.2 idx ≤ roof :=
  ⟨fun hp => ⟨fun row => hp (.inl row),
      ⟨hp (.inr (some false)), neg_le_neg_iff.mp (hp (.inr (some true)))⟩,
      by simpa [LinearMap.sum_apply] using neg_le_neg_iff.mp (hp (.inr none))⟩,
    fun ⟨hp, ⟨hl, hu⟩, ht⟩ => fun
      | .inl row => hp row
      | .inr none => by simpa [capped, LinearMap.sum_apply] using neg_le_neg ht
      | .inr (some false) => hl
      | .inr (some true) => neg_le_neg hu⟩

/-- For every `margin > 0`, there exist a roof and spatial vector strictly feasible for the capped
system at every time in `[0, 1]`. -/
theorem strict_witnesses [Finite Row] {margin : ℝ} (hm : 0 < margin) :
    ∃ roof vec, ∀ time ∈ Icc (0 : ℝ) 1,
      (Data.ofSystem (block.capped margin roof)).Strict (time, vec) := by
  obtain ⟨level, hl⟩ := (Set.finite_range
    (fun row => (|block.slope row| + block.offset row) / block.coeff row 1)).bddAbove
  let vec : Vec Coord := (level + 1) • 1
  refine ⟨(∑ idx, vec idx) + 1, vec, fun time ⟨ht, hu⟩ => fun
    | .inl row => by
      simp only [Data.ofSystem, capped, system, LinearMap.coe_toContinuousLinearMap',
        LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.smul_apply,
        LinearMap.fst_apply, smul_eq_mul, vec, map_smul]
      have hc := (div_le_iff₀ (block.positive row)).mp (hl (mem_range_self row))
      have hs := (mul_le_mul_of_nonneg_right (le_abs_self (block.slope row)) ht).trans
        (mul_le_of_le_one_right (abs_nonneg _) hu)
      linarith [block.positive row]
    | .inr none => by
      simp only [Data.ofSystem, capped, LinearMap.coe_toContinuousLinearMap', LinearMap.neg_apply,
        LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.sum_apply, LinearMap.proj_apply]
      linarith
    | .inr (some false) => by
      simpa only [Data.ofSystem, capped, LinearMap.coe_toContinuousLinearMap',
        LinearMap.fst_apply] using show -margin < time by linarith
    | .inr (some true) => by
      simpa only [Data.ofSystem, capped, LinearMap.coe_toContinuousLinearMap',
        LinearMap.neg_apply, LinearMap.fst_apply] using show -(1 + margin) < -time by linarith⟩

/-- The body of the roof-and-time capped blocking system is compact. -/
theorem compact_capped (margin roof : ℝ) : IsCompact (block.capped margin roof).body := by
  classical
  choose row weight hw he using block.individual
  let lower idx :=
    (block.offset (row idx) - |block.slope (row idx)| * (1 + margin)) / weight idx
  let upper idx := roof - ∑ other ∈ Finset.univ.erase idx, lower other
  refine (isCompact_Icc (a := (-margin, lower)) (b := (1 + margin, upper))).of_isClosed_subset
    (block.capped margin roof).isClosed_body fun pt hp => ?_
  obtain ⟨hf, ht, hu⟩ := block.mem_capped.mp hp
  have hl : lower ≤ pt.2 := fun idx => (div_le_iff₀ (hw idx)).mpr <| by
    have hh := (block.mem_slice pt).mpr hf (row idx)
    simp only [slice, he idx, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul] at hh
    have hv := mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩ : |pt.1| ≤ 1 + margin)
      (abs_nonneg (block.slope (row idx)))
    rw [← abs_mul] at hv
    linarith [neg_abs_le (block.slope (row idx) * pt.1)]
  refine ⟨⟨ht.1, hl⟩, ht.2, fun idx => ?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ.erase idx) fun other _ => hl other
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)] at hu
  dsimp only [upper]
  linarith

/-- Any point on a face of dimension at most `moves` of the capped system lies in
`block.thin (moves + 1)` (adding at most one dimension for the coordinate-sum roof). -/
theorem thin_of_capped {margin roof : ℝ} {moves : ℕ} {rows : Set (Row ⊕ Option Bool)}
    {pt : Timed Coord} (hp : pt ∈ (block.capped margin roof).locus rows)
    (hd : (block.capped margin roof).lowDim moves rows) :
    pt ∈ block.thin (moves + 1) := by
  let dirs := (block.slice pt.1).directions (block.system.active pt)
  let sumDir := (∑ idx, LinearMap.proj (R := ℝ) idx).domRestrict dirs
  let embed := (LinearMap.inr ℝ ℝ (Vec Coord)).comp dirs.subtype
  have hmap : ∀ dir ∈ sumDir.ker, embed dir ∈ (block.capped margin roof).directions rows :=
    fun dir hz => (InequalitySystem.mem_directions _).mpr fun
      | .inl row, hr => by
        simpa only [capped, system, slice, embed, LinearMap.sub_apply, LinearMap.comp_apply,
          LinearMap.snd_apply, LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.inr_apply,
          Submodule.coe_subtype, smul_eq_mul, mul_zero, sub_zero] using
          ((block.slice pt.1).mem_directions.mp dir.property) row (hp.2 hr)
      | .inr none, _ => by
        simpa only [capped, embed, sumDir, LinearMap.neg_apply, LinearMap.comp_apply,
          LinearMap.snd_apply, LinearMap.inr_apply, LinearMap.domRestrict_apply,
          Submodule.coe_subtype, neg_eq_zero] using LinearMap.mem_ker.mp hz
      | .inr (some false), _ => rfl
      | .inr (some true), _ => neg_zero
  have hi : Function.Injective (embed.restrict hmap) :=
    fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun v => v.val.2) he))
  have hk := (LinearMap.finrank_le_finrank_of_injective hi).trans hd
  have hr : finrank ℝ sumDir.range ≤ 1 := by simpa using sumDir.range.finrank_le
  exact ⟨(block.mem_capped.mp hp.1).1, inferInstance,
    ((add_comm ..).trans sumDir.finrank_range_add_finrank_ker).symm.trans_le
      (Nat.add_le_add hk hr)⟩

end Blocking
end Cslib.Polyhedra.Hirsch
