/-
Copyright (c) 2026 OpenAI, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.RegularSystem
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Perturbation

/-!
# Generic right-hand side perturbations and active-pattern stability

Studies affine perturbations `base + lin param` of the right-hand side of a fixed
`Cslib.Polyhedra.InequalitySystem`:

* `Cslib.Polyhedra.InequalitySystem.generic_assign`: generic right-hand sides along an affine
  parameter map form an open dense set.
* `Cslib.Polyhedra.InequalitySystem.Generic.regular`,
  `Cslib.Polyhedra.InequalitySystem.Generic.required`: consequences of genericity for regularity
  and active-set inclusion at vertices.
* `Cslib.Polyhedra.InequalitySystem.stable_patterns`: determining active row sets that are
  unrealizable at `rhs` remain unrealizable in a neighborhood of `rhs`.

## Main definitions

* `Cslib.Polyhedra.InequalitySystem.assign`: replace the right-hand side of an inequality system.
* `Cslib.Polyhedra.InequalitySystem.Generic`: genericity of a right-hand side relative to a linear
  parameter map `lin`.

## Main results

* `Cslib.Polyhedra.InequalitySystem.generic_assign`: open density of generic parameter values.
* `Cslib.Polyhedra.InequalitySystem.open_generic`: openness of generic right-hand sides.
* `Cslib.Polyhedra.InequalitySystem.determining`,
  `Cslib.Polyhedra.InequalitySystem.stable_patterns`: linear recovery from a determining active
  row set and local stability of non-realizability.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Generic` of [OpenAI2026Hirsch] (source revision `3344da5`).
Internal helpers `generic_affine` and `closed_determining` are `private`.

## References

* [OpenAI2026Hirsch]
-/

@[expose] public section

noncomputable section

open Set Filter Module
open scoped Topology

namespace Cslib.Polyhedra

/-- A finite conjunction of open dense predicates on a topological space is open and dense. -/
theorem Hirsch.generic_all {Param Index : Type*} [TopologicalSpace Param] [Finite Index]
    {prop : Index → Param → Prop}
    (hh : ∀ idx, IsOpen {pt | prop idx pt} ∧ Dense {pt | prop idx pt}) :
    IsOpen {pt | ∀ idx, prop idx pt} ∧ Dense {pt | ∀ idx, prop idx pt} := by
  classical
  let := Fintype.ofFinite Index
  have hfin : ∀ s : Finset Index,
      IsOpen {pt | ∀ idx ∈ s, prop idx pt} ∧ Dense {pt | ∀ idx ∈ s, prop idx pt} := fun s =>
    Finset.induction_on s (by simp [dense_univ]) fun a s _ ih => by
      convert And.intro ((hh a).1.inter ih.1) ((hh a).2.inter_of_isOpen_left ih.2 (hh a).1)
        using 2 <;> ext <;> simp
  simpa using hfin Finset.univ

variable {Space Param Row : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [FiniteDimensional ℝ Space] [NormedAddCommGroup Param] [NormedSpace ℝ Param]
  [FiniteDimensional ℝ Param] [Finite Row]

private theorem generic_affine (lin : Param →ₗ[ℝ] Space) (base : Space) (sub : Submodule ℝ Space) :
    IsOpen {param | base + lin param ∈ sub → ∀ dir, lin dir ∈ sub} ∧
    Dense {param | base + lin param ∈ sub → ∀ dir, lin dir ∈ sub} := by
  by_cases hh : ∀ dir, lin dir ∈ sub
  · simp [hh]
  have he : {param | base + lin param ∈ sub → ∀ dir, lin dir ∈ sub} =
      ((fun param => base + lin param) ⁻¹' (sub : Set Space))ᶜ := Set.ext fun _ => by simp [hh]
  rw [he]
  refine ⟨(sub.isClosed_of_finiteDimensional.preimage
    (continuous_const.add lin.continuous_of_finiteDimensional)).isOpen_compl,
    interior_eq_empty_iff_dense_compl.mp <| by_contra fun hn => ?_⟩
  obtain ⟨pt, hp⟩ := ne_empty_iff_nonempty.mp hn
  have hm : base + lin pt ∈ sub := (interior_subset hp : pt ∈ _)
  have ht : Tendsto (fun dir => pt + dir) (𝓝 (0 : Param)) (𝓝 pt) := by
    simpa using (continuous_const_add pt).tendsto (0 : Param)
  have hint : (interior (sub.comap lin : Set Param)).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.mpr <|
      (ht.eventually (mem_interior_iff_mem_nhds.mp hp)).mono fun dir hd => by
        simpa [map_add, ← add_assoc] using sub.sub_mem hd hm⟩
  exact hh (Submodule.eq_top_iff'.mp ((sub.comap lin).eq_top_of_nonempty_interior' hint))

namespace InequalitySystem

variable (sys : InequalitySystem Space Row)

/-- Replace the right-hand side of `sys` with `rhs` while keeping the normals unchanged. -/
def assign (rhs : Row → ℝ) : InequalitySystem Space Row := ⟨sys.normal, rhs⟩

/-- A right-hand side `rhs` is generic with respect to `lin` when every subset of rows active at
some point can be shifted arbitrarily in the image of `lin`. -/
def Generic (lin : Param →ₗ[ℝ] (Row → ℝ)) (rhs : Row → ℝ) : Prop :=
  ∀ rows : Set Row, (∃ pt, rows ⊆ (sys.assign rhs).active pt) →
    ∀ dir, ∃ shift, ∀ row ∈ rows, sys.normal row shift = lin dir row

/-- Parameters `pt` making `base + lin pt` generic for `sys` form an open dense set. -/
theorem generic_assign (lin : Param →ₗ[ℝ] (Row → ℝ)) (base : Row → ℝ) :
    IsOpen {pt | sys.Generic lin (base + lin pt)} ∧
      Dense {pt | sys.Generic lin (base + lin pt)} := by
  let := Fintype.ofFinite Row
  exact Hirsch.generic_all fun rows =>
    generic_affine lin base (Hirsch.Data.consistent (Hirsch.Data.ofSystem sys).1 rows)

omit [FiniteDimensional ℝ Space] [FiniteDimensional ℝ Param] [Finite Row] in
/-- A generic right-hand side for a surjective parameter map yields a regular inequality system. -/
theorem Generic.regular {sys : InequalitySystem Space Row} {lin : Param →ₗ[ℝ] (Row → ℝ)} {rhs}
    (hg : sys.Generic lin rhs) (hs : Function.Surjective lin) : (sys.assign rhs).IsRegular :=
  fun point _ values =>
    let ⟨dir, hd⟩ := hs values
    hd ▸ hg _ ⟨point, Subset.rfl⟩ dir

omit [FiniteDimensional ℝ Param] in
/-- The set of right-hand sides generic with respect to `lin` is open. -/
theorem open_generic (lin : Param →ₗ[ℝ] (Row → ℝ)) : IsOpen {rhs | sys.Generic lin rhs} := by
  unfold Generic
  rw [ofPred_forall]
  refine isOpen_iInter_of_finite fun rows => ?_
  let sub := Hirsch.Data.consistent (Hirsch.Data.ofSystem sys).1 rows
  by_cases he : ∀ dir, lin dir ∈ sub
  · convert isOpen_univ using 1
    exact eq_univ_of_forall fun _ _ => he
  · convert sub.isClosed_of_finiteDimensional.isOpen_compl using 1
    ext rhs
    exact ⟨fun h hm => he (h hm), fun h hm => (h hm).elim⟩

omit [FiniteDimensional ℝ Space] [FiniteDimensional ℝ Param] [Finite Row] in
/-- At a generic right-hand side, any active row that can be varied independently of all other rows
must belong to any determining subset of the active rows. -/
theorem Generic.required {sys : InequalitySystem Space Row} {lin : Param →ₗ[ℝ] (Row → ℝ)} {rhs}
    (hg : sys.Generic lin rhs) {point : Space} {rows : Set Row}
    (hs : rows ⊆ (sys.assign rhs).active point) (hd : sys.directions rows = ⊥)
    {row : Row} (hr : row ∈ (sys.assign rhs).active point)
    (free : ∃ dir, lin dir row ≠ 0 ∧ ∀ other ≠ row, lin dir other = 0) : row ∈ rows := by
  by_contra hn
  obtain ⟨dir, hne, hf⟩ := free
  obtain ⟨delta, he⟩ := hg _ ⟨point, Subset.rfl⟩ dir
  have hz : delta = 0 := (Submodule.mem_bot ℝ).mp <| hd ▸ sys.mem_directions.mpr fun other hh =>
    (he other (hs hh)).trans (hf other fun eqn => hn (eqn ▸ hh))
  exact hne ((map_zero (sys.normal row)).symm.trans (hz ▸ he row hr)).symm

omit [FiniteDimensional ℝ Space] [Finite Row] in
/-- If a row set has trivial direction space, a linear map recovers the unique point at which those
rows are active from the right-hand side vector. -/
theorem determining (rows : Set Row) (hd : sys.directions rows = ⊥) :
    ∃ solve : (Row → ℝ) →ₗ[ℝ] Space,
      ∀ rhs point, rows ⊆ (sys.assign rhs).active point → solve rhs = point :=
  let ⟨inv, hi⟩ :=
    (sys.evaluation rows).exists_leftInverse_of_injective (by rw [ker_evaluation, hd])
  ⟨inv.comp (LinearMap.funLeft ℝ ℝ Subtype.val), fun rhs point hh =>
    (congrArg inv (funext fun row => (hh row.property).symm)).trans (DFunLike.congr_fun hi point)⟩

private theorem closed_determining (rows : Set Row) (hd : sys.directions rows = ⊥) :
    IsClosed {rhs | ((sys.assign rhs).locus rows).Nonempty} := by
  obtain ⟨solve, hs⟩ := sys.determining rows hd
  have he : {rhs | ((sys.assign rhs).locus rows).Nonempty} =
      {rhs | (∀ row, rhs row ≤ sys.normal row (solve rhs)) ∧
        ∀ row ∈ rows, sys.normal row (solve rhs) = rhs row} :=
    Set.ext fun rhs => ⟨fun ⟨point, hp⟩ => by
      rw [mem_ofPred_eq, hs rhs point hp.2]
      exact hp, fun hh => ⟨solve rhs, hh⟩⟩
  rw [he]
  simp only [ofPred_and, ofPred_forall]
  have hc := fun row =>
    (sys.normal row).continuous_of_finiteDimensional.comp solve.continuous_of_finiteDimensional
  exact (isClosed_iInter fun row => isClosed_le (continuous_apply row) (hc row)).inter
    (isClosed_iInter fun row =>
      isClosed_iInter fun _ => isClosed_eq (hc row) (continuous_apply row))

/-- Every sufficiently close right-hand side only realizes determining row patterns that are
already realized at `rhs`. -/
theorem stable_patterns (rhs : Row → ℝ) : ∀ᶠ other in 𝓝 rhs,
    ∀ rows : Set Row, sys.directions rows = ⊥ → ((sys.assign other).locus rows).Nonempty →
      ((sys.assign rhs).locus rows).Nonempty :=
  eventually_all.mpr fun rows => open Classical in
    if hd : sys.directions rows = ⊥ then
      if hh : ((sys.assign rhs).locus rows).Nonempty then Eventually.of_forall fun _ _ _ => hh
      else Filter.Eventually.mono ((sys.closed_determining rows hd).isOpen_compl.mem_nhds hh)
        fun _ hn _ he => (hn he).elim
    else Eventually.of_forall fun _ hh => (hd hh).elim

end InequalitySystem
end Cslib.Polyhedra
