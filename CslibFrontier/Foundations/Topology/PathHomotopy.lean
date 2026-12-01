/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Topology.Subpath

/-!
# Path homotopies confined to a range

A concatenation of three successive subpaths is homotopic to the direct
subpath through the range of the original path. Composing homotopies that
stay in a set preserves this confinement.
-/

public section

/-- Concatenating two homotopies in the same set stays in that set. -/
theorem Path.Homotopy.trans_mem {X : Type*} [TopologicalSpace X]
    {a b : X} {p q r : Path a b} (H : p.Homotopy q) (J : q.Homotopy r) {U : Set X}
    (hH : ∀ st, H st ∈ U) (hJ : ∀ st, J st ∈ U) (st : unitInterval × unitInterval) :
    (H.trans J) st ∈ U := by
  rw [Path.Homotopy.trans_apply]
  split
  · exact hH _
  · exact hJ _

/-- Applying homotopies to both pieces of a concatenated path stays in their common set. -/
theorem Path.Homotopy.hcomp_mem {X : Type*} [TopologicalSpace X]
    {a b c : X} {p p' : Path a b} {q q' : Path b c} (H : p.Homotopy p') (J : q.Homotopy q')
    {U : Set X} (hH : ∀ st, H st ∈ U) (hJ : ∀ st, J st ∈ U)
    (st : unitInterval × unitInterval) : (H.hcomp J) st ∈ U := by
  rw [Path.Homotopy.hcomp_apply]
  split
  · exact hH _
  · exact hJ _

/-- Three consecutive subpaths are homotopic rel endpoints to the direct subpath
through the range of the original path. -/
theorem Path.exists_homotopy_three_subpaths {X : Type*} [TopologicalSpace X]
    {a b : X} (p : Path a b) (s t u v : unitInterval) :
    ∃ H : (((p.subpath s t).trans (p.subpath t u)).trans (p.subpath u v)).Homotopy
        (p.subpath s v),
      Set.range H ⊆ Set.range p := by
  let f (w : unitInterval) : ↥(Set.range p) := ⟨p w, Set.mem_range_self w⟩
  let q : Path (f 0) (f 1) := ⟨⟨f, p.continuous.subtype_mk _⟩, rfl, rfl⟩
  let j : C(↥(Set.range p), X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let J := ((Path.Homotopy.subpathTransSubpath q s t u).hcomp
    (Path.Homotopy.refl (q.subpath u v))).trans (Path.Homotopy.subpathTransSubpath q s u v)
  have h₀ : (((q.subpath s t).trans (q.subpath t u)).trans (q.subpath u v)).map j.continuous =
      ((p.subpath s t).trans (p.subpath t u)).trans (p.subpath u v) := by
    rw [Path.map_trans, Path.map_trans]
    rfl
  refine ⟨(J.map j).cast h₀ rfl, ?_⟩
  rintro _ ⟨w, rfl⟩
  exact (J w).property
