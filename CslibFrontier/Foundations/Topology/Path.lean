/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Topology.Path
public import Mathlib.Topology.Subpath
import Mathlib.Tactic.Linarith

/-!
# Concatenating paths

Two injective paths joined at a common endpoint form an injective path
when their ranges meet only at that endpoint. Set membership away from an
outer endpoint survives concatenation when the other path lies entirely in the set.

A concatenation of three successive subpaths is homotopic to the direct
subpath through the range of the original path. Composing homotopies that
stay in a set preserves this confinement.
-/

public section

namespace Cslib.ForMathlib

/-- Concatenation stays in a set away from the source if the first path has this
property and the second path stays in the set throughout. -/
theorem Path.trans_mem_of_ne_zero {X : Type*} [TopologicalSpace X] {x y z : X}
    {p : Path x y} {q : Path y z} {s : Set X}
    (hp : ∀ u : unitInterval, u ≠ 0 → p u ∈ s) (hq : ∀ u, q u ∈ s)
    {t : unitInterval} (ht : t ≠ 0) : (p.trans q) t ∈ s := by
  rw [Path.trans_apply]
  split
  · apply hp
    intro he
    apply ht
    apply Subtype.ext
    have h := congrArg Subtype.val he
    change 2 * (t : ℝ) = 0 at h
    change (t : ℝ) = 0
    linarith only [h]
  · exact hq _

/-- Concatenation stays in a set away from the target if the second path has this
property and the first path stays in the set throughout. -/
theorem Path.trans_mem_of_ne_one {X : Type*} [TopologicalSpace X] {x y z : X}
    {p : Path x y} {q : Path y z} {s : Set X}
    (hp : ∀ u, p u ∈ s) (hq : ∀ u : unitInterval, u ≠ 1 → q u ∈ s)
    {t : unitInterval} (ht : t ≠ 1) : (p.trans q) t ∈ s := by
  have h : (q.symm.trans p.symm) (unitInterval.symm t) ∈ s :=
    Path.trans_mem_of_ne_zero
      (fun u hu => hq (unitInterval.symm u) (fun he => hu (unitInterval.symm_eq_one.mp he)))
      (fun u => hp (unitInterval.symm u)) (fun he => ht (unitInterval.symm_eq_zero.mp he))
  rw [← Path.trans_symm] at h
  change (p.trans q) (unitInterval.symm (unitInterval.symm t)) ∈ s at h
  rwa [unitInterval.symm_symm] at h

/-- Concatenating injective paths whose ranges meet only at the common endpoint
gives an injective path. -/
theorem Path.trans_injective_of_contact {X : Type*} [TopologicalSpace X] {x y z : X}
    {p : Path x y} {q : Path y z} (hp : Function.Injective p) (hq : Function.Injective q)
    (hcontact : ∀ w ∈ Set.range p, w ∈ Set.range q → w = y) :
    Function.Injective (p.trans q) := by
  have ordered (s t : unitInterval) (hst : (s : ℝ) ≤ t) (he : (p.trans q) s = (p.trans q) t) :
      s = t := by
    rw [Path.trans_apply, Path.trans_apply] at he
    split_ifs at he with hs ht ht
    · have ht' := congrArg Subtype.val (hp he)
      apply Subtype.ext
      change 2 * (s : ℝ) = 2 * (t : ℝ) at ht'
      linarith
    · have hw := hcontact _ ⟨_, he⟩ ⟨_, rfl⟩
      have ht' := congrArg Subtype.val (hq (hw.trans q.source.symm))
      change 2 * (t : ℝ) - 1 = 0 at ht'
      linarith [not_le.mp ht]
    · exact (hs (hst.trans ht)).elim
    · have ht' := congrArg Subtype.val (hq he)
      apply Subtype.ext
      change 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 at ht'
      linarith
  intro s t he
  exact (le_total (s : ℝ) t).elim (fun hst => ordered s t hst he)
    (fun hts => (ordered t s hts he.symm).symm)

/-! ### Path homotopies confined to a range -/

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

end Cslib.ForMathlib
