/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Topology.TietzeExtension

/-!
# Homotopies of nearby replacements of a plane arc

The parameter of an embedded arc extends continuously to the plane.
An endpoint-fixed replacement sufficiently close to the arc can first be
projected back along that parameter and then reparametrized.
-/

public section

namespace Cslib

open Set

/-- An embedded plane arc has arbitrarily small open neighborhoods in which every
replacement path with the same endpoints is homotopic to the arc inside a prescribed
open set. The homotopy fixes the endpoints. -/
theorem exists_open_forall_path_homotopy_of_injective {a b : ℂ}
    (p : Path a b) (hp : Function.Injective p) {U : Set ℂ}
    (hU : IsOpen U) (hsub : range p ⊆ U) :
    ∃ W : Set ℂ, IsOpen W ∧ range p ⊆ W ∧
      ∀ q : Path a b, range q ⊆ W → ∃ H : p.Homotopy q, ∀ st, H st ∈ U := by
  let e := (p.continuous.isClosedEmbedding hp).isEmbedding.toHomeomorph
  let time : C(↥(range p), ℝ) :=
    ⟨fun z => (e.symm z : ℝ), continuous_subtypeVal.comp e.symm.continuous⟩
  obtain ⟨f, hf, hfe⟩ := time.exists_restrict_eq_forall_mem_of_closed
    (t := Icc 0 1) (fun z => (e.symm z).property) ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (isCompact_range p.continuous).isClosed
  let r : C(ℂ, unitInterval) := ⟨fun z => ⟨f z, hf z⟩, f.continuous.subtype_mk _⟩
  have hr (t : unitInterval) : r (p t) = t := by
    apply Subtype.ext
    exact (DFunLike.congr_fun hfe (e t)).trans (congrArg Subtype.val (e.symm_apply_apply t))
  let move := ContinuousMap.Homotopy.affine (p.toContinuousMap.comp r) (ContinuousMap.id ℂ)
  let W := (Prod.snd '' (move ⁻¹' Uᶜ))ᶜ
  have hW : IsOpen W :=
    (isClosedMap_snd_of_compactSpace _ (hU.isClosed_compl.preimage move.continuous)).isOpen_compl
  have hpW : range p ⊆ W := by
    rintro _ ⟨t, rfl⟩ ⟨⟨s, z⟩, hz, rfl⟩
    apply hz
    change AffineMap.lineMap (p (r (p t))) (p t) (s : ℝ) ∈ U
    rw [hr, AffineMap.lineMap_same_apply]
    exact hsub (mem_range_self _)
  refine ⟨W, hW, hpW, fun q hq => ?_⟩
  have hr0 : r (q 0) = 0 := by rw [q.source, ← p.source, hr]
  have hr1 : r (q 1) = 1 := by rw [q.target, ← p.target, hr]
  let hreparam := r.continuous.comp q.continuous
  let q' := p.reparam (fun t => r (q t)) hreparam hr0 hr1
  let H := Path.Homotopy.reparam p (fun t => r (q t)) hreparam hr0 hr1
  let J : q'.Homotopy q :=
    { toHomotopy := move.compContinuousMap q.toContinuousMap
      prop' := by
        intro s t ht
        rcases ht with rfl | ht
        · change AffineMap.lineMap (p (r (q 0))) (q 0) (s : ℝ) = (q' 0)
          rw [hr0, p.source, q.source, AffineMap.lineMap_same_apply, q'.source]
        · obtain rfl := mem_singleton_iff.mp ht
          change AffineMap.lineMap (p (r (q 1))) (q 1) (s : ℝ) = (q' 1)
          rw [hr1, p.target, q.target, AffineMap.lineMap_same_apply, q'.target] }
  refine ⟨H.trans J, fun st => ?_⟩
  rw [Path.Homotopy.trans_apply]
  split
  · exact hsub (mem_range_self _)
  · rename_i hs
    by_contra hn
    exact hq (mem_range_self st.2)
      ⟨(⟨2 * (st.1 : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2
        ⟨(not_le.mp hs).le, st.1.property.2⟩⟩, q st.2), hn, rfl⟩

end Cslib
