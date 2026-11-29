/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

-- upstream: candidate

import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-! # Continuous disk cuts for a nonempty drawing -/

open Cslib.Complexity Set

private abbrev oneEdge : Graph := ⟨[0, 1, 2], [(0, 1)]⟩

private theorem edgeEndpoint_oneEdge (e : Fin oneEdge.edges.length) (side : Bool) :
    oneEdge.edgeEndpoint e side = if side then 1 else 0 := by
  have he : e = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp e.isLt)
  subst e
  cases side <;> decide

private noncomputable def drawing : oneEdge.ContinuousDrawing where
  vertex := fun v => (v : ℂ)
  route e :=
    { toFun := fun t : unitInterval => ((t : ℝ) : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp continuous_subtypeVal
      source' := by
        change (0 : ℂ) = (oneEdge.edgeEndpoint e false : ℂ)
        rw [edgeEndpoint_oneEdge]
        norm_num
      target' := by
        change (1 : ℂ) = (oneEdge.edgeEndpoint e true : ℂ)
        rw [edgeEndpoint_oneEdge]
        norm_num }

private theorem extend_drawing (e : Fin oneEdge.edges.length) {t : ℝ}
    (ht : t ∈ Icc 0 1) : (drawing.route e).extend t = (t : ℂ) :=
  (Path.extend_apply _ ht).trans rfl

private theorem drawing_embedding : drawing.IsEmbedding where
  vertices_injective := by
    intro u _ v _ h
    change (u : ℂ) = (v : ℂ) at h
    exact_mod_cast h
  simple := by
    intro e a ha b hb h
    rw [extend_drawing e ⟨ha.1.le, ha.2.le⟩, extend_drawing e ⟨hb.1.le, hb.2.le⟩] at h
    exact Complex.ofReal_injective h
  vertex_contacts := by
    intro e t ht v hv h
    rw [extend_drawing e ⟨ht.1.le, ht.2.le⟩] at h
    change (t : ℂ) = (v : ℂ) at h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.natCast_re] at hre
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 := by
      simpa [oneEdge] using hv
    rcases hv' with rfl | rfl | rfl <;> norm_num at hre <;> linarith [ht.1, ht.2]
  edge_contacts := by
    intro e f h
    exact (h (Fin.ext ((Nat.lt_one_iff.mp e.isLt).trans (Nat.lt_one_iff.mp f.isLt).symm))).elim

-- The segment has two distinct cuts. The third declared vertex is isolated.
example : ∃ cuts : drawing.DiskCuts, Function.Injective cuts.contact := by
  have hdecl : ∀ v ∈ oneEdge.incidenceVertices, v ∈ oneEdge.vertices := by decide
  obtain ⟨cuts⟩ := drawing_embedding.exists_diskCuts hdecl
  exact ⟨cuts, cuts.contact_injective drawing_embedding⟩

private abbrev oneLoop : Graph := ⟨[0], [(0, 0)]⟩

private noncomputable def loopDrawing : oneLoop.ContinuousDrawing where
  vertex := fun _ => 1
  route _ :=
    { toFun := fun t : unitInterval => circleMap 0 1 ((2 * Real.pi) * (t : ℝ))
      continuous_toFun := by
        unfold circleMap
        fun_prop
      source' := by simp [circleMap]
      target' := by
        change circleMap 0 1 ((2 * Real.pi) * 1) = 1
        rw [mul_one, ← zero_add (2 * Real.pi), periodic_circleMap]
        simp [circleMap] }

private theorem loopDrawing_extend (e : Fin oneLoop.edges.length) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (loopDrawing.route e).extend t = circleMap 0 1 ((2 * Real.pi) * t) :=
  (Path.extend_apply _ ht).trans rfl

private theorem loopDrawing_injOn (e : Fin oneLoop.edges.length) :
    InjOn (loopDrawing.route e).extend (Ico 0 1) := by
  intro s hs t ht he
  have hpos : 0 < 2 * Real.pi := by positivity
  have hscale {u : ℝ} (hu : u ∈ Ico 0 1) : (2 * Real.pi) * u ∈ Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg hpos.le hu.1, mul_lt_of_lt_one_right hpos hu.2⟩
  rw [loopDrawing_extend e ⟨hs.1, hs.2.le⟩,
    loopDrawing_extend e ⟨ht.1, ht.2.le⟩] at he
  exact mul_left_cancel₀ hpos.ne'
    ((injOn_circleMap_of_abs_sub_le' (c := 0) one_ne_zero (by rw [sub_zero]))
      (hscale hs) (hscale ht) he)

private theorem loopDrawing_embedding : loopDrawing.IsEmbedding where
  vertices_injective := by
    intro u hu v hv _
    exact (List.mem_singleton.mp hu).trans (List.mem_singleton.mp hv).symm
  simple := fun e => (loopDrawing_injOn e).mono Ioo_subset_Ico_self
  vertex_contacts := by
    intro e t ht v _ he
    have hz : (loopDrawing.route e).extend 0 = loopDrawing.vertex v :=
      (loopDrawing.route e).extend_zero
    exact ht.1.ne'
      (loopDrawing_injOn e ⟨ht.1.le, ht.2⟩ ⟨le_rfl, zero_lt_one⟩ (he.trans hz.symm))
  edge_contacts := by
    intro e f hne
    apply (hne ?_).elim
    fin_cases e
    fin_cases f
    rfl

-- Both ends of the loop contact the same sphere at distinct points.
example :
    let e : Fin oneLoop.edges.length := ⟨0, by decide⟩
    ∃ cuts : loopDrawing.DiskCuts,
      cuts.contact (e, false) ∈ Metric.sphere (loopDrawing.vertex 0) (cuts.radius 0) ∧
      cuts.contact (e, true) ∈ Metric.sphere (loopDrawing.vertex 0) (cuts.radius 0) ∧
      cuts.contact (e, false) ≠ cuts.contact (e, true) := by
  let e : Fin oneLoop.edges.length := ⟨0, by decide⟩
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨cuts⟩ := loopDrawing_embedding.exists_diskCuts hdecl
  have hne : (e, false) ≠ (e, true) := by decide
  exact ⟨cuts, cuts.start_sphere e, cuts.finish_sphere e,
    fun he => hne (cuts.contact_injective loopDrawing_embedding he)⟩
