/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

-- upstream: candidate

import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-! # Continuous disk cuts for a nonempty drawing -/

open Cslib.Complexity Cslib.Polygonal Set

private abbrev twoEdges : Graph := ⟨[0, 1, 2, 3], [(0, 1), (1, 2)]⟩

private theorem edgeEndpoint_twoEdges (e : Fin twoEdges.edges.length) (side : Bool) :
    twoEdges.edgeEndpoint e side = e.val + if side then 1 else 0 := by
  fin_cases e <;> cases side <;> decide

private noncomputable def drawing : twoEdges.ContinuousDrawing where
  vertex := fun v => (v : ℂ)
  route e :=
    { toFun := fun t : unitInterval => (((e.val : ℝ) + t : ℝ) : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp
        (continuous_const.add continuous_subtypeVal)
      source' := by
        change (((e.val : ℝ) + 0 : ℝ) : ℂ) = (twoEdges.edgeEndpoint e false : ℂ)
        rw [edgeEndpoint_twoEdges]
        norm_num
      target' := by
        change (((e.val : ℝ) + 1 : ℝ) : ℂ) = (twoEdges.edgeEndpoint e true : ℂ)
        rw [edgeEndpoint_twoEdges]
        norm_num }

private theorem extend_drawing (e : Fin twoEdges.edges.length) {t : ℝ}
    (ht : t ∈ Icc 0 1) : (drawing.route e).extend t = (((e.val : ℝ) + t : ℝ) : ℂ) :=
  (Path.extend_apply _ ht).trans rfl

private theorem drawing_embedding : drawing.IsEmbedding where
  vertices_injective := by
    intro u _ v _ h
    change (u : ℂ) = (v : ℂ) at h
    exact_mod_cast h
  simple := by
    intro e a ha b hb h
    rw [extend_drawing e ⟨ha.1.le, ha.2.le⟩, extend_drawing e ⟨hb.1.le, hb.2.le⟩] at h
    exact add_left_cancel (Complex.ofReal_injective h)
  vertex_contacts := by
    intro e t ht v hv h
    rw [extend_drawing e ⟨ht.1.le, ht.2.le⟩] at h
    change (((e.val : ℝ) + t : ℝ) : ℂ) = (v : ℂ) at h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.natCast_re] at hre
    have hv' : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by
      simpa [twoEdges] using hv
    rcases hv' with rfl | rfl | rfl | rfl <;> fin_cases e <;>
      norm_num at hre <;> linarith [ht.1, ht.2]
  edge_contacts := by
    intro e f hne a b ha hb heq
    rw [extend_drawing e ⟨ha.1.le, ha.2.le⟩, extend_drawing f ⟨hb.1.le, hb.2.le⟩] at heq
    have hre := Complex.ofReal_injective heq
    fin_cases e <;> fin_cases f <;> try exact hne rfl
    all_goals
      norm_num at hre
      linarith [ha.1, ha.2, hb.1, hb.2]

-- The adjacent edges keep distinct contacts at their shared vertex and miss the isolated disk.
example :
    let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
    let f : Fin twoEdges.edges.length := ⟨1, by decide⟩
    ∃ (cuts : drawing.DiskCuts) (p q : Route), Function.Injective cuts.contact ∧
      p.finish = cuts.contact (e, true) ∧ q.start = cuts.contact (f, false) ∧
      Disjoint p.support q.support ∧ Disjoint p.support (cuts.radialSegment (f, false)) ∧
      Disjoint p.support (Metric.closedBall (drawing.vertex 3) (cuts.radius 3 / 2)) ∧
      p.support ⊆ {z : ℂ | z.re < 3} ∧
      (∀ z ∈ cuts.radialSegment (e, true), z ∈ cuts.radialSegment (f, false) →
        z = drawing.vertex 1) := by
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨cuts⟩ := drawing_embedding.exists_diskCuts hdecl
  let W : Set ℂ := {z | z.re < 3}
  have hW : IsOpen W := isOpen_lt Complex.continuous_re continuous_const
  have htrim (e : Fin twoEdges.edges.length) : cuts.trimmed e ⊆ W := by
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Icc 0 1 :=
      ⟨(cuts.start_mem e).1.le.trans ht.1, ht.2.trans (cuts.finish_mem e).2.le⟩
    change ((drawing.route e).extend t).re < 3
    rw [extend_drawing e ht', Complex.ofReal_re]
    fin_cases e <;> norm_num <;> linarith [ht'.2]
  obtain ⟨p, hends, hsep, hdisks, hsegments, hWroute⟩ :=
    cuts.exists_polygonal_middle_routes drawing_embedding hdecl
      (W := fun _ => W) (fun _ => hW) htrim
  let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
  let f : Fin twoEdges.edges.length := ⟨1, by decide⟩
  refine ⟨cuts, p e, p f, cuts.contact_injective drawing_embedding,
    (hends e).2, (hends f).1, hsep (by decide), hsegments e (f, false) (by decide),
    hdisks e 3 (by decide), hWroute e, ?_⟩
  intro z hz hz'
  exact (cuts.eq_vertex_of_mem_radialSegments drawing_embedding hdecl
    (by decide) hz hz').2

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
      cuts.contact (e, false) ≠ cuts.contact (e, true) ∧
      Function.Injective (cuts.trimmedPath e) := by
  let e : Fin oneLoop.edges.length := ⟨0, by decide⟩
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨cuts⟩ := loopDrawing_embedding.exists_diskCuts hdecl
  have hne : (e, false) ≠ (e, true) := by decide
  exact ⟨cuts, cuts.start_sphere e, cuts.finish_sphere e,
    fun he => hne (cuts.contact_injective loopDrawing_embedding he),
    cuts.trimmedPath_injective loopDrawing_embedding e⟩
