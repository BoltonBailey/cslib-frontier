/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

-- upstream: candidate

import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.AccessSectors
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ComplementTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.EdgeSideAccess
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.FromPolygonal
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.OriginalFaces
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Polygonal
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.RadialHomotopy
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SectorChains
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SectorEscapes
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SectorTransport
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Subdivision
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SubdivisionCuts
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.SubdivisionFaces
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexSectors
import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.VertexStars
import CslibFrontier.Foundations.Topology.RelativeComponents
import CslibFrontier.Foundations.Geometry.Polygonal.CircleChord
import CslibFrontier.Foundations.Geometry.Polygonal.Segment
import CslibFrontier.Foundations.Geometry.Polygonal.RoutePath
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Continuous disk cuts for a nonempty drawing -/

open Cslib.Complexity Cslib.Polygonal Metric Set
open Cslib.ForMathlib.IsOpen (joinedIn_iff_connectedComponentIn_eq)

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

-- A vertical access path from the left leaf determines a unique sector and a joined radial ray.
example :
    let a : twoEdges.Dart := (⟨0, by decide⟩, false)
    ∃ (cuts : drawing.DiskCuts) (r : Graph.RotationSystem twoEdges) (z : ℂ),
      z ∈ Metric.sphere (drawing.vertex a.vertex) (cuts.radius a.vertex) ∧
      JoinedIn cuts.supportᶜ ((↑(cuts.radius 0 + 1) : ℂ) * Complex.I) z ∧
      ∃! d : twoEdges.Dart, d.vertex = a.vertex ∧
        cuts.InVertexSector r d ((z - drawing.vertex a.vertex).arg : Real.Angle) := by
  let a : twoEdges.Dart := (⟨0, by decide⟩, false)
  have ha : a.vertex = 0 := by decide
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  let K (v : ℕ) : Set ℂ := if v = 0 then ∅ else {z | z.re = 0}
  have hK (v : ℕ) : IsClosed (K v) := by
    by_cases hv : v = 0
    · simp [K, hv]
    · simpa only [K, ite_eq_right hv] using isClosed_eq Complex.continuous_re continuous_const
  have hKavoid (v : ℕ) : drawing.vertex v ∉ K v := by
    by_cases hv : v = 0 <;> simp [K, hv, drawing]
  obtain ⟨cuts, _, hdisj⟩ := drawing_embedding.exists_diskCuts_within hdecl (fun _ => 1 / 3)
    (fun _ => ⟨by norm_num, le_rfl⟩) K hK (fun v _ => hKavoid v)
  obtain ⟨r, _, hclock⟩ := cuts.exists_rotation drawing_embedding hdecl
  let R := cuts.radius 0 + 1
  let x : ℂ := (↑R : ℂ) * Complex.I
  have hbase : drawing.vertex a.vertex = 0 := by simp [ha, drawing]
  let p : Path (drawing.vertex a.vertex) x :=
    Path.ofLine (f := fun t : ℝ => (↑t : ℂ) * x) (by fun_prop)
      (by simp [hbase]) (by simp)
  have hpos : 0 < R := by dsimp only [R]; linarith [cuts.radius_pos 0 (by decide)]
  have hRe (t : unitInterval) : (p t).re = 0 := by
    change ((↑(t : ℝ) : ℂ) * x).re = 0
    simp [x, Complex.mul_re]
  have hIm (t : unitInterval) : (p t).im = (t : ℝ) * R := by
    change ((↑(t : ℝ) : ℂ) * x).im = _
    simp [x, Complex.mul_im]
  have hp (t : unitInterval) (ht : t ≠ 0) : p t ∉ drawing.support := by
    have htime : 0 < (t : ℝ) := t.property.1.lt_of_ne (fun he => ht (Subtype.ext he.symm))
    have hne : (p t).im ≠ 0 := by rw [hIm]; exact (mul_pos htime hpos).ne'
    rintro (⟨v, _, he⟩ | hm)
    · exact hne (by rw [← he]; simp [drawing])
    · obtain ⟨e, s, hs, he⟩ := mem_iUnion.mp hm
      exact hne (by rw [← he, extend_drawing e hs, Complex.ofReal_im])
  have hfar : cuts.radius a.vertex < dist x (drawing.vertex a.vertex) := by
    have hx : ‖x‖ = R := by
      dsimp only [x]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, Complex.norm_I, mul_one]
    rw [hbase, dist_zero_right, ha, hx]
    exact lt_add_of_pos_right _ zero_lt_one
  have hclear (v : ℕ) (hv : v ∈ twoEdges.vertices) (hne : v ≠ a.vertex) :
      Disjoint (range p) (Metric.closedBall (drawing.vertex v) (cuts.radius v)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨t, rfl⟩ hball
    have hv0 : v ≠ 0 := ha ▸ hne
    have hm : p t ∈ K v := by simpa only [K, ite_eq_right hv0, mem_ofPred_eq] using hRe t
    exact Set.disjoint_left.mp (hdisj v hv) hball hm
  obtain ⟨t, ht, _, hray, hsector⟩ :=
    cuts.exists_access_vertexSector drawing_embedding hdecl hclock a p hp hfar hclear
  have hjoin := hray 1 ⟨zero_lt_one, le_rfl⟩
  rw [AffineMap.lineMap_apply_one] at hjoin
  exact ⟨cuts, r, p t, ht, hjoin, hsector⟩

-- The two sides of a leaf's tail join the same representative after the walk reverses.
example :
    let b : twoEdges.Dart := (⟨0, by decide⟩, false)
    ∃ (cuts : drawing.DiskCuts) (r : Graph.RotationSystem twoEdges) (θ : Real.Angle),
      r.faceNext b.reverse = b ∧ cuts.InVertexSector r b θ ∧
      (∃! d : twoEdges.Dart, d.vertex = b.vertex ∧ cuts.InVertexSector r d θ) ∧
      ∃ w ∈ Metric.ball (drawing.vertex b.vertex) (cuts.radius b.vertex) \ cuts.support,
        JoinedIn cuts.supportᶜ
          (circlePoint (drawing.vertex b.vertex) (cuts.radius b.vertex / 2) θ.toReal) w ∧
        let v := drawing.vertex b.vertex
        let u := cuts.innerContact b - v
        ∃ ε > 0, ∀ y ∈ Metric.ball (AffineMap.lineMap v (cuts.innerContact b) (1 / 2 : ℝ)) ε,
          ((y - v) / u).im ≠ 0 → JoinedIn cuts.supportᶜ y w := by
  let b : twoEdges.Dart := (⟨0, by decide⟩, false)
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨cuts⟩ := drawing_embedding.exists_diskCuts hdecl
  obtain ⟨r, _, hclock⟩ := cuts.exists_rotation drawing_embedding hdecl
  let θ := cuts.direction b + (Real.pi : Real.Angle)
  have hθ : θ ≠ cuts.direction b := fun he =>
    Real.Angle.pi_ne_zero (add_left_cancel (he.trans (add_zero _).symm))
  have hleaf : ∀ c : twoEdges.Dart, c.vertex = b.vertex → c = b := by decide
  have hvertex : b.reverse.reverse.vertex = b.vertex := by rw [Graph.Dart.reverse_reverse]
  have hturn := (cuts.faceNext_eq_and_inVertexSector_iff hclock (θ := θ) hvertex).mpr (by
    rw [Graph.Dart.reverse_reverse, ite_eq_left rfl]
    exact ⟨hleaf, hθ⟩)
  have hv : b.vertex ∈ twoEdges.vertices := by decide
  have hr := cuts.radius_pos _ hv
  obtain ⟨w, hw, _, hjoin⟩ :=
    cuts.exists_vertex_sector_sample drawing_embedding hdecl hclock b hr le_rfl
  let x := circlePoint (drawing.vertex b.vertex) (cuts.radius b.vertex / 2) θ.toReal
  have hhalf : 0 < cuts.radius b.vertex / 2 := half_pos hr
  have hx : dist x (drawing.vertex b.vertex) ∈ Ioo 0 (cuts.radius b.vertex) := by
    rw [Metric.mem_sphere.mp (circlePoint_mem_sphere _ hhalf.le _)]
    exact ⟨hhalf, half_lt_self hr⟩
  have hxSector : cuts.InVertexSector r b ((x - drawing.vertex b.vertex).arg : Real.Angle) := by
    rw [arg_circlePoint_sub _ hhalf, Real.Angle.coe_toReal]
    exact hturn.2
  exact ⟨cuts, r, θ, hturn.1, hturn.2,
    cuts.existsUnique_vertexSector drawing_embedding hclock b (fun c hc => by
      simpa only [hleaf c hc] using hθ), w, hw, hjoin x hx hxSector, by
      intro v u
      have hf : r.rotate b = b := hleaf _ (r.vertex_rotate b)
      have hmid : (1 / 2 : ℝ) ∈ Ioo 0 1 := by norm_num
      obtain ⟨εL, hεL, hleft⟩ :=
        cuts.exists_near_protected_tail_inVertexSector drawing_embedding hdecl r b false hmid
      obtain ⟨εR, hεR, hright⟩ :=
        cuts.exists_near_protected_tail_inVertexSector drawing_embedding hdecl r b true hmid
      simp only [Bool.false_eq_true, ↓reduceIte, hf, mul_one] at hleft
      simp only [↓reduceIte, mul_neg_one] at hright
      refine ⟨min εL εR, lt_min hεL hεR, fun y hy hne => ?_⟩
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · obtain ⟨hρ, hs⟩ := hright y (Metric.ball_subset_ball (min_le_right _ _) hy)
          (neg_pos.mpr hneg)
        exact hjoin y ⟨hρ.1, hρ.2.trans (by linarith)⟩ hs
      · obtain ⟨hρ, hs⟩ := hleft y (Metric.ball_subset_ball (min_le_left _ _) hy) hpos
        exact hjoin y ⟨hρ.1, hρ.2.trans (by linarith)⟩ hs⟩

-- Adjacent edges take different time windows and every disk avoids its prescribed point.
example :
    let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
    let f : Fin twoEdges.edges.length := ⟨1, by decide⟩
    ∃ cuts : drawing.DiskCuts,
      cuts.start e < 1 / 8 ∧ 1 - 1 / 8 < cuts.finish e ∧
      cuts.start f < 1 / 12 ∧ 1 - 1 / 12 < cuts.finish f ∧
      ∀ v ∈ twoEdges.vertices, drawing.vertex v + Complex.I ∉
        Metric.closedBall (drawing.vertex v) (cuts.radius v) := by
  let window (e : Fin twoEdges.edges.length) : ℝ := if e.val = 0 then 1 / 8 else 1 / 12
  let obstacle (v : ℕ) : Set ℂ := {drawing.vertex v + Complex.I}
  have hw (e : Fin twoEdges.edges.length) : window e ∈ Ioc 0 (1 / 3) := by
    unfold window
    split <;> norm_num
  have hne (v : ℕ) : drawing.vertex v ∉ obstacle v := by
    intro hm
    have he := mem_singleton_iff.mp hm
    exact Complex.I_ne_zero (add_left_cancel (he.symm.trans (add_zero _).symm))
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨cuts, htime, hclear⟩ := drawing_embedding.exists_diskCuts_within hdecl
    window hw obstacle (fun _ => isClosed_singleton) (fun v _ => hne v)
  have h₀ := htime ⟨0, by decide⟩
  have h₁ := htime ⟨1, by decide⟩
  exact ⟨cuts, h₀.1, h₀.2, h₁.1, h₁.2,
    fun v hv hm => Set.disjoint_left.mp (hclear v hv) hm (mem_singleton _)⟩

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

-- The attached edges meet at the common named vertex, using their correct endpoints.
example :
    let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
    let f : Fin twoEdges.edges.length := ⟨1, by decide⟩
    ∃ P : twoEdges.PolygonalDrawing, P.IsEmbedding ∧ (P.route e).finish = (P.route f).start ∧
      ∀ (i : Fin (P.route e).segments) (j : Fin (P.route f).segments) (s t : ℝ),
        s ∈ Icc 0 1 → t ∈ Icc 0 1 → (P.route e).eval i s = (P.route f).eval j t →
          (P.route e).AtEnd i s true ∧ (P.route f).AtEnd j t false := by
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨cuts⟩ := drawing_embedding.exists_diskCuts hdecl
  obtain ⟨P, hP, _, _⟩ := cuts.exists_polygonal_embedding drawing_embedding hdecl
  let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
  let f : Fin twoEdges.edges.length := ⟨1, by decide⟩
  have hshared : Graph.Dart.vertex (G := twoEdges) (e, true) =
      Graph.Dart.vertex (G := twoEdges) (f, false) := by decide
  have he : (P.route e).finish = P.vertex (Graph.Dart.vertex (G := twoEdges) (e, true)) :=
    P.endpoint_eq e true
  have hf : (P.route f).start = P.vertex (Graph.Dart.vertex (G := twoEdges) (f, false)) :=
    P.endpoint_eq f false
  refine ⟨P, hP, he.trans ((congrArg P.vertex hshared).trans hf.symm), ?_⟩
  intro i j s t hs ht heq
  obtain ⟨b, c, hb, hc, hbc⟩ := hP.edge_contacts e f (by decide) i j s t hs ht heq
  have onlyShared : ∀ b c : Bool, Graph.Dart.vertex (G := twoEdges) (e, b) =
      Graph.Dart.vertex (G := twoEdges) (f, c) → b = true ∧ c = false := by decide
  obtain ⟨rfl, rfl⟩ := onlyShared b c hbc
  exact ⟨hb, hc⟩

-- The route from 0 to 4 retraces part of its real-axis support.
private noncomputable def backtracking : Route := ((Route.line 0 3).append 1).append 4

example : ∃ q : Route, q.IsSimple ∧ q.start = 0 ∧ q.finish = 4 ∧
    q.support ⊆ backtracking.support := by
  have hs : backtracking.start = 0 := rfl
  have hf : backtracking.finish = 4 := rfl
  have hne : backtracking.start ≠ backtracking.finish := by
    rw [hs, hf]
    norm_num
  obtain ⟨q, hq, hstart, hfinish, hsub⟩ :=
    backtracking.exists_simple_replacement_subset_support hne
  exact ⟨q, hq, hstart.trans hs, hfinish.trans hf, hsub⟩

-- A simple middle route avoids the protected segment of the adjacent edge.
example :
    let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
    let f : Fin twoEdges.edges.length := ⟨1, by decide⟩
    ∃ (cuts : drawing.DiskCuts) (q : Route), q.IsSimple ∧
      q.finish = cuts.innerContact (e, true) ∧
      Disjoint q.support (cuts.innerSegment (f, false)) := by
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨cuts⟩ := drawing_embedding.exists_diskCuts hdecl
  obtain ⟨q, hends, hsimple, _, _, _, hstub⟩ :=
    cuts.exists_simple_middle_routes drawing_embedding hdecl
    (fun _ => isOpen_univ) (fun _ => subset_univ _)
  let e : Fin twoEdges.edges.length := ⟨0, by decide⟩
  let f : Fin twoEdges.edges.length := ⟨1, by decide⟩
  refine ⟨cuts, q e, hsimple e, hends e true, Set.disjoint_left.mpr ?_⟩
  intro z hz hseg
  exact (by decide : f ≠ e) (hstub e (f, false) z hseg hz).1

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

private theorem loopDrawing_support : loopDrawing.support = Metric.sphere (0 : ℂ) 1 := by
  ext z
  constructor
  · rintro (hz | hz)
    · obtain ⟨v, _, rfl⟩ := hz
      exact mem_sphere_zero_iff_norm.mpr norm_one
    · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.mp hz
      rw [loopDrawing_extend e ht, mem_sphere_zero_iff_norm, norm_circleMap_zero, abs_one]
  · intro hz
    let θ := if z.arg < 0 then z.arg + 2 * Real.pi else z.arg
    have hθ : θ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      unfold θ
      split_ifs with h
      · constructor <;> linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
      · constructor <;> linarith [Complex.arg_le_pi z, Real.pi_pos]
    have hcircle : circleMap 0 1 θ = z := by
      have he := circleMap_zero_norm_arg z
      rw [mem_sphere_zero_iff_norm.mp hz] at he
      unfold θ
      split_ifs
      · exact (periodic_circleMap 0 1 z.arg).trans he
      · exact he
    let e : Fin oneLoop.edges.length := ⟨0, by decide⟩
    let t := θ / (2 * Real.pi)
    have hp : 0 < 2 * Real.pi := by positivity
    have ht : t ∈ Icc 0 1 := ⟨div_nonneg hθ.1 hp.le, (div_le_one hp).mpr hθ.2⟩
    apply Or.inr
    refine mem_iUnion.mpr ⟨e, t, ht, ?_⟩
    rw [loopDrawing_extend e ht, show 2 * Real.pi * t = θ by
      exact mul_div_cancel₀ _ hp.ne']
    exact hcircle

private theorem loopDrawing_norm (z : ℂ) (hz : z ∈ loopDrawing.support) : ‖z‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (loopDrawing_support ▸ hz)

-- The loop and its radial replacement are homotopic while avoiding a point on each side.
example : ∃ cuts : loopDrawing.DiskCuts, ∀ e,
    ∃ H : (loopDrawing.route e).Homotopy (cuts.routeWithRadialEnds e),
      ∀ st, H st ≠ 0 ∧ H st ≠ 2 := by
  let K : Set ℂ := {0, 2}
  have hK : IsClosed K := ((Set.finite_singleton (2 : ℂ)).insert 0).isClosed
  have hdisj : Disjoint loopDrawing.support K := by
    apply Set.disjoint_left.mpr
    intro z hz hk
    have hn := loopDrawing_norm z hz
    rcases hk with rfl | hk
    · norm_num at hn
    · obtain rfl := mem_singleton_iff.mp hk
      norm_num at hn
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨cuts, hs⟩ := loopDrawing_embedding.exists_diskCuts_homotopic_avoiding hdecl hK hdisj
  refine ⟨cuts, fun e => ?_⟩
  obtain ⟨H, hH⟩ := hs e
  exact ⟨H, fun st => ⟨fun he => hH st (Or.inl he), fun he => hH st (Or.inr he)⟩⟩

private theorem joinedIn_loopDrawing_compl : JoinedIn loopDrawing.supportᶜ (2 : ℂ) 3 := by
  rw [loopDrawing_support]
  let U := {z : ℂ | 1 < z.re}
  have hU : Convex ℝ U := (convex_Ioi 1).linear_preimage Complex.reLm
  have h2U : (2 : ℂ) ∈ U := by norm_num [U]
  have h3U : (3 : ℂ) ∈ U := by norm_num [U]
  refine ((hU.isPathConnected ⟨2, h2U⟩).joinedIn _ h2U _ h3U).mono ?_
  intro z hz hmem
  exact (show 1 < z.re from hz).not_ge
    ((Complex.re_le_norm z).trans (mem_sphere_zero_iff_norm.mp hmem).le)

private theorem not_joinedIn_loopDrawing_compl_of_norm {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ¬ JoinedIn loopDrawing.supportᶜ (0 : ℂ) w := by
  rw [loopDrawing_support]
  intro hj
  have hp := isPreconnected_range hj.somePath.continuous
  obtain ⟨z, ⟨t, rfl⟩, hz⟩ := hp.intermediate_value
    (⟨0, hj.somePath.source⟩ : (0 : ℂ) ∈ range hj.somePath)
    (⟨1, hj.somePath.target⟩ : w ∈ range hj.somePath)
    continuous_norm.continuousOn ⟨by rw [norm_zero]; exact zero_le_one, hw⟩
  exact hj.somePath_mem t (mem_sphere_zero_iff_norm.mpr hz)

private theorem not_joinedIn_loopDrawing_compl : ¬ JoinedIn loopDrawing.supportᶜ (0 : ℂ) 2 :=
  not_joinedIn_loopDrawing_compl_of_norm (by norm_num)

-- One choice of cuts preserves joins on the exterior circle and its separation from the origin.
example : ∃ cuts : loopDrawing.DiskCuts, Disjoint cuts.support (insert 0 (sphere 0 2)) ∧
    (∀ z ∈ sphere (0 : ℂ) 2, ∀ w ∈ sphere (0 : ℂ) 2, JoinedIn cuts.supportᶜ z w) ∧
    ∀ z ∈ sphere (0 : ℂ) 2, ¬ JoinedIn cuts.supportᶜ 0 z := by
  let K : Set ℂ := insert 0 (sphere 0 2)
  have hK : IsClosed K := by
    simpa only [singleton_union] using
      (isClosed_singleton (x := (0 : ℂ))).union (isCompact_sphere (0 : ℂ) 2).isClosed
  have hdisj : Disjoint loopDrawing.support K := by
    apply Set.disjoint_left.mpr
    intro z hz hzK
    have hn := loopDrawing_norm z hz
    rcases hzK with hz₀ | hz₂
    · rw [hz₀, norm_zero] at hn
      exact zero_ne_one hn
    · have he := mem_sphere_zero_iff_norm.mp hz₂
      linarith
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨cuts, hc, hj⟩ :=
    loopDrawing_embedding.exists_diskCuts_preserving_joins_on_closed hdecl hK hdisj
  refine ⟨cuts, hc, ?_, ?_⟩
  · intro z hz w hw
    have hcircle : IsPathConnected (sphere (0 : ℂ) 2) :=
      isPathConnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
        0 (by norm_num)
    have houter : sphere (0 : ℂ) 2 ⊆ loopDrawing.supportᶜ :=
      fun _ hp hs => Set.disjoint_left.mp hdisj hs (mem_insert_of_mem _ hp)
    exact (hj z (mem_insert_of_mem _ hz) w (mem_insert_of_mem _ hw)).mpr
      ((hcircle.joinedIn z hz w hw).mono houter)
  · intro z hz hjoin
    have horig := (hj 0 (mem_insert _ _) z (mem_insert_of_mem _ hz)).mp hjoin
    exact not_joinedIn_loopDrawing_compl_of_norm
      (by rw [mem_sphere_zero_iff_norm.mp hz]; norm_num) horig

-- One replacement preserves both complement relations and keeps an interior point on each germ.
example : ∃ (cuts : loopDrawing.DiskCuts) (P : oneLoop.PolygonalDrawing), P.IsEmbedding ∧
    JoinedIn P.supportᶜ (2 : ℂ) 3 ∧ ¬ JoinedIn P.supportᶜ (0 : ℂ) 2 ∧
    (∀ z ∈ ball (1 : ℂ) (cuts.radius 0 / 4), z ∈ P.support ↔ z ∈ cuts.support) ∧
    ∀ d : oneLoop.Dart, ∃ z ∈ ball (1 : ℂ) (cuts.radius 0 / 4),
      z ≠ 1 ∧ z ∈ cuts.radialSegment d ∧ z ∈ P.support := by
  let x : Fin 3 → ℂ := ![0, 2, 3]
  let K := range x
  have hK : IsClosed K := (finite_range x).isClosed
  have hd : Disjoint loopDrawing.support K := by
    apply Set.disjoint_left.mpr
    rintro _ hz ⟨i, rfl⟩
    have he := loopDrawing_norm _ hz
    fin_cases i <;> norm_num [x] at he
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨cuts, hdisj, hcut⟩ :=
    loopDrawing_embedding.exists_diskCuts_preserving_joins_on_closed hdecl hK hd
  obtain ⟨P, hP, _, _, _, hpoly, hlocal⟩ :=
    cuts.exists_polygonal_embedding_preserving_joins_on_closed loopDrawing_embedding hdecl hK hdisj
  have hj (i j : Fin 3) := (hpoly _ (mem_range_self i) _ (mem_range_self j)).trans
    (hcut _ (mem_range_self i) _ (mem_range_self j))
  have hagree := hlocal 0 (by decide)
  refine ⟨cuts, P, hP, (hj 1 2).mpr joinedIn_loopDrawing_compl,
    fun h => not_joinedIn_loopDrawing_compl ((hj 0 1).mp h), hagree, fun d => ?_⟩
  have hvertices : ∀ a : oneLoop.Dart, a.vertex = 0 := by decide
  let z := AffineMap.lineMap (loopDrawing.vertex d.vertex) (cuts.contact d) (1 / 8 : ℝ)
  have hsegment : z ∈ cuts.radialSegment d := by
    rw [Graph.ContinuousDrawing.DiskCuts.radialSegment, segment_eq_image_lineMap]
    exact ⟨1 / 8, by norm_num, rfl⟩
  have hcontact : dist (cuts.contact d) 1 = cuts.radius 0 := by
    change dist (cuts.contact d) (loopDrawing.vertex 0) = cuts.radius 0
    simpa only [hvertices d] using mem_sphere.mp (cuts.contact_mem_sphere d)
  have hdist : dist z 1 = cuts.radius 0 / 8 := by
    change dist (AffineMap.lineMap (1 : ℂ) (cuts.contact d) (1 / 8 : ℝ)) 1 = _
    rw [dist_lineMap_left, Real.norm_of_nonneg (by norm_num), dist_comm 1, hcontact]
    ring
  have hpos := cuts.radius_pos 0 (by decide)
  have hball : z ∈ ball (1 : ℂ) (cuts.radius 0 / 4) := by
    rw [mem_ball, hdist]
    linarith
  have hne : z ≠ 1 := by
    intro he
    rw [he, dist_self] at hdist
    linarith
  exact ⟨z, hball, hne, hsegment,
    (hagree z hball).mpr (Or.inr (mem_iUnion.mpr ⟨d, hsegment⟩))⟩

-- The middle replacement of the loop can be homotoped away from its center.
example :
    let e : Fin oneLoop.edges.length := ⟨0, by decide⟩
    ∃ (cuts : loopDrawing.DiskCuts) (q : Route)
      (hstart : q.start = cuts.innerContact (e, false))
      (hfinish : q.finish = cuts.innerContact (e, true)),
      ∃ H : (cuts.middlePath e).Homotopy (q.toPath.cast hstart.symm hfinish.symm),
        ∀ st, H st ≠ 0 := by
  let e : Fin oneLoop.edges.length := ⟨0, by decide⟩
  let K : Set ℂ := {0}
  have hK : IsClosed K := isClosed_singleton
  have hdisj : Disjoint loopDrawing.support K := by
    refine Set.disjoint_left.mpr (fun z hz hzK => ?_)
    obtain rfl := mem_singleton_iff.mp hzK
    have hn := loopDrawing_norm 0 hz
    norm_num at hn
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨cuts, hc, _⟩ :=
    loopDrawing_embedding.exists_diskCuts_preserving_joins_on_closed hdecl hK hdisj
  obtain ⟨q, ends, _, hH, _, _, _⟩ := cuts.exists_simple_middle_routes loopDrawing_embedding hdecl
    (U := fun _ => Kᶜ) (fun _ => hK.isOpen_compl) (fun f _ hz hk =>
      Set.disjoint_left.mp hc (cuts.range_middlePath_subset_support f hz) hk)
  obtain ⟨H, havoid⟩ := hH e
  exact ⟨cuts, q e, ends e false, ends e true, H, fun st he =>
    havoid st (mem_singleton_iff.mpr he)⟩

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

-- Cutting the lifted loop along its original outgoing segments preserves the support.
example : ∃ P : oneLoop.PolygonalDrawing, P.IsEmbedding ∧ P.toContinuousDrawing.IsEmbedding ∧
    (∀ e, (P.route e).start = (P.route e).finish ∧
      (P.toContinuousDrawing.route e).extend '' Icc 0 1 = (P.route e).support) ∧
    ∃ cuts : P.toContinuousDrawing.DiskCuts,
      (∀ v ∈ oneLoop.vertices, cuts.radius v < 1) ∧
      (∀ d : oneLoop.Dart, ∃ u ∈ Ioo (0 : ℝ) 1,
        cuts.contact d = P.vertex d.vertex + u • P.germ d) ∧ cuts.support = P.support := by
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨cuts⟩ := loopDrawing_embedding.exists_diskCuts hdecl
  obtain ⟨P, hP, _, _⟩ := cuts.exists_polygonal_embedding loopDrawing_embedding hdecl
  refine ⟨P, hP, hP.toContinuousDrawing, fun e => ⟨?_, P.image_toContinuousDrawing_route_extend e⟩,
    hP.exists_diskCuts_along_germs hdecl zero_lt_one⟩
  have h : Graph.Dart.vertex (G := oneLoop) (e, false) =
      Graph.Dart.vertex (G := oneLoop) (e, true) := by
    fin_cases e
    decide
  exact (P.endpoint_eq e false).trans ((congrArg P.vertex h).trans (P.endpoint_eq e true).symm)

-- Small cuts preserve a point on the frontier of the component containing the loop's center.
example : ∃ cuts : loopDrawing.DiskCuts, (∀ v ∈ oneLoop.vertices, cuts.radius v < 1 / 100) ∧
    (0 : ℂ) ∉ cuts.support ∧
    (-1 : ℂ) ∈ frontier (connectedComponentIn cuts.supportᶜ (0 : ℂ)) := by
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  have hcenter : (0 : ℂ) ∉ loopDrawing.support := by
    rw [loopDrawing_support, mem_sphere_zero_iff_norm, norm_zero]
    exact zero_ne_one
  let C : {C : Set ℂ | ∃ z ∉ loopDrawing.support,
      connectedComponentIn loopDrawing.supportᶜ z = C} := ⟨_, 0, hcenter, rfl⟩
  have hball : Metric.ball (0 : ℂ) 1 ⊆ C.val := by
    have hsub : Metric.ball (0 : ℂ) 1 ⊆ loopDrawing.supportᶜ := fun {_} hw hs =>
      (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp (loopDrawing_support ▸ hs))
    exact (convex_ball (0 : ℂ) 1).isPreconnected.subset_connectedComponentIn
      (Metric.mem_ball_self zero_lt_one) hsub
  have hboundary : (-1 : ℂ) ∈ frontier C.val := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨closure_mono hball ?_, subset_closure ?_⟩
    · rw [closure_ball _ one_ne_zero, mem_closedBall_zero_iff, norm_neg, norm_one]
    · intro hm
      have hout := connectedComponentIn_subset _ _ hm
      apply hout
      rw [loopDrawing_support, mem_sphere_zero_iff_norm, norm_neg, norm_one]
  let K : Set ℂ := {0, -1}
  have hK : IsClosed K := ((Set.finite_singleton (-1 : ℂ)).insert 0).isClosed
  have hKvertex (v : ℕ) (_ : v ∈ oneLoop.vertices) : loopDrawing.vertex v ∉ K := by
    change (1 : ℂ) ∉ K
    norm_num [K]
  obtain ⟨cuts, e, W, _, hscale, _, hKW, hsupport, hcomponents, hfrontiers, _, _, _⟩ :=
    loopDrawing_embedding.exists_diskCuts_preserving_frontiers hdecl
      (show (0 : ℝ) < 1 / 100 by norm_num) hK hKvertex
  have hsmall v hv := (hscale v hv).1.trans_le (hscale v hv).2
  have h0W : (0 : ℂ) ∈ W := hKW (mem_insert _ _)
  have h0cut : (0 : ℂ) ∉ cuts.support := by
    intro hm
    have hmem : (0 : ℂ) ∈ cuts.support ∩ W := ⟨hm, h0W⟩
    rw [← hsupport] at hmem
    exact hcenter hmem.1
  have h0component : (0 : ℂ) ∈ (e C).val := by
    have hm : (0 : ℂ) ∈ C.val ∩ W := ⟨mem_connectedComponentIn hcenter, h0W⟩
    rw [hcomponents C] at hm
    exact hm.1
  obtain ⟨z, _, hz⟩ := (e C).property
  have hcomponent : connectedComponentIn cuts.supportᶜ (0 : ℂ) = (e C).val :=
    (connectedComponentIn_eq (hz.symm ▸ h0component)).symm.trans hz
  have hm : (-1 : ℂ) ∈ frontier C.val ∩ W :=
    ⟨hboundary, hKW (mem_insert_of_mem _ (mem_singleton _))⟩
  rw [hfrontiers C] at hm
  exact ⟨cuts, hsmall, h0cut, hcomponent.symm ▸ hm.1⟩
-- Every component of the cut complement of the embedded loop has a sector representative.
example : ∃ (cuts : loopDrawing.DiskCuts) (sample : oneLoop.Dart → ℂ),
    ∀ z ∉ cuts.support, ∃ d, JoinedIn cuts.supportᶜ z (sample d) := by
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨cuts⟩ := loopDrawing_embedding.exists_diskCuts hdecl
  obtain ⟨r, _, hclock⟩ := cuts.exists_rotation loopDrawing_embedding hdecl
  obtain ⟨sample, _, _, _, hcover⟩ :=
    cuts.exists_complement_samples_same_face_iff loopDrawing_embedding hdecl hclock
  exact ⟨cuts, sample, hcover (by decide)⟩

-- Access from the loop vertex to opposite sides gives distinct face orbits.
example : ∃ (r : oneLoop.RotationSystem) (d e : oneLoop.Dart), ¬ r.faceNext.SameCycle d e := by
  let a (_ : Bool) : oneLoop.Dart := (⟨0, by decide⟩, false)
  let x (side : Bool) : ℂ := if side then 2 else 0
  let p (side : Bool) : Path (loopDrawing.vertex (a side).vertex) (x side) := Path.segment _ _
  have hp (side : Bool) (t : unitInterval) (ht : t ≠ 0) : p side t ∉ loopDrawing.support := by
    have ht₀ : 0 < (t : ℝ) := t.property.1.lt_of_ne (fun h => ht (Subtype.ext h.symm))
    have ht₁ : (t : ℝ) ≤ 1 := t.property.2
    rw [loopDrawing_support, mem_sphere_zero_iff_norm]
    change ‖AffineMap.lineMap (1 : ℂ) (x side) (t : ℝ)‖ ≠ 1
    cases side
    · have he : AffineMap.lineMap (1 : ℂ) (x false) (t : ℝ) = ((1 - (t : ℝ) : ℝ) : ℂ) := by
        simp [x, AffineMap.lineMap_apply_module, Complex.ofReal_sub, Complex.real_smul]
      rw [he, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht₁)]
      linarith
    · have he : AffineMap.lineMap (1 : ℂ) (x true) (t : ℝ) = ((1 + (t : ℝ) : ℝ) : ℂ) := by
        simp only [x, ↓reduceIte, AffineMap.lineMap_apply_module, Complex.real_smul,
          Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      rw [he, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨_, r, f, label, _, _, _, _, _, _, _, _, _, hface⟩ :=
    loopDrawing_embedding.exists_face_map_complement hdecl (by decide) zero_lt_one a x p hp
  refine ⟨r, label false, label true, fun h => not_joinedIn_loopDrawing_compl ?_⟩
  have heq := congrArg (fun F => (f F).val) (Quotient.sound h)
  rw [hface false, hface true] at heq
  have hx (side : Bool) : x side ∉ loopDrawing.support := by
    simpa only [Path.target] using hp side 1 one_ne_zero
  exact (joinedIn_iff_connectedComponentIn_eq loopDrawing.isCompact_support.isClosed.isOpen_compl
    (hx false) (hx true)).mpr heq

-- The continuous loop has exactly two complementary components.
example : Nat.card {C : Set ℂ | ∃ z ∉ loopDrawing.support,
    connectedComponentIn loopDrawing.supportᶜ z = C} = 2 := by
  have hconn : oneLoop.induced.Preconnected := by
    intro a b
    have ha : a.val = 0 := by simpa using a.property
    have hb : b.val = 0 := by simpa using b.property
    have he : a = b := Subtype.ext (ha.trans hb.symm)
    subst b
    exact .refl a
  have heuler := loopDrawing_embedding.compl_components_euler (by decide) hconn (by decide)
  change 1 + _ = 1 + 2 at heuler
  omega

-- A point in a loop's cut sector can escape to every circle in the larger disk.
example : ∃ (R : ℝ) (cuts : loopDrawing.DiskCuts) (z : ℂ),
    z ∈ closedBall (loopDrawing.vertex 0) (cuts.radius 0) \ cuts.support ∧ cuts.radius 0 < R ∧
    ∀ r ∈ Icc (cuts.radius 0) R, ∃ y ∈ sphere (loopDrawing.vertex 0) r,
      JoinedIn (cuts.supportᶜ ∩ closedBall (loopDrawing.vertex 0) r) z y := by
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  have hv : 0 ∈ oneLoop.vertices := by decide
  obtain ⟨R, hR, hescape⟩ := loopDrawing_embedding.exists_cut_complement_escape_radius hdecl
  obtain ⟨cuts, _, _, _, hsmall, _, _, _, _, _, _, _, _⟩ :=
    loopDrawing_embedding.exists_diskCuts_preserving_frontiers hdecl hR isClosed_empty
      (fun _ _ => notMem_empty _)
  have hcuts (v : ℕ) (hv : v ∈ oneLoop.vertices) : cuts.radius v < R :=
    (hsmall v hv).1.trans_le (hsmall v hv).2
  obtain ⟨r, _, hclock⟩ := cuts.exists_rotation loopDrawing_embedding hdecl
  let d : oneLoop.Dart := (⟨0, by decide⟩, false)
  have hrad := cuts.radius_pos 0 hv
  have hd : d.vertex = 0 := rfl
  obtain ⟨z, hz, _, _⟩ := cuts.exists_vertex_sector_sample loopDrawing_embedding hdecl hclock d
    (R := cuts.radius 0) hrad (le_of_eq (congrArg cuts.radius hd).symm)
  rw [hd] at hz
  refine ⟨R, cuts, z, ⟨ball_subset_closedBall hz.1, hz.2⟩, hcuts 0 hv, fun r hr => ?_⟩
  exact hescape cuts (fun v hv => (hcuts v hv).le) 0 hv r hr.2 z
    (closedBall_subset_closedBall hr.1 (ball_subset_closedBall hz.1)) hz.2

-- Cropping the loop to its two first-contact arms preserves the two local sides.
example : ∃ (r : ℝ) (x : {d : oneLoop.Dart // d.vertex = 0} → ℂ)
    (p : ∀ d, Path (loopDrawing.vertex 0) (x d)) (a b : ℂ),
    let U := ball (loopDrawing.vertex 0) r \ insert (loopDrawing.vertex 0) (⋃ d, range (p d))
    a ∈ U ∧ b ∈ U ∧ ¬ JoinedIn U a b := by
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨r, hr, hcrop⟩ :=
    loopDrawing_embedding.exists_cropped_vertex_star hdecl (v := 0) (by decide)
  obtain ⟨δ, x, p, hδ, _, _, _, _, hj⟩ := hcrop r ⟨hr, le_rfl⟩
  let e := min δ 1
  have he : 0 < e := lt_min hδ.1 zero_lt_one
  have heδ : e ≤ δ := min_le_left _ _
  have he₁ : e ≤ 1 := min_le_right _ _
  let a : ℂ := ((1 - e / 2 : ℝ) : ℂ)
  let b : ℂ := ((1 + e / 2 : ℝ) : ℂ)
  have ha : a ∈ ball (loopDrawing.vertex 0) δ := by
    change dist a ((1 : ℝ) : ℂ) < δ
    dsimp only [a]
    rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, show 1 - e / 2 - 1 = -(e / 2) by ring,
      abs_neg, abs_of_pos (half_pos he)]
    linarith
  have hb : b ∈ ball (loopDrawing.vertex 0) δ := by
    change dist b ((1 : ℝ) : ℂ) < δ
    dsimp only [b]
    rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, show 1 + e / 2 - 1 = e / 2 by ring,
      abs_of_pos (half_pos he)]
    linarith
  have hna : ‖a‖ < 1 := by
    change ‖((1 - e / 2 : ℝ) : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hnb : 1 < ‖b‖ := by
    change 1 < ‖((1 + e / 2 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have ha' : a ∈ ball (loopDrawing.vertex 0) r \ loopDrawing.support :=
    ⟨ball_subset_ball hδ.2 ha, fun h => hna.ne (loopDrawing_norm a h)⟩
  have hb' : b ∈ ball (loopDrawing.vertex 0) r \ loopDrawing.support :=
    ⟨ball_subset_ball hδ.2 hb, fun h => hnb.ne' (loopDrawing_norm b h)⟩
  refine ⟨r, x, p, a, b, ((hj a ha a ha).mp (.refl ha')).source_mem,
    ((hj b hb b hb).mp (.refl hb')).source_mem, fun hab => ?_⟩
  have hzero : (0 : ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have haUnit : a ∈ ball (0 : ℂ) 1 := mem_ball.mpr (by simpa only [dist_zero_right] using hna)
  have hpath := ((convex_ball (0 : ℂ) 1).isPathConnected ⟨0, hzero⟩).joinedIn 0 hzero a haUnit
  have hpath' : JoinedIn loopDrawing.supportᶜ 0 a := hpath.mono fun z hz =>
    show z ∉ loopDrawing.support from fun hz' =>
      (mem_ball.mp hz).ne ((dist_zero_right z).trans (loopDrawing_norm z hz'))
  exact not_joinedIn_loopDrawing_compl_of_norm hnb.le
    (hpath'.trans (((hj a ha b hb).mpr hab).mono (fun _ hz => hz.2)))

-- One choice of cuts assigns original inside and outside accesses to loop sectors.
example : ∃ (cuts : loopDrawing.DiskCuts) (r : oneLoop.RotationSystem)
    (d e : oneLoop.Dart) (a b : ℂ) (p : Path (loopDrawing.vertex d.vertex) a)
    (q : Path (loopDrawing.vertex e.vertex) b) (s t : unitInterval),
    d ≠ e ∧ JoinedIn loopDrawing.supportᶜ 0 a ∧ JoinedIn loopDrawing.supportᶜ 2 b ∧
      p s ∈ sphere (loopDrawing.vertex d.vertex) (cuts.radius d.vertex) ∧
      q t ∈ sphere (loopDrawing.vertex e.vertex) (cuts.radius e.vertex) ∧
      cuts.InVertexSector r d ((p s - loopDrawing.vertex d.vertex).arg : Real.Angle) ∧
      cuts.InVertexSector r e ((q t - loopDrawing.vertex e.vertex).arg : Real.Angle) := by
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  obtain ⟨cuts, r, _, f, x, p, _, hsmall, _, _, hsurj, _, hfree, hsector, hface⟩ :=
    loopDrawing_embedding.exists_face_map_with_sector_accesses hdecl (by decide)
  have hside (z : ℂ) (hz : z ∉ loopDrawing.support) :
      ∃ d, JoinedIn loopDrawing.supportᶜ z (x d) := by
    let C : {C : Set ℂ | ∃ w ∉ loopDrawing.support,
        connectedComponentIn loopDrawing.supportᶜ w = C} := ⟨_, z, hz, rfl⟩
    obtain ⟨F, hF⟩ := hsurj C
    obtain ⟨d, rfl⟩ := Quotient.exists_rep F
    have hopen := loopDrawing.isCompact_support.isClosed.isOpen_compl
    refine ⟨d, (joinedIn_iff_connectedComponentIn_eq hopen hz ?_).mpr ?_⟩
    · simpa only [mem_compl_iff, Path.target] using hfree d 1 one_ne_zero
    · exact (congrArg Subtype.val hF).symm.trans (hface d)
  obtain ⟨d, hd⟩ := hside 0 (by rw [loopDrawing_support, mem_sphere_zero_iff_norm]; norm_num)
  obtain ⟨e, he⟩ := hside 2 (by rw [loopDrawing_support, mem_sphere_zero_iff_norm]; norm_num)
  obtain ⟨s, hs, _, hsd⟩ := hsector cuts hsmall d
  obtain ⟨t, ht, _, hte⟩ := hsector cuts hsmall e
  refine ⟨cuts, r, d, e, x d, x e, p d, p e, s, t, ?_, hd, he, hs, ht, hsd, hte⟩
  intro hde
  exact not_joinedIn_loopDrawing_compl (hd.trans (hde.symm ▸ he.symm))


-- Splitting a loop keeps both oriented pieces and exactly the same support.
example : ∃ (G : Graph) (D : G.ContinuousDrawing) (a b : Fin G.edges.length),
    D.IsEmbedding ∧ D.support = loopDrawing.support ∧ a ≠ b ∧
    G.edgeEndpoint a true = G.edgeEndpoint b false ∧
    G.edgeEndpoint a false = G.edgeEndpoint b true ∧
    G.edgeEndpoint a true ≠ G.edgeEndpoint a false ∧
    ∃ (Q : loopDrawing.DiskCuts) (R : D.DiskCuts), (∀ v ∈ G.vertices, R.radius v < 1) ∧
      ∃ e : Fin oneLoop.edges.length,
        Q.contact (e, false) = R.contact (a, false) ∧
        Q.contact (e, true) = R.contact (b, true) ∧
        ∃ (r : oneLoop.RotationSystem) (s : G.RotationSystem),
          s.faceNext (a, false) = (b, false) ∧ s.faceNext (b, true) = (a, true) ∧
          (s.faceNext.SameCycle (a, false) (b, true) ↔
            r.faceNext.SameCycle (e, false) (e, true)) := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let e : Fin oneLoop.edges.length := ⟨0, by decide⟩
  have hdecl : ∀ v ∈ oneLoop.incidenceVertices, v ∈ oneLoop.vertices := by decide
  have hhalf : half ∈ Ioo (0 : unitInterval) 1 := by
    constructor
    · exact (by norm_num : (0 : ℝ) < 1 / 2)
    · exact (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨G, D, vertex, edge, hD, hG, hverts, hends, hpoint, _, hroute, hsupport⟩ :=
    loopDrawing_embedding.exists_subdivide_edges hdecl (fun _ => half) (fun _ => hhalf)
  refine ⟨G, D, edge (e, false), edge (e, true), hD, hsupport,
    fun he => Bool.false_ne_true (congrArg Prod.snd (edge.injective he)), ?_, ?_, ?_, ?_⟩
  · rw [hends, hends]
    rfl
  · rw [hends, hends]
    rfl
  · rw [hends, hends]
    intro he
    have hv := vertex.injective he
    exact Sum.inr_ne_inl hv
  · obtain ⟨Q, R, _, hsmall, hcontact⟩ :=
      hD.exists_compatible_subdivision_cuts hdecl hG (fun _ => half) (fun _ => hhalf)
        vertex edge hverts hends hpoint hroute zero_lt_one
    obtain ⟨r, _, hQ⟩ := Q.exists_rotation loopDrawing_embedding hdecl
    obtain ⟨s, _, hR⟩ := R.exists_rotation hD hG
    have hwalk := (Graph.ContinuousDrawing.DiskCuts.faceNext_and_vertexSector_subdivision
      hQ hR hdecl vertex edge hends hpoint hcontact).1
    refine ⟨Q, R, hsmall, e, hcontact (e, false), hcontact (e, true), r, s, ?_, ?_, ?_⟩
    · exact (hwalk ((e, false), false)).symm
    · exact (hwalk ((e, true), false)).symm
    · exact (Equiv.Perm.sameCycle_equiv_iff (Graph.subdivisionFaceDartEquiv edge)
        _ _ hwalk ((e, false), false) ((e, true), false)).trans
        (Equiv.Perm.sameCycle_doubled r.faceNext _ _)


-- The two directed sides of a bridge reach the same original complement component.
example : let z : ℂ := (1 / 2 : ℝ)
    ∃ (x y : ℂ) (p : Path z x) (q : Path z y),
      (∀ t : unitInterval, t ≠ 0 → p t ∉ drawing.support) ∧
      (∀ t : unitInterval, t ≠ 0 → q t ∉ drawing.support) ∧
      connectedComponentIn drawing.supportᶜ x = connectedComponentIn drawing.supportᶜ y := by
  dsimp only
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf : half ∈ Ioo (0 : unitInterval) 1 :=
    ⟨(by norm_num : (0 : ℝ) < 1 / 2), (by norm_num : (1 / 2 : ℝ) < 1)⟩
  have hdecl : ∀ v ∈ twoEdges.incidenceVertices, v ∈ twoEdges.vertices := by decide
  obtain ⟨_, P, _, _, r, _, ei, f, _, _, hsupport, _, _, _, _, _, _, _, _, _, hside⟩ :=
    drawing_embedding.exists_face_map_with_edge_side_accesses hdecl (by decide)
      (fun _ => half) (fun _ => hhalf)
  let d : twoEdges.Dart := (⟨0, by decide⟩, false)
  have hleaf : ∀ e : twoEdges.Dart, e.vertex = d.vertex → e = d := by decide
  have hrot : r.rotate d = d := hleaf _ (r.vertex_rotate d)
  have hnext : r.faceNext d.reverse = d := by
    change r.rotate.symm d.reverse.reverse = d
    rw [Graph.Dart.reverse_reverse]
    exact r.rotate.symm_apply_eq.mpr hrot.symm
  have hF : (Quotient.mk _ d : r.Face) = Quotient.mk _ d.reverse := by
    simpa only [hnext] using r.face_eq_next d.reverse
  obtain ⟨_, hp₀, x, p, hp, _, hx⟩ := hside d
  obtain ⟨_, hq₀, y, q, hq, _, hy⟩ := hside d.reverse
  have hmark : drawing.route d.1 half = ((1 / 2 : ℝ) : ℂ) := by
    exact congrArg Complex.ofReal (zero_add (1 / 2 : ℝ))
  have hp' : ((1 / 2 : ℝ) : ℂ) = P.vertex (Graph.subdivisionFaceDartEquiv ei (d, true)).vertex :=
    (hp₀.trans hmark).symm
  have hq' :
      ((1 / 2 : ℝ) : ℂ) = P.vertex (Graph.subdivisionFaceDartEquiv ei (d.reverse, true)).vertex :=
    (hq₀.trans hmark).symm
  refine ⟨x, y, p.cast hp' rfl, q.cast hq' rfl, ?_, ?_, ?_⟩
  · simpa only [hsupport, Path.cast_coe] using hp
  · simpa only [hsupport, Path.cast_coe] using hq
  · rw [← hsupport, ← hx, hF, hy]
