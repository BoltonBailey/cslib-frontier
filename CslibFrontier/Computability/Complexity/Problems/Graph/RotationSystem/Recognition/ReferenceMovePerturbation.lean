/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.IntersectionParity
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.RegularContacts
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.ReferenceRouteMoves
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Realization.Basic
public import CslibFrontier.Foundations.Geometry.Polygonal.Perturbation
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.SimplifyRoutes
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Germs
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.FrozenReference
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.ReferenceCrossings
import CslibFrontier.Foundations.Geometry.Polygonal.LineEnds
import CslibFrontier.Foundations.Geometry.Polygonal.RouteInterior
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases

/-!
# Reassembling reference routes after bend perturbation

Only bends of the middle routes move. The protected segments retain the outgoing
rays and the frozen reference edges stay literal. One simultaneous placement
preserves the prescribed ray parity and separates the moved bends.
-/

public section

namespace Cslib.Complexity.Graph.RotationRecognition

open Polygonal

private theorem eval_between_line_ends (p : Route) (a b c d : ℂ)
    (hs : p.start = b) (hf : p.finish = c)
    (i : Fin (((Route.line a b).concat p).concat (Route.line c d)).segments) :
    let r := ((Route.line a b).concat p).concat (Route.line c d)
    (i.val = 0 ∧ ∀ t : ℝ, r.eval i t = AffineMap.lineMap a b t) ∨
      (∃ j : Fin p.segments, i.val = 1 + j.val ∧ ∀ t : ℝ, r.eval i t = p.eval j t) ∨
      (i.val = 1 + p.segments ∧ ∀ t : ℝ, r.eval i t = AffineMap.lineMap c d t) := by
  let left := Route.line a b
  let right := Route.line c d
  have hj : left.finish = p.start := hs.symm
  have hk : (left.concat p).finish = right.start :=
    (Route.endpoint_concat _ _ hj true).trans hf
  rcases Route.concat_eval_cases (left.concat p) right hk i with
    ⟨j, hij, he⟩ | ⟨j, hij, he⟩
  · rcases Route.concat_eval_cases left p hj j with ⟨k, hjk, hval⟩ | ⟨k, hjk, hval⟩
    · have hk0 : k.val = 0 := congrArg Fin.val (Fin.eq_zero k)
      exact Or.inl ⟨hij.trans (hjk.trans hk0),
        fun t => (he t).trans ((hval t).trans (Route.eval_line _ _ k t))⟩
    · exact Or.inr (Or.inl ⟨k, hij.trans hjk, fun t => (he t).trans (hval t)⟩)
  · have hj0 : j.val = 0 := congrArg Fin.val (Fin.eq_zero j)
    refine Or.inr (Or.inr ⟨?_, fun t => (he t).trans (Route.eval_line _ _ j t)⟩)
    rw [hij, Route.segments_concat, hj0, Nat.add_zero]
    rfl

private theorem injective_points_between_line_ends (p : Route) (a d : ℂ)
    (hp : Function.Injective p.point) (hne : a ≠ d) (ha : a ∉ p.support) (hd : d ∉ p.support) :
    Function.Injective (((Route.line a p.start).concat p).concat
      (Route.line p.finish d)).point := by
  let left := Route.line a p.start
  let right := Route.line p.finish d
  let r := (left.concat p).concat right
  have hj : (left.concat p).finish = right.start := Route.endpoint_concat _ _ rfl true
  have hsize : r.segments = p.segments + 2 := by
    change ((left.concat p).concat right).segments = _
    rw [Route.segments_concat, Route.segments_concat]
    change 1 + p.segments + 1 = _
    omega
  have source (k : Fin (r.segments + 1)) :
      (k.val = 0 ∧ r.point k = a) ∨ (k.val = r.segments ∧ r.point k = d) ∨
        ∃ j : Fin (p.segments + 1), k.val = 1 + j.val ∧ r.point k = p.point j := by
    by_cases hzero : k.val = 0
    · have hk : k = 0 := Fin.ext hzero
      subst k
      exact Or.inl ⟨rfl, (Route.endpoint_concat _ _ hj false).trans
        (Route.endpoint_concat left p rfl false)⟩
    by_cases hfinal : k.val = r.segments
    · refine Or.inr (Or.inl ⟨hfinal, ?_⟩)
      rw [show k = Fin.last r.segments from Fin.ext hfinal]
      exact Route.endpoint_concat _ _ hj true
    have hk := k.isLt
    let i : Fin r.segments := ⟨k.val - 1, by omega⟩
    have hi : i.val + 1 = k.val := by
      change k.val - 1 + 1 = k.val
      omega
    have he : r.eval i 1 = r.point k := by
      rw [Route.eval, AffineMap.lineMap_apply_one, show i.succ = k from Fin.ext hi]
    rcases eval_between_line_ends p a p.start p.finish d rfl rfl i with
      ⟨hj, hval⟩ | ⟨j, hj, hval⟩ | ⟨hj, _⟩
    · refine Or.inr (Or.inr ⟨0, ?_, ?_⟩)
      · rw [hj] at hi
        exact hi.symm
      · rw [← he, hval, AffineMap.lineMap_apply_one]
        rfl
    · refine Or.inr (Or.inr ⟨j.succ, ?_, ?_⟩)
      · change k.val = 1 + (j.val + 1)
        omega
      · rw [← he, hval, Route.eval, AffineMap.lineMap_apply_one]
    · omega
  intro i j h
  rcases source i with ⟨hi, hpi⟩ | ⟨hi, hpi⟩ | ⟨k, hi, hpi⟩ <;>
    rcases source j with ⟨hj, hpj⟩ | ⟨hj, hpj⟩ | ⟨l, hj, hpj⟩ <;> rw [hpi, hpj] at h
  · exact Fin.ext (hi.trans hj.symm)
  · exact (hne h).elim
  · exact (ha (h.symm ▸ p.point_mem_support l)).elim
  · exact (hne h.symm).elim
  · exact Fin.ext (hi.trans hj.symm)
  · exact (hd (h.symm ▸ p.point_mem_support l)).elim
  · exact (ha (h ▸ p.point_mem_support k)).elim
  · exact (hd (h ▸ p.point_mem_support k)).elim
  · obtain rfl := hp h
    exact Fin.ext (hi.trans hj.symm)

-- Index each middle segment, stub, and frozen edge separately.
private abbrev SegmentPiece {E : Type*} (frozen : E → Prop)
    (middle : {e // ¬ frozen e} → Route) :=
  ((e : {e // ¬ frozen e}) × Fin (middle e).segments) ⊕
    (({e // ¬ frozen e} × Bool) ⊕ {e // frozen e})

private def pieceEdge {E : Type*} {frozen : E → Prop}
    {middle : {e // ¬ frozen e} → Route} : SegmentPiece frozen middle → E
  | .inl j => j.1.val
  | .inr (.inl (e, _)) => e.val
  | .inr (.inr e) => e.val

private def pieceIndex {E : Type*} {frozen : E → Prop}
    {middle : {e // ¬ frozen e} → Route} : SegmentPiece frozen middle → ℕ
  | .inl j => 1 + j.2.val
  | .inr (.inl (e, b)) => if b then 1 + (middle e).segments else 0
  | .inr (.inr _) => 0

private noncomputable def pieceEndpoints {E : Type*} {frozen : E → Prop}
    {middle : {e // ¬ frozen e} → Route} (vertex : E → Bool → ℂ) :
    SegmentPiece frozen middle → ℂ × ℂ
  | .inl j => ((middle j.1).point j.2.castSucc, (middle j.1).point j.2.succ)
  | .inr (.inl (e, false)) => (vertex e.val false, (middle e).start)
  | .inr (.inl (e, true)) => ((middle e).finish, vertex e.val true)
  | .inr (.inr e) => (vertex e.val false, vertex e.val true)

private theorem exists_segment_piece_embedding {G : Graph} (D : PolygonalDrawing G)
    (frozen : Fin G.edges.length → Prop) (middle : {e // ¬ frozen e} → Route)
    (vertex : Fin G.edges.length → Bool → ℂ)
    (hfree : ∀ e : {e // ¬ frozen e},
      D.route e.val = ((Route.line (vertex e.val false) (middle e).start).concat
        (middle e)).concat (Route.line (middle e).finish (vertex e.val true)))
    (hfrozen : ∀ e, frozen e → D.route e = Route.line (vertex e false) (vertex e true)) :
    ∃ trace : D.SegmentIndex ↪ SegmentPiece frozen middle,
      (∀ i, pieceEdge (trace i) = i.1) ∧
      ∀ i, (D.segmentStart i, D.segmentFinish i) = pieceEndpoints vertex (trace i) := by
  classical
  have endpoints_eq (r : Route) (i : Fin r.segments) (a b : ℂ)
      (h : ∀ t, r.eval i t = AffineMap.lineMap a b t) :
      (r.point i.castSucc, r.point i.succ) = (a, b) := by
    have h₀ := h 0
    have h₁ := h 1
    simp only [Route.eval, AffineMap.lineMap_apply_zero] at h₀
    simp only [Route.eval, AffineMap.lineMap_apply_one] at h₁
    exact Prod.ext h₀ h₁
  have hexists (e : Fin G.edges.length) : ∀ i : Fin (D.route e).segments,
      ∃ k : SegmentPiece frozen middle, pieceEdge k = e ∧ pieceIndex k = i.val ∧
        ((D.route e).point i.castSucc, (D.route e).point i.succ) = pieceEndpoints vertex k := by
    by_cases he : frozen e
    · rw [hfrozen e he]
      intro i
      refine ⟨.inr (.inr ⟨e, he⟩), rfl, ?_, endpoints_eq _ i _ _ (Route.eval_line _ _ i)⟩
      exact congrArg Fin.val (Fin.eq_zero i).symm
    · let f : {e // ¬ frozen e} := ⟨e, he⟩
      rw [show D.route e = _ from hfree f]
      intro i
      rcases eval_between_line_ends (middle f) (vertex e false) (middle f).start
          (middle f).finish (vertex e true) rfl rfl i with
        ⟨hi, hval⟩ | ⟨j, hi, hval⟩ | ⟨hi, hval⟩
      · exact ⟨.inr (.inl (f, false)), rfl, hi.symm, endpoints_eq _ i _ _ hval⟩
      · exact ⟨.inl ⟨f, j⟩, rfl, hi.symm, endpoints_eq _ i _ _ hval⟩
      · exact ⟨.inr (.inl (f, true)), rfl, hi.symm, endpoints_eq _ i _ _ hval⟩
  choose source hsource using fun i : D.SegmentIndex => hexists i.1 i.2
  refine ⟨⟨source, ?_⟩, fun i => (hsource i).1, fun i => (hsource i).2.2⟩
  intro i j h
  have hedge := (hsource i).1.symm.trans ((congrArg pieceEdge h).trans (hsource j).1)
  have hindex := (hsource i).2.1.symm.trans ((congrArg pieceIndex h).trans (hsource j).2.1)
  obtain ⟨e, i⟩ := i
  obtain ⟨f, j⟩ := j
  change e = f at hedge
  subst f
  cases Fin.ext hindex
  rfl

private theorem im_ne_lineMap {a b : ℂ} (hab : a.im ≠ b.im) {t : ℝ} (ht : t ≠ 0) :
    a.im ≠ (AffineMap.lineMap a b t).im := by
  intro h
  simp only [AffineMap.lineMap_apply_module', Complex.add_im, Complex.smul_im, Complex.sub_im,
    smul_eq_mul] at h
  have hz : t * (b.im - a.im) = 0 := by linarith only [h]
  exact hab (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ht)).symm

private theorem reference_frozen_disjoint_open {I : FixedRotationInput} (hI : Valid I)
    {e f : Fin (subdivisionGraph I).edges.length} (hef : e ≠ f)
    (he : ((frame I).segments.getD e.val ((0, 0), false)).frozen = true)
    (hf : ((frame I).segments.getD f.val ((0, 0), false)).frozen = true) :
    let ref := referenceDrawing I
    let a (i : Fin (subdivisionGraph I).edges.length) := ref.vertex (Dart.vertex (i, false))
    let b (i : Fin (subdivisionGraph I).edges.length) := ref.vertex (Dart.vertex (i, true))
    Disjoint (segment ℝ (a e) (b e)) (openSegment ℝ (a f) (b f)) := by
  dsimp only
  have stored (i : Fin (subdivisionGraph I).edges.length)
      (hi : ((frame I).segments.getD i.val ((0, 0), false)).frozen = true) :
      ((subdivide I)[i.val]'(by simpa only [subdivisionGraph, List.length_map] using
        i.isLt)).frozen = true := by
    have hindex : i.val < (subdivide I).length := by
      simpa only [subdivisionGraph, List.length_map] using i.isLt
    simpa only [frame, List.getD_eq_getElem _ _ hindex] using hi
  refine Set.disjoint_left.mpr fun z hz hw => ?_
  rw [segment_eq_image_lineMap] at hz
  rw [openSegment_eq_image_lineMap] at hw
  obtain ⟨s, hs, hsz⟩ := hz
  obtain ⟨t, ht, htz⟩ := hw
  have hval : ((referenceDrawing I).route e).eval 0 s = ((referenceDrawing I).route f).eval 0 t :=
    (Route.eval_line _ _ _ _).trans ((hsz.trans htz.symm).trans (Route.eval_line _ _ _ _).symm)
  obtain ⟨_, c, _, hc, _⟩ := referenceDrawing_frozen_edge_contacts hI e f hef
    (stored e he) (stored f hf) 0 0 hs ⟨ht.1.le, ht.2.le⟩ hval
  exact Route.not_atEnd_of_mem_Ioo _ 0 ht c hc

/-- Realize the prescribed horizontal ray-parity moves by a drawing with regular contacts.
The frozen routes and declared vertices stay fixed, and all outgoing germs keep
their rays. Every segment, including the short end cuts, is nonhorizontal. A
listed point also avoids each reference route with disjoint graph endpoints. -/
theorem exists_reference_drawing_with_regular_move_contacts {I : FixedRotationInput}
    (hI : Valid I) (moves : Moves (frame I)) (hfrozen : FrozenMoves (frame I) moves) :
    let G := subdivisionGraph I
    let ref := referenceDrawing I
    let E := Fin G.edges.length
    let frozen (e : E) := ((frame I).segments.getD e.val ((0, 0), false)).frozen = true
    ∃ D : PolygonalDrawing G, D.vertex = ref.vertex ∧
      (∀ e, frozen e → D.route e = ref.route e) ∧
      (∀ e side, ∃ k : ℝ, 0 < k ∧ (D.route e).germ side = k • (ref.route e).germ side) ∧
      (∀ e (v : Fin (frame I).vertexCount),
        (D.route e).rayParity 1 (D.vertex v.val) =
          (ref.route e).rayParity 1 (ref.vertex v.val) + readMove (frame I) moves e.val v.val) ∧
      D.HasRegularContacts ∧
      (∀ i : D.SegmentIndex, (D.segmentStart i).im ≠ (D.segmentFinish i).im) ∧
      ∀ e f : E, (∀ b c, Dart.vertex (e, b) ≠ Dart.vertex (f, c)) →
        ∀ k : Fin ((D.route e).segments + 1), (D.route e).point k ∉ (ref.route f).support := by
  classical
  let G := subdivisionGraph I
  let ref := referenceDrawing I
  let E := Fin G.edges.length
  let frozen (e : E) := ((frame I).segments.getD e.val ((0, 0), false)).frozen = true
  let Free := {e : E // ¬ frozen e}
  obtain ⟨ρ, _, δ, hδ, hboxes, hlocal, hstub⟩ := exists_reference_move_stub_isolation hI
  obtain ⟨hcut, hportInj, hportAvoid⟩ := hstub δ ⟨hδ.1, le_rfl⟩
  obtain ⟨raw, hv, hkeep, hscale, _, hparity, hmiddle⟩ :=
    exists_reference_drawing_with_move_rayParity hI moves hfrozen hδ (u := 1) one_ne_zero
  simp only [hv] at hparity hmiddle
  choose p hpStart hpFinish hpCount hpRoute hpMiss using
    fun e : Free => hmiddle e.val e.property
  let observations := G.vertices.toFinset.image ref.vertex
  have hobs : (↑observations : Set ℂ) = ref.vertex '' {v | v ∈ G.vertices} := by
    simp only [observations, Finset.coe_image, List.coe_toFinset]
  have hmiss (e : Free) (z : ℂ) (hz : z ∈ observations) : z ∉ (p e).support := by
    have hz' : z ∈ ref.vertex '' {v | v ∈ G.vertices} := hobs ▸ hz
    obtain ⟨v, hv, rfl⟩ := hz'
    exact hpMiss e ⟨v, List.mem_range.mp hv⟩
  obtain ⟨placed, _, hstable, hinj, hfixed, hspans, htriple, hheight⟩ :=
    Route.exists_replaceBends_avoiding_spans p observations observations hmiss one_pos
  let q (e : Free) := (p e).replaceBends (placed e)
  have hpoint (v : ℕ) (hv : v ∈ G.vertices) : ref.vertex v ∈ observations :=
    Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv)
  let a (e : E) := ref.vertex (Dart.vertex (e, false))
  let b (e : E) := ref.vertex (Dart.vertex (e, true))
  let m (e : E) := AffineMap.lineMap (a e) (b e) (1 / 2 : ℝ)
  let c (e : E) := AffineMap.lineMap (a e) (m e) δ
  let d (e : E) := AffineMap.lineMap (m e) (b e) (1 - δ)
  let left (e : E) := Route.line (a e) (c e)
  let right (e : E) := Route.line (d e) (b e)
  have hs (e : Free) : (q e).start = c e.val :=
    (Route.start_replaceBends _ _).trans (hpStart e)
  have hf (e : Free) : (q e).finish = d e.val :=
    (Route.finish_replaceBends _ _).trans (hpFinish e)
  have hj (e : Free) : (left e.val).finish = (q e).start := (hs e).symm
  have hk (e : Free) : ((left e.val).concat (q e)).finish = (right e.val).start :=
    (Route.endpoint_concat _ _ (hj e) true).trans (hf e)
  have hjRaw (e : Free) : (left e.val).finish = (p e).start := (hpStart e).symm
  have hkRaw (e : Free) : ((left e.val).concat (p e)).finish = (right e.val).start :=
    (Route.endpoint_concat _ _ (hjRaw e) true).trans (hpFinish e)
  let route (e : E) := if he : frozen e then ref.route e else
    ((left e).concat (q ⟨e, he⟩)).concat (right e)
  have hroute (e : Free) : route e.val = ((left e.val).concat (q e)).concat (right e.val) :=
    dite_eq_right e.property
  have hend (e : E) (side : Bool) :
      (route e).endpoint side = ref.vertex (Dart.vertex (e, side)) := by
    by_cases he : frozen e
    · rw [show route e = ref.route e from dite_eq_left he, ref.endpoint_eq]
    · let f : Free := ⟨e, he⟩
      rw [hroute f, Route.endpoint_concat _ _ (hk f), Route.endpoint_concat _ _ (hj f)]
      cases side <;> rfl
  let D : PolygonalDrawing G := ⟨ref.vertex, route, hend⟩
  let bend (d : (e : Free) × Fin (q e).bends) := (q d.1).point d.2.castSucc.succ
  let fixed := ref.vertex '' {v | v ∈ G.vertices} ∪
    Set.range (fun e => (q e).start) ∪ Set.range (fun e => (q e).finish)
  have hbend : bend = fun d => placed d.1 d.2 :=
    funext fun d => Route.point_replaceBends (p d.1) (placed d.1) d.2
  have hqfixed : fixed = (↑observations : Set ℂ) ∪
      Set.range (fun e => (p e).start) ∪ Set.range (fun e => (p e).finish) := by
    simp only [fixed, q, Route.start_replaceBends, Route.finish_replaceBends, hobs]
  have hfree (e : Free) : D.route e.val =
      ((Route.line (a e.val) (q e).start).concat (q e)).concat
        (Route.line (q e).finish (b e.val)) := by
    rw [hs e, hf e]
    exact hroute e
  obtain ⟨trace, htraceEdge, htrace⟩ := exists_segment_piece_embedding D frozen q
    (fun e s => ref.vertex (Dart.vertex (e, s))) hfree (fun e he => dite_eq_left he)
  let verts := ref.vertex '' {v | v ∈ G.vertices}
  have hvertexMem (a : Dart G) : a.vertex ∈ G.vertices :=
    RotationSystem.vertex_mem (subdivisionGraph_endpoints_declared hI) a
  have hdeclared (e : E) (s : Bool) : ref.vertex (Dart.vertex (e, s)) ∈ verts :=
    ⟨Dart.vertex (e, s), hvertexMem (e, s), rfl⟩
  have hport (e : Free) (s : Bool) : (q e).endpoint s =
      AffineMap.lineMap (ref.vertex (Dart.vertex (e.val, s))) ((ref.route e.val).eval 0 (1 / 2))
        δ := by
    have hm : (ref.route e.val).eval 0 (1 / 2) = m e.val := Route.eval_line _ _ _ _
    rw [hm]
    cases s
    · exact hs e
    · exact (hf e).trans (AffineMap.lineMap_apply_one_sub _ _ _)
  have hends : Function.Injective (fun x : Free × Bool => (q x.1).endpoint x.2) := by
    intro x y h
    have hp := hportInj ((hport x.1 x.2).symm.trans (h.trans (hport y.1 y.2)))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (congrArg (fun d : Dart G => d.2) hp)
  have hportMem (e : Free) (s : Bool) : (q e).endpoint s ∈ fixed := by
    cases s
    · exact Or.inl (Or.inr ⟨e, rfl⟩)
    · exact Or.inr ⟨e, rfl⟩
  -- Port and bend coordinates identify their owning edge.
  let owned (e : E) (z : ℂ) : Prop :=
    z ∈ verts ∨
      (∃ x : Free × Bool, x.1.val = e ∧ (q x.1).endpoint x.2 = z) ∨
      ∃ x : (f : Free) × Fin (q f).bends, x.1.val = e ∧ bend x = z
  have middle_owned (e : Free) (k : Fin ((q e).bends + 2)) : owned e.val ((q e).point k) := by
    refine Fin.lastCases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) k
    · exact Or.inr (Or.inl ⟨(e, true), rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨(e, false), rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨⟨e, l⟩, rfl, rfl⟩)
  let endpts : SegmentPiece frozen q → ℂ × ℂ :=
    pieceEndpoints (fun e s => ref.vertex (Dart.vertex (e, s)))
  have piece_owned (k : SegmentPiece frozen q) (s : Bool) :
      owned (pieceEdge k) (if s then (endpts k).2 else (endpts k).1) := by
    rcases k with ⟨e, j⟩ | (⟨e, b⟩ | e)
    · cases s
      · exact middle_owned e j.castSucc
      · exact middle_owned e j.succ
    · cases b <;> cases s
      · exact Or.inl (hdeclared e.val false)
      · exact Or.inr (Or.inl ⟨(e, false), rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨(e, true), rfl, rfl⟩)
      · exact Or.inl (hdeclared e.val true)
    · cases s
      · exact Or.inl (hdeclared e.val false)
      · exact Or.inl (hdeclared e.val true)
  have end_owned (i : D.SegmentIndex) {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
      owned i.1 ((D.route i.1).eval i.2 t) := by
    obtain ht | ht := ht
    · rw [show t = 0 from ht, Route.eval, AffineMap.lineMap_apply_zero]
      change owned i.1 (D.segmentStart i)
      have he : D.segmentStart i = (endpts (trace i)).1 := congrArg Prod.fst (htrace i)
      rw [← htraceEdge i, he]
      exact piece_owned (trace i) false
    · rw [show t = 1 from ht, Route.eval, AffineMap.lineMap_apply_one]
      change owned i.1 (D.segmentFinish i)
      have he : D.segmentFinish i = (endpts (trace i)).2 := congrArg Prod.snd (htrace i)
      rw [← htraceEdge i, he]
      exact piece_owned (trace i) true
  have movedInj : Function.Injective bend := by
    rw [hbend]
    exact hinj
  have movedAvoid (x : (f : Free) × Fin (q f).bends) : bend x ∉ fixed := by
    rw [hbend, hqfixed]
    exact hfixed x
  have movedSpan (x) (a b : ℂ) (ha : a ∈ fixed ∪ Set.range bend)
      (hb : b ∈ fixed ∪ Set.range bend) (hab : a ≠ b) (hxa : bend x ≠ a) (hxb : bend x ≠ b) :
      bend x ∉ affineSpan ℝ ({a, b} : Set ℂ) := by
    rw [hbend, hqfixed] at ha hb
    rw [hbend] at hxa hxb ⊢
    exact hspans x a b ha hb hab hxa hxb
  have movedTriple : Cslib.NoTripleLineContact (fixed ∪ Set.range bend) (Set.range bend) := by
    rw [hbend, hqfixed]
    exact htriple
  have movedHeight (x) (z : ℂ) (hz : z ∈ fixed ∪ Set.range bend) (hne : bend x ≠ z) :
      (bend x).im ≠ z.im := by
    rw [hbend, hqfixed] at hz
    rw [hbend] at hne ⊢
    exact hheight x z hz hne
  have hshared : D.SharedSegmentEndsAreVertices := by
    intro i j hij s t hs ht he
    have hi := end_owned i hs
    have hj : owned j.1 ((D.route i.1).eval i.2 s) := he.symm ▸ end_owned j ht
    rcases hi with hv' | ⟨x, hx, hpx⟩ | ⟨x, hx, hpx⟩
    · exact hv'
    · rcases hj with hv' | ⟨y, hy, hpy⟩ | ⟨y, _, hpy⟩
      · exact hv'
      · have h := congrArg (fun d : Free × Bool => d.1.val) (hends (hpx.trans hpy.symm))
        exact (hij (hx.symm.trans (h.trans hy))).elim
      · exact (movedAvoid y (hpy.trans hpx.symm ▸ hportMem x.1 x.2)).elim
    · rcases hj with hv' | ⟨y, _, hpy⟩ | ⟨y, hy, hpy⟩
      · exact hv'
      · exact (movedAvoid x (hpx.trans hpy.symm ▸ hportMem y.1 y.2)).elim
      · have h := congrArg (fun d : (f : Free) × Fin (q f).bends => d.1.val)
          (movedInj (hpx.trans hpy.symm))
        exact (hij (hx.symm.trans (h.trans hy))).elim
  have hrefContact (e : E) {s : ℝ} (ht : s ∈ Set.Icc 0 1) {v : ℕ} (hv : v ∈ G.vertices)
      (he : AffineMap.lineMap (a e) (b e) s = ref.vertex v) :
      (s = 0 ∧ Dart.vertex (e, false) = v) ∨ (s = 1 ∧ Dart.vertex (e, true) = v) := by
    have hhit : (ref.route e).eval 0 s = ref.vertex v :=
      (Route.eval_line (a e) (b e) 0 s).trans he
    obtain ⟨side, hside, hv'⟩ := referenceDrawing_vertex_contacts hI e 0 ht hv hhit
    have hparam := (Route.atEnd_line_iff (a e) (b e) 0 s side).mp hside
    cases side
    · exact Or.inl ⟨hparam, hv'⟩
    · exact Or.inr ⟨hparam, hv'⟩
  -- The protected balls and the frozen drawing control contacts among fixed pieces.
  let Fixed := (Free × Bool) ⊕ {e // frozen e}
  let S := SegmentPiece frozen q
  let inside (k : S) := openSegment ℝ (endpts k).1 (endpts k).2
  let closed (k : S) := segment ℝ (endpts k).1 (endpts k).2
  let center (x : Free × Bool) := Dart.vertex (x.1.val, x.2)
  let stub (x : Free × Bool) := segment ℝ (ref.vertex (center x)) ((q x.1).endpoint x.2)
  have stub_mem (x : Free × Bool) {z : ℂ} (hz : z ∈ stub x) :
      z ∈ Metric.closedBall (ref.vertex (center x)) ρ ∧ z ∈ (ref.route x.1.val).support := by
    change z ∈ segment ℝ (ref.vertex (center x)) ((q x.1).endpoint x.2) at hz
    rw [hport] at hz
    exact hcut (x.1.val, x.2) hz
  have stub_closed (x : Free × Bool) : closed (.inr (.inl x)) = stub x := by
    rcases x with ⟨e, s⟩
    cases s
    · rfl
    · exact segment_symm ℝ _ _
  have stub_open (x : Free × Bool) : inside (.inr (.inl x)) =
      openSegment ℝ (ref.vertex (center x)) ((q x.1).endpoint x.2) := by
    rcases x with ⟨e, s⟩
    cases s
    · rfl
    · exact openSegment_symm ℝ _ _
  have port_ne (x : Free × Bool) : ref.vertex (center x) ≠ (q x.1).endpoint x.2 := by
    intro h
    apply hportAvoid (x.1.val, x.2)
    change AffineMap.lineMap (ref.vertex (center x)) ((ref.route x.1.val).eval 0 (1 / 2))
      δ ∈ verts
    rw [← hport x.1 x.2, ← h]
    exact hdeclared x.1.val x.2
  have out_ne (e : E) : a e ≠ b e := by
    intro h
    exact (subdivision_endpoint_spec hI e).2
      (referenceDrawing_vertices_injective hI (hvertexMem (e, false)) (hvertexMem (e, true)) h)
  have stub_contact (x y : Free × Bool) (hxy : x ≠ y) {z : ℂ}
      (hx : z ∈ stub x) (hy : z ∈ stub y) : z = ref.vertex (center y) := by
    obtain ⟨hxb, hxs⟩ := stub_mem x hx
    obtain ⟨hyb, hys⟩ := stub_mem y hy
    by_cases he : x.1.val = y.1.val
    · have hs : x.2 ≠ y.2 := fun h => hxy (Prod.ext (Subtype.ext he) h)
      have hv : center x ≠ center y := by
        change Dart.vertex (x.1.val, x.2) ≠ Dart.vertex (y.1.val, y.2)
        rw [← he]
        have hne := (subdivision_endpoint_spec hI x.1.val).2
        cases hx : x.2 <;> cases hy : y.2
        · exact (hs (hx.trans hy.symm)).elim
        · exact hne
        · exact hne.symm
        · exact (hs (hx.trans hy.symm)).elim
      exact (Set.disjoint_left.mp
        (hboxes (center x) (hvertexMem (x.1.val, x.2)) (center y)
          (hvertexMem (y.1.val, y.2)) hv) hxb hyb).elim
    · exact hlocal (center y) (hvertexMem (y.1.val, y.2)) y.1.val x.1.val
        (fun h => he h.symm) z hyb hys hxs
  have kept_mem (e : {e // frozen e}) {z : ℂ} (hz : z ∈ closed (.inr (.inr e))) :
      z ∈ (ref.route e.val).support :=
    (Route.support_line _ _).symm ▸ hz
  have stub_kept_contact (x : Free × Bool) (e : {e // frozen e}) {z : ℂ}
      (hx : z ∈ stub x) (he : z ∈ closed (.inr (.inr e))) : z = ref.vertex (center x) := by
    obtain ⟨hb, hs⟩ := stub_mem x hx
    have hne : x.1.val ≠ e.val := fun h => x.1.property (h ▸ e.property)
    exact hlocal (center x) (hvertexMem (x.1.val, x.2)) x.1.val e.val hne z hb hs (kept_mem e he)
  have fix_disjoint (k l : Fixed) (hne : k ≠ l) : Disjoint (closed (.inr k)) (inside (.inr l)) := by
    refine Set.disjoint_left.mpr fun z hz hw => ?_
    rcases k with x | e <;> rcases l with y | f
    · rw [stub_closed] at hz
      have h := stub_contact x y (fun h => hne (congrArg Sum.inl h)) hz
        (stub_closed y ▸ openSegment_subset_segment ℝ _ _ hw)
      rw [stub_open, h] at hw
      exact port_ne y (left_mem_openSegment_iff.mp hw)
    · rw [stub_closed] at hz
      have he := stub_kept_contact x f hz (openSegment_subset_segment ℝ _ _ hw)
      change z ∈ openSegment ℝ (a f.val) (b f.val) at hw
      rw [openSegment_eq_image_lineMap] at hw
      obtain ⟨t, ht, hval⟩ := hw
      obtain ⟨h, _⟩ | ⟨h, _⟩ :=
        hrefContact f.val ⟨ht.1.le, ht.2.le⟩ (hvertexMem (x.1.val, x.2)) (hval.trans he)
      · exact ht.1.ne' h
      · exact ht.2.ne h
    · have h := stub_kept_contact y e
        (stub_closed y ▸ openSegment_subset_segment ℝ _ _ hw) hz
      rw [stub_open, h] at hw
      exact port_ne y (left_mem_openSegment_iff.mp hw)
    · change z ∈ segment ℝ (a e.val) (b e.val) at hz
      change z ∈ openSegment ℝ (a f.val) (b f.val) at hw
      have hef : e.val ≠ f.val := fun h => hne (congrArg Sum.inr (Subtype.ext h))
      exact Set.disjoint_left.mp (reference_frozen_disjoint_open hI hef e.property f.property) hz hw
  have positive_bends (e : Free) : 0 < (q e).bends := by
    have hcount : 2 ≤ (q e).bends + 1 := hpCount e
    omega
  -- Each middle segment uses a moved endpoint and has its own supporting line.
  obtain ⟨middleInj, middlePoints, middleLines, separated⟩ :=
    Route.family_affineSpan_separation q verts positive_bends hends movedInj movedAvoid movedSpan
  have fixedPoints (k : Fixed) :
      let p := endpts (.inr k)
      p.1 ∈ fixed ∧ p.2 ∈ fixed ∧ p.1 ≠ p.2 := by
    rcases k with ⟨e, s⟩ | e
    · cases s
      · exact ⟨Or.inl (Or.inl (hdeclared e.val false)), hportMem e false, port_ne (e, false)⟩
      · exact ⟨hportMem e true, Or.inl (Or.inl (hdeclared e.val true)), (port_ne (e, true)).symm⟩
    · exact ⟨Or.inl (Or.inl (hdeclared e.val false)),
        Or.inl (Or.inl (hdeclared e.val true)), out_ne e.val⟩
  let line (k : S) := affineSpan ℝ ({(endpts k).1, (endpts k).2} : Set ℂ)
  have insideLine (k : S) {z : ℂ} (hz : z ∈ inside k) : z ∈ line k := by
    change z ∈ openSegment ℝ (endpts k).1 (endpts k).2 at hz
    rw [openSegment_eq_image_lineMap] at hz
    obtain ⟨t, _, rfl⟩ := hz
    exact AffineMap.lineMap_mem_affineSpan_pair t _ _
  have piecePoints (k : S) :
      (endpts k).1 ∈ fixed ∪ Set.range bend ∧ (endpts k).2 ∈ fixed ∪ Set.range bend ∧
        (endpts k).1 ≠ (endpts k).2 := by
    rcases k with j | k
    · obtain ⟨ha, hb, _, hne⟩ := middlePoints j
      exact ⟨ha, hb, hne⟩
    · obtain ⟨ha, hb, hne⟩ := fixedPoints k
      exact ⟨Or.inl ha, Or.inl hb, hne⟩
  have refHeight (e : E) : (a e).im ≠ (b e).im := referenceDrawing_segment_im_ne hI e 0
  have pieceHeight (k : S) : (endpts k).1.im ≠ (endpts k).2.im := by
    rcases k with j | (⟨e, s⟩ | e)
    · obtain ⟨ha, hb, hm, hne⟩ := middlePoints j
      rcases hm with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact congrArg Complex.im hx ▸ movedHeight x _ hb (hx.trans_ne hne)
      · exact (congrArg Complex.im hx ▸ movedHeight x _ ha (hx.trans_ne hne.symm)).symm
    · cases s
      · change (a e.val).im ≠ (q e).start.im
        rw [hs e]
        exact im_ne_lineMap (im_ne_lineMap (refHeight e.val) (by norm_num : (1 / 2 : ℝ) ≠ 0))
          hδ.1.ne'
      · change (q e).finish.im ≠ (b e.val).im
        rw [hf e]
        change (AffineMap.lineMap (m e.val) (b e.val) (1 - δ)).im ≠ (b e.val).im
        rw [AffineMap.lineMap_apply_one_sub]
        have hm : m e.val = AffineMap.lineMap (b e.val) (a e.val) (1 / 2 : ℝ) := by
          calc
            _ = AffineMap.lineMap (a e.val) (b e.val) (1 - (1 / 2 : ℝ)) := by
              rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
            _ = _ := AffineMap.lineMap_apply_one_sub _ _ _
        rw [hm]
        exact (im_ne_lineMap (im_ne_lineMap (refHeight e.val).symm
          (by norm_num : (1 / 2 : ℝ) ≠ 0)) hδ.1.ne').symm
    · exact refHeight e.val
  have pieceLines (k l : S) (hne : k ≠ l) {z : ℂ} (hk : z ∈ inside k) (hl : z ∈ inside l) :
      line k ≠ line l := by
    rcases k with a | a <;> rcases l with b | b
    · exact middleLines.ne (fun h => hne (congrArg Sum.inl h))
    · obtain ⟨ha, hb, hne'⟩ := fixedPoints b
      exact separated a _ ha _ hb hne'
    · obtain ⟨ha, hb, hne'⟩ := fixedPoints a
      exact (separated b _ ha _ hb hne').symm
    · exact (Set.disjoint_left.mp (fix_disjoint a b (fun h => hne (congrArg Sum.inr h)))
        (openSegment_subset_segment ℝ _ _ hk) hl).elim
  have traceInside (i : D.SegmentIndex) {z : ℂ}
      (hz : z ∈ openSegment ℝ (D.segmentStart i) (D.segmentFinish i)) :
      z ∈ inside (trace i) := by
    have he : (D.segmentStart i, D.segmentFinish i) = endpts (trace i) := htrace i
    change z ∈ openSegment ℝ (endpts (trace i)).1 (endpts (trace i)).2
    rw [← congrArg Prod.fst he, ← congrArg Prod.snd he]
    exact hz
  have traceLine (i : D.SegmentIndex) :
      affineSpan ℝ ({D.segmentStart i, D.segmentFinish i} : Set ℂ) = line (trace i) :=
    congrArg (fun p : ℂ × ℂ => affineSpan ℝ ({p.1, p.2} : Set ℂ)) (htrace i)
  have noTriple (f : Fin 3 ↪ D.SegmentIndex) (z : ℂ)
      (hz : ∀ i, z ∈ openSegment ℝ (D.segmentStart (f i)) (D.segmentFinish (f i))) :
      False := by
    let k := f.trans trace
    have hin (i : Fin 3) : z ∈ inside (k i) := traceInside (f i) (hz i)
    have hmove : ∃ i, (endpts (k i)).1 ∈ Set.range bend ∨ (endpts (k i)).2 ∈ Set.range bend := by
      rcases h₀ : k 0 with a | a
      · exact ⟨0, h₀.symm ▸ (middlePoints a).2.2.1⟩
      rcases h₁ : k 1 with b | b
      · exact ⟨1, h₁.symm ▸ (middlePoints b).2.2.1⟩
      · have hn : a ≠ b := fun h => (by decide : (0 : Fin 3) ≠ 1)
          (k.injective (h₀.trans ((congrArg Sum.inr h).trans h₁.symm)))
        exact (Set.disjoint_left.mp (fix_disjoint a b hn)
          (openSegment_subset_segment ℝ _ _ (h₀ ▸ hin 0)) (h₁ ▸ hin 1)).elim
    have hpair : Pairwise (fun i j : Fin 3 => line (k i) ≠ line (k j)) := by
      intro i j hij
      exact pieceLines _ _ (k.injective.ne hij) (hin i) (hin j)
    obtain ⟨i, hi⟩ := movedTriple (fun i => (endpts (k i)).1) (fun i => (endpts (k i)).2)
      z (fun i => piecePoints (k i)) hmove hpair (fun i => insideLine _ (hin i))
    have h := hin i
    change z ∈ openSegment ℝ (endpts (k i)).1 (endpts (k i)).2 at h
    rcases hi with hi | hi
    · exact (piecePoints (k i)).2.2 (left_mem_openSegment_iff.mp (hi ▸ h))
    · exact (piecePoints (k i)).2.2 (right_mem_openSegment_iff.mp (hi ▸ h))
  have hgerms (e : E) (side : Bool) :
      ∃ k : ℝ, 0 < k ∧ (D.route e).germ side = k • (ref.route e).germ side := by
    by_cases he : frozen e
    · refine ⟨1, one_pos, ?_⟩
      change (route e).germ side = _
      rw [show route e = ref.route e from dite_eq_left he, one_smul]
    · let f : Free := ⟨e, he⟩
      obtain ⟨k, hk', heq⟩ := hscale e side
      refine ⟨k, hk', ?_⟩
      change (route e).germ side = _
      rw [hroute f, Route.germ_concat _ _ (hk f), Route.germ_concat _ _ (hj f)]
      rw [show raw.route e = _ from hpRoute f, Route.germ_concat _ _ (hkRaw f),
        Route.germ_concat _ _ (hjRaw f)] at heq
      cases side <;> exact heq
  have hpar (e : E) (v : Fin (frame I).vertexCount) :
      (D.route e).rayParity 1 (D.vertex v.val) =
        (ref.route e).rayParity 1 (ref.vertex v.val) + readMove (frame I) moves e.val v.val := by
    change (route e).rayParity 1 (ref.vertex v.val) = _
    by_cases he : frozen e
    · calc
        _ = (raw.route e).rayParity 1 (ref.vertex v.val) := by
          rw [show route e = ref.route e from dite_eq_left he, hkeep e he]
        _ = _ := hparity e v
    · let f : Free := ⟨e, he⟩
      rw [hroute f, Route.rayParity_concat _ _ (hk f), Route.rayParity_concat _ _ (hj f),
        (hstable f _ (hpoint v.val (List.mem_range.mpr v.isLt))).2 1,
        ← Route.rayParity_concat _ _ (hjRaw f), ← Route.rayParity_concat _ _ (hkRaw f),
        ← hpRoute f]
      exact hparity e v
  have vertexContacts (e : E) :
      ∀ (i : Fin (D.route e).segments) (t : ℝ), t ∈ Set.Icc 0 1 →
        ∀ v ∈ G.vertices, (D.route e).eval i t = D.vertex v →
          ∃ side, (D.route e).AtEnd i t side ∧ Dart.vertex (e, side) = v := by
    change ∀ (i : Fin (route e).segments) (t : ℝ), t ∈ Set.Icc 0 1 →
      ∀ v ∈ G.vertices, (route e).eval i t = ref.vertex v →
        ∃ side, (route e).AtEnd i t side ∧ Dart.vertex (e, side) = v
    by_cases he : frozen e
    · rw [show route e = ref.route e from dite_eq_left he]
      exact fun i _ ht _ hv h => referenceDrawing_vertex_contacts hI e i ht hv h
    · let f : Free := ⟨e, he⟩
      rw [hroute f]
      intro i t ht v hv hhit
      have hscalePos : 0 < δ * (1 / 2 : ℝ) := mul_pos hδ.1 (by norm_num)
      have hscaleLt : δ * (1 / 2 : ℝ) < 1 := by linarith [hδ.2]
      rcases eval_between_line_ends (q f) (a e) (c e) (d e) (b e) (hs f) (hf f) i with
        ⟨hi, hval⟩ | ⟨j, _, hval⟩ | ⟨hi, hval⟩
      · have hh : AffineMap.lineMap (a e) (b e) (t * (δ * (1 / 2))) = ref.vertex v := by
          have h := (hval t).symm.trans hhit
          simpa only [c, m, AffineMap.lineMap_lineMap_right, mul_assoc] using h
        have hmul := mul_le_mul_of_nonneg_right ht.2 hscalePos.le
        have hlt : t * (δ * (1 / 2)) < 1 := by linarith only [hmul, hscaleLt]
        obtain ⟨hzero, hvertex⟩ | ⟨hone, _⟩ :=
          hrefContact e ⟨mul_nonneg ht.1 hscalePos.le, hlt.le⟩ hv hh
        · have ht0 := (mul_eq_zero.mp hzero).resolve_right hscalePos.ne'
          refine ⟨false, ?_, hvertex⟩
          change (i.val : ℝ) + t = 0
          simp only [hi, ht0, Nat.cast_zero, add_zero]
        · exact (hlt.ne hone).elim
      · exact ((hstable f _ (hpoint _ hv)).1
          (((hval t).symm.trans hhit) ▸ (q f).at_mem_support j ht)).elim
      · have hh : AffineMap.lineMap (a e) (b e) (1 - (1 - t) * (δ * (1 / 2))) =
            ref.vertex v := by
          have h := (hval t).symm.trans hhit
          simpa only [d, m, AffineMap.lineMap_lineMap_left, sub_sub_cancel, mul_assoc,
            show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num] using h
        have hmul := mul_le_mul_of_nonneg_right (sub_le_self (1 : ℝ) ht.1) hscalePos.le
        have hpos : 0 < 1 - (1 - t) * (δ * (1 / 2)) := by linarith only [hmul, hscaleLt]
        have hle := sub_le_self (1 : ℝ) (mul_nonneg (sub_nonneg.mpr ht.2) hscalePos.le)
        obtain ⟨hzero, _⟩ | ⟨hone, hvertex⟩ := hrefContact e ⟨hpos.le, hle⟩ hv hh
        · exact (hpos.ne' hzero).elim
        · have heq : (1 - t) * (δ * (1 / 2)) = 0 := by linarith only [hone]
          have ht1 : t = 1 := (sub_eq_zero.mp
            ((mul_eq_zero.mp heq).resolve_right hscalePos.ne')).symm
          refine ⟨true, ?_, hvertex⟩
          change (i.val : ℝ) + t = (((left e).concat (q f)).concat (right e)).segments
          rw [hi, ht1, Route.segments_concat, Route.segments_concat]
          change (↑(1 + (q f).segments) : ℝ) + 1 = ↑(1 + (q f).segments + 1)
          simp only [Nat.cast_add, Nat.cast_one]
  have pointsInjective (e : E) : Function.Injective (D.route e).point := by
    by_cases he : frozen e
    · rw [show D.route e = Route.line (a e) (b e) from dite_eq_left he]
      intro i j hij
      change Fin 2 at i j
      fin_cases i <;> fin_cases j
      · rfl
      · exact (out_ne e hij).elim
      · exact (out_ne e hij.symm).elim
      · rfl
    · let f : Free := ⟨e, he⟩
      rw [show D.route e = _ from hfree f]
      exact injective_points_between_line_ends (q f) _ _ (middleInj f) (out_ne e)
        (hstable f _ (hpoint _ (hvertexMem (e, false)))).1
        (hstable f _ (hpoint _ (hvertexMem (e, true)))).1
  have open_ends_ne {x a b : ℂ} (hab : a ≠ b) (hx : x ∈ openSegment ℝ a b) :
      x ≠ a ∧ x ≠ b :=
    ⟨fun h => hab (left_mem_openSegment_iff.mp (h ▸ hx)),
      fun h => hab (right_mem_openSegment_iff.mp (h ▸ hx))⟩
  have port_avoids_fixed (x : Free × Bool) (k : Fixed) :
      (q x.1).endpoint x.2 ∉ inside (.inr k) := by
    intro hz
    by_cases he : k = .inl x
    · rw [he, stub_open] at hz
      exact port_ne x (right_mem_openSegment_iff.mp hz)
    · have hx : (q x.1).endpoint x.2 ∈ closed (.inr (.inl x)) := by
        rw [stub_closed]
        exact right_mem_segment ℝ _ _
      exact Set.disjoint_left.mp (fix_disjoint (.inl x) k (fun h => he h.symm)) hx hz
  have poolOffMiddle (j : (e : Free) × Fin (q e).segments) {z : ℂ}
      (hz : z ∈ fixed ∪ Set.range bend) (hopen : z ∈ inside (.inl j)) : False := by
    obtain ⟨ha, hb, hm, hne⟩ := middlePoints j
    obtain ⟨hza, hzb⟩ := open_ends_ne hne hopen
    have hl := insideLine (.inl j) hopen
    rcases hm with ⟨x, hxa⟩ | ⟨x, hxb⟩
    · apply movedSpan x z _ hz hb hzb (hxa.trans_ne hza.symm) (hxa.trans_ne hne)
      change z ∈ affineSpan ℝ ({(endpts (.inl j)).1, (endpts (.inl j)).2} : Set ℂ) at hl
      change bend x ∈ affineSpan ℝ ({z, (endpts (.inl j)).2} : Set ℂ)
      rw [affineSpan_pair_eq_of_left_mem_of_ne hl hzb,
        show bend x = (endpts (.inl j)).1 from hxa]
      exact left_mem_affineSpan_pair ℝ _ _
    · apply movedSpan x _ z ha hz hza.symm (hxb.trans_ne hne.symm) (hxb.trans_ne hzb.symm)
      change z ∈ affineSpan ℝ ({(endpts (.inl j)).1, (endpts (.inl j)).2} : Set ℂ) at hl
      change bend x ∈ affineSpan ℝ ({(endpts (.inl j)).1, z} : Set ℂ)
      rw [affineSpan_pair_eq_of_right_mem_of_ne hl hza,
        show bend x = (endpts (.inl j)).2 from hxb]
      exact right_mem_affineSpan_pair ℝ _ _
  have poolAvoid (i : D.SegmentIndex) {z : ℂ} (hz : z ∈ fixed ∪ Set.range bend) :
      z ∉ openSegment ℝ (D.segmentStart i) (D.segmentFinish i) := by
    intro hopen
    have hin := traceInside i hopen
    rcases he : trace i with j | k
    · exact poolOffMiddle j hz (he ▸ hin)
    have hkin : z ∈ inside (.inr k) := he ▸ hin
    rcases hz with ((⟨v, hv, rfl⟩ | ⟨e, rfl⟩) | ⟨e, rfl⟩) | ⟨x, rfl⟩
    · exact D.vertex_notMem_openSegment_of_vertex_contacts v
        (fun e j t ht => vertexContacts e j t ht v hv) i hopen
    · exact port_avoids_fixed (e, false) k hkin
    · exact port_avoids_fixed (e, true) k hkin
    · obtain ⟨ha, hb, hne⟩ := fixedPoints k
      obtain ⟨hza, hzb⟩ := open_ends_ne hne hkin
      exact movedSpan x _ _ (Or.inl ha) (Or.inl hb) hne hza hzb (insideLine _ hkin)
  have point_owned (e : E) (k : Fin ((D.route e).segments + 1)) :
      owned e ((D.route e).point k) := by
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simpa only [Route.eval, AffineMap.lineMap_apply_one, Fin.succ_last] using
        end_owned ⟨e, Fin.last (D.route e).bends⟩ (Or.inr rfl : (1 : ℝ) ∈ ({0, 1} : Set ℝ))
    · simpa only [Route.eval, AffineMap.lineMap_apply_zero] using
        end_owned ⟨e, i⟩ (Or.inl rfl : (0 : ℝ) ∈ ({0, 1} : Set ℝ))
  have mixedAvoid (e f : E) (hind : ∀ b c, Dart.vertex (e, b) ≠ Dart.vertex (f, c))
      (k : Fin ((D.route e).segments + 1)) : (D.route e).point k ∉ (ref.route f).support := by
    intro h
    rcases point_owned e k with ⟨v, hv, hvp⟩ | ⟨x, hx, hxp⟩ | ⟨x, _, hxp⟩
    · have he : D.vertex v ∈ (D.route e).support := hvp.symm ▸ (D.route e).point_mem_support k
      have hf : ref.vertex v ∈ (ref.route f).support := hvp.symm ▸ h
      obtain ⟨i, s, hs, hse⟩ := ((D.route e).mem_support_iff _).mp he
      obtain ⟨j, t, ht, htf⟩ := ((ref.route f).mem_support_iff _).mp hf
      obtain ⟨b, _, hb⟩ := vertexContacts e i s hs v hv hse
      obtain ⟨c, _, hc⟩ := referenceDrawing_vertex_contacts hI f j ht hv htf
      exact hind b c (hb.trans hc.symm)
    · let z := (q x.1).endpoint x.2
      have hef : x.1.val ≠ f := fun h => hind false false
        (congrArg (fun j => Dart.vertex (j, false)) (hx.symm.trans h))
      obtain ⟨hb, hs⟩ := stub_mem x (right_mem_segment ℝ (ref.vertex (center x)) z)
      have hz : z ∈ (ref.route f).support := by
        change (q x.1).endpoint x.2 ∈ (ref.route f).support
        rw [hxp]
        exact h
      have hcentre := hlocal (center x) (hvertexMem (x.1.val, x.2)) x.1.val f hef z hb hs
        hz
      exact port_ne x hcentre.symm
    · have ha : a f ∈ fixed := Or.inl (Or.inl (hdeclared f false))
      have hb : b f ∈ fixed := Or.inl (Or.inl (hdeclared f true))
      have hxa : bend x ≠ a f := fun he => movedAvoid x (he.symm ▸ ha)
      have hxb : bend x ≠ b f := fun he => movedAvoid x (he.symm ▸ hb)
      apply movedSpan x _ _ (Or.inl ha) (Or.inl hb) (out_ne f) hxa hxb
      have hm : bend x ∈ (Route.line (a f) (b f)).support := hxp.symm ▸ h
      rw [Route.support_line, segment_eq_image_lineMap] at hm
      obtain ⟨t, _, ht⟩ := hm
      exact ht ▸ AffineMap.lineMap_mem_affineSpan_pair t _ _
  refine ⟨D, rfl, fun _ he => dite_eq_left he, hgerms, hpar, ?_, ?_, mixedAvoid⟩
  · refine ⟨pointsInjective, vertexContacts, ?_, ?_, noTriple, hshared⟩
    · intro i j
      have hs : D.segmentStart i = (endpts (trace i)).1 := congrArg Prod.fst (htrace i)
      have hf : D.segmentFinish i = (endpts (trace i)).2 := congrArg Prod.snd (htrace i)
      exact ⟨poolAvoid j (hs.symm ▸ (piecePoints (trace i)).1),
        poolAvoid j (hf.symm ▸ (piecePoints (trace i)).2.1)⟩
    · intro i j hij z hi hj
      rw [traceLine i, traceLine j]
      exact pieceLines _ _ (trace.injective.ne hij) (traceInside i hi) (traceInside j hj)
  · intro i
    have hs : D.segmentStart i = (endpts (trace i)).1 := congrArg Prod.fst (htrace i)
    have hf : D.segmentFinish i = (endpts (trace i)).2 := congrArg Prod.snd (htrace i)
    rw [hs, hf]
    exact pieceHeight (trace i)

/-- A regular drawing realizes the independent-edge crossing parity changes given by
the prescribed moves at each other's endpoints. Vertices, frozen routes, and outgoing
rays are inherited from the reference drawing. -/
theorem exists_reference_drawing_with_move_intersectionParity {I : FixedRotationInput}
    (hI : Valid I) (moves : Moves (frame I)) (hfrozen : FrozenMoves (frame I) moves) :
    let G := subdivisionGraph I
    let ref := referenceDrawing I
    let E := Fin G.edges.length
    ∃ D : PolygonalDrawing G, D.vertex = ref.vertex ∧
      (∀ e : E, ((frame I).segments.getD e.val ((0, 0), false)).frozen = true →
        D.route e = ref.route e) ∧
      (∀ e side, ∃ k : ℝ, 0 < k ∧ (D.route e).germ side = k • (ref.route e).germ side) ∧
      D.HasRegularContacts ∧
      ∀ e f : E, (∀ b c, Dart.vertex (e, b) ≠ Dart.vertex (f, c)) →
        (D.route e).intersectionParity (D.route f) =
          (ref.route e).intersectionParity (ref.route f) +
          (readMove (frame I) moves e.val (Dart.vertex (f, false)) +
            readMove (frame I) moves e.val (Dart.vertex (f, true))) +
          (readMove (frame I) moves f.val (Dart.vertex (e, false)) +
            readMove (frame I) moves f.val (Dart.vertex (e, true))) := by
  let G := subdivisionGraph I
  let ref := referenceDrawing I
  let E := Fin G.edges.length
  obtain ⟨D, hvertex, hkeep, hgerm, hray, hregular, hheight, hmixed⟩ :=
    exists_reference_drawing_with_regular_move_contacts hI moves hfrozen
  refine ⟨D, hvertex, hkeep, hgerm, hregular, ?_⟩
  let bit (e : E) (v : ℕ) := readMove (frame I) moves e.val v
  have vertex_mem (x : Dart G) : x.vertex ∈ G.vertices :=
    RotationSystem.vertex_mem (subdivisionGraph_endpoints_declared hI) x
  have ends (e : E) (b : Bool) :
      (D.route e).endpoint b = ref.vertex (Dart.vertex (e, b)) :=
    (D.endpoint_eq e b).trans (congrFun hvertex _)
  have delta (e : E) (v : ℕ) (hv : v ∈ G.vertices) :
      (D.route e).rayParity 1 (ref.vertex v) + (ref.route e).rayParity 1 (ref.vertex v) =
        bit e v := by
    have hv' : v < (frame I).vertexCount := List.mem_range.mp hv
    have h := hray e ⟨v, hv'⟩
    change (D.route e).rayParity 1 (D.vertex v) = _ at h
    rw [hvertex] at h
    rw [h, add_right_comm, BooleanRing.add_self, zero_add]
  have ref_point (e : E) (i : Fin ((ref.route e).segments + 1)) :
      ∃ b, (ref.route e).point i = ref.vertex (Dart.vertex (e, b)) := by
    change Fin 2 at i
    fin_cases i
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have ref_avoids (B : PolygonalDrawing G) (hB : B.vertex = ref.vertex)
      (contacts : ∀ f (j : Fin (B.route f).segments) (s : ℝ), s ∈ Set.Icc 0 1 →
        ∀ v ∈ G.vertices, (B.route f).eval j s = B.vertex v →
          ∃ b, (B.route f).AtEnd j s b ∧ Dart.vertex (f, b) = v)
      (e f : E) (hind : ∀ b c, Dart.vertex (e, b) ≠ Dart.vertex (f, c))
      (i : Fin ((ref.route e).segments + 1)) : (ref.route e).point i ∉ (B.route f).support := by
    obtain ⟨b, hb⟩ := ref_point e i
    intro h
    rw [hb, ← hB] at h
    obtain ⟨j, s, hs, hjs⟩ := ((B.route f).mem_support_iff _).mp h
    obtain ⟨c, _, hc⟩ := contacts f j s hs _ (vertex_mem (e, b)) hjs
    exact hind b c hc.symm
  have ref_contacts (f : E) (j : Fin (ref.route f).segments) (s : ℝ) (hs : s ∈ Set.Icc 0 1)
      (v : ℕ) (hv : v ∈ G.vertices) (h : (ref.route f).eval j s = ref.vertex v) :
      ∃ b, (ref.route f).AtEnd j s b ∧ Dart.vertex (f, b) = v :=
    referenceDrawing_vertex_contacts hI f j hs hv h
  intro e f hind
  have hind' (b c : Bool) : Dart.vertex (f, b) ≠ Dart.vertex (e, c) :=
    fun h => hind c b h.symm
  have start (i : E) : (D.route i).start = (ref.route i).start :=
    (ends i false).trans (ref.endpoint_eq i false).symm
  have finish (i : E) : (D.route i).finish = (ref.route i).finish :=
    (ends i true).trans (ref.endpoint_eq i true).symm
  have height (i : E) (j : Fin (D.route i).segments) :
      (1 * (D.route i).point j.castSucc).im ≠ (1 * (D.route i).point j.succ).im := by
    simpa only [one_mul, PolygonalDrawing.segmentStart, PolygonalDrawing.segmentFinish] using
      hheight ⟨i, j⟩
  have ref_height (i : E) (j : Fin (ref.route i).segments) :
      (1 * (ref.route i).point j.castSucc).im ≠ (1 * (ref.route i).point j.succ).im := by
    simpa only [one_mul] using referenceDrawing_segment_im_ne hI i j
  have hcompare := Route.intersectionParity_add_eq_rayParity_of_matching_pairs
    (u := 1) one_ne_zero (start e) (finish e) (start f) (finish f)
    (height e) (height f) (ref_height e) (ref_height f)
    (hregular.point_notMem_other_support e f hind) (hregular.point_notMem_other_support f e hind')
    (ref_avoids D hvertex hregular.vertex_contacts e f hind) (hmixed f e hind')
    (ref_avoids ref rfl ref_contacts e f hind) (ref_avoids ref rfl ref_contacts f e hind')
  rw [show (D.route f).start = _ from ends f false,
    show (D.route f).finish = _ from ends f true,
    show (D.route e).start = _ from ends e false,
    show (D.route e).finish = _ from ends e true,
    delta e _ (vertex_mem (f, false)), delta e _ (vertex_mem (f, true)),
    delta f _ (vertex_mem (e, false)), delta f _ (vertex_mem (e, true))] at hcompare
  let x := (D.route e).intersectionParity (D.route f)
  let y := (ref.route e).intersectionParity (ref.route f)
  change x + y = _ at hcompare
  calc
    x = (x + y) + y := by rw [add_assoc, BooleanRing.add_self, add_zero]
    _ = _ := by rw [hcompare]; ac_rfl

private theorem exists_regular_independently_even_reference_drawing {I : FixedRotationInput}
    (hquery : query I = true) :
    let G := subdivisionGraph I
    let ref := referenceDrawing I
    ∃ D : PolygonalDrawing G, D.vertex = ref.vertex ∧
      (∀ e : Fin G.edges.length, ((frame I).segments.getD e.val ((0, 0), false)).frozen = true →
        D.route e = ref.route e) ∧
      (∀ e side, ∃ k : ℝ, 0 < k ∧ (D.route e).germ side = k • (ref.route e).germ side) ∧
      D.HasRegularContacts ∧
      ∀ e f : Fin G.edges.length, (∀ b c, Dart.vertex (e, b) ≠ Dart.vertex (f, c)) →
        (D.route e).intersectionParity (D.route f) = false := by
  obtain ⟨hI, moves, hfrozen, heq⟩ := (query_eq_true_iff_exists_frozen_moves I).mp hquery
  let G := subdivisionGraph I
  let ref := referenceDrawing I
  obtain ⟨D, hv, hkeep, hgerm, hregular, hpar⟩ :=
    exists_reference_drawing_with_move_intersectionParity hI moves hfrozen
  have sorted (e f : Fin G.edges.length) (hlt : f < e)
      (hsep : ∀ b c, Dart.vertex (e, b) ≠ Dart.vertex (f, c)) :
      (D.route e).intersectionParity (D.route f) = false := by
    have hind := (independent_iff_dart_vertex_ne e f).mpr hsep
    have hrow := (moveEquations_iff_subdivision_edges hfrozen).mp heq e f hlt hind
    have hp := hpar e f hsep
    rw [referenceDrawing_intersectionParity_eq_crossing hI e f hind, add_assoc, hrow,
      BooleanRing.add_self, Bool.zero_eq_false] at hp
    exact hp
  refine ⟨D, hv, hkeep, hgerm, hregular, ?_⟩
  intro e f hsep
  have hef : e ≠ f := fun h => hsep false false (congrArg (fun i => Dart.vertex (i, false)) h)
  rcases lt_or_gt_of_ne hef with hlt | hlt
  · exact (Route.intersectionParity_symm _ _).trans (sorted f e hlt (fun b c h => hsep c b h.symm))
  · exact sorted e f hlt hsep

private theorem frozen_at_prescribed_vertex {I : FixedRotationInput} (hI : Valid I)
    (d : Dart (subdivisionGraph I)) (hd : (I.orders.getD d.vertex none).isSome = true) :
    ((frame I).segments.getD d.1.val ((0, 0), false)).frozen = true := by
  have hv : d.vertex < I.graph.vertices.length := by
    by_contra! h
    rw [List.getD_eq_default _ _ (hI.2.2.1 ▸ h)] at hd
    cases hd
  let a := (subdivisionDartEquiv I d.vertex hv).symm ⟨d, rfl⟩
  have ha : subdivisionDart I a.val = d := subdivisionDart_subdivisionDartEquiv_symm I _ hv _
  have hindex : d.1.val < (subdivide I).length := by
    simpa only [subdivisionGraph, List.length_map] using d.1.isLt
  rw [frame, List.getD_eq_getElem _ _ hindex]
  exact (frozen_iff_exists_subdivisionDart I d.1).mpr
    ⟨a.val, congrArg Prod.fst ha.symm, by rwa [a.property]⟩

/-- A successful fixed-rotation query gives a regular drawing with simple routes and a
realized clockwise rotation. Independent edges and distinct edges incident to a vertex
with a prescribed order cross evenly. Reference vertices, frozen routes, and outgoing
directions are preserved. -/
theorem exists_independently_even_reference_drawing {I : FixedRotationInput}
    (hquery : query I = true) :
    let G := subdivisionGraph I
    let ref := referenceDrawing I
    ∃ (D : PolygonalDrawing G) (r : RotationSystem G), D.vertex = ref.vertex ∧
      (∀ e : Fin G.edges.length, ((frame I).segments.getD e.val ((0, 0), false)).frozen = true →
        D.route e = ref.route e) ∧
      (∀ d, D.direction d = ref.direction d) ∧
      D.HasRegularContacts ∧ (∀ e, (D.route e).IsSimple) ∧ D.Realizes r ∧
      D.EvenCrossings (fun v => (I.orders.getD v none).isSome = true) := by
  have hI := ((query_eq_true_iff_exists_frozen_moves I).mp hquery).1
  obtain ⟨D, hD, hfixed, hgerm, hregular, heven⟩ :=
    exists_regular_independently_even_reference_drawing hquery
  obtain ⟨E, hE, hreg, hs, hkeep, hgerm', hparity⟩ := hregular.exists_simple_routes
  have hkept (e : Fin (subdivisionGraph I).edges.length)
      (he : ((frame I).segments.getD e.val ((0, 0), false)).frozen = true) :
      E.route e = (referenceDrawing I).route e := by
    have hsimple : (D.route e).IsSimple := by
      rw [hfixed e he]
      exact referenceDrawing_simple hI e
    exact (hkeep e hsimple).trans (hfixed e he)
  let hdir := hreg.directions_injective hs
  refine ⟨E, E.rotationOfDirections hdir, hE.trans hD, hkept, ?_, hreg, hs,
    E.realizes_rotationOfDirections (fun d => (hs d.1).germ_ne_zero d.2) hdir, ?_⟩
  · rintro ⟨e, side⟩
    obtain ⟨a, ha, heq⟩ := hgerm' e side
    obtain ⟨b, hb, hdq⟩ := hgerm e side
    simp only [PolygonalDrawing.direction, PolygonalDrawing.germ, heq, hdq, Complex.real_smul,
      Complex.arg_ofReal_mul ha, Complex.arg_ofReal_mul hb]
  · intro e f hef hpair
    rcases hpair with hsep | ⟨b, c, hv, hm⟩
    · exact (hparity e f hef).trans (heven e f hsep)
    have hfa := frozen_at_prescribed_vertex hI (e, b) hm
    have hfb := frozen_at_prescribed_vertex hI (f, c) (hv ▸ hm)
    rw [hkept _ hfa, hkept _ hfb]
    change (Route.line _ _).intersectionParity (Route.line _ _) = false
    rw [Route.intersectionParity_line_line, decide_eq_false_iff_not]
    rintro ⟨z, hz, hw⟩
    exact Set.disjoint_left.mp (reference_frozen_disjoint_open hI hef hfa hfb)
      (openSegment_subset_segment ℝ _ _ hz) hw

end Cslib.Complexity.Graph.RotationRecognition
