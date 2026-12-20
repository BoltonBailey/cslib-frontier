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
public import CslibFrontier.Foundations.Geometry.Polygonal.RouteParity
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.SimplifyRoutes
import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.FrozenReference
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.ReferenceCrossings
import CslibFrontier.Foundations.Geometry.Polygonal.RoutePath
import Mathlib.Data.List.GetD

/-!
# Reassembling reference routes after bend perturbation

Only bends of the middle routes move. The protected segments retain the outgoing
rays and the frozen reference edges stay literal. One simultaneous placement
preserves the prescribed ray parity and separates the moved bends.
-/

public section

namespace Cslib.Complexity.Graph.RotationRecognition

open Polygonal

-- Wrap a middle route between two literal end segments.
private abbrev wrapLineEnds (a d : ℂ) (p : Route) : Route :=
  ((Route.line a p.start).concat p).concat (Route.line p.finish d)

private theorem points_injective_line {a b : ℂ} (hab : a ≠ b) :
    Function.Injective (Route.line a b).point :=
  Fin.cases (Fin.cases (fun _ => rfl) fun _ h => (hab h).elim)
    fun i => Fin.cases (fun h => (hab h.symm).elim) fun j _ =>
      congrArg Fin.succ (Subsingleton.elim (α := Fin 1) i j)

private theorem injective_points_wrapLineEnds (a d : ℂ) (p : Route)
    (hp : Function.Injective p.point) (hne : a ≠ d) (ha : a ∉ p.support) (hd : d ∉ p.support) :
    Function.Injective (wrapLineEnds a d p).point :=
  Route.points_injective_concat _ _ (Route.finish_concat rfl)
    (Route.points_injective_concat _ _ rfl
      (points_injective_line fun h => ha (h ▸ p.point_mem_support 0)) hp
      fun x y h => Fin.cases (fun h => ha ((show a = _ from h) ▸ p.point_mem_support y.succ))
        (fun _ h => Fin.succ_ne_zero y (hp h).symm) x h)
    (points_injective_line fun h => hd (h ▸ p.point_mem_support (Fin.last _))) fun x y h =>
    have hxd : ((Route.line a p.start).concat p).point x = d :=
      h.trans (congrArg _ (congrArg Fin.succ (Fin.eq_zero y)))
    (Fin.eq_zero_or_eq_succ x).elim
      (fun hx => hne ((Route.start_concat (p := Route.line a p.start) (q := p) rfl).symm.trans
        ((congrArg ((Route.line a p.start).concat p).point hx).symm.trans hxd)))
      fun ⟨i, hi⟩ => (Route.concat_eval_cases _ _ rfl i).elim
        (fun ⟨_, _, hev⟩ => hd
          (((hev 1).trans ((Route.eval_line ..).trans (AffineMap.lineMap_apply_one ..))).symm.trans
            ((AffineMap.lineMap_apply_one ..).trans (hi ▸ hxd)) ▸
            show p.start ∈ p.support from p.point_mem_support 0))
        fun ⟨j, _, hev⟩ => hd
          ((hev 1).symm.trans ((AffineMap.lineMap_apply_one ..).trans (hi ▸ hxd)) ▸
            p.at_mem_support j ⟨zero_le_one, le_rfl⟩)

private theorem mem_affineSpan_of_mem_segment {a b z : ℂ} (hz : z ∈ segment ℝ a b) :
    z ∈ affineSpan ℝ ({a, b} : Set ℂ) :=
  let ⟨t, _, ht⟩ := segment_eq_image_lineMap ℝ a b ▸ hz
  ht ▸ AffineMap.lineMap_mem_affineSpan_pair t a b

private theorem ne_of_mem_openSegment {a b z : ℂ} (hab : a ≠ b) (hz : z ∈ openSegment ℝ a b) :
    z ≠ a ∧ z ≠ b :=
  ⟨fun h => hab (left_mem_openSegment_iff.mp (h ▸ hz)),
    fun h => hab (right_mem_openSegment_iff.mp (h ▸ hz))⟩

-- Index each middle segment, stub, and frozen edge separately.
private abbrev FixedPiece {E : Type*} (frozen : E → Prop) :=
  ({e // ¬ frozen e} × Bool) ⊕ {e // frozen e}

private abbrev SegmentPiece {E : Type*} (frozen : E → Prop)
    (middle : {e // ¬ frozen e} → Route) :=
  ((e : {e // ¬ frozen e}) × Fin (middle e).segments) ⊕ FixedPiece frozen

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

private noncomputable def fixedPieceEndpoints {E : Type*} {frozen : E → Prop}
    (vertex : E → Bool → ℂ) (port : {e // ¬ frozen e} → Bool → ℂ) : FixedPiece frozen → ℂ × ℂ
  | .inl (e, false) => (vertex e.val false, port e false)
  | .inl (e, true) => (port e true, vertex e.val true)
  | .inr e => (vertex e.val false, vertex e.val true)

private noncomputable def pieceEndpoints {E : Type*} {frozen : E → Prop}
    {middle : {e // ¬ frozen e} → Route} (vertex : E → Bool → ℂ) :
    SegmentPiece frozen middle → ℂ × ℂ
  | .inl j => ((middle j.1).point j.2.castSucc, (middle j.1).point j.2.succ)
  | .inr k => fixedPieceEndpoints vertex (fun e s => (middle e).endpoint s) k

private theorem exists_segment_piece_embedding {G : Graph} (D : PolygonalDrawing G)
    (frozen : Fin G.edges.length → Prop) (middle : {e // ¬ frozen e} → Route)
    (vertex : Fin G.edges.length → Bool → ℂ)
    (hfree : ∀ e : {e // ¬ frozen e}, D.route e.val = wrapLineEnds (vertex e.val false)
      (vertex e.val true) (middle e))
    (hfrozen : ∀ e, frozen e → D.route e = Route.line (vertex e false) (vertex e true)) :
    ∃ trace : D.SegmentIndex ↪ SegmentPiece frozen middle,
      (∀ i, pieceEdge (trace i) = i.edge) ∧
      ∀ i, (D.segmentStart i, D.segmentFinish i) = pieceEndpoints vertex (trace i) := by
  classical
  have h1 (a b : ℂ) : (Route.line a b).segments = 1 := rfl
  have hpt {r : Route} {i : Fin r.segments} {x y : ℂ}
      (h : ∀ t, r.eval i t = AffineMap.lineMap x y t) :
      (r.point i.castSucc, r.point i.succ) = (x, y) :=
    Prod.ext (by simpa only [Route.eval, AffineMap.lineMap_apply_zero] using h 0)
      (by simpa only [Route.eval, AffineMap.lineMap_apply_one] using h 1)
  have hex (e : Fin G.edges.length) : ∀ seg : Fin (D.route e).segments,
      ∃ k : SegmentPiece frozen middle, pieceEdge k = e ∧ pieceIndex k = seg.val ∧
        ((D.route e).point seg.castSucc, (D.route e).point seg.succ) = pieceEndpoints vertex k := by
    by_cases he : frozen e
    · rw [hfrozen e he]
      exact fun seg => ⟨.inr (.inr ⟨e, he⟩), rfl, congrArg Fin.val (Fin.eq_zero seg).symm,
        hpt fun _ => Route.eval_line ..⟩
    · rw [hfree ⟨e, he⟩]
      intro seg
      rcases Route.concat_eval_cases _ _ (Route.finish_concat rfl) seg with
        ⟨i, hi, hev⟩ | ⟨i, hi, hev⟩
      · rcases Route.concat_eval_cases _ _ rfl i with ⟨j, hj, hev'⟩ | ⟨j, hj, hev'⟩
        · exact ⟨.inr (.inl (⟨e, he⟩, false)), rfl,
            by simp only [pieceIndex, Bool.false_eq_true, ↓reduceIte, hi, hj, Fin.eq_zero j,
              Fin.val_zero],
            hpt fun t => (hev t).trans ((hev' t).trans (Route.eval_line ..))⟩
        · exact ⟨.inl ⟨⟨e, he⟩, j⟩, rfl, by simp only [pieceIndex, hi, hj, h1],
            hpt fun t => (hev t).trans (hev' t)⟩
      · exact ⟨.inr (.inl (⟨e, he⟩, true)), rfl,
          by simp only [pieceIndex, ↓reduceIte, hi, Fin.eq_zero i, Fin.val_zero,
            Route.segments_concat, h1, add_zero],
          hpt fun t => (hev t).trans (Route.eval_line ..)⟩
  choose source hs using fun i : D.SegmentIndex => hex i.edge i.segment
  exact ⟨⟨source, fun a b h => PolygonalDrawing.SegmentIndex.ext
    ((hs a).1.symm.trans ((congrArg pieceEdge h).trans (hs b).1))
    ((hs a).2.1.symm.trans ((congrArg pieceIndex h).trans (hs b).2.1))⟩,
    fun i => (hs i).1, fun i => (hs i).2.2⟩

private abbrev isFrozen (I : FixedRotationInput)
    (e : Fin (subdivisionGraph I).edges.length) : Prop :=
  ((frame I).segments.getD e.val ⟨(0, 0), false⟩).frozen = true

private noncomputable abbrev refPort (I : FixedRotationInput) (δ : ℝ)
    (d : Dart (subdivisionGraph I)) : ℂ :=
  AffineMap.lineMap ((referenceDrawing I).vertex d.vertex)
    (((referenceDrawing I).route d.1).eval 0 (1 / 2)) δ

private noncomputable abbrev refFixedEndpts (I : FixedRotationInput) (δ : ℝ) :
    FixedPiece (isFrozen I) → ℂ × ℂ :=
  fixedPieceEndpoints (fun e s => (referenceDrawing I).vertex (Dart.vertex (e, s)))
    (fun e s => refPort I δ (e.val, s))

private abbrev refVerts (I : FixedRotationInput) : Set ℂ :=
  (referenceDrawing I).vertex '' {v | v ∈ (subdivisionGraph I).vertices}

private abbrev middleBend {E : Type*} {frozen : E → Prop} (q : {e // ¬ frozen e} → Route)
    (d : (e : {e // ¬ frozen e}) × Fin (q e).bends) : ℂ :=
  (q d.1).point d.2.castSucc.succ

private abbrev fixedPointsSet (I : FixedRotationInput)
    (q : {e : Fin (subdivisionGraph I).edges.length // ¬ isFrozen I e} → Route) : Set ℂ :=
  refVerts I ∪ Set.range (fun e => (q e).start) ∪ Set.range (fun e => (q e).finish)

private theorem dart_vertex_mem {I : FixedRotationInput} (hI : Valid I)
    (d : Dart (subdivisionGraph I)) : d.vertex ∈ (subdivisionGraph I).vertices :=
  RotationSystem.vertex_mem (subdivisionGraph_endpoints_declared hI) d

private theorem dart_vertex_mem_refVerts {I : FixedRotationInput} (hI : Valid I)
    (d : Dart (subdivisionGraph I)) : (referenceDrawing I).vertex d.vertex ∈ refVerts I :=
  ⟨d.vertex, dart_vertex_mem hI d, rfl⟩

private theorem ref_endpoints_ne {I : FixedRotationInput} (hI : Valid I)
    (e : Fin (subdivisionGraph I).edges.length) :
    (referenceDrawing I).vertex (Dart.vertex (e, false)) ≠
      (referenceDrawing I).vertex (Dart.vertex (e, true)) :=
  fun h => referenceDrawing_segment_im_ne hI e 0 (congrArg Complex.im h)

private theorem reference_frozen_disjoint_open {I : FixedRotationInput} (hI : Valid I)
    {e f : Fin (subdivisionGraph I).edges.length} (hef : e ≠ f)
    (he : isFrozen I e) (hf : isFrozen I f) :
    Disjoint (segment ℝ ((referenceDrawing I).vertex (Dart.vertex (e, false)))
        ((referenceDrawing I).vertex (Dart.vertex (e, true))))
      (openSegment ℝ ((referenceDrawing I).vertex (Dart.vertex (f, false)))
        ((referenceDrawing I).vertex (Dart.vertex (f, true)))) :=
  Set.disjoint_left.mpr fun _ hz hw => by
  have stored {i : Fin (subdivisionGraph I).edges.length} (hi : isFrozen I i) :
      ((subdivide I)[i.val]'(by
        simpa only [subdivisionGraph, List.length_map] using i.isLt)).frozen = true := by
    simpa only [isFrozen, frame, List.getD_eq_getElem _ _
      (by simpa only [subdivisionGraph, List.length_map] using i.isLt)] using hi
  rw [segment_eq_image_lineMap] at hz
  rw [openSegment_eq_image_lineMap] at hw
  obtain ⟨_, hs, rfl⟩ := hz
  obtain ⟨_, ht, htz⟩ := hw
  obtain ⟨_, c, _, hc, _⟩ :=
    referenceDrawing_frozen_edge_contacts hI e f hef (stored he) (stored hf) 0 0 hs
      ⟨ht.1.le, ht.2.le⟩
      ((Route.eval_line ..).trans (htz.symm.trans (Route.eval_line ..).symm))
  exact Route.not_atEnd_of_mem_Ioo _ 0 ht c hc

-- Fixed-piece separation, non-horizontality, and vertex contact for short reference stubs.
private structure ReferenceStubGeometry (I : FixedRotationInput) where
  δ : ℝ
  hδ : δ ∈ Set.Ioo (0 : ℝ) 1
  port_inj : Function.Injective (refPort I δ)
  fixed_im_ne : ∀ k : FixedPiece (isFrozen I),
    (refFixedEndpts I δ k).1.im ≠ (refFixedEndpts I δ k).2.im
  port_notMem_other : ∀ (d : Dart (subdivisionGraph I))
    (f : Fin (subdivisionGraph I).edges.length),
    d.1 ≠ f → refPort I δ d ∉ ((referenceDrawing I).route f).support
  stub_vertex_contact : ∀ (d : Dart (subdivisionGraph I)) {t : ℝ}, t ∈ Set.Icc 0 1 →
    ∀ v ∈ (subdivisionGraph I).vertices,
      AffineMap.lineMap ((referenceDrawing I).vertex d.vertex) (refPort I δ d) t =
        (referenceDrawing I).vertex v → t = 0 ∧ d.vertex = v
  fixed_disjoint_open : ∀ k l : FixedPiece (isFrozen I), k ≠ l →
    Disjoint (segment ℝ (refFixedEndpts I δ k).1 (refFixedEndpts I δ k).2)
      (openSegment ℝ (refFixedEndpts I δ l).1 (refFixedEndpts I δ l).2)
  port_notMem_open : ∀ (x : {e // ¬ isFrozen I e} × Bool) (k : FixedPiece (isFrozen I)),
    refPort I δ (x.1.val, x.2) ∉ openSegment ℝ (refFixedEndpts I δ k).1 (refFixedEndpts I δ k).2

private theorem exists_reference_stub_geometry {I : FixedRotationInput} (hI : Valid I) :
    Nonempty (ReferenceStubGeometry I) := by
  let G := subdivisionGraph I
  let ref := referenceDrawing I
  obtain ⟨ρ, hρ, δ, hδ, hboxes, hlocal, hstub⟩ := exists_reference_move_stub_isolation hI
  obtain ⟨hcut, hportInj, hportAvoid⟩ := hstub δ ⟨hδ.1, le_rfl⟩
  let cseg (k) := segment ℝ (refFixedEndpts I δ k).1 (refFixedEndpts I δ k).2
  let oseg (k) := openSegment ℝ (refFixedEndpts I δ k).1 (refFixedEndpts I δ k).2
  have hportNe (d : Dart G) : ref.vertex d.vertex ≠ refPort I δ d :=
    fun h => hportAvoid d ⟨d.vertex, dart_vertex_mem hI d, h⟩
  have hportIm : ∀ d : Dart G, (ref.vertex d.vertex).im ≠ (refPort I δ d).im
    | ⟨e, b⟩ => fun h => by
      have hab :
          (ref.vertex (Dart.vertex (e, false))).im ≠ (ref.vertex (Dart.vertex (e, true))).im :=
        referenceDrawing_segment_im_ne hI e 0
      have hmid : ((referenceDrawing I).route e).eval 0 (1 / 2 : ℝ) = AffineMap.lineMap
          (ref.vertex (Dart.vertex (e, false))) (ref.vertex (Dart.vertex (e, true))) (1 / 2 : ℝ) :=
        Route.eval_line ..
      simp only [refPort, hmid, AffineMap.lineMap_apply_module', Complex.add_im, Complex.smul_im,
        Complex.sub_im, smul_eq_mul] at h
      cases b <;> exact hab (by nlinarith [hδ.1])
  have stub_segs : ∀ x : {e // ¬ isFrozen I e} × Bool,
      cseg (.inl x) =
        segment ℝ (ref.vertex (Dart.vertex (x.1.val, x.2))) (refPort I δ (x.1.val, x.2)) ∧
      oseg (.inl x) =
        openSegment ℝ (ref.vertex (Dart.vertex (x.1.val, x.2))) (refPort I δ (x.1.val, x.2))
    | ⟨_, false⟩ => ⟨rfl, rfl⟩
    | ⟨_, true⟩ => ⟨segment_symm ℝ _ _, openSegment_symm ℝ _ _⟩
  have stub_other (y : {e // ¬ isFrozen I e} × Bool) (k : FixedPiece (isFrozen I))
      (hne : k ≠ .inl y) {z : ℂ} (hy : z ∈ cseg (.inl y)) (hk : z ∈ cseg k) :
      z = ref.vertex (Dart.vertex (y.1.val, y.2)) :=
    let ⟨hyb, hys⟩ := hcut (y.1.val, y.2) ((stub_segs y).1 ▸ hy)
    match k, hne, hk with
    | .inl (e, s), hne, hk =>
      let ⟨hxb, hxs⟩ := hcut (e.val, s) ((stub_segs (e, s)).1 ▸ hk)
      if hef : e.val = y.1.val then
        (Set.disjoint_left.mp (hboxes _ (dart_vertex_mem hI _) _ (dart_vertex_mem hI _) (by
          rcases y with ⟨e', _ | _⟩ <;> cases s <;> cases Subtype.ext hef <;>
            first | exact (hne rfl).elim | exact (subdivision_endpoint_spec hI _).2 |
              exact (subdivision_endpoint_spec hI _).2.symm)) hxb hyb).elim
      else hlocal _ (dart_vertex_mem hI _) y.1.val e.val (Ne.symm hef) z hyb hys hxs
    | .inr e, _, hk => hlocal _ (dart_vertex_mem hI _) y.1.val e.val
        (fun h => y.1.property (h ▸ e.property)) z hyb hys ((Route.support_line _ _).symm ▸ hk)
  have hfixDisj (k l : FixedPiece (isFrozen I)) (hne : k ≠ l) : Disjoint (cseg k) (oseg l) :=
    Set.disjoint_left.mpr fun _ hz hw => match l with
      | .inl y => hportNe (y.1.val, y.2) (left_mem_openSegment_iff.mp
          (stub_other y k hne (openSegment_subset_segment ℝ _ _ hw) hz ▸ (stub_segs y).2 ▸ hw))
      | .inr f => match k with
        | .inl x => ref.vertex_notMem_openSegment_of_vertex_contacts (Dart.vertex (x.1.val, x.2))
            (fun e i _ ht =>
              referenceDrawing_vertex_contacts hI e i ht (dart_vertex_mem hI _)) ⟨f.val, 0⟩
            (stub_other x (.inr f) (by simp) hz (openSegment_subset_segment ℝ _ _ hw) ▸ hw)
        | .inr e => Set.disjoint_left.mp (reference_frozen_disjoint_open hI
            (fun h => hne (congrArg Sum.inr (Subtype.ext h))) e.property f.property) hz hw
  exact ⟨⟨δ, hδ, hportInj,
    fun | .inl (e, false) => hportIm (e.val, false)
        | .inl (e, true) => (hportIm (e.val, true)).symm
        | .inr e => referenceDrawing_segment_im_ne hI e.val 0,
    fun d f hdf h => let ⟨hb, hs⟩ := hcut d (right_mem_segment ℝ _ _)
      hportNe d (hlocal d.vertex (dart_vertex_mem hI d) d.1 f hdf _ hb hs h).symm,
    fun d _ ht v hv he =>
      have hdv : d.vertex = v := by_contra fun hne => Set.disjoint_left.mp
        (hboxes _ (dart_vertex_mem hI d) _ hv hne) (he ▸ (hcut d (lineMap_mem_segment ℝ _ _ ht)).1)
        (Metric.mem_closedBall_self hρ.le)
      ⟨(AffineMap.lineMap_eq_left_iff.mp (hdv ▸ he)).resolve_left (hportNe d), hdv⟩,
    hfixDisj, fun x k hw => if hk : k = .inl x then
        hportNe (x.1.val, x.2) (right_mem_openSegment_iff.mp
          ((stub_segs x).2 ▸ show _ ∈ oseg (.inl x) from hk ▸ hw))
      else Set.disjoint_left.mp (hfixDisj (.inl x) k (Ne.symm hk))
        ((stub_segs x).1.symm ▸ right_mem_segment ℝ _ _) hw⟩⟩

-- Bundled geometry of a reassembled drawing whose middle bends are in general position.
private structure PerturbedDrawing (I : FixedRotationInput) where
  hI : Valid I
  S : ReferenceStubGeometry I
  q : {e : Fin (subdivisionGraph I).edges.length // ¬ isFrozen I e} → Route
  D : PolygonalDrawing (subdivisionGraph I)
  hDvertex : D.vertex = (referenceDrawing I).vertex
  hDfree : ∀ e : {e // ¬ isFrozen I e}, D.route e.val =
    wrapLineEnds ((referenceDrawing I).vertex (Dart.vertex (e.val, false)))
      ((referenceDrawing I).vertex (Dart.vertex (e.val, true))) (q e)
  hDfrozen : ∀ e, isFrozen I e → D.route e = (referenceDrawing I).route e
  hqEnd : ∀ e s, (q e).endpoint s = refPort I S.δ (e.val, s)
  hbends : ∀ e, 0 < (q e).bends
  hqMiss : ∀ e, ∀ v ∈ (subdivisionGraph I).vertices,
    (referenceDrawing I).vertex v ∉ (q e).support
  trace : D.SegmentIndex ↪ SegmentPiece (isFrozen I) q
  htraceEdge : ∀ i, pieceEdge (trace i) = i.edge
  htrace : ∀ i, (D.segmentStart i, D.segmentFinish i) =
    pieceEndpoints (fun e s => (referenceDrawing I).vertex (Dart.vertex (e, s))) (trace i)
  hinj : Function.Injective (middleBend q)
  hfixed : ∀ d, middleBend q d ∉ fixedPointsSet I q
  hspans : ∀ d a b, a ∈ fixedPointsSet I q ∪ Set.range (middleBend q) →
    b ∈ fixedPointsSet I q ∪ Set.range (middleBend q) → a ≠ b →
    middleBend q d ≠ a → middleBend q d ≠ b → middleBend q d ∉ affineSpan ℝ ({a, b} : Set ℂ)
  htriple : Cslib.NoTripleLineContact (fixedPointsSet I q ∪ Set.range (middleBend q))
    (Set.range (middleBend q))
  hheight : ∀ d z, z ∈ fixedPointsSet I q ∪ Set.range (middleBend q) →
    middleBend q d ≠ z → (middleBend q d).im ≠ z.im

private abbrev PerturbedDrawing.pointOwned {I : FixedRotationInput} (M : PerturbedDrawing I)
    (e : Fin (subdivisionGraph I).edges.length) (z : ℂ) : Prop :=
  z ∈ refVerts I ∨
    (∃ x : {e // ¬ isFrozen I e} × Bool, x.1.val = e ∧ (M.q x.1).endpoint x.2 = z) ∨
    ∃ x : (f : {e // ¬ isFrozen I e}) × Fin (M.q f).bends, x.1.val = e ∧ middleBend M.q x = z

private theorem PerturbedDrawing.qEnd_injective {I : FixedRotationInput} (M : PerturbedDrawing I) :
    Function.Injective (fun x : {e // ¬ isFrozen I e} × Bool => (M.q x.1).endpoint x.2) :=
  fun x y h =>
    let hp := M.S.port_inj ((M.hqEnd x.1 x.2).symm.trans (h.trans (M.hqEnd y.1 y.2)))
    Prod.ext (Subtype.ext (congrArg Prod.fst hp))
      (congrArg (fun d : Dart (subdivisionGraph I) => d.2) hp)

private theorem PerturbedDrawing.vertex_contacts {I : FixedRotationInput} (M : PerturbedDrawing I) :
    ∀ e (i : Fin (M.D.route e).segments) (t : ℝ), t ∈ Set.Icc 0 1 →
      ∀ v ∈ (subdivisionGraph I).vertices, (M.D.route e).eval i t = M.D.vertex v →
        ∃ side, (M.D.route e).AtEnd i t side ∧ Dart.vertex (e, side) = v := fun e => by
  rw [M.hDvertex]
  by_cases he : isFrozen I e
  · exact (M.hDfrozen e he).symm ▸ fun i _ ht _ hv h =>
      referenceDrawing_vertex_contacts M.hI e i ht hv h
  · rw [M.hDfree ⟨e, he⟩]
    intro i t ht v hv hhit
    rcases Route.concat_eval_cases _ _ (Route.finish_concat rfl) i with ⟨j, hj, hev⟩ | ⟨j, hj, hev⟩
    · rcases Route.concat_eval_cases _ _ rfl j with ⟨k, hk, hev'⟩ | ⟨k, _, hev'⟩
      · obtain ⟨ht0, hvert⟩ := M.S.stub_vertex_contact (e, false) ht v hv
          (M.hqEnd ⟨e, he⟩ false ▸
            (Route.eval_line ..).symm.trans ((hev' t).symm.trans ((hev t).symm.trans hhit)))
        exact ⟨false, by simp only [Route.AtEnd, Route.position, Bool.false_eq_true, ↓reduceIte,
          hj, hk, Fin.eq_zero k, Fin.val_zero, Nat.cast_zero, ht0, add_zero], hvert⟩
      · exact (M.hqMiss ⟨e, he⟩ v hv (((hev' t).symm.trans ((hev t).symm.trans hhit)) ▸
          (M.q ⟨e, he⟩).at_mem_support k ht)).elim
    · have hh := (Route.eval_line ..).symm.trans ((hev t).symm.trans hhit)
      rw [← AffineMap.lineMap_apply_one_sub,
        show (M.q ⟨e, he⟩).finish = _ from M.hqEnd ⟨e, he⟩ true] at hh
      obtain ⟨ht1, hvert⟩ := M.S.stub_vertex_contact (e, true)
        ⟨sub_nonneg.mpr ht.2, sub_le_self 1 ht.1⟩ v hv hh
      exact ⟨true, by
        simp only [Route.AtEnd, Route.position, ↓reduceIte, hj, Fin.eq_zero j, Fin.val_zero,
          add_zero, Route.segments_concat, (sub_eq_zero.mp ht1).symm,
          show ∀ a b : ℂ, (Route.line a b).bends = 0 from fun _ _ => rfl, Nat.cast_add,
          Nat.cast_zero, Nat.cast_one, zero_add], hvert⟩

private theorem PerturbedDrawing.point_owned {I : FixedRotationInput} (M : PerturbedDrawing I)
    (e : Fin (subdivisionGraph I).edges.length) (k : Fin ((M.D.route e).segments + 1)) :
    M.pointOwned e ((M.D.route e).point k) :=
  let endV e s := (referenceDrawing I).vertex (Dart.vertex (e, s))
  have hpiece : ∀ p : SegmentPiece (isFrozen I) M.q,
      M.pointOwned (pieceEdge p) (pieceEndpoints endV p).1 ∧
      M.pointOwned (pieceEdge p) (pieceEndpoints endV p).2
    | .inl j =>
      have hmid (l : Fin ((M.q j.1).segments + 1)) : M.pointOwned j.1.val ((M.q j.1).point l) :=
        Fin.lastCases (.inr (.inl ⟨(j.1, true), rfl, rfl⟩))
          (Fin.cases (.inr (.inl ⟨(j.1, false), rfl, rfl⟩)) fun b =>
            .inr (.inr ⟨⟨j.1, b⟩, rfl, rfl⟩)) l
      ⟨hmid j.2.castSucc, hmid j.2.succ⟩
    | .inr (.inl (f, false)) =>
      ⟨.inl (dart_vertex_mem_refVerts M.hI (f.val, false)), .inr (.inl ⟨(f, false), rfl, rfl⟩)⟩
    | .inr (.inl (f, true)) =>
      ⟨.inr (.inl ⟨(f, true), rfl, rfl⟩), .inl (dart_vertex_mem_refVerts M.hI (f.val, true))⟩
    | .inr (.inr f) =>
      ⟨.inl (dart_vertex_mem_refVerts M.hI (f.val, false)),
        .inl (dart_vertex_mem_refVerts M.hI (f.val, true))⟩
  Fin.lastCases
    (by simpa only [← show pieceEdge _ = e from M.htraceEdge ⟨e, Fin.last _⟩,
        (congrArg (M.D.route e).point (Fin.succ_last _).symm).trans
          (congrArg Prod.snd (M.htrace ⟨e, Fin.last _⟩))] using
        (hpiece (M.trace ⟨e, Fin.last _⟩)).2)
    (fun j => by simpa only [← show pieceEdge _ = e from M.htraceEdge ⟨e, j⟩,
        show (M.D.route e).point j.castSucc = _ from congrArg Prod.fst (M.htrace ⟨e, j⟩)] using
        (hpiece (M.trace ⟨e, j⟩)).1) k

private theorem PerturbedDrawing.shared_ends_are_vertices {I : FixedRotationInput}
    (M : PerturbedDrawing I) : M.D.SharedSegmentEndsAreVertices := fun i j hij _ _ hs ht he =>
  have owned (p : M.D.SegmentIndex) {u : ℝ} (hu : u ∈ ({0, 1} : Set ℝ)) :
      M.pointOwned p.edge ((M.D.route p.edge).eval p.segment u) :=
    hu.elim
      (fun h => by
        simpa only [h, Route.eval, AffineMap.lineMap_apply_zero] using
          M.point_owned p.edge p.segment.castSucc)
      fun h => by
        simpa only [Set.mem_singleton_iff.mp h, Route.eval, AffineMap.lineMap_apply_one] using
          M.point_owned p.edge p.segment.succ
  have hne {x : {e // ¬ isFrozen I e} × Bool} {y : (f : {e // ¬ isFrozen I e}) × Fin (M.q f).bends}
      (h : middleBend M.q y = (M.q x.1).endpoint x.2) : False :=
    M.hfixed y (h ▸ match x.2 with | false => .inl (.inr ⟨x.1, rfl⟩) | true => .inr ⟨x.1, rfl⟩)
  M.hDvertex.symm ▸ match owned i hs, he.symm ▸ owned j ht with
  | .inl h, _ | _, .inl h => h
  | .inr (.inl ⟨x, hx, hpx⟩), .inr (.inl ⟨y, hy, hpy⟩) =>
    (hij (hx.symm.trans
      ((congrArg (·.1.val) (M.qEnd_injective (hpx.trans hpy.symm))).trans hy))).elim
  | .inr (.inl ⟨_, _, hpx⟩), .inr (.inr ⟨_, _, hpy⟩) => (hne (hpy.trans hpx.symm)).elim
  | .inr (.inr ⟨_, _, hpx⟩), .inr (.inl ⟨_, _, hpy⟩) => (hne (hpx.trans hpy.symm)).elim
  | .inr (.inr ⟨x, hx, hpx⟩), .inr (.inr ⟨y, hy, hpy⟩) =>
    (hij (hx.symm.trans ((congrArg (·.1.val) (M.hinj (hpx.trans hpy.symm))).trans hy))).elim

private theorem PerturbedDrawing.point_notMem_ref_support {I : FixedRotationInput}
    (M : PerturbedDrawing I) (e f : Fin (subdivisionGraph I).edges.length)
    (hind : ∀ b c, Dart.vertex (e, b) ≠ Dart.vertex (f, c))
    (k : Fin ((M.D.route e).segments + 1)) :
    (M.D.route e).point k ∉ ((referenceDrawing I).route f).support := fun h =>
  match M.point_owned e k with
  | .inl ⟨v, hv, hvp⟩ =>
    let ⟨i, s, hs, hse⟩ :=
      ((M.D.route e).mem_support_iff _).mp (hvp.symm ▸ (M.D.route e).point_mem_support k)
    let ⟨j, _, ht, htf⟩ := (((referenceDrawing I).route f).mem_support_iff _).mp (hvp.symm ▸ h)
    let ⟨b, _, hb⟩ := M.vertex_contacts e i s hs v hv (hse.trans (congrFun M.hDvertex.symm v))
    let ⟨c, _, hc⟩ := referenceDrawing_vertex_contacts M.hI f j ht hv htf
    hind b c (hb.trans hc.symm)
  | .inr (.inl ⟨x, hx, hxp⟩) => M.S.port_notMem_other (x.1.val, x.2) f
      (fun heq => hind false false (congrArg (fun j => Dart.vertex (j, false)) (hx.symm.trans heq)))
      (M.hqEnd x.1 x.2 ▸ hxp.symm ▸ h)
  | .inr (.inr ⟨x, _, hxp⟩) =>
    let hv (b) : (referenceDrawing I).vertex (Dart.vertex (f, b)) ∈ fixedPointsSet I M.q :=
      .inl (.inl (dart_vertex_mem_refVerts M.hI (f, b)))
    M.hspans x _ _ (.inl (hv false)) (.inl (hv true)) (ref_endpoints_ne M.hI f)
      (fun h => M.hfixed x (h.symm ▸ hv false)) (fun h => M.hfixed x (h.symm ▸ hv true))
      (mem_affineSpan_of_mem_segment ((Route.support_line _ _).symm ▸ hxp.symm ▸ h))

private theorem PerturbedDrawing.hasRegularContacts_and_im_ne {I : FixedRotationInput}
    (M : PerturbedDrawing I) :
    M.D.HasRegularContacts ∧
      ∀ i : M.D.SegmentIndex, (M.D.segmentStart i).im ≠ (M.D.segmentFinish i).im := by
  let endpts :=
    pieceEndpoints (fun e s => (referenceDrawing I).vertex (Dart.vertex (e, s))) (middle := M.q)
  let pool := fixedPointsSet I M.q ∪ Set.range (middleBend M.q)
  let seg (k) := openSegment ℝ (endpts k).1 (endpts k).2
  have hstart (i) : M.D.segmentStart i = (endpts (M.trace i)).1 := congrArg Prod.fst (M.htrace i)
  have hfinish (i) : M.D.segmentFinish i = (endpts (M.trace i)).2 := congrArg Prod.snd (M.htrace i)
  have hfix (k : FixedPiece (isFrozen I)) : endpts (.inr k) = refFixedEndpts I M.S.δ k := by
    simp only [endpts, pieceEndpoints, refFixedEndpts, M.hqEnd]
  have fixDisj {a b : FixedPiece (isFrozen I)} (hab : a ≠ b) {z : ℂ} (ha : z ∈ seg (.inr a))
      (hb : z ∈ seg (.inr b)) : False := Set.disjoint_left.mp (M.S.fixed_disjoint_open a b hab)
    (openSegment_subset_segment ℝ _ _ (hfix a ▸ show z ∈ openSegment ℝ _ _ from ha))
    (hfix b ▸ show z ∈ openSegment ℝ _ _ from hb)
  obtain ⟨middleInj, middlePts, middleLines, separated⟩ := Route.family_affineSpan_separation
    M.q (refVerts I) M.hbends M.qEnd_injective M.hinj M.hfixed M.hspans
  have fixedPts : ∀ k : FixedPiece (isFrozen I),
      (endpts (.inr k)).1 ∈ fixedPointsSet I M.q ∧ (endpts (.inr k)).2 ∈ fixedPointsSet I M.q ∧
        (endpts (.inr k)).1 ≠ (endpts (.inr k)).2 :=
    have hne (k) : (endpts (.inr k)).1 ≠ (endpts (.inr k)).2 :=
      fun h => M.S.fixed_im_ne k (by simpa only [← hfix k] using congrArg Complex.im h)
    let mv (d) := Set.mem_union_left _ (Set.mem_union_left _ (dart_vertex_mem_refVerts M.hI d))
    fun | .inl (e, false) => ⟨mv _, .inl (.inr ⟨e, rfl⟩), hne _⟩
        | .inl (e, true) => ⟨.inr ⟨e, rfl⟩, mv _, hne _⟩
        | .inr _ => ⟨mv _, mv _, hne _⟩
  have piecePts : ∀ k, (endpts k).1 ∈ pool ∧ (endpts k).2 ∈ pool ∧ (endpts k).1 ≠ (endpts k).2
    | .inl j => let ⟨ha, hb, _, hne⟩ := middlePts j; ⟨ha, hb, hne⟩
    | .inr k => let ⟨ha, hb, hne⟩ := fixedPts k; ⟨.inl ha, .inl hb, hne⟩
  have pieceLines : ∀ k l, k ≠ l → ∀ {z : ℂ}, z ∈ seg k → z ∈ seg l →
      affineSpan ℝ ({(endpts k).1, (endpts k).2} : Set ℂ) ≠
        affineSpan ℝ ({(endpts l).1, (endpts l).2} : Set ℂ)
    | .inl _, .inl _, hne, _, _, _ => middleLines.ne fun h => hne (congrArg Sum.inl h)
    | .inl a, .inr b, _, _, _, _ => let ⟨ha, hb, h⟩ := fixedPts b; separated a _ ha _ hb h
    | .inr a, .inl b, _, _, _, _ => let ⟨ha, hb, h⟩ := fixedPts a; (separated b _ ha _ hb h).symm
    | .inr _, .inr _, hne, _, hk, hl => (fixDisj (fun h => hne (congrArg Sum.inr h)) hk hl).elim
  have poolAvoid (i : M.D.SegmentIndex) {z : ℂ} (hz : z ∈ pool)
      (hopen : z ∈ openSegment ℝ (M.D.segmentStart i) (M.D.segmentFinish i)) : False :=
    let hin : z ∈ openSegment ℝ (endpts (M.trace i)).1 (endpts (M.trace i)).2 :=
      hstart i ▸ hfinish i ▸ hopen
    match he : M.trace i with
    | .inl j =>
      let ⟨ha, hb, hm, hne⟩ := middlePts j
      let hin' : z ∈ openSegment ℝ (endpts (.inl j)).1 (endpts (.inl j)).2 := he ▸ hin
      let off {x} {u v : ℂ} (hu : middleBend M.q x = u) (hv : v ∈ pool) (huv : u ≠ v)
          (ho : z ∈ openSegment ℝ u v) : False :=
        let ⟨hzu, hzv⟩ := ne_of_mem_openSegment huv ho
        M.hspans x z v hz hv hzv (hu.trans_ne hzu.symm) (hu.trans_ne huv)
          (affineSpan_pair_eq_of_left_mem_of_ne
            (mem_affineSpan_of_mem_segment (openSegment_subset_segment ℝ u v ho)) hzv ▸
            hu ▸ left_mem_affineSpan_pair ℝ u v)
      hm.elim (fun ⟨_, h⟩ => off h hb hne hin')
        (fun ⟨_, h⟩ => off h ha hne.symm
          (openSegment_symm ℝ (endpts (.inl j)).1 (endpts (.inl j)).2 ▸ hin'))
    | .inr k =>
      let hin' : z ∈ openSegment ℝ (endpts (.inr k)).1 (endpts (.inr k)).2 := he ▸ hin
      match hz with
      | .inl (.inl (.inl ⟨v, hv, hzv⟩)) => M.D.vertex_notMem_openSegment_of_vertex_contacts v
          (fun e l t ht => M.vertex_contacts e l t ht v hv) i (M.hDvertex.symm ▸ hzv ▸ hopen)
      | .inl (.inl (.inr ⟨e, hze⟩)) => M.S.port_notMem_open (e, false) k
          (M.hqEnd e false ▸ hfix k ▸ (show (M.q e).endpoint false = z from hze).symm ▸ hin')
      | .inl (.inr ⟨e, hze⟩) => M.S.port_notMem_open (e, true) k
          (M.hqEnd e true ▸ hfix k ▸ (show (M.q e).endpoint true = z from hze).symm ▸ hin')
      | .inr ⟨x, hzx⟩ =>
        let ⟨ha, hb, hne⟩ := fixedPts k
        let ⟨h1, h2⟩ := ne_of_mem_openSegment hne (hzx ▸ hin')
        M.hspans x _ _ (.inl ha) (.inl hb) hne h1 h2
          (mem_affineSpan_of_mem_segment (openSegment_subset_segment ℝ _ _ (hzx ▸ hin')))
  exact ⟨⟨fun e => if he : isFrozen I e then
        (M.hDfrozen e he).symm ▸ points_injective_line (ref_endpoints_ne M.hI e)
      else (M.hDfree ⟨e, he⟩).symm ▸
        injective_points_wrapLineEnds _ _ (M.q ⟨e, he⟩) (middleInj ⟨e, he⟩)
          (ref_endpoints_ne M.hI e) (M.hqMiss _ _ (dart_vertex_mem M.hI (e, false)))
          (M.hqMiss _ _ (dart_vertex_mem M.hI (e, true))),
    M.vertex_contacts,
    fun i j => ⟨poolAvoid j ((hstart i).symm ▸ (piecePts (M.trace i)).1),
      poolAvoid j ((hfinish i).symm ▸ (piecePts (M.trace i)).2.1)⟩,
    fun i j hij _ hi hj => (hstart i).symm ▸ (hfinish i).symm ▸ (hstart j).symm ▸ (hfinish j).symm ▸
      pieceLines _ _ (M.trace.injective.ne hij)
        (show _ ∈ openSegment ℝ _ _ from hstart i ▸ hfinish i ▸ hi)
        (show _ ∈ openSegment ℝ _ _ from hstart j ▸ hfinish j ▸ hj),
    fun f z hz =>
      let k := f.trans M.trace
      have hin (i : Fin 3) : z ∈ seg (k i) :=
        show z ∈ openSegment ℝ _ _ from hstart (f i) ▸ hfinish (f i) ▸ hz i
      let ⟨i, hi⟩ := M.htriple (fun i => (endpts (k i)).1) (fun i => (endpts (k i)).2) z
        (fun i => piecePts (k i))
        (match h₀ : k 0, h₁ : k 1 with
          | .inl a, _ => ⟨0, h₀.symm ▸ (middlePts a).2.2.1⟩
          | _, .inl b => ⟨1, h₁.symm ▸ (middlePts b).2.2.1⟩
          | .inr _, .inr _ => (fixDisj
              (fun h => (by decide : (0 : Fin 3) ≠ 1)
                (k.injective (h₀.trans ((congrArg Sum.inr h).trans h₁.symm))))
              (h₀ ▸ hin 0) (h₁ ▸ hin 1)).elim)
        (fun i j hij => pieceLines _ _ (k.injective.ne hij) (hin i) (hin j))
        (fun i => mem_affineSpan_of_mem_segment (openSegment_subset_segment ℝ _ _ (hin i)))
      let ⟨h1, h2⟩ := ne_of_mem_openSegment (piecePts (k i)).2.2 (hin i)
      hi.elim h1 h2,
    M.shared_ends_are_vertices⟩, fun i => (hstart i).symm ▸ (hfinish i).symm ▸ match M.trace i with
    | .inl j => let ⟨ha, hb, hm, hne⟩ := middlePts j
        hm.elim (fun ⟨x, hx⟩ => congrArg Complex.im hx ▸ M.hheight x _ hb (hx.trans_ne hne))
          (fun ⟨x, hx⟩ => (congrArg Complex.im hx ▸ M.hheight x _ ha (hx.trans_ne hne.symm)).symm)
    | .inr k => (hfix k).symm ▸ M.S.fixed_im_ne k⟩

/-- Realize the prescribed horizontal ray-parity moves by a drawing with regular contacts.
The frozen routes and declared vertices stay fixed, and all outgoing germs keep
their rays. Every segment, including the short end cuts, is nonhorizontal. A
listed point also avoids each reference route with disjoint graph endpoints. -/
theorem exists_reference_drawing_with_regular_move_contacts {I : FixedRotationInput}
    (hI : Valid I) (moves : Moves (frame I)) (hfrozen : FrozenMoves (frame I) moves) :
    let G := subdivisionGraph I
    let ref := referenceDrawing I
    let E := Fin G.edges.length
    let frozen (e : E) := ((frame I).segments.getD e.val ⟨(0, 0), false⟩).frozen = true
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
  let Free := {e : Fin G.edges.length // ¬ isFrozen I e}
  obtain ⟨S⟩ := exists_reference_stub_geometry hI
  obtain ⟨raw, hv, hkeep, hscale, _, hparity, hmiddle⟩ :=
    exists_reference_drawing_with_move_rayParity hI moves hfrozen S.hδ (u := 1) one_ne_zero
  simp only [hv] at hparity hmiddle
  choose p hpStart hpFinish hpCount hpRoute hpMiss using fun e : Free => hmiddle e.val e.property
  let obs := G.vertices.toFinset.image ref.vertex
  have hobs : (↑obs : Set ℂ) = refVerts I := by
    simp only [obs, refVerts, G, ref, Finset.coe_image, List.coe_toFinset]
  have hpoint {v : ℕ} (hv : v ∈ G.vertices) : ref.vertex v ∈ obs :=
    Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hv)
  obtain ⟨placed, _, hstable, hinj, hfixed, hspans, htriple, hheight⟩ :=
    Route.exists_replaceBends_avoiding_spans p obs obs
      (fun e _ hz =>
        let ⟨v, hv, hzv⟩ := hobs ▸ Finset.mem_coe.mpr hz
        hzv ▸ hpMiss e ⟨v, List.mem_range.mp hv⟩) one_pos
  let q (e : Free) := (p e).replaceBends (placed e)
  let endV (e : Fin G.edges.length) (s : Bool) := ref.vertex (Dart.vertex (e, s))
  let route (e : Fin G.edges.length) :=
    if he : isFrozen I e then ref.route e else wrapLineEnds (endV e false) (endV e true) (q ⟨e, he⟩)
  have hroute (e : Free) :
      route e.val = wrapLineEnds (endV e.val false) (endV e.val true) (q e) :=
    dite_eq_right e.property
  have hraw (e : Free) :
      raw.route e.val = wrapLineEnds (endV e.val false) (endV e.val true) (p e) := by
    rw [hpRoute e, ← hpStart e, ← hpFinish e]
  have hjoin₁ {a : ℂ} {r : Route} : (Route.line a r.start).finish = r.start := rfl
  have hjoin {a d : ℂ} {r : Route} :
      ((Route.line a r.start).concat r).finish = (Route.line r.finish d).start :=
    Route.finish_concat rfl
  let D : PolygonalDrawing G := ⟨ref.vertex, route, fun e side =>
    if he : isFrozen I e then by simpa only [route, dite_eq_left he] using ref.endpoint_eq e side
    else by cases side <;> simp only [hroute ⟨e, he⟩, wrapLineEnds, endV,
      Route.endpoint_concat _ _ hjoin, Route.endpoint_concat _ _ hjoin₁, Bool.false_eq_true,
      ↓reduceIte] <;> rfl⟩
  obtain ⟨trace, htraceEdge, htrace⟩ :=
    exists_segment_piece_embedding D (isFrozen I) q endV hroute (fun _ he => dite_eq_left he)
  have hbend : middleBend q = fun d => placed d.1 d.2 :=
    funext fun d => Route.point_replaceBends (p d.1) (placed d.1) d.2
  have hqfixed : fixedPointsSet I q =
      (↑obs : Set ℂ) ∪ Set.range (fun e => (p e).start) ∪ Set.range (fun e => (p e).finish) := by
    simp only [fixedPointsSet, q, Route.start_replaceBends, Route.finish_replaceBends, ← hobs]
    rfl
  have hqEnd (e : Free) (s : Bool) : (q e).endpoint s = refPort I S.δ (e.val, s) := by
    have hmid : ((referenceDrawing I).route e.val).eval 0 (1 / 2 : ℝ) =
        AffineMap.lineMap (ref.vertex (Dart.vertex (e.val, false)))
          (ref.vertex (Dart.vertex (e.val, true))) (1 / 2 : ℝ) := Route.eval_line ..
    cases s
    · simpa only [q, Route.endpoint, Bool.false_eq_true, ↓reduceIte, refPort, ref, hmid] using
        (Route.start_replaceBends _ _).trans (hpStart e)
    · have h := (Route.finish_replaceBends (p e) (placed e)).trans (hpFinish e)
      rw [← AffineMap.lineMap_apply_one_sub, sub_sub_cancel] at h
      simpa only [q, Route.endpoint, ↓reduceIte, refPort, ref, hmid] using h
  let M : PerturbedDrawing I :=
    ⟨hI, S, q, D, rfl, hroute, fun _ he => dite_eq_left he, hqEnd,
      fun e => Nat.lt_of_succ_le (Nat.le_of_succ_le_succ (hpCount e)),
      fun e _ hv => (hstable e _ (hpoint hv)).1, trace, htraceEdge, htrace, hbend.symm ▸ hinj,
      hbend.symm ▸ hqfixed.symm ▸ hfixed, hbend.symm ▸ hqfixed.symm ▸ hspans,
      hbend.symm ▸ hqfixed.symm ▸ htriple, hbend.symm ▸ hqfixed.symm ▸ hheight⟩
  obtain ⟨hreg, hsegIm⟩ := M.hasRegularContacts_and_im_ne
  refine ⟨D, rfl, fun _ he => dite_eq_left he, fun e side => ?_, fun e v => ?_,
    hreg, hsegIm, M.point_notMem_ref_support⟩
  · by_cases he : isFrozen I e
    · exact ⟨1, one_pos, by rw [show D.route e = ref.route e from dite_eq_left he, one_smul]⟩
    · obtain ⟨k, hk', heq⟩ := hscale e side
      rw [hraw ⟨e, he⟩, wrapLineEnds, Route.germ_concat _ _ hjoin,
        Route.germ_concat _ _ hjoin₁] at heq
      refine ⟨k, hk', ?_⟩
      rw [show D.route e = _ from hroute ⟨e, he⟩, wrapLineEnds, Route.germ_concat _ _ hjoin,
        Route.germ_concat _ _ hjoin₁]
      cases side <;>
        simpa only [Bool.false_eq_true, ↓reduceIte, q, Route.start_replaceBends,
          Route.finish_replaceBends] using heq
  · by_cases he : isFrozen I e
    · simpa only [D, show route e = ref.route e from dite_eq_left he, hkeep e he] using hparity e v
    · have h := hparity e v
      rw [hraw ⟨e, he⟩, wrapLineEnds, Route.rayParity_concat _ _ hjoin,
        Route.rayParity_concat _ _ hjoin₁] at h
      rw [show D.route e = _ from hroute ⟨e, he⟩, wrapLineEnds, Route.rayParity_concat _ _ hjoin,
        Route.rayParity_concat _ _ hjoin₁]
      simpa only [D, q, Route.start_replaceBends, Route.finish_replaceBends,
        (hstable ⟨e, he⟩ _ (hpoint (List.mem_range.mpr v.isLt))).2 1] using h

/-- A regular drawing realizes the independent-edge crossing parity changes given by
the prescribed moves at each other's endpoints. Vertices, frozen routes, and outgoing
rays are inherited from the reference drawing. -/
theorem exists_reference_drawing_with_move_intersectionParity {I : FixedRotationInput}
    (hI : Valid I) (moves : Moves (frame I)) (hfrozen : FrozenMoves (frame I) moves) :
    let G := subdivisionGraph I
    let ref := referenceDrawing I
    let E := Fin G.edges.length
    ∃ D : PolygonalDrawing G, D.vertex = ref.vertex ∧
      (∀ e : E, ((frame I).segments.getD e.val ⟨(0, 0), false⟩).frozen = true →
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
  let ref := referenceDrawing I
  obtain ⟨D, hvertex, hkeep, hgerm, hray, hregular, hheight, hmixed⟩ :=
    exists_reference_drawing_with_regular_move_contacts hI moves hfrozen
  refine ⟨D, hvertex, hkeep, hgerm, hregular, fun e f hind => ?_⟩
  have ends (i) (b) : (D.route i).endpoint b = ref.vertex (Dart.vertex (i, b)) :=
    (D.endpoint_eq i b).trans (congrFun hvertex _)
  have delta (i) (v) (hv : v ∈ (subdivisionGraph I).vertices) :
      (D.route i).rayParity 1 (ref.vertex v) + (ref.route i).rayParity 1 (ref.vertex v) =
        readMove (frame I) moves i.val v := by
    rw [← hvertex, hray i ⟨v, List.mem_range.mp hv⟩, hvertex, add_right_comm,
      BooleanRing.add_self, zero_add]
  have ref_avoids (B : PolygonalDrawing (subdivisionGraph I)) (hB : B.vertex = ref.vertex)
      (contacts : ∀ f j {s}, s ∈ Set.Icc 0 1 → ∀ {v}, v ∈ (subdivisionGraph I).vertices →
        (B.route f).eval j s = B.vertex v → ∃ b, (B.route f).AtEnd j s b ∧ Dart.vertex (f, b) = v)
      (a b : Fin (subdivisionGraph I).edges.length)
      (hsep : ∀ s t, Dart.vertex (a, s) ≠ Dart.vertex (b, t))
      (i : Fin ((ref.route a).segments + 1)) :
      (ref.route a).point i ∉ (B.route b).support := fun h =>
    let ⟨s, hs⟩ : ∃ s, (ref.route a).point i = ref.vertex (Dart.vertex (a, s)) :=
      Fin.cases ⟨false, rfl⟩ (fun _ => ⟨true, rfl⟩) (i : Fin 2)
    let ⟨j, _, ht, hjt⟩ := ((B.route b).mem_support_iff _).mp (hB.symm ▸ hs ▸ h)
    let ⟨c, _, hc⟩ := contacts b j ht (dart_vertex_mem hI (a, s)) hjt
    hsep s c hc.symm
  have hind' (b c) : Dart.vertex (f, b) ≠ Dart.vertex (e, c) := fun h => hind c b h.symm
  have hsum := congrArg (· + (ref.route e).intersectionParity (ref.route f))
    (Route.intersectionParity_add_eq_rayParity_of_matching_pairs (u := 1) one_ne_zero
      ((ends e false).trans (ref.endpoint_eq e false).symm)
      ((ends e true).trans (ref.endpoint_eq e true).symm)
      ((ends f false).trans (ref.endpoint_eq f false).symm)
      ((ends f true).trans (ref.endpoint_eq f true).symm)
      (fun j => by
        simpa only [one_mul, PolygonalDrawing.segmentStart, PolygonalDrawing.segmentFinish] using
          hheight ⟨e, j⟩)
      (fun j => by
        simpa only [one_mul, PolygonalDrawing.segmentStart, PolygonalDrawing.segmentFinish] using
          hheight ⟨f, j⟩)
      (fun j => by simpa only [one_mul] using referenceDrawing_segment_im_ne hI e j)
      (fun j => by simpa only [one_mul] using referenceDrawing_segment_im_ne hI f j)
      (hregular.point_notMem_other_support e f hind) (hregular.point_notMem_other_support f e hind')
      (ref_avoids D hvertex (fun f j _ hs _ hv => hregular.vertex_contacts f j _ hs _ hv) e f hind)
      (hmixed f e hind') (ref_avoids ref rfl (referenceDrawing_vertex_contacts hI) e f hind)
      (ref_avoids ref rfl (referenceDrawing_vertex_contacts hI) f e hind'))
  simp only [show (D.route f).start = _ from ends f false,
    show (D.route f).finish = _ from ends f true,
    show (D.route e).start = _ from ends e false, show (D.route e).finish = _ from ends e true,
    delta e _ (dart_vertex_mem hI (f, false)), delta e _ (dart_vertex_mem hI (f, true)),
    delta f _ (dart_vertex_mem hI (e, false)), delta f _ (dart_vertex_mem hI (e, true)),
    add_assoc, BooleanRing.add_self, add_zero] at hsum
  rw [hsum]
  ac_rfl

private theorem frozen_at_prescribed_vertex {I : FixedRotationInput} (hI : Valid I)
    (d : Dart (subdivisionGraph I)) (hd : (I.orders.getD d.vertex none).isSome = true) :
    isFrozen I d.1 := by
  have hv : d.vertex < I.graph.vertices.length :=
    by_contra fun h => Bool.false_ne_true (by
      simpa only [List.getD_eq_default _ none (hI.2.2.1 ▸ not_lt.mp h), Option.isSome_none] using
        hd)
  let a := (subdivisionDartEquiv I d.vertex hv).symm ⟨d, rfl⟩
  rw [isFrozen, frame, List.getD_eq_getElem _ _
    (by simpa only [subdivisionGraph, List.length_map] using d.1.isLt)]
  exact (frozen_iff_exists_subdivisionDart I d.1).mpr
    ⟨a.val,
      congrArg Prod.fst (subdivisionDart_subdivisionDartEquiv_symm I d.vertex hv ⟨d, rfl⟩).symm,
      a.property.symm ▸ hd⟩

/-- A successful fixed-rotation query gives a regular drawing with simple routes and a
realized clockwise rotation. Independent edges and distinct edges incident to a vertex
with a prescribed order cross evenly. Reference vertices, frozen routes, and outgoing
directions are preserved. -/
theorem exists_independently_even_reference_drawing {I : FixedRotationInput}
    (hquery : query I = true) :
    let G := subdivisionGraph I
    let ref := referenceDrawing I
    ∃ (D : PolygonalDrawing G) (r : RotationSystem G), D.vertex = ref.vertex ∧
      (∀ e : Fin G.edges.length, ((frame I).segments.getD e.val ⟨(0, 0), false⟩).frozen = true →
        D.route e = ref.route e) ∧
      (∀ d, D.direction d = ref.direction d) ∧
      D.HasRegularContacts ∧ (∀ e, (D.route e).IsSimple) ∧ D.Realizes r ∧
      D.EvenCrossings (fun v => (I.orders.getD v none).isSome = true) := by
  classical
  obtain ⟨hI, moves, hfrozen, heq⟩ := (query_eq_true_iff_exists_frozen_moves I).mp hquery
  obtain ⟨D, hD, hfixed, hgerm, hregular, hpar⟩ :=
    exists_reference_drawing_with_move_intersectionParity hI moves hfrozen
  obtain ⟨E, hE, hreg, hs, hkeep, hgerm', hparity⟩ := hregular.exists_simple_routes
  have hkept (e) (he : isFrozen I e) : E.route e = (referenceDrawing I).route e :=
    (hkeep e (hfixed e he ▸ referenceDrawing_simple hI e)).trans (hfixed e he)
  have hsorted (e f) (hlt : f < e) (hsep : ∀ b c, Dart.vertex (e, b) ≠ Dart.vertex (f, c)) :
      (D.route e).intersectionParity (D.route f) = false := by
    simpa only [referenceDrawing_intersectionParity_eq_crossing hI e f
        ((independent_iff_dart_vertex_ne e f).mpr hsep),
      add_assoc, (moveEquations_iff_subdivision_edges hfrozen).mp heq e f hlt
        ((independent_iff_dart_vertex_ne e f).mpr hsep),
      BooleanRing.add_self, Bool.zero_eq_false] using hpar e f hsep
  refine ⟨E, E.rotationOfDirections (hreg.directions_injective hs), hE.trans hD, hkept,
    fun ⟨e, side⟩ => ?_, hreg, hs,
    E.realizes_rotationOfDirections (fun d => (hs d.1).germ_ne_zero d.2)
      (hreg.directions_injective hs),
    fun e f hef hpair => ?_⟩
  · obtain ⟨a, ha, heq'⟩ := hgerm' e side
    obtain ⟨b, hb, hdq⟩ := hgerm e side
    simp only [PolygonalDrawing.direction, PolygonalDrawing.germ, heq', hdq, Complex.real_smul,
      Complex.arg_ofReal_mul ha, Complex.arg_ofReal_mul hb]
  · rcases hpair with hsep | ⟨b, c, hv, hm⟩
    · exact (hparity e f hef).trans ((lt_or_gt_of_ne hef).elim
        (fun hlt => (Route.intersectionParity_symm _ _).trans
          (hsorted f e hlt fun b c h => hsep c b h.symm))
        (fun hlt => hsorted e f hlt hsep))
    have hfa := frozen_at_prescribed_vertex hI (e, b) hm
    have hfb := frozen_at_prescribed_vertex hI (f, c) (hv ▸ hm)
    rw [hkept _ hfa, hkept _ hfb]
    exact (Route.intersectionParity_line_line ..).trans (decide_eq_false fun ⟨_, hz, hw⟩ =>
      Set.disjoint_left.mp (reference_frozen_disjoint_open hI hef hfa hfb)
        (openSegment_subset_segment ℝ _ _ hz) hw)

end Cslib.Complexity.Graph.RotationRecognition
