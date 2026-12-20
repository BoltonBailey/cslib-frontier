/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing
public import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Recognition.SubdivisionEdges
public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.Restriction
public import CslibFrontier.Foundations.Geometry.Polygonal.Segment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Subdividing an embedded listed graph

Each original edge is cut near its two ends. Its three pieces give the actual routes
of the indexed recognition subdivision, including for loops and parallel edges.
Membership in a piece transfers to an original route parameter, which distinguishes
shared cut points from other contacts. The end pieces fit inside any prescribed
positive radius around their original vertices. For sufficiently small radii,
the disjoint vertex disks contain their end pieces and meet the middle pieces
only at actual common-radius cut ports. Independent outgoing cut times also give
literal straight end pieces. This is original finite geometry.
-/

public section

namespace Cslib.Complexity.Graph.RotationRecognition

open Cslib.Polygonal

private abbrev Edge (G : Graph) := Fin G.edges.length

private noncomputable abbrev CutTime := Set.Ioo (0 : ℝ) (1 / 2)

private noncomputable abbrev EndCuts := Bool → CutTime

private noncomputable abbrev CutTable (I : FixedRotationInput) := Edge I.graph → EndCuts

private theorem cut_small (cut : EndCuts) : (cut false).val + (cut true).val < 1 := by
  linarith [(cut false).property.2, (cut true).property.2]

private theorem cut_mem (cut : CutTime) : cut.val ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨cut.property.1, by linarith [cut.property.2]⟩

private def fresh (I : FixedRotationInput) (i : Edge I.graph) (b : Bool) : ℕ :=
  I.graph.vertices.length + 2 * i.val + b.toNat

private def boundary (k : Fin 3) (b : Bool) : Fin 4 :=
  if b then k.succ else k.castSucc

private def originalBoundary (b : Bool) : Fin 4 := if b then 3 else 0

private def cutBoundary (b : Bool) : Fin 4 := if b then 2 else 1

private def node (I : FixedRotationInput) (i : Edge I.graph) : Fin 4 → ℕ :=
  ![Dart.vertex (i, false), fresh I i false, fresh I i true, Dart.vertex (i, true)]

private theorem endpoint_lt {I : FixedRotationInput} (hI : Valid I)
    (i : Edge I.graph) (b : Bool) : Dart.vertex (i, b) < I.graph.vertices.length := by
  have h := Dart.edge_eq_vertices i ▸ hI.edge_endpoints_lt (List.getElem_mem i.isLt)
  cases b <;> first | exact h.1 | exact h.2

private theorem old_mem {I : FixedRotationInput} (hI : Valid I) {v : ℕ}
    (hv : v < I.graph.vertices.length) : v ∈ I.graph.vertices :=
  hI.1 ▸ List.mem_range.mpr hv

private theorem name_cases {I : FixedRotationInput} {v : ℕ}
    (hv : v ∈ (subdivisionGraph I).vertices) :
    v < I.graph.vertices.length ∨ ∃ (i : Edge I.graph) (b : Bool), v = fresh I i b := by
  have hsize : v < I.graph.vertices.length + 2 * I.graph.edges.length := List.mem_range.mp hv
  refine or_iff_not_imp_left.mpr fun hb =>
    ⟨⟨(v - I.graph.vertices.length) / 2, by omega⟩, decide ((v - I.graph.vertices.length) % 2 = 1),
      by by_cases hb' : (v - I.graph.vertices.length) % 2 = 1 <;> simp [fresh, hb'] <;> omega⟩

private noncomputable def cutPoint {I : FixedRotationInput} (cut : CutTable I)
    (D : PolygonalDrawing I.graph) (i : Edge I.graph) (b : Bool) : ℂ :=
  (D.route i).eval ((D.route i).endSegment b) (Route.endTime b (cut i b).val)

private noncomputable def place {I : FixedRotationInput} (cut : CutTable I)
    (D : PolygonalDrawing I.graph)
    (v : ℕ) : ℂ :=
  if v < I.graph.vertices.length then D.vertex v
  else
    let d := v - I.graph.vertices.length
    if h : d / 2 < I.graph.edges.length then
      cutPoint cut D ⟨d / 2, h⟩ (decide (d % 2 = 1))
    else D.vertex v

@[local simp] private theorem place_old {I : FixedRotationInput} (cut : CutTable I)
    (D : PolygonalDrawing I.graph) {v : ℕ} (hv : v < I.graph.vertices.length) :
    place cut D v = D.vertex v := by
  simp [place, hv]

@[local simp] private theorem place_fresh {I : FixedRotationInput} (cut : CutTable I)
    (D : PolygonalDrawing I.graph) (i : Edge I.graph) (b : Bool) :
    place cut D (fresh I i b) = cutPoint cut D i b := by
  cases b <;> simp [place, fresh, Nat.add_assoc,
    show (2 * i.val + 1) / 2 = i.val by omega, show (2 * i.val + 1) % 2 = 1 by omega]

private theorem dart_node {I : FixedRotationInput} (e : Edge (subdivisionGraph I)) (b : Bool) :
    Dart.vertex (e, b) = node I (subdivisionEdgeIndex I e).original
      (boundary (subdivisionEdgeIndex I e).piece b) := by
  have hpair := Dart.edge_eq_vertices e ▸ subdivision_edge_endpoints I e
  rcases hd : subdivisionEdgeIndex I e with ⟨i, k⟩
  fin_cases k <;> cases b <;>
    simp_all [SubdivisionEdgeIndex.endpoints, Dart.edge_eq_vertices i, node, boundary, fresh]

private theorem piece_endpoint {I : FixedRotationInput} (cut : CutTable I) (hI : Valid I)
    (D : PolygonalDrawing I.graph) (i : Edge I.graph) (k : Fin 3) (b : Bool) :
    ((D.route i).trisect (cut i false).val (cut i true).val k).endpoint b =
      place cut D (node I i (boundary k b)) := by
  rw [Route.endpoint_trisect]
  fin_cases k <;> cases b <;>
    simp [Route.trisectionPoints, node, boundary, cutPoint, ← D.endpoint_eq, Route.endpoint,
      endpoint_lt hI i]

private noncomputable def drawing {I : FixedRotationInput} (cut : CutTable I) (hI : Valid I)
    (D : PolygonalDrawing I.graph) : PolygonalDrawing (subdivisionGraph I) where
  vertex := place cut D
  route := fun e =>
    let d := subdivisionEdgeIndex I e
    (D.route d.original).trisect (cut d.original false).val (cut d.original true).val d.piece
  endpoint_eq := by
    intro e b
    rw [dart_node]
    let d := subdivisionEdgeIndex I e
    exact piece_endpoint cut hI D d.original d.piece b

-- The two levels of parameter data stay separate: a sample is on the original
-- route, and a trace certifies how a parameter on a new piece maps to that sample.
private structure Sample (p : Route) where
  index : Fin p.segments
  time : ℝ
  inside : time ∈ Set.Icc 0 1

private noncomputable def Sample.value {p : Route} (x : Sample p) : ℂ :=
  p.eval x.index x.time

private def Sample.position {p : Route} (x : Sample p) : ℝ :=
  p.position x.index x.time

private abbrev Sample.atEnd {p : Route} (x : Sample p) (b : Bool) :=
  p.AtEnd x.index x.time b

private noncomputable def cutSample (cut : CutTime) (p : Route) (b : Bool) : Sample p :=
  ⟨p.endSegment b, Route.endTime b cut.val,
    Route.endTime_mem b ⟨(cut_mem cut).1.le, (cut_mem cut).2.le⟩⟩

private theorem cutSample_not_end (cut : CutTime) (p : Route) (b c : Bool) :
    ¬(cutSample cut p b).atEnd c :=
  p.not_atEnd_near_end b c (cut_mem cut)

private theorem cutSample_position (cut : EndCuts) (p : Route) (b : Bool) :
    (cutSample (cut b) p b).position =
      p.trisectionBounds (cut false).val (cut true).val (cutBoundary b) := by
  cases b <;> exact p.position_near_end _ _

@[local simp] private theorem original_node (I : FixedRotationInput) (i : Edge I.graph) (b : Bool) :
    node I i (originalBoundary b) = Dart.vertex (i, b) := by
  cases b <;> rfl

@[local simp] private theorem cut_node (I : FixedRotationInput) (i : Edge I.graph) (b : Bool) :
    node I i (cutBoundary b) = fresh I i b := by
  cases b <;> rfl

-- Contact on the original drawing either has one position on one route, or
-- consists of two original ends bearing the same vertex name.
private theorem sample_contact {I : FixedRotationInput} {D : PolygonalDrawing I.graph}
    (hI : Valid I) (hD : D.IsEmbedding) {i j : Edge I.graph}
    (x : Sample (D.route i)) (y : Sample (D.route j)) (he : x.value = y.value) :
    (i = j ∧ x.position = y.position) ∨
      ∃ b c, x.atEnd b ∧ y.atEnd c ∧ Dart.vertex (i, b) = Dart.vertex (j, c) := by
  rcases eq_or_ne i j with rfl | hij
  · have names {b c : Bool} (hx : x.atEnd b) (hy : y.atEnd c) :
        Dart.vertex (i, b) = Dart.vertex (i, c) :=
      hD.vertices_injective (old_mem hI (endpoint_lt hI i b)) (old_mem hI (endpoint_lt hI i c)) <|
        (((D.route i).at_eq_endpoint x.index x.inside b hx).trans (D.endpoint_eq i b)).symm.trans <|
          he.trans (((D.route i).at_eq_endpoint y.index y.inside c hy).trans (D.endpoint_eq i c))
    rcases hD.simple i x.index y.index x.time y.time x.inside y.inside he with
      h | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨false, true, hx, hy, names hx hy⟩
    · exact Or.inr ⟨true, false, hx, hy, names hx hy⟩
  · exact Or.inr (hD.edge_contacts i j hij x.index y.index x.time y.time x.inside y.inside he)

private structure Trace (cut : EndCuts) (p : Route) (k : Fin 3)
    (i : Fin (p.trisect (cut false).val (cut true).val k).segments) (u : ℝ) where
  source : Sample p
  value_eq : source.value = (p.trisect (cut false).val (cut true).val k).eval i u
  interval : source.position ∈
    Set.Icc (p.trisectionBounds (cut false).val (cut true).val k.castSucc)
      (p.trisectionBounds (cut false).val (cut true).val k.succ)
  atLower : source.position = p.trisectionBounds (cut false).val (cut true).val k.castSucc →
    (p.trisect (cut false).val (cut true).val k).AtEnd i u false
  atUpper : source.position = p.trisectionBounds (cut false).val (cut true).val k.succ →
    (p.trisect (cut false).val (cut true).val k).AtEnd i u true

private theorem trace_exists (cut : EndCuts) (p : Route) (k : Fin 3)
    (i : Fin (p.trisect (cut false).val (cut true).val k).segments) (u : ℝ) (hu : u ∈ Set.Icc 0 1) :
    Nonempty (Trace cut p k i u) :=
  let ⟨j, r, hr, he, hp, hl, hh⟩ :=
    p.exists_trisect_eval (cut false).property.1 (cut true).property.1 (cut_small cut) k i u hu
  ⟨⟨⟨j, r, hr⟩, he, hp, hl.mp, hh.mp⟩⟩

private theorem Trace.at_boundary (cut : EndCuts) {p : Route} {k : Fin 3}
    {i : Fin (p.trisect (cut false).val (cut true).val k).segments} {u : ℝ}
    (L : Trace cut p k i u) (a : Fin 4)
    (he : L.source.position = p.trisectionBounds (cut false).val (cut true).val a) :
    ∃ b, (p.trisect (cut false).val (cut true).val k).AtEnd i u b ∧ boundary k b = a := by
  have hm := p.strictMono_trisectionBounds
    (cut false).property.1 (cut true).property.1 (cut_small cut)
  rcases (by grind [hm.le_iff_le.mp (he ▸ L.interval.1), hm.le_iff_le.mp (he ▸ L.interval.2)] :
      a = k.castSucc ∨ a = k.succ) with rfl | rfl
  · exact ⟨false, L.atLower he, rfl⟩
  · exact ⟨true, L.atUpper he, rfl⟩

private theorem Trace.at_original_end (cut : EndCuts) {p : Route} {k : Fin 3}
    {i : Fin (p.trisect (cut false).val (cut true).val k).segments} {u : ℝ}
    (L : Trace cut p k i u) (b : Bool) (hb : L.source.atEnd b) :
    ∃ c, (p.trisect (cut false).val (cut true).val k).AtEnd i u c ∧
      boundary k c = originalBoundary b :=
  Trace.at_boundary cut L (originalBoundary b) (by cases b <;> exact hb)

private theorem interval_contact (cut : EndCuts) (p : Route) {k l : Fin 3} (hne : k ≠ l) {w : ℝ}
    (hk : w ∈ Set.Icc (p.trisectionBounds (cut false).val (cut true).val k.castSucc)
      (p.trisectionBounds (cut false).val (cut true).val k.succ))
    (hl : w ∈ Set.Icc (p.trisectionBounds (cut false).val (cut true).val l.castSucc)
      (p.trisectionBounds (cut false).val (cut true).val l.succ)) :
    ∃ a, w = p.trisectionBounds (cut false).val (cut true).val a := by
  have hm := (p.strictMono_trisectionBounds
    (cut false).property.1 (cut true).property.1 (cut_small cut)).monotone
  rcases lt_or_gt_of_ne hne with hkl | hlk
  · exact ⟨k.succ, le_antisymm hk.2 ((hm (show k.succ ≤ l.castSucc from hkl)).trans hl.1)⟩
  · exact ⟨l.succ, le_antisymm hl.2 ((hm (show l.succ ≤ k.castSucc from hlk)).trans hk.1)⟩

private theorem fresh_ne_old {I : FixedRotationInput} (cut : CutTable I) (hI : Valid I)
    {D : PolygonalDrawing I.graph} (hD : D.IsEmbedding) {v : ℕ}
    (hv : v < I.graph.vertices.length) (i : Edge I.graph) (b : Bool) :
    place cut D (fresh I i b) ≠ place cut D v := fun he =>
  let ⟨c, hc, _⟩ := hD.vertex_contacts i _ _ (cutSample (cut i b) (D.route i) b).inside v
    (old_mem hI hv) (by simpa [hv, cutPoint, cutSample] using he)
  cutSample_not_end (cut i b) _ b c hc

private theorem place_injective {I : FixedRotationInput} (cut : CutTable I) (hI : Valid I)
    {D : PolygonalDrawing I.graph} (hD : D.IsEmbedding) :
    Set.InjOn (place cut D) {v | v ∈ (subdivisionGraph I).vertices} := fun u hu v hv he => by
  rcases name_cases hu with hu' | ⟨i, b, rfl⟩ <;> rcases name_cases hv with hv' | ⟨j, c, rfl⟩
  · exact hD.vertices_injective (old_mem hI hu') (old_mem hI hv') (by simpa [hu', hv'] using he)
  · exact (fresh_ne_old cut hI hD hu' j c he.symm).elim
  · exact (fresh_ne_old cut hI hD hv' i b he).elim
  · rcases sample_contact hI hD (cutSample (cut i b) (D.route i) b)
        (cutSample (cut j c) (D.route j) c)
        (by simpa [cutPoint, cutSample, Sample.value] using he) with
      ⟨rfl, hp⟩ | ⟨a, _, ha, _, _⟩
    · simpa using congrArg (node I i)
        (((D.route i).strictMono_trisectionBounds
          (cut i false).property.1 (cut i true).property.1 (cut_small _)).injective
          ((cutSample_position (cut i) _ b).symm.trans (hp.trans (cutSample_position (cut i) _ c))))
    · exact (cutSample_not_end (cut i b) _ b a ha).elim

private theorem vertex_contacts {I : FixedRotationInput} (cut : CutTable I) (hI : Valid I)
    {D : PolygonalDrawing I.graph} (hD : D.IsEmbedding)
    (e : Edge (subdivisionGraph I)) (i : Fin ((drawing cut hI D).route e).segments)
    (t : ℝ) (ht : t ∈ Set.Icc 0 1) (v : ℕ) (hv : v ∈ (subdivisionGraph I).vertices)
    (he : ((drawing cut hI D).route e).eval i t = (drawing cut hI D).vertex v) :
    ∃ b, ((drawing cut hI D).route e).AtEnd i t b ∧ Dart.vertex (e, b) = v := by
  obtain ⟨L⟩ := trace_exists (cut _) (D.route _) (subdivisionEdgeIndex I e).piece i t ht
  rcases name_cases hv with hold | ⟨j, b, rfl⟩
  · obtain ⟨b, hb, hn⟩ := hD.vertex_contacts _ _ _ L.source.inside v (old_mem hI hold)
      (L.value_eq.trans (by
        dsimp only [drawing] at he
        simpa [hold] using he))
    obtain ⟨c, hc, hcut⟩ := Trace.at_original_end _ L b hb
    exact ⟨c, hc, by simpa [dart_node, hcut] using hn⟩
  · rcases sample_contact hI hD L.source (cutSample (cut j b) (D.route j) b)
        (L.value_eq.trans (by
          dsimp only [drawing] at he
          simpa [cutPoint, cutSample, Sample.value] using he)) with
      ⟨rfl, hp⟩ | ⟨_, c, _, hc, _⟩
    · obtain ⟨c, hc, hp'⟩ :=
        Trace.at_boundary _ L (cutBoundary b) (hp.trans (cutSample_position ..))
      exact ⟨c, hc, by simp [dart_node, hp']⟩
    · exact (cutSample_not_end (cut j b) _ b c hc).elim

private theorem edge_contacts {I : FixedRotationInput} (cut : CutTable I) (hI : Valid I)
    {D : PolygonalDrawing I.graph} (hD : D.IsEmbedding)
    (e f : Edge (subdivisionGraph I)) (hef : e ≠ f)
    (i : Fin ((drawing cut hI D).route e).segments) (j : Fin ((drawing cut hI D).route f).segments)
    (s t : ℝ) (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (he : ((drawing cut hI D).route e).eval i s = ((drawing cut hI D).route f).eval j t) :
    ∃ b c, ((drawing cut hI D).route e).AtEnd i s b ∧ ((drawing cut hI D).route f).AtEnd j t c ∧
      Dart.vertex (e, b) = Dart.vertex (f, c) := by
  obtain ⟨L⟩ := trace_exists (cut _) (D.route _) (subdivisionEdgeIndex I e).piece i s hs
  obtain ⟨M⟩ := trace_exists (cut _) (D.route _) (subdivisionEdgeIndex I f).piece j t ht
  rcases sample_contact hI hD L.source M.source (L.value_eq.trans (he.trans M.value_eq.symm)) with
    ⟨hi, hp⟩ | ⟨b', c', hb, hc, hn⟩
  · obtain ⟨k, hk⟩ := interval_contact (cut _) (D.route _)
      (fun h => hef <| Fin.ext <| (subdivisionEdgeIndex_val I e).trans
        (by rw [hi, h, ← subdivisionEdgeIndex_val I f]))
      L.interval (by simpa only [hp, hi] using M.interval)
    obtain ⟨side, hb, hbe⟩ := Trace.at_boundary _ L k hk
    obtain ⟨other, hc, hcf⟩ := Trace.at_boundary _ M k (by rw [← hp, hk, hi])
    exact ⟨side, other, hb, hc, by rw [dart_node e, dart_node f, hbe, hcf, hi]⟩
  · obtain ⟨b₁, hb₁, hbe⟩ := Trace.at_original_end _ L b' hb
    obtain ⟨c₁, hc₁, hcf⟩ := Trace.at_original_end _ M c' hc
    exact ⟨b₁, c₁, hb₁, hc₁, by simp [dart_node, hbe, hcf, hn]⟩

private theorem drawing_route_end {I : FixedRotationInput} (cut : CutTable I) (hI : Valid I)
    (D : PolygonalDrawing I.graph) (d : Dart I.graph) :
    (drawing cut hI D).route (subdivisionDart I d).1 =
      let a := D.vertex d.vertex
      let b := a + (cut d.1 d.2).val • D.germ d
      if d.2 then Route.line b a else Route.line a b := by
  rcases d with ⟨i, b⟩
  have hc := (D.route i).endpoint_cutEnds (cut i false).val (cut i true).val b
  dsimp only [drawing]
  cases b <;> simp_all [subdivisionEdgeIndex_subdivisionDart, Route.trisect,
    Route.eval_near_end, ← D.endpoint_eq, Route.endpoint, PolygonalDrawing.germ]

private theorem drawing_isEmbedding {I : FixedRotationInput} (cut : CutTable I) (hI : Valid I)
    {D : PolygonalDrawing I.graph} (hD : D.IsEmbedding) : (drawing cut hI D).IsEmbedding :=
  ⟨place_injective cut hI hD, fun _ => (hD.simple _).trisect
    (cut _ false).property.1 (cut _ true).property.1 (cut_small _) _,
    vertex_contacts cut hI hD, edge_contacts cut hI hD⟩

private theorem drawing_leaf {I : FixedRotationInput} (cut : CutTable I) (hI : Valid I)
    (D : PolygonalDrawing I.graph) (d : Dart I.graph) :
    (drawing cut hI D).vertex (subdivisionDart I d).reverse.vertex =
      cutPoint cut D d.1 d.2 := by
  dsimp only [drawing]
  simp [(subdivisionDart_endpoints I d).2,
    show I.graph.vertices.length + d.index = fresh I d.1 d.2 by
      simp [fresh, Dart.index, Nat.add_assoc]]

/-- Cut each outgoing end at its own positive fraction of the first segment, below one half.
The subdivision is embedded, keeps all original vertex positions, and uses the literal
one-segment route between each original center and its cut point, in the stored orientation. -/
theorem exists_subdivision_embedding_at_endTimes {I : FixedRotationInput} (hI : Valid I)
    {D : PolygonalDrawing I.graph} (hD : D.IsEmbedding) (time : Dart I.graph → ℝ)
    (htime : ∀ d, time d ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ∃ E : PolygonalDrawing (subdivisionGraph I), E.IsEmbedding ∧
      (∀ v ∈ I.graph.vertices, E.vertex v = D.vertex v) ∧
      ∀ d : Dart I.graph,
        let a := D.vertex d.vertex
        let b := a + time d • D.germ d
        E.vertex (subdivisionDart I d).reverse.vertex = b ∧
          E.route (subdivisionDart I d).1 = if d.2 then Route.line b a else Route.line a b :=
  let cut : CutTable I := fun i b => ⟨time (i, b), htime (i, b)⟩
  ⟨drawing cut hI D, drawing_isEmbedding cut hI hD,
    fun _ hv => place_old cut D (List.mem_range.mp (hI.1 ▸ hv)), fun d =>
      ⟨(drawing_leaf cut hI D d).trans
          ((Route.eval_near_end ..).trans (congrArg (· + _) (D.endpoint_eq ..))),
        drawing_route_end cut hI D d⟩⟩

/-- For every sufficiently small positive radius, the original vertex disks are disjoint
and contain their respective subdivision end pieces. Middle pieces meet the closed
disks only at their own boundary ports. -/
theorem exists_subdivision_embedding_in_disjoint_disks {I : FixedRotationInput} (hI : Valid I)
    (D : PolygonalDrawing I.graph) (hD : D.IsEmbedding) :
    ∃ ε > (0 : ℝ), ∀ ρ ∈ Set.Ioo (0 : ℝ) ε,
      (∀ v ∈ I.graph.vertices, ∀ w ∈ I.graph.vertices, v ≠ w →
        Disjoint (Metric.closedBall (D.vertex v) ρ) (Metric.closedBall (D.vertex w) ρ)) ∧
      ∃ E : PolygonalDrawing (subdivisionGraph I), E.IsEmbedding ∧
        (∀ v ∈ I.graph.vertices, E.vertex v = D.vertex v) ∧
        (∀ d : Dart I.graph, E.direction (subdivisionDart I d) = D.direction d) ∧
        (∀ d : Dart I.graph, E.vertex (subdivisionDart I d).reverse.vertex = D.cutPort ρ d) ∧
        (∀ d : Dart I.graph, (E.route (subdivisionDart I d).1).support ⊆
          Metric.closedBall (D.vertex d.vertex) ρ) ∧
        ∀ e, (subdivisionEdgeIndex I e).piece = 1 → ∀ v ∈ I.graph.vertices, ∀ z,
          z ∈ (E.route e).support → z ∈ Metric.closedBall (D.vertex v) ρ →
          ∃ b : Bool, Dart.vertex ((subdivisionEdgeIndex I e).original, b) = v ∧
            z = D.cutPort ρ ((subdivisionEdgeIndex I e).original, b) :=
  let ⟨ε, hε, huniform⟩ := D.exists_uniform_restriction hD.vertex_contacts hD.vertices_injective
    (fun d => old_mem hI (endpoint_lt hI d.1 d.2)) hD.germ_ne_zero
  ⟨ε, hε, fun ρ hρ =>
    let ⟨hdisks, htime, _, hcontact⟩ := huniform ρ hρ
    let cut : CutTable I := fun i b => ⟨ρ / ‖D.germ (i, b)‖, (htime (i, b)).1,
      (htime (i, b)).2.trans (by norm_num)⟩
    ⟨hdisks, drawing cut hI D, drawing_isEmbedding cut hI hD,
      fun _ hv => place_old cut D (List.mem_range.mp (hI.1 ▸ hv)),
      fun ⟨i, b⟩ => by
        simp only [PolygonalDrawing.direction, PolygonalDrawing.germ, drawing_route_end]
        cases b <;> simp [subdivisionDart, Route.germ_line, Complex.real_smul,
          Complex.arg_ofReal_mul (cut i _).property.1],
      fun d => (drawing_leaf cut hI D d).trans (D.cutPort_eq_eval ρ d).symm,
      fun ⟨i, b⟩ => by
        cases b <;> simpa [drawing_route_end, PolygonalDrawing.cutPort, cut, Route.support_line,
          segment_symm] using
          D.cutPort_segment_subset_closedBall hρ.1.le (i, _) (hD.germ_ne_zero _),
      fun e he v hv z hz hball => by
        obtain ⟨k, u, hu, hval⟩ := (((D.route _).cutEnds _ _).mem_support_iff z).mp
          (by
            dsimp only [drawing] at hz
            simpa [he, Route.trisect] using hz)
        obtain ⟨b, _, hb, hport⟩ := hcontact _ v hv k u hu (hval ▸ hball)
        exact ⟨b, hb, hval.symm.trans hport⟩⟩⟩

/-- Subdivide the routes at their actual common-radius cut ports. Every sufficiently small
positive radius works, so two embeddings at the same vertex positions can use the same
circles. The end pieces are contained in their respective closed balls. -/
theorem exists_subdivision_embedding_at_cutPorts {I : FixedRotationInput} (hI : Valid I)
    (D : PolygonalDrawing I.graph) (hD : D.IsEmbedding) :
    ∃ ε > (0 : ℝ), ∀ ρ ∈ Set.Ioo (0 : ℝ) ε,
      ∃ E : PolygonalDrawing (subdivisionGraph I), E.IsEmbedding ∧
        (∀ v ∈ I.graph.vertices, E.vertex v = D.vertex v) ∧
        (∀ d : Dart I.graph, E.direction (subdivisionDart I d) = D.direction d) ∧
        (∀ d : Dart I.graph, E.vertex (subdivisionDart I d).reverse.vertex = D.cutPort ρ d) ∧
        ∀ d : Dart I.graph, (E.route (subdivisionDart I d).1).support ⊆
          Metric.closedBall (D.vertex d.vertex) ρ :=
  let ⟨ε, hε, h⟩ := exists_subdivision_embedding_in_disjoint_disks hI D hD
  ⟨ε, hε, fun ρ hρ =>
    let ⟨_, E, hE, hV, hdir, hport, hsupport, _⟩ := h ρ hρ
    ⟨E, hE, hV, hdir, hport, hsupport⟩⟩

/-- The subdivision end pieces can be confined to any common positive radius around
their original vertices, while preserving original positions and outgoing directions. -/
theorem exists_subdivision_embedding_in_balls {I : FixedRotationInput} (hI : Valid I)
    (D : PolygonalDrawing I.graph) (hD : D.IsEmbedding) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ E : PolygonalDrawing (subdivisionGraph I), E.IsEmbedding ∧
      (∀ v ∈ I.graph.vertices, E.vertex v = D.vertex v) ∧
      (∀ d : Dart I.graph, E.direction (subdivisionDart I d) = D.direction d) ∧
      ∀ d : Dart I.graph,
        (E.route (subdivisionDart I d).1).support ⊆ Metric.ball (D.vertex d.vertex) ρ :=
  let ⟨_, hε, h⟩ := exists_subdivision_embedding_at_cutPorts hI D hD
  let ⟨r, hpos, hlt⟩ := exists_between (lt_min hε hρ)
  let ⟨E, hE, hV, hdir, _, hsupport⟩ := h r ⟨hpos, hlt.trans_le (min_le_left _ _)⟩
  ⟨E, hE, hV, hdir, fun d => (hsupport d).trans
    (Metric.closedBall_subset_ball (hlt.trans_le (min_le_right _ _)))⟩

/-- An embedding of the original listed graph yields an embedding of its recognition
subdivision, with the original declared vertex positions retained. Two interior points
are chosen on each indexed route, and the three resulting pieces are used in order.
The outgoing directions at the selected first and last darts are preserved. -/
theorem exists_subdivision_embedding {I : FixedRotationInput} (hI : Valid I)
    (D : PolygonalDrawing I.graph) (hD : D.IsEmbedding) :
    ∃ E : PolygonalDrawing (subdivisionGraph I), E.IsEmbedding ∧
      (∀ v ∈ I.graph.vertices, E.vertex v = D.vertex v) ∧
        ∀ d : Dart I.graph, E.direction (subdivisionDart I d) = D.direction d := by
  obtain ⟨E, hE, hV, hdir, _⟩ := exists_subdivision_embedding_in_balls hI D hD zero_lt_one
  exact ⟨E, hE, hV, hdir⟩

end Cslib.Complexity.Graph.RotationRecognition
