/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.PolygonalDrawing.IntersectionParity
public import CslibFrontier.Foundations.Geometry.Polygonal.SimplifyCrossings

/-!
# Simple routes following a graph path

The concatenated edge routes of a path with distinct vertices have regular self-contacts.
Their self-crossings miss the declared points and all edge routes that the path omits.
This supplies a simple replacement that preserves contacts and parity on retained routes,
as needed for a separator marker in [issue #3091](https://github.com/cslib-community/cslib-frontier/issues/3091).
-/

public section

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Cslib.Polygonal

/-- Each segment of a concatenated dart trail retains the unordered endpoints of a
distinct original segment on a traversed edge. -/
theorem exists_dartSequenceRoute_segment_embedding {G : Graph} (D : PolygonalDrawing G)
    {n : ℕ} (path : Fin (n + 1) → Dart G)
    (hstep : ∀ i : Fin n, (path i.castSucc).reverse.vertex = (path i.succ).vertex)
    (hedges : Function.Injective fun i => (path i).1) :
    let p := D.dartSequenceRoute path
    ∃ label : Fin p.segments ↪ D.SegmentIndex,
      (∀ k, ∃ i, (label k).1 = (path i).1) ∧
      ∀ k, (p.point k.castSucc = D.segmentStart (label k) ∧
          p.point k.succ = D.segmentFinish (label k)) ∨
        (p.point k.castSucc = D.segmentFinish (label k) ∧
          p.point k.succ = D.segmentStart (label k)) := by
  intro p
  obtain ⟨e, he⟩ := D.exists_dartSequenceRoute_segment_equiv path hstep
  let originals : ((i : Fin (n + 1)) × Fin (D.route (path i).1).segments) ↪ D.SegmentIndex :=
    Function.Embedding.sigmaMap ⟨fun i => (path i).1, hedges⟩ (fun _ => Function.Embedding.refl _)
  let label : Fin p.segments ↪ D.SegmentIndex := e.symm.toEmbedding.trans originals
  have hends (k : Fin p.segments) :
      (p.point k.castSucc = D.segmentStart (label k) ∧
        p.point k.succ = D.segmentFinish (label k)) ∨
      (p.point k.castSucc = D.segmentFinish (label k) ∧
        p.point k.succ = D.segmentStart (label k)) := by
    obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
    have hidx : label (e ⟨i, j⟩) = ⟨(path i).1, j⟩ := by
      change originals (e.symm (e ⟨i, j⟩)) = _
      rw [e.symm_apply_apply]
      rfl
    rw [hidx]
    have ha := he i j 0
    have hb := he i j 1
    by_cases ht : (path i).2 = true
    · right
      simp only [ht, ↓reduceIte, sub_zero, sub_self, Route.eval, AffineMap.lineMap_apply_zero,
        AffineMap.lineMap_apply_one] at ha hb
      exact ⟨ha, hb⟩
    · left
      simp only [ht, Bool.false_eq_true, ↓reduceIte, Route.eval, AffineMap.lineMap_apply_zero,
        AffineMap.lineMap_apply_one] at ha hb
      exact ⟨ha, hb⟩
  exact ⟨label, fun k => ⟨(e.symm k).1, rfl⟩, hends⟩

/-- Replace the concatenation along a path by a simple route with the same endpoints and
outgoing rays. It preserves contacts at declared points and against every retained route.
The retained set consists of indexed edges outside the path. -/
theorem HasRegularContacts.exists_dartSequenceRoute_replacement {G : Graph}
    {D : PolygonalDrawing G} (hD : D.HasRegularContacts) {n : ℕ}
    (path : Fin (n + 1) → Dart G) (hedges : Function.Injective fun i => (path i).1)
    (site : Fin (n + 1 + 1) → ℕ) (hsite : Function.Injective site)
    (hfrom : ∀ i, (path i).vertex = site i.castSucc)
    (hto : ∀ i, (path i).reverse.vertex = site i.succ)
    (keep : Finset (Fin G.edges.length)) (hkeep : ∀ i, (path i).1 ∉ keep) :
    let p := D.dartSequenceRoute path
    let K := D.vertex '' {v | v ∈ G.vertices} ∪ ⋃ e : keep, (D.route e.val).support
    ∃ q : Route, q.IsSimple ∧ q.HasRegularSelfContacts ∧ q.start = p.start ∧ q.finish = p.finish ∧
      (∀ b : Bool, ∃ c : ℝ, 0 < c ∧ q.germ b = c • p.germ b) ∧
      Route.PreservesContactsOn p q K := by
  intro p K
  have hstep (i : Fin n) : (path i.castSucc).reverse.vertex = (path i.succ).vertex :=
    (hto i.castSucc).trans ((congrArg site (Fin.ext rfl)).trans (hfrom i.succ).symm)
  obtain ⟨label, hlabel, hends⟩ := D.exists_dartSequenceRoute_segment_embedding path hstep hedges
  have hline (k : Fin p.segments) : (label k).1 ∉ keep := by
    obtain ⟨i, hi⟩ := hlabel k
    rw [hi]
    exact hkeep i
  have hopen (i : Fin p.segments) : openSegment ℝ (p.point i.castSucc) (p.point i.succ) =
      openSegment ℝ (D.segmentStart (label i)) (D.segmentFinish (label i)) := by
    rcases hends i with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb, openSegment_symm]
  have hspan (i : Fin p.segments) : affineSpan ℝ ({p.point i.castSucc, p.point i.succ} : Set ℂ) =
      affineSpan ℝ ({D.segmentStart (label i), D.segmentFinish (label i)} : Set ℂ) := by
    rcases hends i with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb, Set.pair_comm]
  have hpoint (k j : Fin p.segments) :
      p.point k.castSucc ∉ openSegment ℝ (p.point j.castSucc) (p.point j.succ) ∧
        p.point k.succ ∉ openSegment ℝ (p.point j.castSucc) (p.point j.succ) := by
    rw [hopen j]
    rcases hends k with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
      exact hD.endpoints_avoid_interiors (label k) (label j)
    · rw [ha, hb]
      exact (hD.endpoints_avoid_interiors (label k) (label j)).symm
  have hreg : p.HasRegularSelfContacts := by
    refine ⟨hD.dartSequenceRoute_points_injective path hedges site hsite hfrom hto, ?_, ?_, ?_⟩
    · intro a j
      refine Fin.lastCases ?_ (fun k => (hpoint k j).1) a
      simpa only [Fin.succ_last] using (hpoint (Fin.last p.bends) j).2
    · intro i j hij z hi hj
      rw [hopen] at hi hj
      rw [hspan, hspan]
      exact hD.lines_ne_at_intersections _ _ (label.injective.ne hij) z hi hj
    · intro i j k hij hki hkj z hi hj
      rw [hopen] at hi hj ⊢
      exact hD.notMem_third_openSegment (label.injective.ne hij)
        (label.injective.ne hki) (label.injective.ne hkj) hi hj
  have hK : IsClosed K := by
    change IsClosed (D.vertex '' {v | v ∈ G.vertices} ∪ ⋃ e : keep, (D.route e.val).support)
    apply ((List.finite_toSet G.vertices).image D.vertex).isClosed.union
    exact isClosed_iUnion_of_finite fun e => (D.route e.val).isClosed_support
  apply hreg.exists_simple_replacement hK
  apply Set.disjoint_left.mpr
  rintro z ⟨i, j, hij, hi, hj⟩ hz
  rw [hopen] at hi hj
  rcases hz with ⟨v, hv, rfl⟩ | hz
  · exact D.vertex_notMem_openSegment_of_vertex_contacts v
      (fun f k t ht => hD.vertex_contacts f k t ht v hv) (label i) hi
  · obtain ⟨a, haz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨k, hkz⟩ := Set.mem_iUnion.mp haz
    let l : D.SegmentIndex := ⟨a.val, k⟩
    have distinct (t : Fin p.segments) : l ≠ label t := fun h =>
      hline t (congrArg Sigma.fst h ▸ a.property)
    have hthird : z ∈ openSegment ℝ (D.segmentStart l) (D.segmentFinish l) := by
      apply mem_openSegment_of_ne_left_right _ _ hkz
      · intro he
        change D.segmentStart l = z at he
        exact (hD.endpoints_avoid_interiors l (label i)).1 (he.symm ▸ hi)
      · intro he
        change D.segmentFinish l = z at he
        exact (hD.endpoints_avoid_interiors l (label i)).2 (he.symm ▸ hi)
    exact hD.notMem_third_openSegment (label.injective.ne hij)
      (distinct i) (distinct j) hi hj hthird

end Cslib.Complexity.Graph.PolygonalDrawing
