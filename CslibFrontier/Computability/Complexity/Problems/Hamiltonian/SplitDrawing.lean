/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Undirected
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Routes
import CslibFrontier.Computability.Complexity.Problems.Graph.Ports
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.UnitRefinement
import CslibFrontier.Foundations.Geometry.Orthogonal.Neighborhood
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import CslibFrontier.Foundations.Data.List.Counting
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-!
# Orthogonal routes for the Hamiltonian vertex split

In a positive integer dilation, an incidence with only one edge on its side
can use the first two unit steps of that edge for its two gadget connectors.
If both ends of the edge are used, the steps at opposite ends are separated.
The split drawing has the ordinary vertex labels and stored edge order of
`Graph.split` and uses at most five times each side of the original rectangle.
-/

public section

namespace Cslib.Complexity.Graph

open Orthogonal OrthogonalDrawing

private structure Slice (r : Route) where
  first : ℕ
  last : ℕ
  nontrivial : first < last
  inBounds : last < r.length

namespace Slice

variable {r : Route}

/-- The consecutive listed points from the first index through the last index. -/
private def points (s : Slice r) : Route :=
  (r.drop s.first).take (s.last - s.first + 1)

private theorem length (s : Slice r) : s.points.length = s.last - s.first + 1 := by
  grind [points, s.inBounds, s.nontrivial]

private theorem getElem (s : Slice r) {i : ℕ} (hi : i < s.points.length) :
    s.points[i] = r.getD (s.first + i) (0, 0) := by
  rw [List.getD_eq_getElem _ _ (by grind [s.length, s.inBounds, s.nontrivial])]
  simp [points]

private theorem getLast?_eq (s : Slice r) :
    s.points.getLast? = some (r.getD s.last (0, 0)) := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by grind [s.length]), s.getElem]
  grind [s.length, s.nontrivial]

private theorem head?_eq (s : Slice r) :
    s.points.head? = some (r.getD s.first (0, 0)) := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by grind [s.length]), s.getElem,
    Nat.add_zero]

private theorem mem_iff (s : Slice r) {p : Point} :
    p ∈ s.points ↔ ∃ j, s.first ≤ j ∧ j ≤ s.last ∧ r.getD j (0, 0) = p := by
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨i, hi, hp⟩ => ⟨s.first + i, by grind [s.length, s.nontrivial],
      by grind [s.length, s.nontrivial], s.getElem hi ▸ hp⟩,
    fun ⟨j, hlo, hhi, hp⟩ => ⟨j - s.first, by grind [s.length], by grind [s.getElem]⟩⟩

private theorem consecutivePairs_iff (s : Slice r) {a b : Point} :
    (a, b) ∈ s.points.consecutivePairs ↔ ∃ j, s.first ≤ j ∧ j < s.last ∧
      r.getD j (0, 0) = a ∧ r.getD (j + 1) (0, 0) = b := by
  rw [List.mem_consecutivePairs_iff_exists_getElem]
  exact ⟨fun ⟨i, hi, ha, hb⟩ => ⟨s.first + i, by grind [s.length, s.nontrivial, s.getElem]⟩,
    fun ⟨j, hlo, hhi, ha, hb⟩ => ⟨j - s.first, by grind [s.length],
      by grind [s.getElem], by grind [s.getElem]⟩⟩

private theorem pairs_subset (s : Slice r) {e : Point × Point}
    (he : e ∈ s.points.consecutivePairs) :
    e ∈ r.consecutivePairs := by
  obtain ⟨i, _, h, h1, h2⟩ := s.consecutivePairs_iff.mp he
  exact List.mem_consecutivePairs_iff_exists_getElem.mpr ⟨i, by grind [s.inBounds],
    (List.getD_eq_getElem r (0, 0) (by grind [s.inBounds])).symm.trans h1,
    (List.getD_eq_getElem r (0, 0) (by grind [s.inBounds])).symm.trans h2⟩

private theorem points_sublist (s : Slice r) : s.points.Sublist r :=
  (List.take_sublist _ _).trans (List.drop_sublist _ _)

private theorem support_subset (s : Slice r) : support s.points ⊆ support r :=
  fun _ h => h.imp (fun ⟨q, hq, hr⟩ => ⟨q, s.points_sublist.subset hq, hr⟩)
    (fun ⟨e, he, hp⟩ => ⟨e, s.pairs_subset he, hp⟩)

private theorem eq_of_getD_eq (hn : r.Nodup) {i j : ℕ} (hi : i < r.length) (hj : j < r.length)
    (h : r.getD i (0, 0) = r.getD j (0, 0)) : i = j :=
  hn.getElem_inj_iff.mp (List.getD_eq_getElem _ _ hi ▸ List.getD_eq_getElem _ _ hj ▸ h)

/-- Ordered intervals of a simple unit path can meet only at their common boundary. -/
private theorem contact (s t : Slice r) (horder : s.last ≤ t.first) (hn : r.Nodup)
    (hu : ∀ e ∈ r.consecutivePairs, Orthogonal.length e.1 e.2 = 1)
    {p : ℝ × ℝ} (hp : p ∈ support s.points) (hq : p ∈ support t.points) :
    s.last = t.first ∧ p = realPoint (r.getD s.last (0, 0)) := by
  have hseg : ∀ e ∈ s.points.consecutivePairs, ∀ f ∈ t.points.consecutivePairs,
      e ≠ f ∧ e ≠ (f.2, f.1) := by
    rintro ⟨a, b⟩ he ⟨c, d⟩ hf
    obtain ⟨i, _, hsi, h1, _⟩ := s.consecutivePairs_iff.mp he
    obtain ⟨j, hj, htj, h2, h3⟩ := t.consecutivePairs_iff.mp hf
    exact ⟨fun h => absurd (eq_of_getD_eq hn (hsi.trans s.inBounds) (htj.trans t.inBounds)
        (h1.trans ((congrArg Prod.fst h).trans h2.symm))) (by omega),
      fun h => absurd (eq_of_getD_eq hn (hsi.trans s.inBounds) (by grind [t.inBounds])
        (h1.trans ((congrArg Prod.fst h).trans h3.symm))) (by omega)⟩
  obtain ⟨x, hx, hy, rfl⟩ := contact_unit_routes (fun _ he => hu _ (s.pairs_subset he))
    (fun _ he => hu _ (t.pairs_subset he)) hseg hp hq
  obtain ⟨i, _, hi, he⟩ := s.mem_iff.mp hx
  obtain ⟨j, hj, hj', hf⟩ := t.mem_iff.mp hy
  have := eq_of_getD_eq hn (hi.trans_lt s.inBounds) (hj'.trans_lt t.inBounds) (he.trans hf.symm)
  exact ⟨by omega, by grind⟩

end Slice

private abbrev Declared (G : Graph) := {v : ℕ // v ∈ G.vertices}

private structure SplitFrame (G : Graph) where
  drawing : OrthogonalDrawing
  planar : G.IsPlanarOrthogonalDrawing drawing
  unit : ∀ (e : Fin G.edges.length) (p : Point × Point),
    p ∈ (drawing.routes.getD e.val []).consecutivePairs → Orthogonal.length p.1 p.2 = 1
  room : ∀ e : Fin G.edges.length, 6 ≤ (drawing.routes.getD e.val []).length
  loneSide : ∀ v : Declared G, ∃ side, ∃! e : Fin G.edges.length,
    G.edgeEndpoint e.val side = v.val

namespace SplitFrame

variable {G : Graph}

private def path (f : SplitFrame G) (e : Fin G.edges.length) : Route :=
  sourceRoute G f.drawing e.val

private theorem length_path (f : SplitFrame G) (e : Fin G.edges.length) : 6 ≤ (f.path e).length :=
  length_sourceRoute _ _ _ ▸ f.room e

private theorem path_nodup (f : SplitFrame G) (e : Fin G.edges.length) : (f.path e).Nodup :=
  (sourceRoute_regular f.planar e.isLt).2.1

private theorem path_unit (f : SplitFrame G) (e : Fin G.edges.length)
    {p : Point × Point} (hp : p ∈ (f.path e).consecutivePairs) :
    Orthogonal.length p.1 p.2 = 1 := by
  unfold path sourceRoute at hp
  split at hp
  · exact f.unit e p hp
  · simp only [consecutivePairs_reverse, List.mem_map, List.mem_reverse] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact (by simpa [wireLength, List.consecutivePairs] using wireLength_reverse [q.1, q.2] :
      Orthogonal.length q.2 q.1 = Orthogonal.length q.1 q.2).trans (f.unit e q hq)

private def vertexAt (f : SplitFrame G) (e : Fin G.edges.length) (side : Bool) : Declared G :=
  ⟨G.edgeEndpoint e.val side, G.edgeEndpoint_mem f.planar.endpointsDeclared e.isLt side⟩

private noncomputable def chosenSide (f : SplitFrame G) (v : Declared G) : Bool :=
  Classical.choose (f.loneSide v)

private noncomputable def chosenEdge (f : SplitFrame G) (v : Declared G) : Fin G.edges.length :=
  Classical.choose (Classical.choose_spec (f.loneSide v))

private theorem chosenEdge_spec (f : SplitFrame G) (v : Declared G) :
    G.edgeEndpoint (f.chosenEdge v).val (f.chosenSide v) = v.val ∧
      ∀ e : Fin G.edges.length,
        G.edgeEndpoint e.val (f.chosenSide v) = v.val → e = f.chosenEdge v :=
  Classical.choose_spec (Classical.choose_spec (f.loneSide v))

private theorem vertexAt_chosen (f : SplitFrame G) (v : Declared G) :
    f.vertexAt (f.chosenEdge v) (f.chosenSide v) = v :=
  Subtype.ext (f.chosenEdge_spec v).1

private def farIndex (f : SplitFrame G) (e : Fin G.edges.length) : ℕ := (f.path e).length - 1

private theorem farIndex_bound (f : SplitFrame G) (e : Fin G.edges.length) :
    f.farIndex e < (f.path e).length := by
  grind [farIndex, f.length_path e]

private theorem farIndex_ge (f : SplitFrame G) (e : Fin G.edges.length) : 5 ≤ f.farIndex e := by
  grind [farIndex, f.length_path e]

private theorem path_end (f : SplitFrame G) (e : Fin G.edges.length) (side : Bool) :
    (f.path e).getD (if side then 0 else f.farIndex e) (0, 0) =
      G.drawingPosition f.drawing (f.vertexAt e side).val := by
  obtain ⟨hs, hf⟩ := sourceRoute_endpoints f.planar e.isLt
  cases side
  · exact (congrArg (Option.getD · (0, 0))
      (List.getLast?_eq_getElem?.symm.trans hf)).trans Option.getD_some
  · exact (congrArg (Option.getD · (0, 0))
      (List.head?_eq_getElem?.symm.trans hs)).trans Option.getD_some

/-- Both kinds of chosen incidence visit the split vertices in decreasing part order. -/
private noncomputable def positionIndex (f : SplitFrame G) (v : Declared G) (part : ℕ) : ℕ :=
  if f.chosenSide v then 2 - part else f.farIndex (f.chosenEdge v) - part

private noncomputable def point (f : SplitFrame G) (v : Declared G) (part : ℕ) : Point :=
  (f.path (f.chosenEdge v)).getD (f.positionIndex v part) (0, 0)

private theorem point_center (f : SplitFrame G) (v : Declared G) :
    f.point v (if f.chosenSide v then 2 else 0) = G.drawingPosition f.drawing v.val := by
  have h := f.vertexAt_chosen v ▸ f.path_end (f.chosenEdge v) (f.chosenSide v)
  cases hv : f.chosenSide v <;> simpa [point, positionIndex, hv] using h

private noncomputable def gadgetSlice (f : SplitFrame G) (v : Declared G) (part : Bool) :
    Slice (f.path (f.chosenEdge v)) where
  first := f.positionIndex v (part.toNat + 1)
  last := f.positionIndex v part.toNat
  nontrivial := by
    have := f.farIndex_ge (f.chosenEdge v)
    cases part <;> unfold positionIndex <;> split <;> simp only [Bool.toNat_false,
      Bool.toNat_true] <;> omega
  inBounds := by
    have := f.farIndex_bound (f.chosenEdge v)
    have := f.length_path (f.chosenEdge v)
    unfold positionIndex
    split <;> omega

private noncomputable def clipDepth (f : SplitFrame G) (e : Fin G.edges.length) (side : Bool) : ℕ :=
  if f.chosenSide (f.vertexAt e side) = side then 2 else 0

private noncomputable def arcSlice (f : SplitFrame G) (e : Fin G.edges.length) :
    Slice (f.path e) where
  first := f.clipDepth e true
  last := f.farIndex e - f.clipDepth e false
  nontrivial := by
    have := f.farIndex_ge e
    unfold clipDepth
    split <;> split <;> omega
  inBounds := by
    have := f.farIndex_bound e
    omega

private theorem path_support (f : SplitFrame G) (e : Fin G.edges.length) :
    support (f.path e) = support (f.drawing.routes.getD e.val []) :=
  support_sourceRoute _ _ _

private theorem pointAt_mem (f : SplitFrame G) (e : Fin G.edges.length)
    {j : ℕ} (hj : j < (f.path e).length) :
    (f.path e).getD j (0, 0) ∈ f.path e :=
  List.getD_eq_getElem _ _ hj ▸ List.getElem_mem hj

private theorem pointAt_support (f : SplitFrame G) (e : Fin G.edges.length)
    {j : ℕ} (hj : j < (f.path e).length) :
    realPoint ((f.path e).getD j (0, 0)) ∈ support (f.drawing.routes.getD e.val []) :=
  f.path_support e ▸ Or.inl ⟨_, f.pointAt_mem e hj, rfl⟩

private theorem path_point_eq (f : SplitFrame G) (e : Fin G.edges.length)
    {i j : ℕ} (hi : i ≤ f.farIndex e) (hj : j ≤ f.farIndex e)
    (h : (f.path e).getD i (0, 0) = (f.path e).getD j (0, 0)) : i = j :=
  Slice.eq_of_getD_eq (f.path_nodup e) (hi.trans_lt (f.farIndex_bound e))
    (hj.trans_lt (f.farIndex_bound e)) h

private theorem path_center (f : SplitFrame G) (e : Fin G.edges.length)
    {i : ℕ} (hi : i ≤ f.farIndex e) (v : Declared G)
    (h : (f.path e).getD i (0, 0) = G.drawingPosition f.drawing v.val) :
    (v = f.vertexAt e true ∧ i = 0) ∨ (v = f.vertexAt e false ∧ i = f.farIndex e) := by
  rcases f.planar.avoidsVertices e.val e.isLt v.val v.property
      (h ▸ f.pointAt_support e (hi.trans_lt (f.farIndex_bound e))) with hv | hv
  · obtain rfl : v = f.vertexAt e false :=
      Subtype.ext (by simp [vertexAt, edgeEndpoint, hv, e.isLt])
    exact Or.inr ⟨rfl, f.path_point_eq e hi le_rfl (h.trans (f.path_end e false).symm)⟩
  · obtain rfl : v = f.vertexAt e true := Subtype.ext (by simp [vertexAt, edgeEndpoint, hv, e.isLt])
    exact Or.inl ⟨rfl, f.path_point_eq e hi (Nat.zero_le _) (h.trans (f.path_end e true).symm)⟩

private theorem positionIndex_le (f : SplitFrame G) (v : Declared G) {part : ℕ}
    (hpart : part ≤ 2) : f.positionIndex v part ≤ f.farIndex (f.chosenEdge v) := by
  grind [positionIndex, f.farIndex_ge (f.chosenEdge v)]

private theorem point_on_path (f : SplitFrame G) (e : Fin G.edges.length)
    (v : Declared G) {part i : ℕ} (hpart : part ≤ 2) (hi : i ≤ f.farIndex e)
    (he : (f.path e).getD i (0, 0) = f.point v part) :
    ∃ side : Bool, v = f.vertexAt e side ∧ (if side then i ≤ 2 else f.farIndex e - 2 ≤ i) ∧
      ((part = (if f.chosenSide v then 2 else 0) ∧ i = if side then 0 else f.farIndex e) ∨
        (f.chosenSide v = side ∧ f.chosenEdge v = e ∧ i = f.positionIndex v part)) := by
  by_cases hc : part = if f.chosenSide v then 2 else 0
  · rcases f.path_center e hi v (he.trans (hc ▸ f.point_center v)) with ⟨hv, rfl⟩ | ⟨hv, rfl⟩
    · exact ⟨true, hv, Nat.zero_le 2, Or.inl ⟨hc, rfl⟩⟩
    · exact ⟨false, hv, Nat.sub_le .., Or.inl ⟨hc, rfl⟩⟩
  · dsimp only [point] at he
    have hint : 0 < f.positionIndex v part ∧
        f.positionIndex v part < f.farIndex (f.chosenEdge v) := by
      grind [positionIndex, f.farIndex_ge (f.chosenEdge v)]
    obtain rfl : f.chosenEdge v = e := by_contra fun hne => by
      obtain ⟨w, hw, _, _, h⟩ := f.planar.contacts _ (f.chosenEdge v).isLt e.val e.isLt
        (fun h => hne (Fin.ext h)) _ (f.pointAt_support _ (hint.2.le.trans_lt (f.farIndex_bound _)))
        (he.symm ▸ f.pointAt_support e (hi.trans_lt (f.farIndex_bound e)))
      rcases f.path_center _ hint.2.le ⟨w, hw⟩ (realPoint_injective h) with ⟨_, h⟩ | ⟨_, h⟩ <;>
        omega
    have hIndex := f.path_point_eq _ hint.2.le hi he.symm
    exact ⟨f.chosenSide v, (f.vertexAt_chosen v).symm, by grind [positionIndex],
      Or.inr ⟨rfl, rfl, hIndex.symm⟩⟩

end SplitFrame

private structure SplitPoint (G : Graph) where
  vertex : Declared G
  part : Fin 3

private inductive SplitArc (G : Graph)
  | gadget (v : Declared G) (part : Bool)
  | original (e : Fin G.edges.length)

namespace SplitArc

variable {G : Graph}

private noncomputable def owner (f : SplitFrame G) : SplitArc G → Fin G.edges.length
  | .gadget v _ => f.chosenEdge v
  | .original e => e

private noncomputable def span (f : SplitFrame G) (a : SplitArc G) : Slice (f.path (a.owner f)) :=
  match a with
  | .gadget v part => f.gadgetSlice v part
  | .original e => f.arcSlice e

private def endpoint (f : SplitFrame G) : SplitArc G → Bool → SplitPoint G
  | .gadget v part, b => ⟨v, ⟨part.toNat + b.toNat, by decide +revert⟩⟩
  | .original e, b => ⟨f.vertexAt e b, if b then 0 else 2⟩

private theorem path_end (f : SplitFrame G) (a : SplitArc G) (b : Bool) :
    (f.path (a.owner f)).getD (if b then (a.span f).first else (a.span f).last) (0, 0) =
      f.point (a.endpoint f b).vertex (a.endpoint f b).part.val := by
  rcases a with ⟨v, part⟩ | e
  · cases b <;> rfl
  · by_cases h : f.chosenSide (f.vertexAt e b) = b
    · have he : f.chosenEdge (f.vertexAt e b) = e :=
        ((f.chosenEdge_spec _).2 e (congrArg (G.edgeEndpoint e.val) h)).symm
      cases b <;> simp [owner, span, endpoint, SplitFrame.arcSlice, SplitFrame.clipDepth,
        SplitFrame.point, SplitFrame.positionIndex, h, he]
    · have hc := f.point_center (f.vertexAt e b)
      have hEnd := f.path_end e b
      cases hs : f.chosenSide (f.vertexAt e b) <;> cases b <;>
        simp_all [owner, span, endpoint, SplitFrame.arcSlice, SplitFrame.clipDepth]

private theorem ordered (f : SplitFrame G) {a b : SplitArc G}
    (hne : a ≠ b) (hown : a.owner f = b.owner f) :
    (a.span f).last ≤ (b.span f).first ∨ (b.span f).last ≤ (a.span f).first := by
  have hFar := f.farIndex_ge (a.owner f)
  rcases a with ⟨v, p⟩ | e <;> rcases b with ⟨w, q⟩ | e' <;> dsimp only [owner] at hown hFar
  · have := f.vertexAt_chosen v
    have := f.vertexAt_chosen w
    cases p <;> cases q <;> cases h1 : f.chosenSide v <;> cases h2 : f.chosenSide w <;>
      grind [span, SplitFrame.gadgetSlice, SplitFrame.positionIndex]
  · subst hown
    have := f.vertexAt_chosen v
    cases p <;> cases h1 : f.chosenSide v <;>
      grind [span, SplitFrame.gadgetSlice, SplitFrame.arcSlice, SplitFrame.positionIndex,
        SplitFrame.clipDepth]
  · subst hown
    have := f.vertexAt_chosen w
    cases q <;> cases h2 : f.chosenSide w <;>
      grind [span, SplitFrame.gadgetSlice, SplitFrame.arcSlice, SplitFrame.positionIndex,
        SplitFrame.clipDepth]
  · exact (hne (congrArg SplitArc.original hown)).elim

private theorem vertex_contact (f : SplitFrame G) (a : SplitArc G) (u : SplitPoint G)
    (h : realPoint (f.point u.vertex u.part.val) ∈ support (a.span f).points) :
    ∃ side, u = a.endpoint f side := by
  obtain ⟨i, hlo, hhi, hp⟩ := (a.span f).mem_iff.mp ((mem_iff_realPoint_mem_support
    (fun _ he => f.path_unit (a.owner f) ((a.span f).pairs_subset he)) _).mpr h)
  rcases u with ⟨v, part⟩
  have hpart_lt := part.isLt
  rcases a with ⟨w, p⟩ | e
  · have hfar := f.farIndex_ge (f.chosenEdge w)
    have hlast : i ≤ f.farIndex (f.chosenEdge w) :=
      hhi.trans (f.positionIndex_le w (by cases p <;> decide))
    obtain ⟨side, hv, hnear, _⟩ := f.point_on_path (f.chosenEdge w) v (by omega) hlast hp
    obtain rfl : v = w := by
      have hw := f.vertexAt_chosen w
      cases p <;> cases hs : f.chosenSide w <;> cases side <;>
        grind [span, SplitFrame.gadgetSlice, SplitFrame.positionIndex]
    have hi := f.path_point_eq (f.chosenEdge v) hlast (f.positionIndex_le v (by omega)) hp
    have hpart : part.val = p.toNat ∨ part.val = p.toNat + 1 := by
      cases p <;> cases hs : f.chosenSide v <;>
        grind [span, SplitFrame.gadgetSlice, SplitFrame.positionIndex]
    exact hpart.elim (fun h => ⟨false, congrArg (SplitPoint.mk v) (Fin.ext h)⟩)
      (fun h => ⟨true, congrArg (SplitPoint.mk v) (Fin.ext h)⟩)
  · have hfar := f.farIndex_ge e
    obtain ⟨side, rfl, _, hcase⟩ := f.point_on_path e v (by omega) (hhi.trans (Nat.sub_le ..)) hp
    have hpart : part.val = if side then 0 else 2 := by
      cases hs : f.chosenSide (f.vertexAt e side) <;> cases side <;>
        grind [span, SplitFrame.arcSlice, SplitFrame.clipDepth, SplitFrame.positionIndex]
    exact ⟨side, by cases side <;> exact congrArg (SplitPoint.mk _) (Fin.ext hpart)⟩

private theorem common_vertex (f : SplitFrame G) (a b : SplitArc G) (hne : a ≠ b)
    {p : ℝ × ℝ} (hp : p ∈ support (a.span f).points) (hq : p ∈ support (b.span f).points) :
    ∃ u : SplitPoint G, (∃ side, u = a.endpoint f side) ∧ (∃ side, u = b.endpoint f side) ∧
      p = realPoint (f.point u.vertex u.part.val) := by
  suffices h : ∃ u : SplitPoint G, p = realPoint (f.point u.vertex u.part.val) by
    obtain ⟨u, rfl⟩ := h
    exact ⟨u, a.vertex_contact f u hp, b.vertex_contact f u hq, rfl⟩
  by_cases hown : a.owner f = b.owner f
  · have meet {x y : SplitArc G} (ho : x.owner f = y.owner f)
        (hx : p ∈ support (x.span f).points) (hy : p ∈ support (y.span f).points)
        (hle : (x.span f).last ≤ (y.span f).first) :
        ∃ u : SplitPoint G, p = realPoint (f.point u.vertex u.part.val) := by
      let t : Slice (f.path (x.owner f)) := ⟨(y.span f).first, (y.span f).last,
        (y.span f).nontrivial, by simpa only [ho] using (y.span f).inBounds⟩
      have ht : t.points = (y.span f).points := by simp [t, Slice.points, ho]
      exact ⟨x.endpoint f false, ((x.span f).contact t hle (f.path_nodup _) (fun _ => f.path_unit _)
        hx (by rwa [ht])).2.trans (congrArg realPoint (x.path_end f false))⟩
    exact (ordered f hne hown).elim (meet hown hp hq) (meet hown.symm hq hp)
  · obtain ⟨v, hv, _, _, he⟩ := f.planar.contacts _ (a.owner f).isLt _ (b.owner f).isLt
      (fun h => hown (Fin.ext h)) p (f.path_support _ ▸ (a.span f).support_subset hp)
      (f.path_support _ ▸ (b.span f).support_subset hq)
    exact ⟨⟨⟨v, hv⟩, if f.chosenSide ⟨v, hv⟩ then 2 else 0⟩, he.trans (congrArg realPoint (by
      cases hs : f.chosenSide ⟨v, hv⟩ <;> simpa [hs] using (f.point_center ⟨v, hv⟩).symm))⟩

private theorem endpoint_ne (f : SplitFrame G) (a : SplitArc G) :
    a.endpoint f false ≠ a.endpoint f true := fun h => by
  have := congrArg (fun u : SplitPoint G => u.part.val) h
  cases a <;> simp [endpoint] at this

private theorem point_injective (f : SplitFrame G) :
    Function.Injective (fun u : SplitPoint G => f.point u.vertex u.part.val) := by
  rintro ⟨u, p⟩ ⟨v, q⟩ h
  have hfar := f.farIndex_ge (f.chosenEdge u)
  obtain ⟨side, hv, hnear, _⟩ := f.point_on_path (f.chosenEdge u) v (by omega)
    (f.positionIndex_le u (by omega)) h
  have hside : side = f.chosenSide u := by
    cases side <;> cases hs : f.chosenSide u <;> grind [SplitFrame.positionIndex]
  obtain rfl : v = u := hv.trans (hside ▸ f.vertexAt_chosen u)
  have hidx := f.path_point_eq (f.chosenEdge v) (f.positionIndex_le v (by omega))
    (f.positionIndex_le v (by omega)) h
  exact congrArg (SplitPoint.mk v) (Fin.ext (by
    cases f.chosenSide v <;> grind [SplitFrame.positionIndex]))

end SplitArc

private def splitPoints (G : Graph) : List (SplitPoint G) :=
  G.vertices.attach.flatMap fun v => [⟨v, 0⟩, ⟨v, 1⟩, ⟨v, 2⟩]

private def splitArcs (G : Graph) : List (SplitArc G) :=
  (G.vertices.attach.flatMap fun v => [.gadget v false, .gadget v true]) ++
    (List.finRange G.edges.length).map .original

private def splitLabel {G : Graph} (p : SplitPoint G) : ℕ :=
  G.splitVertex p.vertex.val p.part.val

private theorem splitLabel_injective (G : Graph) :
    Function.Injective (splitLabel (G := G)) := by
  rintro ⟨v, p⟩ ⟨w, q⟩ h
  obtain ⟨hv, hp⟩ := (splitVertex_eq_splitVertex_iff_of_mem w.property).1 h
  exact congr (congrArg SplitPoint.mk (Subtype.ext hv)) (Fin.ext hp)

private theorem map_splitPoints (G : Graph) :
    (splitPoints G).map splitLabel = G.split.vertices := by
  simp only [splitPoints, Graph.split, List.map_flatMap]
  conv_rhs => rw [← List.attach_map_subtype_val (l := G.vertices), List.flatMap_map]
  rfl

private def arcLabels {G : Graph} (f : SplitFrame G) (a : SplitArc G) : ℕ × ℕ :=
  (splitLabel (a.endpoint f false), splitLabel (a.endpoint f true))

private theorem map_splitArcs {G : Graph} (f : SplitFrame G) :
    (splitArcs G).map (arcLabels f) = G.split.edges := by
  simp only [splitArcs, List.map_append, List.map_flatMap, List.map_map]
  congr 1
  · conv_rhs => rw [← List.attach_map_subtype_val (l := G.vertices), List.flatMap_map]
    rfl
  · conv_rhs => rw [← List.map_get_finRange (l := G.edges), List.map_map]
    exact List.map_congr_left fun e _ => by
      simp [arcLabels, splitLabel, SplitArc.endpoint, SplitFrame.vertexAt, edgeEndpoint]

private theorem splitPoints_nodup {G : Graph} (h : G.vertices.Nodup) : (splitPoints G).Nodup :=
  List.pairwise_flatMap.mpr ⟨fun _ _ => by simp [SplitPoint.mk.injEq],
    h.attach.imp fun hvw a ha b hb he => by grind⟩

private theorem splitArcs_nodup {G : Graph} (h : G.vertices.Nodup) : (splitArcs G).Nodup :=
  List.nodup_append.mpr ⟨List.pairwise_flatMap.mpr ⟨fun _ _ => by simp,
      h.attach.imp fun hvw a ha b hb he => by grind⟩,
    (List.nodup_finRange _).map (fun _ _ h => SplitArc.original.inj h),
    fun a ha b hb h => by grind⟩

private theorem mem_splitPoints {G : Graph} (p : SplitPoint G) : p ∈ splitPoints G := by
  obtain ⟨v, part⟩ := p
  refine List.mem_flatMap.mpr ⟨v, List.mem_attach _ _, ?_⟩
  fin_cases part <;> simp

private noncomputable def splitDrawing {G : Graph} (f : SplitFrame G) : OrthogonalDrawing :=
  ⟨(splitPoints G).map fun u => f.point u.vertex u.part.val,
    (splitArcs G).map fun a => (a.span f).points⟩

private theorem splitDrawing_position {G : Graph} (f : SplitFrame G) (u : SplitPoint G) :
    G.split.drawingPosition (splitDrawing f) (splitLabel u) = f.point u.vertex u.part.val := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (mem_splitPoints u)
  have hn := (splitPoints_nodup f.planar.labelsNodup).map (fun _ _ h => splitLabel_injective G h)
  have hmap :
      ((splitPoints G).map splitLabel)[i]'(by simpa using hi) = splitLabel (splitPoints G)[i] :=
    List.getElem_map ..
  rw [drawingPosition, ← map_splitPoints G, ← hmap, hn.idxOf_getElem i (by simpa using hi),
    List.getD_eq_getElem _ _ (by simpa [splitDrawing] using hi)]
  simp [splitDrawing]

private theorem splitDrawing_planar {G : Graph} (f : SplitFrame G) :
    G.split.IsPlanarOrthogonalDrawing (splitDrawing f) := by
  have arcCount : (splitArcs G).length = G.split.edges.length :=
    (List.length_map ..).symm.trans (congrArg List.length (map_splitArcs f))
  have vertices := splitPoints_nodup f.planar.labelsNodup
  let a (i : ℕ) (hi : i < G.split.edges.length) := (splitArcs G)[i]'(arcCount ▸ hi)
  have readLabel (i : ℕ) (hi : i < G.split.edges.length) :
      G.split.edges[i] = arcLabels f (a i hi) := by
    simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (arcCount ▸ hi), a] using
      (congrArg (fun l : List (ℕ × ℕ) => l[i]?) (map_splitArcs f)).symm
  have readRoute (i : ℕ) (hi : i < G.split.edges.length) :
      (splitDrawing f).routes.getD i [] = ((a i hi).span f).points := by
    rw [List.getD_eq_getElem _ _ (by simpa [splitDrawing, arcCount] using hi)]
    simp only [splitDrawing, List.getElem_map, a]
  have declared (u : SplitPoint G) : splitLabel u ∈ G.split.vertices :=
    map_splitPoints G ▸ List.mem_map_of_mem (mem_splitPoints u)
  refine ⟨by simpa [splitDrawing] using ((List.length_map ..).symm.trans
      (congrArg List.length (map_splitPoints G))),
    by simpa [splitDrawing] using arcCount,
    map_splitPoints G ▸ vertices.map (fun _ _ h => splitLabel_injective G h),
    vertices.map (fun _ _ h => SplitArc.point_injective f h),
    fun _ he => match List.mem_map.mp (map_splitArcs f ▸ he) with
      | ⟨_, _, h⟩ => h ▸ ⟨declared _, declared _⟩,
    fun _ he => match List.mem_map.mp (map_splitArcs f ▸ he) with
      | ⟨ar, _, h⟩ => h ▸ fun eq => ar.endpoint_ne f (splitLabel_injective G eq),
    fun i hi => by
      rw [readLabel i hi, readRoute i hi]
      exact Or.inr ⟨(((a i hi).span f).head?_eq.trans
          (congrArg some ((a i hi).path_end f true))).trans
          (congrArg some (splitDrawing_position f _).symm),
        (((a i hi).span f).getLast?_eq.trans (congrArg some ((a i hi).path_end f false))).trans
          (congrArg some (splitDrawing_position f _).symm)⟩,
    fun i hi p hp => axisAligned_of_length_eq_one
      (f.path_unit ((a i hi).owner f) (((a i hi).span f).pairs_subset (readRoute i hi ▸ hp))),
    fun i hi => readRoute i hi ▸ isSimple_of_unit_nodup
      ((f.path_nodup _).sublist ((a i hi).span f).points_sublist)
      (fun _ he => f.path_unit _ (((a i hi).span f).pairs_subset he)),
    fun i hi v hv hp => by
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp (map_splitPoints G ▸ hv)
      obtain ⟨b, rfl⟩ :=
        (a i hi).vertex_contact f u (splitDrawing_position f u ▸ readRoute i hi ▸ hp)
      cases b <;> simp [readLabel i hi, arcLabels],
    fun i hi j hj hne p hp hq => by
      obtain ⟨u, ⟨b, hb⟩, ⟨c, hc⟩, he⟩ := (a i hi).common_vertex f (a j hj)
        (fun h => hne ((splitArcs_nodup f.planar.labelsNodup).getElem_inj_iff.mp h))
        (readRoute i hi ▸ hp) (readRoute j hj ▸ hq)
      exact ⟨splitLabel u, declared u, by cases b <;> simp [readLabel i hi, arcLabels, hb],
        by cases c <;> simp [readLabel j hj, arcLabels, hc],
        he.trans (congrArg realPoint (splitDrawing_position f u).symm)⟩⟩

private theorem splitDrawing_fits {G : Graph} (f : SplitFrame G) {w h : ℕ}
    (hf : drawingFits f.drawing w h) : drawingFits (splitDrawing f) w h := by
  have pathBounds (e : Fin G.edges.length) {p : Point} (hp : p ∈ f.path e) :
      0 ≤ p.1 ∧ p.1 ≤ w ∧ 0 ≤ p.2 ∧ p.2 ≤ h := by
    have hidx : e.val < f.drawing.routes.length := e.isLt.trans_eq f.planar.edgeCount.symm
    have hroute : f.drawing.routes.getD e.val [] ∈ f.drawing.routes :=
      (List.getD_eq_getElem _ _ hidx).symm ▸ List.getElem_mem hidx
    unfold SplitFrame.path sourceRoute at hp
    split at hp <;> exact hf.2 _ hroute p (by simpa using hp)
  exact ⟨fun _ hp => match List.mem_map.mp hp with
      | ⟨u, _, h⟩ => h ▸ pathBounds _ (f.pointAt_mem _
          ((f.positionIndex_le u.vertex (by omega)).trans_lt (f.farIndex_bound _))),
    fun _ hr _ hp => match List.mem_map.mp hr with
      | ⟨a, _, h⟩ => pathBounds _ ((a.span f).points_sublist.subset (h ▸ hp))⟩

/-- An orthogonal drawing survives the Hamiltonian vertex split within five times its width
and height when every vertex has a unique incoming or a unique outgoing edge occurrence.
At each vertex put both gadget connectors on that unique incidence, using the two unit
steps nearest the vertex in the dilated drawing. -/
theorem IsPlanarOrthogonalDrawing.exists_split {G : Graph} {d : OrthogonalDrawing}
    (hd : G.IsPlanarOrthogonalDrawing d) {w h : ℕ} (hf : drawingFits d w h)
    (hside : ∀ v ∈ G.vertices,
      G.edges.countP (fun e => e.1 == v) = 1 ∨ G.edges.countP (fun e => e.2 == v) = 1) :
    ∃ D, G.split.IsPlanarOrthogonalDrawing D ∧ drawingFits D (5 * w) (5 * h) := by
  have choose (v : Declared G) (b : Bool)
      (hc : G.edges.countP (fun e => (if b then e.2 else e.1) == v.val) = 1) :
      ∃! e : Fin G.edges.length, G.edgeEndpoint e.val b = v.val := by
    obtain ⟨e, he, hunique⟩ := List.existsUnique_fin_of_countP_eq_one hc
    exact ⟨e, by simpa [edgeEndpoint] using he,
      fun i hi => hunique i (by simpa [edgeEndpoint] using hi)⟩
  let f : SplitFrame G :=
    ⟨d.unitRefinement 5, hd.unitRefinement (by decide),
      fun e _ hp => hd.unitRefinement_unit (by decide : 5 ≠ 0) e.isLt hp,
      fun e => hd.unitRefinement_length 5 e.isLt,
      fun v => (hside v.val v.property).elim (fun h => ⟨false, choose v false h⟩)
        (fun h => ⟨true, choose v true h⟩)⟩
  exact ⟨splitDrawing f, splitDrawing_planar f, splitDrawing_fits f
    (hd.unitRefinement_fits (by decide : 5 ≠ 0) hf)⟩

-- The lone outgoing and lone incoming incidences may be opposite ends of the same edge.
private example :
    let G : Graph := ⟨[10, 20], [(10, 20)]⟩
    ∃ D, G.split.IsPlanarOrthogonalDrawing D ∧ drawingFits D 5 0 := by
  let G : Graph := ⟨[10, 20], [(10, 20)]⟩
  let d : OrthogonalDrawing := ⟨[(0, 0), (1, 0)], [[(0, 0), (1, 0)]]⟩
  have index (i : ℕ) (hi : i < G.edges.length) : i = 0 := Nat.lt_one_iff.mp hi
  have hu : ∀ e ∈ ([(0, 0), (1, 0)] : Route).consecutivePairs,
      Orthogonal.length e.1 e.2 = 1 := by decide +kernel
  have hG : G.IsPlanarOrthogonalDrawing d :=
    ⟨rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      fun i hi => match i, index i hi with | 0, rfl => Or.inl ⟨rfl, rfl⟩,
      fun i hi e he => match i, index i hi, he with
        | 0, rfl, he => axisAligned_of_length_eq_one (hu e he),
      fun i hi => match i, index i hi with
        | 0, rfl => isSimple_of_unit_nodup (by decide +kernel) hu,
      fun i hi _ hv _ => match i, index i hi with | 0, rfl => by simpa [G] using hv,
      fun i hi j hj hne => (hne ((index i hi).trans (index j hj).symm)).elim⟩
  exact hG.exists_split (w := 1) (h := 0) ⟨by decide +kernel, by decide +kernel⟩ (by decide +kernel)

end Cslib.Complexity.Graph
