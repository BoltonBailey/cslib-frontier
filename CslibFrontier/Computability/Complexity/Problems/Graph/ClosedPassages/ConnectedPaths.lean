/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ClosedPassages.ComponentOrder
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import CslibFrontier.Algorithms.Lean.MaxFlow.Menger
import CslibFrontier.Computability.Complexity.Problems.Graph.DartConnectivity

/-!
# A crossing-parity pairing from vertex connectivity

After deleting the common vertex, set-to-set Menger supplies two vertex-disjoint
paths joining one pair of opposite endpoints to the other. Their vertex sets give
the disjoint induced paths required by the four-edge crossing-parity identity.
When neither pairing alternates, that identity constrains the comparison obtained
by flipping the original order by crossing parity.

* `Cslib.Complexity.Graph.PolygonalDrawing.exists_crossingParity_rank_of_isVertexConnected`
  enumerates a vertex fiber in this corrected order.
-/

public section

open Cslib.ForMathlib.SimpleGraph (IsVertexConnected)

namespace Cslib.Complexity.Graph.ClosedPassages

open Cslib.Algorithms.Lean.MaxFlow

/-- Among four darts at one vertex of a 3-connected graph, with distinct opposite
ends away from the vertex, one of the pairings between the first two darts and the
last two has alternation iff its four-edge crossing parity is `true`. -/
private theorem exists_crossing_parity_pairing_of_isVertexConnected {G : Graph}
    {D : PolygonalDrawing G} {r : RotationSystem G}
    (hR : D.Realizes r) (hreg : D.HasRegularContacts)
    (hsimple : ∀ e, (D.route e).IsSimple)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hdeclared : ∀ e : Dart G, e.vertex ∈ G.vertices)
    (heven : D.EvenCrossings (fun _ => False))
    (hconn : IsVertexConnected G.induced 3)
    {v : ℕ} (ports : Fin 4 → Dart G) (hports : ∀ i, (ports i).vertex = v)
    (haway : ∀ i, (ports i).reverse.vertex ≠ v)
    (hdistinct : Function.Injective fun i => (ports i).reverse.vertex) :
    ∃ j k : Fin 4, (j = 2 ∧ k = 3 ∨ j = 3 ∧ k = 2) ∧
      (r.Alternates (ports 0) (ports j) (ports 1) (ports k) ↔
        (∑ f ∈ {(ports 1).1, (ports k).1}, ∑ e ∈ {(ports 0).1, (ports j).1},
          (D.route e).intersectionParity (D.route f)) = true) := by
  classical
  let removed : Finset {u // u ∈ G.vertices} := {⟨v, hports 0 ▸ hdeclared (ports 0)⟩}
  let away := (↑removed : Set {u // u ∈ G.vertices})ᶜ
  let H := G.induced.induce away
  let point (i : Fin 4) : away :=
    ⟨⟨(ports i).reverse.vertex, hdeclared (ports i).reverse⟩,
      fun h => haway i (congrArg Subtype.val (Finset.mem_singleton.mp h))⟩
  let forget : H →g G.toSimpleGraph := ⟨fun u => u.val.val, fun h => h⟩
  have hforget : Function.Injective forget := Subtype.val_injective.comp Subtype.val_injective
  have hpoint : Function.Injective point := fun _ _ eq => hdistinct (congrArg forget eq)
  have hdart : Function.Injective ports := fun _ _ eq =>
    hdistinct (congrArg (fun d : Dart G => d.reverse.vertex) eq)
  obtain ⟨_, _, hpair, p, q, _, _, hpq⟩ :=
    exists_two_disjoint_walk_induce_compl_of_isVertexConnected
      (G := G.induced) (Z := removed)
      (a := point 0) (b := point 1) (c := point 2) (d := point 3)
      (by simpa only [removed, Finset.card_singleton] using hconn)
      (hpoint.ne (by decide)) (hpoint.ne (by decide))
  have avoids {s t : away} (w : H.Walk s t) :
      v ∉ ({z | z ∈ (w.map forget).support} : Set ℕ) := fun hv => by
    obtain ⟨u, _, heq⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map forget w ▸ hv)
    exact u.property (Finset.mem_singleton.mpr (Subtype.ext heq))
  have fromPaths {j k : Fin 4} (hj : (0 : Fin 4) ≠ j) (hk : (1 : Fin 4) ≠ k)
      (p : H.Walk (point 0) (point j)) (q : H.Walk (point 1) (point k))
      (hpq : p.support.Disjoint q.support) :
      r.Alternates (ports 0) (ports j) (ports 1) (ports k) ↔
        (∑ f ∈ {(ports 1).1, (ports k).1}, ∑ e ∈ {(ports 0).1, (ports j).1},
          (D.route e).intersectionParity (D.route f)) = true := by
    let P := p.map forget
    let Q := q.map forget
    let S : Set ℕ := {z | z ∈ P.support}
    let T : Set ℕ := {z | z ∈ Q.support}
    have hST : Disjoint S T := Set.disjoint_left.mpr <| List.disjoint_left.mp <| by
      simpa only [P, Q, SimpleGraph.Walk.support_map] using List.disjoint_map hforget hpq
    exact iff_of_eq <| decide_eq_true_eq.symm.trans <| congrArg (· = true) <|
      decide_alternates_eq_sum_crossings_of_disjoint_induced_paths
        (S := S) (T := T) hR hreg hsimple hvertices hdeclared heven
        (avoids p) (avoids q) hST (hports 0) (hports j) (hports 1) (hports k)
        (hdart.ne hj) (hdart.ne hk)
        P.start_mem_support P.end_mem_support Q.start_mem_support Q.end_mem_support
        ⟨P.induce S (fun _ hz => hz)⟩ ⟨Q.induce T (fun _ hz => hz)⟩
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨2, 3, .inl ⟨rfl, rfl⟩, fromPaths (by decide) (by decide) p q hpq⟩
  · exact ⟨3, 2, .inr ⟨rfl, rfl⟩, fromPaths (by decide) (by decide) p q hpq⟩

end Cslib.Complexity.Graph.ClosedPassages

namespace Cslib.Complexity.Graph.PolygonalDrawing

open Cslib.Polygonal

variable {G : Graph} (D : PolygonalDrawing G)

/-- At a dart chosen as the start of a linear order, normalize the crossing bit
of two darts by adding their crossing bits with the starting dart. The diagonal
and comparisons with the starting dart have zero correction. -/
@[expose] noncomputable def anchoredCrossingParity (o a b : Dart G) : Bool :=
  if a = b ∨ a = o ∨ b = o then false
  else (D.route a.1).intersectionParity (D.route b.1) +
    (D.route o.1).intersectionParity (D.route a.1) +
    (D.route o.1).intersectionParity (D.route b.1)

private theorem anchoredCrossingParity_symm (o a b : Dart G) :
    D.anchoredCrossingParity o a b = D.anchoredCrossingParity o b a := by
  rw [anchoredCrossingParity, anchoredCrossingParity,
    Route.intersectionParity_symm (D.route a.1) (D.route b.1)]
  exact if_congr (by rw [eq_comm (a := a) (b := b), or_comm (a := a = o) (b := b = o)])
    rfl (by ac_rfl)

private theorem anchoredCrossingParity_eq_of_increasing {r : RotationSystem G}
    (hR : D.Realizes r) (hreg : D.HasRegularContacts)
    (hsimple : ∀ e, (D.route e).IsSimple)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hdeclared : ∀ e : Dart G, e.vertex ∈ G.vertices)
    (heven : D.EvenCrossings (fun _ => False))
    (hconn : IsVertexConnected G.induced 3)
    {v : ℕ}
    (hopposite : Function.Injective fun d : {d : Dart G // d.vertex = v} =>
      d.val.reverse.vertex)
    (o a b c : {d : Dart G // d.vertex = v})
    (hoa : r.rotationDistance o.val o.val < r.rotationDistance o.val a.val)
    (hab : r.rotationDistance o.val a.val < r.rotationDistance o.val b.val)
    (hbc : r.rotationDistance o.val b.val < r.rotationDistance o.val c.val) :
    D.anchoredCrossingParity o.val a.val b.val = D.anchoredCrossingParity o.val a.val c.val ∨
      D.anchoredCrossingParity o.val b.val c.val =
        D.anchoredCrossingParity o.val a.val c.val := by
  let rank (d : {d : Dart G // d.vertex = v}) := r.rotationDistance o.val d.val
  change rank o < rank a at hoa
  change rank a < rank b at hab
  change rank b < rank c at hbc
  have hnear (d : {d : Dart G // d.vertex = v}) : o.val.vertex = d.val.vertex :=
    o.property.trans d.property.symm
  have ne_of_lt {d e : {d : Dart G // d.vertex = v}} (h : rank d < rank e) : d.val ≠ e.val :=
    fun heq => h.ne (congrArg (r.rotationDistance o.val) heq)
  have ha_b := ne_of_lt hab
  have ha_c := ne_of_lt (hab.trans hbc)
  have hb_c := ne_of_lt hbc
  have ho_a := ne_of_lt hoa
  have ho_b := ne_of_lt (hoa.trans hab)
  have ho_c := ne_of_lt (hoa.trans (hab.trans hbc))
  have hindex := Dart.edge_injective_on_vertex (v := v) fun d _ => hreg.reverse_vertex_ne d
  let ports : Fin 4 → {d : Dart G // d.vertex = v} := ![o, b, a, c]
  have hports : Function.Injective ports := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ports, mt (congrArg Subtype.val) ho_a, mt (congrArg Subtype.val) ho_b,
        mt (congrArg Subtype.val) ho_c, mt (congrArg Subtype.val) ha_b,
        mt (congrArg Subtype.val) ha_c, mt (congrArg Subtype.val) hb_c, ne_comm]
  obtain ⟨j, k, hpair, hparity⟩ :=
    ClosedPassages.exists_crossing_parity_pairing_of_isVertexConnected
      hR hreg hsimple hvertices hdeclared heven hconn (fun i => (ports i).val)
      (fun i => (ports i).property)
      (fun i h => hreg.reverse_vertex_ne (ports i).val (h.trans (ports i).property.symm))
      (hopposite.comp hports)
  have hidx_ne {i j : Fin 4} (h : i ≠ j) : (ports i).val.1 ≠ (ports j).val.1 :=
    (hindex.comp hports).ne h
  have hnorm {d e : Dart G} (hne : d ≠ e) (hd : d ≠ o.val) (he : e ≠ o.val) :
      D.anchoredCrossingParity o.val d e =
        (D.route d.1).intersectionParity (D.route e.1) +
        (D.route o.val.1).intersectionParity (D.route d.1) +
        (D.route o.val.1).intersectionParity (D.route e.1) := by
    simp [anchoredCrossingParity, hne, hd, he]
  have interval (d e f : {d : Dart G // d.vertex = v})
      (hde : d.val ≠ e.val) (hef : e.val ≠ f.val) (hdf : d.val ≠ f.val) :
      e.val ∈ r.rotationInterval d.val f.val ↔
        (rank d < rank e ∧ rank e < rank f) ∨
        (rank e < rank f ∧ rank f < rank d) ∨ (rank f < rank d ∧ rank d < rank e) :=
    r.mem_rotationInterval_iff_ranks o.val d.val e.val f.val
      (hnear d) (hnear e) (hnear f) hde hef hdf
  have crossing_eq {x a b c d : Bool} (h : (b + a) + (d + c) = false) :
      a + x + b = c + x + d :=
    (by decide : ∀ x a b c d : Bool, (b + a) + (d + c) = false → a + x + b = c + x + d)
      x a b c d h
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hna : ¬r.Alternates o.val a.val b.val c.val := fun halt => by
      have ho : o.val ∉ r.rotationInterval b.val c.val := by
        rw [interval b o c ho_b.symm ho_c hb_c]
        omega
      have ha : a.val ∉ r.rotationInterval b.val c.val := by
        rw [interval b a c ha_b.symm ha_c hb_c]
        omega
      exact ho (halt.2.2.2.2.2.2.2.2.2.mpr ha)
    have hzero : (∑ f ∈ {b.val.1, c.val.1}, ∑ e ∈ {o.val.1, a.val.1},
        (D.route e).intersectionParity (D.route f)) = false :=
      Bool.eq_false_iff.mpr (mt hparity.mpr hna)
    rw [Finset.sum_pair (show b.val.1 ≠ c.val.1 from hidx_ne (by decide : (1 : Fin 4) ≠ 3)),
      Finset.sum_pair (show o.val.1 ≠ a.val.1 from hidx_ne (by decide : (0 : Fin 4) ≠ 2)),
      Finset.sum_pair (show o.val.1 ≠ a.val.1 from hidx_ne (by decide : (0 : Fin 4) ≠ 2))] at hzero
    refine Or.inl ?_
    rw [hnorm ha_b ho_a.symm ho_b.symm, hnorm ha_c ho_a.symm ho_c.symm]
    exact crossing_eq hzero
  · have hna : ¬r.Alternates o.val c.val b.val a.val := fun halt =>
      (halt.2.2.2.2.2.2.2.2.2.mp
        ((interval b o a ho_b.symm ho_a ha_b.symm).mpr (.inr (.inl ⟨hoa, hab⟩))))
        ((interval b c a hb_c ha_c.symm ha_b.symm).mpr (.inr (.inr ⟨hab, hbc⟩)))
    have hzero : (∑ f ∈ {b.val.1, a.val.1}, ∑ e ∈ {o.val.1, c.val.1},
        (D.route e).intersectionParity (D.route f)) = false :=
      Bool.eq_false_iff.mpr (mt hparity.mpr hna)
    rw [Finset.sum_pair (show b.val.1 ≠ a.val.1 from hidx_ne (by decide : (1 : Fin 4) ≠ 2)),
      Finset.sum_pair (show o.val.1 ≠ c.val.1 from hidx_ne (by decide : (0 : Fin 4) ≠ 3)),
      Finset.sum_pair (show o.val.1 ≠ c.val.1 from hidx_ne (by decide : (0 : Fin 4) ≠ 3)),
      Route.intersectionParity_symm (D.route c.val.1) (D.route b.val.1),
      Route.intersectionParity_symm (D.route c.val.1) (D.route a.val.1)] at hzero
    refine Or.inr ?_
    rw [hnorm hb_c ho_b.symm ho_c.symm, hnorm ha_c ho_a.symm ho_c.symm]
    convert crossing_eq
      (x := (D.route o.val.1).intersectionParity (D.route c.val.1)) hzero using 1 <;> ac_rfl

/-- In a regular independently even drawing of a 3-connected graph, a vertex
whose incident darts have distinct opposite ends admits a strict total order
obtained by flipping the first-hit rank comparison by its anchored crossing
parity. The zero correction at the starting dart leaves that dart first. -/
private theorem isStrictTotalOrder_crossingParity_of_isVertexConnected {r : RotationSystem G}
    (hR : D.Realizes r) (hreg : D.HasRegularContacts)
    (hsimple : ∀ e, (D.route e).IsSimple)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hdeclared : ∀ e : Dart G, e.vertex ∈ G.vertices)
    (heven : D.EvenCrossings (fun _ => False))
    (hconn : IsVertexConnected G.induced 3)
    {v : ℕ}
    (hopposite : Function.Injective fun d : {d : Dart G // d.vertex = v} =>
      d.val.reverse.vertex)
    (o : {d : Dart G // d.vertex = v}) :
    IsStrictTotalOrder {d : Dart G // d.vertex = v} (fun a b =>
      decide (r.rotationDistance o.val a.val < r.rotationDistance o.val b.val) +
        D.anchoredCrossingParity o.val a.val b.val = true) := by
  let rank (d : {d : Dart G // d.vertex = v}) := r.rotationDistance o.val d.val
  let parity (a b : {d : Dart G // d.vertex = v}) := D.anchoredCrossingParity o.val a.val b.val
  let before (a b : {d : Dart G // d.vertex = v}) := decide (rank a < rank b) + parity a b = true
  change IsStrictTotalOrder _ before
  have hrank : Function.Injective rank := fun a b h =>
    Subtype.ext ((r.rotationDistance_eq_iff_eq o.val a.val b.val
      (o.property.trans a.property.symm) (o.property.trans b.property.symm)).mp h)
  have anchor_le (a : {d : Dart G // d.vertex = v}) : rank o ≤ rank a := by
    change r.rotationDistance o.val o.val ≤ rank a
    rw [r.rotationDistance_self]
    exact Nat.zero_le _
  have hirrefl (a : {d : Dart G // d.vertex = v}) : ¬before a a := by
    simp [before, parity, anchoredCrossingParity, Bool.add_eq_xor]
  have pair {a b : {d : Dart G // d.vertex = v}} (hab : rank a < rank b) :
      (before a b ↔ parity a b = false) ∧ (before b a ↔ parity a b = true) := by
    have hsym : parity b a = parity a b := D.anchoredCrossingParity_symm o.val b.val a.val
    cases hp : parity a b <;>
      simp [before, hab, not_lt_of_ge hab.le, hsym, hp, Bool.add_eq_xor]
  have opposite {a b : {d : Dart G // d.vertex = v}} (hne : a ≠ b) :
      before a b ↔ ¬before b a := by
    rcases lt_or_gt_of_ne (hrank.ne hne) with h | h <;>
      rw [(pair h).1, (pair h).2]
    · cases parity a b <;> decide
    · cases parity b a <;> decide
  have no_into_anchor (d : {d : Dart G // d.vertex = v}) : ¬before d o := by
    simp [before, parity, anchoredCrossingParity, not_lt_of_ge (anchor_le d), Bool.add_eq_xor]
  have sorted {a b c : {d : Dart G // d.vertex = v}}
      (hoa : rank o < rank a) (hab : rank a < rank b) (hbc : rank b < rank c) :
      ¬ (before a b ∧ before b c ∧ before c a) ∧
        ¬ (before a c ∧ before c b ∧ before b a) := by
    have hp := D.anchoredCrossingParity_eq_of_increasing hR hreg hsimple hvertices hdeclared
      heven hconn hopposite o a b c hoa hab hbc
    rw [(pair hab).1, (pair hab).2, (pair hbc).1, (pair hbc).2,
      (pair (hab.trans hbc)).1, (pair (hab.trans hbc)).2]
    grind
  refine { irrefl := hirrefl, trichotomous := ?_, trans := ?_ }
  · intro a b hab hba
    by_contra hne
    exact hab ((opposite hne).mpr hba)
  · intro a b c hab hbc
    by_contra hac
    have hnab : a ≠ b := fun h => hirrefl b (h ▸ hab)
    have hnbc : b ≠ c := fun h => hirrefl c (h ▸ hbc)
    have hnac : a ≠ c := fun h => ((opposite hnab).mp hab) (h.symm ▸ hbc)
    have hca : before c a := (opposite hnac.symm).mpr hac
    have hpos {d : {d : Dart G // d.vertex = v}} (hne : o ≠ d) : rank o < rank d :=
      lt_of_le_of_ne (anchor_le d) (hrank.ne hne)
    have ha : rank o < rank a := hpos fun h => no_into_anchor c (h.symm ▸ hca)
    have hb : rank o < rank b := hpos fun h => no_into_anchor a (h.symm ▸ hab)
    have hc : rank o < rank c := hpos fun h => no_into_anchor b (h.symm ▸ hbc)
    rcases lt_or_gt_of_ne (hrank.ne hnab) with hab' | hba'
    · rcases lt_or_gt_of_ne (hrank.ne hnbc) with hbc' | hcb'
      · exact (sorted ha hab' hbc').1 ⟨hab, hbc, hca⟩
      · rcases lt_or_gt_of_ne (hrank.ne hnac) with hac' | hca'
        · exact (sorted ha hac' hcb').2 ⟨hab, hbc, hca⟩
        · exact (sorted hc hca' hab').1 ⟨hca, hab, hbc⟩
    · rcases lt_or_gt_of_ne (hrank.ne hnac) with hac' | hca'
      · exact (sorted hb hba' hac').2 ⟨hbc, hca, hab⟩
      · rcases lt_or_gt_of_ne (hrank.ne hnbc) with hbc' | hcb'
        · exact (sorted hb hbc' hca').1 ⟨hbc, hca, hab⟩
        · exact (sorted hc hcb' hba').2 ⟨hca, hab, hbc⟩

/-- In a regular independently even drawing of a 3-connected graph, the
incident darts with distinct opposite ends away from their common vertex can be
enumerated by the first-hit comparison flipped by anchored crossing parity. -/
theorem exists_crossingParity_rank_of_isVertexConnected {r : RotationSystem G}
    (hR : D.Realizes r) (hreg : D.HasRegularContacts)
    (hsimple : ∀ e, (D.route e).IsSimple)
    (hvertices : Set.InjOn D.vertex {w | w ∈ G.vertices})
    (hdeclared : ∀ e : Dart G, e.vertex ∈ G.vertices)
    (heven : D.EvenCrossings (fun _ => False))
    (hconn : IsVertexConnected G.induced 3)
    {v : ℕ}
    (hopposite : Function.Injective fun d : {d : Dart G // d.vertex = v} =>
      d.val.reverse.vertex)
    (o : {d : Dart G // d.vertex = v}) :
    ∃ rank : {d : Dart G // d.vertex = v} ≃ Fin (Fintype.card {d : Dart G // d.vertex = v}),
      ∀ a b, rank a < rank b ↔
        decide (r.rotationDistance o.val a.val < r.rotationDistance o.val b.val) +
          D.anchoredCrossingParity o.val a.val b.val = true := by
  let before (a b : {d : Dart G // d.vertex = v}) :=
    decide (r.rotationDistance o.val a.val < r.rotationDistance o.val b.val) +
      D.anchoredCrossingParity o.val a.val b.val = true
  let : IsStrictTotalOrder _ before :=
    D.isStrictTotalOrder_crossingParity_of_isVertexConnected hR hreg hsimple hvertices
      hdeclared heven hconn hopposite o
  let order : LinearOrder {d : Dart G // d.vertex = v} :=
    @linearOrderOfSTO _ before inferInstance inferInstance
  let increasing := @Fintype.orderIsoFinOfCardEq _ order inferInstance _ rfl
  let rank := @OrderIso.symm _ _ inferInstance order.toLE increasing
  exact ⟨rank.toEquiv, fun a b =>
    @OrderIso.lt_iff_lt _ _ order.toPreorder inferInstance rank a b⟩

end Cslib.Complexity.Graph.PolygonalDrawing
