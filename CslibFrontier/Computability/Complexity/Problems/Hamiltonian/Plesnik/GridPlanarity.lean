/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridBounds
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Degree
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridArcs
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridClauseContacts
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridReturnContacts
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridTransferContacts
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.Range
import Mathlib.Data.List.GetD

/-!
# Planarity fields for the Plesník grid drawing

The concrete route families rule out singleton routes. Exact endpoint lookups and
nonzero outdegrees reduce planarity to pairwise route contacts. The route classification
then proves that distinct edge routes can meet only at their shared endpoints.

## Main results

* `directedGraph_loopless`: every numbered arc joins distinct vertices.
* `gridDrawing_existsUnique_hostReturn`: exactly one edge occurrence uses the closing route.
* `gridDrawing_existsUnique_relayToStations`: the lower transfer also occurs exactly once
  when the formula has a clause.
* `gridDrawing_existsUnique_clauseBridge`: each inter-clause bridge occurs exactly once.
* `gridDrawing_existsUnique_clauseTurn`: the turn to the first relay occurs exactly once
  when the formula has a clause.
* `directedGraph_edges_nodup`: the compiler emits no repeated ordered arc.
* `gridDrawing_planar`: the selected routes form a planar orthogonal drawing.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal
open Graph.OrthogonalDrawing (sourceRoute sourceRoute_length_ge_two sourceRoute_regular
  support_sourceRoute SharedRouteEndpoint)

variable {n : ℕ}

private theorem length_ge_two_of_support_subset {r s : Route} (hs : s.Nodup)
    (long : 2 ≤ s.length) (sub : support s ⊆ support r) : 2 ≤ r.length := by
  rcases s with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at long
  · simp at long
  have ha := sub (Or.inl ⟨a, List.mem_cons_self, rfl⟩)
  have hb := sub (Or.inl ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩)
  rcases r with _ | ⟨p, _ | ⟨q, tail⟩⟩
  · simp [support, List.consecutivePairs] at ha
  · simp only [support, Set.mem_ofPred_eq, List.mem_singleton, exists_eq_left,
      List.consecutivePairs, List.tail_cons, List.zip_nil_right, List.not_mem_nil, false_and,
      exists_false, or_false] at ha hb
    exact ((List.nodup_cons.mp hs).1 (realPoint_injective (ha.trans hb.symm) ▸
      List.mem_cons_self)).elim
  · simp

private theorem PlacedPatch.Arc.length_ge_two_of_subset {V : Type} {tile : PlacedPatch V}
    {u v : ℕ} (arc : tile.Arc u v) {r : Route} (sub : support arc.route ⊆ support r) :
    2 ≤ r.length := by
  obtain ⟨i, _, trace⟩ := arc.listedSupport
  exact length_ge_two_of_support_subset (sourceRoute_regular tile.planar i.isLt).2.1
    (sourceRoute_length_ge_two tile.planar i.isLt)
    (support_sourceRoute _ _ _ ▸ trace ▸ sub)

private theorem length_ge_two_of_endpoints_ne {r : Route} {a b : Point}
    (start : r.head? = some a) (finish : r.getLast? = some b) (ne : a ≠ b) :
    2 ≤ r.length := by
  rcases r with _ | ⟨p, _ | ⟨q, r⟩⟩
  · simp at start
  · simp_all
  · simp

private theorem length_ge_two_of_fst_ne {r : Route} {a b : Point}
    (start : r.head? = some a) (finish : r.getLast? = some b) (ne : a.1 ≠ b.1) :
    2 ≤ r.length :=
  length_ge_two_of_endpoints_ne start finish fun e => ne (congrArg Prod.fst e)

private theorem length_ge_two_of_arc_union {V : Type} {tile : PlacedPatch V} {u v : ℕ}
    (arc : tile.Arc u v) {r : Route} {S : Set (ℝ × ℝ)}
    (h : support r = S ∪ support arc.route) : 2 ≤ r.length :=
  arc.length_ge_two_of_subset (h ▸ Set.subset_union_right)

private theorem gridDrawing_position_lookup (F : Formula n) {v : ℕ}
    (hv : v ∈ (directedGraph F).vertices) :
    (gridDrawing F).positions[v]? =
      some ((directedGraph F).drawingPosition (gridDrawing F) v) := by
  have h : v < (numbering F).size := mem_listed_vertex.mp hv
  have hi : v < (gridDrawing F).positions.length := by
    rwa [gridDrawing_positions, length_gridVertexPositions]
  rw [Graph.drawingPosition, directedGraph_vertices, List.map_coe_finRange_eq_range,
    List.idxOf_range_of_lt h, List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]

private theorem gridDrawing_endpoints (F : Formula n) {i : ℕ}
    (hi : i < (directedGraph F).edges.length) :
    let G := directedGraph F
    let d := gridDrawing F
    let r := d.routes.getD i []
    r.head? = some (G.drawingPosition d G.edges[i].1) ∧
      r.getLast? = some (G.drawingPosition d G.edges[i].2) := by
  obtain ⟨hu, hv⟩ := directedGraph_endpoints_declared F (List.getElem_mem hi)
  obtain ⟨_, _, start, finish, _⟩ := gridDrawing_route F hi
  exact ⟨start.trans (gridDrawing_position_lookup F hu),
    finish.trans (gridDrawing_position_lookup F hv)⟩

private theorem directedGraph_has_outgoing (F : Formula n) {v : ℕ}
    (hv : v ∈ (directedGraph F).vertices) :
    ∃ e ∈ (directedGraph F).edges, e.1 = v := by
  have degree := Degree.directedGraph_degree_pair F v hv
  have pos : 0 < (directedGraph F).edges.countP (fun e => e.1 == v) := by
    rcases degree with ⟨ho, _⟩ | ⟨ho, _⟩ <;> omega
  simpa only [beq_iff_eq] using List.countP_pos_iff.mp pos

private theorem gridDrawing_position_inj (F : Formula n) {u v : ℕ}
    (hu : u ∈ (directedGraph F).vertices) (hv : v ∈ (directedGraph F).vertices)
    (eq : (directedGraph F).drawingPosition (gridDrawing F) u =
      (directedGraph F).drawingPosition (gridDrawing F) v) : u = v := by
  have nodup : (gridDrawing F).positions.Nodup :=
    gridDrawing_positions F ▸ gridVertexPositions_nodup F
  have hi : u < (gridDrawing F).positions.length :=
    (gridDrawing_positions F ▸ length_gridVertexPositions F) ▸ mem_listed_vertex.mp hu
  have hj : v < (gridDrawing F).positions.length :=
    (gridDrawing_positions F ▸ length_gridVertexPositions F) ▸ mem_listed_vertex.mp hv
  have h := (gridDrawing_position_lookup F hu).trans
    ((congrArg some eq).trans (gridDrawing_position_lookup F hv).symm)
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.some.injEq] at h
  exact nodup.getElem_inj_iff.mp h

private theorem gridDrawing_edge_eq_of_endpoint_lookups (F : Formula n)
    {i : ℕ} (hi : i < (directedGraph F).edges.length) {u v : ℕ}
    (edge : (u, v) ∈ (directedGraph F).edges)
    (head : ((gridDrawing F).routes.getD i []).head? = (gridDrawing F).positions[u]?)
    (last : ((gridDrawing F).routes.getD i []).getLast? = (gridDrawing F).positions[v]?) :
    (directedGraph F).edges[i] = (u, v) := by
  obtain ⟨hu, hv⟩ := directedGraph_endpoints_declared F edge
  obtain ⟨onU, onV⟩ := directedGraph_endpoints_declared F (List.getElem_mem hi)
  obtain ⟨start, finish⟩ := gridDrawing_endpoints F hi
  exact Prod.ext
    (gridDrawing_position_inj F onU hu
      (Option.some.inj (start.symm.trans (head.trans (gridDrawing_position_lookup F hu)))))
    (gridDrawing_position_inj F onV hv
      (Option.some.inj (finish.symm.trans (last.trans (gridDrawing_position_lookup F hv)))))

private theorem gridDrawing_indices_eq_of_endpoint_lookups (F : Formula n)
    {i j : Fin (directedGraph F).edges.length} {u v : ℕ}
    (edge : (u, v) ∈ (directedGraph F).edges)
    {test : ℕ × ℕ → Bool} (count : (directedGraph F).edges.countP test = 1)
    (accept : test (u, v) = true)
    (head : ((gridDrawing F).routes.getD i.val []).head? = (gridDrawing F).positions[u]?)
    (last : ((gridDrawing F).routes.getD i.val []).getLast? = (gridDrawing F).positions[v]?)
    (sameHead : ((gridDrawing F).routes.getD i.val []).head? =
      ((gridDrawing F).routes.getD j.val []).head?)
    (sameLast : ((gridDrawing F).routes.getD i.val []).getLast? =
      ((gridDrawing F).routes.getD j.val []).getLast?) : i = j := by
  have ei := gridDrawing_edge_eq_of_endpoint_lookups F i.isLt edge head last
  have ej := gridDrawing_edge_eq_of_endpoint_lookups F j.isLt edge
    (sameHead.symm.trans head) (sameLast.symm.trans last)
  obtain ⟨_, _, unique⟩ := List.existsUnique_fin_of_countP_eq_one count
  have hi' : test (directedGraph F).edges[i] = true :=
    (show (directedGraph F).edges[i] = (u, v) from ei).symm ▸ accept
  have hj' : test (directedGraph F).edges[j] = true :=
    (show (directedGraph F).edges[j] = (u, v) from ej).symm ▸ accept
  exact (unique i hi').trans (unique j hj').symm

private theorem gridDrawing_indices_eq_of_drawn (F : Formula n)
    {r : Route} {u v : ℕ} (edge : (u, v) ∈ (directedGraph F).edges)
    (head : r.head? = (gridVertexPositions F)[u]?)
    (last : r.getLast? = (gridVertexPositions F)[v]?)
    {test : ℕ × ℕ → Bool} (count : (directedGraph F).edges.countP test = 1)
    (accept : test (u, v) = true)
    {i j : Fin (directedGraph F).edges.length}
    (hi : (gridDrawing F).routes.getD i.val [] = r)
    (hj : (gridDrawing F).routes.getD j.val [] = r) : i = j := by
  rw [← gridDrawing_positions] at head last
  have same := hi.trans hj.symm
  exact gridDrawing_indices_eq_of_endpoint_lookups F edge count accept
    ((congrArg List.head? hi).trans head) ((congrArg List.getLast? hi).trans last)
    (congrArg List.head? same) (congrArg List.getLast? same)

/-- If either endpoint is an added tile vertex, the ordered endpoints of a
selected route determine its edge occurrence. -/
private theorem gridDrawing_index_eq_of_added_endpoint (F : Formula n)
    {i j : Fin (directedGraph F).edges.length}
    (added :
      let bound := (Numbering.baseNumbering F.length (relayNames F).length n).size
      bound ≤ (directedGraph F).edges[i.val].1 ∨ bound ≤ (directedGraph F).edges[i.val].2)
    (head : ((gridDrawing F).routes.getD i.val []).head? =
      ((gridDrawing F).routes.getD j.val []).head?)
    (last : ((gridDrawing F).routes.getD i.val []).getLast? =
      ((gridDrawing F).routes.getD j.val []).getLast?) : i = j := by
  have edge := List.getElem_mem i.isLt
  obtain ⟨_, _, start, finish, _⟩ := gridDrawing_route F i.isLt
  have count := added.elim (fun src => directedGraph_count_added_arc F src edge)
    (fun dst => directedGraph_count_arc_to_added F dst edge)
  exact gridDrawing_indices_eq_of_endpoint_lookups F edge count (beq_iff_eq.mpr rfl)
    start finish head last

/-- If two distinct listed occurrences are drawn by bare tile arcs and the first
starts at an added vertex, their routes meet only at a shared endpoint. -/
private theorem gridDrawing_tileArc_contact (F : Formula n)
    {i j : Fin (directedGraph F).edges.length} (different : i ≠ j)
    (added : (Numbering.baseNumbering F.length (relayNames F).length n).size ≤
      (directedGraph F).edges[i.val].1)
    (k l : Fin (placedPatches F).length) {u v x y : ℕ}
    (r : (placedPatches F)[k.val].Arc u v) (s : (placedPatches F)[l.val].Arc x y)
    (hr : (gridDrawing F).routes.getD i.val [] = r.route)
    (hs : (gridDrawing F).routes.getD j.val [] = s.route)
    {p : ℝ × ℝ} (hp : p ∈ support r.route) (hq : p ∈ support s.route) :
    SharedRouteEndpoint r.route s.route p := by
  have apart : k.val ≠ l.val ∨ (u, v) ≠ (x, y) := by
    by_cases sameTile : k = l
    · subst l
      refine Or.inr fun pair => ?_
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
      apply different (gridDrawing_index_eq_of_added_endpoint F (Or.inl added) ?_ ?_)
      · rw [hr, hs, r.start, s.start]
      · rw [hr, hs, r.finish, s.finish]
    · exact Or.inl (fun h => sameTile (Fin.ext h))
  obtain ⟨atTile, _, _, atR, atS, point⟩ :=
    placedPatches_arcs_contact F k.isLt l.isLt r s apart hp hq
  have tileEq : k = l := Fin.ext atTile
  subst l
  exact ⟨_, point, by rcases atR with rfl | rfl <;> simp [r.start, r.finish],
    by rcases atS with rfl | rfl <;> simp [s.start, s.finish]⟩

/-- The selected route of this occurrence is an arc between two internal vertices of
one placed tile. The source label uses that tile's position in the patch program. -/
private def GridInternalRoute (F : Formula n) (i : Fin (directedGraph F).edges.length) : Prop :=
  ∃ (before after : List (PlacedPatch (Name F))) (tile : PlacedPatch (Name F)),
    placedPatches F = before ++ tile :: after ∧
    ∃ (u v : Fin (Numbering.added tile.instruction))
      (arc : tile.Arc (patchTerminalCount tile.instruction + u.val)
        (patchTerminalCount tile.instruction + v.val)),
      (directedGraph F).edges[i.val].1 = tileVertexLabel F before u.val ∧
      (gridDrawing F).routes.getD i.val [] = arc.route

private theorem GridInternalRoute.source_added {F : Formula n}
    {i : Fin (directedGraph F).edges.length} (internal : GridInternalRoute F i) :
    (Numbering.baseNumbering F.length (relayNames F).length n).size ≤
      (directedGraph F).edges[i.val].1 := by
  obtain ⟨before, _, _, _, u, _, _, label, _⟩ := internal
  rw [label]
  dsimp only [tileVertexLabel]
  omega

private theorem GridInternalRoute.contact {F : Formula n}
    {i j : Fin (directedGraph F).edges.length} (different : i ≠ j)
    (hi : GridInternalRoute F i) (hj : GridInternalRoute F j) {p : ℝ × ℝ}
    (hp : p ∈ support ((gridDrawing F).routes.getD i.val []))
    (hq : p ∈ support ((gridDrawing F).routes.getD j.val [])) :
    SharedRouteEndpoint ((gridDrawing F).routes.getD i.val [])
      ((gridDrawing F).routes.getD j.val []) p := by
  have added := hi.source_added
  obtain ⟨_, _, tile, plan, _, _, arc, _, trace⟩ := hi
  obtain ⟨_, _, other, otherPlan, _, _, otherArc, _, otherTrace⟩ := hj
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (show tile ∈ placedPatches F by simp [plan])
  obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp (show other ∈ placedPatches F by simp [otherPlan])
  rw [trace] at hp ⊢
  rw [otherTrace] at hq ⊢
  exact gridDrawing_tileArc_contact F different added ⟨k, hk⟩ ⟨l, hl⟩ arc otherArc
    trace otherTrace hp hq

private theorem directedGraph_count_base_source (F : Formula n)
    (src : Fin (Numbering.baseNumbering F.length (relayNames F).length n).size)
    (basic : (Base.base F.length (relayNames F).length n).enabled
      ((Numbering.baseNumbering F.length (relayNames F).length n).decode src) false = true)
    (alternate : (Base.base F.length (relayNames F).length n).enabled
      ((Numbering.baseNumbering F.length (relayNames F).length n).decode src) true = false) :
    (directedGraph F).edges.countP (fun e => e.1 == src.val) = 1 := by
  let g := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  let u := a.decode src
  let v := (numbering F).encode ((routedGraph F).original u)
  have label : v.val = src.val := (Numbering.program_old_val _ _ _ _ u).trans
    (congrArg Fin.val (a.right src))
  have flags (b : Bool) : (numberedGraph F).enabled v b = g.enabled u b := by
    change (routedGraph F).graph.enabled ((numbering F).decode v) b = _
    rw [(numbering F).left]
    exact SlotGraph.patchProgram_enabled _ _ _ _ _
  rw [← label, Degree.directedGraph_count_outgoing]
  simp [flags false, flags true, g, u, a, basic, alternate]

private theorem directedGraph_count_hostReturn (F : Formula n) :
    (directedGraph F).edges.countP (fun e => e.1 == hostReturnSource F) = 1 := by
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  have size : a.size = hostReturnSource F + 1 := Numbering.base_size _ _ _
  let src : Fin a.size := ⟨a.size - 1, by omega⟩
  obtain ⟨basic, _, alternate⟩ := Numbering.baseReturn_basic F.length (relayNames F).length n
  simpa only [show src.val = hostReturnSource F by dsimp only [src]; omega] using
    directedGraph_count_base_source F src basic alternate

private theorem directedGraph_count_relayExit (F : Formula n)
    (station : Fin (relayNames F).length) :
    (directedGraph F).edges.countP (fun e => e.1 == 24 * F.length + 2 * station.val + 1) = 1 := by
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  let src : Fin a.size := ⟨24 * F.length + 2 * station.val + 1, by
    rw [show a.size = _ from Numbering.base_size _ _ _]
    omega⟩
  obtain ⟨basic, _, alternate⟩ := Numbering.baseRelayBridge_basic (m := F.length) (n := n) station
  exact directedGraph_count_base_source F src basic alternate

private theorem directedGraph_count_relayToStations (F : Formula n)
    (h : 0 < (relayNames F).length) :
    (directedGraph F).edges.countP (fun e => e.1 == relayToStationsSource F) = 1 := by
  let station : Fin (relayNames F).length := ⟨(relayNames F).length - 1, by omega⟩
  have label : 24 * F.length + 2 * station.val + 1 = relayToStationsSource F := by
    dsimp only [station, relayToStationsSource]
    omega
  exact label ▸ directedGraph_count_relayExit F station

private theorem GridSourceRoute.source_range {F : Formula n} {u : ℕ} {r : Route}
    (kind : GridSourceRoute F u r) :
    (u < 24 * F.length ∧ ∃ c i, u = 24 * c.val + i.val ∧ ClauseSourceRoute F c i r) ∨
    (24 * F.length ≤ u ∧ u < 24 * F.length + 2 * (relayNames F).length ∧
      ∃ s e, u = 24 * F.length + 2 * s.val + e.toNat ∧ RelaySourceRoute F s e r) ∨
    (24 * F.length + 2 * (relayNames F).length ≤ u ∧
      u < (Numbering.baseNumbering F.length (relayNames F).length n).size ∧
      ∃ v p e, u = Numbering.branchNumber (m := F.length) (r := (relayNames F).length)
          (Base.signedVariable v p) + e.toNat ∧
        SignedVariableSourceRoute F v p e r) ∨
    (Numbering.baseNumbering F.length (relayNames F).length n).size ≤ u := by
  cases kind with
  | clause c i route => exact Or.inl ⟨by omega, c, i, rfl, route⟩
  | relay s e route =>
    exact Or.inr (Or.inl ⟨by omega,
      by cases e <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] <;> omega,
      s, e, rfl, route⟩)
  | station v p e route =>
    refine Or.inr (Or.inr (Or.inl ⟨?_, ?_, v, p, e, rfl, route⟩))
    · rw [Numbering.branchNumber_signedVariable]
      omega
    · rw [Numbering.branchNumber_signedVariable, Numbering.base_size]
      cases p <;> cases e <;> simp <;> omega
  | column _ _ before _ _ i _ | fan _ before _ _ i _ | complement _ before _ _ i _ =>
    exact Or.inr (Or.inr (Or.inr (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))

private theorem GridSourceRoute.eq_hostReturn_of_source {F : Formula n} {r : Route}
    (kind : GridSourceRoute F (hostReturnSource F) r) : r = hostReturn F := by
  have hsize := Numbering.base_size F.length (relayNames F).length n
  have hdef : hostReturnSource F = 24 * F.length + 2 * (relayNames F).length + 4 * n + 3 := rfl
  rcases kind.source_range with ⟨lt, _⟩ | ⟨_, lt, _⟩ | ⟨_, _, v, p, e, eq, route⟩ | ge <;>
    try omega
  rw [hdef, Numbering.branchNumber_signedVariable] at eq
  cases route with
  | complement | fan | rail => cases p <;> simp at eq <;> omega
  | bridge next => cases p <;> simp_all <;> omega
  | returnArc => rfl

private theorem GridSourceRoute.eq_relayToStations_of_source {F : Formula n}
    (relays : 0 < (relayNames F).length) {r : Route}
    (kind : GridSourceRoute F (relayToStationsSource F) r) : r = relayToStations F := by
  have hsize := Numbering.base_size F.length (relayNames F).length n
  have hdef : relayToStationsSource F = 24 * F.length + 2 * (relayNames F).length - 1 := rfl
  rcases kind.source_range with ⟨lt, _⟩ | ⟨_, _, station, exit, eq, route⟩ | ⟨ge, _⟩ | ge <;>
    try omega
  have final : exit = true ∧ station.val + 1 = (relayNames F).length := by
    cases exit <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at eq
    · omega
    · exact ⟨rfl, by omega⟩
  obtain ⟨rfl, atEnd⟩ := final
  cases route with
  | bridge j lane near source =>
    have beforeColumnEnd : station.val + 1 < (j.val + 1) * (3 * F.length) := by
      rw [source, Nat.add_mul, Nat.one_mul]
      split <;> omega
    have bound := relay_count F ▸ Nat.mul_le_mul_right (3 * F.length) (Nat.succ_le_of_lt j.isLt)
    exact ((beforeColumnEnd.trans_le bound).ne atEnd).elim
  | turn j next source =>
    have positive : 0 < 3 * F.length := Nat.pos_of_mul_pos_left (relay_count F ▸ relays)
    have rest := Nat.mul_lt_mul_of_pos_right next positive
    rw [← source, ← relay_count F] at rest
    exact (rest.ne atEnd).elim
  | toStations => rfl

private theorem gridDrawing_existsUnique_of_source_count (F : Formula n) {source : ℕ} {r : Route}
    (count : (directedGraph F).edges.countP (fun e => e.1 == source) = 1)
    (identify : ∀ s, GridSourceRoute F source s → s = r) :
    ∃! i : Fin (directedGraph F).edges.length, (gridDrawing F).routes.getD i.val [] = r := by
  obtain ⟨i, atSource, unique⟩ := List.existsUnique_fin_of_countP_eq_one count
  have label : (directedGraph F).edges[i.val].1 = source := beq_iff_eq.mp atSource
  have route := identify _ (label ▸ (gridDrawing_route F i.isLt).2.2.2.2)
  refine ⟨i, route, fun j hj => unique j (beq_iff_eq.mpr ?_)⟩
  obtain ⟨hi, _⟩ := directedGraph_endpoints_declared F (List.getElem_mem i.isLt)
  obtain ⟨hj', _⟩ := directedGraph_endpoints_declared F (List.getElem_mem j.isLt)
  have headI := route ▸ (gridDrawing_endpoints F i.isLt).1
  have headJ := hj ▸ (gridDrawing_endpoints F j.isLt).1
  exact (gridDrawing_position_inj F hj' hi (Option.some.inj (headJ.symm.trans headI))).trans label

/-- Exactly one listed edge occurrence uses the closing route. The return's source
has one enabled slot, even though the graph encoding preserves slot multiplicities. -/
theorem gridDrawing_existsUnique_hostReturn (F : Formula n) :
    ∃! i : Fin (directedGraph F).edges.length,
      (gridDrawing F).routes.getD i.val [] = hostReturn F :=
  gridDrawing_existsUnique_of_source_count F (directedGraph_count_hostReturn F)
    fun _ kind => kind.eq_hostReturn_of_source

/-- When a clause is present, exactly one listed edge occurrence uses the lower transfer. -/
theorem gridDrawing_existsUnique_relayToStations (F : Formula n) (nonempty : F ≠ []) :
    ∃! i : Fin (directedGraph F).edges.length,
      (gridDrawing F).routes.getD i.val [] = relayToStations F := by
  have hlen := List.length_pos_iff.mpr nonempty
  have relays : 0 < (relayNames F).length := by
    rw [relay_count F, columns_eq F]
    positivity
  exact gridDrawing_existsUnique_of_source_count F (directedGraph_count_relayToStations F relays)
    fun _ kind => kind.eq_relayToStations_of_source relays

private theorem directedGraph_count_clauseExit (F : Formula n) (a : Fin F.length) :
    (directedGraph F).edges.countP (fun e => e.1 == 24 * a.val + 17) = 1 := by
  let num := Numbering.baseNumbering F.length (relayNames F).length n
  let src : Fin num.size := ⟨24 * a.val + 17, by
    rw [show num.size = _ from Numbering.base_size _ _ _]
    omega⟩
  obtain ⟨basic, _, alternate⟩ :=
    Numbering.baseClauseBridge_basic (r := (relayNames F).length) (n := n) a
  exact directedGraph_count_base_source F src basic alternate

private theorem capGraph_source_ne_exit {e : ℕ × ℕ} (mem : e ∈ ThreeOr.capGraph.edges) :
    e.1 ≠ 17 := by
  rw [ThreeOr.capGraph_edges] at mem
  obtain ⟨u, _, arcs⟩ := List.mem_flatMap.mp mem
  obtain ⟨v, near, rfl⟩ := List.mem_map.mp arcs
  exact fun hu => ((ThreeOr.mem_capNext_iff u v).mp near).1 (Fin.ext hu)

private theorem GridSourceRoute.eq_clauseConnector_of_source {F : Formula n}
    (a : Fin F.length) {r : Route} (kind : GridSourceRoute F (24 * a.val + 17) r) :
    r = if a.val + 1 < F.length then clauseBridge a.val else clauseTurn a.val := by
  have hsize := Numbering.base_size F.length (relayNames F).length n
  rcases kind.source_range with ⟨_, c, i, eq, route⟩ | ⟨ge, _⟩ | ⟨ge, _⟩ | ge <;> try omega
  obtain rfl : c = a := Fin.ext (by omega)
  have exit : i.val = 17 := by omega
  cases route with
  | cap _ k source =>
    exact (capGraph_source_ne_exit (List.getElem_mem k.isLt) (source.trans exit)).elim
  | bridge next => rw [ite_eq_left next]
  | turn last => rw [ite_eq_right (by omega)]
  | arm literal _ _ _ _ _ _ _ _ =>
    exact ((by decide : ∀ l : Fin 3, (ThreeOr.site l).val ≠ 17) literal exit).elim

/-- The bridge from a clause to the next occurs at exactly one listed edge index. -/
theorem gridDrawing_existsUnique_clauseBridge (F : Formula n) (a : Fin F.length)
    (next : a.val + 1 < F.length) :
    ∃! i : Fin (directedGraph F).edges.length,
      (gridDrawing F).routes.getD i.val [] = clauseBridge a.val :=
  gridDrawing_existsUnique_of_source_count F (directedGraph_count_clauseExit F a)
    fun _ kind => (kind.eq_clauseConnector_of_source a).trans (ite_eq_left next)

/-- The upper transfer from the final clause occurs at one listed edge index if a clause exists. -/
theorem gridDrawing_existsUnique_clauseTurn (F : Formula n) (nonempty : F ≠ []) :
    ∃! i : Fin (directedGraph F).edges.length,
      (gridDrawing F).routes.getD i.val [] = clauseTurn (F.length - 1) := by
  have pos := List.length_pos_iff.mpr nonempty
  let a : Fin F.length := ⟨F.length - 1, by omega⟩
  exact gridDrawing_existsUnique_of_source_count F (directedGraph_count_clauseExit F a)
    fun _ kind => (kind.eq_clauseConnector_of_source a).trans (ite_eq_right (by
      dsimp only [a]
      omega))

private theorem gridDrawing_indices_eq_of_clauseCap (F : Formula n) (c : Fin F.length)
    (k : Fin ThreeOr.capGraph.edges.length) {i j : Fin (directedGraph F).edges.length}
    (hi : (gridDrawing F).routes.getD i.val [] =
      (sourceRoute ThreeOr.capGraph (placedClause c.val) k.val).reverse)
    (hj : (gridDrawing F).routes.getD j.val [] =
      (sourceRoute ThreeOr.capGraph (placedClause c.val) k.val).reverse) : i = j := by
  let e := ThreeOr.capGraph.edges[k.val]
  have listedCap : e ∈ ThreeOr.capGraph.edges := List.getElem_mem k.isLt
  rw [ThreeOr.capGraph_edges] at listedCap
  obtain ⟨u, _, ha⟩ := List.mem_flatMap.mp listedCap
  obtain ⟨v, hb, he⟩ := List.mem_map.mp ha
  obtain ⟨edge, _, _, head, last, _⟩ := clauseCapRoute_draws_arc F c k
  have h1 : ThreeOr.capGraph.edges[k.val].1 = u.val := (congrArg Prod.fst he).symm
  have h2 : ThreeOr.capGraph.edges[k.val].2 = v.val := (congrArg Prod.snd he).symm
  exact gridDrawing_indices_eq_of_drawn F edge head last
    (test := (· == (24 * c.val + ThreeOr.capGraph.edges[k.val].1,
      24 * c.val + ThreeOr.capGraph.edges[k.val].2)))
    (by
      rw [h1, h2]
      exact directedGraph_count_clause_cap_arc F c hb) (beq_iff_eq.mpr rfl) hi hj

/-- The closing route, clause bridges and caps, and host transfers whose contacts
with all other listed routes are already certified. -/
private inductive CheckedRoute (F : Formula n) : Route → Prop
  /-- The return from the last signed station to the start of the host cycle. -/
  | closing : CheckedRoute F (hostReturn F)
  /-- The transfer from the last relay to the first signed station. -/
  | transfer (nonempty : F ≠ []) : CheckedRoute F (relayToStations F)
  /-- A bridge between successive clauses. -/
  | clause (a : Fin F.length) (next : a.val + 1 < F.length) :
      CheckedRoute F (clauseBridge a.val)
  /-- The turn from the final clause to the first relay. -/
  | clauseTurn (nonempty : F ≠ []) : CheckedRoute F (Layout.clauseTurn (F.length - 1))
  /-- One of the internal arcs of a clause cap. -/
  | cap (c : Fin F.length) (k : Fin ThreeOr.capGraph.edges.length) :
      CheckedRoute F (sourceRoute ThreeOr.capGraph (placedClause c.val) k.val).reverse

private theorem CheckedRoute.index_eq {F : Formula n} {r : Route}
    (checked : CheckedRoute F r) {i j : Fin (directedGraph F).edges.length}
    (hi : (gridDrawing F).routes.getD i.val [] = r)
    (hj : (gridDrawing F).routes.getD j.val [] = r) : i = j := by
  have ofUnique (one : ∃! k : Fin (directedGraph F).edges.length,
      (gridDrawing F).routes.getD k.val [] = r) : i = j := by
    obtain ⟨_, _, unique⟩ := one
    exact (unique i hi).trans (unique j hj).symm
  cases checked with
  | closing => exact ofUnique (gridDrawing_existsUnique_hostReturn F)
  | transfer nonempty => exact ofUnique (gridDrawing_existsUnique_relayToStations F nonempty)
  | clause a next => exact ofUnique (gridDrawing_existsUnique_clauseBridge F a next)
  | clauseTurn nonempty => exact ofUnique (gridDrawing_existsUnique_clauseTurn F nonempty)
  | cap c k => exact gridDrawing_indices_eq_of_clauseCap F c k hi hj

private theorem CheckedRoute.contact {F : Formula n} {t : Route}
    (connector : CheckedRoute F t) {u : ℕ} {r : Route}
    (kind : GridSourceRoute F u r) (ne : r ≠ t)
    {p : ℝ × ℝ} (hp : p ∈ support t) (hq : p ∈ support r) : SharedRouteEndpoint r t p := by
  cases connector with
  | closing => exact kind.hostReturn_contact ne hp hq
  | transfer nonempty =>
    exact kind.relayToStations_contact (by cases F <;> simp_all) ne hp hq
  | clause a next => exact kind.clauseBridge_contact a next ne hp hq
  | clauseTurn nonempty =>
    have pos := List.length_pos_iff.mpr nonempty
    exact kind.clauseTurn_contact ⟨F.length - 1, by omega⟩ (Nat.sub_add_cancel pos) ne hp hq
  | cap c k => exact kind.clauseCap_contact c k ne hp hq

private abbrev GridColumnArmRoute (F : Formula n) (r : Route) : Prop :=
  ∃ a : ColumnArmJoin F, r = a.route

private theorem GridInternalRoute.contact_columnArm {F : Formula n}
    {i : Fin (directedGraph F).edges.length} (internal : GridInternalRoute F i)
    {s : Route} (arm : GridColumnArmRoute F s) {p : ℝ × ℝ}
    (hp : p ∈ support ((gridDrawing F).routes.getD i.val [])) (hq : p ∈ support s) :
    SharedRouteEndpoint ((gridDrawing F).routes.getD i.val []) s p := by
  obtain ⟨_, _, tile, plan, _, _, arc, _, trace⟩ := internal
  obtain ⟨a, rfl⟩ := arm
  rw [trace] at hp ⊢
  obtain ⟨q, point, atJoin, atArc⟩ := a.contact_internal (by simp [plan]) arc hq hp
  exact ⟨q, point, atArc, by cases h : a.exit <;> simp_all⟩

private theorem gridDrawing_added_of_endpoint (F : Formula n)
    (i : Fin (directedGraph F).edges.length) {r : Route} {exit : Bool}
    (eq : (gridDrawing F).routes.getD i.val [] = r)
    (lookup : ∃ v, (Numbering.baseNumbering F.length (relayNames F).length n).size ≤ v ∧
      (if exit then r.head? else r.getLast?) = (gridVertexPositions F)[v]? ∧
      v < (gridVertexPositions F).length) :
    let bound := (Numbering.baseNumbering F.length (relayNames F).length n).size
    bound ≤ (directedGraph F).edges[i.val].1 ∨ bound ≤ (directedGraph F).edges[i.val].2 := by
  obtain ⟨v, fresh, lookup, hv⟩ := lookup
  have vv : v ∈ (directedGraph F).vertices :=
    mem_listed_vertex.mpr (length_gridVertexPositions F ▸ hv)
  obtain ⟨hu, hw⟩ := directedGraph_endpoints_declared F (List.getElem_mem i.isLt)
  obtain ⟨start, finish⟩ := gridDrawing_endpoints F i.isLt
  rw [eq] at start finish
  rw [← gridDrawing_positions, gridDrawing_position_lookup F vv] at lookup
  have recover {u : ℕ} (uMem : u ∈ (directedGraph F).vertices) {p : Option Point}
      (fromU : p = some ((directedGraph F).drawingPosition (gridDrawing F) u))
      (fromV : p = some ((directedGraph F).drawingPosition (gridDrawing F) v)) : v = u :=
    gridDrawing_position_inj F vv uMem (Option.some.inj (fromV.symm.trans fromU))
  cases exit
  · exact Or.inr (recover hw finish lookup ▸ fresh)
  · exact Or.inl (recover hu start lookup ▸ fresh)

private theorem GridColumnArmRoute.contact_of_joined {F : Formula n}
    {i j : Fin (directedGraph F).edges.length} (ne : i ≠ j)
    {p : ℝ × ℝ} (hi : GridColumnArmRoute F ((gridDrawing F).routes.getD i.val []))
    (hj : GridColumnArmRoute F ((gridDrawing F).routes.getD j.val []))
    (hp : p ∈ support ((gridDrawing F).routes.getD i.val []))
    (hq : p ∈ support ((gridDrawing F).routes.getD j.val [])) :
    SharedRouteEndpoint ((gridDrawing F).routes.getD i.val [])
      ((gridDrawing F).routes.getD j.val []) p := by
  obtain ⟨a, ha⟩ := hi
  obtain ⟨b, hb⟩ := hj
  by_cases same : a.arm.wall = b.arm.wall
  · have eq := ha.trans ((a.route_eq_of_wall_eq b same).trans hb.symm)
    have added := gridDrawing_added_of_endpoint F i ha a.internal_endpoint_lookup
    exact (ne (gridDrawing_index_eq_of_added_endpoint F added
      (congrArg List.head? eq) (congrArg List.getLast? eq))).elim
  · rw [ha] at hp ⊢
    rw [hb] at hq ⊢
    exact a.contact_of_wall_ne b same hp hq

private theorem GridRelayConnector.at_relayExit {F : Formula n} {r : Route}
    (kind : GridRelayConnector F r) :
    ∃ (station : Fin (relayNames F).length) (v : ℕ),
      let u := 24 * F.length + 2 * station.val + 1
      (u, v) ∈ (directedGraph F).edges ∧
        r.head? = (gridVertexPositions F)[u]? ∧ r.getLast? = (gridVertexPositions F)[v]? := by
  let lanes := 3 * F.length
  cases kind with
  | bridge j lane near =>
    let step := if j.val % 2 = 0 then lanes - 1 - (lane + 1) else lane
    have below : step < lanes := by
      dsimp only [step, lanes]
      split <;> omega
    have h := Nat.mul_le_mul_right lanes j.isLt
    rw [Nat.succ_mul] at h
    let station : Fin (relayNames F).length := ⟨j.val * lanes + step, by
      rw [relay_count]
      change j.val * lanes + step < columns F * lanes
      omega⟩
    obtain ⟨edge, ends⟩ := relayBridge_draws_arc F j lane near
    refine ⟨station, _, edge, ?_⟩
    dsimp only [station, step, lanes]
    by_cases down : j.val % 2 = 0 <;>
      simp only [down, ite_true, ite_false, List.head?_reverse,
        List.getLast?_reverse] at ends ⊢ <;>
      exact ⟨ends.1.symm, ends.2.symm⟩
  | turn j next =>
    have pos : 0 < lanes := by
      have h := next.trans_le (columns_eq F).le
      dsimp only [lanes]
      omega
    have bound := Nat.mul_lt_mul_of_pos_right next pos
    have first : 0 < (j.val + 1) * lanes := Nat.mul_pos (Nat.succ_pos _) pos
    let station : Fin (relayNames F).length :=
      ⟨(j.val + 1) * lanes - 1, by
        rw [relay_count]
        change (j.val + 1) * lanes - 1 < columns F * lanes
        omega⟩
    obtain ⟨edge, head, last⟩ := relayTurn_draws_arc F j next
    have label : 24 * F.length + 2 * station.val + 1 =
        24 * F.length + 2 * ((j.val + 1) * lanes) - 1 := by
      dsimp only [station]
      omega
    exact ⟨station, _, label.symm ▸ edge, label.symm ▸ head.symm, last.symm⟩

private theorem GridRelayConnector.index_eq {F : Formula n} {r : Route}
    (kind : GridRelayConnector F r) {i j : Fin (directedGraph F).edges.length}
    (hi : (gridDrawing F).routes.getD i.val [] = r)
    (hj : (gridDrawing F).routes.getD j.val [] = r) : i = j := by
  obtain ⟨station, _, edge, head, last⟩ := kind.at_relayExit
  exact gridDrawing_indices_eq_of_drawn F edge head last
    (directedGraph_count_relayExit F station) (beq_iff_eq.mpr rfl) hi hj

private theorem GridRelayConnector.eq_of_contact {F : Formula n} {r s : Route}
    (a : GridRelayConnector F r) (b : GridRelayConnector F s) {p : ℝ × ℝ}
    (hp : p ∈ support r) (hq : p ∈ support s) : r = s := by
  cases a with
  | bridge i l near =>
    rw [relayBridge_support_oriented] at hp
    cases b with
    | bridge j _ _ =>
      rw [relayBridge_support_oriented] at hq
      obtain ⟨eq, rfl⟩ := relayBridge_bridge_contact hp hq
      exact congrArg (fun t : ℕ => if t % 2 = 0 then (relayBridge t l).reverse
        else relayBridge t l) eq
    | turn j _ =>
      exact (Set.disjoint_left.mp (relayTurn_disjoint_bridge j.val i.val _ l _ near) hq hp).elim
  | turn i next =>
    cases b with
    | bridge j k near =>
      rw [relayBridge_support_oriented] at hq
      exact (Set.disjoint_left.mp (relayTurn_disjoint_bridge i.val j.val _ k _ near) hp hq).elim
    | turn j _ =>
      have pos : 0 < 3 * F.length := by
        have := next.trans_le (columns_eq F).le
        omega
      rcases lt_trichotomy i.val j.val with lt | eq | gt
      · exact (Set.disjoint_left.mp (relayTurn_disjoint_turn lt pos) hp hq).elim
      · rw [eq]
      · exact (Set.disjoint_left.mp (relayTurn_disjoint_turn gt pos) hq hp).elim

private theorem GridInternalRoute.disjoint_relayConnector {F : Formula n}
    {i : Fin (directedGraph F).edges.length} (internal : GridInternalRoute F i)
    {r : Route} (connector : GridRelayConnector F r) :
    Disjoint (support r) (support ((gridDrawing F).routes.getD i.val [])) := by
  obtain ⟨_, _, tile, plan, _, _, arc, _, trace⟩ := internal
  exact trace.symm ▸ connector.disjoint_patchArc (by simp [plan]) arc

private theorem GridColumnArmRoute.contact_relayConnector {F : Formula n} {r s : Route}
    (arm : GridColumnArmRoute F r) (connector : GridRelayConnector F s) {p : ℝ × ℝ}
    (hp : p ∈ support r) (hq : p ∈ support s) : SharedRouteEndpoint r s p := by
  obtain ⟨a, rfl⟩ := arm
  obtain ⟨point, outer, atRelay⟩ := a.contact_relayConnector connector hp hq
  exact ⟨a.arm.outer, point, by cases h : a.exit <;> simp_all, atRelay⟩

private theorem GridVariableConnector.contact_join {F : Formula n} {r s : Route}
    (connector : GridVariableConnector F r) (arm : GridColumnArmRoute F s) {p : ℝ × ℝ}
    (hp : p ∈ support r) (hq : p ∈ support s) : SharedRouteEndpoint r s p := by
  obtain ⟨a, rfl⟩ := arm
  obtain ⟨point, atR, atArm⟩ := connector.contact_columnArm a hp hq
  exact ⟨a.arm.outer, point, atR, by cases h : a.exit <;> simp_all⟩

private theorem GridInternalRoute.contact_variable {F : Formula n}
    {i : Fin (directedGraph F).edges.length} (internal : GridInternalRoute F i)
    {r : Route} (connector : GridVariableConnector F r) {p : ℝ × ℝ}
    (hp : p ∈ support r) (hq : p ∈ support ((gridDrawing F).routes.getD i.val [])) :
    SharedRouteEndpoint r ((gridDrawing F).routes.getD i.val []) p := by
  obtain ⟨_, _, tile, plan, _, _, arc, _, trace⟩ := internal
  rw [trace] at hq ⊢
  exact connector.contact_internal (by simp [plan]) arc hp hq

private theorem GridVariableConnector.index_eq {F : Formula n} {r : Route}
    (kind : GridVariableConnector F r) {i j : Fin (directedGraph F).edges.length}
    (hi : (gridDrawing F).routes.getD i.val [] = r)
    (hj : (gridDrawing F).routes.getD j.val [] = r) : i = j := by
  have withTile {exit : Bool}
      (lookup : ∃ v, (Numbering.baseNumbering F.length (relayNames F).length n).size ≤ v ∧
        (if exit then r.head? else r.getLast?) = (gridVertexPositions F)[v]? ∧
        v < (gridVertexPositions F).length) : i = j := by
    have added := gridDrawing_added_of_endpoint F i hi lookup
    have same := hi.trans hj.symm
    exact gridDrawing_index_eq_of_added_endpoint F added
      (congrArg List.head? same) (congrArg List.getLast? same)
  cases kind with
  | fanRelay lane exit => exact withTile (fanRelayLinkRoute_internal_endpoint_lookup F lane exit)
  | fanNext a b adjacent same =>
    exact withTile (exit := true) (fanTileLinkRoute_internal_endpoint_lookup F a b adjacent same)
  | fanStation lane exit extreme =>
    exact withTile (stationFanLinkRoute_internal_endpoint_lookup F lane exit extreme)
  | complement v positive exit =>
    exact withTile (complementStationRoute_internal_endpoint_lookup F v positive exit)
  | emptyStation v positive empty =>
    obtain ⟨edge, head, last, _⟩ := emptyStationRoute_draws_arc F v positive empty
    exact gridDrawing_indices_eq_of_drawn F edge head.symm last.symm
      (emptyStationRoute_arc_count F v positive empty) (beq_iff_eq.mpr rfl) hi hj
  | variableBridge v positive next =>
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let src : Fin a.size := ⟨24 * F.length + 2 * (relayNames F).length +
        2 * (2 * v.val + (!positive).toNat) + 1, by
      rw [Numbering.base_size]
      cases positive <;> simp <;> omega⟩
    obtain ⟨basic, _, alternate⟩ := Numbering.baseVariableBridge_basic
      (m := F.length) (r := (relayNames F).length) v positive next
    obtain ⟨edge, head, last, _⟩ := variableBridge_draws_arc F v positive next
    exact gridDrawing_indices_eq_of_drawn F edge head.symm last.symm
      (directedGraph_count_base_source F src basic alternate) (beq_iff_eq.mpr rfl) hi hj

/-- Coarse partition of classified edge occurrences for pairwise contact dispatch. -/
private inductive GridRouteClass (F : Formula n) (i : Fin (directedGraph F).edges.length)
    (r : Route) : Prop
  | checked (h : CheckedRoute F r)
  | internal (h : GridInternalRoute F i)
  | arm (h : GridColumnArmRoute F r)
  | relay (h : GridRelayConnector F r)
  | var (h : GridVariableConnector F r)

private theorem gridDrawing_classify_source (F : Formula n)
    (i : Fin (directedGraph F).edges.length) {x : ℕ} {r : Route}
    (kind : GridSourceRoute F x r) (source : (directedGraph F).edges[i.val].1 = x)
    (route : (gridDrawing F).routes.getD i.val [] = r) :
    GridRouteClass F i r := by
  cases kind with
  | clause c _ localRoute =>
    cases localRoute with
    | cap _ k _ => exact .checked (.cap c k)
    | bridge next => exact .checked (.clause c next)
    | turn last =>
      have nonempty := List.length_pos_iff.mp (Nat.zero_lt_of_lt c.isLt)
      exact .checked ((show F.length - 1 = c.val by omega) ▸ CheckedRoute.clauseTurn nonempty)
    | arm literal j _ k _ _ port tag _ =>
      exact .arm (ColumnArmJoin.exists_clause F j k c literal port tag false)
  | relay station _ localRoute =>
    cases localRoute with
    | columnArm j k east adjacent l lane port tag _ =>
      exact .arm (by simpa only [Bool.false_eq_true, ite_false, Bool.bne_false] using
        ColumnArmJoin.exists_relay F j k east adjacent l lane port tag.2 false)
    | fan lane _ => exact .var (.fanRelay lane false)
    | bridge j lane near _ => exact .relay (.bridge j lane near)
    | turn j next _ => exact .relay (.turn j next)
    | toStations _ =>
      have nonempty : F ≠ [] := by
        rintro rfl
        have hlt := station.isLt
        have h0 : (relayNames ([] : Formula n)).length = 0 := by simp [relay_count]
        omega
      exact .checked (.transfer nonempty)
  | station v positive _ localRoute =>
    cases localRoute with
    | complement => exact .var (.complement v positive false)
    | fan lane _ first => exact .var (.fanStation lane false first)
    | rail empty => exact .var (.emptyStation v positive empty)
    | bridge next => exact .var (.variableBridge v positive next)
    | returnArc _ _ => exact .checked .closing
  | column j l before after plan u localRoute =>
    cases localRoute with
    | internal _ v arc => exact .internal ⟨before, after, _, plan, u, v, arc, source, route⟩
    | clause port _ c literal _ _ tag _ =>
      exact .arm (ColumnArmJoin.exists_clause F j l c literal port tag true)
    | relay port lane k east adjacent tag _ =>
      exact .arm (ColumnArmJoin.exists_relay F j k east adjacent l lane port tag true)
  | fan lane before after plan u localRoute =>
    cases localRoute with
    | internal _ v arc => exact .internal ⟨before, after, _, plan, u, v, arc, source, route⟩
    | relay => exact .var (.fanRelay lane true)
    | next b adjacent same => exact .var (.fanNext lane b adjacent same)
    | station last => exact .var (.fanStation lane true last)
  | complement v before after plan u localRoute =>
    cases localRoute with
    | internal _ w arc => exact .internal ⟨before, after, _, plan, u, w, arc, source, route⟩
    | station positive => exact .var (.complement v positive true)

private theorem GridRouteClass.index_eq {F : Formula n}
    {i j : Fin (directedGraph F).edges.length}
    (cls : GridRouteClass F i ((gridDrawing F).routes.getD i.val []))
    (same : (gridDrawing F).routes.getD j.val [] = (gridDrawing F).routes.getD i.val []) :
    i = j := by
  cases cls with
  | checked h => exact h.index_eq rfl same
  | internal h =>
    exact gridDrawing_index_eq_of_added_endpoint F (Or.inl h.source_added)
      (congrArg List.head? same.symm) (congrArg List.getLast? same.symm)
  | arm h =>
    obtain ⟨a, eq⟩ := h
    exact gridDrawing_index_eq_of_added_endpoint F
      (gridDrawing_added_of_endpoint F i eq a.internal_endpoint_lookup)
      (congrArg List.head? same.symm) (congrArg List.getLast? same.symm)
  | relay h => exact h.index_eq rfl same
  | var h => exact h.index_eq rfl same

private theorem GridRouteClass.length_ge_two {F : Formula n}
    {i : Fin (directedGraph F).edges.length} {r : Route}
    (cls : GridRouteClass F i r) (hr : (gridDrawing F).routes.getD i.val [] = r) :
    2 ≤ r.length := by
  cases cls with
  | checked h =>
    cases h with
    | closing =>
      obtain ⟨start, finish⟩ := hostReturn_endpoints F
      by_cases hF : F.isEmpty <;> simp only [hF, ite_true, Bool.false_eq_true, ite_false] at finish
      · exact length_ge_two_of_endpoints_ne start finish fun eq =>
          (variableRailPoint_lt F (by omega) false true).ne (congrArg Prod.snd eq.symm)
      · exact length_ge_two_of_fst_ne start finish (by
          rw [variableRailPoint_column]
          omega)
    | transfer _ =>
      exact length_ge_two_of_fst_ne (relayToStations_endpoints F).1 (relayToStations_endpoints F).2
        (by
          rw [variableRailPoint_column]
          simp only [relayPoint, lastCol_val]
          omega)
    | clause _ _ => simp [clauseBridge]
    | clauseTurn _ => simp [clauseTurn]
    | cap c k =>
      exact List.length_reverse.symm ▸ sourceRoute_length_ge_two (placedClause_planar c.val) k.isLt
  | internal h =>
    obtain ⟨_, _, _, _, _, _, arc, _, trace⟩ := h
    exact (hr.symm.trans trace) ▸ arc.length_ge_two_of_subset subset_rfl
  | arm h =>
    obtain ⟨a, rfl⟩ := h
    cases he : a.exit <;>
      exact length_ge_two_of_arc_union _
        (by simpa only [he, Bool.false_eq_true, ite_false, ite_true] using a.route_spec.1)
  | relay h =>
    cases h with
    | bridge _ _ _ => split_ifs <;> simp [relayBridge]
    | turn j _ =>
      obtain ⟨start, finish⟩ := relayTurn_endpoints j.val (3 * F.length) (j.val % 2 == 0)
      exact length_ge_two_of_fst_ne start finish (by
        simp only [relayPoint]
        omega)
  | var h =>
    cases h with
    | fanRelay lane exit =>
      cases exit <;> exact length_ge_two_of_arc_union _ (fanRelayLinkRoute_draws_arc F lane _).2.2.1
    | fanNext lane b _ _ =>
      exact length_ge_two_of_arc_union (fanVariableEntryArc F b) (fanTileLinkRoute_support F lane b)
    | fanStation lane exit _ =>
      cases exit <;> exact length_ge_two_of_arc_union _ (stationFanLinkRoute_support F lane _)
    | complement _ _ exit =>
      cases exit <;> exact PlacedPatch.Arc.length_ge_two_of_subset _ subset_rfl
    | emptyStation _ _ _ => simp [emptyStationRoute]
    | variableBridge _ _ _ => simp [variableBridge]

/-- The endpoints of each directed arc are distinct. -/
theorem directedGraph_loopless (F : Formula n) {e : ℕ × ℕ}
    (he : e ∈ (directedGraph F).edges) : e.1 ≠ e.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨_, simple, _, _, kind⟩ := gridDrawing_route F hi
  obtain ⟨start, finish⟩ := gridDrawing_endpoints F hi
  intro loop
  have long := (gridDrawing_classify_source F ⟨i, hi⟩ kind rfl rfl).length_ge_two rfl
  have hne := List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide) long)
  have eq := start.trans (loop ▸ finish).symm
  rw [List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne, Option.some.injEq] at eq
  obtain ⟨a, ha⟩ := (List.Nodup.head_eq_getLast_iff hne simple.1).mp eq
  exact Nat.not_le_of_lt Nat.one_lt_two (long.trans_eq (congrArg List.length ha))

private theorem gridDrawing_contact (F : Formula n)
    {i j : Fin (directedGraph F).edges.length} (ne : i ≠ j) {p : ℝ × ℝ}
    (hp : p ∈ support ((gridDrawing F).routes.getD i.val []))
    (hq : p ∈ support ((gridDrawing F).routes.getD j.val [])) :
    let r := (gridDrawing F).routes.getD i.val []
    let s := (gridDrawing F).routes.getD j.val []
    SharedRouteEndpoint r s p := by
  intro r s
  have ir := (gridDrawing_route F i.isLt).2.2.2.2
  have jr := (gridDrawing_route F j.isLt).2.2.2.2
  have ci := gridDrawing_classify_source F i ir rfl rfl
  have cj := gridDrawing_classify_source F j jr rfl rfl
  match ci, cj with
  | .checked hr, _ => exact (hr.contact jr (fun eq => ne (hr.index_eq rfl eq)) hp hq).symm
  | _, .checked hs => exact hs.contact ir (fun eq => ne (hs.index_eq eq rfl)) hq hp
  | .internal hi, .internal hj => exact hi.contact ne hj hp hq
  | .internal hi, .arm hj => exact hi.contact_columnArm hj hp hq
  | .internal hi, .relay hj =>
    exact (Set.disjoint_left.mp (hi.disjoint_relayConnector hj) hq hp).elim
  | .internal hi, .var hj => exact (hi.contact_variable hj hq hp).symm
  | .arm hi, .internal hj => exact (hj.contact_columnArm hi hq hp).symm
  | .arm hi, .arm hj => exact GridColumnArmRoute.contact_of_joined ne hi hj hp hq
  | .arm hi, .relay hj => exact hi.contact_relayConnector hj hp hq
  | .arm hi, .var hj => exact (hj.contact_join hi hq hp).symm
  | .relay hi, .internal hj =>
    exact (Set.disjoint_left.mp (hj.disjoint_relayConnector hi) hp hq).elim
  | .relay hi, .arm hj => exact (hj.contact_relayConnector hi hq hp).symm
  | .relay hi, .relay hj => exact (ne (hi.index_eq rfl (hi.eq_of_contact hj hp hq).symm)).elim
  | .relay hi, .var hj =>
    obtain ⟨_, _, point, atR, atS⟩ := hj.contact_relayConnector hi hq hp
    exact ⟨_, point, atS, atR⟩
  | .var hi, .internal hj => exact hj.contact_variable hi hp hq
  | .var hi, .arm hj => exact hi.contact_join hj hp hq
  | .var hi, .relay hj =>
    obtain ⟨_, _, point, atR, atS⟩ := hi.contact_relayConnector hj hp hq
    exact ⟨_, point, atR, atS⟩
  | .var hi, .var hj =>
    rcases hi.contact_or_eq hj hp hq with same | contact
    · exact (ne (hi.index_eq rfl same.symm)).elim
    · exact contact

/-- The directed compiler's edge list has no repeated ordered arcs. -/
theorem directedGraph_edges_nodup (F : Formula n) : (directedGraph F).edges.Nodup := by
  apply List.nodup_iff_injective_getElem.mpr
  intro i j edgeEq
  exact (gridDrawing_classify_source F i (gridDrawing_route F i.isLt).2.2.2.2 rfl rfl).index_eq
    (gridDrawing_routes_eq_of_edge_eq F edgeEq).symm

/-- The concrete grid drawing of the routed Plesník construction is planar. -/
theorem gridDrawing_planar (F : Formula n) :
    (directedGraph F).IsPlanarOrthogonalDrawing (gridDrawing F) := by
  let G := directedGraph F
  let d := gridDrawing F
  have endpoint {i : ℕ} (hi : i < G.edges.length) {a : Point}
      (atEnd : let r := d.routes.getD i []; r.head? = some a ∨ r.getLast? = some a) :
      ∃ v ∈ G.vertices, (v = G.edges[i].1 ∨ v = G.edges[i].2) ∧
        G.drawingPosition d v = a := by
    obtain ⟨hu, hv⟩ := directedGraph_endpoints_declared F (List.getElem_mem hi)
    obtain ⟨start, finish⟩ := gridDrawing_endpoints F hi
    rcases atEnd with start' | finish'
    · exact ⟨_, hu, Or.inl rfl, Option.some.inj (start.symm.trans start')⟩
    · exact ⟨_, hv, Or.inr rfl, Option.some.inj (finish.symm.trans finish')⟩
  have contacts (i : ℕ) (hi : i < G.edges.length) (j : ℕ) (hj : j < G.edges.length)
      (ne : i ≠ j) (p : ℝ × ℝ) (hp : p ∈ support (d.routes.getD i []))
      (hq : p ∈ support (d.routes.getD j [])) :
      ∃ v ∈ G.vertices, (v = G.edges[i].1 ∨ v = G.edges[i].2) ∧
        (v = G.edges[j].1 ∨ v = G.edges[j].2) ∧ p = realPoint (G.drawingPosition d v) := by
    obtain ⟨a, rfl, hr, hs⟩ := gridDrawing_contact F
      (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (fun h => ne (congrArg Fin.val h)) hp hq
    obtain ⟨u, hu, ends, atA⟩ := endpoint hi hr
    obtain ⟨v, hv, ends', atA'⟩ := endpoint hj hs
    exact ⟨u, hu, ends, gridDrawing_position_inj F hu hv (atA.trans atA'.symm) ▸ ends',
      congrArg realPoint atA.symm⟩
  refine ⟨(gridDrawing_counts F).1, (gridDrawing_counts F).2, ?_, ?_,
    fun _ he => directedGraph_endpoints_declared F he, fun _ he => directedGraph_loopless F he,
    fun _ hi => Or.inl (gridDrawing_endpoints F hi),
    fun _ hi => (gridDrawing_route F hi).1, fun _ hi => (gridDrawing_route F hi).2.1, ?_, contacts⟩
  · rw [directedGraph_vertices, List.map_coe_finRange_eq_range]
    exact List.nodup_range
  · rw [gridDrawing_positions]
    exact gridVertexPositions_nodup F
  · intro i hi v hv hp
    obtain ⟨e, he, outgoing⟩ := directedGraph_has_outgoing F hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
    by_cases eq : i = j
    · subst eq
      exact Or.inl outgoing.symm
    · have head : (d.routes.getD j []).head? = some (G.drawingPosition d v) :=
        (gridDrawing_endpoints F hj).1.trans (by rw [outgoing])
      obtain ⟨w, hw, ends, _, same⟩ :=
        contacts i hi j hj eq _ hp (Or.inl ⟨_, List.mem_of_mem_head? head, rfl⟩)
      exact (gridDrawing_position_inj F hv hw (realPoint_injective same)) ▸ ends

end Cslib.Complexity.Plesnik.Layout
