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

The concrete route families rule out singleton routes. The exact endpoint lookups and
nonzero outdegrees reduce certification of the drawing to its pairwise route contacts.
The closing route, inter-clause bridges, and transfers between the clause, relay and
variable regions occur at unique indices and already have the required contacts.
Clause-cap arcs also have unique indices and the required contacts.

## Main definitions

* `CheckedRoute`: route families whose contacts with all listed routes are certified here.
* `GridVariableOuterConnector`: signed-station bridges and joins from the final relay column.

## Main results

* `directedGraph_loopless`: every numbered arc joins distinct vertices.
* `gridDrawing_existsUnique_hostReturn`: exactly one edge occurrence uses the closing route.
* `gridDrawing_existsUnique_relayToStations`: the lower transfer also occurs exactly once
  when the formula has a clause.
* `gridDrawing_existsUnique_clauseBridge`: each inter-clause bridge occurs exactly once.
* `gridDrawing_existsUnique_clauseTurn`: the turn to the first relay occurs exactly once
  when the formula has a clause.
* `gridDrawing_planar_of_routeContacts`: endpoint contacts of the remaining listed route pairs
  suffice for a planar orthogonal drawing of the numbered graph.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal
open Graph.OrthogonalDrawing (sourceRoute sourceRoute_length_ge_two sourceRoute_regular
  support_sourceRoute)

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

private theorem length_ge_two_of_listed_support {G : Graph} {d : Graph.OrthogonalDrawing}
    (hd : G.IsPlanarOrthogonalDrawing d) {i : ℕ} (hi : i < G.edges.length) {r : Route}
    (sub : support (d.routes.getD i []) ⊆ support r) : 2 ≤ r.length :=
  length_ge_two_of_support_subset (sourceRoute_regular hd hi).2.1
    (sourceRoute_length_ge_two hd hi) (support_sourceRoute G d i ▸ sub)

private theorem PlacedPatch.Arc.length_ge_two_of_subset {V : Type} {tile : PlacedPatch V}
    {u v : ℕ} (arc : tile.Arc u v) {r : Route} (sub : support arc.route ⊆ support r) :
    2 ≤ r.length := by
  obtain ⟨i, _, trace⟩ := arc.listedSupport
  exact length_ge_two_of_listed_support tile.planar i.isLt (trace ▸ sub)

private theorem length_ge_two_of_endpoints_ne {r : Route} {a b : Point}
    (start : r.head? = some a) (finish : r.getLast? = some b) (ne : a ≠ b) :
    2 ≤ r.length := by
  rcases r with _ | ⟨p, _ | ⟨q, r⟩⟩
  · simp at start
  · simp_all
  · simp

private theorem fanRelayLinkRoute_length_ge_two (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) : 2 ≤ (fanRelayLinkRoute F lane exit).length := by
  have trace := (fanRelayLinkRoute_draws_arc F lane exit).2.2.1
  cases exit
  · exact ((fanPatch F lane).entryArc (fanRelayPort F lane)).length_ge_two_of_subset
      (trace ▸ Set.subset_union_right)
  · exact ((fanPatch F lane).exitArc (fanRelayPort F lane)).length_ge_two_of_subset
      (trace ▸ Set.subset_union_right)

private theorem stationFanLinkRoute_length_ge_two (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) :
    2 ≤ (stationFanLinkRoute F lane exit).length := by
  have trace := stationFanLinkRoute_support F lane exit
  cases exit
  · exact (fanVariableEntryArc F lane).length_ge_two_of_subset
      (trace ▸ Set.subset_union_right)
  · exact (fanVariableExitArc F lane).length_ge_two_of_subset
      (trace ▸ Set.subset_union_right)

private theorem clauseSource_length_ge_two (F : Formula n) {c : Fin F.length}
    {u : Fin 24} {r : Route} (kind : ClauseSourceRoute F c u r) : 2 ≤ r.length := by
  cases kind with
  | cap _ i _ =>
    rw [List.length_reverse]
    exact sourceRoute_length_ge_two (placedClause_planar c.val) i.isLt
  | bridge _ => simp [clauseBridge]
  | turn _ => simp [clauseTurn]
  | arm literal j _ i _ _ port _ trace =>
    exact ((columnPatch F j i).entryArc port).length_ge_two_of_subset
      (trace ▸ Set.subset_union_right)

private theorem relaySource_length_ge_two (F : Formula n)
    {station : Fin (relayNames F).length} {exit : Bool} {r : Route}
    (kind : RelaySourceRoute F station exit r) : 2 ≤ r.length := by
  cases kind with
  | columnArm j _ _ _ i _ port _ trace =>
    exact ((columnPatch F j i).entryArc port).length_ge_two_of_subset
      (trace ▸ Set.subset_union_right)
  | fan lane _ => exact fanRelayLinkRoute_length_ge_two F lane false
  | bridge j lane _ _ => split_ifs <;> simp [relayBridge]
  | turn j _ _ =>
    obtain ⟨start, finish⟩ := relayTurn_endpoints j.val (3 * F.length) (j.val % 2 == 0)
    refine length_ge_two_of_endpoints_ne start finish fun eq => ?_
    have hx := congrArg Prod.fst eq
    simp only [relayPoint] at hx
    omega
  | toStations _ =>
    obtain ⟨start, finish⟩ := relayToStations_endpoints F
    refine length_ge_two_of_endpoints_ne start finish fun eq => ?_
    have hx := congrArg Prod.fst eq
    rw [variableRailPoint_column] at hx
    simp only [relayPoint, lastCol_val] at hx
    omega

private theorem complementStationRoute_length_ge_two (F : Formula n) (v : Fin (n + 1))
    (positive exit : Bool) : 2 ≤ (complementStationRoute F v positive exit).length := by
  let tile := complementPatch F v
  let port := complementPort F v positive
  cases exit
  · simpa [complementStationRoute, tile, port] using
      (tile.entryArc port).length_ge_two_of_subset subset_rfl
  · simpa [complementStationRoute, tile, port] using
      (tile.exitArc port).length_ge_two_of_subset subset_rfl

private theorem signedSource_length_ge_two (F : Formula n) {v : Fin (n + 1)}
    {positive exit : Bool} {r : Route} (kind : SignedVariableSourceRoute F v positive exit r) :
    2 ≤ r.length := by
  cases kind with
  | complement => exact complementStationRoute_length_ge_two F v positive false
  | fan lane _ _ => exact stationFanLinkRoute_length_ge_two F lane false
  | rail _ => simp [emptyStationRoute]
  | bridge _ => simp [variableBridge]
  | returnArc _ _ =>
    obtain ⟨start, finish⟩ := hostReturn_endpoints F
    apply length_ge_two_of_endpoints_ne start finish
    split_ifs
    · exact fun eq => (variableRailPoint_lt F (by omega) false true).ne (congrArg Prod.snd eq.symm)
    · intro eq
      have hx := congrArg Prod.fst eq
      rw [variableRailPoint_column] at hx
      simp at hx
      omega

private theorem columnSource_length_ge_two (F : Formula n) {j : Fin (columns F)}
    {i : Fin (column F j).length} {u : Fin (Numbering.added (columnPatch F j i).instruction)}
    {r : Route} (kind : ColumnTileSourceRoute F j i u r) : 2 ≤ r.length := by
  cases kind with
  | internal _ _ arc => exact arc.length_ge_two_of_subset subset_rfl
  | clause port _ _ _ _ _ _ trace =>
    exact ((columnPatch F j i).exitArc port).length_ge_two_of_subset
      (trace ▸ Set.subset_union_right)
  | relay port _ _ _ _ _ trace =>
    exact ((columnPatch F j i).exitArc port).length_ge_two_of_subset
      (trace ▸ Set.subset_union_right)

private theorem fanSource_length_ge_two (F : Formula n)
    {lane : Fin (grouped F).length} {u : Fin (Numbering.added (fanPatch F lane).instruction)}
    {r : Route} (kind : FanTileSourceRoute F lane u r) : 2 ≤ r.length := by
  cases kind with
  | internal _ _ arc => exact arc.length_ge_two_of_subset subset_rfl
  | relay => exact fanRelayLinkRoute_length_ge_two F lane true
  | next b _ _ =>
    exact (fanVariableEntryArc F b).length_ge_two_of_subset
      ((fanTileLinkRoute_support F lane b) ▸ Set.subset_union_right)
  | station _ => exact stationFanLinkRoute_length_ge_two F lane true

private theorem gridSourceRoute_length_ge_two (F : Formula n) {x : ℕ} {r : Route}
    (kind : GridSourceRoute F x r) : 2 ≤ r.length := by
  cases kind with
  | clause _ _ h => exact clauseSource_length_ge_two F h
  | relay _ _ h => exact relaySource_length_ge_two F h
  | station _ _ _ h => exact signedSource_length_ge_two F h
  | column _ _ _ _ _ _ h => exact columnSource_length_ge_two F h
  | fan _ _ _ _ _ h => exact fanSource_length_ge_two F h
  | complement v _ _ _ _ h =>
    cases h with
    | internal _ _ arc => exact arc.length_ge_two_of_subset subset_rfl
    | station positive => exact complementStationRoute_length_ge_two F v positive true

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
  exact ⟨start.trans (gridDrawing_position_lookup F hu), finish.trans
    (gridDrawing_position_lookup F hv)⟩

private theorem head_ne_last_of_long_nodup {r : Route} (long : 2 ≤ r.length)
    (nodup : r.Nodup) : r.head? ≠ r.getLast? := by
  have hne : r ≠ [] := fun h => by simp [h] at long
  intro eq
  rw [List.head?_eq_some_head hne, List.getLast?_eq_some_getLast hne, Option.some.injEq] at eq
  obtain ⟨a, ha⟩ := (List.Nodup.head_eq_getLast_iff hne nodup).mp eq
  simp [ha] at long

/-- The endpoints of each directed arc are distinct. -/
theorem directedGraph_loopless (F : Formula n) {e : ℕ × ℕ}
    (he : e ∈ (directedGraph F).edges) : e.1 ≠ e.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨_, simple, _, _, kind⟩ := gridDrawing_route F hi
  obtain ⟨start, finish⟩ := gridDrawing_endpoints F hi
  intro loop
  exact head_ne_last_of_long_nodup (gridSourceRoute_length_ge_two F kind) simple.1
    (start.trans (loop ▸ finish).symm)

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
  have nodup : (gridDrawing F).positions.Nodup := by
    rw [gridDrawing_positions]
    exact gridVertexPositions_nodup F
  have hi : u < (gridDrawing F).positions.length := by
    rw [gridDrawing_positions, length_gridVertexPositions]
    exact mem_listed_vertex.mp hu
  have hj : v < (gridDrawing F).positions.length := by
    rw [gridDrawing_positions, length_gridVertexPositions]
    exact mem_listed_vertex.mp hv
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
  have eq := gridDrawing_edge_eq_of_endpoint_lookups F j.isLt edge
    (head.symm.trans start) (last.symm.trans finish)
  have count := added.elim (fun src => directedGraph_count_added_arc F src edge)
    (fun dst => directedGraph_count_arc_to_added F dst edge)
  obtain ⟨_, _, unique⟩ := List.existsUnique_fin_of_countP_eq_one count
  exact (unique i (beq_iff_eq.mpr rfl)).trans (unique j (beq_iff_eq.mpr eq)).symm

private abbrev SharedRouteEndpoint (r s : Route) (p : ℝ × ℝ) : Prop :=
  ∃ a : Point, p = realPoint a ∧ (r.head? = some a ∨ r.getLast? = some a) ∧
    (s.head? = some a ∨ s.getLast? = some a)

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
      refine Or.inr ?_
      intro pair
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
      apply different (gridDrawing_index_eq_of_added_endpoint F (Or.inl added) ?_ ?_)
      · rw [hr, hs, r.start, s.start]
      · rw [hr, hs, r.finish, s.finish]
    · exact Or.inl (fun h => sameTile (Fin.ext h))
  obtain ⟨atTile, _, _, atR, atS, point⟩ :=
    placedPatches_arcs_contact F k.isLt l.isLt r s apart hp hq
  have tileEq : k = l := Fin.ext atTile
  subst l
  refine ⟨_, point, atR.imp ?_ ?_, atS.imp ?_ ?_⟩
  · intro eq
    rw [eq]
    exact r.start
  · intro eq
    rw [eq]
    exact r.finish
  · intro eq
    rw [eq]
    exact s.start
  · intro eq
    rw [eq]
    exact s.finish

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

private theorem GridInternalRoute.contact {F : Formula n}
    {i j : Fin (directedGraph F).edges.length} (different : i ≠ j)
    (hi : GridInternalRoute F i) (hj : GridInternalRoute F j) {p : ℝ × ℝ}
    (hp : p ∈ support ((gridDrawing F).routes.getD i.val []))
    (hq : p ∈ support ((gridDrawing F).routes.getD j.val [])) :
    SharedRouteEndpoint ((gridDrawing F).routes.getD i.val [])
      ((gridDrawing F).routes.getD j.val []) p := by
  obtain ⟨before, _, tile, plan, u, _, arc, label, trace⟩ := hi
  obtain ⟨_, _, other, otherPlan, _, _, otherArc, _, otherTrace⟩ := hj
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (show tile ∈ placedPatches F by simp [plan])
  obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp (show other ∈ placedPatches F by simp [otherPlan])
  have added : (Numbering.baseNumbering F.length (relayNames F).length n).size ≤
      (directedGraph F).edges[i.val].1 := by
    rw [label]
    dsimp only [tileVertexLabel]
    omega
  rw [trace] at hp
  rw [otherTrace] at hq
  rw [trace, otherTrace]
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
  have basic' : (numberedGraph F).enabled v false = true := (flags false).trans basic
  have alternate' : (numberedGraph F).enabled v true = false := (flags true).trans alternate
  rw [← label, Degree.directedGraph_count_outgoing]
  simp [basic', alternate']

private theorem directedGraph_count_hostReturn (F : Formula n) :
    (directedGraph F).edges.countP (fun e => e.1 == hostReturnSource F) = 1 := by
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  have size : a.size = hostReturnSource F + 1 := Numbering.base_size _ _ _
  let src : Fin a.size := ⟨a.size - 1, by omega⟩
  obtain ⟨basic, _, alternate⟩ := Numbering.baseReturn_basic F.length (relayNames F).length n
  have label : src.val = hostReturnSource F := by
    change a.size - 1 = _
    omega
  simpa only [label] using directedGraph_count_base_source F src basic alternate

private theorem directedGraph_count_relayExit (F : Formula n)
    (station : Fin (relayNames F).length) :
    (directedGraph F).edges.countP (fun e => e.1 == 24 * F.length + 2 * station.val + 1) = 1 := by
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  let src : Fin a.size := ⟨24 * F.length + 2 * station.val + 1, by
    rw [show a.size = _ from Numbering.base_size _ _ _]
    have := station.isLt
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
  rw [← label]
  exact directedGraph_count_relayExit F station

private theorem GridSourceRoute.eq_hostReturn_of_source {F : Formula n} {r : Route}
    (kind : GridSourceRoute F (hostReturnSource F) r) : r = hostReturn F := by
  generalize label : hostReturnSource F = u at kind
  cases kind with
  | clause c i _ =>
    have := c.isLt
    have := i.isLt
    dsimp only [hostReturnSource] at label
    omega
  | relay station exit _ =>
    have := station.isLt
    have hb : exit.toNat ≤ 1 := by cases exit <;> decide
    dsimp only [hostReturnSource] at label
    omega
  | station v positive exit route =>
    rw [hostReturnSource, Numbering.branchNumber_signedVariable] at label
    have := v.isLt
    cases route with
    | complement | fan | rail => cases positive <;> simp at label <;> omega
    | bridge next => cases positive <;> simp_all <;> omega
    | returnArc => rfl
  | column _ _ before _ _ i _ | fan _ before _ _ i _ | complement _ before _ _ i _ =>
    dsimp only [hostReturnSource, tileVertexLabel] at label
    rw [Numbering.base_size] at label
    omega

private theorem GridSourceRoute.eq_relayToStations_of_source {F : Formula n}
    (relays : 0 < (relayNames F).length) {r : Route}
    (kind : GridSourceRoute F (relayToStationsSource F) r) : r = relayToStations F := by
  generalize label : relayToStationsSource F = u at kind
  dsimp only [relayToStationsSource] at label
  cases kind with
  | clause c i _ =>
    have := c.isLt
    have := i.isLt
    omega
  | station v positive exit _ =>
    rw [Numbering.branchNumber_signedVariable] at label
    omega
  | column _ _ before _ _ i _ | fan _ before _ _ i _ | complement _ before _ _ i _ =>
    dsimp only [tileVertexLabel] at label
    rw [Numbering.base_size] at label
    omega
  | relay station exit route =>
    have final : exit = true ∧ station.val + 1 = (relayNames F).length := by
      cases exit
      · simp only [Bool.toNat_false, Nat.add_zero] at label
        omega
      · simp only [Bool.toNat_true] at label
        exact ⟨rfl, by omega⟩
    obtain ⟨rfl, atEnd⟩ := final
    cases route with
    | bridge j lane near source =>
      have beforeColumnEnd : station.val + 1 < (j.val + 1) * (3 * F.length) := by
        rw [source, Nat.add_mul, Nat.one_mul]
        split <;> omega
      have bound := Nat.mul_le_mul_right (3 * F.length) (Nat.succ_le_of_lt j.isLt)
      rw [← relay_count F] at bound
      exact ((beforeColumnEnd.trans_le bound).ne atEnd).elim
    | turn j next source =>
      have positive : 0 < 3 * F.length := by
        rw [relay_count F] at relays
        exact Nat.pos_of_mul_pos_left relays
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
  have kind := (gridDrawing_route F i.isLt).2.2.2.2
  rw [label] at kind
  have route := identify _ kind
  refine ⟨i, route, fun j hj => unique j (beq_iff_eq.mpr ?_)⟩
  obtain ⟨hi, _⟩ := directedGraph_endpoints_declared F (List.getElem_mem i.isLt)
  obtain ⟨hj', _⟩ := directedGraph_endpoints_declared F (List.getElem_mem j.isLt)
  have headI := (gridDrawing_endpoints F i.isLt).1
  have headJ := (gridDrawing_endpoints F j.isLt).1
  rw [route] at headI
  rw [hj] at headJ
  have same := gridDrawing_position_inj F hj' hi (Option.some.inj (headJ.symm.trans headI))
  exact same.trans label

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
    have := a.isLt
    omega⟩
  obtain ⟨basic, _, alternate⟩ :=
    Numbering.baseClauseBridge_basic (r := (relayNames F).length) (n := n) a
  exact directedGraph_count_base_source F src basic alternate

private theorem capGraph_source_ne_exit {e : ℕ × ℕ} (mem : e ∈ ThreeOr.capGraph.edges) :
    e.1 ≠ 17 := by
  rw [ThreeOr.capGraph_edges] at mem
  obtain ⟨u, _, arcs⟩ := List.mem_flatMap.mp mem
  obtain ⟨v, near, eq⟩ := List.mem_map.mp arcs
  have h := (ThreeOr.mem_capNext_iff u v).mp near
  rw [← eq]
  exact fun hu => h.1 (Fin.ext hu)

private theorem GridSourceRoute.eq_clauseConnector_of_source {F : Formula n}
    (a : Fin F.length) {r : Route} (kind : GridSourceRoute F (24 * a.val + 17) r) :
    r = if a.val + 1 < F.length then clauseBridge a.val else clauseTurn a.val := by
  generalize label : 24 * a.val + 17 = u at kind
  have ha := a.isLt
  cases kind with
  | clause c i route =>
    have hi := i.isLt
    have same : c = a := Fin.ext (by omega)
    subst c
    have exit : i.val = 17 := by omega
    cases route with
    | cap _ k source =>
      exact (capGraph_source_ne_exit (List.getElem_mem k.isLt) (source.trans exit)).elim
    | bridge next => rw [ite_eq_left next]
    | turn last => rw [ite_eq_right (by omega)]
    | arm literal _ _ _ _ _ _ _ _ =>
      have ne : ∀ l : Fin 3, (ThreeOr.site l).val ≠ 17 := by decide
      exact (ne literal exit).elim
  | relay _ _ _ => omega
  | station v positive exit _ =>
    rw [Numbering.branchNumber_signedVariable] at label
    omega
  | column _ _ before _ _ i _ | fan _ before _ _ i _ | complement _ before _ _ i _ =>
    dsimp only [tileVertexLabel] at label
    rw [Numbering.base_size] at label
    omega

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
  have last : a.val + 1 = F.length := Nat.sub_add_cancel pos
  exact gridDrawing_existsUnique_of_source_count F (directedGraph_count_clauseExit F a)
    fun _ kind => (kind.eq_clauseConnector_of_source a).trans (ite_eq_right (by omega))

private theorem gridDrawing_indices_eq_of_clauseCap (F : Formula n) (c : Fin F.length)
    (k : Fin ThreeOr.capGraph.edges.length) {i j : Fin (directedGraph F).edges.length}
    (hi : (gridDrawing F).routes.getD i.val [] =
      (sourceRoute ThreeOr.capGraph (placedClause c.val) k.val).reverse)
    (hj : (gridDrawing F).routes.getD j.val [] =
      (sourceRoute ThreeOr.capGraph (placedClause c.val) k.val).reverse) : i = j := by
  let e := ThreeOr.capGraph.edges[k.val]
  let u := 24 * c.val + e.1
  let v := 24 * c.val + e.2
  let cap := (sourceRoute ThreeOr.capGraph (placedClause c.val) k.val).reverse
  have listedCap : e ∈ ThreeOr.capGraph.edges := List.getElem_mem k.isLt
  rw [ThreeOr.capGraph_edges] at listedCap
  obtain ⟨a, _, ha⟩ := List.mem_flatMap.mp listedCap
  obtain ⟨b, hb, he⟩ := List.mem_map.mp ha
  have count : (directedGraph F).edges.countP (· == (u, v)) = 1 := by
    dsimp only [u, v]
    rw [← he]
    exact directedGraph_count_clause_cap_arc F c hb
  obtain ⟨_, _, unique⟩ := List.existsUnique_fin_of_countP_eq_one count
  obtain ⟨edge, _, _, head, last, _⟩ := clauseCapRoute_draws_arc F c k
  rw [← gridDrawing_positions] at head last
  have identify (t : Fin (directedGraph F).edges.length)
      (atCap : (gridDrawing F).routes.getD t.val [] = cap) :
      (directedGraph F).edges[t.val] = (u, v) :=
    gridDrawing_edge_eq_of_endpoint_lookups F t.isLt edge
      ((congrArg List.head? atCap).trans head) ((congrArg List.getLast? atCap).trans last)
  exact (unique i (beq_iff_eq.mpr (identify i hi))).trans
    (unique j (beq_iff_eq.mpr (identify j hj))).symm

/-- The closing route, clause bridges and caps, and host transfers whose contacts
with all other listed routes are already certified. -/
inductive CheckedRoute (F : Formula n) : Route → Prop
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

private theorem SharedRouteEndpoint.symm {r s : Route} {p : ℝ × ℝ}
    (contact : SharedRouteEndpoint r s p) : SharedRouteEndpoint s r p := by
  obtain ⟨q, point, atR, atS⟩ := contact
  exact ⟨q, point, atS, atR⟩

private theorem CheckedRoute.contact {F : Formula n} {t : Route}
    (connector : CheckedRoute F t) {u : ℕ} {r : Route}
    (kind : GridSourceRoute F u r) (ne : r ≠ t)
    {p : ℝ × ℝ} (hp : p ∈ support t) (hq : p ∈ support r) : SharedRouteEndpoint r t p := by
  cases connector with
  | closing => exact kind.hostReturn_contact ne hp hq
  | transfer nonempty =>
    have present : F.isEmpty = false := by cases F <;> simp_all
    exact kind.relayToStations_contact present ne hp hq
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
  have mem : tile ∈ placedPatches F := by simp [plan]
  rw [trace] at hp ⊢
  obtain ⟨q, point, atJoin, atArc⟩ := a.contact_internal mem arc hq hp
  refine ⟨q, point, atArc, ?_⟩
  split at atJoin
  · exact Or.inl atJoin
  · exact Or.inr atJoin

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
  by_cases h : exit = true
  · simp only [h, ite_true] at lookup
    exact Or.inl (recover hu start lookup ▸ fresh)
  · simp only [h] at lookup
    exact Or.inr (recover hw finish lookup ▸ fresh)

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
  · rw [ha] at hp
    rw [hb] at hq
    rw [ha, hb]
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
    have below : step < lanes := by dsimp only [step, lanes]; split <;> omega
    let rank := j.val * lanes + step
    have h : (j.val + 1) * lanes ≤ columns F * lanes :=
      Nat.mul_le_mul_right lanes j.isLt
    rw [Nat.add_mul, Nat.one_mul] at h
    let station : Fin (relayNames F).length := ⟨rank, by
      rw [relay_count]
      change j.val * lanes + step < columns F * lanes
      omega⟩
    obtain ⟨edge, ends⟩ := relayBridge_draws_arc F j lane near
    refine ⟨station, _, edge, ?_⟩
    dsimp only [station, rank, step, lanes]
    by_cases down : j.val % 2 = 0
    · simp only [down, ite_true, List.head?_reverse, List.getLast?_reverse] at ends ⊢
      exact ⟨ends.1.symm, ends.2.symm⟩
    · simp only [down, ite_false] at ends ⊢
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

private theorem gridDrawing_indices_eq_of_drawn_source (F : Formula n)
    {r : Route} {u v : ℕ} (edge : (u, v) ∈ (directedGraph F).edges)
    (head : r.head? = (gridVertexPositions F)[u]?)
    (last : r.getLast? = (gridVertexPositions F)[v]?)
    (count : (directedGraph F).edges.countP (fun e => e.1 == u) = 1)
    {i j : Fin (directedGraph F).edges.length}
    (hi : (gridDrawing F).routes.getD i.val [] = r)
    (hj : (gridDrawing F).routes.getD j.val [] = r) : i = j := by
  rw [← gridDrawing_positions] at head last
  have source (k : Fin (directedGraph F).edges.length)
      (atRoute : (gridDrawing F).routes.getD k.val [] = r) : (directedGraph F).edges[k.val].1 = u :=
    congrArg Prod.fst (gridDrawing_edge_eq_of_endpoint_lookups F k.isLt edge
      ((congrArg List.head? atRoute).trans head) ((congrArg List.getLast? atRoute).trans last))
  obtain ⟨_, _, unique⟩ := List.existsUnique_fin_of_countP_eq_one count
  exact (unique i (beq_iff_eq.mpr (source i hi))).trans
    (unique j (beq_iff_eq.mpr (source j hj))).symm

private theorem GridRelayConnector.index_eq {F : Formula n} {r : Route}
    (kind : GridRelayConnector F r) {i j : Fin (directedGraph F).edges.length}
    (hi : (gridDrawing F).routes.getD i.val [] = r)
    (hj : (gridDrawing F).routes.getD j.val [] = r) : i = j := by
  obtain ⟨station, _, edge, head, last⟩ := kind.at_relayExit
  exact gridDrawing_indices_eq_of_drawn_source F edge head last
    (directedGraph_count_relayExit F station) hi hj

private theorem gridDrawing_indices_eq_of_variableBridge (F : Formula n)
    (v : Fin (n + 1)) (positive : Bool) (next : v.val < n ∨ positive = true)
    {i j : Fin (directedGraph F).edges.length}
    (hi : (gridDrawing F).routes.getD i.val [] = variableBridge F (2 * v.val + (!positive).toNat))
    (hj : (gridDrawing F).routes.getD j.val [] = variableBridge F (2 * v.val + (!positive).toNat)) :
    i = j := by
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  let rank := 2 * v.val + (!positive).toNat
  let u := 24 * F.length + 2 * (relayNames F).length + 2 * rank + 1
  let src : Fin a.size := ⟨u, by
    rw [Numbering.base_size]
    have hv := v.isLt
    have bit : (!positive).toNat ≤ 1 := by cases positive <;> decide
    dsimp only [u, rank]
    omega⟩
  obtain ⟨basic, _, alternate⟩ := Numbering.baseVariableBridge_basic
    (m := F.length) (r := (relayNames F).length) v positive next
  obtain ⟨edge, head, last, _⟩ := variableBridge_draws_arc F v positive next
  exact gridDrawing_indices_eq_of_drawn_source F edge head.symm last.symm
    (directedGraph_count_base_source F src basic alternate) hi hj

private theorem GridRelayConnector.eq_of_contact {F : Formula n} {r s : Route}
    (a : GridRelayConnector F r) (b : GridRelayConnector F s) {p : ℝ × ℝ}
    (hp : p ∈ support r) (hq : p ∈ support s) : r = s := by
  cases a with
  | bridge i l near =>
    rw [relayBridge_support_oriented] at hp
    cases b with
    | bridge j k _ =>
      rw [relayBridge_support_oriented] at hq
      obtain ⟨eq, rfl⟩ := relayBridge_bridge_contact hp hq
      exact congrArg (fun t : ℕ => if t % 2 = 0 then (relayBridge t l).reverse
        else relayBridge t l) eq
    | turn j _ =>
      exact (Set.disjoint_left.mp
        (relayTurn_disjoint_bridge j.val i.val _ l _ near) hq hp).elim
  | turn i next =>
    cases b with
    | bridge j k near =>
      rw [relayBridge_support_oriented] at hq
      exact (Set.disjoint_left.mp
        (relayTurn_disjoint_bridge i.val j.val _ k _ near) hp hq).elim
    | turn j _ =>
      have pos : 0 < 3 * F.length := by
        have h := next.trans_le (columns_eq F).le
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
  rw [trace]
  exact connector.disjoint_patchArc (show tile ∈ placedPatches F by simp [plan]) arc

private theorem GridColumnArmRoute.contact_relayConnector {F : Formula n} {r s : Route}
    (arm : GridColumnArmRoute F r) (connector : GridRelayConnector F s) {p : ℝ × ℝ}
    (hp : p ∈ support r) (hq : p ∈ support s) : SharedRouteEndpoint r s p := by
  obtain ⟨a, rfl⟩ := arm
  obtain ⟨point, outer, atRelay⟩ := a.contact_relayConnector connector hp hq
  refine ⟨a.arm.outer, point, ?_, atRelay⟩
  split at outer
  · exact Or.inr outer
  · exact Or.inl outer

private theorem GridVariableConnector.contact_join {F : Formula n} {r s : Route}
    (connector : GridVariableConnector F r) (arm : GridColumnArmRoute F s) {p : ℝ × ℝ}
    (hp : p ∈ support r) (hq : p ∈ support s) : SharedRouteEndpoint r s p := by
  obtain ⟨a, rfl⟩ := arm
  obtain ⟨point, atR, atArm⟩ := connector.contact_columnArm a hp hq
  refine ⟨a.arm.outer, point, atR, ?_⟩
  split at atArm
  · exact Or.inr atArm
  · exact Or.inl atArm

private theorem GridVariableConnector.contact_relay {F : Formula n} {r s : Route}
    (connector : GridVariableConnector F r) (relay : GridRelayConnector F s) {p : ℝ × ℝ}
    (hp : p ∈ support r) (hq : p ∈ support s) : SharedRouteEndpoint r s p := by
  obtain ⟨_, _, point, atR, atS⟩ := connector.contact_relayConnector relay hp hq
  exact ⟨_, point, atR, atS⟩

private theorem gridDrawing_classify_source (F : Formula n)
    (i : Fin (directedGraph F).edges.length) {x : ℕ} {r : Route}
    (kind : GridSourceRoute F x r) (source : (directedGraph F).edges[i.val].1 = x)
    (route : (gridDrawing F).routes.getD i.val [] = r) :
    CheckedRoute F r ∨ (GridInternalRoute F i ∨ GridColumnArmRoute F r ∨ GridRelayConnector F r) ∨
      GridVariableConnector F r := by
  cases kind with
  | clause c u localRoute =>
    cases localRoute with
    | cap _ k _ => exact Or.inl (.cap c k)
    | bridge next => exact Or.inl (.clause c next)
    | turn last =>
      have nonempty := List.length_pos_iff.mp (Nat.zero_lt_of_lt c.isLt)
      have index : F.length - 1 = c.val := by omega
      exact Or.inl (index ▸ CheckedRoute.clauseTurn nonempty)
    | arm literal j _ k _ _ port tag _ =>
      exact Or.inr (Or.inl (Or.inr (Or.inl
        (ColumnArmJoin.exists_clause F j k c literal port tag false))))
  | relay station exit localRoute =>
    cases localRoute with
    | columnArm j k east adjacent l lane port tag _ =>
      exact Or.inr (Or.inl (Or.inr (Or.inl (by
        simpa only [Bool.false_eq_true, ite_false, Bool.bne_false] using
          ColumnArmJoin.exists_relay F j k east adjacent l lane port tag.2 false))))
    | fan lane _ => exact Or.inr (Or.inr (.fanRelay lane false))
    | bridge j lane near _ => exact Or.inr (Or.inl (Or.inr (Or.inr (.bridge j lane near))))
    | turn j next _ => exact Or.inr (Or.inl (Or.inr (Or.inr (.turn j next))))
    | toStations last =>
      have nonempty : F ≠ [] := by
        rintro rfl
        have noRelays : (relayNames ([] : Formula n)).length = 0 := by
          rw [relay_count, List.length_nil, Nat.mul_zero]
        omega
      exact Or.inl (.transfer nonempty)
  | station v positive exit localRoute =>
    cases localRoute with
    | complement => exact Or.inr (Or.inr (.complement v positive false))
    | fan lane _ first => exact Or.inr (Or.inr (.fanStation lane false first))
    | rail empty => exact Or.inr (Or.inr (.emptyStation v positive empty))
    | bridge next => exact Or.inr (Or.inr (.variableBridge v positive next))
    | returnArc _ _ => exact Or.inl .closing
  | column j l before after plan u localRoute =>
    cases localRoute with
    | internal u v arc =>
      exact Or.inr (Or.inl (Or.inl ⟨before, after, _, plan, u, v, arc, source, route⟩))
    | clause port _ c literal _ _ tag _ =>
      exact Or.inr (Or.inl (Or.inr (Or.inl
        (ColumnArmJoin.exists_clause F j l c literal port tag true))))
    | relay port lane k east adjacent tag _ =>
      exact Or.inr (Or.inl (Or.inr (Or.inl
        (ColumnArmJoin.exists_relay F j k east adjacent l lane port tag true))))
  | fan lane before after plan u localRoute =>
    cases localRoute with
    | internal u v arc =>
      exact Or.inr (Or.inl (Or.inl ⟨before, after, _, plan, u, v, arc, source, route⟩))
    | relay => exact Or.inr (Or.inr (.fanRelay lane true))
    | next b adjacent same => exact Or.inr (Or.inr (.fanNext lane b adjacent same))
    | station last => exact Or.inr (Or.inr (.fanStation lane true last))
  | complement v before after plan u localRoute =>
    cases localRoute with
    | internal u w arc =>
      exact Or.inr (Or.inl (Or.inl ⟨before, after, _, plan, u, w, arc, source, route⟩))
    | station positive => exact Or.inr (Or.inr (.complement v positive true))

private theorem GridInternalRoute.contact_variable {F : Formula n}
    {i : Fin (directedGraph F).edges.length} (internal : GridInternalRoute F i)
    {r : Route} (connector : GridVariableConnector F r) {p : ℝ × ℝ}
    (hp : p ∈ support r) (hq : p ∈ support ((gridDrawing F).routes.getD i.val [])) :
    SharedRouteEndpoint r ((gridDrawing F).routes.getD i.val []) p := by
  obtain ⟨_, _, tile, plan, _, _, arc, _, trace⟩ := internal
  have mem : tile ∈ placedPatches F := by simp [plan]
  rw [trace] at hq ⊢
  exact connector.contact_internal mem arc hp hq

private theorem gridDrawing_contact_or_remaining (F : Formula n)
    {i j : Fin (directedGraph F).edges.length} (ne : i ≠ j) {p : ℝ × ℝ}
    (hp : p ∈ support ((gridDrawing F).routes.getD i.val []))
    (hq : p ∈ support ((gridDrawing F).routes.getD j.val [])) :
    let r := (gridDrawing F).routes.getD i.val []
    let s := (gridDrawing F).routes.getD j.val []
    (¬CheckedRoute F r → ¬CheckedRoute F s →
      GridVariableConnector F r → GridVariableConnector F s → SharedRouteEndpoint r s p) →
      SharedRouteEndpoint r s p := by
  intro r s variableContacts
  have ir := (gridDrawing_route F i.isLt).2.2.2.2
  have jr := (gridDrawing_route F j.isLt).2.2.2.2
  by_cases hr : CheckedRoute F r
  · have apart : s ≠ r := fun eq => ne (hr.index_eq rfl eq)
    exact (hr.contact jr apart hp hq).symm
  · by_cases hs : CheckedRoute F s
    · have apart : r ≠ s := fun eq => hr (eq.symm ▸ hs)
      exact hs.contact ir apart hq hp
    · rcases (gridDrawing_classify_source F i ir rfl rfl).resolve_left hr with left | connector
      · rcases (gridDrawing_classify_source F j jr rfl rfl).resolve_left hs
          with right | variable'
        · rcases left with internal | arm | relay <;> rcases right with internal' | arm' | relay'
          · exact internal.contact ne internal' hp hq
          · exact internal.contact_columnArm arm' hp hq
          · exact (Set.disjoint_left.mp (internal.disjoint_relayConnector relay') hq hp).elim
          · exact (internal'.contact_columnArm arm hq hp).symm
          · exact GridColumnArmRoute.contact_of_joined ne arm arm' hp hq
          · exact arm.contact_relayConnector relay' hp hq
          · exact (Set.disjoint_left.mp (internal'.disjoint_relayConnector relay) hp hq).elim
          · exact (arm'.contact_relayConnector relay hq hp).symm
          · exact (ne (relay.index_eq rfl ((relay.eq_of_contact relay' hp hq).symm))).elim
        · rcases left with internal | arm | relay
          · exact (internal.contact_variable variable' hq hp).symm
          · exact (variable'.contact_join arm hq hp).symm
          · exact (variable'.contact_relay relay hq hp).symm
      · rcases (gridDrawing_classify_source F j jr rfl rfl).resolve_left hs
          with (internal' | arm' | relay') | variable'
        · exact internal'.contact_variable connector hp hq
        · exact connector.contact_join arm' hp hq
        · exact connector.contact_relay relay' hp hq
        · exact variableContacts hr hs connector variable'

/-- The host bridge between signed stations or the jog from a final relay to the fan. -/
inductive GridVariableOuterConnector (F : Formula n) : Route → Prop
  /-- The host-cycle bridge between two consecutive signed stations. -/
  | bridge (v : Fin (n + 1)) (positive : Bool) (next : v.val < n ∨ positive = true) :
      GridVariableOuterConnector F (variableBridge F (2 * v.val + (!positive).toNat))
  /-- The join between a final relay vertex and its corresponding fan tile. -/
  | fanRelay (lane : Fin (grouped F).length) (exit : Bool) :
      GridVariableOuterConnector F (fanRelayLinkRoute F lane exit)

private theorem GridVariableOuterConnector.index_eq {F : Formula n} {r : Route}
    (kind : GridVariableOuterConnector F r) {i j : Fin (directedGraph F).edges.length}
    (hi : (gridDrawing F).routes.getD i.val [] = r)
    (hj : (gridDrawing F).routes.getD j.val [] = r) : i = j := by
  cases kind with
  | bridge v positive next => exact gridDrawing_indices_eq_of_variableBridge F v positive next hi hj
  | fanRelay lane exit =>
    have added := gridDrawing_added_of_endpoint F i hi
      (fanRelayLinkRoute_internal_endpoint_lookup F lane exit)
    have same := hi.trans hj.symm
    exact gridDrawing_index_eq_of_added_endpoint F added
      (congrArg List.head? same) (congrArg List.getLast? same)

private theorem GridVariableOuterConnector.contact {F : Formula n} {r s : Route}
    (outer : GridVariableOuterConnector F r) (connector : GridVariableConnector F s)
    (different : r ≠ s) {p : ℝ × ℝ} (hp : p ∈ support r) (hq : p ∈ support s) :
    SharedRouteEndpoint r s p := by
  cases outer with
  | bridge v positive next => exact connector.contact_bridge _ different hp hq
  | fanRelay lane exit =>
    exact (Set.disjoint_left.mp (connector.disjoint_fanRelay lane exit different) hp hq).elim

private theorem gridDrawing_variable_contact_or_remaining (F : Formula n)
    {i j : Fin (directedGraph F).edges.length} (ne : i ≠ j) {p : ℝ × ℝ} :
    let r := (gridDrawing F).routes.getD i.val []
    let s := (gridDrawing F).routes.getD j.val []
    GridVariableConnector F r → GridVariableConnector F s →
    p ∈ support r → p ∈ support s →
    (¬GridVariableOuterConnector F r → ¬GridVariableOuterConnector F s →
      SharedRouteEndpoint r s p) →
    SharedRouteEndpoint r s p := by
  intro r s kindR kindS hp hq remaining
  by_cases hR : GridVariableOuterConnector F r
  · exact hR.contact kindS (fun eq => ne (hR.index_eq rfl eq.symm)) hp hq
  · by_cases hS : GridVariableOuterConnector F s
    · exact (hS.contact kindR (fun eq => ne (hS.index_eq eq.symm rfl)) hq hp).symm
    · exact remaining hR hS

/-- A planar drawing follows from endpoint contacts between distinct variable connectors
after excluding pairs involving a `CheckedRoute`, a signed-station bridge, or a join
from a final relay. The proof handles all other pairs. -/
theorem gridDrawing_planar_of_routeContacts (F : Formula n)
    (routeContacts : ∀ (i j : Fin (directedGraph F).edges.length), i ≠ j →
      let r := (gridDrawing F).routes.getD i.val []
      let s := (gridDrawing F).routes.getD j.val []
      ¬CheckedRoute F r → ¬CheckedRoute F s →
      GridVariableConnector F r → GridVariableConnector F s →
      ¬GridVariableOuterConnector F r → ¬GridVariableOuterConnector F s →
      ∀ p ∈ support r, p ∈ support s → ∃ a : Point,
        p = realPoint a ∧ (r.head? = some a ∨ r.getLast? = some a) ∧
          (s.head? = some a ∨ s.getLast? = some a)) :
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
    let r := d.routes.getD i []
    let s := d.routes.getD j []
    have atEnds : SharedRouteEndpoint r s p := by
      have indices : (⟨i, hi⟩ : Fin G.edges.length) ≠ ⟨j, hj⟩ := fun h => ne (congrArg Fin.val h)
      apply gridDrawing_contact_or_remaining F indices hp hq
      intro hr hs connector other
      apply gridDrawing_variable_contact_or_remaining F indices connector other hp hq
      exact fun inside inside' =>
        routeContacts ⟨i, hi⟩ ⟨j, hj⟩ indices hr hs connector other inside inside' p hp hq
    obtain ⟨a, rfl, hr, hs⟩ := atEnds
    obtain ⟨u, hu, ends, atA⟩ := endpoint hi hr
    obtain ⟨v, hv, ends', atA'⟩ := endpoint hj hs
    have same := gridDrawing_position_inj F hu hv (atA.trans atA'.symm)
    exact ⟨u, hu, ends, same ▸ ends', congrArg realPoint atA.symm⟩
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
    · subst j
      exact Or.inl outgoing.symm
    · have head : (d.routes.getD j []).head? = some (G.drawingPosition d v) :=
        (gridDrawing_endpoints F hj).1.trans (by rw [outgoing])
      have hq : realPoint (G.drawingPosition d v) ∈ support (d.routes.getD j []) :=
        Or.inl ⟨_, List.mem_of_mem_head? head, rfl⟩
      obtain ⟨w, hw, ends, _, same⟩ := contacts i hi j hj eq _ hp hq
      exact (gridDrawing_position_inj F hv hw (realPoint_injective same)) ▸ ends

end Cslib.Complexity.Plesnik.Layout
