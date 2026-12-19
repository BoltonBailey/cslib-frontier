/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes
public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Translate
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.List.GetD

/-!
# Coordinate bounds for Plesník's grid routes

The caps, relay columns and signed stations occupy a common rectangle. The outer return sets
its left, lower, and upper boundaries, and the complement tiles set its right boundary.
The drawing selects routes noncomputably. Proving geometric separation is a further step
toward a planar embedding.

## Main definitions

* `gridRectangle`: the closed rectangle containing the placed vertices and routes.
* `gridDrawing`: the numbered positions and one classified route per listed arc.

## Main results

* `GridSourceRoute.support_subset_gridRectangle`: the full real support of any classified route
  lies in the rectangle.
* `gridDrawing_fits`: translation by `(6, 2)` gives a nonnegative grid whose side lengths
  are linear in the clause and variable counts.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal

variable {n : ℕ}

/-- The coordinate rectangle containing the placed vertices and complete route supports. -/
@[expose] def gridRectangle (F : Formula n) : Set (ℝ × ℝ) :=
  Set.Icc (-6) (288 * (F.length : ℝ) + 100) ×ˢ
    Set.Icc (-2) (60 * (F.length : ℝ) + 40 * (n : ℝ) + 37)

private theorem realPoint_mem_gridRectangle_iff (F : Formula n) (p : Point) :
    realPoint p ∈ gridRectangle F ↔ -6 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 100 : ℕ) ∧
      -2 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n + 37 : ℕ) := by
  change (((-6 : ℝ) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 288 * (F.length : ℝ) + 100) ∧
    (-2 : ℝ) ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 60 * (F.length : ℝ) + 40 * (n : ℝ) + 37) ↔ _
  norm_cast
  exact and_assoc

private theorem support_in_gridRectangle (F : Formula n) {r : Route}
    (bounds : ∀ q ∈ r, -6 ≤ q.1 ∧ q.1 ≤ (288 * F.length + 100 : ℕ) ∧
      -2 ≤ q.2 ∧ q.2 ≤ (60 * F.length + 40 * n + 37 : ℕ)) :
    support r ⊆ gridRectangle F :=
  support_subset_rectangle fun p hp => (realPoint_mem_gridRectangle_iff F p).mpr (bounds p hp)

private theorem tileArc_support_in_gridRectangle (F : Formula n) {tile : PlacedPatch (Name F)}
    (mem : tile ∈ placedPatches F) {u v : ℕ} (arc : tile.Arc u v) :
    support arc.route ⊆ gridRectangle F := by
  obtain ⟨r, used, supportEq⟩ := arc.supporting_route
  rw [supportEq]
  apply support_in_gridRectangle
  intro q hq
  have h := (placedPatch_fits F mem).2 r used q hq
  omega

private theorem relayColumn_right_le (F : Formula n) (j : Fin (columns F)) :
    (47 * (j.val : ℝ) + 47) ≤ 288 * (F.length : ℝ) + 100 := by
  have hj : j.val < 2 * (3 * F.length) + 1 := (columns_eq F) ▸ j.isLt
  exact_mod_cast (show 47 * j.val + 47 ≤ 288 * F.length + 100 by omega)

private theorem laneHeight_le_gridTop (F : Formula n) {row : ℕ}
    (bound : row < 3 * F.length) (upper : Bool) :
    (laneHeight row upper : ℝ) ≤ 60 * (F.length : ℝ) + 40 * (n : ℝ) + 37 := by
  cast_linarith only [laneHeight_lt_of_lt bound upper]

private theorem clauseArm_support_in_gridRectangle (F : Formula n) (c : Fin F.length)
    (literal : Fin 3) (upper : Bool) :
    support (clauseArm c.val literal upper) ⊆ gridRectangle F := by
  intro p hp
  obtain ⟨hy, xl, xu⟩ := clauseArm_support hp
  have lane : 3 * c.val + literal.val < 3 * F.length := by omega
  simp only [gridRectangle, Set.mem_prod, Set.mem_Icc]
  exact ⟨⟨by linarith only [xl], by cast_linarith only [xu]⟩,
    ⟨by cast_linarith only [hy], hy.symm ▸ laneHeight_le_gridTop F lane upper⟩⟩

private theorem relayArm_support_in_gridRectangle (F : Formula n) (k : Fin (columns F))
    (row : ℕ) (bound : row < 3 * F.length) (upper east : Bool) :
    support (relayArm k.val row upper east) ⊆ gridRectangle F := by
  intro p hp
  obtain ⟨xl, xu, hy⟩ := relayArm_bounds hp
  simp only [gridRectangle, Set.mem_prod, Set.mem_Icc]
  cases east <;> simp only [Bool.false_eq_true, ite_false, ite_true] at xl xu <;>
    exact ⟨⟨by cast_linarith only [xl], by linarith only [xu, relayColumn_right_le F k]⟩,
      ⟨by cast_linarith only [hy], hy.symm ▸ laneHeight_le_gridTop F bound upper⟩⟩

private theorem relayBridge_support_in_gridRectangle (F : Formula n) (j : Fin (columns F))
    (lane : ℕ) (bound : lane + 1 < 3 * F.length) :
    support (relayBridge j.val lane) ⊆ gridRectangle F := by
  intro p hp
  obtain ⟨hx, yl, yu⟩ := relayBridge_bounds hp
  simp only [gridRectangle, Set.mem_prod, Set.mem_Icc, hx]
  exact ⟨⟨by cast_linarith only, by linarith only [relayColumn_right_le F j]⟩,
    ⟨by cast_linarith only [yl], yu.trans (laneHeight_le_gridTop F bound false)⟩⟩

private theorem fanRelayLink_support_in_gridRectangle (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) :
    support (fanRelayLinkRoute F lane exit) ⊆ gridRectangle F := by
  have trace := (fanRelayLinkRoute_draws_arc F lane exit).2.2.1
  have mem : fanPatch F lane ∈ placedPatches F := by
    obtain ⟨before, _, plan, _, _⟩ := placedPatches_split_fan F lane
    exact plan ▸ List.mem_append_right before List.mem_cons_self
  have jog : support (fanRoute F lane !exit) ⊆ gridRectangle F := by
    apply support_in_gridRectangle
    intro p hp
    have h := fanRoute_fits F lane (!exit) hp
    omega
  rw [trace, Set.union_subset_iff]
  refine ⟨jog, ?_⟩
  cases exit <;> apply tileArc_support_in_gridRectangle F mem

private theorem clauseSource_support_in_gridRectangle (F : Formula n) {c : Fin F.length}
    {u : Fin 24} {r : Route} (kind : ClauseSourceRoute F c u r) :
    support r ⊆ gridRectangle F := by
  cases kind with
  | cap _ i _ =>
    have hi : i.val < (placedClause c.val).routes.length :=
      (placedClause_planar c.val).edgeCount.symm ▸ i.isLt
    rw [support_reverse, Graph.OrthogonalDrawing.support_sourceRoute, List.getD_eq_getElem _ _ hi]
    intro p hp
    obtain ⟨⟨xl, xu⟩, yl, yu⟩ := placedClause_band c.val (List.getElem_mem hi) hp
    simp only [gridRectangle, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨by linarith only [xl], by cast_linarith only [xu]⟩,
      ⟨by cast_linarith only [yl], by cast_linarith only [yu, c.isLt]⟩⟩
  | bridge next =>
    intro p hp
    obtain ⟨hx, yl, yu⟩ := clauseBridge_support hp
    simp only [gridRectangle, Set.mem_prod, Set.mem_Icc, hx]
    exact ⟨⟨by norm_num, by cast_linarith only⟩,
      ⟨by cast_linarith only [yl], by cast_linarith only [yu, next]⟩⟩
  | turn last =>
    intro p hp
    obtain ⟨_, ⟨xl, xu⟩, yl, yu⟩ := clauseTurn_support hp
    simp only [gridRectangle, Set.mem_prod, Set.mem_Icc]
    exact ⟨⟨by linarith only [xl], by cast_linarith only [xu]⟩,
      ⟨by cast_linarith only [yl], by cast_linarith only [yu, last]⟩⟩
  | arm literal j _ i _ _ port _ trace =>
    rw [trace, Set.union_subset_iff]
    exact ⟨clauseArm_support_in_gridRectangle F c literal false,
      tileArc_support_in_gridRectangle F (columnPatch_mem F j i)
        ((columnPatch F j i).entryArc port)⟩

private theorem relaySource_support_in_gridRectangle (F : Formula n)
    {station : Fin (relayNames F).length} {exit : Bool} {r : Route}
    (kind : RelaySourceRoute F station exit r) : support r ⊆ gridRectangle F := by
  cases kind with
  | columnArm j k east _ i lane port _ trace =>
    rw [trace, Set.union_subset_iff]
    exact ⟨relayArm_support_in_gridRectangle F k _ (columnLane_lt F j i lane) _ _,
      tileArc_support_in_gridRectangle F (columnPatch_mem F j i)
        ((columnPatch F j i).entryArc port)⟩
  | fan lane _ => exact fanRelayLink_support_in_gridRectangle F lane false
  | bridge j lane near _ =>
    split_ifs <;>
      simpa only [support_reverse] using relayBridge_support_in_gridRectangle F j lane near
  | turn j next _ =>
    have hj : j.val + 1 < 2 * (3 * F.length) + 1 := (columns_eq F) ▸ next
    apply support_in_gridRectangle
    intro p hp
    have bound := relayTurn_point_bounds (by omega) hp
    split_ifs at bound <;> omega
  | toStations _ =>
    apply support_in_gridRectangle
    intro p hp
    have h := relayToStations_point_bounds F hp
    rw [variableRailPoint_column] at h
    have left : 0 ≤ (relayPoint (lastCol F).val 0 false).1 := by
      simp [relayPoint]
      omega
    omega

private theorem signedSource_support_in_gridRectangle (F : Formula n) {v : Fin (n + 1)}
    {positive exit : Bool} {r : Route} (kind : SignedVariableSourceRoute F v positive exit r) :
    support r ⊆ gridRectangle F := by
  apply support_in_gridRectangle
  intro p hp
  cases kind with
  | complement =>
    have h := (complementStationRoute_valid F v positive false).2.2 p hp
    omega
  | fan lane _ _ =>
    have h := stationFanLinkRoute_point_bounds F lane false hp
    omega
  | rail _ =>
    have h := emptyStationRoute_point_bounds F
      ⟨2 * v.val + (!positive).toNat, by cases positive <;> simp <;> omega⟩ hp
    omega
  | bridge next =>
    have h := variableBridge_point_bounds F
      ⟨2 * v.val + (!positive).toNat, by
        cases positive <;> simp_all
        omega⟩ hp
    omega
  | returnArc _ _ =>
    have h := hostReturn_point_bounds F hp
    omega

private theorem columnSource_support_in_gridRectangle (F : Formula n) {j : Fin (columns F)}
    {i : Fin (column F j).length} {u : Fin (Numbering.added (columnPatch F j i).instruction)}
    {r : Route} (kind : ColumnTileSourceRoute F j i u r) :
    support r ⊆ gridRectangle F := by
  have mem := columnPatch_mem F j i
  cases kind with
  | internal _ _ arc => exact tileArc_support_in_gridRectangle F mem arc
  | clause port _ c literal _ _ _ trace =>
    rw [trace, Set.union_subset_iff]
    exact ⟨clauseArm_support_in_gridRectangle F c literal true,
      tileArc_support_in_gridRectangle F mem ((columnPatch F j i).exitArc port)⟩
  | relay port lane k east _ _ trace =>
    rw [trace, Set.union_subset_iff]
    exact ⟨relayArm_support_in_gridRectangle F k _ (columnLane_lt F j i lane) _ _,
      tileArc_support_in_gridRectangle F mem ((columnPatch F j i).exitArc port)⟩

private theorem fanSource_support_in_gridRectangle (F : Formula n)
    {lane : Fin (grouped F).length} {u : Fin (Numbering.added (fanPatch F lane).instruction)}
    {r : Route} (mem : fanPatch F lane ∈ placedPatches F) (kind : FanTileSourceRoute F lane u r) :
    support r ⊆ gridRectangle F := by
  cases kind with
  | internal _ _ arc => exact tileArc_support_in_gridRectangle F mem arc
  | relay => exact fanRelayLink_support_in_gridRectangle F lane true
  | next b _ _ =>
    apply support_in_gridRectangle
    intro p hp
    have h := fanTileLinkRoute_point_bounds F lane b hp
    omega
  | station _ =>
    apply support_in_gridRectangle
    intro p hp
    have h := stationFanLinkRoute_point_bounds F lane true hp
    omega

private theorem complementSource_support_in_gridRectangle (F : Formula n) {v : Fin (n + 1)}
    {u : Fin (Numbering.added (complementPatch F v).instruction)} {r : Route}
    (mem : complementPatch F v ∈ placedPatches F) (kind : ComplementTileSourceRoute F v u r) :
    support r ⊆ gridRectangle F := by
  cases kind with
  | internal _ _ arc => exact tileArc_support_in_gridRectangle F mem arc
  | station positive =>
    apply support_in_gridRectangle
    intro p hp
    have h := (complementStationRoute_valid F v positive true).2.2 p hp
    omega

/-- Every real point of each classified route lies in the common coordinate rectangle. -/
theorem GridSourceRoute.support_subset_gridRectangle {F : Formula n} {x : ℕ} {r : Route}
    (kind : GridSourceRoute F x r) : support r ⊆ gridRectangle F := by
  cases kind with
  | clause _ _ h => exact clauseSource_support_in_gridRectangle F h
  | relay _ _ h => exact relaySource_support_in_gridRectangle F h
  | station _ _ _ h => exact signedSource_support_in_gridRectangle F h
  | column _ _ _ _ _ _ h => exact columnSource_support_in_gridRectangle F h
  | fan _ before _ plan _ h =>
    exact fanSource_support_in_gridRectangle F (plan ▸ List.mem_append_right before
      List.mem_cons_self) h
  | complement _ before _ plan _ h =>
    exact complementSource_support_in_gridRectangle F (plan ▸ List.mem_append_right before
      List.mem_cons_self) h

/-- The numbered positions and a classified orthogonal route for each listed arc, in edge order. -/
noncomputable def gridDrawing (F : Formula n) : Graph.OrthogonalDrawing :=
  ⟨gridVertexPositions F, (List.finRange (directedGraph F).edges.length).map fun i =>
    Classical.choose (gridSource_draws_arc F (List.getElem_mem i.isLt))⟩

/-- The selected drawing uses the placed vertices in their numbered order. -/
theorem gridDrawing_positions (F : Formula n) :
    (gridDrawing F).positions = gridVertexPositions F := by
  simp only [gridDrawing]

/-- The common drawing has exactly one position and one route per graph-list entry. -/
theorem gridDrawing_counts (F : Formula n) :
    (gridDrawing F).positions.length = (directedGraph F).vertices.length ∧
      (gridDrawing F).routes.length = (directedGraph F).edges.length := by
  constructor
  · simp [gridDrawing_positions, directedGraph_vertices, length_gridVertexPositions]
  · simp [gridDrawing]

/-- The selected route is simple and orthogonal, joins the numbered endpoints in arc order,
and follows the source-specific layout. -/
theorem gridDrawing_route (F : Formula n) {i : ℕ} (hi : i < (directedGraph F).edges.length) :
    let e := (directedGraph F).edges[i]
    let r := (gridDrawing F).routes.getD i []
    IsOrthogonal r ∧ IsSimple r ∧
      r.head? = (gridDrawing F).positions[e.1]? ∧
      r.getLast? = (gridDrawing F).positions[e.2]? ∧ GridSourceRoute F e.1 r := by
  dsimp only [gridDrawing]
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_finRange]
  exact Classical.choose_spec (gridSource_draws_arc F (List.getElem_mem hi))

/-- Equal ordered edges select the same route in the grid drawing. -/
theorem gridDrawing_routes_eq_of_edge_eq (F : Formula n)
    {i j : Fin (directedGraph F).edges.length}
    (same : (directedGraph F).edges[i.val] = (directedGraph F).edges[j.val]) :
    (gridDrawing F).routes.getD i.val [] = (gridDrawing F).routes.getD j.val [] := by
  dsimp only [gridDrawing]
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getD_eq_getElem _ _ (by simp [j.isLt])]
  simp only [List.getElem_map, List.getElem_finRange]
  let select (e : {e : ℕ × ℕ // e ∈ (directedGraph F).edges}) : Route :=
    Classical.choose (gridSource_draws_arc F (x := e.val.1) (y := e.val.2) e.property)
  let a : {e // e ∈ (directedGraph F).edges} := ⟨_, List.getElem_mem i.isLt⟩
  let b : {e // e ∈ (directedGraph F).edges} := ⟨_, List.getElem_mem j.isLt⟩
  change select a = select b
  exact congrArg select (show a = b from Subtype.ext same)

/-- Translating the drawing by `(6, 2)` puts it on a nonnegative grid with both side lengths
linear in the clause and variable counts. -/
theorem gridDrawing_fits (F : Formula n) :
    Graph.drawingFits ((gridDrawing F).translate (6, 2))
      (288 * F.length + 106) (60 * F.length + 40 * n + 39) := by
  have shift {p : Point} (bounds : -6 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 100 : ℕ) ∧
      -2 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n + 37 : ℕ)) :
      let q := p + ((6, 2) : Point)
      0 ≤ q.1 ∧ q.1 ≤ (288 * F.length + 106 : ℕ) ∧
        0 ≤ q.2 ∧ q.2 ≤ (60 * F.length + 40 * n + 39 : ℕ) := by
    simp only [Prod.fst_add, Prod.snd_add]
    omega
  constructor
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    rw [gridDrawing_positions] at hp
    apply shift
    have := gridVertexPositions_bounds F hp
    omega
  · intro s hs q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have hi' := (gridDrawing_counts F).2 ▸ hi
    have route := (gridDrawing_route F hi').2.2.2.2
    rw [List.getD_eq_getElem _ _ hi] at route
    exact shift ((realPoint_mem_gridRectangle_iff F p).mp
      (route.support_subset_gridRectangle (Or.inl ⟨p, hp, rfl⟩)))

end Cslib.Complexity.Plesnik.Layout
