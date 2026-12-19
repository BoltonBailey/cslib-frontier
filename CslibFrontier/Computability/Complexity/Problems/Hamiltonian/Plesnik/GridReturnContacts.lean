/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.List.GetD

/-!
# Contacts with the Plesník closing route

On the clause side of the layout the return can only meet a route at the entrance
of the first clause. This includes a first-column bypass through its tile stub.
Routes leaving a relay or a column tile lie away from the return, including the
final relay's connector to the variable stations. On the variable side, only the
final spare exit and, for an empty formula, the initial station entry can meet the
closing route.

## Main results

* `ClauseSourceRoute.hostReturn_contact`: a contact with the closing route is its
  final point and an endpoint of the clause route.
* `RelaySourceRoute.disjoint_hostReturn` and `ColumnTileSourceRoute.disjoint_hostReturn`:
  relay and column tile routes are disjoint from the closing route.
* `GridSourceRoute.hostReturn_contact`: every contact with a different layout
  route is at an endpoint of both routes.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal
open Graph.OrthogonalDrawing (sourceRoute sourceRoute_reverse_spec SharedRouteEndpoint)

variable {n : ℕ}

private theorem hostReturn_clause_leg (F : Formula n) (hF : F.isEmpty = false) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F)) (west : -6 < p.1) (low : -2 < p.2)
    (high : p.2 ≤ 60 * (F.length : ℝ)) :
    p.1 = -1 ∧ p.2 ≤ 8 := by
  have top : p.2 < ((variableRailPoint F (2 * n + 1) true).2 : ℝ) := by
    rw [variableRailPoint_last_height]
    cast_linarith only [high]
  simpa only [hF, Bool.false_eq_true, ite_false] using
    hostReturn_contact_below_last F hp west low top

private theorem capRoute_hostReturn_contact (F : Formula n) (hF : F.isEmpty = false)
    (c : Fin F.length) (i : Fin ThreeOr.capGraph.edges.length) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F))
    (hq : p ∈ support (sourceRoute ThreeOr.capGraph (placedClause c.val) i.val).reverse) :
    let r := (sourceRoute ThreeOr.capGraph (placedClause c.val) i.val).reverse
    p = realPoint (-1, 8) ∧ (r.head? = some (-1, 8) ∨ r.getLast? = some (-1, 8)) := by
  have planar := placedClause_planar c.val
  have trace := (sourceRoute_reverse_spec planar i.isLt).2.2
  have listed := trace ▸ hq
  have hi : i.val < (placedClause c.val).routes.length := planar.edgeCount.symm ▸ i.isLt
  have ⟨⟨xl, _⟩, yl, yu⟩ := placedClause_band c.val (List.getElem_mem hi)
    (List.getD_eq_getElem _ _ hi ▸ listed)
  obtain ⟨hx, hy⟩ := hostReturn_clause_leg F hF hp (by linarith)
    (by cast_linarith only [yl]) (by cast_linarith only [yu, c.isLt])
  have zero : c.val = 0 := by
    by_contra ne
    cast_linarith only [yl, hy, Nat.pos_of_ne_zero ne]
  have atEntry : p = realPoint (-1, 8) := by
    apply Prod.ext
    · simpa [realPoint] using hx
    · simp only [realPoint, Int.cast_ofNat]
      cast_linarith only [yl, hy]
  refine ⟨atEntry, ?_⟩
  have hp' : realPoint (-1, 8) ∈ support
      (sourceRoute ThreeOr.capGraph (placedClause c.val) i.val).reverse := atEntry ▸ hq
  have terminal : ((-1, laneHeight (3 * c.val) false) : Point) = (-1, 8) := by
    rw [zero]
    rfl
  have endpoint := capRoute_contact_at_terminal c.val i false (by
    simpa only [Bool.false_eq_true, ite_false, Nat.add_zero, terminal] using hp')
  simpa only [Bool.false_eq_true, ite_false, Nat.add_zero, terminal] using endpoint

private theorem hostReturn_disjoint_bounded (F : Formula n) (hF : F.isEmpty = false)
    {w h : ℕ} (height : h ≤ 60 * F.length + 40 * n) {r : Route}
    (bounds : ∀ a ∈ r, 0 ≤ a.1 ∧ a.1 ≤ w ∧ 0 ≤ a.2 ∧ a.2 ≤ h) :
    Disjoint (support (hostReturn F)) (support r) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨xl, _, yl, yu⟩ := support_bounds_of_points bounds hq
  exact hostReturn_outside F hp hF (by exact_mod_cast xl)
    (by cast_linarith only [yl]) (by cast_linarith only [yu, height])

private theorem hostReturn_disjoint_tileArc (F : Formula n) (hF : F.isEmpty = false)
    {V : Type} {tile : PlacedPatch V} {w h : ℕ} (fit : Graph.drawingFits tile.drawing w h)
    (height : h ≤ 60 * F.length + 40 * n) {u v : ℕ} (arc : tile.Arc u v) :
    Disjoint (support (hostReturn F)) (support arc.route) := by
  exact arc.disjoint_of_supporting_routes fun s hs =>
    hostReturn_disjoint_bounded F hF height (fit.2 s hs)

private theorem clauseArm_hostReturn_contact (F : Formula n) (hF : F.isEmpty = false)
    (c : Fin F.length) (literal : Fin 3) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F)) (hq : p ∈ support (clauseArm c.val literal false)) :
    p = realPoint (-1, 8) ∧ (clauseArm c.val literal false).head? = some (-1, 8) := by
  obtain ⟨height, west, _⟩ := clauseArm_support hq
  have low : 8 ≤ laneHeight (3 * c.val + literal.val) false := by simp [laneHeight]
  have high := laneHeight_lt_of_lt (show 3 * c.val + literal.val < 3 * F.length by omega) false
  obtain ⟨hx, hlow⟩ := hostReturn_clause_leg F hF hp (by linarith)
    (by cast_linarith only [height, low]) (by cast_linarith only [height, high])
  have hy : p.2 = 8 := by cast_linarith only [height, low, hlow]
  have port : (laneHeight (3 * c.val + literal.val) false : ℤ) = 8 := by
    exact_mod_cast (height.symm.trans hy)
  refine ⟨Prod.ext (by simpa [realPoint] using hx) (by simpa [realPoint] using hy), ?_⟩
  simp [clauseArm, port]

/-- The closing route meets a clause route only at the closing route's final point,
which must be an endpoint of that clause route. -/
theorem ClauseSourceRoute.hostReturn_contact {F : Formula n} {c : Fin F.length} {u : Fin 24}
    {r : Route} (kind : ClauseSourceRoute F c u r) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F)) (hq : p ∈ support r) :
    (hostReturn F).getLast? = some (-1, 8) ∧ p = realPoint (-1, 8) ∧
      (r.head? = some (-1, 8) ∨ r.getLast? = some (-1, 8)) := by
  have hF : F.isEmpty = false := by
    cases F with
    | nil => exact (Nat.not_lt_zero _ c.isLt).elim
    | cons => rfl
  refine ⟨by simpa only [hF, Bool.false_eq_true, ite_false] using (hostReturn_endpoints F).2, ?_⟩
  cases kind with
  | cap _ i _ => exact capRoute_hostReturn_contact F hF c i hp hq
  | bridge next =>
    obtain ⟨hx, hy, ht⟩ := clauseBridge_support hq
    have entry := hostReturn_clause_leg F hF hp (by linarith)
      (by cast_linarith only [hy]) (by cast_linarith only [ht, next])
    exfalso
    cast_linarith only [entry.2, hy]
  | turn last =>
    obtain ⟨_, ⟨xl, _⟩, yl, yu⟩ := clauseTurn_support hq
    have entry := hostReturn_clause_leg F hF hp (by linarith)
      (by cast_linarith only [yl]) (by cast_linarith only [yu, last])
    exfalso
    cast_linarith only [entry.2, yl]
  | arm literal j _ i _ _ port _ trace =>
    rw [trace] at hq
    rcases hq with arm | stub
    · obtain ⟨point, start⟩ := clauseArm_hostReturn_contact F hF c literal hp arm
      refine ⟨point, Or.inl ?_⟩
      simpa only [clauseArm, List.cons_append, List.head?_cons] using start
    · have sep := hostReturn_disjoint_tileArc F hF (placedTile_fits F j i) (by omega)
        ((columnPatch F j i).entryArc port)
      exact (Set.disjoint_left.mp sep hp stub).elim

private theorem hostReturn_disjoint_relayArm (F : Formula n) (hF : F.isEmpty = false)
    (j lane : ℕ) (bound : lane < 3 * F.length) (upper east : Bool) :
    Disjoint (support (hostReturn F)) (support (relayArm j lane upper east)) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨xl, _, hy⟩ := relayArm_bounds hq
  have hx : 0 ≤ p.1 := by
    cases east <;> simp only [Bool.false_eq_true, ite_false, ite_true] at xl <;>
      cast_linarith only [xl]
  exact hostReturn_outside F hp hF hx (by cast_linarith only [hy])
    (by cast_linarith only [hy, laneHeight_lt_of_lt bound upper])

private theorem hostReturn_disjoint_relayBridge (F : Formula n) (hF : F.isEmpty = false)
    (j lane : ℕ) (bound : lane + 1 < 3 * F.length) :
    Disjoint (support (hostReturn F)) (support (relayBridge j lane)) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨hx, yl, yu⟩ := relayBridge_bounds hq
  exact hostReturn_outside F hp hF (by cast_linarith only [hx])
    (by cast_linarith only [yl]) (by cast_linarith only [yu, laneHeight_lt_of_lt bound false])

private theorem hostReturn_disjoint_relayTurn (F : Formula n) (hF : F.isEmpty = false)
    (j : ℕ) (down : Bool) (lanes : 0 < 3 * F.length) :
    Disjoint (support (hostReturn F)) (support (relayTurn j (3 * F.length) down)) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨⟨xl, _⟩, hy⟩ := relayTurn_bounds lanes hq
  refine hostReturn_outside F hp hF (by cast_linarith only [xl]) ?_ ?_
  · split_ifs at hy <;> cast_linarith only [hy.1, lanes]
  · split_ifs at hy <;> cast_linarith only [hy.2]

private theorem hostReturn_disjoint_fanRelayLink (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) :
    Disjoint (support (hostReturn F)) (support (fanRelayLinkRoute F lane exit)) := by
  have hF := formula_nonempty_of_fanLane F lane
  have trace := (fanRelayLinkRoute_draws_arc F lane exit).2.2.1
  rw [trace, Set.disjoint_union_right]
  refine ⟨hostReturn_disjoint_fanRoute F lane (!exit), ?_⟩
  cases exit
  · exact hostReturn_disjoint_tileArc F hF (placedFanTile_fits F lane) le_rfl
      ((fanPatch F lane).entryArc (fanRelayPort F lane))
  · exact hostReturn_disjoint_tileArc F hF (placedFanTile_fits F lane) le_rfl
      ((fanPatch F lane).exitArc (fanRelayPort F lane))

/-- The closing route is disjoint from each route leaving a relay. -/
theorem RelaySourceRoute.disjoint_hostReturn {F : Formula n}
    {station : Fin (relayNames F).length} {exit : Bool} {r : Route}
    (kind : RelaySourceRoute F station exit r) : Disjoint (support (hostReturn F)) (support r) := by
  have hF : F.isEmpty = false := by
    cases F with
    | nil =>
      have positive := station.isLt
      simp [relay_count] at positive
    | cons => rfl
  cases kind with
  | columnArm j k east _ i lane port _ trace =>
    rw [trace, Set.disjoint_union_right]
    exact ⟨hostReturn_disjoint_relayArm F hF k.val _ (columnLane_lt F j i lane) _ !east,
      hostReturn_disjoint_tileArc F hF (placedTile_fits F j i) (by omega)
        ((columnPatch F j i).entryArc port)⟩
  | fan lane _ => exact hostReturn_disjoint_fanRelayLink F lane false
  | bridge j lane near _ =>
    split_ifs <;> simpa only [support_reverse] using
      hostReturn_disjoint_relayBridge F hF j.val lane near
  | turn j next _ =>
    have hj : j.val + 1 < 2 * (3 * F.length) + 1 := (columns_eq F) ▸ next
    exact hostReturn_disjoint_relayTurn F hF j.val (j.val % 2 == 0) (by omega)
  | toStations _ => exact hostReturn_disjoint_relayToStations F hF

private theorem hostReturn_disjoint_upper_clauseArm (F : Formula n) (hF : F.isEmpty = false)
    (c : Fin F.length) (literal : Fin 3) :
    Disjoint (support (hostReturn F)) (support (clauseArm c.val literal true)) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨hy, xl, _⟩ := clauseArm_support hq
  have low : 8 < laneHeight (3 * c.val + literal.val) true := by simp [laneHeight]
  have high := laneHeight_lt_of_lt (show 3 * c.val + literal.val < 3 * F.length by omega) true
  have entry := hostReturn_clause_leg F hF hp (by linarith)
    (by cast_linarith only [hy, low]) (by cast_linarith only [hy, high])
  cast_linarith only [entry.2, hy, low]

/-- The closing route is disjoint from each route leaving a relay-column tile. -/
theorem ColumnTileSourceRoute.disjoint_hostReturn {F : Formula n}
    {j : Fin (columns F)} {i : Fin (column F j).length}
    {u : Fin (Numbering.added (columnPatch F j i).instruction)} {r : Route}
    (kind : ColumnTileSourceRoute F j i u r) : Disjoint (support (hostReturn F)) (support r) := by
  have hF : F.isEmpty = false := by
    have nonempty := columnLane_end_le F j i
    have used := ((column F j)[i.val]).before_length_pos
    cases F with
    | nil =>
      change _ ≤ 0 at nonempty
      omega
    | cons => rfl
  have stub {a b : ℕ} (arc : (columnPatch F j i).Arc a b) :
      Disjoint (support (hostReturn F)) (support arc.route) :=
    hostReturn_disjoint_tileArc F hF (placedTile_fits F j i) (by omega) arc
  cases kind with
  | internal _ _ arc => exact stub arc
  | clause port _ c literal _ _ _ trace =>
    rw [trace, Set.disjoint_union_right]
    exact ⟨hostReturn_disjoint_upper_clauseArm F hF c literal,
      stub ((columnPatch F j i).exitArc port)⟩
  | relay port lane k east _ _ trace =>
    rw [trace, Set.disjoint_union_right]
    exact ⟨hostReturn_disjoint_relayArm F hF k.val _ (columnLane_lt F j i lane) _ !east,
      stub ((columnPatch F j i).exitArc port)⟩

private theorem hostReturn_disjoint_stationFanLink (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) :
    Disjoint (support (hostReturn F)) (support (stationFanLinkRoute F lane exit)) := by
  rw [stationFanLinkRoute_support, Set.disjoint_union_right]
  refine ⟨hostReturn_disjoint_stationFanConnector F lane exit, ?_⟩
  have hF := formula_nonempty_of_fanLane F lane
  cases exit
  · exact hostReturn_disjoint_tileArc F hF (placedFanTile_fits F lane) le_rfl
      (fanVariableEntryArc F lane)
  · exact hostReturn_disjoint_tileArc F hF (placedFanTile_fits F lane) le_rfl
      (fanVariableExitArc F lane)

private theorem fanTileSource_disjoint_hostReturn {F : Formula n}
    {lane : Fin (grouped F).length} {u : Fin (Numbering.added (fanPatch F lane).instruction)}
    {r : Route} (kind : FanTileSourceRoute F lane u r) :
    Disjoint (support (hostReturn F)) (support r) := by
  have hF := formula_nonempty_of_fanLane F lane
  cases kind with
  | internal _ _ arc =>
    exact hostReturn_disjoint_tileArc F hF (placedFanTile_fits F lane) le_rfl arc
  | relay => exact hostReturn_disjoint_fanRelayLink F lane true
  | next b _ _ =>
    exact hostReturn_disjoint_bounded F hF le_rfl fun _ => fanTileLinkRoute_point_bounds F lane b
  | station _ => exact hostReturn_disjoint_stationFanLink F lane true

private theorem complementArc_hostReturn_contact (F : Formula n) (v : Fin (n + 1))
    {u w : ℕ} (arc : (complementPatch F v).Arc u w) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F)) (hq : p ∈ support arc.route) :
    ∃ k < 4, (k = u ∨ k = w) ∧ SharedRouteEndpoint arc.route (hostReturn F) p := by
  obtain ⟨r, hr, trace⟩ := arc.supporting_route
  have incident {k : ℕ} (hk : k < 4) {a : Point}
      (pos : ExclusiveOr.slabGraph.drawingPosition (variableComplement F v) k = a)
      (atA : p = realPoint a) :
      (k = u ∨ k = w) ∧
        (arc.route.head? = some a ∨ arc.route.getLast? = some a) := by
    have mem : k ∈ (patchTemplateGraph (complementPatch F v).instruction).vertices := by
      change k ∈ ExclusiveOr.slabGraph.vertices
      rw [ExclusiveOr.slabGraph_vertices, List.mem_range]
      omega
    exact arc.contact_at_vertex mem pos (atA ▸ hq)
  rcases hostReturn_complement_contact F v hr hp (trace ▸ hq) with ⟨last, atA⟩ | ⟨empty, first, atA⟩
  · have pos := complementTerminal F v false true
    rw [last] at pos
    obtain ⟨ends, onArc⟩ := incident (k := 3) (by decide) pos atA
    exact ⟨3, by decide, ends, _, atA, onArc, Or.inl (hostReturn_endpoints F).1⟩
  · have pos := complementTerminal F v true false
    rw [first] at pos
    obtain ⟨ends, onArc⟩ := incident (k := 0) (by decide) pos atA
    exact ⟨0, by decide, ends, _, atA, onArc,
      Or.inr (by simpa only [empty, ite_true] using (hostReturn_endpoints F).2)⟩

private theorem complementStation_hostReturn_contact (F : Formula n) (v : Fin (n + 1))
    (positive exit : Bool) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F))
    (hq : p ∈ support (complementStationRoute F v positive exit)) :
    SharedRouteEndpoint (complementStationRoute F v positive exit) (hostReturn F) p := by
  cases exit
  · exact (complementArc_hostReturn_contact F v
      ((complementPatch F v).entryArc (complementPort F v positive)) hp hq).elim
      fun _ h => h.2.2
  · exact (complementArc_hostReturn_contact F v
      ((complementPatch F v).exitArc (complementPort F v positive)) hp hq).elim
      fun _ h => h.2.2

private theorem rail_hostReturn_contact (F : Formula n) {rank : ℕ} (hr : rank ≤ 2 * n + 1)
    {p : ℝ × ℝ} (hp : p ∈ support (hostReturn F)) (hq : p ∈ support (emptyStationRoute F rank)) :
    SharedRouteEndpoint (emptyStationRoute F rank) (hostReturn F) p := by
  rcases hostReturn_emptyStation_contact F hr hp hq with ⟨rfl, atA⟩ | ⟨empty, rfl, atA⟩
  · exact ⟨_, atA, Or.inr rfl, Or.inl (hostReturn_endpoints F).1⟩
  · exact ⟨_, atA, Or.inl rfl, Or.inr (by simpa only [empty, ite_true] using
      (hostReturn_endpoints F).2)⟩

/-- A different layout route can meet the closing route only at a shared endpoint,
including when the host cycle starts at a variable station for an empty formula. -/
theorem GridSourceRoute.hostReturn_contact {F : Formula n} {u : ℕ} {r : Route}
    (kind : GridSourceRoute F u r) (ne : r ≠ hostReturn F) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F)) (hq : p ∈ support r) :
    SharedRouteEndpoint r (hostReturn F) p := by
  cases kind with
  | clause _ _ route =>
    obtain ⟨finish, atA, ends⟩ := route.hostReturn_contact hp hq
    exact ⟨_, atA, ends, Or.inr finish⟩
  | relay _ _ route => exact (Set.disjoint_left.mp route.disjoint_hostReturn hp hq).elim
  | column _ _ _ _ _ _ route => exact (Set.disjoint_left.mp route.disjoint_hostReturn hp hq).elim
  | fan _ _ _ _ _ route =>
    exact (Set.disjoint_left.mp (fanTileSource_disjoint_hostReturn route) hp hq).elim
  | station v positive _ route =>
    cases route with
    | complement => exact complementStation_hostReturn_contact F v positive false hp hq
    | fan lane _ _ =>
      exact (Set.disjoint_left.mp (hostReturn_disjoint_stationFanLink F lane false) hp hq).elim
    | rail _ =>
      exact rail_hostReturn_contact F (by have := v.isLt; cases positive <;> simp <;> omega) hp hq
    | bridge next =>
      have rank : 2 * v.val + (!positive).toNat < 2 * n + 1 := by
        cases positive
        · simpa using next
        · simpa using Nat.le_of_lt_succ v.isLt
      exact (Set.disjoint_left.mp (hostReturn_disjoint_variableBridge F rank) hp hq).elim
    | returnArc _ _ => exact (ne rfl).elim
  | complement v _ _ _ _ route =>
    cases route with
    | station positive => exact complementStation_hostReturn_contact F v positive true hp hq
    | internal _ _ arc =>
      obtain ⟨k, small, ends, _⟩ := complementArc_hostReturn_contact F v arc hp hq
      change k = 4 + _ ∨ k = 4 + _ at ends
      omega

-- The empty instance reaches the two ends of the spare pair by distinct rails.
private example :
    let F : Formula 0 := []
    realPoint (variableRailPoint F 0 false) ∈
        support (hostReturn F) ∩ support (emptyStationRoute F 0) ∧
      realPoint (variableRailPoint F 1 true) ∈
        support (hostReturn F) ∩ support (emptyStationRoute F 1) := by
  let F : Formula 0 := []
  have entry : (hostReturn F).getLast? = some (variableRailPoint F 0 false) :=
    (hostReturn_endpoints F).2
  exact ⟨⟨Or.inl ⟨_, List.mem_of_getLast? entry, rfl⟩,
      Or.inl ⟨_, List.mem_cons_self, rfl⟩⟩,
    ⟨Or.inl ⟨_, List.mem_of_mem_head? (hostReturn_endpoints F).1, rfl⟩,
      Or.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩⟩⟩

end Cslib.Complexity.Plesnik.Layout
