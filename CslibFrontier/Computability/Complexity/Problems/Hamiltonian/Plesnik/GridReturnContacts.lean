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

private theorem hostReturn_disjoint_of_box (F : Formula n) (hF : F.isEmpty = false) {r : Route}
    (box : ∀ p ∈ support r, 0 ≤ p.1 ∧ -2 < p.2 ∧ p.2 ≤ 60 * (F.length : ℝ) + 40 * (n : ℝ)) :
    Disjoint (support (hostReturn F)) (support r) :=
  Set.disjoint_left.mpr fun p hp hq =>
    let ⟨hx, hy, hu⟩ := box p hq
    hostReturn_outside F hp hF hx hy (by cast_linarith only [hu])

private theorem hostReturn_disjoint_bounded (F : Formula n) (hF : F.isEmpty = false)
    {w h : ℕ} (height : h ≤ 60 * F.length + 40 * n) {r : Route}
    (bounds : ∀ a ∈ r, 0 ≤ a.1 ∧ a.1 ≤ w ∧ 0 ≤ a.2 ∧ a.2 ≤ h) :
    Disjoint (support (hostReturn F)) (support r) :=
  hostReturn_disjoint_of_box F hF fun _ hq => by
    obtain ⟨xl, _, yl, yu⟩ := support_bounds_of_points bounds hq
    exact ⟨by exact_mod_cast xl, by cast_linarith only [yl], by cast_linarith only [yu, height]⟩

private theorem hostReturn_disjoint_tileArc (F : Formula n) (hF : F.isEmpty = false)
    {V : Type} {tile : PlacedPatch V} {w h : ℕ} (fit : Graph.drawingFits tile.drawing w h)
    (height : h ≤ 60 * F.length + 40 * n) {u v : ℕ} (arc : tile.Arc u v) :
    Disjoint (support (hostReturn F)) (support arc.route) :=
  arc.disjoint_of_supporting_routes fun _ hs =>
    hostReturn_disjoint_bounded F hF height (fit.2 _ hs)

private theorem capRoute_hostReturn_contact (F : Formula n) (hF : F.isEmpty = false)
    (c : Fin F.length) (i : Fin ThreeOr.capGraph.edges.length) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F))
    (hq : p ∈ support (sourceRoute ThreeOr.capGraph (placedClause c.val) i.val).reverse) :
    let r := (sourceRoute ThreeOr.capGraph (placedClause c.val) i.val).reverse
    p = realPoint (-1, 8) ∧ (r.head? = some (-1, 8) ∨ r.getLast? = some (-1, 8)) := by
  have planar := placedClause_planar c.val
  have trace := (sourceRoute_reverse_spec planar i.isLt).2.2
  have hi : i.val < (placedClause c.val).routes.length := planar.edgeCount.symm ▸ i.isLt
  have ⟨⟨xl, _⟩, yl, yu⟩ := placedClause_band c.val (List.getElem_mem hi)
    (List.getD_eq_getElem _ _ hi ▸ trace ▸ hq)
  obtain ⟨hx, hy⟩ := hostReturn_clause_leg F hF hp (by linarith)
    (by cast_linarith only [yl]) (by cast_linarith only [yu, c.isLt])
  have zero : c.val = 0 := by
    by_contra ne
    cast_linarith only [yl, hy, Nat.pos_of_ne_zero ne]
  have hy8 : p.2 = 8 := by cast_linarith only [yl, hy]
  have atEntry : p = realPoint (-1, 8) :=
    Prod.ext (by simpa [realPoint] using hx) (by simpa [realPoint] using hy8)
  have terminal : ((-1, laneHeight (3 * c.val) false) : Point) = (-1, 8) := by
    rw [zero]
    rfl
  refine ⟨atEntry, ?_⟩
  simpa only [Bool.false_eq_true, ite_false, Nat.add_zero, terminal] using
    capRoute_contact_at_terminal c.val i false
      (by simpa only [Bool.false_eq_true, ite_false, Nat.add_zero, terminal] using atEntry ▸ hq)

private theorem clauseArm_hostReturn_contact (F : Formula n) (hF : F.isEmpty = false)
    (c : Fin F.length) (literal : Fin 3) (upper : Bool) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F)) (hq : p ∈ support (clauseArm c.val literal upper)) :
    upper = false ∧ p = realPoint (-1, 8) ∧
      (clauseArm c.val literal false).head? = some (-1, 8) := by
  obtain ⟨height, west, _⟩ := clauseArm_support hq
  have low : (if upper then 9 else 8) ≤ laneHeight (3 * c.val + literal.val) upper := by
    cases upper <;> simp [laneHeight]
  have high := laneHeight_lt_of_lt (show 3 * c.val + literal.val < 3 * F.length by omega) upper
  obtain ⟨hx, hlow⟩ := hostReturn_clause_leg F hF hp (by linarith)
    (by cases upper <;> simp only [Bool.false_eq_true, ite_false, ite_true] at low <;>
      cast_linarith only [height, low])
    (by cast_linarith only [height, high])
  cases upper with
  | true =>
    simp only [ite_true] at low
    exfalso
    cast_linarith only [height, low, hlow]
  | false =>
    simp only [Bool.false_eq_true, ite_false] at low
    have hy : p.2 = 8 := by cast_linarith only [height, low, hlow]
    have port : (laneHeight (3 * c.val + literal.val) false : ℤ) = 8 := by
      exact_mod_cast (height.symm.trans hy)
    exact ⟨rfl, Prod.ext (by simpa [realPoint] using hx) (by simpa [realPoint] using hy),
      by simp [clauseArm, port]⟩

/-- The closing route meets a clause route only at the closing route's final point,
which must be an endpoint of that clause route. -/
theorem ClauseSourceRoute.hostReturn_contact {F : Formula n} {c : Fin F.length} {u : Fin 24}
    {r : Route} (kind : ClauseSourceRoute F c u r) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F)) (hq : p ∈ support r) :
    (hostReturn F).getLast? = some (-1, 8) ∧ p = realPoint (-1, 8) ∧
      (r.head? = some (-1, 8) ∨ r.getLast? = some (-1, 8)) := by
  have hF : F.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos (Nat.zero_lt_of_lt c.isLt))
  refine ⟨by simpa only [hF, Bool.false_eq_true, ite_false] using (hostReturn_endpoints F).2, ?_⟩
  cases kind with
  | cap _ i _ => exact capRoute_hostReturn_contact F hF c i hp hq
  | bridge next =>
    obtain ⟨hx, hy, ht⟩ := clauseBridge_support hq
    have entry := hostReturn_clause_leg F hF hp (by linarith)
      (by cast_linarith only [hy]) (by cast_linarith only [ht, next])
    exact (by cast_linarith only [entry.2, hy] : False).elim
  | turn last =>
    obtain ⟨_, ⟨xl, _⟩, yl, yu⟩ := clauseTurn_support hq
    have entry := hostReturn_clause_leg F hF hp (by linarith)
      (by cast_linarith only [yl]) (by cast_linarith only [yu, last])
    exact (by cast_linarith only [entry.2, yl] : False).elim
  | arm literal j _ i _ _ port _ trace =>
    rw [trace] at hq
    rcases hq with arm | stub
    · obtain ⟨_, point, start⟩ := clauseArm_hostReturn_contact F hF c literal false hp arm
      exact ⟨point,
        Or.inl (by simpa only [clauseArm, List.cons_append, List.head?_cons] using start)⟩
    · exact (Set.disjoint_left.mp (hostReturn_disjoint_tileArc F hF (placedTile_fits F j i)
        (by omega) ((columnPatch F j i).entryArc port)) hp stub).elim

private theorem hostReturn_disjoint_relayArm (F : Formula n) (hF : F.isEmpty = false)
    (j lane : ℕ) (bound : lane < 3 * F.length) (upper east : Bool) :
    Disjoint (support (hostReturn F)) (support (relayArm j lane upper east)) :=
  hostReturn_disjoint_of_box F hF fun _ hq => by
    obtain ⟨xl, _, hy⟩ := relayArm_bounds hq
    exact ⟨by cases east <;> simp only [Bool.false_eq_true, ite_false, ite_true] at xl <;>
        cast_linarith only [xl],
      by cast_linarith only [hy],
      by cast_linarith only [hy, laneHeight_lt_of_lt bound upper]⟩

private theorem hostReturn_disjoint_fanRelayLink (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) :
    Disjoint (support (hostReturn F)) (support (fanRelayLinkRoute F lane exit)) := by
  have hF := formula_nonempty_of_fanLane F lane
  rw [(fanRelayLinkRoute_draws_arc F lane exit).2.2.1, Set.disjoint_union_right]
  refine ⟨hostReturn_disjoint_fanRoute F lane (!exit), ?_⟩
  cases exit <;> exact hostReturn_disjoint_tileArc F hF (placedFanTile_fits F lane) le_rfl _

/-- The closing route is disjoint from each route leaving a relay. -/
theorem RelaySourceRoute.disjoint_hostReturn {F : Formula n}
    {station : Fin (relayNames F).length} {exit : Bool} {r : Route}
    (kind : RelaySourceRoute F station exit r) : Disjoint (support (hostReturn F)) (support r) := by
  have hF : F.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr fun h => by simpa [h, relay_count] using station.isLt
  cases kind with
  | columnArm j k east _ i lane port _ trace =>
    rw [trace, Set.disjoint_union_right]
    exact ⟨hostReturn_disjoint_relayArm F hF k.val _ (columnLane_lt F j i lane) _ !east,
      hostReturn_disjoint_tileArc F hF (placedTile_fits F j i) (by omega)
        ((columnPatch F j i).entryArc port)⟩
  | fan lane _ => exact hostReturn_disjoint_fanRelayLink F lane false
  | bridge j lane near _ =>
    have sep := hostReturn_disjoint_of_box F hF fun _ hq => by
      obtain ⟨hx, yl, yu⟩ := relayBridge_bounds (j := j.val) (lane := lane) hq
      exact ⟨by cast_linarith only [hx], by cast_linarith only [yl],
        by cast_linarith only [yu, laneHeight_lt_of_lt near false]⟩
    split_ifs <;> simpa only [support_reverse] using sep
  | turn j next _ =>
    have hj : j.val + 1 < 2 * (3 * F.length) + 1 := (columns_eq F) ▸ next
    have lanes : 0 < 3 * F.length := by omega
    exact hostReturn_disjoint_of_box F hF fun _ hq => by
      obtain ⟨⟨xl, _⟩, hy⟩ := relayTurn_bounds lanes hq
      refine ⟨by cast_linarith only [xl], ?_, ?_⟩
      · split_ifs at hy <;> cast_linarith only [hy.1, lanes]
      · split_ifs at hy <;> cast_linarith only [hy.2, lanes]
  | toStations _ => exact hostReturn_disjoint_relayToStations F hF

/-- The closing route is disjoint from each route leaving a relay-column tile. -/
theorem ColumnTileSourceRoute.disjoint_hostReturn {F : Formula n}
    {j : Fin (columns F)} {i : Fin (column F j).length}
    {u : Fin (Numbering.added (columnPatch F j i).instruction)} {r : Route}
    (kind : ColumnTileSourceRoute F j i u r) : Disjoint (support (hostReturn F)) (support r) := by
  have hF : F.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr fun h => by
      have : columnLane F j i.val + (column F j)[i.val].before.length ≤ 0 :=
        (columnLane_end_le F j i).trans_eq (by simp [h])
      have := ((column F j)[i.val]).before_length_pos
      omega
  have stub {a b : ℕ} (arc : (columnPatch F j i).Arc a b) :
      Disjoint (support (hostReturn F)) (support arc.route) :=
    hostReturn_disjoint_tileArc F hF (placedTile_fits F j i) (by omega) arc
  cases kind with
  | internal _ _ arc => exact stub arc
  | clause port _ c literal _ _ _ trace =>
    rw [trace, Set.disjoint_union_right]
    exact ⟨Set.disjoint_left.mpr fun _ hp hq =>
        Bool.noConfusion (clauseArm_hostReturn_contact F hF c literal true hp hq).1,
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
  cases exit <;> exact hostReturn_disjoint_tileArc F hF (placedFanTile_fits F lane) le_rfl _

private theorem complementArc_hostReturn_contact (F : Formula n) (v : Fin (n + 1))
    {u w : ℕ} (arc : (complementPatch F v).Arc u w) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F)) (hq : p ∈ support arc.route) :
    ∃ k < 4, (k = u ∨ k = w) ∧ SharedRouteEndpoint arc.route (hostReturn F) p := by
  obtain ⟨r, hr, trace⟩ := arc.supporting_route
  have incident {k : ℕ} (hk : k < 4) {a : Point}
      (pos : ExclusiveOr.slabGraph.drawingPosition (variableComplement F v) k = a)
      (atA : p = realPoint a) :
      (k = u ∨ k = w) ∧ (arc.route.head? = some a ∨ arc.route.getLast? = some a) := by
    have mem : k ∈ (patchTemplateGraph (complementPatch F v).instruction).vertices := by
      change k ∈ ExclusiveOr.slabGraph.vertices
      rw [ExclusiveOr.slabGraph_vertices, List.mem_range]
      omega
    exact arc.contact_at_vertex mem pos (atA ▸ hq)
  rcases hostReturn_complement_contact F v hr hp (trace ▸ hq) with ⟨last, atA⟩ | ⟨empty, first, atA⟩
  · obtain ⟨ends, onArc⟩ := incident (k := 3) (by decide)
      ((complementTerminal F v false true).trans (by simp [last])) atA
    exact ⟨3, by decide, ends, _, atA, onArc, Or.inl (hostReturn_endpoints F).1⟩
  · obtain ⟨ends, onArc⟩ := incident (k := 0) (by decide)
      ((complementTerminal F v true false).trans (by simp [first])) atA
    exact ⟨0, by decide, ends, _, atA, onArc,
      Or.inr (by simpa only [empty, ite_true] using (hostReturn_endpoints F).2)⟩

private theorem complementStation_hostReturn_contact (F : Formula n) (v : Fin (n + 1))
    (positive exit : Bool) {p : ℝ × ℝ}
    (hp : p ∈ support (hostReturn F))
    (hq : p ∈ support (complementStationRoute F v positive exit)) :
    SharedRouteEndpoint (complementStationRoute F v positive exit) (hostReturn F) p := by
  cases exit <;>
    exact (complementArc_hostReturn_contact F v _ hp hq).elim fun _ h => h.2.2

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
  | fan lane _ _ _ _ route =>
    have hF := formula_nonempty_of_fanLane F lane
    have disj : Disjoint (support (hostReturn F)) (support r) := by
      cases route with
      | internal _ _ arc =>
        exact hostReturn_disjoint_tileArc F hF (placedFanTile_fits F lane) le_rfl arc
      | relay => exact hostReturn_disjoint_fanRelayLink F lane true
      | next b _ _ =>
        exact hostReturn_disjoint_bounded F hF le_rfl
          fun _ => fanTileLinkRoute_point_bounds F lane b
      | station _ => exact hostReturn_disjoint_stationFanLink F lane true
    exact (Set.disjoint_left.mp disj hp hq).elim
  | station v positive _ route =>
    cases route with
    | complement => exact complementStation_hostReturn_contact F v positive false hp hq
    | fan lane _ _ =>
      exact (Set.disjoint_left.mp (hostReturn_disjoint_stationFanLink F lane false) hp hq).elim
    | rail _ =>
      have hr : 2 * v.val + (!positive).toNat ≤ 2 * n + 1 := by
        cases positive <;> simp <;> omega
      rcases hostReturn_emptyStation_contact F hr hp hq with ⟨hlast, atA⟩ | ⟨empty, hfirst, atA⟩
      · exact ⟨_, atA, Or.inr rfl, Or.inl (by simpa only [hlast] using (hostReturn_endpoints F).1)⟩
      · exact ⟨_, atA, Or.inl rfl,
          Or.inr (by simpa only [empty, ite_true, hfirst] using (hostReturn_endpoints F).2)⟩
    | bridge next =>
      have rank : 2 * v.val + (!positive).toNat < 2 * n + 1 := by
        have := v.isLt
        cases positive <;> simp_all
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
  exact ⟨⟨Or.inl ⟨_, List.mem_of_getLast? (hostReturn_endpoints F).2, rfl⟩,
      Or.inl ⟨_, List.mem_cons_self, rfl⟩⟩,
    ⟨Or.inl ⟨_, List.mem_of_mem_head? (hostReturn_endpoints F).1, rfl⟩,
      Or.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩⟩⟩

end Cslib.Complexity.Plesnik.Layout
