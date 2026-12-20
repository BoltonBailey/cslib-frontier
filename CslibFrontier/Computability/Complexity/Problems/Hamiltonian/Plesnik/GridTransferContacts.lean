/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes
import Mathlib.Data.List.GetD

/-!
# Contacts with the Plesník transfer to the variable stations

The transfer runs below the fan from the final relay exit to the first signed
station. The only possible contacts with another classified route are at one
of these two endpoints.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal
open Graph.OrthogonalDrawing (sourceRoute sourceRoute_reverse_spec SharedRouteEndpoint)

variable {n : ℕ}

private theorem columnArc_disjoint_transfer (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) {u v : ℕ} (arc : (columnPatch F j i).Arc u v) :
    Disjoint (support (relayToStations F)) (support arc.route) :=
  arc.disjoint_of_supporting_routes fun _ hr => relayToStations_disjoint_tile F j i hr

private theorem fanArc_disjoint_transfer (F : Formula n) (lane : Fin (grouped F).length)
    {u v : ℕ} (arc : (fanPatch F lane).Arc u v) :
    Disjoint (support (relayToStations F)) (support arc.route) :=
  arc.disjoint_of_supporting_routes fun _ hr => relayToStations_disjoint_fanTile F lane hr

private theorem clauseArm_disjoint_transfer (F : Formula n) (c : Fin F.length)
    (literal : Fin 3) (upper : Bool) :
    Disjoint (support (relayToStations F)) (support (clauseArm c.val literal upper)) :=
  relayToStations_disjoint_of_west F (Nat.zero_lt_of_lt c.isLt) fun _ hp =>
    (clauseArm_support hp).2.2.trans (by norm_num)

private theorem clauseSource_disjoint_transfer {F : Formula n} {c : Fin F.length} {u : Fin 24}
    {r : Route} (kind : ClauseSourceRoute F c u r) :
    Disjoint (support (relayToStations F)) (support r) := by
  have nclauses := Nat.zero_lt_of_lt c.isLt
  cases kind with
  | cap _ i _ =>
    have planar := placedClause_planar c.val
    have hi : i.val < (placedClause c.val).routes.length := planar.edgeCount.symm ▸ i.isLt
    rw [(sourceRoute_reverse_spec planar i.isLt).2.2, List.getD_eq_getElem _ _ hi]
    exact relayToStations_disjoint_of_west F nclauses fun _ hp =>
      (placedClause_band c.val (List.getElem_mem hi) hp).1.2.trans (by norm_num)
  | bridge _ =>
    exact relayToStations_disjoint_of_west F nclauses fun _ hp =>
      (clauseBridge_support hp).1.le.trans (by norm_num)
  | turn _ =>
    exact relayToStations_disjoint_of_west F nclauses fun _ hp => (clauseTurn_support hp).2.1.2
  | arm literal j _ i _ _ port _ trace =>
    rw [trace, Set.disjoint_union_right]
    exact ⟨clauseArm_disjoint_transfer F c literal false,
      columnArc_disjoint_transfer F j i ((columnPatch F j i).entryArc port)⟩

private theorem relaySource_disjoint_transfer {F : Formula n}
    {station : Fin (relayNames F).length} {exit : Bool} {r : Route}
    (kind : RelaySourceRoute F station exit r) (ne : r ≠ relayToStations F) :
    Disjoint (support (relayToStations F)) (support r) := by
  cases kind with
  | columnArm j k east _ i _ port _ trace =>
    rw [trace, Set.disjoint_union_right]
    refine ⟨Set.disjoint_left.mpr fun _ hp hq => ?_,
      columnArc_disjoint_transfer F j i ((columnPatch F j i).entryArc port)⟩
    obtain ⟨last, _, lower, _⟩ :=
      relayToStations_relayArm_contact F k.val _ _ (!east) (column_le_lastCol F k) hp hq
    simp [last, lastCol_even] at lower
  | fan lane _ =>
    rw [(fanRelayLinkRoute_draws_arc F lane false).2.2.1, Set.disjoint_union_right]
    exact ⟨Set.disjoint_left.mpr fun _ hp hq =>
        Bool.noConfusion (relayToStations_fan_contact F lane true hp hq).2.1,
      fanArc_disjoint_transfer F lane ((fanPatch F lane).entryArc (fanRelayPort F lane))⟩
  | bridge j lane _ _ =>
    split_ifs <;> simpa only [support_reverse] using
      relayToStations_disjoint_relayBridge F j.val lane
  | turn j next _ =>
    have hlast := lastCol_val F
    have hsucc := lastCol_succ F
    apply relayToStations_disjoint_relayTurn F
    rcases lt_or_eq_of_le (show j.val + 1 ≤ (lastCol F).val by omega) with before | final
    · exact Or.inl before
    · exact Or.inr ⟨final, beq_eq_false_iff_ne.mpr (by omega)⟩
  | toStations _ => exact (ne rfl).elim

private theorem columnTileSource_transfer_contact {F : Formula n} {j : Fin (columns F)}
    {i : Fin (column F j).length} {u : Fin (Numbering.added (columnPatch F j i).instruction)}
    {r : Route} (kind : ColumnTileSourceRoute F j i u r) {p : ℝ × ℝ}
    (hp : p ∈ support (relayToStations F)) (hq : p ∈ support r) :
    p = realPoint (relayPoint (lastCol F).val 0 false) ∧
      r.getLast? = some (relayPoint (lastCol F).val 0 false) := by
  have notTile {a b : ℕ} (arc : (columnPatch F j i).Arc a b) (h : p ∈ support arc.route) : False :=
    Set.disjoint_left.mp (columnArc_disjoint_transfer F j i arc) hp h
  cases kind with
  | internal _ _ arc => exact (notTile arc hq).elim
  | clause port _ c literal _ _ _ trace =>
    rw [trace] at hq
    exact (hq.elim (Set.disjoint_left.mp (clauseArm_disjoint_transfer F c literal true) hp)
      (notTile ((columnPatch F j i).exitArc port))).elim
  | relay port _ k east _ _ trace =>
    rw [trace] at hq
    rcases hq with arm | stub
    · obtain ⟨last, row, _, point⟩ :=
        relayToStations_relayArm_contact F k.val _ _ (!east) (column_le_lastCol F k) hp arm
      exact ⟨point, by simp [relayArm, List.getLast?_append, last, row, lastCol_even]⟩
    · exact (notTile ((columnPatch F j i).exitArc port) stub).elim

private theorem fanTileSource_transfer_contact {F : Formula n} {lane : Fin (grouped F).length}
    {u : Fin (Numbering.added (fanPatch F lane).instruction)} {r : Route}
    (kind : FanTileSourceRoute F lane u r) {p : ℝ × ℝ}
    (hp : p ∈ support (relayToStations F)) (hq : p ∈ support r) :
    p = realPoint (relayPoint (lastCol F).val 0 false) ∧
      r.getLast? = some (relayPoint (lastCol F).val 0 false) := by
  have notTile {k : Fin (grouped F).length} {a b : ℕ} (arc : (fanPatch F k).Arc a b)
      (h : p ∈ support arc.route) : False :=
    Set.disjoint_left.mp (fanArc_disjoint_transfer F k arc) hp h
  cases kind with
  | internal _ _ arc => exact (notTile arc hq).elim
  | relay =>
    obtain ⟨_, _, trace, _, _, _, finish, _⟩ := fanRelayLinkRoute_draws_arc F lane true
    rw [trace] at hq
    rcases hq with jog | stub
    · obtain ⟨row, _, point⟩ := relayToStations_fan_contact F lane false hp jog
      exact ⟨point, finish.symm.trans ((gridVertexPositions_relay F _ true).trans
        (congrArg some ((relayStationPoint_final F lane true).trans (row ▸ rfl))))⟩
    · exact (notTile ((fanPatch F lane).exitArc (fanRelayPort F lane)) stub).elim
  | next b adjacent _ =>
    rw [fanTileLinkRoute_support] at hq
    have hab : lane < b := Fin.mk_lt_mk.mpr (by omega)
    rcases hq with (stub | rail) | stub
    · exact (notTile (fanVariableExitArc F lane) stub).elim
    · exact (Set.disjoint_left.mp (relayToStations_disjoint_fanRail F hab) hp rail).elim
    · exact (notTile (fanVariableEntryArc F b) stub).elim
  | station _ =>
    rw [stationFanLinkRoute_support] at hq
    rcases hq with connector | stub
    · exact Bool.noConfusion (relayToStations_stationFan_contact F lane true hp connector).1
    · exact (notTile (fanVariableExitArc F lane) stub).elim

private theorem complementArc_transfer_contact (F : Formula n) (v : Fin (n + 1)) {u w : ℕ}
    (arc : (complementPatch F v).Arc u w) {p : ℝ × ℝ}
    (hp : p ∈ support (relayToStations F)) (hq : p ∈ support arc.route) :
    (0 = u ∨ 0 = w) ∧ p = realPoint (variableRailPoint F 0 false) ∧
      (arc.route.head? = some (variableRailPoint F 0 false) ∨
        arc.route.getLast? = some (variableRailPoint F 0 false)) := by
  obtain ⟨r, hr, trace⟩ := arc.supporting_route
  obtain ⟨first, point⟩ := relayToStations_complement_contact F v hr hp (trace ▸ hq)
  have mem : 0 ∈ (patchTemplateGraph (complementPatch F v).instruction).vertices :=
    ExclusiveOr.slabGraph_vertices.symm ▸ (by decide : 0 ∈ List.range 12)
  obtain ⟨incident, endpoint⟩ :=
    arc.contact_at_vertex mem (first ▸ complementTerminal F v true false) (point ▸ hq)
  exact ⟨incident, point, endpoint⟩

private theorem stationSource_transfer_contact {F : Formula n} (nonempty : F.isEmpty = false)
    {v : Fin (n + 1)} {positive exit : Bool} {r : Route}
    (kind : SignedVariableSourceRoute F v positive exit r) {p : ℝ × ℝ}
    (hp : p ∈ support (relayToStations F)) (hq : p ∈ support r) :
    p = realPoint (variableRailPoint F 0 false) ∧
      (r.head? = some (variableRailPoint F 0 false) ∨
        r.getLast? = some (variableRailPoint F 0 false)) := by
  cases kind with
  | complement =>
    exact (complementArc_transfer_contact F v
      ((complementPatch F v).entryArc (complementPort F v positive)) hp hq).2
  | fan lane _ first =>
    rw [stationFanLinkRoute_support] at hq
    rcases hq with connector | stub
    · obtain ⟨_, rank, point⟩ := relayToStations_stationFan_contact F lane false hp connector
      exact ⟨point, Or.inl (rank ▸ (stationFanLinkRoute_entry_valid F lane first).1)⟩
    · exact (Set.disjoint_left.mp (fanArc_disjoint_transfer F lane
        (fanVariableEntryArc F lane)) hp stub).elim
  | rail _ =>
    obtain ⟨rank, point⟩ := relayToStations_emptyStation_contact F _ hp hq
    exact ⟨point, Or.inl (by simp [emptyStationRoute, rank])⟩
  | bridge _ =>
    exact (Set.disjoint_left.mp (relayToStations_disjoint_variableBridge F _) hp hq).elim
  | returnArc _ _ =>
    exact (Set.disjoint_left.mp (hostReturn_disjoint_relayToStations F nonempty) hq hp).elim

/-- A different classified route meets the transfer only at a shared endpoint.
The transfer is used in layouts with at least one clause. -/
theorem GridSourceRoute.relayToStations_contact {F : Formula n} (nonempty : F.isEmpty = false)
    {u : ℕ} {r : Route} (kind : GridSourceRoute F u r) (ne : r ≠ relayToStations F)
    {p : ℝ × ℝ} (hp : p ∈ support (relayToStations F)) (hq : p ∈ support r) :
    SharedRouteEndpoint r (relayToStations F) p := by
  have ⟨start, finish⟩ := relayToStations_endpoints F
  cases kind with
  | clause _ _ route =>
    exact (Set.disjoint_left.mp (clauseSource_disjoint_transfer route) hp hq).elim
  | relay _ _ route =>
    exact (Set.disjoint_left.mp (relaySource_disjoint_transfer route ne) hp hq).elim
  | column _ _ _ _ _ _ route =>
    obtain ⟨point, ends⟩ := columnTileSource_transfer_contact route hp hq
    exact ⟨_, point, Or.inr ends, Or.inl start⟩
  | fan _ _ _ _ _ route =>
    obtain ⟨point, ends⟩ := fanTileSource_transfer_contact route hp hq
    exact ⟨_, point, Or.inr ends, Or.inl start⟩
  | station _ _ _ route =>
    obtain ⟨point, ends⟩ := stationSource_transfer_contact nonempty route hp hq
    exact ⟨_, point, ends, Or.inr finish⟩
  | complement v _ _ _ _ route =>
    cases route with
    | station positive =>
      obtain ⟨_, point, ends⟩ := complementArc_transfer_contact F v
        ((complementPatch F v).exitArc (complementPort F v positive)) hp hq
      exact ⟨_, point, ends, Or.inr finish⟩
    | internal _ _ arc =>
      have incident := (complementArc_transfer_contact F v arc hp hq).1
      change 0 = 4 + _ ∨ 0 = 4 + _ at incident
      omega

-- Three repeated negative literals leave the first signed station without a fan.
private example :
    let F : Formula 1 := [fun _ => (0, false)]
    let lane : Fin (grouped F).length := ⟨0, by decide⟩
    realPoint (relayPoint (lastCol F).val 0 false) ∈
        support (relayToStations F) ∩ support (fanRelayLinkRoute F lane true) ∧
      realPoint (variableRailPoint F 0 false) ∈
        support (relayToStations F) ∩ support (emptyStationRoute F 0) := by
  let F : Formula 1 := [fun _ => (0, false)]
  let lane : Fin (grouped F).length := ⟨0, by decide⟩
  have jog : (fanRoute F lane false).head? = some (relayPoint (lastCol F).val 0 false) :=
    (fanRoute_head F lane false).trans (congrArg some (relayStationPoint_final F lane true))
  obtain ⟨start, finish⟩ := relayToStations_endpoints F
  refine ⟨⟨Or.inl ⟨_, List.mem_of_mem_head? start, rfl⟩, ?_⟩,
    ⟨Or.inl ⟨_, List.mem_of_getLast? finish, rfl⟩, Or.inl ⟨_, List.mem_cons_self, rfl⟩⟩⟩
  rw [(fanRelayLinkRoute_draws_arc F lane true).2.2.1]
  exact Or.inl (Or.inl ⟨_, List.mem_of_mem_head? jog, rfl⟩)

end Cslib.Complexity.Plesnik.Layout
