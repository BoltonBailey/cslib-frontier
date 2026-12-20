/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.PatchPorts
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes.TileArcs
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes.ColumnArms
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes.FanLinks
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes.Stations
public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Routes
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes.Internal.Support
import CslibFrontier.Tactic.LinarithCast

/-!
# Geometric contact and separation invariants for relay and variable connectors

Classify the relay-array connectors (`GridRelayConnector`) and variable-side connectors
(`GridVariableConnector`), and prove that distinct connectors meet tile arcs, column arms,
and one another only at shared route endpoints.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal SlotGraph
open Graph.OrthogonalDrawing (SharedRouteEndpoint)
open Internal

variable {n : ℕ}

/-! ### Relay-array connectors -/

private theorem relayBridge_contact_arm {j lane k row : ℕ} {upper east : Bool} {p : ℝ × ℝ}
    (hp : p ∈ support (relayBridge j lane)) (hq : p ∈ support (relayArm k row upper east)) :
    let q := relayPoint k row upper
    p = realPoint q ∧ ((relayBridge j lane).head? = some q ∨
      (relayBridge j lane).getLast? = some q) := by
  obtain ⟨rfl, atEnd, point⟩ := relayBridge_arm_contact hp hq
  refine ⟨point, ?_⟩
  rcases atEnd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem relayTurn_contact_arm {j k lanes row : ℕ} {down upper east : Bool}
    (positive : 0 < lanes) {p : ℝ × ℝ}
    (hp : p ∈ support (relayTurn j lanes down)) (hq : p ∈ support (relayArm k row upper east)) :
    let q := relayPoint k row upper
    p = realPoint q ∧ ((relayTurn j lanes down).head? = some q ∨
      (relayTurn j lanes down).getLast? = some q) := by
  obtain ⟨gaps, rfl, rfl, point⟩ := relayTurn_arm_contact positive hp hq
  obtain ⟨start, finish⟩ := relayTurn_endpoints j lanes down
  refine ⟨point, ?_⟩
  rcases gaps with rfl | rfl
  · exact Or.inl start
  · exact Or.inr finish

/-- The basic relay exit routes internal to the relay array. -/
inductive GridRelayConnector (F : Formula n) : Route → Prop
  /-- A bridge between adjacent relay vertices of a column. -/
  | bridge (j : Fin (columns F)) (lane : ℕ) (near : lane + 1 < 3 * F.length) :
      GridRelayConnector F
        (if j.val % 2 = 0 then (relayBridge j.val lane).reverse else relayBridge j.val lane)
  /-- A turn between consecutive relay columns. -/
  | turn (j : Fin (columns F)) (next : j.val + 1 < columns F) :
      GridRelayConnector F (relayTurn j.val (3 * F.length) (j.val % 2 == 0))

/-- The bridge uses the same support in either column orientation. -/
theorem relayBridge_support_oriented (j lane : ℕ) :
    support (if j % 2 = 0 then (relayBridge j lane).reverse else relayBridge j lane) =
      support (relayBridge j lane) := by
  split <;> simp only [support_reverse]

private theorem GridRelayConnector.bounds {F : Formula n} {r : Route}
    (kind : GridRelayConnector F r) {p : ℝ × ℝ} (hp : p ∈ support r) :
    0 < p.1 ∧ p.1 ≤ 282 * (F.length : ℝ) + 46 := by
  cases kind with
  | bridge j lane _ =>
    rw [relayBridge_support_oriented] at hp
    have hx := (relayBridge_bounds hp).1
    have hj : j.val ≤ 6 * F.length := by
      have := j.isLt.trans_le (columns_eq F).le
      omega
    constructor <;> cast_linarith only [hx, hj, Nat.zero_le j.val]
  | turn j next =>
    have hj : j.val + 1 ≤ 6 * F.length := by
      have := next.trans_le (columns_eq F).le
      omega
    have h := (relayTurn_bounds (by omega) hp).1
    constructor <;> cast_linarith only [h.1, h.2, hj, Nat.zero_le j.val]

/-- A bridge or turn in the relay array is disjoint from each placed tile arc. -/
theorem GridRelayConnector.disjoint_patchArc {F : Formula n} {r : Route}
    (kind : GridRelayConnector F r) {tile : PlacedPatch (Name F)} (mem : tile ∈ placedPatches F)
    {u v : ℕ} (arc : tile.Arc u v) : Disjoint (support r) (support arc.route) := by
  rcases placedPatches_cases F mem with ⟨j, i, rfl⟩ | ⟨lane, rfl⟩ | ⟨v, rfl⟩
  · refine arc.disjoint_of_supporting_routes fun _ hs => ?_
    cases kind with
    | bridge k lane _ =>
      rw [relayBridge_support_oriented]
      exact relayBridge_disjoint_tile F k.val lane j i hs
    | turn k _ => exact relayTurn_disjoint_tile F k.val _ j i hs
  · have present : 1 ≤ F.length := by
      have := lane.isLt.trans_le (grouped_length F).le
      omega
    refine arc.disjoint_of_supporting_routes fun _ listed =>
      Set.disjoint_left.mpr fun p hp hq => ?_
    cast_linarith only [(kind.bounds hp).2,
      (placedFanTile_support_bounds F lane listed hq).1.1, present]
  · refine arc.disjoint_of_supporting_routes fun _ listed =>
      Set.disjoint_left.mpr fun p hp hq => ?_
    have lower := (variableComplement_bounds F v listed hq).1.1
    rw [variableRailPoint_column] at lower
    cast_linarith only [(kind.bounds hp).2, lower, Nat.zero_le F.length]

private theorem GridRelayConnector.contact_arm {F : Formula n} {r : Route}
    (kind : GridRelayConnector F r) (a : ColumnArm F) {p : ℝ × ℝ}
    (hp : p ∈ support r) (hq : p ∈ support a.route) :
    p = realPoint a.outer ∧ (r.head? = some a.outer ∨ r.getLast? = some a.outer) := by
  cases a with
  | clause c literal upper =>
    rw [ColumnArm.route_clause, support_reverse] at hq
    exact ((not_lt_of_ge (clauseArm_support hq).2.2) (kind.bounds hp).1).elim
  | relay j lane upper east =>
    rw [ColumnArm.outer_relay]
    rw [ColumnArm.route_relay] at hq
    cases kind with
    | bridge k index _ =>
      by_cases down : k.val % 2 = 0
      · simp only [down, ite_true, support_reverse] at hp
        simpa only [down, ite_true, List.head?_reverse, List.getLast?_reverse, or_comm] using
          relayBridge_contact_arm hp hq
      · simp only [down, ite_false] at hp ⊢
        exact relayBridge_contact_arm hp hq
    | turn k next =>
      have := next.trans_le (columns_eq F).le
      exact relayTurn_contact_arm (by omega) hp hq

/-- A relay bridge or turn meets a joined column arm only at the arm's outer
endpoint, which must also be an endpoint of the connector. -/
theorem ColumnArmJoin.contact_relayConnector {F : Formula n} (a : ColumnArmJoin F)
    {r : Route} (kind : GridRelayConnector F r) {p : ℝ × ℝ}
    (hp : p ∈ support a.route) (hq : p ∈ support r) :
    p = realPoint a.arm.outer ∧
      (if a.exit then a.route.getLast? else a.route.head?) = some a.arm.outer ∧
      (r.head? = some a.arm.outer ∨ r.getLast? = some a.arm.outer) := by
  obtain ⟨trace, _, outer⟩ := a.route_spec
  have away := kind.disjoint_patchArc (columnPatch_mem F a.col a.piece)
    (portArc a.tile a.port a.exit)
  rw [portArc_route] at away
  obtain ⟨point, endR⟩ := kind.contact_arm a.arm hq
    ((trace ▸ hp).resolve_right fun atStub => Set.disjoint_left.mp away hq atStub)
  exact ⟨point, outer, endR⟩

/-! ### Variable connectors and shared rail / stub helpers -/

/-- Connectors from the relay array to the fan, between fan tiles, or at the signed stations. -/
inductive GridVariableConnector (F : Formula n) : Route → Prop
  /-- An arc joining a final-column relay to a fan tile. -/
  | fanRelay (lane : Fin (grouped F).length) (exit : Bool) :
      GridVariableConnector F (fanRelayLinkRoute F lane exit)
  /-- An arc between adjacent fan tiles serving the same sign. -/
  | fanNext (a b : Fin (grouped F).length) (adjacent : a.val + 1 = b.val)
      (same : target F (grouped F)[a.val] = target F (grouped F)[b.val]) :
      GridVariableConnector F (fanTileLinkRoute F a b)
  /-- An arc joining the first or last fan tile of a sign to its station. -/
  | fanStation (lane : Fin (grouped F).length) (exit : Bool)
      (atEnd : ∀ j : Fin (grouped F).length,
        target F (grouped F)[j.val] = target F (grouped F)[lane.val] →
          if exit then j ≤ lane else lane ≤ j) :
      GridVariableConnector F (stationFanLinkRoute F lane exit)
  /-- An arc at the complement tile serving a signed station. -/
  | complement (v : Fin (n + 1)) (positive exit : Bool) :
      GridVariableConnector F (complementStationRoute F v positive exit)
  /-- The alternate arc of a station with no fan. -/
  | emptyStation (v : Fin (n + 1)) (positive : Bool)
      (empty : ∀ o ∈ grouped F,
        (Base.signedVariable v positive : Name F) ≠ .variable (target F o).1 (target F o).2) :
      GridVariableConnector F (emptyStationRoute F (2 * v.val + (!positive).toNat))
  /-- A bridge continuing to the next signed station. -/
  | variableBridge (v : Fin (n + 1)) (positive : Bool) (next : v.val < n ∨ positive = true) :
      GridVariableConnector F (Layout.variableBridge F (2 * v.val + (!positive).toNat))

private def slabPort (second : Bool) : Fin 2 :=
  ⟨second.toNat, by cases second <;> decide⟩

private theorem variableRail_realX (F : Formula n) (rank : ℕ) (exit : Bool) :
    ((variableRailPoint F rank exit).1 : ℝ) = 288 * (F.length : ℝ) + 92 := by
  rw [variableRailPoint_column]
  push_cast
  rfl

private theorem fanRail_realX (F : Formula n) (lane : Fin (grouped F).length) (exit : Bool) :
    ((fanRailPoint F lane exit).1 : ℝ) = 288 * (F.length : ℝ) + 92 :=
  variableRail_realX F 0 false

private theorem fanRelay_realX (F : Formula n) (lane : ℕ) (upper : Bool) :
    (realPoint (relayPoint (lastCol F).val lane upper)).1 = 282 * (F.length : ℝ) + 46 := by
  simp only [realPoint, relayPoint, lastCol_val, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem support_pair_x {a b : Point} (same : (a.1 : ℝ) = (b.1 : ℝ))
    {p : ℝ × ℝ} (hp : p ∈ support [a, b]) : p.1 = (a.1 : ℝ) := by
  rw [support_pair] at hp
  have hx := (mem_segment_bounds hp).1
  simpa only [realPoint, ← same, Set.uIcc_self, Set.mem_singleton_iff] using hx

private theorem fanRoute_x_le (F : Formula n) (lane : Fin (grouped F).length) (upper : Bool)
    {p : ℝ × ℝ} (hp : p ∈ support (fanRoute F lane upper)) :
    p.1 ≤ 288 * (F.length : ℝ) + 92 - 2 := by
  have bound := (support_bounds_of_points (fun _ h => fanRoute_fits F lane upper h) hp).2.1
  cast_linarith only [bound]

private theorem columnArc_support_west (F : Formula n) (j : Fin (columns F))
    (i : Fin (Layout.column F j).length) {u v : ℕ}
    (arc : (columnPatch F j i).Arc u v) {p : ℝ × ℝ} (hp : p ∈ support arc.route) :
    p.1 < 282 * (F.length : ℝ) + 46 := by
  obtain ⟨_, listed, trace⟩ := arc.supporting_route
  have hj : j.val ≤ 6 * F.length := by
    have := j.isLt.trans_le (columns_eq F).le
    omega
  cast_linarith only [(placedTile_support_bounds F j i listed (trace ▸ hp)).1.2, hj]

private theorem fanArc_support_east (F : Formula n) (lane : Fin (grouped F).length) {u v : ℕ}
    (arc : (fanPatch F lane).Arc u v) {p : ℝ × ℝ} (hp : p ∈ support arc.route) :
    282 * (F.length : ℝ) + 46 < p.1 := by
  obtain ⟨_, listed, trace⟩ := arc.supporting_route
  linarith [(placedFanTile_support_bounds F lane listed (trace ▸ hp)).1.1]

private theorem complementArc_support_ge_rail (F : Formula n) (v : Fin (n + 1)) {u w : ℕ}
    (arc : (complementPatch F v).Arc u w) {p : ℝ × ℝ} (hp : p ∈ support arc.route) :
    288 * (F.length : ℝ) + 92 ≤ p.1 := by
  obtain ⟨_, listed, trace⟩ := arc.supporting_route
  have lower := (variableComplement_bounds F v listed (trace ▸ hp)).1.1
  rwa [variableRail_realX] at lower

private theorem fanRelayPort_landing (F : Formula n) (lane : Fin (grouped F).length) (exit : Bool) :
    (patchTemplateGraph (fanPatch F lane).instruction).drawingPosition (fanPatch F lane).drawing
      (2 * (fanRelayPort F lane).val + exit.toNat) = (fanRoute F lane (!exit)).getLastD (0, 0) := by
  rw [fanRelayPort_val]
  cases exit
  · exact fanPatch_terminal_position F lane 0
  · exact fanPatch_terminal_position F lane 1

/-! ### Contacts across the final relay line and internal tile arcs -/

private theorem fanRelayLinkRoute_line (F : Formula n) (lane : Fin (grouped F).length)
    (exit : Bool) {p : ℝ × ℝ} (hp : p ∈ support (fanRelayLinkRoute F lane exit)) :
    let route := fanRelayLinkRoute F lane exit
    let q := relayPoint (lastCol F).val lane.val (!exit)
    282 * (F.length : ℝ) + 46 ≤ p.1 ∧
      (p.1 = 282 * (F.length : ℝ) + 46 → p = realPoint q ∧
        (route.head? = some q ∨ route.getLast? = some q)) := by
  obtain ⟨_, _, trace, _, _, start, finish, _⟩ := fanRelayLinkRoute_draws_arc F lane exit
  have pin := (gridVertexPositions_relay F (relayId F (lastCol F) (grouped F)[lane.val]) exit).trans
    (congrArg some (relayStationPoint_final F lane exit))
  have endpoint : (fanRelayLinkRoute F lane exit).head? =
      some (relayPoint (lastCol F).val lane.val (!exit)) ∨
      (fanRelayLinkRoute F lane exit).getLast? =
        some (relayPoint (lastCol F).val lane.val (!exit)) := by
    cases exit
    · exact Or.inl (start.symm.trans pin)
    · exact Or.inr (finish.symm.trans pin)
  rcases (trace ▸ hp) with jog | stub
  · obtain ⟨lower, boundary⟩ := fanRoute_relay_contact F lane (!exit) jog
    rw [fanRelay_realX] at lower boundary
    exact ⟨lower, fun h => ⟨boundary h, endpoint⟩⟩
  · have west := fanArc_support_east F lane (portArc (fanPatch F lane) (fanRelayPort F lane) exit)
      (portArc_route (fanPatch F lane) (fanRelayPort F lane) exit ▸ stub)
    exact ⟨west.le, fun eq => (west.ne eq.symm).elim⟩

private theorem GridVariableConnector.line {F : Formula n} {r : Route}
    (kind : GridVariableConnector F r) {p : ℝ × ℝ} (hp : p ∈ support r) :
    282 * (F.length : ℝ) + 46 ≤ p.1 ∧
      (p.1 = 282 * (F.length : ℝ) + 46 →
        ∃ (lane : Fin (grouped F).length) (upper : Bool),
          let q := relayPoint (lastCol F).val lane.val upper
          p = realPoint q ∧ (r.head? = some q ∨ r.getLast? = some q)) := by
  have strict (h : 282 * (F.length : ℝ) + 46 < p.1) :
      282 * (F.length : ℝ) + 46 ≤ p.1 ∧
        (p.1 = 282 * (F.length : ℝ) + 46 →
          ∃ (lane : Fin (grouped F).length) (upper : Bool),
            let q := relayPoint (lastCol F).val lane.val upper
            p = realPoint q ∧ (r.head? = some q ∨ r.getLast? = some q)) :=
    ⟨h.le, fun eq => (h.ne eq.symm).elim⟩
  have onRail {a b : Point} (ha : (a.1 : ℝ) = 288 * (F.length : ℝ) + 92)
      (hb : (b.1 : ℝ) = 288 * (F.length : ℝ) + 92) (hit : p ∈ support [a, b]) :
      282 * (F.length : ℝ) + 46 < p.1 := by
    have hx := (support_pair_x (ha.trans hb.symm) hit).trans ha
    linarith only [hx, Nat.cast_nonneg (α := ℝ) F.length]
  cases kind with
  | fanRelay lane exit =>
    obtain ⟨lower, boundary⟩ := fanRelayLinkRoute_line F lane exit hp
    exact ⟨lower, fun h => ⟨lane, !exit, boundary h⟩⟩
  | fanNext a b _ _ =>
    apply strict
    rcases (fanTileLinkRoute_support F a b ▸ hp) with (atA | rail) | atB
    · exact fanArc_support_east F a (fanVariableExitArc F a) atA
    · exact onRail (fanRail_realX F a true) (fanRail_realX F b false) rail
    · exact fanArc_support_east F b (fanVariableEntryArc F b) atB
  | fanStation lane exit _ =>
    apply strict
    rcases (stationFanLinkRoute_support F lane exit ▸ hp) with rail | atTile
    · rw [stationFanConnector_points] at rail
      cases exit
      · exact onRail (variableRail_realX F _ false) (fanRail_realX F lane false) rail
      · exact onRail (fanRail_realX F lane true) (variableRail_realX F _ true) rail
    · cases exit
      · exact fanArc_support_east F lane (fanVariableEntryArc F lane) atTile
      · exact fanArc_support_east F lane (fanVariableExitArc F lane) atTile
  | complement v positive exit =>
    apply strict
    have hp' : p ∈ support
        (portArc (complementPatch F v) (complementPort F v positive) exit).route := by
      rw [portArc_route]
      exact hp
    have lower := complementArc_support_ge_rail F v
      (portArc (complementPatch F v) (complementPort F v positive) exit) hp'
    linarith only [lower, Nat.cast_nonneg (α := ℝ) F.length]
  | emptyStation v positive _ =>
    exact strict (onRail (variableRail_realX F _ false) (variableRail_realX F _ true) hp)
  | variableBridge v positive _ =>
    exact strict (onRail (variableRail_realX F _ true) (variableRail_realX F _ false) hp)

/-- A variable connector can meet a joined column arm only at the arm's outer
endpoint, which must also be an endpoint of the connector. -/
theorem GridVariableConnector.contact_columnArm {F : Formula n} {r : Route}
    (kind : GridVariableConnector F r) (a : ColumnArmJoin F)
    {p : ℝ × ℝ} (hp : p ∈ support r) (hq : p ∈ support a.route) :
    p = realPoint a.arm.outer ∧ (r.head? = some a.arm.outer ∨ r.getLast? = some a.arm.outer) ∧
      (if a.exit then a.route.getLast? else a.route.head?) = some a.arm.outer := by
  obtain ⟨trace, _, outer⟩ := a.route_spec
  have west : p.1 ≤ 282 * (F.length : ℝ) + 46 ∧
      (p.1 = 282 * (F.length : ℝ) + 46 → p = realPoint a.arm.outer) := by
    rcases (trace ▸ hq) with onArm | onStub
    · exact a.arm.support_west (columnArc_support_west F a.col a.piece
        (portArc a.tile a.port a.exit) (a.wall_eq ▸ wall_mem_portArc a.tile a.port a.exit)) onArm
    · have lt := columnArc_support_west F a.col a.piece (portArc a.tile a.port a.exit)
        (portArc_route _ _ _ ▸ onStub)
      exact ⟨lt.le, fun eq => (lt.ne eq).elim⟩
  obtain ⟨east, onR⟩ := kind.line hp
  have line := west.1.antisymm east
  obtain ⟨_, _, point, endR⟩ := onR line
  have point' := west.2 line
  exact ⟨point', (realPoint_injective (point.symm.trans point')) ▸ endR, outer⟩

/-- A variable connector can meet a relay bridge or turn only at a shared vertex
on the final relay line. -/
theorem GridVariableConnector.contact_relayConnector {F : Formula n} {r t : Route}
    (kind : GridVariableConnector F r) (relay : GridRelayConnector F t)
    {p : ℝ × ℝ} (hp : p ∈ support r) (hq : p ∈ support t) :
    ∃ (lane : Fin (grouped F).length) (upper : Bool),
      let q := relayPoint (lastCol F).val lane.val upper
      p = realPoint q ∧ (r.head? = some q ∨ r.getLast? = some q) ∧
        (t.head? = some q ∨ t.getLast? = some q) := by
  obtain ⟨east, contact⟩ := kind.line hp
  obtain ⟨lane, upper, point, endpoint⟩ := contact ((relay.bounds hq).2.antisymm east)
  let a := ColumnArm.relay (lastCol F) lane.val upper false
  have outer : a.outer = relayPoint (lastCol F).val lane.val upper :=
    ColumnArm.outer_relay (lastCol F) lane.val upper false
  have onArm : p ∈ support a.route := Or.inl
    ⟨a.outer, List.mem_of_getLast? a.route_endpoints.2, point.trans (congrArg realPoint outer.symm)⟩
  obtain ⟨_, atEnd⟩ := relay.contact_arm a hq onArm
  rw [outer] at atEnd
  exact ⟨lane, upper, point, endpoint, atEnd⟩

private theorem placedPatches_arc_contact_internal (F : Formula n)
    {other tile : PlacedPatch (Name F)}
    (installed : other ∈ placedPatches F) (mem : tile ∈ placedPatches F)
    {x y : ℕ} (stub : other.Arc x y) (exit : Bool)
    (boundary : (if exit then y else x) < patchTerminalCount other.instruction) {u v : ℕ}
    (arc : tile.Arc (patchTerminalCount tile.instruction + u)
      (patchTerminalCount tile.instruction + v))
    {p : ℝ × ℝ} (hq : p ∈ support arc.route) {r : Route}
    (ends : (if exit then r.head? else r.getLast?) =
      (if exit then stub.route.head? else stub.route.getLast?))
    (hit : p ∈ support stub.route) :
    SharedRouteEndpoint r arc.route p := by
  obtain ⟨q, point, atStub, atArc⟩ :=
    placedPatches_stub_contact_internal F installed mem stub exit boundary arc hit hq
  refine ⟨q, point, ?_, atArc⟩
  cases exit
  · exact Or.inr (ends.trans atStub)
  · exact Or.inl (ends.trans atStub)

private theorem complementArc_rail_label {F : Formula n} (v : Fin (n + 1))
    {u w : ℕ} (arc : (complementPatch F v).Arc u w) {p : ℝ × ℝ}
    (hit : p ∈ support arc.route) (rail : p.1 = 288 * (F.length : ℝ) + 92) :
    ∃ label < patchTerminalCount (complementPatch F v).instruction,
      p = realPoint ((patchTemplateGraph (complementPatch F v).instruction).drawingPosition
        (complementPatch F v).drawing label) := by
  obtain ⟨_, listed, trace⟩ := arc.supporting_route
  obtain ⟨sign, out, point⟩ := variableComplement_rail_contact F v listed (trace ▸ hit)
    (rail.trans (variableRail_realX F _ false).symm)
  let label := 2 * sign.toNat + out.toNat
  have atLabel : Graph.drawingPosition ExclusiveOr.slabGraph (variableComplement F v) label =
      variableRailPoint F (2 * v.val + sign.toNat) out := by
    simpa only [Bool.not_not, label] using complementTerminal F v (!sign) out
  exact ⟨label, show label < 4 from by cases sign <;> cases out <;> decide,
    point.trans (congrArg realPoint atLabel.symm)⟩

private theorem rail_disjoint_internal {F : Formula n} {t : Route}
    (atRail : ∀ {p}, p ∈ support t → p.1 = 288 * (F.length : ℝ) + 92)
    {tile : PlacedPatch (Name F)} (mem : tile ∈ placedPatches F) {u v : ℕ}
    (arc : tile.Arc (patchTerminalCount tile.instruction + u)
      (patchTerminalCount tile.instruction + v)) :
    Disjoint (support t) (support arc.route) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  have x := atRail hp
  rcases placedPatches_cases F mem with ⟨j, i, rfl⟩ | ⟨lane, rfl⟩ | ⟨w, rfl⟩
  · linarith only [columnArc_support_west F j i arc hq, x, Nat.cast_nonneg (α := ℝ) F.length]
  · obtain ⟨_, listed, trace⟩ := arc.supporting_route
    obtain ⟨upper, point⟩ := placedFanTile_rail_contact F lane listed (trace ▸ hq)
      (x.trans (variableRail_realX F 0 false).symm)
    have ht : patchTerminalCount (fanPatch F lane).instruction = 4 := rfl
    exact fanArc_avoids_rail F lane upper arc
      (by cases upper <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega)
      (by cases upper <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega) (point ▸ hq)
  · obtain ⟨label, below, point⟩ := complementArc_rail_label w arc hq x
    exact arc_avoids arc ((patchTemplateGraph_vertices _).symm ▸
      List.mem_range.mpr (below.trans_le (Nat.le_add_right _ _))) (by omega) (by omega) (point ▸ hq)

private theorem fanRoute_disjoint_internal {F : Formula n} (lane : Fin (grouped F).length)
    (upper : Bool) {tile : PlacedPatch (Name F)} (mem : tile ∈ placedPatches F) {u v : ℕ}
    (arc : tile.Arc (patchTerminalCount tile.instruction + u)
      (patchTerminalCount tile.instruction + v)) :
    Disjoint (support (fanRoute F lane upper)) (support arc.route) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  rcases placedPatches_cases F mem with ⟨j, i, rfl⟩ | ⟨l, rfl⟩ | ⟨w, rfl⟩
  · have fan := (fanRoute_relay_contact F lane upper hp).1
    rw [fanRelay_realX] at fan
    linarith only [fan, columnArc_support_west F j i arc hq]
  · obtain ⟨_, listed, trace⟩ := arc.supporting_route
    obtain ⟨rfl, point⟩ := fanRoute_tile_contact F lane l upper listed hp (trace ▸ hq)
    have landing := Bool.not_not upper ▸ fanRelayPort_landing F lane (!upper)
    exact terminal_not_incident_internal (fanRelayPort F lane) (!upper) u v
      (arc_incident_of_terminal arc (fanRelayPort F lane) (!upper) landing (point ▸ hq))
  · linarith only [complementArc_support_ge_rail F w arc hq, fanRoute_x_le F lane upper hp]

/-- A variable connector and a wholly internal tile arc can meet only at
a common internal endpoint. -/
theorem GridVariableConnector.contact_internal {F : Formula n} {r : Route}
    (kind : GridVariableConnector F r) {tile : PlacedPatch (Name F)}
    (mem : tile ∈ placedPatches F) {u v : ℕ}
    (arc : tile.Arc (patchTerminalCount tile.instruction + u)
      (patchTerminalCount tile.instruction + v))
    {p : ℝ × ℝ} (hp : p ∈ support r) (hq : p ∈ support arc.route) :
    SharedRouteEndpoint r arc.route p := by
  have fromStub {other : PlacedPatch (Name F)} (installed : other ∈ placedPatches F)
      {x y : ℕ} (stub : other.Arc x y) (exit : Bool)
      (boundary : (if exit then y else x) < patchTerminalCount other.instruction) :=
    placedPatches_arc_contact_internal F installed mem stub exit boundary arc hq (r := r)
  have fromPort {other : PlacedPatch (Name F)} (installed : other ∈ placedPatches F)
      (port : Fin other.instruction.portCount) (exit : Bool)
      (ends : (if exit then r.head? else r.getLast?) =
        (if exit then (other.exitArc port).route.head?
          else (other.entryArc port).route.getLast?))
      (hit : p ∈ support (if exit then (other.exitArc port).route
        else (other.entryArc port).route)) :=
    fromStub installed (portArc other port exit) exit
      (by cases exit <;> exact patchTerminal_lt port _)
      (ends.trans (by cases exit <;> simp only [portArc_route, ite_true, ite_false,
        Bool.false_eq_true])) (portArc_route _ _ _ ▸ hit)
  have railPair {a b : Point} (ha : (a.1 : ℝ) = 288 * (F.length : ℝ) + 92)
      (hb : (b.1 : ℝ) = 288 * (F.length : ℝ) + 92) (hit : p ∈ support [a, b]) : False :=
    Set.disjoint_left.mp (rail_disjoint_internal
      (fun hit' => (support_pair_x (ha.trans hb.symm) hit').trans ha) mem arc) hit hq
  cases kind with
  | fanRelay lane exit =>
    rcases ((fanRelayLinkRoute_draws_arc F lane exit).2.2.1 ▸ hp) with jog | stub
    · exact (Set.disjoint_left.mp (fanRoute_disjoint_internal lane (!exit) mem arc) jog hq).elim
    · exact fromPort (fanPatch_mem F lane) (fanRelayPort F lane) exit
        (fanRelayLinkRoute_internal_end F lane exit) stub
  | fanNext a b adjacent _ =>
    have ends := fanTileLinkRoute_valid F a b adjacent
    rcases (fanTileLinkRoute_support F a b ▸ hp) with (atA | rail) | atB
    · exact fromStub (fanPatch_mem F a) (fanVariableExitArc F a) true (show 3 < 4 by decide)
        (ends.1.trans (fanVariableExitArc F a).start.symm) atA
    · exact (railPair (fanRail_realX F a true) (fanRail_realX F b false) rail).elim
    · exact fromStub (fanPatch_mem F b) (fanVariableEntryArc F b) false (show 2 < 4 by decide)
        (ends.2.1.trans (fanVariableEntryArc F b).finish.symm) atB
  | fanStation lane exit atEnd =>
    rcases (stationFanLinkRoute_support F lane exit ▸ hp) with rail | stub
    · rw [stationFanConnector_points] at rail
      cases exit
      · exact (railPair (variableRail_realX F _ false) (fanRail_realX F lane false) rail).elim
      · exact (railPair (fanRail_realX F lane true) (variableRail_realX F _ true) rail).elim
    · cases exit
      · exact fromStub (fanPatch_mem F lane) (fanVariableEntryArc F lane) false
          (show 2 < 4 by decide) ((stationFanLinkRoute_entry_valid F lane atEnd).2.1.trans
            (fanVariableEntryArc F lane).finish.symm) stub
      · exact fromStub (fanPatch_mem F lane) (fanVariableExitArc F lane) true
          (show 3 < 4 by decide) ((stationFanLinkRoute_exit_valid F lane atEnd).1.trans
            (fanVariableExitArc F lane).start.symm) stub
  | complement w positive exit =>
    exact fromPort (complementPatch_mem F w) (complementPort F w positive) exit
      (by cases exit <;> rfl) hp
  | emptyStation _ _ _ =>
    exact (railPair (variableRail_realX F _ false) (variableRail_realX F _ true) hp).elim
  | variableBridge _ _ _ =>
    exact (railPair (variableRail_realX F _ true) (variableRail_realX F _ false) hp).elim

/-! ### Variable bridge and final-relay jog contacts -/

private theorem complementStationRoute_contact_rail (F : Formula n) (v : Fin (n + 1))
    (positive exit : Bool) {p : ℝ × ℝ}
    (hp : p ∈ support (complementStationRoute F v positive exit))
    (rail : p.1 = 288 * (F.length : ℝ) + 92) :
    ∃ q : Point, p = realPoint q ∧
      ((complementStationRoute F v positive exit).head? = some q ∨
        (complementStationRoute F v positive exit).getLast? = some q) := by
  let arc := portArc (complementPatch F v) (complementPort F v positive) exit
  have hit : p ∈ support arc.route := portArc_route _ _ _ ▸ hp
  obtain ⟨label, below, point⟩ := complementArc_rail_label v arc hit rail
  have declared : label ∈ (patchTemplateGraph (complementPatch F v).instruction).vertices :=
    (patchTemplateGraph_vertices _).symm ▸
      List.mem_range.mpr (below.trans_le (Nat.le_add_right _ _))
  have ends := (arc.contact_at_vertex declared rfl (point ▸ hit)).2
  rw [portArc_route] at ends
  exact ⟨_, point, ends⟩

private theorem variableBridge_realX (F : Formula n) (rank : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ support (variableBridge F rank)) :
    p.1 = 288 * (F.length : ℝ) + 92 :=
  (support_pair_x (by simp only [variableRailPoint_column]) hp).trans
    (variableRail_realX F rank true)

/-- A variable bridge meets a different variable connector only at a shared endpoint. -/
theorem GridVariableConnector.contact_bridge {F : Formula n} {r : Route}
    (kind : GridVariableConnector F r) (rank : ℕ) (ne : Layout.variableBridge F rank ≠ r)
    {p : ℝ × ℝ} (hp : p ∈ support (Layout.variableBridge F rank)) (hq : p ∈ support r) :
    ∃ q : Point, p = realPoint q ∧
      ((Layout.variableBridge F rank).head? = some q ∨
        (Layout.variableBridge F rank).getLast? = some q) ∧
      (r.head? = some q ∨ r.getLast? = some q) := by
  have awayFan (lane : Fin (grouped F).length) {u v : ℕ} (arc : (fanPatch F lane).Arc u v)
      (hit : p ∈ support arc.route) : False :=
    let ⟨_, listed, trace⟩ := arc.supporting_route
    Set.disjoint_left.mp (variableBridge_disjoint_tile F rank lane listed) hp (trace ▸ hit)
  have rail := variableBridge_realX F rank hp
  cases kind with
  | fanRelay lane exit =>
    rcases ((fanRelayLinkRoute_draws_arc F lane exit).2.2.1 ▸ hq) with jog | atStub
    · linarith only [rail, fanRoute_x_le F lane (!exit) jog]
    · exact (awayFan lane (portArc (fanPatch F lane) (fanRelayPort F lane) exit)
        (portArc_route _ _ _ ▸ atStub)).elim
  | fanNext a b adjacent same =>
    exact (Set.disjoint_left.mp (variableBridge_disjoint_fanTileLinkRoute F rank
      (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) adjacent) same) hp hq).elim
  | fanStation lane exit atEnd =>
    rcases (stationFanLinkRoute_support F lane exit ▸ hq) with atRail | atStub
    · obtain ⟨point, index⟩ := variableBridge_stationFanConnector_contact F rank lane exit hp atRail
      cases exit
      · exact ⟨_, point, Or.inr (index ▸ rfl),
          Or.inl (stationFanLinkRoute_entry_valid F lane atEnd).1⟩
      · exact ⟨_, point, Or.inl (index ▸ rfl),
          Or.inr (stationFanLinkRoute_exit_valid F lane atEnd).2.1⟩
    · cases exit
      · exact (awayFan lane (fanVariableEntryArc F lane) atStub).elim
      · exact (awayFan lane (fanVariableExitArc F lane) atStub).elim
  | complement v positive exit =>
    let arc := portArc (complementPatch F v) (complementPort F v positive) exit
    obtain ⟨_, listed, trace⟩ := arc.supporting_route
    have atBridge := variableComplement_bridge_contact F v rank listed
      (trace ▸ portArc_route _ _ _ ▸ hq) hp
    obtain ⟨q, point, endpoint⟩ := complementStationRoute_contact_rail F v positive exit hq rail
    refine ⟨q, point, atBridge.imp (fun f => (realPoint_injective (point.symm.trans f)).symm ▸ rfl)
      (fun l => (realPoint_injective (point.symm.trans l)).symm ▸ rfl), endpoint⟩
  | emptyStation _ _ _ =>
    rcases variableBridge_emptyStation_contact F rank _ hp hq with ⟨point, same⟩ | ⟨point, same⟩
    · exact ⟨_, point, Or.inl (same ▸ rfl), Or.inr rfl⟩
    · exact ⟨_, point, Or.inr (same ▸ rfl), Or.inl rfl⟩
  | variableBridge v positive _ =>
    rcases lt_trichotomy rank (2 * v.val + (!positive).toNat) with lt | eq | gt
    · exact (Set.disjoint_left.mp (variableBridge_disjoint F lt) hp hq).elim
    · exact (ne (congrArg (Layout.variableBridge F) eq)).elim
    · exact (Set.disjoint_left.mp (variableBridge_disjoint F gt) hq hp).elim

private def slabStubLabels (firstPort exit : Bool) : ℕ × ℕ :=
  let op : Patch Unit := .single (((), false), ((), true))
  let port : Fin op.portCount := slabPort (!firstPort)
  let terminal := 2 * port.val + exit.toNat
  let inner := patchTerminalCount op +
    (if exit then (op.exitOffset port).val else (op.entryOffset port).val)
  if exit then (inner, terminal) else (terminal, inner)

private theorem slabStubLabels_disjoint {portA portB exitA exitB : Bool}
    (apart : ¬(portA = portB ∧ exitA = exitB)) :
    ∀ k, (k = (slabStubLabels portA exitA).1 ∨ k = (slabStubLabels portA exitA).2) →
      (k = (slabStubLabels portB exitB).1 ∨ k = (slabStubLabels portB exitB).2) → False := by
  cases portA <;> cases portB <;> cases exitA <;> cases exitB
  all_goals
    first
    | exact (apart ⟨rfl, rfl⟩).elim
    | rintro k (rfl | rfl) (h | h) <;> exact (show ¬ _ by decide) h

private def fanStub (F : Formula n) (lane : Fin (grouped F).length) (relay exit : Bool) :
    (fanPatch F lane).Arc (slabStubLabels relay exit).1 (slabStubLabels relay exit).2 :=
  match relay, exit with
  | false, false => fanVariableEntryArc F lane
  | false, true => fanVariableExitArc F lane
  | true, false => (fanPatch F lane).entryArc (slabPort false)
  | true, true => (fanPatch F lane).exitArc (slabPort false)

private theorem fanStub_relay_route (F : Formula n) (lane : Fin (grouped F).length) (exit : Bool) :
    (fanStub F lane true exit).route =
      (portArc (fanPatch F lane) (fanRelayPort F lane) exit).route := by
  have hp : fanRelayPort F lane = slabPort false := Fin.ext (fanRelayPort_val F lane)
  rw [portArc_route, hp]
  cases exit <;> rfl

private theorem fanStub_disjoint (F : Formula n) {a b : Fin (grouped F).length}
    {relayA relayB exitA exitB : Bool} (apart : a ≠ b ∨ relayA ≠ relayB ∨ exitA ≠ exitB) :
    Disjoint (support (fanStub F a relayA exitA).route)
      (support (fanStub F b relayB exitB).route) := by
  rcases lt_trichotomy a b with lt | rfl | gt
  · exact fanArc_disjoint_of_lt F lt _ _
  · exact arc_disjoint_of_endpoints F (fanPatch_mem F a) _ _ (slabStubLabels_disjoint
      fun ⟨port, exit⟩ => apart.elim (· rfl) (·.elim (· port) (· exit)))
  · exact (fanArc_disjoint_of_lt F gt _ _).symm

private theorem fanJog_disjoint_stub (F : Formula n) (a b : Fin (grouped F).length)
    (exitA relayB exitB : Bool) (apart : a ≠ b ∨ relayB = false ∨ exitA ≠ exitB) :
    Disjoint (support (fanRoute F a (!exitA))) (support (fanStub F b relayB exitB).route) := by
  obtain ⟨_, listed, trace⟩ := (fanStub F b relayB exitB).supporting_route
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨rfl, point⟩ := fanRoute_tile_contact F a b (!exitA) listed hp (trace ▸ hq)
  have incident := arc_incident_of_terminal (fanStub F a relayB exitB)
    (fanRelayPort F a) exitA (fanRelayPort_landing F a exitA) (point ▸ hq)
  simp only [fanRelayPort_val, Nat.mul_zero, Nat.zero_add] at incident
  cases relayB <;> cases exitA <;> cases exitB
  all_goals
    first
    | exact (apart.elim (· rfl) (·.elim (fun h => by contradiction) (· rfl))).elim
    | rcases incident with h | h <;> exact (show ¬ _ by decide) h

private theorem fanRelayLink_disjoint_rail (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) {t : Route}
    (rail : ∀ {p}, p ∈ support t → p.1 = 288 * (F.length : ℝ) + 92) :
    Disjoint (support (fanRelayLinkRoute F lane exit)) (support t) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  rcases ((fanRelayLinkRoute_draws_arc F lane exit).2.2.1 ▸ hp) with jog | atStub
  · linarith only [fanRoute_x_le F lane (!exit) jog, rail hq]
  · have atStub' : p ∈ support (fanStub F lane true exit).route := by
      rw [fanStub_relay_route, portArc_route]
      exact atStub
    obtain ⟨_, listed, trace⟩ := (fanStub F lane true exit).supporting_route
    obtain ⟨upper, point⟩ := placedFanTile_rail_contact F lane listed (trace ▸ atStub')
      ((rail hq).trans (variableRail_realX F 0 false).symm)
    apply fanArc_avoids_rail F lane upper (fanStub F lane true exit) _ _ (point ▸ atStub')
    all_goals cases exit <;> cases upper <;> decide

private theorem fanRelayLink_disjoint_stub (F : Formula n) {a b : Fin (grouped F).length}
    {exitA relayB exitB : Bool} (apart : a ≠ b ∨ relayB = false ∨ exitA ≠ exitB) :
    Disjoint (support (fanRelayLinkRoute F a exitA))
      (support (fanStub F b relayB exitB).route) := by
  rw [(fanRelayLinkRoute_draws_arc F a exitA).2.2.1, Set.disjoint_union_left]
  refine ⟨fanJog_disjoint_stub F a b exitA relayB exitB apart, ?_⟩
  have stub := fanStub_disjoint F (relayA := true) (relayB := relayB)
    (apart.imp id (Or.imp (fun h => by
      rw [h]
      decide) id))
  rwa [fanStub_relay_route, portArc_route] at stub

/-- A final relay jog and its fan stub avoid every other variable connector. -/
theorem GridVariableConnector.disjoint_fanRelay {F : Formula n} {r : Route}
    (kind : GridVariableConnector F r) (lane : Fin (grouped F).length) (exit : Bool)
    (different : fanRelayLinkRoute F lane exit ≠ r) :
    Disjoint (support (fanRelayLinkRoute F lane exit)) (support r) := by
  have pairRail {a b : Point} (ha : (a.1 : ℝ) = 288 * (F.length : ℝ) + 92)
      (hb : (b.1 : ℝ) = 288 * (F.length : ℝ) + 92) :=
    fanRelayLink_disjoint_rail F lane exit
      (fun hit => (support_pair_x (ha.trans hb.symm) hit).trans ha)
  cases kind with
  | fanRelay other out =>
    have apart : lane ≠ other ∨ exit ≠ out := not_and_or.mp fun ⟨rfl, rfl⟩ => different rfl
    rw [(fanRelayLinkRoute_draws_arc F other out).2.2.1, Set.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [(fanRelayLinkRoute_draws_arc F lane exit).2.2.1, Set.disjoint_union_left]
      refine ⟨fanRoute_disjoint F lane other (!exit) (!out)
          (apart.imp id fun h e => h (by simpa only [Bool.not_not] using congrArg Bool.not e)), ?_⟩
      have away := (fanJog_disjoint_stub F other lane out true exit
        (apart.imp Ne.symm (fun h => Or.inr h.symm))).symm
      rwa [fanStub_relay_route, portArc_route] at away
    · have away := fanRelayLink_disjoint_stub F (relayB := true) (apart.imp id (fun h => Or.inr h))
      rwa [fanStub_relay_route, portArc_route] at away
  | fanNext a b _ _ =>
    rw [fanTileLinkRoute_support, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨fanRelayLink_disjoint_stub F (a := lane) (b := a) (exitA := exit) (exitB := true)
        (Or.inr (Or.inl rfl)), pairRail (fanRail_realX F a true) (fanRail_realX F b false)⟩,
      fanRelayLink_disjoint_stub F (a := lane) (b := b) (exitA := exit) (exitB := false)
        (Or.inr (Or.inl rfl))⟩
  | fanStation other out _ =>
    rw [stationFanLinkRoute_support, Set.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [stationFanConnector_points]
      cases out
      · exact pairRail (variableRail_realX F _ false) (fanRail_realX F other false)
      · exact pairRail (fanRail_realX F other true) (variableRail_realX F _ true)
    · have away := fanRelayLink_disjoint_stub F (a := lane) (b := other)
        (exitA := exit) (exitB := out) (relayB := false) (Or.inr (Or.inl rfl))
      cases out <;> exact away
  | complement v positive out =>
    refine Set.disjoint_left.mpr fun p hp hq => ?_
    let arc := portArc (complementPatch F v) (complementPort F v positive) out
    have hit : p ∈ support arc.route := portArc_route _ _ _ ▸ hq
    rcases ((fanRelayLinkRoute_draws_arc F lane exit).2.2.1 ▸ hp) with jog | stub
    · linarith only [complementArc_support_ge_rail F v arc hit, fanRoute_x_le F lane (!exit) jog]
    · obtain ⟨_, listed, trace⟩ := arc.supporting_route
      obtain ⟨_, shown, trace'⟩ :=
        (portArc (fanPatch F lane) (fanRelayPort F lane) exit).supporting_route
      exact Set.disjoint_left.mp (variableComplement_disjoint_fanTile F v lane listed shown)
        (trace ▸ hit) (trace' ▸ portArc_route _ _ _ ▸ stub)
  | emptyStation _ _ _ =>
    exact pairRail (variableRail_realX F _ false) (variableRail_realX F _ true)
  | variableBridge _ _ _ =>
    exact pairRail (variableRail_realX F _ true) (variableRail_realX F _ false)

/-! ### Pairwise contacts among variable connectors -/

private abbrev InStationBand (F : Formula n) (rank : ℕ) (p : ℝ × ℝ) : Prop :=
  ((variableRailPoint F rank false).2 : ℝ) ≤ p.2 ∧
    p.2 ≤ (variableBaseHeight F (rank + 1) : ℝ)

private theorem InStationBand.disjoint {F : Formula n} {a b : ℕ} {p : ℝ × ℝ}
    (left : InStationBand F a p) (right : InStationBand F b p) (apart : a ≠ b) : False := by
  have mono : Monotone (variableBaseHeight F) :=
    (strictMono_nat_of_lt_succ fun i => by
      have := variableBaseHeight_succ F i
      omega).monotone
  have separate {j k : ℕ} (lt : j < k) (one : InStationBand F j p)
      (two : InStationBand F k p) : False := by
    cast_linarith only [mono (Nat.succ_le_of_lt lt),
      (variableRailPoint_between_reserves F k false).1, one.2, two.1]
  exact (lt_or_gt_of_ne apart).elim (fun h => separate h left right)
    (fun h => separate h right left)

private theorem fanArc_stationBand (F : Formula n) (lane : Fin (grouped F).length) {u v : ℕ}
    (arc : (fanPatch F lane).Arc u v) {p : ℝ × ℝ} (hp : p ∈ support arc.route) :
    InStationBand F (bucketRank (target F (grouped F)[lane.val])) p :=
  let ⟨_, listed, trace⟩ := arc.supporting_route
  placedFanTile_stationBand F lane listed (trace ▸ hp)

private theorem fanTileLinkRoute_stationBand (F : Formula n) (a b : Fin (grouped F).length)
    (adjacent : a.val + 1 = b.val)
    (same : target F (grouped F)[a.val] = target F (grouped F)[b.val])
    {p : ℝ × ℝ} (hp : p ∈ support (fanTileLinkRoute F a b)) :
    InStationBand F (bucketRank (target F (grouped F)[a.val])) p := by
  rcases (fanTileLinkRoute_support F a b ▸ hp) with (atA | rail) | atB
  · exact fanArc_stationBand F a (fanVariableExitArc F a) atA
  · obtain ⟨lo, hi⟩ := fanRail_stationBand F a b
      (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) adjacent) same rail
    exact ⟨lo.le, hi.le.trans (by exact_mod_cast (variableRailPoint_between_reserves F _ true).2)⟩
  · exact (congrArg bucketRank same).symm ▸ fanArc_stationBand F b (fanVariableEntryArc F b) atB

private theorem stationFanLinkRoute_stationBand (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool)
    {p : ℝ × ℝ} (hp : p ∈ support (stationFanLinkRoute F lane exit)) :
    InStationBand F (bucketRank (target F (grouped F)[lane.val])) p := by
  rcases (stationFanLinkRoute_support F lane exit ▸ hp) with rail | atTile
  · obtain ⟨lo, hi⟩ := stationFanConnector_stationBand F lane exit rail
    exact ⟨lo, hi.trans (by exact_mod_cast (variableRailPoint_between_reserves F _ true).2)⟩
  · cases exit
    · exact fanArc_stationBand F lane (fanVariableEntryArc F lane) atTile
    · exact fanArc_stationBand F lane (fanVariableExitArc F lane) atTile

private theorem emptyStationRank_ne_fan (F : Formula n) (v : Fin (n + 1)) (positive : Bool)
    (empty : ∀ o ∈ grouped F, (Base.signedVariable v positive : Name F) ≠
      .variable (target F o).1 (target F o).2) (lane : Fin (grouped F).length) :
    2 * v.val + (!positive).toNat ≠ bucketRank (target F (grouped F)[lane.val]) := by
  revert empty
  refine Fin.lastCases ?_ (fun x => ?_) v
  · intro _ rank
    have bound := bucketRank_lt (target F (grouped F)[lane.val])
    simp only [Fin.val_last] at rank
    omega
  · intro empty rank
    have form : bucketRank (x, positive) = 2 * x.castSucc.val + (!positive).toNat := by
      cases positive <;> rfl
    have key := bucketRank_injective (form.trans rank)
    have none := empty (grouped F)[lane.val] (List.getElem_mem lane.isLt)
    rw [Base.signedVariable, Fin.lastCases_castSucc, ← key] at none
    exact none rfl

private theorem emptyStationRoute_stationBand (F : Formula n) (rank : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ support (emptyStationRoute F rank)) : InStationBand F rank p := by
  obtain ⟨_, lo, hi⟩ := emptyStationRoute_support F rank hp
  exact ⟨lo, hi.trans (by exact_mod_cast (variableRailPoint_between_reserves F rank true).2)⟩

private def complementStub (F : Formula n) (v : Fin (n + 1)) (positive exit : Bool) :
    (complementPatch F v).Arc
      (slabStubLabels positive exit).1 (slabStubLabels positive exit).2 :=
  match positive, exit with
  | false, false => (complementPatch F v).entryArc (slabPort true)
  | false, true => (complementPatch F v).exitArc (slabPort true)
  | true, false => (complementPatch F v).entryArc (slabPort false)
  | true, true => (complementPatch F v).exitArc (slabPort false)

private theorem complementStub_route (F : Formula n) (v : Fin (n + 1)) (positive exit : Bool) :
    (complementStub F v positive exit).route = complementStationRoute F v positive exit := by
  have hp : complementPort F v positive = slabPort (!positive) :=
    Fin.ext (complementPort_val F v positive)
  rw [complementStationRoute, hp]
  cases positive <;> cases exit <;> rfl

private theorem fanArc_disjoint_complement (F : Formula n) (lane : Fin (grouped F).length)
    (v : Fin (n + 1)) (positive exit : Bool) {u w : ℕ} (arc : (fanPatch F lane).Arc u w) :
    Disjoint (support arc.route) (support (complementStationRoute F v positive exit)) := by
  obtain ⟨_, fan, fanTrace⟩ := arc.supporting_route
  obtain ⟨_, complement, compTrace⟩ := (complementStub F v positive exit).supporting_route
  rw [complementStub_route] at compTrace
  rw [fanTrace, compTrace]
  exact (variableComplement_disjoint_fanTile F v lane complement fan).symm

private theorem fanTileLinkRoute_disjoint_complement (F : Formula n) (a b : Fin (grouped F).length)
    (adjacent : a.val + 1 = b.val)
    (same : target F (grouped F)[a.val] = target F (grouped F)[b.val])
    (v : Fin (n + 1)) (positive exit : Bool) :
    Disjoint (support (fanTileLinkRoute F a b))
      (support (complementStationRoute F v positive exit)) := by
  obtain ⟨_, listed, trace⟩ := (complementStub F v positive exit).supporting_route
  rw [complementStub_route] at trace
  rw [fanTileLinkRoute_support, Set.disjoint_union_left, Set.disjoint_union_left]
  exact ⟨⟨fanArc_disjoint_complement F a v positive exit (fanVariableExitArc F a),
    trace ▸ fanRail_disjoint_complement F a b
      (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) adjacent) same v listed⟩,
    fanArc_disjoint_complement F b v positive exit (fanVariableEntryArc F b)⟩

private theorem complementStationRoute_eq_or_disjoint (F : Formula n) {u v : Fin (n + 1)}
    {signA signB exitA exitB : Bool} :
    complementStationRoute F u signA exitA = complementStationRoute F v signB exitB ∨
      Disjoint (support (complementStationRoute F u signA exitA))
        (support (complementStationRoute F v signB exitB)) := by
  have separate {a b : Fin (n + 1)} (lt : a < b) (pa pb ea eb : Bool) :
      Disjoint (support (complementStationRoute F a pa ea))
        (support (complementStationRoute F b pb eb)) := by
    obtain ⟨_, ha, ta⟩ := (complementStub F a pa ea).supporting_route
    obtain ⟨_, hb, tb⟩ := (complementStub F b pb eb).supporting_route
    rw [complementStub_route] at ta tb
    rw [ta, tb]
    exact variableComplement_disjoint F lt ha hb
  rcases lt_trichotomy u v with lt | rfl | gt
  · exact Or.inr (separate lt signA signB exitA exitB)
  · by_cases h : signA = signB ∧ exitA = exitB
    · obtain ⟨rfl, rfl⟩ := h
      exact Or.inl rfl
    · rw [← complementStub_route F u signA exitA, ← complementStub_route F u signB exitB]
      exact Or.inr (arc_disjoint_of_endpoints F (complementPatch_mem F u) _ _
        (slabStubLabels_disjoint h))
  · exact Or.inr (separate gt signB signA exitB exitA).symm

private theorem stationFanLinkRoute_complement_contact (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool)
    (atEnd : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] →
        if exit then j ≤ lane else lane ≤ j)
    (v : Fin (n + 1)) (positive out : Bool) {p : ℝ × ℝ}
    (hp : p ∈ support (stationFanLinkRoute F lane exit))
    (hq : p ∈ support (complementStationRoute F v positive out)) :
    SharedRouteEndpoint (stationFanLinkRoute F lane exit)
      (complementStationRoute F v positive out) p := by
  rcases (stationFanLinkRoute_support F lane exit ▸ hp) with onRail | stub
  · obtain ⟨_, listed, trace⟩ := (complementStub F v positive out).supporting_route
    rw [complementStub_route] at trace
    have point := stationFanConnector_complement_contact F lane exit v listed onRail (trace ▸ hq)
    have x := (congrArg Prod.fst point).trans (variableRail_realX F _ exit)
    obtain ⟨q, point', endComp⟩ := complementStationRoute_contact_rail F v positive out hq x
    have same := realPoint_injective (point.symm.trans point')
    refine ⟨q, point', ?_, endComp⟩
    cases exit
    · exact Or.inl (same ▸ (stationFanLinkRoute_entry_valid F lane atEnd).1)
    · exact Or.inr (same ▸ (stationFanLinkRoute_exit_valid F lane atEnd).2.1)
  · cases exit
    · exact (Set.disjoint_left.mp
        (fanArc_disjoint_complement F lane v positive out (fanVariableEntryArc F lane))
        stub hq).elim
    · exact (Set.disjoint_left.mp
        (fanArc_disjoint_complement F lane v positive out (fanVariableExitArc F lane)) stub hq).elim

private theorem emptyStationRoute_contact_complement (F : Formula n) (rank : ℕ)
    (v : Fin (n + 1)) (positive exit : Bool) {p : ℝ × ℝ}
    (hp : p ∈ support (emptyStationRoute F rank))
    (hq : p ∈ support (complementStationRoute F v positive exit)) :
    SharedRouteEndpoint (emptyStationRoute F rank)
      (complementStationRoute F v positive exit) p := by
  obtain ⟨_, listed, trace⟩ := (complementStub F v positive exit).supporting_route
  rw [complementStub_route] at trace
  have x := (emptyStationRoute_support F rank hp).1.trans (variableRail_realX F rank false)
  obtain ⟨q, point, ends⟩ := complementStationRoute_contact_rail F v positive exit hq x
  refine ⟨q, point, ?_, ends⟩
  rcases emptyStationRoute_complement_contact F rank v listed hp (trace ▸ hq) with start | finish
  · exact Or.inl ((realPoint_injective (start.symm.trans point)) ▸ rfl)
  · exact Or.inr ((realPoint_injective (finish.symm.trans point)) ▸ rfl)

private theorem fanNext_disjoint_fanStation {F : Formula n}
    {a b lane : Fin (grouped F).length} {exit : Bool}
    (ab : a.val + 1 = b.val) (same : target F (grouped F)[a.val] = target F (grouped F)[b.val])
    (extreme : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] →
        if exit then j ≤ lane else lane ≤ j)
    {p : ℝ × ℝ} (hp : p ∈ support (fanTileLinkRoute F a b))
    (hq : p ∈ support (stationFanLinkRoute F lane exit)) : False := by
  by_cases h : bucketRank (target F (grouped F)[a.val]) =
      bucketRank (target F (grouped F)[lane.val])
  · have key := bucketRank_injective h
    cases exit
    · exact Set.disjoint_left.mp
        (stationFanLinkRoute_entry_disjoint_fanLink F (extreme a key) ab extreme) hq hp
    · exact Set.disjoint_left.mp
        (fanLink_disjoint_stationFanLinkRoute_exit F (extreme b (same.symm.trans key)) ab extreme)
        hp hq
  · exact (fanTileLinkRoute_stationBand F a b ab same hp).disjoint
      (stationFanLinkRoute_stationBand F lane exit hq) h

private theorem fanStation_eq_or_false {F : Formula n}
    {a b : Fin (grouped F).length} {ea eb : Bool}
    (aa : ∀ j, target F (grouped F)[j.val] = target F (grouped F)[a.val] →
      if ea then j ≤ a else a ≤ j)
    (bb : ∀ j, target F (grouped F)[j.val] = target F (grouped F)[b.val] →
      if eb then j ≤ b else b ≤ j)
    {p : ℝ × ℝ} (hp : p ∈ support (stationFanLinkRoute F a ea))
    (hq : p ∈ support (stationFanLinkRoute F b eb)) :
    stationFanLinkRoute F a ea = stationFanLinkRoute F b eb := by
  by_cases h : bucketRank (target F (grouped F)[a.val]) = bucketRank (target F (grouped F)[b.val])
  · have key := bucketRank_injective h
    have oA := aa b key.symm
    have oB := bb a key
    cases ea <;> cases eb
    · exact congrArg (fun l => stationFanLinkRoute F l false) (le_antisymm oA oB)
    · exact (Set.disjoint_left.mp (stationFanLinkRoute_disjoint F oA aa bb) hp hq).elim
    · exact (Set.disjoint_left.mp (stationFanLinkRoute_disjoint F oB bb aa) hq hp).elim
    · exact congrArg (fun l => stationFanLinkRoute F l true) (le_antisymm oB oA)
  · exact ((stationFanLinkRoute_stationBand F a ea hp).disjoint
      (stationFanLinkRoute_stationBand F b eb hq) h).elim

/-- The supports of variable connectors can meet only at a shared endpoint,
unless the two connectors are the same route. -/
theorem GridVariableConnector.contact_or_eq {F : Formula n} {r s : Route}
    (left : GridVariableConnector F r) (right : GridVariableConnector F s) {p : ℝ × ℝ}
    (hp : p ∈ support r) (hq : p ∈ support s) :
    r = s ∨ SharedRouteEndpoint r s p := by
  match left, right with
  | .fanRelay l e, right =>
    exact (eq_or_ne _ _).imp_right fun ne =>
      (Set.disjoint_left.mp (right.disjoint_fanRelay l e ne) hp hq).elim
  | left, .fanRelay l e =>
    exact (eq_or_ne _ _).imp_right fun ne =>
      (Set.disjoint_left.mp (left.disjoint_fanRelay l e ne.symm) hq hp).elim
  | .variableBridge _ _ _, right =>
    exact (eq_or_ne _ _).imp_right fun ne => right.contact_bridge _ ne hp hq
  | left, .variableBridge _ _ _ =>
    exact (eq_or_ne _ _).imp_right fun ne =>
      SharedRouteEndpoint.symm (left.contact_bridge _ ne.symm hq hp)
  | .fanNext a _ ab _, .fanNext c _ cd _ =>
    rcases lt_trichotomy a c with lt | rfl | gt
    · exact (Set.disjoint_left.mp (fanTileLinkRoute_disjoint F ab cd lt) hp hq).elim
    · exact Or.inl (congrArg (fanTileLinkRoute F a) (Fin.ext (ab.symm.trans cd)))
    · exact (Set.disjoint_left.mp (fanTileLinkRoute_disjoint F cd ab gt) hq hp).elim
  | .fanNext _ _ ab same, .fanStation _ _ ex =>
    exact (fanNext_disjoint_fanStation ab same ex hp hq).elim
  | .fanStation _ _ ex, .fanNext _ _ ab same =>
    exact (fanNext_disjoint_fanStation ab same ex hq hp).elim
  | .fanNext a b ab same, .complement v pos ex =>
    exact (Set.disjoint_left.mp
      (fanTileLinkRoute_disjoint_complement F a b ab same v pos ex) hp hq).elim
  | .complement v pos ex, .fanNext a b ab same =>
    exact (Set.disjoint_left.mp
      (fanTileLinkRoute_disjoint_complement F a b ab same v pos ex) hq hp).elim
  | .fanNext a b ab same, .emptyStation v pos empty =>
    exact ((emptyStationRoute_stationBand F _ hq).disjoint
      (fanTileLinkRoute_stationBand F a b ab same hp)
      (emptyStationRank_ne_fan F v pos empty a)).elim
  | .emptyStation v pos empty, .fanNext a b ab same =>
    exact ((emptyStationRoute_stationBand F _ hp).disjoint
      (fanTileLinkRoute_stationBand F a b ab same hq)
      (emptyStationRank_ne_fan F v pos empty a)).elim
  | .fanStation _ _ aa, .fanStation _ _ bb =>
    exact Or.inl (fanStation_eq_or_false aa bb hp hq)
  | .fanStation a ea aa, .complement v pos out =>
    exact Or.inr (stationFanLinkRoute_complement_contact F a ea aa v pos out hp hq)
  | .complement v pos out, .fanStation a ea aa =>
    exact Or.inr (stationFanLinkRoute_complement_contact F a ea aa v pos out hq hp).symm
  | .fanStation a ea _, .emptyStation v pos empty =>
    exact ((emptyStationRoute_stationBand F _ hq).disjoint
      (stationFanLinkRoute_stationBand F a ea hp) (emptyStationRank_ne_fan F v pos empty a)).elim
  | .emptyStation v pos empty, .fanStation a ea _ =>
    exact ((emptyStationRoute_stationBand F _ hp).disjoint
      (stationFanLinkRoute_stationBand F a ea hq) (emptyStationRank_ne_fan F v pos empty a)).elim
  | .complement _ _ _, .complement _ _ _ =>
    exact (complementStationRoute_eq_or_disjoint F).imp_right fun away =>
      (Set.disjoint_left.mp away hp hq).elim
  | .complement v pos ex, .emptyStation _ _ _ =>
    exact Or.inr (emptyStationRoute_contact_complement F _ v pos ex hq hp).symm
  | .emptyStation _ _ _, .complement v pos ex =>
    exact Or.inr (emptyStationRoute_contact_complement F _ v pos ex hp hq)
  | .emptyStation _ _ _, .emptyStation _ _ _ =>
    exact (eq_or_ne _ _).imp (congrArg (emptyStationRoute F)) fun ne =>
      ((emptyStationRoute_stationBand F _ hp).disjoint
        (emptyStationRoute_stationBand F _ hq) ne).elim

end Cslib.Complexity.Plesnik.Layout
