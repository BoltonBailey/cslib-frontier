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
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Routes
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridArcs
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes.Internal.Support
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.RoutedPorts

/-!
# Variable-fan tile links, relay jogs, station connectors, and fan source routes

Build and certify the routes on the variable fan: rail joins between consecutive tiles sharing a
signed variable (`fanTileLinkRoute`), final-relay jogs (`fanRelayLinkRoute`), extreme-tile station
connectors (`stationFanLinkRoute`), their disjointness and bounds, and complete coverage of arcs
leaving a fan tile (`FanTileSourceRoute`).
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal SlotGraph
open Internal

variable {n : ℕ}

/-! ### Variable-rail fan ports and inter-tile links -/

/-- The variable port of a fan tile, on the alternate slot of its signed station. -/
def fanVariablePort (F : Formula n) (a : Fin (grouped F).length) :
    Fin (fanPatch F a).instruction.portCount :=
  ⟨1, by
    change 1 < 2
    decide⟩

/-- The tile arc entering from the lower terminal of the signed variable rail. -/
def fanVariableEntryArc (F : Formula n) (a : Fin (grouped F).length) :
    (fanPatch F a).Arc 2 11 :=
  (fanPatch F a).entryArc (fanVariablePort F a)

/-- The tile arc leaving through the upper terminal of the signed variable rail. -/
def fanVariableExitArc (F : Formula n) (a : Fin (grouped F).length) :
    (fanPatch F a).Arc 8 3 :=
  (fanPatch F a).exitArc (fanVariablePort F a)

private theorem fanExit_on_rail (F : Formula n) (a : Fin (grouped F).length) :
    (fanVariableExitArc F a).route.getLast? = some (fanRailPoint F a true) :=
  (fanVariableExitArc F a).finish.trans (congrArg some (fanPatch_rail_position F a true))

private theorem fanEntry_on_rail (F : Formula n) (a : Fin (grouped F).length) :
    (fanVariableEntryArc F a).route.head? = some (fanRailPoint F a false) :=
  (fanVariableEntryArc F a).start.trans (congrArg some (fanPatch_rail_position F a false))

/-- The fan rail with its two tile arcs, oriented from the lower tile's exit to
the higher tile's entry. -/
def fanTileLinkRoute (F : Formula n) (a b : Fin (grouped F).length) : Route :=
  (fanVariableExitArc F a).route ++ (fanRail F a b).tail ++
    (fanVariableEntryArc F b).route.tail

/-- The joined route occupies exactly the rail segment and its two chosen tile routes. -/
theorem fanTileLinkRoute_support (F : Formula n) (a b : Fin (grouped F).length) :
    support (fanTileLinkRoute F a b) =
      support (fanVariableExitArc F a).route ∪ support (fanRail F a b) ∪
        support (fanVariableEntryArc F b).route := by
  have hx := fanExit_on_rail F a
  have hm : (fanRail F a b).head? = some (fanRailPoint F a true) := rfl
  have endMid : ((fanVariableExitArc F a).route ++ (fanRail F a b).tail).getLast? =
      some (fanRailPoint F b false) := (last_join hx hm).trans rfl
  change support ((fanVariableExitArc F a).route ++ (fanRail F a b).tail ++
    (fanVariableEntryArc F b).route.tail) = _
  rw [support_join endMid (fanEntry_on_rail F b), support_join hx hm]

/-- Joining consecutive fan tiles gives a simple orthogonal route with the two
internal port vertices as its endpoints. -/
theorem fanTileLinkRoute_valid (F : Formula n) (a b : Fin (grouped F).length)
    (adjacent : a.val + 1 = b.val) :
    let r := fanTileLinkRoute F a b
    r.head? = some (Graph.drawingPosition ExclusiveOr.slabGraph (placedFanTile F a) 8) ∧
      r.getLast? = some (Graph.drawingPosition ExclusiveOr.slabGraph (placedFanTile F b) 11) ∧
      IsOrthogonal r ∧ IsSimple r := by
  let x := fanVariableExitArc F a
  let y := fanVariableEntryArc F b
  have hab : a < b := Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) adjacent
  have hx := fanExit_on_rail F a
  have hy := fanEntry_on_rail F b
  have hs : (fanRail F a b).head? = some (fanRailPoint F a true) := rfl
  have hfirst : (x.route ++ (fanRail F a b).tail).getLast? = some (fanRailPoint F b false) :=
    (last_join hx hs).trans rfl
  have hm := fanRail_valid F a b hab
  obtain ⟨_, xrMem, xrSup⟩ := x.supporting_route
  obtain ⟨_, yrMem, yrSup⟩ := y.supporting_route
  refine ⟨?_, (last_join hfirst hy).trans y.finish,
    isOrthogonal_join hfirst hy (isOrthogonal_join hx hs x.orthogonal hm.1) y.orthogonal,
    isSimple_join hfirst hy (isSimple_join hx hs x.simple hm.2 fun p hp hq =>
      (fanRail_tile_contact F a b a adjacent xrMem hq (xrSup ▸ hp)).elim And.right
        fun h => (hab.ne h.1).elim) y.simple fun p hp hq => ?_⟩
  · change ((x.route ++ (fanRail F a b).tail) ++ y.route.tail).head? = _
    simp only [List.head?_append, x.start, Option.some_or]
    rfl
  · rcases (support_join hx hs ▸ hp) with hp | hp
    · exact (Set.disjoint_left.mp (placedFanTile_disjoint F a b hab xrMem yrMem)
        (xrSup ▸ hp) (yrSup ▸ hq)).elim
    · exact (fanRail_tile_contact F a b b adjacent yrMem hp (yrSup ▸ hq)).elim
        (fun h => (hab.ne h.1.symm).elim) And.right

private theorem fanRail_disjoint_fanArc (F : Formula n) (a b c : Fin (grouped F).length)
    (adjacent : a.val + 1 = b.val) {u v : ℕ} (arc : (fanPatch F c).Arc u v)
    (avoidStart : c = a → 3 ≠ u ∧ 3 ≠ v) (avoidEnd : c = b → 2 ≠ u ∧ 2 ≠ v) :
    Disjoint (support (fanRail F a b)) (support arc.route) := by
  obtain ⟨_, hr, support_eq⟩ := arc.supporting_route
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  rcases fanRail_tile_contact F a b c adjacent hr hp (support_eq ▸ hq) with
    ⟨ha, hpa⟩ | ⟨hb, hpb⟩
  · obtain ⟨hu, hv⟩ := avoidStart ha
    subst c
    exact fanArc_avoids_rail F a true arc hu hv (hpa ▸ hq)
  · obtain ⟨hu, hv⟩ := avoidEnd hb
    subst c
    exact fanArc_avoids_rail F b false arc hu hv (hpb ▸ hq)

private theorem fanVariableEntryExit_disjoint (F : Formula n)
    {a b : Fin (grouped F).length} (hab : a ≤ b) :
    Disjoint (support (fanVariableEntryArc F a).route)
      (support (fanVariableExitArc F b).route) := by
  rcases lt_or_eq_of_le hab with h | rfl
  · exact fanArc_disjoint_of_lt F h (fanVariableEntryArc F a) (fanVariableExitArc F b)
  · apply arc_disjoint_of_endpoints F (fanPatch_mem F a)
    rintro _ (rfl | rfl) <;> decide

/-- Routes joining different consecutive fan lanes are disjoint. If two joins use
the same middle tile, they use its disjoint entry and exit arcs. -/
theorem fanTileLinkRoute_disjoint (F : Formula n) {a b c d : Fin (grouped F).length}
    (first : a.val + 1 = b.val) (second : c.val + 1 = d.val) (order : a < c) :
    Disjoint (support (fanTileLinkRoute F a b)) (support (fanTileLinkRoute F c d)) := by
  have hab : a < b := Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) first
  have hcd : c < d := Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) second
  have hbc : b ≤ c := by
    change b.val ≤ c.val
    have : a.val < c.val := order
    omega
  have had := order.trans hcd
  have hbd := hbc.trans_lt hcd
  rw [fanTileLinkRoute_support, fanTileLinkRoute_support]
  simp only [Set.disjoint_union_left, Set.disjoint_union_right, and_assoc]
  exact ⟨fanArc_disjoint_of_lt F order (fanVariableExitArc F a) (fanVariableExitArc F c),
    fanRail_disjoint_fanArc F a b c first (fanVariableExitArc F c)
      (fun e => (order.ne e.symm).elim) (fun _ => by decide),
    fanVariableEntryExit_disjoint F hbc,
    (fanRail_disjoint_fanArc F c d a second (fanVariableExitArc F a)
      (fun e => (order.ne e).elim) (fun e => (had.ne e).elim)).symm,
    fanRail_disjoint F hab hbc hcd,
    (fanRail_disjoint_fanArc F c d b second (fanVariableEntryArc F b)
      (fun _ => by decide) (fun e => (hbd.ne e).elim)).symm,
    fanArc_disjoint_of_lt F had (fanVariableExitArc F a) (fanVariableEntryArc F d),
    fanRail_disjoint_fanArc F a b d first (fanVariableEntryArc F d)
      (fun e => (had.ne e.symm).elim) (fun e => (hbd.ne e.symm).elim),
    fanArc_disjoint_of_lt F hbd (fanVariableEntryArc F b) (fanVariableEntryArc F d)⟩

/-- Joining the tile stubs along the rail keeps every listed point inside the
variable fan's linear-size rectangle. -/
theorem fanTileLinkRoute_point_bounds (F : Formula n) (a b : Fin (grouped F).length)
    {p : Point} (hp : p ∈ fanTileLinkRoute F a b) :
    0 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 92 : ℕ) ∧
      0 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n : ℕ) := by
  let x := fanVariableExitArc F a
  let y := fanVariableEntryArc F b
  change p ∈ x.route ++ [fanRailPoint F b false] ++ y.route.tail at hp
  simp only [List.mem_append, List.mem_singleton] at hp
  rcases hp with (hp | rfl) | hp
  · exact arc_point_bounds x (placedFanTile_fits F a) hp
  · exact arc_point_bounds y (placedFanTile_fits F b) (List.mem_of_mem_head? (fanEntry_on_rail F b))
  · exact arc_point_bounds y (placedFanTile_fits F b) (List.mem_of_mem_tail hp)

/-- A host-cycle bridge stays disjoint from a joined link inside one variable fan. -/
theorem variableBridge_disjoint_fanTileLinkRoute (F : Formula n) (rank : ℕ)
    {a b : Fin (grouped F).length} (hab : a < b)
    (same : target F (grouped F)[a.val] = target F (grouped F)[b.val]) :
    Disjoint (support (variableBridge F rank)) (support (fanTileLinkRoute F a b)) := by
  obtain ⟨_, hx, sx⟩ := (fanVariableExitArc F a).supporting_route
  obtain ⟨_, hy, sy⟩ := (fanVariableEntryArc F b).supporting_route
  rw [fanTileLinkRoute_support, sx, sy, Set.disjoint_union_right, Set.disjoint_union_right]
  exact ⟨⟨variableBridge_disjoint_tile F rank a hx,
    variableBridge_disjoint_fanRail F rank hab same⟩, variableBridge_disjoint_tile F rank b hy⟩

private theorem fanVariablePort_eq (F : Formula n) (a b : Fin (grouped F).length)
    (same : target F (grouped F)[a.val] = target F (grouped F)[b.val]) :
    (fanPatch F a).instruction.port (fanVariablePort F a) =
      (fanPatch F b).instruction.port (fanVariablePort F b) := by
  change (fanLink F (grouped F)[a.val]).2 = (fanLink F (grouped F)[b.val]).2
  simp only [fanLink, same]

/-- When consecutive fan tiles serve the same signed variable, the joined route
draws the arc from the earlier lane's numbered exit to the next lane's numbered entry. -/
theorem fanTileLinkRoute_draws_arc (F : Formula n) (a b : Fin (grouped F).length)
    (adjacent : a.val + 1 = b.val)
    (same : target F (grouped F)[a.val] = target F (grouped F)[b.val]) :
    ∃ before after, placedPatches F = (before ++ [fanPatch F b]) ++ fanPatch F a :: after ∧
      let num := Numbering.baseNumbering F.length (relayNames F).length n
      let older := (fanPatch F b).instruction
      let newer := (fanPatch F a).instruction
      let addedBefore := (before.map PlacedPatch.instruction).map Numbering.added
      let u := num.size + (addedBefore ++ [Numbering.added older]).sum +
        (newer.exitOffset (fanVariablePort F a)).val
      let v := num.size + addedBefore.sum + (older.entryOffset (fanVariablePort F b)).val
      (u, v) ∈ (directedGraph F).edges ∧
        (gridVertexPositions F)[u]? = (fanTileLinkRoute F a b).head? ∧
        (gridVertexPositions F)[v]? = (fanTileLinkRoute F a b).getLast? := by
  obtain ⟨before, after, plan⟩ := placedPatches_adjacent_fan F a b adjacent
  have program := routedProgram_split F plan
  simp only [List.map_append, List.map_cons, List.map_nil] at program
  have edge := mem_directedGraph_tile_exit_to_entry F (before.map PlacedPatch.instruction) []
    (after.map PlacedPatch.instruction) (fanPatch F b).instruction (fanPatch F a).instruction
    program (fanVariablePort F b) (fanVariablePort F a) (fanVariablePort_eq F a b same) (by simp)
  have valid := fanTileLinkRoute_valid F a b adjacent
  refine ⟨before, after, plan, by simpa only [List.map_append, List.map_cons, List.map_nil]
    using edge, ?_, ?_⟩
  · have hp := gridVertexPositions_patch_internal F (before ++ [fanPatch F b]) after
      (fanPatch F a) plan ((fanPatch F a).instruction.exitOffset (fanVariablePort F a))
    simp only [List.map_append, List.map_cons, List.map_nil] at hp
    exact valid.1.symm ▸ hp
  · rw [valid.2.1]
    exact gridVertexPositions_patch_internal F before (fanPatch F a :: after) (fanPatch F b)
      (by simpa only [List.append_assoc, List.singleton_append] using plan)
      ((fanPatch F b).instruction.entryOffset (fanVariablePort F b))

/-- A numbered link between consecutive fan tiles starts at an added vertex. -/
theorem fanTileLinkRoute_internal_endpoint_lookup (F : Formula n) (a b : Fin (grouped F).length)
    (adjacent : a.val + 1 = b.val)
    (same : target F (grouped F)[a.val] = target F (grouped F)[b.val]) :
    ∃ v, (Numbering.baseNumbering F.length (relayNames F).length n).size ≤ v ∧
      (fanTileLinkRoute F a b).head? = (gridVertexPositions F)[v]? ∧
      v < (gridVertexPositions F).length := by
  obtain ⟨_, _, _, edge, head, last⟩ := fanTileLinkRoute_draws_arc F a b adjacent same
  exact internal_endpoint_lookup_of_numbered_arc F true edge head last (by
    change _ ≤ _ + _ + _
    omega)

/-! ### Final-relay fan jogs -/

/-- The port of a fan tile on the final relay's basic slot. -/
def fanRelayPort (F : Formula n) (lane : Fin (grouped F).length) :
    Fin (fanPatch F lane).instruction.portCount :=
  ⟨0, by
    change 0 < 2
    decide⟩

/-- The fan tile's relay port is port `0` of its two-port slab template. -/
theorem fanRelayPort_val (F : Formula n) (lane : Fin (grouped F).length) :
    (fanRelayPort F lane).val = 0 := by
  rfl

/-- The final fan tile's relay port replaces the basic slot of the relay on that lane. -/
theorem fanRelayPort_tag (F : Formula n) (lane : Fin (grouped F).length) :
    (fanPatch F lane).instruction.port (fanRelayPort F lane) =
      (.relay (relayId F (lastCol F) (grouped F)[lane.val]), false) := by
  rfl

private theorem fanRelayPort_count (F : Formula n) (lane : Fin (grouped F).length) :
    ((routedProgram F).flatMap Patch.ports).count
      ((fanPatch F lane).instruction.port (fanRelayPort F lane)) ≤ 1 := by
  rw [fanRelayPort_tag]
  exact routedProgram_relay_port_count_le_one F (lastCol F) (grouped F)[lane.val] false

/-- Join a final relay's basic slot to its fan tile, following the jog to the
tile on entry and traversing it in reverse on exit. -/
def fanRelayLinkRoute (F : Formula n) (lane : Fin (grouped F).length) (exit : Bool) : Route :=
  let tile := fanPatch F lane
  let port := fanRelayPort F lane
  let jog := fanRoute F lane !exit
  let stub := if exit then (tile.exitArc port).route else (tile.entryArc port).route
  if exit then stub ++ jog.reverse.tail else jog ++ stub.tail

private theorem fanRelayLinkRoute_extend (F : Formula n) (lane : Fin (grouped F).length)
    (exit : Bool) :
    let tile := fanPatch F lane
    let port := fanRelayPort F lane
    let stub := if exit then (tile.exitArc port).route else (tile.entryArc port).route
    let route := fanRelayLinkRoute F lane exit
    let relay := relayId F (lastCol F) (grouped F)[lane.val]
    IsOrthogonal route ∧ support route = support (fanRoute F lane !exit) ∪ support stub ∧
      route.head? = (if exit then stub.head? else some (relayStationPoint F relay exit)) ∧
      route.getLast? = (if exit then some (relayStationPoint F relay exit) else stub.getLast?) ∧
      IsSimple route := by
  let tile := fanPatch F lane
  let port := fanRelayPort F lane
  let jog := fanRoute F lane !exit
  let relay := relayId F (lastCol F) (grouped F)[lane.val]
  have starts : jog.head? = some (relayStationPoint F relay exit) := by
    simpa only [Bool.not_not] using fanRoute_head F lane !exit
  have terminal : jog.getLast? = some (jog.getLastD (0, 0)) := by
    have nonempty := List.ne_nil_of_mem (List.mem_of_mem_head? starts)
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast nonempty, Option.getD_some]
  have ⟨orthogonal, supportEq, start, finish, simple⟩ := extend_tile_port tile port exit jog
    (jog.getLastD (0, 0)) terminal (fanRoute_valid F lane !exit) (by
      cases exit
      · exact fanPatch_terminal_position F lane 0
      · exact fanPatch_terminal_position F lane 1)
  rw [starts] at start finish
  exact ⟨orthogonal, supportEq, start, finish, simple fun arc _ hp hq =>
    let ⟨_, hr, eq⟩ := arc.supporting_route
    (fanRoute_tile_contact F lane lane (!exit) hr hp (eq ▸ hq)).2⟩

/-- The tile-side endpoint of a final-relay fan connector is the internal endpoint of its
relay boundary arc. -/
theorem fanRelayLinkRoute_internal_end (F : Formula n) (lane : Fin (grouped F).length)
    (exit : Bool) :
    (if exit then (fanRelayLinkRoute F lane exit).head?
      else (fanRelayLinkRoute F lane exit).getLast?) =
      (if exit then ((fanPatch F lane).exitArc (fanRelayPort F lane)).route.head?
        else ((fanPatch F lane).entryArc (fanRelayPort F lane)).route.getLast?) := by
  obtain ⟨_, _, start, finish, _⟩ := fanRelayLinkRoute_extend F lane exit
  cases exit
  · exact finish
  · exact start

private theorem fanRelayLinkRoute_numbered_arc (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) :
    let tile := fanPatch F lane
    let port := fanRelayPort F lane
    let stub := if exit then (tile.exitArc port).route else (tile.entryArc port).route
    let route := fanRelayLinkRoute F lane exit
    let relay := relayId F (lastCol F) (grouped F)[lane.val]
    let pin := 24 * F.length + 2 * relay.val + exit.toNat
    IsOrthogonal route ∧ IsSimple route ∧
      support route = support (fanRoute F lane !exit) ∪ support stub ∧
      ∃ internal, (if exit then (internal, pin) else (pin, internal)) ∈ (directedGraph F).edges ∧
        (gridVertexPositions F)[if exit then internal else pin]? = route.head? ∧
        (gridVertexPositions F)[if exit then pin else internal]? = route.getLast? ∧
        (Numbering.baseNumbering F.length (relayNames F).length n).size ≤ internal ∧
        (exit = false →
          let out := routedGraph F
          ((numbering F).encode
            (out.graph.dest (out.original (Base.vertex (.relay relay))) false)).val =
              internal) := by
  obtain ⟨orthogonal, supportEq, start, finish, simpProof⟩ := fanRelayLinkRoute_extend F lane exit
  let tile := fanPatch F lane
  let port := fanRelayPort F lane
  let relay := relayId F (lastCol F) (grouped F)[lane.val]
  have tag := fanRelayPort_tag F lane
  have pin := gridVertexPositions_relay F relay exit
  refine ⟨orthogonal, simpProof, supportEq, ?_⟩
  have drawn := draw_unique_port_arc F tile port exit (fanRelayLinkRoute F lane exit)
    (fanPatch_mem F lane) (fanRelayPort_count F lane)
    (by
      rw [tag]
      exact Numbering.encode_baseRelay_dest relay false)
    (by
      cases exit
      · rw [tag]
        exact start.trans pin.symm
      · exact start)
    (by
      cases exit
      · exact finish
      · rw [tag]
        exact finish.trans pin.symm)
  dsimp only at drawn
  rw [tag] at drawn
  obtain ⟨internal, edge, hStart, hFinish, ⟨_, _, _, number⟩, dest⟩ := drawn
  exact ⟨internal, edge, hStart, hFinish, by omega, dest⟩

/-- The final relay's jog and its fan stub give a simple orthogonal route of
the corresponding basic slot boundary arc. On entry, the internal endpoint is
the slot's installed destination. -/
theorem fanRelayLinkRoute_draws_arc (F : Formula n) (lane : Fin (grouped F).length) (exit : Bool) :
    let tile := fanPatch F lane
    let port := fanRelayPort F lane
    let stub := if exit then (tile.exitArc port).route else (tile.entryArc port).route
    let route := fanRelayLinkRoute F lane exit
    let relay := relayId F (lastCol F) (grouped F)[lane.val]
    let pin := 24 * F.length + 2 * relay.val + exit.toNat
    IsOrthogonal route ∧ IsSimple route ∧
      support route = support (fanRoute F lane !exit) ∪ support stub ∧
      ∃ internal, (if exit then (internal, pin) else (pin, internal)) ∈ (directedGraph F).edges ∧
        (gridVertexPositions F)[if exit then internal else pin]? = route.head? ∧
        (gridVertexPositions F)[if exit then pin else internal]? = route.getLast? ∧
        (exit = false →
          let out := routedGraph F
          ((numbering F).encode
            (out.graph.dest (out.original (Base.vertex (.relay relay))) false)).val =
              internal) := by
  obtain ⟨orthogonal, simple, supportEq, internal, edge, start, finish, _, dest⟩ :=
    fanRelayLinkRoute_numbered_arc F lane exit
  exact ⟨orthogonal, simple, supportEq, internal, edge, start, finish, dest⟩

/-- The internal endpoint of a final-relay fan connector reads an added grid vertex. -/
theorem fanRelayLinkRoute_internal_endpoint_lookup (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) :
    ∃ v, (Numbering.baseNumbering F.length (relayNames F).length n).size ≤ v ∧
      (if exit then (fanRelayLinkRoute F lane exit).head?
        else (fanRelayLinkRoute F lane exit).getLast?) = (gridVertexPositions F)[v]? ∧
      v < (gridVertexPositions F).length := by
  obtain ⟨_, _, _, _, edge, start, finish, added, _⟩ := fanRelayLinkRoute_numbered_arc F lane exit
  cases exit <;> exact internal_endpoint_lookup_of_numbered_arc F _ edge start finish added

/-! ### Extreme fan-tile connectors to signed stations -/

/-- Join the station terminal to its extreme fan tile, adding the tile's entry
or exit arc in the direction of the station chain. -/
def stationFanLinkRoute (F : Formula n) (lane : Fin (grouped F).length) (exit : Bool) : Route :=
  let connector := stationFanConnector F lane exit
  if exit then (fanVariableExitArc F lane).route ++ connector.tail
  else connector ++ (fanVariableEntryArc F lane).route.tail

private theorem stationFanLinkRoute_join (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) :
    let tile := fanPatch F lane
    let port := fanVariablePort F lane
    let stub := if exit then (tile.exitArc port).route else (tile.entryArc port).route
    let connector := stationFanConnector F lane exit
    let station := variableRailPoint F (bucketRank (target F (grouped F)[lane.val])) exit
    let route := stationFanLinkRoute F lane exit
    IsOrthogonal route ∧ support route = support connector ∪ support stub ∧
      route.head? = (if exit then stub.head? else some station) ∧
      route.getLast? = (if exit then some station else stub.getLast?) ∧
      ((∀ j : Fin (grouped F).length, target F (grouped F)[j.val] = target F (grouped F)[lane.val] →
        if exit then j ≤ lane else lane ≤ j) → IsSimple route) := by
  have reg := stationFanConnector_valid F lane exit
  have pts := stationFanConnector_points F lane exit
  cases exit
  · let arc := fanVariableEntryArc F lane
    have hLast : (stationFanConnector F lane false).getLast? =
        some (fanRailPoint F lane false) := by
      rw [pts]
      rfl
    have hStart := fanEntry_on_rail F lane
    refine ⟨isOrthogonal_join hLast hStart reg.1 arc.orthogonal, support_join hLast hStart,
      by simp [stationFanLinkRoute, pts], last_join hLast hStart, fun extreme =>
        isSimple_join hLast hStart reg.2 arc.simple fun p hp hq => ?_⟩
    obtain ⟨_, hr, sr⟩ := arc.supporting_route
    have h := (stationFanConnector_tile_contact F lane lane false extreme hr hp (sr ▸ hq)).2
    rw [pts] at h
    exact h
  · let arc := fanVariableExitArc F lane
    have hHead : (stationFanConnector F lane true).head? = some (fanRailPoint F lane true) := by
      rw [pts]
      rfl
    have hEnd := fanExit_on_rail F lane
    have hLast : (stationFanConnector F lane true).getLast? =
        some (variableRailPoint F (bucketRank (target F (grouped F)[lane.val])) true) := by
      rw [pts]
      rfl
    refine ⟨isOrthogonal_join hEnd hHead arc.orthogonal reg.1,
      (support_join hEnd hHead).trans (Set.union_comm _ _),
      List.head?_append_of_ne_nil _ (List.ne_nil_of_mem (List.mem_of_getLast? hEnd)),
      (last_join hEnd hHead).trans hLast, fun extreme =>
        isSimple_join hEnd hHead arc.simple reg.2 fun p hp hq => ?_⟩
    obtain ⟨_, hr, sr⟩ := arc.supporting_route
    have h := (stationFanConnector_tile_contact F lane lane true extreme hr hq (sr ▸ hp)).2
    rw [pts] at h
    exact h

/-- At the first tile, the station entry is joined to the internal entry of that tile.
The only contact used in joining the two pieces is the lower rail terminal. -/
theorem stationFanLinkRoute_entry_valid (F : Formula n) (lane : Fin (grouped F).length)
    (first : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] → lane ≤ j) :
    let r := stationFanLinkRoute F lane false
    let rank := bucketRank (target F (grouped F)[lane.val])
    r.head? = some (variableRailPoint F rank false) ∧
      r.getLast? =
        some (Graph.drawingPosition ExclusiveOr.slabGraph (placedFanTile F lane) 11) ∧
      IsOrthogonal r ∧ IsSimple r := by
  have ⟨orthogonal, _, start, finish, simple⟩ := stationFanLinkRoute_join F lane false
  exact ⟨start, finish.trans (fanVariableEntryArc F lane).finish, orthogonal, simple first⟩

/-- At the last tile, the internal exit is joined to the station exit.
The only contact used in joining the two pieces is the upper rail terminal. -/
theorem stationFanLinkRoute_exit_valid (F : Formula n) (lane : Fin (grouped F).length)
    (last : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] → j ≤ lane) :
    let r := stationFanLinkRoute F lane true
    let rank := bucketRank (target F (grouped F)[lane.val])
    r.head? = some (Graph.drawingPosition ExclusiveOr.slabGraph (placedFanTile F lane) 8) ∧
      r.getLast? = some (variableRailPoint F rank true) ∧ IsOrthogonal r ∧ IsSimple r := by
  have ⟨orthogonal, _, start, finish, simple⟩ := stationFanLinkRoute_join F lane true
  exact ⟨start.trans (fanVariableExitArc F lane).start, finish, orthogonal, simple last⟩

/-- The station join has the continuous support of its connector and its chosen tile arc. -/
theorem stationFanLinkRoute_support (F : Formula n) (lane : Fin (grouped F).length) (exit : Bool) :
    support (stationFanLinkRoute F lane exit) =
      support (stationFanConnector F lane exit) ∪
        if exit then support (fanVariableExitArc F lane).route
        else support (fanVariableEntryArc F lane).route := by
  cases exit <;> exact (stationFanLinkRoute_join F lane _).2.1

private theorem stationFanConnector_disjoint_arc (F : Formula n)
    (lane other : Fin (grouped F).length) (exit : Bool)
    (extreme : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] →
      if exit then j ≤ lane else lane ≤ j)
    {u v : ℕ} (arc : (fanPatch F other).Arc u v)
    (away : other = lane → 2 + exit.toNat ≠ u ∧ 2 + exit.toNat ≠ v) :
    Disjoint (support (stationFanConnector F lane exit)) (support arc.route) := by
  obtain ⟨_, hr, sr⟩ := arc.supporting_route
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨same, point⟩ :=
    stationFanConnector_tile_contact F lane other exit extreme hr hp (sr ▸ hq)
  obtain ⟨hu, hv⟩ := away same
  subst other
  rw [stationFanConnector_points] at point
  have h : p = realPoint (fanRailPoint F lane exit) := by cases exit <;> exact point
  exact fanArc_avoids_rail F lane exit arc hu hv (h ▸ hq)

/-- The two station joins are disjoint even when the same occurrence tile is both
first and last for the signed variable. -/
theorem stationFanLinkRoute_disjoint (F : Formula n) {a b : Fin (grouped F).length}
    (hab : a ≤ b)
    (first : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[a.val] → a ≤ j)
    (last : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[b.val] → j ≤ b) :
    Disjoint (support (stationFanLinkRoute F a false))
      (support (stationFanLinkRoute F b true)) := by
  rw [stationFanLinkRoute_support, stationFanLinkRoute_support]
  simp only [Bool.false_eq_true, ite_false, ite_true, Set.disjoint_union_left,
    Set.disjoint_union_right, and_assoc]
  exact ⟨stationFanConnector_disjoint F hab,
    (stationFanConnector_disjoint_arc F b a true last (fanVariableEntryArc F a)
      (fun _ => by decide)).symm,
    stationFanConnector_disjoint_arc F a b false first (fanVariableExitArc F b)
      (fun _ => by decide),
    fanVariableEntryExit_disjoint F hab⟩

/-- The initial station join misses later joins between consecutive fan tiles,
including the one that uses the initial tile's exit. -/
theorem stationFanLinkRoute_entry_disjoint_fanLink (F : Formula n)
    {lane a b : Fin (grouped F).length} (order : lane ≤ a) (adjacent : a.val + 1 = b.val)
    (first : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] → lane ≤ j) :
    Disjoint (support (stationFanLinkRoute F lane false)) (support (fanTileLinkRoute F a b)) := by
  have ab : a < b := Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) adjacent
  have lb := order.trans_lt ab
  rw [stationFanLinkRoute_support, fanTileLinkRoute_support]
  simp only [Bool.false_eq_true, ite_false, Set.disjoint_union_left,
    Set.disjoint_union_right, and_assoc]
  exact ⟨stationFanConnector_disjoint_arc F lane a false first (fanVariableExitArc F a)
      (fun _ => by decide),
    fanVariableEntryExit_disjoint F order,
    stationFanConnector_entry_disjoint_fanRail F order ab,
    (fanRail_disjoint_fanArc F a b lane adjacent (fanVariableEntryArc F lane)
      (fun _ => by decide) (fun e => (lb.ne e).elim)).symm,
    stationFanConnector_disjoint_arc F lane b false first (fanVariableEntryArc F b)
      (fun e => (lb.ne e.symm).elim),
    fanArc_disjoint_of_lt F lb (fanVariableEntryArc F lane) (fanVariableEntryArc F b)⟩

/-- Joins between consecutive fan tiles miss the final station join, including
the one that uses the final tile's entry. -/
theorem fanLink_disjoint_stationFanLinkRoute_exit (F : Formula n)
    {lane a b : Fin (grouped F).length} (order : b ≤ lane) (adjacent : a.val + 1 = b.val)
    (last : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] → j ≤ lane) :
    Disjoint (support (fanTileLinkRoute F a b)) (support (stationFanLinkRoute F lane true)) := by
  have ab : a < b := Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) adjacent
  have al := ab.trans_le order
  rw [stationFanLinkRoute_support, fanTileLinkRoute_support]
  simp only [ite_true, Set.disjoint_union_left, Set.disjoint_union_right, and_assoc]
  exact ⟨(stationFanConnector_disjoint_arc F lane a true last (fanVariableExitArc F a)
      (fun e => (al.ne e).elim)).symm,
    fanRail_disjoint_stationFanConnector_exit F order ab,
    (stationFanConnector_disjoint_arc F lane b true last (fanVariableEntryArc F b)
      (fun _ => by decide)).symm,
    fanArc_disjoint_of_lt F al (fanVariableExitArc F a) (fanVariableExitArc F lane),
    fanRail_disjoint_fanArc F a b lane adjacent (fanVariableExitArc F lane)
      (fun e => (al.ne e.symm).elim) (fun _ => by decide),
    fanVariableEntryExit_disjoint F order⟩

/-- The joins at the ends of a fan chain lie in the same linear-size grid box
as all variable-station terminals. -/
theorem stationFanLinkRoute_point_bounds (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool)
    {p : Point} (hp : p ∈ stationFanLinkRoute F lane exit) :
    0 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 92 : ℕ) ∧
      0 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n + 36 : ℕ) := by
  have railBounds
      (eq : p = variableRailPoint F (bucketRank (target F (grouped F)[lane.val])) exit) :
      0 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 92 : ℕ) ∧
        0 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n + 36 : ℕ) := by
    subst eq
    have := bucketRank_lt (target F (grouped F)[lane.val])
    exact variableRailPoint_bounds F _ exit (by omega)
  have arcBounds {u v : ℕ} (arc : (fanPatch F lane).Arc u v) (h : p ∈ arc.route) :
      0 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 92 : ℕ) ∧
        0 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n + 36 : ℕ) := by
    obtain ⟨hx, hw, hy, hh⟩ := arc_point_bounds arc (placedFanTile_fits F lane) h
    exact ⟨hx, hw, hy, by omega⟩
  cases exit
  · simp only [stationFanLinkRoute, Bool.false_eq_true, ite_false,
      stationFanConnector_points F lane false, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with (heq | heq) | hm
    · exact railBounds heq
    · exact arcBounds (fanVariableEntryArc F lane)
        (heq ▸ List.mem_of_mem_head? (fanEntry_on_rail F lane))
    · exact arcBounds (fanVariableEntryArc F lane) (List.mem_of_mem_tail hm)
  · simp only [stationFanLinkRoute, ite_true, stationFanConnector_points F lane true,
      List.tail_cons, List.mem_append, List.mem_singleton] at hp
    exact hp.elim (arcBounds (fanVariableExitArc F lane)) railBounds

private theorem gridVertexPositions_fanStation (F : Formula n) (lane : Fin (grouped F).length)
    (exit : Bool) :
    let key := target F (grouped F)[lane.val]
    (gridVertexPositions F)[Numbering.branchNumber
      (m := F.length) (r := (relayNames F).length) (.variable key.1 key.2) + exit.toNat]? =
      some (variableRailPoint F (bucketRank key) exit) := by
  have h := gridVertexPositions_signedVariable F (target F (grouped F)[lane.val]).1.castSucc
    (target F (grouped F)[lane.val]).2 exit
  cases hb : (target F (grouped F)[lane.val]).2 <;>
    simpa [Base.signedVariable, Fin.lastCases_castSucc, Fin.val_castSucc, bucketRank, hb] using h

private theorem stationFanLinkRoute_numbered_arc (F : Formula n) (lane : Fin (grouped F).length)
    (exit : Bool)
    (extreme : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] →
      if exit then j ≤ lane else lane ≤ j) :
    let r := stationFanLinkRoute F lane exit
    let key := target F (grouped F)[lane.val]
    let name : Name F := .variable key.1 key.2
    ∃ u v, (u, v) ∈ (directedGraph F).edges ∧
      (gridVertexPositions F)[u]? = r.head? ∧ (gridVertexPositions F)[v]? = r.getLast? ∧
      (Numbering.baseNumbering F.length (relayNames F).length n).size ≤
        (if exit then u else v) ∧
      (exit = false → u = Numbering.branchNumber name ∧
        let out := routedGraph F
        ((numbering F).encode (out.graph.dest (out.original (Base.vertex name)) true)).val =
          v) := by
  obtain ⟨before, after, plan, beforeAway, afterAway⟩ := placedPatches_split_fan F lane
  have ⟨_, _, hStart, hFinish, _⟩ := stationFanLinkRoute_join F lane exit
  have avoid : ∀ q ∈ (if exit then before else after).map PlacedPatch.instruction,
      (fanPatch F lane).instruction.port (fanVariablePort F lane) ∉ q.ports := by
    cases exit
    · exact instructions_avoid (afterAway extreme)
    · exact instructions_avoid (beforeAway extreme)
  obtain ⟨edge, head, last, dest⟩ := draw_split_port_arc F before after (fanPatch F lane) plan
    (fanVariablePort F lane) exit (stationFanLinkRoute F lane exit) avoid
    (fun _ => Numbering.encode_baseVariable_dest _ _ _)
    (by
      cases exit
      · exact hStart.trans (gridVertexPositions_fanStation F lane false).symm
      · exact hStart)
    (by
      cases exit
      · exact hFinish
      · exact hFinish.trans (gridVertexPositions_fanStation F lane true).symm)
  cases exit
  · exact ⟨_, _, edge, head, last, Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
      fun _ => ⟨rfl, dest rfl⟩⟩
  · exact ⟨_, _, edge, head, last, Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
      fun h => by contradiction⟩

/-- A station join at the first or last occurrence of a signed variable draws
the corresponding boundary arc of the numbered compiler output. An entering link
identifies the source and the installed destination of its alternate slot. -/
theorem stationFanLinkRoute_draws_arc (F : Formula n) (lane : Fin (grouped F).length)
    (exit : Bool)
    (extreme : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] →
      if exit then j ≤ lane else lane ≤ j) :
    let r := stationFanLinkRoute F lane exit
    let key := target F (grouped F)[lane.val]
    let name : Name F := .variable key.1 key.2
    ∃ u v, (u, v) ∈ (directedGraph F).edges ∧
      (gridVertexPositions F)[u]? = r.head? ∧ (gridVertexPositions F)[v]? = r.getLast? ∧
      (exit = false → u = Numbering.branchNumber name ∧
        let out := routedGraph F
        ((numbering F).encode (out.graph.dest (out.original (Base.vertex name)) true)).val =
          v) := by
  obtain ⟨u, w, arc, head, last, _, dest⟩ := stationFanLinkRoute_numbered_arc F lane exit extreme
  exact ⟨u, w, arc, head, last, dest⟩

/-- The endpoint of a numbered station join in its fan tile reads an added grid vertex. -/
theorem stationFanLinkRoute_internal_endpoint_lookup (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool)
    (extreme : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] →
      if exit then j ≤ lane else lane ≤ j) :
    ∃ v, (Numbering.baseNumbering F.length (relayNames F).length n).size ≤ v ∧
      (if exit then (stationFanLinkRoute F lane exit).head?
        else (stationFanLinkRoute F lane exit).getLast?) = (gridVertexPositions F)[v]? ∧
      v < (gridVertexPositions F).length := by
  obtain ⟨_, _, edge, head, last, added, _⟩ := stationFanLinkRoute_numbered_arc F lane exit extreme
  exact internal_endpoint_lookup_of_numbered_arc F exit edge head last added

/-! ### Fan tile outgoing source routes -/

/-- The layout routes out of a fan tile, indexed by the numbered internal source offset. -/
inductive FanTileSourceRoute (F : Formula n) (lane : Fin (grouped F).length) :
    Fin (Numbering.added (fanPatch F lane).instruction) → Route → Prop
  /-- An internal route follows the oriented template arc within the tile. -/
  | internal (u v : Fin (Numbering.added (fanPatch F lane).instruction))
      (arc : (fanPatch F lane).Arc
        (patchTerminalCount (fanPatch F lane).instruction + u.val)
        (patchTerminalCount (fanPatch F lane).instruction + v.val)) :
      FanTileSourceRoute F lane u arc.route
  /-- The relay port leaves by the jog back to its final-column relay. -/
  | relay : FanTileSourceRoute F lane
      ((fanPatch F lane).instruction.exitOffset (fanRelayPort F lane))
      (fanRelayLinkRoute F lane true)
  /-- A variable port links to the next tile when it serves the same sign. -/
  | next (b : Fin (grouped F).length) (adjacent : lane.val + 1 = b.val)
      (same : target F (grouped F)[lane.val] = target F (grouped F)[b.val]) :
      FanTileSourceRoute F lane ((fanPatch F lane).instruction.exitOffset (fanVariablePort F lane))
        (fanTileLinkRoute F lane b)
  /-- The last tile serving a sign exits along that station's connector. -/
  | station (last : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] → j ≤ lane) :
      FanTileSourceRoute F lane ((fanPatch F lane).instruction.exitOffset (fanVariablePort F lane))
        (stationFanLinkRoute F lane true)

private theorem fanPatch_split_unique (F : Formula n) (lane : Fin (grouped F).length)
    {before after earlier later : List (PlacedPatch (Name F))}
    (plan : placedPatches F = before ++ fanPatch F lane :: after)
    (other : placedPatches F = earlier ++ fanPatch F lane :: later) :
    before = earlier ∧ after = later := by
  have ⟨preAway, postAway⟩ :=
    placedPatches_avoid_of_unique F other (fanRelayPort F lane) (fanRelayPort_count F lane)
  have parts := (List.append_cons_inj_of_notMem
    (fun h => preAway _ (List.mem_map_of_mem h) (List.getElem_mem _))
    (fun h => postAway _ (List.mem_map_of_mem h) (List.getElem_mem _))).mp (other.symm.trans plan)
  exact ⟨parts.1.symm, parts.2.2.symm⟩

private theorem fanVariableExit_draws_arc (F : Formula n) (lane : Fin (grouped F).length)
    (before after : List (PlacedPatch (Name F)))
    (plan : placedPatches F = before ++ fanPatch F lane :: after) :
    let tile := fanPatch F lane
    let g := Base.base F.length (relayNames F).length n
    let num := Numbering.baseNumbering F.length (relayNames F).length n
    let ops := before.map PlacedPatch.instruction
    let out := patchProgram g Base.vertex ops
    let numberingPrior := Numbering.program g Base.vertex num ops
    let port := fanVariablePort F lane
    let u := num.size + (ops.map Numbering.added).sum + (tile.instruction.exitOffset port).val
    let tag := tile.instruction.port port
    let y := (numberingPrior.encode (out.graph.dest (out.original (Base.vertex tag.1)) tag.2)).val
    ∃ route : Route, IsOrthogonal route ∧ IsSimple route ∧
      route.head? = (gridVertexPositions F)[u]? ∧ route.getLast? = (gridVertexPositions F)[y]? ∧
      FanTileSourceRoute F lane (tile.instruction.exitOffset port) route := by
  have start := gridVertexPositions_patch_internal F before after (fanPatch F lane) plan
    ((fanPatch F lane).instruction.exitOffset (fanVariablePort F lane))
  by_cases next : ∃ b : Fin (grouped F).length, lane.val + 1 = b.val ∧
      target F (grouped F)[lane.val] = target F (grouped F)[b.val]
  · obtain ⟨b, adjacent, same⟩ := next
    obtain ⟨pre, _, around, _, _, finish⟩ := fanTileLinkRoute_draws_arc F lane b adjacent same
    have installed : (fanPatch F b).instruction ∈ routedProgram F :=
      placedPatches_instructions F ▸ List.mem_map_of_mem (around ▸ by simp)
    have dest := numbered_prefix_last_port_dest F (pre.map PlacedPatch.instruction) []
      (fanPatch F b).instruction installed (fanVariablePort F b) (by simp)
    have valid := fanTileLinkRoute_valid F lane b adjacent
    refine ⟨_, valid.2.2.1, valid.2.2.2, valid.1.trans start.symm, ?_, .next b adjacent same⟩
    rw [(fanPatch_split_unique F lane plan around).1, List.map_append, List.map_cons, List.map_nil,
      fanVariablePort_eq F lane b same, dest]
    exact finish.symm
  · have last : ∀ j : Fin (grouped F).length,
        target F (grouped F)[j.val] = target F (grouped F)[lane.val] → j ≤ lane := by
      intro j same
      by_contra! ahead
      let b : Fin (grouped F).length := ⟨lane.val + 1, (Nat.succ_le_of_lt ahead).trans_lt j.isLt⟩
      exact next ⟨b, rfl, (lt_or_eq_of_le (show b ≤ j from Nat.succ_le_of_lt ahead)).elim
        (fun h => grouped_target_eq_between F (Nat.lt_succ_self _) h same.symm)
        (fun h => h ▸ same.symm)⟩
    obtain ⟨pre, _, split, away, _⟩ := placedPatches_split_fan F lane
    have dest := numbered_prefix_port_dest F (pre.map PlacedPatch.instruction)
      ((fanPatch F lane).instruction.port (fanVariablePort F lane)) (instructions_avoid (away last))
    have valid := stationFanLinkRoute_exit_valid F lane last
    refine ⟨_, valid.2.2.1, valid.2.2.2, valid.1.trans start.symm, ?_, .station last⟩
    dsimp only at dest ⊢
    rw [(fanPatch_split_unique F lane plan split).1, dest]
    change (stationFanLinkRoute F lane true).getLast? =
      (gridVertexPositions F)[((Numbering.baseNumbering F.length (relayNames F).length n).encode
        ((Base.base F.length (relayNames F).length n).dest
          (Base.vertex (.variable _ _)) true)).val]?
    rw [Numbering.encode_baseVariable_dest]
    exact valid.2.1.trans (gridVertexPositions_fanStation F lane true).symm

/-- Every numbered arc out of a fan tile keeps its layout route, including the join
to the next tile of the same signed variable or the return to its station. -/
theorem fanTileSource_draws_arc (F : Formula n) (lane : Fin (grouped F).length)
    (before after : List (PlacedPatch (Name F)))
    (plan : placedPatches F = before ++ fanPatch F lane :: after)
    (u : Fin (Numbering.added (fanPatch F lane).instruction)) {y : ℕ}
    (edge :
      let a := Numbering.baseNumbering F.length (relayNames F).length n
      (a.size + ((before.map PlacedPatch.instruction).map Numbering.added).sum + u.val, y) ∈
        (directedGraph F).edges) :
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let source := a.size + ((before.map PlacedPatch.instruction).map Numbering.added).sum + u.val
    ∃ route : Route, IsOrthogonal route ∧ IsSimple route ∧
      route.head? = (gridVertexPositions F)[source]? ∧
      route.getLast? = (gridVertexPositions F)[y]? ∧
      FanTileSourceRoute F lane u route := by
  let tile := fanPatch F lane
  obtain ⟨v, rfl, internal⟩ | ⟨port, rfl, rfl⟩ :=
    mem_directedGraph_tile_source_cases F _ _ tile.instruction (routedProgram_split F plan) u edge
  · obtain ⟨arc, start, finish⟩ := tileInternalRoute_endpoints F before after tile plan u v internal
    exact ⟨arc.route, arc.orthogonal, arc.simple, start, finish, .internal u v arc⟩
  · by_cases low : port.val = 0
    · have asRelay : port = fanRelayPort F lane := Fin.ext low
      subst port
      obtain ⟨orthogonal, simple, _, _, _, _, finish, _⟩ := fanRelayLinkRoute_draws_arc F lane true
      have ⟨start, last⟩ := tileExit_endpoints_of_unique F before after tile plan
        (fanRelayPort F lane) (fanRoute F lane false).reverse.tail (fanRelayPort_count F lane) (by
          dsimp only [tile]
          rw [fanRelayPort_tag, Numbering.encode_baseRelay_dest]
          exact finish.symm)
      exact ⟨_, orthogonal, simple, start, last, .relay⟩
    · have bound : port.val < 2 := port.isLt
      have asVariable : port = fanVariablePort F lane := Fin.ext (by
        change port.val = 1
        omega)
      subst port
      exact fanVariableExit_draws_arc F lane before after plan

/-! ### Regression examples -/

-- The lowest lane of the final column attaches to the fan at relay labels 64 and 65.
private example (exit : Bool) :
    let F : Formula 1 := [fun _ => (0, true)]
    let lane : Fin (grouped F).length := ⟨0, by
      rw [grouped_length]
      decide⟩
    ∃ internal, (if exit then (internal, 65) else (64, internal)) ∈
      (directedGraph F).edges ∧
      (gridVertexPositions F)[if exit then 65 else 64]? =
        (if exit then (fanRelayLinkRoute F lane exit).getLast?
          else (fanRelayLinkRoute F lane exit).head?) := by
  intro F lane
  have rank : (relayId F (lastCol F) (grouped F)[lane.val]).val = 20 := by
    simpa [relay_count, columns_eq, F] using relayId_final_first F (by decide)
  obtain ⟨_, _, _, internal, arc, start, finish, _⟩ := fanRelayLinkRoute_draws_arc F lane exit
  simp only [rank] at arc start finish
  cases exit
  · exact ⟨internal, arc, start⟩
  · exact ⟨internal, arc, finish⟩

-- The two joins for three copies of a literal use disjoint stubs in the middle tile.
private example :
    let F : Formula 1 := [fun _ => (0, true)]
    let a : Fin (grouped F).length := ⟨0, by decide⟩
    let b : Fin (grouped F).length := ⟨1, by decide⟩
    let c : Fin (grouped F).length := ⟨2, by decide⟩
    let r := fanTileLinkRoute F b c
    IsSimple r ∧ Disjoint (support (fanTileLinkRoute F a b)) (support r) ∧
      ∃ before after, placedPatches F = (before ++ [fanPatch F c]) ++ fanPatch F b :: after ∧
        let num := Numbering.baseNumbering F.length (relayNames F).length 1
        let addedBefore := (before.map PlacedPatch.instruction).map Numbering.added
        let u := num.size + (addedBefore ++ [8]).sum + 4
        let v := num.size + addedBefore.sum + 7
        (u, v) ∈ (directedGraph F).edges ∧
          ∃ route : Route,
            FanTileSourceRoute F b ((fanPatch F b).instruction.exitOffset (fanVariablePort F b))
              route ∧ route.head? = (gridVertexPositions F)[u]? ∧
                route.getLast? = (gridVertexPositions F)[v]? := by
  intro F a b c r
  obtain ⟨before, after, plan, edge, _, _⟩ := fanTileLinkRoute_draws_arc F b c rfl rfl
  obtain ⟨route, _, _, start, finish, family⟩ := fanTileSource_draws_arc F b
    (before ++ [fanPatch F c]) after plan
    ((fanPatch F b).instruction.exitOffset (fanVariablePort F b))
    (by simpa only [List.map_append, List.map_cons, List.map_nil] using edge)
  refine ⟨(fanTileLinkRoute_valid F b c rfl).2.2.2, fanTileLinkRoute_disjoint F rfl rfl (by decide),
    before, after, plan, edge, route, family, ?_, finish⟩
  have width : Numbering.added (fanPatch F c).instruction = 8 := rfl
  have port : ((fanPatch F b).instruction.exitOffset (fanVariablePort F b)).val = 4 := rfl
  simpa only [List.map_append, List.map_cons, List.map_nil, width, port] using start

end Cslib.Complexity.Plesnik.Layout
