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
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridArcs
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes.Internal.Support

/-!
# Clause caps, relay host connectors, and whole-graph route coverage

Certify clause-cap routes and contacts, clause and relay host-cycle connectors, and combine all
six source families into whole-graph coverage (`gridSource_draws_arc`).
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal SlotGraph
open Internal

variable {n : ℕ}

/-! ### Clause caps, bridges, turns, and source classification -/

/-- A listed clause-cap edge has a simple orthogonal route oriented between its numbered
vertices, with the support of the corresponding cap drawing route. -/
theorem clauseCapRoute_draws_arc (F : Formula n) (c : Fin F.length)
    (i : Fin ThreeOr.capGraph.edges.length) :
    let e := ThreeOr.capGraph.edges[i.val]
    let u := 24 * c.val + e.1
    let v := 24 * c.val + e.2
    let route := (Graph.OrthogonalDrawing.sourceRoute ThreeOr.capGraph (placedClause c.val)
      i.val).reverse
    (u, v) ∈ (directedGraph F).edges ∧ IsOrthogonal route ∧ IsSimple route ∧
      route.head? = (gridVertexPositions F)[u]? ∧ route.getLast? = (gridVertexPositions F)[v]? ∧
      support route = support ((placedClause c.val).routes.getD i.val []) := by
  let e := ThreeOr.capGraph.edges[i.val]
  have mem : e ∈ ThreeOr.capGraph.edges := List.getElem_mem _
  rw [ThreeOr.capGraph_edges] at mem
  obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp mem
  obtain ⟨v, arc, hv⟩ := List.mem_map.mp hu
  have planar := placedClause_planar c.val
  have position (k : Fin 24) :
      (gridVertexPositions F)[24 * c.val + k.val]? =
        some (ThreeOr.capGraph.drawingPosition (placedClause c.val) k.val) :=
    (gridVertexPositions_clause F c k).trans
      (drawing_getElem?_eq_drawingPosition planar ThreeOr.capGraph_vertices k.isLt)
  obtain ⟨⟨orthogonal, simple⟩, ⟨start, finish⟩, trace⟩ :=
    Graph.OrthogonalDrawing.sourceRoute_reverse_spec planar i.isLt
  dsimp only
  change (u.val, v.val) = ThreeOr.capGraph.edges[i.val] at hv
  rw [← hv] at start finish ⊢
  rw [position u, position v]
  exact ⟨mem_directedGraph_clause_cap_arc F c arc, orthogonal, simple, start, finish, trace⟩

private theorem capRoute_contact_at_vertex (c : ℕ) (i : Fin ThreeOr.capGraph.edges.length)
    {label : ℕ} {a : Point} (hlabel : label < 24)
    (pos : ThreeOr.capGraph.drawingPosition (placedClause c) label = a) :
    let r := (Graph.OrthogonalDrawing.sourceRoute ThreeOr.capGraph (placedClause c) i.val).reverse
    realPoint a ∈ support r → r.head? = some a ∨ r.getLast? = some a := by
  intro r hit
  have planar := placedClause_planar c
  obtain ⟨_, ⟨start, finish⟩, trace⟩ :=
    Graph.OrthogonalDrawing.sourceRoute_reverse_spec planar i.isLt
  have mem : label ∈ ThreeOr.capGraph.vertices := by
    rwa [ThreeOr.capGraph_vertices, List.mem_range]
  exact (planar.avoidsVertices i.val i.isLt label mem (trace ▸ pos.symm ▸ hit)).imp
    (fun e => by rwa [← e, pos] at start) (fun e => by rwa [← e, pos] at finish)

/-- A route containing its cap's entry or exit meets it at an endpoint of the oriented route. -/
theorem capRoute_contact_at_terminal (c : ℕ) (i : Fin ThreeOr.capGraph.edges.length) (exit : Bool) :
    let r := (Graph.OrthogonalDrawing.sourceRoute ThreeOr.capGraph (placedClause c) i.val).reverse
    let a : Point := (-1, laneHeight (3 * c + (if exit then 2 else 0)) exit)
    realPoint a ∈ support r → r.head? = some a ∨ r.getLast? = some a := by
  let label := if exit then 17 else 0
  have hlabel : label < 24 := by cases exit <;> decide
  have pos := Option.some.inj ((drawing_getElem?_eq_drawingPosition (placedClause_planar c)
    ThreeOr.capGraph_vertices hlabel).symm.trans (placedClause_terminal_lookup c exit))
  exact capRoute_contact_at_vertex c i hlabel pos

/-- A cap route containing a literal pin meets it at an endpoint of the oriented route. -/
theorem capRoute_contact_at_arm (c : ℕ) (i : Fin ThreeOr.capGraph.edges.length)
    (literal : Fin 3) (upper : Bool) :
    let r := (Graph.OrthogonalDrawing.sourceRoute ThreeOr.capGraph (placedClause c) i.val).reverse
    let a : Point := (-1, laneHeight (3 * c + literal.val) upper)
    realPoint a ∈ support r → r.head? = some a ∨ r.getLast? = some a :=
  capRoute_contact_at_vertex c i (clauseArm_label_lt literal upper)
    (placedClause_arm_position c literal upper)

private theorem mem_directedGraph_clauseExit (F : Formula n) (c : Fin F.length) :
    (24 * c.val + 17, 24 * (c.val + 1)) ∈ (directedGraph F).edges := by
  let num := Numbering.baseNumbering F.length (relayNames F).length n
  let src : Fin num.size := ⟨24 * c.val + 17, by
    have := c.isLt
    rw [Numbering.base_size]
    omega⟩
  obtain ⟨enabled, dest, disabled⟩ :=
    Numbering.baseClauseBridge_basic (r := (relayNames F).length) (n := n) c
  exact (mem_directedGraph_odd_base_slot_iff F src (by
    change (24 * c.val + 17) % 2 = 1
    omega) enabled dest disabled).mpr rfl

/-- The connector between adjacent clause caps draws the basic exit arc of the
earlier clause in the numbered graph. -/
theorem clauseBridge_draws_arc (F : Formula n) (c : Fin F.length)
    (next : c.val + 1 < F.length) :
    let label := 24 * c.val + 17
    let target := 24 * (c.val + 1)
    (label, target) ∈ (directedGraph F).edges ∧
      (gridVertexPositions F)[label]? = (clauseBridge c.val).head? ∧
      (gridVertexPositions F)[target]? = (clauseBridge c.val).getLast? :=
  ⟨mem_directedGraph_clauseExit F c, clauseTerminal_position F c true,
    clauseTerminal_position F ⟨c.val + 1, next⟩ false⟩

/-! ### Relay column arithmetic, bridges, turns, and transfers -/

/-- The only arc leaving a relay exit goes to the next label in the numbered graph. -/
theorem mem_directedGraph_relayExit_iff (F : Formula n)
    (station : Fin (relayNames F).length) {y : ℕ} :
    let label := 24 * F.length + 2 * station.val + 1
    (label, y) ∈ (directedGraph F).edges ↔ y = label + 1 := by
  let num := Numbering.baseNumbering F.length (relayNames F).length n
  let src : Fin num.size := ⟨24 * F.length + 2 * station.val + 1, by
    have := station.isLt
    rw [Numbering.base_size]
    omega⟩
  obtain ⟨basic, next, disabled⟩ := Numbering.baseRelayBridge_basic
    (m := F.length) (n := n) station
  exact mem_directedGraph_odd_base_slot_iff F src (by
    change (24 * F.length + 2 * station.val + 1) % 2 = 1
    omega) basic next disabled

private def relayAtRow (F : Formula n) (j : Fin (columns F)) (row : ℕ)
    (h : row < 3 * F.length) : Fin (relayNames F).length :=
  relayId F j ((orderAt F (j.val + 1))[row]'(orderAt_length F (j.val + 1) ▸ h))

private theorem relayAtRow_val (F : Formula n) (j : Fin (columns F)) (row : ℕ)
    (h : row < 3 * F.length) :
    (relayAtRow F j row h).val = j.val * (3 * F.length) +
      (if j.val % 2 = 0 then 3 * F.length - 1 - row else row) :=
  relayId_atLane F j ⟨row, orderAt_length F (j.val + 1) ▸ h⟩

private theorem gridVertexPositions_relayAtRow (F : Formula n) (j : Fin (columns F)) (row : ℕ)
    (h : row < 3 * F.length) (exit : Bool) :
    (gridVertexPositions F)[24 * F.length + 2 * (relayAtRow F j row h).val + exit.toNat]? =
      some (relayPoint j.val row ((j.val % 2 == 0) != exit)) :=
  relayLane_position F j ⟨row, orderAt_length F (j.val + 1) ▸ h⟩ exit

private theorem relayExit_step (F : Formula n)
    (j₁ j₂ : Fin (columns F)) (r₁ r₂ : ℕ) (h₁ : r₁ < 3 * F.length) (h₂ : r₂ < 3 * F.length)
    (rank : ℕ) (atSrc : (relayAtRow F j₁ r₁ h₁).val = rank)
    (atDst : (relayAtRow F j₂ r₂ h₂).val = rank + 1) :
    let u := 24 * F.length + 2 * rank + 1
    (u, u + 1) ∈ (directedGraph F).edges ∧
      (gridVertexPositions F)[u]? = some (relayPoint j₁.val r₁ ((j₁.val % 2 == 0) != true)) ∧
      (gridVertexPositions F)[u + 1]? =
        some (relayPoint j₂.val r₂ ((j₂.val % 2 == 0) != false)) := by
  have edge := (mem_directedGraph_relayExit_iff F (relayAtRow F j₁ r₁ h₁)).mpr rfl
  have p := gridVertexPositions_relayAtRow F j₁ r₁ h₁ true
  have q := gridVertexPositions_relayAtRow F j₂ r₂ h₂ false
  change (24 * F.length + 2 * (relayAtRow F j₁ r₁ h₁).val + 1,
    24 * F.length + 2 * (relayAtRow F j₁ r₁ h₁).val + 1 + 1) ∈ _ at edge
  rw [atSrc] at edge p
  rw [atDst] at q
  have idx : 24 * F.length + 2 * (rank + 1) + 0 = 24 * F.length + 2 * rank + 1 + 1 := by omega
  exact ⟨edge, p, idx ▸ q⟩

/-- The bridge between adjacent relays in a column draws the next numbered host arc.
In downward columns the route is traversed from last to first. -/
theorem relayBridge_draws_arc (F : Formula n) (j : Fin (columns F)) (lane : ℕ)
    (adjacent : lane + 1 < 3 * F.length) :
    let lanes := 3 * F.length
    let rank := j.val * lanes + (if j.val % 2 = 0 then lanes - 1 - (lane + 1) else lane)
    let u := 24 * F.length + 2 * rank + 1
    let route := relayBridge j.val lane
    (u, u + 1) ∈ (directedGraph F).edges ∧
      (if j.val % 2 = 0 then
        (gridVertexPositions F)[u]? = route.getLast? ∧
          (gridVertexPositions F)[u + 1]? = route.head?
      else
        (gridVertexPositions F)[u]? = route.head? ∧
          (gridVertexPositions F)[u + 1]? = route.getLast?) := by
  have hlo : lane < 3 * F.length := by omega
  have a := relayAtRow_val F j lane hlo
  have b := relayAtRow_val F j (lane + 1) adjacent
  dsimp only
  by_cases down : j.val % 2 = 0
  · simp only [down, ite_true] at a b ⊢
    simpa [relayBridge, down] using
      relayExit_step F j j (lane + 1) lane adjacent hlo _ b (by omega)
  · simp only [down, ite_false] at a b ⊢
    have parity : (j.val % 2 == 0) = false := beq_eq_false_iff_ne.mpr down
    simpa [relayBridge, parity] using
      relayExit_step F j j lane (lane + 1) hlo adjacent _ a (by omega)

/-- The turn joins the exit of one column's final relay to the entry of the
next column's first relay, with the orientation of the numbered host arc. -/
theorem relayTurn_draws_arc (F : Formula n) (j : Fin (columns F))
    (nextColumn : j.val + 1 < columns F) :
    let route := relayTurn j.val (3 * F.length) (j.val % 2 == 0)
    let v := 24 * F.length + 2 * ((j.val + 1) * (3 * F.length))
    let u := v - 1
    (u, v) ∈ (directedGraph F).edges ∧
      (gridVertexPositions F)[u]? = route.head? ∧
      (gridVertexPositions F)[v]? = route.getLast? := by
  let k : Fin (columns F) := ⟨j.val + 1, nextColumn⟩
  let down := j.val % 2 == 0
  let lanes := 3 * F.length
  let row := if down then 0 else lanes - 1
  have pos : 0 < lanes := by
    have := nextColumn.trans_le (columns_eq F).le
    omega
  have hrow : row < 3 * F.length := by
    dsimp only [row, lanes]
    split <;> omega
  have alternate : (k.val % 2 == 0) = !down := successor_column_parity j.val
  have ha := relayAtRow_val F j row hrow
  have hb := relayAtRow_val F k row hrow
  have before : j.val % 2 = 0 ↔ down = true := beq_iff_eq.symm
  have after : k.val % 2 = 0 ↔ (!down) = true :=
    beq_iff_eq.symm.trans (congrArg (· = true) alternate).to_iff
  simp only [before] at ha
  simp only [after] at hb
  have atDst : (relayAtRow F k row hrow).val = (j.val + 1) * lanes := by
    cases h : down <;> simp [row, lanes, k, h] at hb ⊢ <;> omega
  have atSrc : (relayAtRow F j row hrow).val = (j.val + 1) * lanes - 1 := by
    have hmul : (j.val + 1) * (3 * F.length) = j.val * (3 * F.length) + 3 * F.length := by
      rw [Nat.add_mul, Nat.one_mul]
    cases h : down <;> simp [row, lanes, h] at ha ⊢ <;> omega
  have hmulPos : 1 ≤ (j.val + 1) * lanes := Nat.mul_pos (Nat.succ_pos _) pos
  have step := relayExit_step F j k row row hrow hrow ((j.val + 1) * lanes - 1) atSrc (by omega)
  have hu : 24 * F.length + 2 * ((j.val + 1) * lanes - 1) + 1 =
      24 * F.length + 2 * ((j.val + 1) * lanes) - 1 := by omega
  have hv : 24 * F.length + 2 * ((j.val + 1) * lanes) - 1 + 1 =
      24 * F.length + 2 * ((j.val + 1) * lanes) := by omega
  obtain ⟨start, finish⟩ := relayTurn_endpoints j.val lanes down
  dsimp only at step
  rw [hu, hv, Bool.bne_true, alternate, Bool.bne_false] at step
  exact ⟨step.1, step.2.1.trans start.symm, step.2.2.trans finish.symm⟩

/-- For a nonempty formula, the lower transfer starts at the last relay's exit label. -/
abbrev relayToStationsSource (F : Formula n) : ℕ := 24 * F.length + 2 * (relayNames F).length - 1

/-- For a nonempty formula, the lower transfer draws the last relay's basic
exit arc to the first variable or spare station. -/
theorem relayToStations_draws_arc (F : Formula n) (nonempty : F ≠ []) :
    let label := 24 * F.length + 2 * (relayNames F).length
    (relayToStationsSource F, label) ∈ (directedGraph F).edges ∧
      (gridVertexPositions F)[relayToStationsSource F]? = (relayToStations F).head? ∧
      (gridVertexPositions F)[label]? = (relayToStations F).getLast? := by
  let lane : Fin (grouped F).length := ⟨0, by
    rw [grouped_length]
    have := List.length_pos_iff.mpr nonempty
    omega⟩
  let station := relayId F (lastCol F) (grouped F)[lane.val]
  have last : station.val = (relayNames F).length - 1 := relayId_final_first F nonempty
  have hlen := station.isLt
  have srcEq : 24 * F.length + 2 * station.val + 1 = relayToStationsSource F := by
    dsimp only [relayToStationsSource]
    omega
  have dstEq : 24 * F.length + 2 * station.val + 1 + 1 =
      24 * F.length + 2 * (relayNames F).length := by omega
  have edge := (mem_directedGraph_relayExit_iff F station).mpr rfl
  change (24 * F.length + 2 * station.val + 1, 24 * F.length + 2 * station.val + 1 + 1) ∈ _ at edge
  rw [dstEq, srcEq] at edge
  refine ⟨edge, ?_,
    (relayToStations_endpoints F).2 ▸ gridVertexPositions_rail F ⟨0, by omega⟩ false⟩
  rw [(relayToStations_endpoints F).1]
  have p := gridVertexPositions_relay F station true
  change (gridVertexPositions F)[24 * F.length + 2 * station.val + 1]? = _ at p
  rwa [srcEq, relayStationPoint_final F lane true] at p

/-- The turn above the final clause draws its basic exit arc to the first relay
of the downward initial column. -/
theorem clauseTurn_draws_arc (F : Formula n) (nonempty : F ≠ []) :
    let last := F.length - 1
    let label := 24 * last + 17
    (label, 24 * F.length) ∈ (directedGraph F).edges ∧
      (gridVertexPositions F)[label]? = (clauseTurn last).head? ∧
      (gridVertexPositions F)[24 * F.length]? = (clauseTurn last).getLast? := by
  have pos := List.length_pos_iff.mpr nonempty
  let c : Fin F.length := ⟨F.length - 1, by omega⟩
  let j : Fin (columns F) := ⟨0, by
    rw [columns_eq]
    omega⟩
  have hrow : 3 * F.length - 1 < 3 * F.length := by omega
  have arc := mem_directedGraph_clauseExit F c
  rw [show c.val + 1 = F.length by
    change F.length - 1 + 1 = F.length
    omega] at arc
  obtain ⟨start, finish⟩ := clauseTurn_endpoints c.val
  refine ⟨arc, (clauseTerminal_position F c true).trans start.symm, ?_⟩
  have idx : (relayAtRow F j (3 * F.length - 1) hrow).val = 0 := by
    have h := relayAtRow_val F j (3 * F.length - 1) hrow
    have hj0 : j.val = 0 := rfl
    rw [hj0] at h
    simp only [Nat.zero_mul, Nat.zero_mod, ite_true, Nat.zero_add] at h
    omega
  have p := gridVertexPositions_relayAtRow F j (3 * F.length - 1) hrow false
  have rowEq : 3 * F.length - 1 = 3 * c.val + 2 := by
    change 3 * F.length - 1 = 3 * (F.length - 1) + 2
    omega
  have hj0 : j.val = 0 := rfl
  rw [idx, hj0, rowEq] at p
  simpa only [Nat.mul_zero, Nat.add_zero, Bool.toNat_false, Nat.zero_mod,
    beq_self_eq_true, Bool.bne_false] using p.trans finish.symm

/-! ### Relay and clause source families -/

/-- The layout routes leaving a numbered relay, indexed by its entry or exit vertex. -/
inductive RelaySourceRoute (F : Formula n) (station : Fin (relayNames F).length) :
    Bool → Route → Prop
  /-- An entry slot follows an arm from the relay to the adjacent tile's entry stub. -/
  | columnArm (j k : Fin (columns F)) (east : Bool)
      (adjacent : j.val = k.val + (if east then 0 else 1))
      (i : Fin (column F j).length) (lane : Fin ((column F j)[i.val].before).length)
      (port : Fin (columnPatch F j i).instruction.portCount)
      (tag : (columnPatch F j i).instruction.port port = (.relay station, east) ∧
        (columnPatch F j i).instruction.port port = columnLaneTag F j i lane east)
      (trace : let stub := ((columnPatch F j i).entryArc port).route
        let arm := relayArm k.val (columnLane F j i.val + lane.val) (k.val % 2 == 0) !east
        support (arm.reverse ++ stub.tail) = support arm ∪ support stub) :
      RelaySourceRoute F station false
        ((relayArm k.val (columnLane F j i.val + lane.val) (k.val % 2 == 0) !east).reverse ++
          ((columnPatch F j i).entryArc port).route.tail)
  /-- A final-column basic slot follows the jog to its fan tile. -/
  | fan (lane : Fin (grouped F).length)
      (source : relayId F (lastCol F) (grouped F)[lane.val] = station) :
      RelaySourceRoute F station false (fanRelayLinkRoute F lane false)
  /-- Inside a column the exit follows the bridge in the direction of traversal. -/
  | bridge (j : Fin (columns F)) (lane : ℕ) (near : lane + 1 < 3 * F.length)
      (source : station.val = j.val * (3 * F.length) +
        (if j.val % 2 = 0 then 3 * F.length - 1 - (lane + 1) else lane)) :
      RelaySourceRoute F station true
        (if j.val % 2 = 0 then (relayBridge j.val lane).reverse else relayBridge j.val lane)
  /-- At the end of a nonfinal column the exit takes the turn to the next column. -/
  | turn (j : Fin (columns F)) (next : j.val + 1 < columns F)
      (source : station.val + 1 = (j.val + 1) * (3 * F.length)) :
      RelaySourceRoute F station true (relayTurn j.val (3 * F.length) (j.val % 2 == 0))
  /-- The final relay exits to the first signed station. -/
  | toStations (last : station.val + 1 = (relayNames F).length) :
      RelaySourceRoute F station true (relayToStations F)

private theorem relayEntry_draws_slot (F : Formula n) (k : Fin (columns F))
    (row : Fin (orderAt F (k.val + 1)).length) (east : Bool) :
    let relay := relayId F k (orderAt F (k.val + 1))[row.val]
    let out := routedGraph F
    let target := ((numbering F).encode
      (out.graph.dest (out.original (Base.vertex (.relay relay))) east)).val
    ∃ route : Route, IsOrthogonal route ∧ IsSimple route ∧
      route.head? = (gridVertexPositions F)[24 * F.length + 2 * relay.val]? ∧
      route.getLast? = (gridVertexPositions F)[target]? ∧
      RelaySourceRoute F relay false route := by
  by_cases adjoining : k.val + (if east then 0 else 1) < columns F
  · let j : Fin (columns F) := ⟨k.val + (if east then 0 else 1), adjoining⟩
    obtain ⟨i, lane, align⟩ := columnLane_exists F j (row.cast (orderAt_length F (k.val + 1)))
    change columnLane F j i.val + lane.val = row.val at align
    obtain ⟨port, tag, orthogonal, simple, trace, _, _, start, finish, _, dest⟩ :=
      relayArm_draws_arc F j k east false rfl i lane
    simp only [Bool.false_eq_true, ite_false, Bool.bne_false, Bool.toNat_false, Nat.add_zero]
      at orthogonal simple trace start finish
    have target := dest rfl
    simp only [align] at target
    exact ⟨_, orthogonal, simple, by simpa [align] using start.symm,
      by simpa [align, target] using finish.symm,
      .columnArm j k east rfl i lane port
        ⟨by simpa only [align] using tag,
          tag.trans (columnLaneTag_relay F j k east rfl i lane).symm⟩ trace⟩
  · cases east
    · have last : k.val + 1 = columns F := by
        simp only [Bool.false_eq_true, ite_false] at adjoining
        have := k.isLt
        omega
      have final : k = lastCol F := Fin.ext (Nat.succ.inj (last.trans (lastCol_succ F).symm))
      subst k
      let lane := row.cast (congrArg List.length (orderAt_lastCol F))
      have read : (orderAt F ((lastCol F).val + 1))[row.val] = (grouped F)[lane.val] :=
        List.getElem_of_eq (orderAt_lastCol F) row.isLt
      obtain ⟨orthogonal, simple, _, _, _, start, finish, dest⟩ :=
        fanRelayLinkRoute_draws_arc F lane false
      dsimp only at start finish dest ⊢
      rw [read, dest rfl]
      exact ⟨_, orthogonal, simple, by simpa using start.symm, by simpa using finish.symm,
        .fan lane rfl⟩
    · exact (adjoining (by simpa only [ite_true, Nat.add_zero] using k.isLt)).elim

/-- Every relay's basic exit arc has a simple orthogonal route along its host-cycle
bridge, turn, or transfer to the first signed station. -/
theorem relayExit_draws_arc (F : Formula n) (station : Fin (relayNames F).length) :
    let u := 24 * F.length + 2 * station.val + 1
    ∃ route : Route, (u, u + 1) ∈ (directedGraph F).edges ∧
      IsOrthogonal route ∧ IsSimple route ∧
      (gridVertexPositions F)[u]? = route.head? ∧
      (gridVertexPositions F)[u + 1]? = route.getLast? ∧
      RelaySourceRoute F station true route := by
  let lanes := 3 * F.length
  have count : (relayNames F).length = columns F * lanes := relay_count F
  have bound : station.val < columns F * lanes := count ▸ station.isLt
  have pos : 0 < lanes := Nat.pos_of_ne_zero fun h => by simp [h] at bound
  let j : Fin (columns F) := ⟨station.val / lanes, (Nat.div_lt_iff_lt_mul pos).mpr bound⟩
  let row := station.val % lanes
  have rowLt : row < lanes := Nat.mod_lt _ pos
  have split : j.val * lanes + row = station.val := by
    simpa only [Nat.add_comm, Nat.mul_comm, j, row] using Nat.mod_add_div station.val lanes
  by_cases inner : row + 1 < lanes
  · let lane := if j.val % 2 = 0 then lanes - 2 - row else row
    have near : lane + 1 < lanes := by
      dsimp only [lane]
      split <;> omega
    have rankEq : j.val * lanes + (if j.val % 2 = 0 then lanes - 1 - (lane + 1) else lane) =
        station.val := by
      dsimp only [lane]
      split <;> omega
    have draws := relayBridge_draws_arc F j lane near
    dsimp only [lanes] at draws rankEq ⊢
    rw [rankEq] at draws
    have ⟨ortho, simp⟩ := relayBridge_valid j.val lane
    have family := RelaySourceRoute.bridge (F := F) (station := station) j lane near rankEq.symm
    by_cases h : j.val % 2 = 0
    · rw [ite_eq_left h] at draws family
      exact ⟨_, draws.1, (isOrthogonal_reverse_iff _).mpr ortho, (isSimple_reverse_iff _).mpr simp,
        draws.2.1.trans List.head?_reverse.symm, draws.2.2.trans List.getLast?_reverse.symm, family⟩
    · rw [ite_eq_right h] at draws family
      exact ⟨_, draws.1, ortho, simp, draws.2.1, draws.2.2, family⟩
  · have finalLane : station.val + 1 = (j.val + 1) * lanes := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    by_cases next : j.val + 1 < columns F
    · have h := relayTurn_draws_arc F j next
      have label : 24 * F.length + 2 * ((j.val + 1) * lanes) =
          24 * F.length + 2 * station.val + 1 + 1 := by omega
      dsimp only [lanes] at h label ⊢
      rw [label, Nat.add_sub_cancel] at h
      have valid := relayTurn_valid j.val (3 * F.length) (j.val % 2 == 0)
      exact ⟨_, h.1, valid.1, valid.2, h.2.1, h.2.2, .turn j next finalLane⟩
    · have last : j.val + 1 = columns F := by
        have := j.isLt
        omega
      rw [last, ← count] at finalLane
      have h := relayToStations_draws_arc F (fun empty => by simp [lanes, empty] at pos)
      have label : 24 * F.length + 2 * (relayNames F).length =
          24 * F.length + 2 * station.val + 1 + 1 := by omega
      dsimp only at h ⊢
      simp only [relayToStationsSource, label, Nat.add_sub_cancel] at h
      have valid := relayToStations_valid F
      exact ⟨_, h.1, valid.1, valid.2, h.2.1, h.2.2, .toStations finalLane⟩

/-- Every arc leaving either numbered vertex of a relay has a simple directed orthogonal
route. The entry uses a column arm or final fan jog, and the exit follows the host cycle. -/
theorem relaySource_draws_arc (F : Formula n) (station : Fin (relayNames F).length) (exit : Bool)
    {y : ℕ}
    (edge : (24 * F.length + 2 * station.val + exit.toNat, y) ∈ (directedGraph F).edges) :
    ∃ route : Route, IsOrthogonal route ∧ IsSimple route ∧
      route.head? = (gridVertexPositions F)[24 * F.length + 2 * station.val + exit.toNat]? ∧
      route.getLast? = (gridVertexPositions F)[y]? ∧
      RelaySourceRoute F station exit route := by
  cases exit
  · simp only [Bool.toNat_false, Nat.add_zero] at edge ⊢
    obtain ⟨east, _, dest, _⟩ := mem_directedGraph_base_source_cases F
      (Base.vertex (n := n) (.relay station : Name F)) (y := y)
      (by
        dsimp only
        rwa [Numbering.encode_baseVertex])
    obtain ⟨j, lane, stationEq⟩ := relayId_exists_lane F station
    have draws := relayEntry_draws_slot F j lane east
    dsimp only at draws
    rwa [stationEq, dest] at draws
  · obtain ⟨route, _, orthogonal, simple, start, finish, family⟩ := relayExit_draws_arc F station
    have target := (mem_directedGraph_relayExit_iff F station).mp edge
    exact ⟨route, orthogonal, simple, start.symm, target.symm ▸ finish.symm, family⟩

/-- The layout routes out of a clause, indexed by the source vertex inside its cap. -/
inductive ClauseSourceRoute (F : Formula n) (c : Fin F.length) : Fin 24 → Route → Prop
  /-- An arc retained in the cap uses its listed route oriented from source to destination. -/
  | cap (u : Fin 24) (i : Fin ThreeOr.capGraph.edges.length)
      (source : ThreeOr.capGraph.edges[i.val].1 = u.val) :
      ClauseSourceRoute F c u
        (Graph.OrthogonalDrawing.sourceRoute ThreeOr.capGraph (placedClause c.val) i.val).reverse
  /-- An inter-clause bridge leaves the cap's exit and enters the next cap. -/
  | bridge (next : c.val + 1 < F.length) : ClauseSourceRoute F c 17 (clauseBridge c.val)
  /-- The last cap's exit takes the turn to the first relay column. -/
  | turn (last : c.val + 1 = F.length) : ClauseSourceRoute F c 17 (clauseTurn c.val)
  /-- A literal bypass follows its arm from the cap to its first-column tile's entry stub. -/
  | arm (literal : Fin 3) (j : Fin (columns F)) (first : j.val = 0)
      (i : Fin (column F j).length) (lane : Fin ((column F j)[i.val].before).length)
      (align : columnLane F j i.val + lane.val = 3 * c.val + literal.val)
      (port : Fin (columnPatch F j i).instruction.portCount)
      (tag : (columnPatch F j i).instruction.port port = (.literal c literal, false))
      (trace : let arm := clauseArm c.val literal false
        let stub := ((columnPatch F j i).entryArc port).route
        support (arm ++ stub.tail) = support arm ∪ support stub) :
      ClauseSourceRoute F c (ThreeOr.site literal)
        (clauseArm c.val literal false ++ ((columnPatch F j i).entryArc port).route.tail)

/-- Every arc leaving a clause vertex has a simple directed orthogonal route along its cap,
host connector, or bypass arm and tile entry. -/
theorem clauseSource_draws_arc (F : Formula n) (c : Fin F.length) (u : Fin 24) {y : ℕ}
    (edge : (24 * c.val + u.val, y) ∈ (directedGraph F).edges) :
    ∃ route : Route, IsOrthogonal route ∧ IsSimple route ∧
      route.head? = (gridVertexPositions F)[24 * c.val + u.val]? ∧
      route.getLast? = (gridVertexPositions F)[y]? ∧
      ClauseSourceRoute F c u route := by
  rcases mem_directedGraph_clause_source_cases F c u edge with
    ⟨v, arc, dest⟩ | ⟨rfl, rfl⟩ | ⟨literal, rfl, dest⟩
  · have mem : (u.val, v.val) ∈ ThreeOr.capGraph.edges :=
      ThreeOr.capGraph_edges.symm ▸
        List.mem_flatMap.mpr ⟨u, List.mem_finRange _, List.mem_map.mpr ⟨v, arc, rfl⟩⟩
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    have h := (clauseCapRoute_draws_arc F c ⟨i, hi⟩).2
    dsimp only at h
    rw [eq, ← dest] at h
    exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, .cap u ⟨i, hi⟩ (congrArg Prod.fst eq)⟩
  · by_cases next : c.val + 1 < F.length
    · have ⟨_, start, finish⟩ := clauseBridge_draws_arc F c next
      exact ⟨_, (clauseBridge_valid c.val).1, (clauseBridge_valid c.val).2, start.symm,
        finish.symm, .bridge next⟩
    · have last : c.val + 1 = F.length := by
        have := c.isLt
        omega
      have ⟨_, start, finish⟩ :=
        clauseTurn_draws_arc F (List.length_pos_iff.mp (Nat.zero_lt_of_lt c.isLt))
      rw [show F.length - 1 = c.val by omega] at start finish
      rw [last]
      exact ⟨_, (clauseTurn_valid _).1, (clauseTurn_valid _).2, start.symm, finish.symm, .turn last⟩
  · obtain ⟨j, i, lane, first, align⟩ := clauseLane_exists F c literal
    obtain ⟨port, tag, orthogonal, simple, trace, internal, _, start, finish, number⟩ :=
      clauseArm_draws_arc F j first i lane c literal align false
    have same : internal = y := (number rfl).symm.trans dest
    simp only [Bool.false_eq_true, ite_false] at orthogonal simple trace
    exact ⟨_, orthogonal, simple,
      by
        simpa only [Bool.toNat_false, Nat.add_zero, Bool.false_eq_true, ite_false] using start.symm,
      by simpa only [Bool.false_eq_true, ite_false, ← same] using finish.symm,
      .arm literal j first i lane align port tag trace⟩

/-! ### Whole-graph source classification -/

/-- The numbered label of an internal vertex follows the base and all preceding tiles. -/
abbrev tileVertexLabel (F : Formula n) (before : List (PlacedPatch (Name F))) (offset : ℕ) : ℕ :=
  (Numbering.baseNumbering F.length (relayNames F).length n).size +
    ((before.map PlacedPatch.instruction).map Numbering.added).sum + offset

/-- A concrete route in the layout, indexed by its source label in the numbered graph. -/
inductive GridSourceRoute (F : Formula n) : ℕ → Route → Prop
  /-- The route starts in a clause cap. -/
  | clause (c : Fin F.length) (u : Fin 24) {route : Route}
      (localRoute : ClauseSourceRoute F c u route) :
      GridSourceRoute F (24 * c.val + u.val) route
  /-- The route starts at a relay. -/
  | relay (station : Fin (relayNames F).length) (exit : Bool) {route : Route}
      (localRoute : RelaySourceRoute F station exit route) :
      GridSourceRoute F (24 * F.length + 2 * station.val + exit.toNat) route
  /-- The route starts at a signed station, including either sign of the spare pair. -/
  | station (v : Fin (n + 1)) (positive exit : Bool) {route : Route}
      (localRoute : SignedVariableSourceRoute F v positive exit route) :
      GridSourceRoute F (Numbering.branchNumber
        (Base.signedVariable (m := F.length) (r := (relayNames F).length) v positive) + exit.toNat)
        route
  /-- The route starts inside a column tile. -/
  | column (j : Fin (columns F)) (i : Fin (column F j).length)
      (before after : List (PlacedPatch (Name F)))
      (plan : placedPatches F = before ++ columnPatch F j i :: after)
      (u : Fin (Numbering.added (columnPatch F j i).instruction)) {route : Route}
      (localRoute : ColumnTileSourceRoute F j i u route) :
      GridSourceRoute F (tileVertexLabel F before u.val) route
  /-- The route starts inside a fan tile. -/
  | fan (lane : Fin (grouped F).length) (before after : List (PlacedPatch (Name F)))
      (plan : placedPatches F = before ++ fanPatch F lane :: after)
      (u : Fin (Numbering.added (fanPatch F lane).instruction)) {route : Route}
      (localRoute : FanTileSourceRoute F lane u route) :
      GridSourceRoute F (tileVertexLabel F before u.val) route
  /-- The route starts inside a complement tile. -/
  | complement (v : Fin (n + 1)) (before after : List (PlacedPatch (Name F)))
      (plan : placedPatches F = before ++ complementPatch F v :: after)
      (u : Fin (Numbering.added (complementPatch F v).instruction)) {route : Route}
      (localRoute : ComplementTileSourceRoute F v u route) :
      GridSourceRoute F (tileVertexLabel F before u.val) route

private theorem gridLabel_parity (k : ℕ) : (k % 2 == 1).toNat = k % 2 := by
  by_cases h : k % 2 = 1
  · simp [h]
  · have : k % 2 = 0 := by omega
    simp [this]

private theorem gridBaseSource_draws_arc (F : Formula n) {x y : ℕ}
    (bound : x < (Numbering.baseNumbering F.length (relayNames F).length n).size)
    (edge : (x, y) ∈ (directedGraph F).edges) :
    ∃ route : Route, IsOrthogonal route ∧ IsSimple route ∧
      route.head? = (gridVertexPositions F)[x]? ∧ route.getLast? = (gridVertexPositions F)[y]? ∧
      GridSourceRoute F x route := by
  by_cases clause : x < 24 * F.length
  · let c : Fin F.length := ⟨x / 24, by omega⟩
    let u : Fin 24 := ⟨x % 24, by omega⟩
    rw [show x = 24 * c.val + u.val by
      dsimp only [c, u]
      omega] at edge ⊢
    obtain ⟨route, o, s, h, t, k⟩ := clauseSource_draws_arc F c u edge
    exact ⟨route, o, s, h, t, .clause c u k⟩
  · by_cases relay : x < 24 * F.length + 2 * (relayNames F).length
    · let station : Fin (relayNames F).length := ⟨(x - 24 * F.length) / 2, by omega⟩
      let exit := (x - 24 * F.length) % 2 == 1
      have src : x = 24 * F.length + 2 * station.val + exit.toNat := by
        simp only [exit, gridLabel_parity, station]
        omega
      rw [src] at edge ⊢
      obtain ⟨route, o, s, h, t, k⟩ := relaySource_draws_arc F station exit edge
      exact ⟨route, o, s, h, t, .relay station exit k⟩
    · let k := x - (24 * F.length + 2 * (relayNames F).length)
      have hk : k < 4 * n + 4 := by
        rw [Numbering.base_size] at bound
        omega
      let v : Fin (n + 1) := ⟨k / 4, by omega⟩
      let positive := !(k / 2 % 2 == 1)
      let exit := k % 2 == 1
      have src : x = Numbering.branchNumber
          (Base.signedVariable (m := F.length) (r := (relayNames F).length) v positive) +
            exit.toNat := by
        rw [Numbering.branchNumber_signedVariable]
        simp only [positive, exit, Bool.not_not, gridLabel_parity, v, k]
        omega
      rw [src] at edge ⊢
      obtain ⟨route, o, s, h, t, k'⟩ := signedVariableSource_draws_arc F v positive exit edge
      exact ⟨route, o, s, h, t, .station v positive exit k'⟩

/-- Every listed directed arc of the Plesník output has a simple orthogonal route
with the prescribed grid endpoints and its concrete layout origin. -/
theorem gridSource_draws_arc (F : Formula n) {x y : ℕ}
    (edge : (x, y) ∈ (directedGraph F).edges) :
    ∃ route : Route, IsOrthogonal route ∧ IsSimple route ∧
      route.head? = (gridVertexPositions F)[x]? ∧ route.getLast? = (gridVertexPositions F)[y]? ∧
      GridSourceRoute F x route := by
  rcases directedGraph_source_label_cases F edge with ⟨_, rfl⟩ |
    ⟨before, op, after, offset, program, rfl⟩
  · exact gridBaseSource_draws_arc F (Fin.isLt _) edge
  · rw [← placedPatches_instructions] at program
    obtain ⟨pre, rest, plan, rfl, tail⟩ := List.map_eq_append_iff.mp program
    cases rest with
    | nil => cases tail
    | cons tile post =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj tail
      have mem : tile ∈ placedPatches F := plan ▸ List.mem_append_right _ List.mem_cons_self
      rcases placedPatches_cases F mem with ⟨j, i, rfl⟩ | ⟨lane, rfl⟩ | ⟨v, rfl⟩
      · obtain ⟨r, o, s, h, t, k⟩ := columnTileSource_draws_arc F j i pre post plan offset edge
        exact ⟨r, o, s, h, t, .column j i pre post plan offset k⟩
      · obtain ⟨r, o, s, h, t, k⟩ := fanTileSource_draws_arc F lane pre post plan offset edge
        exact ⟨r, o, s, h, t, .fan lane pre post plan offset k⟩
      · obtain ⟨r, o, s, h, t, k⟩ := complementTileSource_draws_arc F v pre post plan offset edge
        exact ⟨r, o, s, h, t, .complement v pre post plan offset k⟩

/-! ### Regression examples -/

-- The first clause exits to the second and the second exits to the first relay.
private example :
    let F : Formula 1 := [fun _ => (0, true), fun _ => (0, false)]
    (17, 24) ∈ (directedGraph F).edges ∧ (41, 48) ∈ (directedGraph F).edges := by
  intro F
  exact ⟨(clauseBridge_draws_arc F ⟨0, by decide⟩ (by decide)).1,
    (clauseTurn_draws_arc F (by decide)).1⟩

private def connectorFixture : Formula 1 := [fun _ => (0, true)]

-- The alternate arc appears once in the cap, while the bypass leaves through a relay tile.
private example :
    (0, 1) ∉ ThreeOr.capGraph.edges ∧ (0, 2) ∈ (directedGraph connectorFixture).edges ∧
      (directedGraph connectorFixture).edges.countP (· == (0, 2)) = 1 := by
  let c : Fin connectorFixture.length := ⟨0, by decide⟩
  have first : ThreeOr.capGraph.edges[0]? = some (0, 2) := by
    rw [ThreeOr.capGraph_edges]
    decide +kernel
  obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp first
  have draws := (clauseCapRoute_draws_arc connectorFixture c ⟨0, hi⟩).1
  dsimp only at draws
  rw [he] at draws
  refine ⟨by
      rw [ThreeOr.capGraph_edges]
      decide +kernel, draws,
    directedGraph_count_clause_cap_arc connectorFixture c (u := 0) (v := 2) (by decide +kernel)⟩

-- Repeated literals have distinct clause pins and each has both boundary arcs.
private example (literal : Fin 3) (exit : Bool) :
    let c : Fin connectorFixture.length := ⟨0, by decide⟩
    let pin := (ThreeOr.site literal).val + exit.toNat
    ∃ internal, (if exit then (internal, pin) else (pin, internal)) ∈
      (directedGraph connectorFixture).edges ∧
        (exit = false → ∃ route : Route, IsSimple route ∧
          route.head? = (gridVertexPositions connectorFixture)[pin]? ∧
          route.getLast? = (gridVertexPositions connectorFixture)[internal]? ∧
          ClauseSourceRoute connectorFixture c (ThreeOr.site literal) route) := by
  let c : Fin connectorFixture.length := ⟨0, by decide⟩
  obtain ⟨j, i, lane, first, align⟩ := clauseLane_exists connectorFixture c literal
  obtain ⟨_, _, _, _, _, internal, arc, _, _, _⟩ :=
    clauseArm_draws_arc connectorFixture j first i lane c literal align exit
  refine ⟨internal, by simpa [c] using arc, fun entry => ?_⟩
  subst exit
  obtain ⟨route, _, simple, head, last, family⟩ := clauseSource_draws_arc connectorFixture c
    (ThreeOr.site literal) (y := internal)
    (by simpa only [Bool.toNat_false, Nat.add_zero, Bool.false_eq_true, ite_false] using arc)
  exact ⟨route, simple, by simpa [c] using head, last, family⟩

private def firstGapColumn (east : Bool) : Fin (columns connectorFixture) :=
  ⟨if east then 0 else 1, by
    rw [columns_eq]
    cases east <;> decide⟩

-- Both tiles adjoining the bottom relay in the first gap use its labels 28 and 29.
private def firstGapRouted (east exit : Bool) : Prop :=
    let j := firstGapColumn east
    ∃ i : Fin (column connectorFixture j).length,
      let tile := columnPatch connectorFixture j i
      ∃ (port : Fin tile.instruction.portCount)
          (before after : List (PlacedPatch (Name connectorFixture))),
        placedPatches connectorFixture = before ++ tile :: after ∧
        let offset := if exit then tile.instruction.exitOffset port
          else tile.instruction.entryOffset port
        let internal := 74 + ((before.map PlacedPatch.instruction).map Numbering.added).sum +
          offset.val
        let arm := relayArm 0 0 (!exit) !east
        let route := if exit then (tile.exitArc port).route ++ arm.tail
          else arm.reverse ++ (tile.entryArc port).route.tail
        (if exit then (internal, 29) else (28, internal)) ∈ (directedGraph connectorFixture).edges ∧
        (gridVertexPositions connectorFixture)[if exit then internal else 28]? = route.head? ∧
        (gridVertexPositions connectorFixture)[if exit then 29 else internal]? = route.getLast? ∧
        (exit = true → realPoint (relayPoint 0 0 false) ∈
          support (relayTurn 0 3 true) ∩ support route) ∧
        (exit = true → ∃ r : Route, IsOrthogonal r ∧ IsSimple r ∧
          r.head? = (gridVertexPositions connectorFixture)[internal]? ∧
          r.getLast? = (gridVertexPositions connectorFixture)[29]? ∧
          ColumnTileSourceRoute connectorFixture j i (tile.instruction.exitOffset port) r)

private example (east exit : Bool) : firstGapRouted east exit := by
  unfold firstGapRouted
  intro j
  let k : Fin (columns connectorFixture) := ⟨0, by
    rw [columns_eq]
    omega⟩
  have adjacent : j.val = k.val + (if east then 0 else 1) := by cases east <;> rfl
  obtain ⟨i, lane, align⟩ := columnLane_exists connectorFixture j ⟨0, by decide⟩
  let row : Fin (orderAt connectorFixture (k.val + 1)).length := ⟨
    columnLane connectorFixture j i.val + lane.val,
    (orderAt_length connectorFixture _).symm ▸ columnLane_lt connectorFixture j i lane⟩
  have rankTwo :
      (relayId connectorFixture k (orderAt connectorFixture (k.val + 1))[row.val]).val = 2 := by
    rw [relayId_atLane]
    simpa [k, row, connectorFixture] using congrArg (2 - ·) align
  obtain ⟨port, _, _, _, _, internal, arc, start, finish, ⟨before, after, plan, number⟩, _⟩ :=
    relayArm_draws_arc connectorFixture j k east exit adjacent i lane
  refine ⟨i, port, before, after, plan, ?_⟩
  have base : (Numbering.baseNumbering connectorFixture.length
      (relayNames connectorFixture).length 1).size = 74 := by
    simp [Numbering.base_size, relay_count, columns_eq, connectorFixture]
  dsimp only
  rw [base] at number
  rw [number, rankTwo] at arc start finish
  have rowSum : columnLane connectorFixture j i.val + lane.val = 0 := align
  simp only [rowSum] at start finish
  cases exit
  · exact ⟨arc, by simpa [k, connectorFixture] using start,
      by simpa [k, connectorFixture] using finish, fun h => by contradiction,
      fun h => by contradiction⟩
  · let u := (columnPatch connectorFixture j i).instruction.exitOffset port
    have covered := columnTileSource_draws_arc connectorFixture j i before after plan u (y := 29)
      (by
        dsimp only
        rw [base]
        simpa [u, connectorFixture] using arc)
    dsimp only at covered
    rw [base] at covered
    refine ⟨arc, by simpa [k, connectorFixture] using start,
      by simpa [k, connectorFixture] using finish, fun _ => ?_, fun _ => covered⟩
    have atExit : (((columnPatch connectorFixture j i).exitArc port).route ++
        (relayArm 0 0 false !east).tail).getLast? = some (relayPoint 0 0 false) := by
      simp [relayArm, List.getLast?_append]
    exact ⟨Or.inl ⟨_, List.mem_of_head? (relayTurn_endpoints 0 3 true).1, rfl⟩,
      Or.inl ⟨_, List.mem_of_getLast? atExit, rfl⟩⟩

-- A downward bridge runs from last to first, and an upward bridge from first to last.
private example :
    (27, 28) ∈ (directedGraph connectorFixture).edges ∧
      (gridVertexPositions connectorFixture)[27]? = (relayBridge 0 0).getLast? ∧
      (gridVertexPositions connectorFixture)[28]? = (relayBridge 0 0).head? ∧
    (31, 32) ∈ (directedGraph connectorFixture).edges ∧
      (gridVertexPositions connectorFixture)[31]? = (relayBridge 1 0).head? ∧
      (gridVertexPositions connectorFixture)[32]? = (relayBridge 1 0).getLast? := by
  have down := relayBridge_draws_arc connectorFixture
    ⟨0, (columns_eq connectorFixture).symm ▸ by decide⟩ 0 (by decide)
  have up := relayBridge_draws_arc connectorFixture
    ⟨1, (columns_eq connectorFixture).symm ▸ by decide⟩ 0 (by decide)
  exact ⟨down.1, down.2.1, down.2.2, up.1, up.2.1, up.2.2⟩

-- The first turn joins bottom ports and the second joins top ports.
private example :
    (29, 30) ∈ (directedGraph connectorFixture).edges ∧
      (gridVertexPositions connectorFixture)[29]? = (relayTurn 0 3 true).head? ∧
      (gridVertexPositions connectorFixture)[30]? = (relayTurn 0 3 true).getLast? ∧
    (35, 36) ∈ (directedGraph connectorFixture).edges ∧
      (gridVertexPositions connectorFixture)[35]? = (relayTurn 1 3 false).head? ∧
      (gridVertexPositions connectorFixture)[36]? = (relayTurn 1 3 false).getLast? := by
  have hc : columns connectorFixture = 7 := columns_eq connectorFixture
  have lower := relayTurn_draws_arc connectorFixture
    ⟨0, hc.symm ▸ by decide⟩ (hc.symm ▸ (by decide : 0 + 1 < 7))
  have upper := relayTurn_draws_arc connectorFixture
    ⟨1, hc.symm ▸ by decide⟩ (hc.symm ▸ (by decide : 1 + 1 < 7))
  exact ⟨lower.1, lower.2.1, lower.2.2, upper.1, upper.2.1, upper.2.2⟩

-- The last relay exits along the transfer from label 65 to label 66.
private example :
    (65, 66) ∈ (directedGraph connectorFixture).edges ∧
      ∃ route : Route, route = relayToStations connectorFixture ∧
        route.head? = (gridVertexPositions connectorFixture)[65]? ∧
        route.getLast? = (gridVertexPositions connectorFixture)[66]? := by
  have count : (relayNames connectorFixture).length = 21 := by
    rw [relay_count, columns_eq]
    decide
  have columnsCount : columns connectorFixture = 7 := by
    rw [columns_eq]
    decide
  have transfer : (65, 66) ∈ (directedGraph connectorFixture).edges := by
    simpa [relayToStationsSource, relay_count, columns_eq, connectorFixture] using
      (relayToStations_draws_arc connectorFixture (by decide)).1
  obtain ⟨route, _, _, first, last, family⟩ := relaySource_draws_arc connectorFixture
    ⟨20, count.symm ▸ by decide⟩ true (y := 66) transfer
  refine ⟨transfer, route, ?_, first, last⟩
  cases family with
  | bridge j lane near source =>
    have : j.val < 7 := columnsCount ▸ j.isLt
    change lane + 1 < 3 at near
    change 20 = j.val * 3 + (if j.val % 2 = 0 then 3 - 1 - (lane + 1) else lane) at source
    split at source <;> omega
  | turn j next source =>
    have : j.val + 1 < 7 := columnsCount ▸ next
    change 21 = (j.val + 1) * 3 at source
    omega
  | toStations => rfl

-- Whole-graph coverage admits the empty formula's final spare exit back to label zero.
private example :
    let F : Formula 0 := []
    ∃ route : Route, GridSourceRoute F 3 route ∧
      route.head? = (gridVertexPositions F)[3]? ∧ route.getLast? = (gridVertexPositions F)[0]? := by
  intro F
  have edge : (3, 0) ∈ (directedGraph F).edges := by
    simpa [F, hostReturnSource, relay_count] using (hostReturn_draws_arc F).1
  obtain ⟨route, _, _, start, finish, kind⟩ := gridSource_draws_arc F edge
  exact ⟨route, kind, start, finish⟩

end Cslib.Complexity.Plesnik.Layout
