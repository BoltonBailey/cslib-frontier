/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.PatchPorts
public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Routes
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridArcs
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.RoutedPorts
import CslibFrontier.Foundations.Data.List.Range
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.List.GetD

/-!
# Routes joining the Plesník tiles

Orient a tile's entry and exit arcs according to the directed patch template.
On the variable fan, join consecutive tiles sharing a slot using the rail segment
between their boundary terminals. Distinct such links have disjoint supports, including
when one tile supplies an exit for one link and an entry for the other.
The first and last tiles also join to the source and exit of the signed variable station.
Each complement tile serves the basic slots of its two stations, while an empty station
uses its original alternate slot on the rail. The signed-station coverage combines these
with the first fan link and the host-cycle exit, retaining the selected layout route.
Complement tile arcs retain their internal template route or return to the matching sign.
Fan tiles similarly retain each internal route, relay jog, link to the next tile, and
final connector to the signed station.
Clause and relay arms join column tile arcs at their matching numbered wall terminals.
Distinct wall points permit contact only at a shared endpoint. A shared wall point fixes
the tile stub, arm and orientation of the joined route.
Every arc leaving an internal vertex of a column tile follows its template or its
numbered port exit and wall arm. The fan jogs attach the final relays to the boundary
arcs of the fan tiles. The relay arms and fan jogs identify the installed destinations
of the entry slots. Each relay arc retains its selected arm, jog, or host-cycle route.
Each clause arc retains its cap support, bypass arm, bridge, or turn to the relays.
The host-cycle connectors trace numbered basic exit arcs between clauses, relay
columns and variable stations, and back to the first station.
Every numbered arc has a route with its grid endpoints and a layout case for its source.
Two distinct tile arcs can meet only at a common endpoint of the same placed tile.
The bridges and turns in the relay array are disjoint from tile arcs. They meet joined
column arms only at the arms' outer endpoints. Variable connectors can meet internal
tile arcs only at a shared internal endpoint.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal SlotGraph
open Graph.OrthogonalDrawing (SharedRouteEndpoint)

variable {V : Type} {n : ℕ}

/-- A directed route of a placed tile, with the support of one of its listed edge routes. -/
structure PlacedPatch.Arc (tile : PlacedPatch V) (u v : ℕ) where
  /-- The route oriented from the first endpoint to the second. -/
  route : Route
  /-- The starting point is the tile's position of the source label. -/
  start : route.head? = some (Graph.drawingPosition (patchTemplateGraph tile.instruction)
    tile.drawing u)
  /-- The ending point is the tile's position of the destination label. -/
  finish : route.getLast? = some (Graph.drawingPosition (patchTemplateGraph tile.instruction)
    tile.drawing v)
  /-- The oriented route has nondegenerate orthogonal segments. -/
  orthogonal : IsOrthogonal route
  /-- The oriented route is simple. -/
  simple : IsSimple route
  /-- An occurrence of this ordered edge has exactly this continuous route support. -/
  listedSupport : ∃ i : Fin (patchTemplateGraph tile.instruction).edges.length,
    (patchTemplateGraph tile.instruction).edges[i.val] = (u, v) ∧
      support route = support (tile.drawing.routes.getD i.val [])

private def PlacedPatch.orient (tile : PlacedPatch V) (e : ℕ × ℕ)
    (mem : e ∈ (patchTemplateGraph tile.instruction).edges) : tile.Arc e.1 e.2 := by
  let G := patchTemplateGraph tile.instruction
  let d := tile.drawing
  let i : Fin G.edges.length := ⟨G.edges.idxOf e, List.idxOf_lt_length_of_mem mem⟩
  have index : G.edges[i.val] = e := List.getElem_idxOf i.isLt
  obtain ⟨⟨orthogonal, simple⟩, ⟨start, finish⟩, trace⟩ :=
    Graph.OrthogonalDrawing.sourceRoute_reverse_spec tile.planar i.isLt
  rw [index] at start finish
  exact ⟨_, start, finish, orthogonal, simple, i, index, trace⟩

/-- A placed arc has the continuous support of a route listed in its tile drawing. -/
theorem PlacedPatch.Arc.supporting_route {tile : PlacedPatch V} {u v : ℕ}
    (arc : tile.Arc u v) :
    ∃ r ∈ tile.drawing.routes, support arc.route = support r := by
  obtain ⟨i, _, hs⟩ := arc.listedSupport
  have hi : i.val < tile.drawing.routes.length := tile.planar.edgeCount.symm ▸ i.isLt
  refine ⟨_, ?_, hs⟩
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-- The oriented arc from a port's boundary source to its internal entry. -/
def PlacedPatch.entryArc (tile : PlacedPatch V) (i : Fin tile.instruction.portCount) :
    tile.Arc (2 * i.val)
      (patchTerminalCount tile.instruction + (tile.instruction.entryOffset i).val) :=
  tile.orient _ (patchTemplate_port_edges _ i).1

/-- The oriented arc from a port's internal exit to its boundary target. -/
def PlacedPatch.exitArc (tile : PlacedPatch V) (i : Fin tile.instruction.portCount) :
    tile.Arc (patchTerminalCount tile.instruction + (tile.instruction.exitOffset i).val)
      (2 * i.val + 1) :=
  tile.orient _ (patchTemplate_port_edges _ i).2

/-- A template vertex on a placed arc is one of its two oriented endpoints. -/
theorem PlacedPatch.Arc.incident_of_vertex_mem_support
    {tile : PlacedPatch V} {u v w : ℕ} (arc : tile.Arc u v)
    (hw : w ∈ (patchTemplateGraph tile.instruction).vertices)
    (h : realPoint (Graph.drawingPosition (patchTemplateGraph tile.instruction) tile.drawing w) ∈
      support arc.route) : w = u ∨ w = v := by
  obtain ⟨i, edge, support_eq⟩ := arc.listedSupport
  have ends := tile.planar.avoidsVertices i.val i.isLt w hw (support_eq ▸ h)
  rwa [edge] at ends

/-- A supported template vertex gives both the incident label and the oriented endpoint. -/
theorem PlacedPatch.Arc.contact_at_vertex {tile : PlacedPatch V} {u v w : ℕ}
    (arc : tile.Arc u v) (hw : w ∈ (patchTemplateGraph tile.instruction).vertices) {q : Point}
    (pos : (patchTemplateGraph tile.instruction).drawingPosition tile.drawing w = q)
    (hit : realPoint q ∈ support arc.route) :
    (w = u ∨ w = v) ∧ (arc.route.head? = some q ∨ arc.route.getLast? = some q) := by
  have incident := arc.incident_of_vertex_mem_support hw (pos.symm ▸ hit)
  refine ⟨incident, ?_⟩
  rcases incident with rfl | rfl
  · exact Or.inl (arc.start.trans (congrArg some pos))
  · exact Or.inr (arc.finish.trans (congrArg some pos))

/-- A common disjointness bound for the listed local routes applies to their oriented arcs. -/
theorem PlacedPatch.Arc.disjoint_of_supporting_routes {tile : PlacedPatch V} {u v : ℕ}
    (arc : tile.Arc u v) {S : Set (ℝ × ℝ)}
    (apart : ∀ s ∈ tile.drawing.routes, Disjoint S (support s)) :
    Disjoint S (support arc.route) := by
  obtain ⟨s, hs, trace⟩ := arc.supporting_route
  rw [trace]
  exact apart s hs

private theorem patchTerminal_lt {op : Patch V} (port : Fin op.portCount) (exit : Bool) :
    2 * port.val + exit.toNat < patchTerminalCount op := by
  have hport := port.isLt
  have bit : exit.toNat ≤ 1 := by cases exit <;> decide
  rw [patchTerminalCount]
  omega

private theorem PlacedPatch.Arc.incident_of_terminal {tile : PlacedPatch V} {u v : ℕ}
    (arc : tile.Arc u v) (port : Fin tile.instruction.portCount) (exit : Bool)
    {q : Point}
    (pos : (patchTemplateGraph tile.instruction).drawingPosition tile.drawing
      (2 * port.val + exit.toNat) = q) (hit : realPoint q ∈ support arc.route) :
    2 * port.val + exit.toNat = u ∨ 2 * port.val + exit.toNat = v := by
  apply arc.incident_of_vertex_mem_support _ (pos.symm ▸ hit)
  rw [patchTemplateGraph_vertices, List.mem_range]
  exact (patchTerminal_lt port exit).trans_le (Nat.le_add_right _ _)

private theorem terminal_not_incident_internal {op : Patch V} (port : Fin op.portCount)
    (exit : Bool) (u v : ℕ)
    (incident : 2 * port.val + exit.toNat = patchTerminalCount op + u ∨
      2 * port.val + exit.toNat = patchTerminalCount op + v) : False := by
  have bound := patchTerminal_lt port exit
  omega

private theorem PlacedPatch.Arc.avoids {tile : PlacedPatch V} {u v w : ℕ}
    (arc : tile.Arc u v) (hw : w ∈ (patchTemplateGraph tile.instruction).vertices)
    (hu : w ≠ u) (hv : w ≠ v) :
    realPoint (Graph.drawingPosition (patchTemplateGraph tile.instruction) tile.drawing w) ∉
      support arc.route := fun h => (arc.incident_of_vertex_mem_support hw h).elim hu hv

private theorem PlacedPatch.Arc.avoids_terminal {tile : PlacedPatch V} {u v w : ℕ}
    (arc : tile.Arc (patchTerminalCount tile.instruction + u)
      (patchTerminalCount tile.instruction + v))
    (terminal : w < patchTerminalCount tile.instruction) :
    realPoint ((patchTemplateGraph tile.instruction).drawingPosition tile.drawing w) ∉
      support arc.route := by
  apply arc.avoids _ (by omega) (by omega)
  rw [patchTemplateGraph_vertices, List.mem_range]
  exact terminal.trans_le (Nat.le_add_right _ _)

private theorem PlacedPatch.Arc.contact_of_ne {tile : PlacedPatch V} {u v w z : ℕ}
    (r : tile.Arc u v) (s : tile.Arc w z) (ne : (u, v) ≠ (w, z)) {p : ℝ × ℝ}
    (hp : p ∈ support r.route) (hq : p ∈ support s.route) :
    ∃ k ∈ (patchTemplateGraph tile.instruction).vertices,
      (k = u ∨ k = v) ∧ (k = w ∨ k = z) ∧
        p = realPoint ((patchTemplateGraph tile.instruction).drawingPosition tile.drawing k) := by
  obtain ⟨i, ei, sri⟩ := r.listedSupport
  obtain ⟨j, ej, ssj⟩ := s.listedSupport
  have distinct : i.val ≠ j.val := by
    intro h
    have eq : i = j := Fin.ext h
    subst j
    exact ne (ei.symm.trans ej)
  rw [sri] at hp
  rw [ssj] at hq
  obtain ⟨k, hk, hr, hs, atK⟩ := tile.planar.contacts i.val i.isLt j.val j.isLt distinct p hp hq
  rw [ei] at hr
  rw [ej] at hs
  exact ⟨k, hk, hr, hs, atK⟩

private theorem PlacedPatch.Arc.disjoint_of_endpoints {tile : PlacedPatch V} {u v w z : ℕ}
    (r : tile.Arc u v) (s : tile.Arc w z)
    (apart : ∀ k, (k = u ∨ k = v) → (k = w ∨ k = z) → False) :
    Disjoint (support r.route) (support s.route) := by
  have ne : (u, v) ≠ (w, z) := fun eq => apart u (Or.inl rfl) (Or.inl (congrArg Prod.fst eq))
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨k, _, hr, hs, _⟩ := r.contact_of_ne s ne hp hq
  exact apart k hr hs

/-- Distinct placed tile arcs can meet only at a common endpoint in the same tile.
The argument applies to internal arcs and to the terminal stubs of joined routes. -/
theorem placedPatches_arcs_contact (F : Formula n) {i j u v w z : ℕ}
    (hi : i < (placedPatches F).length) (hj : j < (placedPatches F).length)
    (r : (placedPatches F)[i].Arc u v) (s : (placedPatches F)[j].Arc w z)
    (ne : i ≠ j ∨ (u, v) ≠ (w, z)) {p : ℝ × ℝ}
    (hp : p ∈ support r.route) (hq : p ∈ support s.route) :
    i = j ∧ ∃ k ∈ (patchTemplateGraph (placedPatches F)[i].instruction).vertices,
      (k = u ∨ k = v) ∧ (k = w ∨ k = z) ∧
        p = realPoint ((patchTemplateGraph (placedPatches F)[i].instruction).drawingPosition
          (placedPatches F)[i].drawing k) := by
  by_cases eq : i = j
  · subst j
    exact ⟨rfl, r.contact_of_ne s (ne.resolve_left (fun h => h rfl)) hp hq⟩
  · obtain ⟨a, ha, traceA⟩ := r.supporting_route
    obtain ⟨b, hb, traceB⟩ := s.supporting_route
    exact (Set.disjoint_left.mp (placedPatches_routes_disjoint F hi hj eq ha hb)
      (traceA ▸ hp) (traceB ▸ hq)).elim

private theorem placedPatches_stub_contact_internal (F : Formula n)
    {a b : PlacedPatch (Name F)}
    (ha : a ∈ placedPatches F) (hb : b ∈ placedPatches F)
    {x y : ℕ} (stub : a.Arc x y) (exit : Bool)
    (boundary : (if exit then y else x) < patchTerminalCount a.instruction) {u v : ℕ}
    (r : b.Arc (patchTerminalCount b.instruction + u) (patchTerminalCount b.instruction + v))
    {p : ℝ × ℝ} (hp : p ∈ support stub.route) (hq : p ∈ support r.route) :
    ∃ q : Point, p = realPoint q ∧
      (if exit then stub.route.head? else stub.route.getLast?) = some q ∧
      (r.route.head? = some q ∨ r.route.getLast? = some q) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have apart : i ≠ j ∨ (x, y) ≠ (patchTerminalCount (placedPatches F)[j].instruction + u,
      patchTerminalCount (placedPatches F)[j].instruction + v) := by
    by_cases eq : i = j
    · subst j
      exact Or.inr fun pair => by
        obtain ⟨left, right⟩ := Prod.mk.inj pair
        cases exit <;> simp only [ite_true, Bool.false_eq_true, ite_false] at boundary <;> omega
    · exact Or.inl eq
  obtain ⟨rfl, k, _, atStub, atArc, point⟩ :=
    placedPatches_arcs_contact F hi hj stub r apart hp hq
  have internal : patchTerminalCount (placedPatches F)[i].instruction ≤ k :=
    atArc.elim (fun eq => by rw [eq]; omega) (fun eq => by rw [eq]; omega)
  refine ⟨_, point, ?_, ?_⟩
  · cases exit
    · simp only [Bool.false_eq_true, ite_false] at boundary ⊢
      rw [atStub.resolve_left (fun eq => by omega)]
      exact stub.finish
    · simp only [ite_true] at boundary ⊢
      rw [atStub.resolve_right (fun eq => by omega)]
      exact stub.start
  · refine atArc.imp ?_ ?_
    · intro eq
      rw [eq]
      exact r.start
    · intro eq
      rw [eq]
      exact r.finish

/-- Two stubs at different wall points can meet only at their internal endpoints. -/
private theorem placedPatches_stubs_contact (F : Formula n)
    {a b : PlacedPatch (Name F)}
    (ha : a ∈ placedPatches F) (hb : b ∈ placedPatches F)
    {wallR innerR wallS innerS : ℕ} (exitR exitS : Bool)
    (r : a.Arc (if exitR then innerR else wallR) (if exitR then wallR else innerR))
    (s : b.Arc (if exitS then innerS else wallS) (if exitS then wallS else innerS))
    (hwallR : wallR < patchTerminalCount a.instruction)
    (hwallS : wallS < patchTerminalCount b.instruction)
    (hinnerR : patchTerminalCount a.instruction ≤ innerR)
    (hinnerS : patchTerminalCount b.instruction ≤ innerS)
    (distinct : (patchTemplateGraph a.instruction).drawingPosition a.drawing wallR ≠
      (patchTemplateGraph b.instruction).drawingPosition b.drawing wallS)
    {p : ℝ × ℝ} (hp : p ∈ support r.route) (hq : p ∈ support s.route) :
    ∃ q : Point, p = realPoint q ∧
      (if exitR then r.route.head? else r.route.getLast?) = some q ∧
      (if exitS then s.route.head? else s.route.getLast?) = some q := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have apart : i ≠ j ∨
      (if exitR then innerR else wallR, if exitR then wallR else innerR) ≠
      (if exitS then innerS else wallS, if exitS then wallS else innerS) := by
    by_cases same : i = j
    · subst j
      refine Or.inr fun pair => ?_
      obtain ⟨first, last⟩ := Prod.mk.inj pair
      have wallEq : wallR = wallS := by
        cases exitR <;> cases exitS <;>
          simp only [Bool.false_eq_true, ite_false, ite_true] at first last <;> omega
      exact distinct (wallEq ▸ rfl)
    · exact Or.inl same
  obtain ⟨rfl, k, _, incidenceR, incidenceS, point⟩ :=
    placedPatches_arcs_contact F hi hj r s apart hp hq
  let terminals := patchTerminalCount (placedPatches F)[i].instruction
  have beyond : terminals ≤ k := by
    by_contra! near
    have wall_label (wall inner : ℕ) (exit : Bool) (bound : terminals ≤ inner)
        (incident : k = (if exit then inner else wall) ∨ k = (if exit then wall else inner)) :
        k = wall := by
      cases exit <;> simp only [Bool.false_eq_true, ite_false, ite_true] at incident <;> omega
    exact distinct (by
      rw [← wall_label wallR innerR exitR hinnerR incidenceR,
        ← wall_label wallS innerS exitS hinnerS incidenceS])
  change patchTerminalCount (placedPatches F)[i].instruction ≤ k at beyond
  refine ⟨_, point, ?_, ?_⟩
  · cases exitR
    · simp only [Bool.false_eq_true, ite_false] at incidenceR ⊢
      rw [incidenceR.resolve_left (fun eq => by omega)]
      exact r.finish
    · simp only [ite_true] at incidenceR ⊢
      rw [incidenceR.resolve_right (fun eq => by omega)]
      exact r.start
  · cases exitS
    · simp only [Bool.false_eq_true, ite_false] at incidenceS ⊢
      rw [incidenceS.resolve_left (fun eq => by omega)]
      exact s.finish
    · simp only [ite_true] at incidenceS ⊢
      rw [incidenceS.resolve_right (fun eq => by omega)]
      exact s.start

private theorem extend_tile_port (tile : PlacedPatch V) (port : Fin tile.instruction.portCount)
    (exit : Bool) (arm : Route) (wall : Point) (armEnd : arm.getLast? = some wall)
    (regular : IsOrthogonal arm ∧ IsSimple arm)
    (terminal : (patchTemplateGraph tile.instruction).drawingPosition tile.drawing
      (2 * port.val + exit.toNat) = wall) :
    let stub := if exit then (tile.exitArc port).route else (tile.entryArc port).route
    let route := if exit then stub ++ arm.reverse.tail else arm ++ stub.tail
    IsOrthogonal route ∧ support route = support arm ∪ support stub ∧
      route.head? = (if exit then stub.head? else arm.head?) ∧
      route.getLast? = (if exit then arm.head? else stub.getLast?) ∧
      ((∀ {u v : ℕ} (arc : tile.Arc u v) (p : ℝ × ℝ),
        p ∈ support arm → p ∈ support arc.route → p = realPoint wall) → IsSimple route) := by
  cases exit
  · let arc := tile.entryArc port
    have start : arc.route.head? = some wall := arc.start.trans (congrArg some terminal)
    have nonempty : arm ≠ [] := List.ne_nil_of_mem (List.mem_of_getLast? armEnd)
    exact ⟨isOrthogonal_join armEnd start regular.1 arc.orthogonal, support_join armEnd start,
      List.head?_append_of_ne_nil _ nonempty, last_join armEnd start, fun contact =>
        isSimple_join armEnd start regular.2 arc.simple (contact arc)⟩
  · let arc := tile.exitArc port
    have finish : arc.route.getLast? = some wall := arc.finish.trans (congrArg some terminal)
    have start : arm.reverse.head? = some wall := List.head?_reverse.trans armEnd
    have nonempty : arc.route ≠ [] := List.ne_nil_of_mem (List.mem_of_getLast? finish)
    refine ⟨isOrthogonal_join finish start arc.orthogonal
      ((isOrthogonal_reverse_iff _).mpr regular.1), ?_, List.head?_append_of_ne_nil _ nonempty,
      (last_join finish start).trans List.getLast?_reverse, ?_⟩
    · change support (arc.route ++ arm.reverse.tail) = support arm ∪ support arc.route
      rw [support_join finish start, support_reverse, Set.union_comm]
    · intro contact
      exact isSimple_join finish start arc.simple ((isSimple_reverse_iff _).mpr regular.2)
        (fun p hp hq => contact arc p (support_reverse arm ▸ hq) hp)

/-- A relay arm meeting an oriented column arc meets the terminal on its side of
the gap, on the lane served by the arm. -/
theorem relayArm_columnArc_contact (F : Formula n) (k : Fin (columns F))
    (row : ℕ) (upper east : Bool) (j : Fin (columns F)) (i : Fin (column F j).length)
    {u v : ℕ} (arc : (columnPatch F j i).Arc u v) {p : ℝ × ℝ}
    (arm : p ∈ support (relayArm k.val row upper east)) (hit : p ∈ support arc.route) :
    let tile := columnPatch F j i
    let exit := (k.val % 2 == 0) != upper
    ∃ (lane : Fin ((column F j)[i.val].before).length) (port : Fin tile.instruction.portCount),
      columnLane F j i.val + lane.val = row ∧
      tile.instruction.port port = columnLaneTag F j i lane (!east) ∧
      (2 * port.val + exit.toNat = u ∨ 2 * port.val + exit.toNat = v) ∧
      (patchTemplateGraph tile.instruction).drawingPosition tile.drawing
        (2 * port.val + exit.toNat) = relayWall k.val row upper east ∧
      p = realPoint (relayWall k.val row upper east) := by
  let exit : Bool := (k.val % 2 == 0) != upper
  obtain ⟨s, listed, trace⟩ := arc.supporting_route
  obtain ⟨side, ⟨lane, align⟩, point⟩ :=
    relayArm_tile_contact F k.val row upper east j i listed (trace ▸ hit) arm
  have adjacent : j.val = k.val + (if !east then 0 else 1) := by
    cases east <;> exact side
  obtain ⟨port, tag, pos⟩ := columnPatch_relay_port F j k (!east) exit adjacent i lane
  have upper_eq : ((k.val % 2 == 0) != exit) = upper := by
    dsimp [exit]
    cases (k.val % 2 == 0) <;> cases upper <;> rfl
  dsimp only at pos
  rw [align, upper_eq, Bool.not_not] at pos
  have tag' := tag.trans (columnLaneTag_relay F j k (!east) adjacent i lane).symm
  exact ⟨lane, port, align, tag', arc.incident_of_terminal port exit pos (point ▸ hit), pos, point⟩

private theorem relayArm_join_tile (F : Formula n) (j k : Fin (columns F)) (east exit : Bool)
    (adjacent : j.val = k.val + (if east then 0 else 1))
    (i : Fin (column F j).length) (lane : Fin ((column F j)[i.val].before).length) :
    let tile := columnPatch F j i
    let row : Fin (orderAt F (k.val + 1)).length := ⟨columnLane F j i.val + lane.val, by
      rw [orderAt_length]
      exact columnLane_lt F j i lane⟩
    let relay := relayId F k (orderAt F (k.val + 1))[row.val]
    let upper := (k.val % 2 == 0) != exit
    let arm := relayArm k.val row.val upper !east
    ∃ port : Fin tile.instruction.portCount,
      tile.instruction.port port = (.relay relay, east) ∧
      let stub := if exit then (tile.exitArc port).route else (tile.entryArc port).route
      let route := if exit then stub ++ arm.tail else arm.reverse ++ stub.tail
      IsOrthogonal route ∧ IsSimple route ∧ support route = support arm ∪ support stub ∧
        route.head? = (if exit then stub.head? else arm.getLast?) ∧
        route.getLast? = (if exit then arm.getLast? else stub.getLast?) := by
  obtain ⟨port, tag, position⟩ := columnPatch_relay_port F j k east exit adjacent i lane
  let tile := columnPatch F j i
  let row := columnLane F j i.val + lane.val
  let upper := (k.val % 2 == 0) != exit
  let arm := relayArm k.val row upper !east
  let wall := relayWall k.val row upper !east
  have contact {u v : ℕ} (arc : tile.Arc u v) {p : ℝ × ℝ}
      (hp : p ∈ support arm.reverse) (hq : p ∈ support arc.route) : p = realPoint wall := by
    obtain ⟨_, _, _, _, _, _, point⟩ :=
      relayArm_columnArc_contact F k row upper (!east) j i arc (support_reverse arm ▸ hp) hq
    exact point
  have armRegular := relayArm_valid k.val row upper !east
  have ⟨orthogonal, supportEq, start, finish, simple⟩ :=
    extend_tile_port tile port exit arm.reverse wall rfl
      ⟨(isOrthogonal_reverse_iff _).mpr armRegular.1, (isSimple_reverse_iff _).mpr armRegular.2⟩
      position
  refine ⟨port, tag, ?_⟩
  have proof := And.intro orthogonal (And.intro (simple (fun arc _ hp hq => contact arc hp hq))
    (And.intro supportEq (And.intro start finish)))
  simpa only [List.reverse_reverse, support_reverse, List.head?_reverse] using proof

private theorem drawing_getElem?_eq_drawingPosition {G : Graph} {d : Graph.OrthogonalDrawing}
    (planar : G.IsPlanarOrthogonalDrawing d) {count : ℕ} (vertices : G.vertices = List.range count)
    {i : ℕ} (hi : i < count) :
    d.positions[i]? = some (Graph.drawingPosition G d i) := by
  have hlen := planar.vertexCount
  rw [vertices, List.length_range] at hlen
  have hp := hlen.symm ▸ hi
  rw [List.getElem?_eq_getElem hp, Graph.drawingPosition, vertices,
    List.idxOf_range_of_lt hi, List.getD_eq_getElem _ _ hp]

private theorem fanPatch_terminal_position (F : Formula n) (lane : Fin (grouped F).length)
    (label : Fin 4) :
    let positions := [(fanRoute F lane true).getLastD (0, 0),
      (fanRoute F lane false).getLastD (0, 0), fanRailPoint F lane false, fanRailPoint F lane true]
    Graph.drawingPosition ExclusiveOr.slabGraph (placedFanTile F lane) label.val =
      positions.getD label.val (0, 0) := by
  have bound : label.val < 12 := label.isLt.trans (by decide)
  have atLabel := drawing_getElem?_eq_drawingPosition (placedFanTile_planar F lane)
    ExclusiveOr.slabGraph_vertices bound
  have h := congrArg (fun ps : List Point => ps.getD label.val (0, 0))
    (placedFanTile_terminals F lane)
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt label.isLt,
    atLabel, Option.getD_some] using h

private theorem fanPatch_rail_position (F : Formula n) (lane : Fin (grouped F).length)
    (upper : Bool) :
    Graph.drawingPosition ExclusiveOr.slabGraph (placedFanTile F lane) (2 + upper.toNat) =
      fanRailPoint F lane upper := by
  cases upper
  · exact fanPatch_terminal_position F lane 2
  · exact fanPatch_terminal_position F lane 3

/-- The variable port of a fan tile, on the alternate slot of its signed station. -/
def fanVariablePort (F : Formula n) (a : Fin (grouped F).length) :
    Fin (fanPatch F a).instruction.portCount :=
  ⟨1, by change 1 < 2; decide⟩

/-- The tile arc entering from the lower terminal of the signed variable rail. -/
def fanVariableEntryArc (F : Formula n) (a : Fin (grouped F).length) :
    (fanPatch F a).Arc 2 11 :=
  (fanPatch F a).entryArc (fanVariablePort F a)

/-- The tile arc leaving through the upper terminal of the signed variable rail. -/
def fanVariableExitArc (F : Formula n) (a : Fin (grouped F).length) :
    (fanPatch F a).Arc 8 3 :=
  (fanPatch F a).exitArc (fanVariablePort F a)

private theorem fanExit_on_rail (F : Formula n) (a : Fin (grouped F).length) :
    (fanVariableExitArc F a).route.getLast? =
      some (fanRailPoint F a true) :=
  (fanVariableExitArc F a).finish.trans
    (congrArg some (fanPatch_rail_position F a true))

private theorem fanEntry_on_rail (F : Formula n) (a : Fin (grouped F).length) :
    (fanVariableEntryArc F a).route.head? =
      some (fanRailPoint F a false) :=
  (fanVariableEntryArc F a).start.trans
    (congrArg some (fanPatch_rail_position F a false))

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
  let x := fanVariableExitArc F a
  let y := fanVariableEntryArc F b
  let mid := fanRail F a b
  have hx : x.route.getLast? = some (fanRailPoint F a true) := fanExit_on_rail F a
  have hy : y.route.head? = some (fanRailPoint F b false) := fanEntry_on_rail F b
  have hm : mid.head? = some (fanRailPoint F a true) := rfl
  have endMid : (x.route ++ mid.tail).getLast? = some (fanRailPoint F b false) :=
    (last_join hx hm).trans rfl
  change support (x.route ++ mid.tail ++ y.route.tail) = _
  rw [support_join endMid hy, support_join hx hm]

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
  let mid := fanRail F a b
  let first := x.route ++ mid.tail
  have hab : a < b := by change a.val < b.val; omega
  have hx : x.route.getLast? = some (fanRailPoint F a true) := fanExit_on_rail F a
  have hy : y.route.head? = some (fanRailPoint F b false) := fanEntry_on_rail F b
  have hs : mid.head? = some (fanRailPoint F a true) := rfl
  have ht : mid.getLast? = some (fanRailPoint F b false) := rfl
  have hm := fanRail_valid F a b hab
  obtain ⟨xr, xrMem, xrSupport⟩ := x.supporting_route
  obtain ⟨yr, yrMem, yrSupport⟩ := y.supporting_route
  have leftContact (p : ℝ × ℝ) (hp : p ∈ support x.route) (hq : p ∈ support mid) :
      p = realPoint (fanRailPoint F a true) := by
    rw [xrSupport] at hp
    exact (fanRail_tile_contact F a b a adjacent xrMem hq hp).elim And.right
      (fun h => (hab.ne h.1).elim)
  have rightContact (p : ℝ × ℝ) (hp : p ∈ support first) (hq : p ∈ support y.route) :
      p = realPoint (fanRailPoint F b false) := by
    change p ∈ support (x.route ++ mid.tail) at hp
    rw [support_join hx hs, Set.mem_union, xrSupport] at hp
    rw [yrSupport] at hq
    rcases hp with hp | hp
    · exact (Set.disjoint_left.mp (placedFanTile_disjoint F a b hab xrMem yrMem) hp hq).elim
    · exact (fanRail_tile_contact F a b b adjacent yrMem hp hq).elim
        (fun h => (hab.ne h.1.symm).elim) And.right
  have hfirst : first.getLast? = some (fanRailPoint F b false) := (last_join hx hs).trans ht
  change (first ++ y.route.tail).head? = _ ∧ (first ++ y.route.tail).getLast? = _ ∧
    IsOrthogonal (first ++ y.route.tail) ∧ IsSimple (first ++ y.route.tail)
  refine ⟨?_, (last_join hfirst hy).trans y.finish,
    isOrthogonal_join hfirst hy (isOrthogonal_join hx hs x.orthogonal hm.1) y.orthogonal,
    isSimple_join hfirst hy (isSimple_join hx hs x.simple hm.2 leftContact) y.simple
      rightContact⟩
  simp only [first, List.head?_append, x.start, Option.some_or]
  rfl

private theorem fanArc_disjoint_of_lt (F : Formula n) {a b : Fin (grouped F).length}
    (hab : a < b) {u v w z : ℕ} (r : (fanPatch F a).Arc u v) (s : (fanPatch F b).Arc w z) :
    Disjoint (support r.route) (support s.route) := by
  obtain ⟨rr, hr, sr⟩ := r.supporting_route
  obtain ⟨rs, hs, ss⟩ := s.supporting_route
  rw [sr, ss]
  exact placedFanTile_disjoint F a b hab hr hs

private theorem fanArc_avoids_rail (F : Formula n) (lane : Fin (grouped F).length)
    (upper : Bool) {u v : ℕ} (arc : (fanPatch F lane).Arc u v)
    (hu : 2 + upper.toNat ≠ u) (hv : 2 + upper.toNat ≠ v) :
    realPoint (fanRailPoint F lane upper) ∉ support arc.route := by
  have vertex : 2 + upper.toNat ∈ (patchTemplateGraph (fanPatch F lane).instruction).vertices := by
    rw [patchTemplateGraph_vertices]
    change 2 + upper.toNat ∈ List.range 12
    cases upper <;> decide
  rw [← fanPatch_rail_position F lane upper]
  exact arc.avoids vertex hu hv

private theorem fanRail_disjoint_fanArc (F : Formula n) (a b c : Fin (grouped F).length)
    (adjacent : a.val + 1 = b.val) {u v : ℕ} (arc : (fanPatch F c).Arc u v)
    (avoidStart : c = a → 3 ≠ u ∧ 3 ≠ v) (avoidEnd : c = b → 2 ≠ u ∧ 2 ≠ v) :
    Disjoint (support (fanRail F a b)) (support arc.route) := by
  obtain ⟨r, hr, support_eq⟩ := arc.supporting_route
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
  · apply (fanVariableEntryArc F a).disjoint_of_endpoints (fanVariableExitArc F a)
    rintro _ (rfl | rfl) <;> decide

/-- Routes joining different consecutive fan lanes are disjoint. If two joins use
the same middle tile, they use its disjoint entry and exit arcs. -/
theorem fanTileLinkRoute_disjoint (F : Formula n) {a b c d : Fin (grouped F).length}
    (first : a.val + 1 = b.val) (second : c.val + 1 = d.val) (order : a < c) :
    Disjoint (support (fanTileLinkRoute F a b)) (support (fanTileLinkRoute F c d)) := by
  have hab : a < b := by change a.val < b.val; omega
  have hcd : c < d := by change c.val < d.val; omega
  have hbc : b ≤ c := by
    have h := order
    change a.val < c.val at h
    change b.val ≤ c.val
    omega
  have had := order.trans hcd
  have hbd := hbc.trans_lt hcd
  rw [fanTileLinkRoute_support, fanTileLinkRoute_support]
  simp only [Set.disjoint_union_left, Set.disjoint_union_right, and_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fanArc_disjoint_of_lt F order (fanVariableExitArc F a) (fanVariableExitArc F c)
  · exact fanRail_disjoint_fanArc F a b c first (fanVariableExitArc F c)
      (fun e => (order.ne e.symm).elim) (fun _ => by decide)
  · exact fanVariableEntryExit_disjoint F hbc
  · exact (fanRail_disjoint_fanArc F c d a second (fanVariableExitArc F a)
      (fun e => (order.ne e).elim) (fun e => (had.ne e).elim)).symm
  · exact fanRail_disjoint F hab hbc hcd
  · exact (fanRail_disjoint_fanArc F c d b second (fanVariableEntryArc F b)
      (fun _ => by decide) (fun e => (hbd.ne e).elim)).symm
  · exact fanArc_disjoint_of_lt F had (fanVariableExitArc F a) (fanVariableEntryArc F d)
  · exact fanRail_disjoint_fanArc F a b d first (fanVariableEntryArc F d)
      (fun e => (had.ne e.symm).elim) (fun e => (hbd.ne e.symm).elim)
  · exact fanArc_disjoint_of_lt F hbd (fanVariableEntryArc F b) (fanVariableEntryArc F d)

private theorem PlacedPatch.Arc.point_bounds {tile : PlacedPatch V} {u v w h : ℕ}
    (arc : tile.Arc u v) (fit : Graph.drawingFits tile.drawing w h)
    {p : Point} (hp : p ∈ arc.route) :
    0 ≤ p.1 ∧ p.1 ≤ (w : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ (h : ℤ) := by
  obtain ⟨r, hr, support_eq⟩ := arc.supporting_route
  have h : realPoint p ∈ support arc.route := Or.inl ⟨p, hp, rfl⟩
  rw [support_eq] at h
  have ⟨xlo, xhi, ylo, yhi⟩ := support_bounds_of_points (fit.2 r hr) h
  simp only [realPoint] at xlo xhi ylo yhi
  exact ⟨by exact_mod_cast xlo, by exact_mod_cast xhi,
    by exact_mod_cast ylo, by exact_mod_cast yhi⟩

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
  · exact x.point_bounds (placedFanTile_fits F a) hp
  · have hy : y.route.head? = some (fanRailPoint F b false) := fanEntry_on_rail F b
    exact y.point_bounds (placedFanTile_fits F b) (List.mem_of_mem_head? hy)
  · exact y.point_bounds (placedFanTile_fits F b) (List.mem_of_mem_tail hp)

private theorem gridVertexPositions_internal_at_index (F : Formula n) {i k : ℕ}
    (hi : i < (placedPatches F).length)
    (hk : k < Numbering.added (placedPatches F)[i].instruction) :
    let offset := (Numbering.baseNumbering F.length (relayNames F).length n).size +
      (((routedProgram F).take i).map Numbering.added).sum
    let tile := (placedPatches F)[i]
    (gridVertexPositions F)[offset + k]? =
      some ((patchTemplateGraph tile.instruction).drawingPosition tile.drawing
        (patchTerminalCount tile.instruction + k)) :=
  (gridVertexPositions_patch F hi hk).trans
    (drawing_getElem?_eq_drawingPosition (placedPatches F)[i].planar
      (patchTemplateGraph_vertices _) (Nat.add_lt_add_left hk _))

private theorem gridVertexPositions_patch_internal (F : Formula n)
    (before after : List (PlacedPatch (Name F))) (tile : PlacedPatch (Name F))
    (plan : placedPatches F = before ++ tile :: after)
    (offset : Fin (Numbering.added tile.instruction)) :
    let num := Numbering.baseNumbering F.length (relayNames F).length n
    let start := num.size + ((before.map PlacedPatch.instruction).map Numbering.added).sum
    (gridVertexPositions F)[start + offset.val]? =
      some ((patchTemplateGraph tile.instruction).drawingPosition tile.drawing
        (patchTerminalCount tile.instruction + offset.val)) := by
  have hlen : before.length < (placedPatches F).length := by
    rw [plan, List.length_append, List.length_cons]
    omega
  have item : (placedPatches F)[before.length] = tile := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem hlen, plan, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero]
  have pre : (routedProgram F).take before.length = before.map PlacedPatch.instruction := by
    have h := congrArg (List.map PlacedPatch.instruction) plan
    rw [placedPatches_instructions, List.map_append] at h
    rw [h, ← List.length_map (f := PlacedPatch.instruction) (as := before)]
    simp
  have h := gridVertexPositions_internal_at_index F hlen (k := offset.val)
    (by simpa only [item] using offset.isLt)
  simpa only [pre, item] using h

private theorem gridVertexPositions_added_lookup (F : Formula n)
    (before after : List (PlacedPatch (Name F))) (tile : PlacedPatch (Name F))
    (plan : placedPatches F = before ++ tile :: after)
    (offset : Fin (Numbering.added tile.instruction)) :
    ∃ v, (Numbering.baseNumbering F.length (relayNames F).length n).size ≤ v ∧
      (gridVertexPositions F)[v]? =
        some ((patchTemplateGraph tile.instruction).drawingPosition tile.drawing
          (patchTerminalCount tile.instruction + offset.val)) ∧
      v < (gridVertexPositions F).length := by
  have pos := gridVertexPositions_patch_internal F before after tile plan offset
  dsimp only at pos
  exact ⟨_, by omega, pos, (List.getElem?_eq_some_iff.mp pos).choose⟩

/-- The oriented template route for an internal arc starts and ends at the grid positions
of the two numbered internal vertices. -/
private theorem tileInternalRoute_endpoints (F : Formula n)
    (before after : List (PlacedPatch (Name F))) (tile : PlacedPatch (Name F))
    (plan : placedPatches F = before ++ tile :: after)
    (u v : Fin (Numbering.added tile.instruction))
    (edge : (patchTerminalCount tile.instruction + u.val,
      patchTerminalCount tile.instruction + v.val) ∈ (patchTemplateGraph tile.instruction).edges) :
    let offset := (Numbering.baseNumbering F.length (relayNames F).length n).size +
      ((before.map PlacedPatch.instruction).map Numbering.added).sum
    ∃ arc : tile.Arc (patchTerminalCount tile.instruction + u.val)
        (patchTerminalCount tile.instruction + v.val),
      arc.route.head? = (gridVertexPositions F)[offset + u.val]? ∧
      arc.route.getLast? = (gridVertexPositions F)[offset + v.val]? := by
  let arc := tile.orient _ edge
  exact ⟨arc,
    arc.start.trans (gridVertexPositions_patch_internal F before after tile plan u).symm,
    arc.finish.trans (gridVertexPositions_patch_internal F before after tile plan v).symm⟩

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

private theorem clauseArm_label_lt (literal : Fin 3) (upper : Bool) :
    (ThreeOr.site literal).val + upper.toNat < 24 := by
  have bound : ∀ i, (ThreeOr.site i).val < 23 := by decide
  have h := bound literal
  have bit : upper.toNat ≤ 1 := by cases upper <;> decide
  omega

private theorem placedClause_arm_position (c : ℕ) (literal : Fin 3) (exit : Bool) :
    ThreeOr.capGraph.drawingPosition (placedClause c) ((ThreeOr.site literal).val + exit.toNat) =
      (-1, (laneHeight (3 * c + literal.val) exit : ℤ)) := by
  let k := (ThreeOr.site literal).val + exit.toNat
  change ThreeOr.capGraph.drawingPosition (placedClause c) k = _
  have vertex : k ∈ ThreeOr.capGraph.vertices := by
    rw [ThreeOr.capGraph_vertices, List.mem_range]
    exact clauseArm_label_lt literal exit
  rw [placedClause, ThreeOr.capDrawing_planar.1.drawingPosition_translate _ vertex]
  have pin : ThreeOr.capGraph.drawingPosition ThreeOr.capDrawing k =
      ThreeOr.capPin literal exit := by
    cases exit
    · exact ThreeOr.capPin_position literal false
    · exact ThreeOr.capPin_position literal true
  rw [pin]
  cases exit <;>
    simp [ThreeOr.capPin, laneHeight, Prod.mk_add_mk] <;> omega

private theorem gridVertexPositions_clause_pin (F : Formula n) (c : Fin F.length)
    (literal : Fin 3) (exit : Bool) :
    let source := Numbering.branchNumber (m := F.length) (r := (relayNames F).length) (n := n)
      (.literal c literal)
    (gridVertexPositions F)[source + exit.toNat]? = (clauseArm c.val literal exit).head? := by
  let k := (ThreeOr.site literal).val + exit.toNat
  have hk : k < 24 := clauseArm_label_lt literal exit
  change (gridVertexPositions F)[24 * c.val + (ThreeOr.site literal).val + exit.toNat]? = _
  rw [Nat.add_assoc]
  refine (gridVertexPositions_clause F c ⟨k, hk⟩).trans ?_
  change (placedClause c.val).positions[k]? = _
  rw [drawing_getElem?_eq_drawingPosition (placedClause_planar c.val) ThreeOr.capGraph_vertices hk]
  rw [placedClause_arm_position]
  rfl

private theorem patch_port_avoids_of_unique {V : Type} [DecidableEq V]
    (before after : List (Patch V)) (op : Patch V) (port : Fin op.portCount)
    (once : ((before ++ op :: after).flatMap Patch.ports).count (op.port port) ≤ 1) :
    ∀ q ∈ before ++ after, op.port port ∉ q.ports := by
  have present : op.port port ∈ op.ports := List.getElem_mem port.isLt
  have positive : 0 < op.ports.count (op.port port) :=
    Nat.pos_of_ne_zero (fun h => (List.count_eq_zero.mp h) present)
  simp only [List.flatMap_append, List.flatMap_cons, List.count_append] at once
  have other : ((before ++ after).flatMap Patch.ports).count (op.port port) = 0 := by
    simp only [List.flatMap_append, List.count_append]
    omega
  intro q hq mem
  exact (List.count_eq_zero.mp other) (List.mem_flatMap.mpr ⟨q, hq, mem⟩)

private theorem draw_unique_port_arc (F : Formula n) (tile : PlacedPatch (Name F))
    (port : Fin tile.instruction.portCount) (exit : Bool) (route : Route)
    (installed : tile ∈ placedPatches F)
    (unique : ((routedProgram F).flatMap Patch.ports).count (tile.instruction.port port) ≤ 1)
    (dest : let op := tile.instruction
      let t := op.port port
      let num := Numbering.baseNumbering F.length (relayNames F).length n
      (num.encode ((Base.base F.length (relayNames F).length n).dest (Base.vertex t.1) t.2)).val =
        Numbering.branchNumber t.1 + 1)
    (head : let base := Numbering.branchNumber (tile.instruction.port port).1
      route.head? = if exit then (tile.exitArc port).route.head?
        else (gridVertexPositions F)[base]?)
    (last : let base := Numbering.branchNumber (tile.instruction.port port).1
      route.getLast? = if exit then (gridVertexPositions F)[base + 1]?
        else (tile.entryArc port).route.getLast?) :
    let pin := Numbering.branchNumber (tile.instruction.port port).1 + exit.toNat
    ∃ internal, (if exit then (internal, pin) else (pin, internal)) ∈ (directedGraph F).edges ∧
      (gridVertexPositions F)[if exit then internal else pin]? = route.head? ∧
      (gridVertexPositions F)[if exit then pin else internal]? = route.getLast? ∧
      (∃ before after, placedPatches F = before ++ tile :: after ∧
        internal = (Numbering.baseNumbering F.length (relayNames F).length n).size +
          ((before.map PlacedPatch.instruction).map Numbering.added).sum +
          (if exit then (tile.instruction.exitOffset port).val
            else (tile.instruction.entryOffset port).val)) ∧
      (exit = false →
        let out := routedGraph F
        let t := tile.instruction.port port
        ((numbering F).encode (out.graph.dest (out.original (Base.vertex t.1)) t.2)).val =
          internal) := by
  obtain ⟨before, after, plan⟩ := List.append_of_mem installed
  let op := tile.instruction
  have program := congrArg (List.map PlacedPatch.instruction) plan
  rw [placedPatches_instructions, List.map_append, List.map_cons] at program
  rw [program] at unique
  have avoid := patch_port_avoids_of_unique _ _ op port unique
  cases exit
  · have lastPort (q : Patch (Name F)) (hq : q ∈ after.map PlacedPatch.instruction) :=
      avoid q (List.mem_append_right _ hq)
    have edge := mem_directedGraph_base_to_tile_entry F _ _ op program port lastPort
    dsimp only at edge
    rw [Numbering.encode_baseVertex] at edge
    exact ⟨_, edge, head.symm,
      (gridVertexPositions_patch_internal F before after tile plan (op.entryOffset port)).trans
        (last.trans (tile.entryArc port).finish).symm, ⟨before, after, plan, rfl⟩,
      fun _ => numbered_base_port_dest F _ _ op program port lastPort⟩
  · have edge := mem_directedGraph_tile_exit_to_base F _ _ op program port
      (fun q hq => avoid q (List.mem_append_left _ hq))
    dsimp only at edge dest
    rw [dest] at edge
    exact ⟨_, edge,
      (gridVertexPositions_patch_internal F before after tile plan (op.exitOffset port)).trans
        (head.trans (tile.exitArc port).start).symm, last.symm,
      ⟨before, after, plan, rfl⟩, fun h => by contradiction⟩

/-- A clause arm meeting an oriented column arc meets the matching literal terminal.
The incident template label identifies which arc endpoints can participate. -/
theorem clauseArm_columnArc_contact (F : Formula n) (c : Fin F.length) (literal : Fin 3)
    (upper : Bool) (j : Fin (columns F)) (i : Fin (column F j).length) {u v : ℕ}
    (arc : (columnPatch F j i).Arc u v) {p : ℝ × ℝ}
    (arm : p ∈ support (clauseArm c.val literal upper)) (hit : p ∈ support arc.route) :
    let tile := columnPatch F j i
    ∃ port : Fin tile.instruction.portCount,
      tile.instruction.port port = (.literal c literal, false) ∧
      (2 * port.val + upper.toNat = u ∨ 2 * port.val + upper.toNat = v) ∧
      (patchTemplateGraph tile.instruction).drawingPosition tile.drawing
        (2 * port.val + upper.toNat) = (0, (laneHeight (3 * c.val + literal.val) upper : ℤ)) ∧
      p = realPoint (0, laneHeight (3 * c.val + literal.val) upper) := by
  obtain ⟨s, listed, trace⟩ := arc.supporting_route
  obtain ⟨first, ⟨lane, align⟩, point⟩ :=
    clauseArm_tile_contact F c literal upper j i listed (trace ▸ hit) arm
  obtain ⟨port, tag, pos⟩ := columnPatch_clause_port F j first i lane c literal align upper
  exact ⟨port, tag, arc.incident_of_terminal port upper pos (point ▸ hit), pos, point⟩

/-- An arm touching an oriented column arc touches a boundary vertex of the arc,
at the arm's wall endpoint. -/
private theorem ColumnArm.contact_columnArc {F : Formula n} (arm : ColumnArm F)
    (j : Fin (columns F)) (i : Fin (column F j).length) {u v : ℕ}
    (arc : (columnPatch F j i).Arc u v) {p : ℝ × ℝ}
    (hp : p ∈ support arm.route) (hq : p ∈ support arc.route) :
    let tile := columnPatch F j i
    ∃ k : Fin (patchTerminalCount tile.instruction),
      (k.val = u ∨ k.val = v) ∧
      (patchTemplateGraph tile.instruction).drawingPosition tile.drawing k.val = arm.wall ∧
      p = realPoint arm.wall := by
  cases arm with
  | clause c literal upper =>
    rw [ColumnArm.route_clause, support_reverse] at hp
    obtain ⟨port, _, contact, position, point⟩ :=
      clauseArm_columnArc_contact F c literal upper j i arc hp hq
    refine ⟨⟨2 * port.val + upper.toNat, patchTerminal_lt port upper⟩, contact, ?_, ?_⟩
    · simpa only [ColumnArm.wall] using position
    · simpa only [ColumnArm.wall] using point
  | relay gap lane upper east =>
    rw [ColumnArm.route_relay] at hp
    obtain ⟨_, port, _, _, contact, position, point⟩ :=
      relayArm_columnArc_contact F gap lane upper east j i arc hp hq
    let exit := (gap.val % 2 == 0) != upper
    refine ⟨⟨2 * port.val + exit.toNat, patchTerminal_lt port exit⟩, contact, ?_, ?_⟩
    · simpa only [ColumnArm.wall] using position
    · simpa only [ColumnArm.wall] using point

private theorem PlacedPatch.wall_mem_stub (tile : PlacedPatch V)
    (port : Fin tile.instruction.portCount) (exit : Bool) :
    realPoint ((patchTemplateGraph tile.instruction).drawingPosition tile.drawing
      (2 * port.val + exit.toNat)) ∈
      support (if exit then (tile.exitArc port).route else (tile.entryArc port).route) := by
  cases exit
  · refine Or.inl ⟨_, List.mem_of_mem_head? ?_, rfl⟩
    change _ ∈ (tile.entryArc port).route.head?
    rw [(tile.entryArc port).start]
    rfl
  · exact Or.inl ⟨_, List.mem_of_getLast? (tile.exitArc port).finish, rfl⟩

private theorem ColumnArm.columnStub_contact {F : Formula n} (arm : ColumnArm F)
    (j : Fin (columns F)) (i : Fin (column F j).length)
    (port : Fin (columnPatch F j i).instruction.portCount) (exit : Bool) {p : ℝ × ℝ}
    (hp : p ∈ support arm.route)
    (hq : p ∈ support (if exit then ((columnPatch F j i).exitArc port).route
      else ((columnPatch F j i).entryArc port).route)) :
    (patchTemplateGraph (columnPatch F j i).instruction).drawingPosition
      (columnPatch F j i).drawing (2 * port.val + exit.toNat) = arm.wall ∧
    p = realPoint arm.wall := by
  cases exit
  · obtain ⟨k, incident, atWall, point⟩ :=
      arm.contact_columnArc j i ((columnPatch F j i).entryArc port) hp hq
    have bound := k.isLt
    have label := incident.resolve_right (fun eq => by omega)
    exact ⟨by simpa only [Bool.toNat_false, Nat.add_zero, label] using atWall, point⟩
  · obtain ⟨k, incident, atWall, point⟩ :=
      arm.contact_columnArc j i ((columnPatch F j i).exitArc port) hp hq
    have bound := k.isLt
    have label := incident.resolve_left (fun eq => by omega)
    exact ⟨by simpa only [Bool.toNat_true, label] using atWall, point⟩

/-- A wall arm misses a column stub whose boundary vertex has a different wall position. -/
private theorem ColumnArm.disjoint_columnStub_of_wall_ne {F : Formula n} (arm : ColumnArm F)
    (j : Fin (columns F)) (i : Fin (column F j).length)
    (port : Fin (columnPatch F j i).instruction.portCount) (exit : Bool)
    (different : arm.wall ≠ (patchTemplateGraph (columnPatch F j i).instruction).drawingPosition
      (columnPatch F j i).drawing (2 * port.val + exit.toNat)) :
    Disjoint (support arm.route) (support (if exit then ((columnPatch F j i).exitArc port).route
      else ((columnPatch F j i).entryArc port).route)) :=
  Set.disjoint_left.mpr fun _ hp hq =>
    different (arm.columnStub_contact j i port exit hp hq).1.symm

/-- Two arms with distinct walls, each paired with a tile stub, can meet only within both
stubs or at the arms' shared outer endpoint if at least one arm matches its stub's wall. -/
theorem ColumnArm.joined_column_contact_cases {F : Formula n} (a b : ColumnArm F)
    (j k : Fin (columns F)) (i : Fin (column F j).length) (l : Fin (column F k).length)
    (pa : Fin (columnPatch F j i).instruction.portCount)
    (pb : Fin (columnPatch F k l).instruction.portCount) (exitA exitB : Bool)
    (aligned :
      (patchTemplateGraph (columnPatch F j i).instruction).drawingPosition
        (columnPatch F j i).drawing (2 * pa.val + exitA.toNat) = a.wall ∨
      (patchTemplateGraph (columnPatch F k l).instruction).drawingPosition
        (columnPatch F k l).drawing (2 * pb.val + exitB.toNat) = b.wall)
    (different : a.wall ≠ b.wall) {p : ℝ × ℝ}
    (hp : let tile := columnPatch F j i
      p ∈ support a.route ∪ support (if exitA then (tile.exitArc pa).route
        else (tile.entryArc pa).route))
    (hq : let tile := columnPatch F k l
      p ∈ support b.route ∪ support (if exitB then (tile.exitArc pb).route
        else (tile.entryArc pb).route)) :
    let tileA := columnPatch F j i
    let tileB := columnPatch F k l
    let stubA := if exitA then (tileA.exitArc pa).route else (tileA.entryArc pa).route
    let stubB := if exitB then (tileB.exitArc pb).route else (tileB.entryArc pb).route
    (p ∈ support stubA ∧ p ∈ support stubB) ∨ (p = realPoint a.outer ∧ a.outer = b.outer) := by
  rcases hp with ha | ha <;> rcases hq with hb | hb
  · exact Or.inr (a.contact_of_wall_ne b different ha hb)
  · rcases aligned with wallA | wallB
    · refine Or.inl ⟨?_, hb⟩
      rw [(a.columnStub_contact k l pb exitB ha hb).2, ← wallA]
      exact (columnPatch F j i).wall_mem_stub pa exitA
    · exact (Set.disjoint_left.mp
        (a.disjoint_columnStub_of_wall_ne k l pb exitB (wallB.symm ▸ different)) ha hb).elim
  · rcases aligned with wallA | wallB
    · exact (Set.disjoint_left.mp
        (b.disjoint_columnStub_of_wall_ne j i pa exitA (wallA.symm ▸ different.symm)) hb ha).elim
    · refine Or.inl ⟨ha, ?_⟩
      rw [(b.columnStub_contact j i pa exitA hb ha).2, ← wallB]
      exact (columnPatch F k l).wall_mem_stub pb exitB
  · exact Or.inl ⟨ha, hb⟩

/-- A column entry or exit specified by its tile port and its attached wall arm. -/
structure ColumnArmJoin (F : Formula n) where
  /-- The column holding the stub. -/
  col : Fin (columns F)
  /-- The tile in that column. -/
  piece : Fin (column F col).length
  /-- The slot's port on the tile. -/
  port : Fin (columnPatch F col piece).instruction.portCount
  /-- Whether the route leaves the tile. -/
  exit : Bool
  /-- The arm attached to the tile wall. -/
  arm : ColumnArm F
  /-- The numbered terminal is exactly the arm's wall endpoint. -/
  wall_eq : (patchTemplateGraph (columnPatch F col piece).instruction).drawingPosition
    (columnPatch F col piece).drawing (2 * port.val + exit.toNat) = arm.wall

/-- Column tiles are strictly west of the final relay line. -/
private theorem columnArc_support_west (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) {u v : ℕ} (arc : (columnPatch F j i).Arc u v)
    {p : ℝ × ℝ} (hp : p ∈ support arc.route) : p.1 < 282 * (F.length : ℝ) + 46 := by
  obtain ⟨r, listed, trace⟩ := arc.supporting_route
  have h := (placedTile_support_bounds F j i listed (trace ▸ hp)).1.2
  have bound := j.isLt.trans_le (columns_eq F).le
  have jle : j.val ≤ 6 * F.length := by omega
  cast_linarith only [h, jle]

namespace ColumnArmJoin

variable {F : Formula n}

/-- The column tile whose port serves the arm. -/
abbrev tile (a : ColumnArmJoin F) := columnPatch F a.col a.piece
private abbrev wallLabel (a : ColumnArmJoin F) := 2 * a.port.val + a.exit.toNat

private abbrev internalLabel (a : ColumnArmJoin F) :=
  patchTerminalCount a.tile.instruction +
    (if a.exit then (a.tile.instruction.exitOffset a.port).val
      else (a.tile.instruction.entryOffset a.port).val)

private def stub (a : ColumnArmJoin F) :
    a.tile.Arc (if a.exit then a.internalLabel else a.wallLabel)
      (if a.exit then a.wallLabel else a.internalLabel) :=
  match a with
  | ⟨j, l, port, false, _, _⟩ => (columnPatch F j l).entryArc port
  | ⟨j, l, port, true, _, _⟩ => (columnPatch F j l).exitArc port

private theorem stub_route (a : ColumnArmJoin F) :
    a.stub.route =
      if a.exit then (a.tile.exitArc a.port).route else (a.tile.entryArc a.port).route := by
  rcases a with ⟨j, l, port, exit, arm, wall⟩
  cases exit <;> rfl

/-- The oriented route formed by joining the tile stub to the arm. -/
def route (a : ColumnArmJoin F) : Route :=
  if a.exit then a.stub.route ++ a.arm.route.tail
  else a.arm.route.reverse ++ a.stub.route.tail

/-- Read the joined route in the explicit entry or exit form used by the layout. -/
theorem route_eq (a : ColumnArmJoin F) :
    a.route = if a.exit then (a.tile.exitArc a.port).route ++ a.arm.route.tail
      else a.arm.route.reverse ++ (a.tile.entryArc a.port).route.tail := by
  by_cases h : a.exit = true <;> simp [route, stub_route, h]

private theorem route_spec (a : ColumnArmJoin F) :
    support a.route = support a.arm.route ∪ support a.stub.route ∧
      (if a.exit then a.route.head? else a.route.getLast?) =
        (if a.exit then a.stub.route.head? else a.stub.route.getLast?) ∧
      (if a.exit then a.route.getLast? else a.route.head?) = some a.arm.outer := by
  obtain ⟨headArm, lastArm⟩ := a.arm.route_endpoints
  obtain ⟨ortho, simple⟩ := a.arm.route_valid
  obtain ⟨_, trace, start, finish, _⟩ := extend_tile_port a.tile a.port a.exit
    a.arm.route.reverse a.arm.wall (List.getLast?_reverse.trans headArm)
    ⟨(isOrthogonal_reverse_iff _).mpr ortho, (isSimple_reverse_iff _).mpr simple⟩ a.wall_eq
  by_cases h : a.exit = true
  · simp only [route, stub_route, h, ite_true, List.reverse_reverse, support_reverse,
      List.head?_reverse, lastArm] at trace start finish ⊢
    exact ⟨trace, start, finish⟩
  · simp only [route, stub_route, h, support_reverse,
      List.head?_reverse, lastArm] at trace start finish ⊢
    exact ⟨trace, finish, start⟩

private theorem wall_mem_stub (a : ColumnArmJoin F) :
    realPoint a.arm.wall ∈ support a.stub.route := by
  rw [stub_route, ← a.wall_eq]
  exact a.tile.wall_mem_stub a.port a.exit

private theorem eq_tile_of_stub_contact {tile other : PlacedPatch (Name F)}
    (mem : tile ∈ placedPatches F) (mem' : other ∈ placedPatches F) {u v x y : ℕ}
    (r : tile.Arc u v) (s : other.Arc x y) {p : ℝ × ℝ}
    (hp : p ∈ support r.route) (hq : p ∈ support s.route) : tile = other := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp mem'
  by_contra different
  have hij : i ≠ j := fun eq => different (by subst j; rfl)
  exact hij (placedPatches_arcs_contact F hi hj r s (Or.inl hij) hp hq).1

private theorem join_eq_of_terminal {tile other : PlacedPatch (Name F)}
    (tileEq : tile = other) {a b : ColumnArm F} (armEq : a = b)
    {port : Fin tile.instruction.portCount} {port' : Fin other.instruction.portCount}
    {exit exit' : Bool}
    (atA : (patchTemplateGraph tile.instruction).drawingPosition tile.drawing
      (2 * port.val + exit.toNat) = a.wall)
    (atB : (patchTemplateGraph other.instruction).drawingPosition other.drawing
      (2 * port'.val + exit'.toNat) = b.wall) :
    (if exit then (tile.exitArc port).route ++ a.route.tail
      else a.route.reverse ++ (tile.entryArc port).route.tail) =
      (if exit' then (other.exitArc port').route ++ b.route.tail
        else b.route.reverse ++ (other.entryArc port').route.tail) := by
  subst other b
  have declared (i : Fin tile.instruction.portCount) (e : Bool) :
      2 * i.val + e.toNat ∈ (patchTemplateGraph tile.instruction).vertices := by
    rw [patchTemplateGraph_vertices, List.mem_range]
    exact (patchTerminal_lt i e).trans_le (Nat.le_add_right _ _)
  have same := Graph.OrthogonalDrawing.drawingPosition_injOn tile.planar
    (declared port exit) (declared port' exit') (atA.trans atB.symm)
  have tags : port = port' ∧ exit = exit' := by
    cases exit <;> cases exit' <;>
      simp only [Bool.toNat, Bool.cond_true, Bool.cond_false] at same <;>
      first | exact ⟨Fin.ext (by omega), rfl⟩ | omega
  obtain ⟨rfl, rfl⟩ := tags
  rfl

/-- An arm's wall point fixes the tile, port, and orientation of its joined route. -/
theorem route_eq_of_wall_eq (a b : ColumnArmJoin F) (same : a.arm.wall = b.arm.wall) :
    a.route = b.route := by
  have arms := ColumnArm.wall_injective same
  have tile := eq_tile_of_stub_contact (columnPatch_mem F a.col a.piece)
    (columnPatch_mem F b.col b.piece) a.stub b.stub a.wall_mem_stub (same.symm ▸ b.wall_mem_stub)
  rw [a.route_eq, b.route_eq]
  exact join_eq_of_terminal tile arms a.wall_eq b.wall_eq

/-- The internal endpoint of a joined route is the position of an added vertex,
at the head for a tile exit and at the end for a tile entry. -/
theorem internal_endpoint_lookup (a : ColumnArmJoin F) :
    ∃ v, (Numbering.baseNumbering F.length (relayNames F).length n).size ≤ v ∧
      (if a.exit then a.route.head? else a.route.getLast?) = (gridVertexPositions F)[v]? ∧
      v < (gridVertexPositions F).length := by
  obtain ⟨before, after, plan⟩ := List.append_of_mem (columnPatch_mem F a.col a.piece)
  let k := if a.exit then a.tile.instruction.exitOffset a.port
    else a.tile.instruction.entryOffset a.port
  obtain ⟨v, bound, position, hv⟩ := gridVertexPositions_added_lookup F before after a.tile plan k
  refine ⟨v, bound, a.route_spec.2.1.trans ?_, hv⟩
  rw [position]
  by_cases h : a.exit = true
  · simpa only [h, ite_true, k, internalLabel] using a.stub.start
  · simpa only [h, Bool.false_eq_true, ite_false, k, internalLabel] using a.stub.finish

/-- A joined column arm remains west of the last relay line. At that line
the point is its outer endpoint. -/
private theorem support_west (a : ColumnArmJoin F) {p : ℝ × ℝ} (hp : p ∈ support a.route) :
    p.1 ≤ 282 * (F.length : ℝ) + 46 ∧
      (p.1 = 282 * (F.length : ℝ) + 46 → p = realPoint a.arm.outer) := by
  rw [a.route_spec.1] at hp
  rcases hp with onArm | onStub
  · have west := columnArc_support_west F a.col a.piece a.stub a.wall_mem_stub
    exact a.arm.support_west west onArm
  · have west := columnArc_support_west F a.col a.piece a.stub onStub
    exact ⟨west.le, fun atLine => (west.ne atLine).elim⟩

/-- Distinct wall ports force any contact of two joined column arms to be
a shared endpoint of the assembled routes. -/
theorem contact_of_wall_ne (a b : ColumnArmJoin F) (different : a.arm.wall ≠ b.arm.wall)
    {p : ℝ × ℝ} (hp : p ∈ support a.route) (hq : p ∈ support b.route) :
    ∃ q : Point, p = realPoint q ∧
      (a.route.head? = some q ∨ a.route.getLast? = some q) ∧
      (b.route.head? = some q ∨ b.route.getLast? = some q) := by
  have either {x y : Option Point} {q : Point} {b : Bool}
      (atSelected : (if b then x else y) = some q) : x = some q ∨ y = some q := by
    split at atSelected
    · exact Or.inl atSelected
    · exact Or.inr atSelected
  obtain ⟨traceA, innerA, outerA⟩ := a.route_spec
  obtain ⟨traceB, innerB, outerB⟩ := b.route_spec
  rw [stub_route] at traceA traceB
  rw [traceA] at hp
  rw [traceB] at hq
  rcases a.arm.joined_column_contact_cases b.arm a.col b.col a.piece b.piece
    a.port b.port a.exit b.exit (Or.inl a.wall_eq) different hp hq
      with ⟨ha, hb⟩ | ⟨point, shared⟩
  · rw [← stub_route] at ha hb
    have pins : (patchTemplateGraph a.tile.instruction).drawingPosition a.tile.drawing
        a.wallLabel ≠ (patchTemplateGraph b.tile.instruction).drawingPosition b.tile.drawing
        b.wallLabel := by
      rw [a.wall_eq, b.wall_eq]
      exact different
    obtain ⟨q, point, endA, endB⟩ := placedPatches_stubs_contact F
      (columnPatch_mem F a.col a.piece) (columnPatch_mem F b.col b.piece)
      a.exit b.exit a.stub b.stub (patchTerminal_lt a.port a.exit)
      (patchTerminal_lt b.port b.exit) (Nat.le_add_right _ _) (Nat.le_add_right _ _) pins ha hb
    exact ⟨q, point, either (innerA.trans endA), either (innerB.trans endB)⟩
  · exact ⟨_, point, (either outerA).symm, (either (outerB.trans (congrArg some shared.symm))).symm⟩

end ColumnArmJoin

/-- The arm between a clause cap and its first-column tile draws the entry or
exit arc of that literal's bypass slot in the numbered graph. Its support is
the union of the arm and the selected tile arc. -/
theorem clauseArm_draws_arc (F : Formula n) (j : Fin (columns F)) (first : j.val = 0)
    (i : Fin (column F j).length) (lane : Fin ((column F j)[i.val].before).length)
    (c : Fin F.length) (literal : Fin 3)
    (align : columnLane F j i.val + lane.val = 3 * c.val + literal.val) (exit : Bool) :
    let tile := columnPatch F j i
    let arm := clauseArm c.val literal exit
    let pin := 24 * c.val + (ThreeOr.site literal).val + exit.toNat
    ∃ port : Fin tile.instruction.portCount,
      tile.instruction.port port = (.literal c literal, false) ∧
      let stub := if exit then (tile.exitArc port).route else (tile.entryArc port).route
      let route := if exit then stub ++ arm.reverse.tail else arm ++ stub.tail
      IsOrthogonal route ∧ IsSimple route ∧ support route = support arm ∪ support stub ∧
      ∃ internal, (if exit then (internal, pin) else (pin, internal)) ∈ (directedGraph F).edges ∧
        (gridVertexPositions F)[if exit then internal else pin]? = route.head? ∧
        (gridVertexPositions F)[if exit then pin else internal]? = route.getLast? ∧
      (exit = false →
        let out := routedGraph F
        let t : Tag (Name F) := (.literal c literal, false)
        ((numbering F).encode (out.graph.dest (out.original (Base.vertex t.1)) t.2)).val =
          internal) := by
  obtain ⟨port, tag, position⟩ := columnPatch_clause_port F j first i lane c literal align exit
  let tile := columnPatch F j i
  let op := tile.instruction
  let arm := clauseArm c.val literal exit
  let wall : Point := (0, laneHeight (3 * c.val + literal.val) exit)
  have contact {u v : ℕ} (arc : tile.Arc u v) (p : ℝ × ℝ)
      (hp : p ∈ support arm) (hq : p ∈ support arc.route) : p = realPoint wall := by
    obtain ⟨_, _, _, _, point⟩ := clauseArm_columnArc_contact F c literal exit j i arc hp hq
    exact point
  have ⟨orthogonal, supportEq, start, finish, simple⟩ := extend_tile_port tile port exit
    arm wall rfl (clauseArm_valid c.val literal exit) position
  have unique : ((routedProgram F).flatMap Patch.ports).count (op.port port) ≤ 1 := by
    rw [tag]
    exact routedProgram_literal_port_count_le_one F c literal
  refine ⟨port, tag, orthogonal, simple (fun arc p => contact arc p), supportEq, ?_⟩
  let stub := if exit then (tile.exitArc port).route else (tile.entryArc port).route
  let route := if exit then stub ++ arm.reverse.tail else arm ++ stub.tail
  have drawn := draw_unique_port_arc F tile port exit route (columnPatch_mem F j i) unique
    (by
      dsimp only
      rw [tag]
      exact Numbering.encode_baseLiteral_bypass c literal)
    (by
      cases exit
      · dsimp only
        rw [tag]
        exact start.trans (gridVertexPositions_clause_pin F c literal false).symm
      · exact start)
    (by
      cases exit
      · exact finish
      · dsimp only
        rw [tag]
        exact finish.trans (gridVertexPositions_clause_pin F c literal true).symm)
  dsimp only at drawn
  rw [tag] at drawn
  obtain ⟨internal, edge, start, finish, _, number⟩ := drawn
  exact ⟨internal, by simpa only [Numbering.branchNumber, Nat.add_assoc] using edge,
    start, finish, number⟩

private theorem relayLane_position (F : Formula n) (j : Fin (columns F))
    (lane : Fin (orderAt F (j.val + 1)).length) (exit : Bool) :
    let station := relayId F j (orderAt F (j.val + 1))[lane.val]
    (gridVertexPositions F)[24 * F.length + 2 * station.val + exit.toNat]? =
      some (relayPoint j.val lane.val ((j.val % 2 == 0) != exit)) :=
  (gridVertexPositions_relay F _ exit).trans
    (congrArg some (relayStationPoint_atLane F j lane exit))

/-- A tile's horizontal arm draws an arc on the slot of the adjacent relay.
The east wall uses the alternate slot, and the west wall uses the basic slot.
On entry, the internal endpoint is the slot's installed destination. -/
theorem relayArm_draws_arc (F : Formula n) (j k : Fin (columns F)) (east exit : Bool)
    (adjacent : j.val = k.val + (if east then 0 else 1))
    (i : Fin (column F j).length) (lane : Fin ((column F j)[i.val].before).length) :
    let tile := columnPatch F j i
    let row : Fin (orderAt F (k.val + 1)).length := ⟨columnLane F j i.val + lane.val, by
      rw [orderAt_length]
      exact columnLane_lt F j i lane⟩
    let relay := relayId F k (orderAt F (k.val + 1))[row.val]
    let arm := relayArm k.val row.val ((k.val % 2 == 0) != exit) !east
    let pin := 24 * F.length + 2 * relay.val + exit.toNat
    ∃ port : Fin tile.instruction.portCount,
      tile.instruction.port port = (.relay relay, east) ∧
      let stub := if exit then (tile.exitArc port).route else (tile.entryArc port).route
      let route := if exit then stub ++ arm.tail else arm.reverse ++ stub.tail
      IsOrthogonal route ∧ IsSimple route ∧ support route = support arm ∪ support stub ∧
      ∃ internal, (if exit then (internal, pin) else (pin, internal)) ∈ (directedGraph F).edges ∧
        (gridVertexPositions F)[if exit then internal else pin]? = route.head? ∧
        (gridVertexPositions F)[if exit then pin else internal]? = route.getLast? ∧
        (∃ before after, placedPatches F = before ++ tile :: after ∧
          internal = (Numbering.baseNumbering F.length (relayNames F).length n).size +
            ((before.map PlacedPatch.instruction).map Numbering.added).sum +
            (if exit then (tile.instruction.exitOffset port).val
              else (tile.instruction.entryOffset port).val)) ∧
        (exit = false →
          let out := routedGraph F
          ((numbering F).encode
            (out.graph.dest (out.original (Base.vertex (.relay relay))) east)).val = internal) := by
  let tile := columnPatch F j i
  let row : Fin (orderAt F (k.val + 1)).length := ⟨columnLane F j i.val + lane.val, by
    rw [orderAt_length]
    exact columnLane_lt F j i lane⟩
  let o := (orderAt F (k.val + 1))[row.val]
  let relay := relayId F k o
  let arm := relayArm k.val row.val ((k.val % 2 == 0) != exit) !east
  obtain ⟨port, tag, orthogonal, simple, supportEq, start, finish⟩ :=
    relayArm_join_tile F j k east exit adjacent i lane
  have unique : ((routedProgram F).flatMap Patch.ports).count (tile.instruction.port port) ≤ 1 := by
    rw [tag]
    exact routedProgram_relay_port_count_le_one F k o east
  refine ⟨port, tag, orthogonal, simple, supportEq, ?_⟩
  let stub := if exit then (tile.exitArc port).route else (tile.entryArc port).route
  let route := if exit then stub ++ arm.tail else arm.reverse ++ stub.tail
  have pin := relayLane_position F k row exit
  have drawn := draw_unique_port_arc F tile port exit route (columnPatch_mem F j i) unique
    (by
      dsimp only
      rw [tag]
      exact Numbering.encode_baseRelay_dest relay east)
    (by
      cases exit
      · dsimp only
        rw [tag]
        exact start.trans pin.symm
      · exact start)
    (by
      cases exit
      · exact finish
      · dsimp only
        rw [tag]
        exact finish.trans pin.symm)
  dsimp only at drawn
  rw [tag] at drawn
  exact drawn

/-- The port of a fan tile on the final relay's basic slot. -/
def fanRelayPort (F : Formula n) (lane : Fin (grouped F).length) :
    Fin (fanPatch F lane).instruction.portCount :=
  ⟨0, by change 0 < 2; decide⟩

/-- The final fan tile's relay port replaces the basic slot of the relay on that lane. -/
theorem fanRelayPort_tag (F : Formula n) (lane : Fin (grouped F).length) :
    (fanPatch F lane).instruction.port (fanRelayPort F lane) =
      (.relay (relayId F (lastCol F) (grouped F)[lane.val]), false) := by
  unfold fanRelayPort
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

private theorem fanPatch_mem (F : Formula n) (lane : Fin (grouped F).length) :
    fanPatch F lane ∈ placedPatches F := by
  obtain ⟨_, _, plan, _, _⟩ := placedPatches_split_fan F lane
  rw [plan]
  exact List.mem_append_right _ List.mem_cons_self

private theorem fanRelayPort_landing (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) :
    (patchTemplateGraph (fanPatch F lane).instruction).drawingPosition (fanPatch F lane).drawing
      (2 * (fanRelayPort F lane).val + exit.toNat) = (fanRoute F lane !exit).getLastD (0, 0) := by
  cases exit
  · exact fanPatch_terminal_position F lane 0
  · exact fanPatch_terminal_position F lane 1

private theorem fanRelayLinkRoute_join (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) :
    let tile := fanPatch F lane
    let port := fanRelayPort F lane
    let stub := if exit then (tile.exitArc port).route else (tile.entryArc port).route
    let jog := fanRoute F lane !exit
    let relay := relayId F (lastCol F) (grouped F)[lane.val]
    let atRelay := some (relayStationPoint F relay exit)
    let route := fanRelayLinkRoute F lane exit
    IsOrthogonal route ∧ IsSimple route ∧ support route = support jog ∪ support stub ∧
      route.head? = (if exit then stub.head? else atRelay) ∧
      route.getLast? = (if exit then atRelay else stub.getLast?) := by
  let tile := fanPatch F lane
  let port := fanRelayPort F lane
  let jog := fanRoute F lane !exit
  let landing := jog.getLastD (0, 0)
  let relay := relayId F (lastCol F) (grouped F)[lane.val]
  have starts : jog.head? = some (relayStationPoint F relay exit) := by
    simpa only [Bool.not_not] using fanRoute_head F lane !exit
  have nonempty : jog ≠ [] := List.ne_nil_of_mem (List.mem_of_mem_head? starts)
  have terminal : jog.getLast? = some landing := by
    rw [List.getLast?_eq_some_getLast nonempty]
    simp only [landing, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast nonempty,
      Option.getD_some]
  have position := fanRelayPort_landing F lane exit
  have contact {u v : ℕ} (arc : tile.Arc u v) (p : ℝ × ℝ)
      (hp : p ∈ support jog) (hq : p ∈ support arc.route) : p = realPoint landing := by
    obtain ⟨r, hr, eq⟩ := arc.supporting_route
    exact (fanRoute_tile_contact F lane lane (!exit) hr hp (eq ▸ hq)).2
  have ⟨orthogonal, supportEq, start, finish, simple⟩ := extend_tile_port tile port exit jog
    landing terminal (fanRoute_valid F lane !exit) position
  rw [starts] at start finish
  exact ⟨orthogonal, simple (fun arc p => contact arc p), supportEq, start, finish⟩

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
  let tile := fanPatch F lane
  let port := fanRelayPort F lane
  let o := (grouped F)[lane.val]
  let relay := relayId F (lastCol F) o
  let route := fanRelayLinkRoute F lane exit
  have tag : tile.instruction.port port = (.relay relay, false) := fanRelayPort_tag F lane
  have pin := gridVertexPositions_relay F relay exit
  obtain ⟨orthogonal, simple, supportEq, start, finish⟩ := fanRelayLinkRoute_join F lane exit
  have installed := fanPatch_mem F lane
  refine ⟨orthogonal, simple, supportEq, ?_⟩
  have drawn := draw_unique_port_arc F tile port exit route installed (fanRelayPort_count F lane)
    (by
      dsimp only
      rw [tag]
      exact Numbering.encode_baseRelay_dest relay false)
    (by
      cases exit
      · dsimp only
        rw [tag]
        exact start.trans pin.symm
      · exact start)
    (by
      cases exit
      · exact finish
      · dsimp only
        rw [tag]
        exact finish.trans pin.symm)
  dsimp only at drawn
  rw [tag] at drawn
  obtain ⟨internal, edge, start, finish, ⟨_, _, _, number⟩, dest⟩ := drawn
  exact ⟨internal, edge, start, finish, by omega, dest⟩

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
  let older := (fanPatch F b).instruction
  let newer := (fanPatch F a).instruction
  let i := fanVariablePort F b
  let j := fanVariablePort F a
  have program := congrArg (List.map PlacedPatch.instruction) plan
  rw [placedPatches_instructions, List.map_append, List.map_append,
    List.map_cons, List.map_cons, List.map_nil] at program
  have edge := mem_directedGraph_tile_exit_to_entry F (before.map PlacedPatch.instruction) []
    (after.map PlacedPatch.instruction) older newer program i j (fanVariablePort_eq F a b same)
    (by simp)
  refine ⟨before, after, plan, by simpa only [List.map_append, List.map_cons, List.map_nil]
    using edge, ?_, ?_⟩
  · have hp := gridVertexPositions_patch_internal F (before ++ [fanPatch F b]) after
      (fanPatch F a) plan (newer.exitOffset j)
    dsimp only at hp
    simp only [List.map_append, List.map_cons, List.map_nil] at hp
    rw [(fanTileLinkRoute_valid F a b adjacent).1]
    exact hp
  · rw [(fanTileLinkRoute_valid F a b adjacent).2.1]
    exact gridVertexPositions_patch_internal F before (fanPatch F a :: after)
      (fanPatch F b) (by simpa only [List.append_assoc, List.singleton_append] using plan)
      (older.entryOffset i)

/-- Join the station terminal to its extreme fan tile, adding the tile's entry
or exit arc in the direction of the station chain. -/
def stationFanLinkRoute (F : Formula n) (lane : Fin (grouped F).length) (exit : Bool) : Route :=
  let connector := stationFanConnector F lane exit
  if exit then (fanVariableExitArc F lane).route ++ connector.tail
  else connector ++ (fanVariableEntryArc F lane).route.tail

private theorem stationFanConnector_arc_contact (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool)
    (extreme : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] →
      if exit then j ≤ lane else lane ≤ j)
    {u v : ℕ} (arc : (fanPatch F lane).Arc u v)
    {p : ℝ × ℝ} (hp : p ∈ support (stationFanConnector F lane exit))
    (hq : p ∈ support arc.route) : p = realPoint (fanRailPoint F lane exit) := by
  obtain ⟨r, hr, sr⟩ := arc.supporting_route
  rw [sr] at hq
  have h := (stationFanConnector_tile_contact F lane lane exit extreme hr hp hq).2
  rw [stationFanConnector_points] at h
  cases exit <;> exact h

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
  let tile := fanPatch F lane
  let port := fanVariablePort F lane
  let stub := if exit then (tile.exitArc port).route else (tile.entryArc port).route
  let connector := stationFanConnector F lane exit
  let arm := if exit then connector.reverse else connector
  let wall := fanRailPoint F lane exit
  let station := variableRailPoint F (bucketRank (target F (grouped F)[lane.val])) exit
  let route := if exit then stub ++ arm.reverse.tail else arm ++ stub.tail
  have points : arm = [station, wall] := by
    cases exit <;> simp [arm, connector, stationFanConnector_points, station, wall]
  have first : arm.head? = some station := by rw [points]; rfl
  have last : arm.getLast? = some wall := by rw [points]; rfl
  have armSupport : support arm = support connector := by
    cases exit <;> simp [arm, support_reverse]
  have shape : route = stationFanLinkRoute F lane exit := by
    cases exit <;> simp [route, stub, arm, connector, tile, port, stationFanLinkRoute,
      fanVariableEntryArc, fanVariableExitArc]
  have regular : IsOrthogonal arm ∧ IsSimple arm := by
    have h := stationFanConnector_valid F lane exit
    cases exit
    · exact h
    · exact ⟨(isOrthogonal_reverse_iff _).mpr h.1, (isSimple_reverse_iff _).mpr h.2⟩
  have ⟨orthogonal, supportEq, start, finish, simple⟩ :=
    extend_tile_port tile port exit arm wall last regular (fanPatch_rail_position F lane exit)
  change IsOrthogonal route at orthogonal
  change support route = support arm ∪ support stub at supportEq
  change route.head? = (if exit then stub.head? else arm.head?) at start
  change route.getLast? = (if exit then arm.head? else stub.getLast?) at finish
  rw [shape] at orthogonal supportEq start finish
  rw [armSupport] at supportEq
  rw [first] at start finish
  refine ⟨orthogonal, supportEq, start, finish, fun extreme => ?_⟩
  have h := simple (fun arc _ hp hq => stationFanConnector_arc_contact F lane exit extreme
    arc (armSupport ▸ hp) hq)
  change IsSimple route at h
  exact shape ▸ h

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
  obtain ⟨r, hr, sr⟩ := arc.supporting_route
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
  have ab : a < b := by change a.val < b.val; omega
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
  have ab : a < b := by change a.val < b.val; omega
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
  let rank := bucketRank (target F (grouped F)[lane.val])
  have hrank := bucketRank_lt (target F (grouped F)[lane.val])
  have railBounds : p = variableRailPoint F rank exit →
      0 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 92 : ℕ) ∧
        0 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n + 36 : ℕ) := by
    rintro rfl
    exact variableRailPoint_bounds F rank exit (by omega)
  have arcBounds {u v : ℕ} (arc : (fanPatch F lane).Arc u v) (h : p ∈ arc.route) :
      0 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 92 : ℕ) ∧
        0 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n + 36 : ℕ) := by
    obtain ⟨hx, hw, hy, hh⟩ := arc.point_bounds (placedFanTile_fits F lane) h
    exact ⟨hx, hw, hy, by omega⟩
  cases exit
  · have points : stationFanConnector F lane false =
        [variableRailPoint F rank false, fanRailPoint F lane false] :=
      stationFanConnector_points F lane false
    simp only [stationFanLinkRoute, Bool.false_eq_true, ite_false, points, List.mem_append,
      List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (heq | heq) | hm
    · exact railBounds heq
    · exact arcBounds (fanVariableEntryArc F lane)
        (heq ▸ List.mem_of_mem_head? (fanEntry_on_rail F lane))
    · exact arcBounds (fanVariableEntryArc F lane) (List.mem_of_mem_tail hm)
  · have points : stationFanConnector F lane true =
        [fanRailPoint F lane true, variableRailPoint F rank true] :=
      stationFanConnector_points F lane true
    simp only [stationFanLinkRoute, ite_true, points, List.tail_cons, List.mem_append,
      List.mem_singleton] at hp
    exact hp.elim (arcBounds (fanVariableExitArc F lane)) railBounds

private theorem instructions_avoid {ps : List (PlacedPatch V)} {t : Tag V}
    (away : ∀ p ∈ ps, t ∉ p.instruction.ports) :
    ∀ q ∈ ps.map PlacedPatch.instruction, t ∉ q.ports := by
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact away p hp

private theorem gridVertexPositions_signedVariable (F : Formula n)
    (v : Fin (n + 1)) (positive exit : Bool) :
    (gridVertexPositions F)[Numbering.branchNumber
      (Base.signedVariable (m := F.length) (r := (relayNames F).length) v positive) + exit.toNat]? =
      some (variableRailPoint F (2 * v.val + (!positive).toNat) exit) := by
  let rank : Fin (2 * n + 2) := ⟨2 * v.val + (!positive).toNat, by
    have h := v.isLt
    cases positive <;> simp <;> omega⟩
  rw [Numbering.branchNumber_signedVariable]
  exact gridVertexPositions_rail F rank exit

private theorem gridVertexPositions_fanStation (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) :
    let key := target F (grouped F)[lane.val]
    let name : Name F := .variable key.1 key.2
    (gridVertexPositions F)[Numbering.branchNumber name + exit.toNat]? =
      some (variableRailPoint F (bucketRank key) exit) := by
  let key := target F (grouped F)[lane.val]
  have rank : 2 * key.1.castSucc.val + (!key.2).toNat = bucketRank key := by
    cases sign : key.2 <;> simp [bucketRank, sign]
  have h := gridVertexPositions_signedVariable F key.1.castSucc key.2 exit
  simpa only [Base.signedVariable, Fin.lastCases_castSucc, rank] using h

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
  let tile := fanPatch F lane
  let op := tile.instruction
  let port := fanVariablePort F lane
  let key := target F (grouped F)[lane.val]
  let name : Name F := .variable key.1 key.2
  have tag : op.port port = (name, true) := rfl
  have program := congrArg (List.map PlacedPatch.instruction) plan
  rw [placedPatches_instructions, List.map_append, List.map_cons] at program
  cases exit
  · have last := instructions_avoid (afterAway extreme)
    have edge := mem_directedGraph_base_to_tile_entry F _ _ op program port last
    have dest := numbered_base_port_dest F _ _ op program port last
    dsimp only at edge dest
    rw [tag, Numbering.encode_baseVertex] at edge
    rw [tag] at dest
    have valid := stationFanLinkRoute_entry_valid F lane extreme
    refine ⟨_, _, edge, ?_, ?_, ?_, fun _ => ⟨rfl, dest⟩⟩
    · rw [valid.1]
      exact gridVertexPositions_fanStation F lane false
    · rw [valid.2.1]
      exact gridVertexPositions_patch_internal F before after tile plan (op.entryOffset port)
    · change _ ≤ _ + _ + _
      omega
  · have edge := mem_directedGraph_tile_exit_to_base F _ _ op program port
      (instructions_avoid (beforeAway extreme))
    dsimp only at edge
    rw [tag, Numbering.encode_baseVariable_dest] at edge
    have valid := stationFanLinkRoute_exit_valid F lane extreme
    refine ⟨_, _, edge, ?_, ?_, ?_, fun h => by contradiction⟩
    · rw [valid.1]
      exact gridVertexPositions_patch_internal F before after tile plan (op.exitOffset port)
    · rw [valid.2.1]
      exact gridVertexPositions_fanStation F lane true
    · change _ ≤ _ + _ + _
      omega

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

/-- A signed station with no occurrence tile retains its alternate slot.
The straight rail route draws that arc, also for either spare station, and the
installed destination retains its original label. -/
theorem emptyStationRoute_draws_arc (F : Formula n) (v : Fin (n + 1)) (positive : Bool)
    (empty : ∀ o ∈ grouped F, (Base.signedVariable v positive : Name F) ≠
      .variable (target F o).1 (target F o).2) :
    let name : Name F := Base.signedVariable v positive
    let source := Numbering.branchNumber name
    let route := emptyStationRoute F (2 * v.val + (!positive).toNat)
    (source, source + 1) ∈ (directedGraph F).edges ∧
      (gridVertexPositions F)[source]? = route.head? ∧
      (gridVertexPositions F)[source + 1]? = route.getLast? ∧
      let out := routedGraph F
      ((numbering F).encode (out.graph.dest (out.original (Base.vertex name)) true)).val =
        source + 1 := by
  let name : Name F := Base.signedVariable v positive
  have untouched (q : Patch (Name F)) (hq : q ∈ routedProgram F) :
      (Base.vertex name, true) ∉ (q.map Base.vertex).ports := by
    rw [q.mem_ports_map_iff (fun _ _ e => Base.vertex_inj e) (name, true)]
    rw [← placedPatches_instructions] at hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact placedPatches_avoid_emptyStation F v positive empty p hp
  have edge := mem_directedGraph_unpatched_slot F (Base.vertex name, true)
    (Base.branch_enabled name true) untouched
  have dest := numbered_base_unpatched_dest F (Base.vertex name, true) untouched
  dsimp only at edge dest
  rw [Numbering.encode_baseVertex, Numbering.encode_baseSignedVariable_dest] at edge
  rw [Numbering.encode_baseSignedVariable_dest] at dest
  exact ⟨edge, gridVertexPositions_signedVariable F v positive false,
    gridVertexPositions_signedVariable F v positive true, dest⟩

/-- The port of the complement tile serving the chosen sign's basic slot. -/
def complementPort (F : Formula n) (v : Fin (n + 1)) (positive : Bool) :
    Fin (complementPatch F v).instruction.portCount :=
  ⟨(!positive).toNat, by change (!positive).toNat < 2; cases positive <;> decide⟩

private theorem complementPort_tag (F : Formula n) (v : Fin (n + 1)) (positive : Bool) :
    (complementPatch F v).instruction.port (complementPort F v positive) =
      (Base.signedVariable v positive, false) := by
  cases positive <;> rfl

/-- The numbered complement terminal is the corresponding signed station rail point. -/
theorem complementTerminal (F : Formula n) (v : Fin (n + 1)) (positive exit : Bool) :
    Graph.drawingPosition ExclusiveOr.slabGraph (variableComplement F v)
      (2 * (!positive).toNat + exit.toNat) =
      variableRailPoint F (2 * v.val + (!positive).toNat) exit := by
  let i := 2 * (!positive).toNat + exit.toNat
  have hi : i < 12 := by cases positive <;> cases exit <;> decide
  have h := congrArg (fun ps : List Point => ps[i]?) (variableComplement_terminals F v)
  have lookup : (variableComplement F v).positions[i]? =
      some (variableRailPoint F (2 * v.val + (!positive).toNat) exit) := by
    cases positive <;> cases exit <;> simpa [i, List.getElem?_take] using h
  exact Option.some.inj ((drawing_getElem?_eq_drawingPosition
    (variableComplement_planar F v) ExclusiveOr.slabGraph_vertices hi).symm.trans lookup)

/-- Use the complement tile's boundary arc to enter or leave the basic slot's tile. -/
@[expose]
def complementStationRoute (F : Formula n) (v : Fin (n + 1)) (positive exit : Bool) : Route :=
  let tile := complementPatch F v
  let i := complementPort F v positive
  if exit then (tile.exitArc i).route else (tile.entryArc i).route

/-- The oriented complement boundary arc is simple and orthogonal and fits the
same box as its tile. -/
theorem complementStationRoute_valid (F : Formula n) (v : Fin (n + 1)) (positive exit : Bool) :
    let r := complementStationRoute F v positive exit
    IsOrthogonal r ∧ IsSimple r ∧ ∀ p ∈ r, 0 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 100 : ℕ) ∧
      0 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n + 36 : ℕ) := by
  cases exit
  · let arc := (complementPatch F v).entryArc (complementPort F v positive)
    exact ⟨arc.orthogonal, arc.simple, fun _ h =>
      arc.point_bounds (variableComplement_fits F v) h⟩
  · let arc := (complementPatch F v).exitArc (complementPort F v positive)
    exact ⟨arc.orthogonal, arc.simple, fun _ h =>
      arc.point_bounds (variableComplement_fits F v) h⟩

private theorem complementStationRoute_exit_end (F : Formula n) (v : Fin (n + 1))
    (positive : Bool) :
    (complementStationRoute F v positive true).getLast? =
      (gridVertexPositions F)[Numbering.branchNumber
        (Base.signedVariable (m := F.length) (r := (relayNames F).length) v positive) + 1]? :=
  ((complementPatch F v).exitArc (complementPort F v positive)).finish.trans
    ((congrArg some (complementTerminal F v positive true)).trans
      (gridVertexPositions_signedVariable F v positive true).symm)

private theorem complementStationRoute_numbered_arc (F : Formula n) (v : Fin (n + 1))
    (positive exit : Bool) :
    let r := complementStationRoute F v positive exit
    let name : Name F := Base.signedVariable v positive
    ∃ u w, (u, w) ∈ (directedGraph F).edges ∧
      (gridVertexPositions F)[u]? = r.head? ∧ (gridVertexPositions F)[w]? = r.getLast? ∧
      (Numbering.baseNumbering F.length (relayNames F).length n).size ≤
        (if exit then u else w) ∧
      (exit = false → u = Numbering.branchNumber name ∧
        let out := routedGraph F
        ((numbering F).encode (out.graph.dest (out.original (Base.vertex name)) false)).val =
          w) := by
  obtain ⟨before, after, plan, only⟩ := placedPatches_split_complement F v
  let tile := complementPatch F v
  let op := tile.instruction
  let i := complementPort F v positive
  let name : Name F := Base.signedVariable v positive
  have tag : op.port i = (name, false) := complementPort_tag F v positive
  have avoidance {ps : List (PlacedPatch (Name F))}
      (keep : ∀ p ∈ ps, p ∈ before ++ after) :
      ∀ q ∈ ps.map PlacedPatch.instruction, op.port i ∉ q.ports := by
    rw [tag]
    exact instructions_avoid (fun p hp => only positive p (keep p hp))
  have program := congrArg (List.map PlacedPatch.instruction) plan
  rw [placedPatches_instructions, List.map_append, List.map_cons] at program
  cases exit
  · let arc := tile.entryArc i
    have last := avoidance fun _ hp => List.mem_append_right _ hp
    have edge := mem_directedGraph_base_to_tile_entry F _ _ op program i last
    have dest := numbered_base_port_dest F _ _ op program i last
    dsimp only at edge dest
    rw [tag, Numbering.encode_baseVertex] at edge
    rw [tag] at dest
    refine ⟨_, _, edge, ?_, ?_, ?_, fun _ => ⟨rfl, dest⟩⟩
    · change _ = arc.route.head?
      rw [arc.start]
      exact (gridVertexPositions_signedVariable F v positive false).trans
        (congrArg some (complementTerminal F v positive false)).symm
    · change _ = arc.route.getLast?
      rw [arc.finish]
      exact gridVertexPositions_patch_internal F before after tile plan (op.entryOffset i)
    · change _ ≤ _ + _ + _
      omega
  · let arc := tile.exitArc i
    have edge := mem_directedGraph_tile_exit_to_base F _ _ op program i
      (avoidance fun _ hp => List.mem_append_left _ hp)
    dsimp only at edge
    rw [tag, Numbering.encode_baseSignedVariable_dest] at edge
    refine ⟨_, _, edge, ?_, ?_, ?_, fun h => by contradiction⟩
    · change _ = arc.route.head?
      rw [arc.start]
      exact gridVertexPositions_patch_internal F before after tile plan (op.exitOffset i)
    · exact (complementStationRoute_exit_end F v positive).symm
    · change _ ≤ _ + _ + _
      omega

/-- The complement boundary route draws the basic slot's entry or exit arc in the
numbered output, including for either branch of the spare pair. An entering route
identifies the source and installed destination of the basic slot. -/
theorem complementStationRoute_draws_arc (F : Formula n) (v : Fin (n + 1))
    (positive exit : Bool) :
    let r := complementStationRoute F v positive exit
    let name : Name F := Base.signedVariable v positive
    ∃ u w, (u, w) ∈ (directedGraph F).edges ∧
      (gridVertexPositions F)[u]? = r.head? ∧ (gridVertexPositions F)[w]? = r.getLast? ∧
      (exit = false → u = Numbering.branchNumber name ∧
        let out := routedGraph F
        ((numbering F).encode (out.graph.dest (out.original (Base.vertex name)) false)).val =
          w) := by
  obtain ⟨u, w, arc, head, last, _, dest⟩ := complementStationRoute_numbered_arc F v positive exit
  exact ⟨u, w, arc, head, last, dest⟩

private theorem firstStationFanLane (F : Formula n) (name : Name F)
    (used : ∃ o ∈ grouped F, name = .variable (target F o).1 (target F o).2) :
    ∃ lane : Fin (grouped F).length,
      name = .variable (target F (grouped F)[lane.val]).1 (target F (grouped F)[lane.val]).2 ∧
        ∀ j : Fin (grouped F).length,
          target F (grouped F)[j.val] = target F (grouped F)[lane.val] → lane ≤ j := by
  let serves (o : Occurrence F) : Bool :=
    decide (name = .variable (target F o).1 (target F o).2)
  have bound : (grouped F).findIdx serves < (grouped F).length := by
    obtain ⟨o, mem, tag⟩ := used
    exact List.findIdx_lt_length_of_exists ⟨o, mem, decide_eq_true tag⟩
  let lane : Fin (grouped F).length := ⟨(grouped F).findIdx serves, bound⟩
  have tag : name = .variable (target F (grouped F)[lane.val]).1
      (target F (grouped F)[lane.val]).2 :=
    of_decide_eq_true (List.findIdx_getElem (p := serves) (w := bound))
  refine ⟨lane, tag, fun j same => ?_⟩
  apply Nat.le_of_not_gt
  intro earlier
  simpa [serves, same, tag] using List.not_of_lt_findIdx (p := serves) earlier

/-- The layout routes out of one signed station, indexed by whether the source is its exit. -/
inductive SignedVariableSourceRoute (F : Formula n) (v : Fin (n + 1)) (positive : Bool) :
    Bool → Route → Prop
  /-- The basic entry slot enters the complement tile. -/
  | complement : SignedVariableSourceRoute F v positive false
      (complementStationRoute F v positive false)
  /-- The alternate entry slot enters the first tile of the station's fan. -/
  | fan (lane : Fin (grouped F).length)
      (belongs : let key := target F (grouped F)[lane.val]
        (Base.signedVariable v positive : Name F) = .variable key.1 key.2)
      (first : ∀ j : Fin (grouped F).length,
        target F (grouped F)[j.val] = target F (grouped F)[lane.val] → lane ≤ j) :
      SignedVariableSourceRoute F v positive false (stationFanLinkRoute F lane false)
  /-- The alternate slot of a station without a fan follows its rail. -/
  | rail (empty : ∀ o ∈ grouped F,
      (Base.signedVariable v positive : Name F) ≠ .variable (target F o).1 (target F o).2) :
      SignedVariableSourceRoute F v positive false
        (emptyStationRoute F (2 * v.val + (!positive).toNat))
  /-- An exit other than the last one continues along the bridge to the next station. -/
  | bridge (next : v.val < n ∨ positive = true) :
      SignedVariableSourceRoute F v positive true
        (variableBridge F (2 * v.val + (!positive).toNat))
  /-- The final spare station's exit returns to the initial station. -/
  | returnArc (last : v.val = n) (negative : positive = false) :
      SignedVariableSourceRoute F v positive true (hostReturn F)

/-- Every arc from the entry vertex of a signed variable or spare station has a simple
directed orthogonal route along its complement, first fan link, or unused-slot rail. -/
private theorem signedVariableEntry_draws_arc (F : Formula n) (v : Fin (n + 1)) (positive : Bool)
    {y : ℕ}
    (edge : (Numbering.branchNumber
      (Base.signedVariable (m := F.length) (r := (relayNames F).length) v positive), y) ∈
        (directedGraph F).edges) :
    let source := Numbering.branchNumber
      (Base.signedVariable (m := F.length) (r := (relayNames F).length) v positive)
    ∃ route : Route, IsOrthogonal route ∧ IsSimple route ∧
      route.head? = (gridVertexPositions F)[source]? ∧
      route.getLast? = (gridVertexPositions F)[y]? ∧
      SignedVariableSourceRoute F v positive false route := by
  let name : Name F := Base.signedVariable v positive
  obtain ⟨bit, _, installed, _⟩ := mem_directedGraph_base_source_cases F (Base.vertex name)
    (y := y) (by
      dsimp only
      rwa [Numbering.encode_baseVertex])
  cases bit
  · obtain ⟨u, w, _, start, finish, numbers⟩ :=
      complementStationRoute_draws_arc F v positive false
    obtain ⟨label, dest⟩ := numbers rfl
    rw [label] at start
    rw [dest.symm.trans installed] at finish
    have valid := complementStationRoute_valid F v positive false
    exact ⟨_, valid.1, valid.2.1, start.symm, finish.symm, .complement⟩
  · by_cases used : ∃ o ∈ grouped F, name = .variable (target F o).1 (target F o).2
    · obtain ⟨lane, tag, first⟩ := firstStationFanLane F name used
      obtain ⟨u, w, _, start, finish, numbers⟩ :=
        stationFanLinkRoute_draws_arc F lane false first
      obtain ⟨label, dest⟩ := numbers rfl
      rw [← tag] at label dest
      rw [label] at start
      rw [dest.symm.trans installed] at finish
      obtain ⟨_, _, orthogonal, simple⟩ := stationFanLinkRoute_entry_valid F lane first
      exact ⟨_, orthogonal, simple, start.symm, finish.symm, .fan lane tag first⟩
    · have empty : ∀ o ∈ grouped F, name ≠ .variable (target F o).1 (target F o).2 :=
        fun o mem same => used ⟨o, mem, same⟩
      obtain ⟨_, start, finish, dest⟩ := emptyStationRoute_draws_arc F v positive empty
      rw [dest.symm.trans installed] at finish
      have valid := emptyStationRoute_valid F (2 * v.val + (!positive).toNat)
      exact ⟨_, valid.1, valid.2, start.symm, finish.symm, .rail empty⟩

private theorem routedProgram_avoid_odd_label (F : Formula n)
    (u : Base.Vertex F.length (relayNames F).length n) (s : Bool)
    (odd : ((Numbering.baseNumbering F.length (relayNames F).length n).encode u).val % 2 = 1) :
    ∀ q ∈ routedProgram F, (u, s) ∉ (q.map Base.vertex).ports := by
  intro q _ mem
  rw [Patch.ports_map] at mem
  obtain ⟨t, _, eq⟩ := List.mem_map.mp mem
  have hu : Base.vertex t.1 = u := congrArg Prod.fst eq
  rw [← hu, Numbering.encode_baseVertex, Numbering.branchNumber_mod_two] at odd
  contradiction

private theorem mem_directedGraph_odd_base_slot (F : Formula n)
    (src : Fin (Numbering.baseNumbering F.length (relayNames F).length n).size)
    (odd : src.val % 2 = 1) {target : ℕ}
    (enabled : let num := Numbering.baseNumbering F.length (relayNames F).length n
      (Base.base F.length (relayNames F).length n).enabled (num.decode src) false = true)
    (dest : let num := Numbering.baseNumbering F.length (relayNames F).length n
      (num.encode ((Base.base F.length (relayNames F).length n).dest
        (num.decode src) false)).val = target) :
    (src.val, target) ∈ (directedGraph F).edges := by
  let num := Numbering.baseNumbering F.length (relayNames F).length n
  let g := Base.base F.length (relayNames F).length n
  let u := num.decode src
  have source : (num.encode u).val = src.val := congrArg Fin.val (num.right src)
  have unpatched := routedProgram_avoid_odd_label F u false (source.symm ▸ odd)
  have edge := mem_directedGraph_unpatched_slot F (u, false) enabled unpatched
  change ((num.encode u).val, (num.encode (g.dest u false)).val) ∈ _ at edge
  rwa [source, dest] at edge

private theorem mem_directedGraph_odd_base_slot_iff (F : Formula n)
    (src : Fin (Numbering.baseNumbering F.length (relayNames F).length n).size)
    (odd : src.val % 2 = 1) {target y : ℕ}
    (basic : let num := Numbering.baseNumbering F.length (relayNames F).length n
      (Base.base F.length (relayNames F).length n).enabled (num.decode src) false = true)
    (next : let num := Numbering.baseNumbering F.length (relayNames F).length n
      (num.encode ((Base.base F.length (relayNames F).length n).dest
        (num.decode src) false)).val = target)
    (disabled : let num := Numbering.baseNumbering F.length (relayNames F).length n
      (Base.base F.length (relayNames F).length n).enabled (num.decode src) true = false) :
    (src.val, y) ∈ (directedGraph F).edges ↔ y = target := by
  let num := Numbering.baseNumbering F.length (relayNames F).length n
  let u := num.decode src
  have source : (num.encode u).val = src.val := congrArg Fin.val (num.right src)
  constructor
  · intro edge
    obtain ⟨b, enabled, _, ⟨_, dest⟩ | ⟨before, op, after, i, plan, tag, _, _⟩⟩ :=
      mem_directedGraph_base_source_cases F u (by
        change ((num.encode u).val, y) ∈ _
        rwa [source])
    · cases b
      · exact dest.trans next
      · exact (Bool.false_ne_true (disabled.symm.trans enabled)).elim
    · exfalso
      apply routedProgram_avoid_odd_label F u b (source.symm ▸ odd) op (by simp [plan])
      rw [Patch.ports_map]
      exact List.mem_map.mpr ⟨op.port i, List.getElem_mem i.isLt, tag⟩
  · rintro rfl
    exact mem_directedGraph_odd_base_slot F src odd basic next

private theorem mem_directedGraph_clauseExit (F : Formula n) (c : Fin F.length) :
    (24 * c.val + 17, 24 * (c.val + 1)) ∈ (directedGraph F).edges := by
  let num := Numbering.baseNumbering F.length (relayNames F).length n
  let src : Fin num.size := ⟨24 * c.val + 17, by
    have h := c.isLt
    rw [Numbering.base_size]
    omega⟩
  have ⟨enabled, dest, _⟩ := Numbering.baseClauseBridge_basic
    (r := (relayNames F).length) (n := n) c
  exact mem_directedGraph_odd_base_slot F src (by change (24 * c.val + 17) % 2 = 1; omega)
    enabled dest

private theorem placedClause_terminal_lookup (c : ℕ) (exit : Bool) :
    (placedClause c).positions[if exit then 17 else 0]? =
      some (-1, (laneHeight (3 * c + (if exit then 2 else 0)) exit : ℤ)) := by
  cases exit
  · simp only [Bool.false_eq_true, ite_false]
    rw [placedClause, Graph.OrthogonalDrawing.translate, List.getElem?_map,
      ThreeOr.capDrawing_entry]
    change some (-1, 8 + 60 * (c : ℤ)) = _
    congr 2
    simp only [laneHeight, Bool.false_eq_true, ite_false]
    push_cast
    omega
  · simp only [ite_true]
    rw [placedClause, Graph.OrthogonalDrawing.translate, List.getElem?_map, ThreeOr.capDrawing_exit]
    change some (-1, 51 + 60 * (c : ℤ)) = _
    congr 2
    simp only [laneHeight, ite_true]
    push_cast
    omega

private theorem clauseTerminal_position (F : Formula n) (c : Fin F.length) (exit : Bool) :
    (gridVertexPositions F)[24 * c.val + (if exit then 17 else 0)]? =
      some (-1, (laneHeight (3 * c.val + (if exit then 2 else 0)) exit : ℤ)) := by
  cases exit
  · exact (gridVertexPositions_clause F c 0).trans (placedClause_terminal_lookup c.val false)
  · exact (gridVertexPositions_clause F c 17).trans (placedClause_terminal_lookup c.val true)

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
  have incident := planar.avoidsVertices i.val i.isLt label mem (trace ▸ pos.symm ▸ hit)
  refine incident.imp ?_ ?_
  · intro e
    rwa [← e, pos] at start
  · intro e
    rwa [← e, pos] at finish

/-- A route containing its cap's entry or exit meets it at an endpoint of the oriented route. -/
theorem capRoute_contact_at_terminal (c : ℕ) (i : Fin ThreeOr.capGraph.edges.length) (exit : Bool) :
    let r := (Graph.OrthogonalDrawing.sourceRoute ThreeOr.capGraph (placedClause c) i.val).reverse
    let a : Point := (-1, laneHeight (3 * c + (if exit then 2 else 0)) exit)
    realPoint a ∈ support r → r.head? = some a ∨ r.getLast? = some a := by
  intro r a hit
  let label := if exit then 17 else 0
  have hlabel : label < 24 := by cases exit <;> decide
  have pos : ThreeOr.capGraph.drawingPosition (placedClause c) label = a :=
    Option.some.inj ((drawing_getElem?_eq_drawingPosition (placedClause_planar c)
      ThreeOr.capGraph_vertices hlabel).symm.trans (placedClause_terminal_lookup c exit))
  exact capRoute_contact_at_vertex c i hlabel pos hit

/-- A cap route containing a literal pin meets it at an endpoint of the oriented route. -/
theorem capRoute_contact_at_arm (c : ℕ) (i : Fin ThreeOr.capGraph.edges.length)
    (literal : Fin 3) (upper : Bool) :
    let r := (Graph.OrthogonalDrawing.sourceRoute ThreeOr.capGraph (placedClause c) i.val).reverse
    let a : Point := (-1, laneHeight (3 * c + literal.val) upper)
    realPoint a ∈ support r → r.head? = some a ∨ r.getLast? = some a :=
  capRoute_contact_at_vertex c i (clauseArm_label_lt literal upper)
    (placedClause_arm_position c literal upper)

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

/-- The only arc leaving a relay exit goes to the next label in the numbered graph. -/
theorem mem_directedGraph_relayExit_iff (F : Formula n)
    (station : Fin (relayNames F).length) {y : ℕ} :
    let label := 24 * F.length + 2 * station.val + 1
    (label, y) ∈ (directedGraph F).edges ↔ y = label + 1 := by
  let num := Numbering.baseNumbering F.length (relayNames F).length n
  let label := 24 * F.length + 2 * station.val + 1
  let src : Fin num.size := ⟨label, by
    have h := station.isLt
    rw [Numbering.base_size]
    dsimp only [label]
    omega⟩
  obtain ⟨basic, next, disabled⟩ := Numbering.baseRelayBridge_basic
    (m := F.length) (n := n) station
  exact mem_directedGraph_odd_base_slot_iff F src (by dsimp only [src, label]; omega)
    basic next disabled

private theorem relayExit_next (F : Formula n) (source target : Fin (relayNames F).length)
    (next : source.val + 1 = target.val) :
    (24 * F.length + 2 * source.val + 1, 24 * F.length + 2 * target.val) ∈
      (directedGraph F).edges := by
  have edge := (mem_directedGraph_relayExit_iff F source).mpr rfl
  change (24 * F.length + 2 * source.val + 1, 24 * F.length + 2 * source.val + 1 + 1) ∈
    _ at edge
  rwa [show 24 * F.length + 2 * source.val + 1 + 1 = 24 * F.length + 2 * target.val
    by omega] at edge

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
  let lo : Fin (orderAt F (j.val + 1)).length := ⟨lane, by rw [orderAt_length]; omega⟩
  let hi : Fin (orderAt F (j.val + 1)).length := ⟨lane + 1, by
    rw [orderAt_length]
    exact adjacent⟩
  let station (k : Fin (orderAt F (j.val + 1)).length) :=
    relayId F j (orderAt F (j.val + 1))[k.val]
  have a := relayId_atLane F j lo
  have b := relayId_atLane F j hi
  change (station lo).val = _ at a
  change (station hi).val = _ at b
  have loVal : lo.val = lane := rfl
  have hiVal : hi.val = lane + 1 := rfl
  have draw (source target : Fin (orderAt F (j.val + 1)).length) (rank : ℕ)
      (atSource : (station source).val = rank) (atTarget : (station target).val = rank + 1) :
      let u := 24 * F.length + 2 * rank + 1
      (u, u + 1) ∈ (directedGraph F).edges ∧
        (gridVertexPositions F)[u]? =
          some (relayPoint j.val source.val ((j.val % 2 == 0) != true)) ∧
        (gridVertexPositions F)[u + 1]? =
          some (relayPoint j.val target.val ((j.val % 2 == 0) != false)) := by
    have edge := relayExit_next F (station source) (station target) (by omega)
    have p := relayLane_position F j source true
    have q := relayLane_position F j target false
    change (gridVertexPositions F)[24 * F.length + 2 * (station source).val + 1]? = _ at p
    change (gridVertexPositions F)[24 * F.length + 2 * (station target).val]? = _ at q
    dsimp only at edge ⊢
    rw [atSource, atTarget] at edge
    rw [atSource] at p
    rw [atTarget] at q
    have idx : 24 * F.length + 2 * (rank + 1) = 24 * F.length + 2 * rank + 1 + 1 := by omega
    rw [idx] at edge q
    exact ⟨edge, p, q⟩
  dsimp only
  by_cases down : j.val % 2 = 0
  · simp only [down, ite_true, loVal, hiVal] at a b
    simp only [down, ite_true]
    simpa [relayBridge, hiVal, loVal, down] using draw hi lo _ b (by omega)
  · simp only [down, ite_false, loVal, hiVal] at a b
    simp only [down, ite_false]
    have parity : (j.val % 2 == 0) = false := beq_eq_false_iff_ne.mpr down
    simpa [relayBridge, hiVal, loVal, parity] using draw lo hi _ a (by omega)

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
  have positive : 0 < lanes := by
    have h := nextColumn.trans_le (columns_eq F).le
    dsimp only [lanes]
    omega
  have rowLt : row < lanes := by
    dsimp only [row]
    split <;> omega
  let a : Fin (orderAt F (j.val + 1)).length := ⟨row, by
    rw [orderAt_length]
    exact rowLt⟩
  let b : Fin (orderAt F (k.val + 1)).length := ⟨row, by
    rw [orderAt_length]
    exact rowLt⟩
  let source := relayId F j (orderAt F (j.val + 1))[a.val]
  let target := relayId F k (orderAt F (k.val + 1))[b.val]
  have alternate : (k.val % 2 == 0) = !down := successor_column_parity j.val
  have ranks : source.val + 1 = (j.val + 1) * lanes ∧
      target.val = (j.val + 1) * lanes := by
    have ha := relayId_atLane F j a
    have hb := relayId_atLane F k b
    change source.val = j.val * lanes +
      (if j.val % 2 = 0 then lanes - 1 - row else row) at ha
    change target.val = (j.val + 1) * lanes +
      (if k.val % 2 = 0 then lanes - 1 - row else row) at hb
    have before : j.val % 2 = 0 ↔ down = true := beq_iff_eq.symm
    have after : k.val % 2 = 0 ↔ (!down) = true := beq_iff_eq.symm.trans
      (congrArg (· = true) alternate).to_iff
    simp only [before] at ha
    simp only [after, Nat.add_mul, Nat.one_mul] at hb
    simp only [Nat.add_mul, Nat.one_mul]
    cases h : down <;> simp [row, h] at ha hb <;> exact ⟨by omega, by omega⟩
  have sourceLabel : 24 * F.length + 2 * source.val + 1 =
      24 * F.length + 2 * ((j.val + 1) * lanes) - 1 := by omega
  have targetLabel : 24 * F.length + 2 * target.val =
      24 * F.length + 2 * ((j.val + 1) * lanes) := by rw [ranks.2]
  have edge := relayExit_next F source target (ranks.1.trans ranks.2.symm)
  rw [sourceLabel, targetLabel] at edge
  refine ⟨edge, ?_, ?_⟩
  · rw [(relayTurn_endpoints j.val lanes down).1]
    have h := relayLane_position F j a true
    change (gridVertexPositions F)[24 * F.length + 2 * source.val + 1]? = _ at h
    rw [Bool.bne_true, sourceLabel] at h
    exact h
  · rw [(relayTurn_endpoints j.val lanes down).2]
    have h := relayLane_position F k b false
    change (gridVertexPositions F)[24 * F.length + 2 * target.val]? = _ at h
    rw [alternate, Bool.bne_false, targetLabel] at h
    exact h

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
    have h := List.length_pos_iff.mpr nonempty
    omega⟩
  let station := relayId F (lastCol F) (grouped F)[lane.val]
  let label := 24 * F.length + 2 * (relayNames F).length
  have last : station.val = (relayNames F).length - 1 := relayId_final_first F nonempty
  have hlen := station.isLt
  have source : 24 * F.length + 2 * station.val + 1 = relayToStationsSource F := by
    dsimp only [relayToStationsSource]
    omega
  have dest : 24 * F.length + 2 * station.val + 1 + 1 = label := by
    dsimp only [label]
    omega
  have edge := (mem_directedGraph_relayExit_iff F station).mpr rfl
  change (24 * F.length + 2 * station.val + 1, 24 * F.length + 2 * station.val + 1 + 1) ∈
    _ at edge
  rw [dest, source] at edge
  refine ⟨edge, ?_, ?_⟩
  · rw [(relayToStations_endpoints F).1]
    have p := gridVertexPositions_relay F station true
    change (gridVertexPositions F)[24 * F.length + 2 * station.val + 1]? =
      some (relayStationPoint F station true) at p
    rw [source, relayStationPoint_final F lane true] at p
    exact p
  · rw [(relayToStations_endpoints F).2]
    exact gridVertexPositions_rail F ⟨0, by omega⟩ false

private theorem columnPatch_port_injective (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) :
    Function.Injective (columnPatch F j i).instruction.port := by
  let op := (columnPatch F j i).instruction
  have mem : op ∈ routedProgram F := by
    rw [← placedPatches_instructions]
    exact List.mem_map_of_mem (columnPatch_mem F j i)
  have nodup := routedProgram_ports_nodup F mem
  intro u v eq
  exact Fin.ext ((List.Nodup.getElem_inj_iff nodup).mp eq)

private theorem columnPatch_port_lane (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) (port : Fin (columnPatch F j i).instruction.portCount) :
    let piece := (column F j)[i.val]
    ∃ lane : Fin piece.before.length, ∃ east : Bool,
      (columnPatch F j i).instruction.port port = columnLaneTag F j i lane east := by
  let piece := (column F j)[i.val]
  let tag := (columnPatch F j i).instruction.port port
  have mem : tag ∈ (pieceOp (j.val % 2 == 0) (spanLink F j) piece).ports :=
    List.getElem_mem port.isLt
  have ports := pieceOp_ports_perm (j.val % 2 == 0) (spanLink F j) piece
  obtain ⟨o, ho, hit⟩ := List.mem_flatMap.mp (ports.mem_iff.mp mem)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with hit | hit
  · obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp ho
    exact ⟨⟨k, hk⟩, false, hit.trans (congrArg (fun a => (spanLink F j a).1) eq).symm⟩
  · have afterMem (q : ColumnPiece (Occurrence F)) : o ∈ q.before → o ∈ q.after := by
      cases q <;> simp [ColumnPiece.before, ColumnPiece.after, or_comm]
    have inAfter := afterMem piece ho
    obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp inAfter
    refine ⟨⟨k, by rwa [piece.after_length] at hk⟩, true, ?_⟩
    exact hit.trans (congrArg (fun a => (spanLink F j a).2) eq).symm

/-- The clause-to-column path at a tagged port, in either direction, is a joined wall arm. -/
theorem ColumnArmJoin.exists_clause (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) (c : Fin F.length) (literal : Fin 3)
    (port : Fin (columnPatch F j i).instruction.portCount)
    (tag : (columnPatch F j i).instruction.port port = (.literal c literal, false))
    (exit : Bool) :
    let tile := columnPatch F j i
    let arm := clauseArm c.val literal exit
    ∃ a : ColumnArmJoin F,
      (if exit then (tile.exitArc port).route ++ arm.reverse.tail
        else arm ++ (tile.entryArc port).route.tail) = a.route := by
  obtain ⟨lane, east, atLane⟩ := columnPatch_port_lane F j i port
  have slot := atLane.symm.trans tag
  cases east
  case true =>
    have relay := columnLaneTag_relay F j j true (by simp) i lane
    rw [relay] at slot
    cases slot
  case false =>
    let occurrence := ((column F j)[i.val].before)[lane.val]
    have branch : prior F j occurrence = .literal c literal := congrArg Prod.fst slot
    have first : j.val = 0 := by
      by_contra nonzero
      rw [prior, dite_eq_right nonzero] at branch
      cases branch
    rw [prior, dite_eq_left first] at branch
    have sameOccurrence : occurrence = (c, literal) :=
      Prod.ext (Base.Branch.literal.inj branch).1 (Base.Branch.literal.inj branch).2
    have atRow := (column_ports_at F j i lane).1
    change (orderAt F j.val)[columnLane F j i.val + lane.val]? =
      ((column F j)[i.val].before)[lane.val]? at atRow
    rw [first, List.getElem?_eq_getElem lane.isLt] at atRow
    have atOccurrence := atRow.trans (congrArg some sameOccurrence)
    have rowLt : columnLane F j i.val + lane.val < (orderAt F 0).length := by
      rw [orderAt_length]
      exact columnLane_lt F j i lane
    have literalLt : 3 * c.val + literal.val < (orderAt F 0).length := by
      rw [orderAt_length]
      have := c.isLt
      have := literal.isLt
      omega
    have atLiteral := orderAt_initial_lane F c literal
    rw [List.getElem?_eq_getElem rowLt] at atOccurrence
    rw [List.getElem?_eq_getElem literalLt] at atLiteral
    have align := (List.Nodup.getElem_inj_iff (orderAt_nodup F 0)).mp
      (Option.some.inj (atOccurrence.trans atLiteral.symm))
    obtain ⟨port', atPort, wall⟩ := columnPatch_clause_port F j first i lane c literal align exit
    have same := columnPatch_port_injective F j i (atPort.trans tag.symm)
    subst port'
    let a : ColumnArmJoin F := ⟨j, i, port, exit, .clause c literal exit, wall⟩
    refine ⟨a, ?_⟩
    rw [a.route_eq]
    dsimp only [a]
    rw [ColumnArm.route_clause, List.reverse_reverse]

/-- The relay-to-column path at a tagged port, in either direction, is a joined wall arm. -/
theorem ColumnArmJoin.exists_relay (F : Formula n) (j k : Fin (columns F)) (east : Bool)
    (adjacent : j.val = k.val + (if east then 0 else 1))
    (i : Fin (column F j).length) (lane : Fin ((column F j)[i.val].before).length)
    (port : Fin (columnPatch F j i).instruction.portCount)
    (tag : (columnPatch F j i).instruction.port port = columnLaneTag F j i lane east)
    (exit : Bool) :
    let tile := columnPatch F j i
    let arm := relayArm k.val (columnLane F j i.val + lane.val) ((k.val % 2 == 0) != exit) !east
    ∃ a : ColumnArmJoin F,
      (if exit then (tile.exitArc port).route ++ arm.tail
        else arm.reverse ++ (tile.entryArc port).route.tail) = a.route := by
  obtain ⟨port', atPort, wall⟩ := columnPatch_relay_port F j k east exit adjacent i lane
  have same := columnPatch_port_injective F j i
    (atPort.trans ((columnLaneTag_relay F j k east adjacent i lane).symm.trans tag.symm))
  subst port'
  let a : ColumnArmJoin F :=
    ⟨j, i, port, exit, .relay k (columnLane F j i.val + lane.val) ((k.val % 2 == 0) != exit)
      !east, wall⟩
  refine ⟨a, ?_⟩
  rw [a.route_eq]
  dsimp only [a]
  rw [ColumnArm.route_relay]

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
    have adjacent : j.val = k.val + (if east then 0 else 1) := rfl
    let laneIndex := row.cast (orderAt_length F (k.val + 1))
    obtain ⟨i, lane, align⟩ := columnLane_exists F j laneIndex
    change columnLane F j i.val + lane.val = row.val at align
    obtain ⟨port, tag, orthogonal, simple, trace, internal, _, start, finish, _, dest⟩ :=
      relayArm_draws_arc F j k east false adjacent i lane
    dsimp only at orthogonal simple trace start finish dest ⊢
    simp only [Bool.false_eq_true, ite_false, Bool.bne_false, Bool.toNat_false, Nat.add_zero]
      at orthogonal simple trace start finish
    have target := dest rfl
    simp only [align] at target
    refine ⟨_, orthogonal, simple, by simpa [align] using start.symm,
      by simpa [align, target] using finish.symm,
      .columnArm j k east adjacent i lane port ⟨?_, ?_⟩ trace⟩
    · simpa only [align] using tag
    · exact tag.trans (columnLaneTag_relay F j k east adjacent i lane).symm
  · cases east
    · have notNext : ¬k.val + 1 < columns F := adjoining
      have last : k.val + 1 = columns F := by
        have := k.isLt
        omega
      have final : k = lastCol F := Fin.ext (Nat.succ.inj (last.trans (lastCol_succ F).symm))
      subst k
      let lane := row.cast (congrArg List.length (orderAt_lastCol F))
      have read : (orderAt F ((lastCol F).val + 1))[row.val] = (grouped F)[lane.val] :=
        List.getElem_of_eq (orderAt_lastCol F) row.isLt
      obtain ⟨orthogonal, simple, _, internal, _, start, finish, dest⟩ :=
        fanRelayLinkRoute_draws_arc F lane false
      dsimp only at start finish dest ⊢
      have target := dest rfl
      rw [read, target]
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
  let u := 24 * F.length + 2 * station.val + 1
  have count : (relayNames F).length = columns F * lanes := relay_count F
  have bound : station.val < columns F * lanes := count ▸ station.isLt
  have pos : 0 < lanes := by
    by_contra! zero
    have h : lanes = 0 := by omega
    simp [h] at bound
  have nonempty : F ≠ [] := by
    intro empty
    simp [lanes, empty] at pos
  let j : Fin (columns F) := ⟨station.val / lanes, (Nat.div_lt_iff_lt_mul pos).mpr bound⟩
  let row := station.val % lanes
  have rowLt : row < lanes := Nat.mod_lt _ pos
  have split : j.val * lanes + row = station.val := by
    simpa only [Nat.add_comm, Nat.mul_comm, j, row] using Nat.mod_add_div station.val lanes
  by_cases inner : row + 1 < lanes
  · let down := j.val % 2 = 0
    let lane := if down then lanes - 2 - row else row
    have near : lane + 1 < lanes := by unfold lane; split <;> omega
    let rank := j.val * lanes + (if down then lanes - 1 - (lane + 1) else lane)
    have rankEq : rank = station.val := by
      dsimp only [rank, lane]
      by_cases h : down
      · simp only [h, ite_true]
        omega
      · simpa only [h, ite_false] using split
    let physical := relayBridge j.val lane
    have draws := relayBridge_draws_arc F j lane near
    change (24 * F.length + 2 * rank + 1, 24 * F.length + 2 * rank + 1 + 1) ∈ _ ∧
      (if down then
        (gridVertexPositions F)[24 * F.length + 2 * rank + 1]? = physical.getLast? ∧
          (gridVertexPositions F)[24 * F.length + 2 * rank + 1 + 1]? = physical.head?
      else
        (gridVertexPositions F)[24 * F.length + 2 * rank + 1]? = physical.head? ∧
          (gridVertexPositions F)[24 * F.length + 2 * rank + 1 + 1]? = physical.getLast?) at draws
    rw [rankEq] at draws
    have ⟨orthogonal, simple⟩ := relayBridge_valid j.val lane
    have family := RelaySourceRoute.bridge (F := F) (station := station) j lane near rankEq.symm
    by_cases h : down
    · rw [ite_eq_left h] at draws family
      exact ⟨physical.reverse, draws.1, (isOrthogonal_reverse_iff _).mpr orthogonal,
        (isSimple_reverse_iff _).mpr simple, draws.2.1.trans List.head?_reverse.symm,
        draws.2.2.trans List.getLast?_reverse.symm, family⟩
    · rw [ite_eq_right h] at draws family
      exact ⟨physical, draws.1, orthogonal, simple, draws.2.1, draws.2.2, family⟩
  · have finalLane : station.val + 1 = (j.val + 1) * lanes := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    by_cases next : j.val + 1 < columns F
    · have h := relayTurn_draws_arc F j next
      dsimp only at h
      change (24 * F.length + 2 * ((j.val + 1) * lanes) - 1,
        24 * F.length + 2 * ((j.val + 1) * lanes)) ∈ _ ∧ _ at h
      have label : 24 * F.length + 2 * ((j.val + 1) * lanes) = u + 1 := by
        dsimp only [u]
        omega
      rw [label, Nat.add_sub_cancel] at h
      have valid := relayTurn_valid j.val lanes (j.val % 2 == 0)
      exact ⟨_, h.1, valid.1, valid.2, h.2.1, h.2.2, .turn j next finalLane⟩
    · have last : j.val + 1 = columns F := by have := j.isLt; omega
      rw [last, ← count] at finalLane
      have label : 24 * F.length + 2 * (relayNames F).length = u + 1 := by
        dsimp only [u]
        omega
      have h := relayToStations_draws_arc F nonempty
      dsimp only at h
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
    let source := Base.vertex (n := n) (.relay station : Name F)
    obtain ⟨east, _, dest, _⟩ := mem_directedGraph_base_source_cases F source (y := y) (by
      dsimp only [source]
      rw [Numbering.encode_baseVertex]
      exact edge)
    obtain ⟨j, lane, stationEq⟩ := relayId_exists_lane F station
    have draws := relayEntry_draws_slot F j lane east
    dsimp only [source] at dest
    dsimp only at draws
    rwa [stationEq, dest] at draws
  · obtain ⟨route, _, orthogonal, simple, start, finish, family⟩ := relayExit_draws_arc F station
    have target := (mem_directedGraph_relayExit_iff F station).mp edge
    exact ⟨route, orthogonal, simple, start.symm, target.symm ▸ finish.symm, family⟩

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
  let j : Fin (columns F) := ⟨0, by rw [columns_eq]; omega⟩
  let lane : Fin (orderAt F (j.val + 1)).length := ⟨3 * F.length - 1, by
    rw [orderAt_length]
    omega⟩
  have last : c.val + 1 = F.length := by change F.length - 1 + 1 = F.length; omega
  have arc := mem_directedGraph_clauseExit F c
  rw [last] at arc
  obtain ⟨start, finish⟩ := clauseTurn_endpoints c.val
  refine ⟨arc, (clauseTerminal_position F c true).trans start.symm, ?_⟩
  · have station := relayId_atLane F j lane
    change (relayId F j (orderAt F 1)[lane.val]).val =
      0 * (3 * F.length) + (if 0 % 2 = 0 then 3 * F.length - 1 - lane.val else lane.val)
      at station
    have idx : (relayId F j (orderAt F 1)[lane.val]).val = 0 := by
      rw [station]
      simp only [Nat.zero_mul, Nat.zero_mod, ite_true, Nat.zero_add]
      change 3 * F.length - 1 - (3 * F.length - 1) = 0
      omega
    have h := relayLane_position F j lane false
    change (gridVertexPositions F)[24 * F.length +
      2 * (relayId F j (orderAt F 1)[lane.val]).val + 0]? =
      some (relayPoint 0 lane.val true) at h
    simp only [idx, Nat.mul_zero, Nat.add_zero] at h
    have row : lane.val = 3 * c.val + 2 := by
      change 3 * F.length - 1 = 3 * (F.length - 1) + 2
      omega
    rw [row] at h
    exact h.trans finish.symm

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
  · have mem : (u.val, v.val) ∈ ThreeOr.capGraph.edges := by
      rw [ThreeOr.capGraph_edges]
      exact List.mem_flatMap.mpr ⟨u, List.mem_finRange _, List.mem_map.mpr ⟨v, arc, rfl⟩⟩
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    have h := (clauseCapRoute_draws_arc F c ⟨i, hi⟩).2
    dsimp only at h
    rw [eq] at h
    rw [← dest] at h
    obtain ⟨orthogonal, simple, start, finish, _⟩ := h
    exact ⟨_, orthogonal, simple, start, finish, .cap u ⟨i, hi⟩ (congrArg Prod.fst eq)⟩
  · by_cases next : c.val + 1 < F.length
    · have ⟨_, start, finish⟩ := clauseBridge_draws_arc F c next
      exact ⟨_, (clauseBridge_valid c.val).1, (clauseBridge_valid c.val).2, start.symm,
        finish.symm, .bridge next⟩
    · have last : c.val + 1 = F.length := by have := c.isLt; omega
      have nonempty : F ≠ [] := List.length_pos_iff.mp (Nat.zero_lt_of_lt c.isLt)
      have ⟨_, start, finish⟩ := clauseTurn_draws_arc F nonempty
      have index : F.length - 1 = c.val := by omega
      rw [index] at start finish
      rw [last]
      exact ⟨_, (clauseTurn_valid _).1, (clauseTurn_valid _).2, start.symm,
        finish.symm, .turn last⟩
  · obtain ⟨j, i, lane, first, align⟩ := clauseLane_exists F c literal
    obtain ⟨port, tag, orthogonal, simple, trace, internal, _, start, finish, number⟩ :=
      clauseArm_draws_arc F j first i lane c literal align false
    have same : internal = y := (number rfl).symm.trans dest
    simp only [Bool.false_eq_true, ite_false] at orthogonal simple trace
    refine ⟨_, orthogonal, simple, ?_, ?_, .arm literal j first i lane align port tag trace⟩
    · simpa only [Bool.toNat_false, Nat.add_zero, Bool.false_eq_true, ite_false] using start.symm
    · simpa only [Bool.false_eq_true, ite_false, ← same] using finish.symm

/-- A bridge between successive signed stations draws the unpatched basic exit
arc in the exact numbered output. -/
theorem variableBridge_draws_arc (F : Formula n) (i : Fin (n + 1)) (positive : Bool)
    (next : i.val < n ∨ positive = true) :
    let rank := 2 * i.val + (!positive).toNat
    let label := 24 * F.length + 2 * (relayNames F).length + 2 * rank + 1
    (label, label + 1) ∈ (directedGraph F).edges ∧
      (gridVertexPositions F)[label]? = (variableBridge F rank).head? ∧
      (gridVertexPositions F)[label + 1]? = (variableBridge F rank).getLast? ∧
      ∀ y, (label, y) ∈ (directedGraph F).edges → y = label + 1 := by
  let rank := 2 * i.val + (!positive).toNat
  let label := 24 * F.length + 2 * (relayNames F).length + 2 * rank + 1
  let num := Numbering.baseNumbering F.length (relayNames F).length n
  have hrank : rank < 2 * n + 1 := by
    have hi := i.isLt
    have hbool : (!positive).toNat ≤ 1 := by cases positive <;> decide
    rcases next with h | rfl
    · dsimp only [rank]
      omega
    · change 2 * i.val + 0 < 2 * n + 1
      omega
  let src : Fin num.size := ⟨label, by rw [Numbering.base_size]; dsimp only [label]; omega⟩
  obtain ⟨enabled, dest, disabled⟩ := Numbering.baseVariableBridge_basic
    (m := F.length) (r := (relayNames F).length) i positive next
  have edges (y : ℕ) := mem_directedGraph_odd_base_slot_iff F src
    (by dsimp only [src, label]; omega) (y := y) enabled dest disabled
  refine ⟨(edges _).mpr rfl, ?_, ?_, fun y => (edges y).mp⟩
  · exact gridVertexPositions_rail F ⟨rank, by omega⟩ true
  · have h := gridVertexPositions_rail F ⟨rank + 1, by omega⟩ false
    have index : label + 1 =
        24 * F.length + 2 * (relayNames F).length + 2 * (rank + 1) + 0 := by
      dsimp only [label]
      omega
    change (gridVertexPositions F)[label + 1]? = some (variableRailPoint F (rank + 1) false)
    rw [index]
    exact h

/-- A host-cycle bridge stays disjoint from a joined link inside one variable fan. -/
theorem variableBridge_disjoint_fanTileLinkRoute (F : Formula n) (rank : ℕ)
    {a b : Fin (grouped F).length} (hab : a < b)
    (same : target F (grouped F)[a.val] = target F (grouped F)[b.val]) :
    Disjoint (support (variableBridge F rank)) (support (fanTileLinkRoute F a b)) := by
  obtain ⟨x, hx, sx⟩ := (fanVariableExitArc F a).supporting_route
  obtain ⟨y, hy, sy⟩ := (fanVariableEntryArc F b).supporting_route
  rw [fanTileLinkRoute_support, sx, sy, Set.disjoint_union_right, Set.disjoint_union_right]
  exact ⟨⟨variableBridge_disjoint_tile F rank a hx,
    variableBridge_disjoint_fanRail F rank hab same⟩, variableBridge_disjoint_tile F rank b hy⟩

/-- The source label of the closing arc is the final spare station's exit. -/
abbrev hostReturnSource (F : Formula n) : ℕ :=
  24 * F.length + 2 * (relayNames F).length + 4 * n + 3

/-- The return route draws the last spare station's arc back to label zero.
With no clauses, label zero belongs to the first variable or spare station. -/
theorem hostReturn_draws_arc (F : Formula n) :
    let label := hostReturnSource F
    (label, 0) ∈ (directedGraph F).edges ∧
      (gridVertexPositions F)[label]? = (hostReturn F).head? ∧
      (gridVertexPositions F)[0]? = (hostReturn F).getLast? ∧
      ∀ y, (label, y) ∈ (directedGraph F).edges → y = 0 := by
  let num := Numbering.baseNumbering F.length (relayNames F).length n
  let label := hostReturnSource F
  have size : num.size = label + 1 := Numbering.base_size _ _ _
  let src : Fin num.size := ⟨num.size - 1, by omega⟩
  obtain ⟨enabled, dest, disabled⟩ := Numbering.baseReturn_basic F.length (relayNames F).length n
  have source : src.val = label := by dsimp only [src]; omega
  have odd : src.val % 2 = 1 := by rw [source]; dsimp only [label, hostReturnSource]; omega
  have edges (y : ℕ) : (label, y) ∈ (directedGraph F).edges ↔ y = 0 := by
    rw [← source]
    exact mem_directedGraph_odd_base_slot_iff F src odd enabled dest disabled
  refine ⟨(edges _).mpr rfl, ?_, ?_, fun y => (edges y).mp⟩
  · rw [(hostReturn_endpoints F).1]
    have h := gridVertexPositions_rail F ⟨2 * n + 1, by omega⟩ true
    have idx : label = 24 * F.length + 2 * (relayNames F).length + 2 * (2 * n + 1) + 1 := by
      dsimp only [label, hostReturnSource]
      omega
    change (gridVertexPositions F)[label]? = _
    rw [idx]
    exact h
  · rw [(hostReturn_endpoints F).2]
    cases F with
    | nil =>
      have h := gridVertexPositions_rail ([] : Formula n) ⟨0, by omega⟩ false
      simpa [relay_count] using h
    | cons c cs =>
      exact clauseTerminal_position (c :: cs) ⟨0, by simp⟩ false

/-- Every arc from either vertex of a signed variable or spare station has a simple
directed orthogonal route. The entry uses its complement, fan or rail, and the exit
continues along the host bridge or returns to the first station. -/
theorem signedVariableSource_draws_arc (F : Formula n) (v : Fin (n + 1))
    (positive exit : Bool) {y : ℕ}
    (edge : (Numbering.branchNumber
      (Base.signedVariable (m := F.length) (r := (relayNames F).length) v positive) + exit.toNat,
      y) ∈ (directedGraph F).edges) :
    let source := Numbering.branchNumber
      (Base.signedVariable (m := F.length) (r := (relayNames F).length) v positive) + exit.toNat
    ∃ route : Route, IsOrthogonal route ∧ IsSimple route ∧
      route.head? = (gridVertexPositions F)[source]? ∧
      route.getLast? = (gridVertexPositions F)[y]? ∧
      SignedVariableSourceRoute F v positive exit route := by
  cases exit
  · simpa only [Bool.toNat_false, Nat.add_zero] using
      signedVariableEntry_draws_arc F v positive edge
  · dsimp only
    simp only [Numbering.branchNumber_signedVariable, Bool.toNat_true] at edge ⊢
    by_cases next : v.val < n ∨ positive = true
    · obtain ⟨_, start, finish, unique⟩ := variableBridge_draws_arc F v positive next
      rw [unique y edge]
      exact ⟨_, (variableBridge_valid F _).1, (variableBridge_valid F _).2,
        start.symm, finish.symm, .bridge next⟩
    · have last : v.val = n := by
        have := v.isLt
        omega
      have negative : positive = false := by
        cases positive
        · rfl
        · exact (next (Or.inr rfl)).elim
      have label : 24 * F.length + 2 * (relayNames F).length +
          2 * (2 * v.val + (!positive).toNat) + 1 =
          hostReturnSource F := by
        simp only [hostReturnSource, last, negative, Bool.not_false, Bool.toNat_true]
        omega
      rw [label] at edge ⊢
      obtain ⟨_, start, finish, unique⟩ := hostReturn_draws_arc F
      rw [unique y edge]
      exact ⟨_, (hostReturn_valid F).1, (hostReturn_valid F).2,
        start.symm, finish.symm, .returnArc last negative⟩

/-- A column tile's outgoing routes, indexed by the numbered internal source offset. -/
inductive ColumnTileSourceRoute (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) :
    Fin (Numbering.added (columnPatch F j i).instruction) → Route → Prop
  /-- An internal route follows the oriented template arc within the tile. -/
  | internal (u v : Fin (Numbering.added (columnPatch F j i).instruction))
      (arc : (columnPatch F j i).Arc
        (patchTerminalCount (columnPatch F j i).instruction + u.val)
        (patchTerminalCount (columnPatch F j i).instruction + v.val)) :
      ColumnTileSourceRoute F j i u arc.route
  /-- The west port of a first-column tile follows its literal arm to the clause cap. -/
  | clause (port : Fin (columnPatch F j i).instruction.portCount)
      (lane : Fin ((column F j)[i.val].before).length) (c : Fin F.length) (literal : Fin 3)
      (first : j.val = 0) (align : columnLane F j i.val + lane.val = 3 * c.val + literal.val)
      (tag : (columnPatch F j i).instruction.port port = (.literal c literal, false))
      (trace : let stub := ((columnPatch F j i).exitArc port).route
        let arm := clauseArm c.val literal true
        support (stub ++ arm.reverse.tail) = support arm ∪ support stub) :
      ColumnTileSourceRoute F j i ((columnPatch F j i).instruction.exitOffset port)
        (((columnPatch F j i).exitArc port).route ++ (clauseArm c.val literal true).reverse.tail)
  /-- Any other port follows its wall arm to the adjoining relay. -/
  | relay (port : Fin (columnPatch F j i).instruction.portCount)
      (lane : Fin ((column F j)[i.val].before).length) (k : Fin (columns F)) (east : Bool)
      (adjacent : j.val = k.val + (if east then 0 else 1))
      (tag : (columnPatch F j i).instruction.port port = columnLaneTag F j i lane east)
      (trace : let stub := ((columnPatch F j i).exitArc port).route
        let arm := relayArm k.val (columnLane F j i.val + lane.val) ((k.val % 2 == 0) != true) !east
        support (stub ++ arm.tail) = support arm ∪ support stub) :
      ColumnTileSourceRoute F j i ((columnPatch F j i).instruction.exitOffset port)
        (((columnPatch F j i).exitArc port).route ++
          (relayArm k.val (columnLane F j i.val + lane.val) ((k.val % 2 == 0) != true) !east).tail)

private theorem placedInternal_disjoint_of_arm_bound {F : Formula n}
    {tile : PlacedPatch (Name F)} (mem : tile ∈ placedPatches F) {u v : ℕ}
    (arc : tile.Arc (patchTerminalCount tile.instruction + u)
      (patchTerminalCount tile.instruction + v))
    {arm : Route} (west : ∀ p ∈ support arm, p.1 ≤ 282 * (F.length : ℝ) + 47)
    (column : ∀ (j : Fin (columns F)) (i : Fin (Layout.column F j).length)
      (r : (columnPatch F j i).Arc (patchTerminalCount (columnPatch F j i).instruction + u)
        (patchTerminalCount (columnPatch F j i).instruction + v)),
      Disjoint (support arm) (support r.route)) :
    Disjoint (support arm) (support arc.route) := by
  rcases placedPatches_cases F mem with ⟨j, i, rfl⟩ | ⟨lane, rfl⟩ | ⟨w, rfl⟩
  · exact column j i arc
  · have h := lane.isLt.trans_le (grouped_length F).le
    have present : 1 ≤ F.length := by omega
    refine arc.disjoint_of_supporting_routes fun _ hr =>
      Set.disjoint_left.mpr fun p ha ht => ?_
    cast_linarith only [west p ha, (placedFanTile_support_bounds F lane hr ht).1.1, present]
  · refine arc.disjoint_of_supporting_routes fun _ hr =>
      Set.disjoint_left.mpr fun p ha ht => ?_
    have lower := (variableComplement_bounds F w hr ht).1.1
    rw [variableRailPoint_column] at lower
    cast_linarith only [west p ha, lower, Nat.zero_le F.length]

private theorem clauseArm_disjoint_internal {F : Formula n}
    {tile : PlacedPatch (Name F)} (mem : tile ∈ placedPatches F) {u v : ℕ}
    (r : tile.Arc (patchTerminalCount tile.instruction + u)
      (patchTerminalCount tile.instruction + v))
    (c : Fin F.length) (literal : Fin 3) (upper : Bool) :
    Disjoint (support (clauseArm c.val literal upper)) (support r.route) := by
  refine placedInternal_disjoint_of_arm_bound mem r ?_ ?_
  · intro p hp
    linarith [(clauseArm_support hp).2.2, Nat.cast_nonneg (α := ℝ) F.length]
  · intro k l arc
    refine Set.disjoint_left.mpr fun _ ha hr => ?_
    obtain ⟨pin, _, incident, _, _⟩ := clauseArm_columnArc_contact F c literal upper k l arc ha hr
    exact terminal_not_incident_internal pin upper u v incident

private theorem relayArm_disjoint_internal {F : Formula n}
    {tile : PlacedPatch (Name F)} (mem : tile ∈ placedPatches F) {u v : ℕ}
    (r : tile.Arc (patchTerminalCount tile.instruction + u)
      (patchTerminalCount tile.instruction + v))
    (gap : Fin (columns F)) (lane : ℕ) (upper east : Bool) :
    Disjoint (support (relayArm gap.val lane upper east)) (support r.route) := by
  refine placedInternal_disjoint_of_arm_bound mem r ?_ ?_
  · intro p hp
    have hm := gap.isLt.trans_le (columns_eq F).le
    have bound : gap.val ≤ 6 * F.length := by omega
    have right := (relayArm_bounds hp).2.1
    cases east <;> simp only [ite_true, Bool.false_eq_true, ite_false] at right <;>
      cast_linarith only [right, bound]
  · intro k l arc
    refine Set.disjoint_left.mpr fun _ ha hr => ?_
    obtain ⟨_, pin, _, _, incident, _, _⟩ :=
      relayArm_columnArc_contact F gap lane upper east k l arc ha hr
    exact terminal_not_incident_internal pin _ u v incident

/-- A joined wall arm and a wholly internal arc can meet only at the join's
internal endpoint, which must also be an endpoint of the arc. -/
theorem ColumnArmJoin.contact_internal {F : Formula n} (a : ColumnArmJoin F)
    {tile : PlacedPatch (Name F)} (mem : tile ∈ placedPatches F) {u v : ℕ}
    (r : tile.Arc (patchTerminalCount tile.instruction + u)
      (patchTerminalCount tile.instruction + v))
    {p : ℝ × ℝ} (hp : p ∈ support a.route) (hq : p ∈ support r.route) :
    ∃ q : Point, p = realPoint q ∧
      (if a.exit then a.route.head? else a.route.getLast?) = some q ∧
      (r.route.head? = some q ∨ r.route.getLast? = some q) := by
  have away : Disjoint (support a.arm.route) (support r.route) := by
    cases h : a.arm with
    | clause c literal upper =>
      rw [ColumnArm.route_clause, support_reverse]
      exact clauseArm_disjoint_internal mem r c literal upper
    | relay gap lane upper east =>
      rw [ColumnArm.route_relay]
      exact relayArm_disjoint_internal mem r gap lane upper east
  obtain ⟨trace, endpoint, _⟩ := a.route_spec
  rw [trace] at hp
  have stub := hp.resolve_left (fun outside => Set.disjoint_left.mp away outside hq)
  have wall : (if a.exit then (if a.exit then a.wallLabel else a.internalLabel)
      else (if a.exit then a.internalLabel else a.wallLabel)) <
      patchTerminalCount a.tile.instruction := by
    cases a.exit <;> exact patchTerminal_lt a.port _
  obtain ⟨q, point, internal, ends⟩ := placedPatches_stub_contact_internal F
    (columnPatch_mem F a.col a.piece) mem a.stub a.exit wall r stub hq
  exact ⟨q, point, endpoint.trans internal, ends⟩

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
      have bound := j.isLt.trans_le (columns_eq F).le
      omega
    constructor <;> cast_linarith only [hx, hj, Nat.zero_le j.val]
  | turn j next =>
    have hj : j.val + 1 ≤ 6 * F.length := by
      have bound := next.trans_le (columns_eq F).le
      omega
    have positive : 0 < 3 * F.length := by omega
    have h := (relayTurn_bounds positive hp).1
    constructor <;> cast_linarith only [h.1, h.2, hj, Nat.zero_le j.val]

private theorem GridRelayConnector.disjoint_column {F : Formula n} {r : Route}
    (kind : GridRelayConnector F r) (j : Fin (columns F)) (i : Fin (column F j).length)
    {s : Route} (mem : s ∈ (placedTile F j i).routes) :
    Disjoint (support r) (support s) := by
  cases kind with
  | bridge k lane _ =>
    rw [relayBridge_support_oriented]
    exact relayBridge_disjoint_tile F k.val lane j i mem
  | turn k _ => exact relayTurn_disjoint_tile F k.val _ j i mem

/-- A bridge or turn in the relay array is disjoint from each placed tile arc. -/
theorem GridRelayConnector.disjoint_patchArc {F : Formula n} {r : Route}
    (kind : GridRelayConnector F r) {tile : PlacedPatch (Name F)} (mem : tile ∈ placedPatches F)
    {u v : ℕ} (arc : tile.Arc u v) : Disjoint (support r) (support arc.route) := by
  rcases placedPatches_cases F mem with ⟨j, i, rfl⟩ | ⟨lane, rfl⟩ | ⟨v, rfl⟩
  · exact arc.disjoint_of_supporting_routes (fun _ => kind.disjoint_column j i)
  · have h := lane.isLt.trans_le (grouped_length F).le
    have present : 1 ≤ F.length := by omega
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
    | bridge k index near =>
      by_cases down : k.val % 2 = 0
      · simp only [down, ite_true, support_reverse] at hp
        simpa only [down, ite_true, List.head?_reverse, List.getLast?_reverse, or_comm] using
          relayBridge_contact_arm hp hq
      · simp only [down, ite_false] at hp ⊢
        exact relayBridge_contact_arm hp hq
    | turn k next =>
      have bound := next.trans_le (columns_eq F).le
      exact relayTurn_contact_arm (by omega) hp hq

/-- A relay bridge or turn meets a joined column arm only at the arm's outer
endpoint, which must also be an endpoint of the connector. -/
theorem ColumnArmJoin.contact_relayConnector {F : Formula n} (a : ColumnArmJoin F)
    {r : Route} (kind : GridRelayConnector F r) {p : ℝ × ℝ}
    (hp : p ∈ support a.route) (hq : p ∈ support r) :
    p = realPoint a.arm.outer ∧
      (if a.exit then a.route.getLast? else a.route.head?) = some a.arm.outer ∧
      (r.head? = some a.arm.outer ∨ r.getLast? = some a.arm.outer) := by
  obtain ⟨trace, _, endpoint⟩ := a.route_spec
  rw [trace] at hp
  have away := kind.disjoint_patchArc (columnPatch_mem F a.col a.piece) a.stub
  obtain ⟨point, endR⟩ := kind.contact_arm a.arm hq
    (hp.resolve_right (fun atStub => Set.disjoint_left.mp away hq atStub))
  exact ⟨point, endpoint, endR⟩

private theorem fanPatch_split_unique (F : Formula n) (lane : Fin (grouped F).length)
    {before after earlier later : List (PlacedPatch (Name F))}
    (plan : placedPatches F = before ++ fanPatch F lane :: after)
    (other : placedPatches F = earlier ++ fanPatch F lane :: later) :
    before = earlier ∧ after = later := by
  let tile := fanPatch F lane
  let port := fanRelayPort F lane
  have program := congrArg (List.map PlacedPatch.instruction) other
  rw [placedPatches_instructions, List.map_append, List.map_cons] at program
  have once := fanRelayPort_count F lane
  rw [program] at once
  have away := patch_port_avoids_of_unique _ _ tile.instruction port once
  have outside : tile ∉ earlier ++ later := by
    intro mem
    apply away tile.instruction
    · rw [← List.map_append]
      exact List.mem_map_of_mem mem
    · exact List.getElem_mem port.isLt
  have parts := (List.append_cons_inj_of_notMem
    (fun h => outside (List.mem_append_left _ h))
    (fun h => outside (List.mem_append_right _ h))).mp (other.symm.trans plan)
  exact ⟨parts.1.symm, parts.2.2.symm⟩

private theorem tileExit_endpoints_of_unique (F : Formula n)
    (before after : List (PlacedPatch (Name F))) (tile : PlacedPatch (Name F))
    (plan : placedPatches F = before ++ tile :: after)
    (port : Fin tile.instruction.portCount) (tail : Route)
    (once : ((routedProgram F).flatMap Patch.ports).count (tile.instruction.port port) ≤ 1)
    (finish : let t := tile.instruction.port port
      let g := Base.base F.length (relayNames F).length n
      let a := Numbering.baseNumbering F.length (relayNames F).length n
      ((tile.exitArc port).route ++ tail).getLast? =
        (gridVertexPositions F)[(a.encode (g.dest (Base.vertex t.1) t.2)).val]?) :
    let g := Base.base F.length (relayNames F).length n
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let first := patchProgram g Base.vertex (before.map PlacedPatch.instruction)
    let num := Numbering.program g Base.vertex a (before.map PlacedPatch.instruction)
    let offset := a.size + ((before.map PlacedPatch.instruction).map Numbering.added).sum
    let tag := tile.instruction.port port
    let y := (num.encode (first.graph.dest (first.original (Base.vertex tag.1)) tag.2)).val
    let route := (tile.exitArc port).route ++ tail
    route.head? = (gridVertexPositions F)[offset + (tile.instruction.exitOffset port).val]? ∧
      route.getLast? = (gridVertexPositions F)[y]? := by
  let op := tile.instruction
  let arc := tile.exitArc port
  have program := congrArg (List.map PlacedPatch.instruction) plan
  rw [placedPatches_instructions, List.map_append, List.map_cons] at program
  rw [program] at once
  have avoids := patch_port_avoids_of_unique _ _ op port once
  dsimp only
  rw [numbered_prefix_port_dest F _ (op.port port)
    (fun q hq => avoids q (List.mem_append_left _ hq))]
  refine ⟨?_, finish⟩
  rw [List.head?_append, arc.start, Option.some_or]
  exact (gridVertexPositions_patch_internal F before after tile plan (op.exitOffset port)).symm

private theorem columnTileExit_relay (F : Formula n) (j k : Fin (columns F)) (east : Bool)
    (adjacent : j.val = k.val + (if east then 0 else 1))
    (i : Fin (column F j).length) (lane : Fin ((column F j)[i.val].before).length)
    (port : Fin (columnPatch F j i).instruction.portCount)
    (tag : (columnPatch F j i).instruction.port port = columnLaneTag F j i lane east) :
    let tile := columnPatch F j i
    let row : Fin (orderAt F (k.val + 1)).length := ⟨columnLane F j i.val + lane.val, by
      rw [orderAt_length]
      exact columnLane_lt F j i lane⟩
    let o := (orderAt F (k.val + 1))[row.val]
    let arm := relayArm k.val row.val ((k.val % 2 == 0) != true) !east
    let route := (tile.exitArc port).route ++ arm.tail
    IsOrthogonal route ∧ IsSimple route ∧
      support route = support arm ∪ support (tile.exitArc port).route ∧
      ((routedProgram F).flatMap Patch.ports).count (tile.instruction.port port) ≤ 1 ∧
      route.getLast? = (gridVertexPositions F)[24 * F.length + 2 * (relayId F k o).val + 1]? := by
  obtain ⟨p, slot, orthogonal, simple, trace, _, _, _, finish, _, _⟩ :=
    relayArm_draws_arc F j k east true adjacent i lane
  have portEq := columnPatch_port_injective F j i
    (slot.trans ((tag.trans (columnLaneTag_relay F j k east adjacent i lane))).symm)
  subst p
  refine ⟨orthogonal, simple, trace, ?_, finish.symm⟩
  rw [slot]
  exact routedProgram_relay_port_count_le_one F k _ east

/-- Every port exit of a column tile has a simple orthogonal route from its numbered
internal vertex to the slot's prior destination, using the adjoining clause or relay arm. -/
private theorem columnTileExit_draws_arc (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length)
    (before after : List (PlacedPatch (Name F)))
    (plan : placedPatches F = before ++ columnPatch F j i :: after)
    (port : Fin (columnPatch F j i).instruction.portCount) :
    let tile := columnPatch F j i
    let g := Base.base F.length (relayNames F).length n
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let first := patchProgram g Base.vertex (before.map PlacedPatch.instruction)
    let num := Numbering.program g Base.vertex a (before.map PlacedPatch.instruction)
    let offset := a.size + ((before.map PlacedPatch.instruction).map Numbering.added).sum
    let tag := tile.instruction.port port
    let y := (num.encode (first.graph.dest (first.original (Base.vertex tag.1)) tag.2)).val
    ∃ route : Route, IsOrthogonal route ∧ IsSimple route ∧
      route.head? = (gridVertexPositions F)[offset + (tile.instruction.exitOffset port).val]? ∧
      route.getLast? = (gridVertexPositions F)[y]? ∧
      ColumnTileSourceRoute F j i (tile.instruction.exitOffset port) route := by
  let tile := columnPatch F j i
  obtain ⟨lane, east, tag⟩ := columnPatch_port_lane F j i port
  by_cases cap : east = false ∧ j.val = 0
  · obtain ⟨rfl, first⟩ := cap
    let row := columnLane F j i.val + lane.val
    have bound : row < 3 * F.length := columnLane_lt F j i lane
    let c : Fin F.length := ⟨row / 3, by omega⟩
    let literal : Fin 3 := ⟨row % 3, by omega⟩
    have align : row = 3 * c.val + literal.val := by dsimp only [c, literal]; omega
    have slot := tag.trans (columnLaneTag_clause F j first i lane c literal align)
    obtain ⟨p, matchTag, orthogonal, simple, trace, _, _, _, finish, _⟩ :=
      clauseArm_draws_arc F j first i lane c literal align true
    have portEq := columnPatch_port_injective F j i (matchTag.trans slot.symm)
    subst p
    have once : ((routedProgram F).flatMap Patch.ports).count (tile.instruction.port port) ≤ 1 := by
      rw [slot]
      exact routedProgram_literal_port_count_le_one F c literal
    have ⟨start, last⟩ := tileExit_endpoints_of_unique F before after tile plan port
      (clauseArm c.val literal true).reverse.tail once (by
        dsimp only
        rw [slot, Numbering.encode_baseLiteral_bypass]
        exact finish.symm)
    exact ⟨_, orthogonal, simple, start, last, .clause port lane c literal first align slot trace⟩
  · let k : Fin (columns F) := ⟨j.val - (if east then 0 else 1),
      (Nat.sub_le _ _).trans_lt j.isLt⟩
    have adjacent : j.val = k.val + (if east then 0 else 1) := by
      cases east
      · simp only [k, Bool.false_eq_true, ite_false]
        have nonzero : j.val ≠ 0 := fun h => cap ⟨rfl, h⟩
        omega
      · exact (Nat.sub_zero _).symm.trans (Nat.add_zero _).symm
    obtain ⟨orthogonal, simple, trace, once, finish⟩ :=
      columnTileExit_relay F j k east adjacent i lane port tag
    let arm := relayArm k.val (columnLane F j i.val + lane.val) ((k.val % 2 == 0) != true) !east
    have ⟨start, last⟩ := tileExit_endpoints_of_unique F before after tile plan port
      arm.tail once (by
        dsimp only
        rw [tag.trans (columnLaneTag_relay F j k east adjacent i lane),
          Numbering.encode_baseRelay_dest]
        exact finish)
    exact ⟨_, orthogonal, simple, start, last, .relay port lane k east adjacent tag trace⟩

/-- Every arc sourced at a column tile has a simple directed orthogonal route,
either inside the tile or along a port exit and its adjoining arm. The witness identifies
the template arc or the joined route and its support. -/
theorem columnTileSource_draws_arc (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) (before after : List (PlacedPatch (Name F)))
    (plan : placedPatches F = before ++ columnPatch F j i :: after)
    (u : Fin (Numbering.added (columnPatch F j i).instruction)) {y : ℕ}
    (edge :
      let a := Numbering.baseNumbering F.length (relayNames F).length n
      (a.size + ((before.map PlacedPatch.instruction).map Numbering.added).sum + u.val, y) ∈
        (directedGraph F).edges) :
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let source := a.size + ((before.map PlacedPatch.instruction).map Numbering.added).sum + u.val
    ∃ route : Route, IsOrthogonal route ∧ IsSimple route ∧
      route.head? = (gridVertexPositions F)[source]? ∧
      route.getLast? = (gridVertexPositions F)[y]? ∧
      ColumnTileSourceRoute F j i u route := by
  let tile := columnPatch F j i
  have program := congrArg (List.map PlacedPatch.instruction) plan
  rw [placedPatches_instructions, List.map_append, List.map_cons] at program
  obtain ⟨v, rfl, internal⟩ | ⟨port, rfl, rfl⟩ :=
    mem_directedGraph_tile_source_cases F _ _ tile.instruction program u edge
  · obtain ⟨arc, start, finish⟩ := tileInternalRoute_endpoints F before after tile plan u v internal
    exact ⟨arc.route, arc.orthogonal, arc.simple, start, finish, .internal u v arc⟩
  · exact columnTileExit_draws_arc F j i before after plan port

private theorem complementPort_count (F : Formula n) (v : Fin (n + 1)) (positive : Bool) :
    ((routedProgram F).flatMap Patch.ports).count
      ((complementPatch F v).instruction.port (complementPort F v positive)) ≤ 1 := by
  obtain ⟨pre, post, plan, only⟩ := placedPatches_split_complement F v
  let tile := complementPatch F v
  let port := complementPort F v positive
  let tag := tile.instruction.port port
  have program := congrArg (List.map PlacedPatch.instruction) plan
  rw [placedPatches_instructions, List.map_append, List.map_cons] at program
  have member : tile.instruction ∈ routedProgram F := by
    rw [program]
    exact List.mem_append_right _ List.mem_cons_self
  have absent : tag ∉ ((pre ++ post).map PlacedPatch.instruction).flatMap Patch.ports := by
    rw [show tag = (Base.signedVariable v positive, false) from complementPort_tag F v positive]
    exact fun h => let ⟨q, mem, hit⟩ := List.mem_flatMap.mp h
      instructions_avoid (only positive) q mem hit
  have once := List.count_eq_one_of_mem (routedProgram_ports_nodup F member)
    (List.getElem_mem port.isLt)
  have rest := List.count_eq_zero.mpr absent
  simp only [List.map_append, List.flatMap_append, List.count_append] at rest
  change ((routedProgram F).flatMap Patch.ports).count tag ≤ 1
  rw [program]
  simp only [List.flatMap_append, List.flatMap_cons, List.count_append]
  change _ + (tile.instruction.ports.count tag + _) ≤ 1
  rw [show tile.instruction.ports.count tag = 1 from once]
  omega

/-- The layout routes out of a complement tile, indexed by the numbered internal source offset. -/
inductive ComplementTileSourceRoute (F : Formula n) (v : Fin (n + 1)) :
    Fin (Numbering.added (complementPatch F v).instruction) → Route → Prop
  /-- An internal arc uses its oriented template route. -/
  | internal (u w : Fin (Numbering.added (complementPatch F v).instruction))
      (arc : (complementPatch F v).Arc
        (patchTerminalCount (complementPatch F v).instruction + u.val)
        (patchTerminalCount (complementPatch F v).instruction + w.val)) :
      ComplementTileSourceRoute F v u arc.route
  /-- A port exit leads to the corresponding sign's station exit. -/
  | station (positive : Bool) :
      ComplementTileSourceRoute F v
        ((complementPatch F v).instruction.exitOffset (complementPort F v positive))
        (complementStationRoute F v positive true)

/-- Every arc leaving a complement tile follows an oriented internal template route
or exits to the corresponding signed station, with the selected route identified. -/
theorem complementTileSource_draws_arc (F : Formula n) (v : Fin (n + 1))
    (before after : List (PlacedPatch (Name F)))
    (plan : placedPatches F = before ++ complementPatch F v :: after)
    (u : Fin (Numbering.added (complementPatch F v).instruction)) {y : ℕ}
    (edge :
      let a := Numbering.baseNumbering F.length (relayNames F).length n
      (a.size + ((before.map PlacedPatch.instruction).map Numbering.added).sum + u.val, y) ∈
        (directedGraph F).edges) :
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let source := a.size + ((before.map PlacedPatch.instruction).map Numbering.added).sum + u.val
    ∃ route : Route, IsOrthogonal route ∧ IsSimple route ∧
      route.head? = (gridVertexPositions F)[source]? ∧
      route.getLast? = (gridVertexPositions F)[y]? ∧
      ComplementTileSourceRoute F v u route := by
  let tile := complementPatch F v
  have program := congrArg (List.map PlacedPatch.instruction) plan
  rw [placedPatches_instructions, List.map_append, List.map_cons] at program
  obtain ⟨w, rfl, internal⟩ | ⟨port, rfl, rfl⟩ :=
    mem_directedGraph_tile_source_cases F _ _ tile.instruction program u edge
  · obtain ⟨arc, start, finish⟩ := tileInternalRoute_endpoints F before after tile plan u w internal
    exact ⟨arc.route, arc.orthogonal, arc.simple, start, finish, .internal u w arc⟩
  · have h : ∃ positive, port = complementPort F v positive := by
      have bound : port.val < 2 := port.isLt
      by_cases zero : port.val = 0
      · exact ⟨true, Fin.ext zero⟩
      · exact ⟨false, Fin.ext (show port.val = 1 by omega)⟩
    obtain ⟨positive, rfl⟩ := h
    have ⟨start, finish⟩ := tileExit_endpoints_of_unique F before after tile plan
      (complementPort F v positive) [] (complementPort_count F v positive) (by
        dsimp only [tile]
        rw [List.append_nil, complementPort_tag, Numbering.encode_baseSignedVariable_dest]
        exact complementStationRoute_exit_end F v positive)
    have valid := complementStationRoute_valid F v positive true
    exact ⟨_, valid.1, valid.2.1,
      by simpa only [List.append_nil, complementStationRoute, Bool.true_eq, ite_true] using start,
      by simpa only [List.append_nil, complementStationRoute, Bool.true_eq, ite_true] using finish,
      .station positive⟩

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

private theorem fanVariableExit_cases (F : Formula n) (lane : Fin (grouped F).length) :
    (∃ b : Fin (grouped F).length, lane.val + 1 = b.val ∧
      target F (grouped F)[lane.val] = target F (grouped F)[b.val]) ∨
    (∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] → j ≤ lane) := by
  by_cases next : ∃ b : Fin (grouped F).length, lane.val + 1 = b.val ∧
      target F (grouped F)[lane.val] = target F (grouped F)[b.val]
  · exact Or.inl next
  · right
    intro j same
    by_contra! ahead
    let b : Fin (grouped F).length := ⟨lane.val + 1, Nat.succ_le_of_lt ahead |>.trans_lt j.isLt⟩
    cases lt_or_eq_of_le (show b ≤ j from Nat.succ_le_of_lt ahead) with
    | inl farther =>
      exact next ⟨b, rfl, grouped_target_eq_between F (Nat.lt_succ_self _) farther same.symm⟩
    | inr equal =>
      exact next ⟨b, rfl, equal ▸ same.symm⟩

private theorem fanNext_prefix_dest (F : Formula n) (a b : Fin (grouped F).length)
    (same : target F (grouped F)[a.val] = target F (grouped F)[b.val])
    (before after : List (PlacedPatch (Name F)))
    (plan : placedPatches F = (before ++ [fanPatch F b]) ++ fanPatch F a :: after) :
    let g := Base.base F.length (relayNames F).length n
    let num := Numbering.baseNumbering F.length (relayNames F).length n
    let prior := (before ++ [fanPatch F b]).map PlacedPatch.instruction
    let out := patchProgram g Base.vertex prior
    let numberingPrior := Numbering.program g Base.vertex num prior
    let tag := (fanPatch F a).instruction.port (fanVariablePort F a)
    let y := (numberingPrior.encode (out.graph.dest (out.original (Base.vertex tag.1)) tag.2)).val
    y = num.size + ((before.map PlacedPatch.instruction).map Numbering.added).sum +
      ((fanPatch F b).instruction.entryOffset (fanVariablePort F b)).val := by
  let tile := fanPatch F b
  have split : placedPatches F = before ++ tile :: fanPatch F a :: after := by
    simpa only [List.append_assoc, List.singleton_append, tile] using plan
  have installed : tile.instruction ∈ routedProgram F := by
    rw [← placedPatches_instructions, split, List.map_append, List.map_cons]
    exact List.mem_append_right _ List.mem_cons_self
  have dest := numbered_prefix_last_port_dest F (before.map PlacedPatch.instruction) []
    tile.instruction installed (fanVariablePort F b) (by simp)
  dsimp only
  rw [List.map_append, List.map_cons, List.map_nil, fanVariablePort_eq F a b same]
  exact dest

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
  let tile := fanPatch F lane
  let port := fanVariablePort F lane
  have start := gridVertexPositions_patch_internal F before after tile plan
    (tile.instruction.exitOffset port)
  rcases fanVariableExit_cases F lane with ⟨b, adjacent, same⟩ | last
  · obtain ⟨pre, post, around, _, _, finish⟩ := fanTileLinkRoute_draws_arc F lane b adjacent same
    have eq := (fanPatch_split_unique F lane plan around).1
    have dest := fanNext_prefix_dest F lane b same pre post around
    have valid := fanTileLinkRoute_valid F lane b adjacent
    refine ⟨_, valid.2.2.1, valid.2.2.2, valid.1.trans start.symm, ?_, .next b adjacent same⟩
    dsimp only at dest ⊢
    rw [eq, dest]
    exact finish.symm
  · obtain ⟨pre, post, split, away, _⟩ := placedPatches_split_fan F lane
    have eq := (fanPatch_split_unique F lane plan split).1
    have avoided := instructions_avoid (away last)
    have dest := numbered_prefix_port_dest F (pre.map PlacedPatch.instruction)
      (tile.instruction.port port) avoided
    have valid := stationFanLinkRoute_exit_valid F lane last
    refine ⟨_, valid.2.2.1, valid.2.2.2, valid.1.trans start.symm, ?_, .station last⟩
    dsimp only at dest ⊢
    rw [eq, dest]
    let key := target F (grouped F)[lane.val]
    change (stationFanLinkRoute F lane true).getLast? =
      (gridVertexPositions F)[((Numbering.baseNumbering F.length (relayNames F).length n).encode
        ((Base.base F.length (relayNames F).length n).dest
          (Base.vertex (.variable key.1 key.2)) true)).val]?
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
  have program := congrArg (List.map PlacedPatch.instruction) plan
  rw [placedPatches_instructions, List.map_append, List.map_cons] at program
  obtain ⟨v, rfl, internal⟩ | ⟨port, rfl, rfl⟩ :=
    mem_directedGraph_tile_source_cases F _ _ tile.instruction program u edge
  · obtain ⟨arc, start, finish⟩ := tileInternalRoute_endpoints F before after tile plan u v internal
    exact ⟨arc.route, arc.orthogonal, arc.simple, start, finish, .internal u v arc⟩
  · by_cases low : port.val = 0
    · have asRelay : port = fanRelayPort F lane := Fin.ext low
      subst port
      obtain ⟨orthogonal, simple, _, _, _, _, finish, _⟩ := fanRelayLinkRoute_draws_arc F lane true
      let tail := (fanRoute F lane false).reverse.tail
      have ⟨start, last⟩ := tileExit_endpoints_of_unique F before after tile plan
        (fanRelayPort F lane) tail (fanRelayPort_count F lane) (by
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

/-- The numbered label of an internal vertex follows the base and all preceding tiles. -/
abbrev tileVertexLabel (F : Formula n) (before : List (PlacedPatch (Name F))) (offset : ℕ) : ℕ :=
  (Numbering.baseNumbering F.length (relayNames F).length n).size +
    ((before.map PlacedPatch.instruction).map Numbering.added).sum + offset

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

private theorem variableRail_realX (F : Formula n) (rank : ℕ) (exit : Bool) :
    ((variableRailPoint F rank exit).1 : ℝ) = 288 * (F.length : ℝ) + 92 := by
  rw [variableRailPoint_column]
  push_cast
  rfl

private theorem fanRail_realX (F : Formula n) (lane : Fin (grouped F).length) (exit : Bool) :
    ((fanRailPoint F lane exit).1 : ℝ) = 288 * (F.length : ℝ) + 92 :=
  variableRail_realX F 0 false

private theorem support_pair_x {a b : Point} (same : (a.1 : ℝ) = (b.1 : ℝ))
    {p : ℝ × ℝ} (hp : p ∈ support [a, b]) : p.1 = (a.1 : ℝ) := by
  rw [support_pair] at hp
  have hx := (mem_segment_bounds hp).1
  simpa only [realPoint, ← same, Set.uIcc_self, Set.mem_singleton_iff] using hx

private theorem fanArc_support_east (F : Formula n) (lane : Fin (grouped F).length) {u v : ℕ}
    (arc : (fanPatch F lane).Arc u v) {p : ℝ × ℝ} (hp : p ∈ support arc.route) :
    282 * (F.length : ℝ) + 46 < p.1 := by
  obtain ⟨_, listed, trace⟩ := arc.supporting_route
  have lower := (placedFanTile_support_bounds F lane listed (trace ▸ hp)).1.1
  linarith

private theorem fanRelayLinkRoute_line (F : Formula n) (lane : Fin (grouped F).length)
    (exit : Bool) {p : ℝ × ℝ} (hp : p ∈ support (fanRelayLinkRoute F lane exit)) :
    let route := fanRelayLinkRoute F lane exit
    let q := relayPoint (lastCol F).val lane.val (!exit)
    282 * (F.length : ℝ) + 46 ≤ p.1 ∧
      (p.1 = 282 * (F.length : ℝ) + 46 → p = realPoint q ∧
        (route.head? = some q ∨ route.getLast? = some q)) := by
  obtain ⟨_, _, trace, start, finish⟩ := fanRelayLinkRoute_join F lane exit
  have position := congrArg some (relayStationPoint_final F lane exit)
  have endpoint : (fanRelayLinkRoute F lane exit).head? =
      some (relayPoint (lastCol F).val lane.val (!exit)) ∨
      (fanRelayLinkRoute F lane exit).getLast? =
        some (relayPoint (lastCol F).val lane.val (!exit)) := by
    cases exit
    · exact Or.inl (start.trans position)
    · exact Or.inr (finish.trans position)
  rw [trace] at hp
  rcases hp with jog | stub
  · have x : (realPoint (relayPoint (lastCol F).val lane.val (!exit))).1 =
        282 * (F.length : ℝ) + 46 := by
      simp only [realPoint, relayPoint, lastCol_val, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat]
      ring
    obtain ⟨lower, boundary⟩ := fanRoute_relay_contact F lane (!exit) jog
    rw [x] at lower boundary
    exact ⟨lower, fun h => ⟨boundary h, endpoint⟩⟩
  · have west : 282 * (F.length : ℝ) + 46 < p.1 := by
      cases exit
      · exact fanArc_support_east F lane ((fanPatch F lane).entryArc (fanRelayPort F lane)) stub
      · exact fanArc_support_east F lane ((fanPatch F lane).exitArc (fanRelayPort F lane)) stub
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
  have fromRail (hx : p.1 = 288 * (F.length : ℝ) + 92) :
      282 * (F.length : ℝ) + 46 < p.1 := by
    linarith only [hx, Nat.cast_nonneg (α := ℝ) F.length]
  have onRail {a b : Point} (ha : (a.1 : ℝ) = 288 * (F.length : ℝ) + 92)
      (hb : (b.1 : ℝ) = 288 * (F.length : ℝ) + 92) (hit : p ∈ support [a, b]) :
      282 * (F.length : ℝ) + 46 < p.1 := by
    exact fromRail ((support_pair_x (ha.trans hb.symm) hit).trans ha)
  cases kind with
  | fanRelay lane exit =>
    obtain ⟨lower, boundary⟩ := fanRelayLinkRoute_line F lane exit hp
    exact ⟨lower, fun h => ⟨lane, !exit, boundary h⟩⟩
  | fanNext a b _ _ =>
    rw [fanTileLinkRoute_support] at hp
    apply strict
    rcases hp with (atA | rail) | atB
    · exact fanArc_support_east F a (fanVariableExitArc F a) atA
    · exact onRail (fanRail_realX F a true) (fanRail_realX F b false) rail
    · exact fanArc_support_east F b (fanVariableEntryArc F b) atB
  | fanStation lane exit _ =>
    rw [stationFanLinkRoute_support] at hp
    apply strict
    rcases hp with rail | atTile
    · rw [stationFanConnector_points] at rail
      cases exit
      · exact onRail (variableRail_realX F _ false) (fanRail_realX F lane false) rail
      · exact onRail (fanRail_realX F lane true) (variableRail_realX F _ true) rail
    · cases exit
      · exact fanArc_support_east F lane (fanVariableEntryArc F lane) atTile
      · exact fanArc_support_east F lane (fanVariableExitArc F lane) atTile
  | complement v positive exit =>
    apply strict
    have east {u v' : ℕ} (arc : (complementPatch F v).Arc u v')
        (hit : p ∈ support arc.route) : 282 * (F.length : ℝ) + 46 < p.1 := by
      obtain ⟨_, listed, trace⟩ := arc.supporting_route
      have lower := (variableComplement_bounds F v listed (trace ▸ hit)).1.1
      rw [variableRail_realX] at lower
      linarith only [lower, Nat.cast_nonneg (α := ℝ) F.length]
    cases exit
    · exact east ((complementPatch F v).entryArc (complementPort F v positive)) hp
    · exact east ((complementPatch F v).exitArc (complementPort F v positive)) hp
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
  obtain ⟨east, onR⟩ := kind.line hp
  obtain ⟨west, onA⟩ := a.support_west hq
  have line := west.antisymm east
  obtain ⟨_, _, point, endR⟩ := onR line
  have point' := onA line
  have same := realPoint_injective (point.symm.trans point')
  exact ⟨point', same ▸ endR, a.route_spec.2.2⟩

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
  let q := relayPoint (lastCol F).val lane.val upper
  have outer : a.outer = q := ColumnArm.outer_relay (lastCol F) lane.val upper false
  have onArm : p ∈ support a.route := Or.inl
    ⟨a.outer, List.mem_of_getLast? a.route_endpoints.2, point.trans (congrArg realPoint outer.symm)⟩
  obtain ⟨_, atEnd⟩ := relay.contact_arm a hq onArm
  rw [outer] at atEnd
  exact ⟨lane, upper, point, endpoint, atEnd⟩

private theorem placedPatches_port_contact_internal (F : Formula n)
    {other tile : PlacedPatch (Name F)}
    (installed : other ∈ placedPatches F) (mem : tile ∈ placedPatches F)
    (port : Fin other.instruction.portCount) (exit : Bool) {u v : ℕ}
    (arc : tile.Arc (patchTerminalCount tile.instruction + u)
      (patchTerminalCount tile.instruction + v))
    {p : ℝ × ℝ} (hq : p ∈ support arc.route) {r : Route}
    (ends : (if exit then r.head? else r.getLast?) =
      (if exit then (other.exitArc port).route.head? else (other.entryArc port).route.getLast?))
    (hit : p ∈ if exit then support (other.exitArc port).route
      else support (other.entryArc port).route) :
    SharedRouteEndpoint r arc.route p := by
  cases exit
  · obtain ⟨q, point, atStub, atArc⟩ := placedPatches_stub_contact_internal F installed
      mem (other.entryArc port) false (patchTerminal_lt port false) arc hit hq
    exact ⟨q, point, Or.inr (ends.trans atStub), atArc⟩
  · obtain ⟨q, point, atStub, atArc⟩ := placedPatches_stub_contact_internal F installed
      mem (other.exitArc port) true (patchTerminal_lt port true) arc hit hq
    exact ⟨q, point, Or.inl (ends.trans atStub), atArc⟩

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
  refine ⟨label, ?_, point.trans (congrArg realPoint atLabel.symm)⟩
  change label < 4
  cases sign <;> cases out <;> decide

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
    have terminal : 2 + upper.toNat < patchTerminalCount (fanPatch F lane).instruction := by
      change 2 + upper.toNat < 4
      cases upper <;> decide
    have atLabel := fanPatch_rail_position F lane upper
    exact arc.avoids_terminal terminal ((point.trans (congrArg realPoint atLabel.symm)) ▸ hq)
  · obtain ⟨label, below, point⟩ := complementArc_rail_label w arc hq x
    exact arc.avoids_terminal below (point ▸ hq)

private theorem fanRoute_disjoint_internal {F : Formula n} (lane : Fin (grouped F).length)
    (upper : Bool) {tile : PlacedPatch (Name F)} (mem : tile ∈ placedPatches F) {u v : ℕ}
    (arc : tile.Arc (patchTerminalCount tile.instruction + u)
      (patchTerminalCount tile.instruction + v)) :
    Disjoint (support (fanRoute F lane upper)) (support arc.route) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  rcases placedPatches_cases F mem with ⟨j, i, rfl⟩ | ⟨l, rfl⟩ | ⟨w, rfl⟩
  · have fan := (fanRoute_relay_contact F lane upper hp).1
    simp only [realPoint, relayPoint, lastCol_val, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat] at fan
    linarith only [fan, columnArc_support_west F j i arc hq]
  · obtain ⟨_, listed, trace⟩ := arc.supporting_route
    obtain ⟨rfl, point⟩ := fanRoute_tile_contact F lane l upper listed hp (trace ▸ hq)
    have landing := fanRelayPort_landing F lane (!upper)
    rw [Bool.not_not] at landing
    exact terminal_not_incident_internal (fanRelayPort F lane) (!upper) u v
      (arc.incident_of_terminal (fanRelayPort F lane) (!upper) landing (point ▸ hq))
  · obtain ⟨_, listed, trace⟩ := arc.supporting_route
    have lower := (variableComplement_bounds F w listed (trace ▸ hq)).1.1
    rw [variableRail_realX] at lower
    have bound := (support_bounds_of_points (fun _ h => fanRoute_fits F lane upper h) hp).2.1
    push_cast at bound
    linarith only [lower, bound]

private theorem internal_endpoint_lookup_of_numbered_arc (F : Formula n)
    (exit : Bool) {r : Route} {u v : ℕ} (edge : (u, v) ∈ (directedGraph F).edges)
    (head : (gridVertexPositions F)[u]? = r.head?)
    (last : (gridVertexPositions F)[v]? = r.getLast?)
    (added : (Numbering.baseNumbering F.length (relayNames F).length n).size ≤
      (if exit then u else v)) :
    ∃ k, (Numbering.baseNumbering F.length (relayNames F).length n).size ≤ k ∧
      (if exit then r.head? else r.getLast?) = (gridVertexPositions F)[k]? ∧
      k < (gridVertexPositions F).length := by
  have ⟨hu, hv⟩ := directedGraph_endpoints_declared F edge
  rw [length_gridVertexPositions]
  cases exit
  · exact ⟨v, added, last.symm, mem_listed_vertex.mp hv⟩
  · exact ⟨u, added, head.symm, mem_listed_vertex.mp hu⟩

/-- The internal endpoint of a final-relay fan connector reads an added grid vertex. -/
theorem fanRelayLinkRoute_internal_endpoint_lookup (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) :
    ∃ v, (Numbering.baseNumbering F.length (relayNames F).length n).size ≤ v ∧
      (if exit then (fanRelayLinkRoute F lane exit).head?
        else (fanRelayLinkRoute F lane exit).getLast?) = (gridVertexPositions F)[v]? ∧
      v < (gridVertexPositions F).length := by
  obtain ⟨_, _, _, internal, edge, start, finish, added, _⟩ :=
    fanRelayLinkRoute_numbered_arc F lane exit
  cases exit <;> exact internal_endpoint_lookup_of_numbered_arc F _ edge start finish added

/-- A variable connector and a wholly internal tile arc can meet only at
a common internal endpoint. -/
theorem GridVariableConnector.contact_internal {F : Formula n} {r : Route}
    (kind : GridVariableConnector F r) {tile : PlacedPatch (Name F)}
    (mem : tile ∈ placedPatches F) {u v : ℕ}
    (arc : tile.Arc (patchTerminalCount tile.instruction + u)
      (patchTerminalCount tile.instruction + v))
    {p : ℝ × ℝ} (hp : p ∈ support r) (hq : p ∈ support arc.route) :
    SharedRouteEndpoint r arc.route p := by
  have fromPort {other : PlacedPatch (Name F)} (installed : other ∈ placedPatches F)
      (port : Fin other.instruction.portCount) (exit : Bool) :=
    placedPatches_port_contact_internal F installed mem port exit arc hq (r := r)
  have railPair {a b : Point} (ha : (a.1 : ℝ) = 288 * (F.length : ℝ) + 92)
      (hb : (b.1 : ℝ) = 288 * (F.length : ℝ) + 92) (hit : p ∈ support [a, b]) : False :=
    Set.disjoint_left.mp (rail_disjoint_internal
      (fun hit' => (support_pair_x (ha.trans hb.symm) hit').trans ha)
      mem arc) hit hq
  cases kind with
  | fanRelay lane exit =>
    obtain ⟨_, _, trace, start, finish⟩ := fanRelayLinkRoute_join F lane exit
    rw [trace] at hp
    rcases hp with jog | stub
    · exact (Set.disjoint_left.mp (fanRoute_disjoint_internal lane (!exit) mem arc) jog hq).elim
    · exact fromPort (fanPatch_mem F lane) (fanRelayPort F lane) exit
        (by cases exit <;> assumption) (by cases exit <;> exact stub)
  | fanNext a b adjacent _ =>
    rw [fanTileLinkRoute_support] at hp
    have ends := fanTileLinkRoute_valid F a b adjacent
    rcases hp with (atA | rail) | atB
    · exact fromPort (fanPatch_mem F a) (fanVariablePort F a) true
        (ends.1.trans (fanVariableExitArc F a).start.symm) atA
    · exact (railPair (fanRail_realX F a true) (fanRail_realX F b false) rail).elim
    · exact fromPort (fanPatch_mem F b) (fanVariablePort F b) false
        (ends.2.1.trans (fanVariableEntryArc F b).finish.symm) atB
  | fanStation lane exit _ =>
    rw [stationFanLinkRoute_support] at hp
    rcases hp with rail | stub
    · rw [stationFanConnector_points] at rail
      cases exit
      · exact (railPair (variableRail_realX F _ false) (fanRail_realX F lane false) rail).elim
      · exact (railPair (fanRail_realX F lane true) (variableRail_realX F _ true) rail).elim
    · have ends := (stationFanLinkRoute_join F lane exit).2.2
      refine fromPort (fanPatch_mem F lane) (fanVariablePort F lane) exit ?_
        (by cases exit <;> exact stub)
      cases exit
      · exact ends.2.1
      · exact ends.1
  | complement w positive exit =>
    have installed : complementPatch F w ∈ placedPatches F := by
      obtain ⟨_, _, plan, _⟩ := placedPatches_split_complement F w
      rw [plan]
      exact List.mem_append_right _ List.mem_cons_self
    exact fromPort installed (complementPort F w positive) exit
      (by cases exit <;> rfl) (by cases exit <;> exact hp)
  | emptyStation v positive _ =>
    exact (railPair (variableRail_realX F _ false) (variableRail_realX F _ true) hp).elim
  | variableBridge v positive _ =>
    exact (railPair (variableRail_realX F _ true) (variableRail_realX F _ false) hp).elim

private theorem complementStationRoute_contact_rail (F : Formula n) (v : Fin (n + 1))
    (positive exit : Bool) {p : ℝ × ℝ}
    (hp : p ∈ support (complementStationRoute F v positive exit))
    (rail : p.1 = 288 * (F.length : ℝ) + 92) :
    ∃ q : Point, p = realPoint q ∧
      ((complementStationRoute F v positive exit).head? = some q ∨
        (complementStationRoute F v positive exit).getLast? = some q) := by
  have arcAtRail {u w : ℕ} (arc : (complementPatch F v).Arc u w)
      (hit : p ∈ support arc.route) :
      ∃ q : Point, p = realPoint q ∧ (arc.route.head? = some q ∨ arc.route.getLast? = some q) := by
    obtain ⟨label, below, point⟩ := complementArc_rail_label v arc hit rail
    have declared : label ∈ (patchTemplateGraph (complementPatch F v).instruction).vertices := by
      rw [patchTemplateGraph_vertices, List.mem_range]
      exact below.trans_le (Nat.le_add_right _ _)
    exact ⟨_, point, (arc.contact_at_vertex declared rfl (point ▸ hit)).2⟩
  cases exit
  · exact arcAtRail ((complementPatch F v).entryArc (complementPort F v positive)) hp
  · exact arcAtRail ((complementPatch F v).exitArc (complementPort F v positive)) hp

private theorem variableBridge_realX (F : Formula n) (rank : ℕ)
    {p : ℝ × ℝ} (hp : p ∈ support (variableBridge F rank)) :
    p.1 = 288 * (F.length : ℝ) + 92 :=
  (support_pair_x (by simp only [variableRailPoint_column]) hp).trans
    (variableRail_realX F rank true)

private theorem variableBridge_complementStationRoute_contact (F : Formula n)
    (rank : ℕ) (v : Fin (n + 1)) (positive exit : Bool) {p : ℝ × ℝ}
    (hp : p ∈ support (variableBridge F rank))
    (hq : p ∈ support (complementStationRoute F v positive exit)) :
    let r := complementStationRoute F v positive exit
    let bridge := variableBridge F rank
    ∃ q : Point, p = realPoint q ∧ (bridge.head? = some q ∨ bridge.getLast? = some q) ∧
      (r.head? = some q ∨ r.getLast? = some q) := by
  have atBridge : p = realPoint (variableRailPoint F rank true) ∨
      p = realPoint (variableRailPoint F (rank + 1) false) := by
    have ofArc {u w : ℕ} (arc : (complementPatch F v).Arc u w)
        (hit : p ∈ support arc.route) :
        p = realPoint (variableRailPoint F rank true) ∨
          p = realPoint (variableRailPoint F (rank + 1) false) := by
      obtain ⟨_, listed, trace⟩ := arc.supporting_route
      exact variableComplement_bridge_contact F v rank listed (trace ▸ hit) hp
    cases exit
    · exact ofArc ((complementPatch F v).entryArc (complementPort F v positive)) hq
    · exact ofArc ((complementPatch F v).exitArc (complementPort F v positive)) hq
  obtain ⟨q, point, endpoint⟩ :=
    complementStationRoute_contact_rail F v positive exit hq (variableBridge_realX F rank hp)
  refine ⟨q, point, ?_, endpoint⟩
  rcases atBridge with first | last
  · have same := realPoint_injective (point.symm.trans first)
    exact Or.inl (same.symm ▸ rfl)
  · have same := realPoint_injective (point.symm.trans last)
    exact Or.inr (same.symm ▸ rfl)

/-- A variable bridge meets a different variable connector only at a shared endpoint. -/
theorem GridVariableConnector.contact_bridge {F : Formula n} {r : Route}
    (kind : GridVariableConnector F r) (rank : ℕ) (ne : Layout.variableBridge F rank ≠ r)
    {p : ℝ × ℝ} (hp : p ∈ support (Layout.variableBridge F rank)) (hq : p ∈ support r) :
    ∃ q : Point, p = realPoint q ∧
      ((Layout.variableBridge F rank).head? = some q ∨
        (Layout.variableBridge F rank).getLast? = some q) ∧
      (r.head? = some q ∨ r.getLast? = some q) := by
  have awayFan (lane : Fin (grouped F).length) {u v : ℕ} (arc : (fanPatch F lane).Arc u v)
      (hit : p ∈ support arc.route) : False := by
    obtain ⟨_, listed, trace⟩ := arc.supporting_route
    exact Set.disjoint_left.mp (variableBridge_disjoint_tile F rank lane listed) hp (trace ▸ hit)
  have rail := variableBridge_realX F rank hp
  cases kind with
  | fanRelay lane exit =>
    rw [(fanRelayLinkRoute_draws_arc F lane exit).2.2.1] at hq
    rcases hq with jog | atStub
    · have bound := (support_bounds_of_points (fun _ h => fanRoute_fits F lane (!exit) h) jog).2.1
      push_cast at bound
      linarith only [rail, bound]
    · cases exit
      · exact (awayFan lane ((fanPatch F lane).entryArc (fanRelayPort F lane)) atStub).elim
      · exact (awayFan lane ((fanPatch F lane).exitArc (fanRelayPort F lane)) atStub).elim
  | fanNext a b adjacent same =>
    have lt : a < b := by change a.val < b.val; omega
    exact (Set.disjoint_left.mp
      (variableBridge_disjoint_fanTileLinkRoute F rank lt same) hp hq).elim
  | fanStation lane exit _ =>
    rw [stationFanLinkRoute_support] at hq
    rcases hq with atRail | atStub
    · obtain ⟨point, index⟩ := variableBridge_stationFanConnector_contact F rank lane exit hp atRail
      have ends := (stationFanLinkRoute_join F lane exit).2.2
      cases exit
      · refine ⟨_, point, Or.inr ?_, Or.inl ends.1⟩
        rw [index]
        rfl
      · refine ⟨_, point, Or.inl ?_, Or.inr ends.2.1⟩
        rw [index]
        rfl
    · cases exit
      · exact (awayFan lane (fanVariableEntryArc F lane) atStub).elim
      · exact (awayFan lane (fanVariableExitArc F lane) atStub).elim
  | complement v positive exit =>
    exact variableBridge_complementStationRoute_contact F rank v positive exit hp hq
  | emptyStation v positive _ =>
    rcases variableBridge_emptyStation_contact F rank _ hp hq with ⟨point, same⟩ | ⟨point, same⟩
    · refine ⟨_, point, Or.inl ?_, Or.inr rfl⟩
      rw [same]
      rfl
    · refine ⟨_, point, Or.inr ?_, Or.inl rfl⟩
      rw [same]
      rfl
  | variableBridge v positive _ =>
    let other := 2 * v.val + (!positive).toNat
    rcases lt_trichotomy rank other with lt | eq | gt
    · exact (Set.disjoint_left.mp (variableBridge_disjoint F lt) hp hq).elim
    · exact (ne (congrArg (Layout.variableBridge F) eq)).elim
    · exact (Set.disjoint_left.mp (variableBridge_disjoint F gt) hq hp).elim

private def slabStubLabels (firstPort exit : Bool) : ℕ × ℕ :=
  let op : Patch Unit := .single (((), false), ((), true))
  let port : Fin op.portCount := ⟨if firstPort then 0 else 1, by
    change (if firstPort then 0 else 1 : ℕ) < 2
    split <;> decide⟩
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
  | false, false => (fanPatch F lane).entryArc (fanVariablePort F lane)
  | false, true => (fanPatch F lane).exitArc (fanVariablePort F lane)
  | true, false => (fanPatch F lane).entryArc (fanRelayPort F lane)
  | true, true => (fanPatch F lane).exitArc (fanRelayPort F lane)

private theorem fanStub_disjoint (F : Formula n) {a b : Fin (grouped F).length}
    {relayA relayB exitA exitB : Bool} (apart : a ≠ b ∨ relayA ≠ relayB ∨ exitA ≠ exitB) :
    Disjoint (support (fanStub F a relayA exitA).route)
      (support (fanStub F b relayB exitB).route) := by
  rcases lt_trichotomy a b with lt | rfl | gt
  · exact fanArc_disjoint_of_lt F lt _ _
  · apply PlacedPatch.Arc.disjoint_of_endpoints
    exact slabStubLabels_disjoint (fun ⟨port, exit⟩ =>
      apart.elim (fun ne => ne rfl) (fun h => h.elim (fun ne => ne port) (fun ne => ne exit)))
  · exact (fanArc_disjoint_of_lt F gt _ _).symm

private theorem fanJog_disjoint_stub (F : Formula n) (a b : Fin (grouped F).length)
    (exitA relayB exitB : Bool) (apart : a ≠ b ∨ relayB = false ∨ exitA ≠ exitB) :
    Disjoint (support (fanRoute F a (!exitA))) (support (fanStub F b relayB exitB).route) := by
  obtain ⟨_, listed, trace⟩ := (fanStub F b relayB exitB).supporting_route
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨same, point⟩ := fanRoute_tile_contact F a b (!exitA) listed hp (trace ▸ hq)
  subst b
  have incident := (fanStub F a relayB exitB).incident_of_terminal
    (fanRelayPort F a) exitA (fanRelayPort_landing F a exitA) (point ▸ hq)
  rw [show (fanRelayPort F a).val = 0 by rfl, Nat.mul_zero, Nat.zero_add] at incident
  cases relayB <;> cases exitA <;> cases exitB
  all_goals
    first
    | exact (apart.elim (fun h => h rfl) (fun h => h.elim (fun h => by contradiction)
        (fun h => h rfl))).elim
    | rcases incident with h | h <;> exact (show ¬ _ by decide) h

private theorem fanRelayLink_disjoint_rail (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) {t : Route}
    (rail : ∀ {p}, p ∈ support t → p.1 = 288 * (F.length : ℝ) + 92) :
    Disjoint (support (fanRelayLinkRoute F lane exit)) (support t) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  rw [(fanRelayLinkRoute_join F lane exit).2.2.1] at hp
  rcases hp with jog | atStub
  · have bound := (support_bounds_of_points (fun _ h => fanRoute_fits F lane (!exit) h) jog).2.1
    push_cast at bound
    linarith only [bound, rail hq]
  · have atStub' : p ∈ support (fanStub F lane true exit).route := by cases exit <;> exact atStub
    obtain ⟨_, listed, trace⟩ := (fanStub F lane true exit).supporting_route
    obtain ⟨upper, point⟩ := placedFanTile_rail_contact F lane listed (trace ▸ atStub')
      ((rail hq).trans (variableRail_realX F 0 false).symm)
    apply fanArc_avoids_rail F lane upper (fanStub F lane true exit) _ _ (point ▸ atStub')
    all_goals cases exit <;> cases upper <;> decide

private theorem fanRelayLink_disjoint_stub (F : Formula n) {a b : Fin (grouped F).length}
    {exitA relayB exitB : Bool} (apart : a ≠ b ∨ relayB = false ∨ exitA ≠ exitB) :
    Disjoint (support (fanRelayLinkRoute F a exitA))
      (support (fanStub F b relayB exitB).route) := by
  rw [(fanRelayLinkRoute_join F a exitA).2.2.1, Set.disjoint_union_left]
  refine ⟨fanJog_disjoint_stub F a b exitA relayB exitB apart, ?_⟩
  have stubApart : a ≠ b ∨ true ≠ relayB ∨ exitA ≠ exitB :=
    apart.imp id (Or.imp (fun h => by rw [h]; decide) id)
  have stub := fanStub_disjoint F (relayA := true) stubApart
  cases exitA <;> exact stub

/-- A final relay jog and its fan stub avoid every other variable connector. -/
theorem GridVariableConnector.disjoint_fanRelay {F : Formula n} {r : Route}
    (kind : GridVariableConnector F r) (lane : Fin (grouped F).length) (exit : Bool)
    (different : fanRelayLinkRoute F lane exit ≠ r) :
    Disjoint (support (fanRelayLinkRoute F lane exit)) (support r) := by
  have pairRail {a b : Point} (ha : (a.1 : ℝ) = 288 * (F.length : ℝ) + 92)
      (hb : (b.1 : ℝ) = 288 * (F.length : ℝ) + 92) :
      Disjoint (support (fanRelayLinkRoute F lane exit)) (support [a, b]) :=
    fanRelayLink_disjoint_rail F lane exit
      (fun hit => (support_pair_x (ha.trans hb.symm) hit).trans ha)
  cases kind with
  | fanRelay other out =>
    have apart : lane ≠ other ∨ exit ≠ out :=
      not_and_or.mp fun ⟨rfl, rfl⟩ => different rfl
    rw [(fanRelayLinkRoute_join F other out).2.2.1, Set.disjoint_union_right]
    constructor
    · rw [(fanRelayLinkRoute_join F lane exit).2.2.1, Set.disjoint_union_left]
      constructor
      · exact fanRoute_disjoint F lane other (!exit) (!out)
          (apart.imp id (fun h e => h (by simpa only [Bool.not_not] using congrArg Bool.not e)))
      · have away := fanJog_disjoint_stub F other lane out true exit
          (apart.imp Ne.symm (fun h => Or.inr h.symm))
        cases exit <;> exact away.symm
    · have away := fanRelayLink_disjoint_stub F (relayB := true)
        (apart.imp id (fun h => Or.inr h))
      cases out <;> exact away
  | fanNext a b _ _ =>
    rw [fanTileLinkRoute_support, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨fanRelayLink_disjoint_stub F (a := lane) (b := a) (exitA := exit) (exitB := true)
        (Or.inr (Or.inl rfl)), pairRail (fanRail_realX F a true) (fanRail_realX F b false)⟩,
      fanRelayLink_disjoint_stub F (a := lane) (b := b) (exitA := exit) (exitB := false)
        (Or.inr (Or.inl rfl))⟩
  | fanStation other out _ =>
    rw [stationFanLinkRoute_support, Set.disjoint_union_right]
    constructor
    · rw [stationFanConnector_points]
      cases out
      · exact pairRail (variableRail_realX F _ false) (fanRail_realX F other false)
      · exact pairRail (fanRail_realX F other true) (variableRail_realX F _ true)
    · have away := fanRelayLink_disjoint_stub F (a := lane) (b := other)
        (exitA := exit) (exitB := out) (relayB := false) (Or.inr (Or.inl rfl))
      cases out <;> exact away
  | complement v positive out =>
    refine Set.disjoint_left.mpr fun p hp hq => ?_
    have fromArc {u w : ℕ} (arc : (complementPatch F v).Arc u w)
        (hit : p ∈ support arc.route) : False := by
      obtain ⟨_, listed, trace⟩ := arc.supporting_route
      rw [(fanRelayLinkRoute_join F lane exit).2.2.1] at hp
      rcases hp with jog | stub
      · have lower := (variableComplement_bounds F v listed (trace ▸ hit)).1.1
        rw [variableRail_realX] at lower
        have upper := (support_bounds_of_points (fun _ h => fanRoute_fits F lane (!exit) h) jog).2.1
        push_cast at upper
        linarith only [lower, upper]
      · have atStub : p ∈ support (fanStub F lane true exit).route := by cases exit <;> exact stub
        obtain ⟨_, shown, trace'⟩ := (fanStub F lane true exit).supporting_route
        exact Set.disjoint_left.mp (variableComplement_disjoint_fanTile F v lane listed shown)
          (trace ▸ hit) (trace' ▸ atStub)
    cases out
    · exact fromArc ((complementPatch F v).entryArc (complementPort F v positive)) hq
    · exact fromArc ((complementPatch F v).exitArc (complementPort F v positive)) hq
  | emptyStation v positive _ =>
    exact pairRail (variableRail_realX F _ false) (variableRail_realX F _ true)
  | variableBridge v positive _ =>
    exact pairRail (variableRail_realX F _ true) (variableRail_realX F _ false)

/-- The direct unused-station arc has a unique occurrence even though its
source also has an edge into the complement tile. -/
theorem emptyStationRoute_arc_count (F : Formula n) (v : Fin (n + 1)) (positive : Bool)
    (empty : ∀ o ∈ grouped F, (Base.signedVariable v positive : Name F) ≠
      .variable (target F o).1 (target F o).2) :
    let name : Name F := Base.signedVariable v positive
    let u := Numbering.branchNumber name
    (directedGraph F).edges.countP (· == (u, u + 1)) = 1 := by
  let name : Name F := Base.signedVariable v positive
  let op := (complementPatch F v).instruction
  have patched : ∃ patch ∈ routedProgram F,
      (Base.vertex name, !true) ∈ (patch.map Base.vertex).ports := by
    obtain ⟨_, _, plan, _⟩ := placedPatches_split_complement F v
    have installed : complementPatch F v ∈ placedPatches F := by
      rw [plan]
      exact List.mem_append_right _ List.mem_cons_self
    have inProgram : op ∈ routedProgram F := by
      rw [← placedPatches_instructions]
      exact List.mem_map_of_mem installed
    refine ⟨op, inProgram, ?_⟩
    change (Base.vertex name, false) ∈ (op.map Base.vertex).ports
    rw [op.mem_ports_map_iff (fun _ _ e => Base.vertex_inj e) (name, false)]
    rw [← complementPort_tag F v positive]
    exact List.getElem_mem (complementPort F v positive).isLt
  have count := directedGraph_count_base_arc_of_other_port F (Base.vertex name) true patched
    (y := Numbering.branchNumber name + 1)
  rw [Numbering.encode_baseVertex] at count
  exact count (emptyStationRoute_draws_arc F v positive empty).1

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

/-- The endpoint of a complement route in its tile reads an added grid vertex. -/
theorem complementStationRoute_internal_endpoint_lookup (F : Formula n) (v : Fin (n + 1))
    (positive exit : Bool) :
    ∃ i, (Numbering.baseNumbering F.length (relayNames F).length n).size ≤ i ∧
      (if exit then (complementStationRoute F v positive exit).head?
        else (complementStationRoute F v positive exit).getLast?) = (gridVertexPositions F)[i]? ∧
      i < (gridVertexPositions F).length := by
  obtain ⟨_, _, edge, head, last, added, _⟩ := complementStationRoute_numbered_arc F v positive exit
  exact internal_endpoint_lookup_of_numbered_arc F exit edge head last added

private abbrev InStationBand (F : Formula n) (rank : ℕ) (p : ℝ × ℝ) : Prop :=
  ((variableRailPoint F rank false).2 : ℝ) ≤ p.2 ∧
    p.2 ≤ (variableBaseHeight F (rank + 1) : ℝ)

private theorem InStationBand.disjoint {F : Formula n} {a b : ℕ} {p : ℝ × ℝ}
    (left : InStationBand F a p) (right : InStationBand F b p) (apart : a ≠ b) : False := by
  have mono : Monotone (variableBaseHeight F) :=
    (strictMono_nat_of_lt_succ fun i => by have := variableBaseHeight_succ F i; omega).monotone
  have separate {j k : ℕ} (lt : j < k) (one : InStationBand F j p)
      (two : InStationBand F k p) : False := by
    have bound := mono (Nat.succ_le_of_lt lt)
    have gap := (variableRailPoint_between_reserves F k false).1
    exact (by cast_linarith only [bound, gap, one.2, two.1])
  exact (lt_or_gt_of_ne apart).elim (fun h => separate h left right)
    (fun h => separate h right left)

private theorem fanArc_stationBand (F : Formula n) (lane : Fin (grouped F).length) {u v : ℕ}
    (arc : (fanPatch F lane).Arc u v) {p : ℝ × ℝ} (hp : p ∈ support arc.route) :
    InStationBand F (bucketRank (target F (grouped F)[lane.val])) p := by
  obtain ⟨_, listed, trace⟩ := arc.supporting_route
  exact placedFanTile_stationBand F lane listed (trace ▸ hp)

private theorem fanTileLinkRoute_stationBand (F : Formula n) (a b : Fin (grouped F).length)
    (adjacent : a.val + 1 = b.val)
    (same : target F (grouped F)[a.val] = target F (grouped F)[b.val])
    {p : ℝ × ℝ} (hp : p ∈ support (fanTileLinkRoute F a b)) :
    InStationBand F (bucketRank (target F (grouped F)[a.val])) p := by
  rw [fanTileLinkRoute_support] at hp
  rcases hp with (atA | rail) | atB
  · exact fanArc_stationBand F a (fanVariableExitArc F a) atA
  · have lt : a < b := by change a.val < b.val; omega
    obtain ⟨lo, hi⟩ := fanRail_stationBand F a b lt same rail
    have band := (variableRailPoint_between_reserves F (bucketRank (target F (grouped F)[a.val]))
      true).2
    exact ⟨lo.le, hi.le.trans (by exact_mod_cast band)⟩
  · exact (congrArg bucketRank same).symm ▸ fanArc_stationBand F b (fanVariableEntryArc F b) atB

private theorem stationFanLinkRoute_stationBand (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool)
    {p : ℝ × ℝ} (hp : p ∈ support (stationFanLinkRoute F lane exit)) :
    InStationBand F (bucketRank (target F (grouped F)[lane.val])) p := by
  rw [stationFanLinkRoute_support] at hp
  rcases hp with rail | atTile
  · obtain ⟨lo, hi⟩ := stationFanConnector_stationBand F lane exit rail
    have band := (variableRailPoint_between_reserves F (bucketRank (target F (grouped F)[lane.val]))
      true).2
    exact ⟨lo, hi.trans (by exact_mod_cast band)⟩
  · cases exit
    · exact fanArc_stationBand F lane (fanVariableEntryArc F lane) atTile
    · exact fanArc_stationBand F lane (fanVariableExitArc F lane) atTile

private theorem fanTileLinkRoute_disjoint_stationLink (F : Formula n)
    (a b lane : Fin (grouped F).length) (exit : Bool)
    (adjacent : a.val + 1 = b.val)
    (same : target F (grouped F)[a.val] = target F (grouped F)[b.val])
    (extreme : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] →
      if exit then j ≤ lane else lane ≤ j) :
    Disjoint (support (fanTileLinkRoute F a b)) (support (stationFanLinkRoute F lane exit)) := by
  by_cases h : bucketRank (target F (grouped F)[a.val]) =
      bucketRank (target F (grouped F)[lane.val])
  · have key := bucketRank_injective h
    cases exit
    · exact (stationFanLinkRoute_entry_disjoint_fanLink F (extreme a key) adjacent extreme).symm
    · exact fanLink_disjoint_stationFanLinkRoute_exit F
        (extreme b (same.symm.trans key)) adjacent extreme
  · exact Set.disjoint_left.mpr fun _ hp hq =>
      (fanTileLinkRoute_stationBand F a b adjacent same hp).disjoint
        (stationFanLinkRoute_stationBand F lane exit hq) h

private theorem stationFanLinkRoute_eq_or_disjoint (F : Formula n)
    (a b : Fin (grouped F).length) (exitA exitB : Bool)
    (extremeA : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[a.val] →
      if exitA then j ≤ a else a ≤ j)
    (extremeB : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[b.val] →
      if exitB then j ≤ b else b ≤ j) :
    stationFanLinkRoute F a exitA = stationFanLinkRoute F b exitB ∨
      Disjoint (support (stationFanLinkRoute F a exitA))
        (support (stationFanLinkRoute F b exitB)) := by
  by_cases h : bucketRank (target F (grouped F)[a.val]) = bucketRank (target F (grouped F)[b.val])
  · have key := bucketRank_injective h
    have orderA := extremeA b key.symm
    have orderB := extremeB a key
    cases exitA <;> cases exitB
    · obtain rfl : a = b := le_antisymm orderA orderB
      exact Or.inl rfl
    · exact Or.inr (stationFanLinkRoute_disjoint F orderA extremeA extremeB)
    · exact Or.inr (stationFanLinkRoute_disjoint F orderB extremeB extremeA).symm
    · obtain rfl : a = b := le_antisymm orderB orderA
      exact Or.inl rfl
  · exact Or.inr (Set.disjoint_left.mpr fun _ hp hq =>
      (stationFanLinkRoute_stationBand F a exitA hp).disjoint
        (stationFanLinkRoute_stationBand F b exitB hq) h)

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
  | false, false => (complementPatch F v).entryArc (complementPort F v false)
  | false, true => (complementPatch F v).exitArc (complementPort F v false)
  | true, false => (complementPatch F v).entryArc (complementPort F v true)
  | true, true => (complementPatch F v).exitArc (complementPort F v true)

private theorem complementStub_route (F : Formula n) (v : Fin (n + 1)) (positive exit : Bool) :
    (complementStub F v positive exit).route = complementStationRoute F v positive exit := by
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
  have lt : a < b := by change a.val < b.val; omega
  obtain ⟨_, listed, trace⟩ := (complementStub F v positive exit).supporting_route
  rw [complementStub_route] at trace
  rw [fanTileLinkRoute_support, Set.disjoint_union_left, Set.disjoint_union_left]
  refine ⟨⟨fanArc_disjoint_complement F a v positive exit (fanVariableExitArc F a), ?_⟩,
    fanArc_disjoint_complement F b v positive exit (fanVariableEntryArc F b)⟩
  rw [trace]
  exact fanRail_disjoint_complement F a b lt same v listed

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
    · apply Or.inr
      rw [← complementStub_route F u signA exitA, ← complementStub_route F u signB exitB]
      exact PlacedPatch.Arc.disjoint_of_endpoints _ _ (slabStubLabels_disjoint h)
  · exact Or.inr (separate gt signB signA exitB exitA).symm

private theorem stationFanLinkRoute_complement_contact (F : Formula n)
    (lane : Fin (grouped F).length) (exit : Bool) (v : Fin (n + 1))
    (positive out : Bool) {p : ℝ × ℝ}
    (hp : p ∈ support (stationFanLinkRoute F lane exit))
    (hq : p ∈ support (complementStationRoute F v positive out)) :
    SharedRouteEndpoint (stationFanLinkRoute F lane exit)
      (complementStationRoute F v positive out) p := by
  rw [stationFanLinkRoute_support] at hp
  rcases hp with onRail | stub
  · obtain ⟨_, listed, trace⟩ := (complementStub F v positive out).supporting_route
    rw [complementStub_route] at trace
    have point := stationFanConnector_complement_contact F lane exit v listed onRail (trace ▸ hq)
    have x := (congrArg Prod.fst point).trans (variableRail_realX F _ exit)
    obtain ⟨q, point', endComp⟩ := complementStationRoute_contact_rail F v positive out hq x
    have same := realPoint_injective (point.symm.trans point')
    have ends := (stationFanLinkRoute_join F lane exit).2.2
    refine ⟨q, point', ?_, endComp⟩
    cases exit
    · exact Or.inl (same ▸ ends.1)
    · exact Or.inr (same ▸ ends.2.1)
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
  · have same := realPoint_injective (start.symm.trans point)
    exact Or.inl (same ▸ rfl)
  · have same := realPoint_injective (finish.symm.trans point)
    exact Or.inr (same ▸ rfl)

private theorem fanTileLinkRoute_eq_or_disjoint (F : Formula n) (a b c d : Fin (grouped F).length)
    (ab : a.val + 1 = b.val) (cd : c.val + 1 = d.val) :
    fanTileLinkRoute F a b = fanTileLinkRoute F c d ∨
      Disjoint (support (fanTileLinkRoute F a b)) (support (fanTileLinkRoute F c d)) := by
  rcases lt_trichotomy a c with lt | rfl | gt
  · exact Or.inr (fanTileLinkRoute_disjoint F ab cd lt)
  · have eq : b = d := Fin.ext (ab.symm.trans cd)
    subst d
    exact Or.inl rfl
  · exact Or.inr (fanTileLinkRoute_disjoint F cd ab gt).symm

private theorem disjoint_or_eq_contact {r s : Route} {p : ℝ × ℝ}
    (kind : r = s ∨ Disjoint (support r) (support s))
    (hp : p ∈ support r) (hq : p ∈ support s) : r = s ∨ SharedRouteEndpoint r s p := by
  rcases kind with same | away
  · exact Or.inl same
  · exact (Set.disjoint_left.mp away hp hq).elim

private theorem GridVariableConnector.contact_or_eq_fanRelay {F : Formula n} {s : Route}
    (right : GridVariableConnector F s) (a : Fin (grouped F).length) (exit : Bool)
    {p : ℝ × ℝ} (hp : p ∈ support (fanRelayLinkRoute F a exit)) (hq : p ∈ support s) :
    fanRelayLinkRoute F a exit = s ∨ SharedRouteEndpoint (fanRelayLinkRoute F a exit) s p := by
  by_cases same : fanRelayLinkRoute F a exit = s
  · exact Or.inl same
  · exact (Set.disjoint_left.mp (right.disjoint_fanRelay a exit same) hp hq).elim

private theorem GridVariableConnector.contact_or_eq_bridge {F : Formula n} {s : Route}
    (right : GridVariableConnector F s) (rank : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ support (Layout.variableBridge F rank)) (hq : p ∈ support s) :
    Layout.variableBridge F rank = s ∨
      SharedRouteEndpoint (Layout.variableBridge F rank) s p := by
  by_cases same : Layout.variableBridge F rank = s
  · exact Or.inl same
  · exact Or.inr (right.contact_bridge rank same hp hq)

/-- The supports of variable connectors can meet only at a shared endpoint,
unless the two connectors are the same route. -/
theorem GridVariableConnector.contact_or_eq {F : Formula n} {r s : Route}
    (left : GridVariableConnector F r) (right : GridVariableConnector F s) {p : ℝ × ℝ}
    (hp : p ∈ support r) (hq : p ∈ support s) :
    r = s ∨ SharedRouteEndpoint r s p := by
  revert hp hq
  exact match left, right with
  | .fanRelay lane exit, other => fun hp hq => other.contact_or_eq_fanRelay lane exit hp hq
  | other, .fanRelay lane exit => fun hp hq =>
      (other.contact_or_eq_fanRelay lane exit hq hp).imp Eq.symm SharedRouteEndpoint.symm
  | .variableBridge v positive _, other => fun hp hq => other.contact_or_eq_bridge _ hp hq
  | other, .variableBridge v positive _ => fun hp hq =>
      (other.contact_or_eq_bridge _ hq hp).imp Eq.symm SharedRouteEndpoint.symm
  | .fanNext a b ab _, .fanNext c d cd _ => fun hp hq =>
      disjoint_or_eq_contact (fanTileLinkRoute_eq_or_disjoint F a b c d ab cd) hp hq
  | .fanNext a b ab same, .fanStation lane exit extreme => fun hp hq =>
      (Set.disjoint_left.mp
        (fanTileLinkRoute_disjoint_stationLink F a b lane exit ab same extreme) hp hq).elim
  | .fanStation lane exit extreme, .fanNext a b ab same => fun hp hq =>
      (Set.disjoint_left.mp
        (fanTileLinkRoute_disjoint_stationLink F a b lane exit ab same extreme) hq hp).elim
  | .fanNext a b ab same, .complement v positive exit => fun hp hq =>
      (Set.disjoint_left.mp (fanTileLinkRoute_disjoint_complement F a b ab same v positive exit)
        hp hq).elim
  | .complement v positive exit, .fanNext a b ab same => fun hp hq =>
      (Set.disjoint_left.mp (fanTileLinkRoute_disjoint_complement F a b ab same v positive exit)
        hq hp).elim
  | .fanNext a b ab same, .emptyStation v positive empty => fun hp hq =>
      ((emptyStationRoute_stationBand F _ hq).disjoint
        (fanTileLinkRoute_stationBand F a b ab same hp)
        (emptyStationRank_ne_fan F v positive empty a)).elim
  | .emptyStation v positive empty, .fanNext a b ab same => fun hp hq =>
      ((emptyStationRoute_stationBand F _ hp).disjoint
        (fanTileLinkRoute_stationBand F a b ab same hq)
        (emptyStationRank_ne_fan F v positive empty a)).elim
  | .fanStation a ea aa, .fanStation b eb bb => fun hp hq =>
      disjoint_or_eq_contact (stationFanLinkRoute_eq_or_disjoint F a b ea eb aa bb) hp hq
  | .fanStation lane exit _, .complement v positive out => fun hp hq =>
      Or.inr (stationFanLinkRoute_complement_contact F lane exit v positive out hp hq)
  | .complement v positive out, .fanStation lane exit _ => fun hp hq =>
      Or.inr (stationFanLinkRoute_complement_contact F lane exit v positive out hq hp).symm
  | .fanStation lane exit _, .emptyStation v positive empty => fun hp hq =>
      ((emptyStationRoute_stationBand F _ hq).disjoint
        (stationFanLinkRoute_stationBand F lane exit hp)
        (emptyStationRank_ne_fan F v positive empty lane)).elim
  | .emptyStation v positive empty, .fanStation lane exit _ => fun hp hq =>
      ((emptyStationRoute_stationBand F _ hp).disjoint
        (stationFanLinkRoute_stationBand F lane exit hq)
        (emptyStationRank_ne_fan F v positive empty lane)).elim
  | .complement _ _ _, .complement _ _ _ => fun hp hq =>
      disjoint_or_eq_contact (complementStationRoute_eq_or_disjoint F) hp hq
  | .emptyStation _ _ _, .complement v positive exit => fun hp hq =>
      Or.inr (emptyStationRoute_contact_complement F _ v positive exit hp hq)
  | .complement v positive exit, .emptyStation _ _ _ => fun hp hq =>
      Or.inr (emptyStationRoute_contact_complement F _ v positive exit hq hp).symm
  | .emptyStation v a _, .emptyStation w b _ => fun hp hq => by
      by_cases same : 2 * v.val + (!a).toNat = 2 * w.val + (!b).toNat
      · exact Or.inl (congrArg (emptyStationRoute F) same)
      · exact ((emptyStationRoute_stationBand F _ hp).disjoint
          (emptyStationRoute_stationBand F _ hq) same).elim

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
  · have zero : k % 2 = 0 := by omega
    simp [zero]

private theorem gridBaseSource_draws_arc (F : Formula n) {x y : ℕ}
    (bound : x < (Numbering.baseNumbering F.length (relayNames F).length n).size)
    (edge : (x, y) ∈ (directedGraph F).edges) :
    ∃ route : Route, IsOrthogonal route ∧ IsSimple route ∧
      route.head? = (gridVertexPositions F)[x]? ∧ route.getLast? = (gridVertexPositions F)[y]? ∧
      GridSourceRoute F x route := by
  by_cases clause : x < 24 * F.length
  · let c : Fin F.length := ⟨x / 24, by omega⟩
    let u : Fin 24 := ⟨x % 24, by omega⟩
    have source : x = 24 * c.val + u.val := by
      dsimp only [c, u]
      omega
    rw [source] at edge ⊢
    obtain ⟨route, orthogonal, simple, start, finish, kind⟩ := clauseSource_draws_arc F c u edge
    exact ⟨route, orthogonal, simple, start, finish, .clause c u kind⟩
  · let relayStart := 24 * F.length
    let stationStart := relayStart + 2 * (relayNames F).length
    by_cases relay : x < stationStart
    · let k := x - relayStart
      let station : Fin (relayNames F).length := ⟨k / 2, by
        dsimp only [k, stationStart] at *
        omega⟩
      let exit := k % 2 == 1
      have source : x = relayStart + 2 * station.val + exit.toNat := by
        rw [show exit.toNat = k % 2 from gridLabel_parity k]
        dsimp only [k, station, relayStart]
        omega
      rw [source] at edge ⊢
      obtain ⟨route, orthogonal, simple, start, finish, kind⟩ :=
        relaySource_draws_arc F station exit edge
      exact ⟨route, orthogonal, simple, start, finish, .relay station exit kind⟩
    · let k := x - stationStart
      have hk : k < 4 * n + 4 := by
        rw [Numbering.base_size] at bound
        dsimp only [k, stationStart, relayStart] at *
        omega
      let v : Fin (n + 1) := ⟨k / 4, by omega⟩
      let positive := !(k / 2 % 2 == 1)
      let exit := k % 2 == 1
      have sign : (!positive).toNat = k / 2 % 2 := by
        simp only [positive, Bool.not_not, gridLabel_parity]
      have source : x = Numbering.branchNumber
          (Base.signedVariable (m := F.length) (r := (relayNames F).length) v positive) +
            exit.toNat := by
        rw [Numbering.branchNumber_signedVariable, sign,
          show exit.toNat = k % 2 from gridLabel_parity k]
        dsimp only [v, k, stationStart, relayStart] at *
        omega
      rw [source] at edge ⊢
      obtain ⟨route, orthogonal, simple, start, finish, kind⟩ :=
        signedVariableSource_draws_arc F v positive exit edge
      exact ⟨route, orthogonal, simple, start, finish, .station v positive exit kind⟩

/-- Every listed directed arc of the Plesník output has a simple orthogonal route
with the prescribed grid endpoints and its concrete layout origin. -/
theorem gridSource_draws_arc (F : Formula n) {x y : ℕ}
    (edge : (x, y) ∈ (directedGraph F).edges) :
    ∃ route : Route, IsOrthogonal route ∧ IsSimple route ∧
      route.head? = (gridVertexPositions F)[x]? ∧ route.getLast? = (gridVertexPositions F)[y]? ∧
      GridSourceRoute F x route := by
  rcases directedGraph_source_label_cases F edge with ⟨u, rfl⟩ |
    ⟨before, op, after, offset, program, rfl⟩
  · exact gridBaseSource_draws_arc F (Fin.isLt _) edge
  · rw [← placedPatches_instructions] at program
    obtain ⟨pre, rest, plan, rfl, tail⟩ := List.map_eq_append_iff.mp program
    cases rest with
    | nil => cases tail
    | cons tile post =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj tail
      have mem : tile ∈ placedPatches F := by
        rw [plan]
        exact List.mem_append_right _ List.mem_cons_self
      rcases placedPatches_cases F mem with ⟨j, i, rfl⟩ | ⟨lane, rfl⟩ | ⟨v, rfl⟩
      · obtain ⟨route, orthogonal, simple, start, finish, kind⟩ :=
          columnTileSource_draws_arc F j i pre post plan offset edge
        exact ⟨route, orthogonal, simple, start, finish, .column j i pre post plan offset kind⟩
      · obtain ⟨route, orthogonal, simple, start, finish, kind⟩ :=
          fanTileSource_draws_arc F lane pre post plan offset edge
        exact ⟨route, orthogonal, simple, start, finish, .fan lane pre post plan offset kind⟩
      · obtain ⟨route, orthogonal, simple, start, finish, kind⟩ :=
          complementTileSource_draws_arc F v pre post plan offset edge
        exact ⟨route, orthogonal, simple, start, finish, .complement v pre post plan offset kind⟩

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
  refine ⟨?_, draws, ?_⟩
  · rw [ThreeOr.capGraph_edges]
    decide +kernel
  · exact directedGraph_count_clause_cap_arc connectorFixture c
      (u := 0) (v := 2) (by decide +kernel)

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
  refine ⟨internal, by simpa [c] using arc, ?_⟩
  intro entry
  subst exit
  have h := clauseSource_draws_arc connectorFixture c (ThreeOr.site literal)
    (y := internal) (by
      simpa only [Bool.toNat_false, Nat.add_zero, Bool.false_eq_true, ite_false] using arc)
  obtain ⟨route, _, simple, head, last, family⟩ := h
  exact ⟨route, simple, by simpa [c] using head, last, family⟩

private def firstGapColumn (east : Bool) : Fin (columns connectorFixture) :=
  ⟨if east then 0 else 1, by rw [columns_eq]; cases east <;> decide⟩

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
  let k : Fin (columns connectorFixture) := ⟨0, by rw [columns_eq]; omega⟩
  have adjacent : j.val = k.val + (if east then 0 else 1) := by cases east <;> rfl
  let bottom : Fin (3 * connectorFixture.length) := ⟨0, by decide⟩
  have leaf := columnLane_exists connectorFixture j bottom
  obtain ⟨i, lane, align⟩ := leaf
  let row : Fin (orderAt connectorFixture (k.val + 1)).length := ⟨
    columnLane connectorFixture j i.val + lane.val, by
      rw [orderAt_length]
      exact columnLane_lt connectorFixture j i lane⟩
  have rowVal : row.val = 0 := align
  have rankTwo :
      (relayId connectorFixture k (orderAt connectorFixture (k.val + 1))[row.val]).val = 2 := by
    rw [relayId_atLane]
    have first : k.val = 0 := rfl
    simp [first, rowVal, connectorFixture]
  obtain ⟨port, _, _, _, _, internal, arc, start, finish, ⟨before, after, plan, number⟩, _⟩ :=
    relayArm_draws_arc connectorFixture j k east exit adjacent i lane
  refine ⟨i, port, before, after, plan, ?_⟩
  have base : (Numbering.baseNumbering connectorFixture.length
      (relayNames connectorFixture).length 1).size = 74 := by
    simp [Numbering.base_size, relay_count, columns_eq, connectorFixture]
  dsimp only
  rw [base] at number
  rw [number] at arc start finish
  rw [rankTwo] at arc start finish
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
    have atTurn := (relayTurn_endpoints 0 3 true).1
    have atExit : (((columnPatch connectorFixture j i).exitArc port).route ++
        (relayArm 0 0 false !east).tail).getLast? = some (relayPoint 0 0 false) := by
      simp [relayArm, List.getLast?_append]
    exact ⟨Or.inl ⟨_, List.mem_of_head? atTurn, rfl⟩,
      Or.inl ⟨_, List.mem_of_getLast? atExit, rfl⟩⟩

-- The lowest lane of the final column attaches to the fan at relay labels 64 and 65.
private example (exit : Bool) :
    ∃ internal, (if exit then (internal, 65) else (64, internal)) ∈
      (directedGraph connectorFixture).edges ∧
      (gridVertexPositions connectorFixture)[if exit then 65 else 64]? =
        (if exit then (fanRelayLinkRoute connectorFixture
          ⟨0, by rw [grouped_length]; decide⟩ exit).getLast? else
          (fanRelayLinkRoute connectorFixture ⟨0, by rw [grouped_length]; decide⟩ exit).head?) := by
  let lane : Fin (grouped connectorFixture).length := ⟨0, by rw [grouped_length]; decide⟩
  have nonempty : connectorFixture ≠ [] := by decide
  have labels := relayId_final_first connectorFixture nonempty
  have rank : (relayId connectorFixture (lastCol connectorFixture)
      (grouped connectorFixture)[lane.val]).val = 20 := by
    change (relayId connectorFixture (lastCol connectorFixture)
      (grouped connectorFixture)[lane.val]).val = _ at labels
    simpa [relay_count, columns_eq, connectorFixture] using labels
  obtain ⟨_, _, _, internal, arc, start, finish, _⟩ :=
    fanRelayLinkRoute_draws_arc connectorFixture lane exit
  simp only [rank] at arc start finish
  cases exit
  · exact ⟨internal, arc, start⟩
  · exact ⟨internal, arc, finish⟩

-- A downward bridge runs from last to first, and an upward bridge from first to last.
private example :
    (27, 28) ∈ (directedGraph connectorFixture).edges ∧
      (gridVertexPositions connectorFixture)[27]? = (relayBridge 0 0).getLast? ∧
      (gridVertexPositions connectorFixture)[28]? = (relayBridge 0 0).head? ∧
    (31, 32) ∈ (directedGraph connectorFixture).edges ∧
      (gridVertexPositions connectorFixture)[31]? = (relayBridge 1 0).head? ∧
      (gridVertexPositions connectorFixture)[32]? = (relayBridge 1 0).getLast? := by
  let j0 : Fin (columns connectorFixture) := ⟨0, by rw [columns_eq]; decide⟩
  let j1 : Fin (columns connectorFixture) := ⟨1, by rw [columns_eq]; decide⟩
  have down := relayBridge_draws_arc connectorFixture j0 0 (by decide)
  have up := relayBridge_draws_arc connectorFixture j1 0 (by decide)
  exact ⟨down.1, down.2.1, down.2.2, up.1, up.2.1, up.2.2⟩

-- The first turn joins bottom ports and the second joins top ports.
private example :
    (29, 30) ∈ (directedGraph connectorFixture).edges ∧
      (gridVertexPositions connectorFixture)[29]? = (relayTurn 0 3 true).head? ∧
      (gridVertexPositions connectorFixture)[30]? = (relayTurn 0 3 true).getLast? ∧
    (35, 36) ∈ (directedGraph connectorFixture).edges ∧
      (gridVertexPositions connectorFixture)[35]? = (relayTurn 1 3 false).head? ∧
      (gridVertexPositions connectorFixture)[36]? = (relayTurn 1 3 false).getLast? := by
  let j0 : Fin (columns connectorFixture) := ⟨0, by rw [columns_eq]; decide⟩
  let j1 : Fin (columns connectorFixture) := ⟨1, by rw [columns_eq]; decide⟩
  have lower := relayTurn_draws_arc connectorFixture j0 (by
    change 1 < columns connectorFixture
    rw [columns_eq]
    decide)
  have upper := relayTurn_draws_arc connectorFixture j1 (by
    change 2 < columns connectorFixture
    rw [columns_eq]
    decide)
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
  let station : Fin (relayNames connectorFixture).length := ⟨20, count.symm ▸ by decide⟩
  have columnsCount : columns connectorFixture = 7 := by
    rw [columns_eq]
    decide
  have transfer : (65, 66) ∈ (directedGraph connectorFixture).edges := by
    simpa [relayToStationsSource, relay_count, columns_eq, connectorFixture] using
      (relayToStations_draws_arc connectorFixture (by decide)).1
  obtain ⟨route, _, _, first, last, family⟩ :=
    relaySource_draws_arc connectorFixture station true (y := 66) transfer
  refine ⟨transfer, route, ?_, first, last⟩
  cases family with
  | bridge j lane near source =>
      have bound : j.val < 7 := columnsCount ▸ j.isLt
      change lane + 1 < 3 at near
      change 20 = j.val * 3 + (if j.val % 2 = 0 then 3 - 1 - (lane + 1) else lane) at source
      split at source <;> omega
  | turn j next source =>
      have bound : j.val + 1 < 7 := columnsCount ▸ next
      change 21 = (j.val + 1) * 3 at source
      omega
  | toStations => rfl

-- The negative station bridges to the spare pair, and the last spare closes the host cycle.
private example :
    let F : Formula 1 := []
    (3, 4) ∈ (directedGraph F).edges ∧ (7, 0) ∈ (directedGraph F).edges ∧
      ∃ bridge ret : Route, bridge.head? = (gridVertexPositions F)[3]? ∧
        bridge.getLast? = (gridVertexPositions F)[4]? ∧
        ret.head? = (gridVertexPositions F)[7]? ∧ ret.getLast? = (gridVertexPositions F)[0]? ∧
        SignedVariableSourceRoute F 0 false true bridge ∧
        SignedVariableSourceRoute F (Fin.last 1) false true ret := by
  intro F
  have bridge : (3, 4) ∈ (directedGraph F).edges := by
    simpa [F, relay_count] using (variableBridge_draws_arc F 0 false (Or.inl (by decide))).1
  have ret : (7, 0) ∈ (directedGraph F).edges := by
    simpa [F, hostReturnSource, relay_count] using (hostReturn_draws_arc F).1
  obtain ⟨r, _, _, start, finish, bridgeRoute⟩ :=
    signedVariableSource_draws_arc F 0 false true (y := 4)
      (by simpa [F, Numbering.branchNumber_signedVariable, relay_count] using bridge)
  obtain ⟨s, _, _, back, root, returnRoute⟩ :=
    signedVariableSource_draws_arc F (Fin.last 1) false true (y := 0)
      (by simpa [F, Numbering.branchNumber_signedVariable, relay_count] using ret)
  exact ⟨bridge, ret, r, s,
    by simpa [F, Numbering.branchNumber_signedVariable, relay_count] using start, finish,
    by simpa [F, Numbering.branchNumber_signedVariable, relay_count] using back,
    root, bridgeRoute, returnRoute⟩

-- Both spare signs have their alternate rail arc and both complement boundary arcs.
private example :
    let F : Formula 0 := []
    (0, 1) ∈ (directedGraph F).edges ∧ (2, 3) ∈ (directedGraph F).edges ∧
      ∀ positive exit : Bool, ∃ u w, (u, w) ∈ (directedGraph F).edges ∧
        (gridVertexPositions F)[u]? = (complementStationRoute F 0 positive exit).head? ∧
        (gridVertexPositions F)[w]? = (complementStationRoute F 0 positive exit).getLast? := by
  intro F
  have edge (positive : Bool) := (emptyStationRoute_draws_arc F 0 positive
    (fun o _ => Fin.elim0 o.1)).1
  refine ⟨?_, ?_, ?_⟩
  · simpa [F, Numbering.branchNumber_signedVariable, relay_count] using edge true
  · simpa [F, Numbering.branchNumber_signedVariable, relay_count] using edge false
  · intro positive exit
    obtain ⟨u, w, arc, start, finish, _⟩ := complementStationRoute_draws_arc F 0 positive exit
    exact ⟨u, w, arc, start, finish⟩

-- The two exits of the spare pair's complement use different offsets and station labels.
private example (positive : Bool) :
    let F : Formula 0 := []
    let tile := complementPatch F 0
    let port := complementPort F 0 positive
    ∃ before after, placedPatches F = before ++ tile :: after ∧
      let source := 4 + ((before.map PlacedPatch.instruction).map Numbering.added).sum +
        (if positive then 3 else 4)
      let target := if positive then 1 else 3
      (source, target) ∈ (directedGraph F).edges ∧
        ∃ route : Route, ComplementTileSourceRoute F 0 (tile.instruction.exitOffset port) route ∧
          route.head? = (gridVertexPositions F)[source]? ∧
          route.getLast? = (gridVertexPositions F)[target]? := by
  intro F tile port
  obtain ⟨before, after, plan, only⟩ := placedPatches_split_complement F 0
  have program := congrArg (List.map PlacedPatch.instruction) plan
  rw [placedPatches_instructions, List.map_append, List.map_cons] at program
  have tag : tile.instruction.port port = (Base.signedVariable 0 positive, false) :=
    complementPort_tag F 0 positive
  have away := instructions_avoid (fun q hq => only positive q (List.mem_append_left _ hq))
  have edge := mem_directedGraph_tile_exit_to_base F _ _ tile.instruction program port
    (by
      rw [tag]
      exact away)
  dsimp only at edge
  rw [tag, Numbering.encode_baseSignedVariable_dest] at edge
  have base : (Numbering.baseNumbering F.length (relayNames F).length 0).size = 4 := by
    simp [F, Numbering.base_size, relay_count]
  have source : (tile.instruction.exitOffset port).val = (if positive then 3 else 4) := by
    cases positive <;> rfl
  have target : Numbering.branchNumber
      (Base.signedVariable (m := F.length) (r := (relayNames F).length) (0 : Fin 1) positive) + 1 =
        (if positive then 1 else 3) := by
    cases positive <;> simp [F, Numbering.branchNumber_signedVariable, relay_count]
  rw [target] at edge
  obtain ⟨route, _, _, start, finish, family⟩ :=
    complementTileSource_draws_arc F 0 before after plan (tile.instruction.exitOffset port) edge
  exact ⟨before, after, plan, by simpa only [base, source] using edge,
    route, family, by simpa only [base, source] using start, finish⟩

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

-- For an empty formula the signed spare station uses both the rail and its complement.
private example (positive : Bool) :
    let F : Formula 0 := []
    let source := Numbering.branchNumber
      (Base.signedVariable (m := F.length) (r := (relayNames F).length) (0 : Fin 1) positive)
    ∃ rail tile : Route, IsSimple rail ∧ IsSimple tile ∧
      rail.head? = (gridVertexPositions F)[source]? ∧
      rail.getLast? = (gridVertexPositions F)[source + 1]? ∧
      tile.head? = (gridVertexPositions F)[source]? ∧
      SignedVariableSourceRoute F 0 positive false rail ∧
      SignedVariableSourceRoute F 0 positive false tile := by
  intro F source
  have alternate := (emptyStationRoute_draws_arc F 0 positive
    (fun o _ => Fin.elim0 o.1)).1
  obtain ⟨_, y, edge, _, _, numbers⟩ := complementStationRoute_draws_arc F 0 positive false
  rw [(numbers rfl).1] at edge
  obtain ⟨rail, _, railSimple, railStart, railFinish, railRoute⟩ :=
    signedVariableSource_draws_arc F 0 positive false alternate
  obtain ⟨tile, _, tileSimple, tileStart, _, tileRoute⟩ :=
    signedVariableSource_draws_arc F 0 positive false edge
  exact ⟨rail, tile, railSimple, tileSimple, railStart, railFinish, tileStart, railRoute, tileRoute⟩

-- With a single occurrence of a signed variable, both station joins attach to the same tile.
private example :
    let F : Formula 3 := [fun i => (i, true)]
    let lane : Fin (grouped F).length := ⟨0, by decide⟩
    IsSimple (stationFanLinkRoute F lane false) ∧ IsSimple (stationFanLinkRoute F lane true) ∧
      Disjoint (support (stationFanLinkRoute F lane false))
        (support (stationFanLinkRoute F lane true)) ∧
      ∀ exit : Bool, ∃ u v, (u, v) ∈ (directedGraph F).edges ∧
        (gridVertexPositions F)[u]? = (stationFanLinkRoute F lane exit).head? ∧
        (gridVertexPositions F)[v]? = (stationFanLinkRoute F lane exit).getLast? ∧
        (exit = false → ∃ route : Route, IsSimple route ∧
          route.head? = (gridVertexPositions F)[u]? ∧
          route.getLast? = (gridVertexPositions F)[v]? ∧
          let key := target F (grouped F)[lane.val]
          SignedVariableSourceRoute F key.1.castSucc key.2 false route) := by
  intro F lane
  have onlyLane : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] → j = lane := by decide
  have first : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] → lane ≤ j :=
    fun j e => (onlyLane j e).symm.le
  have last : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] → j ≤ lane :=
    fun j e => (onlyLane j e).le
  refine ⟨(stationFanLinkRoute_entry_valid F lane first).2.2.2,
    (stationFanLinkRoute_exit_valid F lane last).2.2.2,
    stationFanLinkRoute_disjoint F le_rfl first last, ?_⟩
  intro exit
  have extreme : ∀ j : Fin (grouped F).length,
      target F (grouped F)[j.val] = target F (grouped F)[lane.val] →
        if exit then j ≤ lane else lane ≤ j := by
    cases exit
    · exact first
    · exact last
  obtain ⟨u, v, arc, start, finish, numbers⟩ :=
    stationFanLinkRoute_draws_arc F lane exit extreme
  refine ⟨u, v, arc, start, finish, ?_⟩
  intro entry
  subst exit
  let key := target F (grouped F)[lane.val]
  have label := (numbers rfl).1
  rw [label] at arc ⊢
  have link := signedVariableSource_draws_arc F key.1.castSucc key.2 false (y := v) (by
    simpa only [Base.signedVariable, Fin.lastCases_castSucc, Bool.toNat_false, Nat.add_zero]
      using arc)
  obtain ⟨route, _, simple, coveredStart, coveredFinish, family⟩ := link
  exact ⟨route, simple, coveredStart, coveredFinish, family⟩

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
  have arc := fanTileSource_draws_arc F b (before ++ [fanPatch F c]) after plan
    ((fanPatch F b).instruction.exitOffset (fanVariablePort F b))
    (by simpa only [List.map_append, List.map_cons, List.map_nil] using edge)
  obtain ⟨route, _, _, start, finish, family⟩ := arc
  refine ⟨(fanTileLinkRoute_valid F b c rfl).2.2.2, fanTileLinkRoute_disjoint F rfl rfl (by decide),
    before, after, plan, edge, route, family, ?_, finish⟩
  have width : Numbering.added (fanPatch F c).instruction = 8 := rfl
  have port : ((fanPatch F b).instruction.exitOffset (fanVariablePort F b)).val = 4 := rfl
  simpa only [List.map_append, List.map_cons, List.map_nil, width, port] using start

end Cslib.Complexity.Plesnik.Layout
