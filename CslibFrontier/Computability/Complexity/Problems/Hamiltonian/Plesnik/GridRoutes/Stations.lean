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
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes.FanLinks
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridArcs
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GridRoutes.Internal.Support
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.RoutedPorts

/-!
# Signed variable stations, complement tiles, and host-cycle return routes

Certify unused-station rail arcs (`emptyStationRoute_draws_arc`), complement-tile boundary and
source routes (`complementStationRoute`, `ComplementTileSourceRoute`), host-cycle bridges and
return (`variableBridge_draws_arc`, `hostReturn_draws_arc`), and complete classification of arcs
leaving a signed variable station (`SignedVariableSourceRoute`).
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal SlotGraph
open Internal

variable {n : ℕ}

/-! ### Unused stations and complement tiles -/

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
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (placedPatches_instructions F ▸ hq)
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
  ⟨(!positive).toNat, by
    change (!positive).toNat < 2
    cases positive <;> decide⟩

/-- The complement tile's port for `positive` has index `(!positive).toNat`. -/
theorem complementPort_val (F : Formula n) (v : Fin (n + 1)) (positive : Bool) :
    (complementPort F v positive).val = (!positive).toNat := by
  rfl

private theorem complementPort_tag (F : Formula n) (v : Fin (n + 1)) (positive : Bool) :
    (complementPatch F v).instruction.port (complementPort F v positive) =
      (Base.signedVariable v positive, false) := by
  cases positive <;> rfl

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
    refine ⟨op, placedPatches_instructions F ▸ List.mem_map_of_mem (complementPatch_mem F v), ?_⟩
    change (Base.vertex name, false) ∈ (op.map Base.vertex).ports
    rw [op.mem_ports_map_iff (fun _ _ e => Base.vertex_inj e) (name, false),
      ← complementPort_tag F v positive]
    exact List.getElem_mem (complementPort F v positive).isLt
  have count := directedGraph_count_base_arc_of_other_port F (Base.vertex name) true patched
    (y := Numbering.branchNumber name + 1)
  rw [Numbering.encode_baseVertex] at count
  exact count (emptyStationRoute_draws_arc F v positive empty).1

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
  let arc := portArc (complementPatch F v) (complementPort F v positive) exit
  have h : complementStationRoute F v positive exit = arc.route := (portArc_route _ _ _).symm
  exact h ▸ ⟨arc.orthogonal, arc.simple, fun _ hp =>
    arc_point_bounds arc (variableComplement_fits F v) hp⟩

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
  let i := complementPort F v positive
  have tag := complementPort_tag F v positive
  have avoid : ∀ q ∈ (if exit then before else after).map PlacedPatch.instruction,
      tile.instruction.port i ∉ q.ports := by
    rw [tag]
    cases exit
    · exact instructions_avoid fun p hp => only positive p (List.mem_append_right _ hp)
    · exact instructions_avoid fun p hp => only positive p (List.mem_append_left _ hp)
  obtain ⟨edge, head, last, dest⟩ := draw_split_port_arc F before after tile plan i exit
    (complementStationRoute F v positive exit) avoid
    (fun _ => by
      rw [tag]
      exact Numbering.encode_baseSignedVariable_dest v positive false)
    (by
      cases exit
      · dsimp only [complementStationRoute]
        rw [tag]
        exact ((tile.entryArc i).start.trans
          (congrArg some (complementTerminal F v positive false))).trans
          (gridVertexPositions_signedVariable F v positive false).symm
      · rfl)
    (by
      cases exit
      · rfl
      · rw [tag]
        exact complementStationRoute_exit_end F v positive)
  dsimp only at edge head last dest
  rw [tag] at edge head last dest
  cases exit
  · exact ⟨_, _, edge, head, last, Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
      fun _ => ⟨rfl, dest rfl⟩⟩
  · exact ⟨_, _, edge, head, last, Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
      fun h => by contradiction⟩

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

/-- The endpoint of a complement route in its tile reads an added grid vertex. -/
theorem complementStationRoute_internal_endpoint_lookup (F : Formula n) (v : Fin (n + 1))
    (positive exit : Bool) :
    ∃ i, (Numbering.baseNumbering F.length (relayNames F).length n).size ≤ i ∧
      (if exit then (complementStationRoute F v positive exit).head?
        else (complementStationRoute F v positive exit).getLast?) = (gridVertexPositions F)[i]? ∧
      i < (gridVertexPositions F).length := by
  obtain ⟨_, _, edge, head, last, added, _⟩ := complementStationRoute_numbered_arc F v positive exit
  exact internal_endpoint_lookup_of_numbered_arc F exit edge head last added

/-! ### Complement tile outgoing source routes -/

private theorem complementPort_count (F : Formula n) (v : Fin (n + 1)) (positive : Bool) :
    ((routedProgram F).flatMap Patch.ports).count
      ((complementPatch F v).instruction.port (complementPort F v positive)) ≤ 1 := by
  obtain ⟨pre, post, plan, only⟩ := placedPatches_split_complement F v
  let tile := complementPatch F v
  let port := complementPort F v positive
  have program := routedProgram_split F plan
  have absent : tile.instruction.port port ∉
      ((pre ++ post).map PlacedPatch.instruction).flatMap Patch.ports := by
    rw [complementPort_tag F v positive]
    exact fun h => let ⟨q, mem, hit⟩ := List.mem_flatMap.mp h
      instructions_avoid (only positive) q mem hit
  have once : tile.instruction.ports.count (tile.instruction.port port) = 1 :=
    List.count_eq_one_of_mem
      (routedProgram_ports_nodup F (program ▸ List.mem_append_right _ List.mem_cons_self))
      (List.getElem_mem port.isLt)
  have rest := List.count_eq_zero.mpr absent
  simp only [List.map_append, List.flatMap_append, List.count_append] at rest
  rw [program]
  simp only [List.flatMap_append, List.flatMap_cons, List.count_append]
  dsimp only [tile, port] at rest once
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
  obtain ⟨w, rfl, internal⟩ | ⟨port, rfl, rfl⟩ :=
    mem_directedGraph_tile_source_cases F _ _ tile.instruction (routedProgram_split F plan) u edge
  · obtain ⟨arc, start, finish⟩ := tileInternalRoute_endpoints F before after tile plan u w internal
    exact ⟨arc.route, arc.orthogonal, arc.simple, start, finish, .internal u w arc⟩
  · have ⟨positive, hport⟩ : ∃ positive, port = complementPort F v positive := by
      have bound : port.val < 2 := port.isLt
      exact (eq_or_ne port.val 0).elim (fun h => ⟨true, Fin.ext h⟩)
        (fun _ => ⟨false, Fin.ext (show port.val = 1 by omega)⟩)
    subst hport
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

/-! ### Variable bridges, host return, and signed-station source routes -/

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
  have hrank : rank < 2 * n + 1 := by
    have := i.isLt
    cases positive <;> rcases next with _ | _ <;> dsimp only [rank] <;> simp at * <;> omega
  let src : Fin (Numbering.baseNumbering F.length (relayNames F).length n).size :=
    ⟨label, by
      rw [Numbering.base_size]
      dsimp only [label]
      omega⟩
  obtain ⟨enabled, dest, disabled⟩ := Numbering.baseVariableBridge_basic
    (m := F.length) (r := (relayNames F).length) i positive next
  have edges (y : ℕ) := mem_directedGraph_odd_base_slot_iff F src
    (by
      dsimp only [src, label]
      omega) (y := y) enabled dest disabled
  refine ⟨(edges _).mpr rfl, gridVertexPositions_rail F ⟨rank, by omega⟩ true, ?_,
    fun y => (edges y).mp⟩
  have index : label + 1 = 24 * F.length + 2 * (relayNames F).length + 2 * (rank + 1) + 0 := by
    dsimp only [label]
    omega
  change (gridVertexPositions F)[label + 1]? = some (variableRailPoint F (rank + 1) false)
  rw [index]
  exact gridVertexPositions_rail F ⟨rank + 1, by omega⟩ false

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
  let src : Fin (Numbering.baseNumbering F.length (relayNames F).length n).size :=
    ⟨hostReturnSource F, by
      rw [Numbering.base_size]
      dsimp only [hostReturnSource]
      omega⟩
  have hsrc : src = ⟨(Numbering.baseNumbering F.length (relayNames F).length n).size - 1, by
      rw [Numbering.base_size]
      omega⟩ := Fin.ext (by
    dsimp only [src, hostReturnSource]
    rw [Numbering.base_size]
    omega)
  obtain ⟨enabled, dest, disabled⟩ := Numbering.baseReturn_basic F.length (relayNames F).length n
  have edges (y : ℕ) : (hostReturnSource F, y) ∈ (directedGraph F).edges ↔ y = 0 :=
    mem_directedGraph_odd_base_slot_iff F src (by
      dsimp only [src, hostReturnSource]
      omega) (hsrc ▸ enabled) (hsrc ▸ dest) (hsrc ▸ disabled)
  refine ⟨(edges _).mpr rfl, ?_, ?_, fun y => (edges y).mp⟩
  · rw [(hostReturn_endpoints F).1]
    have idx : hostReturnSource F =
        24 * F.length + 2 * (relayNames F).length + 2 * (2 * n + 1) + 1 := by
      dsimp only [hostReturnSource]
      omega
    exact idx ▸ gridVertexPositions_rail F ⟨2 * n + 1, by omega⟩ true
  · rw [(hostReturn_endpoints F).2]
    cases F with
    | nil =>
      simpa [relay_count] using gridVertexPositions_rail ([] : Formula n) ⟨0, by omega⟩ false
    | cons c cs =>
      simpa [laneHeight] using clauseTerminal_position (c :: cs) ⟨0, by simp⟩ false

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

private theorem firstStationFanLane (F : Formula n) (name : Name F)
    (used : ∃ o ∈ grouped F, name = .variable (target F o).1 (target F o).2) :
    ∃ lane : Fin (grouped F).length,
      name = .variable (target F (grouped F)[lane.val]).1 (target F (grouped F)[lane.val]).2 ∧
        ∀ j : Fin (grouped F).length,
          target F (grouped F)[j.val] = target F (grouped F)[lane.val] → lane ≤ j := by
  let serves (o : Occurrence F) : Bool := decide (name = .variable (target F o).1 (target F o).2)
  have bound : (grouped F).findIdx serves < (grouped F).length := by
    obtain ⟨o, mem, tag⟩ := used
    exact List.findIdx_lt_length_of_exists ⟨o, mem, decide_eq_true tag⟩
  let lane : Fin (grouped F).length := ⟨(grouped F).findIdx serves, bound⟩
  have tag : name = .variable (target F (grouped F)[lane.val]).1
      (target F (grouped F)[lane.val]).2 :=
    of_decide_eq_true (List.findIdx_getElem (p := serves) (w := bound))
  refine ⟨lane, tag, fun j same => Nat.le_of_not_gt fun earlier => ?_⟩
  simpa [serves, same, tag] using List.not_of_lt_findIdx (p := serves) earlier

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
  · obtain ⟨_, _, _, start, finish, numbers⟩ := complementStationRoute_draws_arc F v positive false
    obtain ⟨label, dest⟩ := numbers rfl
    have valid := complementStationRoute_valid F v positive false
    exact ⟨_, valid.1, valid.2.1, (label ▸ start).symm, (dest.symm.trans installed ▸ finish).symm,
      .complement⟩
  · by_cases used : ∃ o ∈ grouped F, name = .variable (target F o).1 (target F o).2
    · obtain ⟨lane, tag, first⟩ := firstStationFanLane F name used
      obtain ⟨_, _, _, start, finish, numbers⟩ := stationFanLinkRoute_draws_arc F lane false first
      obtain ⟨label, dest⟩ := numbers rfl
      rw [← tag] at label dest
      obtain ⟨_, _, orthogonal, simple⟩ := stationFanLinkRoute_entry_valid F lane first
      exact ⟨_, orthogonal, simple, (label ▸ start).symm, (dest.symm.trans installed ▸ finish).symm,
        .fan lane tag first⟩
    · have empty : ∀ o ∈ grouped F, name ≠ .variable (target F o).1 (target F o).2 :=
        fun o mem same => used ⟨o, mem, same⟩
      obtain ⟨_, start, finish, dest⟩ := emptyStationRoute_draws_arc F v positive empty
      have valid := emptyStationRoute_valid F (2 * v.val + (!positive).toNat)
      exact ⟨_, valid.1, valid.2, start.symm, (dest.symm.trans installed ▸ finish).symm,
        .rail empty⟩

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
      exact ⟨_, (variableBridge_valid F _).1, (variableBridge_valid F _).2,
        start.symm, unique y edge ▸ finish.symm, .bridge next⟩
    · have last : v.val = n := by
        have := v.isLt
        omega
      have negative : positive = false := by
        cases positive
        · rfl
        · exact (next (Or.inr rfl)).elim
      have label : 24 * F.length + 2 * (relayNames F).length +
          2 * (2 * v.val + (!positive).toNat) + 1 = hostReturnSource F := by
        simp only [hostReturnSource, last, negative, Bool.not_false, Bool.toNat_true]
        omega
      rw [label] at edge ⊢
      obtain ⟨_, start, finish, unique⟩ := hostReturn_draws_arc F
      exact ⟨_, (hostReturn_valid F).1, (hostReturn_valid F).2,
        start.symm, unique y edge ▸ finish.symm, .returnArc last negative⟩

/-! ### Regression examples -/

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
  obtain ⟨r, _, _, start, finish, bridgeRoute⟩ := signedVariableSource_draws_arc F 0 false true
    (y := 4) (by simpa [F, Numbering.branchNumber_signedVariable, relay_count] using bridge)
  obtain ⟨s, _, _, back, root, returnRoute⟩ := signedVariableSource_draws_arc F (Fin.last 1)
    false true (y := 0) (by simpa [F, Numbering.branchNumber_signedVariable, relay_count] using ret)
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
  have edge (positive : Bool) :=
    (emptyStationRoute_draws_arc F 0 positive (fun o _ => Fin.elim0 o.1)).1
  refine ⟨by simpa [F, Numbering.branchNumber_signedVariable, relay_count] using edge true,
    by simpa [F, Numbering.branchNumber_signedVariable, relay_count] using edge false,
    fun positive exit => ?_⟩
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
  have tag := complementPort_tag F 0 positive
  have away := instructions_avoid (fun q hq => only positive q (List.mem_append_left _ hq))
  have edge := mem_directedGraph_tile_exit_to_base F _ _ tile.instruction
    (routedProgram_split F plan) port (tag ▸ away)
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
  have alternate := (emptyStationRoute_draws_arc F 0 positive (fun o _ => Fin.elim0 o.1)).1
  obtain ⟨_, _, edge, _, _, numbers⟩ := complementStationRoute_draws_arc F 0 positive false
  obtain ⟨rail, _, railSimple, railStart, railFinish, railRoute⟩ :=
    signedVariableSource_draws_arc F 0 positive false alternate
  obtain ⟨tile, _, tileSimple, tileStart, _, tileRoute⟩ :=
    signedVariableSource_draws_arc F 0 positive false ((numbers rfl).1 ▸ edge)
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
  have first : ∀ j, target F (grouped F)[j.val] = target F (grouped F)[lane.val] → lane ≤ j :=
    fun j e => (onlyLane j e).symm.le
  have last : ∀ j, target F (grouped F)[j.val] = target F (grouped F)[lane.val] → j ≤ lane :=
    fun j e => (onlyLane j e).le
  refine ⟨(stationFanLinkRoute_entry_valid F lane first).2.2.2,
    (stationFanLinkRoute_exit_valid F lane last).2.2.2,
    stationFanLinkRoute_disjoint F le_rfl first last, fun exit => ?_⟩
  have extreme : ∀ j, target F (grouped F)[j.val] = target F (grouped F)[lane.val] →
      if exit then j ≤ lane else lane ≤ j := by
    cases exit
    · exact first
    · exact last
  obtain ⟨u, v, arc, start, finish, numbers⟩ := stationFanLinkRoute_draws_arc F lane exit extreme
  refine ⟨u, v, arc, start, finish, fun entry => ?_⟩
  subst exit
  rw [(numbers rfl).1] at arc ⊢
  obtain ⟨route, _, simple, coveredStart, coveredFinish, family⟩ :=
    signedVariableSource_draws_arc F (target F (grouped F)[lane.val]).1.castSucc
      (target F (grouped F)[lane.val]).2 false (y := v) (by
        simpa only [Base.signedVariable, Fin.lastCases_castSucc, Bool.toNat_false, Nat.add_zero]
          using arc)
  exact ⟨route, simple, coveredStart, coveredFinish, family⟩

end Cslib.Complexity.Plesnik.Layout
