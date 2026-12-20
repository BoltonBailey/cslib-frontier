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
import CslibFrontier.Foundations.Data.List.Range
import Mathlib.Data.List.GetD

/-!
# Shared internal infrastructure for Plesník grid routes

Cross-submodule helper abstractions imported privately by the `GridRoutes` submodules and
never re-exported by `GridRoutes.lean`.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout.Internal

open Orthogonal SlotGraph

variable {V : Type} {n : ℕ}

/-! ### Unified port arcs and template terminal bounds -/

/-- Boundary terminal label of `port` on a patch (`2 * port` for entry, `2 * port + 1` for exit). -/
abbrev portWallLabel {op : Patch V} (port : Fin op.portCount) (exit : Bool) : ℕ :=
  2 * port.val + exit.toNat

/-- Internal endpoint label of `port` on a patch. -/
abbrev portInnerLabel {op : Patch V} (port : Fin op.portCount) (exit : Bool) : ℕ :=
  patchTerminalCount op +
    (if exit then (op.exitOffset port).val else (op.entryOffset port).val)

theorem patchTerminal_lt {op : Patch V} (port : Fin op.portCount) (exit : Bool) :
    2 * port.val + exit.toNat < patchTerminalCount op := by
  have := port.isLt
  have : exit.toNat ≤ 1 := by cases exit <;> decide
  rw [patchTerminalCount]
  omega

/-- The oriented boundary arc of `tile` at `port`, directed into the tile when `exit = false`
and out of the tile when `exit = true`. -/
def portArc (tile : PlacedPatch V) (port : Fin tile.instruction.portCount) (exit : Bool) :
    tile.Arc (if exit then portInnerLabel port exit else portWallLabel port exit)
      (if exit then portWallLabel port exit else portInnerLabel port exit) :=
  match exit with
  | false => tile.entryArc port
  | true => tile.exitArc port

@[simp]
theorem portArc_route (tile : PlacedPatch V) (port : Fin tile.instruction.portCount)
    (exit : Bool) :
    (portArc tile port exit).route =
      if exit then (tile.exitArc port).route else (tile.entryArc port).route := by
  cases exit <;> rfl

theorem wall_mem_portArc (tile : PlacedPatch V) (port : Fin tile.instruction.portCount)
    (exit : Bool) :
    realPoint ((patchTemplateGraph tile.instruction).drawingPosition tile.drawing
      (2 * port.val + exit.toNat)) ∈ support (portArc tile port exit).route := by
  cases exit
  · exact Or.inl ⟨_, List.mem_of_mem_head? (tile.entryArc port).start, rfl⟩
  · exact Or.inl ⟨_, List.mem_of_getLast? (tile.exitArc port).finish, rfl⟩

theorem arc_incident_of_terminal {tile : PlacedPatch V} {u v : ℕ}
    (arc : tile.Arc u v) (port : Fin tile.instruction.portCount) (exit : Bool) {q : Point}
    (pos : (patchTemplateGraph tile.instruction).drawingPosition tile.drawing
      (2 * port.val + exit.toNat) = q) (hit : realPoint q ∈ support arc.route) :
    2 * port.val + exit.toNat = u ∨ 2 * port.val + exit.toNat = v := by
  apply arc.incident_of_vertex_mem_support _ (pos.symm ▸ hit)
  rw [patchTemplateGraph_vertices, List.mem_range]
  exact (patchTerminal_lt port exit).trans_le (Nat.le_add_right _ _)

theorem terminal_not_incident_internal {op : Patch V} (port : Fin op.portCount)
    (exit : Bool) (u v : ℕ)
    (incident : 2 * port.val + exit.toNat = patchTerminalCount op + u ∨
      2 * port.val + exit.toNat = patchTerminalCount op + v) : False := by
  have := patchTerminal_lt port exit
  omega

theorem arc_avoids {tile : PlacedPatch V} {u v w : ℕ}
    (arc : tile.Arc u v) (hw : w ∈ (patchTemplateGraph tile.instruction).vertices)
    (hu : w ≠ u) (hv : w ≠ v) :
    realPoint (Graph.drawingPosition (patchTemplateGraph tile.instruction) tile.drawing w) ∉
      support arc.route :=
  fun h => (arc.incident_of_vertex_mem_support hw h).elim hu hv

theorem arc_disjoint_of_endpoints (F : Formula n) {tile : PlacedPatch (Name F)}
    (mem : tile ∈ placedPatches F) {u v w z : ℕ} (r : tile.Arc u v) (s : tile.Arc w z)
    (apart : ∀ k, (k = u ∨ k = v) → (k = w ∨ k = z) → False) :
    Disjoint (support r.route) (support s.route) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨_, k, _, hr, hs, _⟩ := placedPatches_arcs_contact F hi hi r s
    (Or.inr fun eq => apart u (Or.inl rfl) (Or.inl (congrArg Prod.fst eq))) hp hq
  exact apart k hr hs

theorem arc_point_bounds {tile : PlacedPatch V} {u v w h : ℕ}
    (arc : tile.Arc u v) (fit : Graph.drawingFits tile.drawing w h)
    {p : Point} (hp : p ∈ arc.route) :
    0 ≤ p.1 ∧ p.1 ≤ (w : ℤ) ∧ 0 ≤ p.2 ∧ p.2 ≤ (h : ℤ) := by
  obtain ⟨r, hr, support_eq⟩ := arc.supporting_route
  have mem : realPoint p ∈ support arc.route := Or.inl ⟨p, hp, rfl⟩
  have ⟨xlo, xhi, ylo, yhi⟩ := support_bounds_of_points (fit.2 r hr) (support_eq ▸ mem)
  simp only [realPoint] at xlo xhi ylo yhi
  exact ⟨by exact_mod_cast xlo, by exact_mod_cast xhi,
    by exact_mod_cast ylo, by exact_mod_cast yhi⟩

theorem arc_select_internal_end {tile : PlacedPatch V} {x y k : ℕ} (r : tile.Arc x y)
    (exit : Bool) (boundary : (if exit then y else x) < patchTerminalCount tile.instruction)
    (internal : patchTerminalCount tile.instruction ≤ k) (atR : k = x ∨ k = y) :
    (if exit then r.route.head? else r.route.getLast?) =
      some ((patchTemplateGraph tile.instruction).drawingPosition tile.drawing k) := by
  cases exit
  · simp only [Bool.false_eq_true, ite_false] at boundary ⊢
    exact (atR.resolve_left fun _ => by omega) ▸ r.finish
  · simp only [ite_true] at boundary ⊢
    exact (atR.resolve_right fun _ => by omega) ▸ r.start

theorem placedPatches_stub_contact_internal (F : Formula n)
    {a b : PlacedPatch (Name F)} (ha : a ∈ placedPatches F) (hb : b ∈ placedPatches F)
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
      patchTerminalCount (placedPatches F)[j].instruction + v) :=
    (eq_or_ne i j).elim (fun same => Or.inr fun pair => by
      subst j
      obtain ⟨_, _⟩ := Prod.mk.inj pair
      cases exit <;> simp only [ite_true, Bool.false_eq_true, ite_false] at boundary <;> omega)
      Or.inl
  obtain ⟨rfl, k, _, atStub, atArc, point⟩ :=
    placedPatches_arcs_contact F hi hj stub r apart hp hq
  refine ⟨_, point, arc_select_internal_end stub exit boundary
    (atArc.elim (fun _ => by omega) (fun _ => by omega)) atStub, ?_⟩
  rcases atArc with rfl | rfl
  · exact Or.inl r.start
  · exact Or.inr r.finish

/-! ### Port extension -/

theorem extend_tile_port (tile : PlacedPatch V) (port : Fin tile.instruction.portCount)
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
    exact ⟨isOrthogonal_join armEnd start regular.1 arc.orthogonal, support_join armEnd start,
      List.head?_append_of_ne_nil _ (List.ne_nil_of_mem (List.mem_of_getLast? armEnd)),
      last_join armEnd start, fun contact => isSimple_join armEnd start regular.2 arc.simple
        (contact arc)⟩
  · let arc := tile.exitArc port
    have finish : arc.route.getLast? = some wall := arc.finish.trans (congrArg some terminal)
    have start : arm.reverse.head? = some wall := List.head?_reverse.trans armEnd
    refine ⟨isOrthogonal_join finish start arc.orthogonal
      ((isOrthogonal_reverse_iff _).mpr regular.1), ?_,
      List.head?_append_of_ne_nil _ (List.ne_nil_of_mem (List.mem_of_getLast? finish)),
      (last_join finish start).trans List.getLast?_reverse, fun contact =>
        isSimple_join finish start arc.simple ((isSimple_reverse_iff _).mpr regular.2)
          (fun p hp hq => contact arc p (support_reverse arm ▸ hq) hp)⟩
    change support (arc.route ++ arm.reverse.tail) = support arm ∪ support arc.route
    rw [support_join finish start, support_reverse, Set.union_comm]

/-! ### Grid vertex lookups and numbered port-arc drawing -/

theorem drawing_getElem?_eq_drawingPosition {G : Graph} {d : Graph.OrthogonalDrawing}
    (planar : G.IsPlanarOrthogonalDrawing d) {count : ℕ} (vertices : G.vertices = List.range count)
    {i : ℕ} (hi : i < count) :
    d.positions[i]? = some (Graph.drawingPosition G d i) := by
  have hp : i < d.positions.length := by
    have := planar.vertexCount
    rw [vertices, List.length_range] at this
    omega
  rw [List.getElem?_eq_getElem hp, Graph.drawingPosition, vertices,
    List.idxOf_range_of_lt hi, List.getD_eq_getElem _ _ hp]

theorem routedProgram_split (F : Formula n) {before after : List (PlacedPatch (Name F))}
    {tile : PlacedPatch (Name F)} (plan : placedPatches F = before ++ tile :: after) :
    routedProgram F = before.map PlacedPatch.instruction ++
      tile.instruction :: after.map PlacedPatch.instruction := by
  have h := congrArg (List.map PlacedPatch.instruction) plan
  rwa [placedPatches_instructions, List.map_append, List.map_cons] at h

theorem gridVertexPositions_patch_internal (F : Formula n)
    (before after : List (PlacedPatch (Name F))) (tile : PlacedPatch (Name F))
    (plan : placedPatches F = before ++ tile :: after)
    (offset : Fin (Numbering.added tile.instruction)) :
    (gridVertexPositions F)[(Numbering.baseNumbering F.length (relayNames F).length n).size +
      ((before.map PlacedPatch.instruction).map Numbering.added).sum + offset.val]? =
      some ((patchTemplateGraph tile.instruction).drawingPosition tile.drawing
        (patchTerminalCount tile.instruction + offset.val)) := by
  have hlen : before.length < (placedPatches F).length := by
    rw [plan, List.length_append, List.length_cons]
    omega
  have item : (placedPatches F)[before.length] = tile := by simp [plan]
  have pre : (routedProgram F).take before.length = before.map PlacedPatch.instruction := by
    rw [routedProgram_split F plan, ← List.length_map (f := PlacedPatch.instruction) (as := before)]
    simp
  have hk : offset.val < Numbering.added (placedPatches F)[before.length].instruction :=
    item.symm ▸ offset.isLt
  simpa only [pre, item] using (gridVertexPositions_patch F hlen hk).trans
    (drawing_getElem?_eq_drawingPosition (placedPatches F)[before.length].planar
      (patchTemplateGraph_vertices _) (Nat.add_lt_add_left hk _))

theorem tileInternalRoute_endpoints (F : Formula n)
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
  obtain ⟨idx, hi, he⟩ := List.mem_iff_getElem.mp edge
  obtain ⟨⟨ortho, simp⟩, ⟨start, fin⟩, trace⟩ :=
    Graph.OrthogonalDrawing.sourceRoute_reverse_spec tile.planar hi
  rw [he] at start fin
  exact ⟨⟨_, start, fin, ortho, simp, ⟨idx, hi⟩, he, trace⟩,
    start.trans (gridVertexPositions_patch_internal F before after tile plan u).symm,
    fin.trans (gridVertexPositions_patch_internal F before after tile plan v).symm⟩

theorem internal_endpoint_lookup_of_numbered_arc (F : Formula n)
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

theorem instructions_avoid {ps : List (PlacedPatch V)} {t : Tag V}
    (away : ∀ p ∈ ps, t ∉ p.instruction.ports) :
    ∀ q ∈ ps.map PlacedPatch.instruction, t ∉ q.ports := by
  rintro _ hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  exact away p hp

theorem placedPatches_avoid_of_unique (F : Formula n)
    {before after : List (PlacedPatch (Name F))} {tile : PlacedPatch (Name F)}
    (plan : placedPatches F = before ++ tile :: after)
    (port : Fin tile.instruction.portCount)
    (once : ((routedProgram F).flatMap Patch.ports).count (tile.instruction.port port) ≤ 1) :
    (∀ q ∈ before.map PlacedPatch.instruction, tile.instruction.port port ∉ q.ports) ∧
      (∀ q ∈ after.map PlacedPatch.instruction, tile.instruction.port port ∉ q.ports) := by
  rw [routedProgram_split F plan] at once
  have pos : 0 < tile.instruction.ports.count (tile.instruction.port port) :=
    Nat.pos_of_ne_zero fun h => List.count_eq_zero.mp h (List.getElem_mem port.isLt)
  simp only [List.flatMap_append, List.flatMap_cons, List.count_append] at once
  have hpre : ((before.map PlacedPatch.instruction).flatMap Patch.ports).count
      (tile.instruction.port port) = 0 := by omega
  have hpost : ((after.map PlacedPatch.instruction).flatMap Patch.ports).count
      (tile.instruction.port port) = 0 := by omega
  exact ⟨fun q hq m => List.count_eq_zero.mp hpre (List.mem_flatMap.mpr ⟨q, hq, m⟩),
    fun q hq m => List.count_eq_zero.mp hpost (List.mem_flatMap.mpr ⟨q, hq, m⟩)⟩

theorem draw_split_port_arc (F : Formula n)
    (before after : List (PlacedPatch (Name F))) (tile : PlacedPatch (Name F))
    (plan : placedPatches F = before ++ tile :: after)
    (port : Fin tile.instruction.portCount) (exit : Bool) (route : Route)
    (avoid : ∀ q ∈ (if exit then before else after).map PlacedPatch.instruction,
      tile.instruction.port port ∉ q.ports)
    (dest : exit = true →
      ((Numbering.baseNumbering F.length (relayNames F).length n).encode
        ((Base.base F.length (relayNames F).length n).dest
          (Base.vertex (tile.instruction.port port).1) (tile.instruction.port port).2)).val =
        Numbering.branchNumber (tile.instruction.port port).1 + 1)
    (head : route.head? = if exit then (tile.exitArc port).route.head?
      else (gridVertexPositions F)[Numbering.branchNumber (tile.instruction.port port).1]?)
    (last : route.getLast? = if exit
      then (gridVertexPositions F)[Numbering.branchNumber (tile.instruction.port port).1 + 1]?
      else (tile.entryArc port).route.getLast?) :
    let pin := Numbering.branchNumber (tile.instruction.port port).1 + exit.toNat
    let internal := (Numbering.baseNumbering F.length (relayNames F).length n).size +
      ((before.map PlacedPatch.instruction).map Numbering.added).sum +
      (if exit then (tile.instruction.exitOffset port).val
        else (tile.instruction.entryOffset port).val)
    (if exit then (internal, pin) else (pin, internal)) ∈ (directedGraph F).edges ∧
      (gridVertexPositions F)[if exit then internal else pin]? = route.head? ∧
      (gridVertexPositions F)[if exit then pin else internal]? = route.getLast? ∧
      (exit = false →
        let out := routedGraph F
        let t := tile.instruction.port port
        ((numbering F).encode (out.graph.dest (out.original (Base.vertex t.1)) t.2)).val =
          internal) := by
  let op := tile.instruction
  have program := routedProgram_split F plan
  cases exit
  · have edge := mem_directedGraph_base_to_tile_entry F _ _ op program port avoid
    dsimp only at edge
    rw [Numbering.encode_baseVertex] at edge
    exact ⟨edge, head.symm,
      (gridVertexPositions_patch_internal F before after tile plan (op.entryOffset port)).trans
        (last.trans (tile.entryArc port).finish).symm,
      fun _ => numbered_base_port_dest F _ _ op program port avoid⟩
  · have edge := mem_directedGraph_tile_exit_to_base F _ _ op program port avoid
    dsimp only at edge
    rw [dest rfl] at edge
    exact ⟨edge,
      (gridVertexPositions_patch_internal F before after tile plan (op.exitOffset port)).trans
        (head.trans (tile.exitArc port).start).symm,
      last.symm, fun h => by contradiction⟩

theorem draw_unique_port_arc (F : Formula n) (tile : PlacedPatch (Name F))
    (port : Fin tile.instruction.portCount) (exit : Bool) (route : Route)
    (installed : tile ∈ placedPatches F)
    (unique : ((routedProgram F).flatMap Patch.ports).count (tile.instruction.port port) ≤ 1)
    (dest : ((Numbering.baseNumbering F.length (relayNames F).length n).encode
      ((Base.base F.length (relayNames F).length n).dest
        (Base.vertex (tile.instruction.port port).1) (tile.instruction.port port).2)).val =
      Numbering.branchNumber (tile.instruction.port port).1 + 1)
    (head : route.head? = if exit then (tile.exitArc port).route.head?
      else (gridVertexPositions F)[Numbering.branchNumber (tile.instruction.port port).1]?)
    (last : route.getLast? = if exit
      then (gridVertexPositions F)[Numbering.branchNumber (tile.instruction.port port).1 + 1]?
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
  have avoid := placedPatches_avoid_of_unique F plan port unique
  have side : ∀ q ∈ (if exit then before else after).map PlacedPatch.instruction,
      tile.instruction.port port ∉ q.ports := by
    cases exit
    · exact avoid.2
    · exact avoid.1
  obtain ⟨edge, hHead, hLast, hDest⟩ := draw_split_port_arc F before after tile plan port exit
    route side (fun _ => dest) head last
  exact ⟨_, edge, hHead, hLast, ⟨before, after, plan, rfl⟩, hDest⟩

theorem tileExit_endpoints_of_unique (F : Formula n)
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
  dsimp only
  rw [numbered_prefix_port_dest F _ (tile.instruction.port port)
    (placedPatches_avoid_of_unique F plan port once).1]
  refine ⟨?_, finish⟩
  rw [List.head?_append, (tile.exitArc port).start, Option.some_or]
  exact (gridVertexPositions_patch_internal F before after tile plan
    (tile.instruction.exitOffset port)).symm

/-! ### Shared coordinate, fan, complement, and odd base-slot helpers -/

theorem gridVertexPositions_signedVariable (F : Formula n)
    (v : Fin (n + 1)) (positive exit : Bool) :
    (gridVertexPositions F)[Numbering.branchNumber
      (Base.signedVariable (m := F.length) (r := (relayNames F).length) v positive) + exit.toNat]? =
      some (variableRailPoint F (2 * v.val + (!positive).toNat) exit) := by
  let rank : Fin (2 * n + 2) := ⟨2 * v.val + (!positive).toNat, by
    have := v.isLt
    cases positive <;> simp <;> omega⟩
  rw [Numbering.branchNumber_signedVariable]
  exact gridVertexPositions_rail F rank exit

theorem relayLane_position (F : Formula n) (j : Fin (columns F))
    (lane : Fin (orderAt F (j.val + 1)).length) (exit : Bool) :
    let station := relayId F j (orderAt F (j.val + 1))[lane.val]
    (gridVertexPositions F)[24 * F.length + 2 * station.val + exit.toNat]? =
      some (relayPoint j.val lane.val ((j.val % 2 == 0) != exit)) :=
  (gridVertexPositions_relay F _ exit).trans
    (congrArg some (relayStationPoint_atLane F j lane exit))

theorem clauseArm_label_lt (literal : Fin 3) (exit : Bool) :
    (ThreeOr.site literal).val + exit.toNat < 24 := by
  have : (ThreeOr.site literal).val < 23 := (by decide : ∀ i, (ThreeOr.site i).val < 23) literal
  have : exit.toNat ≤ 1 := by cases exit <;> decide
  omega

theorem placedClause_arm_position (c : ℕ) (literal : Fin 3) (exit : Bool) :
    ThreeOr.capGraph.drawingPosition (placedClause c)
        ((ThreeOr.site literal).val + exit.toNat) =
      (-1, (laneHeight (3 * c + literal.val) exit : ℤ)) := by
  rw [placedClause, ThreeOr.capDrawing_planar.1.drawingPosition_translate _
    (ThreeOr.capGraph_vertices.symm ▸ List.mem_range.mpr (clauseArm_label_lt literal exit))]
  have pin : ThreeOr.capGraph.drawingPosition ThreeOr.capDrawing
      ((ThreeOr.site literal).val + exit.toNat) = ThreeOr.capPin literal exit := by
    cases exit
    · exact ThreeOr.capPin_position literal false
    · exact ThreeOr.capPin_position literal true
  rw [pin]
  cases exit <;> simp [ThreeOr.capPin, laneHeight, Prod.mk_add_mk] <;> omega

theorem placedClause_terminal_lookup (c : ℕ) (exit : Bool) :
    (placedClause c).positions[if exit then 17 else 0]? =
      some (-1, (laneHeight (3 * c + (if exit then 2 else 0)) exit : ℤ)) := by
  cases exit <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, placedClause,
      Graph.OrthogonalDrawing.translate, List.getElem?_map, ThreeOr.capDrawing_entry,
      ThreeOr.capDrawing_exit, Option.map_some, Prod.mk_add_mk, laneHeight]
  all_goals
    congr 2
    push_cast
    omega

theorem clauseTerminal_position (F : Formula n) (c : Fin F.length) (exit : Bool) :
    (gridVertexPositions F)[24 * c.val + (if exit then 17 else 0)]? =
      some (-1, (laneHeight (3 * c.val + (if exit then 2 else 0)) exit : ℤ)) := by
  cases exit
  · exact (gridVertexPositions_clause F c 0).trans (placedClause_terminal_lookup c.val false)
  · exact (gridVertexPositions_clause F c 17).trans (placedClause_terminal_lookup c.val true)

theorem fanPatch_mem (F : Formula n) (lane : Fin (grouped F).length) :
    fanPatch F lane ∈ placedPatches F := by
  obtain ⟨_, _, plan, _, _⟩ := placedPatches_split_fan F lane
  exact plan ▸ List.mem_append_right _ List.mem_cons_self

theorem complementPatch_mem (F : Formula n) (v : Fin (n + 1)) :
    complementPatch F v ∈ placedPatches F := by
  obtain ⟨_, _, plan, _⟩ := placedPatches_split_complement F v
  exact plan ▸ List.mem_append_right _ List.mem_cons_self

theorem fanPatch_terminal_position (F : Formula n) (lane : Fin (grouped F).length)
    (label : Fin 4) :
    let positions := [(fanRoute F lane true).getLastD (0, 0),
      (fanRoute F lane false).getLastD (0, 0), fanRailPoint F lane false, fanRailPoint F lane true]
    Graph.drawingPosition ExclusiveOr.slabGraph (placedFanTile F lane) label.val =
      positions.getD label.val (0, 0) := by
  have atLabel := drawing_getElem?_eq_drawingPosition (placedFanTile_planar F lane)
    ExclusiveOr.slabGraph_vertices (label.isLt.trans (by decide))
  have h := congrArg (fun ps : List Point => ps.getD label.val (0, 0))
    (placedFanTile_terminals F lane)
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt label.isLt,
    atLabel, Option.getD_some] using h

theorem fanPatch_rail_position (F : Formula n) (lane : Fin (grouped F).length) (upper : Bool) :
    Graph.drawingPosition ExclusiveOr.slabGraph (placedFanTile F lane) (2 + upper.toNat) =
      fanRailPoint F lane upper := by
  cases upper
  · exact fanPatch_terminal_position F lane 2
  · exact fanPatch_terminal_position F lane 3

theorem fanArc_disjoint_of_lt (F : Formula n) {a b : Fin (grouped F).length}
    (hab : a < b) {u v w z : ℕ} (r : (fanPatch F a).Arc u v) (s : (fanPatch F b).Arc w z) :
    Disjoint (support r.route) (support s.route) := by
  obtain ⟨_, hr, sr⟩ := r.supporting_route
  obtain ⟨_, hs, ss⟩ := s.supporting_route
  rw [sr, ss]
  exact placedFanTile_disjoint F a b hab hr hs

theorem fanArc_avoids_rail (F : Formula n) (lane : Fin (grouped F).length)
    (upper : Bool) {u v : ℕ} (arc : (fanPatch F lane).Arc u v)
    (hu : 2 + upper.toNat ≠ u) (hv : 2 + upper.toNat ≠ v) :
    realPoint (fanRailPoint F lane upper) ∉ support arc.route := by
  have vertex : 2 + upper.toNat ∈ (patchTemplateGraph (fanPatch F lane).instruction).vertices := by
    rw [patchTemplateGraph_vertices]
    change 2 + upper.toNat ∈ List.range 12
    cases upper <;> decide
  rw [← fanPatch_rail_position F lane upper]
  exact arc_avoids arc vertex hu hv

theorem mem_directedGraph_odd_base_slot_iff (F : Formula n)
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
  have avoid (s : Bool) : ∀ q ∈ routedProgram F, (u, s) ∉ (q.map Base.vertex).ports := by
    intro q _ mem
    obtain ⟨t, _, eq⟩ := List.mem_map.mp (Patch.ports_map _ _ ▸ mem)
    have hu : Base.vertex t.1 = u := congrArg Prod.fst eq
    rw [← hu, Numbering.encode_baseVertex] at source
    have := Numbering.branchNumber_mod_two t.1
    omega
  constructor
  · intro edge
    obtain ⟨b, enabled, _, ⟨_, dest⟩ | ⟨_, op, _, i, plan, tag, _, _⟩⟩ :=
      mem_directedGraph_base_source_cases F u (by
        change ((num.encode u).val, y) ∈ _
        rwa [source])
    · cases b
      · exact dest.trans next
      · exact (Bool.false_ne_true (disabled.symm.trans enabled)).elim
    · exact (avoid b op (by simp [plan]) (Patch.ports_map _ _ ▸
        List.mem_map.mpr ⟨op.port i, List.getElem_mem i.isLt, tag⟩)).elim
  · rintro rfl
    have edge := mem_directedGraph_unpatched_slot F (u, false) basic (avoid false)
    change ((num.encode u).val, (num.encode ((Base.base _ _ _).dest u false)).val) ∈ _ at edge
    rwa [source, next] at edge

end Cslib.Complexity.Plesnik.Layout.Internal
