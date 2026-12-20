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
import CslibFrontier.Tactic.LinarithCast

/-!
# Column-tile wall arms, joins, and source routes

Assemble clause and relay wall arms with column tile boundary stubs, certify their
disjointness and endpoint-only contacts, and classify every numbered arc leaving a column tile.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal SlotGraph
open Internal

variable {n : ℕ}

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
  obtain ⟨_, listed, trace⟩ := arc.supporting_route
  obtain ⟨side, ⟨lane, align⟩, point⟩ :=
    relayArm_tile_contact F k.val row upper east j i listed (trace ▸ hit) arm
  have adjacent : j.val = k.val + (if !east then 0 else 1) := by cases east <;> exact side
  obtain ⟨port, tag, pos⟩ := columnPatch_relay_port F j k (!east) exit adjacent i lane
  have upper_eq : ((k.val % 2 == 0) != exit) = upper := by
    dsimp only [exit]
    cases (k.val % 2 == 0) <;> cases upper <;> rfl
  dsimp only at pos
  rw [align, upper_eq, Bool.not_not] at pos
  exact ⟨lane, port, align, tag.trans (columnLaneTag_relay F j k (!east) adjacent i lane).symm,
    arc_incident_of_terminal arc port exit pos (point ▸ hit), pos, point⟩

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
  obtain ⟨_, listed, trace⟩ := arc.supporting_route
  obtain ⟨first, ⟨lane, align⟩, point⟩ :=
    clauseArm_tile_contact F c literal upper j i listed (trace ▸ hit) arm
  obtain ⟨port, tag, pos⟩ := columnPatch_clause_port F j first i lane c literal align upper
  exact ⟨port, tag, arc_incident_of_terminal arc port upper pos (point ▸ hit), pos, point⟩

private theorem ColumnArm.columnStub_contact {F : Formula n} (arm : ColumnArm F)
    (j : Fin (columns F)) (i : Fin (column F j).length)
    (port : Fin (columnPatch F j i).instruction.portCount) (exit : Bool) {p : ℝ × ℝ}
    (hp : p ∈ support arm.route)
    (hq : p ∈ support (if exit then ((columnPatch F j i).exitArc port).route
      else ((columnPatch F j i).entryArc port).route)) :
    (patchTemplateGraph (columnPatch F j i).instruction).drawingPosition
      (columnPatch F j i).drawing (2 * port.val + exit.toNat) = arm.wall ∧
    p = realPoint arm.wall := by
  have hq' : p ∈ support (portArc (columnPatch F j i) port exit).route :=
    (portArc_route _ _ _).symm ▸ hq
  have close {k : ℕ} (hk : k < patchTerminalCount (columnPatch F j i).instruction)
      (inc : k = (if exit then portInnerLabel port exit else portWallLabel port exit) ∨
        k = (if exit then portWallLabel port exit else portInnerLabel port exit))
      (atWall : (patchTemplateGraph (columnPatch F j i).instruction).drawingPosition
        (columnPatch F j i).drawing k = arm.wall) (point : p = realPoint arm.wall) :
      (patchTemplateGraph (columnPatch F j i).instruction).drawingPosition
        (columnPatch F j i).drawing (2 * port.val + exit.toNat) = arm.wall ∧
        p = realPoint arm.wall := by
    have label : k = 2 * port.val + exit.toNat := by
      cases exit <;> simp only [Bool.false_eq_true, ite_false, ite_true] at inc <;>
        dsimp only [portWallLabel, portInnerLabel] at inc <;> omega
    exact ⟨label ▸ atWall, point⟩
  cases arm with
  | clause c literal upper =>
    rw [ColumnArm.route_clause, support_reverse] at hp
    obtain ⟨p', _, contact, pos, pt⟩ :=
      clauseArm_columnArc_contact F c literal upper j i (portArc _ port exit) hp hq'
    exact close (patchTerminal_lt p' upper) contact pos pt
  | relay gap lane upper east =>
    rw [ColumnArm.route_relay] at hp
    obtain ⟨_, p', _, _, contact, pos, pt⟩ :=
      relayArm_columnArc_contact F gap lane upper east j i (portArc _ port exit) hp hq'
    exact close (patchTerminal_lt p' _) contact pos pt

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
      rw [(a.columnStub_contact k l pb exitB ha hb).2, ← wallA, ← portArc_route]
      exact wall_mem_portArc (columnPatch F j i) pa exitA
    · exact (different ((a.columnStub_contact k l pb exitB ha hb).1.symm.trans wallB)).elim
  · rcases aligned with wallA | wallB
    · exact (different (wallA.symm.trans (b.columnStub_contact j i pa exitA hb ha).1)).elim
    · refine Or.inl ⟨ha, ?_⟩
      rw [(b.columnStub_contact j i pa exitA hb ha).2, ← wallB, ← portArc_route]
      exact wall_mem_portArc (columnPatch F k l) pb exitB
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

private theorem placedPatches_stubs_contact (F : Formula n)
    {a b : PlacedPatch (Name F)} (ha : a ∈ placedPatches F) (hb : b ∈ placedPatches F)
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
      (if exitS then innerS else wallS, if exitS then wallS else innerS) :=
    (eq_or_ne i j).elim (fun same => Or.inr fun pair => distinct (by
      subst j
      obtain ⟨first, last⟩ := Prod.mk.inj pair
      have wallEq : wallR = wallS := by
        cases exitR <;> cases exitS <;>
          simp only [Bool.false_eq_true, ite_false, ite_true] at first last <;> omega
      exact wallEq ▸ rfl)) Or.inl
  obtain ⟨rfl, k, _, incR, incS, point⟩ := placedPatches_arcs_contact F hi hj r s apart hp hq
  let T := patchTerminalCount (placedPatches F)[i].instruction
  have beyond : T ≤ k := by
    by_contra! near
    have wEq {w inr : ℕ} {e : Bool} (hi : T ≤ inr)
        (inc : k = (if e then inr else w) ∨ k = (if e then w else inr)) : k = w := by
      cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true] at inc <;> omega
    exact distinct (by rw [← wEq hinnerR incR, ← wEq hinnerS incS])
  exact ⟨_, point,
    arc_select_internal_end r exitR (by cases exitR <;> exact hwallR) beyond incR,
    arc_select_internal_end s exitS (by cases exitS <;> exact hwallS) beyond incS⟩

namespace ColumnArmJoin

variable {F : Formula n}

/-- The column tile whose port serves the arm. -/
abbrev tile (a : ColumnArmJoin F) := columnPatch F a.col a.piece

/-- The oriented route formed by joining the tile stub to the arm. -/
def route (a : ColumnArmJoin F) : Route :=
  let stub := (portArc a.tile a.port a.exit).route
  if a.exit then stub ++ a.arm.route.tail else a.arm.route.reverse ++ stub.tail

/-- Read the joined route in the explicit entry or exit form used by the layout. -/
theorem route_eq (a : ColumnArmJoin F) :
    a.route = if a.exit then (a.tile.exitArc a.port).route ++ a.arm.route.tail
      else a.arm.route.reverse ++ (a.tile.entryArc a.port).route.tail := by
  cases h : a.exit <;> simp [route, h]

/-- A joined column arm combines the supports of its arm and tile boundary arc, meets the tile
at the stub's internal endpoint, and terminates at the arm's outer endpoint. -/
theorem route_spec (a : ColumnArmJoin F) :
    support a.route = support a.arm.route ∪
        support (if a.exit then (a.tile.exitArc a.port).route
          else (a.tile.entryArc a.port).route) ∧
      (if a.exit then a.route.head? else a.route.getLast?) =
        (if a.exit then (a.tile.exitArc a.port).route.head?
          else (a.tile.entryArc a.port).route.getLast?) ∧
      (if a.exit then a.route.getLast? else a.route.head?) = some a.arm.outer := by
  obtain ⟨headArm, lastArm⟩ := a.arm.route_endpoints
  obtain ⟨ortho, simple⟩ := a.arm.route_valid
  obtain ⟨_, trace, start, finish, _⟩ := extend_tile_port a.tile a.port a.exit a.arm.route.reverse
    a.arm.wall (List.getLast?_reverse.trans headArm)
    ⟨(isOrthogonal_reverse_iff _).mpr ortho, (isSimple_reverse_iff _).mpr simple⟩ a.wall_eq
  cases he : a.exit
  · simp only [route, he, portArc_route, Bool.false_eq_true, ite_false, support_reverse,
      List.head?_reverse, lastArm] at trace start finish ⊢
    exact ⟨trace, finish, start⟩
  · simp only [route, he, portArc_route, ite_true, List.reverse_reverse, support_reverse,
      List.head?_reverse, lastArm] at trace start finish ⊢
    exact ⟨trace, start, finish⟩

/-- An arm's wall point fixes the tile, port, and orientation of its joined route. -/
theorem route_eq_of_wall_eq (a b : ColumnArmJoin F) (same : a.arm.wall = b.arm.wall) :
    a.route = b.route := by
  obtain ⟨i, hi, eqA⟩ := List.mem_iff_getElem.mp (columnPatch_mem F a.col a.piece)
  obtain ⟨j, hj, eqB⟩ := List.mem_iff_getElem.mp (columnPatch_mem F b.col b.piece)
  have sameIdx : i = j := by
    have aux {tA tB : PlacedPatch (Name F)} (htA : (placedPatches F)[i] = tA)
        (htB : (placedPatches F)[j] = tB) {uA vA uB vB : ℕ} (rA : tA.Arc uA vA) (rB : tB.Arc uB vB)
        {p : ℝ × ℝ} (hp : p ∈ support rA.route) (hq : p ∈ support rB.route) : i = j := by
      subst htA htB
      by_contra hij
      exact hij (placedPatches_arcs_contact F hi hj rA rB (Or.inl hij) hp hq).1
    exact aux eqA eqB (portArc a.tile a.port a.exit) (portArc b.tile b.port b.exit)
      (a.wall_eq ▸ wall_mem_portArc a.tile a.port a.exit)
      (same.symm ▸ b.wall_eq ▸ wall_mem_portArc b.tile b.port b.exit)
  rw [a.route_eq, b.route_eq]
  have aux {t₁ t₂ : PlacedPatch (Name F)} (ht : t₁ = t₂) {x y : ColumnArm F} (ha : x = y)
      {p₁ : Fin t₁.instruction.portCount} {p₂ : Fin t₂.instruction.portCount} {e₁ e₂ : Bool}
      (w₁ : (patchTemplateGraph t₁.instruction).drawingPosition t₁.drawing
        (2 * p₁.val + e₁.toNat) = x.wall)
      (w₂ : (patchTemplateGraph t₂.instruction).drawingPosition t₂.drawing
        (2 * p₂.val + e₂.toNat) = y.wall) :
      (if e₁ then (t₁.exitArc p₁).route ++ x.route.tail
        else x.route.reverse ++ (t₁.entryArc p₁).route.tail) =
      (if e₂ then (t₂.exitArc p₂).route ++ y.route.tail
        else y.route.reverse ++ (t₂.entryArc p₂).route.tail) := by
    subst t₂ y
    have decl (p : Fin t₁.instruction.portCount) (e : Bool) :
        2 * p.val + e.toNat ∈ (patchTemplateGraph t₁.instruction).vertices :=
      (patchTemplateGraph_vertices _).symm ▸ List.mem_range.mpr
        ((patchTerminal_lt p e).trans_le (Nat.le_add_right _ _))
    have eq := Graph.OrthogonalDrawing.drawingPosition_injOn t₁.planar
      (decl p₁ e₁) (decl p₂ e₂) (w₁.trans w₂.symm)
    have ⟨hp, he⟩ : p₁ = p₂ ∧ e₁ = e₂ := by
      cases e₁ <;> cases e₂ <;> simp only [Bool.toNat, Bool.cond_true, Bool.cond_false] at eq <;>
        first | exact ⟨Fin.ext (by omega), rfl⟩ | omega
    subst hp he
    rfl
  exact aux (eqA.symm.trans (sameIdx ▸ eqB)) (ColumnArm.wall_injective same) a.wall_eq b.wall_eq

/-- The internal endpoint of a joined route is the position of an added vertex,
at the head for a tile exit and at the end for a tile entry. -/
theorem internal_endpoint_lookup (a : ColumnArmJoin F) :
    ∃ v, (Numbering.baseNumbering F.length (relayNames F).length n).size ≤ v ∧
      (if a.exit then a.route.head? else a.route.getLast?) = (gridVertexPositions F)[v]? ∧
      v < (gridVertexPositions F).length := by
  obtain ⟨before, after, plan⟩ := List.append_of_mem (columnPatch_mem F a.col a.piece)
  let k := if a.exit then a.tile.instruction.exitOffset a.port
    else a.tile.instruction.entryOffset a.port
  have pos := gridVertexPositions_patch_internal F before after a.tile plan k
  refine ⟨_, by omega, a.route_spec.2.1.trans (pos.symm ▸ ?_),
    (List.getElem?_eq_some_iff.mp pos).choose⟩
  cases h : a.exit
  · simpa [k, h] using (a.tile.entryArc a.port).finish
  · simpa [k, h] using (a.tile.exitArc a.port).start

/-- Distinct wall ports force any contact of two joined column arms to be
a shared endpoint of the assembled routes. -/
theorem contact_of_wall_ne (a b : ColumnArmJoin F) (different : a.arm.wall ≠ b.arm.wall)
    {p : ℝ × ℝ} (hp : p ∈ support a.route) (hq : p ∈ support b.route) :
    ∃ q : Point, p = realPoint q ∧
      (a.route.head? = some q ∨ a.route.getLast? = some q) ∧
      (b.route.head? = some q ∨ b.route.getLast? = some q) := by
  have either {x y : Option Point} {q : Point} {flag : Bool}
      (atSel : (if flag then x else y) = some q) : x = some q ∨ y = some q := by
    cases flag
    · exact Or.inr atSel
    · exact Or.inl atSel
  obtain ⟨traceA, innerA, outerA⟩ := a.route_spec
  obtain ⟨traceB, innerB, outerB⟩ := b.route_spec
  rw [traceA] at hp
  rw [traceB] at hq
  rcases a.arm.joined_column_contact_cases b.arm a.col b.col a.piece b.piece
    a.port b.port a.exit b.exit (Or.inl a.wall_eq) different hp hq
      with ⟨ha, hb⟩ | ⟨point, shared⟩
  · rw [← portArc_route] at ha hb
    have wallNe : (patchTemplateGraph a.tile.instruction).drawingPosition a.tile.drawing
        (portWallLabel a.port a.exit) ≠
        (patchTemplateGraph b.tile.instruction).drawingPosition b.tile.drawing
          (portWallLabel b.port b.exit) := by
      rw [portWallLabel, portWallLabel, a.wall_eq, b.wall_eq]
      exact different
    obtain ⟨q, point, endA, endB⟩ := placedPatches_stubs_contact F
      (columnPatch_mem F a.col a.piece) (columnPatch_mem F b.col b.piece)
      a.exit b.exit (portArc a.tile a.port a.exit) (portArc b.tile b.port b.exit)
      (patchTerminal_lt a.port a.exit) (patchTerminal_lt b.port b.exit)
      (Nat.le_add_right _ _) (Nat.le_add_right _ _) wallNe ha hb
    exact ⟨q, point,
      either (innerA.trans (by cases h : a.exit <;> simpa only [h, Bool.false_eq_true, ite_true,
        ite_false, portArc_route] using endA)),
      either (innerB.trans (by cases h : b.exit <;> simpa only [h, Bool.false_eq_true, ite_true,
        ite_false, portArc_route] using endB))⟩
  · exact ⟨_, point, (either outerA).symm, (either (outerB.trans (congrArg some shared.symm))).symm⟩

end ColumnArmJoin

/-! ### Drawing clause and relay wall-arm arcs -/

private theorem gridVertexPositions_clause_pin (F : Formula n) (c : Fin F.length)
    (literal : Fin 3) (exit : Bool) :
    let source := Numbering.branchNumber (m := F.length) (r := (relayNames F).length) (n := n)
      (.literal c literal)
    (gridVertexPositions F)[source + exit.toNat]? = (clauseArm c.val literal exit).head? := by
  have hk := clauseArm_label_lt literal exit
  change (gridVertexPositions F)[24 * c.val + (ThreeOr.site literal).val + exit.toNat]? = _
  rw [Nat.add_assoc]
  refine (gridVertexPositions_clause F c ⟨_, hk⟩).trans ?_
  change (placedClause c.val).positions[(ThreeOr.site literal).val + exit.toNat]? = _
  rw [drawing_getElem?_eq_drawingPosition (placedClause_planar c.val) ThreeOr.capGraph_vertices hk,
    placedClause_arm_position]
  rfl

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
  let arm := clauseArm c.val literal exit
  have ⟨orthogonal, supportEq, start, finish, simple⟩ := extend_tile_port tile port exit
    arm (0, laneHeight (3 * c.val + literal.val) exit) rfl (clauseArm_valid c.val literal exit)
    position
  refine ⟨port, tag, orthogonal, simple (fun arc _ hp hq =>
    let ⟨_, _, _, _, point⟩ := clauseArm_columnArc_contact F c literal exit j i arc hp hq
    point), supportEq, ?_⟩
  let stub := if exit then (tile.exitArc port).route else (tile.entryArc port).route
  let route := if exit then stub ++ arm.reverse.tail else arm ++ stub.tail
  have drawn := draw_unique_port_arc F tile port exit route (columnPatch_mem F j i)
    (tag ▸ routedProgram_literal_port_count_le_one F c literal)
    (by
      rw [tag]
      exact Numbering.encode_baseLiteral_bypass c literal)
    (by
      cases exit
      · rw [tag]
        exact start.trans (gridVertexPositions_clause_pin F c literal false).symm
      · exact start)
    (by
      cases exit
      · exact finish
      · rw [tag]
        exact finish.trans (gridVertexPositions_clause_pin F c literal true).symm)
  dsimp only at drawn
  rw [tag] at drawn
  obtain ⟨internal, edge, hStart, hFinish, _, number⟩ := drawn
  exact ⟨internal, by simpa only [Numbering.branchNumber, Nat.add_assoc] using edge,
    hStart, hFinish, number⟩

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
  let row : Fin (orderAt F (k.val + 1)).length := ⟨columnLane F j i.val + lane.val,
    (orderAt_length F (k.val + 1)).symm ▸ columnLane_lt F j i lane⟩
  let relay := relayId F k (orderAt F (k.val + 1))[row.val]
  let arm := relayArm k.val row.val ((k.val % 2 == 0) != exit) !east
  obtain ⟨port, tag, position⟩ := columnPatch_relay_port F j k east exit adjacent i lane
  have armReg := relayArm_valid k.val row.val ((k.val % 2 == 0) != exit) !east
  have ⟨orthogonal, supportEq, start, finish, simple⟩ :=
    extend_tile_port tile port exit arm.reverse
      (relayWall k.val row.val ((k.val % 2 == 0) != exit) !east) rfl
      ⟨(isOrthogonal_reverse_iff _).mpr armReg.1, (isSimple_reverse_iff _).mpr armReg.2⟩ position
  have simpProof := simple fun arc _ hp hq =>
    let ⟨_, _, _, _, _, _, point⟩ :=
      relayArm_columnArc_contact F k row.val ((k.val % 2 == 0) != exit) (!east) j i arc
        (support_reverse arm ▸ hp) hq
    point
  simp only [List.reverse_reverse, support_reverse, List.head?_reverse]
    at orthogonal simpProof supportEq start finish
  refine ⟨port, tag, orthogonal, simpProof, supportEq, ?_⟩
  let stub := if exit then (tile.exitArc port).route else (tile.entryArc port).route
  let route := if exit then stub ++ arm.tail else arm.reverse ++ stub.tail
  have pin := relayLane_position F k row exit
  have drawn := draw_unique_port_arc F tile port exit route (columnPatch_mem F j i)
    (tag ▸ routedProgram_relay_port_count_le_one F k _ east)
    (by
      rw [tag]
      exact Numbering.encode_baseRelay_dest relay east)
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
  rwa [tag] at drawn

/-! ### Column tile port classification and contacts -/

private theorem columnPatch_port_injective (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) :
    Function.Injective (columnPatch F j i).instruction.port := by
  have nodup := routedProgram_ports_nodup F
    (placedPatches_instructions F ▸ List.mem_map_of_mem (columnPatch_mem F j i))
  intro u v eq
  exact Fin.ext ((List.Nodup.getElem_inj_iff nodup).mp eq)

private theorem columnPatch_port_lane (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) (port : Fin (columnPatch F j i).instruction.portCount) :
    let piece := (column F j)[i.val]
    ∃ lane : Fin piece.before.length, ∃ east : Bool,
      (columnPatch F j i).instruction.port port = columnLaneTag F j i lane east := by
  let piece := (column F j)[i.val]
  have ports := pieceOp_ports_perm (j.val % 2 == 0) (spanLink F j) piece
  obtain ⟨o, ho, hit⟩ := List.mem_flatMap.mp (ports.mem_iff.mp (List.getElem_mem port.isLt))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with hit | hit
  · obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp ho
    exact ⟨⟨k, hk⟩, false, hit.trans (congrArg (fun a => (spanLink F j a).1) eq).symm⟩
  · have afterMem (q : ColumnPiece (Occurrence F)) : o ∈ q.before → o ∈ q.after := by
      cases q <;> simp [ColumnPiece.before, ColumnPiece.after, or_comm]
    obtain ⟨k, hk, eq⟩ := List.mem_iff_getElem.mp (afterMem piece ho)
    exact ⟨⟨k, piece.after_length ▸ hk⟩, true,
      hit.trans (congrArg (fun a => (spanLink F j a).2) eq).symm⟩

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
  cases east with
  | true =>
    rw [columnLaneTag_relay F j j true (by simp) i lane] at slot
    cases slot
  | false =>
    have branch : prior F j ((column F j)[i.val].before)[lane.val] = .literal c literal :=
      congrArg Prod.fst slot
    have first : j.val = 0 := by
      by_contra nonzero
      rw [prior, dite_eq_right nonzero] at branch
      cases branch
    rw [prior, dite_eq_left first] at branch
    have sameOcc : ((column F j)[i.val].before)[lane.val] = (c, literal) :=
      Prod.ext (Base.Branch.literal.inj branch).1 (Base.Branch.literal.inj branch).2
    have rowLt : columnLane F j i.val + lane.val < (orderAt F 0).length :=
      (orderAt_length F 0).symm ▸ columnLane_lt F j i lane
    have litLt : 3 * c.val + literal.val < (orderAt F 0).length := by
      rw [orderAt_length]
      omega
    have atRow := (column_ports_at F j i lane).1
    change (orderAt F j.val)[columnLane F j i.val + lane.val]? = _ at atRow
    rw [first, List.getElem?_eq_getElem rowLt, List.getElem?_eq_getElem lane.isLt, sameOcc] at atRow
    have atLit := orderAt_initial_lane F c literal
    rw [List.getElem?_eq_getElem litLt] at atLit
    have align := (List.Nodup.getElem_inj_iff (orderAt_nodup F 0)).mp
      (Option.some.inj (atRow.trans atLit.symm))
    obtain ⟨port', atPort, wall⟩ := columnPatch_clause_port F j first i lane c literal align exit
    have same := columnPatch_port_injective F j i (atPort.trans tag.symm)
    subst port'
    let a : ColumnArmJoin F := ⟨j, i, port, exit, .clause c literal exit, wall⟩
    exact ⟨a, by
      rw [a.route_eq]
      dsimp only [a]
      rw [ColumnArm.route_clause, List.reverse_reverse]⟩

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
  exact ⟨a, by
    rw [a.route_eq]
    dsimp only [a]
    rw [ColumnArm.route_relay]⟩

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
  have armDisj {arm : Route} (west : ∀ x ∈ support arm, x.1 ≤ 282 * (F.length : ℝ) + 47)
      (col : ∀ (j : Fin (columns F)) (i : Fin (Layout.column F j).length)
        (arc : (columnPatch F j i).Arc (patchTerminalCount (columnPatch F j i).instruction + u)
          (patchTerminalCount (columnPatch F j i).instruction + v)),
        Disjoint (support arm) (support arc.route)) : Disjoint (support arm) (support r.route) := by
    rcases placedPatches_cases F mem with ⟨j, i, rfl⟩ | ⟨lane, rfl⟩ | ⟨w, rfl⟩
    · exact col j i r
    · have present : 1 ≤ F.length := by
        have := lane.isLt.trans_le (grouped_length F).le
        omega
      refine r.disjoint_of_supporting_routes fun _ hr => Set.disjoint_left.mpr fun x ha ht => ?_
      cast_linarith only [west x ha, (placedFanTile_support_bounds F lane hr ht).1.1, present]
    · refine r.disjoint_of_supporting_routes fun _ hr => Set.disjoint_left.mpr fun x ha ht => ?_
      have lower := (variableComplement_bounds F w hr ht).1.1
      rw [variableRailPoint_column] at lower
      cast_linarith only [west x ha, lower, Nat.zero_le F.length]
  have away : Disjoint (support a.arm.route) (support r.route) := by
    cases a.arm with
    | clause c literal upper =>
      rw [ColumnArm.route_clause, support_reverse]
      refine armDisj
        (fun _ hx => by linarith [(clauseArm_support hx).2.2, Nat.cast_nonneg (α := ℝ) F.length])
        (fun k l arc => Set.disjoint_left.mpr fun _ ha hr =>
          let ⟨pin, _, inc, _, _⟩ := clauseArm_columnArc_contact F c literal upper k l arc ha hr
          terminal_not_incident_internal pin upper u v inc)
    | relay gap lane upper east =>
      rw [ColumnArm.route_relay]
      refine armDisj (fun _ hx => ?_) (fun k l arc => Set.disjoint_left.mpr fun _ ha hr =>
        let ⟨_, pin, _, _, inc, _, _⟩ :=
          relayArm_columnArc_contact F gap lane upper east k l arc ha hr
        terminal_not_incident_internal pin _ u v inc)
      have bound : gap.val ≤ 6 * F.length := by
        have := gap.isLt.trans_le (columns_eq F).le
        omega
      have right := (relayArm_bounds hx).2.1
      cases east <;> simp only [ite_true, Bool.false_eq_true, ite_false] at right <;>
        cast_linarith only [right, bound]
  obtain ⟨trace, endpoint, _⟩ := a.route_spec
  have stubHit := (trace ▸ hp).resolve_left fun out => Set.disjoint_left.mp away out hq
  obtain ⟨q, point, internal, ends⟩ := placedPatches_stub_contact_internal F
    (columnPatch_mem F a.col a.piece) mem (portArc a.tile a.port a.exit) a.exit
    (by cases a.exit <;> exact patchTerminal_lt a.port _) r (portArc_route _ _ _ ▸ stubHit) hq
  exact ⟨q, point, endpoint.trans (by
    cases h : a.exit <;> simpa only [h, Bool.false_eq_true, ite_true, ite_false,
      portArc_route] using internal), ends⟩

/-! ### Column tile outgoing source routes -/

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
    have align : row = 3 * c.val + literal.val := by
      dsimp only [c, literal]
      omega
    have slot := tag.trans (columnLaneTag_clause F j first i lane c literal align)
    obtain ⟨p, matchTag, orthogonal, simple, trace, _, _, _, finish, _⟩ :=
      clauseArm_draws_arc F j first i lane c literal align true
    have portEq := columnPatch_port_injective F j i (matchTag.trans slot.symm)
    subst p
    have ⟨start, last⟩ := tileExit_endpoints_of_unique F before after tile plan port
      (clauseArm c.val literal true).reverse.tail
      (slot ▸ routedProgram_literal_port_count_le_one F c literal) (by
        dsimp only
        rw [slot, Numbering.encode_baseLiteral_bypass]
        exact finish.symm)
    exact ⟨_, orthogonal, simple, start, last, .clause port lane c literal first align slot trace⟩
  · let k : Fin (columns F) := ⟨j.val - (if east then 0 else 1), (Nat.sub_le _ _).trans_lt j.isLt⟩
    have adjacent : j.val = k.val + (if east then 0 else 1) := by
      cases east
      · have : j.val ≠ 0 := fun h => cap ⟨rfl, h⟩
        simp only [k, Bool.false_eq_true, ite_false]
        omega
      · exact (Nat.sub_zero _).symm.trans (Nat.add_zero _).symm
    obtain ⟨p, slot, orthogonal, simple, trace, _, _, _, finish, _, _⟩ :=
      relayArm_draws_arc F j k east true adjacent i lane
    have rtag := tag.trans (columnLaneTag_relay F j k east adjacent i lane)
    have portEq := columnPatch_port_injective F j i (slot.trans rtag.symm)
    subst p
    let arm := relayArm k.val (columnLane F j i.val + lane.val) ((k.val % 2 == 0) != true) !east
    have ⟨start, last⟩ := tileExit_endpoints_of_unique F before after tile plan port
      arm.tail (slot ▸ routedProgram_relay_port_count_le_one F k _ east) (by
        dsimp only
        rw [rtag, Numbering.encode_baseRelay_dest]
        exact finish.symm)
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
  obtain ⟨v, rfl, internal⟩ | ⟨port, rfl, rfl⟩ :=
    mem_directedGraph_tile_source_cases F _ _ (columnPatch F j i).instruction
      (routedProgram_split F plan) u edge
  · obtain ⟨arc, start, finish⟩ :=
      tileInternalRoute_endpoints F before after (columnPatch F j i) plan u v internal
    exact ⟨arc.route, arc.orthogonal, arc.simple, start, finish, .internal u v arc⟩
  · exact columnTileExit_draws_arc F j i before after plan port

end Cslib.Complexity.Plesnik.Layout
