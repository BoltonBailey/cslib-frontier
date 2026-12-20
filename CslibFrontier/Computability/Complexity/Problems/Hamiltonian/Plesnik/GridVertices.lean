/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.VariableGeometry
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import CslibFrontier.Foundations.Data.List.NodupFlatMap
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Routes
import CslibFrontier.Tactic.LinarithCast

/-!
# Vertex positions of the Plesník grid layout

The base vertices are placed in the order of the clause, relay and variable stations.
Each patch contributes the internal vertices of its placed tile in installation order.
The boundary terminals of a tile locate the ends of the routes between tiles. Distinct
vertices occupy distinct points, by the station heights and the gaps between the tile bands.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal SlotGraph

variable {n : ℕ}

private def clausePositions (F : Formula n) : List Point :=
  (List.finRange F.length).flatMap fun c => (placedClause c.val).positions

private def relayPositions (F : Formula n) : List Point :=
  (List.finRange (relayNames F).length).flatMap fun i =>
    [relayStationPoint F i false, relayStationPoint F i true]

private def railPositions (F : Formula n) : List Point :=
  (List.range (2 * n + 2)).flatMap fun rank =>
    [variableRailPoint F rank false, variableRailPoint F rank true]

private def stationPositions (F : Formula n) : List Point :=
  clausePositions F ++ (relayPositions F ++ railPositions F)

/-- The number of boundary terminal labels before the new vertices of a patch. -/
@[expose] def patchTerminalCount {V : Type} (op : Patch V) : ℕ := 2 * op.portCount

/-- The boundary-augmented graph used to draw a patch of the given kind. -/
@[expose] def patchTemplateGraph {V : Type} : Patch V → Graph
  | .single _ => ExclusiveOr.slabGraph
  | .crossing _ _ => Crossover.graph

/-- The template lists its boundary terminals first and then its new vertices. -/
theorem patchTemplateGraph_vertices {V : Type} (op : Patch V) :
    (patchTemplateGraph op).vertices = List.range (patchTerminalCount op + Numbering.added op) := by
  cases op with
  | single => exact ExclusiveOr.slabGraph_vertices
  | crossing => exact Crossover.graph_vertices

/-- A piece's patch uses the same numbered template graph as its local drawing. -/
theorem pieceOp_templateGraph {A V : Type} (piece : ColumnPiece A)
    (down : Bool) (join : A → Coupling V) :
    patchTemplateGraph (pieceOp down join piece) = piece.tileGraph := by
  cases piece <;> rfl

/-- The local drawing at a patch instruction. It includes one boundary source
and one boundary target for each replaced slot, followed by the new vertices. -/
structure PlacedPatch (V : Type) where
  /-- The instruction whose new vertices are in the tile. -/
  instruction : Patch V
  /-- The tile coordinates in template label order. -/
  drawing : Graph.OrthogonalDrawing
  /-- The tile realizes its patch template. -/
  planar : (patchTemplateGraph instruction).IsPlanarOrthogonalDrawing drawing

/-- The installed patch and its drawing in a relay column. -/
@[expose] def columnPatch (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) : PlacedPatch (Name F) where
  instruction := pieceOp (j.val % 2 == 0) (spanLink F j) (column F j)[i.val]
  drawing := placedTile F j i
  planar := (pieceOp_templateGraph _ _ _).symm ▸ placedTile_planar F j i

/-- The original slot on the chosen wall of a lane in a column tile. -/
@[expose] def columnLaneTag (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) (lane : Fin ((column F j)[i.val].before).length)
    (east : Bool) : Tag (Name F) :=
  let piece := (column F j)[i.val]
  let out := piece.after[lane.val]'(by rw [piece.after_length]; exact lane.isLt)
  if east then (spanLink F j out).2 else (spanLink F j piece.before[lane.val]).1

/-- The numbered terminal on a column tile sits at the corresponding lane height
on its west or east wall and serves that lane's original slot. -/
theorem columnPatch_port (F : Formula n) (j : Fin (columns F)) (i : Fin (column F j).length)
    (lane : Fin ((column F j)[i.val].before).length) (east exit : Bool) :
    let tile := columnPatch F j i
    let upper := (j.val % 2 == 0) == (east != exit)
    ∃ port : Fin tile.instruction.portCount,
      tile.instruction.port port = columnLaneTag F j i lane east ∧
      (patchTemplateGraph tile.instruction).drawingPosition tile.drawing
        (2 * port.val + exit.toNat) =
          (47 * (j.val : ℤ) + (if east then 45 else 0),
            (laneHeight (columnLane F j i.val + lane.val) upper : ℤ)) := by
  let piece := (column F j)[i.val]
  let down := j.val % 2 == 0
  let op := (columnPatch F j i).instruction
  obtain ⟨port, tag, position⟩ := piece.tile_port (spanLink F j) down east exit lane
  refine ⟨port, tag, ?_⟩
  have vertex : 2 * port.val + exit.toNat ∈ (patchTemplateGraph op).vertices := by
    rw [patchTemplateGraph_vertices, List.mem_range, patchTerminalCount]
    have hlt := port.isLt
    dsimp only [op, columnPatch, piece, down] at hlt ⊢
    cases exit <;> simp <;> omega
  change (patchTemplateGraph op).drawingPosition (placedTile F j i) _ = _
  dsimp only [op, columnPatch] at vertex ⊢
  rw [pieceOp_templateGraph] at vertex ⊢
  rw [placedTile, (piece.tile_planar down).drawingPosition_translate (pieceOrigin F j i.val) vertex,
    position]
  simp only [pieceOrigin, Prod.mk_add_mk, laneHeight, down]
  push_cast
  congr 1 <;> omega

/-- The first column's west slot at a literal lane is the literal bypass. -/
theorem columnLaneTag_clause (F : Formula n) (j : Fin (columns F)) (first : j.val = 0)
    (i : Fin (column F j).length) (lane : Fin ((column F j)[i.val].before).length)
    (c : Fin F.length) (literal : Fin 3)
    (align : columnLane F j i.val + lane.val = 3 * c.val + literal.val) :
    columnLaneTag F j i lane false = (.literal c literal, false) := by
  have laneAt := (column_ports_at F j i lane).1
  rw [first, align, orderAt_initial_lane F c literal, List.getElem?_eq_getElem lane.isLt] at laneAt
  change (prior F j ((column F j)[i.val].before)[lane.val], false) = _
  rw [← Option.some.inj laneAt, prior, dite_eq_left first]

/-- In the first column, the west terminal of a literal's lane serves the
clause's bypass slot. It sits at the wall end of the corresponding clause arm. -/
theorem columnPatch_clause_port (F : Formula n) (j : Fin (columns F)) (first : j.val = 0)
    (i : Fin (column F j).length) (lane : Fin ((column F j)[i.val].before).length)
    (c : Fin F.length) (literal : Fin 3)
    (align : columnLane F j i.val + lane.val = 3 * c.val + literal.val) (exit : Bool) :
    let tile := columnPatch F j i
    ∃ port : Fin tile.instruction.portCount,
      tile.instruction.port port = (.literal c literal, false) ∧
      (patchTemplateGraph tile.instruction).drawingPosition tile.drawing
        (2 * port.val + exit.toNat) = (0, (laneHeight (3 * c.val + literal.val) exit : ℤ)) := by
  obtain ⟨port, tag, position⟩ := columnPatch_port F j i lane false exit
  refine ⟨port, tag.trans (columnLaneTag_clause F j first i lane c literal align), ?_⟩
  cases exit <;> simpa [first, align] using position

/-- A column wall on a relay gap serves the corresponding slot of that gap's relay. -/
theorem columnLaneTag_relay (F : Formula n) (j k : Fin (columns F)) (east : Bool)
    (adjacent : j.val = k.val + (if east then 0 else 1))
    (i : Fin (column F j).length) (lane : Fin ((column F j)[i.val].before).length) :
    let row : Fin (orderAt F (k.val + 1)).length := ⟨columnLane F j i.val + lane.val, by
      rw [orderAt_length]
      exact columnLane_lt F j i lane⟩
    columnLaneTag F j i lane east =
      (.relay (relayId F k (orderAt F (k.val + 1))[row.val]), east) := by
  let row : Fin (orderAt F (k.val + 1)).length := ⟨columnLane F j i.val + lane.val, by
    rw [orderAt_length]
    exact columnLane_lt F j i lane⟩
  cases east
  · change j.val = k.val + 1 at adjacent
    have h := (column_ports_at F j i lane).1
    rw [adjacent, List.getElem?_eq_getElem row.isLt, List.getElem?_eq_getElem lane.isLt] at h
    change (prior F j ((column F j)[i.val].before)[lane.val], false) = _
    have hprev : (⟨j.val - 1, by omega⟩ : Fin (columns F)) = k :=
      Fin.ext (Nat.sub_eq_of_eq_add adjacent)
    rw [prior, dite_eq_right (by omega), hprev, ← Option.some.inj h]
  · obtain rfl : j = k := Fin.ext adjacent
    have h := (column_ports_at F j i lane).2
    have laneLt : lane.val < ((column F j)[i.val].after).length :=
      (ColumnPiece.after_length _).symm ▸ lane.isLt
    rw [List.getElem?_eq_getElem row.isLt, List.getElem?_eq_getElem laneLt] at h
    change (Base.Branch.relay (relayId F j ((column F j)[i.val].after)[lane.val]), true) = _
    rw [← Option.some.inj h]

/-- A tile adjoining a relay gap serves the slot of the relay at the same lane.
The east wall of the tile serves the alternate slot and the west wall serves
the basic slot. The terminal is at the wall end of the corresponding relay arm. -/
theorem columnPatch_relay_port (F : Formula n) (j k : Fin (columns F)) (east exit : Bool)
    (adjacent : j.val = k.val + (if east then 0 else 1))
    (i : Fin (column F j).length) (lane : Fin ((column F j)[i.val].before).length) :
    let tile := columnPatch F j i
    let row : Fin (orderAt F (k.val + 1)).length := ⟨columnLane F j i.val + lane.val, by
      rw [orderAt_length]
      exact columnLane_lt F j i lane⟩
    let relay := relayId F k (orderAt F (k.val + 1))[row.val]
    let upper := (k.val % 2 == 0) != exit
    ∃ port : Fin tile.instruction.portCount,
      tile.instruction.port port = (.relay relay, east) ∧
      (patchTemplateGraph tile.instruction).drawingPosition tile.drawing
        (2 * port.val + exit.toNat) = relayWall k.val row.val upper !east := by
  obtain ⟨port, tag, position⟩ := columnPatch_port F j i lane east exit
  refine ⟨port, tag.trans (columnLaneTag_relay F j k east adjacent i lane), ?_⟩
  rw [position]
  cases east
  · change j.val = k.val + 1 at adjacent
    have upper : ((j.val % 2 == 0) == (false != exit)) = ((k.val % 2 == 0) != exit) := by
      rw [adjacent, successor_column_parity]
      cases (k.val % 2 == 0) <;> cases exit <;> rfl
    rw [upper, adjacent]
    simp only [relayWall, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
    push_cast
    congr 1
  · rw [show j.val = k.val from adjacent]
    cases exit <;> simp [relayWall]

/-- The tile and patch instruction on a lane of the variable fan. -/
@[expose] def fanPatch (F : Formula n) (i : Fin (grouped F).length) : PlacedPatch (Name F) where
  instruction := .single (fanLink F (grouped F)[i.val])
  drawing := placedFanTile F i
  planar := placedFanTile_planar F i

/-- The XOR tile for the two signs of one variable, including the spare pair. -/
@[expose] def complementPatch (F : Formula n) (i : Fin (n + 1)) : PlacedPatch (Name F) where
  instruction := .single ((Base.signedVariable i true, false), (Base.signedVariable i false, false))
  drawing := variableComplement F i
  planar := variableComplement_planar F i

/-- The placed tiles in the order in which the compiler installs their patches.
The fan is installed in reverse lane order. -/
def placedPatches (F : Formula n) : List (PlacedPatch (Name F)) :=
  ((List.finRange (columns F)).flatMap fun j =>
    (List.finRange (column F j).length).map (columnPatch F j)) ++
  ((List.finRange (grouped F).length).reverse.map (fanPatch F)) ++
  ((List.finRange (n + 1)).map (complementPatch F))

/-- Every placed patch is a column, fan, or complement tile with its layout index. -/
theorem placedPatches_cases (F : Formula n) {tile : PlacedPatch (Name F)}
    (mem : tile ∈ placedPatches F) :
    (∃ (j : Fin (columns F)) (i : Fin (column F j).length), tile = columnPatch F j i) ∨
      (∃ lane : Fin (grouped F).length, tile = fanPatch F lane) ∨
      (∃ v : Fin (n + 1), tile = complementPatch F v) := by
  simp only [placedPatches, List.mem_append, List.mem_flatMap, List.mem_map] at mem
  rcases mem with (⟨j, _, i, _, rfl⟩ | ⟨lane, _, rfl⟩) | ⟨v, _, rfl⟩
  · exact Or.inl ⟨j, i, rfl⟩
  · exact Or.inr (Or.inl ⟨lane, rfl⟩)
  · exact Or.inr (Or.inr ⟨v, rfl⟩)

/-- All placed tiles fit within the bounds of the column, fan, and complement layout. -/
theorem placedPatch_fits (F : Formula n) {tile : PlacedPatch (Name F)}
    (mem : tile ∈ placedPatches F) :
    Graph.drawingFits tile.drawing (288 * F.length + 100) (60 * F.length + 40 * n + 36) := by
  rcases placedPatches_cases F mem with ⟨j, i, rfl⟩ | ⟨lane, rfl⟩ | ⟨v, rfl⟩
  · exact Graph.drawingFits_mono (placedTile_fits F j i) (by omega) (by omega)
  · exact Graph.drawingFits_mono (placedFanTile_fits F lane) (by omega) (by omega)
  · exact variableComplement_fits F v

/-- Each column tile occurs in the placed program. -/
theorem columnPatch_mem (F : Formula n) (j : Fin (columns F)) (i : Fin (column F j).length) :
    columnPatch F j i ∈ placedPatches F :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_map_of_mem (List.mem_finRange i)⟩))

private theorem finRange_split {m : ℕ} (v : Fin m) :
    ∃ l r, List.finRange m = l ++ v :: r ∧ (∀ u ∈ l, u < v) ∧ (∀ u ∈ r, v < u) := by
  refine ⟨(List.finRange m).take v.val, (List.finRange m).drop (v.val + 1), ?_, ?_, ?_⟩
  · conv_lhs => rw [← List.take_append_drop (v.val + 1) (List.finRange m),
      List.take_succ_eq_append_getElem (by simp)]
    simp
  · intro u hu
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hu
    simp only [List.length_take, List.length_finRange] at hk
    simp only [Fin.lt_def, List.getElem_take, List.getElem_finRange, Fin.val_cast]
    omega
  · intro u hu
    obtain ⟨k, _, rfl⟩ := List.mem_iff_getElem.mp hu
    simp only [Fin.lt_def, List.getElem_drop, List.getElem_finRange, Fin.val_cast]
    omega

/-- Adjacent fan lanes are adjacent in the patch list, in reverse order. -/
theorem placedPatches_adjacent_fan (F : Formula n) (a b : Fin (grouped F).length)
    (adjacent : a.val + 1 = b.val) :
    ∃ before after, placedPatches F =
      (before ++ [fanPatch F b]) ++ fanPatch F a :: after := by
  let fr := List.finRange (grouped F).length
  have hbLt : a.val + 1 < fr.length := List.length_finRange.symm ▸ (adjacent ▸ b.isLt)
  have split : fr = fr.take a.val ++ a :: b :: fr.drop (a.val + 2) := by
    conv_lhs => rw [← List.take_append_drop (a.val + 2) fr, List.take_succ_eq_append_getElem hbLt,
      List.take_succ_eq_append_getElem (by simp [fr]),
      show fr[a.val]'(by simp [fr]) = a by simp [fr],
      show fr[a.val + 1]'hbLt = b from Fin.ext (by simp [fr, adjacent])]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have rev : fr.reverse = (fr.drop (a.val + 2)).reverse ++ b :: a :: (fr.take a.val).reverse := by
    simpa only [List.reverse_append, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append] using congrArg List.reverse split
  refine ⟨((List.finRange (columns F)).flatMap fun j =>
      (List.finRange (column F j).length).map (columnPatch F j)) ++
      ((fr.drop (a.val + 2)).reverse.map (fanPatch F)),
    ((fr.take a.val).reverse.map (fanPatch F)) ++
      (List.finRange (n + 1)).map (complementPatch F), ?_⟩
  rw [placedPatches]
  conv_lhs => rw [show (List.finRange (grouped F).length).reverse = fr.reverse from rfl, rev]
  simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append, List.nil_append]

private theorem signedVariable_not_column (F : Formula n) (v : Fin (n + 1))
    (positive slot : Bool) (j : Fin (columns F)) (i : Fin (column F j).length) :
    (Base.signedVariable v positive, slot) ∉ (columnPatch F j i).instruction.ports := by
  have different (a : Occurrence F) : prior F j a ≠
      (Base.signedVariable v positive : Name F) := by
    refine Fin.lastCases ?_ (fun x => ?_) v <;>
      unfold prior <;> split <;> simp [Base.signedVariable]
  have relays (q : Fin (relayNames F).length) :
      (Base.signedVariable v positive : Name F) ≠ Base.Branch.relay q := by
    refine Fin.lastCases ?_ (fun x => ?_) v <;> simp [Base.signedVariable]
  change (Base.signedVariable v positive, slot) ∉
    (pieceOp (j.val % 2 == 0) (spanLink F j) (column F j)[i.val]).ports
  cases (column F j)[i.val] <;> cases (j.val % 2 == 0) <;>
    simp [pieceOp, spanLink, Patch.ports, different, relays, Eq.comm]

private theorem fanVariablePort_not_complement (F : Formula n) (o : Occurrence F)
    (i : Fin (n + 1)) :
    (fanLink F o).2 ∉ (complementPatch F i).instruction.ports := by
  simp [complementPatch, fanLink, Patch.ports]

/-- Split the placed instructions at a fan tile. A geometrically last tile is the
first installed patch on its variable slot, and a geometrically first tile is the
last installed patch there. -/
theorem placedPatches_split_fan (F : Formula n) (lane : Fin (grouped F).length) :
    let key (j : Fin (grouped F).length) := target F (grouped F)[j.val]
    let t := (fanLink F (grouped F)[lane.val]).2
    ∃ before after, placedPatches F = before ++ fanPatch F lane :: after ∧
      ((∀ j, key j = key lane → j ≤ lane) → ∀ p ∈ before, t ∉ p.instruction.ports) ∧
      ((∀ j, key j = key lane → lane ≤ j) → ∀ p ∈ after, t ∉ p.instruction.ports) := by
  obtain ⟨l, r, hsplit, hlow, hhigh⟩ := finRange_split lane
  have rev : (List.finRange (grouped F).length).reverse = r.reverse ++ lane :: l.reverse := by
    simpa only [List.reverse_append, List.reverse_cons, List.append_assoc,
      List.singleton_append] using congrArg List.reverse hsplit
  have off {j : Fin (grouped F).length}
      (h : target F (grouped F)[j.val] ≠ target F (grouped F)[lane.val]) :
      (fanLink F (grouped F)[lane.val]).2 ∉ (fanPatch F j).instruction.ports := by
    simp only [fanPatch, Patch.ports, List.mem_cons, List.not_mem_nil, or_false, fanLink,
      Prod.mk.injEq, reduceCtorEq, false_and, false_or, and_true, Base.Branch.variable.injEq]
    exact fun e => h (Prod.ext e.1.symm e.2.symm)
  refine ⟨((List.finRange (columns F)).flatMap fun j =>
      (List.finRange (column F j).length).map (columnPatch F j)) ++ r.reverse.map (fanPatch F),
    l.reverse.map (fanPatch F) ++ (List.finRange (n + 1)).map (complementPatch F), ?_, ?_, ?_⟩
  · rw [placedPatches, rev]
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
  · intro last p hp
    rcases List.mem_append.mp hp with left | right
    · obtain ⟨j, _, h⟩ := List.mem_flatMap.mp left
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      let key := target F (grouped F)[lane.val]
      simpa only [fanLink, Base.signedVariable, Fin.lastCases_castSucc] using
        signedVariable_not_column F key.1.castSucc key.2 true j i
    · obtain ⟨j, mem, rfl⟩ := List.mem_map.mp right
      exact off fun e => (hhigh j (List.mem_reverse.mp mem)).not_ge (last j e)
  · intro first p hp
    rcases List.mem_append.mp hp with left | right
    · obtain ⟨j, mem, rfl⟩ := List.mem_map.mp left
      exact off fun e => (hlow j (List.mem_reverse.mp mem)).not_ge (first j e)
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp right
      exact fanVariablePort_not_complement F _ j

/-- If a signed station has no occurrence on the fan, no tile uses its
alternate slot. This includes either signed station of the spare pair. -/
theorem placedPatches_avoid_emptyStation (F : Formula n) (v : Fin (n + 1)) (positive : Bool)
    (empty : ∀ o ∈ grouped F, (Base.signedVariable v positive : Name F) ≠
      .variable (target F o).1 (target F o).2) :
    ∀ p ∈ placedPatches F, (Base.signedVariable v positive, true) ∉ p.instruction.ports := by
  intro p hp
  simp only [placedPatches, List.mem_append, List.mem_flatMap, List.mem_map] at hp
  rcases hp with ((⟨j, _, b, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩)
  · exact signedVariable_not_column F v positive true j b
  · have h := empty (grouped F)[j.val] (List.getElem_mem j.isLt)
    simp [fanPatch, fanLink, Patch.ports, h]
  · simp [complementPatch, Patch.ports]

private theorem complement_avoid_of_ne (F : Formula n) {u v : Fin (n + 1)} (h : u ≠ v)
    (positive : Bool) :
    (Base.signedVariable u positive, false) ∉ (complementPatch F v).instruction.ports := by
  simp only [complementPatch, Patch.ports, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq, and_true]
  exact fun mem => mem.elim (fun e => h (Base.signedVariable_pair_eq e))
    (fun e => h (Base.signedVariable_pair_eq e))

/-- The complement patch is the only instruction to use either sign's basic slot. -/
theorem placedPatches_split_complement (F : Formula n) (v : Fin (n + 1)) :
    ∃ before after, placedPatches F = before ++ complementPatch F v :: after ∧
      ∀ (positive : Bool) (p : PlacedPatch (Name F)), p ∈ before ++ after →
        (Base.signedVariable v positive, false) ∉ p.instruction.ports := by
  obtain ⟨l, r, hsplit, hlow, hhigh⟩ := finRange_split v
  let others := ((List.finRange (columns F)).flatMap fun j =>
    (List.finRange (column F j).length).map (columnPatch F j)) ++
      ((List.finRange (grouped F).length).reverse.map (fanPatch F))
  refine ⟨others ++ l.map (complementPatch F), r.map (complementPatch F), ?_, ?_⟩
  · change others ++ (List.finRange (n + 1)).map (complementPatch F) = _
    rw [hsplit]
    simp only [List.map_append, List.map_cons, List.append_assoc]
  · intro positive p hp
    simp only [others, List.mem_append, List.mem_flatMap, List.mem_map] at hp
    rcases hp with (((⟨j, _, k, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩)
    · exact signedVariable_not_column F v positive false j k
    · have hrelay (k : Fin (relayNames F).length) :
          (Base.signedVariable v positive : Name F) ≠ Base.Branch.relay k := by
        refine Fin.lastCases ?_ (fun x => ?_) v <;> simp [Base.signedVariable]
      simp [fanPatch, Patch.ports, fanLink, hrelay]
    · exact complement_avoid_of_ne F (hlow u hu).ne' positive
    · exact complement_avoid_of_ne F (hhigh u hu).ne positive

/-- The patch drawings are the column tiles, the fan tiles in reverse lane order,
and the complement tiles in variable order, ending with the spare pair. -/
theorem placedPatches_drawings (F : Formula n) :
    (placedPatches F).map PlacedPatch.drawing =
      ((List.finRange (columns F)).flatMap fun j =>
        (List.finRange (column F j).length).map (placedTile F j)) ++
      ((List.finRange (grouped F).length).reverse.map (placedFanTile F)) ++
      ((List.finRange (n + 1)).map (variableComplement F)) := by
  simp only [placedPatches, List.map_append, List.map_flatMap, List.map_map, Function.comp_def,
    columnPatch, fanPatch, complementPatch]

/-- The geometric placement uses the compiler's instructions in their original order. -/
theorem placedPatches_instructions (F : Formula n) :
    (placedPatches F).map PlacedPatch.instruction = routedProgram F := by
  have slab (j : Fin (columns F)) :
      ((List.finRange (column F j).length).map (columnPatch F j)).map PlacedPatch.instruction =
        slabOps (j.val % 2 == 0) (spanLink F j)
          ((scheduleLayers F)[j.val]?.getD []) (orderAt F j.val) := by
    rw [List.map_map]
    change ((List.finRange (column F j).length).map
      (pieceOp (j.val % 2 == 0) (spanLink F j) ∘ fun k => (column F j)[k.val])) = _
    rw [← List.map_map, List.map_getElem_finRange]
    rfl
  have fan :
      ((List.finRange (grouped F).length).reverse.map (fanPatch F)).map PlacedPatch.instruction =
        (grouped F).reverse.map (fun o => .single (fanLink F o)) := by
    simpa only [fanPatch, List.map_map, Function.comp_def, List.map_reverse] using
      congrArg (List.reverse ∘ List.map (fun o => Patch.single (fanLink F o)))
        (List.map_getElem_finRange (grouped F))
  have finish :
      ((List.finRange (n + 1)).map (complementPatch F)).map PlacedPatch.instruction =
        ((List.finRange n).map fun x => .single (Base.variableLink x)) ++
          [.single Base.spareLink] := by
    simp [complementPatch, Base.signedVariable, Base.spareLink, Base.variableLink,
      List.finRange_succ_last, List.map_map, Function.comp_def]
  simp only [placedPatches, routedProgram, List.map_append, List.map_flatMap, slab, fan, finish,
    List.append_assoc]

private def PlacedPatch.newPositions {V : Type} (p : PlacedPatch V) : List Point :=
  p.drawing.positions.drop (patchTerminalCount p.instruction)

private theorem PlacedPatch.length_newPositions {V : Type} (p : PlacedPatch V) :
    p.newPositions.length = Numbering.added p.instruction := by
  rw [PlacedPatch.newPositions, List.length_drop, p.planar.vertexCount]
  cases p.instruction <;>
    simp [patchTemplateGraph, patchTerminalCount, Patch.portCount, Patch.ports, Numbering.added,
      ExclusiveOr.slabGraph_vertices, Crossover.graph_vertices]

/-- Coordinates in compiler vertex order. Each tile contributes only its new vertices. -/
def gridVertexPositions (F : Formula n) : List Point :=
  stationPositions F ++ (placedPatches F).flatMap PlacedPatch.newPositions

private theorem length_clause (c : ℕ) : (placedClause c).positions.length = 24 := by
  rw [(placedClause_planar c).vertexCount, ThreeOr.capGraph_vertices, List.length_range]

@[simp] private theorem length_clausePositions (F : Formula n) :
    (clausePositions F).length = 24 * F.length := by
  simp [clausePositions, List.length_flatMap, length_clause, Nat.mul_comm]

@[simp] private theorem length_relayPositions (F : Formula n) :
    (relayPositions F).length = 2 * (relayNames F).length := by
  simp [relayPositions, List.length_flatMap, Nat.mul_comm]

@[simp] private theorem length_railPositions (F : Formula n) :
    (railPositions F).length = 4 * n + 4 := by
  simp [railPositions, List.length_flatMap]
  omega

private theorem length_stationPositions (F : Formula n) :
    (stationPositions F).length = 24 * F.length + 2 * (relayNames F).length + 4 * n + 4 := by
  simp [stationPositions, Nat.add_assoc]

private theorem length_patchPositions {V : Type} (ps : List (PlacedPatch V)) :
    (ps.flatMap PlacedPatch.newPositions).length =
      ((ps.map PlacedPatch.instruction).map Numbering.added).sum := by
  rw [List.length_flatMap, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun p _ => p.length_newPositions)

/-- The position list has one entry for each numbered vertex of the routed graph. -/
theorem length_gridVertexPositions (F : Formula n) :
    (gridVertexPositions F).length = (numbering F).size := by
  rw [exact_size, gridVertexPositions, List.length_append, length_stationPositions,
    length_patchPositions, placedPatches_instructions]

/-- A fresh patch label indexes the corresponding internal vertex of its tile.
The offset consists of the base numbering and the sizes of preceding instructions. -/
theorem gridVertexPositions_patch (F : Formula n) {i : ℕ} (hi : i < (placedPatches F).length)
    {k : ℕ} (hk : k < Numbering.added (placedPatches F)[i].instruction) :
    let offset := (Numbering.baseNumbering F.length (relayNames F).length n).size +
      (((routedProgram F).take i).map Numbering.added).sum
    let p := (placedPatches F)[i]
    (gridVertexPositions F)[offset + k]? =
      p.drawing.positions[patchTerminalCount p.instruction + k]? := by
  have hprefix : (((placedPatches F).take i).flatMap PlacedPatch.newPositions).length =
      (((routedProgram F).take i).map Numbering.added).sum := by
    rw [length_patchPositions, List.map_take, placedPatches_instructions]
  have hbase : (stationPositions F).length =
      (Numbering.baseNumbering F.length (relayNames F).length n).size := by
    rw [length_stationPositions, Numbering.base_size]
  dsimp only
  have hbaseLe : (stationPositions F).length ≤
      (Numbering.baseNumbering F.length (relayNames F).length n).size +
        (((routedProgram F).take i).map Numbering.added).sum + k := by
    rw [hbase]
    omega
  rw [gridVertexPositions, List.getElem?_append_right hbaseLe, hbase,
    Nat.add_assoc, Nat.add_sub_cancel_left, ← hprefix]
  have hnew : k < (PlacedPatch.newPositions (placedPatches F)[i]).length :=
    (PlacedPatch.length_newPositions _).symm ▸ hk
  rw [List.getElem?_eq_getElem (List.flatMap_prefix_add_lt _ _ hi hnew),
    List.getElem_flatMap_prefix_add _ _ hi hnew, ← List.getElem?_eq_getElem hnew]
  simp [PlacedPatch.newPositions, List.getElem?_drop, Nat.add_comm]

private theorem gridVertexPositions_station (F : Formula n) (i : ℕ)
    (hi : i < 24 * F.length + 2 * (relayNames F).length + 4 * n + 4) :
    (gridVertexPositions F)[i]? = (stationPositions F)[i]? :=
  List.getElem?_append_left (length_stationPositions F ▸ hi)

private theorem getElem?_flatMap_pair {α : Type} (xs : List α) (f : α → Bool → Point)
    {i : ℕ} (hi : i < xs.length) (exit : Bool) :
    (xs.flatMap fun x => [f x false, f x true])[2 * i + exit.toNat]? = some (f xs[i] exit) := by
  have hr := List.getElem?_flatMap_mul_add xs (fun x => [f x false, f x true]) 2 (by simp)
    hi (j := exit.toNat) (by cases exit <;> decide)
  rw [Nat.mul_comm]
  cases exit <;> simpa using hr

/-- A clause vertex retains its local coordinate at the clause's numbered block. -/
theorem gridVertexPositions_clause (F : Formula n) (c : Fin F.length) (v : Fin 24) :
    (gridVertexPositions F)[24 * c.val + v.val]? = (placedClause c.val).positions[v.val]? := by
  rw [gridVertexPositions_station F _ (by omega), stationPositions,
    List.getElem?_append_left (length_clausePositions F ▸ by omega), clausePositions,
    Nat.mul_comm 24]
  simpa [List.getElem_finRange] using
    List.getElem?_flatMap_mul_add (List.finRange F.length) (fun c => (placedClause c.val).positions)
      24 (fun c _ => length_clause c.val) (i := c.val) (by simp) v.isLt

/-- A relay's entry and exit have the two labels reserved by the host numbering. -/
theorem gridVertexPositions_relay (F : Formula n) (i : Fin (relayNames F).length) (exit : Bool) :
    (gridVertexPositions F)[24 * F.length + 2 * i.val + exit.toNat]? =
      some (relayStationPoint F i exit) := by
  have hb : exit.toNat < 2 := by cases exit <;> decide
  rw [gridVertexPositions_station F _ (by omega), stationPositions,
    List.getElem?_append_right (length_clausePositions F ▸ by omega), length_clausePositions,
    show 24 * F.length + 2 * i.val + exit.toNat - 24 * F.length = 2 * i.val + exit.toNat by omega,
    List.getElem?_append_left (length_relayPositions F ▸ by omega), relayPositions]
  simpa [List.getElem_finRange] using
    getElem?_flatMap_pair (List.finRange (relayNames F).length) (relayStationPoint F)
      (i := i.val) (by simp) exit

/-- Each signed variable station, including the two spare stations, contributes an entry
and an exit in host-cycle order. -/
theorem gridVertexPositions_rail (F : Formula n) (rank : Fin (2 * n + 2)) (exit : Bool) :
    (gridVertexPositions F)[24 * F.length + 2 * (relayNames F).length +
      2 * rank.val + exit.toNat]? = some (variableRailPoint F rank.val exit) := by
  have hb : exit.toNat < 2 := by cases exit <;> decide
  have hpre : (clausePositions F ++ relayPositions F).length ≤
      24 * F.length + 2 * (relayNames F).length + 2 * rank.val + exit.toNat := by
    simp only [List.length_append, length_clausePositions, length_relayPositions]
    omega
  rw [gridVertexPositions_station F _ (by omega), stationPositions,
    ← List.append_assoc, List.getElem?_append_right hpre, List.length_append,
    length_clausePositions, length_relayPositions,
    show 24 * F.length + 2 * (relayNames F).length + 2 * rank.val + exit.toNat -
      (24 * F.length + 2 * (relayNames F).length) = 2 * rank.val + exit.toNat by omega,
    railPositions]
  simpa using getElem?_flatMap_pair (List.range (2 * n + 2)) (variableRailPoint F)
    (i := rank.val) (by simp) exit

private theorem placedClause_position_bounds (c : ℕ) {p : Point}
    (hp : p ∈ (placedClause c).positions) :
    -5 ≤ p.1 ∧ p.1 ≤ -1 ∧ 60 * (c : ℤ) ≤ p.2 ∧ p.2 ≤ 60 * (c : ℤ) + 59 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have := ThreeOr.capDrawing_planar.2.1 q hq
  simp only [Prod.fst_add, Prod.snd_add]
  omega

private theorem clausePositions_nodup (F : Formula n) : (clausePositions F).Nodup :=
  List.nodup_flatMap.mpr ⟨fun c _ => (placedClause_planar c.val).positionsNodup,
    (List.nodup_finRange F.length).imp fun {c d} ne => List.disjoint_left.mpr fun p hp hq => by
      have := placedClause_position_bounds c.val hp
      have := placedClause_position_bounds d.val hq
      exact ne (Fin.ext (by omega))⟩

private theorem relayPositions_nodup (F : Formula n) : (relayPositions F).Nodup := by
  change ((List.finRange (relayNames F).length).flatMap
    fun i => [false, true].map (relayStationPoint F i)).Nodup
  exact List.nodup_flatMap_map (List.nodup_finRange _) (fun _ => by decide)
    (fun _ _ _ _ => relayStationPoint_inj F)

private theorem railPositions_nodup (F : Formula n) : (railPositions F).Nodup := by
  change ((List.range (2 * n + 2)).flatMap
    fun i => [false, true].map (variableRailPoint F i)).Nodup
  exact List.nodup_flatMap_map List.nodup_range (fun _ => by decide) fun i e k f eq => by
    have hy := congrArg Prod.snd eq
    rcases lt_trichotomy i k with lt | rfl | gt
    · exact ((variableRailPoint_lt F lt e f).ne hy).elim
    · have := (variableRailPoint_order F i).1
      cases e <;> cases f <;> simp_all
    · exact ((variableRailPoint_lt F gt f e).ne hy.symm).elim

private theorem clausePositions_west (F : Formula n) {p : Point}
    (hp : p ∈ clausePositions F) : p.1 ≤ -1 := by
  obtain ⟨c, _, hp⟩ := List.mem_flatMap.mp hp
  exact (placedClause_position_bounds c.val hp).2.1

private theorem relayPositions_column (F : Formula n) {p : Point} (hp : p ∈ relayPositions F) :
    ∃ j : Fin (columns F), p.1 = 47 * (j.val : ℤ) + 46 := by
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp hp
  obtain ⟨j, lane, rfl⟩ := relayId_exists_lane F i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact ⟨j, by simp only [relayStationPoint_atLane, relayPoint]⟩

private theorem railPositions_column (F : Formula n) {p : Point} (hp : p ∈ railPositions F) :
    p.1 = (288 * F.length + 92 : ℕ) := by
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl <;> exact variableRailPoint_column F i _

private theorem stationPositions_nodup (F : Formula n) : (stationPositions F).Nodup := by
  refine List.nodup_append'.mpr ⟨clausePositions_nodup F,
    List.nodup_append'.mpr ⟨relayPositions_nodup F, railPositions_nodup F, ?_⟩, ?_⟩
  · refine List.disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨j, _⟩ := relayPositions_column F hp
    have : j.val < 2 * (3 * F.length) + 1 := (columns_eq F) ▸ j.isLt
    have := railPositions_column F hq
    omega
  · refine List.disjoint_left.mpr fun p hp hq => ?_
    have := clausePositions_west F hp
    rcases List.mem_append.mp hq with relay | rail
    · obtain ⟨j, _⟩ := relayPositions_column F relay
      omega
    · have := railPositions_column F rail
      omega

private theorem columnWall_before_fan (F : Formula n) (j : Fin (columns F)) :
    47 * (j.val : ℤ) + 45 < (288 * F.length + 47 : ℕ) := by
  have : j.val < 2 * (3 * F.length) + 1 := (columns_eq F) ▸ j.isLt
  omega

private theorem columnPatch_newPositions_before_fan (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) {p : Point} (hp : p ∈ (columnPatch F j i).newPositions) :
    p.1 < (288 * F.length + 47 : ℕ) :=
  ((placedTile_point_bounds F j i).1 p (List.mem_of_mem_drop hp)).2.1.trans_lt
    (columnWall_before_fan F j)

private def PlacedPatch.RouteSupportsDisjoint {V : Type} (a b : PlacedPatch V) : Prop :=
  ∀ r ∈ a.drawing.routes, ∀ s ∈ b.drawing.routes, Disjoint (support r) (support s)

private theorem pairwise_of_symm_lt {V : Type} {m : ℕ} {f : Fin m → PlacedPatch V}
    (h : ∀ {a b : Fin m}, a < b → (f a).RouteSupportsDisjoint (f b))
    {xs : List (Fin m)} (nd : xs.Nodup) :
    (xs.map f).Pairwise PlacedPatch.RouteSupportsDisjoint :=
  List.pairwise_map.mpr <| nd.imp fun ne r hr s hs =>
    (lt_or_gt_of_ne ne).elim (fun lt => h lt r hr s hs) (fun gt => (h gt s hs r hr).symm)

private theorem columnPatches_pairwise_routeSupportsDisjoint (F : Formula n) :
    ((List.finRange (columns F)).flatMap fun j =>
      (List.finRange (column F j).length).map (columnPatch F j)).Pairwise
      PlacedPatch.RouteSupportsDisjoint :=
  List.pairwise_flatMap.mpr
    ⟨fun j _ => pairwise_of_symm_lt
        (fun lt _ hr _ hs => placedTile_disjoint_of_lane_lt F j lt hr hs) (List.nodup_finRange _),
     (List.nodup_finRange _).imp fun ne a ha b hb r hr s hs => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hb
      exact (lt_or_gt_of_ne ne).elim
        (fun lt => placedTile_disjoint_of_column_lt F lt i l hr hs)
        (fun gt => (placedTile_disjoint_of_column_lt F gt l i hs hr).symm)⟩

private theorem placedPatches_pairwise_routeSupportsDisjoint (F : Formula n) :
    (placedPatches F).Pairwise PlacedPatch.RouteSupportsDisjoint := by
  rw [placedPatches, List.pairwise_append, List.pairwise_append]
  refine ⟨⟨columnPatches_pairwise_routeSupportsDisjoint F,
    pairwise_of_symm_lt (fun lt _ hr _ hs => placedFanTile_disjoint F _ _ lt hr hs)
      (List.nodup_reverse.mpr (List.nodup_finRange _)), ?_⟩,
    pairwise_of_symm_lt (fun lt _ hr _ hs => variableComplement_disjoint F lt hr hs)
      (List.nodup_finRange _), ?_⟩
  · intro a ha b hb r hr s hs
    obtain ⟨j, _, hm⟩ := List.mem_flatMap.mp ha
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    obtain ⟨lane, _, rfl⟩ := List.mem_map.mp hb
    exact Set.disjoint_left.mpr fun _ hp hq => by
      cast_linarith only [(placedTile_support_bounds F j i hr hp).1.2,
        (placedFanTile_support_bounds F lane hs hq).1.1, columnWall_before_fan F j]
  · intro a ha b hb r hr s hs
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with col | fan
    · obtain ⟨j, _, hm⟩ := List.mem_flatMap.mp col
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
      exact Set.disjoint_left.mpr fun _ hp hq => by
        have east := (variableComplement_bounds F v hs hq).1.1
        rw [variableRailPoint_column] at east
        cast_linarith only [(placedTile_support_bounds F j i hr hp).1.2, east,
          columnWall_before_fan F j]
    · obtain ⟨lane, _, rfl⟩ := List.mem_map.mp fan
      exact (variableComplement_disjoint_fanTile F v lane hs hr).symm

/-- Routes listed by distinct tile occurrences have disjoint continuous supports. -/
theorem placedPatches_routes_disjoint (F : Formula n) {i j : ℕ}
    (hi : i < (placedPatches F).length) (hj : j < (placedPatches F).length) (ne : i ≠ j)
    {r s : Route} (hr : r ∈ (placedPatches F)[i].drawing.routes)
    (hs : s ∈ (placedPatches F)[j].drawing.routes) : Disjoint (support r) (support s) := by
  have sep := List.pairwise_iff_getElem.mp (placedPatches_pairwise_routeSupportsDisjoint F)
  exact (lt_or_gt_of_ne ne).elim (fun lt => sep i j hi hj lt r hr s hs)
    (fun gt => (sep j i hj hi gt s hs r hr).symm)

private theorem patchTemplateGraph_incident {V : Type} (op : Patch V) :
    ∀ v ∈ (patchTemplateGraph op).vertices, ∃ e ∈ (patchTemplateGraph op).edges,
      v = e.1 ∨ v = e.2 := by
  cases op
  · exact ExclusiveOr.slabGraph_incident
  · exact Crossover.graph_incident

private theorem PlacedPatch.RouteSupportsDisjoint.newPositions {V : Type} {a b : PlacedPatch V}
    (h : a.RouteSupportsDisjoint b) : a.newPositions.Disjoint b.newPositions :=
  List.disjoint_left.mpr fun _ hp hq => by
    obtain ⟨r, hr, hpr⟩ := Graph.OrthogonalDrawing.exists_route_of_mem_positions a.planar
      (patchTemplateGraph_incident a.instruction) (List.mem_of_mem_drop hp)
    obtain ⟨s, hs, hps⟩ := Graph.OrthogonalDrawing.exists_route_of_mem_positions b.planar
      (patchTemplateGraph_incident b.instruction) (List.mem_of_mem_drop hq)
    exact Set.disjoint_left.mp (h r hr s hs) hpr hps

private theorem stationPositions_disjoint_patches (F : Formula n) :
    (stationPositions F).Disjoint ((placedPatches F).flatMap PlacedPatch.newPositions) := by
  refine List.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨tile, ht, hq⟩ := List.mem_flatMap.mp hq
  rcases List.mem_append.mp hp with clause | ports
  · have := clausePositions_west F clause
    have := ((placedPatch_fits F ht).1 p (List.mem_of_mem_drop hq)).1
    omega
  · have hcol : (∃ j : Fin (columns F), p.1 = 47 * (j.val : ℤ) + 46 ∧
        j.val < 2 * (3 * F.length) + 1) ∨ p.1 = (288 * F.length + 92 : ℕ) := by
      rcases List.mem_append.mp ports with relay | rail
      · obtain ⟨j, hj⟩ := relayPositions_column F relay
        exact Or.inl ⟨j, hj, (columns_eq F) ▸ j.isLt⟩
      · exact Or.inr (railPositions_column F rail)
    rcases placedPatches_cases F ht with ⟨k, i, rfl⟩ | ⟨lane, rfl⟩ | ⟨v, rfl⟩
    · have := (placedTile_point_bounds F k i).1 p (List.mem_of_mem_drop hq)
      have := columnPatch_newPositions_before_fan F k i hq
      rcases hcol with ⟨_, _, _⟩ | _ <;> omega
    · have := placedFanTile_newPositions_columns F lane hq
      rcases hcol with ⟨_, _, _⟩ | _ <;> omega
    · have := variableComplement_newPositions_east F v hq
      rcases hcol with ⟨_, _, _⟩ | _ <;> omega

/-- Distinct numbered vertices in the routed graph have distinct grid positions. -/
theorem gridVertexPositions_nodup (F : Formula n) : (gridVertexPositions F).Nodup :=
  List.nodup_append'.mpr ⟨stationPositions_nodup F,
    List.nodup_flatMap.mpr
      ⟨fun tile _ => tile.planar.positionsNodup.sublist (List.drop_sublist _ _),
        (placedPatches_pairwise_routeSupportsDisjoint F).imp fun h => h.newPositions⟩,
    stationPositions_disjoint_patches F⟩

/-- The listed vertex coordinates lie in a rectangle with linear side lengths in the
number of clauses and variables. The clause caps use five columns west of the relay array. -/
theorem gridVertexPositions_bounds (F : Formula n) {p : Point} (hp : p ∈ gridVertexPositions F) :
    -5 ≤ p.1 ∧ p.1 ≤ (288 * F.length + 100 : ℕ) ∧
      0 ≤ p.2 ∧ p.2 ≤ (60 * F.length + 40 * n + 36 : ℕ) := by
  simp only [gridVertexPositions, stationPositions, clausePositions, relayPositions, railPositions,
    List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with ((⟨c, _, hc⟩ | ⟨i, _, rfl | rfl⟩ | ⟨rank, hrank, rfl | rfl⟩) | ⟨tile, ht, hp⟩)
  · have := placedClause_position_bounds c.val hc
    omega
  · have := relayStationPoint_fits F i false
    omega
  · have := relayStationPoint_fits F i true
    omega
  · have := variableRailPoint_bounds F rank false (Nat.le_of_lt_succ (List.mem_range.mp hrank))
    omega
  · have := variableRailPoint_bounds F rank true (Nat.le_of_lt_succ (List.mem_range.mp hrank))
    omega
  · have := (placedPatch_fits F ht).1 p (List.mem_of_mem_drop hp)
    omega

-- With no clauses or variables, the two spare stations still have four host labels.
private example :
    (gridVertexPositions ([] : Formula 0))[3]? =
      some (variableRailPoint ([] : Formula 0) 1 true) := by
  simpa [relay_count] using gridVertexPositions_rail ([] : Formula 0) ⟨1, by decide⟩ true

end Cslib.Complexity.Plesnik.Layout
