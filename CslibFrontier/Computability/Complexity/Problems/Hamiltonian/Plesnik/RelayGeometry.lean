/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Translate
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.GadgetDrawing
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.Routed
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import CslibFrontier.Foundations.Data.List.Range
import CslibFrontier.Foundations.Geometry.Orthogonal.Separation
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.List.Flatten
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Grid placement of the Plesník relay column pieces

Pack one-lane XOR and two-lane crossing patches from bottom to top. Each lane has height 20.
Columns use width 45 with two units of clearance for the relay vertices.

## Main definitions

* `column` and `columnLane` locate each piece in the swap schedule and relay array.
* `placedTile` and `placedClause` draw the patches and the opened clause caps.
* `relayArm`, `relayBridge`, `relayTurn`, `clauseArm`, `clauseBridge` and `clauseTurn`
  connect their terminals.
* `ColumnArm` orients a clause or relay arm from the column wall to its outer endpoint.

## Main results

* `column_ports` identifies the lane orders at both sides of each column.
* `placedTile_planar` and `placedTile_fits` certify the placement and linear side lengths.
* The contact lemmas identify the permitted intersections of tile and connector supports.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open Orthogonal

variable {A : Type*} {n : ℕ}

/-- The first column reads literals in clause order, with three consecutive lanes per clause. -/
theorem orderAt_initial_lane (F : Formula n) (c : Fin F.length) (literal : Fin 3) :
    (orderAt F 0)[3 * c.val + literal.val]? = some (c, literal) := by
  let clauses := List.finRange F.length
  let block (j : Fin F.length) := (List.finRange 3).map fun k => (j, k)
  have hc : c.val < clauses.length := by simp [clauses]
  have hl : literal.val < (block clauses[c.val]).length := by simp [block]
  have hi : ((clauses.take c.val).flatMap block).length = 3 * c.val := by
    rw [List.length_flatMap]
    have h : (clauses.take c.val).length = c.val := by
      simp [List.length_take, Nat.min_eq_left hc.le]
    simp only [block, List.length_map, List.length_finRange, List.map_const', h]
    simp [Nat.mul_comm]
  change (clauses.flatMap block)[3 * c.val + literal.val]? = _
  rw [← hi, List.getElem?_eq_getElem (List.flatMap_prefix_add_lt clauses block hc hl),
    List.getElem_flatMap_prefix_add clauses block hc hl]
  simp only [clauses, block, List.getElem_map, List.getElem_finRange, Option.some.injEq]
  exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)

/-- The pieces of the installed relay column in bottom-to-top order. -/
@[expose] def column (F : Formula n) (j : Fin (columns F)) : List (ColumnPiece (Occurrence F)) :=
  columnPieces ((scheduleLayers F)[j.val]?.getD []) (orderAt F j.val)

/-- Reading the input and output ports of the installed pieces gives the two adjacent lane
orders. In particular, the output order agrees with the input order of the next column. -/
theorem column_ports (F : Formula n) (j : Fin (columns F)) :
    (column F j).flatMap ColumnPiece.before = orderAt F j.val ∧
      (column F j).flatMap ColumnPiece.after = orderAt F (j.val + 1) := by
  have hj : j.val < (scheduleLayers F).length := j.isLt
  have hget : (scheduleLayers F)[j.val]?.getD [] = (scheduleLayers F)[j.val] := by
    simp only [List.getElem?_eq_getElem hj, Option.getD_some]
  have hs := (layer_valid (grouped_perm F).symm (List.getElem_mem hj)).2
  refine ⟨columnPieces_before _ _, ?_⟩
  rw [column, hget, columnPieces_after _ _ hs]
  simp only [orderAt, List.take_succ_eq_append_getElem hj, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil, route_append]

/-- The lane index at which piece `i` starts. The prefix counts one lane for a straight
piece and two for a crossing. -/
@[expose] def columnLane (F : Formula n) (j : Fin (columns F)) (i : ℕ) : ℕ :=
  (((column F j).take i).flatMap ColumnPiece.before).length

/-- The entire piece occupies the half-open interval from `columnLane F j i` to the next
piece's starting lane. -/
theorem columnLane_succ (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) :
    columnLane F j (i.val + 1) = columnLane F j i.val + ((column F j)[i.val].before).length := by
  rw [columnLane, List.take_succ_eq_append_getElem i.isLt]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.length_append, columnLane]

/-- Ordered pieces occupy disjoint lane intervals. -/
theorem columnLane_separate (F : Formula n) (j : Fin (columns F))
    (i k : Fin (column F j).length) (h : i < k) :
    columnLane F j i.val + ((column F j)[i.val].before).length ≤ columnLane F j k.val := by
  rw [← columnLane_succ]
  exact ((List.take_prefix_take_left (Nat.succ_le_of_lt h)).sublist.flatMap _).length_le

/-- Every piece finishes within the fixed number of literal lanes. -/
theorem columnLane_end_le (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) :
    columnLane F j i.val + ((column F j)[i.val].before).length ≤ 3 * F.length := by
  rw [← columnLane_succ, ← orderAt_length F j.val, ← (column_ports F j).1]
  exact ((List.take_prefix _ _).sublist.flatMap _).length_le

/-- Each tile lane has an absolute index in the column's lane order. -/
theorem columnLane_lt (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) (lane : Fin ((column F j)[i.val].before).length) :
    columnLane F j i.val + lane.val < 3 * F.length :=
  (Nat.add_lt_add_left lane.isLt _).trans_le (columnLane_end_le F j i)

/-- Every absolute lane belongs to a piece at its actual local offset. -/
theorem columnLane_exists (F : Formula n) (j : Fin (columns F)) (k : Fin (3 * F.length)) :
    ∃ (i : Fin (column F j).length) (lane : Fin ((column F j)[i.val].before).length),
      columnLane F j i.val + lane.val = k.val := by
  have hk : k.val < ((column F j).flatMap ColumnPiece.before).length := by
    rw [(column_ports F j).1, orderAt_length]
    exact k.isLt
  obtain ⟨i, hi, lane, hlane, known⟩ :=
    List.exists_flatMap_prefix_add (column F j) ColumnPiece.before hk
  exact ⟨⟨i, hi⟩, ⟨lane, hlane⟩, known.symm⟩

/-- A clause literal's lane lies in a tile of the first column at its clause offset. -/
theorem clauseLane_exists (F : Formula n) (c : Fin F.length) (literal : Fin 3) :
    ∃ (j : Fin (columns F)) (i : Fin (column F j).length)
      (lane : Fin ((column F j)[i.val].before).length),
      j.val = 0 ∧ columnLane F j i.val + lane.val = 3 * c.val + literal.val := by
  let j : Fin (columns F) := ⟨0, by rw [columns_eq]; omega⟩
  have hc := c.isLt
  have hl := literal.isLt
  obtain ⟨i, lane, align⟩ := columnLane_exists F j ⟨3 * c.val + literal.val, by omega⟩
  exact ⟨j, i, lane, rfl, align⟩

/-- A column piece has the same number of input and output lanes. -/
theorem ColumnPiece.after_length (p : ColumnPiece A) : p.after.length = p.before.length := by
  cases p <;> rfl

/-- The absolute lane index of a tile port selects the same occurrence in the layer order. -/
theorem column_ports_at (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) (lane : Fin ((column F j)[i.val].before).length) :
    let k := columnLane F j i.val + lane.val
    (orderAt F j.val)[k]? = ((column F j)[i.val].before)[lane.val]? ∧
      (orderAt F (j.val + 1))[k]? = ((column F j)[i.val].after)[lane.val]? := by
  let ps := column F j
  have offsets (xs : List (ColumnPiece (Occurrence F))) :
      (xs.flatMap ColumnPiece.after).length = (xs.flatMap ColumnPiece.before).length := by
    simp only [List.length_flatMap, ColumnPiece.after_length]
  have port (f : ColumnPiece (Occurrence F) → List (Occurrence F))
      (hoffset : ((ps.take i.val).flatMap f).length = columnLane F j i.val)
      (hfit : lane.val < (f ps[i.val]).length) :
      (ps.flatMap f)[columnLane F j i.val + lane.val]? = (f ps[i.val])[lane.val]? := by
    rw [← hoffset, List.getElem?_eq_getElem (List.flatMap_prefix_add_lt ps f i.isLt hfit),
      List.getElem?_eq_getElem hfit, List.getElem_flatMap_prefix_add]
  exact ⟨(column_ports F j).1 ▸ port ColumnPiece.before rfl lane.isLt,
    (column_ports F j).2 ▸ port ColumnPiece.after (offsets _)
      (by simpa only [ColumnPiece.after_length] using lane.isLt)⟩

/-- The local tile drawing for one piece, including its boundary terminals. -/
@[expose] def ColumnPiece.tile (down : Bool) : ColumnPiece A → Graph.OrthogonalDrawing
  | .straight _ => ExclusiveOr.slabDrawing down
  | .crossing _ _ => Crossover.drawing down

/-- The numbered graph of the patch occupying one or two relay lanes. -/
@[expose] def ColumnPiece.tileGraph : ColumnPiece A → Graph
  | .straight _ => ExclusiveOr.slabGraph
  | .crossing _ _ => Crossover.graph

/-- A tile is a planar drawing of the numbered graph of its patch. -/
theorem ColumnPiece.tile_planar (down : Bool) (p : ColumnPiece A) :
    Graph.IsPlanarOrthogonalDrawing p.tileGraph (p.tile down) := by
  cases p
  · exact (ExclusiveOr.slabDrawing_planar down).1
  · exact (Crossover.drawing_planar down).1

/-- A piece fits in its lanes, with one unit of clearance at the top. -/
theorem ColumnPiece.tile_fits (down : Bool) (p : ColumnPiece A) :
    Graph.drawingFits (p.tile down) 45 (20 * p.before.length - 1) := by
  cases p
  · exact (ExclusiveOr.slabDrawing_planar down).2
  · exact (Crossover.drawing_planar down).2

private theorem tile_wall_contacts (tile : ColumnPiece A) (down : Bool)
    {r : Route} (hr : r ∈ (tile.tile down).routes) {x : ℤ} (hx : x = 0 ∨ x = 45)
    {p : ℝ × ℝ} (hp : p ∈ support r)
    (hw : p ∈ Orthogonal.segment (x, 0) (x, (20 * tile.before.length - 1 : ℕ))) :
    ∃ (lane : Fin tile.before.length) (upper : Bool),
      p.2 = (20 * lane.val + (if upper then 11 else 8) : ℕ) := by
  cases tile with
  | straight a =>
    obtain ⟨q, hq, rfl⟩ := ExclusiveOr.slabDrawing_vertical_contacts down hr hx hp hw
    rw [ExclusiveOr.slabDrawing_terminals] at hq
    cases down <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    all_goals
      rcases hq with rfl | rfl | rfl | rfl
      all_goals first
        | exact ⟨⟨0, by simp [ColumnPiece.before]⟩, false, rfl⟩
        | exact ⟨⟨0, by simp [ColumnPiece.before]⟩, true, rfl⟩
  | crossing a b =>
    obtain ⟨q, hq, rfl⟩ := Crossover.drawing_vertical_contacts down hr hx hp hw
    rw [Crossover.drawing_terminals] at hq
    cases down <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    all_goals
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact ⟨⟨0, by simp [ColumnPiece.before]⟩, false, rfl⟩
        | exact ⟨⟨0, by simp [ColumnPiece.before]⟩, true, rfl⟩
        | exact ⟨⟨1, by simp [ColumnPiece.before]⟩, false, rfl⟩
        | exact ⟨⟨1, by simp [ColumnPiece.before]⟩, true, rfl⟩

/-- The lower-left corner of a tile in the relay array. -/
@[expose] def pieceOrigin (F : Formula n) (j : Fin (columns F)) (i : ℕ) : Point :=
  ((47 * j.val : ℕ), (20 * columnLane F j i : ℕ))

/-- The positions and routes of a relay tile placed in the routing grid. -/
@[expose] def placedTile (F : Formula n) (j : Fin (columns F)) (i : Fin (column F j).length) :
    Graph.OrthogonalDrawing :=
  let d := (column F j)[i.val].tile (j.val % 2 == 0)
  let o := pieceOrigin F j i.val
  d.translate o

/-- Placing the tile in the grid preserves its planar embedding. -/
theorem placedTile_planar (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) :
    Graph.IsPlanarOrthogonalDrawing ((column F j)[i.val].tileGraph) (placedTile F j i) :=
  ((column F j)[i.val].tile_planar (j.val % 2 == 0)).translate (pieceOrigin F j i.val)

/-- The listed vertices and route points occupy the placed tile's column and lane band. -/
theorem placedTile_point_bounds (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) :
    let d := placedTile F j i
    let x := 47 * j.val
    let y := 20 * columnLane F j i.val
    let top := 20 * columnLane F j (i.val + 1) - 1
    let within := fun (p : Point) =>
      (x : ℤ) ≤ p.1 ∧ p.1 ≤ (x : ℤ) + 45 ∧ (y : ℤ) ≤ p.2 ∧ p.2 ≤ (top : ℤ)
    (∀ p ∈ d.positions, within p) ∧ ∀ r ∈ d.routes, ∀ p ∈ r, within p := by
  let tile := (column F j)[i.val]
  have ht := tile.tile_fits (j.val % 2 == 0)
  have hs := tile.before_length_pos
  have htop : ((20 * columnLane F j (i.val + 1) - 1 : ℕ) : ℤ) =
      (20 * columnLane F j i.val : ℕ) + (20 * tile.before.length - 1 : ℕ) := by
    rw [columnLane_succ]
    change ((20 * (columnLane F j i.val + tile.before.length) - 1 : ℕ) : ℤ) = _
    omega
  have shift {p : Point} (hp : 0 ≤ p.1 ∧ p.1 ≤ 45 ∧
      0 ≤ p.2 ∧ p.2 ≤ ((20 * tile.before.length - 1 : ℕ) : ℤ)) :
      ((47 * j.val : ℕ) : ℤ) ≤ (p + pieceOrigin F j i.val).1 ∧
        (p + pieceOrigin F j i.val).1 ≤ ((47 * j.val : ℕ) : ℤ) + 45 ∧
        ((20 * columnLane F j i.val : ℕ) : ℤ) ≤ (p + pieceOrigin F j i.val).2 ∧
        (p + pieceOrigin F j i.val).2 ≤ ((20 * columnLane F j (i.val + 1) - 1 : ℕ) : ℤ) := by
    simp only [pieceOrigin, Prod.fst_add, Prod.snd_add, htop]
    omega
  dsimp only [placedTile, Graph.OrthogonalDrawing.translate]
  constructor
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact shift (ht.1 q hq)
  · intro s hs p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact shift (ht.2 r hr q hq)

/-- All placed relay tiles fit in a rectangle of width `47 (6m+1)` and height `60m`,
where `m` counts the clauses. -/
theorem placedTile_fits (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) :
    Graph.drawingFits (placedTile F j i) (47 * (6 * F.length + 1)) (60 * F.length) := by
  have hj : j.val < 2 * (3 * F.length) + 1 := by
    simpa only [columns_eq] using j.isLt
  have hi := columnLane_end_le F j i
  rw [← columnLane_succ] at hi
  have fit {p : Point} (hp : ((47 * j.val : ℕ) : ℤ) ≤ p.1 ∧
      p.1 ≤ ((47 * j.val : ℕ) : ℤ) + 45 ∧
      ((20 * columnLane F j i.val : ℕ) : ℤ) ≤ p.2 ∧
      p.2 ≤ ((20 * columnLane F j (i.val + 1) - 1 : ℕ) : ℤ)) :
      0 ≤ p.1 ∧ p.1 ≤ ((47 * (6 * F.length + 1) : ℕ) : ℤ) ∧
      0 ≤ p.2 ∧ p.2 ≤ ((60 * F.length : ℕ) : ℤ) := by omega
  exact ⟨fun p hp => fit ((placedTile_point_bounds F j i).1 p hp),
    fun r hr p hp => fit ((placedTile_point_bounds F j i).2 r hr p hp)⟩

/-- The support of a placed tile lies in its column and its allocated lane interval. -/
theorem placedTile_support_bounds (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) {r : Route} (hr : r ∈ (placedTile F j i).routes) :
    support r ⊆ Set.Icc (47 * j.val : ℝ) (47 * j.val + 45 : ℝ) ×ˢ
      Set.Icc (20 * columnLane F j i.val : ℝ) ((20 * columnLane F j (i.val + 1) - 1 : ℕ) : ℝ) := by
  apply support_subset_rectangle
  intro p hp
  obtain ⟨hx, hx', hy, hy'⟩ := (placedTile_point_bounds F j i).2 r hr p hp
  simp only [Set.mem_prod, Set.mem_Icc, realPoint]
  exact ⟨⟨by exact_mod_cast hx, by exact_mod_cast hx'⟩,
    ⟨by exact_mod_cast hy, by exact_mod_cast hy'⟩⟩

/-- Ordinate of either terminal of a lane, indexed by its lower or upper port. -/
@[expose] def laneHeight (lane : ℕ) (upper : Bool) : ℕ := 20 * lane + if upper then 11 else 8

/-- A port in the given range of lanes lies below the top of that range. -/
theorem laneHeight_lt_of_lt {lane lanes : ℕ} (h : lane < lanes) (upper : Bool) :
    laneHeight lane upper < 20 * lanes := by
  cases upper <;> simp [laneHeight] <;> omega

private theorem drawingPosition_prefix {G : Graph} {d : Graph.OrthogonalDrawing}
    {count width label : ℕ} {ports : List Point} (vertices : G.vertices = List.range count)
    (positions : d.positions.take width = ports) (inside : label < width) (valid : label < count) :
    G.drawingPosition d label = ports.getD label (0, 0) := by
  rw [Graph.drawingPosition, vertices, List.idxOf_range_of_lt valid]
  have h := congrArg (fun ps : List Point => ps.getD label (0, 0)) positions
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_take, inside, ite_true] using h

/-- On each side of a tile, the boundary source and target for the given lane
belong to that lane's slot. The heights follow the column's traversal direction
and the side, including when the coupling for the upper lane was swapped. -/
theorem ColumnPiece.tile_port {A V : Type} (piece : ColumnPiece A) (join : A → SlotGraph.Coupling V)
    (down east exit : Bool) (lane : Fin piece.before.length) :
    let op := pieceOp down join piece
    let out := piece.after[lane.val]'(by rw [piece.after_length]; exact lane.isLt)
    let tag := if east then (join out).2 else (join piece.before[lane.val]).1
    ∃ port : Fin op.portCount, op.port port = tag ∧
      piece.tileGraph.drawingPosition (piece.tile down) (2 * port.val + exit.toNat) =
        (if east then 45 else 0, (laneHeight lane.val (down == (east != exit)) : ℤ)) := by
  cases piece with
  | straight a =>
    change Fin 1 at lane
    have h : lane = 0 := Subsingleton.elim _ _
    subst lane
    cases down <;> cases east <;> cases exit
    all_goals
      first
      | refine ⟨⟨0, show 0 < 2 by decide⟩, rfl, ?_⟩
      | refine ⟨⟨1, show 1 < 2 by decide⟩, rfl, ?_⟩
      change ExclusiveOr.slabGraph.drawingPosition (ExclusiveOr.slabDrawing _) _ = _
      rw [drawingPosition_prefix ExclusiveOr.slabGraph_vertices
        (ExclusiveOr.slabDrawing_terminals _)] <;> first | rfl | simp [Bool.toNat]
  | crossing a b =>
    change Fin 2 at lane
    have h : lane = 0 ∨ lane = 1 := by
      refine Fin.cases (Or.inl rfl) ?_ lane
      intro k
      exact Or.inr (congrArg Fin.succ (Subsingleton.elim k 0))
    rcases h with rfl | rfl <;> cases down <;> cases east <;> cases exit
    all_goals
      first
      | refine ⟨⟨0, show 0 < 4 by decide⟩, rfl, ?_⟩
      | refine ⟨⟨1, show 1 < 4 by decide⟩, rfl, ?_⟩
      | refine ⟨⟨2, show 2 < 4 by decide⟩, rfl, ?_⟩
      | refine ⟨⟨3, show 3 < 4 by decide⟩, rfl, ?_⟩
      change Crossover.graph.drawingPosition (Crossover.drawing _) _ = _
      rw [drawingPosition_prefix Crossover.graph_vertices
        (Crossover.drawing_terminals _)] <;> first | rfl | simp [Bool.toNat]

-- In a downward crossing, the lower east target serves the upper input lane.
private example :
    let piece := ColumnPiece.crossing false true
    let wire (key : Bool) : SlotGraph.Coupling Bool := ((key, false), (key, true))
    let op := pieceOp true wire piece
    ∃ port : Fin op.portCount, op.port port = (true, true) ∧
      piece.tileGraph.drawingPosition (piece.tile true) (2 * port.val + 1) = (45, 8) :=
  (ColumnPiece.crossing false true).tile_port (fun key => ((key, false), (key, true)))
    true true true (0 : Fin 2)

/-- On a vertical side, a placed tile's routes meet only the port heights of its occupied lanes. -/
theorem placedTile_side_contact (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) {r : Route} (hr : r ∈ (placedTile F j i).routes)
    {p : ℝ × ℝ} (hp : p ∈ support r)
    (hx : p.1 = 47 * j.val ∨ p.1 = 47 * j.val + 45) :
    ∃ (lane : Fin ((column F j)[i.val].before).length) (upper : Bool),
      p.2 = (laneHeight (columnLane F j i.val + lane.val) upper : ℝ) := by
  simp only [placedTile, Graph.OrthogonalDrawing.translate] at hr
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
  obtain ⟨q, hq, rfl⟩ := support_translate (pieceOrigin F j i.val) r₀ ▸ hp
  let tile := (column F j)[i.val]
  let down := j.val % 2 == 0
  have hb : ∀ z ∈ r₀,
      realPoint z ∈ Set.Icc (0 : ℝ) 45 ×ˢ
        Set.Icc (0 : ℝ) ((20 * tile.before.length - 1 : ℕ) : ℝ) := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := (tile.tile_fits down).2 r₀ hr₀ z hz
    simp only [Set.mem_prod, Set.mem_Icc, realPoint]
    exact ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
      ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩⟩
  obtain ⟨_, ⟨hy, hy'⟩⟩ := support_subset_rectangle hb hq
  have hx0 : (realPoint (pieceOrigin F j i.val)).1 = (47 : ℝ) * j.val := by
    change (((47 * j.val : ℕ) : ℤ) : ℝ) = _
    simp
  simp only [Prod.fst_add, hx0] at hx
  obtain ⟨x, hx', hqx⟩ : ∃ x : ℤ, (x = 0 ∨ x = 45) ∧ q.1 = x := by
    rcases hx with hx | hx
    · exact ⟨0, Or.inl rfl, by norm_num only [Int.cast_zero]; linarith⟩
    · exact ⟨45, Or.inr rfl, by norm_num only [Int.cast_ofNat]; linarith⟩
  have hw : q ∈ Orthogonal.segment (x, 0) (x, (20 * tile.before.length - 1 : ℕ)) := by
    unfold Orthogonal.segment
    rw [show realPoint (x, 0) = ((x : ℝ), 0) by simp [realPoint],
      show realPoint (x, ((20 * tile.before.length - 1 : ℕ) : ℤ)) =
        ((x : ℝ), ((20 * tile.before.length - 1 : ℕ) : ℝ)) by simp [realPoint]]
    have hle : (0 : ℝ) ≤ ((20 * tile.before.length - 1 : ℕ) : ℝ) := by positivity
    exact mem_vertical.mpr ⟨hqx, by simpa only [min_eq_left hle] using hy,
      by simpa only [max_eq_right hle] using hy'⟩
  obtain ⟨lane, upper, heq⟩ := tile_wall_contacts tile down hr₀ hx' hq hw
  refine ⟨lane, upper, ?_⟩
  simp only [laneHeight, Prod.snd_add, heq, realPoint, pieceOrigin, Int.cast_mul,
    Int.cast_ofNat, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.mul_add]
  ring

/-- Route supports in distinct columns are disjoint. -/
theorem placedTile_disjoint_of_column_lt (F : Formula n) {j k : Fin (columns F)}
    (h : j < k) (i : Fin (column F j).length) (l : Fin (column F k).length)
    {r s : Route} (hr : r ∈ (placedTile F j i).routes) (hs : s ∈ (placedTile F k l).routes) :
    Disjoint (support r) (support s) := by
  refine Set.disjoint_left.mpr fun p hpr hps => ?_
  have hj := (placedTile_support_bounds F j i hr hpr).1.2
  have hk := (placedTile_support_bounds F k l hs hps).1.1
  cast_linarith [show j.val < k.val from h]

/-- The top of a column piece lies strictly below the bottom of any later piece. -/
theorem columnPiece_height_separated (F : Formula n) (j : Fin (columns F))
    {i k : Fin (column F j).length} (h : i < k) :
    20 * columnLane F j (i.val + 1) - 1 < 20 * columnLane F j k.val := by
  have sep := columnLane_separate F j i k h
  have pos := ((column F j)[i.val]).before_length_pos
  rw [columnLane_succ]
  omega

/-- Route supports in distinct pieces of a column are disjoint. -/
theorem placedTile_disjoint_of_lane_lt (F : Formula n) (j : Fin (columns F))
    {i k : Fin (column F j).length} (h : i < k)
    {r s : Route} (hr : r ∈ (placedTile F j i).routes) (hs : s ∈ (placedTile F j k).routes) :
    Disjoint (support r) (support s) := by
  refine Set.disjoint_left.mpr fun p hpr hps => ?_
  have hi := (placedTile_support_bounds F j i hr hpr).2.2
  have hk := (placedTile_support_bounds F j k hs hps).2.1
  have hlt' : ((20 * columnLane F j (i.val + 1) - 1 : ℕ) : ℝ) <
      (20 * columnLane F j k.val : ℝ) := by
    exact_mod_cast (columnPiece_height_separated F j h)
  exact (not_lt_of_ge (hk.trans hi)) hlt'

/-- A relay vertex in the gap immediately to the right of column `j`. The Boolean chooses
the upper vertex of the pair. -/
@[expose] def relayPoint (j lane : ℕ) (upper : Bool) : Point :=
  (47 * (j : ℤ) + 46, laneHeight lane upper)

/-- The point on the adjacent tile boundary at the relay's height. -/
@[expose] def relayWall (j lane : ℕ) (upper east : Bool) : Point :=
  (47 * (j : ℤ) + if east then 47 else 45, laneHeight lane upper)

/-- Extend a horizontal tile route from its wall to the relay vertex. The two extensions
at a relay enter the gap from opposite sides. -/
@[expose] def relayArm (j lane : ℕ) (upper east : Bool) : Route :=
  [relayWall j lane upper east, relayPoint j lane upper]

/-- An arm is a simple horizontal route from a wall port to its relay vertex. -/
theorem relayArm_valid (j lane : ℕ) (upper east : Bool) :
    IsOrthogonal (relayArm j lane upper east) ∧ IsSimple (relayArm j lane upper east) := by
  apply pair_valid
  cases east <;> simp [AxisAligned, relayWall, relayPoint]

/-- A relay arm stays in its half of the gap and at its lane's port height. -/
theorem relayArm_bounds {j lane : ℕ} {upper east : Bool} {p : ℝ × ℝ}
    (hp : p ∈ support (relayArm j lane upper east)) :
    (47 * j + if east then 46 else 45 : ℝ) ≤ p.1 ∧
      p.1 ≤ (47 * j + if east then 47 else 46 : ℝ) ∧
      p.2 = (laneHeight lane upper : ℝ) := by
  rw [relayArm, support_pair, Orthogonal.segment] at hp
  cases east
  all_goals
    simp only [relayWall, relayPoint, realPoint, Bool.false_eq_true, ite_false, ite_true,
      Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] at hp
    obtain ⟨hy, hmin, hmax⟩ := mem_horizontal.mp hp
    simp only [Bool.false_eq_true, ite_false, ite_true]
    constructor
    · exact (le_min_iff.mpr ⟨by linarith, by linarith⟩).trans hmin
    · refine ⟨?_, hy⟩
      exact hmax.trans (max_le_iff.mpr ⟨by linarith, by linarith⟩)

private theorem relayArm_gap {j k lane : ℕ} {upper east : Bool} {p : ℝ × ℝ}
    (hp : p ∈ support (relayArm k lane upper east)) (hx : p.1 = 47 * (j : ℝ) + 46) :
    j = k := by
  obtain ⟨hl, hr, _⟩ := relayArm_bounds hp
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · cases east <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hl <;> cast_linarith
  · cases east <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hr <;> cast_linarith

/-- A port height determines its lane and whether it is the upper port. -/
theorem laneHeight_inj {a b : ℕ} {u v : Bool}
    (h : laneHeight a u = laneHeight b v) : a = b ∧ u = v := by
  cases u <;> cases v <;> simp [laneHeight] at h ⊢ <;> omega

/-- A relay arm can meet only the adjacent column and the tile occupying its lane. Its
entire intersection with any such route is confined to the corresponding terminal point. -/
theorem relayArm_tile_contact (F : Formula n) (j lane : ℕ) (upper east : Bool)
    (k : Fin (columns F)) (i : Fin (column F k).length)
    {r : Route} (hr : r ∈ (placedTile F k i).routes) {p : ℝ × ℝ}
    (ht : p ∈ support r) (ha : p ∈ support (relayArm j lane upper east)) :
    k.val = j + (if east then 1 else 0) ∧
      (∃ l : Fin ((column F k)[i.val].before).length, columnLane F k i.val + l.val = lane) ∧
      p = realPoint (relayWall j lane upper east) := by
  obtain ⟨⟨hkl, hkr⟩, _⟩ := placedTile_support_bounds F k i hr ht
  obtain ⟨hal, har, hay⟩ := relayArm_bounds ha
  have hk : k.val = j + (if east then 1 else 0) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h <;> cases east <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at h hal har <;>
      cast_linarith
  have hk' : (k.val : ℝ) = (j : ℝ) + ((if east then 1 else 0 : ℕ) : ℝ) := by
    exact_mod_cast hk
  have hx : p.1 = (47 * j + if east then 47 else 45 : ℝ) := by
    cases east <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.cast_zero,
      Nat.cast_one, add_zero] at hal har hk' ⊢ <;> linarith
  have hside : p.1 = 47 * k.val ∨ p.1 = 47 * k.val + 45 := by
    cases east
    · right
      simp only [Bool.false_eq_true, ite_false, Nat.cast_zero, add_zero] at hx hk'
      linarith
    · left
      simp only [ite_true, Nat.cast_one] at hx hk'
      linarith
  obtain ⟨l, v, hv⟩ := placedTile_side_contact F k i hr ht hside
  have he : laneHeight (columnLane F k i.val + l.val) v = laneHeight lane upper := by
    exact_mod_cast hv.symm.trans hay
  refine ⟨hk, ⟨l, (laneHeight_inj he).1⟩, Prod.ext ?_ hay⟩
  cases east <;> simpa [relayWall, realPoint] using hx

/-- Horizontal arms meet only when attached to the same relay vertex. Opposite arms
at that vertex intersect only at the vertex itself. -/
theorem relayArm_arm_contact {j k lane l : ℕ} {upper v east e : Bool} {p : ℝ × ℝ}
    (hp : p ∈ support (relayArm j lane upper east))
    (hq : p ∈ support (relayArm k l v e)) :
    j = k ∧ lane = l ∧ upper = v ∧ (east = e ∨ p = realPoint (relayPoint j lane upper)) := by
  obtain ⟨hl, hr, hy⟩ := relayArm_bounds hp
  obtain ⟨hl', hr', hy'⟩ := relayArm_bounds hq
  have hj : j = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h' : (j : ℝ) + 1 ≤ k := by exact_mod_cast (Nat.succ_le_of_lt h)
      cases east <;> cases e <;>
        simp only [Bool.false_eq_true, ite_false, ite_true] at hr hl' <;> linarith
    · have h' : (k : ℝ) + 1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt h)
      cases east <;> cases e <;>
        simp only [Bool.false_eq_true, ite_false, ite_true] at hl hr' <;> linarith
  subst k
  have he : laneHeight lane upper = laneHeight l v := by exact_mod_cast hy.symm.trans hy'
  obtain ⟨rfl, rfl⟩ := laneHeight_inj he
  refine ⟨rfl, rfl, rfl, ?_⟩
  by_cases h : east = e
  · exact Or.inl h
  · refine Or.inr (Prod.ext ?_ hy)
    simp only [relayPoint, realPoint, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
    cases east <;> cases e <;> simp_all <;> linarith

/-- The host-cycle connector between consecutive relay lanes. A downward pass traverses
this route in reverse. -/
@[expose] def relayBridge (j lane : ℕ) : Route :=
  [relayPoint j lane true, relayPoint j (lane + 1) false]

/-- A bridge is a simple vertical route between consecutive lanes in a relay gap. -/
theorem relayBridge_valid (j lane : ℕ) :
    IsOrthogonal (relayBridge j lane) ∧ IsSimple (relayBridge j lane) := by
  apply pair_valid
  simp [AxisAligned, relayPoint, laneHeight]
  omega

/-- A relay bridge stays in its gap and between its two ports. -/
theorem relayBridge_bounds {j lane : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ support (relayBridge j lane)) :
    p.1 = 47 * (j : ℝ) + 46 ∧
      (laneHeight lane true : ℝ) ≤ p.2 ∧ p.2 ≤ (laneHeight (lane + 1) false : ℝ) := by
  rw [relayBridge, support_pair, Orthogonal.segment] at hp
  simp only [relayPoint, realPoint, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast] at hp
  obtain ⟨hx, hl, hr⟩ := mem_vertical.mp hp
  have h : (laneHeight lane true : ℝ) ≤ (laneHeight (lane + 1) false : ℝ) := by
    exact_mod_cast (show laneHeight lane true ≤ laneHeight (lane + 1) false by
      simp [laneHeight]; omega)
  exact ⟨hx, by simpa only [min_eq_left h] using hl, by simpa only [max_eq_right h] using hr⟩

/-- Host-cycle connectors between neighboring lanes lie strictly between the routed columns. -/
theorem relayBridge_disjoint_tile (F : Formula n) (j lane : ℕ) (k : Fin (columns F))
    (i : Fin (column F k).length) {r : Route} (hr : r ∈ (placedTile F k i).routes) :
    Disjoint (support (relayBridge j lane)) (support r) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨hx, _⟩ := relayBridge_bounds hp
  obtain ⟨⟨hl, hr⟩, _⟩ := placedTile_support_bounds F k i hr hq
  rcases le_or_gt k.val j with h | h
  · cast_linarith
  · cast_linarith

/-- Distinct host-cycle connectors have disjoint supports. -/
theorem relayBridge_bridge_contact {j k lane l : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ support (relayBridge j lane)) (hq : p ∈ support (relayBridge k l)) :
    j = k ∧ lane = l := by
  obtain ⟨hx, hl, hr⟩ := relayBridge_bounds hp
  obtain ⟨hx', hl', hr'⟩ := relayBridge_bounds hq
  have hx' : (j : ℝ) = k := by linarith
  refine ⟨by exact_mod_cast hx', ?_⟩
  have h₁ : laneHeight lane true ≤ laneHeight (l + 1) false := by exact_mod_cast hl.trans hr'
  have h₂ : laneHeight l true ≤ laneHeight (lane + 1) false := by exact_mod_cast hl'.trans hr
  simp [laneHeight] at h₁ h₂
  omega

/-- A vertical connector touches a horizontal arm only at a shared relay endpoint. -/
theorem relayBridge_arm_contact {j lane k l : ℕ} {upper east : Bool} {p : ℝ × ℝ}
    (hp : p ∈ support (relayBridge j lane)) (hq : p ∈ support (relayArm k l upper east)) :
    j = k ∧ ((l = lane ∧ upper = true) ∨ (l = lane + 1 ∧ upper = false)) ∧
      p = realPoint (relayPoint k l upper) := by
  obtain ⟨hx, hbelow, habove⟩ := relayBridge_bounds hp
  obtain ⟨_, _, hy⟩ := relayArm_bounds hq
  have heq := relayArm_gap hq hx
  subst k
  rw [hy] at hbelow habove
  have hbelow' : laneHeight lane true ≤ laneHeight l upper := by exact_mod_cast hbelow
  have habove' : laneHeight l upper ≤ laneHeight (lane + 1) false := by exact_mod_cast habove
  refine ⟨rfl, ?_, Prod.ext ?_ hy⟩
  · cases upper <;> simp [laneHeight] at hbelow' habove' ⊢ <;> omega
  · simpa [relayPoint, realPoint] using hx

private def turnHeight (lanes : ℕ) (down : Bool) : ℤ :=
  if down then -1 else 20 * (lanes : ℤ)

private def turnLane (lanes : ℕ) (down : Bool) : ℕ :=
  if down then 0 else lanes - 1

/-- The host cycle turns below the relay tiles after a downward column, and above them
after an upward column. The legs stay in the two neighboring gaps. -/
def relayTurn (j lanes : ℕ) (down : Bool) : Route :=
  let a := relayPoint j (turnLane lanes down) !down
  let b := relayPoint (j + 1) (turnLane lanes down) !down
  let y := turnHeight lanes down
  [a, (a.1, y), (b.1, y), b]

/-- The turn leaves the extreme port of one relay gap and enters the corresponding port of
the next gap. A downward column uses the lowest port and an upward column the highest. -/
theorem relayTurn_endpoints (j lanes : ℕ) (down : Bool) :
    let lane := if down then 0 else lanes - 1
    (relayTurn j lanes down).head? = some (relayPoint j lane !down) ∧
      (relayTurn j lanes down).getLast? = some (relayPoint (j + 1) lane !down) := by
  simp [relayTurn, turnLane]

/-- The route connecting neighboring relay gaps is simple and orthogonal. -/
theorem relayTurn_valid (j lanes : ℕ) (down : Bool) :
    IsOrthogonal (relayTurn j lanes down) ∧ IsSimple (relayTurn j lanes down) := by
  apply threeSides_valid
  · change 47 * (j : ℤ) + 46 < 47 * ((j + 1 : ℕ) : ℤ) + 46
    omega
  · cases down
    · simp [turnLane, turnHeight, laneHeight]
      omega
    · simp [turnLane, turnHeight, laneHeight]

private theorem turnTop_laneHeight {lanes : ℕ} (hlen : 0 < lanes) :
    (laneHeight (lanes - 1) true : ℝ) = 20 * (lanes : ℝ) - 9 := by
  simp only [laneHeight, ite_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hlen)), Nat.cast_one]
  ring

/-- A turn sits between the centers of two adjacent gaps. Its horizontal segment lies
outside the row of tiles, below the lowest lane or above the highest lane. -/
theorem relayTurn_bounds {j lanes : ℕ} {down : Bool} (hlen : 0 < lanes)
    {p : ℝ × ℝ} (hp : p ∈ support (relayTurn j lanes down)) :
    (47 * (j : ℝ) + 46 ≤ p.1 ∧ p.1 ≤ 47 * (j : ℝ) + 93) ∧
      (if down then -1 ≤ p.2 ∧ p.2 ≤ 8 else
        20 * (lanes : ℝ) - 9 ≤ p.2 ∧ p.2 ≤ 20 * (lanes : ℝ)) := by
  have inside (q : Point) (hq : q ∈ relayTurn j lanes down) :
      realPoint q ∈ Set.Icc (47 * (j : ℝ) + 46) (47 * (j : ℝ) + 93) ×ˢ
        Set.Icc (if down then -1 else 20 * (lanes : ℝ) - 9)
          (if down then 8 else 20 * (lanes : ℝ)) := by
    simp only [relayTurn, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> cases down <;>
      simp only [turnLane, turnHeight, relayPoint, realPoint, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, Int.cast_neg, Int.cast_one, Nat.cast_add,
        Nat.cast_one, Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true,
        turnTop_laneHeight hlen, Set.mem_prod, Set.mem_Icc] <;>
      norm_num [laneHeight] <;> linarith
  obtain ⟨hx, hy⟩ := support_subset_rectangle inside hp
  exact ⟨hx, by cases down <;> exact hy⟩

/-- All listed turn points stay between the two relay gaps and within the turn's height range. -/
theorem relayTurn_point_bounds {j lanes : ℕ} {down : Bool} (hlen : 0 < lanes)
    {p : Point} (hp : p ∈ relayTurn j lanes down) :
    (47 * (j : ℤ) + 46 ≤ p.1 ∧ p.1 ≤ 47 * (j : ℤ) + 93) ∧
      (if down then -1 ≤ p.2 ∧ p.2 ≤ 8 else
        20 * (lanes : ℤ) - 9 ≤ p.2 ∧ p.2 ≤ 20 * (lanes : ℤ)) := by
  have h := relayTurn_bounds hlen (show realPoint p ∈ support (relayTurn j lanes down) from
    Or.inl ⟨p, hp, rfl⟩)
  cases down <;> simp only [Bool.false_eq_true, ite_false, ite_true, realPoint] at h ⊢ <;>
    exact_mod_cast h

private theorem relayTurn_shape {j lanes : ℕ} {down : Bool} {p : ℝ × ℝ}
    (hp : p ∈ support (relayTurn j lanes down)) :
    p.1 = 47 * (j : ℝ) + 46 ∨ p.1 = 47 * (j : ℝ) + 93 ∨
      p.2 = (turnHeight lanes down : ℝ) := by
  obtain ⟨e, he, hpe⟩ := mem_support_iff_segmentPieces.mp hp
  simp only [relayTurn, segmentPieces, List.consecutivePairs, List.tail_cons, List.zip_cons_cons,
    List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · apply Or.inl
    simp only [Orthogonal.segment, relayPoint, realPoint, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast] at hpe
    exact (mem_vertical.mp hpe).1
  · apply Or.inr
    apply Or.inr
    simp only [Orthogonal.segment, relayPoint, realPoint, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one] at hpe
    exact (mem_horizontal.mp hpe).1
  · apply Or.inr
    apply Or.inl
    simp only [Orthogonal.segment, relayPoint, realPoint, Int.cast_add, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast, Int.cast_one, Nat.cast_add, Nat.cast_one] at hpe
    linarith [(mem_vertical.mp hpe).1]

/-- Neither the turn's legs in the gaps nor its crossbar outside the relay array
can intersect a tile route. -/
theorem relayTurn_disjoint_tile (F : Formula n) (j : ℕ) (down : Bool)
    (k : Fin (columns F)) (i : Fin (column F k).length) {r : Route}
    (hr : r ∈ (placedTile F k i).routes) :
    Disjoint (support (relayTurn j (3 * F.length) down)) (support r) := by
  refine Set.disjoint_left.mpr fun p ht hr' => ?_
  obtain ⟨⟨hxl, hxr⟩, ⟨hyl, hyr⟩⟩ := placedTile_support_bounds F k i hr hr'
  have outsideGap (g : ℕ) (hx : p.1 = 47 * (g : ℝ) + 46) : False := by
    rcases le_or_gt k.val g with h | h
    · cast_linarith
    · cast_linarith
  rcases relayTurn_shape ht with hx | hx | hy
  · exact outsideGap j hx
  · apply outsideGap (j + 1)
    cast_linarith
  · cases down
    · have h := columnLane_end_le F k i
      rw [← columnLane_succ] at h
      have hpos := ((column F k)[i.val]).before_length_pos
      have hlt : 20 * columnLane F k (i.val + 1) - 1 < 20 * (3 * F.length) := by
        have hs := columnLane_succ F k i
        omega
      have hlt' : ((20 * columnLane F k (i.val + 1) - 1 : ℕ) : ℝ) <
          20 * ((3 * F.length : ℕ) : ℝ) := by exact_mod_cast hlt
      push_cast at hlt'
      simp [turnHeight] at hy
      linarith
    · simp [turnHeight] at hy
      linarith

/-- The alternating turns are disjoint. Successive turns use opposite sides of
the array. On either side the horizontal spans are separated by at least one gap. -/
theorem relayTurn_disjoint_turn {j k lanes : ℕ} (hjk : j < k) (hlen : 0 < lanes) :
    Disjoint (support (relayTurn j lanes (j % 2 == 0)))
      (support (relayTurn k lanes (k % 2 == 0))) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨⟨_, hj⟩, hjy⟩ := relayTurn_bounds hlen hp
  obtain ⟨⟨hk, _⟩, hky⟩ := relayTurn_bounds hlen hq
  by_cases hgap : j + 2 ≤ k
  · cast_linarith
  · have he : k = j + 1 := by omega
    have h : (1 : ℝ) ≤ lanes := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hlen))
    by_cases hpar : j % 2 = 0
    · have hpar' : k % 2 ≠ 0 := by omega
      simp only [beq_iff_eq, hpar, hpar', ite_true, ite_false] at hjy hky
      linarith [hjy.2, hky.1]
    · have hpar' : k % 2 = 0 := by omega
      simp only [beq_iff_eq, hpar, hpar', ite_true, ite_false] at hjy hky
      linarith [hjy.1, hky.2]

/-- The turn passes outside the vertical connectors between relay lanes. -/
theorem relayTurn_disjoint_bridge (j k lanes lane : ℕ) (down : Bool) (hl : lane + 1 < lanes) :
    Disjoint (support (relayTurn j lanes down)) (support (relayBridge k lane)) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨_, hturn⟩ := relayTurn_bounds (by omega : 0 < lanes) hp
  obtain ⟨_, hlo, hhi⟩ := relayBridge_bounds hq
  cases down
  · have h : (lane + 1 : ℝ) + 1 ≤ lanes := by exact_mod_cast (Nat.succ_le_of_lt hl)
    simp only [Bool.false_eq_true, ite_false] at hturn
    simp only [laneHeight, Bool.false_eq_true, ite_false, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] at hhi
    linarith [hturn.1]
  · simp only [ite_true] at hturn
    simp only [laneHeight, ite_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hlo
    have h : (0 : ℝ) ≤ lane := by positivity
    linarith [hturn.2]

/-- A turn and a horizontal arm can meet only at one of the turn's two relay vertices. -/
theorem relayTurn_arm_contact {j k lanes lane : ℕ} {down upper east : Bool}
    (hlen : 0 < lanes) {p : ℝ × ℝ}
    (hp : p ∈ support (relayTurn j lanes down)) (hq : p ∈ support (relayArm k lane upper east)) :
    (k = j ∨ k = j + 1) ∧ lane = (if down then 0 else lanes - 1) ∧ upper = !down ∧
      p = realPoint (relayPoint k lane upper) := by
  obtain ⟨_, hturn⟩ := relayTurn_bounds hlen hp
  obtain ⟨_, _, hy⟩ := relayArm_bounds hq
  have hl : lane < lanes := by
    have hle : (laneHeight lane upper : ℝ) ≤ 20 * lanes := by
      cases down
      · exact hy ▸ hturn.2
      · have hhi : p.2 ≤ 8 := hturn.2
        cast_linarith [Nat.one_le_of_lt hlen]
    have hbound : laneHeight lane upper ≤ 20 * lanes := by exact_mod_cast hle
    cases upper <;> simp [laneHeight] at hbound <;> omega
  have hlow : (8 : ℝ) ≤ laneHeight lane upper := by
    exact_mod_cast (show 8 ≤ laneHeight lane upper by cases upper <;> simp [laneHeight])
  have hhigh : (laneHeight lane upper : ℝ) ≤ laneHeight (lanes - 1) true := by
    exact_mod_cast (show laneHeight lane upper ≤ laneHeight (lanes - 1) true by
      cases upper <;> simp [laneHeight] <;> omega)
  have hport : laneHeight lane upper = laneHeight (turnLane lanes down) !down := by
    have hport' : (laneHeight lane upper : ℝ) = laneHeight (turnLane lanes down) !down := by
      cases down
      · simp only [Bool.false_eq_true, ite_false] at hturn
        simp only [turnLane, Bool.false_eq_true, ite_false, Bool.not_false]
        rw [turnTop_laneHeight hlen] at hhigh ⊢
        linarith [hturn.1]
      · simp only [ite_true] at hturn
        simp only [turnLane, ite_true, Bool.not_true]
        change (laneHeight lane upper : ℝ) = (8 : ℕ)
        norm_num
        linarith [hturn.2]
    exact_mod_cast hport'
  have contactAtGap : (k = j ∨ k = j + 1) ∧ p.1 = 47 * (k : ℝ) + 46 := by
    rcases relayTurn_shape hp with hx | hx | hx
    · obtain rfl := (relayArm_gap hq hx).symm
      exact ⟨Or.inl rfl, hx⟩
    · have hx' : p.1 = 47 * ((j + 1 : ℕ) : ℝ) + 46 := by cast_linarith
      have h := relayArm_gap hq hx'
      exact ⟨Or.inr h.symm, h ▸ hx'⟩
    · exfalso
      cases down
      · simp only [turnHeight, Bool.false_eq_true, ite_false, Int.cast_mul, Int.cast_ofNat,
          Int.cast_natCast] at hx
        rw [turnTop_laneHeight hlen] at hhigh
        linarith
      · simp [turnHeight] at hx
        linarith
  obtain ⟨ha, hb⟩ := laneHeight_inj hport
  exact ⟨contactAtGap.1, ha, hb,
    Prod.ext (by simpa [relayPoint, realPoint] using contactAtGap.2) hy⟩

/-- Extend the clause terminal to the left wall of the first relay column. Consecutive
clauses occupy successive blocks of three lanes. -/
@[expose] def clauseArm (c : ℕ) (literal : Fin 3) (upper : Bool) : Route :=
  let y : ℤ := laneHeight (3 * c + literal.val) upper
  [(-1, y), (0, y)]

/-- A clause arm is a simple unit horizontal route. -/
theorem clauseArm_valid (c : ℕ) (literal : Fin 3) (upper : Bool) :
    IsOrthogonal (clauseArm c literal upper) ∧ IsSimple (clauseArm c literal upper) := by
  apply pair_valid
  simp [AxisAligned]

/-- A clause arm stays at its literal port height, between the cap and the first column. -/
theorem clauseArm_support {c : ℕ} {literal : Fin 3} {upper : Bool} {p : ℝ × ℝ}
    (hp : p ∈ support (clauseArm c literal upper)) :
    p.2 = (laneHeight (3 * c + literal.val) upper : ℝ) ∧ -1 ≤ p.1 ∧ p.1 ≤ 0 := by
  rw [clauseArm, support_pair] at hp
  simpa [Orthogonal.segment, realPoint, mem_horizontal] using hp

/-- Two clause arms can meet only when they use the same lower or upper port of the same literal. -/
theorem clauseArm_arm_contact {a c : ℕ} {i j : Fin 3} {upper top : Bool} {p : ℝ × ℝ}
    (ha : p ∈ support (clauseArm a i upper)) (hc : p ∈ support (clauseArm c j top)) :
    a = c ∧ i = j ∧ upper = top := by
  have height : laneHeight (3 * a + i.val) upper = laneHeight (3 * c + j.val) top := by
    exact_mod_cast (clauseArm_support ha).1.symm.trans (clauseArm_support hc).1
  obtain ⟨row, sign⟩ := laneHeight_inj height
  have hi := i.isLt
  have hj := j.isLt
  exact ⟨by omega, Fin.ext (by omega), sign⟩

/-- Translate a clause cap into its three lanes to the left of the relay columns. -/
@[expose] def placedClause (c : ℕ) : Graph.OrthogonalDrawing :=
  ThreeOr.capDrawing.translate (-5, 60 * c)

/-- Each translated clause cap still draws its ordered clause arcs. -/
theorem placedClause_planar (c : ℕ) :
    Graph.IsPlanarOrthogonalDrawing ThreeOr.capGraph (placedClause c) :=
  ThreeOr.capDrawing_planar.1.translate (-5, 60 * c)

/-- The cap's full support lies in its allocated band, to the west of the relay array. -/
theorem placedClause_band (c : ℕ) {r : Route} (hr : r ∈ (placedClause c).routes)
    {p : ℝ × ℝ} (hp : p ∈ support r) :
    (-5 ≤ p.1 ∧ p.1 ≤ -1) ∧ 60 * (c : ℝ) + 8 ≤ p.2 ∧ p.2 ≤ 60 * (c : ℝ) + 51 := by
  simp only [placedClause, Graph.OrthogonalDrawing.translate] at hr
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
  let o : Point := (-5, 60 * (c : ℤ))
  change p ∈ support (translate o r₀) at hp
  obtain ⟨q, hq, rfl⟩ := support_translate o r₀ ▸ hp
  have bounds (z : Point) (hz : z ∈ r₀) :
      realPoint z ∈ Set.Icc (0 : ℝ) 4 ×ˢ Set.Icc (8 : ℝ) 51 := by
    have hx := (ThreeOr.capDrawing_planar.2.2 r₀ hr₀ z hz)
    obtain ⟨hl, hu⟩ := ThreeOr.capDrawing_route_heights r₀ hr₀ z hz
    simp only [Set.mem_prod, Set.mem_Icc, realPoint]
    exact ⟨⟨by exact_mod_cast hx.1, by exact_mod_cast hx.2.1⟩,
      ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩⟩
  obtain ⟨⟨hleft, hright⟩, ⟨hl, hu⟩⟩ := support_subset_rectangle bounds hq
  simp only [Prod.fst_add, Prod.snd_add, realPoint, o, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, Int.cast_neg]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- An arm can meet a clause cap only at the corresponding terminal of its own clause. -/
theorem clauseArm_cap_contact {a c : ℕ} (literal : Fin 3) (upper : Bool) {r : Route}
    (hr : r ∈ (placedClause c).routes) {p : ℝ × ℝ}
    (hp : p ∈ support r) (ha : p ∈ support (clauseArm a literal upper)) :
    a = c ∧ p = realPoint (-1, (laneHeight (3 * a + literal.val) upper : ℤ)) := by
  obtain ⟨hy, hleft, _⟩ := clauseArm_support ha
  obtain ⟨⟨_, hright⟩, hmin, hmax⟩ := placedClause_band c hr hp
  rw [hy] at hmin hmax
  have hlo : 60 * c + 8 ≤ laneHeight (3 * a + literal.val) upper := by exact_mod_cast hmin
  have hhi : laneHeight (3 * a + literal.val) upper ≤ 60 * c + 51 := by exact_mod_cast hmax
  have hindex : a = c := by
    have h := literal.isLt
    cases upper <;> simp [laneHeight] at hlo hhi <;> omega
  exact ⟨hindex, Prod.ext (by simpa [realPoint] using hright.antisymm hleft) hy⟩

/-- An arm from a clause reaches only the first column, at the port for its own lane. -/
theorem clauseArm_tile_contact (F : Formula n) (c : Fin F.length) (literal : Fin 3) (upper : Bool)
    (k : Fin (columns F)) (i : Fin (column F k).length)
    {r : Route} (hr : r ∈ (placedTile F k i).routes) {p : ℝ × ℝ}
    (ht : p ∈ support r) (ha : p ∈ support (clauseArm c.val literal upper)) :
    k.val = 0 ∧
      (∃ l : Fin ((column F k)[i.val].before).length,
        columnLane F k i.val + l.val = 3 * c.val + literal.val) ∧
      p = realPoint (0, laneHeight (3 * c.val + literal.val) upper) := by
  obtain ⟨⟨hxl, _⟩, _⟩ := placedTile_support_bounds F k i hr ht
  obtain ⟨hy, _, hx⟩ := clauseArm_support ha
  have hk : k.val = 0 := by
    by_contra hne
    cast_linarith [Nat.one_le_iff_ne_zero.mpr hne]
  have hz : p.1 = 0 := by cast_linarith
  obtain ⟨lane, u, hu⟩ := placedTile_side_contact F k i hr ht
    (Or.inl (by simp [hk, hz]))
  have he : laneHeight (columnLane F k i.val + lane.val) u =
      laneHeight (3 * c.val + literal.val) upper := by exact_mod_cast hu.symm.trans hy
  exact ⟨hk, ⟨lane, (laneHeight_inj he).1⟩, Prod.ext (by simpa [realPoint] using hz) hy⟩

/-- A horizontal extension from a column wall to a clause or relay vertex.
The relay form records the side of the gap containing the extension. -/
inductive ColumnArm (F : Formula n)
  /-- A first-column arm to a literal pin on the clause cap. -/
  | clause (c : Fin F.length) (literal : Fin 3) (upper : Bool)
  /-- An arm in a relay gap, on the specified side of the relay vertex. -/
  | relay (gap : Fin (columns F)) (lane : ℕ) (upper east : Bool)

namespace ColumnArm

variable {F : Formula n}

/-- The endpoint on the tile wall. -/
@[expose] def wall : ColumnArm F → Point
  | .clause c literal upper => (0, laneHeight (3 * c.val + literal.val) upper)
  | .relay gap lane upper east => relayWall gap.val lane upper east

/-- The endpoint at the clause cap or relay vertex. -/
def outer : ColumnArm F → Point
  | .clause c literal upper => (-1, laneHeight (3 * c.val + literal.val) upper)
  | .relay gap lane upper _ => relayPoint gap.val lane upper

/-- A relay arm's outer endpoint is its relay vertex, on either side of the gap. -/
theorem outer_relay (gap : Fin (columns F)) (lane : ℕ) (upper east : Bool) :
    (ColumnArm.relay gap lane upper east).outer = relayPoint gap.val lane upper := by
  rw [outer]

/-- The two-point route directed away from the tile wall. -/
def route (a : ColumnArm F) : Route := [a.wall, a.outer]

/-- In the wall-to-literal orientation, the arm is the reverse of the clause arm. -/
theorem route_clause (c : Fin F.length) (literal : Fin 3) (upper : Bool) :
    (ColumnArm.clause c literal upper).route = (clauseArm c.val literal upper).reverse := by
  simp [route, wall, outer, clauseArm]

/-- In a relay gap, the arm is oriented from the wall to the relay vertex. -/
theorem route_relay (gap : Fin (columns F)) (lane : ℕ) (upper east : Bool) :
    (ColumnArm.relay gap lane upper east).route = relayArm gap.val lane upper east := by
  rw [route, wall, outer, relayArm]

/-- The wall-to-outer orientation has the two designated endpoints. -/
theorem route_endpoints (a : ColumnArm F) :
    a.route.head? = some a.wall ∧ a.route.getLast? = some a.outer := ⟨rfl, rfl⟩

/-- The wall-to-outer arm is a simple orthogonal route. -/
theorem route_valid (a : ColumnArm F) : IsOrthogonal a.route ∧ IsSimple a.route := by
  cases a with
  | clause c literal upper =>
    rw [route_clause]
    obtain ⟨ortho, simple⟩ := clauseArm_valid c.val literal upper
    exact ⟨(isOrthogonal_reverse_iff _).mpr ortho, (isSimple_reverse_iff _).mpr simple⟩
  | relay gap lane upper east =>
    rw [route_relay]
    exact relayArm_valid gap.val lane upper east

private theorem relayWall_x_pos (gap lane : ℕ) (upper east : Bool) :
    0 < (relayWall gap lane upper east).1 := by
  cases east <;> simp only [relayWall, ite_true, Bool.false_eq_true, ite_false] <;> omega

/-- The wall endpoint identifies the whole arm, including the port height and gap side. -/
theorem wall_injective : Function.Injective (wall (F := F)) := by
  intro a b eq
  have hx := congrArg Prod.fst eq
  have hy := congrArg Prod.snd eq
  cases a with
  | clause c literal upper =>
    cases b with
    | clause d other top =>
      simp only [wall] at hy
      have height : laneHeight (3 * c.val + literal.val) upper =
          laneHeight (3 * d.val + other.val) top := by exact_mod_cast hy
      obtain ⟨row, sameUpper⟩ := laneHeight_inj height
      have hl := literal.isLt
      have ho := other.isLt
      have sameClause : c = d := Fin.ext (by omega)
      have sameLiteral : literal = other := Fin.ext (by omega)
      subst d other top
      rfl
    | relay gap lane top east =>
      exact ((relayWall_x_pos gap.val lane top east).ne hx).elim
  | relay gap lane upper east =>
    cases b with
    | clause c literal top => exact ((relayWall_x_pos gap.val lane upper east).ne' hx).elim
    | relay k row top right =>
      have column : gap = k ∧ east = right := by
        simp only [wall, relayWall] at hx
        cases east <;> cases right <;>
          simp only [ite_true, Bool.false_eq_true, ite_false] at hx
        · exact ⟨Fin.ext (by omega), rfl⟩
        · omega
        · omega
        · exact ⟨Fin.ext (by omega), rfl⟩
      simp only [wall, relayWall] at hy
      have height : laneHeight lane upper = laneHeight row top := by exact_mod_cast hy
      obtain ⟨rfl, rfl⟩ := laneHeight_inj height
      obtain ⟨rfl, rfl⟩ := column
      rfl

/-- An arm attached west of the last relay line stays west of that line, with
equality possible only at its outer endpoint. -/
theorem support_west (a : ColumnArm F)
    (wallWest : (realPoint a.wall).1 < 282 * (F.length : ℝ) + 46)
    {p : ℝ × ℝ} (hp : p ∈ support a.route) :
    p.1 ≤ 282 * (F.length : ℝ) + 46 ∧
      (p.1 = 282 * (F.length : ℝ) + 46 → p = realPoint a.outer) := by
  have outerWest : (realPoint a.outer).1 ≤ 282 * (F.length : ℝ) + 46 := by
    cases a with
    | clause =>
      simp only [outer, realPoint, Int.cast_neg, Int.cast_one]
      linarith only [Nat.cast_nonneg (α := ℝ) F.length]
    | relay j lane upper east =>
      have bound := j.isLt.trans_le (columns_eq F).le
      have jle : j.val ≤ 6 * F.length := by omega
      simp only [outer, realPoint, relayPoint, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
        Int.cast_natCast]
      cast_linarith only [jle]
  have height : (realPoint a.wall).2 = (realPoint a.outer).2 := by cases a <;> rfl
  change p ∈ support [a.wall, a.outer] at hp
  have outerPt : realPoint a.outer = ((realPoint a.outer).1, (realPoint a.wall).2) :=
    Prod.ext rfl height.symm
  rw [support_pair, Orthogonal.segment, outerPt] at hp
  obtain ⟨hy, hx⟩ := mem_horizontal.mp hp
  rw [Set.mem_uIcc] at hx
  refine ⟨hx.elim (fun h => h.2.trans outerWest) (fun h => h.2.trans wallWest.le), ?_⟩
  intro atLine
  refine Prod.ext ?_ (hy.trans height)
  rcases hx with hx | hx
  · linarith only [hx.2, atLine, outerWest]
  · exact (wallWest.not_ge (atLine ▸ hx.2)).elim

/-- Arms with different wall endpoints can meet only at a common outer endpoint. -/
theorem contact_of_wall_ne (a b : ColumnArm F) (different : a.wall ≠ b.wall)
    {p : ℝ × ℝ} (hp : p ∈ support a.route) (hq : p ∈ support b.route) :
    p = realPoint a.outer ∧ a.outer = b.outer := by
  have cross {a c : ℕ} {literal : Fin 3} {upper top east : Bool} {lane : ℕ}
      (clause : p ∈ support (clauseArm c literal upper))
      (relay : p ∈ support (relayArm a lane top east)) : False := by
    have right := (clauseArm_support clause).2.2
    have left := (relayArm_bounds relay).1
    cases east <;> simp only [ite_true, Bool.false_eq_true, ite_false] at left <;>
      linarith [Nat.cast_nonneg (α := ℝ) a]
  cases a with
  | clause c literal upper =>
    rw [route_clause, support_reverse] at hp
    cases b with
    | clause d other top =>
      rw [route_clause, support_reverse] at hq
      obtain ⟨cEq, rfl, rfl⟩ := clauseArm_arm_contact hp hq
      have same : c = d := Fin.ext cEq
      subst d
      exact (different rfl).elim
    | relay gap lane top east => exact (cross hp hq).elim
  | relay gap lane upper east =>
    cases b with
    | clause c literal top =>
      rw [route_clause, support_reverse] at hq
      exact (cross hq hp).elim
    | relay k row top right =>
      obtain ⟨valEq, rfl, rfl, meeting⟩ := relayArm_arm_contact hp hq
      have same : gap = k := Fin.ext valEq
      subst k
      rcases meeting with side | point
      · subst right
        exact (different rfl).elim
      · exact ⟨point, rfl⟩

-- Left and right arms of the same lane touch at their common relay, despite distinct walls.
private example (gap : Fin (columns F)) :
    let a := ColumnArm.relay gap 0 false false
    let b := ColumnArm.relay gap 0 false true
    a.wall ≠ b.wall ∧ realPoint a.outer ∈ support a.route ∩ support b.route := by
  dsimp only
  constructor
  · intro eq
    have x := congrArg Prod.fst eq
    simp only [wall, relayWall, ite_true, Bool.false_eq_true, ite_false] at x
    omega
  · exact ⟨Or.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩,
      Or.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩⟩

end ColumnArm

/-- Join the exit of one clause to the entry of the next along the cap boundary. -/
@[expose] def clauseBridge (c : ℕ) : Route :=
  [(-1, laneHeight (3 * c + 2) true), (-1, laneHeight (3 * (c + 1)) false)]

/-- The connector is a nondegenerate vertical segment. -/
theorem clauseBridge_valid (c : ℕ) :
    IsOrthogonal (clauseBridge c) ∧ IsSimple (clauseBridge c) := by
  apply pair_valid
  simp [AxisAligned, laneHeight]
  omega

private theorem clauseBridge_heights (c : ℕ) :
    (laneHeight (3 * c + 2) true : ℝ) = 60 * (c : ℝ) + 51 ∧
      (laneHeight (3 * (c + 1)) false : ℝ) = 60 * (c : ℝ) + 68 := by
  constructor <;> simp [laneHeight] <;> ring

/-- A clause bridge stays on the cap wall between the two adjacent port heights. -/
theorem clauseBridge_support {c : ℕ} {p : ℝ × ℝ} (hp : p ∈ support (clauseBridge c)) :
    p.1 = -1 ∧ 60 * (c : ℝ) + 51 ≤ p.2 ∧ p.2 ≤ 60 * (c : ℝ) + 68 := by
  rw [clauseBridge, support_pair, Orthogonal.segment] at hp
  obtain ⟨hlo, hhi⟩ := clauseBridge_heights c
  simpa [realPoint, mem_vertical, hlo, hhi, show
    60 * (c : ℝ) + 51 ≤ 60 * (c : ℝ) + 68 by linarith] using hp

/-- A clause connector meets the clause caps only at its two endpoints. -/
theorem clauseBridge_cap_contact {a c : ℕ} {r : Route} (hr : r ∈ (placedClause c).routes)
    {p : ℝ × ℝ} (hp : p ∈ support (clauseBridge a)) (hq : p ∈ support r) :
    (c = a ∧ p = realPoint (-1, laneHeight (3 * a + 2) true)) ∨
      (c = a + 1 ∧ p = realPoint (-1, laneHeight (3 * (a + 1)) false)) := by
  obtain ⟨hx, hlo, hhi⟩ := clauseBridge_support hp
  obtain ⟨_, hmin, hmax⟩ := placedClause_band c hr hq
  have hc : a ≤ c ∧ c ≤ a + 1 := by
    constructor <;> by_contra! h
    · cast_linarith
    · cast_linarith
  have hsplit : c = a ∨ c = a + 1 := by omega
  rcases hsplit with rfl | rfl
  · refine Or.inl ⟨rfl, Prod.ext (by simpa [realPoint] using hx) ?_⟩
    change p.2 = ((laneHeight (3 * c + 2) true : ℤ) : ℝ)
    rw [Int.cast_natCast, (clauseBridge_heights c).1]
    exact hmax.antisymm hlo
  · refine Or.inr ⟨rfl, Prod.ext (by simpa [realPoint] using hx) ?_⟩
    change p.2 = ((laneHeight (3 * (a + 1)) false : ℤ) : ℝ)
    rw [Int.cast_natCast, (clauseBridge_heights a).2]
    cast_linarith

/-- Different clause connectors run in disjoint vertical intervals. -/
theorem clauseBridge_disjoint {a c : ℕ} (hac : a < c) :
    Disjoint (support (clauseBridge a)) (support (clauseBridge c)) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  cast_linarith [(clauseBridge_support hp).2.2, (clauseBridge_support hq).2.1]

/-- Clause-arm contacts with the host connector are at its exit and entry ports. -/
theorem clauseBridge_arm_contact {a c : ℕ} {literal : Fin 3} {upper : Bool}
    {p : ℝ × ℝ} (hp : p ∈ support (clauseBridge a))
    (hq : p ∈ support (clauseArm c literal upper)) :
    ((c = a ∧ literal.val = 2 ∧ upper = true) ∨
      (c = a + 1 ∧ literal.val = 0 ∧ upper = false)) ∧
      p = realPoint (-1, laneHeight (3 * c + literal.val) upper) := by
  obtain ⟨hx, hlo, hhi⟩ := clauseBridge_support hp
  have hy := (clauseArm_support hq).1
  rw [hy] at hlo hhi
  have ha : 60 * a + 51 ≤ laneHeight (3 * c + literal.val) upper := by exact_mod_cast hlo
  have hb : laneHeight (3 * c + literal.val) upper ≤ 60 * a + 68 := by exact_mod_cast hhi
  refine ⟨?_, Prod.ext (by simpa [realPoint] using hx) hy⟩
  have h := literal.isLt
  cases upper <;> simp only [laneHeight, ite_true, Bool.false_eq_true, Bool.true_eq_false,
    ite_false, and_false, or_false, false_or, and_true] at ha hb ⊢ <;> omega

/-- Join the last clause (index `last`) to the top of the first relay column.
The crossbar passes above the three lanes of that clause. -/
@[expose] def clauseTurn (last : ℕ) : Route :=
  let y : ℤ := 60 * (last : ℤ) + 51
  let top : ℤ := 60 * (last : ℤ) + 60
  [(-1, y), (-1, top), (46, top), (46, y)]

/-- The transfer to the first relay column is simple and orthogonal. -/
theorem clauseTurn_valid (last : ℕ) :
    IsOrthogonal (clauseTurn last) ∧ IsSimple (clauseTurn last) := by
  apply threeSides_valid
  · norm_num
  · omega

/-- The upper turn starts at the final cap exit and ends at the first relay entry. -/
theorem clauseTurn_endpoints (c : ℕ) :
    (clauseTurn c).head? = some (-1, (laneHeight (3 * c + 2) true : ℤ)) ∧
      (clauseTurn c).getLast? = some (relayPoint 0 (3 * c + 2) true) := by
  have h : (laneHeight (3 * c + 2) true : ℤ) = 60 * (c : ℤ) + 51 := by
    simp only [laneHeight, ite_true]
    push_cast
    omega
  simp [clauseTurn, relayPoint, h]

/-- The turn from the last clause to the first column lies in the corridor above that clause. -/
theorem clauseTurn_support {last : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ support (clauseTurn last)) :
    (p.1 = -1 ∨ p.1 = 46 ∨ p.2 = 60 * (last : ℝ) + 60) ∧
    (-1 ≤ p.1 ∧ p.1 ≤ 46) ∧
    (60 * (last : ℝ) + 51 ≤ p.2 ∧ p.2 ≤ 60 * (last : ℝ) + 60) := by
  have inside (q : Point) (hq : q ∈ clauseTurn last) :
      realPoint q ∈ Set.Icc (-1 : ℝ) 46 ×ˢ
        Set.Icc (60 * (last : ℝ) + 51) (60 * (last : ℝ) + 60) := by
    simp only [clauseTurn, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num [realPoint]
  obtain ⟨hx, hy⟩ := support_subset_rectangle inside hp
  refine ⟨?_, hx, hy⟩
  obtain ⟨e, he, hpe⟩ := mem_support_iff_segmentPieces.mp hp
  simp only [clauseTurn, segmentPieces, List.consecutivePairs, List.tail_cons, List.zip_cons_cons,
    List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact Or.inl (by simpa [Orthogonal.segment, realPoint, mem_vertical] using
      (mem_vertical.mp hpe).1)
  · exact Or.inr (Or.inr (by
      simpa [Orthogonal.segment, realPoint] using (mem_horizontal.mp hpe).1))
  · exact Or.inr (Or.inl (by simpa [Orthogonal.segment, realPoint] using (mem_vertical.mp hpe).1))

/-- An earlier inter-clause bridge stays below the last clause's turn. -/
theorem clauseBridge_disjoint_turn {a c : ℕ} (earlier : a < c) :
    Disjoint (support (clauseBridge a)) (support (clauseTurn c)) :=
  Set.disjoint_left.mpr fun _ hp hq =>
    by cast_linarith only [Nat.succ_le_of_lt earlier, (clauseBridge_support hp).2.2,
      (clauseTurn_support hq).2.2.1]

/-- The transfer above the last clause misses every relay tile. -/
theorem clauseTurn_disjoint_tile (F : Formula n)
    (j : Fin (columns F)) (i : Fin (column F j).length) {r : Route}
    (hr : r ∈ (placedTile F j i).routes) :
    Disjoint (support (clauseTurn (F.length - 1))) (support r) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨⟨hxlo, hxhi⟩, ⟨_, hyhi⟩⟩ := placedTile_support_bounds F j i hr hq
  rcases (clauseTurn_support hp).1 with hx | hx | hy
  · have hj : (0 : ℝ) ≤ j.val := by positivity
    linarith
  · cases eq : j.val with
    | zero =>
      simp only [eq, Nat.cast_zero] at hxhi
      linarith
    | succ k =>
      cast_linarith
  · have h := columnLane_end_le F j i
    rw [← columnLane_succ] at h
    have hpos := ((column F j)[i.val]).before_length_pos
    have hstep := columnLane_succ F j i
    have nonempty : 0 < F.length := by omega
    have hbound : 20 * columnLane F j (i.val + 1) - 1 < 60 * F.length := by omega
    have hbound' : ((20 * columnLane F j (i.val + 1) - 1 : ℕ) : ℝ) <
        60 * F.length := by exact_mod_cast hbound
    rw [Nat.cast_sub (Nat.one_le_of_lt nonempty), Nat.cast_one] at hy
    linarith

/-- A route in any clause cap can meet the turn only at the exit of the last clause. -/
theorem clauseTurn_cap_contact {last c : ℕ}
    {r : Route} (hr : r ∈ (placedClause c).routes) {p : ℝ × ℝ}
    (hp : p ∈ support (clauseTurn last)) (hq : p ∈ support r) :
    c = last ∧ p = realPoint ((clauseTurn last).headD (0, 0)) := by
  obtain ⟨shape, _, hlo, htop⟩ := clauseTurn_support hp
  obtain ⟨⟨_, hright⟩, hbottom, hhi⟩ := placedClause_band c hr hq
  have hc : c = last := by
    apply le_antisymm
    · by_contra! h
      cast_linarith
    · by_contra! h
      cast_linarith
  subst c
  have hy : p.2 = 60 * (last : ℝ) + 51 := hhi.antisymm hlo
  have hx : p.1 = -1 := by
    rcases shape with hx | hx | hy'
    · exact hx
    · linarith
    · linarith
  exact ⟨rfl, Prod.ext (by simpa [clauseTurn, realPoint] using hx)
    (by simpa [clauseTurn, realPoint] using hy)⟩

/-- The upper transfer meets the clause arms only at the exit port of the last clause. -/
theorem clauseTurn_clauseArm_contact {last c : ℕ} {literal : Fin 3}
    {upper : Bool} {p : ℝ × ℝ}
    (hp : p ∈ support (clauseTurn last)) (hq : p ∈ support (clauseArm c literal upper)) :
    c = last ∧ literal.val = 2 ∧ upper = true ∧
      p = realPoint ((clauseTurn last).headD (0, 0)) := by
  obtain ⟨shape, _, low, high⟩ := clauseTurn_support hp
  have hseg := clauseArm_support hq
  rw [hseg.1] at low high
  have hlo : 60 * last + 51 ≤ laneHeight (3 * c + literal.val) upper := by exact_mod_cast low
  have hhi : laneHeight (3 * c + literal.val) upper ≤ 60 * last + 60 := by exact_mod_cast high
  have hterminal : c = last ∧ literal.val = 2 ∧ upper = true := by
    have h := literal.isLt
    cases upper <;> simp [laneHeight] at hlo hhi ⊢ <;> omega
  obtain ⟨rfl, hl, hu⟩ := hterminal
  have hy : p.2 = 60 * (c : ℝ) + 51 := by
    rw [hseg.1, hl, hu]
    simp only [laneHeight, ite_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hx : p.1 = -1 := by
    rcases shape with hx | hx | ht
    · exact hx
    · linarith [hseg.2.2]
    · linarith
  exact ⟨rfl, hl, hu, Prod.ext (by simpa [clauseTurn, realPoint] using hx)
    (by simpa [clauseTurn, realPoint] using hy)⟩

/-- The upper transfer reaches a relay arm only at the upper vertex of the top relay
pair in the first column. -/
theorem clauseTurn_relayArm_contact {last j lane : ℕ}
    {upper east : Bool} {p : ℝ × ℝ}
    (hp : p ∈ support (clauseTurn last)) (hq : p ∈ support (relayArm j lane upper east)) :
    j = 0 ∧ lane = 3 * last + 2 ∧ upper = true ∧
      p = realPoint ((clauseTurn last).getLastD (0, 0)) := by
  obtain ⟨shape, ⟨_, xhi⟩, low, high⟩ := clauseTurn_support hp
  obtain ⟨hxlo, _, hy⟩ := relayArm_bounds hq
  have hj : j = 0 := by
    by_contra hne
    cases east <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hxlo <;>
      cast_linarith [Nat.one_le_iff_ne_zero.mpr hne]
  rw [hy] at low high
  have hlo : 60 * last + 51 ≤ laneHeight lane upper := by exact_mod_cast low
  have hhi : laneHeight lane upper ≤ 60 * last + 60 := by exact_mod_cast high
  have hterminal : lane = 3 * last + 2 ∧ upper = true := by
    cases upper <;> simp [laneHeight] at hlo hhi ⊢ <;> omega
  obtain ⟨rfl, rfl⟩ := hterminal
  have hy' : p.2 = 60 * (last : ℝ) + 51 := by
    rw [hy]
    simp only [laneHeight, ite_true, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hx : p.1 = 46 := by
    have hj' : (0 : ℝ) ≤ j := by positivity
    rcases shape with hx | hx | ht
    · cases east <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hxlo <;> linarith
    · exact hx
    · linarith
  exact ⟨hj, rfl, rfl, Prod.ext (by simpa [clauseTurn, realPoint] using hx)
    (by simpa [clauseTurn, realPoint] using hy')⟩

end Cslib.Complexity.Plesnik.Layout
