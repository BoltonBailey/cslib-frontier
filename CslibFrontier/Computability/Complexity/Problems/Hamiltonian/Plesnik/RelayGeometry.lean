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
    simp [clauses, block, List.length_flatMap, Nat.mul_comm]
  change (clauses.flatMap block)[3 * c.val + literal.val]? = _
  rw [← hi, List.getElem?_eq_getElem (List.flatMap_prefix_add_lt clauses block hc hl),
    List.getElem_flatMap_prefix_add clauses block hc hl]
  simp [clauses, block]

/-- The pieces of the installed relay column in bottom-to-top order. -/
@[expose] def column (F : Formula n) (j : Fin (columns F)) : List (ColumnPiece (Occurrence F)) :=
  columnPieces ((scheduleLayers F)[j.val]?.getD []) (orderAt F j.val)

/-- Reading the input and output ports of the installed pieces gives the two adjacent lane
orders. In particular, the output order agrees with the input order of the next column. -/
theorem column_ports (F : Formula n) (j : Fin (columns F)) :
    (column F j).flatMap ColumnPiece.before = orderAt F j.val ∧
      (column F j).flatMap ColumnPiece.after = orderAt F (j.val + 1) := by
  have hj : j.val < (scheduleLayers F).length := j.isLt
  have hs := (layer_valid (grouped_perm F).symm (List.getElem_mem hj)).2
  refine ⟨columnPieces_before _ _, ?_⟩
  rw [column, List.getElem?_eq_getElem hj, Option.getD_some, columnPieces_after _ _ hs]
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
  obtain ⟨i, hi, lane, hlane, known⟩ := List.exists_flatMap_prefix_add (column F j)
    ColumnPiece.before (by rw [(column_ports F j).1, orderAt_length]; exact k.isLt)
  exact ⟨⟨i, hi⟩, ⟨lane, hlane⟩, known.symm⟩

/-- A clause literal's lane lies in a tile of the first column at its clause offset. -/
theorem clauseLane_exists (F : Formula n) (c : Fin F.length) (literal : Fin 3) :
    ∃ (j : Fin (columns F)) (i : Fin (column F j).length)
      (lane : Fin ((column F j)[i.val].before).length),
      j.val = 0 ∧ columnLane F j i.val + lane.val = 3 * c.val + literal.val := by
  let j : Fin (columns F) := ⟨0, by rw [columns_eq]; omega⟩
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
  have port (f : ColumnPiece (Occurrence F) → List (Occurrence F))
      (hoffset : ((ps.take i.val).flatMap f).length = columnLane F j i.val)
      (hfit : lane.val < (f ps[i.val]).length) :
      (ps.flatMap f)[columnLane F j i.val + lane.val]? = (f ps[i.val])[lane.val]? := by
    rw [← hoffset, List.getElem?_eq_getElem (List.flatMap_prefix_add_lt ps f i.isLt hfit),
      List.getElem?_eq_getElem hfit, List.getElem_flatMap_prefix_add]
  exact ⟨(column_ports F j).1 ▸ port ColumnPiece.before rfl lane.isLt,
    (column_ports F j).2 ▸ port ColumnPiece.after
      (by simp only [ps, columnLane, List.length_flatMap, ColumnPiece.after_length])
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

private theorem slab_terminal_height (down : Bool) :
    ∀ q ∈ (ExclusiveOr.slabDrawing down).positions.take 4, q.2 = 8 ∨ q.2 = 11 := by
  cases down <;> rw [ExclusiveOr.slabDrawing_terminals] <;> decide

private theorem crossing_terminal_height (down : Bool) :
    ∀ q ∈ (Crossover.drawing down).positions.take 8,
      q.2 = 8 ∨ q.2 = 11 ∨ q.2 = 28 ∨ q.2 = 31 := by
  cases down <;> rw [Crossover.drawing_terminals] <;> decide

private theorem tile_wall_contacts (tile : ColumnPiece A) (down : Bool)
    {r : Route} (hr : r ∈ (tile.tile down).routes) {x : ℤ} (hx : x = 0 ∨ x = 45)
    {p : ℝ × ℝ} (hp : p ∈ support r)
    (hw : p ∈ Orthogonal.segment (x, 0) (x, (20 * tile.before.length - 1 : ℕ))) :
    ∃ (lane : Fin tile.before.length) (upper : Bool),
      p.2 = (20 * lane.val + (if upper then 11 else 8) : ℕ) := by
  cases tile with
  | straight a =>
    obtain ⟨q, hq, rfl⟩ := ExclusiveOr.slabDrawing_vertical_contacts down hr hx hp hw
    rcases slab_terminal_height down q hq with h | h
    · exact ⟨⟨0, Nat.zero_lt_one⟩, false, by simp [realPoint, h]⟩
    · exact ⟨⟨0, Nat.zero_lt_one⟩, true, by simp [realPoint, h]⟩
  | crossing a b =>
    obtain ⟨q, hq, rfl⟩ := Crossover.drawing_vertical_contacts down hr hx hp hw
    rcases crossing_terminal_height down q hq with h | h | h | h
    · exact ⟨⟨0, Nat.zero_lt_two⟩, false, by simp [realPoint, h]⟩
    · exact ⟨⟨0, Nat.zero_lt_two⟩, true, by simp [realPoint, h]⟩
    · exact ⟨⟨1, Nat.one_lt_two⟩, false, by simp [realPoint, h]⟩
    · exact ⟨⟨1, Nat.one_lt_two⟩, true, by simp [realPoint, h]⟩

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
  have hsucc := columnLane_succ F j i
  have shift {p : Point} (hp : 0 ≤ p.1 ∧ p.1 ≤ 45 ∧
      0 ≤ p.2 ∧ p.2 ≤ ((20 * tile.before.length - 1 : ℕ) : ℤ)) :
      ((47 * j.val : ℕ) : ℤ) ≤ (p + pieceOrigin F j i.val).1 ∧
        (p + pieceOrigin F j i.val).1 ≤ ((47 * j.val : ℕ) : ℤ) + 45 ∧
        ((20 * columnLane F j i.val : ℕ) : ℤ) ≤ (p + pieceOrigin F j i.val).2 ∧
        (p + pieceOrigin F j i.val).2 ≤ ((20 * columnLane F j (i.val + 1) - 1 : ℕ) : ℤ) := by
    dsimp only [tile] at hp hs
    simp only [pieceOrigin, Prod.fst_add, Prod.snd_add, hsucc]
    omega
  refine ⟨fun p hp => ?_, fun s hs p hp => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact shift (ht.1 q hq)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact shift (ht.2 r hr q hq)

/-- All placed relay tiles fit in a rectangle of width `47 (6m+1)` and height `60m`,
where `m` counts the clauses. -/
theorem placedTile_fits (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) :
    Graph.drawingFits (placedTile F j i) (47 * (6 * F.length + 1)) (60 * F.length) := by
  have hj : j.val < 2 * (3 * F.length) + 1 := (columns_eq F) ▸ j.isLt
  have hi : columnLane F j (i.val + 1) ≤ 3 * F.length :=
    (columnLane_succ F j i).symm ▸ columnLane_end_le F j i
  have ⟨hp, hr⟩ := placedTile_point_bounds F j i
  refine ⟨fun p h => ?_, fun r hr' p h => ?_⟩
  · have := hp p h
    omega
  · have := hr r hr' p h
    omega

private theorem support_subset_rect_of_int {r : Route} {x₀ x₁ y₀ y₁ : ℤ}
    (hb : ∀ q ∈ r, x₀ ≤ q.1 ∧ q.1 ≤ x₁ ∧ y₀ ≤ q.2 ∧ q.2 ≤ y₁) :
    support r ⊆ Set.Icc (x₀ : ℝ) x₁ ×ˢ Set.Icc (y₀ : ℝ) y₁ :=
  support_subset_rectangle fun q hq => by
    obtain ⟨h1, h2, h3, h4⟩ := hb q hq
    simp only [Set.mem_prod, Set.mem_Icc, realPoint]
    exact ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩,
      ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩⟩

/-- The support of a placed tile lies in its column and its allocated lane interval. -/
theorem placedTile_support_bounds (F : Formula n) (j : Fin (columns F))
    (i : Fin (column F j).length) {r : Route} (hr : r ∈ (placedTile F j i).routes) :
    support r ⊆ Set.Icc (47 * j.val : ℝ) (47 * j.val + 45 : ℝ) ×ˢ
      Set.Icc (20 * columnLane F j i.val : ℝ) ((20 * columnLane F j (i.val + 1) - 1 : ℕ) : ℝ) := by
  simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Nat.cast_mul,
    Nat.cast_ofNat] using support_subset_rect_of_int ((placedTile_point_bounds F j i).2 r hr)

/-- Ordinate of either terminal of a lane, indexed by its lower or upper port. -/
@[expose] def laneHeight (lane : ℕ) (upper : Bool) : ℕ := 20 * lane + if upper then 11 else 8

/-- A port in the given range of lanes lies below the top of that range. -/
theorem laneHeight_lt_of_lt {lane lanes : ℕ} (h : lane < lanes) (upper : Bool) :
    laneHeight lane upper < 20 * lanes := by
  cases upper <;> simp only [laneHeight, Bool.false_eq_true, ite_false, ite_true] <;> omega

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
  rcases lane with ⟨val, hval⟩
  cases piece with
  | straight a =>
    have h0 : val = 0 := by
      simp only [ColumnPiece.before, List.length_cons, List.length_nil] at hval
      omega
    subst h0
    let idx : Fin 2 := if east then 1 else 0
    refine ⟨idx, by cases east <;> rfl, ?_⟩
    cases down <;> cases east <;> cases exit
    all_goals
      change ExclusiveOr.slabGraph.drawingPosition (ExclusiveOr.slabDrawing _) _ = _
      rw [drawingPosition_prefix ExclusiveOr.slabGraph_vertices
        (ExclusiveOr.slabDrawing_terminals _) (by simp [idx]) (by simp [idx])]
      rfl
  | crossing a b =>
    have h01 : val = 0 ∨ val = 1 := by
      simp only [ColumnPiece.before, List.length_cons, List.length_nil] at hval
      omega
    let idx : Fin 4 :=
      if val = 0 then (if east then (if down then 2 else 3) else 0)
      else (if east then 1 else (if down then 3 else 2))
    refine ⟨idx, by rcases h01 with rfl | rfl <;> cases down <;> cases east <;> rfl, ?_⟩
    rcases h01 with rfl | rfl <;> cases down <;> cases east <;> cases exit
    all_goals
      change Crossover.graph.drawingPosition (Crossover.drawing _) _ = _
      rw [drawingPosition_prefix Crossover.graph_vertices
        (Crossover.drawing_terminals _) (by simp [idx]) (by simp [idx])]
      rfl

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
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
  obtain ⟨q, hq, rfl⟩ := support_translate (pieceOrigin F j i.val) r₀ ▸ hp
  let tile := (column F j)[i.val]
  let down := j.val % 2 == 0
  obtain ⟨_, hy, hy'⟩ := support_subset_rect_of_int ((tile.tile_fits down).2 r₀ hr₀) hq
  simp only [Prod.fst_add, realPoint, pieceOrigin, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat] at hx
  obtain ⟨x, hx', hqx⟩ : ∃ x : ℤ, (x = 0 ∨ x = 45) ∧ q.1 = x :=
    hx.elim (fun h => ⟨0, Or.inl rfl, by cast_linarith only [h]⟩)
      (fun h => ⟨45, Or.inr rfl, by cast_linarith only [h]⟩)
  have hle : (0 : ℝ) ≤ ((20 * tile.before.length - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  obtain ⟨lane, upper, heq⟩ := tile_wall_contacts tile down hr₀ hx' hq
    (mem_vertical.mpr ⟨hqx, by simpa [realPoint, min_eq_left hle] using hy,
      by simpa [realPoint, max_eq_right hle] using hy'⟩)
  refine ⟨lane, upper, ?_⟩
  simp only [laneHeight, Prod.snd_add, heq, realPoint, pieceOrigin, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  linarith

/-- Route supports in distinct columns are disjoint. -/
theorem placedTile_disjoint_of_column_lt (F : Formula n) {j k : Fin (columns F)}
    (h : j < k) (i : Fin (column F j).length) (l : Fin (column F k).length)
    {r s : Route} (hr : r ∈ (placedTile F j i).routes) (hs : s ∈ (placedTile F k l).routes) :
    Disjoint (support r) (support s) :=
  Set.disjoint_left.mpr fun p hpr hps => by
    cast_linarith only [show j.val < k.val from h,
      (placedTile_support_bounds F j i hr hpr).1.2,
      (placedTile_support_bounds F k l hs hps).1.1]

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
    Disjoint (support r) (support s) :=
  Set.disjoint_left.mpr fun p hpr hps => by
    cast_linarith only [columnPiece_height_separated F j h,
      (placedTile_support_bounds F j i hr hpr).2.2,
      (placedTile_support_bounds F j k hs hps).2.1]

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
    IsOrthogonal (relayArm j lane upper east) ∧ IsSimple (relayArm j lane upper east) :=
  pair_valid (by cases east <;> simp [AxisAligned, relayWall, relayPoint])

/-- A relay arm stays in its half of the gap and at its lane's port height. -/
theorem relayArm_bounds {j lane : ℕ} {upper east : Bool} {p : ℝ × ℝ}
    (hp : p ∈ support (relayArm j lane upper east)) :
    (47 * j + if east then 46 else 45 : ℝ) ≤ p.1 ∧
      p.1 ≤ (47 * j + if east then 47 else 46 : ℝ) ∧
      p.2 = (laneHeight lane upper : ℝ) := by
  rw [relayArm, support_pair, Orthogonal.segment] at hp
  cases east
  all_goals
    obtain ⟨hy, hmin, hmax⟩ :=
      mem_horizontal.mp (by simpa [relayWall, relayPoint, realPoint] using hp)
    simp only [Bool.false_eq_true, ite_false, ite_true]
    exact ⟨(le_min_iff.mpr ⟨by linarith, by linarith⟩).trans hmin,
      hmax.trans (max_le_iff.mpr ⟨by linarith, by linarith⟩), hy⟩

private theorem relayArm_gap {j k lane : ℕ} {upper east : Bool} {p : ℝ × ℝ}
    (hp : p ∈ support (relayArm k lane upper east)) (hx : p.1 = 47 * (j : ℝ) + 46) :
    j = k := by
  obtain ⟨hl, hr, _⟩ := relayArm_bounds hp
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h <;> cases east <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] at hl hr <;>
    cast_linarith only [h, hl, hr, hx]

/-- A port height determines its lane and whether it is the upper port. -/
theorem laneHeight_inj {a b : ℕ} {u v : Bool}
    (h : laneHeight a u = laneHeight b v) : a = b ∧ u = v := by
  cases u <;> cases v <;>
    simp only [laneHeight, Bool.false_eq_true, Bool.true_eq_false, ite_false, ite_true,
      and_true, and_false] at h ⊢ <;>
    omega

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
      cast_linarith only [h, hkl, hkr, hal, har]
  have hx : p.1 = (47 * j + if east then 47 else 45 : ℝ) := by
    cases east <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at hk hal har ⊢ <;>
      cast_linarith only [hk, hkl, hkr, hal, har]
  have hside : p.1 = 47 * k.val ∨ p.1 = 47 * k.val + 45 := by
    cases east <;> simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] at hk hx
    · exact Or.inr (by cast_linarith only [hk, hx])
    · exact Or.inl (by cast_linarith only [hk, hx])
  obtain ⟨l, v, hv⟩ := placedTile_side_contact F k i hr ht hside
  have he : laneHeight (columnLane F k i.val + l.val) v = laneHeight lane upper := by
    exact_mod_cast hv.symm.trans hay
  exact ⟨hk, ⟨l, (laneHeight_inj he).1⟩,
    Prod.ext (by cases east <;> simpa [relayWall, realPoint] using hx) hay⟩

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
    rcases lt_or_gt_of_ne hne with h | h <;> cases east <;> cases e <;>
      simp only [Bool.false_eq_true, ite_false, ite_true] at hl hr hl' hr' <;>
      cast_linarith only [h, hl, hr, hl', hr']
  subst k
  obtain ⟨rfl, rfl⟩ := laneHeight_inj (by exact_mod_cast hy.symm.trans hy' :
    laneHeight lane upper = laneHeight l v)
  refine ⟨rfl, rfl, rfl, (em (east = e)).imp_right fun h => Prod.ext ?_ hy⟩
  simp only [relayPoint, realPoint, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  cases east <;> cases e <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] at hl hr hl' hr' <;>
    first | exact (h rfl).elim | linarith

/-- The host-cycle connector between consecutive relay lanes. A downward pass traverses
this route in reverse. -/
@[expose] def relayBridge (j lane : ℕ) : Route :=
  [relayPoint j lane true, relayPoint j (lane + 1) false]

/-- A bridge is a simple vertical route between consecutive lanes in a relay gap. -/
theorem relayBridge_valid (j lane : ℕ) :
    IsOrthogonal (relayBridge j lane) ∧ IsSimple (relayBridge j lane) :=
  pair_valid <| by
    simp only [AxisAligned, relayPoint, laneHeight, ite_true, Bool.false_eq_true,
      ite_false, true_or, ne_eq, Prod.mk.injEq, true_and]
    omega

/-- A relay bridge stays in its gap and between its two ports. -/
theorem relayBridge_bounds {j lane : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ support (relayBridge j lane)) :
    p.1 = 47 * (j : ℝ) + 46 ∧
      (laneHeight lane true : ℝ) ≤ p.2 ∧ p.2 ≤ (laneHeight (lane + 1) false : ℝ) := by
  rw [relayBridge, support_pair, Orthogonal.segment] at hp
  have h : (laneHeight lane true : ℝ) ≤ (laneHeight (lane + 1) false : ℝ) := by
    have hnat : laneHeight lane true ≤ laneHeight (lane + 1) false := by
      simp only [laneHeight, ite_true, Bool.false_eq_true, ite_false]
      omega
    exact_mod_cast hnat
  simpa [relayPoint, realPoint, mem_vertical, h] using hp

/-- Host-cycle connectors between neighboring lanes lie strictly between the routed columns. -/
theorem relayBridge_disjoint_tile (F : Formula n) (j lane : ℕ) (k : Fin (columns F))
    (i : Fin (column F k).length) {r : Route} (hr : r ∈ (placedTile F k i).routes) :
    Disjoint (support (relayBridge j lane)) (support r) :=
  Set.disjoint_left.mpr fun p hp hq => by
    obtain ⟨hx, _⟩ := relayBridge_bounds hp
    obtain ⟨⟨hl, hr⟩, _⟩ := placedTile_support_bounds F k i hr hq
    rcases le_or_gt k.val j with h | h <;> cast_linarith only [h, hx, hl, hr]

/-- Distinct host-cycle connectors have disjoint supports. -/
theorem relayBridge_bridge_contact {j k lane l : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ support (relayBridge j lane)) (hq : p ∈ support (relayBridge k l)) :
    j = k ∧ lane = l := by
  obtain ⟨hx, hl, hr⟩ := relayBridge_bounds hp
  obtain ⟨hx', hl', hr'⟩ := relayBridge_bounds hq
  have h₁ : laneHeight lane true ≤ laneHeight (l + 1) false := by exact_mod_cast hl.trans hr'
  have h₂ : laneHeight l true ≤ laneHeight (lane + 1) false := by exact_mod_cast hl'.trans hr
  simp only [laneHeight, ite_true, Bool.false_eq_true, ite_false] at h₁ h₂
  exact ⟨by exact_mod_cast (by linarith : (j : ℝ) = k), by omega⟩

/-- A vertical connector touches a horizontal arm only at a shared relay endpoint. -/
theorem relayBridge_arm_contact {j lane k l : ℕ} {upper east : Bool} {p : ℝ × ℝ}
    (hp : p ∈ support (relayBridge j lane)) (hq : p ∈ support (relayArm k l upper east)) :
    j = k ∧ ((l = lane ∧ upper = true) ∨ (l = lane + 1 ∧ upper = false)) ∧
      p = realPoint (relayPoint k l upper) := by
  obtain ⟨hx, hbelow, habove⟩ := relayBridge_bounds hp
  obtain ⟨_, _, hy⟩ := relayArm_bounds hq
  obtain rfl := relayArm_gap hq hx
  have hbelow' : laneHeight lane true ≤ laneHeight l upper := by exact_mod_cast hy ▸ hbelow
  have habove' : laneHeight l upper ≤ laneHeight (lane + 1) false := by exact_mod_cast hy ▸ habove
  refine ⟨rfl, ?_, Prod.ext (by simpa [relayPoint, realPoint] using hx) hy⟩
  cases upper <;>
    simp only [laneHeight, ite_true, Bool.false_eq_true, Bool.true_eq_false, ite_false,
      and_true, and_false, or_false, false_or] at hbelow' habove' ⊢ <;>
    omega

private theorem threeSides_support {a b y z : ℤ} (hab : a ≤ b) {p : ℝ × ℝ}
    (hp : p ∈ support [(a, y), (a, z), (b, z), (b, y)]) :
    ((a : ℝ) ≤ p.1 ∧ p.1 ≤ b) ∧
      (min (y : ℝ) z ≤ p.2 ∧ p.2 ≤ max (y : ℝ) z) ∧
      (p.1 = a ∨ p.1 = b ∨ p.2 = z) := by
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  obtain ⟨e, he, hpe⟩ := mem_support_iff_segmentPieces.mp hp
  simp only [segmentPieces, List.consecutivePairs, List.tail_cons, List.zip_cons_cons,
    List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · obtain ⟨hx, hy, hy'⟩ := mem_vertical.mp hpe
    exact ⟨⟨hx.symm ▸ le_rfl, hx.symm ▸ hab'⟩, ⟨hy, hy'⟩, Or.inl hx⟩
  · obtain ⟨hy, hx, hx'⟩ := mem_horizontal.mp hpe
    rw [min_eq_left hab'] at hx
    rw [max_eq_right hab'] at hx'
    exact ⟨⟨hx, hx'⟩, ⟨hy.symm ▸ min_le_right _ _, hy.symm ▸ le_max_right _ _⟩, Or.inr (Or.inr hy)⟩
  · obtain ⟨hx, hy, hy'⟩ := mem_vertical.mp hpe
    exact ⟨⟨hx.symm ▸ hab', hx.symm ▸ le_rfl⟩, ⟨min_comm (y : ℝ) z ▸ hy, max_comm (y : ℝ) z ▸ hy'⟩,
      Or.inr (Or.inl hx)⟩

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
    IsOrthogonal (relayTurn j lanes down) ∧ IsSimple (relayTurn j lanes down) :=
  threeSides_valid
    (by
      change 47 * (j : ℤ) + 46 < 47 * ((j + 1 : ℕ) : ℤ) + 46
      omega)
    (by
      cases down <;> simp only [turnLane, turnHeight, laneHeight, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ite_false, ite_true] <;> omega)

private theorem turnTop_laneHeight {lanes : ℕ} (hlen : 0 < lanes) :
    (laneHeight (lanes - 1) true : ℝ) = 20 * (lanes : ℝ) - 9 := by
  have h : (laneHeight (lanes - 1) true : ℤ) = 20 * (lanes : ℤ) - 9 := by
    simp only [laneHeight, ite_true]
    omega
  exact_mod_cast h

/-- A turn sits between the centers of two adjacent gaps. Its horizontal segment lies
outside the row of tiles, below the lowest lane or above the highest lane. -/
theorem relayTurn_bounds {j lanes : ℕ} {down : Bool} (hlen : 0 < lanes)
    {p : ℝ × ℝ} (hp : p ∈ support (relayTurn j lanes down)) :
    (47 * (j : ℝ) + 46 ≤ p.1 ∧ p.1 ≤ 47 * (j : ℝ) + 93) ∧
      (if down then -1 ≤ p.2 ∧ p.2 ≤ 8 else
        20 * (lanes : ℝ) - 9 ≤ p.2 ∧ p.2 ≤ 20 * (lanes : ℝ)) := by
  obtain ⟨⟨hxl, hxr⟩, ⟨hyl, hyr⟩, _⟩ :=
    threeSides_support (show 47 * (j : ℤ) + 46 ≤ 47 * ((j + 1 : ℕ) : ℤ) + 46 by omega) hp
  refine ⟨⟨by cast_linarith only [hxl], by cast_linarith only [hxr]⟩, ?_⟩
  cases down
  · simp only [turnLane, turnHeight, Bool.false_eq_true, ite_false, Bool.not_false,
      Int.cast_natCast, Int.cast_mul, Int.cast_ofNat, turnTop_laneHeight hlen] at hyl hyr ⊢
    exact ⟨(le_min_iff.mpr ⟨le_rfl, by linarith⟩).trans hyl,
      hyr.trans (max_le_iff.mpr ⟨by linarith, le_rfl⟩)⟩
  · simp only [turnLane, turnHeight, ite_true, Bool.not_true, laneHeight, Bool.false_eq_true,
      ite_false, Nat.mul_zero, Nat.zero_add, Int.cast_neg, Int.cast_one] at hyl hyr ⊢
    exact ⟨(le_min_iff.mpr ⟨by norm_num, le_rfl⟩).trans hyl,
      hyr.trans (max_le_iff.mpr ⟨le_rfl, by norm_num⟩)⟩

/-- All listed turn points stay between the two relay gaps and within the turn's height range. -/
theorem relayTurn_point_bounds {j lanes : ℕ} {down : Bool} (hlen : 0 < lanes)
    {p : Point} (hp : p ∈ relayTurn j lanes down) :
    (47 * (j : ℤ) + 46 ≤ p.1 ∧ p.1 ≤ 47 * (j : ℤ) + 93) ∧
      (if down then -1 ≤ p.2 ∧ p.2 ≤ 8 else
        20 * (lanes : ℤ) - 9 ≤ p.2 ∧ p.2 ≤ 20 * (lanes : ℤ)) := by
  have h := relayTurn_bounds hlen (Or.inl ⟨p, hp, rfl⟩)
  cases down <;> simp only [Bool.false_eq_true, ite_false, ite_true, realPoint] at h ⊢ <;>
    exact_mod_cast h

private theorem relayTurn_shape {j lanes : ℕ} {down : Bool} {p : ℝ × ℝ}
    (hp : p ∈ support (relayTurn j lanes down)) :
    p.1 = 47 * (j : ℝ) + 46 ∨ p.1 = 47 * (j : ℝ) + 93 ∨
      p.2 = (turnHeight lanes down : ℝ) := by
  rcases (threeSides_support (show 47 * (j : ℤ) + 46 ≤ 47 * ((j + 1 : ℕ) : ℤ) + 46 by omega)
      hp).2.2 with h | h | h
  · exact Or.inl (by cast_linarith only [h])
  · exact Or.inr (Or.inl (by cast_linarith only [h]))
  · exact Or.inr (Or.inr h)

/-- Neither the turn's legs in the gaps nor its crossbar outside the relay array
can intersect a tile route. -/
theorem relayTurn_disjoint_tile (F : Formula n) (j : ℕ) (down : Bool)
    (k : Fin (columns F)) (i : Fin (column F k).length) {r : Route}
    (hr : r ∈ (placedTile F k i).routes) :
    Disjoint (support (relayTurn j (3 * F.length) down)) (support r) := by
  refine Set.disjoint_left.mpr fun p ht hr' => ?_
  obtain ⟨⟨hxl, hxr⟩, ⟨hyl, hyr⟩⟩ := placedTile_support_bounds F k i hr hr'
  have outsideGap (g : ℕ) (hx : p.1 = 47 * (g : ℝ) + 46) : False := by
    rcases le_or_gt k.val g with h | h <;> cast_linarith only [h, hxl, hxr, hx]
  rcases relayTurn_shape ht with hx | hx | hy
  · exact outsideGap j hx
  · exact outsideGap (j + 1) (by cast_linarith only [hx])
  · cases down
    · have hlt : 20 * columnLane F k (i.val + 1) - 1 < 20 * (3 * F.length) := by
        have := columnLane_end_le F k i
        have := ((column F k)[i.val]).before_length_pos
        have := columnLane_succ F k i
        omega
      simp only [turnHeight, Bool.false_eq_true, ite_false] at hy
      cast_linarith only [hlt, hyr, hy]
    · simp only [turnHeight, ite_true] at hy
      cast_linarith only [hyl, hy]

/-- The alternating turns are disjoint. Successive turns use opposite sides of
the array. On either side the horizontal spans are separated by at least one gap. -/
theorem relayTurn_disjoint_turn {j k lanes : ℕ} (hjk : j < k) (hlen : 0 < lanes) :
    Disjoint (support (relayTurn j lanes (j % 2 == 0)))
      (support (relayTurn k lanes (k % 2 == 0))) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨⟨_, hj⟩, hjy⟩ := relayTurn_bounds hlen hp
  obtain ⟨⟨hk, _⟩, hky⟩ := relayTurn_bounds hlen hq
  by_cases hgap : j + 2 ≤ k
  · cast_linarith only [hgap, hj, hk]
  · have hpar : (k % 2 == 0) = !(j % 2 == 0) := by
      cases h1 : (j % 2 == 0) <;> cases h2 : (k % 2 == 0) <;> simp_all <;> omega
    rw [hpar] at hky
    cases h : (j % 2 == 0) <;>
      simp only [h, Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false]
        at hjy hky <;>
      cast_linarith only [hlen, hjy.1, hjy.2, hky.1, hky.2]

/-- The turn passes outside the vertical connectors between relay lanes. -/
theorem relayTurn_disjoint_bridge (j k lanes lane : ℕ) (down : Bool) (hl : lane + 1 < lanes) :
    Disjoint (support (relayTurn j lanes down)) (support (relayBridge k lane)) :=
  Set.disjoint_left.mpr fun _ hp hq => by
    obtain ⟨_, hturn⟩ := relayTurn_bounds (by omega : 0 < lanes) hp
    obtain ⟨_, hlo, hhi⟩ := relayBridge_bounds hq
    cases down <;>
      simp only [laneHeight, Bool.false_eq_true, ite_false, ite_true] at hturn hlo hhi <;>
      cast_linarith only [hl, hturn.1, hturn.2, hlo, hhi]

/-- A turn and a horizontal arm can meet only at one of the turn's two relay vertices. -/
theorem relayTurn_arm_contact {j k lanes lane : ℕ} {down upper east : Bool}
    (hlen : 0 < lanes) {p : ℝ × ℝ}
    (hp : p ∈ support (relayTurn j lanes down)) (hq : p ∈ support (relayArm k lane upper east)) :
    (k = j ∨ k = j + 1) ∧ lane = (if down then 0 else lanes - 1) ∧ upper = !down ∧
      p = realPoint (relayPoint k lane upper) := by
  obtain ⟨_, hturn⟩ := relayTurn_bounds hlen hp
  obtain ⟨_, _, hy⟩ := relayArm_bounds hq
  have hport : lane = turnLane lanes down ∧ upper = !down := by
    cases down <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hturn
    · have hlo : 20 * lanes - 9 ≤ laneHeight lane upper := by
        have : (20 * (lanes : ℤ) - 9 : ℤ) ≤ laneHeight lane upper := by
          exact_mod_cast (by linarith [hturn.1] : 20 * (lanes : ℝ) - 9 ≤ laneHeight lane upper)
        omega
      have hhi : laneHeight lane upper ≤ 20 * lanes := by exact_mod_cast hy ▸ hturn.2
      cases upper <;> simp only [laneHeight, turnLane, Bool.false_eq_true,
        Bool.not_false, ite_false, ite_true, and_true, and_false] at hlo hhi ⊢ <;> omega
    · have hhi : laneHeight lane upper ≤ 8 := by exact_mod_cast hy ▸ hturn.2
      cases upper <;> simp only [laneHeight, turnLane, Bool.false_eq_true, Bool.true_eq_false,
        Bool.not_true, ite_false, ite_true, and_true, and_false] at hhi ⊢ <;> omega
  have contactAtGap : (k = j ∨ k = j + 1) ∧ p.1 = 47 * (k : ℝ) + 46 := by
    rcases relayTurn_shape hp with hx | hx | hx
    · obtain rfl := (relayArm_gap hq hx).symm
      exact ⟨Or.inl rfl, hx⟩
    · have hx' : p.1 = 47 * ((j + 1 : ℕ) : ℝ) + 46 := by cast_linarith only [hx]
      have h := relayArm_gap hq hx'
      exact ⟨Or.inr h.symm, h ▸ hx'⟩
    · cases down <;> simp only [turnHeight, turnLane, Bool.false_eq_true, ite_false,
        ite_true] at hx hport
      · have hhi := laneHeight_lt_of_lt (show lane < lanes by omega) upper
        cast_linarith only [hhi, hy, hx]
      · cases upper <;> simp only [laneHeight, Bool.false_eq_true, ite_false, ite_true] at hy <;>
          cast_linarith only [hy, hx]
  exact ⟨contactAtGap.1, hport.1, hport.2,
    Prod.ext (by simpa [relayPoint, realPoint] using contactAtGap.2) hy⟩

/-- Extend the clause terminal to the left wall of the first relay column. Consecutive
clauses occupy successive blocks of three lanes. -/
@[expose] def clauseArm (c : ℕ) (literal : Fin 3) (upper : Bool) : Route :=
  let y : ℤ := laneHeight (3 * c + literal.val) upper
  [(-1, y), (0, y)]

/-- A clause arm is a simple unit horizontal route. -/
theorem clauseArm_valid (c : ℕ) (literal : Fin 3) (upper : Bool) :
    IsOrthogonal (clauseArm c literal upper) ∧ IsSimple (clauseArm c literal upper) :=
  pair_valid (by simp [AxisAligned])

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
  have he : laneHeight (3 * a + i.val) upper = laneHeight (3 * c + j.val) top := by
    exact_mod_cast (clauseArm_support ha).1.symm.trans (clauseArm_support hc).1
  obtain ⟨row, sign⟩ := laneHeight_inj he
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
  obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
  obtain ⟨q, hq, rfl⟩ := support_translate (-5, 60 * (c : ℤ)) r₀ ▸ hp
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := support_subset_rect_of_int (fun z hz =>
    let hx := ThreeOr.capDrawing_planar.2.2 r₀ hr₀ z hz
    let hy := ThreeOr.capDrawing_route_heights r₀ hr₀ z hz
    ⟨hx.1, hx.2.1, hy.1, hy.2⟩) hq
  simp only [Int.cast_zero, Nat.cast_ofNat, Int.cast_ofNat] at h1 h2 h3 h4
  simp only [Prod.fst_add, Prod.snd_add, realPoint, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast, Int.cast_neg]
  exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- An arm can meet a clause cap only at the corresponding terminal of its own clause. -/
theorem clauseArm_cap_contact {a c : ℕ} (literal : Fin 3) (upper : Bool) {r : Route}
    (hr : r ∈ (placedClause c).routes) {p : ℝ × ℝ}
    (hp : p ∈ support r) (ha : p ∈ support (clauseArm a literal upper)) :
    a = c ∧ p = realPoint (-1, (laneHeight (3 * a + literal.val) upper : ℤ)) := by
  obtain ⟨hy, hleft, _⟩ := clauseArm_support ha
  obtain ⟨⟨_, hright⟩, hmin, hmax⟩ := placedClause_band c hr hp
  have hlo : 60 * c + 8 ≤ laneHeight (3 * a + literal.val) upper := by exact_mod_cast hy ▸ hmin
  have hhi : laneHeight (3 * a + literal.val) upper ≤ 60 * c + 51 := by exact_mod_cast hy ▸ hmax
  refine ⟨?_, Prod.ext (by simpa [realPoint] using hright.antisymm hleft) hy⟩
  cases upper <;>
    simp only [laneHeight, Bool.false_eq_true, ite_false, ite_true] at hlo hhi <;>
    omega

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
    cast_linarith only [Nat.one_le_iff_ne_zero.mpr hne, hxl, hx]
  have hz : p.1 = 0 := by cast_linarith only [hk, hxl, hx]
  obtain ⟨lane, u, hu⟩ := placedTile_side_contact F k i hr ht (Or.inl (by simp [hk, hz]))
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
    exact route_relay .. ▸ relayArm_valid gap.val lane upper east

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
      obtain ⟨row, rfl⟩ := laneHeight_inj (by exact_mod_cast hy)
      obtain rfl : c = d := Fin.ext (by omega)
      obtain rfl : literal = other := Fin.ext (by omega)
      rfl
    | relay gap lane top east => exact ((relayWall_x_pos gap.val lane top east).ne hx).elim
  | relay gap lane upper east =>
    cases b with
    | clause c literal top => exact ((relayWall_x_pos gap.val lane upper east).ne' hx).elim
    | relay k row top right =>
      simp only [wall, relayWall] at hx hy
      obtain ⟨rfl, rfl⟩ := laneHeight_inj (by exact_mod_cast hy)
      cases east <;> cases right <;>
        simp only [ite_true, Bool.false_eq_true, ite_false] at hx <;>
        first
        | omega
        | exact congrArg (fun g => ColumnArm.relay g lane upper _) (Fin.ext (by omega))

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
      have jle : j.val ≤ 6 * F.length := by
        have := j.isLt.trans_le (columns_eq F).le
        omega
      simp only [outer, realPoint, relayPoint]
      cast_linarith only [jle]
  have height : (realPoint a.wall).2 = (realPoint a.outer).2 := by cases a <;> rfl
  have outerPt : realPoint a.outer = ((realPoint a.outer).1, (realPoint a.wall).2) :=
    Prod.ext rfl height.symm
  rw [route, support_pair, Orthogonal.segment, outerPt] at hp
  obtain ⟨hy, hx⟩ := mem_horizontal.mp hp
  rw [Set.mem_uIcc] at hx
  refine ⟨hx.elim (fun h => h.2.trans outerWest) (fun h => h.2.trans wallWest.le), fun atLine =>
    Prod.ext ?_ (hy.trans height)⟩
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
      cast_linarith only [right, left]
  cases a with
  | clause c literal upper =>
    rw [route_clause, support_reverse] at hp
    cases b with
    | clause d other top =>
      rw [route_clause, support_reverse] at hq
      obtain ⟨cEq, rfl, rfl⟩ := clauseArm_arm_contact hp hq
      obtain rfl : c = d := Fin.ext cEq
      exact (different rfl).elim
    | relay => exact (cross hp hq).elim
  | relay gap lane upper east =>
    cases b with
    | clause => exact (cross (by rwa [route_clause, support_reverse] at hq) hp).elim
    | relay k row top right =>
      obtain ⟨valEq, rfl, rfl, meeting⟩ := relayArm_arm_contact hp hq
      obtain rfl : gap = k := Fin.ext valEq
      exact meeting.elim (fun side => (different (side ▸ rfl)).elim) (fun point => ⟨point, rfl⟩)

-- Left and right arms of the same lane touch at their common relay, despite distinct walls.
private example (gap : Fin (columns F)) :
    let a := ColumnArm.relay gap 0 false false
    let b := ColumnArm.relay gap 0 false true
    a.wall ≠ b.wall ∧ realPoint a.outer ∈ support a.route ∩ support b.route := by
  dsimp only
  refine ⟨fun eq => ?_,
    ⟨Or.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩,
     Or.inl ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩⟩⟩
  have x := congrArg Prod.fst eq
  simp only [wall, relayWall, ite_true, Bool.false_eq_true, ite_false] at x
  omega

end ColumnArm

/-- Join the exit of one clause to the entry of the next along the cap boundary. -/
@[expose] def clauseBridge (c : ℕ) : Route :=
  [(-1, laneHeight (3 * c + 2) true), (-1, laneHeight (3 * (c + 1)) false)]

/-- The connector is a nondegenerate vertical segment. -/
theorem clauseBridge_valid (c : ℕ) :
    IsOrthogonal (clauseBridge c) ∧ IsSimple (clauseBridge c) :=
  pair_valid <| by
    simp only [AxisAligned, laneHeight, ite_true, Bool.false_eq_true, ite_false,
      true_or, ne_eq, Prod.mk.injEq, true_and]
    omega

private theorem clauseBridge_heights (c : ℕ) :
    (laneHeight (3 * c + 2) true : ℝ) = 60 * (c : ℝ) + 51 ∧
      (laneHeight (3 * (c + 1)) false : ℝ) = 60 * (c : ℝ) + 68 := by
  constructor <;> simp only [laneHeight, ite_true, Bool.false_eq_true, ite_false] <;> push_cast <;>
    linarith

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
  have hc : c = a ∨ c = a + 1 := by
    have h₁ : a ≤ c := by
      by_contra! h
      cast_linarith only [h, hlo, hmax]
    have h₂ : c ≤ a + 1 := by
      by_contra! h
      cast_linarith only [h, hhi, hmin]
    omega
  rcases hc with rfl | rfl
  · refine Or.inl ⟨rfl, Prod.ext (by simpa [realPoint] using hx) ?_⟩
    simpa [realPoint, (clauseBridge_heights c).1] using hmax.antisymm hlo
  · refine Or.inr ⟨rfl, Prod.ext (by simpa [realPoint] using hx) ?_⟩
    simp only [realPoint, Int.cast_natCast, (clauseBridge_heights a).2]
    cast_linarith only [hhi, hmin]

/-- Different clause connectors run in disjoint vertical intervals. -/
theorem clauseBridge_disjoint {a c : ℕ} (hac : a < c) :
    Disjoint (support (clauseBridge a)) (support (clauseBridge c)) :=
  Set.disjoint_left.mpr fun _ hp hq => by
    cast_linarith only [hac, (clauseBridge_support hp).2.2, (clauseBridge_support hq).2.1]

/-- Clause-arm contacts with the host connector are at its exit and entry ports. -/
theorem clauseBridge_arm_contact {a c : ℕ} {literal : Fin 3} {upper : Bool}
    {p : ℝ × ℝ} (hp : p ∈ support (clauseBridge a))
    (hq : p ∈ support (clauseArm c literal upper)) :
    ((c = a ∧ literal.val = 2 ∧ upper = true) ∨
      (c = a + 1 ∧ literal.val = 0 ∧ upper = false)) ∧
      p = realPoint (-1, laneHeight (3 * c + literal.val) upper) := by
  obtain ⟨hx, hlo, hhi⟩ := clauseBridge_support hp
  have hy := (clauseArm_support hq).1
  have ha : 60 * a + 51 ≤ laneHeight (3 * c + literal.val) upper := by exact_mod_cast hy ▸ hlo
  have hb : laneHeight (3 * c + literal.val) upper ≤ 60 * a + 68 := by exact_mod_cast hy ▸ hhi
  refine ⟨?_, Prod.ext (by simpa [realPoint] using hx) hy⟩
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
    IsOrthogonal (clauseTurn last) ∧ IsSimple (clauseTurn last) :=
  threeSides_valid (by decide) (by omega)

/-- The upper turn starts at the final cap exit and ends at the first relay entry. -/
theorem clauseTurn_endpoints (c : ℕ) :
    (clauseTurn c).head? = some (-1, (laneHeight (3 * c + 2) true : ℤ)) ∧
      (clauseTurn c).getLast? = some (relayPoint 0 (3 * c + 2) true) := by
  have h : (laneHeight (3 * c + 2) true : ℤ) = 60 * (c : ℤ) + 51 := by
    simp only [laneHeight, ite_true]
    omega
  simp [clauseTurn, relayPoint, h]

/-- The turn from the last clause to the first column lies in the corridor above that clause. -/
theorem clauseTurn_support {last : ℕ} {p : ℝ × ℝ}
    (hp : p ∈ support (clauseTurn last)) :
    (p.1 = -1 ∨ p.1 = 46 ∨ p.2 = 60 * (last : ℝ) + 60) ∧
    (-1 ≤ p.1 ∧ p.1 ≤ 46) ∧
    (60 * (last : ℝ) + 51 ≤ p.2 ∧ p.2 ≤ 60 * (last : ℝ) + 60) := by
  obtain ⟨hx, ⟨hyl, hyr⟩, hshape⟩ := threeSides_support (show (-1 : ℤ) ≤ 46 by decide) hp
  have hle : 60 * (last : ℝ) + 51 ≤ 60 * (last : ℝ) + 60 := by linarith
  simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_add, Int.cast_mul,
    Int.cast_natCast, min_eq_left hle, max_eq_right hle] at hx hyl hyr hshape
  exact ⟨hshape, hx, hyl, hyr⟩

/-- An earlier inter-clause bridge stays below the last clause's turn. -/
theorem clauseBridge_disjoint_turn {a c : ℕ} (earlier : a < c) :
    Disjoint (support (clauseBridge a)) (support (clauseTurn c)) :=
  Set.disjoint_left.mpr fun _ hp hq =>
    by cast_linarith only [earlier, (clauseBridge_support hp).2.2, (clauseTurn_support hq).2.2.1]

/-- The transfer above the last clause misses every relay tile. -/
theorem clauseTurn_disjoint_tile (F : Formula n)
    (j : Fin (columns F)) (i : Fin (column F j).length) {r : Route}
    (hr : r ∈ (placedTile F j i).routes) :
    Disjoint (support (clauseTurn (F.length - 1))) (support r) := by
  refine Set.disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨⟨hxlo, hxhi⟩, ⟨_, hyhi⟩⟩ := placedTile_support_bounds F j i hr hq
  rcases (clauseTurn_support hp).1 with hx | hx | hy
  · cast_linarith only [hx, hxlo]
  · cases eq : j.val with
    | zero =>
      simp only [eq, Nat.cast_zero] at hxhi
      linarith
    | succ k => cast_linarith only [eq, hx, hxlo]
  · have hpos := ((column F j)[i.val]).before_length_pos
    have hstep := columnLane_succ F j i
    have hend := columnLane_end_le F j i
    have hbound : 20 * columnLane F j (i.val + 1) - 1 < 60 * F.length := by omega
    rw [Nat.cast_sub (by omega : 1 ≤ F.length), Nat.cast_one] at hy
    cast_linarith only [hbound, hyhi, hy]

/-- A route in any clause cap can meet the turn only at the exit of the last clause. -/
theorem clauseTurn_cap_contact {last c : ℕ}
    {r : Route} (hr : r ∈ (placedClause c).routes) {p : ℝ × ℝ}
    (hp : p ∈ support (clauseTurn last)) (hq : p ∈ support r) :
    c = last ∧ p = realPoint ((clauseTurn last).headD (0, 0)) := by
  obtain ⟨shape, _, hlo, htop⟩ := clauseTurn_support hp
  obtain ⟨⟨_, hright⟩, hbottom, hhi⟩ := placedClause_band c hr hq
  have hc : c = last := le_antisymm
    (by
      by_contra! h
      cast_linarith only [h, hbottom, htop])
    (by
      by_contra! h
      cast_linarith only [h, hhi, hlo])
  subst c
  have hy : p.2 = 60 * (last : ℝ) + 51 := hhi.antisymm hlo
  have hx : p.1 = -1 :=
    shape.elim id (fun h => h.elim (fun h => by linarith) (fun h => by linarith))
  exact ⟨rfl, Prod.ext (by simpa [clauseTurn, realPoint] using hx)
    (by simpa [clauseTurn, realPoint] using hy)⟩

private theorem clauseTurn_laneHeight_eq {last lane : ℕ} {upper : Bool} {y : ℝ}
    (hy : y = (laneHeight lane upper : ℝ))
    (lo : 60 * (last : ℝ) + 51 ≤ y) (hi : y ≤ 60 * (last : ℝ) + 60) :
    lane = 3 * last + 2 ∧ upper = true ∧ y = 60 * (last : ℝ) + 51 := by
  have hlo : 60 * last + 51 ≤ laneHeight lane upper := by exact_mod_cast hy ▸ lo
  have hhi : laneHeight lane upper ≤ 60 * last + 60 := by exact_mod_cast hy ▸ hi
  obtain ⟨rfl, rfl⟩ : lane = 3 * last + 2 ∧ upper = true := by
    cases upper <;>
      simp only [laneHeight, Bool.false_eq_true, ite_false, ite_true,
        and_true, and_false] at hlo hhi ⊢ <;> omega
  exact ⟨rfl, rfl, hy.trans (clauseBridge_heights last).1⟩

/-- The upper transfer meets the clause arms only at the exit port of the last clause. -/
theorem clauseTurn_clauseArm_contact {last c : ℕ} {literal : Fin 3}
    {upper : Bool} {p : ℝ × ℝ}
    (hp : p ∈ support (clauseTurn last)) (hq : p ∈ support (clauseArm c literal upper)) :
    c = last ∧ literal.val = 2 ∧ upper = true ∧
      p = realPoint ((clauseTurn last).headD (0, 0)) := by
  obtain ⟨shape, _, low, high⟩ := clauseTurn_support hp
  obtain ⟨hy, _, hxr⟩ := clauseArm_support hq
  obtain ⟨hrow, rfl, hy'⟩ := clauseTurn_laneHeight_eq hy low high
  have hx : p.1 = -1 :=
    shape.elim id (fun h => h.elim (fun h => by linarith) (fun h => by linarith))
  exact ⟨by omega, by omega, rfl, Prod.ext (by simpa [clauseTurn, realPoint] using hx)
    (by simpa [clauseTurn, realPoint] using hy')⟩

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
      cast_linarith only [Nat.one_le_iff_ne_zero.mpr hne, hxlo, xhi]
  obtain ⟨rfl, rfl, hy'⟩ := clauseTurn_laneHeight_eq hy low high
  have hx : p.1 = 46 := shape.elim
    (fun hx => by
      cases east <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hxlo <;>
        cast_linarith only [hx, hxlo])
    (fun h => h.elim id fun ht => by linarith)
  exact ⟨hj, rfl, rfl, Prod.ext (by simpa [clauseTurn, realPoint] using hx)
    (by simpa [clauseTurn, realPoint] using hy')⟩

end Cslib.Complexity.Plesnik.Layout
