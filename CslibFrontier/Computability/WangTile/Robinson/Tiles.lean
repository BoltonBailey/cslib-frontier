/-
Copyright (c) 2026 lean-wang contributors, Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Stefan Langerman, GPT 5.5/5.6, Chris Henson
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WangTile.Basic
meta import Lean.Data.RArray

/-!
# Corrected Robinson tiles and their substitution

This module uses lean-wang's corrected transcription of the 104-tile Ollinger–Robinson
alphabet and its substitution. Its thin, thick and black layers contribute edge-colour digits
in bases 4, 4 and 2. The substitution replaces each tile by a matching square of four tiles,
preserves matching across adjacent squares, and reflects
matching of their boundaries. Thin-layer matching determines the parity phases of a tiling.

## Main definitions

* `Components` and `components`: the three layers of each of the 104 tiles.
* `tile` and `tileSet`: the edge-colour interpretation and finite palette.
* `childBlock`: the corrected Figure 16 substitution, with west/east coordinate first.
* `refineIndexGrid`, `iterateRefine`: simultaneous substitution of natural-coordinate grids.

## Main results

* `tile_components_injective`: distinct indices represent distinct Wang tiles.
* `child_horizontal`, `child_vertical`: each substitution square matches internally.
* `horizontal_iff_children`, `vertical_iff_children`: boundary matching is preserved and reflected.
* `thin_east`, `thin_north`: the forced neighboring thin-layer phases.

## References

The tile set originates in [Ollinger2008], as presented in [JeandelVanier2020], §3.2
(authors' manuscript pp. 22–26), Figures 13 and 16; the matching and recognition arguments
follow the corresponding steps of Proposition 8 on p. 24.

Prior formalization: [lean-wang](https://github.com/edemaine/lean-wang/tree/64268a3), revision
`64268a3`, the `Robinson.Closed104.Data`, `Figure16`, `Tiles` and `RedBoards` modules.
Here “corrected” identifies the transcription specified in its
[plan, lines 94–98](https://github.com/edemaine/lean-wang/blob/64268a3/plan.md#L94-L98):
the 104 triples of `figures/fig13-human.tsv` and the second thick-layer summand at `L2b`
with southeast entry `R1` rather than `R3` in the transcription of Figure 16(c).
Its numeric edge coding retains both boundary lanes and two colours in each thin/thick
layer, and one black-layer bit. Agreement with the printed figures is not checked in Lean;
the results concern the explicit palette and substitution below.
-/

public section
namespace Cslib.WangTile.Robinson

/-- The four thin-layer phases in the corrected Figure 13 alphabet. -/
inductive Thin where
  | a | b | c | d
  deriving DecidableEq

/-- The twenty thick-layer components in the corrected Figure 13 alphabet. -/
inductive Thick where
  | a | b | c | d | e | f | g | h | i | j | k | l | m | n | o | p | q | r | s | t
  deriving DecidableEq

/-- The five black-layer components in the corrected Figure 13 alphabet. -/
inductive Black where
  | a | b | c | d | e
  deriving DecidableEq

/-- A corrected Robinson tile's three superimposed component layers. -/
structure Components where
  /-- The thin-layer phase. -/
  thin : Thin
  /-- The thick-layer component. -/
  thick : Thick
  /-- The black-layer component. -/
  black : Black
  deriving DecidableEq

/-- Index in the corrected 104-tile alphabet, in Figure 13 order. -/
abbrev Index := Fin 104

private meta def quoteLookupTable : Lean.RArray Lean.Term → Lean.MacroM Lean.Term
  | .leaf entry => `(Lean.RArray.leaf $entry)
  | .branch index left right => do
    let pivot := Lean.Syntax.mkNumLit (toString index)
    `(Lean.RArray.branch $pivot $(← quoteLookupTable left) $(← quoteLookupTable right))

/-- Build a balanced table literal for kernel reduction in finite Robinson certificates.
Indices in the range of the literal select the corresponding source entry. -/
scoped macro "lookupTable![" xs:term,+ "]" : term => do
  let entries := xs.getElems
  if h : 0 < entries.size then
    quoteLookupTable (Lean.RArray.ofArray entries h)
  else
    Lean.Macro.throwError "expected a nonempty lookup table"

/-- The component triple of a tile in the corrected Figure 13 alphabet. -/
@[expose] def components (index : Index) : Components :=
  let table : Lean.RArray Components := lookupTable![
    ⟨.a, .b, .a⟩, ⟨.a, .c, .a⟩, ⟨.a, .a, .a⟩,
    ⟨.a, .d, .a⟩, ⟨.b, .b, .a⟩, ⟨.b, .c, .a⟩,
    ⟨.b, .a, .a⟩, ⟨.b, .d, .a⟩, ⟨.c, .m, .b⟩,
    ⟨.c, .m, .c⟩, ⟨.c, .i, .b⟩, ⟨.c, .i, .c⟩,
    ⟨.c, .t, .c⟩, ⟨.c, .e, .c⟩, ⟨.c, .j, .c⟩,
    ⟨.c, .h, .c⟩, ⟨.c, .l, .b⟩, ⟨.c, .f, .b⟩,
    ⟨.c, .r, .b⟩, ⟨.c, .g, .b⟩, ⟨.c, .o, .b⟩,
    ⟨.c, .o, .c⟩, ⟨.c, .k, .b⟩, ⟨.c, .k, .c⟩,
    ⟨.c, .n, .b⟩, ⟨.c, .n, .c⟩, ⟨.c, .q, .b⟩,
    ⟨.c, .q, .c⟩, ⟨.c, .p, .b⟩, ⟨.c, .p, .c⟩,
    ⟨.c, .s, .b⟩, ⟨.c, .s, .c⟩, ⟨.a, .m, .b⟩,
    ⟨.a, .m, .c⟩, ⟨.a, .i, .b⟩, ⟨.a, .i, .c⟩,
    ⟨.a, .t, .c⟩, ⟨.a, .e, .c⟩, ⟨.a, .j, .c⟩,
    ⟨.a, .h, .c⟩, ⟨.a, .l, .b⟩, ⟨.a, .f, .b⟩,
    ⟨.a, .r, .b⟩, ⟨.a, .g, .b⟩, ⟨.a, .o, .b⟩,
    ⟨.a, .o, .c⟩, ⟨.a, .k, .b⟩, ⟨.a, .k, .c⟩,
    ⟨.a, .n, .b⟩, ⟨.a, .n, .c⟩, ⟨.a, .q, .b⟩,
    ⟨.a, .q, .c⟩, ⟨.a, .p, .b⟩, ⟨.a, .p, .c⟩,
    ⟨.a, .s, .b⟩, ⟨.a, .s, .c⟩, ⟨.d, .t, .d⟩,
    ⟨.d, .t, .e⟩, ⟨.d, .e, .d⟩, ⟨.d, .j, .d⟩,
    ⟨.d, .j, .e⟩, ⟨.d, .h, .e⟩, ⟨.d, .l, .d⟩,
    ⟨.d, .l, .e⟩, ⟨.d, .f, .d⟩, ⟨.d, .r, .d⟩,
    ⟨.d, .r, .e⟩, ⟨.d, .g, .e⟩, ⟨.d, .o, .d⟩,
    ⟨.d, .o, .e⟩, ⟨.d, .k, .d⟩, ⟨.d, .n, .d⟩,
    ⟨.d, .n, .e⟩, ⟨.d, .q, .e⟩, ⟨.d, .p, .d⟩,
    ⟨.d, .p, .e⟩, ⟨.d, .s, .d⟩, ⟨.d, .m, .d⟩,
    ⟨.d, .m, .e⟩, ⟨.d, .i, .e⟩, ⟨.a, .t, .d⟩,
    ⟨.a, .t, .e⟩, ⟨.a, .e, .d⟩, ⟨.a, .j, .d⟩,
    ⟨.a, .j, .e⟩, ⟨.a, .h, .e⟩, ⟨.a, .l, .d⟩,
    ⟨.a, .l, .e⟩, ⟨.a, .f, .d⟩, ⟨.a, .r, .d⟩,
    ⟨.a, .r, .e⟩, ⟨.a, .g, .e⟩, ⟨.a, .o, .d⟩,
    ⟨.a, .o, .e⟩, ⟨.a, .k, .d⟩, ⟨.a, .n, .d⟩,
    ⟨.a, .n, .e⟩, ⟨.a, .q, .e⟩, ⟨.a, .p, .d⟩,
    ⟨.a, .p, .e⟩, ⟨.a, .s, .d⟩, ⟨.a, .m, .d⟩,
    ⟨.a, .m, .e⟩, ⟨.a, .i, .e⟩
  ]
  table.get index.val

/-- Superimpose thin, thick and black edge digits with weights 1, 4 and 16. -/
@[expose] def tile (layers : Components) : WangTile :=
  let thin : WangTile := match layers.thin with
    | .a => ⟨1, 2, 2, 1⟩
    | .b => ⟨3, 0, 0, 3⟩
    | .c => ⟨0, 3, 1, 2⟩
    | .d => ⟨2, 1, 3, 0⟩
  let thick : WangTile := match layers.thick with
    | .a => ⟨2, 1, 3, 0⟩
    | .b => ⟨1, 2, 2, 1⟩
    | .c => ⟨0, 3, 1, 2⟩
    | .d => ⟨3, 0, 0, 3⟩
    | .e => ⟨1, 1, 1, 1⟩
    | .f => ⟨0, 0, 1, 1⟩
    | .g => ⟨0, 0, 0, 0⟩
    | .h => ⟨1, 1, 0, 0⟩
    | .i => ⟨3, 3, 0, 0⟩
    | .j => ⟨1, 1, 3, 3⟩
    | .k => ⟨2, 2, 1, 1⟩
    | .l => ⟨0, 0, 2, 2⟩
    | .m => ⟨3, 3, 3, 3⟩
    | .n => ⟨2, 2, 3, 3⟩
    | .o => ⟨2, 2, 2, 2⟩
    | .p => ⟨3, 3, 2, 2⟩
    | .q => ⟨2, 2, 0, 0⟩
    | .r => ⟨0, 0, 3, 3⟩
    | .s => ⟨3, 3, 1, 1⟩
    | .t => ⟨1, 1, 2, 2⟩
  let black : WangTile := match layers.black with
    | .a => ⟨0, 1, 1, 0⟩
    | .b => ⟨1, 0, 0, 0⟩
    | .c => ⟨1, 0, 1, 1⟩
    | .d => ⟨1, 1, 0, 1⟩
    | .e => ⟨0, 0, 0, 1⟩
  ⟨thin.top + 4 * thick.top + 16 * black.top,
    thin.bottom + 4 * thick.bottom + 16 * black.bottom,
    thin.left + 4 * thick.left + 16 * black.left,
    thin.right + 4 * thick.right + 16 * black.right⟩

/-- The 104 corrected tiles, with the component alphabet's order retained. -/
def tileSet : List WangTile :=
  (List.finRange 104).map fun index => tile (components index)

/-- Palette membership is witnessed by an index in the corrected alphabet. -/
theorem mem_tileSet {t : WangTile} :
    t ∈ tileSet ↔ ∃ index : Index, tile (components index) = t := by
  simp [tileSet]

/-- Every indexed corrected tile belongs to the concrete palette. -/
theorem tile_components_mem (index : Index) : tile (components index) ∈ tileSet :=
  mem_tileSet.mpr ⟨index, rfl⟩

/-- The corrected Figure 16 substitution; `x = 0` is west and `y = 0` is south.
The 416 entries flatten lean-wang's layer rules `phiL1Star`, `phiL2Component1`,
`phiL2Component2` and `phiL3` at the revision cited in the module documentation. -/
@[expose] def childBlock (parent : Index) (x y : Fin 2) : Index :=
  match y.val, x.val with
  | 0, 0 =>
    (lookupTable![
      (0 : Index), 1, 2, 3, 0, 1, 2, 3, 32, 33, 34, 35, 36, 37, 38, 39,
      40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55,
      32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
      48, 49, 50, 51, 52, 53, 54, 55, 80, 81, 82, 83, 84, 85, 86, 87,
      88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103,
      80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
      96, 97, 98, 99, 100, 101, 102, 103
    ]).get parent.val
  | 0, _ =>
    (lookupTable![
      (22 : Index), 20, 26, 24, 17, 16, 19, 18, 8, 9, 10, 11, 29, 31, 9, 11,
      28, 30, 8, 10, 28, 29, 30, 31, 8, 9, 10, 11, 28, 29, 30, 31,
      24, 25, 26, 27, 21, 23, 25, 27, 20, 22, 24, 26, 20, 21, 22, 23,
      24, 25, 26, 27, 20, 21, 22, 23, 12, 12, 13, 14, 14, 15, 12, 12,
      13, 14, 14, 15, 12, 12, 13, 14, 14, 15, 12, 12, 13, 14, 14, 15,
      21, 21, 23, 25, 25, 27, 21, 21, 23, 25, 25, 27, 21, 21, 23, 25,
      25, 27, 21, 21, 23, 25, 25, 27
    ]).get parent.val
  | _, 0 =>
    (lookupTable![
      (57 : Index), 63, 69, 75, 61, 67, 73, 79, 76, 76, 76, 76, 58, 58, 58, 58,
      64, 64, 64, 64, 70, 70, 70, 70, 70, 70, 70, 70, 76, 76, 76, 76,
      74, 74, 74, 74, 56, 56, 56, 56, 62, 62, 62, 62, 68, 68, 68, 68,
      68, 68, 68, 68, 74, 74, 74, 74, 59, 60, 59, 59, 60, 60, 65, 66,
      65, 65, 66, 66, 71, 72, 71, 71, 72, 72, 77, 78, 77, 77, 78, 78,
      56, 57, 56, 56, 57, 57, 62, 63, 62, 62, 63, 63, 68, 69, 68, 68,
      69, 69, 74, 75, 74, 74, 75, 75
    ]).get parent.val
  | _, _ =>
    (lookupTable![
      (4 : Index), 4, 4, 4, 7, 7, 7, 7, 5, 5, 5, 5, 5, 5, 5, 5,
      5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5,
      4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
      4, 4, 4, 4, 4, 4, 4, 4, 6, 6, 6, 6, 6, 6, 6, 6,
      6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6,
      4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4,
      4, 4, 4, 4, 4, 4, 4, 4
    ]).get parent.val

/-- Simultaneous substitution of an index grid at the quotient and parity coordinates. -/
@[expose] def refineIndexGrid (grid : Nat → Nat → Index) (x y : Nat) : Index :=
  childBlock (grid (x / 2) (y / 2))
    ⟨x % 2, Nat.mod_lt _ (by decide)⟩ ⟨y % 2, Nat.mod_lt _ (by decide)⟩

/-- Substitution at an arbitrary child position. -/
@[simp] theorem refineIndexGrid_child (grid : Nat → Nat → Index) (x y : Nat)
    (dx dy : Fin 2) :
    refineIndexGrid grid (2 * x + dx) (2 * y + dy) = childBlock (grid x y) dx dy := by
  simp only [refineIndexGrid, show (2 * x + dx) / 2 = x by omega,
    show (2 * y + dy) / 2 = y by omega, show (2 * x + dx) % 2 = dx by omega,
    show (2 * y + dy) % 2 = dy by omega]

/-- Iterate simultaneous substitution. -/
@[expose] def iterateRefine : Nat → (Nat → Nat → Index) → Nat → Nat → Index
  | 0, grid => grid
  | level + 1, grid => refineIndexGrid (iterateRefine level grid)

/-- Refining in two successive stages adds their depths. -/
theorem iterateRefine_add (m n : ℕ) (g : ℕ → ℕ → Index) :
    iterateRefine m (iterateRefine n g) = iterateRefine (m + n) g := by
  induction m <;> simp only [iterateRefine, Nat.zero_add, Nat.succ_add, *]

/-- The substituted block below the origin depends only on the root tile. -/
theorem iterateRefine_eq_of_root_eq {g h : ℕ → ℕ → Index} (eq : g 0 0 = h 0 0) (depth : ℕ) :
    ∀ x y, x < 2 ^ depth → y < 2 ^ depth →
      iterateRefine depth g x y = iterateRefine depth h x y := by
  induction depth with
  | zero =>
    intro x y hx hy
    simp only [pow_zero, Nat.lt_one_iff] at hx hy
    simp only [iterateRefine, hx, hy, eq]
  | succ depth ih =>
    intro x y hx hy
    rw [pow_succ] at hx hy
    simp only [iterateRefine, refineIndexGrid, ih (x / 2) (y / 2) (by omega) (by omega)]

/-- The thin-layer phase immediately east of a given phase. -/
@[expose] def phaseEast : Thin → Thin
  | .a => .c | .b => .d | .c => .a | .d => .b

/-- The thin-layer phase immediately north of a given phase. -/
@[expose] def phaseNorth : Thin → Thin
  | .a => .d | .b => .c | .c => .b | .d => .a

private def thinEq : Thin → Thin → Bool
  | .a, .a => true | .b, .b => true | .c, .c => true | .d, .d => true
  | _, _ => false

private theorem thinEq_iff (x y : Thin) : thinEq x y = true ↔ x = y := by
  cases x <;> cases y <;> decide

private structure TileSummary where
  idx : Nat
  top : Nat
  bottom : Nat
  left : Nat
  right : Nat
  thin : Thin
  c10r : Nat
  c11r : Nat
  c01t : Nat
  c11t : Nat
  c00l : Nat
  c01l : Nat
  c00b : Nat
  c10b : Nat

private def mkTileSummary (i : Index) : TileSummary :=
  let c := components i
  let t := tile c
  let c00 := tile (components (childBlock i 0 0))
  let c10 := tile (components (childBlock i 1 0))
  let c01 := tile (components (childBlock i 0 1))
  let c11 := tile (components (childBlock i 1 1))
  ⟨i.val, t.top, t.bottom, t.left, t.right, c.thin,
    c10.right, c11.right, c01.top, c11.top, c00.left, c01.left, c00.bottom, c10.bottom⟩

private def checkInternal (i : Index) : Bool :=
  let c00 := tile (components (childBlock i 0 0))
  let c10 := tile (components (childBlock i 1 0))
  let c01 := tile (components (childBlock i 0 1))
  let c11 := tile (components (childBlock i 1 1))
  Nat.beq c00.top c01.bottom && Nat.beq c10.top c11.bottom &&
    Nat.beq c00.right c10.left && Nat.beq c01.right c11.left

private def checkPair (x y : TileSummary) : Bool :=
  let h := Nat.beq x.right y.left
  let v := Nat.beq x.top y.bottom
  (h == (Nat.beq x.c10r y.c00l && Nat.beq x.c11r y.c01l)) &&
    (!h || thinEq y.thin (phaseEast x.thin)) &&
    (v == (Nat.beq x.c01t y.c00b && Nat.beq x.c11t y.c10b)) &&
    (!v || thinEq y.thin (phaseNorth x.thin)) &&
    (!(Nat.beq x.top y.top && Nat.beq x.bottom y.bottom &&
       Nat.beq x.left y.left && Nat.beq x.right y.right) || Nat.beq x.idx y.idx)

private def tileSummaries : List TileSummary :=
  (List.finRange 104).map mkTileSummary

private theorem internal_checked : (List.finRange 104).all checkInternal = true := by
  decide +kernel

private theorem pairs_checked :
    tileSummaries.all (fun x => tileSummaries.all (checkPair x)) = true := by
  decide +kernel

private theorem checkInternal_all (i : Index) :
    (∀ x : Fin 2, (tile (components (childBlock i x 0))).top =
      (tile (components (childBlock i x 1))).bottom) ∧
    (∀ y : Fin 2, (tile (components (childBlock i 0 y))).right =
      (tile (components (childBlock i 1 y))).left) := by
  have h := List.all_eq_true.mp internal_checked i (List.mem_finRange i)
  simp only [checkInternal, Bool.and_eq_true, Nat.beq_eq, and_assoc] at h
  exact ⟨fun | ⟨0, _⟩ => h.1 | ⟨1, _⟩ => h.2.1, fun | ⟨0, _⟩ => h.2.2.1 | ⟨1, _⟩ => h.2.2.2⟩

private theorem checkPair_all (i j : Index) :
    ((tile (components i)).right = (tile (components j)).left ↔
      ∀ y : Fin 2, (tile (components (childBlock i 1 y))).right =
        (tile (components (childBlock j 0 y))).left) ∧
    ((tile (components i)).right = (tile (components j)).left →
      (components j).thin = phaseEast (components i).thin) ∧
    ((tile (components i)).top = (tile (components j)).bottom ↔
      ∀ x : Fin 2, (tile (components (childBlock i x 1))).top =
        (tile (components (childBlock j x 0))).bottom) ∧
    ((tile (components i)).top = (tile (components j)).bottom →
      (components j).thin = phaseNorth (components i).thin) ∧
    (tile (components i) = tile (components j) → i = j) := by
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp pairs_checked _ (List.mem_map_of_mem (List.mem_finRange i)))
    _ (List.mem_map_of_mem (List.mem_finRange j))
  simp only [checkPair, mkTileSummary, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_iff_eq, Nat.beq_eq, thinEq_iff] at h
  obtain ⟨⟨⟨⟨hh, hte⟩, hv⟩, htn⟩, hinj⟩ := h
  refine ⟨?_, fun hm => hte.resolve_left (by simp [hm]),
    ?_, fun hm => htn.resolve_left (by simp [hm]),
    fun heq => Fin.ext (hinj.resolve_left (by simp [heq]))⟩
  · rw [← Nat.beq_eq, hh, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq]
    exact ⟨fun ⟨h0, h1⟩ => fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1, fun h => ⟨h 0, h 1⟩⟩
  · rw [← Nat.beq_eq, hv, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq]
    exact ⟨fun ⟨h0, h1⟩ => fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1, fun h => ⟨h 0, h 1⟩⟩

/-- Distinct alphabet indices represent distinct Wang tiles. -/
theorem tile_components_injective : Function.Injective (fun i : Index => tile (components i)) :=
  fun i j => (checkPair_all i j).2.2.2.2

/-- Children in each row of a substituted tile match horizontally. -/
theorem child_horizontal (parent : Index) (y : Fin 2) :
    (tile (components (childBlock parent 0 y))).right =
      (tile (components (childBlock parent 1 y))).left :=
  (checkInternal_all parent).2 y

/-- Children in each column of a substituted tile match vertically. -/
theorem child_vertical (parent : Index) (x : Fin 2) :
    (tile (components (childBlock parent x 0))).top =
      (tile (components (childBlock parent x 1))).bottom :=
  (checkInternal_all parent).1 x

/-- Parent tiles match horizontally exactly when both substitution boundary edges match. -/
theorem horizontal_iff_children (left right : Index) :
    (tile (components left)).right = (tile (components right)).left ↔
      ∀ y : Fin 2, (tile (components (childBlock left 1 y))).right =
        (tile (components (childBlock right 0 y))).left :=
  (checkPair_all left right).1

/-- Parent tiles match vertically exactly when both substitution boundary edges match. -/
theorem vertical_iff_children (lower upper : Index) :
    (tile (components lower)).top = (tile (components upper)).bottom ↔
      ∀ x : Fin 2, (tile (components (childBlock lower x 1))).top =
        (tile (components (childBlock upper x 0))).bottom :=
  (checkPair_all lower upper).2.2.1

/-- Horizontal matching determines the eastern tile's thin-layer phase. -/
theorem thin_east {left right : Index}
    (matching : (tile (components left)).right = (tile (components right)).left) :
    (components right).thin = phaseEast (components left).thin :=
  (checkPair_all left right).2.1 matching

/-- Vertical matching determines the northern tile's thin-layer phase. -/
theorem thin_north {lower upper : Index}
    (matching : (tile (components lower)).top = (tile (components upper)).bottom) :
    (components upper).thin = phaseNorth (components lower).thin :=
  (checkPair_all lower upper).2.2.2.1 matching

/-- Two eastward phase steps return to the original phase. -/
@[simp] theorem phaseEast_involutive (phase : Thin) : phaseEast (phaseEast phase) = phase := by
  cases phase <;> rfl

/-- Two northward phase steps return to the original phase. -/
@[simp] theorem phaseNorth_involutive (phase : Thin) : phaseNorth (phaseNorth phase) = phase := by
  cases phase <;> rfl

end Cslib.WangTile.Robinson
