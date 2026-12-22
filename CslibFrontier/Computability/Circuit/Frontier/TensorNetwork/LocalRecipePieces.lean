/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipe

/-!
# Resolving pieces of a prepared field

A `Piece` reads a hidden or received interval, inserts zero bits or slices the
concatenation of direct fields. The expansion `fieldSrc` resolves references only
one level deep. A slice contributes nothing when computing a direct field.

The lemmas `Piece.readAll_hid`, `Piece.readAll_recv` and `Piece.readAll_zero` describe
direct reads. `Piece.readAll_slice` and `readAll_fieldSrc` describe composite reads.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

/-- One piece of a prepared field. -/
inductive Piece
  /-- `w` hidden bits starting at `off`. -/
  | hid (off w : ℕ)
  /-- `w` received bits starting at `off`. -/
  | recv (off w : ℕ)
  /-- `w` zero bits. -/
  | zero (w : ℕ)
  /-- `w` bits starting at `off` of the concatenation of the direct fields `ks`. -/
  | slice (ks : List ℕ) (off w : ℕ)

namespace Piece

/-- The sources of a direct piece. A slice reads nothing directly. -/
def direct : Piece → List Src
  | .hid off w => (List.range w).map fun i => .hid (off + i)
  | .recv off w => (List.range w).map fun i => .recv (off + i)
  | .zero w => List.replicate w (.const false)
  | .slice .. => []

end Piece

/-- The direct sources of field `k`: slices inside it are ignored. -/
def baseField (fields : List (List Piece)) (k : ℕ) : List Src :=
  (fields.getD k []).flatMap Piece.direct

/-- The sources of one piece, with slices read from the direct fields. -/
def Piece.resolve (fields : List (List Piece)) : Piece → List Src
  | .slice ks off w => ((ks.flatMap (baseField fields)).drop off).take w
  | p => p.direct

/-- The sources of a field given by its pieces. -/
def fieldSrc (fields : List (List Piece)) (pieces : List Piece) : List Src :=
  pieces.flatMap (Piece.resolve fields)

section Reads

variable (env : Env) (fields : List (List Piece))

private theorem read_interval (xs : List Bool) {off w : ℕ} (h : off + w ≤ xs.length) :
    (List.range w).map (fun i => xs.getD (off + i) false) = (xs.drop off).take w := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_take, List.length_drop]
    omega
  · intro i hi hj
    rw [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
    simp [List.getElem?_eq_getElem (show off + i < xs.length by
      simp only [List.length_map, List.length_range] at hi
      omega)]

theorem Piece.readAll_hid {off w : ℕ} (h : off + w ≤ env.1.length) :
    Src.readAll env (Piece.hid off w).direct = (env.1.drop off).take w := by
  rw [Src.readAll, direct, List.map_map]
  exact read_interval env.1 h

theorem Piece.readAll_recv {off w : ℕ} (h : off + w ≤ env.2.length) :
    Src.readAll env (Piece.recv off w).direct = (env.2.drop off).take w := by
  rw [Src.readAll, direct, List.map_map]
  exact read_interval env.2 h

theorem Piece.readAll_zero (w : ℕ) :
    Src.readAll env (Piece.zero w).direct = List.replicate w false := by
  simp [Src.readAll, direct, Src.read]

theorem Piece.readAll_slice (ks : List ℕ) (off w : ℕ) :
    Src.readAll env ((Piece.slice ks off w).resolve fields) =
      ((ks.flatMap fun k => Src.readAll env (baseField fields k)).drop off).take w := by
  simp only [resolve, Src.readAll, List.map_take, List.map_drop, List.map_flatMap]

theorem readAll_fieldSrc (pieces : List Piece) :
    Src.readAll env (fieldSrc fields pieces) =
      pieces.flatMap fun p => Src.readAll env (p.resolve fields) := by
  simp only [fieldSrc, Src.readAll, List.map_flatMap]

end Reads

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
