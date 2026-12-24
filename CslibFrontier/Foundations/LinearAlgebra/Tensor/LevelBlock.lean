/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate (Mathlib, bilinear complexity: blocks of a tensor at level triples)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic

/-!
# Blocks of a tensor at a level triple

Given level functions `lx : X → I`, `ly : Y → J`, `lz : Z → L` on the three index types of a
tensor `T`, the *block* of `T` at a level triple `s : I × J × L` (`Cslib.Tensor.levelBlock`) keeps
the coefficients of `T` at the index triples whose levels are `s` and replaces the others by `0`.
This is the zeroing-out by blocks of the laser method
([Coppersmith and Winograd][CoppersmithWinograd1990], §7, p. 262, where the blocks are indexed by
superscripts). The level functions may take values in any types with decidable equality.

## Main definitions

* `Cslib.Tensor.levelBlock`: the block of a tensor at a level triple.

## Main results

* `Cslib.Tensor.swap12_levelBlock`: exchanging the first two legs of a block gives the block of
  the exchanged tensor at the exchanged level triple.

## References

* [D. Coppersmith, S. Winograd, *Matrix multiplication via arithmetic
  progressions*][CoppersmithWinograd1990], §7, p. 262
-/

public section

namespace Cslib.Tensor

/-- The block of `T` at the level triple `s`, for level functions `lx`, `ly`, `lz` on the three
index types: the coefficient at `(x, y, z)` is kept when `(lx x, ly y, lz z) = s` and replaced by
`0` otherwise (`levelBlock_apply`). The levels may take values in any types with decidable
equality. -/
def levelBlock {R X Y Z I J L : Type*} [Zero R] [DecidableEq I] [DecidableEq J]
    [DecidableEq L] (lx : X → I) (ly : Y → J) (lz : Z → L) (s : I × J × L)
    (T : Tensor R X Y Z) : Tensor R X Y Z :=
  fun x y z => if (lx x, ly y, lz z) = s then T x y z else 0

/-- The coefficient of the block of `T` at `s` at `(x, y, z)` is that of `T` when the level triple
of `(x, y, z)` is `s`, and `0` otherwise. -/
theorem levelBlock_apply {R X Y Z I J L : Type*} [Zero R] [DecidableEq I] [DecidableEq J]
    [DecidableEq L] (lx : X → I) (ly : Y → J) (lz : Z → L) (s : I × J × L)
    (T : Tensor R X Y Z) (x : X) (y : Y) (z : Z) :
    levelBlock lx ly lz s T x y z = if (lx x, ly y, lz z) = s then T x y z else 0 := by
  unfold levelBlock
  rfl

/-- A nonzero coefficient of `T` makes the block of `T` at its level triple nonzero. -/
theorem levelBlock_ne_zero_of_apply_ne_zero {R X Y Z I J L : Type*} [Zero R] [DecidableEq I]
    [DecidableEq J] [DecidableEq L] {lx : X → I} {ly : Y → J} {lz : Z → L} {T : Tensor R X Y Z}
    {x : X} {y : Y} {z : Z} (h : T x y z ≠ 0) : levelBlock lx ly lz (lx x, ly y, lz z) T ≠ 0 :=
  fun h0 => h (by
    simpa only [levelBlock_apply, ite_true, Pi.zero_apply] using
      congrFun (congrFun (congrFun h0 x) y) z)

/-- Exchanging the first two legs of the block of `T` at `(i, j, k)` gives the block of
`swap12 T` at `(j, i, k)`. -/
theorem swap12_levelBlock {R X Y Z I J L : Type*} [Zero R] [DecidableEq I] [DecidableEq J]
    [DecidableEq L] (lx : X → I) (ly : Y → J) (lz : Z → L) (i : I) (j : J) (k : L)
    (T : Tensor R X Y Z) :
    swap12 (levelBlock lx ly lz (i, j, k) T) = levelBlock ly lx lz (j, i, k) (swap12 T) := by
  funext y x z
  simp only [swap12_apply, levelBlock_apply, Prod.mk.injEq]
  exact if_congr (by tauto) rfl rfl

end Cslib.Tensor
