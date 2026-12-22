/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Set.Basic

/-!
# Contiguous blocks of shared memory

## Main results

`Block.mem_range_cell` identifies the addresses with a half-open interval.
`Block.cells_subset_of_bounds` turns bounds on endpoints into inclusion of address sets.
-/

public section

namespace Cslib.PRAM

/-- A contiguous block of `n` words in an `M`-word memory. -/
structure Block (n M : ℕ) where
  /-- The first address of the block. -/
  base : ℕ
  /-- The exclusive end of the block fits in memory. -/
  bounds : base + n ≤ M

/-- The address of an entry in the block. -/
@[expose]
def Block.cell {n M : ℕ} (block : Block n M) (i : Fin n) : Fin M :=
  ⟨block.base + i.val, (Nat.add_lt_add_left i.isLt _).trans_le block.bounds⟩

variable {n M : ℕ}

/-- Different entries of a contiguous block have different addresses. -/
theorem Block.cell_injective (block : Block n M) : Function.Injective block.cell := by
  intro i j h
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val h)

/-- An entry's address lies in its block's half-open interval. -/
theorem Block.cell_bounds (block : Block n M) (i : Fin n) :
    block.base ≤ (block.cell i).val ∧ (block.cell i).val < block.base + n :=
  ⟨Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩

/-- The cells of a block form its half-open address interval. -/
theorem Block.mem_range_cell (block : Block n M) (address : Fin M) :
    address ∈ Set.range block.cell ↔
      block.base ≤ address.val ∧ address.val < block.base + n := by
  constructor
  · rintro ⟨i, rfl⟩
    exact block.cell_bounds i
  · rintro ⟨lo, hi⟩
    exact ⟨⟨address.val - block.base, by omega⟩, Fin.ext (Nat.add_sub_of_le lo)⟩

/-- A subinterval gives a subset of the cells, including for an empty inner block. -/
theorem Block.cells_subset_of_bounds {a b : ℕ} {small : Block a M} {large : Block b M}
    (starts : large.base ≤ small.base) (ends : small.base + a ≤ large.base + b) :
    Set.range small.cell ⊆ Set.range large.cell := by
  intro address mem
  obtain ⟨lo, hi⟩ := (small.mem_range_cell address).mp mem
  exact (large.mem_range_cell address).mpr ⟨starts.trans lo, hi.trans_le ends⟩

/-- Contiguous blocks with ordered, non-overlapping address ranges have disjoint cells. -/
theorem Block.cells_disjoint_of_before {n k M : ℕ} {left : Block n M} {right : Block k M}
    (before : left.base + n ≤ right.base) :
    Disjoint (Set.range left.cell) (Set.range right.cell) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨i, rfl⟩ ⟨j, eq⟩
  exact ((left.cell_bounds i).2.trans_le before).not_ge (eq ▸ (right.cell_bounds j).1)

/-- A contiguous block cannot occupy more words than the whole memory. -/
theorem Block.length_le (block : Block n M) : n ≤ M :=
  (Nat.le_add_left _ _).trans block.bounds

end Cslib.PRAM
