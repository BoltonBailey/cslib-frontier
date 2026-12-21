/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.RowAdjacency

/-!
# Bit packing for chronological configuration rows

Each row stores the status and value before the registers, in the order given by
`Column.index`. The equivalence `rowBits` interprets a Boolean witness as a row for each tick.
The block equations recover individual rows and their columns at any word width.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency

/-- Physical order of the status, value and register word columns. -/
@[expose] def columnAt {r : ℕ} : Fin (r + 2) → Column r :=
  Fin.cases .status (Fin.cases .value Column.reg)

private def columnEquiv (r : ℕ) : Fin (r + 2) ≃ Column r where
  toFun := columnAt
  invFun c := ⟨c.index, by cases c <;> simp [Column.index]⟩
  left_inv i := by
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun b => ?_) j) i <;>
      rfl
  right_inv c := by
    cases c <;> rfl

/-- Every configuration column occurs among the physical word positions. -/
theorem columnAt_surjective {r : ℕ} : Function.Surjective (columnAt (r := r)) :=
  (columnEquiv r).surjective

/-- All guessed chronological configurations as one Boolean witness, with status, value
and register words stored in order. The encoding is bijective at every width. -/
def rowBits (r k t : ℕ) : BitString (t * ((r + 2) * k)) ≃ (Fin t → Column r → Fin (2 ^ k)) :=
  BitString.blocksEquiv.trans (Equiv.piCongrRight fun _ => BitString.blocksEquiv.trans
    (Equiv.arrowCongr (columnEquiv r) (BitString.equivFin k)))

/-- A single row packed in status, value and register order. -/
@[expose] def packedRow {r k : ℕ} (y : Column r → Fin (2 ^ k)) : BitString ((r + 2) * k) :=
  BitString.blocksEquiv.symm (fun i => (BitString.equivFin k).symm (y (columnAt i)))

/-- Cutting the Boolean row witness yields exactly these packed configuration blocks. -/
theorem block_rowBits_symm {r k t : ℕ} (ys : Fin t → Column r → Fin (2 ^ k)) (j : Fin t) :
    BitString.block ((rowBits r k t).symm ys) j = packedRow (ys j) := by
  simp [rowBits, packedRow, columnEquiv, Equiv.arrowCongr, Function.comp_def]

/-- Each packed word selects the corresponding canonical configuration column. -/
theorem block_packedRow {r k : ℕ} (y : Column r → Fin (2 ^ k)) (i : Fin (r + 2)) :
    BitString.block (packedRow y) i = (BitString.equivFin k).symm (y (columnAt i)) :=
  congrFun (BitString.block_blocksEquiv_symm (fun j =>
    (BitString.equivFin k).symm (y (columnAt j)))) i

end Cslib.WordRAM.RegisterTrace.Compiler.RowAdjacency

end
