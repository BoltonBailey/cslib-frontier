/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionBitCharge
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionSize
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords
public import CslibFrontier.Computability.WordRAM.SplitFieldStream

/-!
# Public register rows and packing cost of an iteration

Each visit consumes one row for the two field packers. The source advances
in bits and each destination advances by its own number of packed words.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.BitInput

open WordRAM

variable {K D : Type} [Fintype D] (T : BlockTables K D) (growth r : ℕ)

/-- The two banks of each visit, in execution order, with no dependence on candidate bits. -/
@[expose] def rows : (k : ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → Fin k → Fin 28 → ℕ
  | 0, _, _, _, _, _ => Fin.elim0
  | k + 1, n, W, src, g, raw =>
    let s := T.inputLanes r k
    let m := guessRows T.port s T.degrees n * 8
    let z := T.nextBases n * 2 ^ s * Fintype.card D
    let b := stageBits growth W
    Fin.cons (PackedFieldStream.splitInitial src g raw m z b 0).regs
      (rows k (T.nextBases n) (growth * (W + 1)) (src + (m + z) * b) (g + m) (raw + z))

/-- Reading the flat schedule is exactly reading the initial split packer registers
and then the residual schedule at the three advanced addresses. -/
theorem realizes_rows_succ (k n W src g raw cfg : ℕ) (mem : ℕ → ℕ) :
    let s := T.inputLanes r k
    let m := guessRows T.port s T.degrees n * 8
    let z := T.nextBases n * 2 ^ s * Fintype.card D
    let b := stageBits growth W
    let tail := rows T growth r k (T.nextBases n) (growth * (W + 1))
      (src + (m + z) * b) (g + m) (raw + z)
    (Block.mk cfg _).Realizes mem (matrixWords (Equiv.refl _) (Equiv.refl _)
      (rows T growth r (k + 1) n W src g raw)) ↔
    (Block.mk cfg 28).Realizes mem (PackedFieldStream.splitInitial src g raw m z b mem).regs ∧
      (Block.mk (cfg + 28) _).Realizes mem (matrixWords (Equiv.refl _) (Equiv.refl _) tail) := by
  intro s m z b tail
  rw [realizes_matrixWords_iff, realizes_matrixWords_iff, Fin.forall_fin_succ]
  simp only [rows, Equiv.refl_apply, Fin.val_zero, Nat.zero_mul, Nat.add_zero,
    Fin.cons_zero, Fin.val_succ, Nat.succ_mul, Fin.cons_succ, Block.Realizes, Block.read,
    ← Nat.add_assoc, Nat.add_right_comm cfg _ 28]
  rfl

/-- Sum of the bit, word and setup charges of all the packing loops. -/
@[expose] def cost (k n W : ℕ) := 11 * guessBitCharge T growth r k n W +
  16 * (guessSize T r k n + indexSize T r k n) + 4 * k

/-- The charge splits exactly at the first call of PackedFieldStream.exec_split. -/
theorem cost_succ (k n W : ℕ) :
    let s := T.inputLanes r k
    let m := guessRows T.port s T.degrees n * 8
    let z := T.nextBases n * 2 ^ s * Fintype.card D
    cost T growth r (k + 1) n W = (m + z) * (11 * stageBits growth W + 16) + 4 +
      cost T growth r k (T.nextBases n) (growth * (W + 1)) := by
  simp only [cost, guessBitCharge, guessSize, indexSize]
  ring

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.BitInput
