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

`rowsFrom` visits a sequence of position states.
Each visit consumes one row for the two field packers. The source advances
in bits and each destination advances by its own number of packed words.
The bound `cost_le` includes an arbitrary register loading cost per row.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.BitInput

open WordRAM

/-- Word counts and successor state for one visit of the packing schedule. -/
structure StepCounts where
  /-- Number of shrinking words packed into the first output array. -/
  guessWords : ℕ
  /-- Number of refresh indices packed into the second output array. -/
  indexWords : ℕ
  /-- State passed to the next visit, measured in bases or positions. -/
  nextState : ℕ

/-- Generate the register rows from a position state. Given the remaining
depth and current state, the step supplies the two word counts and next state. -/
@[expose] def rowsFrom (growth : ℕ) (step : ℕ → ℕ → StepCounts) :
    (k : ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → Fin k → Fin 28 → ℕ
  | 0, _, _, _, _, _ => Fin.elim0
  | k + 1, state, W, src, g, raw =>
    let counts := step k state
    let m := counts.guessWords
    let z := counts.indexWords
    let b := stageBits growth W
    Fin.cons (PackedFieldStream.splitInitial src g raw m z b 0).regs
      (rowsFrom growth step k counts.nextState (growth * (W + 1))
        (src + (m + z) * b) (g + m) (raw + z))

variable {K D : Type} [Fintype D] (T : BlockTables K D) (growth r : ℕ)

/-- The two banks of each visit, using the base count as the state. -/
@[expose] def rows : (k : ℕ) → ℕ → ℕ → ℕ → ℕ → ℕ → Fin k → Fin 28 → ℕ :=
  rowsFrom growth fun k n =>
    let s := T.inputLanes r k
    { guessWords := guessRows T.port s T.degrees n * 8
      indexWords := T.nextBases n * 2 ^ s * Fintype.card D
      nextState := T.nextBases n }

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
  simp only [rows, rowsFrom, Equiv.refl_apply, Fin.val_zero, Nat.zero_mul, Nat.add_zero,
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

/-- The packing cost, including a fixed overhead per visit, is bounded uniformly
in the depth by the initial volume times a coefficient depending on the tables,
degree cap, growth, initial width and overhead. -/
theorem cost_le {d : ℕ} (degree : ∀ j ∈ T.degrees, 2 ^ j ≤ d)
    (factor : 2 ≤ divisor T.degrees) (k W overhead : ℕ) {n : ℕ} (hn : 0 < n) :
    let words := guessRows T.port 0 T.degrees 1 * 8 + T.nextBases 1 * Fintype.card D
    let bits := stageBits growth W + Nat.clog 2 (growth + 1)
    cost T growth r k n W + overhead * k ≤ n * 2 ^ T.inputLanes r k *
      (11 * (2 * words * bits) + 16 * (16 * d + Fintype.card D) + (4 + overhead)) := by
  intro words bits
  have visits := T.depth_lt_volume r k hn
  have packed := Nat.mul_le_mul_left 11 (guessBitCharge_le T growth r factor k n W)
  have fields := Nat.mul_le_mul_left 16 (selectionSize_le T r degree factor k n)
  have rows := Nat.mul_le_mul_left (4 + overhead) visits.le
  rw [cost, Nat.add_assoc (_ + _), ← Nat.add_mul]
  refine (Nat.add_le_add (Nat.add_le_add packed fields) rows).trans_eq ?_
  dsimp only [bits, words]
  ring

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.BitInput
