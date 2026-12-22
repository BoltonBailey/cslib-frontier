/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePackingSchedule
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBlockBitInput

/-!
# One scheduled step of the binary input packer

The first register row and the first charged fields suffice to run the
split packer. Its two outputs occupy the expected prefixes. The next
row and remaining candidate bits can be read from the resulting memory.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.BitInput

open WordRAM PackedFieldStream

/-- Run from the actual register words in memory and recover both residual inputs.
The schedule and the binary source may overlap if their values agree. -/
theorem exec_head {K D : Type} [Fintype D] (T : BlockTables K D)
    (e : D ≃ Fin (Fintype.card D)) {growth r k n W cfg src g raw w : ℕ}
    (a : {t : T.IterationTape r (k + 1) n // TapeFits T e growth r (k + 1) n W t})
    (mem : ℕ → ℕ)
    (table : (Block.mk cfg _).Realizes mem (matrixWords (Equiv.refl _) (Equiv.refl _)
      (rows T growth r (k + 1) n W src g raw)))
    (bits : ∀ i, mem (src + i.val) = (iterationBits T e growth r (k + 1) n W a i).toNat)
    (width : stageBits growth W ≤ w)
    (cfgEnd : cfg + (k + 1) * 28 ≤ g)
    (srcEnd : src + guessBitCharge T growth r (k + 1) n W ≤ g) :
    let s := T.inputLanes r k
    let m := guessRows T.port s T.degrees n * 8
    let z := T.nextBases n * 2 ^ s * Fintype.card D
    let b := stageBits growth W
    let h := (m + z) * b
    let nodes := T.nextBases n
    let next := growth * (W + 1)
    let flat := stageTapes T e s n a.val.1
    let later := rows T growth r k nodes next (src + h) (g + m) (raw + z)
    let tail := iterationBits T e growth r k nodes next ⟨a.val.2, a.property.2⟩
    g + m ≤ raw → Fits w (raw + z) →
    ∃ y, ExecWithin w splitCode ⟨fun i => mem (cfg + i.val), mem⟩ y
        ((m + z) * (11 * b + 16) + 4) ∧
      (Block.mk g m).Realizes y.mem flat.1 ∧ (Block.mk raw z).Realizes y.mem flat.2 ∧
      (Block.mk (cfg + 28) _).Realizes y.mem (matrixWords (Equiv.refl _) (Equiv.refl _) later) ∧
      (∀ i, y.mem (src + h + i.val) = (tail i).toNat) ∧
      ∀ u, (u < g ∨ g + m ≤ u) → (u < raw ∨ raw + z ≤ u) → y.mem u = mem u := by
  intro s m z b h nodes next flat later tail sep room
  let head := blockBits T e growth s n W ⟨a.val.1, a.property.1⟩
  have read (i : Fin (h + guessBitCharge T growth r k nodes next)) :
      mem (src + i.val) = (Fin.append head tail i).toNat := bits i
  change src + (h + guessBitCharge T growth r k nodes next) ≤ g at srcEnd
  obtain ⟨regs, rest⟩ := (realizes_rows_succ T growth r k n W src g raw cfg mem).mp table
  have init : (⟨fun i : Fin 28 => mem (cfg + i.val), mem⟩ : Data 28) =
      splitInitial src g raw m z b mem := Data.ext (funext regs) rfl
  obtain ⟨y, run, gs, rs, frame⟩ := exec_blockBits T e (growth := growth) (W := W) src g raw
    (r := s) (n := n) ⟨a.val.1, a.property.1⟩ mem (room.of_le (by omega)) width
    (by change src + h ≤ g; omega) sep room (fun i =>
      (read (Fin.castAdd _ i)).trans (congrArg Bool.toNat (Fin.append_left head tail i)))
  have before (u : ℕ) (hu : u < g) := frame u (.inl hu) (.inl (by omega))
  refine ⟨y, init.symm ▸ run, gs, rs, ?_, ?_, frame⟩
  · intro i
    have hi : i.val < k * 28 := i.isLt
    exact (before (cfg + 28 + i.val) (by omega)).trans (rest i)
  · intro i
    have hi : i.val < guessBitCharge T growth r k nodes next := i.isLt
    have bit := (read (Fin.natAdd h i)).trans (congrArg Bool.toNat (Fin.append_right head tail i))
    rw [Fin.val_natAdd, ← Nat.add_assoc] at bit
    exact (before _ (by omega)).trans bit

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.BitInput
