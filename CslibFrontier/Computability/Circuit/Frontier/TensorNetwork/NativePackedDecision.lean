/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationBitInput
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionReadback
public import CslibFrontier.Computability.WordRAM.RegisterBanks

/-!
# Run a decision program on a packed binary candidate

## Main results

* `exec_then` passes the structured candidate, bounded memory and the
  unchanged part of memory to the decision program. Its postcondition
  holds on the high registers and shared memory of the combined machine.

This applies to every input string, including strings rejected by the decoder.
The decision program may overwrite either tape after reading it.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.BitInput

open WordRAM PackedFieldStream

/-- Execute a checker whose specification is stated in terms of the two
arrays read from memory. The conclusion uses the candidate represented by
the original binary input. The checker's initial registers are fixed before packing. -/
theorem exec_then {K D : Type} [Fintype D] (T : BlockTables K D)
    (e : D ≃ Fin (Fintype.card D)) {growth r k n W cfg src g raw w : ℕ}
    (tape : BitString (guessBitCharge T growth r k n W)) (mem : ℕ → ℕ)
    (table : (Block.mk cfg _).Realizes mem (matrixWords (Equiv.refl _) (Equiv.refl _)
      (rows T growth r k n W src g raw)))
    (bits : ∀ i, mem (src + i.val) = (tape i).toNat)
    (width : k ≠ 0 → Nat.clog 2 (W + 1) + k * Nat.clog 2 (growth + 1) ≤ w)
    (cfgEnd : cfg + k * 28 ≤ g)
    (srcEnd : src + guessBitCharge T growth r k n W ≤ g)
    (sep : g + guessSize T r k n ≤ raw) (room : Fits w (raw + indexSize T r k n))
    (bounded : (RegisterLoop.initial (r := 28) cfg k mem).Bounded w)
    {m ticks : ℕ} (check : Code .exact m) (regs : Fin m → ℕ)
    (P : T.IterationTape r k n → Data m → Prop)
    (run : ∀ packed : ℕ → ℕ, (∀ i, Fits w (packed i)) →
      (∀ u, (u < g ∨ g + guessSize T r k n ≤ u) →
        (u < raw ∨ raw + indexSize T r k n ≤ u) → packed u = mem u) →
      ∃ y, ExecWithin w check ⟨regs, packed⟩ y ticks ∧ P (readTape T e r k n g raw packed) y) :
    ∃ z, ExecWithin w ((RegisterLoop.code splitCode splitCode).followedBy check)
        ((RegisterLoop.initial cfg k mem).banks regs) z
        (cost T growth r k n W + 61 * k + 2 + ticks) ∧
      P ((iterationBits T e growth r k n W).symm tape).val (z.comap (Fin.natAdd 31)) := by
  obtain ⟨packed, unpack, guesses, indices, frame⟩ :=
    exec T e tape mem table bits width cfgEnd srcEnd sep room
  obtain ⟨y, verify, result⟩ := run packed.mem (unpack.bounded bounded).2 frame
  have read := (readTape_eq_iff T e r k n g raw packed.mem
    ((iterationBits T e growth r k n W).symm tape).val).mpr ⟨guesses, indices⟩
  obtain ⟨z, both, high⟩ := unpack.followedBy verify rfl
  rw [read] at result
  exact ⟨z, both, high.symm ▸ result⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.BitInput
