/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePackingSchedule
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationGuessBits
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePackingStep
public import CslibFrontier.Computability.WordRAM.RegisterLoop
import CslibFrontier.Computability.WordRAM.ArrayAppend

/-!
# Pack a complete binary iteration tape on the word RAM

## Main results

* `exec` decodes an arbitrary bit string into the two flat arrays consumed
  by a sequence of shrinking and refresh decisions. It preserves memory
  outside those two arrays, including a possible gap between them.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.BitInput

open WordRAM PackedFieldStream

private theorem chain {K D : Type} [Fintype D] (T : BlockTables K D)
    (e : D ≃ Fin (Fintype.card D)) {growth r k n W cfg src g raw w : ℕ}
    (a : {t : T.IterationTape r k n // TapeFits T e growth r k n W t})
    (mem : ℕ → ℕ)
    (table : (Block.mk cfg _).Realizes mem (matrixWords (Equiv.refl _) (Equiv.refl _)
      (rows T growth r k n W src g raw)))
    (bits : ∀ i, mem (src + i.val) = (iterationBits T e growth r k n W a i).toNat)
    (width : k ≠ 0 → Nat.clog 2 (W + 1) + k * Nat.clog 2 (growth + 1) ≤ w)
    (cfgEnd : cfg + k * 28 ≤ g)
    (srcEnd : src + guessBitCharge T growth r k n W ≤ g)
    (sep : g + guessSize T r k n ≤ raw) (room : Fits w (raw + indexSize T r k n)) :
    let flat := selectionTapeEquiv T e r k n a.val
    ∃ final, RegisterLoop.Chain w splitCode splitCode cfg k (cost T growth r k n W) mem final ∧
      (Block.mk g _).Realizes final flat.1 ∧ (Block.mk raw _).Realizes final flat.2 ∧
      ∀ u, (u < g ∨ g + guessSize T r k n ≤ u) →
        (u < raw ∨ raw + indexSize T r k n ≤ u) →
        final u = mem u := by
  induction k generalizing n W cfg src g raw mem with
  | zero => exact ⟨mem, .nil .., fun i => i.elim0, fun i => i.elim0, fun _ _ _ => rfl⟩
  | succ k ih =>
    let s := T.inputLanes r k
    let m := guessRows T.port s T.degrees n * 8
    let z := T.nextBases n * 2 ^ s * Fintype.card D
    let h := (m + z) * stageBits growth W
    let nodes := T.nextBases n
    let next := growth * (W + 1)
    change g + (m + guessSize T r k nodes) ≤ raw at sep
    change Fits w (raw + (z + indexSize T r k nodes)) at room
    have budget : stageBits growth W + k * Nat.clog 2 (growth + 1) ≤ w := by
      specialize width (Nat.succ_ne_zero _)
      rw [Nat.succ_mul] at width
      unfold stageBits
      omega
    obtain ⟨y, run, left, right, rows', bits', frame⟩ :=
      exec_head T e a mem table bits (by omega) cfgEnd srcEnd
        ((Nat.add_le_add_left (Nat.le_add_right ..) _).trans sep)
        (room.of_le (Nat.add_le_add_left (Nat.le_add_right ..) _))
    change src + (h + guessBitCharge T growth r k nodes next) ≤ g at srcEnd
    have width' : k ≠ 0 → Nat.clog 2 (next + 1) + k * Nat.clog 2 (growth + 1) ≤ w :=
      fun _ => (Nat.add_le_add_right
        (Nat.clog_le_of_le_pow (Nat.succ_le_of_lt (nextWidth_fit growth W))) _).trans budget
    obtain ⟨final, later, gs, rs, keep⟩ :=
      ih (n := nodes) (W := next) (cfg := cfg + 28) (src := src + h) (g := g + m) (raw := raw + z)
        ⟨a.val.2, a.property.2⟩ y.mem rows' bits' width' (by omega) (by omega) (by omega)
        (by simpa only [Nat.add_assoc] using room)
    let first := stageTapes T e s n a.val.1
    let rest := selectionTapeEquiv T e r k nodes a.val.2
    refine ⟨final, ?_, ?_, ?_, ?_⟩
    · rw [cost_succ]
      exact .cons (by simpa only [ite_self] using run) later
    · change (Block.mk g _).Realizes final (Fin.append first.1 rest.1)
      refine Block.realizes_append_iff.mpr ⟨?_, gs⟩
      intro i
      have hi : i.val < m := i.isLt
      exact (keep (g + i.val) (.inl (by omega)) (.inl (by omega))).trans (left i)
    · change (Block.mk raw _).Realizes final (Fin.append first.2 rest.2)
      refine Block.realizes_append_iff.mpr ⟨?_, rs⟩
      intro i
      have hi : i.val < z := i.isLt
      exact (keep (raw + i.val) (.inr (by omega)) (.inl (by omega))).trans (right i)
    · intro u l r'
      change u < g ∨ g + (m + guessSize T r k nodes) ≤ u at l
      change u < raw ∨ raw + (z + indexSize T r k nodes) ≤ u at r'
      refine (keep u (by omega) (by omega)).trans (frame u ?_ ?_)
      · change u < g ∨ g + m ≤ u
        omega
      · change u < raw ∨ raw + z ≤ u
        omega

/-- The register loop packs all visits, including the last one, with 61 ticks
of loading and loop overhead per row and two for the final exit. Only
nonempty schedules need a width budget, with one growth allowance per row. -/
theorem exec {K D : Type} [Fintype D] (T : BlockTables K D)
    (e : D ≃ Fin (Fintype.card D)) {growth r k n W cfg src g raw w : ℕ}
    (tape : BitString (guessBitCharge T growth r k n W)) (mem : ℕ → ℕ)
    (table : (Block.mk cfg _).Realizes mem (matrixWords (Equiv.refl _) (Equiv.refl _)
      (rows T growth r k n W src g raw)))
    (bits : ∀ i, mem (src + i.val) = (tape i).toNat)
    (width : k ≠ 0 → Nat.clog 2 (W + 1) + k * Nat.clog 2 (growth + 1) ≤ w)
    (cfgEnd : cfg + k * 28 ≤ g)
    (srcEnd : src + guessBitCharge T growth r k n W ≤ g)
    (sep : g + guessSize T r k n ≤ raw) (room : Fits w (raw + indexSize T r k n)) :
    let flat := selectionTapeEquiv T e r k n ((iterationBits T e growth r k n W).symm tape).val
    ∃ y, ExecWithin w (RegisterLoop.code splitCode splitCode)
      (RegisterLoop.initial cfg k mem) y (cost T growth r k n W + 61 * k + 2) ∧
      (Block.mk g _).Realizes y.mem flat.1 ∧ (Block.mk raw _).Realizes y.mem flat.2 ∧
      ∀ u, (u < g ∨ g + guessSize T r k n ≤ u) →
        (u < raw ∨ raw + indexSize T r k n ≤ u) →
        y.mem u = mem u := by
  let enc := iterationBits T e growth r k n W
  obtain ⟨final, steps, gs, rs, frame⟩ := chain T e (enc.symm tape) mem table
    (by
      intro i
      change mem (src + i.val) = (enc (enc.symm tape) i).toNat
      rw [enc.apply_symm_apply]
      exact bits i)
    width cfgEnd srcEnd sep room
  have fit : Fits w (cfg + 28 * k) := room.of_le (by omega)
  obtain ⟨y, run, eq⟩ := RegisterLoop.exec _ _ (by decide) steps fit
  exact ⟨y, run, eq.symm ▸ gs, eq.symm ▸ rs, eq.symm ▸ frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock.BitInput
