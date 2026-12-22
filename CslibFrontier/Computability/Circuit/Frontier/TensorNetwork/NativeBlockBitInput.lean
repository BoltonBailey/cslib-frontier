/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationGuessBits
public import CslibFrontier.Computability.WordRAM.SplitFieldStream

/-!
# Packing one encoded visit

`exec_blockBits` runs the two field readers on the consecutive fields of a
single visit. Their destinations receive precisely the two arrays expected
by the iteration decoder, including the regrouped length of the refresh tape.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM PackedFieldStream

/-- The split packer recovers both private arrays and preserves all other words. -/
theorem exec_blockBits {K D : Type} [Fintype D] (T : BlockTables K D)
    (e : D ≃ Fin (Fintype.card D)) {growth r n W w : ℕ} (src g raw : ℕ)
    (t : {t : T.SelectionTape n r // ∀ j, Fits (stageBits growth W) (visitOrder T e r n t j)})
    (mem : ℕ → ℕ) (two : Fits w 2) (width : stageBits growth W ≤ w)
    (sep : src + headWords T r n * stageBits growth W ≤ g)
    (split : g + guessRows T.port r T.degrees n * 8 ≤ raw)
    (room : Fits w (raw + T.nextBases n * 2 ^ r * Fintype.card D))
    (reads : ∀ j, mem (src + j.val) = (blockBits T e growth r n W t j).toNat) :
    let m := guessRows T.port r T.degrees n * 8
    let z := T.nextBases n * 2 ^ r * Fintype.card D
    let b := stageBits growth W
    let flat := stageTapes T e r n t.val
    ∃ y, ExecWithin w splitCode (splitInitial src g raw m z b mem) y
        ((m + z) * (11 * b + 16) + 4) ∧
      (Block.mk g m).Realizes y.mem flat.1 ∧ (Block.mk raw z).Realizes y.mem flat.2 ∧
      ∀ k, (k < g ∨ g + m ≤ k) → (k < raw ∨ raw + z ≤ k) → y.mem k = mem k := by
  intro m z b flat
  let bits := blockBits T e growth r n W t
  have field (i : Fin (m + z)) :
      (BitString.equivFin b (BitString.block bits i)).val = Fin.append flat.1 flat.2 i := by
    have h : BitString.block bits i =
        (BitString.equivFin b).symm ⟨visitOrder T e r n t.val i, t.property i⟩ :=
      funext (blockBits_apply T e growth r n W t i)
    rw [h, Equiv.apply_symm_apply]
    rfl
  obtain ⟨y, run, left, right, frame⟩ :=
    exec_split (m := m) (n := z) src g raw bits mem two width sep split room reads
  exact ⟨y, run,
    fun i => (left i).trans ((field _).trans (Fin.append_left flat.1 flat.2 i)),
    fun i => (right i).trans ((field _).trans (Fin.append_right flat.1 flat.2 i)), frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
