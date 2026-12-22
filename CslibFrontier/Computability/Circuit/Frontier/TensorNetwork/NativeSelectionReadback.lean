/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionDecoder
import CslibFrontier.Computability.WordRAM.ArrayAppend

/-!
# Reading one block of an iteration from memory

The two private arrays start at independent addresses. Split each into
the cells read by the first block and a flat tape for the remaining steps.
This criterion applies before any admission test.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM RefreshNumbering.NativeIndexedPayload PortRefresh.BundlePlan.NativeRegionAdmission

private theorem realizes_parts {n n' m : ℕ} {flat : Fin (n + m) → ℕ}
    {head : Fin n' → ℕ} {tail : Fin m → ℕ} {base : ℕ} {mem : ℕ → ℕ}
    (size : n = n') (first : ∀ i, flat (Fin.castAdd _ i) = head (Fin.cast size i))
    (rest : ∀ i, flat (Fin.natAdd _ i) = tail i) :
    (Block.mk base _).Realizes mem flat ↔
      (Block.mk base _).Realizes mem head ∧ (Block.mk (base + n) _).Realizes mem tail := by
  subst n'
  have eq : Fin.append head tail = flat := by
    simpa only [first, rest, Fin.cast_refl, id_eq] using
      (Fin.append_castAdd_natAdd (m := n) (n := m) (f := flat))
  rw [← Block.realizes_append_iff, eq]

variable {K D : Type} [Fintype D] (T : BlockTables K D) (e : D ≃ Fin (Fintype.card D))

/-- Physical row and edge reads together with the two suffixes characterize the entire input.
The index cursor advances by the number of directions per child position. -/
theorem realizes_selectionTapeEquiv_succ_iff (r k n : ℕ) (w : T.IterationTape r (k + 1) n)
    (g raw : ℕ) (mem : ℕ → ℕ) :
    let s := T.inputLanes r k
    let (guesses, indices) := w.1
    let flat := selectionTapeEquiv T e r (k + 1) n w
    let tail := selectionTapeEquiv T e r k (T.nextBases n) w.2
    (Block.mk g _).Realizes mem flat.1 ∧ (Block.mk raw _).Realizes mem flat.2 ↔
      (∀ row col, mem (g + row.val * 8 + col.val) = guesses row col) ∧
      (∀ x edge, mem (raw + (regionNumber x.1 x.2).val * (2 ^ T.port * Fintype.card D) +
        (arcOrder e edge).val) = indices x edge) ∧
      (Block.mk (g + guessRows T.port s T.degrees n * 8) _).Realizes mem tail.1 ∧
      (Block.mk (raw + T.nextBases n * 2 ^ s * Fintype.card D) _).Realizes mem tail.2 := by
  intro s
  rcases w with ⟨⟨guess, idx⟩, rest⟩
  obtain ⟨rows, indices, gs, rs⟩ := selectionTapeEquiv_reads T e r k n ((guess, idx), rest)
  refine (and_congr (realizes_parts rfl rows gs) (realizes_parts _ indices rs)).trans ?_
  rw [and_and_and_comm]
  exact (and_congr (realizes_blockTapeEquiv_iff T e s n (guess, idx) g raw mem) Iff.rfl).trans
    and_assoc

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
