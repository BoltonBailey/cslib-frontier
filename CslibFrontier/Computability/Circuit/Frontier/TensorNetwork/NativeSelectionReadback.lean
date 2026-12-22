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
# Reading an entire iteration candidate from memory

The two private arrays start at independent addresses. Split each into
the cells read by the first block and a flat tape for the remaining steps.
The decoder reads the entire candidate before any admission test. Two memories
give the same candidate exactly when they agree on the union of the two arrays.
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

/-- Interpret the two memory slices as one candidate, before checking any row. -/
def readTape (r depth n g raw : ℕ) (mem : ℕ → ℕ) : T.IterationTape r depth n :=
  (selectionTapeEquiv T e r depth n).symm
    ((Block.mk g _).read mem, (Block.mk raw _).read mem)

/-- Reading gives the requested candidate exactly when memory realizes both flat arrays. -/
theorem readTape_eq_iff (r depth n g raw : ℕ) (mem : ℕ → ℕ) (w : T.IterationTape r depth n) :
    readTape T e r depth n g raw mem = w ↔
      (Block.mk g _).Realizes mem (selectionTapeEquiv T e r depth n w).1 ∧
      (Block.mk raw _).Realizes mem (selectionTapeEquiv T e r depth n w).2 := by
  rw [readTape, Equiv.symm_apply_eq, Prod.mk.injEq]
  exact and_congr funext_iff funext_iff

private theorem read_eq_iff (b : Block) (mem mem' : ℕ → ℕ) :
    b.read mem = b.read mem' ↔ ∀ a, b.Owns a → mem a = mem' a := by
  constructor
  · intro eq a ha
    obtain ⟨lo, hi⟩ := ha
    have h := congrFun eq (⟨a - b.base, by omega⟩ : Fin b.length)
    simpa only [Block.read, Nat.add_sub_of_le lo] using h
  · intro h
    exact funext fun i => h _ ⟨Nat.le_add_right .., Nat.add_lt_add_left i.isLt _⟩

/-- The two private input intervals are the exact memory footprint of the candidate.
They need not be disjoint or appear in address order. -/
theorem readTape_eq_readTape_iff (r depth n g raw : ℕ) (mem mem' : ℕ → ℕ) :
    readTape T e r depth n g raw mem = readTape T e r depth n g raw mem' ↔
      ∀ a, (Block.mk g (guessSize T r depth n)).Owns a ∨
        (Block.mk raw (indexSize T r depth n)).Owns a → mem a = mem' a := by
  rw [readTape, readTape, Equiv.apply_eq_iff_eq, Prod.mk.injEq, read_eq_iff, read_eq_iff]
  exact ⟨fun h a ha => ha.elim (h.1 a) (h.2 a),
    fun h => ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩⟩

/-- The two cursors advance by the public sizes of the current block.
The head uses exactly the physical addresses read by shrinking and refresh admission. -/
theorem readTape_succ (r k n g raw : ℕ) (mem : ℕ → ℕ) :
    let s := T.inputLanes r k
    readTape T e r (k + 1) n g raw mem =
      ((fun row col => mem (g + row.val * 8 + col.val),
        fun x edge => mem (raw + (regionNumber x.1 x.2).val * (2 ^ T.port * Fintype.card D) +
          (arcOrder e edge).val)),
        readTape T e r k (T.nextBases n) (g + guessRows T.port s T.degrees n * 8)
          (raw + T.nextBases n * 2 ^ s * Fintype.card D) mem) := by
  intro s
  apply (readTape_eq_iff T e r (k + 1) n g raw mem _).mpr
  apply (realizes_selectionTapeEquiv_succ_iff T e r k n _ g raw mem).mpr
  exact ⟨fun _ _ => rfl, fun _ _ => rfl,
    (readTape_eq_iff T e r k (T.nextBases n) _ _ mem _).mp rfl⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
