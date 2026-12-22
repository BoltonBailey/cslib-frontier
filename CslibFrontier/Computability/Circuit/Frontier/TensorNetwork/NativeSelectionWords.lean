/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryBlockTables
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshPayload
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRegionAdmission
public import CslibFrontier.Computability.WordRAM.Allocation

/-!
# The two private word arrays of one block

Shrinking guesses are stored by row and supply slot. Refresh indices are stored
by region and port edge. The two arrays represent a structured tape exactly
when each physical address reads its corresponding entry, before admission.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane

open WordRAM RefreshNumbering.NativeIndexedPayload PortRefresh.BundlePlan.NativeRegionAdmission

variable {K D : Type} [Fintype D] (T : BlockTables K D)

/-- The two private inputs of one block, with sizes fixed by the public dimensions. -/
abbrev BlockTables.SelectionTape (n r : ℕ) :=
  PayloadTape (guessRows T.port r T.degrees n) ×
    ((Fin (beforeRefresh T.degrees n) × BitString r) → (Fin (2 ^ T.port) × D) → ℕ)

namespace PlacementTable.NativeBlock

/-- Flatten two independently numbered axes into one row-major word tape. -/
def matrixWords {X Y : Type} {n m : ℕ} (rows : X ≃ Fin n) (cols : Y ≃ Fin m) :
    (X → Y → ℕ) ≃ (Fin (n * m) → ℕ) :=
  (Equiv.curry X Y ℕ).symm.trans
    (Equiv.arrowCongr ((rows.prodCongr cols).trans finProdFinEquiv) (Equiv.refl ℕ))

/-- Row-major cells of a numbered matrix occupy the addresses used by the word program. -/
theorem realizes_matrixWords_iff {X Y : Type} {n m : ℕ} (rows : X ≃ Fin n) (cols : Y ≃ Fin m)
    (w : X → Y → ℕ) (base : ℕ) (mem : ℕ → ℕ) :
    (Block.mk base (n * m)).Realizes mem (matrixWords rows cols w) ↔
      ∀ x y, mem (base + (rows x).val * m + (cols y).val) = w x y := by
  have read (x : X) (y : Y) :
      matrixWords rows cols w (finProdFinEquiv (rows x, cols y)) = w x y := by
    simp [matrixWords]
  simp only [Block.Realizes, Block.read]
  constructor
  · intro h x y
    simpa only [finProdFinEquiv_apply_val, Nat.mul_comm m, Nat.add_comm (cols y).val,
      Nat.add_assoc] using (h (finProdFinEquiv (rows x, cols y))).trans (read x y)
  · intro h i
    obtain ⟨⟨x, y⟩, rfl⟩ := ((rows.prodCongr cols).trans finProdFinEquiv).surjective i
    change mem (base + (finProdFinEquiv (rows x, cols y)).val) = _
    refine Eq.trans ?_ (read x y).symm
    rw [finProdFinEquiv_apply_val, Nat.mul_comm m, Nat.add_comm (cols y).val, ← Nat.add_assoc, h]

variable (e : D ≃ Fin (Fintype.card D)) (r n : ℕ)

/-- All structured inputs correspond bijectively to the two flat arrays, including
inputs that fail the subsequent admission checks. -/
def blockTapeEquiv :
    T.SelectionTape n r ≃
      (Fin (guessRows T.port r T.degrees n * 8) → ℕ) ×
        (Fin (beforeRefresh T.degrees n * 2 ^ r * (2 ^ T.port * Fintype.card D)) → ℕ) :=
  (matrixWords (Equiv.refl _) (Equiv.refl _)).prodCongr
    (matrixWords (((Equiv.refl _).prodCongr (BitString.equivFin r)).trans finProdFinEquiv)
      (arcOrder e))

/-- The two memory blocks read exactly the guessing rows and the numbered refresh indices. -/
theorem realizes_blockTapeEquiv_iff (t : T.SelectionTape n r) (g raw : ℕ) (mem : ℕ → ℕ) :
    let flat := blockTapeEquiv T e r n t
    (Block.mk g _).Realizes mem flat.1 ∧ (Block.mk raw _).Realizes mem flat.2 ↔
      (∀ row col, mem (g + row.val * 8 + col.val) = t.1 row col) ∧
      (∀ x edge, mem (raw + (regionNumber x.1 x.2).val * (2 ^ T.port * Fintype.card D) +
        (arcOrder e edge).val) = t.2 x edge) := by
  intro flat
  refine and_congr (realizes_matrixWords_iff (Equiv.refl _) (Equiv.refl _) t.1 g mem) ?_
  let rows := ((Equiv.refl (Fin (beforeRefresh T.degrees n))).prodCongr
    (BitString.equivFin r)).trans finProdFinEquiv
  refine (realizes_matrixWords_iff rows (arcOrder e) t.2 raw mem).trans ?_
  have number (x : Fin (beforeRefresh T.degrees n) × BitString r) :
      (rows x).val = (regionNumber x.1 x.2).val := by
    change (finProdFinEquiv (x.1, BitString.equivFin r x.2)).val =
      x.1.val * 2 ^ r + (BitString.equivFin r x.2).val
    rw [finProdFinEquiv_apply_val, Nat.add_comm, Nat.mul_comm]
  simp only [number]

end PlacementTable.NativeBlock
end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane
