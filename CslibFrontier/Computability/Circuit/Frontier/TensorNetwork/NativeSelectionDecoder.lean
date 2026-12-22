/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionSize
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftIterationTape

/-!
# Flattening all private choices of an iteration

At each depth the two arrays of the first block precede the corresponding
arrays of the remaining blocks. The numbering works before any admission
check, so malformed inputs also have a unique structured interpretation.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

variable {K D : Type} [Fintype D] (T : BlockTables K D) (e : D ≃ Fin (Fintype.card D))

/-- Flatten both arrays of a block with the refresh length expressed in next-stage bases. -/
def stageTapes (s n : ℕ) : T.SelectionTape n s ≃
    (Fin (guessRows T.port s T.degrees n * 8) → ℕ) ×
    (Fin (T.nextBases n * 2 ^ s * Fintype.card D) → ℕ) :=
  have size : beforeRefresh T.degrees n * 2 ^ s * (2 ^ T.port * Fintype.card D) =
      T.nextBases n * 2 ^ s * Fintype.card D := by
    unfold BlockTables.nextBases
    ac_rfl
  (blockTapeEquiv T e s n).trans
    ((Equiv.refl _).prodCongr (Equiv.arrowCongr (finCongr size) (Equiv.refl ℕ)))

/-- Flatten the shrinking rows and refresh indices separately, in execution order. -/
def selectionTapeEquiv (r : ℕ) : (depth n : ℕ) → T.IterationTape r depth n ≃
    (Fin (guessSize T r depth n) → ℕ) × (Fin (indexSize T r depth n) → ℕ)
  | 0, _ => (Equiv.ofUnique Unit (Fin 0 → ℕ)).trans (Equiv.prodUnique _ (Fin 0 → ℕ)).symm
  | k + 1, n =>
    let s := T.inputLanes r k
    let head := stageTapes T e s n
    let tail := selectionTapeEquiv r k (T.nextBases n)
    (head.prodCongr tail).trans ((Equiv.prodProdProdComm ..).trans
      ((Fin.appendEquiv ..).prodCongr (Fin.appendEquiv ..)))

/-- The first block occupies both prefixes and the recursive choice occupies both suffixes.
The refresh prefix uses the same numeric indices after regrouping its length. -/
theorem selectionTapeEquiv_reads (r k n : ℕ) (w : T.IterationTape r (k + 1) n) :
    let s := T.inputLanes r k
    let head := blockTapeEquiv T e s n w.1
    let tail := selectionTapeEquiv T e r k (T.nextBases n) w.2
    let flat := selectionTapeEquiv T e r (k + 1) n w
    (∀ i, flat.1 (Fin.castAdd _ i) = head.1 i) ∧
    (∀ i, flat.2 (Fin.castAdd _ i) = head.2 (Fin.cast (by
      unfold s BlockTables.nextBases
      ac_rfl) i)) ∧
    (∀ i, flat.1 (Fin.natAdd _ i) = tail.1 i) ∧ (∀ i, flat.2 (Fin.natAdd _ i) = tail.2 i) := by
  intro s head tail flat
  have count : T.nextBases n * 2 ^ s * Fintype.card D =
      beforeRefresh T.degrees n * 2 ^ s * (2 ^ T.port * Fintype.card D) := by
    unfold BlockTables.nextBases
    ac_rfl
  let raw := fun i => head.2 (Fin.cast count i)
  exact ⟨Fin.append_left head.1 tail.1, Fin.append_left raw tail.2,
    Fin.append_right head.1 tail.1, Fin.append_right raw tail.2⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
