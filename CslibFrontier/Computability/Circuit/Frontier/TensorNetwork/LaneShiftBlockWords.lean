/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LaneShiftIterationTape
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeMatrixReindex

/-!
# Lane translation of serialized block choices

Both the shrinking rows and refresh regions move as whole rows. Their
column numbers remain fixed, so the address permutations do not depend
on the numbering of the port edges or on the contents of the tape.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open RefreshNumbering PortRefresh.BundlePlan.NativeRegionAdmission

/-- Permute the rows of a word array without changing the column of any word. -/
@[expose] def rowWordShift {X : Type} {a : ℕ} (rows : X ≃ Fin a) (b : ℕ)
    (f : Equiv.Perm X) : Equiv.Perm (Fin (a * b)) :=
  finProdFinEquiv.permCongr ((rows.permCongr f).prodCongr (Equiv.refl (Fin b)))

/-- The row permutation commutes with serialization for any choice of column numbers. -/
theorem matrixWords_rowShift {X Y : Type} {a b : ℕ} (rows : X ≃ Fin a) (cols : Y ≃ Fin b)
    (f : Equiv.Perm X) (w : X → Y → ℕ) :
    matrixWords rows cols (w ∘ f) = matrixWords rows cols w ∘ rowWordShift rows b f := by
  refine (matrixWords_reindex rows cols f (Equiv.refl _) w).trans ?_
  funext i
  simp [rowWordShift, Equiv.permCongr]

/-- Every candidate, including a rejected one, has the same two physical address
permutations for a given translation. -/
theorem blockTapeEquiv_selectionShift {K D : Type} [Fintype D] (T : BlockTables K D)
    (e : D ≃ Fin (Fintype.card D)) {r n : ℕ} (t : BitString r) (w : T.SelectionTape n r) :
    let rows := rowsPerm T.port r T.degrees n (refreshLaneEmbed T.port r t)
    let regions := ((Equiv.refl (Fin (beforeRefresh T.degrees n))).prodCongr
      (BitString.equivFin r)).trans finProdFinEquiv
    let flat := blockTapeEquiv T e r n w
    blockTapeEquiv T e r n (T.selectionShift t w) =
      (flat.1 ∘ rowWordShift (Equiv.refl _) 8 rows,
        flat.2 ∘ rowWordShift regions (2 ^ T.port * Fintype.card D) (shiftNum t)) := by
  intro rows regions flat
  exact Prod.ext (matrixWords_rowShift (Equiv.refl _) (Equiv.refl _) rows w.1)
    (matrixWords_rowShift regions (arcOrder e) (shiftNum t) w.2)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
