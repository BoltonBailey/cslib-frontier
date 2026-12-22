/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords

/-!
# Permuting flat word addresses

`matrixWords_reindex` transports a change of the two logical indices to a
permutation of word addresses under the given row and column numberings.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

/-- Permuting the axes before flattening reads the original words through the induced
permutation of row-major addresses. -/
theorem matrixWords_reindex {X Y : Type} {a b : ℕ} (rows : X ≃ Fin a) (cols : Y ≃ Fin b)
    (f : Equiv.Perm X) (g : Equiv.Perm Y) (w : X → Y → ℕ) :
    matrixWords rows cols (fun x y => w (f x) (g y)) =
      matrixWords rows cols w ∘
        ((rows.prodCongr cols).trans finProdFinEquiv).permCongr (f.prodCongr g) := by
  funext k
  simp [matrixWords, Equiv.permCongr, Equiv.arrowCongr]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
