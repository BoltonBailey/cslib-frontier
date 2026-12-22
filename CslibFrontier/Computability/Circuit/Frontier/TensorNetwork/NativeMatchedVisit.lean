/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryMatchedWidths
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIterationGuessBits

/-!
# Word capacity for a matched visit

The public growth factor covers the entire shrinking history. Once the raw refresh
indices also fit, `visitOrder_fit` supplies the head condition of `TapeFits` without
a separate capacity assumption for the shrinking guesses.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open WordRAM

/-- A matched history and a bound on the serialized refresh array suffice to
pack every word of a visit at its scheduled bit width. -/
theorem visitOrder_fit {K D : Type} [CommSemiring K] [Fintype D]
    (T : BlockTables K D) (e : D ≃ Fin (Fintype.card D))
    {n r growth W : ℕ} {S : ShrinkGrid K}
    {A : Level n (2 ^ T.degrees.headD T.port) (laneBits T.port r T.degrees)}
    {B : Level (beforeRefresh T.degrees n) (2 ^ T.port) (T.port + r)}
    {hist : ShrinkVertexHistory T.port r T.degrees A B} {N : A.Network K} {M : B.Network K}
    (t : T.SelectionTape n r) (matched : MatchesGuessTape S hist N M t.1)
    (bound : ∀ a, N.width a ≤ W) (allowance : (S.fieldFactor + 1) ^ T.degrees.length ≤ growth)
    (indices : ∀ i, Fits (stageBits growth W) ((blockTapeEquiv T e r n t).2 i)) :
    ∀ i, Fits (stageBits growth W) (visitOrder T e r n t i) := by
  let flat := stageTapes T e r n t
  change ∀ i, Fits _ (Fin.append flat.1 flat.2 i)
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · rw [Fin.append_left]
    let cell := finProdFinEquiv.symm i
    change Fits _ (t.1 cell.1 cell.2)
    exact (nextWidth_fit growth W).of_le ((Nat.le_succ _).trans
      ((matched.word_le bound cell.1 cell.2).trans (Nat.mul_le_mul_right _ allowance)))
  · rw [Fin.append_right]
    exact indices (Fin.cast (by unfold BlockTables.nextBases; ac_rfl) i)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
