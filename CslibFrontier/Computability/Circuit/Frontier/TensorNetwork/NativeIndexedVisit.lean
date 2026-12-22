/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeMatchedVisit
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshIndexBound

/-!
# Charging a matched visit followed by a bounded tape

The shrinking history bounds the guess words. On the refresh side the
physical widths of the restored network bound the actual indexed payload.
Together these suffice to extend a bounded tape by the entire visit.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open RefreshNumbering PortRefresh RotationMap

/-- Prepend the guesses and indexed refresh choices to a bounded suffix.
Only the incoming and restored network widths need explicit bounds. -/
theorem TapeFits.cons_indexed {K D : Type} [CommSemiring K] [Fintype D]
    (T : BlockTables K D) (e : D ≃ Fin (Fintype.card D))
    {n r k growth W : ℕ} {S : ShrinkGrid K}
    {A : Level n (2 ^ T.degrees.headD T.port) (laneBits T.port (T.inputLanes r k) T.degrees)}
    {L : Level (beforeRefresh T.degrees n) (2 ^ T.port) (T.port + T.inputLanes r k)}
    {hist : ShrinkVertexHistory T.port (T.inputLanes r k) T.degrees A L}
    {N : A.Network K} {M : L.Network K}
    {guess : PayloadTape (guessRows T.port (T.inputLanes r k) T.degrees n)}
    (matched : MatchesGuessTape S hist N M guess)
    {restored pad B s C : ℕ} {rate : ℚ}
    {ports : RotationMap (Fin (2 ^ T.port)) D} {hn : 2 ≤ 2 ^ T.port}
    {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin restored}
    {term : (plan L M).PortTerm (G := ports) (K := K)}
    (indexed : term.IndexedPayload restored B s rate C)
    (bound : ∀ a, N.width a ≤ W) (allowance : (S.fieldFactor + 1) ^ T.degrees.length ≤ growth)
    (child : ∀ a, (termNetwork L M hn nl slots term).width a ≤ growth * (W + 1))
    {tail : T.IterationTape r k (T.nextBases n)}
    (rest : TapeFits T e growth r k (T.nextBases n) (growth * (W + 1)) tail) :
    TapeFits T e growth r (k + 1) n W
      ((guess, fun x d => ((indexed.indices x).val d).val), tail) := by
  refine ⟨visitOrder_fit T e _ matched bound allowance ?_, rest⟩
  intro i
  apply (nextWidth_fit growth W).of_le
  exact refresh_indices_le indexed
    (((Equiv.refl _).prodCongr (BitString.equivFin (T.inputLanes r k))).trans finProdFinEquiv)
    (BundlePlan.NativeRegionAdmission.arcOrder e) child i

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
