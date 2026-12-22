/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeSelectionWords
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RestoredWidths

/-!
# A physical width bound for the private refresh tape

Each admitted index is the payload part of the corresponding internal dart.
The resulting bound on the flat tape does not depend on the chosen orders.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock

open RefreshNumbering PortRefresh RotationMap

/-- A cap on the restored network bounds every serialized refresh word, in any row
and column order. Only the internal dart widths enter the comparison. -/
theorem refresh_indices_le {n p r restored pad B s C rows cols : ℕ} {rate : ℚ}
    {D K : Type} [CommSemiring K] [Fintype D]
    {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
    {ports : RotationMap (Fin (2 ^ p)) D} {hn : 2 ≤ 2 ^ p}
    {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin restored}
    {term : (plan L N).PortTerm (G := ports) (K := K)}
    (indexed : term.IndexedPayload restored B s rate C)
    (regions : (Fin n × BitString r) ≃ Fin rows) (edges : (Fin (2 ^ p) × D) ≃ Fin cols)
    {cap : ℕ} (bound : ∀ e, (termNetwork L N hn nl slots term).width e ≤ cap) :
    ∀ i, matrixWords regions edges (fun x e => ((indexed.indices x).val e).val) i ≤ cap := by
  intro i
  obtain ⟨⟨⟨v, g⟩, ⟨port, d⟩⟩, rfl⟩ :=
    ((regions.prodCongr edges).trans finProdFinEquiv).surjective i
  have h := bound (restoredDart slots (v, port) g (.inr (.inl d)))
  rw [restoredWidth_internal] at h
  simpa [matrixWords] using
    (indexed.payload_eq (v, g) (port, d)).le.trans ((Nat.le_add_left ..).trans h)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeBlock
