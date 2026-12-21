/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CompressorFieldBounds
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedFieldBounds

/-!
# Width bounds for prepared shrinking fields

Each record produced by a selected shrinking step is bounded by that step's
kernel envelope. This includes the padded demands and internal supply words,
as well as the original and surviving arc words.

## Main results

* `prepareWord_width_le` bounds each record by the kernel factor times one plus
  the largest allowed input width.
* `preparedTerm_boundsFieldWidths` gives the corresponding bound for the contraction.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep

open Geometry SixPartyLayout

variable {K : Type} [CommSemiring K] {n j r out : ℕ}
  {A : Level n (2 ^ j) (shrinkBits j r)} {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
  (step : ShrinkVertexStep A B) (N : A.Network K)
  (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
    (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
  (S : ShrinkGrid K) (grid : S.SelectedGridTerm (step.inputNetwork N) term)

/-- Every present immediate prepared record from the selected shrinking term
has at most the kernel width bound for the incoming exact wire widths. -/
theorem prepareWord_width_le {maximum : ℕ} (hWidth : ∀ e, N.width e ≤ maximum)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r)
    (hidden : step.PreparedHidden N term v)
    (bits : (e : Arc (n * 2 ^ tagBits (2 ^ j)) out r) →
      BitString ((step.outputNumbering.network term.network).width e))
    (key : step.Records v) :
    ((step.prepareWord N term v S grid hidden bits key).getD ⟨0, Fin.elim0⟩).1 ≤
      S.kernelFactor (2 ^ j) * (maximum + 1) := by
  let network := step.inputNetwork N
  let kernel := S.kernelWidths term.order network.width grid.direction grid.choice
    step.layout out
  have hInput (a) : network.width a + 1 ≤ maximum + 1 :=
    Nat.add_le_add_right (hWidth _) 1
  have hFields (a : ShrinkGrid.KernelField step.geometry S grid.direction step.layout out) :
      S.kernelFieldWidth term.order network.width grid.direction grid.choice a ≤
        S.kernelFactor (2 ^ j) * (maximum + 1) :=
    ((kernel.bounds (maximum + 1) (Nat.succ_pos _) hInput).2.1) a
  have width_eq : term.width = fun m => (grid.choice m).width := funext grid.width_eq
  have hOutput (a) : (step.outputNumbering.network term.network).width a ≤
      S.kernelFactor (2 ^ j) * (maximum + 1) := by
    change step.geometry.paddedWidth term.width (step.outputNumbering.edges.symm a) ≤ _
    rw [width_eq]
    exact hFields (.slot _)
  rcases key with (slot | slot) | (⟨u, slot | slot⟩ | ⟨⟨party, motif, field⟩, owner⟩)
  · exact hOutput ((v.1, slot), v.2)
  · exact hOutput (B.route.symm ((v.1, slot), v.2))
  · exact hFields (.oldWire (incidentDart (step.fiberEquiv v u).val slot))
  · exact hFields (.oldWire (step.geometry.move.symm (incidentDart (step.fiberEquiv v u).val slot)))
  rcases field with ⟨⟩ | ⟨⟩ | incident | privateField
  · exact Nat.zero_le _
  · have hPadded := hFields (.paddedDemand motif party)
    simpa only [prepareWord, Option.getD_some, ShrinkGrid.kernelFieldWidth, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] using hPadded
  · exact hFields (.supply motif incident.val)
  · change term.width motif privateField.val ≤ _
    rw [grid.width_eq motif]
    exact hFields (.supply motif privateField.val)

/-- The selected shrinking evaluator keeps its exact kernel envelope. -/
theorem preparedTerm_boundsFieldWidths :
    (step.preparedTerm N term S grid).BoundsFieldWidths (S.kernelFactor (2 ^ j)) := by
  intro width positive incoming v hidden bits key
  have hOld (e) : N.width e ≤ width - 1 := by
    have bound := incoming e
    omega
  have localBound := step.prepareWord_width_le N term S grid hOld v hidden bits key
  simpa only [PreparedContraction.sourceWord, preparedTerm, Nat.sub_add_cancel positive] using
    localBound

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ShrinkVertexStep
