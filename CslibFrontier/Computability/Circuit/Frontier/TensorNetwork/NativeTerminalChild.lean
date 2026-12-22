/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.StridedScatter
public import CslibFrontier.Computability.WordRAM.RegisterBanks
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildDartTable
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativePairedDarts
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNumberedChild

/-!
# Numbered tapes for the terminal decision

`exists_builder` ranks the departure and arrival darts and scatters widths
and routes into child order. It keeps the departure table for the next
transition and does not require the unused fifth slot column.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeTerminalChild

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeChildDartTable

/-- The two ranking banks and the two ten-register tape writers. -/
abbrev Registers (k₁ k₂ : ℕ) := ((NativeChildRankProducer.Registers k₁ + 14) +
  (NativeChildRankProducer.Registers k₂ + 14)) + 20

/-- Construct both numbered tapes directly from the stored term's six-word physical slots. -/
theorem exists_builder : ∃ (k₁ k₂ C : ℕ) (program : Code .exact (Registers k₁ k₂)),
    ∀ {n j r out w slotBase descBase base : ℕ}
      {A : Level n (2 ^ j) (shrinkBits j r)}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) out r}
      (step : ShrinkVertexStep A B) {K : Type} [CommSemiring K] (N : A.Network K)
      (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
        (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
      (T : Tables) (mem : ℕ → ℕ),
      let nodes := n * 2 ^ tagBits (2 ^ j)
      let v := nodes * 2 ^ r
      let baseDarts := nodes * out
      let arcs := baseDarts * 2 ^ r
      let m := bundleCount n j r * (3 * quarter (2 ^ j))
      let src := dartBase base v arcs
      let second := src + arcs
      let dst := dartBase second v arcs
      let wb := dst + arcs
      let rb := wb + arcs
      let x₁ := initial k₁ n j r out v arcs slotBase descBase base T step.layout mem
      let x₂ := initial k₂ n j r out v arcs slotBase descBase second T step.layout mem
      let start := Data.banks x₁ x₂.regs
      start.Bounded w →
      (∀ i (c : Fin 4), mem (slotBase + i.val * 6 + c.val) =
        NativeSlotRecord.fields step term.width (step.slotRow i) (Fin.castAdd 2 c)) →
      (∀ i, mem (slotBase + i.val * 6 + 5) =
        NativeSlotRecord.fields step term.width (step.slotRow i) 5) →
      (∀ i : Fin m, mem (descBase + i.val * 4 + 2) =
        (arcNumber n _ _ (step.motifArc (step.motifAt i))).val) →
      T.Allocated n (2 ^ j) base → T.Holds step mem →
      slotBase + arcs * 6 ≤ base → descBase + m * 4 ≤ base →
      Fits w (9 * arcCount n j r * out) → Fits w (rb + arcs) →
      let widthArgs := StridedScatter.initial arcs src (slotBase + 5) 6 wb mem
      let routeArgs := StridedScatter.initial arcs src dst 1 rb mem
      let finish := Data.banks widthArgs routeArgs.regs
      ∃ y, ExecWithin w program (Data.banks start finish.regs) y
          (C * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) + 20 * arcs + 16) ∧
        (∀ a, y.mem (wb + (arcNumber _ _ _ a).val) =
          (step.outputNumbering.network term.network).width a) ∧
        (∀ a, y.mem (rb + (arcNumber _ _ _ a).val) = (arcNumber _ _ _ (B.route a)).val) ∧
        (∀ i, y.mem (src + i.val) = (arcNumber _ _ _ (step.sourceDart i)).val) ∧
        ∀ a < base, y.mem a = mem a := by
  obtain ⟨k₁, k₂, C, p, both⟩ := NativePairedDarts.exists_builder
  refine ⟨k₁, k₂, C, p.followedBy (StridedScatter.code.followedBy StridedScatter.code), ?_⟩
  intro n j r out w slotBase descBase base A B step K inst N term T mem
    nodes v baseDarts arcs m src second dst wb rb x₁ x₂ start bounded rows widthRow ids
    alloc graph slotsEnd idsEnd keyFit room widthArgs routeArgs finish
  have size := slotRow_count n j r out step.layout
  change _ = arcs at size
  have srcEnd : src + arcs ≤ wb := base_le_dart_end second v arcs
  have pairRoom : Fits w (dst + arcs) := room.of_le (by change wb ≤ wb + arcs + arcs; omega)
  obtain ⟨a, pair, frame, sources, targets⟩ := both (w := w) (slotBase := slotBase)
    (descBase := descBase) (base := base) step T term.width mem (by rw [size]; exact bounded)
    rows ids alloc graph (size.symm ▸ slotsEnd) idsEnd
    (by rw [size]; exact pairRoom) keyFit
  simp only [size] at pair sources targets
  have widths (i) : a.mem (slotBase + i.val * 6 + 5) =
      NativeSlotRecord.fields step term.width (step.slotRow i) 5 := by
    have lt := i.isLt.trans_le size.le
    exact (frame _ (by omega)).trans (widthRow i)
  have before := (base_le_dart_end base v arcs).trans srcEnd
  obtain ⟨z, numbered, widthAt, routeAt, keep⟩ := NativeNumberedChild.scatter_exec step N term
    a.mem sources targets widths srcEnd (le_refl wb)
    (slotsEnd.trans before) (le_refl rb) room
  obtain ⟨y, run, yz⟩ := pair.followedBy numbered rfl
  have clock : C * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) + 12 +
      (20 * arcs + 4) ≤
      C * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) + 20 * arcs + 16 := by omega
  refine ⟨y, run.mono clock, ?_⟩
  rw [show y.mem = z.mem from congrArg Data.mem yz]
  refine ⟨widthAt, routeAt, ?_, fun addr h => (keep _ (h.trans_le before)).trans (frame addr h)⟩
  intro i
  have hi := i.isLt.trans_le size.le
  exact (keep _ ((Nat.add_lt_add_left hi src).trans_le srcEnd)).trans (sources i)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeTerminalChild
