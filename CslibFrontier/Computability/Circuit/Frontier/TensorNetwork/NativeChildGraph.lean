/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalChild
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRoutedBase

/-!
# From stored slots to a child graph

`exists_builder` extracts the next base graph from the numbered route
tape. It preserves both numbered tapes, the departure ordinals and the
memory below the ranking workspace.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildGraph

open WordRAM Geometry SixPartyLayout ShrinkVertexStep NativeChildDartTable

/-- Build the next shrinking graph by reading the zero lane of each base dart
after the two ranking and scatter passes. -/
theorem exists_builder : ∃ (k₁ k₂ C : ℕ)
    (program : Code .exact (NativeTerminalChild.Registers k₁ k₂ + 14)),
    ∀ {n j next tail w slotBase descBase base : ℕ}
      {A : Level n (2 ^ j) (shrinkBits j (shrinkBits next tail))}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ next) (shrinkBits next tail)}
      (step : ShrinkVertexStep A B) {K : Type} [CommSemiring K] (N : A.Network K)
      (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout (2 ^ next)
        (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
      (T : Tables) (child : ForbiddenRows.Arrays) (mem : ℕ → ℕ),
      let r := shrinkBits next tail
      let out := 2 ^ next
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
      Fits w (9 * arcCount n j r * out) → rb + arcs ≤ child.targets →
      child.targets + baseDarts ≤ child.shifts → child.shifts + baseDarts ≤ child.inverse →
      Fits w (child.inverse + baseDarts) →
      let widthArgs := StridedScatter.initial arcs src (slotBase + 5) 6 wb mem
      let routeArgs := StridedScatter.initial arcs src dst 1 rb mem
      let tapes := Data.banks widthArgs routeArgs.regs
      let graphArgs := ForbiddenRows.NativeRoutedBase.initial child rb baseDarts (2 ^ r) out mem
      ∃ y, ExecWithin w program (Data.banks (Data.banks start tapes.regs) graphArgs.regs) y
          (C * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) + 20 * arcs + 15 * baseDarts + 18) ∧
        ForbiddenRows.Graph B child y.mem ∧
        (∀ a, y.mem (wb + (arcNumber _ _ _ a).val) =
          (step.outputNumbering.network term.network).width a) ∧
        (∀ a, y.mem (rb + (arcNumber _ _ _ a).val) = (arcNumber _ _ _ (B.route a)).val) ∧
        (∀ i, y.mem (src + i.val) = (arcNumber _ _ _ (step.sourceDart i)).val) ∧
        ∀ a < base, y.mem a = mem a := by
  obtain ⟨k₁, k₂, C, p, number⟩ := NativeTerminalChild.exists_builder
  refine ⟨k₁, k₂, C, p.followedBy ForbiddenRows.NativeRoutedBase.code, ?_⟩
  intro n j next tail w slotBase descBase base A B step K inst N term T child mem r out nodes
    v baseDarts arcs m src second dst wb rb x₁ x₂ start bounded rows widthRow ids alloc graph
    slotsEnd idsEnd keyFit routeEnd targetEnd shiftEnd room widthArgs routeArgs tapes graphArgs
  have tapeFit : Fits w (rb + arcs) := room.of_le (by omega)
  obtain ⟨a, run, widths, routes, sources, frame⟩ := number (w := w) (slotBase := slotBase)
    (descBase := descBase) (base := base) step N term T mem bounded rows widthRow ids alloc graph
    slotsEnd idsEnd keyFit tapeFit
  obtain ⟨z, build, built, saved⟩ := ForbiddenRows.NativeRoutedBase.exec B child a.mem
    (fun i => by rw [← Level.arcNumber_zero]; exact routes _) routeEnd targetEnd shiftEnd room
  obtain ⟨y, both, view⟩ := run.followedBy build rfl
  have hy : y.mem = z.mem := congrArg Data.mem view
  have keep (k : ℕ) (hk : k < child.targets) : y.mem k = a.mem k :=
    (congrFun hy k).trans (saved k (.inl hk))
  have srcEnd : src + arcs ≤ wb := base_le_dart_end second v arcs
  have before : base ≤ wb := (base_le_dart_end base v arcs).trans srcEnd
  refine ⟨y, both.mono ?_, hy.symm ▸ built, ?_, ?_, ?_, ?_⟩
  · dsimp only [arcs, baseDarts, out, v, nodes, r]
    omega
  · intro e
    have h : (arcNumber _ _ _ e).val < arcs := (arcNumber _ _ _ e).isLt
    exact (keep _ (by omega)).trans (widths e)
  · intro e
    have h : (arcNumber _ _ _ e).val < arcs := (arcNumber _ _ _ e).isLt
    exact (keep _ (by omega)).trans (routes e)
  · intro i
    have h : i.val < arcs := i.isLt.trans_le (slotRow_count n j r out step.layout).le
    exact (keep _ (by omega)).trans (sources i)
  · intro k hk
    exact (keep _ (by omega)).trans (frame k hk)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildGraph
