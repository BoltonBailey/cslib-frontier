/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeChildGraph
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextShrinkLabels

/-!
# Labeling the numbered child graph for the next shrinking step

`exists_labeled_builder` runs the child graph builder and initializes the
color and offset arrays in the same memory. Both tapes, the departure
ordinals and the earlier memory prefix survive the label passes.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildGraph

open WordRAM ForbiddenRows Geometry SixPartyLayout ShrinkVertexStep NativeChildDartTable

/-- Install the labels needed for the next admission while retaining both numbered tapes
and the departure ordinals. The same program family works for all shrinking steps. -/
theorem exists_labeled_builder : ∃ (k₁ k₂ C : ℕ)
    (program : ℕ → Code .exact (NativeTerminalChild.Registers k₁ k₂ + 14 + 50)),
    ∀ {n j next tail newOut w slotBase descBase base : ℕ}
      {A : Level n (2 ^ j) (shrinkBits j (shrinkBits next tail))}
      {B : Level (n * 2 ^ tagBits (2 ^ j)) (2 ^ next) (shrinkBits next tail)}
      {D : Level ((n * 2 ^ tagBits (2 ^ j)) * 2 ^ tagBits (2 ^ next)) newOut tail}
      (step : ShrinkVertexStep A B) (nextStep : ShrinkVertexStep B D)
      {K : Type} [CommSemiring K] (N : A.Network K)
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
      let labels := child.inverse + baseDarts
      let tables := NativeNextLabels.output child nodes next labels
      let endAddr := NativeNextLabels.frontier nodes next labels
      Fits w endAddr →
      let widthArgs := StridedScatter.initial arcs src (slotBase + 5) 6 wb mem
      let routeArgs := StridedScatter.initial arcs src dst 1 rb mem
      let tapes := Data.banks widthArgs routeArgs.regs
      let graphArgs := ForbiddenRows.NativeRoutedBase.initial child rb baseDarts (2 ^ r) out mem
      let graphStart := Data.banks (Data.banks start tapes.regs) graphArgs.regs
      let labelStart := NativeNextLabels.initial child nodes next labels mem
      ∃ y, ExecWithin w (program next) (graphStart.banks labelStart.regs) y
          (C * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) + 20 * arcs + 15 * baseDarts + 18 +
            NativeNextLabels.time nodes next) ∧
        tables.toTables.Allocated nodes out endAddr ∧ tables.toTables.Holds nextStep y.mem ∧
        ForbiddenRows.Graph B tables y.mem ∧
        (∀ a, y.mem (wb + (arcNumber _ _ _ a).val) =
          (step.outputNumbering.network term.network).width a) ∧
        (∀ a, y.mem (rb + (arcNumber _ _ _ a).val) = (arcNumber _ _ _ (B.route a)).val) ∧
        (∀ i, y.mem (src + i.val) = (arcNumber _ _ _ (step.sourceDart i)).val) ∧
        ∀ a < base, y.mem a = mem a := by
  obtain ⟨k₁, k₂, C, p, build⟩ := exists_builder
  refine ⟨k₁, k₂, C, fun j => p.followedBy (NativeNextLabels.code j), ?_⟩
  intro n j next tail newOut w slotBase descBase base A B D step nextStep K _ N term T child mem
    r out nodes v baseDarts arcs m src second dst wb rb x₁ x₂ start bounded rows widthRow ids
    alloc graph slotsEnd idsEnd keyFit routeEnd targetEnd shiftEnd labels tables endAddr room
    widthArgs routeArgs tapes graphArgs graphStart labelStart
  have lanes : Fits w (2 ^ r) := by
    have h := ((Data.banks_fits_iff x₁ x₂.regs).mp bounded.1).1
      (Fin.natAdd (NativeChildRankProducer.Registers k₁) (4 : Fin 14))
    simp only [x₁, initial, Data.banks, Fin.addCases_right] at h
    exact h
  have labelLe : labels ≤ endAddr := by
    change labels ≤ labels + 2 * (nodes * 2 ^ next) + nodes + nodes + length (2 ^ next)
    omega
  obtain ⟨a, graphRun, built, widths, routes, sources, earlier⟩ :=
    build (w := w) (base := base) (slotBase := slotBase) (descBase := descBase)
      step N term T child mem bounded rows widthRow ids alloc graph slotsEnd idsEnd keyFit
      routeEnd targetEnd shiftEnd (room.of_le labelLe)
  have shiftLe : child.shifts + baseDarts ≤ labels := shiftEnd.trans (Nat.le_add_right ..)
  have targetLe := targetEnd.trans ((Nat.le_add_right ..).trans shiftLe)
  obtain ⟨z, labelRun, ready, owned, routed, saved⟩ :=
    NativeNextLabels.exec nextStep child a.mem built (base := labels)
      targetLe le_rfl shiftLe room lanes
  obtain ⟨y, run, view⟩ := graphRun.followedBy labelRun rfl
  have same : y.mem = z.mem := congrArg Data.mem view
  have limit := routeEnd.trans ((Nat.le_add_right ..).trans targetLe)
  have srcEnd : src + arcs ≤ wb := base_le_dart_end second v arcs
  have before : base ≤ wb := (base_le_dart_end base v arcs).trans srcEnd
  have retain {k x : ℕ} (hk : k < labels) (h : a.mem k = x) : y.mem k = x :=
    (congrFun same _).trans ((saved k hk).trans h)
  refine ⟨y, run, ready, same.symm ▸ owned, same.symm ▸ routed, ?_, ?_, ?_, ?_⟩
  · intro e
    refine retain ?_ (widths e)
    have h : (arcNumber _ _ _ e).val < arcs := (arcNumber _ _ _ e).isLt
    omega
  · intro e
    refine retain ?_ (routes e)
    have h : (arcNumber _ _ _ e).val < arcs := (arcNumber _ _ _ e).isLt
    omega
  · intro i
    have h : i.val < arcs := i.isLt.trans_le (slotRow_count n j r out step.layout).le
    exact retain (by omega) (sources i)
  · exact fun i hi => retain (by omega) (earlier i hi)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildGraph
