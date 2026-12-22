/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeTerminalTransition
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeLabeledChild

/-!
# The labeled interior child in the shrinking arena

Use the same register prefix as a terminal step, followed by the graph and
label banks. All three banks are fixed before the admission decision.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildGraph

open WordRAM ForbiddenRows Geometry SixPartyLayout ShrinkVertexStep NativeChildDartTable NativeBlock

/-- Register image for the two rankings, scatters, routed base and next labels. -/
@[expose] def arenaRegs (k₁ k₂ n j next tail base : ℕ) (T : Tables) (flag : Bool)
    (child : ForbiddenRows.Arrays) : Fin (NativeTerminalChild.Registers k₁ k₂ + 14 + 50) → ℕ :=
  let r := shrinkBits next tail
  let out := 2 ^ next
  let nodes := n * 2 ^ tagBits (2 ^ j)
  let darts := nodes * out
  let a := arena n j r out base
  let start : Data (NativeTerminalChild.Registers k₁ k₂) :=
    ⟨NativeTerminalChild.arenaRegs k₁ k₂ n j r out base T flag, 0⟩
  let graph := NativeRoutedBase.initial child a.routes darts (2 ^ r) out 0
  let labels := NativeNextLabels.initial child nodes next (child.inverse + darts) 0
  ((start.banks graph.regs).banks labels.regs).regs

/-- Dispatch can read its initial zero in the same scatter bank as in the terminal step. -/
theorem arenaRegs_zero (k₁ k₂ n j next tail base : ℕ) (T : Tables) (flag : Bool)
    (child : ForbiddenRows.Arrays) :
    arenaRegs k₁ k₂ n j next tail base T flag child
      (((NativeTerminalChild.zeroReg k₁ k₂).castAdd 14).castAdd 50) = 0 := by
  simp only [arenaRegs, Data.banks, Fin.addCases_left, NativeTerminalChild.arenaRegs_zero]

/-- Admitted rows and the public space bounds suffice to build and label an interior child.
The graph arrays may have gaps, and all words below the ranking base survive. -/
theorem exists_arena_labeled_builder : ∃ (k₁ k₂ C : ℕ)
    (program : ℕ → Code .exact (NativeTerminalChild.Registers k₁ k₂ + 14 + 50)),
    ∀ {n j next tail newOut w base : ℕ}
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
      let a := arena n j r out base
      let src := dartBase a.rankBase v arcs
      (∀ b, Fits w (mem b)) → Rows step a term.width N mem →
      T.Allocated n (2 ^ j) a.rankBase → T.Holds step mem →
      Fits w (NativePairedDarts.wordEnvelope n j r out a.rankBase) →
      a.routes + arcs ≤ child.targets →
      child.targets + baseDarts ≤ child.shifts → child.shifts + baseDarts ≤ child.inverse →
      let labels := child.inverse + baseDarts
      let tables := NativeNextLabels.output child nodes next labels
      let endAddr := NativeNextLabels.frontier nodes next labels
      Fits w endAddr →
      ∃ y, ExecWithin w (program next)
          ⟨arenaRegs k₁ k₂ n j next tail base T step.layout child, mem⟩ y
          (C * (arcs + v + 1) + 2 * ((7 * out + 78) * arcs) + 20 * arcs + 15 * baseDarts + 18 +
            NativeNextLabels.time nodes next) ∧
        tables.toTables.Allocated nodes out endAddr ∧ tables.toTables.Holds nextStep y.mem ∧
        ForbiddenRows.Graph B tables y.mem ∧
        (∀ e, y.mem (a.widths + (arcNumber _ _ _ e).val) =
          (step.outputNumbering.network term.network).width e) ∧
        (∀ e, y.mem (a.routes + (arcNumber _ _ _ e).val) = (arcNumber _ _ _ (B.route e)).val) ∧
        (∀ i, y.mem (src + i.val) = (arcNumber _ _ _ (step.sourceDart i)).val) ∧
        ∀ b < a.rankBase, y.mem b = mem b := by
  obtain ⟨k₁, k₂, C, program, build⟩ := exists_labeled_builder
  refine ⟨k₁, k₂, C, program, ?_⟩
  intro n j next tail newOut w base A B D step nextStep K inst N term T child mem r out nodes
    v baseDarts arcs a src small rows alloc held bound routes targets shifts labels tables
    endAddr room
  obtain ⟨bounded, keys, slots, desc⟩ :=
    NativeTerminalChild.arena_bounds k₁ k₂ T step.layout mem small alloc bound
  exact build (slotBase := a.slots) (descBase := a.desc) (base := a.rankBase)
    step nextStep N term T child mem bounded (fun i c => rows.slot i (Fin.castAdd 2 c))
    (fun i => rows.slot i 5) rows.motif alloc held slots desc keys routes targets shifts room

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeChildGraph
