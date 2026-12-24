/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.NativeRectangleDiagram
public import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagram
public import CslibFrontier.Computability.WordRAM.Trace.VerifierExteriorSpec
import Mathlib.Tactic.FinCases

/-!
# The verifier diagram of the full checker rectangle

The rectangle diagram of a Boolean circuit `C` wires the packed checker graph of `C` and the
private processor's chunks. A verifier must control three kinds of cells: the terminal ports of
the circuit's inputs and gates, the exterior input cell of every circuit input, and the exterior
output cell of every circuit output. An exterior specification (`ExteriorSpec`) pins some
input and output cells to fixed bits and leaves the others free. The verifier diagram pins those
cells in the rectangle diagram and writes one guessed bit at each exterior site: each terminal
port and each free cell.

The guessed bits must not overwrite a linked slot. The terminal ports and the exterior input
cells are never linked. An exterior output cell is linked only when it is the source of a
stream link, so the spec must not leave a stream output free.

## Main definitions

* `Cslib.WordRAM.Probe.NativeTraceCheck.rectangleInputCell`,
  `Cslib.WordRAM.Probe.NativeTraceCheck.rectangleOutputCell`,
  `Cslib.WordRAM.Probe.NativeTraceCheck.rectangleTerminalSites`: the exterior input cells, the
  exterior output cells, and the terminal ports of the inputs and gates, in the full rectangle.
* `Cslib.WordRAM.Probe.NativeTraceCheck.rectangleExteriorSites`: the exterior sites of a spec.
* `Cslib.WordRAM.Probe.NativeTraceCheck.rectanglePin`: the cell-level pins of a spec.
* `Cslib.WordRAM.Probe.NativeTraceCheck.verifierDiagram`: the rectangle diagram with the spec's
  pins and with guessed bits at the exterior sites.

## Main results

* `Cslib.WordRAM.Probe.NativeTraceCheck.rectangleInputCell_ne_outputCell`: input and output
  cells are distinct.
* `Cslib.WordRAM.Probe.NativeTraceCheck.rectangleInputCell_not_linked`: no exterior input cell
  is linked.
* `Cslib.WordRAM.Probe.NativeTraceCheck.rectangleOutputCell_not_linked`: the exterior output
  cell of an output that is not a stream output is not linked.
* `Cslib.WordRAM.Probe.NativeTraceCheck.rectangleExteriorSites_not_linked`: if the spec leaves
  no stream output free, then no exterior site is linked.
-/

public section

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace.Jobs RegisterTrace.Jobs.CheckerPins
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Compiler.VerifierDiagram

section Cells

variable {a o : ℕ} (C : Circuit signature a o) (checker processor : Desc) (src n R : ℕ)

/-- The exterior input cell of each circuit input, in the full rectangle. -/
@[expose] def rectangleInputCell (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n) (hR : checkerWordCount C n ≤ R) :
    Fin a ↪ LinkerWords.Slot R n :=
  (Function.Embedding.inl.trans (checkerBoundary C checker n hn hh)).trans (liftSlots hR)

/-- The exterior output cell of each circuit output, in the full rectangle. -/
@[expose] def rectangleOutputCell (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n) (hR : checkerWordCount C n ≤ R) :
    Fin o ↪ LinkerWords.Slot R n :=
  (Function.Embedding.inr.trans (checkerBoundary C checker n hn hh)).trans (liftSlots hR)

/-- The terminal ports of the circuit's inputs and gates, in the full rectangle. The terminal
ports of the outputs are left out. -/
@[expose] def rectangleTerminalSites (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n) (hR : checkerWordCount C n ≤ R) :
    Fin (a + C.size) ↪ LinkerWords.Slot R n :=
  (Fin.castAddEmb o).trans (rectangleTerminalPorts C checker processor src n R hn hh hR)

/-- Lifted incidence slots with different ports are different. -/
private theorem lift_incidence_port {p count : ℕ} (P : (Fin count × Fin 3) ↪ LinkerWords.Slot p n)
    {R : ℕ} (hR : p ≤ R) {v v' : Fin count} {i j : Fin 3}
    (h : liftSlots hR (P (v, i)) = liftSlots hR (P (v', j))) : i = j :=
  congrArg Prod.snd (P.injective ((liftSlots hR).injective h))

variable {C checker processor src n R}

private theorem rectangleTerminalSites_third (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hR : checkerWordCount C n ≤ R) (w : Fin (a + C.size)) :
    ∃ v, rectangleTerminalSites C checker processor src n R hn hh hR w =
      rectangleThirdPort C checker n R hn hh hR v := by
  let N := nativeLayout C (checkerCircuitBase checker processor src n)
  let G := consumerLayout C N.consumers
  let m := circuitConsumerMemory C G (consumerOrder C) fun _ => 0
  obtain ⟨v, hv⟩ := packedTerminalFanoutPorts_third G m checker n hn hh (Fin.castAdd o w)
  exact ⟨v, congrArg (liftSlots hR) hv⟩

private theorem rectangleTerminalSites_ne_inputCell (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hR : checkerWordCount C n ≤ R) (w : Fin (a + C.size)) (i : Fin a) :
    rectangleTerminalSites C checker processor src n R hn hh hR w ≠
      rectangleInputCell C checker n R hn hh hR i := by
  obtain ⟨v, hv⟩ := rectangleTerminalSites_third hn hh hR w
  rw [hv]
  exact fun h => absurd (lift_incidence_port n _ hR h) (by decide)

private theorem rectangleTerminalSites_ne_outputCell (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hR : checkerWordCount C n ≤ R) (w : Fin (a + C.size)) (j : Fin o) :
    rectangleTerminalSites C checker processor src n R hn hh hR w ≠
      rectangleOutputCell C checker n R hn hh hR j := by
  obtain ⟨v, hv⟩ := rectangleTerminalSites_third hn hh hR w
  rw [hv]
  exact fun h => absurd (lift_incidence_port n _ hR h) (by decide)

/-- The exterior input cell of an input and the exterior output cell of an output are
different. -/
theorem rectangleInputCell_ne_outputCell (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hR : checkerWordCount C n ≤ R) (i : Fin a) (j : Fin o) :
    rectangleInputCell C checker n R hn hh hR i ≠ rectangleOutputCell C checker n R hn hh hR j :=
  fun h => absurd (lift_incidence_port n (packedIncidenceSlot checker n _ hn hh) hR (i := 0)
    (j := 1) h) (by decide)

/-- A boundary cell is linked in the full rectangle only if it is the exterior cell of a stream
output. -/
private theorem boundary_not_linked {count : ℕ} (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (hcap : checkerWordCount C n + count ≤ R)
    (q : Fin a ⊕ Fin o) (hq : ∀ i, q ≠ .inr (pins i)) :
    liftSlots ((Nat.le_add_right ..).trans hcap)
        (checkerBoundary C checker n (by omega) hh q) ∉
      Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
        hcap).endpoint := by
  have hR : checkerWordCount C n ≤ R := (Nat.le_add_right ..).trans hcap
  let A := writtenCheckerDiagram C checker processor src n (by omega) hh
  let left := A.endpoint.trans (liftSlots hR)
  let right := streamEndpoints C checker processor n count R hn hh hp pins hpin hcap
  let x := liftSlots hR (checkerBoundary C checker n (by omega) hh q)
  have hsplit : x ∈ Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins
      hpin hcap).endpoint ↔ x ∈ Set.range left ∨ x ∈ Set.range right := by
    dsimp only [rectangleDiagram]
    rw [range_appendEndpoints, Set.mem_union]
  change x ∉ _
  rw [hsplit]
  rintro (⟨z, hz⟩ | ⟨⟨i, j⟩, hj⟩)
  · exact checkerBoundary_not_linked C checker processor src n (by omega) hh q
      ⟨z, (liftSlots hR).injective hz⟩
  · fin_cases j
    · have he : right (i, 0) = liftSlots hR
          (checkerBoundary C checker n (by omega) hh (.inr (pins i))) := by
        exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
      change right (i, 0) = x at hj
      rw [he] at hj
      exact hq i ((checkerBoundary C checker n (by omega) hh).injective
        ((liftSlots hR).injective hj)).symm
    · have hrow := (checkerBoundary C checker n (by omega) hh q).1.isLt
      have hb := (finalStreamLink_bounds C checker processor n count hn hh hp pins i).2.1
      have hpos := congrArg (fun s : LinkerWords.Slot R n => s.1.val) hj
      change (finalStreamLink C checker processor n count (by omega) hh pins
        i).privateProcessor = (checkerBoundary C checker n (by omega) hh
          q).1.val at hpos
      exact hrow.not_ge (hpos ▸ hb)

/-- No exterior input cell is linked in the full rectangle. -/
theorem rectangleInputCell_not_linked {count : ℕ} (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (hcap : checkerWordCount C n + count ≤ R) (i : Fin a) :
    rectangleInputCell C checker n R (by omega) hh ((Nat.le_add_right ..).trans hcap) i ∉
      Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
        hcap).endpoint :=
  boundary_not_linked hn hh hp pins hpin hcap (.inl i) fun _ => Sum.inl_ne_inr

/-- The exterior output cell of an output that is not a stream output is not linked in the full
rectangle. -/
theorem rectangleOutputCell_not_linked {count : ℕ} (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (hcap : checkerWordCount C n + count ≤ R) (j : Fin o) (hj : j ∉ Set.range pins) :
    rectangleOutputCell C checker n R (by omega) hh ((Nat.le_add_right ..).trans hcap) j ∉
      Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
        hcap).endpoint :=
  boundary_not_linked hn hh hp pins hpin hcap (.inr j) fun i he =>
    hj ⟨i, (Sum.inr_injective he).symm⟩

end Cells

section Diagram

variable {a o : ℕ} {C : Circuit signature a o} {checker processor : Desc} {src n R count : ℕ}

/-- The exterior sites of a spec in the full rectangle: the terminal ports of the inputs and
gates, then the free input cells and the free output cells. -/
@[expose] def rectangleExteriorSites (spec : ExteriorSpec a o) (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n) (hR : checkerWordCount C n ≤ R) :
    spec.Site (a + C.size) ↪ LinkerWords.Slot R n :=
  spec.sites (rectangleTerminalSites C checker processor src n R hn hh hR)
    (rectangleInputCell C checker n R hn hh hR) (rectangleOutputCell C checker n R hn hh hR)
    (by exact rectangleTerminalSites_ne_inputCell hn hh hR)
    (by exact rectangleTerminalSites_ne_outputCell hn hh hR)
    (rectangleInputCell_ne_outputCell hn hh hR)

/-- Every exterior site is a packed incidence slot of the checker rows. -/
theorem rectangleExteriorSites_incidence (spec : ExteriorSpec a o) (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n) (hR : checkerWordCount C n ≤ R)
    (x : spec.Site (a + C.size)) :
    ∃ q, rectangleExteriorSites (processor := processor) (src := src) spec hn hh hR x =
      liftSlots hR (packedIncidenceSlot checker n (checkerVertexCount C) hn hh q) := by
  rcases x with w | i | j
  · obtain ⟨v, hv⟩ := rectangleTerminalSites_third hn hh hR w
    refine ⟨(v, 2), ?_⟩
    rwa [rectangleExteriorSites, ExteriorSpec.sites_terminal]
  · rw [rectangleExteriorSites, ExteriorSpec.sites_input]
    exact ⟨_, rfl⟩
  · rw [rectangleExteriorSites, ExteriorSpec.sites_output]
    exact ⟨_, rfl⟩

/-- The cell-level pins of a spec in the full rectangle. -/
@[expose] noncomputable def rectanglePin (spec : ExteriorSpec a o) (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n) (hR : checkerWordCount C n ≤ R) :
    LinkerWords.Slot R n → Option Bool :=
  spec.pin (rectangleInputCell C checker n R hn hh hR) (rectangleOutputCell C checker n R hn hh hR)

/-- The verifier diagram: the rectangle diagram with the spec's pins, and with the bits `τ`
written at the exterior sites in the order of `Fintype.equivFin`. By `assignedDiagram_reindex`,
any other order gives the same family of diagrams. -/
@[expose] noncomputable def verifierDiagram (spec : ExteriorSpec a o) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (hcap : checkerWordCount C n + count ≤ R)
    (τ : BitString (Fintype.card (spec.Site (a + C.size)))) :
    let N := nativeLayout C (checkerCircuitBase checker processor src n)
    LinkerWords.Diagram R n (2 * (consumerLayout C N.consumers).count + count * (n / 8)) :=
  let hR := (Nat.le_add_right ..).trans hcap
  ExteriorChoices.assignedDiagram
    (pinnedDiagram
      (rectangleDiagram C checker processor src n R count hn hh hp pins hpin hcap)
      (rectanglePin spec (by omega) hh hR))
    ((Fintype.equivFin _).symm.toEmbedding.trans
      (rectangleExteriorSites (processor := processor) (src := src) spec (by omega) hh hR)) τ

/-- If the spec leaves no stream output free, then no exterior site is linked in the full
rectangle. -/
theorem rectangleExteriorSites_not_linked (spec : ExteriorSpec a o) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (hcap : checkerWordCount C n + count ≤ R)
    (hfree : ∀ j, spec.output j = none → j ∉ Set.range pins)
    (x : spec.Site (a + C.size)) :
    rectangleExteriorSites (processor := processor) (src := src) spec (by omega) hh
        ((Nat.le_add_right ..).trans hcap) x ∉
      Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
        hcap).endpoint := by
  rcases x with w | i | j
  · rw [rectangleExteriorSites, ExteriorSpec.sites_terminal]
    exact rectangleTerminalPorts_not_linked C checker processor src n R count hn hh hp pins hpin
      hcap (Fin.castAdd o w)
  · rw [rectangleExteriorSites, ExteriorSpec.sites_input]
    exact rectangleInputCell_not_linked hn hh hp pins hpin hcap i.val
  · rw [rectangleExteriorSites, ExteriorSpec.sites_output]
    exact rectangleOutputCell_not_linked hn hh hp pins hpin hcap j.val (hfree j.val j.property)

end Diagram

end Cslib.WordRAM.Probe.NativeTraceCheck

end
