/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PairSweepLabels
import Mathlib.Tactic.FinCases

/-!
# Unique complete labellings of the generated Boolean graph

The emitted pair and gate checks of `CircuitChecks` determine the bits on matched ports only.
`CompleteChecks` adds the remaining vertex checks: the literal checks pin ignored input and gate
operand fields and the last field of each output vertex to zero, and the active output boundary
copies its receiving port to the exterior slot. With these conditions, every circuit input has a
unique assignment to all raw vertex ports, including outputs and sources whose values do not flow
to a later gate.

## Main definitions

* `CompleteChecks`: the circuit checks together with the pinned zero fields and the output copy.

## Main results

* `labels_complete`: the labels from the actual circuit trace satisfy the complete checks.
* `CompleteChecks.outputCopy_eq`: a complete labelling has the evaluated circuit output in the
  exterior slot of each output vertex.
* `CompleteChecks.port_eq`: two complete labellings for the same input agree on every vertex port.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Jobs.CheckerPins

variable {n o : ℕ} (c : Circuit signature n o)
variable {L : Layout} (order : Fin L.count ≃ CircuitConsumer c) (rest : ℕ → ℕ)
variable (x : BitString n)

/-- In addition to the emitted pair and gate checks, an output boundary copies its
receiving bit to its exterior port and every ignored input, gate or output port is pinned zero. -/
structure CompleteChecks (bits : ℕ → Bool) extends CircuitChecks c L order rest x bits where
  /-- The middle input vertex field is unused. -/
  inputUnused : ∀ i : Fin n, bits (3 * i.val + 1) = false
  /-- Gate operand fields beyond the gate's arity are unused. -/
  gateUnused : ∀ (g : Fin c.size) (j : Fin 2),
    signature.Arity (c.program.lines g).op ≤ j.val → bits (3 * (n + g.val) + j.val) = false
  /-- The designated output field copies the receiving port. -/
  outputCopy : ∀ j : Fin o, Kind.copyBoundary.test
    (fun p => bits (3 * (n + c.size + j.val) + p.val)) = true
  /-- The last field of an output boundary is unused. -/
  outputUnused : ∀ j : Fin o, bits (3 * (n + c.size + j.val) + 2) = false

/-- The actual circuit trace labels every used port and satisfies the pinned zero fields. -/
theorem labels_complete (hW : L.wireCount = n + c.size + o) :
    CompleteChecks c order rest x (labels c order x) where
  toCircuitChecks := labels_check c order rest x hW
  inputUnused := labels_input_unused c order x
  gateUnused := labels_gate_unused c order x
  outputCopy := fun j => by
    have h₀ := (labels_check c order rest x hW).output_eq j
    simp only [circuitOwner_inr] at h₀
    simp [h₀, labels_output_copy]
  outputUnused := labels_output_unused c order x

variable {c order rest x}

/-- The exterior slot of each output vertex of a complete labelling carries the evaluated
circuit output. -/
theorem CompleteChecks.outputCopy_eq {bits : ℕ → Bool}
    (h : CompleteChecks c order rest x bits) (j : Fin o) :
    bits (3 * (n + c.size + j.val) + 1) = c.eval interpretation x j := by
  have he : bits (3 * (n + c.size + j.val)) = bits (3 * (n + c.size + j.val) + 1) := by
    simpa using h.outputCopy j
  have := h.output_eq j
  grind

private theorem CompleteChecks.gate_low_eq {bits bits' : ℕ → Bool}
    (h : CompleteChecks c order rest x bits) (h' : CompleteChecks c order rest x bits')
    (g : Fin c.size) (j : Fin 2) :
    bits (3 * (n + g.val) + j.val) = bits' (3 * (n + g.val) + j.val) := by
  by_cases hj : j.val < signature.Arity (c.program.lines g).op
  · let a : CircuitConsumer c := .inl ⟨g, ⟨j.val, hj⟩⟩
    have := circuit_receiving_value c L order rest bits h.pairs h.junctions a
    have := circuit_receiving_value c L order rest bits' h'.pairs h'.junctions a
    have := h.wire_eq ((c.program.lines g).wires ⟨j.val, hj⟩)
    have := h'.wire_eq ((c.program.lines g).wires ⟨j.val, hj⟩)
    grind
  · exact (h.gateUnused g j (Nat.le_of_not_lt hj)).trans
      (h'.gateUnused g j (Nat.le_of_not_lt hj)).symm

private theorem junction_eq {bits bits' : ℕ → Bool}
    (h : CircuitChecks c L order rest x bits) (h' : CircuitChecks c L order rest x bits')
    (hW : L.wireCount = n + c.size + o) (i : Fin L.count) (j : Fin 3) :
    bits (3 * (L.wireCount + i.val) + j.val) =
      bits' (3 * (L.wireCount + i.val) + j.val) := by
  have := pair_labels_unique c order rest x hW bits h i 1
  have := pair_labels_unique c order rest x hW bits' h' i 1
  have := h.junctions i
  have := h'.junctions i
  fin_cases j <;> grind

/-- For fixed exterior inputs, any two satisfying labels agree on every checked vertex port.
This includes output-copy slots and unpaired ports whose values are determined by the checks. -/
theorem CompleteChecks.port_eq {bits bits' : ℕ → Bool}
    (h : CompleteChecks c order rest x bits) (h' : CompleteChecks c order rest x bits')
    (hW : L.wireCount = n + c.size + o) (v : Fin (n + c.size + o + L.count)) (j : Fin 3) :
    bits (3 * v.val + j.val) = bits' (3 * v.val + j.val) := by
  by_cases hin : v.val < n
  · let i : Fin n := ⟨v.val, hin⟩
    fin_cases j
    · exact (h.pinned i).trans (h'.pinned i).symm
    · exact (h.inputUnused i).trans (h'.inputUnused i).symm
    · exact (h.wire_eq (.input i)).trans (h'.wire_eq (.input i)).symm
  by_cases hg : v.val < n + c.size
  · let g : Fin c.size := ⟨v.val - n, by omega⟩
    rw [show v.val = n + g.val by grind]
    by_cases hj : j.val < 2
    · exact h.gate_low_eq h' g ⟨j.val, hj⟩
    · rw [show j.val = 2 by omega]
      exact (h.wire_eq (.gate g)).trans (h'.wire_eq (.gate g)).symm
  by_cases ho : v.val < n + c.size + o
  · let out : Fin o := ⟨v.val - (n + c.size), by omega⟩
    rw [show v.val = n + c.size + out.val by grind]
    fin_cases j
    · exact (h.output_eq out).trans (h'.output_eq out).symm
    · exact (h.outputCopy_eq out).trans (h'.outputCopy_eq out).symm
    · exact (h.outputUnused out).trans (h'.outputUnused out).symm
  · let i : Fin L.count := ⟨v.val - (n + c.size + o), by omega⟩
    rw [show v.val = L.wireCount + i.val by grind]
    exact junction_eq h.toCircuitChecks h'.toCircuitChecks hW i j

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
