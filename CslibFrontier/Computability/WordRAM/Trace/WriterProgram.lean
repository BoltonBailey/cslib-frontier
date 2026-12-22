/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PublicStreamPipeline
public import CslibFrontier.Computability.WordRAM.Trace.EventClock
import CslibFrontier.Computability.WordRAM.Randomized.Structured

/-!
# The native writer program and its public clock

The writer runs three phases and halts on the verdict register. Its assembly depends
only on the choice of that register. The public event circuit uses the same program
with a uniform tick budget, including the final halt.

## Main definitions

* `writerProgram` appends a halt to the pipeline. `writerInstructions` wraps its instructions.
* `writerClock` runs the event circuit for `writerTicks` ticks.
* `writerOperandBound` bounds the encoded operands for all verdict registers.

## Main results

* `run_writer` turns a bounded pipeline execution into the exact halted outcome.
* `writer_fields_fit` supplies the operand bounds for all choices of verdict register.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean Jobs Jobs.Writer BinaryChoice PublicControl RowAdjacency
open OutputBuses PublicBuses PublicWiring PublicClock EventOutput

/-- A clock for the fixed installer, writer, final readback loop and the final halt. -/
@[expose] def writerTicks (w n t : ℕ) : ℕ := (16 * w + 54) * t + 5 * (n / 8) + 11

/-- The instruction stream of the fixed writer contains the actual native assembly. -/
@[expose] def writerProgram (dst : Fin 23) : Program .exact 40 :=
  (StreamPipeline.code dst).program (StreamPipeline.writeBank dst)

/-- The writer uses no job instructions. Its program is embedded unchanged into the public clock. -/
@[expose] def writerInstructions (dst : Fin 23) : List (Instruction .exact 40) :=
  (writerProgram dst).map Instruction.native

/-- Any execution finishing before the tick budget leaves room for the final halt. -/
theorem run_writer_of_lt {w n t ticks : ℕ} (dst : Fin 23) {x result : Data 40}
    (h : ExecWithin w (StreamPipeline.code dst) x result ticks)
    (hticks : ticks < writerTicks w n t) :
    runRand w (erase (writerInstructions dst)) (writerTicks w n t) (.running ⟨0, x⟩) =
      pure (.halted (result.regs (StreamPipeline.writeBank dst)) result) := by
  obtain ⟨steps, ht, he⟩ := h
  rw [writerInstructions, erase_map_native, writerProgram]
  exact he.runRand_program _ (ht.trans_lt hticks)

/-- Execution of the assembled writer, including the halt that reads its verdict. -/
theorem run_writer {w n t : ℕ} (dst : Fin 23) {x result : Data 40} (hw : Fits w n.sqrt)
    (h : ExecWithin w (StreamPipeline.code dst) x result (StreamPipeline.clock w n t)) :
    runRand w (erase (writerInstructions dst)) (writerTicks w n t) (.running ⟨0, x⟩) =
      pure (.halted (result.regs (StreamPipeline.writeBank dst)) result) := by
  exact run_writer_of_lt dst h (Nat.lt_succ_of_le (StreamPipeline.clock_le w n t hw))

/-- A single operand bound for the finite family of writer programs. -/
def writerOperandBound : ℕ := Finset.univ.sup fun dst => maxOperand (writerInstructions dst)

/-- Every slot of every writer has encodable operands at any width covering the bound. -/
theorem writer_fields_fit {w : ℕ} (dst : Fin 23) (hw : Fits w writerOperandBound) (pc : ℕ) :
    let f := fields (writerInstructions dst)[pc]?
    Fits w f.first ∧ Fits w f.second ∧ Fits w f.third :=
  fields_fit_of_maxOperand (hw.of_le (Finset.le_sup
    (f := fun d => maxOperand (writerInstructions d)) (Finset.mem_univ dst))) pc

/-- The writer's fixed clock has the same compiled event interface as the original clock. -/
@[expose] def writerClock (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (w n t : ℕ) (dst : Fin 23) :
    let u := writerTicks w n t
    Circuit signature (clockWidth (rowWidth 40 (busWidth 40 w 0 u)) (w + 1) u)
      (u * ((40 + 2) * 1) + u * outputWidth w) :=
  let u := writerTicks w n t
  EventOutput.circuitry emit addr sel cmp family alu w (busWidth 40 w 0 u) u
    (word_le_busWidth _ _ _ _) (writerInstructions dst)

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
