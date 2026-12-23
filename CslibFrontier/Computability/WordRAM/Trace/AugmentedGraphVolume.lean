/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedPublicGraph
public import CslibFrontier.Computability.WordRAM.Trace.CanonicalConsumer
import CslibFrontier.Computability.WordRAM.Trace.PublicGraphSize
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Tactic.Fits
import Cslib.Foundations.Data.Polynomial.Monotone

/-!
# Processor volume of the augmented public graph

The packed count of the augmented public graph `augmentedGraphCircuit` uses one processor word
per batch of checker vertices and one per reserved private chunk. Its two clocks each cost a
fixed polynomial per live row, and the command seeds and final stream reads enlarge one memory
sorter. So the processor words times the processor width are at most the live rows times a
fixed polynomial of the word width, plus a linear chunk overhead.

## Main definitions

* `packedProcessorCount`: the checker words of a circuit plus the private chunk words of the
  clock.
* `augmentedRows`: the live rows of both clocks and of the augmented memory sorter.

## Main results

* `augmentedRows_le`: the live rows are linear in the clock, the program, the advice and the
  writer program, with a coefficient linear in the word width.
* `exists_augmentedAllocation_word`: the processor words of the augmented graph times the
  processor width are at most the live-row bound times a fixed polynomial of the word width,
  plus a linear chunk overhead.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PublicCount

open Circuits Circuits.Boolean Jobs Jobs.Writer PairSweep PublicControl RowAdjacency
open OutputBuses PublicBuses PublicWiring PublicClock EventOutput Probe
open Polynomial

/-- The packed checker words of a circuit followed by the private chunk words of a clock. -/
@[expose] def packedProcessorCount {inputs outputs : ℕ} (c : Circuit signature inputs outputs)
    (w width t : ℕ) : ℕ :=
  checkerWordCount c width + processorCount w width t

/-- The processor bits are linear in the circuit dimensions, the clock charge and one
processor width. -/
private theorem packedProcessorCount_volume {inputs outputs : ℕ}
    (c : Circuit signature inputs outputs) (w width t : ℕ) (hw : 24 ≤ width) :
    packedProcessorCount c w width t * width ≤
      141 * (inputs + c.size + outputs) + 30 * (w + 1) * t + 49 * width := by
  have hcheck := checkerWordCount_volume c width hw
  have hmul : processorCount w width t * (width / 8) ≤ 2 * (w + 1) * t + width / 8 :=
    StreamPipeline.bitCount_le w width t
  have hcap := Nat.mul_le_mul_left (processorCount w width t)
    (show width ≤ 15 * (width / 8) by omega)
  have hcap' : 15 * (width / 8) ≤ 2 * width := by omega
  unfold packedProcessorCount
  rw [Nat.add_mul]
  linarith

/-- The input and output ports of one checked public clock are at most its live rows times a
quadratic of any bound `z` on its `sizeWidth`. -/
private theorem clockPorts_le (r w k t p advice z : ℕ)
    (hz : sizeWidth r w k t p advice ≤ z) :
    clockWidth (rowWidth r k) (w + 1) t + (t * ((r + 2) * 1) + t * outputWidth w + 1) ≤
      (t + 1) * (z ^ 2 + 3 * z + 1) := by
  unfold sizeWidth at hz
  dsimp only at hz
  have he : outputWidth w ≤ z := by
    change ((w + 1) + w) + 1 + 3 ≤ z
    omega
  have hrow : rowWidth r k ≤ z ^ 2 := (Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq z).symm
  have h1 := Nat.mul_le_mul_left (t + 1) hrow
  have h2 := Nat.mul_le_mul_left t he
  have h3 := Nat.mul_le_mul_left t (show w + 1 + (r + 2) ≤ 2 * z by omega)
  unfold clockWidth
  linarith

/-- The writer's clock has no more gates than the checked public clock of the writer program
with empty advice. -/
private theorem writerClock_le_checked (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) (r w n t : ℕ) (dst : Fin 23) :
    (writerClock emit addr sel cmp family alu w n t dst).size ≤
      (graphCircuit emit addr sel cmp family alu w (writerInstructions dst) (writerTicks w n t)
        (writerInitial r w n t) []).size := by
  simp only [graphCircuit, writerClock, checkMemory, Circuit.size_comp, Circuit.size_append,
    Circuit.id, Circuit.size_wiring]
  omega

/-- The live rows of the public clock, of the writer's clock and of the augmented memory
sorter, which reads three command seeds per public tick, the writer's probes and the final
stream reads. -/
def augmentedRows (w n t instructions advice writerLength : ℕ) : ℕ :=
  (t + instructions + advice + 1) + (writerTicks w n t + writerLength + 1) +
    (t * 3 + writerTicks w n t + StreamPipeline.bitCount w n t) + 1

/-- The live rows are linear in the clock, the program, the advice and the writer program,
with a coefficient linear in the word width, plus one chunk overhead. -/
theorem augmentedRows_le (w n t instructions advice writerLength : ℕ) :
    augmentedRows w n t instructions advice writerLength ≤
      (34 * w + 114) * t + 11 * (n / 8) + instructions + advice + writerLength + 25 := by
  have hb := StreamPipeline.bitCount_le w n t
  unfold augmentedRows writerTicks
  nlinarith only [hb]

/-- The local dimensions of both clocks and the depth of the augmented memory sorter. -/
private def augmentedSizeWidth (r w n t pc instructions advice writerLength : ℕ) : ℕ :=
  sizeWidth r w (busWidth r w pc t) t instructions advice +
    sizeWidth 40 w (busWidth 40 w 0 (writerTicks w n t)) (writerTicks w n t) writerLength 0 +
      64 * ((w + 1) + w +
        Nat.clog 2 (t * 3 + writerTicks w n t + StreamPipeline.bitCount w n t) + 1)

/-- The processor words of the augmented graph times the processor width are at most the live
rows times a fixed polynomial of `augmentedSizeWidth`, plus one chunk overhead. -/
private theorem exists_augmentedAllocation_poly (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) :
    ∃ Q : Polynomial ℕ, ∀ {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r))
      (s : Registers r) (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
      (dst : Fin 23) (h : WriterFits r (w + 1) n t), 24 ≤ n →
      let W := w + 1
      let rows := augmentedRows W n t p.length advice.length (writerInstructions dst).length
      let z := augmentedSizeWidth r W n t s.pc p.length advice.length
        (writerInstructions dst).length
      packedProcessorCount (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice
        dst h) W n t * n ≤ rows * Q.eval z + 49 * n := by
  obtain ⟨P, hP⟩ := exists_publicSize_poly emit addr sel cmp family alu
  refine ⟨C 141 * (C 2 * P + C 4 * X ^ 3 + C 2 * X ^ 2 + C 22 * X + C 19) + C 30 * X,
    fun {r} w n t p s advice dst h hn => ?_⟩
  intro W rows z
  let u := writerTicks W n t
  let l := (writerInstructions dst).length
  let L := StreamPipeline.bitCount W n t
  let za := sizeWidth r W (busWidth r W s.pc t) t p.length advice.length
  let zb := sizeWidth 40 W (busWidth 40 W 0 u) u l 0
  let d := Nat.clog 2 (t * 3 + u + L)
  have hr : rows =
      (t + p.length + advice.length + 1) + (u + l + 1) + (t * 3 + u + L) + 1 := rfl
  have hz : z = za + zb + 64 * ((W + 1) + W + d + 1) := rfl
  have hza : za ≤ z := by omega
  have hzb : zb ≤ z := by omega
  have hA := (clockPorts_le r W (busWidth r W s.pc t) t p.length advice.length z hza).trans
    (Nat.mul_le_mul_right _ (show t + 1 ≤ rows by omega))
  have hB := (clockPorts_le 40 W (busWidth 40 W 0 u) u l 0 z hzb).trans
    (Nat.mul_le_mul_right _ (show u + 1 ≤ rows by omega))
  have hC := (eight_mul_size_traceCheck_le_cube (d := d) (a := W + 1) (w := W) (z := z)
    (by omega)).trans (Nat.mul_le_mul_right _ ((Nat.pow_clog_le_mul (by decide)
      (by dsimp [u, writerTicks]; omega)).trans
        (Nat.mul_le_mul_left 2 (show t * 3 + u + L ≤ rows by omega))))
  let ca := graphCircuit emit addr sel cmp family alu W p t s advice
  let cb := writerClock emit addr sel cmp family alu W n t dst
  have hca : ca.size ≤ rows * P.eval z :=
    (hP W p t s advice).trans (Nat.mul_le_mul (by omega) (P.monotone_eval hza))
  have hcb : cb.size ≤ rows * P.eval z :=
    (writerClock_le_checked emit addr sel cmp family alu r W n t dst).trans
      ((hP W (writerInstructions dst) u (writerInitial r W n t) []).trans
        (Nat.mul_le_mul (show u + l + 1 ≤ rows by omega) (P.monotone_eval hzb)))
  let G := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
  have hg : G.size = ca.size + cb.size + (traceCheck d (W + 1) W).size + 6 :=
    size_augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
  refine (packedProcessorCount_volume G W n t hn).trans ?_
  have hG : let inA := clockWidth (rowWidth r (busWidth r W s.pc t)) (W + 1) t
      let inB := clockWidth (rowWidth 40 (busWidth 40 W 0 u)) (W + 1) u
      let outA := t * ((r + 2) * 1) + t * outputWidth W + 1
      let outB := u * ((40 + 2) * 1) + u * outputWidth W
      (inA + inB + L) + G.size + (outA + outB + L + 1) ≤
        rows * (2 * P.eval z + 4 * z ^ 3 + 2 * z ^ 2 + 22 * z + 19) := by
    dsimp only
    rw [hg]
    linarith only [hA, hB, hca, hcb, hC, hr, Nat.zero_le (rows * z ^ 3), Nat.zero_le (rows * z)]
  refine (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left 141 hG)
    ((Nat.mul_le_mul (Nat.mul_le_mul_left 30 (show W + 1 ≤ z by omega))
      (show t ≤ rows by omega)).trans_eq
      (Nat.mul_comm ..))) _).trans_eq ?_
  simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
  ring

/-- When the processor width is at least 24, the register count is at most the word width, and
the program counter and all charged rows fit the word, `augmentedSizeWidth` is linear in the
word width. -/
private theorem augmentedSizeWidth_le_word (r w n t pc instructions advice writerLength : ℕ)
    (hn : 24 ≤ n) (hr : r ≤ w) (hpc : Fits w pc)
    (hrows : Fits w (augmentedRows w n t instructions advice writerLength)) :
    augmentedSizeWidth r w n t pc instructions advice writerLength ≤ 1024 * w + 3712 := by
  unfold augmentedRows at hrows
  have ha := sizeWidth_le_word r w pc t instructions advice (hr.trans_lt Nat.lt_two_pow_self) hpc
    (by fits) (by fits) (by fits)
  have hb := sizeWidth_le_word 40 w 0 (writerTicks w n t) writerLength 0
    (hrows.of_le (by unfold writerTicks; omega)) (by fits) (by fits) (by fits) (by fits)
  have hc : Nat.clog 2 (t * 3 + writerTicks w n t + StreamPipeline.bitCount w n t) ≤ w :=
    (Nat.clog_le_iff_le_pow (by decide)).2
      (show Fits w (t * 3 + writerTicks w n t + StreamPipeline.bitCount w n t) by fits).le
  unfold augmentedSizeWidth
  omega

/-- When the processor width `n` is at least 24, the register count is at most `W`, and the
program counter and the live rows of `augmentedRows` fit `W`, the processor words of the
augmented graph times the processor width are at most the live-row bound of `augmentedRows_le`
times a fixed polynomial of the word width, plus a linear chunk overhead. -/
theorem exists_augmentedAllocation_word (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) :
    ∃ Q : Polynomial ℕ, ∀ {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r))
      (s : Registers r) (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
      (dst : Fin 23) (h : WriterFits r (w + 1) n t),
      let W := w + 1
      24 ≤ n → r ≤ W → Fits W s.pc →
      Fits W (augmentedRows W n t p.length advice.length (writerInstructions dst).length) →
      packedProcessorCount (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice
        dst h) W n t * n ≤
        ((34 * W + 114) * t + 11 * (n / 8) + p.length + advice.length +
          (writerInstructions dst).length + 25) * Q.eval W + 49 * n := by
  obtain ⟨P, hP⟩ := exists_augmentedAllocation_poly emit addr sel cmp family alu
  refine ⟨P.comp (C 1024 * X + C 3712), fun {r} w n t p s advice dst h hn hr hpc hrow => ?_⟩
  rw [eval_comp, eval_add, eval_mul, eval_C, eval_X, eval_C]
  exact (hP w n t p s advice dst h hn).trans (Nat.add_le_add_right (Nat.mul_le_mul
    (augmentedRows_le ..) (P.monotone_eval (augmentedSizeWidth_le_word r (w + 1) n t s.pc
      p.length advice.length _ hn hr hpc hrow))) _)

end Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
