/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedWriterTrace
public import CslibFrontier.Computability.WordRAM.Trace.EventMemory
public import CslibFrontier.Computability.WordRAM.Trace.EventDecode

/-!
# The public clock and writer with fixed stream outputs

The original circuit supplies the command bits for a writer. Its event probes and
the proposed final reads share one memory check. The read bits remain accessible
on the output bus.

## Main results

* `eval_attachWriter_outputs` preserves both circuits' outputs and the read bits.
* `eval_attachWriter_verdict` characterizes the final bit by memory replay.
* `size_attachWriter` charges the two circuits once each, one sorter and six gates.

-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.EventOutput

open Circuits Circuits.Boolean Jobs Probe

/-- Select the command bits, writer probes and proposed reads in checker input order. -/
@[expose] def writerInputs (d o c u w n : ℕ) (source : Fin d → Fin o) :
    Fin (d + (u * probeWidth (w + 1) + n)) →
      Fin ((o + (c + u * outputWidth (w + 1))) + n) :=
  Fin.addCases (fun i => Fin.castAdd n (Fin.castAdd _ (source i)))
    (Fin.addCases (fun i => Fin.castAdd n (Fin.natAdd o (probePins c u (w + 1) i)))
      (Fin.natAdd _))

/-- Glue the original clock directly to the writer's command source. The output bus keeps
both clocks' checks and physical events, all late read bits in reserved positions, and
the single memory verdict for the writer. -/
@[expose] def attachWriter {x y o c u w n d : ℕ} (original : Circuit signature x o)
    (writer : Circuit signature y (c + u * outputWidth (w + 1)))
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (source : Fin d → Fin o) (src : Fin d → Fin (2 ^ ((w + 1) + 1)))
    (dst : Fin n → Fin (2 ^ ((w + 1) + 1))) :
    Circuit signature ((x + y) + n) (((o + (c + u * outputWidth (w + 1))) + n) + 1) :=
  ((Circuit.id signature _).append
    ((augmentedWriterCheck ((w + 1) + 1) w d u n advice src dst).comp
      (Circuit.wiring signature (writerInputs d o c u w n source)))).comp
    ((original.parallel writer).parallel (Circuit.id signature n))

/-- All outputs except the last are precisely the two original buses and proposed reads. -/
theorem eval_attachWriter_outputs {x y o c u w n d : ℕ} (original : Circuit signature x o)
    (writer : Circuit signature y (c + u * outputWidth (w + 1)))
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (source : Fin d → Fin o) (src : Fin d → Fin (2 ^ ((w + 1) + 1)))
    (dst : Fin n → Fin (2 ^ ((w + 1) + 1))) (xs : BitString x) (ys : BitString y)
    (bs : BitString n) :
    (attachWriter original writer advice source src dst).eval interpretation
        (Fin.append (Fin.append xs ys) bs) ∘ Fin.castSucc =
      Fin.append (Fin.append (original.eval interpretation xs) (writer.eval interpretation ys))
        bs := by
  funext i
  simp only [attachWriter, Circuit.eval_comp, Circuit.eval_append, Function.comp_apply,
    show i.castSucc = Fin.castAdd 1 i from rfl, Fin.append_left, Circuit.id, Circuit.eval_wiring,
    Function.comp_apply, id_eq]
  simp only [Circuit.eval_parallel, Fin.append_comp_castAdd, Fin.append_comp_natAdd,
    Circuit.eval_wiring, Function.comp_id]

private theorem eval_writerInputs {d o c u w n : ℕ} (source : Fin d → Fin o)
    (x : BitString o) (y : BitString (c + u * outputWidth (w + 1))) (bs : BitString n) :
    Fin.append (Fin.append x y) bs ∘ writerInputs d o c u w n source =
      Fin.append (x ∘ source) (Fin.append (y ∘ probePins c u (w + 1)) bs) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [writerInputs]
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) j <;> simp [writerInputs]

/-- Checking the augmented writer graph constrains all final read values to the memory left
by the live writer, initialized from the actual original command wires. -/
theorem eval_attachWriter_verdict {x y o c u w n d : ℕ} (original : Circuit signature x o)
    (writer : Circuit signature y (c + u * outputWidth (w + 1)))
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (source : Fin d → Fin o) (src : Fin d → Fin (2 ^ ((w + 1) + 1)))
    (dst : Fin n → Fin (2 ^ ((w + 1) + 1)))
    (xs : BitString x) (ys : BitString y) (bs : BitString n) :
    (attachWriter original writer advice source src dst).eval interpretation
        (Fin.append (Fin.append xs ys) bs) (Fin.last _) = true ↔
      ∃ mem, replayMemory (List.ofFn fun i =>
        readProbe (w + 1) (BitString.block (writer.eval interpretation ys ∘ Fin.natAdd c) i))
        (commandMemory src (original.eval interpretation xs ∘ source) (adviceMemory advice)) =
          some mem ∧ ∀ i : Fin n, mem (dst i) = (bs i).toNat := by
  rw [attachWriter, Circuit.eval_comp, Circuit.eval_append,
    show Fin.last ((o + (c + u * outputWidth (w + 1))) + n) = Fin.natAdd _ 0 from rfl,
    Fin.append_right, Circuit.eval_comp, Circuit.eval_wiring]
  simp only [Circuit.eval_parallel, Fin.append_comp_castAdd, Fin.append_comp_natAdd,
    Circuit.id, Circuit.eval_wiring, Function.comp_id, eval_writerInputs]
  have h := eval_augmentedWriterCheck advice dst src (original.eval interpretation xs ∘ source)
    (writer.eval interpretation ys ∘ probePins c u (w + 1)) bs
  rw [h]
  have hprobes :
      Probe.readProbe ((w + 1) + 1) (w + 1) ∘
        BitString.block (writer.eval interpretation ys ∘ probePins c u (w + 1)) =
      fun j => readProbe (w + 1)
        (BitString.block (writer.eval interpretation ys ∘ Fin.natAdd c) j) := by
    funext j
    apply congrArg (Probe.readProbe ((w + 1) + 1) (w + 1))
    funext i
    simp only [BitString.block_apply, Function.comp_apply, probePins, Equiv.symm_apply_apply]
  rw [hprobes]

/-- The augmentation adds one shared sorter and six constants, with both original
clock circuits used exactly once. -/
theorem size_attachWriter {x y o c u w n d : ℕ} (original : Circuit signature x o)
    (writer : Circuit signature y (c + u * outputWidth (w + 1)))
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (source : Fin d → Fin o) (src : Fin d → Fin (2 ^ ((w + 1) + 1)))
    (dst : Fin n → Fin (2 ^ ((w + 1) + 1))) :
    (attachWriter original writer advice source src dst).size = original.size + writer.size +
      (traceCheck (Nat.clog 2 (advice.length + ((d + u) + n))) ((w + 1) + 1) (w + 1)).size + 6 := by
  simp only [attachWriter, Circuit.size_parallel, Circuit.size_comp, Circuit.size_append,
    Circuit.id, Circuit.size_wiring, size_augmentedWriterCheck]
  omega

end Cslib.WordRAM.RegisterTrace.Compiler.EventOutput
