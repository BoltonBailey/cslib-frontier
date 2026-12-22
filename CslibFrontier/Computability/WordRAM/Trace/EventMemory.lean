/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.EventOutput
public import CslibFrontier.Computability.WordRAM.Trace.AdviceRecords

/-!
# Checking memory in a table of public events

Skip the leading status checks and take the probe prefix of each event row.
One shared advice trace checker appends a verdict without changing the clock outputs.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.EventOutput

open Circuits Circuits.Boolean BinaryChoice

/-- Select the probe prefix of each event row after the leading checks. -/
@[expose] def probePins (checks t w : ℕ) :
    Fin (t * probeWidth w) → Fin (checks + t * outputWidth w) :=
  fun i => let j := finProdFinEquiv.symm i
    Fin.natAdd checks (finProdFinEquiv (j.1, Fin.castAdd 3 j.2))

/-- Compute the physical pin from its probe row and offset. -/
theorem probePins_val (checks t w : ℕ) (i : Fin (t * probeWidth w)) :
    (probePins checks t w i).val =
      checks + (i.val % probeWidth w + outputWidth w * (i.val / probeWidth w)) := rfl

/-- Retain the physical clock outputs and append the verdict of the shared memory sorter. -/
@[expose] def checkMemory {n checks t w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (out : Circuit signature n (checks + t * outputWidth w)) :
    Circuit signature n ((checks + t * outputWidth w) + 1) :=
  ((Circuit.id signature (checks + t * outputWidth w)).append
    ((Probe.adviceTraceCheck (w + 1) w t advice).comp
      (Circuit.wiring signature (probePins checks t w)))).comp out

/-- The leading clock outputs are preserved verbatim. -/
theorem eval_checkMemory_outputs {n checks t w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (out : Circuit signature n (checks + t * outputWidth w)) (x : BitString n) :
    (checkMemory advice out).eval interpretation x ∘ Fin.castSucc = out.eval interpretation x := by
  funext i
  simp only [checkMemory, Circuit.eval_comp, Circuit.eval_append, Function.comp_apply,
    show i.castSucc = Fin.castAdd 1 i from rfl, Fin.append_left]
  rfl

/-- The final output recognizes replay of the raw probe wires from the fixed advice memory. -/
theorem eval_checkMemory_verdict {n checks t w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (out : Circuit signature n (checks + t * outputWidth w)) (x : BitString n) :
    (checkMemory advice out).eval interpretation x (Fin.last _) = true ↔
      (Probe.replayMemory (List.ofFn fun j =>
        Probe.readProbe (w + 1) w
          (BitString.block (out.eval interpretation x ∘ Fin.natAdd checks) j ∘ Fin.castAdd 3))
        (Probe.adviceMemory advice)).isSome := by
  rw [checkMemory, Circuit.eval_comp, Circuit.eval_append,
    show Fin.last (checks + t * outputWidth w) = Fin.natAdd (checks + t * outputWidth w) 0 from rfl,
    Fin.append_right, Circuit.eval_comp, Circuit.eval_wiring, Probe.eval_adviceTraceCheck]
  apply Iff.of_eq; congr 4; funext j; apply congrArg (Probe.readProbe (w + 1) w); funext i
  simp only [BitString.block_apply, Function.comp_apply, probePins, Equiv.symm_apply_apply]

end Cslib.WordRAM.RegisterTrace.Compiler.EventOutput
