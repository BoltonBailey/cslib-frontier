/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.EventMemory
public import CslibFrontier.Computability.WordRAM.Trace.EventReplay

/-!
# Advice memory for a clock with idle probes

When the idle address starts at zero, the physical verdict checks precisely
the decoded accesses, even if the advice wrote that cell more than once.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.EventOutput

open Circuits Circuits.Boolean BinaryChoice

/-- Read the memory verdict after dropping the reserved idle reads.
The advice may contain addresses on either side of the reserved address. -/
theorem eval_checkMemory_accesses {n checks t w : ℕ}
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (out : Circuit signature n (checks + t * outputWidth w)) (x : BitString n)
    (blank : Probe.adviceMemory advice (2 ^ w) = 0) :
    let events := BitString.block (out.eval interpretation x ∘ Fin.natAdd checks)
    (∀ j, (readProbe w (events j)).address = 2 ^ w → readProbe w (events j) = idleProbe w) →
    ((checkMemory advice out).eval interpretation x (Fin.last _) = true ↔
      (Probe.replayMemory (accesses events) (Probe.adviceMemory advice)).isSome) := by
  intro events idle
  rw [replay_accesses events _ blank idle]
  exact eval_checkMemory_verdict advice out x

end Cslib.WordRAM.RegisterTrace.Compiler.EventOutput
