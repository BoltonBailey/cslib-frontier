/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.StreamTapeInput
public import CslibFrontier.Computability.WordRAM.Trace.StreamReadback
import CslibFrontier.Computability.WordRAM.Trace.StreamTapeBounds
import CslibFrontier.Computability.WordRAM.Trace.StreamTapeVerdict

/-!
# Readback from the native tape writer

Combine the execution clock, parser verdict and memory equality with the reserved
stream layout. The result includes the zero cells after the last record.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.Writer

/-- One fixed initialized native writer accepts an accepted job tape within its charged clock
and leaves each reserved readback bit in its designated physical output cell. -/
theorem writeTapeCode_readback (w n base input : ℕ) (cmds : List (Option Command))
    (m : ℕ → ℕ) (dst : Fin 23) (js : List (List Bool)) (hn : 4096 ≤ n)
    (hsep : input + 2 * cmds.length ≤ base)
    (hfit : Fits w (base + (cmds.length + 2) * (n / 8) + 1))
    (hm : ∀ j < 2 * cmds.length, m (input + j) = (commandTape cmds)[j]?.getD 0)
    (hzero : ∀ a, base ≤ a → m a = 0)
    (hd : decode n.sqrt (cmds.filterMap id) = some js) :
    ∃ y : Data 23, ExecWithin w (writeTapeCode dst) (initialTape n base input cmds.length m) y
      ((6 * headerWidth n + 23) * cmds.length + 6) ∧ y.regs dst = 1 ∧
      ∀ i : Fin (processorCount w n cmds.length * (n / 8)),
        y.mem (base + i.val) = (writer w n cmds.length js i).toNat := by
  let out := tapeData cmds.length (initialTape n base input cmds.length m)
  have hv : tapeVerdict out = 1 := by
    change tapeVerdict (tapeData cmds.length (initialTape n base input cmds.length m)) = 1
    rw [initialTape_verdict n base input cmds m hsep hm, hd]
    rfl
  have he := writeTapeCode_initialized w n base input cmds.length m dst hn hsep hfit
  refine ⟨out.set dst (tapeVerdict out), he, by simp [hv], fun i => ?_⟩
  change out.mem (base + i.val) = _
  rw [show out.mem = _ from initialTape_mem_of_decode n base input cmds m js hsep hm hd,
    streamData_reserved w n cmds.length base hn js (decode_spec _ _ _ hd).2 m hzero]
  have ht : ¬ base + i.val < base := by omega
  have hb : m (base + i.val) = 0 := hzero _ (by omega)
  simp only [putBits_apply, ht, ite_false, Nat.add_sub_cancel_left, writer, hb]
  cases (reservedStream w n cmds.length js).flatten[i.val]? <;> rfl

end Cslib.WordRAM.RegisterTrace.Jobs.Writer
