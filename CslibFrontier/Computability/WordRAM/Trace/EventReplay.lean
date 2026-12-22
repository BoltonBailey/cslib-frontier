/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.EventDecode

/-!
# Memory replay for decoded event rows

`accesses` omits probes at the reserved address. If that cell starts at zero and
only idle probes touch it, `replay_accesses` preserves both failure and final memory.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.EventOutput

open BinaryChoice

/-- Chronological memory accesses decoded from the public event rows. -/
@[expose] def accesses {w t : ℕ} (bits : Fin t → BitString (outputWidth w)) : List Probe :=
  (List.ofFn (readAccess w ∘ bits)).flatten

/-- Removing the reserved zero reads leaves memory replay unchanged. -/
theorem replay_accesses {w t : ℕ} (bits : Fin t → BitString (outputWidth w))
    (m : ℕ → ℕ) (hm : m (2 ^ w) = 0)
    (h : ∀ j, (readProbe w (bits j)).address = 2 ^ w →
      readProbe w (bits j) = idleProbe w) :
    Probe.replayMemory (accesses bits) m =
      Probe.replayMemory (List.ofFn fun j => readProbe w (bits j)) m := by
  induction t generalizing m with
  | zero => simp [accesses]
  | succ t ih =>
    have ht := fun i : Fin t => h i.succ
    simp only [accesses, List.ofFn_succ, List.flatten_cons, Function.comp_apply, readAccess]
    by_cases ha : (readProbe w (bits 0)).address = 2 ^ w
    · simp only [h 0 ha, idleProbe, Probe.address, ↓reduceIte, List.nil_append,
        Probe.replayMemory, hm]
      exact ih _ m hm ht
    · rw [ite_eq_right ha]
      cases hp : readProbe w (bits 0) with
      | read a v =>
        simp only [List.singleton_append, Probe.replayMemory]
        split
        · exact ih _ m hm ht
        · rfl
      | write a v =>
        have hm' : Function.update m a v (2 ^ w) = 0 := by
          rw [Function.update_of_ne _ _ _, hm]
          simpa [hp, Probe.address, ne_comm] using ha
        exact ih _ _ hm' ht

end Cslib.WordRAM.RegisterTrace.Compiler.EventOutput
