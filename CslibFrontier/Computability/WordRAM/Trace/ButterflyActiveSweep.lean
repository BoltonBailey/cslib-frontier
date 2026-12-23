/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalOffsetSweep
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalSelector

/-!
# Check the active offsets of a chronological bucket

The selector runs at every physical offset. Both the event check and the column check
need the selected addresses only within the active clock window. Outside the window a
single write contributes one to the conjunction.

## Main definitions

* `code` guards the supplied check and sweeps the whole physical bucket.

## Main results

* `exec` identifies the verdict with the check on the active offsets. The check's input
  contract need only hold on the taken branch.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.ActiveSweep


variable {s : ℕ} (select check : Code .exact s) (zero active result : Fin s)

private def step : Code .exact s :=
  .seq select (.branch (.eq active zero) (.op (.const result 1)) check)

/-- Reset the template at every offset, and skip the reader on inactive rows. -/
def code (offset : Fin s) : Code .exact (4 + s + s) :=
  OffsetSweep.code (step select check zero active result) offset result

/-- The selector provides the inputs for the reader only inside the clock window.
The time bound includes the selector, the branch and the reset at every offset. -/
theorem exec {N m T U : ℕ} (offset : Fin s) (L : Layout) (template scratch : Data s)
    (accept : Fin N → Prop) (room : Fits m N)
    (run : ∀ o : Fin N, ∃ y,
      ExecWithin m select (template.set offset o.val) y T ∧ y.mem = template.mem ∧
      y.regs zero = 0 ∧ y.regs active ≤ 1 ∧
      (y.regs active = 1 ↔ L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop) ∧
      (y.regs active = 1 → ∃ z, ExecWithin m check y z U ∧ z.mem = y.mem ∧
        z.regs result ≤ 1 ∧ (z.regs result = 1 ↔ accept o))) :
    ∃ y, ExecWithin m (code select check zero active result offset)
        (OffsetSweep.initial N template scratch) y
        (N * (T + (U + 2) + s + 6) + 2) ∧ y.mem = template.mem ∧
      y.regs (OffsetSweep.verdict s) ≤ 1 ∧ (y.regs (OffsetSweep.verdict s) = 1 ↔
        ∀ o : Fin N, L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop → accept o) := by
  let good (i : ℕ) := ∀ hi : i < N,
    L.first ≤ L.origin + i ∧ L.origin + i < L.stop → accept ⟨i, hi⟩
  have all : (∀ i < N, good i) ↔
      ∀ o : Fin N, L.first ≤ L.origin + o.val ∧ L.origin + o.val < L.stop → accept o :=
    ⟨fun h o => h o o.isLt o.isLt, fun h i _ hi => h ⟨i, hi⟩⟩
  rw [← all]
  apply OffsetSweep.exec (step select check zero active result) offset result good
    template scratch room
  intro i hi
  obtain ⟨y, hy, hm, hz, hb, ha, next⟩ := run ⟨i, hi⟩
  change (y.regs active = 1 ↔ L.first ≤ L.origin + i ∧ L.origin + i < L.stop) at ha
  by_cases h : y.regs active = 1
  · obtain ⟨z, hrun, hmem, hbit, hv⟩ := next h
    have branch : ¬(Cond.eq active zero).Holds y := by simp [Cond.Holds, hz, h]
    exact ⟨z, hy.seq (ExecWithin.branch_neg branch hrun), hmem.trans hm, hbit,
      hv.trans ⟨fun ok _ _ => ok, fun ok => ok hi (ha.mp h)⟩⟩
  · have branch : (Cond.eq active zero).Holds y := by
      change y.regs active = y.regs zero
      omega
    have one : Fits m 1 := room.of_le (by omega)
    have bit : (y.set result 1).regs result = 1 := by simp [Data.set]
    refine ⟨y.set result 1, hy.seq ((ExecWithin.branch_pos branch (ExecWithin.const one)).mono
      (by omega)), hm, bit.le, ⟨fun _ _ hwin => ?_, fun _ => bit⟩⟩
    exact (h (ha.mpr hwin)).elim

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.ActiveSweep
