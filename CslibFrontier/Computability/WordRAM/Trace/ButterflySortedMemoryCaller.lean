/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflySortedMemoryRead
import CslibFrontier.Computability.WordRAM.CopyBankArgs
import CslibFrontier.Computability.WordRAM.RegisterFrame
import Cslib.Foundations.Data.Fin.Tuple
import Mathlib.Tactic.FinCases

/-!
# Pass the live field ends to the sorted-memory check

## Main definitions

* `check` fills a reusable reader template from a disjoint caller bank.

## Main results

* `exec` gives the sorted-memory predicate and preserves the caller, including memory.
  It needs no predecessor image when the flag is clear.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryRead.Caller

private def target : Fin 7 → Fin 58 := ![0, 8, 16, 24, 32, 40, 49]

private def load {s : ℕ} (source : Fin 7 → Fin s) : Code .exact (s + 58) :=
  copyBank (Fin.castAdd 58 ∘ source) (Fin.natAdd s ∘ target) (Fin.natAdd s verdict)

/-- Copy the six exclusive field ends and the presence bit, then run the reader. -/
def check {s : ℕ} (source : Fin 7 → Fin s) : Code .exact (s + 58) :=
  .seq (load source) (code.rename (Fin.natAdd s))

private theorem frame (cur prev a w : ℕ) (hasPrevious : Bool) (mem : ℕ → ℕ)
    (j : Fin 58) (keep : ∀ i, target i ≠ j) :
    (initial cur prev a w hasPrevious mem).regs j = (initial 0 0 a w false mem).regs j := by
  have scan (lo hi len : ℕ) (i : Fin 8) (nz : i ≠ 0) :
      (PackedFieldScan.initial lo len mem).regs i =
        (PackedFieldScan.initial hi len mem).regs i := by
    fin_cases i <;> first | rfl | exact (nz rfl).elim
  revert keep
  refine Fin.addCases (m := 48) (n := 10) (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (m := 8) (n := 40) (fun i => ?_) (fun i =>
      Fin.addCases (m := 8) (n := 32) (fun i => ?_) (fun i =>
      Fin.addCases (m := 8) (n := 24) (fun i => ?_) (fun i =>
      Fin.addCases (m := 8) (n := 16) (fun i => ?_) (fun i =>
      Fin.addCases (m := 8) (n := 8) (fun i => ?_) (fun i => ?_) i) i) i) i) i
    all_goals
      intro h
      simp only [initial, scanInput, Data.banks, Fin.addCases_left, Fin.addCases_right]
      exact scan _ _ _ i (fun e => by
        subst i
        first | exact h 0 rfl | exact h 1 rfl | exact h 2 rfl | exact h 3 rfl
              | exact h 4 rfl | exact h 5 rfl)
  · intro h
    simp only [initial, Data.banks, Fin.addCases_right]
    fin_cases i <;> first | rfl | exact (h 6 rfl).elim

/-- Eight ticks install the arguments. The reader always scans the preceding fields,
but their values are irrelevant when the flag is clear. -/
theorem exec {m a w cur prev s : ℕ}
    (x : Data s) (source : Fin 7 → Fin s) (current previous : BitString (Memory.fields a w))
    (hasPrevious : Bool) (args : ∀ i, x.regs (source i) =
      ![cur + 1, cur + 1 + a, cur + 1 + a + w, cur + 1 + a + w + w,
        prev + 1 + a, prev + 1 + a + w, hasPrevious.toNat] i)
    (hCur : Fits m (cur + Memory.fields a w))
    (hPrev : Fits m (prev + 1 + a + w))
    (addrWidth : a ≤ m) (wordWidth : w ≤ m)
    (hCurrent : ∀ j : Fin (Memory.fields a w), x.mem (cur + j.val) = (current j).toNat)
    (hPrevious : hasPrevious = true →
      PackedFieldScan.bits x.mem (prev + 1) a = Memory.addr a w previous ∧
      PackedFieldScan.bits x.mem (prev + 1 + a) w = Memory.value a w previous) :
    ∃ y, ExecWithin m (check source) (x.banks (initial 0 0 a w false x.mem).regs) y
        (22 * a + 33 * w + 47) ∧ y.comap (Fin.castAdd 58) = x ∧
      y.regs (Fin.natAdd s verdict) ≤ 1 ∧ (y.regs (Fin.natAdd s verdict) = 1 ↔
        Memory.check a w current (if hasPrevious then some previous else none)) := by
  let input := initial cur prev a w hasPrevious x.mem
  have runA : ExecWithin m (load source)
      (x.banks (initial 0 0 a w false x.mem).regs) (x.banks input.regs) 8 := by
    refine copyBank_exec_banks verdict x _ _ (fun i => ?_) (frame cur prev a w hasPrevious x.mem)
    rw [args]
    fin_cases i <;> rfl
  obtain ⟨u, run, hm, hb, hv⟩ := SortedMemoryRead.exec current previous hasPrevious x.mem
    hCur hPrev addrWidth wordWidth hCurrent hPrevious
  have runB := ExecWithin.banks_right x input.regs (b := code) (w := m)
    (T := 22 * a + 33 * w + 39) (v := u) run
  have flag := Data.extend_regs_of_eq (Fin.natAdd_injective 58 s) u (x.banks input.regs)
    verdict (Fin.natAdd s verdict) rfl
  refine ⟨_, (runA.seq runB).mono (by omega), Data.ext (funext fun j => ?_) hm,
    flag ▸ hb, flag ▸ hv⟩
  rw [Data.comap_regs,
    Data.extend_regs_of_forall_ne _ _ _ (fun i => (Fin.castAdd_ne_natAdd j i).symm)]
  simp only [Data.banks, Fin.addCases_left]

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.SortedMemoryRead.Caller
