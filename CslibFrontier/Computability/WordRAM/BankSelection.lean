/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.Call
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Selecting one of two initial register banks

A prefix computes a Boolean verdict. One common continuation then runs
with the chosen initial registers and the memory left by the prefix.
The low bank still contains the entire prefix result.
-/

public section

namespace Cslib.WordRAM.BankSelection

variable {B : Basis}

private abbrev low {k : ℕ} (s : ℕ) : Fin k → Fin (k + (s + s)) := Fin.castAdd (s + s)
private def branchBank (k s : ℕ) (flag : Bool) : Fin s → Fin (k + (s + s)) :=
  match flag with
  | false => fun i => Fin.natAdd k (Fin.castAdd s i)
  | true => fun i => Fin.natAdd k (Fin.natAdd s i)

/-- Execute a prefix and use its Boolean result to select public registers for the next pass. -/
def dispatch {k s : ℕ} (p : Code B k) (result : Fin k)
    (q : Code B s) (zero : Fin s) : Code B (k + (s + s)) :=
  .seq (p.rename (low s)) (.branch (.lt (branchBank k s false zero) (low s result))
    (q.rename (branchBank k s true))
    (q.rename (branchBank k s false)))

/-- Dispatch runs the selected branch on the shared memory and preserves the low bank. -/
theorem dispatch_exec {k s w t u : ℕ} {p : Code B k} {q : Code B s}
    (result : Fin k) (zero : Fin s) (args : Bool → Fin s → ℕ) (isZero : args false zero = 0)
    {x y : Data k} (run : ExecWithin w p x y t)
    (flag : Bool) (picked : y.regs result = flag.toNat) (Q : (ℕ → ℕ) → Prop)
    (scan : ∃ z, ExecWithin w q ⟨args flag, y.mem⟩ z u ∧ Q z.mem) :
    ∃ z, ExecWithin w (dispatch p result q zero)
        (Data.banks x (Fin.addCases (args false) (args true))) z (t + (u + 2)) ∧
      Q z.mem ∧ ∀ i : Fin k, z.regs (Fin.castAdd (s + s) i) = y.regs i := by
  let regs : Fin (s + s) → ℕ := Fin.addCases (args false) (args true)
  let next := Data.banks y regs
  have same (i : Fin k) : next.regs (low s i) = y.regs i := by
    simp only [next, Data.banks, low, Fin.addCases_left]
  have banks (b : Bool) (i : Fin s) : next.regs (branchBank k s b i) = args b i := by
    cases b <;> simp only [branchBank, next, Data.banks, regs,
      Fin.addCases_right, Fin.addCases_left]
  have zeroEq : next.regs (branchBank k s false zero) = 0 := (banks false zero).trans isZero
  have view : next.comap (branchBank k s flag) =
      ⟨args flag, y.mem⟩ :=
    Data.ext (funext (banks flag)) rfl
  have inj : (branchBank k s flag).Injective := by
    cases flag
    · exact (Fin.natAdd_injective ..).comp (Fin.castAdd_injective ..)
    · exact (Fin.natAdd_injective ..).comp (Fin.natAdd_injective ..)
  obtain ⟨z, exec, good, keep⟩ :=
    ExecWithin.rename_post (Q := fun z => Q z.mem) inj (view.symm ▸ scan)
  have bit := (same result).trans picked
  refine ⟨z, (run.banks_left regs).seq ?_, good,
    fun i => (keep (low s i) ?_).trans (same i)⟩
  · cases flag
    · apply exec.branch_neg
      change ¬ next.regs _ < next.regs _
      rw [zeroEq, bit]
      decide
    · apply (exec.branch_pos ?_).mono (by omega)
      change next.regs _ < next.regs _
      rw [zeroEq, bit]
      decide
  · intro a
    cases flag <;> exact (Fin.castAdd_ne_natAdd i _).symm

end Cslib.WordRAM.BankSelection
