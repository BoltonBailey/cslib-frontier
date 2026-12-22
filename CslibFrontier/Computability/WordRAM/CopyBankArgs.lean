/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterBanks
public import CslibFrontier.Computability.WordRAM.RegisterCopy
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Copying arguments between disjoint register banks

A caller keeps its registers in the low bank and a template for the next
program in the high bank. The copy loads parameters into selected registers
of the template. Unselected registers and shared memory are unchanged.

## Main results

* `copyBank_exec_banks` identifies the entire state after passing arguments.
-/

public section

namespace Cslib.WordRAM

/-- Use the low bank to populate the selected destinations in the high bank.
Sources may repeat and coincident destinations must agree on the value to install. -/
theorem copyBank_exec_banks {B : Basis} {w s r k : ℕ} {src : Fin k → Fin s} {dst : Fin k → Fin r}
    (idle : Fin r) (x : Data s) (before after : Fin r → ℕ)
    (hz : ∀ i, after (dst i) = x.regs (src i))
    (ht : ∀ j, (∀ i, dst i ≠ j) → after j = before j) :
    ExecWithin w (copyBank (B := B) (Fin.castAdd r ∘ src) (Fin.natAdd s ∘ dst)
      (Fin.natAdd s idle)) (x.banks before) (x.banks after) (k + 1) := by
  induction k generalizing before with
  | zero =>
    have eq : after = before := funext fun j => ht j fun i => Fin.elim0 i
    subst after
    exact ExecWithin.copy_self
  | succ k ih =>
    let next := Function.update before (dst 0) (after (dst 0))
    have step : (x.banks before).set (Fin.natAdd s (dst 0))
        ((x.banks before).regs (Fin.castAdd r (src 0))) = x.banks next := by
      refine Data.ext (funext <| Fin.addCases (fun j => ?_) fun j => ?_) rfl
      · simp only [Data.set_regs, Function.update_of_ne (Fin.castAdd_ne_natAdd j (dst 0)),
          Data.banks, Fin.addCases_left]
      · simp only [Data.set_regs, Function.update_apply, (Fin.natAdd_injective r s).eq_iff,
          Data.banks, Fin.addCases_right, Fin.addCases_left, next, hz]
    have rest := ih (src := fun i => src i.succ) (dst := fun i => dst i.succ)
      next (fun i => hz i.succ) (fun j hj => by
        by_cases he : j = dst 0
        · simp [next, he]
        rw [show next j = before j from Function.update_of_ne he _ _]
        exact ht j (Fin.cases (Ne.symm he) hj))
    rw [copyBank, show k + 1 + 1 = 1 + (k + 1) by omega]
    exact (step ▸ (ExecWithin.copy (B := B) (w := w) (x := x.banks before)
      (d := Fin.natAdd s (dst 0)) (s := Fin.castAdd r (src 0)))).seq rest

end Cslib.WordRAM
