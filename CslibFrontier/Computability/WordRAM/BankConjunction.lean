/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Cslib.Foundations.Data.Fin.Tuple

/-!
# Conjunction of two read-only word-RAM tests

Two tests may have different code, register counts and clocks. Run each once in
its own register bank, then multiply the two bits into the second output register.
The result is itself a read-only test and can be combined with further tests.

## Main results

* `ExecWithin.both` combines executions over the same memory, using one extra tick.
-/

public section

namespace Cslib.WordRAM

variable {r s : ℕ}

private def mulVerdict (a : Fin r) (b : Fin s) : Code .exact (r + s) :=
  .op (.exactBin .mul (Fin.natAdd r b) (Fin.castAdd s a) (Fin.natAdd r b))

/-- Run the low and high banks and store their conjunction at high register `b`. -/
def Code.both (p : Code .exact r) (q : Code .exact s) (a : Fin r) (b : Fin s) :
    Code .exact (r + s) :=
  .seq (p.followedBy q) (mulVerdict a b)

/-- Two read-only executions with Boolean results give a read-only conjunction. -/
theorem ExecWithin.both {w T U : ℕ} {p : Code .exact r} {q : Code .exact s}
    {x₁ y₁ : Data r} {x₂ y₂ : Data s}
    (h₁ : ExecWithin w p x₁ y₁ T) (h₂ : ExecWithin w q x₂ y₂ U)
    (a : Fin r) (b : Fin s) (hone : Fits w 1)
    (hm : x₂.mem = x₁.mem) (hm₁ : y₁.mem = x₁.mem) (hm₂ : y₂.mem = x₂.mem)
    (hbit₁ : y₁.regs a ≤ 1) (hbit₂ : y₂.regs b ≤ 1) :
    ∃ y, ExecWithin w (p.both q a b) (x₁.banks x₂.regs) y (T + U + 1) ∧
      y.mem = x₁.mem ∧ y.regs (Fin.natAdd r b) ≤ 1 ∧
      (y.regs (Fin.natAdd r b) = 1 ↔ y₁.regs a = 1 ∧ y₂.regs b = 1) := by
  have run : ExecWithin w q ⟨x₂.regs, y₁.mem⟩ y₂ U := by rwa [hm₁, ← hm]
  let z := y₂.extend (Fin.natAdd r) (y₁.banks x₂.regs)
  have hz₁ : z.regs (Fin.castAdd s a) = y₁.regs a := by
    unfold z
    rw [Data.extend_regs_of_forall_ne y₂ _ _ fun j =>
      (Fin.castAdd_ne_natAdd a j).symm]
    simp only [Data.banks, Fin.addCases_left]
  have hz₂ : z.regs (Fin.natAdd r b) = y₂.regs b :=
    Data.extend_regs_of_eq (Fin.natAdd_injective s r) y₂ _ b _ rfl
  have prodBit : y₁.regs a * y₂.regs b ≤ 1 := Nat.mul_le_mul hbit₁ hbit₂
  let y := z.set (Fin.natAdd r b) (y₁.regs a * y₂.regs b)
  have rc : ExecWithin w (mulVerdict a b) z y 1 := by
    apply WP.execWithin
    wram_exec [mulVerdict, hz₁, hz₂, hone.of_le prodBit]
    rfl
  refine ⟨y, ((h₁.banks_left x₂.regs).seq (run.banks_right y₁ x₂.regs)).seq rc,
    hm₂.trans hm, ?_, ?_⟩
  · simpa only [y, Data.set_regs, Function.update_self] using prodBit
  · simp only [y, Data.set_regs, Function.update_self, mul_eq_one]

end Cslib.WordRAM
