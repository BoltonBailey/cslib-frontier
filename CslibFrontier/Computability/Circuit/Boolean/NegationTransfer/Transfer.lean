/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.MonotoneTest
public import CslibFrontier.Computability.Circuit.Boolean.NegationTransfer.Basic
import CslibFrontier.Computability.Circuit.Boolean.NegationTransfer.Lower
import CslibFrontier.Computability.Circuit.Boolean.NegationTransfer.Upper
import CslibFrontier.Foundations.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Transferring monotone hardness to adjacent NOT budgets

Start with a monotone function on `n` bits, together with any circuit for it.
Attach `2 ^ r - 1` control pairs. The smaller budget of `r` NOTs is feasible,
and at this budget the attached function inherits the monotone size lower
bound of the seed up to a single gate. With one more NOT it inherits the
ordinary circuit upper bound up to a factor of two and polynomial overhead.

This is an independent transfer statement. The attached function need not be
monotone. The lower bound uses transcript saturation along a chain. For the
upper bound, only one block of controls goes through the negation-limited
compiler. `exists_attach_of_circuit` gives the sharper size estimate in terms
of the inverter cost before we relax it to a polynomial.
-/

public section

namespace Cslib.Circuits.Boolean.NegationTransfer

open MarkovFischer

/-- A coarse cubic estimate for the inverter, the control gates and the final formula. -/
private theorem overhead (m : ℕ) :
    windowedInverterBinaryBound m (m + 1) + Nat.clog 2 (m + 1) + 3 + 4 * m ≤
      100 * (m + 1) ^ 3 := by
  have hp := Nat.two_pow_clog_two_le m
  have hl : Nat.clog 2 m ≤ m := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hw : Nat.clog 2 (m + 1) ≤ m + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  unfold windowedInverterBinaryBound
  rw [Nat.add_sub_cancel]
  refine le_trans (b := (5 * (2 * (m + 1)) * m ^ 2 + 3 * (2 * (m + 1)) * m) / 2 +
    6 * (2 * (m + 1)) + m * (m + 1 + 3) + (m + 1) + 3 + 4 * m) ?_ ?_
  · gcongr
  · have hd := Nat.div_le_self (5 * (2 * (m + 1)) * m ^ 2 + 3 * (2 * (m + 1)) * m) 2
    linarith only [hd, Nat.zero_le m, Nat.zero_le (m ^ 2), Nat.zero_le (m ^ 3)]

/-- **Transfer to adjacent NOT budgets.** For a nonempty seed input of length at most
`2 ^ r`, the same function has a small circuit with `r + 1` NOTs and a circuit with
`r` NOTs. Every circuit with at most `r` NOTs gives a zero-NOT test of the seed with
at most one additional gate. All sizes count constants. -/
theorem adjacent_negation_transfer {n r : ℕ} {h : BooleanFunction n}
    (hm : Monotone h) (hn : 0 < n) (hle : n ≤ 2 ^ r)
    (c : Circuit signature n 1) (hc : ∀ x, c.eval interpretation x 0 = h x) :
    let b := 2 ^ r - 1
    let f := attach b h
    (∃ d : Circuit signature (b + (b + n)) 1, d.program.cost notCost = r + 1 ∧
      d.size ≤ 2 * c.size + 100 * (b + n + 1) ^ 3 ∧ ∀ x, d.eval interpretation x 0 = f x) ∧
    (∃ d : Circuit signature (b + (b + n)) 1, d.program.cost notCost = r ∧
      ∀ x, d.eval interpretation x 0 = f x) ∧
    (∀ d : Circuit signature (b + (b + n)) 1, d.program.cost notCost ≤ r →
      (∀ x, d.eval interpretation x 0 = f x) → IsTest (d.size + 1) h) := by
  intro b f
  have hpow : b + 1 = 2 ^ r := Nat.sub_add_cancel (by omega)
  obtain ⟨d, hd, hs, heval⟩ := exists_attach_of_circuit b c hc
  obtain ⟨e, he, heval'⟩ := exists_attach_of_monotone b hm
  refine ⟨⟨d, hd.trans ?_, ?_, heval⟩, ⟨e, he.trans ?_, heval'⟩, ?_⟩
  · apply le_antisymm
    · apply Nat.clog_le_of_le_pow
      rw [pow_succ]
      omega
    · exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
  · have := overhead (b + n)
    omega
  · rw [hpow, Nat.clog_pow _ _ (by decide)]
  · exact fun u cost correct => isTest_of_attach u cost correct

end Cslib.Circuits.Boolean.NegationTransfer
