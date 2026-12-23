/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.NegationTransfer.Transfer
import CslibFrontier.Foundations.Data.Nat.Log

/-!
# Adjacent negation budgets at every input length

For any nonempty seed on `m` bits we need at most `5 * m` inputs after attaching the control
blocks. Ignoring trailing bits extends the construction to any larger length.
Conversely, those inputs can be identified with existing inputs using only wires.
Neither direction adds gates. In particular we can take `m = N / 5` for every
total input length `N ≥ 5`.
-/

public section

namespace Cslib.Circuits.Boolean.NegationTransfer

open Cslib.BitString

variable {m N : ℕ}

private theorem rewire (c : Circuit signature m 1) (p : Fin m → Fin N) :
    ∃ d : Circuit signature N 1, d.size = c.size ∧ d.program.cost notCost = c.program.cost notCost ∧
      ∀ x, d.eval interpretation x 0 = c.eval interpretation (x ∘ p) 0 := by
  refine ⟨c.comp (Circuit.wiring signature p), ?_, ?_, ?_⟩
  · simp
  · rw [Circuit.cost_program_comp, Circuit.cost_program_wiring, zero_add]
  · intro x
    rw [Circuit.eval_comp, Circuit.eval_wiring]

/-- Transfer at an arbitrary total length. The extra inputs are ignored, and the
lower-bound extraction still needs only one shared constant. -/
theorem padded_negation_transfer {h : BooleanFunction m}
    (hm : Monotone h) (pos : 0 < m) (room : 5 * m ≤ N)
    (c : Circuit signature m 1) (hc : ∀ x, c.eval interpretation x 0 = h x) :
    let r := Nat.clog 2 m
    let f : BooleanFunction N := fun x => attach (2 ^ r - 1) h (zeroExtend x)
    (∃ d : Circuit signature N 1, d.program.cost notCost = r + 1 ∧
      d.size ≤ 2 * c.size + 100 * (N + 1) ^ 3 ∧ ∀ x, d.eval interpretation x 0 = f x) ∧
    (∃ d : Circuit signature N 1, d.program.cost notCost = r ∧
      ∀ x, d.eval interpretation x 0 = f x) ∧
    (∀ d : Circuit signature N 1, d.program.cost notCost ≤ r →
      (∀ x, d.eval interpretation x 0 = f x) → IsTest (d.size + 1) h) := by
  intro r f
  let b := 2 ^ r - 1
  let k := b + (b + m)
  have cap : 2 ^ r ≤ 2 * m := Nat.pow_clog_le_mul (by decide) pos.ne'
  have fits : k ≤ N := by omega
  let p : Fin k → Fin N := Fin.castLE fits
  have take_eq (x : BitString N) : x ∘ p = zeroExtend x := by
    funext i
    rw [Function.comp_apply, zeroExtend, dite_eq_left (i.isLt.trans_le fits)]
    rfl
  obtain ⟨⟨d, hd, size, ed⟩, ⟨e, he, ee⟩, lower⟩ :=
    adjacent_negation_transfer hm pos (Nat.le_pow_clog (by decide : 1 < 2) m) c hc
  obtain ⟨u, su, hu, eu⟩ := rewire d p
  obtain ⟨v, _, hv, ev⟩ := rewire e p
  refine ⟨⟨u, hu.trans hd, ?_, fun x => by rw [eu, ed, take_eq]⟩,
    ⟨v, hv.trans he, fun x => by rw [ev, ee, take_eq]⟩, ?_⟩
  · rw [su]
    exact size.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (show b + m + 1 ≤ N + 1 by omega) _)) _)
  · intro a cost correct
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    obtain ⟨w, sw, hw, ew⟩ := rewire a (Function.invFun p)
    rw [← sw]
    apply lower w (hw.le.trans cost)
    intro x
    rw [ew, correct]
    dsimp only [f]
    rw [← take_eq, Function.comp_assoc,
      Function.invFun_comp (Fin.castLE_injective fits), Function.comp_id]

end Cslib.Circuits.Boolean.NegationTransfer
