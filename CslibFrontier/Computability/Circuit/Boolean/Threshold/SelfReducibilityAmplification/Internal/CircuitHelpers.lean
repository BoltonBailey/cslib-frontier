/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Oracle.LocalCircuit
public import CslibFrontier.Computability.Circuit.FanIn

/-!
# Shared circuit-simulation helpers for self-reducibility amplification (internal)

Internal gate-cost, oracle-arity preservation, and block-offset lemmas shared across
the `SelfReducibilityAmplification` submodules (`WireClasses`, `Amplification`, `GroupWord`, and
`Separations`). This module is imported privately by those submodules and is not re-exported by
`SelfReducibilityAmplification`.
-/

public section

namespace Cslib.Circuits.Boolean.SelfReducibilityAmplification.Internal

open Finset

/-- Linear bound on a circuit's weighted gate cost in terms of its gate count and total fan-in. -/
theorem cost_linear_le {σ : Signature} {n m : ℕ} (c : Circuit σ n m) (w : σ.Op → ℕ)
    (a b : ℕ) (hw : ∀ op, w op ≤ a + b * σ.Arity op) :
    c.program.cost w ≤ a * c.size + b * c.totalFanIn := by
  rw [Program.cost_eq_sum]
  calc ∑ k : Fin c.size, w (c.program.lines k).op
      ≤ ∑ k : Fin c.size, (a + b * σ.Arity (c.program.lines k).op) :=
        sum_le_sum fun k _ => hw _
    _ = a * c.size + b * c.totalFanIn := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
          mul_comm c.size, ← mul_sum, Circuit.totalFanIn, Program.cost_eq_sum]

/-- Query-arity bound preserved when replacing each oracle gate by an oracle circuit. -/
theorem queryArityAtMost_simulate {n m ℓ : ℕ} (c : Circuit oracleSignature n m)
    (impl : ∀ op : OracleOp, Circuit oracleSignature op.arity 1)
    (h : ∀ k : Fin c.size, (impl (c.program.lines k).op).QueryArityAtMost ℓ) :
    (c.simulate impl).QueryArityAtMost ℓ := by
  have hprog : ∀ {g : ℕ} (p : Program oracleSignature n g),
      (∀ k : Fin g, (impl (p.lines k).op).QueryArityAtMost ℓ) →
      (p.simulateProgram impl).QueryArityAtMost ℓ := by
    intro g p
    induction p with
    | empty => exact fun _ => trivial
    | @gate g q line ih =>
      intro hp
      refine (ih fun k => ?_).append ?_
      · have hk := hp k.castSucc
        rw [Program.lines_gate_castSucc, Line.mapWires_op] at hk
        exact hk
      · have hl := hp (Fin.last g)
        rw [Program.lines_gate_last, Line.mapWires_op] at hl
        exact hl
  exact hprog c.program h

/-- Flat offset `i * k + j` of block `i < n / k` and intra-block index `j : Fin k` is `< n`. -/
theorem blockIdx_lt {n k i : ℕ} (hi : i < n / k) (j : Fin k) : i * k + j.val < n :=
  (Nat.mul_comm k i ▸ Nat.mul_add_lt_mul_of_lt_of_lt hi j.isLt).trans_le
    (Nat.mul_comm k (n / k) ▸ Nat.mul_div_le n k)

end Cslib.Circuits.Boolean.SelfReducibilityAmplification.Internal
