/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.Finite.LaurentGuesses

/-!
# Numerical widths of the boundary-column queries

Given a grid cardinality bound and a bound on a Frobenius power, `column_grid_power_widths`
gives explicit powers of two bounding the exponent and the size of the evaluation field.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.ForMathlib.FiniteField.Laurent

/-- Bound the powering exponent and the evaluation field size using the grid, degree
and test-box parameters. -/
theorem column_grid_power_widths {E : Type*} [Field E] [Finite E] {p : ℕ}
    [Fact p.Prime] [CharP E p] (D h d H S u : ℕ)
    (hgrid : Nat.card E ≤ p * max D 1)
    (hu : p ^ u ≤ Nat.card E * max 1 ((d + 1) ^ (h + 1) * ((h + 2) * H + S))) :
    let K := Nat.clog 2 p + Nat.clog 2 (max D 1)
    let V := K + (h + 1) * Nat.clog 2 (d + 1) + Nat.clog 2 (max 1 ((h + 2) * H + S))
    let C := K + V + Nat.clog 2 (S + 1)
    p ^ u ≤ 2 ^ V ∧ Nat.card (EvaluationField E p ((p ^ u - 1) * S)) ≤ 2 ^ C := by
  intro K V C
  let q := p ^ u
  have hq : 1 ≤ q := Nat.pow_pos (Fact.out : p.Prime).pos
  have hK : Nat.card E ≤ 2 ^ K := by
    unfold K
    rw [pow_add]
    exact hgrid.trans (Nat.mul_le_mul (Nat.le_pow_clog Nat.one_lt_two _)
      (Nat.le_pow_clog Nat.one_lt_two _))
  have hpow : (d + 1) ^ (h + 1) ≤ 2 ^ ((h + 1) * Nat.clog 2 (d + 1)) := by
    rw [Nat.mul_comm (h + 1), pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two _) _
  have hV : q ≤ 2 ^ V := by
    apply hu.trans
    unfold V
    rw [Nat.add_assoc K, pow_add 2 K, pow_add 2 (_ * _)]
    refine Nat.mul_le_mul hK (max_le (Nat.one_le_iff_ne_zero.mpr (by positivity)) ?_)
    exact Nat.mul_le_mul hpow ((le_max_right ..).trans (Nat.le_pow_clog Nat.one_lt_two _))
  have hW : (q - 1) * S + 1 ≤ q * (S + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_right S (Nat.sub_le q 1)) hq
  refine ⟨hV, ?_⟩
  unfold C
  rw [Nat.add_assoc K, pow_add 2 K, pow_add 2 V]
  exact (evaluationField_card_bounds E p _).2.trans <|
    Nat.mul_le_mul hK (hW.trans (Nat.mul_le_mul hV (Nat.le_pow_clog Nat.one_lt_two _)))

end Cslib.Circuits.Arithmetic.ParseTable
