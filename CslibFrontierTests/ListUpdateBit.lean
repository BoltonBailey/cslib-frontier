/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.ListUpdate.Comb

/-!
# Tests for randomized list update (`BIT`, `Timestamp(0)`, and `COMB`)

Concrete executions exercising stay vs. move-to-front transitions of `BIT`, first-access and
mid-list insertion boundaries of `Timestamp(0)`, tight expected-cost evaluations on `Fin 2`,
competitiveness across equal and arbitrary initial arrangements, and strict separation from
deterministic strategies at `n = 8` (`BIT`) and `n = 5` (`COMB`).
-/

open scoped ENNReal

public section

namespace CslibFrontierTests.ListUpdateBit

open Cslib.DataStructure.Online Cslib.DataStructure.ListUpdate

/-! ### `BIT` concrete execution traces -/

/-- Starting with bit `0 ↦ false`, `1 ↦ true`, `2 ↦ false` on `[0, 1, 2]`:
* Request `2` has bit `false` → flips to `true` and moves `2` to front: `[2, 0, 1]`.
* Request `1` has bit `true` → flips to `false` and stays: `[2, 0, 1]`.
* Request `1` now has bit `false` → flips to `true` and moves `1` to front: `[1, 2, 0]`. -/
example : (bitDet (Fin 3) fun i => decide (i = 1)).states [0, 1, 2] [2, 1, 1] =
    [[2, 0, 1], [2, 0, 1], [1, 2, 0]] := by decide

/-- Step costs on `[2, 1, 1]` from `[0, 1, 2]`: `3` (move), `3` (stay), `3` (move) = `9`. -/
example : (bitDet (Fin 3) fun i => decide (i = 1)).cost [0, 1, 2] [2, 1, 1] = 9 := by decide

/-- Exact `Fin 2` sum for `BIT` on `[1, 0, 0]` from `[0, 1]`:
across the 4 bit assignments, costs are `5, 4, 6, 4`, summing to `19`, so `E[BIT] = 19 / 4`.
Against the static offline list `[0, 1]` (cost `4`), `19/4 + 3/4 * 3 = 7 = (7/4) * 4` is tight. -/
example : ∑ b : Fin 2 → Bool, (bitDet (Fin 2) b).cost [0, 1] [1, 0, 0] = 19 := by decide

example : RandStrategy.expectedCost (bit (Fin 2)) [0, 1] [1, 0, 0] = 19 / 4 := by
  rw [expectedCost_bit_eq_sum]
  have hsum : ∑ b : Fin 2 → Bool, (bitDet (Fin 2) b).cost [0, 1] [1, 0, 0] = 19 := by decide
  rw [← Nat.cast_sum, hsum]
  simp

example : RandStrategy.IsCompetitive (bit (Fin 2)) (7 / 4) 0 := bit_isCompetitive

example : RandStrategy.IsCompetitive (bit (Fin 8)) (7 / 4) 0 := bit_isCompetitive

example : RandStrategy.IsCompetitiveAnyInit (bit (Fin 3)) (7 / 4) ((3 : ℝ≥0∞) / 4 * (6 : ℕ)) := by
  simpa using (bit_isCompetitiveAnyInit (α := Fin 3))

/-! ### `Timestamp(0)` boundary witnesses -/

/-- First access to `2` in `[0, 1, 2]` leaves the list unchanged. -/
example : ((timestamp0 (Fin 3)).runMem ⟨[0, 1, 2], []⟩ [2]).list = [0, 1, 2] := by decide

/-- Mid-list insertion boundary: after `[2, 0, 0, 1]`, item `0` was accessed twice since `2` while
item `1` was accessed once since `2`, so requesting `2` moves `2` before `1` but behind `0`. -/
example : ((timestamp0 (Fin 3)).runMem ⟨[0, 1, 2], []⟩ [2, 0, 0, 1, 2]).list = [0, 2, 1] := by
  decide

/-- On `Fin 2`, `[1, 0, 0]` from `[0, 1]`, `Timestamp(0)` does not move on the first access to `1`
and pays `2 + 1 + 1 = 4`. -/
example : (timestamp0 (Fin 2)).cost [0, 1] [1, 0, 0] = 4 := by decide

/-- On `Fin 2`, `[1, 1]` from `[0, 1]`, `Timestamp(0)` stays on the first `1` and moves on the
second `1`, paying `2 + 2 = 4`. -/
example : (timestamp0 (Fin 2)).cost [0, 1] [1, 1] = 4 := by decide

example : (timestamp0 (Fin 3)).IsCompetitive 2 0 := timestamp0_isCompetitive

example : (timestamp0 (Fin 3)).IsCompetitiveAnyInit 2 6 := by
  simpa using (timestamp0_isCompetitiveAnyInit (α := Fin 3))

/-! ### `COMB` tight witnesses and competitiveness -/

/-- On `Fin 2`, `[1, 0, 0]` from `[0, 1]`, `E[COMB] = (4/5) * (19/4) + (1/5) * 4 = 23/5`, attaining
equality in `expectedCost_comb_add_le`: `23/5 + (3/5) * 3 = 32/5 = (8/5) * 4`. -/
example : RandStrategy.expectedCost (comb (Fin 2)) [0, 1] [1, 0, 0] = 23 / 5 := by
  rw [expectedCost_comb_eq, expectedCost_bit_eq_sum]
  have hbit : ∑ b : Fin 2 → Bool, (bitDet (Fin 2) b).cost [0, 1] [1, 0, 0] = 19 := by decide
  have hts : (timestamp0 (Fin 2)).cost [0, 1] [1, 0, 0] = 4 := by decide
  rw [← Nat.cast_sum, hbit, hts]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.reducePow, Nat.cast_ofNat]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have h4 : (4 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc
    (4 : ℝ≥0∞) * 5⁻¹ * (19 * 4⁻¹) + 1 * 5⁻¹ * 4
      = (4 * 4⁻¹) * 19 * 5⁻¹ + 4 * 5⁻¹ := by ring
    _ = (19 + 4 : ℝ≥0∞) * 5⁻¹ := by rw [h4]; ring
    _ = 23 * 5⁻¹ := by norm_num

/-- On `Fin 2`, `[1, 1]` from `[0, 1]`, `E[BIT] = 14 / 4 = 7 / 2` and `cost(TS0) = 4`, giving
`E[COMB] = 18 / 5` and equality `18/5 + (3/5) * 2 = 24/5 = (8/5) * 3`. -/
example : RandStrategy.expectedCost (comb (Fin 2)) [0, 1] [1, 1] = 18 / 5 := by
  rw [expectedCost_comb_eq, expectedCost_bit_eq_sum]
  have hbit : ∑ b : Fin 2 → Bool, (bitDet (Fin 2) b).cost [0, 1] [1, 1] = 14 := by decide
  have hts : (timestamp0 (Fin 2)).cost [0, 1] [1, 1] = 4 := by decide
  rw [← Nat.cast_sum, hbit, hts]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.reducePow, Nat.cast_ofNat]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have h4 : (4 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  calc
    (4 : ℝ≥0∞) * 5⁻¹ * (14 * 4⁻¹) + 1 * 5⁻¹ * 4
      = (4 * 4⁻¹) * 14 * 5⁻¹ + 4 * 5⁻¹ := by ring
    _ = (14 + 4 : ℝ≥0∞) * 5⁻¹ := by rw [h4]; ring
    _ = 18 * 5⁻¹ := by norm_num

example : RandStrategy.IsCompetitive (comb (Fin 2)) (8 / 5) 0 := comb_isCompetitive

example : RandStrategy.IsCompetitive (comb (Fin 5)) (8 / 5) 0 := comb_isCompetitive

example : RandStrategy.IsCompetitiveAnyInit (comb (Fin 3)) (8 / 5) ((4 : ℝ≥0∞) / 5 * (6 : ℕ)) := by
  simpa using (comb_isCompetitiveAnyInit (α := Fin 3))

/-! ### Strict separation from deterministic list-update strategies -/

/-- At `n = 8`, `BIT` is `(7 / 4, 0)`-competitive while no deterministic strategy (e.g. `mtf` or
`timestamp0`) is `(7 / 4, b)`-competitive for any additive constant `b`. -/
example (A : DetStrategy (problem (Fin 8))) (b : Nat) :
    RandStrategy.IsCompetitive (bit (Fin 8)) (7 / 4) 0 ∧
      ¬ RandStrategy.IsCompetitive (PMF.pure A) (7 / 4) b :=
  ⟨bit_isCompetitive, not_det_isCompetitive_seven_fourths A (by simp) b⟩

/-- At `n = 5`, `COMB` is `(8 / 5, 0)`-competitive while no deterministic strategy is
`(8 / 5, b)`-competitive for any additive constant `b`. -/
example (A : DetStrategy (problem (Fin 5))) (b : Nat) :
    RandStrategy.IsCompetitive (comb (Fin 5)) (8 / 5) 0 ∧
      ¬ RandStrategy.IsCompetitive (PMF.pure A) (8 / 5) b :=
  ⟨comb_isCompetitive, not_det_isCompetitive_eight_fifths A (by simp) b⟩

end CslibFrontierTests.ListUpdateBit
