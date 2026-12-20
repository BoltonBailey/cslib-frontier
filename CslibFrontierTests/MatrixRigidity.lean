/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.Rigidity
import CslibFrontier.Foundations.Combinatorics.KovariSosTuran
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BijectiveSubmatrixRobust
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Random
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.TotallyRegular
import Mathlib.Tactic.NormNum.Prime

/-! # Matrix rigidity, Valiant's criterion, KST/Cauchy lower bounds, and random/upper bounds -/

set_option linter.privateModule false

namespace CslibFrontierTests.MatrixRigidity

open Cslib.Circuits Matrix

/-! ### Rigidity -/

-- The `5 × 5` identity has rigidity `5 - r`; target ranks at least `5` need no changes.
example : (1 : Matrix (Fin 5) (Fin 5) ℚ).rigidity 2 = 3 := by
  rw [rigidity_one, Fintype.card_fin]

example : (1 : Matrix (Fin 5) (Fin 5) ℚ).rigidity 7 = 0 := by
  rw [rigidity_one, Fintype.card_fin]

-- Positive rigidity: a full-rank matrix cannot be made rank `0` for free.
example : 0 < (1 : Matrix (Fin 3) (Fin 3) ℚ).rigidity 0 := by
  rw [rigidity_one, Fintype.card_fin]
  decide

-- Zero rigidity: the zero matrix already has rank at most `0`.
example : (0 : Matrix (Fin 3) (Fin 4) ℚ).rigidity 0 = 0 :=
  rigidity_eq_zero_iff.2 (by simp)

-- At target rank `0`, rigidity counts the nonzero entries: all `16 * 16` for the all-ones matrix.
theorem rigidity_ones : (of fun _ _ => 1 : Matrix (Fin 16) (Fin 16) ℚ).rigidity 0 = 256 := by
  rw [rigidity_zero, diffCount_eq_card_filter]
  simp

/-! ### A circuit satisfying the hypotheses of the quantitative criterion -/

/-- One affine gate `x₀ + x₁`, of fan-in `2`. -/
private abbrev sumCircuit : Circuit (affineSignature ℚ) 2 1 :=
  ⟨Program.empty.gate ⟨⟨2, fun _ => 1, 0⟩, Wire.input⟩, fun _ => .gate 0⟩

private theorem sumCircuit_computes :
    sumCircuit.Computes (affineInterpretation ℚ) (!![(1 : ℚ), 1] *ᵥ ·) := by
  intro x
  funext o
  fin_cases o
  change (Program.empty.gate _).eval (affineInterpretation ℚ) x (Fin.last 0) = _
  rw [Program.eval_gate_last]
  simp [Line.eval, mulVec, dotProduct, Fin.sum_univ_two]

private theorem sumCircuit_fanIn : sumCircuit.FanInAtMost 2 := by
  decide

private theorem sumCircuit_depth : sumCircuit.depth < 2 ^ 1 := by
  decide

-- Every hypothesis holds: one gate, fan-in `2`, depth `1 < 2 ^ 1`, and `t = 1 ≤ D = 1`.
example : (!![(1 : ℚ), 1]).rigidity (2 * 1 * 1 / 1) ≤ 1 * 2 ^ (2 ^ (1 - 1)) :=
  sumCircuit_computes.rigidity_le sumCircuit_fanIn sumCircuit_depth le_rfl

-- With slack in the depth, `0 < t < D`: depth `1 < 2 ^ 2`, `t = 1`, `D = 2`.
example : (!![(1 : ℚ), 1]).rigidity (2 * 1 * 1 / 2) ≤ 1 * 2 ^ (2 ^ (2 - 1)) :=
  sumCircuit_computes.rigidity_le sumCircuit_fanIn (by decide) (by norm_num)

-- The zero-gate identity circuit computes the identity matrix with depth `0 < 2 ^ 0`.
example (n : ℕ) :
    (1 : Matrix (Fin n) (Fin n) ℚ).rigidity (2 * 0 * 0 / 0) ≤ n * 2 ^ (2 ^ (0 - 0)) := by
  have hc : (Circuit.id (affineSignature ℚ) n).Computes (affineInterpretation ℚ)
      ((1 : Matrix (Fin n) (Fin n) ℚ) *ᵥ ·) := fun x => by
    simp
  exact hc.rigidity_le (Circuit.fanInAtMost_wiring _ 2) (by simp) le_rfl

/-! ### The criterion for arithmetic circuits over an infinite field -/

/-- One addition gate `x₀ + x₁` over the arithmetic basis. -/
private abbrev addCircuit : Circuit (arithSignature ℚ) 2 1 :=
  ⟨Program.empty.gate ⟨.add, Wire.input⟩, fun _ => .gate 0⟩

private theorem addCircuit_computes :
    addCircuit.Computes (arithInterpretation ℚ) (!![(1 : ℚ), 1] *ᵥ ·) := by
  intro x
  funext o
  fin_cases o
  change (Program.empty.gate _).eval (arithInterpretation ℚ) x (Fin.last 0) = _
  rw [Program.eval_gate_last]
  simp [Line.eval, arithInterpretation, mulVec, dotProduct, Fin.sum_univ_two]

example : (!![(1 : ℚ), 1]).rigidity (2 * 1 * 1 / 1) ≤ 1 * 2 ^ (2 ^ (1 - 1)) :=
  addCircuit_computes.rigidity_le_of_isPolynomial isPolynomial_arithInterpretation
    (Circuit.fanInAtMost_two_arith _) (by decide) le_rfl

/-! ### The hypotheses of the asymptotic criterion are satisfiable -/

private theorem log_sixteen : Nat.log 2 16 = 4 := by
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.log_pow one_lt_two]

private abbrev ones : Matrix (Fin 16) (Fin 16) ℚ := of fun _ _ => 1

-- With `n = 16`, `k = 2`, `e = 17`: `2 * k ≤ log₂ 16 = 4`, and the all-ones matrix needs
-- `256 > 16 * 2 ^ (4 / 2)` changes to reach rank `16 / 17 = 0`.
private theorem ones_hyp :
    2 * 2 ≤ Nat.log 2 16 ∧ 16 * 2 ^ (Nat.log 2 16 / 2) < ones.rigidity (16 / 17) := by
  rw [log_sixteen, show 16 / 17 = 0 by norm_num, rigidity_ones]
  norm_num

-- So every fan-in-`2` affine circuit computing it in depth at most `log₂ 16` has a gate.
example {c : Circuit (affineSignature ℚ) 16 16}
    (hc : c.Computes (affineInterpretation ℚ) (ones *ᵥ ·))
    (hfan : c.FanInAtMost 2) (hdepth : c.depth ≤ 1 * Nat.log 2 16) :
    16 * (Nat.log 2 (Nat.log 2 16) + 1) < 2 * 17 * (Nat.log 2 (2 * 1 * 2) + 1) * c.size :=
  hc.mul_log_log_lt_size one_pos two_pos (by norm_num) ones_hyp.1 ones_hyp.2 hfan hdepth

/-! ### Submatrix robustness on rectangular blocks -/

-- Any `k × k` robust matrix with deficiency `2 * Nat.sqrt k + 1` satisfies the rectangular
-- `min_le` bound on asymmetric row/column subsets over finite index types.
example :
    ∃ R : Matrix (Fin 16) (Fin 16) (ZMod 2),
      R.SubmatrixRobust 9 ∧
        ∀ (S T : Set (Fin 16)), min S.ncard T.ncard ≤ R.blockRank S T + 9 := by
  obtain ⟨R, hR⟩ := exists_submatrixRobust 16
  have hsqrt : 2 * Nat.sqrt 16 + 1 = 9 := by
    rw [show (16 : ℕ) = 4 * 4 by norm_num, Nat.sqrt_eq]
  rw [hsqrt] at hR
  exact ⟨R, hR, fun S T => hR.min_le S T⟩

end CslibFrontierTests.MatrixRigidity

namespace CslibFrontierTests.MatrixRigidityCauchy

open Finset Matrix Cslib.ForMathlib.Matrix

/-! ### The Kővári–Sós–Turán bound -/

/-- Three cells of the `2 × 2` grid. -/
def threeCells : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1), (1, 0)}

-- `threeCells` contains no `2 × 2` rectangle.
theorem threeCells_rectangleFree :
    ∀ I J : Finset (Fin 2), #I = 2 → #J = 2 → ¬ I ×ˢ J ⊆ threeCells := by
  decide

-- The bound for `s = 2` on a `2 × 2` grid allows at most three cells, so it is attained.
example : #threeCells = 3 ∧ ∀ S : Finset (Fin 2 × Fin 2),
    (∀ I J : Finset (Fin 2), #I = 2 → #J = 2 → ¬ I ×ˢ J ⊆ S) → #S ≤ 3 := by
  refine ⟨by decide, fun S hS => ?_⟩
  have h := Cslib.kovari_sos_turan S hS
  simp only [Fintype.card_fin] at h
  by_contra hc
  have h4 : 2 ^ 2 ≤ (#S - (2 - 1) * 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

-- The hypothesis of the bound holds for `threeCells`, and the bound applies to it.
example : 2 * (#threeCells - (2 - 1) * 2) ^ 2 ≤ (2 - 1) * (2 * (2 + 1 - 2)) ^ 2 := by
  simpa using Cslib.kovari_sos_turan threeCells threeCells_rectangleFree

-- A `7 × 7` grid set without `2 × 2` rectangles has at most `22` cells.
example (S : Finset (Fin 7 × Fin 7))
    (hS : ∀ I J : Finset (Fin 7), #I = 2 → #J = 2 → ¬ I ×ˢ J ⊆ S) : #S ≤ 22 := by
  have h := Cslib.kovari_sos_turan S hS
  simp only [Fintype.card_fin] at h
  by_contra hc
  have h16 : 16 ^ 2 ≤ (#S - (2 - 1) * 7) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-! ### Untouched rectangles -/

-- Every `5` cells of a `4 × 4` grid miss some `2 × 2` rectangle.
example (S : Finset (Fin 4 × Fin 4)) (hS : #S ≤ 5) :
    ∃ I J : Finset (Fin 4), #I = 2 ∧ #J = 2 ∧ Disjoint (I ×ˢ J) S := by
  refine Cslib.exists_disjoint_product_of_card_lt S (r := 1) le_rfl (by simp) ?_
  have hL : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  have hS' : (#S : ℝ) ≤ 5 := by exact_mod_cast hS
  simp only [Fintype.card_fin, Nat.cast_ofNat, Nat.cast_one, div_one]
  rw [hL]
  norm_num
  linarith

/-! ### Rigidity of totally regular and Cauchy matrices -/

/-- A `4 × 8` Cauchy matrix over `ℚ`: the first four rows of `cauchyNat ℚ 8`. -/
noncomputable def cauchyRect : Matrix (Fin 4) (Fin 8) ℚ :=
  (cauchyNat ℚ 8).submatrix (Fin.castLE (by norm_num)) id

-- Every hypothesis of `IsTotallyRegular.le_rigidity` holds for `cauchyRect` at `r = 2`, and the
-- bound `8 (4 - 2) / 6 · log₂ 4 = 16 / 3` is positive: at least `6` changes are needed.
example : 6 ≤ cauchyRect.rigidity 2 := by
  have hA : cauchyRect.IsTotallyRegular :=
    (isTotallyRegular_cauchyNat 8).submatrix (Fin.castLE_injective _) Function.injective_id
  have h := IsTotallyRegular.le_rigidity hA (r := 2) (by decide) (by simp)
  have hL : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
  simp only [Fintype.card_fin] at h
  norm_num [hL] at h
  have : (5 : ℝ) < cauchyRect.rigidity 2 := by linarith
  exact_mod_cast this

/-- `3 ≤ log₂ (64 / 6)`, since `2 ^ 3 = 8 ≤ 64 / 6`. -/
theorem three_le_logb : (3 : ℝ) ≤ Real.logb 2 (64 / 6) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num),
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

-- The explicit `64 × 64` Cauchy matrix over `ℚ` needs at least `438` changes to reach rank `≤ 6`:
-- `64 ^ 2 / 28 · log₂ (64 / 6) ≥ 4096 · 3 / 28 > 438`.
example : 438 ≤ (cauchyNat ℚ 64).rigidity 6 := by
  have h := le_rigidity_cauchyNat (F := ℚ) (N := 64) (r := 6) (by decide) (by norm_num)
    (by norm_num)
  have h3 := three_le_logb
  push_cast at h
  have : (438 : ℝ) ≤ (cauchyNat ℚ 64).rigidity 6 := by nlinarith
  exact_mod_cast this

instance : Fact (Nat.Prime 131) := ⟨by norm_num⟩

-- The same bound over the prime field `ZMod 131`, where `131 ≥ 2 · 64`.
example : 438 ≤ (cauchyNat (ZMod 131) 64).rigidity 6 := by
  have h := le_rigidity_cauchyNat_zmod (q := 131) (N := 64) (r := 6) (by norm_num) (by decide)
    (by norm_num) (by norm_num)
  have h3 := three_le_logb
  push_cast at h
  have : (438 : ℝ) ≤ (cauchyNat (ZMod 131) 64).rigidity 6 := by nlinarith
  exact_mod_cast this

end CslibFrontierTests.MatrixRigidityCauchy

namespace CslibFrontierTests.MatrixRigidityUpper

open Finset Matrix Cslib.ForMathlib.Matrix

/-! ### Rectangular and square upper bounds -/

-- Every `3 × 5` rational matrix has `1`-rigidity at most `(3 - 1) * (5 - 1) = 8 < 15`.
example (A : Matrix (Fin 3) (Fin 5) ℚ) : A.rigidity 1 ≤ 8 := by
  simpa using A.rigidity_le_mul_sub 1

-- `!![1, 1; 1, -1]` attains the square upper bound `(2 - r) ^ 2` at both `r = 0` and `r = 1`.
private def hadamardTwo : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 1, -1]

example : hadamardTwo.rigidity 0 = 4 ∧ hadamardTwo.rigidity 1 = 1 := by
  refine ⟨?_, le_antisymm (by simpa using hadamardTwo.rigidity_le_sq_sub 1) ?_⟩
  · rw [rigidity_zero, diffCount_eq_card_filter]
    decide
  · have hdet : hadamardTwo.det ≠ 0 := by
      rw [hadamardTwo, det_fin_two_of]
      norm_num
    have hunit : IsUnit hadamardTwo :=
      (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    have hrank : hadamardTwo.rank = 2 := by
      rw [rank_of_isUnit _ hunit, Fintype.card_fin]
    have hlow := hadamardTwo.rank_sub_le_rigidity 1
    omega

/-! ### Concrete finite-field counts over `𝔽₂` -/

-- Fewer than `512` of the `65536` binary `4 × 4` matrices have rank at most `1`.
example : #{B : Matrix (Fin 4) (Fin 4) (ZMod 2) | B.rank ≤ 1} < 512 := by
  have h := card_rank_le_mul_lt (m := Fin 4) (n := Fin 4) (K := ZMod 2) 1
  generalize #{B : Matrix (Fin 4) (Fin 4) (ZMod 2) | B.rank ≤ 1} = c at h ⊢
  rw [ZMod.card, Fintype.card_fin] at h
  omega

-- At most `8704` of the `65536` binary `4 × 4` matrices have `1`-rigidity strictly below `2`.
example : #{A : Matrix (Fin 4) (Fin 4) (ZMod 2) | A.rigidity 1 < 2} ≤ 8704 := by
  have h := card_rigidity_lt_mul_le (m := Fin 4) (n := Fin 4) (K := ZMod 2) 1 2
  generalize #{A : Matrix (Fin 4) (Fin 4) (ZMod 2) | A.rigidity 1 < 2} = c at h ⊢
  rw [ZMod.card, Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range_one] at h
  norm_num at h
  omega

/-! ### High-probability and existence bounds over `𝔽₂` -/

private theorem log_two_64 : Nat.log 2 64 = 6 := by
  rw [show (64 : ℕ) = 2 ^ 6 by norm_num, Nat.log_pow one_lt_two]

private theorem log_two_512 : Nat.log 2 (16 * 32) = 9 := by
  rw [show 16 * 32 = 2 ^ 9 by norm_num, Nat.log_pow one_lt_two]

-- More than a `1 - 2 ^ -1152` fraction of `64 × 64` matrices over `𝔽₂` have `16`-rigidity `≥ 76`
-- (strictly exceeding the trivial rank-deficit bound `64 - 16 = 48`).
example :
    1 - ((2 : ℝ)⁻¹) ^ 1152 <
      (#{A : Matrix (Fin 64) (Fin 64) (ZMod 2) | 76 ≤ A.rigidity 16} : ℝ) /
        Fintype.card (Matrix (Fin 64) (Fin 64) (ZMod 2)) := by
  have h := one_sub_inv_pow_lt_card_sq_div_log_le_rigidity (n := Fin 64) (K := ZMod 2) 16
  generalize Fintype.card (Matrix (Fin 64) (Fin 64) (ZMod 2)) = total at h ⊢
  rw [ZMod.card, Fintype.card_fin, log_two_64,
    show (64 - 16) ^ 2 / 2 = 1152 by norm_num,
    show (64 - 16) ^ 2 / (4 * 6 + 6) = 76 by norm_num, Nat.cast_ofNat] at h
  exact h

-- Some `16 × 32` matrix over `𝔽₂` has `4`-rigidity at least `30`.
example : ∃ A : Matrix (Fin 16) (Fin 32) (ZMod 2), 30 ≤ A.rigidity 4 := by
  have h := exists_div_log_le_rigidity (m := Fin 16) (n := Fin 32) (K := ZMod 2) 4
  rw [ZMod.card, Fintype.card_fin, Fintype.card_fin, log_two_512,
    show (16 - 4) * (32 - 4) / (9 + 2) = 30 by norm_num] at h
  exact h

-- More than a `1 - 2 ^ -61` fraction of `16 × 32` matrices over `𝔽₂` have `4`-rigidity `≥ 25`.
example :
    1 - ((2 : ℝ)⁻¹) ^ 61 <
      (#{A : Matrix (Fin 16) (Fin 32) (ZMod 2) | 25 ≤ A.rigidity 4} : ℝ) /
        Fintype.card (Matrix (Fin 16) (Fin 32) (ZMod 2)) := by
  have h := one_sub_inv_pow_lt_card_le_rigidity_div
    (m := Fin 16) (n := Fin 32) (K := ZMod 2) (r := 4) (s := 25) (t := 61)
    (by rw [ZMod.card, Fintype.card_fin, Fintype.card_fin, log_two_512])
  rw [ZMod.card, Nat.cast_ofNat] at h
  exact h

/-! ### Exact maximal rigidity over large prime fields -/

private instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 257) := ⟨by norm_num⟩

-- Over `𝔽₁₀₁`, more than `37 / 101` of all `2 × 2` matrices attain exact `1`-rigidity `1`.
example :
    (37 / 101 : ℝ) <
      (#{A : Matrix (Fin 2) (Fin 2) (ZMod 101) | A.rigidity 1 = 1} : ℝ) /
        Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 101)) := by
  have h := one_sub_lt_card_rigidity_eq_mul_sub_div (m := Fin 2) (n := Fin 2) (K := ZMod 101) 1
  generalize Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod 101)) = total at h ⊢
  rw [ZMod.card, Fintype.card_fin, show (2 - 1) * (2 - 1) = 1 by norm_num,
    show (1 : ℝ) - 4 * (2 : ℝ) ^ (2 * 2) / (101 : ℕ) = 37 / 101 by norm_num] at h
  exact h

-- Over `𝔽₂₅₇`, a positive fraction (`> 1 / 257`) of `2 × 3` matrices attain exact `1`-rigidity
-- `(2 - 1) * (3 - 1) = 2`.
example :
    (1 / 257 : ℝ) <
      (#{A : Matrix (Fin 2) (Fin 3) (ZMod 257) | A.rigidity 1 = 2} : ℝ) /
        Fintype.card (Matrix (Fin 2) (Fin 3) (ZMod 257)) := by
  have h := one_sub_lt_card_rigidity_eq_mul_sub_div (m := Fin 2) (n := Fin 3) (K := ZMod 257) 1
  generalize Fintype.card (Matrix (Fin 2) (Fin 3) (ZMod 257)) = total at h ⊢
  rw [ZMod.card, Fintype.card_fin, Fintype.card_fin, show (2 - 1) * (3 - 1) = 2 by norm_num,
    show (1 : ℝ) - 4 * (2 : ℝ) ^ (2 * 3) / (257 : ℕ) = 1 / 257 by norm_num] at h
  exact h

/-! ### Invertible submatrix-robust matrices at concrete parameters -/

-- Over `𝔽₂`, some invertible `12 × 12` matrix has square-block deficiency at most `5 = ⌊√27⌋`
-- (so every `6 × 6` block has rank at least `1`).
example :
    ∃ A : Matrix (Fin 12) (Fin 12) (ZMod 2), Function.Bijective A.mulVec ∧ A.SubmatrixRobust 5 := by
  have hsqrt : Nat.sqrt (2 * 12 + 3) = 5 :=
    le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))
  simpa only [hsqrt] using exists_bijective_submatrixRobust 12

-- Over `𝔽₂₅₇`, `16 * 2 ^ (2 * 2) = 256 ≤ 257 ^ 1`, yielding an invertible `2 × 2` matrix with
-- zero square-block deficiency (every square submatrix has full rank).
example :
    ∃ A : Matrix (Fin 2) (Fin 2) (ZMod 257), Function.Bijective A.mulVec ∧ A.SubmatrixRobust 0 :=
  exists_bijective_submatrixRobust_of_pow_le (by rw [ZMod.card, Fintype.card_fin]; decide)

end CslibFrontierTests.MatrixRigidityUpper
