/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Anti-Hadamard `{0, 1}`-matrices and sharpened LTF integer-weight lower bounds

This module proves the exact anti-Hadamard-to-LTF bridge (Lemma 4.3.1), constructs the explicit
`(2m + 6) × (2m + 6)` `{0, 1}` anti-Hadamard matrices `antiHadamardMatrix H boost` from any
order-`m` Hadamard matrix `H` (not assumed symmetric) with exact determinant `|det| = 4` and
inverse `ℓ∞` norm at least `(m / 4)^(m - 1)` (base) or `((m + 4) / 4)^(m - 1)` (boosted), and
deduces the sharpened LTF integer-weight lower bounds in both `{0, 1}ⁿ` and `{-1, +1}ⁿ` bases
(Alon and Vu (1997), [Muroga1971], [Hastad1994], [ODonnell2014]).

## Main definitions

* `Cslib.BitString.antiHadamardMatrix`: explicit `(2m + 6) × (2m + 6)` `{0, 1}` anti-Hadamard
  matrix constructed from a Hadamard matrix `H` of order `m`, in base (`boost = false`) and
  boosted (`boost = true`) variants.

## Main results

* `Cslib.BitString.exists_ltf_of_antiHadamard`: exact anti-Hadamard-to-LTF bridge converting row
  `L¹` norms of `M⁻¹` for an invertible `{0, 1}`-matrix `M` into LTF integer-weight lower bounds.
* `Cslib.BitString.antiHadamardMatrix_mem_zero_one`: every entry of `antiHadamardMatrix` lies in
  `{0, 1}`.
* `Cslib.BitString.abs_det_antiHadamardMatrix`: `|(antiHadamardMatrix H boost).det| = 4` for
  every positive-order Hadamard matrix `H`.
* `Cslib.BitString.antiHadamardMatrix_inv_infNorm_ge`: explicit inverse `ℓ∞`-norm lower bound
  `≥ (m / 4) ^ (m - 1)` (base) and `≥ ((m + 4) / 4) ^ (m - 1)` (boosted).
* `Cslib.BitString.exists_ltf_intWeight_ge_of_hadamard`: base LTF weight lower bound
  `≥ (1 / 2) * (m / 4) ^ m` for every Hadamard matrix of order `m ≥ 12`.
* `Cslib.BitString.exists_ltf_intWeight_ge_boost_of_hadamard`: boosted LTF weight lower bound
  `≥ (m / 8) * ((m + 4) / 4) ^ (m - 1)` for every Hadamard matrix of order `m ≥ 8`.
* `Cslib.BitString.exists_ltf_intWeight_ge_pow_two`: unconditional Sylvester instantiation for all
  `n = 2 ^ (t + 1) + 6` (`t ≥ 3`).

## References

* [J. Håstad, *On the size of weights for threshold gates*][Hastad1994]
* [S. Muroga, *Threshold Logic and Its Applications*][Muroga1971]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset Matrix
open scoped BigOperators

section AntiHadamardBridge

/-- Choosing `ε ∈ {-1, +1}` so that the positive-part sum `Pε` of `ε * v` dominates the
negative-part sum `Nε`, hence `(1 / 2) * ∑ |v r| ≤ Pε`. -/
private theorem exists_signed_pos_neg_split {n : ℕ} (v : Fin n → ℚ) :
    ∃ ε : ℚ, |(ε : ℝ)| = 1 ∧
      (∑ r : Fin n, if ε * v r < 0 then -(ε * v r) else 0) ≤
        (∑ r : Fin n, if 0 < ε * v r then ε * v r else 0) ∧
      (1 / 2 : ℝ) * ∑ r : Fin n, |((v r : ℚ) : ℝ)| ≤
        ((∑ r : Fin n, if 0 < ε * v r then ε * v r else 0 : ℚ) : ℝ) := by
  let P : ℚ := ∑ r : Fin n, if 0 < v r then v r else 0
  let N : ℚ := ∑ r : Fin n, if v r < 0 then -v r else 0
  let ε : ℚ := if N ≤ P then 1 else -1
  have hεQ : |ε| = 1 := by
    dsimp only [ε]
    split_ifs <;> norm_num
  have hNε_le_Pε : (∑ r : Fin n, if ε * v r < 0 then -(ε * v r) else 0) ≤
      (∑ r : Fin n, if 0 < ε * v r then ε * v r else 0) := by
    by_cases hNP : N ≤ P
    · simp only [ε, hNP, ↓reduceIte, one_mul]
      exact hNP
    · simp only [ε, hNP, ↓reduceIte, neg_one_mul, neg_neg, Left.neg_neg_iff, Left.neg_pos_iff]
      linarith
  have hsum : (∑ r : Fin n, if 0 < ε * v r then ε * v r else 0) +
      (∑ r : Fin n, if ε * v r < 0 then -(ε * v r) else 0) = ∑ r : Fin n, |v r| := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [show |v r| = |ε * v r| by rw [abs_mul, hεQ, one_mul]]
    rcases lt_trichotomy (ε * v r) 0 with h | h | h
    · simp only [not_lt.2 h.le, h, ↓reduceIte, zero_add, abs_of_neg h]
    · simp only [h, lt_irrefl, ↓reduceIte, add_zero, abs_zero]
    · simp only [h, not_lt.2 h.le, ↓reduceIte, add_zero, abs_of_pos h]
  refine ⟨ε, by exact_mod_cast hεQ, hNε_le_Pε, ?_⟩
  have hq : (1 / 2 : ℚ) * ∑ r : Fin n, |v r| ≤ ∑ r : Fin n, if 0 < ε * v r then ε * v r else 0 := by
    linarith
  simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_sum,
    Rat.cast_abs] using (Rat.cast_le (K := ℝ)).2 hq

/-- Any integer affine function `y ↦ 4 * ∑ c_i y_i - (2D + 1)` on `{0, 1}ⁿ` never vanishes and
defines a degree-1 PTF. -/
private theorem isPTF_one_of_int_affine {n : ℕ} (c : Fin n → ℤ) (D : ℕ) :
    IsPTF 1 (fun y : Fin n → Bool =>
      decide (4 * (∑ i : Fin n, c i * bitVal ℤ (y i)) - (2 * (D : ℤ) + 1) < 0)) := by
  let pval : (Fin n → Bool) → ℤ := fun y =>
    4 * (∑ i : Fin n, c i * bitVal ℤ (y i)) - (2 * (D : ℤ) + 1)
  have hdeg : (fun y : Fin n → Bool => (pval y : ℝ)) ∈ lowDegree ℝ (Fin n) 1 := by
    have hfun : (fun y : Fin n → Bool => (pval y : ℝ)) =
        (∑ i : Fin n, (4 * (c i : ℝ)) • fun y => bitVal ℝ (y i)) - fun _ => (2 * (D : ℝ) + 1) := by
      funext y
      simp only [pval, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_add,
        Int.cast_natCast, Int.cast_one, mul_sum, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, bitVal, Int.cast_ite, Int.cast_zero, mul_assoc]
    rw [hfun]
    exact Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (bitVal_mem_lowDegree i)) (const_mem_lowDegree 1 _)
  have hne : ∀ y, (pval y : ℝ) ≠ 0 := fun y h => by
    have hz : pval y = 0 := by exact_mod_cast h
    dsimp only [pval] at hz
    omega
  simpa only [Int.cast_lt_zero] using isPTF_decide_lt_zero hdeg hne

/-- Linear-duality step of Lemma 4.3.1: if `u` separates rows `r` with `0 < ε (M⁻¹)_{k, r}`
(`≥ θ`) from the remaining rows (`≤ θ - 1`) and `θ ≥ 1`, then `Pε ≤ |u k|`. -/
private theorem ltf_weight_lb_of_row_sep {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    {MQ : Matrix (Fin n) (Fin n) ℚ} (hMQ : MQ = M.map (Int.cast : ℤ → ℚ))
    (hinv_mul : MQ⁻¹ * MQ = 1) {k : Fin n} {ε : ℚ} (hε_abs : |(ε : ℝ)| = 1)
    (hNε_le_Pε : (∑ r : Fin n, if ε * MQ⁻¹ k r < 0 then -(ε * MQ⁻¹ k r) else 0) ≤
      (∑ r : Fin n, if 0 < ε * MQ⁻¹ k r then ε * MQ⁻¹ k r else 0))
    {u : Fin n → ℝ} {θ : ℝ} (hθ_ge : 1 ≤ θ)
    (hrow_ge : ∀ r : Fin n, 0 < ε * MQ⁻¹ k r → θ ≤ ∑ j : Fin n, u j * (M r j : ℝ))
    (hrow_le : ∀ r : Fin n, ¬ (0 < ε * MQ⁻¹ k r) → ∑ j : Fin n, u j * (M r j : ℝ) ≤ θ - 1) :
    ((∑ r : Fin n, if 0 < ε * MQ⁻¹ k r then ε * MQ⁻¹ k r else 0 : ℚ) : ℝ) ≤ |u k| := by
  let Pε : ℚ := ∑ r : Fin n, if 0 < ε * MQ⁻¹ k r then ε * MQ⁻¹ k r else 0
  let Nε : ℚ := ∑ r : Fin n, if ε * MQ⁻¹ k r < 0 then -(ε * MQ⁻¹ k r) else 0
  have huk : (ε : ℝ) * u k =
      ∑ r : Fin n, ((ε * MQ⁻¹ k r : ℚ) : ℝ) * (∑ j : Fin n, u j * (M r j : ℝ)) := by
    have hinner (j : Fin n) :
        ∑ r : Fin n, ((MQ⁻¹ k r : ℚ) : ℝ) * (M r j : ℝ) = if k = j then 1 else 0 := by
      have hq := congrArg (fun X : Matrix (Fin n) (Fin n) ℚ => (X k j : ℝ)) hinv_mul
      simpa only [Matrix.mul_apply, Matrix.one_apply, hMQ, Matrix.map_apply, Rat.cast_sum,
        Rat.cast_mul, Rat.cast_intCast, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one,
        Rat.cast_zero] using hq
    calc (ε : ℝ) * u k
        = (ε : ℝ) * ∑ j : Fin n, u j * (if k = j then (1 : ℝ) else 0) := by
          simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
      _ = ∑ r : Fin n, ((ε * MQ⁻¹ k r : ℚ) : ℝ) * (∑ j : Fin n, u j * (M r j : ℝ)) := by
          simp_rw [← hinner]
          sum_ring [Rat.cast_mul]
  have hsum_le : (Pε : ℝ) * θ - (Nε : ℝ) * (θ - 1) ≤ (ε : ℝ) * u k := by
    rw [huk]
    simp only [Pε, Nε, Rat.cast_sum, sum_mul, ← sum_sub_distrib]
    refine sum_le_sum fun r _ => ?_
    rcases lt_trichotomy (ε * MQ⁻¹ k r) 0 with hlt | heq | hgt
    · have hnot : ¬ (0 < ε * MQ⁻¹ k r) := not_lt.2 hlt.le
      simp only [hnot, hlt, ↓reduceIte, Rat.cast_zero, Rat.cast_neg, zero_mul, zero_sub,
        neg_mul, neg_neg]
      have : ((ε * MQ⁻¹ k r : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hlt.le
      nlinarith [hrow_le r hnot]
    · simp only [heq, lt_irrefl, ↓reduceIte, Rat.cast_zero, zero_mul, sub_zero, le_refl]
    · simp only [hgt, not_lt.2 hgt.le, ↓reduceIte, Rat.cast_zero, zero_mul, sub_zero]
      have : (0 : ℝ) ≤ ((ε * MQ⁻¹ k r : ℚ) : ℝ) := by exact_mod_cast hgt.le
      nlinarith [hrow_ge r hgt]
  have : (Nε : ℝ) ≤ (Pε : ℝ) := by exact_mod_cast hNε_le_Pε
  have : (ε : ℝ) * u k ≤ |u k| := (le_abs_self _).trans_eq (by rw [abs_mul, hε_abs, one_mul])
  nlinarith

/-- **Lemma 4.3.1 (Exact Anti-Hadamard-to-LTF Bridge)**: given any invertible `{0, 1}`-matrix
`M ∈ {0, 1}^{n × n}` and row index `k : Fin n`, there exists an `n`-variable LTF `f` such that
every unit-margin `{0, 1}ⁿ`-basis LTF representation `(u, θ)` of `f` satisfies
`(1 / 2) * ∑ r, |(M⁻¹)_{k, r}| ≤ |u_k|`, and consequently every integer weight bound `W` in either
the `{0, 1}ⁿ` or `{-1, +1}ⁿ` basis is at least `(1 / 2) * ∑ r, |(M⁻¹)_{k, r}|`. -/
theorem exists_ltf_of_antiHadamard {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1)
    (hdet : (M.map (Int.cast : ℤ → ℚ)).det ≠ 0) (k : Fin n) :
    ∃ f : (Fin n → Bool) → Bool,
      IsPTF 1 f ∧
      (∀ (u : Fin n → ℝ) (θ : ℝ), IsBitLTFUnitMarginRep f u θ →
        (1 / 2 : ℝ) * ∑ r : Fin n, |(((M.map (Int.cast : ℤ → ℚ))⁻¹ k r : ℚ) : ℝ)| ≤ |u k|) ∧
      (∀ W : ℕ, HasBitPTFWeight 1 W f →
        (1 / 2 : ℝ) * ∑ r : Fin n, |(((M.map (Int.cast : ℤ → ℚ))⁻¹ k r : ℚ) : ℝ)| ≤ W) ∧
      (∀ W : ℕ, HasIntLTFLinearWeight W f →
        (1 / 2 : ℝ) * ∑ r : Fin n, |(((M.map (Int.cast : ℤ → ℚ))⁻¹ k r : ℚ) : ℝ)| ≤ W) := by
  let MQ : Matrix (Fin n) (Fin n) ℚ := M.map (Int.cast : ℤ → ℚ)
  have hunit : IsUnit MQ.det := isUnit_iff_ne_zero.2 hdet
  obtain ⟨ε, hε_abs, hNε_le_Pε, hhalf_le_Pε⟩ := exists_signed_pos_neg_split (fun r => MQ⁻¹ k r)
  let b : Fin n → ℚ := fun r => if 0 < ε * MQ⁻¹ k r then 1 else 0
  obtain ⟨D, hD_pos, c, hc_eq⟩ := exists_pos_nat_mul_rat_eq_int (MQ⁻¹.mulVec b)
  let pval : (Fin n → Bool) → ℤ := fun y =>
    4 * (∑ i : Fin n, c i * bitVal ℤ (y i)) - (2 * (D : ℤ) + 1)
  let f : (Fin n → Bool) → Bool := fun y => decide (pval y < 0)
  have hunit_lb : ∀ (u : Fin n → ℝ) (θ : ℝ), IsBitLTFUnitMarginRep f u θ →
      (1 / 2 : ℝ) * ∑ r : Fin n, |((MQ⁻¹ k r : ℚ) : ℝ)| ≤ |u k| := by
    intro u θ hrep
    have hθ_ge : 1 ≤ θ := by
      have h0 := (hrep (fun _ => false)).2 (decide_eq_true (by
        simp only [pval, bitVal_false, mul_zero, sum_const_zero]
        omega))
      simp only [bitVal_false, mul_zero, sum_const_zero] at h0
      linarith
    let rowBool : Fin n → Fin n → Bool := fun r j => decide (M r j = 1)
    have hrowZ (r j : Fin n) : bitVal ℤ (rowBool r j) = M r j := by
      rcases h01 r j with h | h <;> simp [rowBool, h]
    have hrowR (r j : Fin n) : bitVal ℝ (rowBool r j) = (M r j : ℝ) := by
      rcases h01 r j with h | h <;> simp [rowBool, h]
    have hpval_row (r : Fin n) :
        (pval (rowBool r) : ℚ) = 4 * (D : ℚ) * b r - (2 * (D : ℚ) + 1) := by
      have hsum : ∑ j : Fin n, (c j : ℚ) * (M r j : ℚ) = (D : ℚ) * b r := by
        have hmul : (MQ * MQ⁻¹).mulVec b r = b r := by
          rw [Matrix.mul_nonsing_inv MQ hunit, Matrix.one_mulVec]
        rw [← hmul, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        simp only [hc_eq j, MQ, Matrix.map_apply]
        ring
      simp only [pval, hrowZ, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_sum,
        Int.cast_add, Int.cast_natCast, Int.cast_one, hsum]
      ring
    have hsign (r : Fin n) : f (rowBool r) = !decide (0 < ε * MQ⁻¹ k r) := by
      have hD : (1 : ℚ) ≤ D := by exact_mod_cast hD_pos
      by_cases hpos : 0 < ε * MQ⁻¹ k r
      · have hpQ : (0 : ℚ) < (pval (rowBool r) : ℚ) := by
          rw [hpval_row r, show b r = 1 from ite_eq_left hpos]
          linarith
        simp only [f, hpos, decide_true, Bool.not_true, decide_eq_false_iff_not, not_lt]
        exact (by exact_mod_cast hpQ : 0 < pval (rowBool r)).le
      · have hpQ : (pval (rowBool r) : ℚ) < 0 := by
          rw [hpval_row r, show b r = 0 from ite_eq_right hpos]
          linarith
        simp only [f, hpos, decide_false, Bool.not_false, decide_eq_true_eq]
        exact_mod_cast hpQ
    exact hhalf_le_Pε.trans (ltf_weight_lb_of_row_sep rfl (Matrix.nonsing_inv_mul MQ hunit)
      hε_abs hNε_le_Pε hθ_ge
      (fun r hpos => by simpa only [hrowR] using (hrep (rowBool r)).1 (by simp [hsign r, MQ, hpos]))
      (fun r hnonpos => by
        simpa only [hrowR] using (hrep (rowBool r)).2 (by simp [hsign r, MQ, hnonpos])))
  have hbit : ∀ W : ℕ, HasBitPTFWeight 1 W f →
      (1 / 2 : ℝ) * ∑ r : Fin n, |((MQ⁻¹ k r : ℚ) : ℝ)| ≤ W := fun W ⟨a, θ, hrep, hW⟩ =>
    (hunit_lb (fun i => (a {i} : ℝ)) (θ : ℝ) hrep.to_bitLTFUnitMarginRep).trans
      (by exact_mod_cast hW {k})
  exact ⟨f, isPTF_one_of_int_affine c D, hunit_lb, hbit,
    fun W hW => hbit W (hasBitPTFWeight_one_of_hasIntLTFLinearWeight hW)⟩

end AntiHadamardBridge

/-! ### Explicit `(2m + 6) × (2m + 6)` `{0, 1}` anti-Hadamard matrices -/

section AntiHadamardMatrix

/-- Structured block index type `(x, y, s, t)` for `antiHadamardMatrix`. -/
private abbrev AHIdx (m : ℕ) := (Fin m ⊕ Fin m) ⊕ (Fin 3 ⊕ Fin 3)

/-- Explicit equivalence between the block index type `AHIdx m` and `Fin (2 * m + 6)`. -/
private def ahIdxEquiv (m : ℕ) : AHIdx m ≃ Fin (2 * m + 6) :=
  ((finSumFinEquiv (m := m) (n := m)).sumCongr (finSumFinEquiv (m := 3) (n := 3))).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

/-- The `3 × 3` `{0, 1}` parity gadget `!![1, 1, 0; 1, 0, 1; 0, 1, 1]` of determinant `-2`. -/
private def parityGadget (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  !![1, 1, 0; 1, 0, 1; 0, 1, 1]

private theorem det_parityGadget_rat : (parityGadget ℚ).det = -2 := by
  rw [Matrix.det_fin_three]
  simp only [parityGadget, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- `(1 / 2) * (J + H)` in `{0, 1}` form over `ℤ`: entry `(i, j)` is `1` iff `H i j = 1`. -/
private def posBlock {m : ℕ} (H : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => if H i j = 1 then 1 else 0

/-- `(1 / 2) * (J - Hᵀ)` in `{0, 1}` form over `ℤ`: entry `(i, j)` is `1` iff `H j i = -1`. -/
private def negTransposeBlock {m : ℕ} (H : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  fun i j => if H j i = -1 then 1 else 0

/-- The `T₁` block: `I_m` for `boost = false` and `I_m + N_m` for `boost = true`. -/
private def tOneBlock (m : ℕ) (boost : Bool) : Matrix (Fin m) (Fin m) ℤ :=
  if boost then 1 + upperShiftMatrix ℤ m else 1

/-- Column-0 all-ones coupling matrix `m × 3`. -/
private def colZeroBlock (R : Type*) [Zero R] [One R] (m : ℕ) : Matrix (Fin m) (Fin 3) R :=
  Matrix.of fun _ a => if a = 0 then 1 else 0

/-- Row-0 all-ones coupling matrix `3 × m`. -/
private def rowZeroBlock (R : Type*) [Zero R] [One R] (m : ℕ) : Matrix (Fin 3) (Fin m) R :=
  Matrix.of fun a _ => if a = 0 then 1 else 0

/-- Row-0 shifted coupling matrix `3 × m` with `1` at `(0, j)` for `j > 0`. -/
private def rowZeroShiftBlock (R : Type*) [Zero R] [One R] (m : ℕ) : Matrix (Fin 3) (Fin m) R :=
  Matrix.of fun a j => if a = 0 ∧ 0 < j.val then 1 else 0

/-- The structured `(2m + 6) × (2m + 6)` `{0, 1}` anti-Hadamard matrix on `AHIdx m`. -/
private def antiHadamardBlock {m : ℕ} (H : Matrix (Fin m) (Fin m) ℤ) (boost : Bool) :
    Matrix (AHIdx m) (AHIdx m) ℤ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (posBlock H) (tOneBlock m boost) 1
      (negTransposeBlock H * upperShiftMatrix ℤ m))
    (Matrix.fromBlocks (colZeroBlock ℤ m) 0 0 (colZeroBlock ℤ m))
    (Matrix.fromBlocks (rowZeroBlock ℤ m) 0 0 (rowZeroShiftBlock ℤ m))
    (Matrix.fromBlocks (parityGadget ℤ) 0 0 (parityGadget ℤ))

/-- Explicit `(2m + 6) × (2m + 6)` `{0, 1}` anti-Hadamard matrix built from a Hadamard matrix `H`
of order `m`, in base (`boost = false`, `T₁ = I_m`) and boosted (`boost = true`, `T₁ = I_m + N_m`)
variants. -/
def antiHadamardMatrix {m : ℕ} (H : Matrix (Fin m) (Fin m) ℤ) (boost : Bool) :
    Matrix (Fin (2 * m + 6)) (Fin (2 * m + 6)) ℤ :=
  Matrix.reindex (ahIdxEquiv m) (ahIdxEquiv m) (antiHadamardBlock H boost)

private theorem negTransposeBlock_mul_upperShift_apply {m : ℕ} (H : Matrix (Fin m) (Fin m) ℤ)
    (i j : Fin m) :
    (negTransposeBlock H * upperShiftMatrix ℤ m) i j =
      if h : 0 < j.val then negTransposeBlock H i ⟨j.val - 1, by omega⟩ else 0 :=
  mul_upperShiftMatrix_apply (negTransposeBlock H) i j

private theorem antiHadamardBlock_mem_zero_one {m : ℕ} (H : Matrix (Fin m) (Fin m) ℤ)
    (boost : Bool) (u v : AHIdx m) :
    antiHadamardBlock H boost u v = 0 ∨ antiHadamardBlock H boost u v = 1 := by
  have ht1 (i j : Fin m) : tOneBlock m boost i j = 0 ∨ tOneBlock m boost i j = 1 := by
    cases boost
    · simp only [tOneBlock, Bool.false_eq_true, ↓reduceIte, Matrix.one_apply]
      split_ifs <;> simp
    · simp only [tOneBlock, ↓reduceIte, Matrix.add_apply, Matrix.one_apply, upperShiftMatrix]
      split_ifs <;> grind
  have hp (a b : Fin 3) : parityGadget ℤ a b = 0 ∨ parityGadget ℤ a b = 1 := by
    fin_cases a <;> fin_cases b <;> decide
  rcases u with (i | i) | (a | a) <;> rcases v with (j | j) | (b | b) <;>
    simp only [antiHadamardBlock, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
      posBlock, negTransposeBlock_mul_upperShift_apply, negTransposeBlock,
      colZeroBlock, rowZeroBlock, rowZeroShiftBlock, Matrix.of_apply, true_or]
  all_goals solve
    | exact ht1 _ _
    | exact hp _ _
    | (split_ifs <;> simp)

/-- Every entry of `antiHadamardMatrix H boost` is `0` or `1`. -/
theorem antiHadamardMatrix_mem_zero_one {m : ℕ} (H : Matrix (Fin m) (Fin m) ℤ) (boost : Bool)
    (i j : Fin (2 * m + 6)) :
    antiHadamardMatrix H boost i j = 0 ∨ antiHadamardMatrix H boost i j = 1 := by
  simp only [antiHadamardMatrix, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact antiHadamardBlock_mem_zero_one H boost _ _

/-- The scaling parameter `ρ = m / 4` (base) or `(m + 4) / 4` (boosted) over `ℚ`. -/
private def ahRho (m : ℕ) (boost : Bool) : ℚ :=
  if boost then ((m : ℚ) + 4) / 4 else (m : ℚ) / 4

/-- Row elimination vector `![1/2, 1/2, -1/2]` satisfying `v ᵥ* parityGadget ℚ = e₀ᵀ`. -/
private def elimVec : Fin 3 → ℚ := ![1 / 2, 1 / 2, -(1 / 2)]

private theorem elimVec_mul_parityGadget (b : Fin 3) :
    ∑ a : Fin 3, elimVec a * parityGadget ℚ a b = if b = 0 then 1 else 0 := by
  fin_cases b <;>
    simp only [Fin.sum_univ_three, elimVec, parityGadget, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte] <;>
    norm_num

private theorem det_one_add_smul_upperShift (m : ℕ) (ρ : ℚ) :
    (1 + ρ • upperShiftMatrix ℚ m).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular fun i j hji => by
    have hne : i ≠ j := ne_of_gt hji
    have hne1 : i.val + 1 ≠ j.val := by
      have : j.val < i.val := hji
      omega
    simp only [Matrix.add_apply, Matrix.one_apply, hne, ↓reduceIte, Matrix.smul_apply,
      upperShiftMatrix, hne1, smul_eq_mul, mul_zero, add_zero]]
  refine prod_eq_one fun i _ => ?_
  simp only [Matrix.add_apply, Matrix.one_apply, ↓reduceIte, Matrix.smul_apply, upperShiftMatrix,
    show i.val + 1 ≠ i.val by omega, smul_eq_mul, mul_zero, add_zero]

private theorem hadamard_entry_pm {m : ℕ} {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.IsHadamard)
    (i j : Fin m) : H i j = 1 ∨ H i j = -1 :=
  Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j)

private theorem hadamard_mul_transpose_rat {m : ℕ} {H : Matrix (Fin m) (Fin m) ℤ}
    (hH : H.IsHadamard) :
    H.map (Int.cast : ℤ → ℚ) * (H.map (Int.cast : ℤ → ℚ))ᵀ = (m : ℚ) • 1 := by
  ext i j
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.map_apply, star_trivial, Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin,
    smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_ite, Int.cast_one,
    Int.cast_zero] using congrArg (fun X : Matrix (Fin m) (Fin m) ℤ => (X i j : ℚ))
      hH.mul_conjTranspose

private theorem posBlock_rat {m : ℕ} {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.IsHadamard)
    (i j : Fin m) : ((posBlock H i j : ℤ) : ℚ) = (1 / 2 : ℚ) * (1 + (H i j : ℚ)) := by
  rcases hadamard_entry_pm hH i j with h | h <;> norm_num [posBlock, h]

private theorem negTransposeBlock_rat {m : ℕ} {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.IsHadamard)
    (i j : Fin m) :
    ((negTransposeBlock H i j : ℤ) : ℚ) = (1 / 2 : ℚ) * (1 - (H j i : ℚ)) := by
  rcases hadamard_entry_pm hH j i with h | h <;> norm_num [negTransposeBlock, h]

private theorem det_map_intCast_rat {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) :
    (M.map (Int.cast : ℤ → ℚ)).det = (M.det : ℚ) := by
  rw [show (Int.cast : ℤ → ℚ) = ⇑(Int.castRingHom ℚ) from funext fun _ => rfl]
  simpa only [RingHom.mapMatrix_apply, eq_intCast] using
    (RingHom.map_det (Int.castRingHom ℚ) M).symm

private theorem antiHadamardBlock_map_rat {m : ℕ} (H : Matrix (Fin m) (Fin m) ℤ) (boost : Bool) :
    (antiHadamardBlock H boost).map (Int.cast : ℤ → ℚ) =
      Matrix.fromBlocks
        (Matrix.fromBlocks ((posBlock H).map Int.cast) ((tOneBlock m boost).map Int.cast) 1
          ((negTransposeBlock H * upperShiftMatrix ℤ m).map Int.cast))
        (Matrix.fromBlocks (colZeroBlock ℚ m) 0 0 (colZeroBlock ℚ m))
        (Matrix.fromBlocks (rowZeroBlock ℚ m) 0 0 (rowZeroShiftBlock ℚ m))
        (Matrix.fromBlocks (parityGadget ℚ) 0 0 (parityGadget ℚ)) := by
  simp only [antiHadamardBlock, Matrix.fromBlocks_map]
  congr 1 <;> congr 1 <;> ext i j <;>
    solve
    | simp [Matrix.one_apply, colZeroBlock, rowZeroBlock, rowZeroShiftBlock]
    | (fin_cases i <;> fin_cases j <;> decide)

private theorem abs_det_antiHadamardBlock_rat {m : ℕ}
    {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.IsHadamard) (boost : Bool) :
    |((antiHadamardBlock H boost).map (Int.cast : ℤ → ℚ)).det| = 4 := by
  let AQ : Matrix (AHIdx m) (AHIdx m) ℚ := (antiHadamardBlock H boost).map (Int.cast : ℤ → ℚ)
  let HQ : Matrix (Fin m) (Fin m) ℚ := H.map (Int.cast : ℤ → ℚ)
  let NQ : Matrix (Fin m) (Fin m) ℚ := upperShiftMatrix ℚ m
  let T1Q : Matrix (Fin m) (Fin m) ℚ := (tOneBlock m boost).map (Int.cast : ℤ → ℚ)
  let Atop : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ :=
    Matrix.fromBlocks ((1 / 2 : ℚ) • HQ) T1Q 1 (-(1 / 2 : ℚ) • (HQᵀ * NQ))
  let C0 : Matrix (Fin m) (Fin 3) ℚ := Matrix.of fun _ a => elimVec a
  let C : Matrix (Fin m ⊕ Fin m) (Fin 3 ⊕ Fin 3) ℚ := Matrix.fromBlocks C0 0 0 C0
  let L1 : Matrix (AHIdx m) (AHIdx m) ℚ := Matrix.fromBlocks 1 (-C) 0 1
  have hL1_mul : L1 * AQ = Matrix.fromBlocks Atop 0
      (Matrix.fromBlocks (rowZeroBlock ℚ m) 0 0 (rowZeroShiftBlock ℚ m))
      (Matrix.fromBlocks (parityGadget ℚ) 0 0 (parityGadget ℚ)) := by
    rw [show AQ = _ from antiHadamardBlock_map_rat H boost]
    simp only [L1, C, Atop, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
      Matrix.fromBlocks_neg, Matrix.one_mul, Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul,
      add_zero, zero_add, neg_zero, ← Matrix.fromBlocks_zero]
    congr 1 <;> congr 1 <;> ext i j
    · simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.map_apply, posBlock_rat hH,
        Matrix.mul_apply, C0, rowZeroBlock, Matrix.of_apply, mul_ite, mul_one, mul_zero,
        sum_ite_eq', mem_univ, ↓reduceIte, elimVec, Matrix.cons_val_zero, Matrix.smul_apply, HQ,
        smul_eq_mul]
      ring
    · simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.map_apply, Matrix.smul_apply, NQ,
        mul_upperShiftMatrix_apply, HQ, Matrix.transpose_apply, smul_eq_mul]
      simp only [Matrix.mul_apply, C0, rowZeroShiftBlock, Matrix.of_apply]
      split_ifs with hj
      · simp only [hj, and_true, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte,
          elimVec, Matrix.cons_val_zero, negTransposeBlock_rat hH]
        ring
      · simp [hj]
    · simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, C0, colZeroBlock,
        Matrix.of_apply, Matrix.zero_apply, elimVec_mul_parityGadget, add_neg_cancel]
    · simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, C0, colZeroBlock,
        Matrix.of_apply, Matrix.zero_apply, elimVec_mul_parityGadget, add_neg_cancel]
  have hT1_add : T1Q + ((m : ℚ) / 4) • NQ = 1 + ahRho m boost • NQ := by
    ext i j
    cases boost <;>
      simp only [T1Q, tOneBlock, Bool.false_eq_true, ↓reduceIte, ahRho, NQ, Matrix.add_apply,
        Matrix.map_apply, Matrix.one_apply, Matrix.smul_apply, upperShiftMatrix, smul_eq_mul,
        Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero]
    split_ifs <;> ring
  let L2 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ := Matrix.fromBlocks 1 (-(1 / 2 : ℚ) • HQ) 0 1
  let S : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℚ := Matrix.fromBlocks 0 1 1 0
  have hdet_S_sq : S.det * S.det = 1 := by
    rw [← Matrix.det_mul]
    simp [S, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hdet_Atop_mul : S.det * Atop.det = 1 := by
    have hmul : S * (L2 * Atop) =
        Matrix.fromBlocks 1 (-(1 / 2 : ℚ) • (HQᵀ * NQ)) 0 (1 + ahRho m boost • NQ) := by
      simp only [S, L2, Atop, Matrix.fromBlocks_multiply, one_mul, mul_one, zero_mul, mul_zero,
        add_zero, zero_add, neg_smul, add_neg_cancel]
      congr 1
      rw [neg_mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc,
        hadamard_mul_transpose_rat hH, Matrix.smul_mul, one_mul, smul_smul,
        show (1 / 2 : ℚ) * (1 / 2 : ℚ) * (m : ℚ) = (m : ℚ) / 4 by ring, hT1_add]
    have h := congrArg Matrix.det hmul
    simp only [Matrix.det_mul, L2, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul] at h
    exact det_one_add_smul_upperShift m (ahRho m boost) ▸ h
  have hdet := congrArg Matrix.det hL1_mul
  simp only [Matrix.det_mul, L1, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one, one_mul, mul_one, det_parityGadget_rat] at hdet
  rcases mul_self_eq_one_iff.1 (show Atop.det * Atop.det = 1 by nlinarith) with h | h <;>
    change |AQ.det| = 4 <;> rw [show AQ.det = Atop.det * 4 by linarith, h] <;> norm_num

/-- **Exact Determinant of `antiHadamardMatrix`**: for every Hadamard matrix `H`
(not assumed symmetric) and both `boost = false` and `boost = true`,
`|(antiHadamardMatrix H boost).det| = 4`. -/
theorem abs_det_antiHadamardMatrix {m : ℕ}
    {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.IsHadamard) (boost : Bool) :
    |(antiHadamardMatrix H boost).det| = 4 := by
  rw [antiHadamardMatrix, Matrix.det_reindex_self]
  exact_mod_cast det_map_intCast_rat (antiHadamardBlock H boost) ▸
    abs_det_antiHadamardBlock_rat hH boost

/-- The rational cast of `antiHadamardMatrix H boost` is invertible for every Hadamard matrix
`H`. -/
theorem det_antiHadamardMatrix_rat_ne_zero {m : ℕ}
    {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.IsHadamard) (boost : Bool) :
    ((antiHadamardMatrix H boost).map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
  rw [det_map_intCast_rat, Int.cast_ne_zero, ← abs_ne_zero, abs_det_antiHadamardMatrix hH boost]
  norm_num

/-! ### Explicit `y₀` row of `antiHadamardMatrix⁻¹` and inverse norm bounds -/

/-- Explicit `y₀` row vector `cᵀ` satisfying `cᵀ * antiHadamardBlock H boost = e_{y₀}ᵀ`. -/
private def invRowVec {m : ℕ} (H : Matrix (Fin m) (Fin m) ℤ) (boost : Bool) : AHIdx m → ℚ :=
  let c1 : Fin m → ℚ := fun q => (-(ahRho m boost)) ^ q.val
  let c2 : Fin m → ℚ := fun r => -(1 / 2 : ℚ) * ∑ q : Fin m, c1 q * (H q r : ℚ)
  let c3 : Fin 3 → ℚ := fun a => -(∑ q : Fin m, c1 q) * elimVec a
  let c4 : Fin 3 → ℚ := fun a => -(∑ r : Fin m, c2 r) * elimVec a
  Sum.elim (Sum.elim c1 c2) (Sum.elim c3 c4)

private theorem sum_colZero_add_parityGadget {m : ℕ} (c : Fin m → ℚ) (b : Fin 3) :
    (∑ q : Fin m, c q * (if b = 0 then (1 : ℚ) else 0)) +
      (∑ a : Fin 3, (-(∑ q : Fin m, c q) * elimVec a) * ((parityGadget ℤ a b : ℤ) : ℚ)) = 0 := by
  have hcast (a : Fin 3) : ((parityGadget ℤ a b : ℤ) : ℚ) = parityGadget ℚ a b := by
    fin_cases a <;> fin_cases b <;> decide
  have hP3 :
      ∑ a : Fin 3, (-(∑ q : Fin m, c q) * elimVec a) * ((parityGadget ℤ a b : ℤ) : ℚ) =
        -(∑ q : Fin m, c q) * (if b = 0 then (1 : ℚ) else 0) := by
    rw [← elimVec_mul_parityGadget b]
    sum_ring [hcast]
  rw [hP3, ← sum_mul]
  ring

private theorem invRowVec_vecMul_yCol_pos {m : ℕ}
    {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.IsHadamard) (boost : Bool)
    (j : Fin m) (hj_pos : 0 < j.val) :
    let c1 : Fin m → ℚ := fun q => (-(ahRho m boost)) ^ q.val
    let c2 : Fin m → ℚ := fun r => -(1 / 2 : ℚ) * ∑ q : Fin m, c1 q * (H q r : ℚ)
    let c4 : Fin 3 → ℚ := fun a => -(∑ r : Fin m, c2 r) * elimVec a
    (∑ q : Fin m, c1 q * ((tOneBlock m boost q j : ℤ) : ℚ)) +
      (∑ r : Fin m, c2 r * ((negTransposeBlock H r ⟨j.val - 1, by omega⟩ : ℤ) : ℚ)) +
      (∑ a : Fin 3, c4 a * (if a = 0 then (1 : ℚ) else 0)) = 0 := by
  intro c1 c2 c4
  let p : Fin m := ⟨j.val - 1, by omega⟩
  have h1 : ∑ q : Fin m, c1 q * ((tOneBlock m boost q j : ℤ) : ℚ) =
      if boost then c1 j + c1 p else c1 j := by
    have hiff (q : Fin m) : q.val + 1 = j.val ↔ q = p := by
      rw [Fin.ext_iff]
      dsimp only [p]
      omega
    cases boost <;>
      simp only [tOneBlock, Bool.false_eq_true, ↓reduceIte, Matrix.add_apply, Matrix.one_apply,
        upperShiftMatrix, hiff, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero,
        mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ]
  have h2 : ∑ r : Fin m, c2 r * ((negTransposeBlock H r p : ℤ) : ℚ) =
      (1 / 2 : ℚ) * (∑ r : Fin m, c2 r) + ((m : ℚ) / 4) * c1 p := by
    have hHHt (q : Fin m) : ∑ r : Fin m, (H q r : ℚ) * (H p r : ℚ) =
        if q = p then (m : ℚ) else 0 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using
        congrArg (fun X : Matrix (Fin m) (Fin m) ℚ => X q p) (hadamard_mul_transpose_rat hH)
    have hcross : ∑ r : Fin m, c2 r * (H p r : ℚ) = -((m : ℚ) / 2) * c1 p := by
      rw [show ∑ r : Fin m, c2 r * (H p r : ℚ) =
          -(1 / 2 : ℚ) * ∑ q : Fin m, c1 q * (∑ r : Fin m, (H q r : ℚ) * (H p r : ℚ)) by
        sum_ring [c2]]
      simp only [hHHt, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
      ring
    have hsplit : ∑ r : Fin m, c2 r * ((negTransposeBlock H r p : ℤ) : ℚ) =
        (1 / 2 : ℚ) * (∑ r : Fin m, c2 r) - (1 / 2 : ℚ) * (∑ r : Fin m, c2 r * (H p r : ℚ)) := by
      sum_ring [negTransposeBlock_rat hH]
    linarith
  have hpow : c1 j = -(ahRho m boost) * c1 p := by
    simp only [c1, show j.val = p.val + 1 from (Nat.sub_add_cancel hj_pos).symm, pow_succ']
  rw [h1, h2]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, c4, elimVec,
    Matrix.cons_val_zero]
  cases boost <;> simp only [Bool.false_eq_true, ↓reduceIte, hpow, ahRho] <;> ring

private theorem invRowVec_vecMul_antiHadamardBlock {m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.IsHadamard) (boost : Bool) (v : AHIdx m) :
    ∑ u : AHIdx m, invRowVec H boost u *
        ((antiHadamardBlock H boost).map (Int.cast : ℤ → ℚ)) u v =
      if v = Sum.inl (Sum.inr ⟨0, hm⟩) then 1 else 0 := by
  rcases v with (j | j) | (b | b) <;>
    simp only [Fintype.sum_sum_type, invRowVec, Sum.elim_inl, Sum.elim_inr, Matrix.map_apply,
      antiHadamardBlock, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.one_apply,
      negTransposeBlock_mul_upperShift_apply, colZeroBlock, rowZeroBlock, rowZeroShiftBlock,
      Matrix.of_apply, Int.cast_zero, Int.cast_one, Int.cast_ite, mul_zero, sum_const_zero,
      add_zero, zero_add, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, ↓reduceIte]
  · simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, elimVec,
      Matrix.cons_val_zero]
    have h1 : ∑ q : Fin m, (-(ahRho m boost)) ^ q.val * ((posBlock H q j : ℤ) : ℚ) =
        (1 / 2 : ℚ) * (∑ q : Fin m, (-(ahRho m boost)) ^ q.val) +
          (1 / 2 : ℚ) * (∑ q : Fin m, (-(ahRho m boost)) ^ q.val * (H q j : ℚ)) := by
      sum_ring [posBlock_rat hH]
    rw [h1]
    ring
  · by_cases hj0 : j.val = 0
    · obtain rfl : j = ⟨0, hm⟩ := Fin.ext hj0
      simp only [↓reduceIte, lt_irrefl, ↓reduceDIte, and_false, Int.cast_zero, mul_zero,
        sum_const_zero, add_zero]
      have ht1 (q : Fin m) : ((tOneBlock m boost q ⟨0, hm⟩ : ℤ) : ℚ) =
          if q = ⟨0, hm⟩ then 1 else 0 := by
        cases boost <;> simp [tOneBlock, upperShiftMatrix, Matrix.one_apply]
      simp only [ht1, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, pow_zero]
    · have hj_ne : j ≠ ⟨0, hm⟩ := fun h => hj0 (congrArg Fin.val h)
      simp only [hj_ne, ↓reduceIte, Nat.pos_of_ne_zero hj0, ↓reduceDIte, and_true]
      exact invRowVec_vecMul_yCol_pos hH boost j (Nat.pos_of_ne_zero hj0)
  · exact sum_colZero_add_parityGadget _ b
  · exact sum_colZero_add_parityGadget _ b

private theorem antiHadamardBlock_inv_y0 {m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.IsHadamard) (boost : Bool) (u : AHIdx m) :
    ((antiHadamardBlock H boost).map (Int.cast : ℤ → ℚ))⁻¹ (Sum.inl (Sum.inr ⟨0, hm⟩)) u =
      invRowVec H boost u := by
  let AQ : Matrix (AHIdx m) (AHIdx m) ℚ := (antiHadamardBlock H boost).map (Int.cast : ℤ → ℚ)
  have hdet : AQ.det ≠ 0 := by
    rw [← abs_ne_zero, abs_det_antiHadamardBlock_rat hH boost]
    norm_num
  have hmul : invRowVec H boost ᵥ* AQ = Pi.single (Sum.inl (Sum.inr ⟨0, hm⟩)) 1 := by
    ext v
    simpa only [Matrix.vecMul, dotProduct, Pi.single_apply, eq_comm] using
      invRowVec_vecMul_antiHadamardBlock hm hH boost v
  have h := congrFun (congrArg (· ᵥ* AQ⁻¹) hmul) u
  rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv AQ (isUnit_iff_ne_zero.2 hdet),
    Matrix.vecMul_one] at h
  simpa only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
    sum_ite_eq', mem_univ, ↓reduceIte] using h.symm

private theorem antiHadamardMatrix_inv_y0 {m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.IsHadamard) (boost : Bool) (u : AHIdx m) :
    ((antiHadamardMatrix H boost).map (Int.cast : ℤ → ℚ))⁻¹
        (ahIdxEquiv m (Sum.inl (Sum.inr ⟨0, hm⟩))) (ahIdxEquiv m u) =
      invRowVec H boost u := by
  have hmap : (antiHadamardMatrix H boost).map (Int.cast : ℤ → ℚ) =
      Matrix.reindex (ahIdxEquiv m) (ahIdxEquiv m)
        ((antiHadamardBlock H boost).map (Int.cast : ℤ → ℚ)) := by
    ext i j
    simp only [antiHadamardMatrix, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hmap, Matrix.inv_reindex]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  exact antiHadamardBlock_inv_y0 hm hH boost u

private theorem ahRho_cast_real (m : ℕ) (boost : Bool) :
    ((ahRho m boost : ℚ) : ℝ) = if boost then ((m : ℝ) + 4) / 4 else (m : ℝ) / 4 := by
  cases boost <;> simp only [ahRho, Bool.false_eq_true, ↓reduceIte, Rat.cast_div, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_ofNat]

/-- **Inverse `ℓ∞`-norm lower bound for `antiHadamardMatrix`**: for every positive-order Hadamard
matrix `H`, `‖(antiHadamardMatrix H false)⁻¹‖_∞ ≥ (m / 4) ^ (m - 1)` and
`‖(antiHadamardMatrix H true)⁻¹‖_∞ ≥ ((m + 4) / 4) ^ (m - 1)`. -/
theorem antiHadamardMatrix_inv_infNorm_ge {m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.IsHadamard) (boost : Bool) :
    ∃ i j : Fin (2 * m + 6),
      (if boost then ((m : ℝ) + 4) / 4 else (m : ℝ) / 4) ^ (m - 1) ≤
        |((((antiHadamardMatrix H boost).map (Int.cast : ℤ → ℚ))⁻¹ i j : ℚ) : ℝ)| := by
  refine ⟨ahIdxEquiv m (Sum.inl (Sum.inr ⟨0, hm⟩)),
    ahIdxEquiv m (Sum.inl (Sum.inl ⟨m - 1, by omega⟩)), ?_⟩
  rw [antiHadamardMatrix_inv_y0 hm hH boost]
  simp only [invRowVec, Sum.elim_inl, Rat.cast_pow, Rat.cast_neg, ahRho_cast_real, abs_pow, abs_neg]
  have hnonneg : (0 : ℝ) ≤ if boost then ((m : ℝ) + 4) / 4 else (m : ℝ) / 4 := by
    cases boost <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> positivity
  rw [abs_of_nonneg hnonneg]

private theorem antiHadamardMatrix_inv_row_l1_ge {m : ℕ} (hm : 0 < m)
    {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.IsHadamard) (boost : Bool)
    (hρ : (3 : ℝ) ≤ (ahRho m boost : ℝ)) :
    (m : ℝ) / 4 * ((ahRho m boost : ℝ)) ^ (m - 1) ≤
      ∑ u : Fin (2 * m + 6),
        |((((antiHadamardMatrix H boost).map (Int.cast : ℤ → ℚ))⁻¹
          (ahIdxEquiv m (Sum.inl (Sum.inr ⟨0, hm⟩))) u : ℚ) : ℝ)| := by
  set ρ : ℝ := (ahRho m boost : ℝ)
  have hρ_pos : 0 ≤ ρ := by linarith
  rw [← Fintype.sum_equiv (ahIdxEquiv m) _ _ fun u => by
    rw [antiHadamardMatrix_inv_y0 hm hH boost u]]
  have hdrop : ∑ r : Fin m, |((invRowVec H boost (Sum.inl (Sum.inr r)) : ℚ) : ℝ)| ≤
      ∑ u : AHIdx m, |((invRowVec H boost u : ℚ) : ℝ)| := by
    simp only [Fintype.sum_sum_type]
    have : 0 ≤ (∑ q : Fin m, |((invRowVec H boost (Sum.inl (Sum.inl q)) : ℚ) : ℝ)|) +
        ((∑ a : Fin 3, |((invRowVec H boost (Sum.inr (Sum.inl a)) : ℚ) : ℝ)|) +
         (∑ a : Fin 3, |((invRowVec H boost (Sum.inr (Sum.inr a)) : ℚ) : ℝ)|)) := by positivity
    linarith
  have hgeom : ∑ i ∈ range (m - 1), ρ ^ i ≤ (1 / 2 : ℝ) * ρ ^ (m - 1) := by
    nlinarith [geom_sum_mul ρ (m - 1), show 0 ≤ ∑ i ∈ range (m - 1), ρ ^ i by positivity]
  have hterm (r : Fin m) :
      (1 / 4 : ℝ) * ρ ^ (m - 1) ≤ |((invRowVec H boost (Sum.inl (Sum.inr r)) : ℚ) : ℝ)| := by
    let g : Fin m → ℝ := fun q => (-ρ) ^ q.val * (H q r : ℝ)
    have hval : |((invRowVec H boost (Sum.inl (Sum.inr r)) : ℚ) : ℝ)| =
        (1 / 2 : ℝ) * |∑ q : Fin m, g q| := by
      simp only [invRowVec, Sum.elim_inl, Sum.elim_inr, Rat.cast_mul, Rat.cast_neg, Rat.cast_div,
        Rat.cast_one, Rat.cast_ofNat, Rat.cast_sum, Rat.cast_pow, Rat.cast_intCast, abs_mul,
        abs_neg, abs_div, abs_one, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), g, ρ]
    let qLast : Fin m := ⟨m - 1, by omega⟩
    have hga (q : Fin m) : |g q| = ρ ^ q.val := by
      have hHabs : |(H q r : ℝ)| = 1 := by rcases hadamard_entry_pm hH q r with h | h <;> simp [h]
      simp only [g, abs_mul, abs_pow, abs_neg, abs_of_nonneg hρ_pos, hHabs, mul_one]
    have hrest_eq : ∑ q ∈ univ.erase qLast, |g q| = ∑ i ∈ range (m - 1), ρ ^ i := by
      have h1 := add_sum_erase univ (fun q => |g q|) (mem_univ qLast)
      have h2 : ∑ q : Fin m, |g q| = ∑ i ∈ range (m - 1), ρ ^ i + ρ ^ (m - 1) := by
        rw [sum_congr rfl fun q _ => hga q, Fin.sum_univ_eq_sum_range,
          ← sum_range_succ (fun i => ρ ^ i) (m - 1), Nat.sub_add_cancel hm]
      linarith [hga qLast]
    have htri := abs_add_le (g qLast + ∑ q ∈ univ.erase qLast, g q) (-(∑ q ∈ univ.erase qLast, g q))
    rw [add_neg_cancel_right, abs_neg, add_sum_erase univ g (mem_univ qLast), hga qLast] at htri
    linarith [hval, (abs_sum_le_sum_abs _ _).trans (hrest_eq ▸ hgeom)]
  refine le_trans ?_ hdrop
  have hconst : (m : ℝ) / 4 * ρ ^ (m - 1) = ∑ _r : Fin m, (1 / 4 : ℝ) * ρ ^ (m - 1) := by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  exact hconst ▸ sum_le_sum fun r _ => hterm r

/-! ### Theorem 2: Sharpened LTF integer-weight lower bounds -/

private theorem exists_ltf_intWeight_ge_of_hadamard_aux {m : ℕ} (hm0 : 0 < m)
    {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.IsHadamard) (boost : Bool)
    (hρ : (3 : ℝ) ≤ (ahRho m boost : ℝ)) :
    ∃ f : (Fin (2 * m + 6) → Bool) → Bool,
      IsPTF 1 f ∧
      (∀ W : ℕ, HasBitPTFWeight 1 W f → (m : ℝ) / 8 * ((ahRho m boost : ℝ)) ^ (m - 1) ≤ W) ∧
      (∀ W : ℕ, HasIntLTFLinearWeight W f → (m : ℝ) / 8 * ((ahRho m boost : ℝ)) ^ (m - 1) ≤ W) := by
  obtain ⟨f, hf_ptf, _, hbit, hlin⟩ := exists_ltf_of_antiHadamard (antiHadamardMatrix H boost)
    (antiHadamardMatrix_mem_zero_one H boost) (det_antiHadamardMatrix_rat_ne_zero hH boost)
    (ahIdxEquiv m (Sum.inl (Sum.inr ⟨0, hm0⟩)))
  have hbound : (m : ℝ) / 8 * ((ahRho m boost : ℝ)) ^ (m - 1) ≤
      (1 / 2 : ℝ) * ∑ r : Fin (2 * m + 6),
        |((((antiHadamardMatrix H boost).map (Int.cast : ℤ → ℚ))⁻¹
          (ahIdxEquiv m (Sum.inl (Sum.inr ⟨0, hm0⟩))) r : ℚ) : ℝ)| := by
    linarith [antiHadamardMatrix_inv_row_l1_ge hm0 hH boost hρ]
  exact ⟨f, hf_ptf, fun W hW => hbound.trans (hbit W hW), fun W hW => hbound.trans (hlin W hW)⟩

/-- **Theorem 2 (Base, general Hadamard order `m ≥ 12`)**: for every Hadamard matrix `H` of order
`m ≥ 12` (not assumed symmetric), there exists a `(2m + 6)`-variable LTF `f` whose integer weights
in both the `{0, 1}ⁿ` and `{-1, +1}ⁿ` bases are at least `(1 / 2) * (m / 4) ^ m`. -/
theorem exists_ltf_intWeight_ge_of_hadamard {m : ℕ} (hm : 12 ≤ m)
    {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.IsHadamard) :
    ∃ f : (Fin (2 * m + 6) → Bool) → Bool,
      IsPTF 1 f ∧
      (∀ W : ℕ, HasBitPTFWeight 1 W f → (1 / 2 : ℝ) * ((m : ℝ) / 4) ^ m ≤ W) ∧
      (∀ W : ℕ, HasIntLTFLinearWeight W f → (1 / 2 : ℝ) * ((m : ℝ) / 4) ^ m ≤ W) := by
  have hmR : (12 : ℝ) ≤ m := by exact_mod_cast hm
  have hρ : (3 : ℝ) ≤ (ahRho m false : ℝ) := by
    rw [ahRho_cast_real, ite_eq_right Bool.false_ne_true]
    linarith
  have heq : (1 / 2 : ℝ) * ((m : ℝ) / 4) ^ m = (m : ℝ) / 8 * ((ahRho m false : ℝ)) ^ (m - 1) := by
    rw [ahRho_cast_real, ite_eq_right Bool.false_ne_true,
      show ((m : ℝ) / 4) ^ m = ((m : ℝ) / 4) * ((m : ℝ) / 4) ^ (m - 1) by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]]
    ring
  obtain ⟨f, hf_ptf, hbit, hlin⟩ := exists_ltf_intWeight_ge_of_hadamard_aux (by omega) hH false hρ
  rw [heq]
  exact ⟨f, hf_ptf, hbit, hlin⟩

/-- **Theorem 2 (Boosted, general Hadamard order `m ≥ 8`)**: for every Hadamard matrix `H` of order
`m ≥ 8` (not assumed symmetric), there exists a `(2m + 6)`-variable LTF `f` whose integer weights
in both the `{0, 1}ⁿ` and `{-1, +1}ⁿ` bases are at least `(m / 8) * ((m + 4) / 4) ^ (m - 1)`. -/
theorem exists_ltf_intWeight_ge_boost_of_hadamard {m : ℕ} (hm : 8 ≤ m)
    {H : Matrix (Fin m) (Fin m) ℤ} (hH : H.IsHadamard) :
    ∃ f : (Fin (2 * m + 6) → Bool) → Bool,
      IsPTF 1 f ∧
      (∀ W : ℕ, HasBitPTFWeight 1 W f →
        (m : ℝ) / 8 * (((m : ℝ) + 4) / 4) ^ (m - 1) ≤ W) ∧
      (∀ W : ℕ, HasIntLTFLinearWeight W f →
        (m : ℝ) / 8 * (((m : ℝ) + 4) / 4) ^ (m - 1) ≤ W) := by
  have hmR : (8 : ℝ) ≤ m := by exact_mod_cast hm
  have hρ : (3 : ℝ) ≤ (ahRho m true : ℝ) := by
    rw [ahRho_cast_real, ite_eq_left rfl]
    linarith
  obtain ⟨f, hf_ptf, hbit, hlin⟩ := exists_ltf_intWeight_ge_of_hadamard_aux (by omega) hH true hρ
  rw [ahRho_cast_real, ite_eq_left rfl] at hbit hlin
  exact ⟨f, hf_ptf, hbit, hlin⟩

/-- **Theorem 2 (Unconditional Sylvester instantiation, `t ≥ 3`)**: instantiating the boosted
anti-Hadamard construction with `Matrix.sylvesterHadamard ℤ t` yields an explicit
`(2 ^ (t + 1) + 6)`-variable LTF whose integer weights in both the `{0, 1}ⁿ` and `{-1, +1}ⁿ` bases
are at least `(2 ^ t / 8) * ((2 ^ t + 4) / 4) ^ (2 ^ t - 1)`. -/
theorem exists_ltf_intWeight_ge_pow_two {t : ℕ} (ht : 3 ≤ t) :
    ∃ f : (Fin (2 ^ (t + 1) + 6) → Bool) → Bool,
      IsPTF 1 f ∧
      (∀ W : ℕ, HasBitPTFWeight 1 W f →
        (2 : ℝ) ^ t / 8 * (((2 : ℝ) ^ t + 4) / 4) ^ (2 ^ t - 1) ≤ W) ∧
      (∀ W : ℕ, HasIntLTFLinearWeight W f →
        (2 : ℝ) ^ t / 8 * (((2 : ℝ) ^ t + 4) / 4) ^ (2 ^ t - 1) ≤ W) := by
  rw [show 2 ^ (t + 1) + 6 = 2 * 2 ^ t + 6 by ring]
  have hm : 8 ≤ 2 ^ t := (by norm_num : 8 = 2 ^ 3).trans_le (Nat.pow_le_pow_right (by omega) ht)
  obtain ⟨f, hf_ptf, hbit, hlin⟩ :=
    exists_ltf_intWeight_ge_boost_of_hadamard hm (Matrix.isHadamard_sylvesterHadamard ℤ t)
  rw [Nat.cast_pow, Nat.cast_ofNat] at hbit hlin
  exact ⟨f, hf_ptf, hbit, hlin⟩

end AntiHadamardMatrix

end Cslib.BitString
