/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.JetAnalyticCircuit.JetAlgebra
import CslibFrontier.Tactic.TotalDegree
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.PowerSeries.Log

/-!
# Truncated Analytic Oracle Jets (`exp`, `log(1 + ·)`, `(1 + ·)^γ`)

This module defines generalized binomial coefficients `genBinom` and the degree-`≤ D` truncated
analytic jets `expTrunc`, `logOneAddTrunc`, and `powOneAddTrunc` over `MvPolynomial σ K`, together
with degree bounds, constant-term laws, truncation monotonicity, base-change and renaming
equivariance, and formal analytic functional identities over characteristic-zero fields
(`expTrunc_add`, `expTrunc_neg`, `invTrunc_expTrunc`, `powOneAddTrunc_add_exp`,
`powOneAddTrunc_natCast`, `powOneAddTrunc_neg_one`, `invTrunc_powOneAddTrunc`,
`expTrunc_logOneAddTrunc`, `logOneAddTrunc_expTrunc_sub_one`, and `logOneAddTrunc_mulTrunc`).
-/

public section

namespace Cslib.Circuits.Arithmetic

open scoped BigOperators
open MvPolynomial

section AnalyticJets

variable {σ τ K L : Type*}

/-! ### Generic Truncated Power-Series Engine -/

/-- Degree-`≤ D` truncated power-series evaluation `∑_{k=0}^D a k • powTrunc D q k`. -/
private noncomputable def truncSeries [CommSemiring K] (D : ℕ) (a : ℕ → K)
    (q : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ k ∈ Finset.range (D + 1), a k • powTrunc D q k

private theorem sum_range_succ_eq_zero_term {M : Type*} [AddCommMonoid M] (D : ℕ) (f : ℕ → M)
    (hf : ∀ k, k ≠ 0 → f k = 0) :
    ∑ k ∈ Finset.range (D + 1), f k = f 0 :=
  Finset.sum_eq_single 0 (fun k _ hk => hf k hk)
    (fun h0 => (h0 (Finset.mem_range.mpr (Nat.succ_pos D))).elim)

private theorem constantCoeff_truncSeries [CommSemiring K] (D : ℕ) (a : ℕ → K)
    {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    constantCoeff (truncSeries D a q) = a 0 := by
  rw [truncSeries, map_sum, sum_range_succ_eq_zero_term]
  · simp [smul_eq_C_mul]
  · intro k hk
    rw [smul_eq_C_mul, map_mul, constantCoeff_powTrunc, (hasZeroConst_iff q).mp hq,
      zero_pow hk, mul_zero]

private theorem truncateTotalDegree_truncSeries_of_le [CommSemiring K] {D₁ D₂ : ℕ}
    (h : D₁ ≤ D₂) (a : ℕ → K) {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    truncateTotalDegree D₁ (truncSeries D₂ a q) = truncSeries D₁ a q := by
  rw [truncSeries, truncSeries, truncateTotalDegree_sum,
    Finset.sum_congr rfl fun k _ => by
      rw [truncateTotalDegree_smul, truncateTotalDegree_powTrunc_of_le h]]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) fun k _ hk => ?_
  rw [powTrunc_eq_zero_of_hasZeroConst hq (Nat.lt_of_not_ge (by simpa using hk)), smul_zero]

private theorem sum_range_sq_filter_eq_biUnion (D : ℕ) :
    (Finset.range (D + 1) ×ˢ Finset.range (D + 1)).filter (fun x : ℕ × ℕ => x.1 + x.2 ≤ D) =
      (Finset.range (D + 1)).biUnion Finset.antidiagonal := by
  ext ⟨i, j⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
    Finset.mem_antidiagonal]
  exact ⟨fun ⟨_, hij⟩ => ⟨i + j, by omega, rfl⟩,
    fun ⟨k, hk, hijk⟩ => ⟨⟨by omega, by omega⟩, by omega⟩⟩

private theorem pairwiseDisjoint_antidiagonal (D : ℕ) :
    (Finset.range (D + 1) : Set ℕ).PairwiseDisjoint Finset.antidiagonal := by
  intro k₁ _ k₂ _ hne
  change Disjoint (Finset.antidiagonal k₁) (Finset.antidiagonal k₂)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((Finset.mem_antidiagonal.mp hx₁).symm.trans (Finset.mem_antidiagonal.mp hx₂))

private theorem mulTrunc_powTrunc_eq_zero_of_hasZeroConst [CommSemiring K] {D a b : ℕ}
    {p q : MvPolynomial σ K} (hp : HasZeroConst p) (hq : HasZeroConst q) (hab : D < a + b) :
    mulTrunc D (powTrunc D p a) (powTrunc D q b) = 0 := by
  classical
  ext m
  rw [powTrunc_def, powTrunc_def, mulTrunc_truncateTotalDegree, mulTrunc_def,
    coeff_truncateTotalDegree, AddMonoidAlgebra.coeff_zero, zero_apply]
  split_ifs with hm
  · rw [coeff_mul]
    refine Finset.sum_eq_zero fun y hy => ?_
    have hdeg : y.1.degree + y.2.degree = m.degree := by
      rw [← Finset.mem_antidiagonal.mp hy, map_add]
    by_cases h1 : y.1.degree < a
    · rw [coeff_pow_eq_zero_of_hasZeroConst hp h1, zero_mul]
    · rw [coeff_pow_eq_zero_of_hasZeroConst hq (by omega), mul_zero]
  · rfl

/-- Two-variable truncated Cauchy product for power-series sums on vanishing-constant inputs. -/
private theorem mulTrunc_truncSeries_two [CommRing K] (D : ℕ) (a b : ℕ → K)
    {p q : MvPolynomial σ K} (hp : HasZeroConst p) (hq : HasZeroConst q) :
    mulTrunc D (truncSeries D a p) (truncSeries D b q) =
      ∑ k ∈ Finset.range (D + 1),
        ∑ ij ∈ Finset.antidiagonal k,
          (a ij.1 * b ij.2) • mulTrunc D (powTrunc D p ij.1) (powTrunc D q ij.2) := by
  classical
  rw [truncSeries, truncSeries, mulTrunc_sum_left]
  simp_rw [mulTrunc_sum_right, mulTrunc_smul_left, mulTrunc_smul_right, smul_smul]
  rw [← Finset.sum_product',
    ← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => x.1 + x.2 ≤ D) fun x _ hne =>
      by_contra fun hgt => hne (by
        rw [mulTrunc_powTrunc_eq_zero_of_hasZeroConst hp hq (Nat.lt_of_not_ge hgt), smul_zero]),
    sum_range_sq_filter_eq_biUnion, Finset.sum_biUnion (pairwiseDisjoint_antidiagonal D)]

/-- Single-variable Cauchy product for truncated power-series sums on vanishing-constant inputs. -/
private theorem mulTrunc_truncSeries [CommRing K] (D : ℕ) (a b : ℕ → K)
    {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    mulTrunc D (truncSeries D a q) (truncSeries D b q) =
      truncSeries D (fun k => ∑ ij ∈ Finset.antidiagonal k, a ij.1 * b ij.2) q := by
  rw [mulTrunc_truncSeries_two D a b hq hq, truncSeries]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun ij hij => by rw [← powTrunc_add, Finset.mem_antidiagonal.mp hij]

/-! ### Generalized Binomial Coefficients -/

/-- Generalized binomial coefficient `γ * (γ - 1) * ⋯ * (γ - k + 1) / k!`. -/
def genBinom [Field K] (γ : K) (k : ℕ) : K :=
  (k.factorial : K)⁻¹ * ∏ j ∈ Finset.range k, (γ - (j : K))

/-- Defining equation of `genBinom`. -/
theorem genBinom_def [Field K] (γ : K) (k : ℕ) :
    genBinom γ k = (k.factorial : K)⁻¹ * ∏ j ∈ Finset.range k, (γ - (j : K)) := by rfl

/-- `genBinom γ 0 = 1`. -/
@[simp] theorem genBinom_zero [Field K] (γ : K) : genBinom γ 0 = 1 := by simp [genBinom_def]

/-- `genBinom γ 1 = γ`. -/
@[simp] theorem genBinom_one [Field K] (γ : K) : genBinom γ 1 = γ := by simp [genBinom_def]

/-- `genBinom 0 (k + 1) = 0`. -/
@[simp] theorem genBinom_zero_succ [Field K] (k : ℕ) : genBinom (0 : K) (k + 1) = 0 := by
  rw [genBinom_def, Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp),
    mul_zero]

/-- `genBinom` commutes with field homomorphisms. -/
theorem map_genBinom [Field K] [Field L] (φ : K →+* L) (γ : K) (k : ℕ) :
    φ (genBinom γ k) = genBinom (φ γ) k := by
  simp only [genBinom_def, map_mul, map_inv₀, map_natCast, map_prod, map_sub]

/-- Over a characteristic-zero field, `genBinom` coincides with Mathlib's `Ring.choose`. -/
private theorem genBinom_eq_ringChoose [Field K] [CharZero K] (γ : K) (k : ℕ) :
    genBinom γ k = Ring.choose γ k := by
  rw [Ring.choose_eq_smul, smul_eq_mul, genBinom_def]
  congr 1
  rw [← _root_.descPochhammer_eval_eq_prod_range, ← descPochhammer_map (algebraMap ℤ K),
    Polynomial.eval_map, ← Polynomial.eval₂_smulOneHom_eq_smeval ℤ]
  congr 1
  exact Subsingleton.elim _ _

/-- Over characteristic zero, `genBinom (n : K) k = Nat.choose n k`. -/
theorem genBinom_natCast [Field K] [CharZero K] (n k : ℕ) :
    genBinom (n : K) k = (Nat.choose n k : K) := by
  rw [genBinom_eq_ringChoose, Ring.choose_natCast]

/-- Over characteristic zero, `genBinom (-1) k = (-1)^k`. -/
theorem genBinom_neg_one [Field K] [CharZero K] (k : ℕ) :
    genBinom (-1 : K) k = (-1 : K) ^ k := by
  rw [genBinom_eq_ringChoose, Ring.choose_neg', Ring.multichoose_one, Units.smul_def, zsmul_one,
    Int.cast_negOnePow_natCast]

/-- Chu–Vandermonde identity for `genBinom` over characteristic-zero fields. -/
theorem genBinom_add [Field K] [CharZero K] (α β : K) (k : ℕ) :
    genBinom (α + β) k = ∑ ij ∈ Finset.antidiagonal k, genBinom α ij.1 * genBinom β ij.2 := by
  simp only [genBinom_eq_ringChoose]
  exact Ring.add_choose_eq k (Commute.all α β)

/-! ### Truncated Analytic Oracle Jets -/

/-- Degree-`≤ D` truncated exponential jet `∑_{k=0}^D (k!)⁻¹ • powTrunc D q k`. -/
noncomputable def expTrunc [Field K] (D : ℕ) (q : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ k ∈ Finset.range (D + 1), (k.factorial : K)⁻¹ • powTrunc D q k

/-- Degree-`≤ D` truncated logarithm jet `log(1 + q)` up to degree `D`. -/
noncomputable def logOneAddTrunc [Field K] (D : ℕ) (q : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ k ∈ Finset.Icc 1 D, ((-1 : K) ^ (k + 1) * (k : K)⁻¹) • powTrunc D q k

/-- Degree-`≤ D` truncated analytic power jet `(1 + q)^γ` up to degree `D`. -/
noncomputable def powOneAddTrunc [Field K] (D : ℕ) (γ : K) (q : MvPolynomial σ K) :
    MvPolynomial σ K :=
  ∑ k ∈ Finset.range (D + 1), genBinom γ k • powTrunc D q k

/-- Defining equation of `expTrunc`. -/
theorem expTrunc_def [Field K] (D : ℕ) (q : MvPolynomial σ K) :
    expTrunc D q = ∑ k ∈ Finset.range (D + 1), (k.factorial : K)⁻¹ • powTrunc D q k := by rfl

/-- Defining equation of `logOneAddTrunc`. -/
theorem logOneAddTrunc_def [Field K] (D : ℕ) (q : MvPolynomial σ K) :
    logOneAddTrunc D q =
      ∑ k ∈ Finset.Icc 1 D, ((-1 : K) ^ (k + 1) * (k : K)⁻¹) • powTrunc D q k := by rfl

/-- Defining equation of `powOneAddTrunc`. -/
theorem powOneAddTrunc_def [Field K] (D : ℕ) (γ : K) (q : MvPolynomial σ K) :
    powOneAddTrunc D γ q = ∑ k ∈ Finset.range (D + 1), genBinom γ k • powTrunc D q k := by rfl

private theorem expTrunc_eq_truncSeries [Field K] (D : ℕ) (q : MvPolynomial σ K) :
    expTrunc D q = truncSeries D (fun k => (k.factorial : K)⁻¹) q := rfl

private theorem powOneAddTrunc_eq_truncSeries [Field K] (D : ℕ) (γ : K) (q : MvPolynomial σ K) :
    powOneAddTrunc D γ q = truncSeries D (genBinom γ) q := rfl

private theorem logOneAddTrunc_eq_truncSeries [Field K] (D : ℕ) (q : MvPolynomial σ K) :
    logOneAddTrunc D q =
      truncSeries D (fun k => if k = 0 then 0 else (-1 : K) ^ (k + 1) * (k : K)⁻¹) q := by
  rw [logOneAddTrunc_def, truncSeries, ← Finset.sum_subset (fun k hk =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))]
  · exact Finset.sum_congr rfl fun k hk => by
      rw [ite_eq_right (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)]
  · intro k hk hni
    have hk0 : k = 0 := by
      simp only [Finset.mem_range, Finset.mem_Icc] at hk hni
      omega
    simp [hk0]

/-- `expTrunc D q` has total degree at most `D`. -/
theorem totalDegree_expTrunc_le [Field K] (D : ℕ) (q : MvPolynomial σ K) :
    (expTrunc D q).totalDegree ≤ D := by
  total_degree [expTrunc_def, totalDegree_powTrunc_le]

/-- `logOneAddTrunc D q` has total degree at most `D`. -/
theorem totalDegree_logOneAddTrunc_le [Field K] (D : ℕ) (q : MvPolynomial σ K) :
    (logOneAddTrunc D q).totalDegree ≤ D := by
  total_degree [logOneAddTrunc_def, totalDegree_powTrunc_le]

/-- `powOneAddTrunc D γ q` has total degree at most `D`. -/
theorem totalDegree_powOneAddTrunc_le [Field K] (D : ℕ) (γ : K) (q : MvPolynomial σ K) :
    (powOneAddTrunc D γ q).totalDegree ≤ D := by
  total_degree [powOneAddTrunc_def, totalDegree_powTrunc_le]

/-- `expTrunc D q` depends only on `truncateTotalDegree D q`. -/
@[simp] theorem expTrunc_truncateTotalDegree [Field K] (D : ℕ) (q : MvPolynomial σ K) :
    expTrunc D (truncateTotalDegree D q) = expTrunc D q := by
  simp only [expTrunc_def, powTrunc_truncateTotalDegree]

/-- `logOneAddTrunc D q` depends only on `truncateTotalDegree D q`. -/
@[simp] theorem logOneAddTrunc_truncateTotalDegree [Field K] (D : ℕ) (q : MvPolynomial σ K) :
    logOneAddTrunc D (truncateTotalDegree D q) = logOneAddTrunc D q := by
  simp only [logOneAddTrunc_def, powTrunc_truncateTotalDegree]

/-- `powOneAddTrunc D γ q` depends only on `truncateTotalDegree D q`. -/
@[simp] theorem powOneAddTrunc_truncateTotalDegree [Field K] (D : ℕ) (γ : K)
    (q : MvPolynomial σ K) :
    powOneAddTrunc D γ (truncateTotalDegree D q) = powOneAddTrunc D γ q := by
  simp only [powOneAddTrunc_def, powTrunc_truncateTotalDegree]

/-- For `HasZeroConst q`, `constantCoeff (expTrunc D q) = 1`. -/
theorem constantCoeff_expTrunc [Field K] (D : ℕ) {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    constantCoeff (expTrunc D q) = 1 := by
  rw [expTrunc_eq_truncSeries, constantCoeff_truncSeries D _ hq]
  simp

/-- For `HasZeroConst q`, `expTrunc D q` is origin-regular. -/
theorem isOriginRegular_expTrunc [Field K] (D : ℕ) {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    IsOriginRegular (expTrunc D q) := by
  rw [isOriginRegular_iff, constantCoeff_expTrunc D hq]
  exact isUnit_one

/-- For `HasZeroConst q`, `logOneAddTrunc D q` has vanishing constant term. -/
theorem hasZeroConst_logOneAddTrunc [Field K] (D : ℕ) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    HasZeroConst (logOneAddTrunc D q) := by
  rw [hasZeroConst_iff, logOneAddTrunc_eq_truncSeries, constantCoeff_truncSeries D _ hq,
    ite_eq_left rfl]

/-- For `HasZeroConst q`, `constantCoeff (powOneAddTrunc D γ q) = 1`. -/
theorem constantCoeff_powOneAddTrunc [Field K] (D : ℕ) (γ : K) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    constantCoeff (powOneAddTrunc D γ q) = 1 := by
  rw [powOneAddTrunc_eq_truncSeries, constantCoeff_truncSeries D _ hq, genBinom_zero]

/-- For `HasZeroConst q`, `powOneAddTrunc D γ q` is origin-regular. -/
theorem isOriginRegular_powOneAddTrunc [Field K] (D : ℕ) (γ : K) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    IsOriginRegular (powOneAddTrunc D γ q) := by
  rw [isOriginRegular_iff, constantCoeff_powOneAddTrunc D γ hq]
  exact isUnit_one

/-- Lowering the truncation degree commutes with `expTrunc` on vanishing-constant inputs. -/
theorem truncateTotalDegree_expTrunc_of_le [Field K] {D₁ D₂ : ℕ} (h : D₁ ≤ D₂)
    {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    truncateTotalDegree D₁ (expTrunc D₂ q) = expTrunc D₁ q := by
  exact truncateTotalDegree_truncSeries_of_le h (fun k => (k.factorial : K)⁻¹) hq

/-- Lowering the truncation degree commutes with `logOneAddTrunc` on vanishing-constant inputs. -/
theorem truncateTotalDegree_logOneAddTrunc_of_le [Field K] {D₁ D₂ : ℕ} (h : D₁ ≤ D₂)
    {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    truncateTotalDegree D₁ (logOneAddTrunc D₂ q) = logOneAddTrunc D₁ q := by
  rw [logOneAddTrunc_eq_truncSeries, logOneAddTrunc_eq_truncSeries]
  exact truncateTotalDegree_truncSeries_of_le h _ hq

/-- Lowering the truncation degree commutes with `powOneAddTrunc` on vanishing-constant inputs. -/
theorem truncateTotalDegree_powOneAddTrunc_of_le [Field K] {D₁ D₂ : ℕ} (h : D₁ ≤ D₂) (γ : K)
    {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    truncateTotalDegree D₁ (powOneAddTrunc D₂ γ q) = powOneAddTrunc D₁ γ q := by
  exact truncateTotalDegree_truncSeries_of_le h (genBinom γ) hq

/-- Base-change equivariance of `expTrunc`. -/
theorem map_expTrunc [Field K] [Field L] (φ : K →+* L) (D : ℕ) (q : MvPolynomial σ K) :
    map φ (expTrunc D q) = expTrunc D (map φ q) := by
  simp only [expTrunc_def, map_sum, smul_eq_C_mul, map_mul, map_C, map_inv₀, map_natCast,
    map_powTrunc]

/-- Base-change equivariance of `logOneAddTrunc`. -/
theorem map_logOneAddTrunc [Field K] [Field L] (φ : K →+* L) (D : ℕ) (q : MvPolynomial σ K) :
    map φ (logOneAddTrunc D q) = logOneAddTrunc D (map φ q) := by
  simp only [logOneAddTrunc_def, map_sum, smul_eq_C_mul, map_mul, map_C, map_pow, map_neg, map_one,
    map_inv₀, map_natCast, map_powTrunc]

/-- Base-change equivariance of `powOneAddTrunc`. -/
theorem map_powOneAddTrunc [Field K] [Field L] (φ : K →+* L) (D : ℕ) (γ : K)
    (q : MvPolynomial σ K) :
    map φ (powOneAddTrunc D γ q) = powOneAddTrunc D (φ γ) (map φ q) := by
  simp only [powOneAddTrunc_def, map_sum, smul_eq_C_mul, map_mul, map_C, map_genBinom, map_powTrunc]

/-- Variable-renaming equivariance of `expTrunc`. -/
theorem rename_expTrunc [Field K] (f : σ → τ) (D : ℕ) (q : MvPolynomial σ K) :
    rename f (expTrunc D q) = expTrunc D (rename f q) := by
  simp only [expTrunc_def, map_sum, smul_eq_C_mul, map_mul, rename_C, rename_powTrunc]

/-- Variable-renaming equivariance of `logOneAddTrunc`. -/
theorem rename_logOneAddTrunc [Field K] (f : σ → τ) (D : ℕ) (q : MvPolynomial σ K) :
    rename f (logOneAddTrunc D q) = logOneAddTrunc D (rename f q) := by
  simp only [logOneAddTrunc_def, map_sum, smul_eq_C_mul, map_mul, rename_C, rename_powTrunc]

/-- Variable-renaming equivariance of `powOneAddTrunc`. -/
theorem rename_powOneAddTrunc [Field K] (f : σ → τ) (D : ℕ) (γ : K) (q : MvPolynomial σ K) :
    rename f (powOneAddTrunc D γ q) = powOneAddTrunc D γ (rename f q) := by
  simp only [powOneAddTrunc_def, map_sum, smul_eq_C_mul, map_mul, rename_C, rename_powTrunc]

/-! ### Formal Analytic Jet Identities -/

/-- `expTrunc D 0 = 1`. -/
@[simp] theorem expTrunc_zero [Field K] (D : ℕ) :
    expTrunc D (0 : MvPolynomial σ K) = 1 := by
  rw [expTrunc_def, sum_range_succ_eq_zero_term _ _ fun k hk => by
    rw [powTrunc_def, zero_pow hk, truncateTotalDegree_zero, smul_zero]]
  simp

/-- `logOneAddTrunc D 0 = 0`. -/
@[simp] theorem logOneAddTrunc_zero [Field K] (D : ℕ) :
    logOneAddTrunc D (0 : MvPolynomial σ K) = 0 := by
  rw [logOneAddTrunc_def]
  exact Finset.sum_eq_zero fun k hk => by
    rw [powTrunc_def, zero_pow (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1), truncateTotalDegree_zero,
      smul_zero]

/-- `powOneAddTrunc D 0 q = 1`. -/
@[simp] theorem powOneAddTrunc_zero_exp [Field K] (D : ℕ) (q : MvPolynomial σ K) :
    powOneAddTrunc D 0 q = 1 := by
  rw [powOneAddTrunc_def, sum_range_succ_eq_zero_term _ _ fun k hk => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [genBinom_zero_succ, zero_smul]]
  simp

/-- `powOneAddTrunc D 1 q = 1 + truncateTotalDegree D q` (for `1 ≤ D`). -/
theorem powOneAddTrunc_one_exp [Field K] {D : ℕ} (hD : 1 ≤ D) (q : MvPolynomial σ K) :
    powOneAddTrunc D 1 q = 1 + truncateTotalDegree D q := by
  obtain ⟨D, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : D ≠ 0)
  rw [powOneAddTrunc_def, Finset.sum_range_succ', Finset.sum_range_succ']
  have htail :
      ∑ k ∈ Finset.range D, genBinom (1 : K) (k + 1 + 1) • powTrunc (D + 1) q (k + 1 + 1) = 0 :=
    Finset.sum_eq_zero fun k _ => by
      rw [genBinom_def,
        Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < k + 1 + 1)) (by simp),
        mul_zero, zero_smul]
  simp only [genBinom_zero, powTrunc_zero, one_smul, genBinom_one, powTrunc_one, htail, zero_add]
  exact add_comm _ _

/-- Multiplicative addition law for `expTrunc` on vanishing-constant polynomials. -/
theorem expTrunc_add [Field K] [CharZero K] (D : ℕ) {p q : MvPolynomial σ K}
    (hp : HasZeroConst p) (hq : HasZeroConst q) :
    expTrunc D (p + q) = mulTrunc D (expTrunc D p) (expTrunc D q) := by
  rw [expTrunc_eq_truncSeries D p, expTrunc_eq_truncSeries D q, expTrunc_def,
    mulTrunc_truncSeries_two D (fun k => (k.factorial : K)⁻¹) (fun k => (k.factorial : K)⁻¹) hp hq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [powTrunc_def, add_pow, truncateTotalDegree_sum, Finset.smul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Finset.mem_range_succ_iff.mp hi
  rw [powTrunc_def, powTrunc_def, mulTrunc_truncateTotalDegree, mulTrunc_def,
    mul_comm (p ^ i * q ^ (k - i)), ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K,
    truncateTotalDegree_smul, smul_smul]
  congr 1
  have hcast : (k.choose i : K) * ((i.factorial : K) * ((k - i).factorial : K)) =
      (k.factorial : K) := by
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  rw [← mul_inv]
  exact eq_inv_of_mul_eq_one_left (by
    rw [mul_assoc, hcast, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))])

/-- Multiplicative inverse law for `expTrunc` on vanishing-constant polynomials. -/
theorem expTrunc_neg [Field K] [CharZero K] (D : ℕ) {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    mulTrunc D (expTrunc D q) (expTrunc D (-q)) = 1 := by
  rw [← expTrunc_add D hq hq.neg, add_neg_cancel, expTrunc_zero]

/-- The truncated inverse of `expTrunc D q` is `expTrunc D (-q)`. -/
theorem invTrunc_expTrunc [Field K] [CharZero K] (D : ℕ) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    invTrunc D (expTrunc D q) = expTrunc D (-q) :=
  (eq_invTrunc_of_mulTrunc_eq_one (isOriginRegular_expTrunc D hq)
    (totalDegree_expTrunc_le D (-q)) (expTrunc_neg D hq)).symm

/-- Additive exponent law for `powOneAddTrunc` on vanishing-constant polynomials. -/
theorem powOneAddTrunc_add_exp [Field K] [CharZero K] (D : ℕ) (α β : K) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    powOneAddTrunc D (α + β) q = mulTrunc D (powOneAddTrunc D α q) (powOneAddTrunc D β q) := by
  rw [powOneAddTrunc_eq_truncSeries, powOneAddTrunc_eq_truncSeries, powOneAddTrunc_eq_truncSeries,
    mulTrunc_truncSeries D (genBinom α) (genBinom β) hq]
  simp only [truncSeries, ← genBinom_add]

/-- Natural-number exponents in `powOneAddTrunc` coincide with `powTrunc D (1 + q) n`. -/
theorem powOneAddTrunc_natCast [Field K] [CharZero K] (D n : ℕ) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    powOneAddTrunc D (n : K) q = powTrunc D (1 + q) n := by
  have h1 : powOneAddTrunc D (1 : K) q = truncateTotalDegree D (1 + q) := by
    rw [truncateTotalDegree_add, truncateTotalDegree_one]
    cases D with
    | zero =>
      rw [← powTrunc_one, powTrunc_eq_zero_of_hasZeroConst hq Nat.zero_lt_one, add_zero]
      simp [powOneAddTrunc_def]
    | succ D => exact powOneAddTrunc_one_exp (Nat.succ_pos D) q
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, powOneAddTrunc_add_exp D _ 1 hq, ih, h1,
      mulTrunc_truncateTotalDegree_right, ← powTrunc_succ]

/-- Exponent `-1` in `powOneAddTrunc` coincides with `invTrunc D (1 + q)`. -/
theorem powOneAddTrunc_neg_one [Field K] [CharZero K] (D : ℕ) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    powOneAddTrunc D (-1 : K) q = invTrunc D (1 + q) := by
  refine eq_invTrunc_of_mulTrunc_eq_one (isOriginRegular_one_add_of_hasZeroConst hq)
    (totalDegree_powOneAddTrunc_le D (-1) q) ?_
  have h1 : powOneAddTrunc D (1 : K) q = truncateTotalDegree D (1 + q) := by
    simpa only [Nat.cast_one, powTrunc_one] using powOneAddTrunc_natCast D 1 hq
  rw [← mulTrunc_truncateTotalDegree_left, ← h1, ← powOneAddTrunc_add_exp D 1 (-1) hq,
    add_neg_cancel, powOneAddTrunc_zero_exp]

/-- The truncated inverse of `powOneAddTrunc D γ q` is `powOneAddTrunc D (-γ) q`. -/
theorem invTrunc_powOneAddTrunc [Field K] [CharZero K] (D : ℕ) (γ : K) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    invTrunc D (powOneAddTrunc D γ q) = powOneAddTrunc D (-γ) q := by
  refine (eq_invTrunc_of_mulTrunc_eq_one (isOriginRegular_powOneAddTrunc D γ hq)
    (totalDegree_powOneAddTrunc_le D (-γ) q) ?_).symm
  rw [← powOneAddTrunc_add_exp D γ (-γ) hq, add_neg_cancel, powOneAddTrunc_zero_exp]

/-! ### Formal Power Series Substitution Bridge (`expTrunc` and `logOneAddTrunc` as Inverses) -/

private theorem truncSeries_coeff_one [CommRing K] (D : ℕ) (q : MvPolynomial σ K) :
    truncSeries D (fun k => PowerSeries.coeff k (1 : PowerSeries K)) q = 1 := by
  rw [truncSeries, sum_range_succ_eq_zero_term _ _ fun k hk => by simp [PowerSeries.coeff_one, hk]]
  simp

private theorem truncSeries_coeff_pow [CommRing K] (D : ℕ) (f : PowerSeries K) (n : ℕ)
    {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    powTrunc D (truncSeries D (fun k => PowerSeries.coeff k f) q) n =
      truncSeries D (fun k => PowerSeries.coeff k (f ^ n)) q := by
  induction n with
  | zero => rw [powTrunc_zero, pow_zero, truncSeries_coeff_one]
  | succ n ih =>
    rw [powTrunc_succ, ih, mulTrunc_truncSeries D _ _ hq, pow_succ]
    simp only [truncSeries, ← PowerSeries.coeff_mul]

private theorem truncSeries_coeff_subst [CommRing K] (D : ℕ) (f g : PowerSeries K)
    (hg : PowerSeries.constantCoeff g = 0) {q : MvPolynomial σ K} (hq : HasZeroConst q) :
    truncSeries D (fun k => PowerSeries.coeff k f)
        (truncSeries D (fun k => PowerSeries.coeff k g) q) =
      truncSeries D (fun k => PowerSeries.coeff k (f.subst g)) q := by
  have hsub : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg
  rw [truncSeries]
  simp_rw [truncSeries_coeff_pow D g _ hq, truncSeries, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_smul, PowerSeries.coeff_subst' hsub f e]
  congr 1
  symm
  refine finsum_eq_sum_of_support_subset _ (s := Finset.range (D + 1)) fun d hd => ?_
  simp only [Function.mem_support, ne_eq, smul_eq_mul] at hd
  refine Finset.mem_range.mpr (by_contra fun hge => hd ?_)
  have heD : e ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  have hlt : (e : ENat) < (g ^ d).order :=
    (Nat.cast_lt.mpr (by omega : e < d)).trans_le
      (PowerSeries.le_order_pow_of_constantCoeff_eq_zero d hg)
  rw [PowerSeries.coeff_of_lt_order e hlt, mul_zero]

private theorem truncSeries_coeff_exp [Field K] [CharZero K] (D : ℕ) (q : MvPolynomial σ K) :
    truncSeries D (fun k => PowerSeries.coeff k (PowerSeries.exp K)) q = expTrunc D q := by
  simp only [truncSeries, expTrunc_def, PowerSeries.coeff_exp, one_div, map_inv₀, map_natCast]

private theorem truncSeries_coeff_log [Field K] [CharZero K] (D : ℕ) (q : MvPolynomial σ K) :
    truncSeries D (fun k => PowerSeries.coeff k (PowerSeries.log K)) q = logOneAddTrunc D q := by
  rw [logOneAddTrunc_eq_truncSeries]
  congr 1
  funext k
  split_ifs with hk
  · simp [PowerSeries.coeff_log, hk]
  · rw [PowerSeries.coeff_log, ite_eq_right hk, div_eq_mul_inv, map_mul, map_pow, map_neg, map_one,
      map_inv₀, map_natCast]

private theorem truncSeries_coeff_X [CommRing K] (D : ℕ) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    truncSeries D (fun k => PowerSeries.coeff k (PowerSeries.X : PowerSeries K)) q =
      truncateTotalDegree D q := by
  rw [truncSeries]
  cases D with
  | zero =>
    rw [← powTrunc_one, powTrunc_eq_zero_of_hasZeroConst hq Nat.zero_lt_one]
    simp
  | succ D =>
    exact (Finset.sum_eq_single 1 (fun k _ hk => by simp [PowerSeries.coeff_X, hk])
      fun h1 => (h1 (Finset.mem_range.mpr (by omega))).elim).trans (by simp)

/-- `expTrunc` is a left inverse to `logOneAddTrunc` modulo total degree `> D`. -/
theorem expTrunc_logOneAddTrunc [Field K] [CharZero K] (D : ℕ) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    expTrunc D (logOneAddTrunc D q) = 1 + truncateTotalDegree D q := by
  rw [← truncSeries_coeff_exp, ← truncSeries_coeff_log,
    truncSeries_coeff_subst D (PowerSeries.exp K) (PowerSeries.log K)
      PowerSeries.constantCoeff_log hq, PowerSeries.subst_exp_log K]
  simp only [truncSeries, map_add, add_smul, Finset.sum_add_distrib]
  rw [← truncSeries, ← truncSeries, truncSeries_coeff_one, truncSeries_coeff_X D hq]

/-- `logOneAddTrunc (· - 1)` is a left inverse to `expTrunc` modulo total degree `> D`. -/
theorem logOneAddTrunc_expTrunc_sub_one [Field K] [CharZero K] (D : ℕ) {q : MvPolynomial σ K}
    (hq : HasZeroConst q) :
    logOneAddTrunc D (expTrunc D q - 1) = truncateTotalDegree D q := by
  have hexp : expTrunc D q - 1 =
      truncSeries D (fun k => PowerSeries.coeff k (PowerSeries.exp K - 1)) q := by
    rw [← truncSeries_coeff_exp, ← truncSeries_coeff_one D q]
    simp only [truncSeries, map_sub, sub_smul, Finset.sum_sub_distrib]
  have hconst : PowerSeries.constantCoeff (PowerSeries.exp K - 1) = 0 := by
    simp [PowerSeries.constantCoeff_exp]
  rw [hexp, ← truncSeries_coeff_log,
    truncSeries_coeff_subst D (PowerSeries.log K) (PowerSeries.exp K - 1) hconst hq,
    PowerSeries.subst_log_exp_sub_one K, truncSeries_coeff_X D hq]

/-- Logarithmic product identity modulo total degree `> D`:
`log(1 + p + q + p*q) = log(1 + p) + log(1 + q)`. -/
theorem logOneAddTrunc_mulTrunc [Field K] [CharZero K] (D : ℕ) {p q : MvPolynomial σ K}
    (hp : HasZeroConst p) (hq : HasZeroConst q) :
    logOneAddTrunc D (p + q + mulTrunc D p q) = logOneAddTrunc D p + logOneAddTrunc D q := by
  have hu := hasZeroConst_logOneAddTrunc D hp
  have hv := hasZeroConst_logOneAddTrunc D hq
  have hexp : expTrunc D (logOneAddTrunc D p + logOneAddTrunc D q) - 1 =
      truncateTotalDegree D (p + q + mulTrunc D p q) := by
    rw [expTrunc_add D hu hv, expTrunc_logOneAddTrunc D hp, expTrunc_logOneAddTrunc D hq,
      mulTrunc_add_left, mulTrunc_add_right, mulTrunc_add_right]
    simp only [mulTrunc_one_left, mulTrunc_one_right, mulTrunc_truncateTotalDegree,
      truncateTotalDegree_one, truncateTotalDegree_idem, truncateTotalDegree_add,
      truncateTotalDegree_mulTrunc, add_assoc, add_sub_cancel_left]
    exact add_left_comm _ _ _
  rw [← logOneAddTrunc_truncateTotalDegree D, ← hexp,
    logOneAddTrunc_expTrunc_sub_one D (hu.add hv)]
  exact truncateTotalDegree_eq_self (by total_degree [totalDegree_logOneAddTrunc_le])

end AnalyticJets

end Cslib.Circuits.Arithmetic
