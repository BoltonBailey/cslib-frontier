/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs
public import CslibFrontier.Foundations.Probability.FinDist
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Data.ZMod.TwoSum
import CslibFrontier.Tactic.RealLog

/-!
# Analytical Helpers, Uniform Column-Support Matrices, and Primitive 3

Establishes elementary exponential/binomial tail bounds (reusing
`Cslib.sum_choose_le_exp_mul_binEntropy`), defines the uniform fixed-column-weight binary matrix
distribution `uniformColDist`, and proves the unique-neighbor expansion bounds
(`primitive3_single_weight_bound`, `primitive3_bucket_bound`).

## Main results

* `sum_choose_le_two_rpow_entropy`: binomial tail bound `∑_{k ≤ kmax} C(M, k) ≤ 2^{M H₂(α)}`.
* `primitive3_single_weight_bound`, `primitive3_bucket_bound`: unique-neighbor expansion failure
  bounds for `uniformColDist`.
-/

public section

open scoped BigOperators

namespace Cslib.Circuits.Linear.MatroidGirthLB

open Cslib.Probability (FinDist)

/-! ## Elementary Analytical Helpers and Binomial Entropy Tail Bound -/

theorem one_sub_exp_neg_ge {y : ℝ} (hy : 0 ≤ y) :
    (1 / 2 : ℝ) * min 1 y ≤ 1 - Real.exp (-y) := by
  by_cases h1 : y ≤ 1
  · rw [min_eq_right h1]
    have hmul : 1 ≤ (1 - y / 2) * Real.exp y :=
      le_trans (by nlinarith : (1 : ℝ) ≤ (1 - y / 2) * (1 + y))
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp y]) (by linarith))
    have hle : Real.exp (-y) ≤ 1 - y / 2 := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos y)]
      linarith
    linarith
  · rw [min_eq_left (by linarith)]
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hle : Real.exp (-y) ≤ 1 / 2 := by real_log [he]
    linarith

/-- Standard binomial tail entropy bound: for `0 < α ≤ 1/2` and `kmax ≤ α M`,
`∑_{k ≤ kmax} C(M, k) ≤ 2^{M H₂(α)}`. -/
theorem sum_choose_le_two_rpow_entropy {M kmax : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hk : (kmax : ℝ) ≤ α * (M : ℝ)) :
    (∑ k ∈ Finset.range (kmax + 1), (Nat.choose M k : ℝ)) ≤
      (2 : ℝ) ^ ((M : ℝ) * binaryEntropy α) := by
  rw [show (2 : ℝ) ^ ((M : ℝ) * binaryEntropy α) = Real.exp ((M : ℝ) * Real.binEntropy α) by
    rw [binaryEntropy_eq_binEntropy_div_log_two hα0.le (by linarith)]
    real_log]
  exact Cslib.sum_choose_le_exp_mul_binEntropy hα0.le hα1 hk

private theorem geom_sum_le_two_mul {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2) (m N : ℕ) :
    ∑ j ∈ Finset.range N, a ^ (m + j) ≤ 2 * a ^ m := by
  simp_rw [pow_add, ← Finset.mul_sum]
  have hgeom : ∑ j ∈ Finset.range N, a ^ j ≤ 2 := by
    nlinarith [geom_sum_mul a N, pow_nonneg ha0 N]
  nlinarith [pow_nonneg ha0 m]

/-- Geometric tail sum over `Finset.Icc m M`: `∑_{s=m}^M a^s ≤ 2 a^m` for `0 ≤ a ≤ 1/2`. -/
theorem sum_Icc_pow_le_two_mul {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    {m M : ℕ} (hmM : m ≤ M) :
    ∑ s ∈ Finset.Icc m M, a ^ s ≤ 2 * a ^ m := by
  rw [show Finset.Icc m M = Finset.Ico m (M + 1) from rfl, Finset.sum_Ico_eq_sum_range,
    Nat.sub_add_comm hmM]
  exact geom_sum_le_two_mul ha0 ha1 m (M - m + 1)

/-- Binomial-weight cancellation bound `C(n, sw) * (e n / sw)^{-2 sw} ≤ (e n / sw)^{-sw}`. -/
theorem choose_mul_inv_exp_div_sq_pow_le {n sw : ℕ} (hsw1 : 1 ≤ sw) (hsw_le : sw ≤ n) :
    (Nat.choose n sw : ℝ) * ((Real.exp 1 * (n : ℝ) / (sw : ℝ))⁻¹) ^ (2 * sw) ≤
      ((Real.exp 1 * (n : ℝ) / (sw : ℝ))⁻¹) ^ sw := by
  have hpos : 0 < Real.exp 1 * (n : ℝ) / (sw : ℝ) :=
    div_pos (mul_pos (Real.exp_pos 1) (Nat.cast_pos.mpr (by omega))) (Nat.cast_pos.mpr (by omega))
  calc _ ≤ (Real.exp 1 * (n : ℝ) / (sw : ℝ)) ^ sw *
        ((Real.exp 1 * (n : ℝ) / (sw : ℝ))⁻¹) ^ (2 * sw) :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_exp_mul_div_pow n sw) (by positivity)
    _ = _ := by
      rw [two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hpos.ne', one_pow, one_mul]

/-- Bucket binomial sum bound `∑_{s=s_lo}^{s_hi} C(n, s) ≤ s_hi * (e n / s_hi)^{s_hi}`. -/
theorem sum_Icc_choose_le_mul_exp_pow {n s_lo s_hi : ℕ}
    (hlo1 : 1 ≤ s_lo) (hhi1 : 1 ≤ s_hi) (_hhi_le : s_hi ≤ n)
    (hle_each : ∀ sw ∈ Finset.Icc s_lo s_hi, Nat.choose n sw ≤ Nat.choose n s_hi) :
    ∑ sw ∈ Finset.Icc s_lo s_hi, (Nat.choose n sw : ℝ) ≤
      (s_hi : ℝ) * (Real.exp 1 * (n : ℝ) / (s_hi : ℝ)) ^ s_hi := by
  have hcard : ((Finset.Icc s_lo s_hi).card : ℝ) ≤ (s_hi : ℝ) := by
    rw [Nat.card_Icc]
    exact_mod_cast (by omega : s_hi + 1 - s_lo ≤ s_hi)
  calc ∑ sw ∈ Finset.Icc s_lo s_hi, (Nat.choose n sw : ℝ)
      ≤ ((Finset.Icc s_lo s_hi).card : ℝ) * (Nat.choose n s_hi : ℝ) := by
        simpa only [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_le_sum fun sw hsw => (Nat.cast_le (α := ℝ)).mpr (hle_each sw hsw)
    _ ≤ _ := mul_le_mul hcard (Nat.choose_le_exp_mul_div_pow n s_hi)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-! ## Uniform Column-Support Matrix Distribution and Primitive 3 -/

/-- A column support of exact cardinality `c` in `Fin k`. -/
abbrev ColSupport (k c : ℕ) :=
  { S : Finset (Fin k) // S ∈ Finset.powersetCard c (Finset.univ : Finset (Fin k)) }

/-- Convert a tuple of column supports to a binary `k × n` matrix. -/
@[expose] def colSupportMatrix {k n c : ℕ} (f : Fin n → ColSupport k c) :
    Matrix (Fin k) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if i ∈ (f j).val then 1 else 0

theorem colSupportMatrix_nnz {k n c : ℕ} (f : Fin n → ColSupport k c) :
    matrixNNZ (colSupportMatrix f) = c * n := by
  rw [matrixNNZ_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type_right]
  have hcol (j : Fin n) : (∑ i : Fin k, if colSupportMatrix f i j ≠ 0 then 1 else 0) = c := by
    rw [← Finset.card_filter,
      show (Finset.univ.filter fun i : Fin k => colSupportMatrix f i j ≠ 0) = (f j).val by
        ext i
        simp [colSupportMatrix]]
    exact (Finset.mem_powersetCard.mp (f j).property).2
  simp_rw [hcol]
  simp [mul_comm]

theorem colSupport_nonempty {k c : ℕ} (hck : c ≤ k) : Nonempty (ColSupport k c) := by
  have hcard : c ≤ (Finset.univ : Finset (Fin k)).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using hck
  obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq hcard
  exact ⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSc⟩⟩⟩

/-- Independent uniform columns of exact weight `c`. -/
@[expose] noncomputable def uniformColDist (k n c : ℕ) (hck : c ≤ k) :
    FinDist ℝ (Fin n → ColSupport k c) :=
  have : Nonempty (ColSupport k c) := colSupport_nonempty hck
  FinDist.pi (fun _ : Fin n => FinDist.uniform ℝ (ColSupport k c))

theorem colSupportMatrix_weight_one {k n c : ℕ} (f : Fin n → ColSupport k c)
    {x : Fin n → ZMod 2} (hx : hammingWeight x = 1) :
    hammingWeight ((colSupportMatrix f).mulVec x) = c := by
  rw [hammingWeight_eq_card_filter] at hx
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hx
  rw [hammingWeight_eq_card_filter,
    show (Finset.univ.filter fun i : Fin k => (colSupportMatrix f).mulVec x i ≠ 0) =
      (f j₀).val by
      ext i
      rw [Finset.mem_filter, Matrix.mulVec, ForMathlib.dotProduct_zmodTwo_eq_sum_filter,
        hj₀, Finset.sum_singleton]
      simp [colSupportMatrix]]
  exact (Finset.mem_powersetCard.mp (f j₀).property).2

/-- Deterministic unique-neighbor counting: if `wt(B x) ≤ c s / 2`, then the union of the `s`
column supports has size `≤ ⌊3 c s / 4⌋`. -/
theorem colSupport_union_card_le {k n c : ℕ} (f : Fin n → ColSupport k c)
    (x : Fin n → ZMod 2)
    (hwt : 2 * hammingWeight ((colSupportMatrix f).mulVec x) ≤ c * hammingWeight x) :
    let S := Finset.univ.filter (fun j : Fin n => x j ≠ 0)
    (S.biUnion (fun j => (f j).val)).card ≤ (3 * c * hammingWeight x) / 4 := by
  intro S
  set U : Finset (Fin k) := S.biUnion (fun j => (f j).val)
  let deg : Fin k → ℕ := fun i => (S.filter (fun j => i ∈ (f j).val)).card
  have hsum_deg : ∑ i ∈ U, deg i = c * S.card := by
    simp_rw [deg, Finset.card_filter]
    rw [Finset.sum_comm]
    have h2 : ∀ j ∈ S, ∑ i ∈ U, (if i ∈ (f j).val then 1 else 0) = c := fun j hj => by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem (fun j => (f j).val) hj)]
      exact (Finset.mem_powersetCard.mp (f j).property).2
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hU_card := Finset.card_filter_add_card_filter_not (s := U) (p := fun i => deg i = 1)
  have hdeg_ge : (U.filter (fun i => deg i = 1)).card +
      2 * (U.filter (fun i => ¬ deg i = 1)).card ≤ ∑ i ∈ U, deg i := by
    rw [← Finset.sum_filter_add_sum_filter_not U (fun i => deg i = 1),
      Finset.card_eq_sum_ones, Finset.card_eq_sum_ones, Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.ge)
      (Finset.sum_le_sum fun i hi => ?_)
    obtain ⟨hiU, hne1⟩ := Finset.mem_filter.mp hi
    obtain ⟨j, hjS, hij⟩ := Finset.mem_biUnion.mp hiU
    have hpos : 0 < deg i := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjS, hij⟩⟩
    omega
  have hU1_le_wt : (U.filter (fun i => deg i = 1)).card ≤
      hammingWeight ((colSupportMatrix f).mulVec x) := by
    rw [hammingWeight_eq_card_filter]
    refine Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
    rw [Matrix.mulVec, ForMathlib.dotProduct_zmodTwo_eq_sum_filter]
    simp only [colSupportMatrix, Matrix.of_apply, Finset.sum_boole]
    rw [show ((Finset.univ.filter fun j : Fin n => x j ≠ 0).filter
        (fun j => i ∈ (f j).val)).card = 1 from (Finset.mem_filter.mp hi).2, Nat.cast_one]
    exact one_ne_zero
  rw [← hammingWeight_eq_card_filter x] at hsum_deg
  have h3 : 2 * (c * hammingWeight x) + c * hammingWeight x = 3 * c * hammingWeight x := by ring
  omega

private def zmod2VecEquivFinset (n : ℕ) : (Fin n → ZMod 2) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter (fun j => x j ≠ 0)
  invFun S j := if j ∈ S then 1 else 0
  left_inv x := by
    funext j
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rcases ZMod.eq_zero_or_one (x j) with hx | hx <;>
      simp only [hx, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, h10,
        not_true_eq_false, not_false_eq_true, ↓reduceIte]
  right_inv S := by
    ext j
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    by_cases hj : j ∈ S <;>
      simp only [hj, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, h10,
        not_false_eq_true, not_true_eq_false, ↓reduceIte]

theorem card_vectors_of_weight {n s : ℕ} :
    (Finset.univ.filter (fun x : Fin n → ZMod 2 => hammingWeight x = s)).card = Nat.choose n s := by
  calc (Finset.univ.filter (fun x : Fin n → ZMod 2 => hammingWeight x = s)).card
      = (Finset.powersetCard s (Finset.univ : Finset (Fin n))).card := by
        refine Finset.card_equiv (zmod2VecEquivFinset n) fun x => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
          Finset.subset_univ, zmod2VecEquivFinset, Equiv.coe_fn_mk, hammingWeight_eq_card_filter]
    _ = Nat.choose n s := by rw [Finset.card_powersetCard, Finset.card_fin]

/-- Single-column containment probability under `FinDist.uniform ℝ (ColSupport k c)`. -/
theorem uniform_colSupport_subset_prob {k c : ℕ} (hck : c ≤ k) (T : Finset (Fin k)) :
    let _ : Nonempty (ColSupport k c) := colSupport_nonempty hck
    (FinDist.uniform ℝ (ColSupport k c)).prob (fun S => S.val ⊆ T) =
      (Nat.choose T.card c : ℝ) / (Nat.choose k c : ℝ) := by
  dsimp only
  have : Nonempty (ColSupport k c) := colSupport_nonempty hck
  rw [FinDist.prob_uniform]
  congr 1
  · norm_cast
    rw [← Finset.card_powersetCard]
    refine Finset.card_bij (fun S _ => S.val)
      (fun S hS => Finset.mem_powersetCard.mpr
        ⟨(Finset.mem_filter.mp hS).2, (Finset.mem_powersetCard.mp S.property).2⟩)
      (fun _ _ _ _ h => Subtype.ext h) fun A hA => ?_
    rcases Finset.mem_powersetCard.mp hA with ⟨hAT, hAc⟩
    exact ⟨⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hAc⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAT⟩, rfl⟩
  · norm_cast
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

/-- Independent multi-column containment probability under `uniformColDist`. -/
theorem uniformColDist_subset_prob {k n c : ℕ} (hck : c ≤ k)
    (S : Finset (Fin n)) (T : Finset (Fin k)) :
    (uniformColDist k n c hck).prob (fun f => ∀ j ∈ S, (f j).val ⊆ T) =
      ((Nat.choose T.card c : ℝ) / (Nat.choose k c : ℝ)) ^ S.card := by
  have : Nonempty (ColSupport k c) := colSupport_nonempty hck
  let g : Fin n → ColSupport k c → ℝ :=
    fun j C => if j ∈ S then (if C.val ⊆ T then (1 : ℝ) else 0) else 1
  have hEq (f : Fin n → ColSupport k c) :
      (if ∀ j ∈ S, (f j).val ⊆ T then (1 : ℝ) else 0) = ∏ j : Fin n, g j (f j) := by
    simp only [g, ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.prod_boole]
    split_ifs <;> rfl
  rw [FinDist.prob_eq_expect_ite, FinDist.expect_congr _ hEq, uniformColDist,
    FinDist.expect_pi_prod (fun _ : Fin n => FinDist.uniform ℝ (ColSupport k c)) g]
  have hterm (j : Fin n) :
      (FinDist.uniform ℝ (ColSupport k c)).expect (g j) =
        if j ∈ S then (Nat.choose T.card c : ℝ) / (Nat.choose k c : ℝ) else 1 := by
    dsimp only [g]
    split_ifs
    · rw [← FinDist.prob_eq_expect_ite]
      exact uniform_colSupport_subset_prob hck T
    · exact FinDist.expect_const _ _
  simp_rw [hterm, ← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_const]

private lemma primitive3_union_bound {k n c s : ℕ}
    (hck : c ≤ k) (hk : 0 < k) (hms_le_k : (3 * c * s) / 4 ≤ k) :
    let ms : ℕ := (3 * c * s) / 4
    (uniformColDist k n c hck).prob
        (fun f => ∃ x : Fin n → ZMod 2,
          hammingWeight x = s ∧ 2 * hammingWeight ((colSupportMatrix f).mulVec x) ≤ c * s) ≤
      (Nat.choose n s : ℝ) * (Nat.choose k ms : ℝ) * ((ms : ℝ) / (k : ℝ)) ^ (c * s) := by
  intro ms
  have himp (f : Fin n → ColSupport k c) :
      (∃ x : Fin n → ZMod 2,
        hammingWeight x = s ∧ 2 * hammingWeight ((colSupportMatrix f).mulVec x) ≤ c * s) →
      ∃ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
        ∃ T ∈ Finset.powersetCard ms (Finset.univ : Finset (Fin k)),
          ∀ j ∈ S, (f j).val ⊆ T := by
    rintro ⟨x, hxs, hwt⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun j => x j ≠ 0)
    have hUle : (S.biUnion (fun j => (f j).val)).card ≤ ms := by
      simpa only [S, hxs, ms] using colSupport_union_card_le f x (hxs.symm ▸ hwt)
    obtain ⟨T, hUT, hTcard⟩ :=
      Finset.exists_superset_card_eq hUle (by simpa only [Fintype.card_fin] using hms_le_k)
    exact ⟨S, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ S, by rw [← hammingWeight_eq_card_filter, hxs]⟩,
      T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩,
      fun j hjS => (Finset.subset_biUnion_of_mem (fun j => (f j).val) hjS).trans hUT⟩
  calc _ ≤ (uniformColDist k n c hck).prob
          (fun f => ∃ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
            ∃ T ∈ Finset.powersetCard ms (Finset.univ : Finset (Fin k)),
              ∀ j ∈ S, (f j).val ⊆ T) := FinDist.prob_mono _ himp
    _ ≤ ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
          ∑ T ∈ Finset.powersetCard ms (Finset.univ : Finset (Fin k)),
            (uniformColDist k n c hck).prob (fun f => ∀ j ∈ S, (f j).val ⊆ T) :=
        (FinDist.prob_exists_finset_le _ _ _).trans
          (Finset.sum_le_sum fun _ _ => FinDist.prob_exists_finset_le _ _ _)
    _ ≤ ∑ _S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n)),
          ∑ _T ∈ Finset.powersetCard ms (Finset.univ : Finset (Fin k)),
            ((ms : ℝ) / (k : ℝ)) ^ (c * s) := by
        refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun T hT => ?_
        rw [uniformColDist_subset_prob, (Finset.mem_powersetCard.mp hS).2,
          (Finset.mem_powersetCard.mp hT).2, pow_mul]
        exact pow_le_pow_left₀ (by positivity) (Nat.choose_div_choose_le_pow hms_le_k hk c hck) s
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private lemma primitive3_stirling_bound {k c s ms : ℕ}
    (hc : 2 ≤ c) (hs : 2 ≤ s) (hms_pos : 1 ≤ ms) (hms_le_k : ms ≤ k)
    (hms_le_M : (ms : ℝ) ≤ (3 / 4 : ℝ) * (c : ℝ) * (s : ℝ))
    (hmk : (3 / 4 : ℝ) * (c : ℝ) * (s : ℝ) ≤ (k : ℝ)) (hcs_ge_ms : ms ≤ c * s) :
    (Nat.choose k ms : ℝ) * ((ms : ℝ) / (k : ℝ)) ^ (c * s) ≤
      (((3 / 4 : ℝ) * Real.exp 3 * (c : ℝ) * (s : ℝ) / (k : ℝ)) ^ ((c : ℝ) / 4)) ^ s := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hms_posR : (0 : ℝ) < ms := Nat.cast_pos.mpr hms_pos
  set M : ℝ := (3 / 4 : ℝ) * (c : ℝ) * (s : ℝ)
  have hM_pos : 0 < M := mul_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega)))
    (Nat.cast_pos.mpr (by omega))
  have hchoose_kms := Nat.choose_le_exp_mul_div_pow k ms
  have hch_pos : (0 : ℝ) < Nat.choose k ms := Nat.cast_pos.2 (Nat.choose_pos hms_le_k)
  have hcs_ge : (ms : ℝ) ≤ (c : ℝ) * s := by exact_mod_cast hcs_ge_ms
  real_log [M, hchoose_kms, hms_le_M, hmk]

/-- **Primitive 3 (Single-Weight Master Bound):** Works directly for both general `c` and `c = 12`
without requiring a lower bound on `u`. -/
theorem primitive3_single_weight_bound {k n c s : ℕ}
    (hc : 2 ≤ c) (hs : 2 ≤ s) (_hsn : s ≤ n)
    (hmk : (3 / 4 : ℝ) * (c : ℝ) * (s : ℝ) ≤ (k : ℝ)) :
    let hck : c ≤ k := Nat.cast_le.mp (show (c : ℝ) ≤ (k : ℝ) by
      have : (2 : ℝ) ≤ c := Nat.cast_le.mpr hc
      have : (2 : ℝ) ≤ s := Nat.cast_le.mpr hs
      nlinarith)
    (uniformColDist k n c hck).prob
        (fun f => ∃ x : Fin n → ZMod 2,
          hammingWeight x = s ∧ 2 * hammingWeight ((colSupportMatrix f).mulVec x) ≤ c * s) ≤
      ((Real.exp 1 * (n : ℝ) / (s : ℝ)) *
        (((3 / 4 : ℝ) * Real.exp 3 * (c : ℝ) * (s : ℝ) / (k : ℝ)) ^ ((c : ℝ) / 4))) ^ s := by
  intro hck
  set ms : ℕ := (3 * c * s) / 4 with hms_def
  have hms_pos : 1 ≤ ms := by
    have : 4 ≤ 3 * c * s := by nlinarith
    omega
  have hms_le_M : (ms : ℝ) ≤ (3 / 4 : ℝ) * (c : ℝ) * (s : ℝ) := by
    have h4R : (4 : ℝ) * (ms : ℝ) ≤ 3 * (c : ℝ) * (s : ℝ) := by
      exact_mod_cast (show 4 * ms ≤ 3 * c * s by omega)
    linarith
  have hms_le_k : ms ≤ k := Nat.cast_le.mp (le_trans hms_le_M hmk)
  calc _ ≤ (Nat.choose n s : ℝ) * ((Nat.choose k ms : ℝ) * ((ms : ℝ) / (k : ℝ)) ^ (c * s)) := by
        simpa only [hms_def, mul_assoc] using
          primitive3_union_bound (n := n) hck (by omega) hms_le_k
    _ ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
          (((3 / 4 : ℝ) * Real.exp 3 * (c : ℝ) * (s : ℝ) / (k : ℝ)) ^ ((c : ℝ) / 4)) ^ s :=
        mul_le_mul (Nat.choose_le_exp_mul_div_pow n s)
          (primitive3_stirling_bound hc hs hms_pos hms_le_k hms_le_M hmk
            (Nat.div_le_of_le_mul (by nlinarith)))
          (by positivity) (by positivity)
    _ = _ := (mul_pow _ _ s).symm

private lemma primitive3_bucket_per_weight {n s s_hi c k : ℕ} {u : ℝ}
    (hs2 : 2 ≤ s) (hsshi : s ≤ s_hi) (hhi_n : s_hi ≤ n) (hc : 8 ≤ c) (hu : 1 ≤ u)
    (huc : 2 * Real.exp 1 * (n : ℝ) / (s_hi : ℝ) ≤ u ^ ((c : ℝ) / 4))
    (hk_ge : 3 * Real.exp 3 * (c : ℝ) * (s_hi : ℝ) * u ≤ (k : ℝ)) (hck : c ≤ k) :
    (uniformColDist k n c hck).prob
        (fun f => ∃ x : Fin n → ZMod 2,
          hammingWeight x = s ∧ 2 * hammingWeight ((colSupportMatrix f).mulVec x) ≤ c * s) ≤
      ((1 / 2 : ℝ) * (2 : ℝ) ^ (-((c : ℝ) / 2))) ^ s := by
  have hs_le : (s : ℝ) ≤ s_hi := Nat.cast_le.mpr hsshi
  have hmk : (3 / 4 : ℝ) * (c : ℝ) * (s : ℝ) ≤ (k : ℝ) := by
    have h1 := one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 3)) hu
    have hcs : (c : ℝ) * s ≤ (c : ℝ) * s_hi := mul_le_mul_of_nonneg_left hs_le (Nat.cast_nonneg c)
    nlinarith
  refine le_trans (primitive3_single_weight_bound (by omega) hs2 (le_trans hsshi hhi_n) hmk)
    (pow_le_pow_left₀ (by positivity) ?_ s)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hshi_pos : (0 : ℝ) < s_hi := Nat.cast_pos.mpr (by omega)
  have hc_pos : (0 : ℝ) < c := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hc8 : (8 : ℝ) ≤ c := Nat.cast_le.mpr hc
  real_log [huc, hk_ge, hs_le]

/-- **Primitive 3 (Bucket Form):** For `1 ≤ s_lo ≤ s_hi ≤ n`, `8 ≤ c`, `1 ≤ u`,
`k = ⌈3 e^3 c s_hi u⌉`, and `u^{c/4} ≥ 2 e n / s_hi`, the failure probability over
`wt(x) ∈ [s_lo, s_hi]` is at most `2 * ((1/2) * 2^{-c/2})^{max 2 s_lo}`. -/
theorem primitive3_bucket_bound {n s_lo s_hi c : ℕ} {u : ℝ}
    (hs_lo : 1 ≤ s_lo) (hlo_hi : s_lo ≤ s_hi) (hhi_n : s_hi ≤ n)
    (hc : 8 ≤ c) (hu : 1 ≤ u)
    (huc : 2 * Real.exp 1 * (n : ℝ) / (s_hi : ℝ) ≤ u ^ ((c : ℝ) / 4)) :
    let k := Nat.ceil (3 * Real.exp 3 * (c : ℝ) * (s_hi : ℝ) * u)
    let hck : c ≤ k := Nat.cast_le.mp (le_trans (by
      have hshiR : (1 : ℝ) ≤ (s_hi : ℝ) := by exact_mod_cast (le_trans hs_lo hlo_hi)
      have h1' : (1 : ℝ) ≤ Real.exp 3 * (s_hi : ℝ) :=
        one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) hshiR
      have h2' : (1 : ℝ) ≤ Real.exp 3 * (s_hi : ℝ) * u := one_le_mul_of_one_le_of_one_le h1' hu
      nlinarith : (c : ℝ) ≤ 3 * Real.exp 3 * (c : ℝ) * (s_hi : ℝ) * u) (Nat.le_ceil _))
    (uniformColDist k n c hck).prob
        (fun f => ∃ x : Fin n → ZMod 2,
          s_lo ≤ hammingWeight x ∧ hammingWeight x ≤ s_hi ∧
            2 * hammingWeight ((colSupportMatrix f).mulVec x) ≤ c * hammingWeight x) ≤
      2 * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-((c : ℝ) / 2))) ^ (max 2 s_lo) := by
  intro k hck
  set m := max 2 s_lo
  set base : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-((c : ℝ) / 2))
  have hbase_le : base ≤ 1 / 2 := by
    have hpow : (2 : ℝ) ^ (-((c : ℝ) / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) c])
    dsimp only [base]
    linarith
  have hk_ge : 3 * Real.exp 3 * (c : ℝ) * (s_hi : ℝ) * u ≤ (k : ℝ) := Nat.le_ceil _
  have hno1 (f : Fin n → ColSupport k c) (x : Fin n → ZMod 2) (h1 : hammingWeight x = 1)
      (hwt : 2 * hammingWeight ((colSupportMatrix f).mulVec x) ≤ c * hammingWeight x) : False := by
    rw [h1, colSupportMatrix_weight_one f h1] at hwt
    omega
  by_cases hms : s_hi < m
  · rw [FinDist.prob_congr _ (Q := fun _ => False) fun f =>
      ⟨fun ⟨x, hlo, hhi, hwt⟩ => hno1 f x (by omega) hwt, False.elim⟩, FinDist.prob_false]
    positivity
  · have himp (f : Fin n → ColSupport k c) :
        (∃ x : Fin n → ZMod 2,
          s_lo ≤ hammingWeight x ∧ hammingWeight x ≤ s_hi ∧
            2 * hammingWeight ((colSupportMatrix f).mulVec x) ≤ c * hammingWeight x) →
        ∃ s ∈ Finset.Icc m s_hi, ∃ x : Fin n → ZMod 2,
          hammingWeight x = s ∧ 2 * hammingWeight ((colSupportMatrix f).mulVec x) ≤ c * s := by
      rintro ⟨x, hlo, hhi, hwt⟩
      by_cases h1 : hammingWeight x = 1
      · exact (hno1 f x h1 hwt).elim
      · exact ⟨hammingWeight x, Finset.mem_Icc.mpr ⟨by omega, hhi⟩, x, rfl, hwt⟩
    calc _ ≤ (uniformColDist k n c hck).prob
            (fun f => ∃ s ∈ Finset.Icc m s_hi, ∃ x : Fin n → ZMod 2,
              hammingWeight x = s ∧ 2 * hammingWeight ((colSupportMatrix f).mulVec x) ≤ c * s) :=
          FinDist.prob_mono _ himp
      _ ≤ ∑ s ∈ Finset.Icc m s_hi, base ^ s :=
          (FinDist.prob_exists_finset_le _ _ _).trans (Finset.sum_le_sum fun s hs =>
            primitive3_bucket_per_weight
              (le_trans (le_max_left 2 s_lo) (Finset.mem_Icc.mp hs).1)
              (Finset.mem_Icc.mp hs).2 hhi_n hc hu huc hk_ge hck)
      _ ≤ 2 * base ^ m := sum_Icc_pow_le_two_mul (by positivity) hbase_le (by omega)

end Cslib.Circuits.Linear.MatroidGirthLB

end
