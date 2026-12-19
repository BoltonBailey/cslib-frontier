/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PropertyTesting.Monotonicity.Basic
public import CslibFrontier.Computability.PropertyTesting.Monotonicity.NearSqrtLowerBound.Distribution
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Nat.Sqrt
import CslibFrontier.Computability.PropertyTesting.Boolean.MonotonicityAndHypergrid
import CslibFrontier.Computability.PropertyTesting.Monotonicity.LowerBound
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpLogQuadratic
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Foundations.Probability.CoordinateExpectation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Far-from-Monotone Distance Lower Bound for Multilevel Talagrand NO Instances (`arXiv:2511.04558`)

This module proves [Chen et al., Section 3.3, Lemma 10][ChenChenCuiPiresStockwell2025]: for every
level parameter `ℓ : ℕ` and every dimension `n ≥ 36` (using width `r = Nat.sqrt n` and branching
factor `N = 2 ^ r`), a random NO instance `noInstance M s b` drawn uniformly from `D_no` has
constant relative distance `relDistMonotone (noInstance M s b) ≥ noDistConst ℓ` with probability
at least `noDistConst ℓ`, where `noDistConst ℓ = 1 / (24 * 2 ^ (144 * ℓ)) > 0`.

## Proof overview

1. **Middle-band edge density (`card_middleBandEdgeLower_ge`):**
   Reusing `truncatedAntiDictator`, `one_div_six_le_relDistMonotone_truncatedAntiDictator`
   (`Monotonicity.LowerBound`), and `distMonotone_le_sum_violatedEdges`
   (`Boolean.MonotonicityAndHypergrid`), every direction `s : Fin n` has at least `2 ^ n / 6`
   lower endpoints `x` with `x s = false` whose entire `s`-edge `(x, update x s true)` lies inside
   the middle band `[n / 2 - √n, n / 2 + √n]`.
2. **Exact tree-product factorization (`prob_both_reach_leaf_ge`):**
   For any `x ≤ x*` and any leaf `u`, `multiplexerMap M x = .leaf u ∧ multiplexerMap M x* = .leaf u`
   is equivalent to independent per-edge conditions across all `e : EdgeId (2 ^ r) ℓ`. Applying
   `expect_prod_multiplexerTree` factors the joint unique-activation probability across all `2 * ℓ`
   levels.
3. **Single-level unique activation lower bound (`single_level_prob_ge`):**
   Using elementary `Real.exp` bounds (`Real.neg_sub_sq_le_log_one_sub` and
   `Real.one_add_pow_le_exp`), for `n ≥ 36` (`r ≥ 6`) each level's joint unique-activation
   probability for a middle-band `s`-edge `(x, x*)` is at least `(1 / 2 ^ 72) / 2 ^ r`.
4. **Expectation and reverse Markov (`expect_relDistMonotone_noInstance_ge`,
   `prob_far_noInstance_ge`):**
   Summing over all `(2 ^ r) ^ (2 * ℓ)` leaves cancels `(2 ^ r) ^ (2 * ℓ)`, giving
   `Pr[∃ u, Γ_M(x) = Γ_M(x*) = u] ≥ 1 / 2 ^ (144 * ℓ)`. Conditioning on `b u = true` (prob `1 / 2`)
   yields a violated `s`-edge; `card_violatedEdges_le_distMonotone` (`Monotonicity.Basic`) then
   gives `𝔼[relDistMonotone (noInstance M s b)] ≥ 2 * noDistConst ℓ`, and reverse Markov
   (`relDistMonotone ≤ 1`) gives `Pr[noDistConst ℓ ≤ relDistMonotone] ≥ noDistConst ℓ`.

## Main definitions

* `Cslib.BitString.NearSqrtMono.noDistConst`: explicit positive constant
  `1 / (24 * (2 : ℝ) ^ (144 * ℓ))` for the `D_no` distance and probability lower bounds.
* `Cslib.BitString.NearSqrtMono.middleBandEdgeLower`: lower endpoints `x` of `s`-edges lying
  entirely in `[n / 2 - r, n / 2 + r]`.

## Main results

* `Cslib.BitString.NearSqrtMono.card_middleBandEdgeLower_ge`: at least `2 ^ n / 6` edges in
  direction `s` lie inside the middle band for all `n ≥ 16`.
* `Cslib.BitString.NearSqrtMono.expect_relDistMonotone_noInstance_ge`: expected distance to
  monotone of a `D_no` sample (for any fixed secret `s`) is at least `2 * noDistConst ℓ`.
* `Cslib.BitString.NearSqrtMono.prob_far_noInstance_fixedSecret_ge`,
  `Cslib.BitString.NearSqrtMono.prob_far_noInstance_ge`: **Lemma 10** of
  [ChenChenCuiPiresStockwell2025] (`noInstance M s b` is `noDistConst ℓ`-far from monotone with
  probability at least `noDistConst ℓ` for all `n ≥ 36`).

## References

* [M. Chen, X. Chen, H. Cui, W. Pires, and J. Stockwell, *Boolean Function Monotonicity Testing
  Requires (Almost) `n ^ (1 / 2)` Queries*][ChenChenCuiPiresStockwell2025]
-/

public section

namespace Cslib.BitString.NearSqrtMono

open Finset Function
open scoped BigOperators

/-! ### Explicit distance constant and middle-band edge density -/

/-- Explicit positive constant `1 / (24 * 2 ^ (144 * ℓ))` bounding both the distance from monotone
and the probability mass of far functions in `D_no` for `(2 * ℓ)`-level Talagrand functions
([Chen et al., Section 3.3, Lemma 10][ChenChenCuiPiresStockwell2025]). -/
@[expose] noncomputable def noDistConst (ℓ : ℕ) : ℝ :=
  1 / (24 * (2 : ℝ) ^ (144 * ℓ))

/-- `noDistConst ℓ` is strictly positive for every `ℓ : ℕ`. -/
@[simp]
theorem noDistConst_pos (ℓ : ℕ) : 0 < noDistConst ℓ := by
  unfold noDistConst
  positivity

scoped grind_pattern noDistConst_pos => noDistConst ℓ

/-- Lower endpoints `x : BitString n` of edges in direction `s` whose both endpoints `x` and
`update x s true` lie inside the middle band `[n / 2 - r, n / 2 + r]`. -/
def middleBandEdgeLower (n r : ℕ) (s : Fin n) : Finset (BitString n) :=
  univ.filter fun x => x s = false ∧ n / 2 - r ≤ weight x ∧ weight x + 1 ≤ n / 2 + r

/-- Membership characterization for `middleBandEdgeLower`. -/
@[simp, scoped grind =]
theorem mem_middleBandEdgeLower {n r : ℕ} {s : Fin n} {x : BitString n} :
    x ∈ middleBandEdgeLower n r s ↔
      x s = false ∧ n / 2 - r ≤ weight x ∧ weight x + 1 ≤ n / 2 + r := by
  simp [middleBandEdgeLower]

/-- `truncatedAntiDictator n s` has no violated edges in any direction `j ≠ s`. -/
private theorem violatedEdges_truncatedAntiDictator_ne {n : ℕ} {s j : Fin n} (hjs : j ≠ s) :
    violatedEdges (truncatedAntiDictator n s) j = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨hxj, hfx, hfy⟩ := mem_violatedEdges.1 hx
  have hwy : weight (update x j true) = weight x + 1 := weight_update_true hxj
  have hx_hi : ¬ n / 2 + Nat.sqrt n < weight x := by
    intro hgt
    have hy_gt : n / 2 + Nat.sqrt n < weight (update x j true) := by omega
    simp [truncatedAntiDictator, hy_gt] at hfy
  have hx_lo : ¬ weight x < n / 2 - Nat.sqrt n := by
    intro hlt
    simp [truncatedAntiDictator, hx_hi, hlt] at hfx
  have hy_hi : ¬ n / 2 + Nat.sqrt n < weight (update x j true) := by
    intro hgt
    simp [truncatedAntiDictator, hgt] at hfy
  have hy_lo : ¬ weight (update x j true) < n / 2 - Nat.sqrt n := by omega
  simp only [truncatedAntiDictator, hx_hi, hx_lo, ↓reduceIte] at hfx
  simp only [truncatedAntiDictator, hy_hi, hy_lo, ↓reduceIte, update_of_ne hjs.symm] at hfy
  rw [hfx] at hfy
  exact Bool.noConfusion hfy

/-- The violated `s`-edges of `truncatedAntiDictator n s` are precisely `middleBandEdgeLower`. -/
private theorem violatedEdges_truncatedAntiDictator_self {n : ℕ} (s : Fin n) :
    violatedEdges (truncatedAntiDictator n s) s = middleBandEdgeLower n (Nat.sqrt n) s := by
  ext x
  simp only [mem_violatedEdges, mem_middleBandEdgeLower]
  constructor
  · rintro ⟨hxs, hfx, hfy⟩
    have hwy : weight (update x s true) = weight x + 1 := weight_update_true hxs
    have hy_hi : ¬ n / 2 + Nat.sqrt n < weight (update x s true) := by
      intro hgt
      simp [truncatedAntiDictator, hgt] at hfy
    have hx_hi : ¬ n / 2 + Nat.sqrt n < weight x := by omega
    have hx_lo : ¬ weight x < n / 2 - Nat.sqrt n := by
      intro hlt
      simp [truncatedAntiDictator, hx_hi, hlt] at hfx
    exact ⟨hxs, by omega, by omega⟩
  · rintro ⟨hxs, hlo, hhi⟩
    have hwy : weight (update x s true) = weight x + 1 := weight_update_true hxs
    refine ⟨hxs, ?_, ?_⟩
    · simp only [truncatedAntiDictator, show ¬ n / 2 + Nat.sqrt n < weight x by omega,
        show ¬ weight x < n / 2 - Nat.sqrt n by omega, ↓reduceIte, hxs, Bool.not_false]
    · simp only [truncatedAntiDictator,
        show ¬ n / 2 + Nat.sqrt n < weight (update x s true) by omega,
        show ¬ weight (update x s true) < n / 2 - Nat.sqrt n by omega, ↓reduceIte,
        update_self, Bool.not_true]

/-- For every `n ≥ 16` and direction `s : Fin n`, at least a `1 / 6` fraction of the `2 ^ n`
hypercube points are lower endpoints of `s`-edges contained in the middle band. -/
theorem card_middleBandEdgeLower_ge {n : ℕ} (hn : 16 ≤ n) (s : Fin n) :
    (1 / 6 : ℝ) ≤ (#(middleBandEdgeLower n (Nat.sqrt n) s) : ℝ) / (2 : ℝ) ^ n := by
  have hdist_le : distMonotone (truncatedAntiDictator n s) ≤
      #(middleBandEdgeLower n (Nat.sqrt n) s) := by
    calc distMonotone (truncatedAntiDictator n s)
        ≤ ∑ j : Fin n, #(violatedEdges (truncatedAntiDictator n s) j) :=
          distMonotone_le_sum_violatedEdges (truncatedAntiDictator n s)
      _ = #(violatedEdges (truncatedAntiDictator n s) s) := by
          rw [Finset.sum_eq_single s]
          · intro j _ hjs
            rw [violatedEdges_truncatedAntiDictator_ne hjs, card_empty]
          · intro hs
            exact absurd (mem_univ s) hs
      _ = #(middleBandEdgeLower n (Nat.sqrt n) s) := by
          rw [violatedEdges_truncatedAntiDictator_self]
  have hrel := one_div_six_le_relDistMonotone_truncatedAntiDictator hn s
  rw [relDistMonotone_eq, Fintype.card_fin] at hrel
  refine hrel.trans ?_
  exact div_le_div_of_nonneg_right (by exact_mod_cast hdist_le) (by positivity)

/-! ### Elementary exponential inequalities -/

private theorem exp_neg_two_mul_le_pow_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) (k : ℕ) :
    Real.exp (-(2 * (k : ℝ) * t)) ≤ (1 - t) ^ k := by
  have hbase : Real.exp (-(2 * t)) ≤ 1 - t :=
    (Real.exp_le_exp.2 (by nlinarith [Real.neg_sub_sq_le_log_one_sub ht1])).trans_eq
      (Real.exp_log (by linarith))
  have h := pow_le_pow_left₀ (Real.exp_pos _).le hbase k
  rw [← Real.exp_natCast_mul] at h
  convert h using 2
  ring

private theorem exp_three_lt_twenty_one : Real.exp 3 < 21 := by
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  rw [h3]
  have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  calc (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 := pow_lt_pow_left₀ he hpos (by decide)
    _ < 21 := by norm_num

private theorem inv_two_pow_72_le_exp_neg_48 : (1 : ℝ) / (2 : ℝ) ^ 72 ≤ Real.exp (-48) := by
  have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he2 : (Real.exp 1) ^ 2 < 8 := by nlinarith [Real.exp_pos 1]
  have h48 : Real.exp 48 = ((Real.exp 1) ^ 2) ^ 24 := by
    rw [← pow_mul, ← Real.exp_natCast_mul]
    norm_num
  have hlt : Real.exp 48 < (2 : ℝ) ^ 72 := by
    rw [h48]
    calc ((Real.exp 1) ^ 2) ^ 24 < (8 : ℝ) ^ 24 :=
          pow_lt_pow_left₀ he2 (by positivity) (by decide)
      _ = (2 : ℝ) ^ 72 := by norm_num
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos 48) hlt.le

/-! ### Single-edge and single-level unique activation probabilities -/

private theorem expect_indicator_forall_eq {n r : ℕ} (b : Bool) (x : BitString n) :
    (𝔼 v : Fin r → Fin n, if ∀ m : Fin r, x (v m) = b then (1 : ℝ) else 0) =
      ((#{i : Fin n | x i = b} : ℝ) / (n : ℝ)) ^ r := by
  have hprod : ∀ v : Fin r → Fin n,
      (if ∀ m : Fin r, x (v m) = b then (1 : ℝ) else 0) =
        ∏ m : Fin r, if x (v m) = b then (1 : ℝ) else 0 :=
    fun _ => by convert (Fintype.prod_boole (M₀ := ℝ)).symm
  rw [Finset.expect_congr rfl fun v _ => hprod v,
    ← Fintype.prod_expect (fun (_ : Fin r) (a : Fin n) => if x a = b then (1 : ℝ) else 0),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp [Fintype.expect_eq_sum_div_card, Finset.sum_boole]

private theorem div_pow_eq_two_mul_div_pow (c n : ℝ) (r : ℕ) :
    (c / n) ^ r = (2 * c / n) ^ r / (2 : ℝ) ^ r := by
  rw [← div_pow]
  congr 1
  field_simp

private theorem sqrt_pos_bounds {n : ℕ} (hn : 36 ≤ n) :
    6 ≤ Nat.sqrt n ∧ (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) ∧
      (0 : ℝ) < (n : ℝ) ∧ (0 : ℝ) < (Nat.sqrt n : ℝ) ∧ (0 : ℝ) < (2 : ℝ) ^ Nat.sqrt n := by
  have hr6 : 6 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  have hr_sq : Nat.sqrt n ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  exact ⟨hr6, by exact_mod_cast hr_sq, by positivity, by positivity, by positivity⟩

private theorem lower_factor_ge_exp_neg_six {n c_lo : ℕ} (hn : 36 ≤ n)
    (hlo : n / 2 - Nat.sqrt n ≤ c_lo) :
    Real.exp (-6) / (2 : ℝ) ^ Nat.sqrt n ≤ ((c_lo : ℝ) / (n : ℝ)) ^ Nat.sqrt n := by
  set r := Nat.sqrt n
  obtain ⟨hr6, hr2_r, hn_pos, hr_pos, h2r_pos⟩ := sqrt_pos_bounds hn
  rw [div_pow_eq_two_mul_div_pow]
  refine div_le_div_of_nonneg_right ?_ h2r_pos.le
  by_cases hge : (n : ℝ) ≤ 2 * (c_lo : ℝ)
  · exact (Real.exp_le_one_iff.2 (by norm_num)).trans (one_le_pow₀ ((one_le_div hn_pos).2 hge))
  · push Not at hge
    set t : ℝ := 1 - 2 * (c_lo : ℝ) / (n : ℝ)
    have ht0 : 0 ≤ t := sub_nonneg.2 ((div_le_one hn_pos).2 hge.le)
    have hcast : (n : ℝ) ≤ 2 * (c_lo : ℝ) + 2 * (r : ℝ) + 1 := by
      exact_mod_cast (by omega : n ≤ 2 * c_lo + 2 * r + 1)
    have hr6r : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr6
    have ht_le : t ≤ 3 / (r : ℝ) := by
      have hsub : t = ((n : ℝ) - 2 * (c_lo : ℝ)) / (n : ℝ) := by dsimp only [t]; field_simp
      rw [hsub, div_le_div_iff₀ hn_pos hr_pos]
      nlinarith
    have ht_half : t ≤ 1 / 2 := ht_le.trans (by rw [div_le_div_iff₀ hr_pos (by norm_num)]; linarith)
    have hrt : (r : ℝ) * t ≤ 3 := (le_div_iff₀' hr_pos).1 ht_le
    rw [show 2 * (c_lo : ℝ) / (n : ℝ) = 1 - t by dsimp only [t]; ring]
    exact (Real.exp_le_exp.2 (by linarith)).trans (exp_neg_two_mul_le_pow_one_sub ht0 ht_half r)

private theorem upper_factor_ge_exp_neg_42 {n c_hi : ℕ} (hn : 36 ≤ n)
    (hhi : c_hi ≤ n / 2 + Nat.sqrt n + 1) :
    Real.exp (-42) ≤ (1 - ((c_hi : ℝ) / (n : ℝ)) ^ Nat.sqrt n) ^ (2 ^ Nat.sqrt n - 1) := by
  set r := Nat.sqrt n
  obtain ⟨hr6, hr2_r, hn_pos, hr_pos, h2r_pos⟩ := sqrt_pos_bounds hn
  have hr6r : (6 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr6
  have hhi_le : ((c_hi : ℝ) / (n : ℝ)) ^ r ≤ Real.exp 3 / (2 : ℝ) ^ r := by
    rw [div_pow_eq_two_mul_div_pow]
    refine div_le_div_of_nonneg_right ?_ h2r_pos.le
    have hcast : 2 * (c_hi : ℝ) ≤ (n : ℝ) + 2 * (r : ℝ) + 2 := by
      exact_mod_cast (by omega : 2 * c_hi ≤ n + 2 * r + 2)
    have hfrac : 2 * (c_hi : ℝ) / (n : ℝ) ≤ 1 + 3 / (r : ℝ) := by
      rw [div_le_iff₀ hn_pos]
      have : 3 * (r : ℝ) ≤ 3 * (n : ℝ) / (r : ℝ) := by rw [le_div_iff₀ hr_pos]; nlinarith
      linarith [show (1 + 3 / (r : ℝ)) * (n : ℝ) = (n : ℝ) + 3 * (n : ℝ) / (r : ℝ) by ring]
    have hexp := Real.one_add_pow_le_exp (x := 3 / (r : ℝ)) (by positivity) r
    exact (pow_le_pow_left₀ (by positivity) hfrac r).trans
      (by rwa [show (r : ℝ) * (3 / (r : ℝ)) = 3 by field_simp] at hexp)
  set p : ℝ := ((c_hi : ℝ) / (n : ℝ)) ^ r
  have h2r64 : (64 : ℝ) ≤ (2 : ℝ) ^ r := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hr6
  have hp_half : p ≤ 1 / 2 := by
    have : Real.exp 3 / (2 : ℝ) ^ r ≤ 21 / 64 := by
      rw [div_le_div_iff₀ h2r_pos (by norm_num)]
      nlinarith [exp_three_lt_twenty_one]
    linarith
  have hsub : ((2 ^ r - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast Nat.sub_le (2 ^ r) 1
  have hmul : ((2 ^ r - 1 : ℕ) : ℝ) * p ≤ Real.exp 3 :=
    (mul_le_mul hsub hhi_le (by positivity) h2r_pos.le).trans_eq (by field_simp)
  exact (Real.exp_le_exp.2 (by linarith [exp_three_lt_twenty_one])).trans
    (exp_neg_two_mul_le_pow_one_sub (by positivity) hp_half (2 ^ r - 1))

/-- Unified single-level unique activation bound for middle-band counts `c_lo, c_hi`. -/
private theorem single_level_prob_ge {n c_lo c_hi : ℕ} (hn : 36 ≤ n)
    (hlo : n / 2 - Nat.sqrt n ≤ c_lo) (hhi : c_hi ≤ n / 2 + Nat.sqrt n + 1) :
    let r := Nat.sqrt n
    (1 / (2 : ℝ) ^ 72) / (2 : ℝ) ^ r ≤
      ((c_lo : ℝ) / (n : ℝ)) ^ r * (1 - ((c_hi : ℝ) / (n : ℝ)) ^ r) ^ (2 ^ r - 1) := by
  dsimp only
  set r := Nat.sqrt n
  have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
  calc (1 / (2 : ℝ) ^ 72) / (2 : ℝ) ^ r
      ≤ Real.exp (-48) / (2 : ℝ) ^ r :=
        div_le_div_of_nonneg_right inv_two_pow_72_le_exp_neg_48 h2r_pos.le
    _ = (Real.exp (-6) / (2 : ℝ) ^ r) * Real.exp (-42) := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]
        norm_num
    _ ≤ ((c_lo : ℝ) / (n : ℝ)) ^ r * (1 - ((c_hi : ℝ) / (n : ℝ)) ^ r) ^ (2 ^ r - 1) :=
        mul_le_mul (lower_factor_ge_exp_neg_six hn hlo) (upper_factor_ge_exp_neg_42 hn hhi)
          (Real.exp_pos _).le (by positivity)

/-! ### Full-tree product factorization for a fixed leaf -/

/-- Per-edge constraint characterizing `multiplexerMap M x = .leaf u ∧ multiplexerMap M y = .leaf u`
for a comparable pair `x ≤ y`. -/
private def leafEdgeCond {n r ℓ : ℕ} (u : LeafId (2 ^ r) ℓ) (x y : BitString n)
    (e : EdgeId (2 ^ r) ℓ) (v : Fin r → Fin n) : Prop :=
  if e.2 = nodePrefix u (e.1.val + 1) e.1.isLt then
    ∀ m : Fin r, (if targetBit e.1.val then x else y) (v m) = targetBit e.1.val
  else if Fin.init e.2 = nodePrefix u e.1.val e.1.isLt.le then
    ¬ ∀ m : Fin r, (if targetBit e.1.val then y else x) (v m) = targetBit e.1.val
  else True

private instance instDecidableLeafEdgeCond {n r ℓ : ℕ} (u : LeafId (2 ^ r) ℓ) (x y : BitString n)
    (e : EdgeId (2 ^ r) ℓ) (v : Fin r → Fin n) : Decidable (leafEdgeCond u x y e v) := by
  unfold leafEdgeCond
  infer_instance

private theorem snoc_nodePrefix_ne_of_ne {N ℓ : ℕ} (u : LeafId N ℓ) (j : Fin (2 * ℓ)) {a : Fin N}
    (hne : a ≠ u j) :
    Fin.snoc (nodePrefix u j.val j.isLt.le) a ≠ nodePrefix u (j.val + 1) j.isLt := by
  intro heq
  have hl := congrFun heq (Fin.last j.val)
  simp only [Fin.snoc_last, nodePrefix_apply] at hl
  exact hne hl

private theorem edgeActivated_and_iff {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    (e : EdgeId (2 ^ r) ℓ) {x y : BitString n} (hxy : x ≤ y) :
    (edgeActivated M e x ∧ edgeActivated M e y) ↔
      edgeActivated M e (if targetBit e.1.val then x else y) := by
  cases htb : targetBit e.1.val with
  | true => simpa using edgeActivated_mono_of_targetBit_true M htb hxy
  | false => simpa using edgeActivated_anti_of_targetBit_false M htb hxy

private theorem not_edgeActivated_and_iff {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    (e : EdgeId (2 ^ r) ℓ) {x y : BitString n} (hxy : x ≤ y) :
    (¬ edgeActivated M e x ∧ ¬ edgeActivated M e y) ↔
      ¬ edgeActivated M e (if targetBit e.1.val then y else x) := by
  cases htb : targetBit e.1.val with
  | true => simpa using fun hny hx => hny (edgeActivated_mono_of_targetBit_true M htb hxy hx)
  | false => simpa using fun hnx hy => hnx (edgeActivated_anti_of_targetBit_false M htb hxy hy)

private theorem both_reach_leaf_iff_forall_leafEdgeCond {n r ℓ : ℕ} (M : MultiplexerTree n r ℓ)
    (u : LeafId (2 ^ r) ℓ) {x y : BitString n} (hxy : x ≤ y) :
    (multiplexerMap M x = .leaf u ∧ multiplexerMap M y = .leaf u) ↔
      ∀ e : EdgeId (2 ^ r) ℓ, leafEdgeCond u x y e (M.label e) := by
  rw [multiplexerMap_eq_leaf_iff, multiplexerMap_eq_leaf_iff, ← forall_and]
  have hlevel : ∀ j : Fin (2 * ℓ),
      (activatedChildren M j (nodePrefix u j.val j.isLt.le) x = {u j} ∧
        activatedChildren M j (nodePrefix u j.val j.isLt.le) y = {u j}) ↔
        ∀ a : Fin (2 ^ r),
          leafEdgeCond u x y ⟨j, Fin.snoc (nodePrefix u j.val j.isLt.le) a⟩
            (M.label ⟨j, Fin.snoc (nodePrefix u j.val j.isLt.le) a⟩) := fun j => by
    simp only [Finset.ext_iff, mem_activatedChildren, mem_singleton, ← forall_and]
    refine forall_congr' fun a => ?_
    by_cases ha : a = u j
    · subst ha
      simp only [snoc_nodePrefix u j.val j.isLt, leafEdgeCond, ↓reduceIte, iff_true]
      exact edgeActivated_and_iff M _ hxy
    · have hv1 := snoc_nodePrefix_ne_of_ne u j ha
      have hv2 : Fin.init (Fin.snoc (α := fun _ => Fin (2 ^ r))
          (nodePrefix u j.val j.isLt.le) a) = nodePrefix u j.val j.isLt.le :=
        funext fun _ => by simp [Fin.init]
      simp only [ha, iff_false, leafEdgeCond, hv1, hv2, ↓reduceIte]
      exact not_edgeActivated_and_iff M _ hxy
  simp_rw [hlevel]
  constructor
  · rintro hall ⟨j, v⟩
    by_cases hv2 : Fin.init v = nodePrefix u j.val j.isLt.le
    · have hsnoc : Fin.snoc (nodePrefix u j.val j.isLt.le) (v (Fin.last j.val)) = v := by
        rw [← hv2, Fin.snoc_init_self]
      simpa only [hsnoc] using hall j (v (Fin.last j.val))
    · have hv1 : v ≠ nodePrefix u (j.val + 1) j.isLt :=
        fun h => hv2 (by rw [h]; funext i; rfl)
      simp [leafEdgeCond, hv1, hv2]
  · exact fun hall j a => hall ⟨j, Fin.snoc (nodePrefix u j.val j.isLt.le) a⟩

/-- Level-`j` product factor in `expect_prod_multiplexerTree` for `leafEdgeCond`. -/
private theorem prod_level_leafEdgeCond_ge {n ℓ : ℕ} (hn : 36 ≤ n) (s : Fin n)
    {x : BitString n} (hx : x ∈ middleBandEdgeLower n (Nat.sqrt n) s)
    (u : LeafId (2 ^ Nat.sqrt n) ℓ) (j : Fin (2 * ℓ)) :
    let r := Nat.sqrt n
    let y := update x s true
    (1 / (2 : ℝ) ^ 72) / (2 : ℝ) ^ r ≤
      ∏ v : NodeId (2 ^ r) (j.val + 1),
        𝔼 w : Fin r → Fin n, if leafEdgeCond u x y ⟨j, v⟩ w then (1 : ℝ) else 0 := by
  dsimp only
  let r := Nat.sqrt n
  let y := update x s true
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨hxs, hlo, hhi⟩ := mem_middleBandEdgeLower.1 hx
  have hwy : weight y = weight x + 1 := weight_update_true hxs
  rw [← Fintype.prod_equiv (Fin.snocEquiv (fun _ : Fin (j.val + 1) => Fin (2 ^ r)))
      (fun p =>
        𝔼 w : Fin r → Fin n, if leafEdgeCond u x y ⟨j, Fin.snoc p.2 p.1⟩ w then (1 : ℝ) else 0)
      (fun v => 𝔼 w : Fin r → Fin n, if leafEdgeCond u x y ⟨j, v⟩ w then (1 : ℝ) else 0)
      (fun _ => rfl),
    Fintype.prod_prod_type, Finset.prod_comm,
    Finset.prod_eq_single (nodePrefix u j.val j.isLt.le)]
  · rw [← Finset.mul_prod_erase univ _ (mem_univ (u j))]
    have hmain :
        (𝔼 w : Fin r → Fin n,
          if leafEdgeCond u x y ⟨j, Fin.snoc (nodePrefix u j.val j.isLt.le) (u j)⟩ w then (1 : ℝ)
          else 0) =
        ((#{i : Fin n | (if targetBit j.val then x else y) i = targetBit j.val} : ℝ) / n) ^ r := by
      simp only [leafEdgeCond, snoc_nodePrefix u j.val j.isLt, ↓reduceIte]
      exact expect_indicator_forall_eq (targetBit j.val) (if targetBit j.val then x else y)
    have hother : ∀ a ∈ univ.erase (u j),
        (𝔼 w : Fin r → Fin n,
          if leafEdgeCond u x y ⟨j, Fin.snoc (nodePrefix u j.val j.isLt.le) a⟩ w then (1 : ℝ)
          else 0) =
        1 - ((#{i : Fin n | (if targetBit j.val then y else x) i = targetBit j.val} : ℝ) / n) ^
          r := fun a ha => by
      simp only [leafEdgeCond, snoc_nodePrefix_ne_of_ne u j (mem_erase.1 ha).1,
        Fin.init_snoc, ↓reduceIte]
      rw [Finset.expect_congr rfl fun w _ =>
          show (if ¬ ∀ m : Fin r, (if targetBit j.val then y else x) (w m) = targetBit j.val
              then (1 : ℝ) else 0) =
            1 - if ∀ m : Fin r, (if targetBit j.val then y else x) (w m) = targetBit j.val
              then (1 : ℝ) else 0 by split_ifs <;> norm_num,
        Finset.expect_sub_distrib, Fintype.expect_const, expect_indicator_forall_eq]
    rw [hmain, Finset.prod_congr rfl hother, Finset.prod_const, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    cases htb : targetBit j.val
    · simp only [Bool.false_eq_true, ↓reduceIte,
        card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin]
      exact single_level_prob_ge hn (by omega) (by omega)
    · simp only [↓reduceIte]
      change (1 / (2 : ℝ) ^ 72) / (2 : ℝ) ^ r ≤
        ((weight x : ℝ) / n) ^ r * (1 - ((weight y : ℝ) / n) ^ r) ^ (2 ^ r - 1)
      exact single_level_prob_ge hn (by omega) (by omega)
  · intro p _ hp
    refine Finset.prod_eq_one fun a _ => ?_
    have hv1 : Fin.snoc (α := fun _ => Fin (2 ^ r)) p a ≠ nodePrefix u (j.val + 1) j.isLt :=
      fun heq => hp (funext fun i => by simpa [Fin.snoc_castSucc] using congrFun heq i.castSucc)
    simp [leafEdgeCond, hv1, hp]
  · exact fun hmem => absurd (mem_univ _) hmem

/-- For any middle-band `s`-edge `(x, update x s true)` and any fixed leaf `u`, the probability
over `M ~ MultiplexerTree n (Nat.sqrt n) ℓ` that both endpoints reach leaf `u` is at least
`((1 / 2 ^ 72) / 2 ^ (Nat.sqrt n)) ^ (2 * ℓ)`. -/
theorem prob_both_reach_leaf_ge {n ℓ : ℕ} (hn : 36 ≤ n) (s : Fin n)
    {x : BitString n} (hx : x ∈ middleBandEdgeLower n (Nat.sqrt n) s)
    (u : LeafId (2 ^ Nat.sqrt n) ℓ) :
    let r := Nat.sqrt n
    ((1 / (2 : ℝ) ^ 72) / (2 : ℝ) ^ r) ^ (2 * ℓ) ≤
      𝔼 M : MultiplexerTree n r ℓ,
        if multiplexerMap M x = .leaf u ∧ multiplexerMap M (update x s true) = .leaf u
        then (1 : ℝ) else 0 := by
  dsimp only
  let r := Nat.sqrt n
  let y := update x s true
  have hxy : x ≤ y := fun i => by
    rcases eq_or_ne i s with rfl | hi
    · simp [y]
    · simp [y, hi]
  rw [Finset.expect_congr rfl fun M _ =>
      (if_congr (both_reach_leaf_iff_forall_leafEdgeCond M u hxy) rfl rfl).trans
        (Fintype.prod_boole (M₀ := ℝ)).symm,
    expect_prod_multiplexerTree (f := fun e v => if leafEdgeCond u x y e v then (1 : ℝ) else 0),
    Fintype.prod_sigma]
  calc ((1 / (2 : ℝ) ^ 72) / (2 : ℝ) ^ r) ^ (2 * ℓ)
      = ∏ _j : Fin (2 * ℓ), ((1 / (2 : ℝ) ^ 72) / (2 : ℝ) ^ r) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ ∏ j : Fin (2 * ℓ), ∏ v : NodeId (2 ^ r) (j.val + 1),
          𝔼 w : Fin r → Fin n, if leafEdgeCond u x y ⟨j, v⟩ w then (1 : ℝ) else 0 := by
        gcongr with j _
        exact prod_level_leafEdgeCond_ge hn s hx u j

/-! ### Expected distance and constant-probability farness of `D_no` (Lemma 10) -/

/-- For a fixed middle-band `s`-edge `(x, update x s true)`, the probability over `M` and `b`
that `(x, update x s true)` is a violated `s`-edge of `noInstance M s b` is at least
`(1 / 2) / 2 ^ (144 * ℓ)`. -/
private theorem prob_violatedEdge_noInstance_ge {n ℓ : ℕ} (hn : 36 ≤ n) (s : Fin n)
    {x : BitString n} (hx : x ∈ middleBandEdgeLower n (Nat.sqrt n) s) :
    let r := Nat.sqrt n
    (1 / 2 : ℝ) / (2 : ℝ) ^ (144 * ℓ) ≤
      𝔼 M : MultiplexerTree n r ℓ, 𝔼 b : LeafBits (2 ^ r) ℓ,
        if x ∈ violatedEdges (noInstance M s b) s then (1 : ℝ) else 0 := by
  dsimp only
  let r := Nat.sqrt n
  let y := update x s true
  obtain ⟨hxs, hlo, hhi⟩ := mem_middleBandEdgeLower.1 hx
  have hwy : weight y = weight x + 1 := weight_update_true hxs
  have hxm : inMiddleBand n r x := ⟨hlo, by omega⟩
  have hym : inMiddleBand n r y := ⟨by omega, by omega⟩
  have hleaf_b : ∀ (M : MultiplexerTree n r ℓ) (u : LeafId (2 ^ r) ℓ),
      multiplexerMap M x = .leaf u → multiplexerMap M y = .leaf u →
        (𝔼 b : LeafBits (2 ^ r) ℓ,
          if x ∈ violatedEdges (noInstance M s b) s then (1 : ℝ) else 0) = 1 / 2 :=
      fun M u hmx hmy => by
    have heq : ∀ b : LeafBits (2 ^ r) ℓ,
        (x ∈ violatedEdges (noInstance M s b) s) ↔ b u = true := fun b => by
      simp only [mem_violatedEdges, hxs, true_and, noInstance,
        multilevelTalagrand_of_inMiddleBand M _ hxm,
        multilevelTalagrand_of_inMiddleBand M _ hym, hmx, hmy, noLeafFn_apply, y, update_self]
      cases b u <;> simp
    rw [Finset.expect_congr rfl fun b _ => if_congr (heq b) rfl rfl,
      Finset.expect_pi_eval u (fun c : Bool => if c = true then (1 : ℝ) else 0),
      Fintype.expect_bool]
    norm_num
  have hM_bound : ∀ M : MultiplexerTree n r ℓ,
      (1 / 2 : ℝ) * (∑ u : LeafId (2 ^ r) ℓ,
        if multiplexerMap M x = .leaf u ∧ multiplexerMap M y = .leaf u then (1 : ℝ) else 0) ≤
        𝔼 b : LeafBits (2 ^ r) ℓ,
          if x ∈ violatedEdges (noInstance M s b) s then (1 : ℝ) else 0 := fun M => by
    by_cases hreach : ∃ u₀, multiplexerMap M x = .leaf u₀ ∧ multiplexerMap M y = .leaf u₀
    · obtain ⟨u₀, hgx, hgy⟩ := hreach
      rw [Finset.sum_eq_single u₀ (fun u _ hne => by simp [hgx, hne.symm])
        (fun h => absurd (mem_univ _) h)]
      simp [hgx, hgy, hleaf_b M u₀ hgx hgy]
    · push Not at hreach
      rw [Finset.sum_eq_zero fun u _ => ite_eq_right (fun h => hreach u h.1 h.2), mul_zero]
      exact Finset.expect_nonneg fun _ _ => by split_ifs <;> norm_num
  calc (1 / 2 : ℝ) / (2 : ℝ) ^ (144 * ℓ)
      = (1 / 2 : ℝ) * ∑ _u : LeafId (2 ^ r) ℓ, ((1 / (2 : ℝ) ^ 72) / (2 : ℝ) ^ r) ^ (2 * ℓ) := by
        rw [Finset.sum_const, card_univ, nsmul_eq_mul,
          show (Fintype.card (LeafId (2 ^ r) ℓ) : ℝ) = ((2 : ℝ) ^ r) ^ (2 * ℓ) by
            simp [Fintype.card_fin],
          show (2 : ℝ) ^ (144 * ℓ) = ((2 : ℝ) ^ 72) ^ (2 * ℓ) by rw [← pow_mul]; congr 1; omega,
          div_pow, div_pow, one_pow]
        field_simp
    _ ≤ (1 / 2 : ℝ) * ∑ u : LeafId (2 ^ r) ℓ, 𝔼 M : MultiplexerTree n r ℓ,
          if multiplexerMap M x = .leaf u ∧ multiplexerMap M y = .leaf u then (1 : ℝ) else 0 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun u _ => prob_both_reach_leaf_ge hn s hx u) (by norm_num)
    _ = 𝔼 M : MultiplexerTree n r ℓ, (1 / 2 : ℝ) * ∑ u : LeafId (2 ^ r) ℓ,
          if multiplexerMap M x = .leaf u ∧ multiplexerMap M y = .leaf u then (1 : ℝ) else 0 := by
        rw [← Finset.expect_sum_comm, ← Finset.mul_expect]
    _ ≤ 𝔼 M : MultiplexerTree n r ℓ, 𝔼 b : LeafBits (2 ^ r) ℓ,
          if x ∈ violatedEdges (noInstance M s b) s then (1 : ℝ) else 0 :=
        Finset.expect_le_expect fun M _ => hM_bound M

/-- For every `n ≥ 36`, `ℓ : ℕ`, and fixed secret coordinate `s : Fin n`, the expected relative
distance from monotone of `noInstance M s b` is at least `2 * noDistConst ℓ`. -/
theorem expect_relDistMonotone_noInstance_ge {n ℓ : ℕ} (hn : 36 ≤ n) (s : Fin n) :
    let r := Nat.sqrt n
    2 * noDistConst ℓ ≤
      𝔼 M : MultiplexerTree n r ℓ, 𝔼 b : LeafBits (2 ^ r) ℓ,
        relDistMonotone (noInstance M s b) := by
  dsimp only
  set r := Nat.sqrt n
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpoint : ∀ (M : MultiplexerTree n r ℓ) (b : LeafBits (2 ^ r) ℓ),
      (∑ x ∈ middleBandEdgeLower n r s,
          if x ∈ violatedEdges (noInstance M s b) s then (1 : ℝ) else 0) / (2 : ℝ) ^ n ≤
        relDistMonotone (noInstance M s b) := fun M b => by
    rw [relDistMonotone_eq, Fintype.card_fin, Finset.sum_boole]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.2 ((Finset.card_le_card fun x hx => (mem_filter.1 hx).2).trans
        (card_violatedEdges_le_distMonotone (noInstance M s b) s))) h2n_pos.le
  calc 2 * noDistConst ℓ
      = (1 / 6 : ℝ) * ((1 / 2 : ℝ) / (2 : ℝ) ^ (144 * ℓ)) := by unfold noDistConst; ring
    _ ≤ ((#(middleBandEdgeLower n r s) : ℝ) / (2 : ℝ) ^ n) *
          ((1 / 2 : ℝ) / (2 : ℝ) ^ (144 * ℓ)) :=
        mul_le_mul_of_nonneg_right (card_middleBandEdgeLower_ge (by omega : 16 ≤ n) s)
          (by positivity)
    _ = (∑ _x ∈ middleBandEdgeLower n r s, (1 / 2 : ℝ) / (2 : ℝ) ^ (144 * ℓ)) / (2 : ℝ) ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul, div_mul_eq_mul_div]
    _ ≤ (∑ x ∈ middleBandEdgeLower n r s,
          𝔼 M : MultiplexerTree n r ℓ, 𝔼 b : LeafBits (2 ^ r) ℓ,
            if x ∈ violatedEdges (noInstance M s b) s then (1 : ℝ) else 0) / (2 : ℝ) ^ n :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun x hx => prob_violatedEdge_noInstance_ge hn s hx) h2n_pos.le
    _ = 𝔼 M : MultiplexerTree n r ℓ, 𝔼 b : LeafBits (2 ^ r) ℓ,
          (∑ x ∈ middleBandEdgeLower n r s,
            if x ∈ violatedEdges (noInstance M s b) s then (1 : ℝ) else 0) / (2 : ℝ) ^ n := by
        rw [← Finset.expect_sum_comm]
        simp_rw [← Finset.expect_sum_comm, ← Finset.expect_div]
    _ ≤ 𝔼 M : MultiplexerTree n r ℓ, 𝔼 b : LeafBits (2 ^ r) ℓ,
          relDistMonotone (noInstance M s b) :=
        Finset.expect_le_expect fun M _ => Finset.expect_le_expect fun b _ => hpoint M b

/-- For every `n ≥ 36`, `ℓ : ℕ`, and fixed secret coordinate `s : Fin n`, a random NO instance
`noInstance M s b` is `noDistConst ℓ`-far from monotone with probability at least
`noDistConst ℓ`. -/
theorem prob_far_noInstance_fixedSecret_ge {n ℓ : ℕ} (hn : 36 ≤ n) (s : Fin n) :
    let r := Nat.sqrt n
    noDistConst ℓ ≤
      𝔼 M : MultiplexerTree n r ℓ, 𝔼 b : LeafBits (2 ^ r) ℓ,
        if noDistConst ℓ ≤ relDistMonotone (noInstance M s b) then (1 : ℝ) else 0 := by
  dsimp only
  set r := Nat.sqrt n
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hpoint : ∀ (M : MultiplexerTree n r ℓ) (b : LeafBits (2 ^ r) ℓ),
      relDistMonotone (noInstance M s b) ≤
        noDistConst ℓ +
          if noDistConst ℓ ≤ relDistMonotone (noInstance M s b) then (1 : ℝ) else 0 := fun M b => by
    by_cases h : noDistConst ℓ ≤ relDistMonotone (noInstance M s b)
    · rw [ite_eq_left h]
      linarith [relDistMonotone_le_one (noInstance M s b), noDistConst_pos ℓ]
    · rw [ite_eq_right h, add_zero]
      linarith
  have hexp := expect_relDistMonotone_noInstance_ge (ℓ := ℓ) hn s
  have hup :
      (𝔼 M : MultiplexerTree n r ℓ, 𝔼 b : LeafBits (2 ^ r) ℓ,
          relDistMonotone (noInstance M s b)) ≤
        noDistConst ℓ +
          𝔼 M : MultiplexerTree n r ℓ, 𝔼 b : LeafBits (2 ^ r) ℓ,
            if noDistConst ℓ ≤ relDistMonotone (noInstance M s b) then (1 : ℝ) else 0 := by
    calc _ ≤ 𝔼 M : MultiplexerTree n r ℓ, 𝔼 b : LeafBits (2 ^ r) ℓ,
              (noDistConst ℓ +
                if noDistConst ℓ ≤ relDistMonotone (noInstance M s b) then (1 : ℝ) else 0) :=
            Finset.expect_le_expect fun M _ => Finset.expect_le_expect fun b _ => hpoint M b
      _ = noDistConst ℓ +
            𝔼 M : MultiplexerTree n r ℓ, 𝔼 b : LeafBits (2 ^ r) ℓ,
              if noDistConst ℓ ≤ relDistMonotone (noInstance M s b) then (1 : ℝ) else 0 := by
            simp_rw [Finset.expect_add_distrib, Fintype.expect_const]
  linarith

/-- **NO-distribution constant distance from monotone**
([Chen et al., Section 3.3, Lemma 10][ChenChenCuiPiresStockwell2025]): for every `n ≥ 36` and
`ℓ : ℕ`, a function `noInstance M s b` drawn uniformly from `D_no` satisfies
`noDistConst ℓ ≤ relDistMonotone (noInstance M s b)` with probability at least `noDistConst ℓ`. -/
theorem prob_far_noInstance_ge {n ℓ : ℕ} (hn : 36 ≤ n) :
    let r := Nat.sqrt n
    noDistConst ℓ ≤
      𝔼 M : MultiplexerTree n r ℓ, 𝔼 s : Fin n, 𝔼 b : LeafBits (2 ^ r) ℓ,
        if noDistConst ℓ ≤ relDistMonotone (noInstance M s b) then (1 : ℝ) else 0 := by
  dsimp only
  set r := Nat.sqrt n
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [Finset.expect_comm]
  exact Finset.le_expect univ_nonempty fun s _ => prob_far_noInstance_fixedSecret_ge hn s

/-! ### Concrete sanity check -/

private example : noDistConst 0 = 1 / 24 := by
  unfold noDistConst
  norm_num

end Cslib.BitString.NearSqrtMono
