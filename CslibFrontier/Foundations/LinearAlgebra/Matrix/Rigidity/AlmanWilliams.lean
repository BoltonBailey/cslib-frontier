/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.WalshRigidity
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Asymptotic non-rigidity of Sylvester–Hadamard matrices (Alman–Williams)

This module completes the asymptotic estimates for the rank cutoff and off-band binomial tails of
`WalshRigidity.lean`, proving qualitative non-rigidity of Sylvester–Hadamard matrices following
[Alman and Williams][AlmanWilliams2017] over **every** field `K` (of arbitrary characteristic,
including `ZMod 2`, `ZMod p`, `ℚ`, `ℝ`, and `ℂ`).

**Scope note on the rank-drop exponent:** the explicit exponent
`Cslib.ForMathlib.Matrix.almanWilliamsRankDrop ε` proved here scales as `Θ(ε⁴)` as `ε → 0⁺` (from
`η = Θ(ε²)` and `δ = η / 4`, giving `δ² / log 2`), which is quantitatively weaker than the
`Θ(ε² / log (1 / ε))` exponent in [AlmanWilliams2017], while remaining strictly positive for every
`ε > 0` and sufficient to refute Valiant's `(δ N, N ^ (1 + ε))`-rigidity criterion [Valiant1977]
[Lokam2009].

* For every `ε > 0`, `Cslib.ForMathlib.Matrix.almanWilliamsRankDrop ε ∈ (0, 1)` (scaling as
  `Θ(ε⁴)`) satisfies: for all sufficiently large `n`, there is a matrix
  `B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) K` of rank at most
  `(2 : ℝ) ^ ((1 - almanWilliamsRankDrop ε) * n)` differing from `Matrix.sylvesterHadamard K n` in
  at most `(2 : ℝ) ^ (ε * n)` entries in **every** row
  (`Cslib.ForMathlib.Matrix.eventually_exists_rank_le_sylvesterHadamard_row_edits_rpow`), and hence
  total rigidity at most `(2 : ℝ) ^ ((1 + ε) * n)`
  (`Cslib.ForMathlib.Matrix.eventually_rigidity_sylvesterHadamard_le_rpow`).
* Consequently, over **every** field `K`, `Matrix.sylvesterHadamard K n` fails Valiant's
  `(δ N, N ^ (1 + ε))`-rigidity property for all `δ > 0` and `ε > 0`
  (`Cslib.ForMathlib.Matrix.eventually_rigidity_sylvesterHadamard_linear_rank_lt_rpow`), and
  specifically violates the rigidity hypothesis `N * 2 ^ (log₂ N / k) < A.rigidity (N / e)` of
  Valiant's asymptotic linear-circuit criterion
  (`Cslib.Circuits.Circuit.Computes.mul_log_log_lt_size`) for all positive constants `k, e`
  (`Cslib.ForMathlib.Matrix.eventually_rigidity_sylvesterHadamard_div_lt`).

## Proof overview

Fix `0 < ε` and set `η = min (1 / 16) ((min ε 1 * log 2 / 16) ^ 2)` and `δ = η / 4`.
On the `2 ^ n × 2 ^ n` Walsh–Hadamard matrix indexed by subsets of `Fin n`:

1. **Rank cutoff and outer-weight Hoeffding bounds:**
   Choosing central Hamming band `[lo, hi] = [⌈(1/2 - δ) n⌉₊, ⌊(1/2 + δ) n⌋₊]`, overlap start
   `k = ⌈(η / 2) n⌉₊`, and polynomial degree cutoff `t = ⌊(1/2 - η) n⌋₊`, unbiased Hoeffding bounds
   (`Cslib.sum_filter_le_mul_sub_choose_mul_pow_le` and
   `Cslib.sum_filter_le_abs_sub_choose_mul_pow_le` at `p = 1 / 2`) give
   `∑_{j < t} C(n, j) + 2 · bad ≤ 5 · 2 ^ n · exp (-2 δ² n)`.
2. **Central off-band entropy bound:**
   For every central row weight `a ∈ [lo, hi]` (`n / 4 ≤ a` and `n / 4 ≤ n - a`), any central column
   `j + b ∈ [lo, hi]` with `j < k` satisfies `j ≤ 4 η a` and `(n - a) - b ≤ 4 η (n - a)`, while any
   central column with `j ≥ k + t` (for `4 / η ≤ n`) satisfies `a - j ≤ 4 η a` and
   `b ≤ 4 η (n - a)`. Applying `Nat.choose_symm` and the Hamming-ball binary entropy bound
   `Cslib.sum_choose_le_exp_mul_binEntropy` bounds every central row's off-band sum by
   `2 · exp (a · h(4 η)) · exp ((n - a) · h(4 η)) = 2 · exp (n · h(4 η))`, where `a` cancels
   identically. Using `h(y) ≤ 4 √y` (`binEntropy_le_four_mul_sqrt`) gives
   `h(4 η) ≤ (ε / 2) log 2`, so per-row edits are at most `2 · 2 ^ ((ε / 2) n) ≤ 2 ^ (ε n)`.

## Main definitions

* `Cslib.ForMathlib.Matrix.almanWilliamsRankDrop`: explicit positive rank-drop exponent in `(0, 1)`
  as a function of `ε`.

## Main results

* `Cslib.ForMathlib.Matrix.exists_rank_le_sylvesterHadamard_row_edits_of_binEntropy_le`:
  finite-threshold parametric per-row low-rank approximation for `Matrix.sylvesterHadamard` from
  any `binEntropy (4 * η)` bound.
* `Cslib.ForMathlib.Matrix.eventually_exists_rank_le_sylvesterHadamard_row_edits_rpow`: qualitative
  per-row low-rank approximation after [AlmanWilliams2017] over every field (with `Θ(ε⁴)` rank
  drop).
* `Cslib.ForMathlib.Matrix.eventually_rigidity_sylvesterHadamard_le_rpow`: qualitative rigidity
  upper bound after [AlmanWilliams2017] over every field (with `Θ(ε⁴)` rank drop).
* `Cslib.ForMathlib.Matrix.eventually_rigidity_sylvesterHadamard_linear_rank_lt_rpow`: failure of
  `(δ N, N^(1+ε))` rigidity for Sylvester–Hadamard matrices over every field.
* `Cslib.ForMathlib.Matrix.eventually_rigidity_sylvesterHadamard_div_lt`: eventual refutation of
  the exact integer rigidity hypothesis of Valiant's log-depth criterion for Sylvester–Hadamard
  matrices.

## References

* [J. Alman and R. Williams, *Probabilistic Rank and Matrix Rigidity*][AlmanWilliams2017]
* [S. V. Lokam, *Complexity Lower Bounds using Linear Algebra*][Lokam2009]
* [L. G. Valiant, *Graph-theoretic arguments in low-level complexity*][Valiant1977]
-/

public section

namespace Cslib.ForMathlib.Matrix

open Filter Finset _root_.Matrix Real

private theorem sqrt_exp_one_le_two : Real.sqrt (exp 1) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ exp (-1 / 2 : ℝ) := by linarith [add_one_le_exp (-1 / 2 : ℝ)]
  real_log [h1]

/-- Elementary square-root upper bound `binEntropy y ≤ 4 * √y` for `0 ≤ y ≤ 1 / 2`. -/
private theorem binEntropy_le_four_mul_sqrt {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) :
    binEntropy y ≤ 4 * Real.sqrt y := by
  rcases hy0.eq_or_lt with rfl | hy_pos
  · simp
  have hlog : log (exp 1 / y) ≤ 2 * Real.sqrt (exp 1 / y) := by
    linarith [log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < exp 1 / y)),
      log_sqrt (by positivity : 0 ≤ exp 1 / y)]
  exact (Cslib.binEntropy_le_mul_log_exp_one_div hy_pos (by linarith)).trans
    ((mul_le_mul_of_nonneg_left hlog hy_pos.le).trans (by real_log [sqrt_exp_one_le_two]))

/-- Explicit positive rank-drop exponent (scaling as `Θ(ε⁴)` as `ε → 0⁺`, weaker than the
`Θ(ε² / log (1 / ε))` dependence in [AlmanWilliams2017]): for `ε > 0`, setting
`η = min (1 / 16) ((min ε 1 * log 2 / 16) ^ 2)` and `δ = η / 4`, the Walsh–Hadamard matrix
`sylvesterHadamard K n` drops to rank at most `2 ^ ((1 - almanWilliamsRankDrop ε) * n)` after at
most `2 ^ (ε * n)` changes per row for all sufficiently large `n`. -/
@[expose] noncomputable def almanWilliamsRankDrop (ε : ℝ) : ℝ :=
  let η := min (1 / 16 : ℝ) ((min ε 1 * log 2 / 16) ^ 2)
  (η / 4) ^ 2 / log 2

/-- `almanWilliamsRankDrop ε` is strictly positive whenever `0 < ε`. -/
theorem almanWilliamsRankDrop_pos {ε : ℝ} (hε : 0 < ε) : 0 < almanWilliamsRankDrop ε := by
  unfold almanWilliamsRankDrop
  have : 0 < log 2 := log_pos one_lt_two
  have : 0 < min (1 / 16 : ℝ) ((min ε 1 * log 2 / 16) ^ 2) := lt_min (by norm_num) (by positivity)
  positivity

/-- `almanWilliamsRankDrop ε` is strictly less than `1`, so `1 - almanWilliamsRankDrop ε > 0`. -/
theorem almanWilliamsRankDrop_lt_one (ε : ℝ) : almanWilliamsRankDrop ε < 1 := by
  unfold almanWilliamsRankDrop
  have hη0 : 0 ≤ min (1 / 16 : ℝ) ((min ε 1 * log 2 / 16) ^ 2) := le_min (by norm_num) (sq_nonneg _)
  have hη1 : min (1 / 16 : ℝ) ((min ε 1 * log 2 / 16) ^ 2) ≤ 1 / 16 := min_le_left _ _
  have hlog : (1 / 2 : ℝ) ≤ log 2 := by
    linarith [log_le_sub_one_of_pos (inv_pos.mpr two_pos), log_inv (2 : ℝ)]
  exact (div_lt_one (by linarith)).mpr (by nlinarith)

private theorem sum_choose_eq_two_pow_mul {n : ℕ} {S : Finset ℕ} (hS : S ⊆ range (n + 1)) :
    ∑ j ∈ S, (n.choose j : ℝ) =
      (2 : ℝ) ^ n * ∑ j ∈ S, (n.choose j : ℝ) * (1 / 2) ^ j * (1 - 1 / 2) ^ (n - j) := by
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc (n.choose j : ℝ), ← pow_add,
    Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp (hS hj))), mul_left_comm, ← mul_pow,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, mul_one]

private theorem double_sum_ite_le_prod_choose {A B rA rB : ℕ} (revA revB : Bool)
    (P : ℕ → ℕ → Prop) [∀ i j, Decidable (P i j)]
    (hP : ∀ i ≤ A, ∀ j ≤ B, P i j → cond revA (A - i) i ≤ rA ∧ cond revB (B - j) j ≤ rB) :
    (∑ i ∈ range (A + 1), ∑ j ∈ range (B + 1), if P i j then A.choose i * B.choose j else 0) ≤
      (∑ i ∈ range (rA + 1), A.choose i) * (∑ j ∈ range (rB + 1), B.choose j) := by
  rw [← sum_product', ← sum_filter, sum_mul_sum, ← sum_product']
  refine (sum_congr (g := fun p => A.choose (cond revA (A - p.1) p.1) *
    B.choose (cond revB (B - p.2) p.2)) rfl fun ⟨i, j⟩ h => by
      simp only [mem_filter, mem_product, mem_range, Nat.lt_succ_iff] at h
      cases revA <;> cases revB <;> simp [Nat.choose_symm h.1.1, Nat.choose_symm h.1.2]).trans_le ?_
  rw [← sum_image (g := fun p : ℕ × ℕ => (cond revA (A - p.1) p.1, cond revB (B - p.2) p.2))
    (f := fun p => A.choose p.1 * B.choose p.2) fun ⟨i, j⟩ h ⟨i', j'⟩ h' heq => by
      simp only [mem_coe, mem_filter, mem_product, mem_range, Nat.lt_succ_iff,
        Prod.mk.injEq] at h h' heq ⊢
      cases revA <;> cases revB <;> grind]
  refine sum_le_sum_of_subset (image_subset_iff.mpr fun ⟨i, j⟩ h => ?_)
  simp only [mem_filter, mem_product, mem_range, Nat.lt_succ_iff] at h ⊢
  exact hP i h.1.1 j h.1.2 h.2

/-- Uniform entropy bound on each central row's off-band binomial sum: when `0 < η ≤ 1 / 16`,
`δ = η / 4`, and `4 / η ≤ n`, every central row weight `a ∈ [lo, hi]` has off-band sum at most
`2 * exp (n * binEntropy (4 * η))`. -/
private theorem central_row_off_band_sum_le {n a : ℕ} {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 16) (hn : 4 / η ≤ (n : ℝ))
    (han : a ≤ n)
    (hlo_a : ⌈(1 / 2 - η / 4) * (n : ℝ)⌉₊ ≤ a)
    (ha_hi : a ≤ ⌊(1 / 2 + η / 4) * (n : ℝ)⌋₊) :
    let lo := ⌈(1 / 2 - η / 4) * (n : ℝ)⌉₊
    let hi := ⌊(1 / 2 + η / 4) * (n : ℝ)⌋₊
    let k := ⌈(η / 2) * (n : ℝ)⌉₊
    let t := ⌊(1 / 2 - η) * (n : ℝ)⌋₊
    ((∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
      if lo ≤ j + b ∧ j + b ≤ hi ∧ (j < k ∨ k + t ≤ j)
      then a.choose j * (n - a).choose b else 0 : ℕ) : ℝ) ≤
      2 * exp ((n : ℝ) * binEntropy (4 * η)) := by
  intro lo hi k t
  have h4_le : 4 ≤ η * n := (div_le_iff₀' hη_pos).mp hn
  have ha_lb := Nat.ceil_le.mp hlo_a
  have ha_ub := (Nat.le_floor_iff (by positivity)).mp ha_hi
  have ha_qtr : (n : ℝ) / 4 ≤ a := by nlinarith
  have hna_qtr : (n : ℝ) / 4 ≤ ((n - a : ℕ) : ℝ) := by cast_nlinarith [Nat.sub_add_cancel han]
  let S (Q : ℕ → Prop) [DecidablePred Q] := ∑ j ∈ range (a + 1), ∑ b ∈ range (n - a + 1),
    if lo ≤ j + b ∧ j + b ≤ hi ∧ Q j then a.choose j * (n - a).choose b else 0
  let cap := (∑ j ∈ range (⌊4 * η * (a : ℝ)⌋₊ + 1), a.choose j) *
    (∑ c ∈ range (⌊4 * η * ((n - a : ℕ) : ℝ)⌋₊ + 1), (n - a).choose c)
  have hS1 : S (· < k) ≤ cap := double_sum_ite_le_prod_choose false true _ fun j _ b hb h => by
    dsimp only [cond]
    have hj : (j : ℝ) < (η / 2) * n :=
      lt_of_not_ge fun hge => Nat.not_le_of_gt h.2.2 (Nat.ceil_le.mpr hge)
    exact ⟨Nat.le_floor (by nlinarith),
      Nat.le_floor (by
        cast_nlinarith [Nat.ceil_le.mp h.1, Nat.sub_add_cancel hb, Nat.sub_add_cancel han])⟩
  have hS2 : S (k + t ≤ ·) ≤ cap := double_sum_ite_le_prod_choose true false _ fun j hj b _ h => by
    dsimp only [cond]
    have hkt : (1 / 2 - 3 * η / 4) * n ≤ j := by
      cast_nlinarith [h.2.2, Nat.le_ceil ((η / 2) * (n : ℝ)),
        (Nat.sub_one_lt_floor ((1 / 2 - η) * (n : ℝ))).le]
    exact ⟨Nat.le_floor (by cast_nlinarith [Nat.sub_add_cancel hj]),
      Nat.le_floor (by cast_nlinarith [(Nat.le_floor_iff (by positivity)).mp h.2.1])⟩
  have hsplit : S (fun j => j < k ∨ k + t ≤ j) ≤ S (· < k) + S (k + t ≤ ·) := by
    simp_rw [S, ← sum_add_distrib]
    exact sum_le_sum fun j _ => sum_le_sum fun b _ => by split_ifs <;> omega
  have hcap : (cap : ℝ) ≤ exp ((n : ℝ) * binEntropy (4 * η)) := by
    dsimp only [cap]
    push_cast
    have h (m : ℕ) := Cslib.sum_choose_le_exp_mul_binEntropy (n := m) (r := ⌊4 * η * (m : ℝ)⌋₊)
      (by positivity) (by linarith) (Nat.floor_le (by positivity))
    exact (mul_le_mul (h a) (h (n - a)) (by positivity) (exp_pos _).le).trans_eq
      (by rw [← exp_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' han])
  exact show (S (fun j => j < k ∨ k + t ≤ j) : ℝ) ≤ _ from by
    cast_linarith [hsplit, hS1, hS2, hcap]

private theorem four_div_le_of_log5_div_sq {η : ℝ} {n : ℕ}
    (hη_pos : 0 < η) (hη_le16 : η ≤ 1 / 16) (hn_log5 : 16 * log 5 / η ^ 2 ≤ (n : ℝ)) :
    4 / η ≤ (n : ℝ) := by
  have hlog5 : (1 : ℝ) < log 5 := by
    real_log [sqrt_exp_one_le_two, show (4 : ℝ) < 5 by norm_num]
  exact ((div_le_div_iff₀ hη_pos (by positivity)).mpr (by nlinarith)).trans hn_log5

private theorem rank_cutoff_le_two_rpow {η : ℝ} {n : ℕ}
    (hη_pos : 0 < η) (hη_le16 : η ≤ 1 / 16)
    (hn_log5 : 16 * log 5 / η ^ 2 ≤ (n : ℝ)) :
    let δ : ℝ := η / 4
    let lo := ⌈(1 / 2 - δ) * (n : ℝ)⌉₊
    let hi := ⌊(1 / 2 + δ) * (n : ℝ)⌋₊
    let t := ⌊(1 / 2 - η) * (n : ℝ)⌋₊
    let bad := ∑ a ∈ range (n + 1), if lo ≤ a ∧ a ≤ hi then 0 else n.choose a
    (((∑ j : Fin t, n.choose j) + 2 * bad : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((1 - δ ^ 2 / log 2) * (n : ℝ)) := by
  intro δ lo hi t bad
  have hn1 : 1 ≤ n := Nat.one_le_cast.mp <|
    ((le_div_iff₀ hη_pos).mpr (by linarith)).trans
      (four_div_le_of_log5_div_sq hη_pos hη_le16 hn_log5)
  have ht_fl : (t : ℝ) ≤ (1 / 2 - η) * n :=
    Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg n))
  have hr1 : (∑ j : Fin t, (n.choose j : ℝ)) ≤ (2 : ℝ) ^ n * exp (-2 * (δ * n) ^ 2 / n) := by
    have htn : t ≤ n := Nat.cast_le (α := ℝ) |>.mp (ht_fl.trans (by nlinarith))
    rw [Fin.sum_univ_eq_sum_range (fun j => (n.choose j : ℝ)) t,
      sum_choose_eq_two_pow_mul (range_mono (htn.trans (Nat.le_succ n)))]
    refine mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
      fun _ _ _ => by positivity).trans (Cslib.sum_filter_le_mul_sub_choose_mul_pow_le n hn1
        (p := 1 / 2) (t := δ * n) (by norm_num) (by norm_num) (by positivity))) (by positivity)
    simp only [mem_filter, mem_range] at hk ⊢
    exact ⟨by omega, by cast_nlinarith [hk, show δ = η / 4 from rfl]⟩
  have hr2 : (bad : ℝ) ≤ (2 : ℝ) ^ n * (2 * exp (-2 * (δ * n) ^ 2 / n)) := by
    rw [show (bad : ℝ) = ∑ a ∈ (range (n + 1)).filter (· ∉ Icc lo hi), (n.choose a : ℝ) by
        simp only [bad, Nat.cast_sum, sum_filter, mem_Icc, ite_not, Nat.cast_ite, Nat.cast_zero],
      sum_choose_eq_two_pow_mul (filter_subset _ _)]
    exact mul_le_mul_of_nonneg_left (Cslib.sum_filter_notMem_choose_mul_pow_le n hn1 (Icc lo hi)
      (p := 1 / 2) (t := δ * n) (by norm_num) (by norm_num) (by positivity) fun a _ ha =>
        mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith [(abs_le.mp ha).1]),
          Nat.le_floor (by linarith [(abs_le.mp ha).2])⟩) (by positivity)
  have hlog5 : log 5 ≤ δ ^ 2 * n := show log 5 ≤ (η / 4) ^ 2 * n by
    linarith [(div_le_iff₀' (by positivity : 0 < η ^ 2)).mp hn_log5]
  exact (show _ ≤ 5 * (2 : ℝ) ^ n * exp (-2 * (δ * n) ^ 2 / n) from by
    cast_linarith [hr1, hr2]).trans (by real_log [hlog5])

/-- Finite-threshold parametric per-row low-rank approximation for `Matrix.sylvesterHadamard`
[AlmanWilliams2017]: given `0 < η ≤ 1 / 16` and `ε` satisfying
`binEntropy (4 * η) ≤ (ε / 2) * log 2`, for every dimension `n` with `16 * log 5 / η ^ 2 ≤ n`,
there exists `B` of rank at most `2 ^ ((1 - ((η / 4) ^ 2 / log 2)) * n)` differing from
`Matrix.sylvesterHadamard K n` in at most `2 ^ (ε * n)` entries in every row, yielding rigidity
at most `⌊2 ^ ((1 + ε) * n)⌋₊`. -/
theorem exists_rank_le_sylvesterHadamard_row_edits_of_binEntropy_le
    (K : Type*) [Field K] {ε η : ℝ}
    (hη_pos : 0 < η) (hη_le16 : η ≤ 1 / 16)
    (hent_bound : binEntropy (4 * η) ≤ (ε / 2) * log 2)
    {n : ℕ} (hn_log5 : 16 * log 5 / η ^ 2 ≤ (n : ℝ)) :
    let c := (η / 4) ^ 2 / log 2
    (sylvesterHadamard K n).rigidity ⌊(2 : ℝ) ^ ((1 - c) * (n : ℝ))⌋₊ ≤
      ⌊(2 : ℝ) ^ ((1 + ε) * (n : ℝ))⌋₊ ∧
    ∃ B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) K,
      (B.rank : ℝ) ≤ (2 : ℝ) ^ ((1 - c) * (n : ℝ)) ∧
      ∀ x : Fin (2 ^ n),
        (({y | sylvesterHadamard K n x y ≠ B x y} : Set (Fin (2 ^ n))).ncard : ℝ) ≤
          (2 : ℝ) ^ (ε * (n : ℝ)) := by
  dsimp only
  have hn_4η := four_div_le_of_log5_div_sq hη_pos hη_le16 hn_log5
  have hn_2ε : 2 ≤ ε * n := by
    have hlog2 := log_pos one_lt_two
    have hlog_ge : 2 * log 2 ≤ -log (4 * η) := by real_log [show 4 * η ≤ 1 / 4 by linarith]
    have h16η : 16 * η ≤ ε := by
      rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog] at hent_bound
      nlinarith [negMulLog_nonneg (show 0 ≤ 1 - 4 * η by linarith) (by linarith)]
    nlinarith [(div_le_iff₀' hη_pos).mp hn_4η]
  obtain ⟨hrig_raw, B, hBrank, hBrows⟩ :=
    exists_rank_le_sylvesterHadamard_row_edits_le_of_row_sum_le K n
      ⌈(1 / 2 - η / 4) * n⌉₊ ⌊(1 / 2 + η / 4) * n⌋₊ ⌈(η / 2) * n⌉₊ ⌊(1 / 2 - η) * n⌋₊
      ⌊2 * exp (n * binEntropy (4 * η))⌋₊ fun a han hloa hahi =>
        Nat.le_floor (central_row_off_band_sum_le hη_pos hη_le16 hn_4η han hloa hahi)
  have hedits : (⌊2 * exp ((n : ℝ) * binEntropy (4 * η))⌋₊ : ℝ) ≤ (2 : ℝ) ^ (ε * n) :=
    (Nat.floor_le (by positivity)).trans
      (by real_log [hent_bound, hn_2ε, Nat.cast_nonneg (α := ℝ) n])
  have hr_le := rank_cutoff_le_two_rpow hη_pos hη_le16 hn_log5
  refine ⟨(((sylvesterHadamard K n).rigidity_antitone (Nat.le_floor hr_le)).trans hrig_raw).trans
    (Nat.le_floor ?_), B, (Nat.cast_le.mpr hBrank).trans hr_le,
    fun x => (Nat.cast_le.mpr (hBrows x)).trans hedits⟩
  push_cast
  exact (mul_le_mul_of_nonneg_left hedits (by positivity)).trans_eq (by real_log)

/-- **Per-row low-rank approximation of Sylvester–Hadamard matrices** (qualitative form after
[AlmanWilliams2017]): over **every** field `K` (of arbitrary characteristic) and for **every**
`0 < ε`, eventually for all `n : ℕ`, there exists `B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) K` of
rank at most `(2 : ℝ) ^ ((1 - almanWilliamsRankDrop ε) * n)` that differs from
`Matrix.sylvesterHadamard K n` in at most `(2 : ℝ) ^ (ε * n)` entries in **every** row, while
bounding `(sylvesterHadamard K n).rigidity ⌊(2 : ℝ) ^ ((1 - almanWilliamsRankDrop ε) * n)⌋₊ ≤
  ⌊(2 : ℝ) ^ ((1 + ε) * n)⌋₊`. Note that `almanWilliamsRankDrop ε` scales as `Θ(ε⁴)` rather than
the paper's `Θ(ε² / log (1 / ε))`. -/
theorem eventually_exists_rank_le_sylvesterHadamard_row_edits_rpow
    (K : Type*) [Field K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (sylvesterHadamard K n).rigidity ⌊(2 : ℝ) ^ ((1 - almanWilliamsRankDrop ε) * n)⌋₊ ≤
        ⌊(2 : ℝ) ^ ((1 + ε) * n)⌋₊ ∧
      ∃ B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) K,
        (B.rank : ℝ) ≤ (2 : ℝ) ^ ((1 - almanWilliamsRankDrop ε) * n) ∧
        ∀ x : Fin (2 ^ n),
          (({y | sylvesterHadamard K n x y ≠ B x y} : Set (Fin (2 ^ n))).ncard : ℝ) ≤
            (2 : ℝ) ^ (ε * n) := by
  set η : ℝ := min (1 / 16 : ℝ) ((min ε 1 * log 2 / 16) ^ 2)
  have hlog2 := log_pos one_lt_two
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hent : binEntropy (4 * η) ≤ (ε / 2) * log 2 := by
    have hs : Real.sqrt (4 * η) ≤ min ε 1 * log 2 / 8 := by
      real_log [min_le_right (1 / 16 : ℝ) ((min ε 1 * log 2 / 16) ^ 2)]
    nlinarith [binEntropy_le_four_mul_sqrt (y := 4 * η) (by positivity)
      (by linarith [min_le_left (1 / 16 : ℝ) ((min ε 1 * log 2 / 16) ^ 2)]), min_le_left ε 1]
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (16 * log 5 / η ^ 2)
  exact eventually_atTop.mpr ⟨N₁, fun n hn =>
    exists_rank_le_sylvesterHadamard_row_edits_of_binEntropy_le K hη_pos (min_le_left _ _)
      hent (hN₁.trans_le (Nat.cast_le.mpr hn)).le⟩

/-- **Rigidity upper bound for Sylvester–Hadamard matrices** (qualitative form after
[AlmanWilliams2017]): over **every** field `K` and for **every** `0 < ε`, eventually for all
`n : ℕ`, `((sylvesterHadamard K n).rigidity ⌊(2 : ℝ) ^ ((1 - almanWilliamsRankDrop ε) * n)⌋₊ : ℝ)
  ≤ (2 : ℝ) ^ ((1 + ε) * n)` (with `almanWilliamsRankDrop ε = Θ(ε⁴)` rather than
`Θ(ε² / log (1 / ε))`). -/
theorem eventually_rigidity_sylvesterHadamard_le_rpow
    (K : Type*) [Field K] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((sylvesterHadamard K n).rigidity
        ⌊(2 : ℝ) ^ ((1 - almanWilliamsRankDrop ε) * n)⌋₊ : ℝ) ≤ (2 : ℝ) ^ ((1 + ε) * n) :=
  (eventually_exists_rank_le_sylvesterHadamard_row_edits_rpow K hε).mono fun _ hn =>
    (Nat.cast_le.mpr hn.1).trans (Nat.floor_le (by positivity))

/-- **Failure of Valiant's `(δ N, N ^ (1 + ε))`-rigidity on Sylvester–Hadamard matrices:**
over **every** field `K` and for **every** `0 < δ` and `0 < ε`, eventually for all `n : ℕ`,
`((sylvesterHadamard K n).rigidity ⌊δ * (2 ^ n : ℝ)⌋₊ : ℝ) < (2 : ℝ) ^ ((1 + ε) * n)`. -/
theorem eventually_rigidity_sylvesterHadamard_linear_rank_lt_rpow
    (K : Type*) [Field K] {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((sylvesterHadamard K n).rigidity ⌊δ * (2 ^ n : ℝ)⌋₊ : ℝ) < (2 : ℝ) ^ ((1 + ε) * n) := by
  have hc := almanWilliamsRankDrop_pos (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 1 (-Real.logb 2 δ / almanWilliamsRankDrop (ε / 2)))
  filter_upwards [eventually_rigidity_sylvesterHadamard_le_rpow K (half_pos hε),
    eventually_ge_atTop N₀] with n haw hn
  have hn_gt : max 1 (-Real.logb 2 δ / almanWilliamsRankDrop (ε / 2)) < n :=
    hN₀.trans_le (Nat.cast_le.mpr hn)
  have hlog : -log δ < almanWilliamsRankDrop (ε / 2) * n * log 2 :=
    (div_lt_iff₀ (log_pos one_lt_two)).mp (by
      simpa [Real.logb, neg_div] using (div_lt_iff₀' hc).mp ((le_max_right _ _).trans_lt hn_gt))
  exact (Nat.cast_le.mpr ((sylvesterHadamard K n).rigidity_antitone
    (Nat.floor_mono (by real_log [hlog])))).trans_lt (haw.trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
        (by nlinarith [(le_max_left _ _).trans_lt hn_gt])))

private theorem one_div_two_mul_le_nat_div {m d : ℕ} (hd : 0 < d) (hm : 2 * (d : ℝ) < (m : ℝ)) :
    (1 : ℝ) / (2 * (d : ℝ)) * (m : ℝ) ≤ ((m / d : ℕ) : ℝ) := by
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * d)]
  cast_nlinarith [Nat.div_add_mod m d, Nat.mod_lt m hd, hd]

/-- **Eventual refutation of Valiant's log-depth rigidity hypothesis on Sylvester–Hadamard:**
for all positive integer parameters `k, e` and **every** field `K`, eventually for all `n : ℕ`,
`(sylvesterHadamard K n).rigidity (2 ^ n / e) < 2 ^ n * 2 ^ (Nat.log 2 (2 ^ n) / k)` (directly
negating the rigidity premise of `Cslib.Circuits.Circuit.Computes.mul_log_log_lt_size`). -/
theorem eventually_rigidity_sylvesterHadamard_div_lt
    (K : Type*) [Field K] {k e : ℕ} (hk : 0 < k) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop,
      (sylvesterHadamard K n).rigidity (2 ^ n / e) < 2 ^ n * 2 ^ (Nat.log 2 (2 ^ n) / k) := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (2 * (e : ℝ)) (2 * (k : ℝ)))
  filter_upwards [eventually_rigidity_sylvesterHadamard_linear_rank_lt_rpow K
    (by positivity : (0 : ℝ) < 1 / (2 * e)) (by positivity : (0 : ℝ) < 1 / (2 * k)),
    eventually_ge_atTop N₁] with n hrig hn
  have hn_gt : max (2 * (e : ℝ)) (2 * (k : ℝ)) < n := hN₁.trans_le (Nat.cast_le.mpr hn)
  have hdiv_ge : ⌊1 / (2 * (e : ℝ)) * (2 ^ n : ℝ)⌋₊ ≤ 2 ^ n / e :=
    (Nat.cast_le (α := ℝ)).mp ((Nat.floor_le (by positivity)).trans (by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using one_div_two_mul_le_nat_div he
        (((le_max_left _ _).trans_lt hn_gt).trans (Nat.cast_lt.mpr Nat.lt_two_pow_self))))
  have hrhs : (2 : ℝ) ^ ((1 + 1 / (2 * (k : ℝ))) * n) ≤ ((2 ^ n * 2 ^ (n / k) : ℕ) : ℝ) := by
    push_cast
    real_log [one_div_two_mul_le_nat_div hk ((le_max_right _ _).trans_lt hn_gt)]
  rw [Nat.log_pow one_lt_two n]
  exact_mod_cast (Nat.cast_le.mpr ((sylvesterHadamard K n).rigidity_antitone hdiv_ge)).trans_lt
    (hrig.trans_le hrhs)

end Cslib.ForMathlib.Matrix
