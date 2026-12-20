/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate (cslib-frontier, LWE/GapSVP reduction parameters)

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Int.Log
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reduction parameter schedules, budgets, and approximation factors

This module formalizes the parameter schedules, dyadic bounds, running-time budgets, and
approximation-factor estimates from Sections 3.2–3.3, 6.1–6.2, 7.1–7.3, and 8 of Anthropic,
*Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction to decision LWE
in dimension kn with exponential modulus* (2026).

## Main definitions

* `Cslib.Crypto.LWE.ceilLog2`, `Cslib.Crypto.LWE.powBelow`: dyadic ceiling exponent and largest
  power-of-two lower approximation.
* `Cslib.Crypto.LWE.lnLead`: leading logarithmic term `ln n` (or `√(ln n)` in the sharp regime of
  Remark 1.5).
* `Cslib.Crypto.LWE.ReductionParams`: core parameters `(k, m, p, n, q, α, lg, sharp)` together
  with the sample count `ms` (Definition 3.5), dyadic scales `M, T, s, ah, g`, precision `eps`,
  approximation factor `γ`, Gaussian widths `e, σ`, standing predicates `LargeRank, Ok, Threshold`,
  and first/second reduction regimes `Fine` and `Coarse`.

## Main results

* `Cslib.Crypto.LWE.ReductionParams.ms_le`: `ms ≤ 2 ^ 14 * (m * p) ^ 4` (Section 3.2).
* `Cslib.Crypto.LWE.ReductionParams.powers`: dyadic sandwich inequalities for `T, s, ah, g`
  (Definition 3.7).
* `Cslib.Crypto.LWE.ReductionParams.Ok.sizes`: Equation (3.3), including `T ≤ √n`,
  `exp (-n / 2) ≤ eps ^ 2 / (8 * ms)`, `R ≤ M`, `1 / M ≤ κ`, `κ * R ≤ 11 / 9`, and
  `γ ≤ 10 ^ 4 * T * √(k * n) * (T / α) ^ (1 / k)`.
* `Cslib.Crypto.LWE.ReductionParams.Ok.widths`: Equation (3.4) width recurrences and `F` ratios.
* `Cslib.Crypto.LWE.ReductionParams.Ok.h_spec` and `Cslib.Crypto.LWE.ReductionParams.h_le_M`:
  Equation (7.1) bounds on the coarse scale exponent `h`.
* `Cslib.Crypto.LWE.ReductionParams.Fine.threshold` and
  `Cslib.Crypto.LWE.ReductionParams.Coarse.threshold`: threshold validity for Algorithm 5.5.
* `Cslib.Crypto.LWE.lnLead_mem`, `Cslib.Crypto.LWE.lnLead_mul_sqrt_log`,
  `Cslib.Crypto.LWE.ReductionParams.Fine.logb_le`,
  `Cslib.Crypto.LWE.ReductionParams.Coarse.logb_le`, `Cslib.Crypto.LWE.ReductionParams.T_le`,
  `Cslib.Crypto.LWE.ReductionParams.budget_le`, `Cslib.Crypto.LWE.ReductionParams.counts_le`,
  `Cslib.Crypto.LWE.ReductionParams.rank_le_of_small`, and `Cslib.Crypto.LWE.two_pow_le_pow`:
  running-time and oracle-budget bounds (Section 8).
* `Cslib.Crypto.LWE.factor_fixed`, `Cslib.Crypto.LWE.growing_bounds`,
  `Cslib.Crypto.LWE.rpow_inv_growing_le`, `Cslib.Crypto.LWE.log_rpow_inv_growing_le`, and
  `Cslib.Crypto.LWE.factor_growing`: fixed-`k` and growing-`k` approximation-factor bounds
  (Theorems 1.2–1.3, Corollaries 1.4 and 8.3, Remark 1.5).
-/

public section

namespace Cslib.Crypto.LWE

open Real
open Cslib.ForMathlib.Real (exp_one_lt_log_of_sixteen_le)

/-! ### Dyadic rounding and elementary logarithmic helpers -/

/-- The least natural exponent `j` with `x ≤ 2 ^ j` (for `x ≥ 1`, equals `⌈log₂ x⌉`). -/
@[expose] noncomputable def ceilLog2 (x : ℝ) : ℕ :=
  (Int.clog 2 x).toNat

/-- The largest power of `2` that is at most `x` (for `x > 0`). -/
@[expose] noncomputable def powBelow (x : ℝ) : ℚ :=
  (2 : ℚ) ^ Int.log 2 x

theorem le_two_pow_ceilLog2 (x : ℝ) : x ≤ ((2 ^ ceilLog2 x : ℕ) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat]
  rcases le_or_gt x 1 with hx | hx
  · exact hx.trans (one_le_pow₀ one_le_two)
  · have hnn : 0 ≤ Int.clog 2 x := by
      have h0 := Int.clog_mono_right (b := 2) zero_lt_one hx.le
      simpa [Int.clog_one_right] using h0
    have hcoe : ((ceilLog2 x : ℕ) : ℤ) = Int.clog 2 x := Int.toNat_of_nonneg hnn
    have hz : ((2 : ℝ) ^ ceilLog2 x) = (2 : ℝ) ^ Int.clog 2 x := by
      rw [← zpow_natCast, hcoe]
    rw [hz]
    exact Int.self_le_zpow_clog one_lt_two x

theorem two_pow_ceilLog2_lt {x : ℝ} (hx : 1 / 2 < x) : ((2 ^ ceilLog2 x : ℕ) : ℝ) < 2 * x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have hle : Int.clog 2 x ≤ 0 := by
      have h0 := Int.clog_mono_right (b := 2) (by linarith) hx1
      simpa [Int.clog_one_right] using h0
    rw [ceilLog2, Int.toNat_of_nonpos hle, pow_zero, Nat.cast_one]
    linarith
  · have hnn : 0 ≤ Int.clog 2 x := by
      have h0 := Int.clog_mono_right (b := 2) zero_lt_one hx1.le
      simpa [Int.clog_one_right] using h0
    have hcoe : ((ceilLog2 x : ℕ) : ℤ) = Int.clog 2 x := Int.toNat_of_nonneg hnn
    have hpred : (2 : ℝ) ^ (Int.clog 2 x - 1) < x :=
      Int.zpow_pred_clog_lt_self one_lt_two (by linarith)
    have hmul : (2 : ℝ) ^ Int.clog 2 x = 2 * (2 : ℝ) ^ (Int.clog 2 x - 1) := by
      rw [← zpow_one_add₀ two_ne_zero, add_sub_cancel]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, hcoe, hmul]
    linarith

theorem powBelow_spec {x : ℝ} (hx : 0 < x) :
    x / 2 < (powBelow x : ℝ) ∧ (powBelow x : ℝ) ≤ x := by
  have hcast : (powBelow x : ℝ) = (2 : ℝ) ^ Int.log 2 x := by
    rw [powBelow, Rat.cast_zpow, Rat.cast_ofNat]
  rw [hcast]
  refine ⟨?_, Int.zpow_log_le_self one_lt_two hx⟩
  have hlt : x < (2 : ℝ) ^ (Int.log 2 x + 1) := Int.lt_zpow_succ_log_self one_lt_two x
  rw [zpow_add_one₀ two_ne_zero] at hlt
  linarith

/-- Leading logarithmic summand `ln n` (or `√(ln n)` when `sharp = true`, Remark 1.5). -/
@[expose] noncomputable def lnLead (sharp : Bool) (n : ℕ) : ℝ :=
  bif sharp then Real.sqrt (Real.log n) else Real.log n

/-- For `n ≥ 3`, `lnLead s n` lies in `[1, ln n]` and is at least `√(ln n)`. -/
theorem lnLead_mem (s : Bool) {n : ℕ} (hn : 3 ≤ n) :
    1 ≤ lnLead s n ∧ Real.sqrt (Real.log n) ≤ lnLead s n ∧ lnLead s n ≤ Real.log n := by
  have h1 : 1 ≤ Real.log (n : ℝ) :=
    (Cslib.ForMathlib.Real.one_lt_log_of_three_le (by exact_mod_cast hn)).le
  cases s
  · simp only [lnLead, Bool.cond_false]
    refine ⟨h1, ?_, le_rfl⟩
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  · simp only [lnLead, Bool.cond_true]
    refine ⟨Real.one_le_sqrt.mpr h1, le_rfl, ?_⟩
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith

/-- For every `n : ℕ`, `lnLead s n * √(ln n) = (ln n) ^ (if s then 1 else 3 / 2)`. -/
theorem lnLead_mul_sqrt_log (s : Bool) (n : ℕ) :
    lnLead s n * Real.sqrt (Real.log n) = Real.log n ^ (bif s then (1 : ℝ) else 3 / 2) := by
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  cases s
  · simp only [lnLead, Bool.cond_false]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hlog (by norm_num)]
    norm_num
  · simp only [lnLead, Bool.cond_true]
    rw [Real.mul_self_sqrt hlog, Real.rpow_one]

private theorem sqrt_le_self_of_one_le {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x :=
  Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

private theorem nat_clog_two_le_logb_add_one {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ Real.logb 2 n + 1 := by
  rw [← Real.natCeil_logb_natCast]
  exact (Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two (by exact_mod_cast hn))).le

private theorem logb_two_le_two_mul_log {x : ℝ} (hx : 1 ≤ x) :
    Real.logb 2 x ≤ 2 * Real.log x := by
  rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
  have hnn : 0 ≤ Real.log x := Real.log_nonneg hx
  nlinarith [Real.log_two_gt_d9]

private theorem nat_clog_two_le_three_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 3 * Real.log n := by
  have h := Nat.clog_le_two_mul_logb one_lt_two hn
  rw [Real.logb, Nat.cast_ofNat, mul_div_assoc', le_div_iff₀ (Real.log_pos one_lt_two)] at h
  have hnn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  nlinarith [Real.log_two_gt_d9]

private theorem real_log_le_nat_clog_two (n : ℕ) : Real.log (n : ℝ) ≤ Nat.clog 2 n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Real.log_le_of_le_two_pow (by positivity)
      (by exact_mod_cast Nat.le_pow_clog one_lt_two n)

/-! ### Reduction parameters (Definitions 3.5, 3.7; Equations (6.1), (7.1), (7.5)) -/

/-- Absolute constant `C₁ = 2 ^ 30`. -/
@[expose] def C₁ : ℕ := 2 ^ 30

/-- Absolute constant `C₂ = 2 ^ 80`. -/
@[expose] def C₂ : ℕ := 2 ^ 80

/-- Parameters of the classical GapSVP-to-LWE reductions (Definitions 3.5 and 3.7). -/
structure ReductionParams : Type where
  /-- Block count `k ≥ 1`. -/
  k : ℕ
  /-- Number of LWE samples `m ≥ 1` per block. -/
  m : ℕ
  /-- Inverse advantage parameter `p ≥ 1`. -/
  p : ℕ
  /-- Lattice rank parameter `n ≥ 2`. -/
  n : ℕ
  /-- Modulus `q ≥ 2`. -/
  q : ℕ
  /-- Relative Gaussian noise rate `α ∈ (0, 1)`. -/
  α : ℝ
  /-- Precision exponent `lg` giving `ε = 2 ^ (-lg)`. -/
  lg : ℕ
  one_le_k : 1 ≤ k
  one_le_m : 1 ≤ m
  one_le_p : 1 ≤ p
  two_le_n : 2 ≤ n
  two_le_q : 2 ≤ q
  α_pos : 0 < α
  α_lt : α < 1
  /-- `false` for Definition 3.7; `true` for the sharper `T₁` of Remark 1.5. -/
  sharp : Bool

namespace ReductionParams

variable (P : ReductionParams)

/-- Sample-amplification parameter `c_* = 4 m p` (Definition 3.5). -/
@[expose] def cs : ℕ := 4 * P.m * P.p

/-- Repetition count `r_* = 32 p² ⌈log₂(16 (c_* + 2))⌉` (Definition 3.5). -/
@[expose] def rs : ℕ := 32 * P.p ^ 2 * Nat.clog 2 (16 * (P.cs + 2))

/-- Amplified sample count `m_* = (c_* + 1) r_* m` (Definition 3.5). -/
@[expose] def ms : ℕ := (P.cs + 1) * P.rs * P.m

/-- Binary exponent `log₂ M` (Definition 3.7). -/
@[expose] noncomputable def lgM : ℕ := ceilLog2 (C₁ * P.n * P.k * Real.logb 2 (4 / P.α))

/-- Scale parameter `M = 2 ^ lgM` (Definition 3.7). -/
@[expose] noncomputable def M : ℕ := 2 ^ P.lgM

/-- Estimation error `ε = 2 ^ (-lg)` (Definition 3.7). -/
@[expose] def eps : ℚ := 1 / 2 ^ P.lg

/-- Leading summand of `T₁` (Definition 3.7 and Remark 1.5). -/
@[expose] noncomputable def lead : ℕ :=
  if P.sharp then ⌈Real.sqrt ((200 * (Nat.clog 2 P.n + 1) : ℕ) : ℝ)⌉₊
  else 20 * (Nat.clog 2 P.n + 1)

/-- Tail parameter `T₁` (Definition 3.7). -/
@[expose] noncomputable def T₁ : ℝ := P.lead + Real.sqrt (Nat.clog 2 (8 * P.ms * 2 ^ P.lg))

/-- Dyadic tail parameter `T = 2 ^ ⌈log₂ T₁⌉` (Definition 3.7). -/
@[expose] noncomputable def T : ℕ := 2 ^ ceilLog2 P.T₁

/-- Width ratio `s = 2 ^ ⌈log₂ (3 √(k n))⌉` (Definition 3.7). -/
@[expose] noncomputable def s : ℕ := 2 ^ ceilLog2 (3 * Real.sqrt (P.k * P.n))

/-- Dyadic noise rate `α̂ ≤ α` (Definition 3.7). -/
@[expose] noncomputable def ah : ℚ := powBelow P.α

/-- Step growth factor `g` (Definition 3.7). -/
@[expose] noncomputable def g : ℕ :=
  2 ^ ceilLog2 ((8 * P.T * P.s / (P.ah * Real.sqrt P.n)) ^ (1 / P.k : ℝ))

/-- Wishart degrees of freedom `R = 11 k n` (Definition 3.7). -/
@[expose] def R : ℕ := 11 * P.k * P.n

/-- Variance ratio `κ = 1 / s²` (Definition 3.7). -/
@[expose] noncomputable def κ : ℚ := 1 / P.s ^ 2

/-- Gram–Schmidt threshold `F = 3 q T / √n` (Definition 3.7). -/
@[expose] noncomputable def F : ℝ := 3 * P.q * P.T / Real.sqrt P.n

/-- Approximation factor `γ = 8 T s g` (Definition 3.7). -/
@[expose] noncomputable def γ : ℕ := 8 * P.T * P.s * P.g

/-- Per-level gap `γ_i` (`1` for `i ≥ k`, `γ` for `i < k`). -/
@[expose] noncomputable def γi (i : ℕ) : ℕ := if P.k ≤ i then 1 else P.γ

/-- Block Gaussian widths `e_i` (Definition 3.7). -/
@[expose] noncomputable def e (i : ℕ) : ℚ :=
  if P.k ≤ i then P.ah * P.q / P.s
  else P.ah * P.q / P.s / (8 * P.T * P.s) * P.g ^ (P.k - 1 - i)

/-- Outer Gaussian widths `σ_i = s e_i` (Definition 3.7). -/
@[expose] noncomputable def σ (i : ℕ) : ℚ := P.s * P.e i

/-- Standing large-rank condition `C₁ log₂(m_* / ε) ≤ n`. -/
@[expose] def LargeRank : Prop := C₁ * Real.logb 2 (P.ms / P.eps) ≤ P.n

/-- Standing parameter hypotheses of Section 3 / Definition 3.7. -/
structure Ok : Prop where
  modulus : (2 : ℝ) ^ (P.n / 2 : ℝ) ≤ P.α * P.q
  eps_le : P.eps ≤ 1 / P.M
  rank : P.LargeRank

/-- Admissible threshold `θ` for Algorithm 5.5 (`θ = 2 ^ (-a)`, `ε ≤ θ² M^(-14)`). -/
structure Threshold (θ : ℚ) : Prop where
  pow : ∃ a : ℕ, 1 ≤ a ∧ θ = 1 / 2 ^ a
  eps_le : P.eps ≤ θ ^ 2 / P.M ^ 14

/-- First-reduction precision regime `ε = M ^ (-22 k)` (Equation (6.1)). -/
@[expose] def Fine : Prop := P.lg = 22 * P.k * P.lgM

/-- First-reduction thresholds `θ_l = (1 / 2) M ^ (-11 (k - l))` (Equation (6.1)). -/
@[expose] noncomputable def θf (l : ℕ) : ℚ := 1 / 2 / P.M ^ (11 * (P.k - l))

/-- Coarse scale exponent `h = ⌈log₂(200 n k / α)⌉` (Equation (7.1)). -/
@[expose] noncomputable def h : ℕ := ⌈Real.logb 2 (200 * P.n * P.k / P.α)⌉₊

/-- Binary exponent `log₂ W` (Equation (7.5)). -/
@[expose] noncomputable def lgW : ℕ := Nat.clog 2 (C₂ * P.h ^ 12)

/-- Coarse step scale `W = 2 ^ lgW` (Equation (7.5)). -/
@[expose] noncomputable def W : ℕ := 2 ^ P.lgW

/-- Second-reduction precision regime `ε = M ^ (-20) W ^ (-2 k)` (Equation (7.5)). -/
@[expose] def Coarse : Prop := P.lg = 20 * P.lgM + 2 * P.k * P.lgW

/-- Second-reduction thresholds `θ_l = (1 / 2) W ^ (-(k - l))` (Equation (7.5)). -/
@[expose] noncomputable def θc (l : ℕ) : ℚ := 1 / 2 / P.W ^ (P.k - l)

/-- Coarse comparison gap `η_l = 2 θc(l - 1)` (Equation (7.5)). -/
@[expose] noncomputable def η (l : ℕ) : ℚ := 2 * P.θc (l - 1)

/-! ### Section 3.2 and 3.3 parameter bounds -/

variable {P}

theorem ms_pos : 0 < P.ms := by
  have h1 : 0 < P.m := P.one_le_m
  have h2 : 0 < P.p := P.one_le_p
  have hclog : 0 < Nat.clog 2 (16 * (P.cs + 2)) := Nat.clog_pos one_lt_two (by omega)
  unfold ms rs
  positivity

/-- Section 3.2 (after Definition 3.5): `m_* ≤ 2 ^ 14 * (m p) ^ 4`. -/
theorem ms_le : P.ms ≤ 2 ^ 14 * (P.m * P.p) ^ 4 := by
  have hm := P.one_le_m
  have hp := P.one_le_p
  have hmp : 1 ≤ P.m * P.p := Nat.mul_pos hm hp
  have hclog : Nat.clog 2 (16 * (P.cs + 2)) ≤ 8 * (P.m * P.p) := by
    rw [Nat.clog_le_iff_le_pow one_lt_two]
    have hpow : P.m * P.p ≤ 2 ^ (P.m * P.p) := Nat.lt_two_pow_self.le
    calc 16 * (P.cs + 2)
        = 64 * (P.m * P.p) + 32 := by
          unfold cs
          ring
      _ ≤ 128 * (P.m * P.p) := by omega
      _ ≤ 2 ^ 7 * 2 ^ (P.m * P.p) := Nat.mul_le_mul_left _ hpow
      _ = 2 ^ (7 + P.m * P.p) := (pow_add 2 7 _).symm
      _ ≤ 2 ^ (8 * (P.m * P.p)) := Nat.pow_le_pow_right two_pos (by omega)
  have hrs : P.rs ≤ 256 * P.m * P.p ^ 3 := by
    calc P.rs = 32 * P.p ^ 2 * Nat.clog 2 (16 * (P.cs + 2)) := rfl
      _ ≤ 32 * P.p ^ 2 * (8 * (P.m * P.p)) := Nat.mul_le_mul_left _ hclog
      _ = 256 * P.m * P.p ^ 3 := by ring
  have hcs : P.cs + 1 ≤ 5 * (P.m * P.p) := by
    unfold cs
    rw [mul_assoc]
    omega
  have hm3 : P.m ^ 3 ≤ P.m ^ 4 := Nat.pow_le_pow_right hm (by omega)
  calc P.ms = (P.cs + 1) * P.rs * P.m := rfl
    _ ≤ (5 * (P.m * P.p)) * (256 * P.m * P.p ^ 3) * P.m := by gcongr
    _ = 1280 * P.m ^ 3 * P.p ^ 4 := by ring
    _ ≤ 2 ^ 14 * P.m ^ 4 * P.p ^ 4 := by
        gcongr
        norm_num
    _ = 2 ^ 14 * (P.m * P.p) ^ 4 := by ring

theorem eps_real : (P.eps : ℝ) = 1 / (2 : ℝ) ^ P.lg := by
  simp [eps]

theorem logb_eq : Real.logb 2 (P.ms / P.eps) = Real.logb 2 P.ms + P.lg := by
  have hms : (0 : ℝ) < P.ms := Nat.cast_pos.mpr P.ms_pos
  rw [eps_real, one_div, div_inv_eq_mul, Real.logb_mul hms.ne' (by positivity), Real.logb_two_pow]

private theorem two_le_logb_four_div : 2 ≤ Real.logb 2 (4 / P.α) := by
  have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ 4 / P.α := by
    rw [le_div_iff₀ P.α_pos]
    nlinarith [P.α_lt]
  have h := Real.logb_le_logb_of_le one_lt_two (by positivity) h4
  rwa [Real.logb_two_pow] at h

private theorem two_le_nk : (2 : ℝ) ≤ (P.n : ℝ) * P.k := by
  have hn := P.two_le_n
  have hk := P.one_le_k
  cast_nlinarith

/-- Definition 3.7: `M` is the least power of `2` at least `C₁ n k log₂(4 / α)`. -/
theorem le_M :
    C₁ * P.n * P.k * Real.logb 2 (4 / P.α) ≤ P.M ∧
      (P.M : ℝ) < 2 * (C₁ * P.n * P.k * Real.logb 2 (4 / P.α)) := by
  have hge : (1 : ℝ) ≤ C₁ * P.n * P.k * Real.logb 2 (4 / P.α) := by
    have hlog := P.two_le_logb_four_div
    have hnk := P.two_le_nk
    have hC : (1 : ℝ) ≤ C₁ := by norm_num [C₁]
    have hCnk : (1 : ℝ) ≤ (C₁ : ℝ) * P.n * P.k := by
      rw [mul_assoc]
      nlinarith
    nlinarith
  exact ⟨le_two_pow_ceilLog2 _, two_pow_ceilLog2_lt (by linarith)⟩

theorem nk_le_M : 2 ^ 31 * (P.n * P.k) ≤ P.M := by
  have hM : (2 ^ 31 * (P.n * P.k) : ℝ) ≤ P.M := by
    have h1 := P.le_M.1
    have h2 := P.two_le_logb_four_div
    have hnn : (0 : ℝ) ≤ (P.n : ℝ) * P.k := by positivity
    have hC : (C₁ : ℝ) = 2 ^ 30 := by norm_num [C₁]
    rw [hC] at h1
    nlinarith
  exact_mod_cast hM

theorem pow_le_M : 2 ^ 32 ≤ P.M := by
  have h1 : 2 ≤ P.n * P.k := by
    have := P.two_le_n
    have := P.one_le_k
    nlinarith
  exact le_trans (by norm_num : 2 ^ 32 ≤ 2 ^ 31 * 2)
    ((Nat.mul_le_mul_left _ h1).trans P.nk_le_M)

theorem le_lgM : 32 ≤ P.lgM :=
  (Nat.pow_le_pow_iff_right one_lt_two).mp P.pow_le_M

private theorem lead_bounds : 1 ≤ P.lead ∧ P.lead ≤ 20 * (Nat.clog 2 P.n + 1) := by
  unfold lead
  split_ifs
  · refine ⟨Nat.ceil_pos.mpr (by positivity), Nat.ceil_le.mpr ?_⟩
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hc : 1 ≤ Nat.clog 2 P.n + 1 := Nat.succ_pos _
    cast_nlinarith
  · exact ⟨by omega, le_rfl⟩

theorem pow_T : P.T₁ ≤ P.T ∧ (P.T : ℝ) < 2 * P.T₁ :=
  ⟨le_two_pow_ceilLog2 _,
    two_pow_ceilLog2_lt (lt_of_lt_of_le (by norm_num)
      (le_add_of_le_of_nonneg (Nat.one_le_cast.mpr P.lead_bounds.1) (Real.sqrt_nonneg _)))⟩

theorem pow_s : 3 * Real.sqrt (P.k * P.n) ≤ P.s ∧ (P.s : ℝ) < 6 * Real.sqrt (P.k * P.n) := by
  have h1 : (1 : ℝ) ≤ 3 * Real.sqrt (P.k * P.n) := by
    have hkn : (1 : ℝ) ≤ (P.k : ℝ) * P.n := by
      have hk : (1 : ℝ) ≤ P.k := Nat.one_le_cast.mpr P.one_le_k
      have hn : (2 : ℝ) ≤ P.n := Nat.ofNat_le_cast.mpr P.two_le_n
      nlinarith
    nlinarith [Real.one_le_sqrt.mpr hkn]
  exact ⟨le_two_pow_ceilLog2 _, (two_pow_ceilLog2_lt (by linarith)).trans_eq (by ring)⟩

theorem pow_ah : P.α / 2 < (P.ah : ℝ) ∧ (P.ah : ℝ) ≤ P.α :=
  powBelow_spec P.α_pos

private theorem one_le_g_base :
    1 ≤ (8 * (P.T : ℝ) * P.s / ((P.ah : ℝ) * Real.sqrt P.n)) ^ (1 / P.k : ℝ) := by
  have hT : (1 : ℝ) ≤ P.T := by exact_mod_cast Nat.two_pow_pos (ceilLog2 P.T₁)
  have hs : Real.sqrt P.n ≤ P.s := by
    have hkn : (P.n : ℝ) ≤ P.k * P.n :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (Nat.one_le_cast.mpr P.one_le_k)
    have hsq : Real.sqrt P.n ≤ Real.sqrt (P.k * P.n) := Real.sqrt_le_sqrt hkn
    linarith [P.pow_s.1, Real.sqrt_nonneg (P.k * P.n)]
  have hn_pos : (0 : ℝ) < P.n := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) P.two_le_n)
  have hah_pos : (0 : ℝ) < P.ah := (half_pos P.α_pos).trans P.pow_ah.1
  have hnum : (P.ah : ℝ) * Real.sqrt P.n ≤ 8 * (P.T : ℝ) * P.s := by
    have hah1 : (P.ah : ℝ) ≤ 1 := P.pow_ah.2.trans P.α_lt.le
    have hsn : 0 ≤ Real.sqrt P.n := Real.sqrt_nonneg _
    nlinarith
  exact Real.one_le_rpow ((one_le_div (by positivity)).mpr hnum) (by positivity)

theorem pow_g :
    (8 * (P.T : ℝ) * P.s / ((P.ah : ℝ) * Real.sqrt P.n)) ^ (1 / P.k : ℝ) ≤ P.g ∧
      (P.g : ℝ) < 2 * (8 * (P.T : ℝ) * P.s / ((P.ah : ℝ) * Real.sqrt P.n)) ^ (1 / P.k : ℝ) :=
  ⟨le_two_pow_ceilLog2 _, two_pow_ceilLog2_lt (lt_of_lt_of_le (by norm_num) P.one_le_g_base)⟩

/-- Definition 3.7: dyadic sandwich inequalities for `T`, `s`, `α̂`, and `g`. -/
theorem powers :
    (P.T₁ ≤ P.T ∧ (P.T : ℝ) < 2 * P.T₁) ∧
      (3 * Real.sqrt (P.k * P.n) ≤ P.s ∧ (P.s : ℝ) < 6 * Real.sqrt (P.k * P.n)) ∧
      (P.α / 2 < (P.ah : ℝ) ∧ (P.ah : ℝ) ≤ P.α) ∧
      ((8 * (P.T : ℝ) * P.s / ((P.ah : ℝ) * Real.sqrt P.n)) ^ (1 / P.k : ℝ) ≤ P.g ∧
        (P.g : ℝ) < 2 * (8 * (P.T : ℝ) * P.s / ((P.ah : ℝ) * Real.sqrt P.n)) ^ (1 / P.k : ℝ)) :=
  ⟨P.pow_T, P.pow_s, P.pow_ah, P.pow_g⟩

theorem e_top_pred : P.e P.k = P.ah * P.q / P.s ∧ P.e (P.k - 1) = P.e P.k / (8 * P.T * P.s) := by
  have hlt : ¬P.k ≤ P.k - 1 := by
    have := P.one_le_k
    omega
  simp [e, hlt]

theorem e_pred {i : ℕ} (h1 : 1 ≤ i) (hi : i < P.k) : P.e (i - 1) = P.g * P.e i := by
  have hsub : P.k - 1 - (i - 1) = P.k - 1 - i + 1 := by omega
  rw [e, e, ite_eq_right (by omega), ite_eq_right (by omega), hsub]
  ring

theorem κ_eq (i : ℕ) : P.κ = (P.e i / P.σ i) ^ 2 := by
  have hs_ne : (P.s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'
  have hah_pos : (0 : ℚ) < P.ah := by
    unfold ah powBelow
    positivity
  have he_ne : P.e i ≠ 0 := by
    have hq : (0 : ℚ) < P.q := by
      have := P.two_le_q
      exact Nat.cast_pos.mpr (by omega)
    have hT : (0 : ℚ) < P.T := Nat.cast_pos.mpr (Nat.two_pow_pos _)
    have hs : (0 : ℚ) < P.s := Nat.cast_pos.mpr (Nat.two_pow_pos _)
    have hg : (0 : ℚ) < P.g := Nat.cast_pos.mpr (Nat.two_pow_pos _)
    unfold e
    split_ifs <;> positivity
  rw [κ, σ]
  field_simp

theorem σ_top : P.σ P.k = P.ah * P.q := by
  have hs_ne : (P.s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'
  rw [σ, e, ite_eq_left le_rfl]
  field_simp

theorem σ_top_le : (P.σ P.k : ℝ) ≤ P.α * P.q := by
  rw [P.σ_top, Rat.cast_mul, Rat.cast_natCast]
  exact mul_le_mul_of_nonneg_right P.pow_ah.2 (Nat.cast_nonneg _)

/-! ### Equation (3.3), Equation (3.4), Equation (7.1), and thresholds -/

theorem R_le_M : P.R ≤ P.M := by
  have h1 : 11 * P.k * P.n ≤ 2 ^ 31 * (P.n * P.k) := by
    have hmul : P.k * P.n = P.n * P.k := Nat.mul_comm P.k P.n
    nlinarith
  exact h1.trans P.nk_le_M

theorem inv_M_le_κ : 1 / (P.M : ℚ) ≤ P.κ := by
  have hs2 : (P.s : ℝ) ^ 2 ≤ 36 * (P.k * P.n) := by
    have h := P.pow_s.2.le
    have hsq : (P.s : ℝ) ^ 2 ≤ (6 * Real.sqrt (P.k * P.n)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hsM : P.s ^ 2 ≤ P.M := by
    have hnat : P.s ^ 2 ≤ 36 * (P.k * P.n) := by exact_mod_cast hs2
    have hmul : P.k * P.n = P.n * P.k := Nat.mul_comm P.k P.n
    exact (hnat.trans (by nlinarith)).trans P.nk_le_M
  have hs_pos : (0 : ℚ) < (P.s : ℚ) ^ 2 := by
    have : 0 < P.s := Nat.two_pow_pos _
    positivity
  rw [κ]
  exact one_div_le_one_div_of_le hs_pos (by exact_mod_cast hsM)

theorem κ_mul_R_le : P.κ * P.R ≤ 11 / 9 := by
  have hs2 : 9 * ((P.k : ℝ) * P.n) ≤ (P.s : ℝ) ^ 2 := by
    have h := P.pow_s.1
    have hsq : (3 * Real.sqrt (P.k * P.n)) ^ 2 ≤ (P.s : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hq : 9 * ((P.k : ℚ) * P.n) ≤ (P.s : ℚ) ^ 2 := by exact_mod_cast hs2
  have hs_pos : (0 : ℚ) < (P.s : ℚ) ^ 2 := by
    have : 0 < P.s := Nat.two_pow_pos _
    positivity
  rw [κ, R, one_div, inv_mul_eq_div, div_le_div_iff₀ hs_pos (by norm_num)]
  cast_linarith

private theorem sqrt_nat_le_pow_pred {k : ℕ} (hk : 1 ≤ k) :
    Real.sqrt k ≤ (96 : ℝ) ^ (k - 1) := by
  have hkn : k ≤ 96 ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Nat.add_sub_cancel]
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ]
      have hpos : 1 ≤ 96 ^ m := Nat.one_le_pow _ _ (by norm_num)
      omega
  calc Real.sqrt k ≤ (k : ℝ) := sqrt_le_self_of_one_le (by exact_mod_cast hk)
    _ ≤ (96 : ℝ) ^ (k - 1) := by exact_mod_cast hkn

/-- Last inequality of Equation (3.3):
`γ ≤ 10 ^ 4 * T * √(k n) * (T / α) ^ (1 / k)`. -/
theorem γ_le :
    (P.γ : ℝ) ≤ 10 ^ 4 * P.T * Real.sqrt (P.k * P.n) * (P.T / P.α) ^ (1 / P.k : ℝ) := by
  have hkpos : (0 : ℝ) < P.k := Nat.cast_pos.mpr P.one_le_k
  have hnpos : (0 : ℝ) < P.n := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) P.two_le_n)
  have hTpos : (0 : ℝ) < P.T := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have hαpos : 0 < P.α := P.α_pos
  have hah_pos : (0 : ℝ) < P.ah := (half_pos hαpos).trans P.pow_ah.1
  have hbase : 8 * (P.T : ℝ) * P.s / ((P.ah : ℝ) * Real.sqrt P.n) ≤
      (96 : ℝ) ^ P.k * (P.T / P.α) := by
    have hs_lt := P.pow_s.2.le
    have hah_gt := P.pow_ah.1.le
    have hsqrt_mul : Real.sqrt (P.k * P.n) = Real.sqrt P.k * Real.sqrt P.n :=
      Real.sqrt_mul (by positivity) _
    have h96 : (96 : ℝ) * Real.sqrt P.k ≤ (96 : ℝ) ^ P.k := by
      have hstep :=
        mul_le_mul_of_nonneg_left (sqrt_nat_le_pow_pred P.one_le_k) (by norm_num : (0 : ℝ) ≤ 96)
      rwa [← pow_succ', Nat.sub_add_cancel P.one_le_k] at hstep
    calc 8 * (P.T : ℝ) * P.s / ((P.ah : ℝ) * Real.sqrt P.n)
        ≤ 8 * (P.T : ℝ) * (6 * Real.sqrt (P.k * P.n)) / ((P.α / 2) * Real.sqrt P.n) := by
          gcongr
      _ = 96 * Real.sqrt P.k * (P.T / P.α) := by
          rw [hsqrt_mul]
          have hsn : Real.sqrt P.n ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
          have hα : P.α ≠ 0 := P.α_pos.ne'
          field_simp
          ring
      _ ≤ (96 : ℝ) ^ P.k * (P.T / P.α) := by gcongr
  have hg_le : (P.g : ℝ) ≤ 192 * (P.T / P.α) ^ (1 / P.k : ℝ) := by
    have hrpow : (8 * (P.T : ℝ) * P.s / ((P.ah : ℝ) * Real.sqrt P.n)) ^ (1 / P.k : ℝ) ≤
        96 * (P.T / P.α) ^ (1 / P.k : ℝ) := by
      calc _ ≤ ((96 : ℝ) ^ P.k * (P.T / P.α)) ^ (1 / P.k : ℝ) :=
            Real.rpow_le_rpow (by positivity) hbase (by positivity)
        _ = ((96 : ℝ) ^ P.k) ^ (1 / P.k : ℝ) * (P.T / P.α) ^ (1 / P.k : ℝ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = 96 * (P.T / P.α) ^ (1 / P.k : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hkpos.ne',
              Real.rpow_one]
    linarith [P.pow_g.2]
  have hprod : (P.γ : ℝ) ≤ 9216 * P.T * Real.sqrt (P.k * P.n) * (P.T / P.α) ^ (1 / P.k : ℝ) := by
    rw [γ]
    push_cast
    calc 8 * (P.T : ℝ) * P.s * P.g
        ≤ 8 * (P.T : ℝ) * (6 * Real.sqrt (P.k * P.n)) * (192 * (P.T / P.α) ^ (1 / P.k : ℝ)) := by
          gcongr
          exact P.pow_s.2.le
      _ = 9216 * P.T * Real.sqrt (P.k * P.n) * (P.T / P.α) ^ (1 / P.k : ℝ) := by ring
  have hnn : 0 ≤ (P.T : ℝ) * Real.sqrt (P.k * P.n) * (P.T / P.α) ^ (1 / P.k : ℝ) := by positivity
  linarith

private theorem logb_eight_ms_pow :
    Real.logb 2 ((8 * P.ms * 2 ^ P.lg : ℕ) : ℝ) = 3 + Real.logb 2 (P.ms / P.eps) := by
  rw [P.logb_eq]
  push_cast
  have hms_ne : (P.ms : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.ms_pos.ne'
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by norm_num) hms_ne,
    Real.logb_two_pow, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_two_pow]
  push_cast
  ring

namespace Ok

theorem M_le (h : P.Ok) : P.M ≤ 2 ^ P.lg := by
  have heps := h.eps_le
  rw [eps, one_div_le_one_div (by positivity) (by exact_mod_cast Nat.two_pow_pos _)] at heps
  exact_mod_cast heps

theorem lgM_le (h : P.Ok) : P.lgM ≤ P.lg :=
  (Nat.pow_le_pow_iff_right one_lt_two).mp h.M_le

theorem rank_le (h : P.Ok) : 2 ^ 30 * (Real.logb 2 P.ms + P.lg) ≤ P.n := by
  have hr := h.rank
  have hC : (C₁ : ℝ) = 2 ^ 30 := by norm_num [C₁]
  rw [LargeRank, P.logb_eq, hC] at hr
  exact hr

theorem lg_le (h : P.Ok) : 2 ^ 30 * P.lg ≤ P.n := by
  have hms : 0 ≤ Real.logb 2 P.ms :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast P.ms_pos)
  have h1 : (2 ^ 30 * P.lg : ℝ) ≤ P.n := by nlinarith [h.rank_le]
  exact_mod_cast h1

theorem pow_le_n (h : P.Ok) : 2 ^ 35 ≤ P.n := by
  have h1 := h.lg_le
  have h2 := h.lgM_le
  have h3 := P.le_lgM
  omega

/-- First inequality of Equation (3.3): `T ≤ √n`. -/
theorem T_le (h : P.Ok) : (P.T : ℝ) ≤ Real.sqrt P.n := by
  have hsqrt : (2 : ℝ) ^ 17 ≤ Real.sqrt P.n := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have hpn := h.pow_le_n
    cast_linarith
  have hclog_n : (Nat.clog 2 P.n : ℝ) ≤ Real.sqrt P.n / 2 ^ 7 := by
    have hlog_sq : Real.log (Real.sqrt P.n) ≤ 17 * Real.log 2 + Real.sqrt P.n / 2 ^ 17 - 1 := by
      have hdiv : Real.log (Real.sqrt P.n / 2 ^ 17) ≤ Real.sqrt P.n / 2 ^ 17 - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at hdiv
      cast_linarith
    have hlogn : Real.log (P.n : ℝ) = 2 * Real.log (Real.sqrt P.n) := by
      rw [Real.log_sqrt (by positivity)]
      ring
    have h3 := nat_clog_two_le_three_log (n := P.n) (le_trans (by norm_num) h.pow_le_n)
    nlinarith [Real.log_two_lt_d9]
  have hclog_b : (Nat.clog 2 (8 * P.ms * 2 ^ P.lg) : ℝ) ≤ (2 + Real.sqrt P.n / 2 ^ 15) ^ 2 := by
    have h1 := nat_clog_two_le_logb_add_one (n := 8 * P.ms * 2 ^ P.lg)
      (Nat.mul_pos (Nat.mul_pos (by norm_num) P.ms_pos) (Nat.two_pow_pos _))
    rw [P.logb_eight_ms_pow, P.logb_eq] at h1
    have hrank := h.rank_le
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) P.n)]
  have hsqrt_b : Real.sqrt (Nat.clog 2 (8 * P.ms * 2 ^ P.lg)) ≤ 2 + Real.sqrt P.n / 2 ^ 15 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hclog_b⟩
  have hT := P.pow_T.2
  rw [T₁] at hT
  cast_linarith [P.lead_bounds.2]

/-- Second inequality of Equation (3.3): `exp (-n / 2) ≤ ε² / (8 m_*)`. -/
theorem exp_le (h : P.Ok) : Real.exp (-(P.n : ℝ) / 2) ≤ (P.eps : ℝ) ^ 2 / (8 * P.ms) := by
  have hms : (0 : ℝ) < P.ms := Nat.cast_pos.mpr P.ms_pos
  have hle : Real.log (8 * (P.ms : ℝ) * ((2 : ℝ) ^ P.lg) ^ 2) ≤ (P.n : ℝ) / 2 := by
    have hexp : Real.log (8 * (P.ms : ℝ) * ((2 : ℝ) ^ P.lg) ^ 2) =
        Real.log 2 * (3 + Real.logb 2 P.ms + 2 * P.lg) := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hms.ne',
        Real.log_pow, Real.log_pow, show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow,
        Real.logb, mul_add, mul_add, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
      push_cast
      ring
    rw [hexp]
    have hrank := h.rank_le
    have hpn := h.pow_le_n
    have hms_nn : 0 ≤ Real.logb 2 P.ms :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast P.ms_pos)
    cast_nlinarith [Real.log_two_lt_d9, Real.log_pos one_lt_two]
  have hneg : -(P.n : ℝ) / 2 ≤ -Real.log (8 * (P.ms : ℝ) * ((2 : ℝ) ^ P.lg) ^ 2) := by linarith
  calc Real.exp (-(P.n : ℝ) / 2)
      ≤ Real.exp (-Real.log (8 * (P.ms : ℝ) * ((2 : ℝ) ^ P.lg) ^ 2)) :=
        Real.exp_le_exp.mpr hneg
    _ = (8 * (P.ms : ℝ) * ((2 : ℝ) ^ P.lg) ^ 2)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
    _ = (P.eps : ℝ) ^ 2 / (8 * P.ms) := by
        rw [eps_real]
        field_simp

/-- Equation (3.3): all six standing parameter size inequalities. -/
theorem sizes (h : P.Ok) :
    (P.T : ℝ) ≤ Real.sqrt P.n ∧
      Real.exp (-(P.n : ℝ) / 2) ≤ (P.eps : ℝ) ^ 2 / (8 * P.ms) ∧
      P.R ≤ P.M ∧ 1 / (P.M : ℚ) ≤ P.κ ∧ P.κ * P.R ≤ 11 / 9 ∧
      (P.γ : ℝ) ≤ 10 ^ 4 * P.T * Real.sqrt (P.k * P.n) * (P.T / P.α) ^ (1 / P.k : ℝ) :=
  ⟨h.T_le, h.exp_le, P.R_le_M, P.inv_M_le_κ, P.κ_mul_R_le, P.γ_le⟩

end Ok

theorem e_mul_γi {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ P.k) :
    P.e i * P.γi i = 8 * P.T * P.σ (i - 1) := by
  have hs_ne : (P.s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'
  have hT_ne : (P.T : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'
  rcases hi.eq_or_lt with rfl | hlt
  · rw [σ, γi, e, e, ite_eq_left le_rfl, ite_eq_left le_rfl, ite_eq_right (by omega), Nat.sub_self,
      pow_zero, mul_one]
    push_cast
    field_simp
  · rw [σ, γi, ite_eq_right (by omega), P.e_pred h1 hlt, γ]
    push_cast
    ring

private theorem e_mul_γ {i : ℕ} (hi : i < P.k) : P.e i * P.γ = P.e P.k * P.g ^ (P.k - i) := by
  have hs_ne : (P.s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'
  have hT_ne : (P.T : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'
  have hsub : P.k - i = P.k - 1 - i + 1 := by omega
  rw [e, e, ite_eq_right (by omega), ite_eq_left le_rfl, γ, hsub, pow_succ]
  push_cast
  field_simp

theorem le_e_zero_mul_γ : 8 * (P.q : ℝ) * P.T / Real.sqrt P.n ≤ (P.e 0 * P.γ : ℚ) := by
  have hk_ne : P.k ≠ 0 := Nat.pos_iff_ne_zero.mp P.one_le_k
  have hn_pos : (0 : ℝ) < P.n := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) P.two_le_n)
  have hsn : Real.sqrt P.n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hs_ne : (P.s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'
  have hah_pos : (0 : ℝ) < P.ah := (half_pos P.α_pos).trans P.pow_ah.1
  have he_top : (P.e P.k : ℝ) = P.ah * P.q / P.s := by simp [e]
  calc 8 * (P.q : ℝ) * P.T / Real.sqrt P.n
      = (P.ah * P.q / P.s) * (8 * P.T * P.s / (P.ah * Real.sqrt P.n)) := by field_simp
    _ = (P.e P.k : ℝ) *
          ((8 * (P.T : ℝ) * P.s / ((P.ah : ℝ) * Real.sqrt P.n)) ^ (1 / P.k : ℝ)) ^ P.k := by
        rw [he_top, one_div, Real.rpow_inv_natCast_pow (by positivity) hk_ne]
    _ ≤ (P.e P.k : ℝ) * (P.g : ℝ) ^ P.k := by
        have he_nn : 0 ≤ (P.e P.k : ℝ) := by
          rw [he_top]
          positivity
        gcongr
        exact P.pow_g.1
    _ = (P.e 0 * P.γ : ℚ) := by
        have h0 := P.e_mul_γ P.one_le_k
        rw [Nat.sub_zero] at h0
        exact_mod_cast h0.symm

theorem e_top_le (i : ℕ) : P.e P.k ≤ P.e i * P.γi i := by
  rcases le_or_gt P.k i with hge | hlt
  · rw [e, e, ite_eq_left le_rfl, ite_eq_left hge, γi, ite_eq_left hge]
    simp
  · have hg1 : (1 : ℚ) ≤ P.g := by exact_mod_cast Nat.two_pow_pos (ceilLog2 _)
    have he_pos : (0 : ℚ) ≤ P.e P.k := by
      have hah : (0 : ℚ) < P.ah := by
        unfold ah powBelow
        positivity
      have hs : (0 : ℚ) < P.s := Nat.cast_pos.mpr (Nat.two_pow_pos _)
      rw [e, ite_eq_left le_rfl]
      positivity
    rw [γi, ite_eq_right (by omega), P.e_mul_γ hlt]
    exact le_mul_of_one_le_right he_pos (one_le_pow₀ hg1)

/-- Equation (3.4): width recurrence, bottom-level lower bound, and `F` ratios. -/
theorem Ok.widths (h : P.Ok) :
    (∀ i, 1 ≤ i → i ≤ P.k → P.e i * P.γi i = 8 * P.T * P.σ (i - 1)) ∧
      8 * (P.q : ℝ) * P.T / Real.sqrt P.n ≤ (P.e 0 * P.γ : ℚ) ∧
      ∀ i, P.e P.k ≤ P.e i * P.γi i ∧
        P.F / ((P.e i * P.γi i : ℚ) : ℝ) ≤ 36 * Real.sqrt (P.k * P.n) / P.α := by
  refine ⟨fun _ => P.e_mul_γi, P.le_e_zero_mul_γ, fun i => ⟨P.e_top_le i, ?_⟩⟩
  have hα_pos : 0 < P.α := P.α_pos
  have hah_pos : (0 : ℝ) < P.ah := (half_pos hα_pos).trans P.pow_ah.1
  have hq_pos : (0 : ℝ) < P.q := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) P.two_le_q)
  have hn_pos : (0 : ℝ) < P.n := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) P.two_le_n)
  have hs_pos : (0 : ℝ) < P.s := Nat.cast_pos.mpr (Nat.two_pow_pos _)
  have he_top : (P.e P.k : ℝ) = P.ah * P.q / P.s := by simp [e]
  have he_pos : (0 : ℝ) < P.e P.k := by
    rw [he_top]
    positivity
  calc P.F / ((P.e i * P.γi i : ℚ) : ℝ)
      ≤ P.F / (P.e P.k : ℝ) := by
        gcongr
        · unfold F
          positivity
        · exact_mod_cast P.e_top_le i
    _ = 3 * (P.s : ℝ) / P.ah * (P.T / Real.sqrt P.n) := by
        rw [he_top, F]
        have hsn : Real.sqrt P.n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        field_simp
    _ ≤ 3 * (P.s : ℝ) / P.ah :=
        mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr h.T_le)
    _ ≤ 3 * (6 * Real.sqrt (P.k * P.n)) / (P.α / 2) := by
        gcongr
        · exact P.pow_s.2.le
        · exact P.pow_ah.1.le
    _ = 36 * Real.sqrt (P.k * P.n) / P.α := by ring

private theorem le_two_pow_h : 200 * (P.n : ℝ) * P.k / P.α ≤ (2 : ℝ) ^ P.h := by
  have h1 : Real.logb 2 (200 * (P.n : ℝ) * P.k / P.α) ≤ P.h := Nat.le_ceil _
  have hpos : 0 < 200 * (P.n : ℝ) * P.k / P.α := by
    have hn : (0 : ℝ) < P.n := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) P.two_le_n)
    have hk : (0 : ℝ) < P.k := Nat.cast_pos.mpr P.one_le_k
    have := P.α_pos
    positivity
  rw [← Real.rpow_natCast]
  exact (Real.logb_le_iff_le_rpow one_lt_two hpos).mp h1

/-- Equation (7.1): coarse scale exponent bounds `8 ≤ h`, `n ≤ 2 ^ h`, and
`4 F / (e_i γ_i) ≤ 2 ^ h`. -/
theorem Ok.h_spec (h : P.Ok) :
    8 ≤ P.h ∧ P.n ≤ 2 ^ P.h ∧
      ∀ i, 4 * P.F / ((P.e i * P.γi i : ℚ) : ℝ) ≤ (2 : ℝ) ^ P.h := by
  have hpow := P.le_two_pow_h
  have hn : (2 : ℝ) ≤ P.n := Nat.ofNat_le_cast.mpr P.two_le_n
  have hk : (1 : ℝ) ≤ P.k := Nat.one_le_cast.mpr P.one_le_k
  have hα := P.α_lt
  have hα0 := P.α_pos
  refine ⟨?_, ?_, fun i => ?_⟩
  · have h256 : (2 : ℝ) ^ (8 : ℕ) ≤ (2 : ℝ) ^ P.h := by
      have : (256 : ℝ) ≤ 200 * (P.n : ℝ) * P.k / P.α := by
        rw [le_div_iff₀ hα0]
        nlinarith
      linarith
    have : 2 ^ 8 ≤ 2 ^ P.h := by exact_mod_cast h256
    exact (Nat.pow_le_pow_iff_right one_lt_two).mp this
  · have hle : (P.n : ℝ) ≤ (2 : ℝ) ^ P.h := by
      have : (P.n : ℝ) ≤ 200 * (P.n : ℝ) * P.k / P.α := by
        rw [le_div_iff₀ hα0]
        nlinarith
      exact this.trans hpow
    exact_mod_cast hle
  · have hrat := (h.widths.2.2 i).2
    have hnk : (1 : ℝ) ≤ P.n * P.k := by nlinarith
    have hsq : Real.sqrt ((P.k : ℝ) * P.n) ≤ P.n * P.k := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      nlinarith
    calc 4 * P.F / ((P.e i * P.γi i : ℚ) : ℝ)
        = 4 * (P.F / ((P.e i * P.γi i : ℚ) : ℝ)) := by ring
      _ ≤ 4 * (36 * Real.sqrt (P.k * P.n) / P.α) := by gcongr
      _ = 144 * Real.sqrt (P.k * P.n) / P.α := by ring
      _ ≤ 200 * ((P.n : ℝ) * P.k) / P.α := by
          gcongr
          nlinarith
      _ = 200 * (P.n : ℝ) * P.k / P.α := by ring
      _ ≤ (2 : ℝ) ^ P.h := hpow

theorem h_le_M : P.h ≤ P.M := by
  have hn : (2 : ℝ) ≤ P.n := Nat.ofNat_le_cast.mpr P.two_le_n
  have hk : (1 : ℝ) ≤ P.k := Nat.one_le_cast.mpr P.one_le_k
  have hsplit : Real.logb 2 (200 * (P.n : ℝ) * P.k / P.α) =
      Real.logb 2 (50 * (P.n * P.k)) + Real.logb 2 (4 / P.α) := by
    have hα : 0 < P.α := P.α_pos
    rw [← Real.logb_mul (by positivity) (by positivity)]
    congr 1
    ring
  have h50 : Real.logb 2 (50 * ((P.n : ℝ) * P.k)) ≤ 50 * (P.n * P.k) := by
    have h2 := logb_two_le_two_mul_log (x := 50 * ((P.n : ℝ) * P.k)) (by nlinarith)
    have hlog50 : Real.log (50 * ((P.n : ℝ) * P.k)) ≤ 25 * (P.n * P.k) := by
      have hsub := Real.log_le_sub_one_of_pos (x := 25 * ((P.n : ℝ) * P.k)) (by positivity)
      rw [show 50 * ((P.n : ℝ) * P.k) = 2 * (25 * (P.n * P.k)) by ring,
        Real.log_mul two_ne_zero (by positivity)]
      linarith [Real.log_two_lt_d9]
    linarith
  have hle_M : Real.logb 2 (200 * (P.n : ℝ) * P.k / P.α) ≤ P.M := by
    rw [hsplit]
    have hM := P.le_M.1
    have hC : (C₁ : ℝ) = 2 ^ 30 := by norm_num [C₁]
    rw [hC, mul_assoc (2 ^ 30 : ℝ)] at hM
    have hnk : (2 : ℝ) ≤ P.n * P.k := by nlinarith
    have hlog := P.two_le_logb_four_div
    nlinarith
  exact Nat.ceil_le.mpr hle_M

theorem Fine.eps_eq (h : P.Fine) : P.eps = 1 / (P.M : ℚ) ^ (22 * P.k) := by
  rw [eps, h, M, Nat.cast_pow, ← pow_mul, mul_comm (22 * P.k)]
  norm_cast

private theorem threshold_of_le {a : ℕ} (h : 2 * (a + 1) + 14 * P.lgM ≤ P.lg) :
    P.Threshold (1 / 2 / 2 ^ a) := by
  refine ⟨⟨a + 1, by omega, ?_⟩, ?_⟩
  · rw [pow_succ']
    ring
  · rw [eps, M]
    have hpow : (2 : ℚ) ^ (2 * (a + 1) + 14 * P.lgM) ≤ (2 : ℚ) ^ P.lg :=
      pow_le_pow_right₀ one_le_two h
    refine (one_div_le_one_div_of_le (by positivity) hpow).trans_eq ?_
    push_cast
    rw [div_div, ← pow_succ', one_div_pow, div_div, ← pow_mul, ← pow_mul, ← pow_add]
    congr 2
    ring

/-- Section 6.2: every first-reduction threshold `θf l` (`1 ≤ l`) satisfies `Threshold`. -/
theorem Fine.threshold (h : P.Fine) {l : ℕ} (hl : 1 ≤ l) : P.Threshold (P.θf l) := by
  rw [θf, M, Nat.cast_pow, ← pow_mul]
  refine P.threshold_of_le ?_
  rw [h]
  have hsub : P.k - l + 1 ≤ P.k := by
    have := P.one_le_k
    omega
  have h32 := P.le_lgM
  nlinarith

theorem Coarse.eps_eq (h : P.Coarse) : P.eps = 1 / ((P.M : ℚ) ^ 20 * (P.W : ℚ) ^ (2 * P.k)) := by
  rw [eps, h, M, W, pow_add]
  push_cast
  rw [← pow_mul, ← pow_mul, mul_comm P.lgM 20, mul_comm P.lgW (2 * P.k)]

/-- Section 7.3: every second-reduction threshold `θc l` satisfies `Threshold` and
`ε ≤ η_l² / M ^ 20`. -/
theorem Coarse.threshold (h : P.Coarse) (l : ℕ) :
    P.Threshold (P.θc l) ∧ P.eps ≤ P.η l ^ 2 / (P.M : ℚ) ^ 20 := by
  constructor
  · rw [θc, W, Nat.cast_pow, ← pow_mul]
    refine P.threshold_of_le ?_
    rw [h]
    have hsub := Nat.sub_le P.k l
    have h32 := P.le_lgM
    nlinarith
  · have hW1 : (1 : ℚ) ≤ P.W := by exact_mod_cast Nat.two_pow_pos P.lgW
    have hWpow : (P.W : ℚ) ^ (2 * (P.k - (l - 1))) ≤ (P.W : ℚ) ^ (2 * P.k) :=
      pow_le_pow_right₀ hW1 (by omega)
    rw [h.eps_eq, η, θc]
    have hMpos : (0 : ℚ) < (P.M : ℚ) ^ 20 := by
      have : 0 < P.M := Nat.two_pow_pos _
      positivity
    have hWpos : (0 : ℚ) < (P.W : ℚ) ^ (2 * (P.k - (l - 1))) := by positivity
    have hstep : 1 / ((P.M : ℚ) ^ 20 * (P.W : ℚ) ^ (2 * P.k)) ≤
        1 / ((P.M : ℚ) ^ 20 * (P.W : ℚ) ^ (2 * (P.k - (l - 1)))) :=
      one_div_le_one_div_of_le (mul_pos hMpos hWpos) (mul_le_mul_of_nonneg_left hWpow hMpos.le)
    refine hstep.trans_eq ?_
    have hWne : (P.W : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'
    have hMne : (P.M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.two_pow_pos _).ne'
    rw [pow_mul']
    field_simp

/-! ### Section 8 logarithmic budgets and running-time bounds -/

private theorem logb_ms_le : Real.logb 2 P.ms ≤ 14 + 8 * Real.log (P.m * P.p) := by
  have hms : (P.ms : ℝ) ≤ ((P.m : ℝ) * P.p) ^ 4 * (2 : ℝ) ^ (14 : ℕ) := by
    have h := P.ms_le
    cast_linarith
  have h1 := Real.logb_le_logb_add_of_le_mul_pow one_lt_two (Nat.cast_pos.mpr P.ms_pos) hms
  have hmp : (1 : ℝ) ≤ (P.m : ℝ) * P.p := by exact_mod_cast Nat.mul_pos P.one_le_m P.one_le_p
  rw [Real.logb_pow] at h1
  cast_linarith [logb_two_le_two_mul_log hmp]

private theorem one_le_log_four_div : 1 ≤ Real.log (4 / P.α) := by
  refine (Cslib.ForMathlib.Real.one_lt_log_of_three_le ?_).le
  rw [le_div_iff₀ P.α_pos]
  linarith [P.α_lt]

private theorem one_le_log_nk_log_four_div :
    1 ≤ Real.log ((P.n : ℝ) * P.k * Real.log (4 / P.α)) := by
  have hlog4 : 2 * Real.log 2 ≤ Real.log (4 / P.α) := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ 4 / P.α := by
      rw [le_div_iff₀ P.α_pos]
      nlinarith [P.α_lt]
    have h := Real.log_le_log (by positivity) h4
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hnk := P.two_le_nk
  have hprod : Real.exp 1 ≤ (P.n : ℝ) * P.k * Real.log (4 / P.α) := by
    have h4l : 4 * Real.log 2 ≤ (P.n : ℝ) * P.k * Real.log (4 / P.α) := by
      nlinarith [Real.log_pos one_lt_two]
    linarith [Real.log_two_gt_d9, Real.exp_one_lt_d9]
  exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hprod)).mpr hprod

private theorem lgM_le_log :
    (P.lgM : ℝ) ≤ 34 * Real.log (P.n * P.k * Real.log (4 / P.α)) := by
  have hM : ((2 : ℝ) ^ P.lgM) < 2 * (2 ^ 30 * (P.n : ℝ) * P.k * Real.logb 2 (4 / P.α)) := by
    have h := P.le_M.2
    have hC : (C₁ : ℝ) = 2 ^ 30 := by norm_num [C₁]
    rw [M, hC] at h
    push_cast at h
    exact h
  have h4 : (1 : ℝ) ≤ 4 / P.α := by
    rw [le_div_iff₀ P.α_pos]
    linarith [P.α_lt]
  have hlog2 := logb_two_le_two_mul_log h4
  have hM2 : ((2 : ℝ) ^ P.lgM) ≤ ((P.n : ℝ) * P.k * Real.log (4 / P.α)) * (2 : ℝ) ^ (32 : ℕ) := by
    have hnk : (0 : ℝ) ≤ (P.n : ℝ) * P.k := by positivity
    nlinarith
  have hlogb := Real.logb_le_logb_add_of_le_mul_pow one_lt_two (by positivity) hM2
  rw [Real.logb_two_pow] at hlogb
  have h1 := P.one_le_log_nk_log_four_div
  have hge1 : (1 : ℝ) ≤ (P.n : ℝ) * P.k * Real.log (4 / P.α) := by
    nlinarith [P.two_le_nk, P.one_le_log_four_div]
  have h2 := logb_two_le_two_mul_log hge1
  cast_linarith

private theorem three_le_logb_four_nk :
    3 ≤ Real.logb 2 (4 * (P.n : ℝ) * P.k / P.α) := by
  have h8 : (2 : ℝ) ^ (3 : ℕ) ≤ 4 * (P.n : ℝ) * P.k / P.α := by
    rw [le_div_iff₀ P.α_pos]
    have hn' : (2 : ℝ) ≤ P.n := Nat.ofNat_le_cast.mpr P.two_le_n
    have hk' : (1 : ℝ) ≤ P.k := Nat.one_le_cast.mpr P.one_le_k
    nlinarith [P.α_lt]
  have h := Real.logb_le_logb_of_le one_lt_two (by positivity) h8
  rwa [Real.logb_two_pow] at h

private theorem lgW_le_log :
    (P.lgW : ℝ) ≤ 129 * Real.log (Real.logb 2 (4 * (P.n : ℝ) * P.k / P.α)) := by
  have h3 := P.three_le_logb_four_nk
  have h1 := (Cslib.ForMathlib.Real.one_lt_log_of_three_le h3).le
  have hα_pos : 0 < P.α := P.α_pos
  have hk_pos : (0 : ℝ) < P.k := Nat.cast_pos.mpr P.one_le_k
  have hn_pos : (0 : ℝ) < P.n := Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) P.two_le_n)
  have hsplit : Real.logb 2 (200 * (P.n : ℝ) * P.k / P.α) =
      Real.logb 2 50 + Real.logb 2 (4 * (P.n : ℝ) * P.k / P.α) := by
    rw [← Real.logb_mul (by norm_num) (by positivity)]
    congr 1
    ring
  have hlog50_nn : 0 ≤ Real.logb 2 50 := Real.logb_nonneg one_lt_two (by norm_num)
  have hh_pos : 0 < P.h := Nat.ceil_pos.mpr (by linarith)
  have hh_le : (P.h : ℝ) ≤ 4 * Real.logb 2 (4 * (P.n : ℝ) * P.k / P.α) := by
    have h50 : Real.logb 2 50 ≤ 6 := by
      have h := Real.logb_le_logb_of_le one_lt_two (by norm_num)
        (show (50 : ℝ) ≤ 2 ^ (6 : ℕ) by norm_num)
      rwa [Real.logb_two_pow] at h
    have hceil : (P.h : ℝ) < Real.logb 2 (200 * (P.n : ℝ) * P.k / P.α) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    linarith
  have hC2_pos : 0 < C₂ := by
    unfold C₂
    positivity
  have hclog := nat_clog_two_le_logb_add_one (n := C₂ * P.h ^ 12)
    (Nat.mul_pos hC2_pos (pow_pos hh_pos 12))
  have hlogW : Real.logb 2 ((C₂ * P.h ^ 12 : ℕ) : ℝ) = 80 + 12 * Real.logb 2 P.h := by
    push_cast
    rw [C₂, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_mul (by positivity) (by positivity), Real.logb_two_pow, Real.logb_pow]
    norm_num
  have hlogh : Real.logb 2 P.h ≤ 2 + Real.logb 2 (Real.logb 2 (4 * (P.n : ℝ) * P.k / P.α)) := by
    have h := Real.logb_le_logb_add_of_le_mul_pow one_lt_two (Nat.cast_pos.mpr hh_pos)
      (by linarith : (P.h : ℝ) ≤ Real.logb 2 (4 * (P.n : ℝ) * P.k / P.α) * (2 : ℝ) ^ (2 : ℕ))
    cast_linarith
  have hloglog :=
    logb_two_le_two_mul_log (by linarith : (1 : ℝ) ≤ Real.logb 2 (4 * P.n * P.k / P.α))
  unfold lgW
  linarith

/-- Section 8: `log₂(m_* / ε) ≤ 1000 λ` for the first reduction. -/
theorem Fine.logb_le (h : P.Fine) :
    Real.logb 2 (P.ms / P.eps) ≤
      1000 * (P.k * Real.log (P.n * P.k * Real.log (4 / P.α)) + Real.log (P.m * P.p)) := by
  have h1 := P.one_le_log_nk_log_four_div
  have hk' : (1 : ℝ) ≤ P.k := Nat.one_le_cast.mpr P.one_le_k
  have hmp : 0 ≤ Real.log ((P.m : ℝ) * P.p) :=
    Real.log_nonneg (by exact_mod_cast Nat.mul_pos P.one_le_m P.one_le_p)
  have hlg : (P.lg : ℝ) = 22 * P.k * P.lgM := by exact_mod_cast h
  have hlgM := P.lgM_le_log
  rw [P.logb_eq, hlg]
  nlinarith [P.logb_ms_le]

/-- Section 8: `log₂(m_* / ε) ≤ 1000 λ` for the second reduction. -/
theorem Coarse.logb_le (h : P.Coarse) :
    Real.logb 2 (P.ms / P.eps) ≤
      1000 * (Real.log (P.n * P.k * Real.log (4 / P.α)) +
        P.k * Real.log (Real.logb 2 (4 * P.n * P.k / P.α)) + Real.log (P.m * P.p)) := by
  have h1 := P.one_le_log_nk_log_four_div
  have h2 : 1 ≤ Real.log (Real.logb 2 (4 * (P.n : ℝ) * P.k / P.α)) :=
    (Cslib.ForMathlib.Real.one_lt_log_of_three_le P.three_le_logb_four_nk).le
  have hk' : (1 : ℝ) ≤ P.k := Nat.one_le_cast.mpr P.one_le_k
  have hmp : 0 ≤ Real.log ((P.m : ℝ) * P.p) :=
    Real.log_nonneg (by exact_mod_cast Nat.mul_pos P.one_le_m P.one_le_p)
  have hlg : (P.lg : ℝ) = 20 * P.lgM + 2 * P.k * P.lgW := by exact_mod_cast h
  rw [P.logb_eq, hlg]
  nlinarith [P.logb_ms_le, P.lgM_le_log, P.lgW_le_log]

/-- Section 8: `T ≤ (168 + 2 A) (lnLead sharp n + √l)` whenever `log₂(m_* / ε) ≤ A l`. -/
theorem T_le {A : ℕ} {l : ℝ} (h : Real.logb 2 (P.ms / P.eps) ≤ A * l) :
    (P.T : ℝ) ≤ (168 + 2 * (A : ℝ)) * (lnLead P.sharp P.n + Real.sqrt l) := by
  have hms10 : 10 < Real.logb 2 (P.ms / P.eps) := by
    have hcs : 4 ≤ P.cs := Nat.mul_le_mul (Nat.mul_le_mul_left 4 P.one_le_m) P.one_le_p
    have hclog : 7 ≤ Nat.clog 2 (16 * (P.cs + 2)) :=
      (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega)
    have hrs : 224 ≤ P.rs :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 32 (one_le_pow₀ P.one_le_p)) hclog
    have hms_gt : 2 ^ 10 < P.ms := lt_of_lt_of_le (by norm_num : 2 ^ 10 < 5 * 224 * 1)
      (Nat.mul_le_mul (Nat.mul_le_mul (by omega) hrs) P.one_le_m)
    have hlt := Real.logb_lt_logb one_lt_two (by positivity)
      (by exact_mod_cast hms_gt : (2 : ℝ) ^ (10 : ℕ) < P.ms)
    rw [Real.logb_two_pow, Nat.cast_ofNat] at hlt
    rw [P.logb_eq]
    linarith [Nat.cast_nonneg (α := ℝ) P.lg]
  have hl_pos : 0 < l := by nlinarith [Nat.cast_nonneg (α := ℝ) A]
  have hlead : (P.lead : ℝ) ≤ 84 * lnLead P.sharp P.n := by
    rcases eq_or_lt_of_le P.two_le_n with hn2 | hn3
    · have hlog2_le : Real.log 2 ≤ lnLead P.sharp 2 := by
        cases P.sharp
        · simp [lnLead]
        · have hsq : Real.log 2 ≤ Real.sqrt (Real.log 2) :=
            Real.le_sqrt_of_sq_le (by nlinarith [Real.log_pos one_lt_two, Real.log_two_lt_one])
          simpa [lnLead] using hsq
      have hlb : P.lead ≤ 20 * (Nat.clog 2 2 + 1) := hn2 ▸ P.lead_bounds.2
      rw [show Nat.clog 2 2 = 1 by decide] at hlb
      rw [← hn2]
      cast_linarith [Real.log_two_gt_d9]
    · have hclog_n := nat_clog_two_le_three_log (by omega : 2 ≤ P.n)
      have hlogn : 1 ≤ Real.log (P.n : ℝ) :=
        (Cslib.ForMathlib.Real.one_lt_log_of_three_le (by exact_mod_cast hn3)).le
      unfold lead lnLead
      cases P.sharp
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.cond_false]
        cast_linarith
      · simp only [↓reduceIte, Bool.cond_true]
        have hceil := Nat.ceil_lt_add_one (Real.sqrt_nonneg ((200 * (Nat.clog 2 P.n + 1) : ℕ) : ℝ))
        have hsq : Real.sqrt ((200 * (Nat.clog 2 P.n + 1) : ℕ) : ℝ) ≤
            30 * Real.sqrt (Real.log P.n) :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by
            rw [mul_pow, Real.sq_sqrt (by linarith)]
            cast_linarith⟩
        linarith [Real.one_le_sqrt.mpr hlogn]
  have hclog_b :
      (Nat.clog 2 (8 * P.ms * 2 ^ P.lg) : ℝ) ≤ (((A : ℝ) + 2) / 2 * Real.sqrt l) ^ 2 := by
    have h1 := nat_clog_two_le_logb_add_one (n := 8 * P.ms * 2 ^ P.lg)
      (Nat.mul_pos (Nat.mul_pos (by norm_num) P.ms_pos) (Nat.two_pow_pos _))
    rw [P.logb_eight_ms_pow] at h1
    rw [mul_pow, Real.sq_sqrt hl_pos.le]
    nlinarith [sq_nonneg ((A : ℝ) - 2)]
  have hlead_nn : 0 ≤ lnLead P.sharp P.n := by
    cases P.sharp <;> simp [lnLead, Real.log_natCast_nonneg, Real.sqrt_nonneg]
  calc (P.T : ℝ) ≤ 2 * (P.lead + Real.sqrt (Nat.clog 2 (8 * P.ms * 2 ^ P.lg))) := P.pow_T.2.le
    _ ≤ 2 * (84 * lnLead P.sharp P.n + ((A : ℝ) + 2) / 2 * Real.sqrt l) := by
        gcongr
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hclog_b⟩
    _ ≤ (168 + 2 * (A : ℝ)) * (lnLead P.sharp P.n + Real.sqrt l) := by
        nlinarith [Real.sqrt_nonneg l, Nat.cast_nonneg (α := ℝ) A]

private theorem two_rpow_mul_le_pow {A u : ℕ} {l : ℝ} (hnn : 0 ≤ (A : ℝ) * l)
    (hu : Real.exp l ≤ u) : (2 : ℝ) ^ ((A : ℝ) * l) ≤ (u : ℝ) ^ A :=
  calc (2 : ℝ) ^ ((A : ℝ) * l) ≤ Real.exp ((A : ℝ) * l) := by
        rw [Real.rpow_def_of_pos two_pos]
        exact Real.exp_le_exp.mpr (by nlinarith [Real.log_two_lt_one])
    _ = Real.exp l ^ A := by rw [Real.exp_natCast_mul]
    _ ≤ (u : ℝ) ^ A := pow_le_pow_left₀ (Real.exp_pos l).le hu A

/-- Section 8: `m_* / ε ≤ u ^ A` whenever `log₂(m_* / ε) ≤ A l` and `exp l ≤ u`. -/
theorem budget_le {A u : ℕ} {l : ℝ} (h : Real.logb 2 (P.ms / P.eps) ≤ A * l)
    (hu : Real.exp l ≤ u) : P.ms * 2 ^ P.lg ≤ u ^ A := by
  have hpos : (0 : ℝ) < (P.ms * 2 ^ P.lg : ℕ) := by
    have := P.ms_pos
    positivity
  have hge1 : (1 : ℝ) ≤ (P.ms * 2 ^ P.lg : ℕ) := by
    exact_mod_cast Nat.mul_pos P.ms_pos (Nat.two_pow_pos P.lg)
  have hlogb : Real.logb 2 ((P.ms * 2 ^ P.lg : ℕ) : ℝ) ≤ A * l := by
    rw [P.logb_eq] at h
    push_cast
    rw [Real.logb_mul (Nat.cast_ne_zero.mpr P.ms_pos.ne') (by positivity), Real.logb_two_pow]
    exact h
  have hnn : 0 ≤ (A : ℝ) * l := (Real.logb_nonneg one_lt_two hge1).trans hlogb
  have hreal : ((P.ms * 2 ^ P.lg : ℕ) : ℝ) ≤ (u : ℝ) ^ A :=
    ((Real.logb_le_iff_le_rpow one_lt_two hpos).mp hlogb).trans (two_rpow_mul_le_pow hnn hu)
  exact_mod_cast hreal

/-- Section 8: `m_* / ε ≤ u` bounds `1 / ε`, `1 / ε³`, and `m_*` by `u ^ 3`. -/
theorem counts_le {u : ℕ} (h : P.ms * 2 ^ P.lg ≤ u) :
    2 ^ P.lg ≤ u ^ 3 ∧ 2 ^ (3 * P.lg) ≤ u ^ 3 ∧ P.ms ≤ u ^ 3 := by
  have h1 : 2 ^ P.lg ≤ u := (Nat.le_mul_of_pos_left _ P.ms_pos).trans h
  have h2 : P.ms ≤ u := (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos P.lg)).trans h
  have hu : 1 ≤ u := (Nat.two_pow_pos P.lg).trans_le h1
  have hu3 : u ≤ u ^ 3 := Nat.le_self_pow (by norm_num) u
  refine ⟨h1.trans hu3, ?_, h2.trans hu3⟩
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left h1 3

/-- If `LargeRank` fails and `log₂(m_* / ε) ≤ A l`, then `n ≤ (C₁ A) l`. -/
theorem rank_le_of_small {A : ℕ} {l : ℝ} (hsmall : ¬P.LargeRank)
    (h : Real.logb 2 (P.ms / P.eps) ≤ A * l) : (P.n : ℝ) ≤ (C₁ * A : ℕ) * l := by
  have hlt : (P.n : ℝ) < C₁ * Real.logb 2 (P.ms / P.eps) := not_le.mp hsmall
  calc (P.n : ℝ) ≤ C₁ * Real.logb 2 (P.ms / P.eps) := hlt.le
    _ ≤ C₁ * (A * l) := by gcongr
    _ = (C₁ * A : ℕ) * l := by rw [Nat.cast_mul, mul_assoc]

end ReductionParams

/-- If `n ≤ A l` and `exp l ≤ u`, then `2 ^ n ≤ u ^ A`. -/
theorem two_pow_le_pow {n A u : ℕ} {l : ℝ} (h : (n : ℝ) ≤ A * l) (hu : Real.exp l ≤ u) :
    2 ^ n ≤ u ^ A := by
  have hnn : 0 ≤ (A : ℝ) * l := (Nat.cast_nonneg n).trans h
  have hreal : ((2 ^ n : ℕ) : ℝ) ≤ (u : ℝ) ^ A := by
    calc ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ ((A : ℝ) * l) := Real.rpow_le_rpow_of_exponent_le one_le_two h
      _ ≤ (u : ℝ) ^ A := ReductionParams.two_rpow_mul_le_pow hnn hu
  exact_mod_cast hreal

/-! ### Fixed-`k` and growing-`k` approximation-factor bounds (Section 8) -/

/-- Approximation factor for fixed `k` (Corollaries 1.4(a) and 8.4):
`√n (√(k n) (ln n + √(k y)) ((ln n + √(k y)) / α)^(1/k)) ≤ 192 k⁴ n^(1 + 1/k) (ln n)^(1 + 2/k)`. -/
theorem factor_fixed {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) {α y : ℝ} (hα : 0 < α)
    (h : 1 / α ≤ 48 * k * n * Real.log n) (hy : y ≤ Real.log n) :
    Real.sqrt n * (Real.sqrt (k * n) * (Real.log n + Real.sqrt (k * y)) *
      ((Real.log n + Real.sqrt (k * y)) / α) ^ (1 / k : ℝ)) ≤
      192 * k ^ 4 * (n : ℝ) ^ (1 + 1 / k : ℝ) * Real.log n ^ (1 + 2 / k : ℝ) := by
  have hlog : 1 ≤ Real.log (n : ℝ) :=
    (Cslib.ForMathlib.Real.one_lt_log_of_three_le (by exact_mod_cast hn)).le
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hn' : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hsum : Real.log n + Real.sqrt (k * y) ≤ 2 * k * Real.log n := by
    have hky : (k : ℝ) * y ≤ k * Real.log n := by nlinarith
    have hkl : (1 : ℝ) ≤ k * Real.log n := by nlinarith
    have hsq : Real.sqrt (k * y) ≤ k * Real.log n :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    nlinarith
  have hdiv : (Real.log n + Real.sqrt (k * y)) / α ≤ 96 * k ^ 2 * n * Real.log n ^ 2 := by
    calc (Real.log n + Real.sqrt (k * y)) / α
        = (Real.log n + Real.sqrt (k * y)) * (1 / α) := by ring
      _ ≤ (2 * k * Real.log n) * (48 * k * n * Real.log n) := by gcongr
      _ = 96 * k ^ 2 * n * Real.log n ^ 2 := by ring
  have hroot : ((Real.log n + Real.sqrt (k * y)) / α) ^ (1 / k : ℝ) ≤
      96 * k ^ 2 * (n : ℝ) ^ (1 / k : ℝ) * Real.log n ^ (2 / k : ℝ) := by
    have hk_inv : (1 / k : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hk'
    have h96 : (96 * (k : ℝ) ^ 2) ^ (1 / k : ℝ) ≤ 96 * k ^ 2 := by
      calc (96 * (k : ℝ) ^ 2) ^ (1 / k : ℝ)
          ≤ (96 * (k : ℝ) ^ 2) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by nlinarith) hk_inv
        _ = 96 * k ^ 2 := Real.rpow_one _
    calc ((Real.log n + Real.sqrt (k * y)) / α) ^ (1 / k : ℝ)
        ≤ (96 * k ^ 2 * n * Real.log n ^ 2) ^ (1 / k : ℝ) :=
          Real.rpow_le_rpow (by positivity) hdiv (by positivity)
      _ = (96 * (k : ℝ) ^ 2) ^ (1 / k : ℝ) * (n : ℝ) ^ (1 / k : ℝ) *
            (Real.log n ^ (2 : ℕ)) ^ (1 / k : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
      _ ≤ 96 * k ^ 2 * (n : ℝ) ^ (1 / k : ℝ) * Real.log n ^ (2 / k : ℝ) := by
          have h2k : (2 : ℕ) * (1 / (k : ℝ)) = 2 / k := by
            push_cast
            ring
          rw [← Real.rpow_natCast (Real.log n) 2, ← Real.rpow_mul (by linarith), h2k]
          gcongr
  have hsk : Real.sqrt k ≤ k := sqrt_le_self_of_one_le hk'
  calc Real.sqrt n * (Real.sqrt (k * n) * (Real.log n + Real.sqrt (k * y)) *
          ((Real.log n + Real.sqrt (k * y)) / α) ^ (1 / k : ℝ))
      ≤ Real.sqrt n * ((Real.sqrt k * Real.sqrt n) * (2 * k * Real.log n) *
          (96 * k ^ 2 * (n : ℝ) ^ (1 / k : ℝ) * Real.log n ^ (2 / k : ℝ))) := by
        rw [Real.sqrt_mul (by positivity)]
        gcongr
    _ = 192 * (Real.sqrt k * k ^ 3) * ((Real.sqrt n * Real.sqrt n) * (n : ℝ) ^ (1 / k : ℝ)) *
          (Real.log n * Real.log n ^ (2 / k : ℝ)) := by ring
    _ ≤ 192 * k ^ 4 * (n : ℝ) ^ (1 + 1 / k : ℝ) * Real.log n ^ (1 + 2 / k : ℝ) := by
        rw [Real.mul_self_sqrt (by positivity),
          ← Real.rpow_one_add' (by positivity) (by positivity),
          ← Real.rpow_one_add' (by linarith) (by positivity)]
        have hk3 : (0 : ℝ) ≤ k ^ 3 := by positivity
        gcongr
        nlinarith

private theorem growing_spec {c₀ n : ℕ} (hn : 3 ≤ n) (hc₀ : 1 ≤ c₀) :
    let k := Nat.log (Nat.clog 2 n) (n ^ c₀)
    2 ≤ Nat.clog 2 n ∧ 1 ≤ k ∧
      (k : ℝ) * Real.log (Nat.clog 2 n) ≤ c₀ * Real.log n ∧
      c₀ * Real.log n ≤ (k + 1 : ℝ) * Real.log (Nat.clog 2 n) := by
  intro k
  have h2 : 2 ≤ Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega)
  have hk1 : 1 ≤ k :=
    Nat.log_pos h2
      ((Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le).trans (Nat.le_self_pow (by omega) n))
  have hle : (k : ℝ) * Real.log (Nat.clog 2 n) ≤ c₀ * Real.log n := by
    have hcast : (Nat.clog 2 n : ℝ) ^ k ≤ (n : ℝ) ^ c₀ := by
      exact_mod_cast Nat.pow_log_le_self (Nat.clog 2 n) (by positivity : n ^ c₀ ≠ 0)
    have h := Real.log_le_log (by positivity) hcast
    rwa [Real.log_pow, Real.log_pow] at h
  have hgt : c₀ * Real.log n ≤ (k + 1 : ℝ) * Real.log (Nat.clog 2 n) := by
    have hcast : (n : ℝ) ^ c₀ ≤ (Nat.clog 2 n : ℝ) ^ (k + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self h2 (n ^ c₀)).le
    have h := Real.log_le_log (by positivity) hcast
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    exact h
  exact ⟨h2, hk1, hle, hgt⟩

private theorem nat_clog_rpow_le {c₀ n : ℕ} (hn : 3 ≤ n) (hc₀ : 1 ≤ c₀) :
    (Nat.clog 2 n : ℝ) ^ (1 / (Nat.log (Nat.clog 2 n) (n ^ c₀) : ℕ) : ℝ) ≤ 3 ^ 24 := by
  set k := Nat.log (Nat.clog 2 n) (n ^ c₀)
  obtain ⟨h2, hk1, _, hlog_succ⟩ := growing_spec hn hc₀
  have hlogc_nn : 0 ≤ Real.log (Nat.clog 2 n) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Nat.clog 2 n))
  have hlog_sq : Real.log (Nat.clog 2 n) ^ 2 ≤ 24 * k * Real.log (Nat.clog 2 n) := by
    have hsqrt : Real.log (Nat.clog 2 n) ≤ 2 * Real.sqrt (Nat.clog 2 n) := by
      have hs := Real.log_le_sub_one_of_pos (x := Real.sqrt (Nat.clog 2 n)) (by positivity)
      rw [Real.log_sqrt (by positivity)] at hs
      linarith
    have hsq : Real.log (Nat.clog 2 n) ^ 2 ≤ 4 * (Nat.clog 2 n : ℝ) := by
      have h := pow_le_pow_left₀ hlogc_nn hsqrt 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h
      linarith
    have h3 := nat_clog_two_le_three_log (n := n) (by omega)
    have hc : (1 : ℝ) ≤ c₀ := Nat.one_le_cast.mpr hc₀
    have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
    nlinarith
  have hlogc_pos : 0 < Real.log (Nat.clog 2 n) := Real.log_pos (by exact_mod_cast h2)
  have hbound : Real.log (Nat.clog 2 n) ≤ 24 * k := by nlinarith
  rw [Real.rpow_def_of_pos (by positivity)]
  calc Real.exp (Real.log (Nat.clog 2 n) * (1 / (k : ℝ)))
      ≤ Real.exp 24 := by
        apply Real.exp_le_exp.mpr
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        exact hbound
    _ = Real.exp 1 ^ 24 := by
        rw [← Real.exp_natCast_mul]
        norm_num
    _ ≤ (3 : ℝ) ^ 24 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 24

/-- Growing-`k` logarithmic root bound: for `k = Nat.log (Nat.clog 2 n) (n ^ c₀)`,
`(ln n) ^ (1 / k) ≤ 3 ^ 24`. -/
theorem log_rpow_inv_growing_le {c₀ n : ℕ} (hn : 3 ≤ n) (hc₀ : 1 ≤ c₀) :
    Real.log n ^ (1 / (Nat.log (Nat.clog 2 n) (n ^ c₀) : ℕ) : ℝ) ≤ 3 ^ 24 := by
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
  exact (Real.rpow_le_rpow hlog_nn (real_log_le_nat_clog_two n) (by positivity)).trans
    (nat_clog_rpow_le hn hc₀)

/-- Core growing-`k` root bound: for `k = Nat.log (Nat.clog 2 n) (n ^ c₀)`,
`n ^ (1 / k) ≤ 3 * 3 ^ 24 * (ln n) ^ (1 / c₀)`. -/
theorem rpow_inv_growing_le {c₀ n : ℕ} (hn : 3 ≤ n) (hc₀ : 1 ≤ c₀) :
    (n : ℝ) ^ (1 / (Nat.log (Nat.clog 2 n) (n ^ c₀) : ℕ) : ℝ) ≤
      3 * 3 ^ 24 * Real.log n ^ (1 / c₀ : ℝ) := by
  set k := Nat.log (Nat.clog 2 n) (n ^ c₀)
  obtain ⟨h2, hk1, _, hlog_succ⟩ := growing_spec hn hc₀
  have hc : (1 : ℝ) ≤ c₀ := Nat.one_le_cast.mpr hc₀
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    zero_lt_one.trans (Cslib.ForMathlib.Real.one_lt_log_of_three_le (by exact_mod_cast hn))
  have hstep : (n : ℝ) ^ (1 / k : ℝ) ≤
      (Nat.clog 2 n : ℝ) ^ (1 / c₀ : ℝ) *
        ((Nat.clog 2 n : ℝ) ^ (1 / k : ℝ)) ^ (1 / c₀ : ℝ) := by
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity),
      Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity)]
    refine Real.exp_le_exp.mpr ?_
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hcpos : (0 : ℝ) < c₀ := Nat.cast_pos.mpr hc₀
    have hmul : (c₀ : ℝ) * k * (Real.log n * (1 / k)) ≤
        (c₀ : ℝ) * k * (Real.log (Nat.clog 2 n) * (1 / c₀ + 1 / k * (1 / c₀))) := by
      have hlhs : (c₀ : ℝ) * k * (Real.log n * (1 / k)) = c₀ * Real.log n := by field_simp
      have hrhs : (c₀ : ℝ) * k * (Real.log (Nat.clog 2 n) * (1 / c₀ + 1 / k * (1 / c₀))) =
          (k + 1) * Real.log (Nat.clog 2 n) := by field_simp
      rw [hlhs, hrhs]
      exact hlog_succ
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hinv_le1 : (1 / c₀ : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hc
  have h1 : (Nat.clog 2 n : ℝ) ^ (1 / c₀ : ℝ) ≤ 3 * Real.log n ^ (1 / c₀ : ℝ) := by
    calc (Nat.clog 2 n : ℝ) ^ (1 / c₀ : ℝ)
        ≤ (3 * Real.log n) ^ (1 / c₀ : ℝ) :=
          Real.rpow_le_rpow (by positivity) (nat_clog_two_le_three_log (by omega)) (by positivity)
      _ = (3 : ℝ) ^ (1 / c₀ : ℝ) * Real.log n ^ (1 / c₀ : ℝ) :=
          Real.mul_rpow (by norm_num) hlog_pos.le
      _ ≤ 3 * Real.log n ^ (1 / c₀ : ℝ) := by
          gcongr
          calc (3 : ℝ) ^ (1 / c₀ : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hinv_le1
            _ = 3 := Real.rpow_one 3
  have h2' : ((Nat.clog 2 n : ℝ) ^ (1 / k : ℝ)) ^ (1 / c₀ : ℝ) ≤ 3 ^ 24 := by
    calc ((Nat.clog 2 n : ℝ) ^ (1 / k : ℝ)) ^ (1 / c₀ : ℝ)
        ≤ ((3 : ℝ) ^ 24) ^ (1 / c₀ : ℝ) :=
          Real.rpow_le_rpow (by positivity) (nat_clog_rpow_le hn hc₀) (by positivity)
      _ ≤ ((3 : ℝ) ^ 24) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hinv_le1
      _ = 3 ^ 24 := Real.rpow_one _
  calc (n : ℝ) ^ (1 / k : ℝ)
      ≤ (3 * Real.log n ^ (1 / c₀ : ℝ)) * (3 ^ 24) := hstep.trans (by gcongr)
    _ = 3 * 3 ^ 24 * Real.log n ^ (1 / c₀ : ℝ) := by ring

/-- Asymptotic growth rate of `k = Nat.log (Nat.clog 2 n) (n ^ c₀)` (after Corollary 1.4):
`c₀ / 6 * (ln n / ln ln n) ≤ k ≤ c₀ * (ln n / ln ln n)` for `1 ≤ c₀` and `4 ≤ n`. -/
theorem growing_bounds {c₀ n : ℕ} (hc₀ : 1 ≤ c₀) (hn : 4 ≤ n) :
    (c₀ : ℝ) / 6 * (Real.log n / Real.log (Real.log n)) ≤
        (Nat.log (Nat.clog 2 n) (n ^ c₀) : ℕ) ∧
      ((Nat.log (Nat.clog 2 n) (n ^ c₀) : ℕ) : ℝ) ≤
        c₀ * (Real.log n / Real.log (Real.log n)) := by
  set k := Nat.log (Nat.clog 2 n) (n ^ c₀)
  obtain ⟨_, hk1, hpow_le, hpow_gt⟩ := growing_spec (by omega : 3 ≤ n) hc₀
  have hlog4 : (13 / 10 : ℝ) < Real.log (n : ℝ) := by
    have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ n := by exact_mod_cast hn
    have h := Real.log_le_log (by positivity) h4
    rw [Real.log_pow, Nat.cast_ofNat] at h
    linarith [Real.log_two_gt_d9]
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hloglog_pos : 0 < Real.log (Real.log n) := Real.log_pos (by linarith)
  have hlower : Real.log (Real.log n) ≤ Real.log (Nat.clog 2 n) :=
    Real.log_le_log hlogn_pos (real_log_le_nat_clog_two n)
  have hupper : Real.log (Nat.clog 2 n) ≤ 3 * Real.log (Real.log n) := by
    by_cases h16 : 16 ≤ n
    · have hll := (exp_one_lt_log_of_sixteen_le (by exact_mod_cast h16 : (16 : ℝ) ≤ n)).2
      have hlog := Real.log_le_log (by positivity) (nat_clog_two_le_three_log (by omega : 2 ≤ n))
      rw [Real.log_mul (by norm_num) hlogn_pos.ne'] at hlog
      linarith [Real.log_le_sub_one_of_pos (x := (3 : ℝ)) (by norm_num)]
    · rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      by_cases h9 : 9 ≤ n
      · have hc : Nat.clog 2 n ≤ 4 := (Nat.clog_le_iff_le_pow one_lt_two).mpr (by omega)
        have h3 : (2 : ℝ) ≤ Real.log (n : ℝ) := by
          have h := Real.log_le_log (by positivity) (by exact_mod_cast h9 : (3 : ℝ) ^ (2 : ℕ) ≤ n)
          rw [Real.log_pow, Nat.cast_ofNat] at h
          linarith [Cslib.ForMathlib.Real.one_lt_log_of_three_le (le_refl (3 : ℝ))]
        have h8 : (2 : ℝ) ^ 3 ≤ Real.log (n : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) h3 3
        cast_linarith
      · by_cases h5 : 5 ≤ n
        · have hc : Nat.clog 2 n ≤ 3 := (Nat.clog_le_iff_le_pow one_lt_two).mpr (by omega)
          have h5log : (3 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
            have h45 := Real.log_le_sub_one_of_pos (x := (4 / 5 : ℝ)) (by norm_num)
            have hdiv : Real.log (4 / 5 : ℝ) = 2 * Real.log 2 - Real.log 5 := by
              rw [Real.log_div (by norm_num) (by norm_num),
                show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
            have hle : Real.log (5 : ℝ) ≤ Real.log (n : ℝ) :=
              Real.log_le_log (by norm_num) (by exact_mod_cast h5)
            linarith [Real.log_two_gt_d9]
          have h27 : (3 / 2 : ℝ) ^ 3 ≤ Real.log (n : ℝ) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) h5log 3
          cast_linarith
        · have hn4 : n = 4 := by omega
          subst hn4
          have hc : Nat.clog 2 4 = 2 := by decide
          rw [hc]
          have h2197 : (13 / 10 : ℝ) ^ 3 ≤ Real.log ((4 : ℕ) : ℝ) ^ 3 :=
            pow_le_pow_left₀ (by norm_num) hlog4.le 3
          norm_num at h2197 ⊢
          linarith
  refine ⟨?_, ?_⟩
  · rw [mul_div_assoc', div_le_iff₀ hloglog_pos]
    have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
    have hlogc_nn : 0 ≤ Real.log (Nat.clog 2 n) := by linarith
    nlinarith
  · rw [mul_div_assoc', le_div_iff₀ hloglog_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- Approximation factor for growing `k = Nat.log (Nat.clog 2 n) (n ^ c₀)` (Theorem 1.2,
Corollaries 1.4(b) and 8.3, Remark 1.5). -/
theorem factor_growing {c₀ n j : ℕ} (hn : 3 ≤ n) (hc₀ : 1 ≤ c₀) (s : Bool)
    {α a K : ℝ} (hα : 0 < α) (ha : 0 ≤ a) (hK : 1 ≤ K)
    (h : 1 / α ≤ K * (n : ℝ) ^ a * Real.log n ^ j) :
    let k := Nat.log (Nat.clog 2 n) (n ^ c₀)
    Real.sqrt n * (Real.sqrt (k * n) * (lnLead s n + Real.sqrt (k * Real.log (Real.log n))) *
      ((lnLead s n + Real.sqrt (k * Real.log (Real.log n))) / α) ^ (1 / k : ℝ)) ≤
      8 * c₀ ^ 3 * K * (3 * 3 ^ 24) ^ a * (3 ^ 24) ^ (j + 1) * n *
        Real.log n ^ ((bif s then (1 : ℝ) else 3 / 2) + a / c₀) := by
  intro k
  obtain ⟨h2, hk1, hkmul, _⟩ := growing_spec hn hc₀
  obtain ⟨hlead1, hsqrt_lead, hlead_log⟩ := lnLead_mem s hn
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le zero_lt_one (hlead1.trans hlead_log)
  have hc : (1 : ℝ) ≤ c₀ := Nat.one_le_cast.mpr hc₀
  have hk_log : (k : ℝ) ≤ 2 * c₀ * Real.log n := by
    have := Real.log_le_log (by norm_num) (by exact_mod_cast h2 : (2 : ℝ) ≤ Nat.clog 2 n)
    nlinarith [Real.log_two_gt_d9]
  have hsum : lnLead s n + Real.sqrt (k * Real.log (Real.log n)) ≤ 2 * c₀ * lnLead s n := by
    have hll : (k : ℝ) * Real.log (Real.log n) ≤ c₀ * Real.log n :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hlog_pos (real_log_le_nat_clog_two n))
        (Nat.cast_nonneg _)).trans hkmul
    have hr : Real.sqrt (k * Real.log (Real.log n)) ≤ c₀ * Real.sqrt (Real.log n) :=
      (Real.sqrt_le_sqrt hll).trans (by
        rw [Real.sqrt_mul (by positivity)]
        exact mul_le_mul_of_nonneg_right (sqrt_le_self_of_one_le hc) (Real.sqrt_nonneg _))
    nlinarith
  have hdiv : (lnLead s n + Real.sqrt (k * Real.log (Real.log n))) / α ≤
      2 * c₀ * K * ((n : ℝ) ^ a * Real.log n ^ (j + 1)) := by
    have hsum_log : lnLead s n + Real.sqrt (k * Real.log (Real.log n)) ≤ 2 * c₀ * Real.log n :=
      hsum.trans (by gcongr)
    rw [div_eq_mul_inv, ← one_div]
    refine (mul_le_mul hsum_log h (by positivity) (by positivity)).trans_eq ?_
    rw [pow_succ]
    ring
  have hpow_le : ((lnLead s n + Real.sqrt (k * Real.log (Real.log n))) / α) ^ (1 / k : ℝ) ≤
      2 * c₀ * K * ((3 * 3 ^ 24) ^ a * Real.log n ^ (a / c₀ : ℝ) * (3 ^ 24) ^ (j + 1)) := by
    have hK2 : (2 * c₀ * K) ^ (1 / k : ℝ) ≤ 2 * c₀ * K :=
      (Real.rpow_le_rpow_of_exponent_le (by nlinarith)
        ((div_le_one (by positivity)).mpr (Nat.one_le_cast.mpr hk1))).trans_eq (Real.rpow_one _)
    have hna : ((n : ℝ) ^ a) ^ (1 / k : ℝ) ≤ (3 * 3 ^ 24) ^ a * Real.log n ^ (a / c₀ : ℝ) := by
      rw [← Real.rpow_mul (by positivity), mul_comm a, Real.rpow_mul (by positivity)]
      exact (Real.rpow_le_rpow (by positivity) (rpow_inv_growing_le hn hc₀) ha).trans_eq (by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hlog_pos.le,
          one_div_mul_eq_div])
    have hlj : (Real.log n ^ (j + 1)) ^ (1 / k : ℝ) ≤ (3 ^ 24) ^ (j + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le, mul_comm ((j + 1 : ℕ) : ℝ),
        Real.rpow_mul hlog_pos.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) (log_rpow_inv_growing_le hn hc₀) (j + 1)
    refine (Real.rpow_le_rpow (by positivity) hdiv (by positivity)).trans ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity) (x := (n : ℝ) ^ a)]
    gcongr
  have hroot_k : Real.sqrt k ≤ 2 * c₀ * Real.sqrt (Real.log n) :=
    (Real.sqrt_le_sqrt hk_log).trans (by
      rw [Real.sqrt_mul (by positivity)]
      exact mul_le_mul_of_nonneg_right (sqrt_le_self_of_one_le (by linarith)) (Real.sqrt_nonneg _))
  calc Real.sqrt n * (Real.sqrt (k * n) * (lnLead s n + Real.sqrt (k * Real.log (Real.log n))) *
          ((lnLead s n + Real.sqrt (k * Real.log (Real.log n))) / α) ^ (1 / k : ℝ))
      ≤ Real.sqrt n * (((2 * c₀ * Real.sqrt (Real.log n)) * Real.sqrt n) * (2 * c₀ * lnLead s n) *
          (2 * c₀ * K * ((3 * 3 ^ 24) ^ a * Real.log n ^ (a / c₀ : ℝ) * (3 ^ 24) ^ (j + 1)))) := by
        rw [Real.sqrt_mul (by positivity)]
        gcongr
    _ = 8 * c₀ ^ 3 * K * (3 * 3 ^ 24) ^ a * (3 ^ 24) ^ (j + 1) * (Real.sqrt n * Real.sqrt n) *
          ((lnLead s n * Real.sqrt (Real.log n)) * Real.log n ^ (a / c₀ : ℝ)) := by ring
    _ = 8 * c₀ ^ 3 * K * (3 * 3 ^ 24) ^ a * (3 ^ 24) ^ (j + 1) * n *
          Real.log n ^ ((bif s then (1 : ℝ) else 3 / 2) + a / c₀) := by
        rw [Real.mul_self_sqrt (by positivity), lnLead_mul_sqrt_log s n, ← Real.rpow_add hlog_pos]

/-! ### Concrete witnesses -/

/-- Exact dyadic rounding witnesses at `3` and `3 / 4`. -/
private example : ceilLog2 3 = 2 ∧ powBelow (3 / 4) = 1 / 2 := by
  have h1 : ceilLog2 3 = 2 := by
    have hlt := two_pow_ceilLog2_lt (x := 3) (by norm_num)
    have hle := le_two_pow_ceilLog2 (3 : ℝ)
    have hnat1 : 3 ≤ 2 ^ ceilLog2 3 := by exact_mod_cast hle
    have hnat2 : 2 ^ ceilLog2 3 < 6 := by exact_mod_cast hlt
    have : ceilLog2 3 ≤ 2 := by
      by_contra h
      have h3 : 2 ^ 3 ≤ 2 ^ ceilLog2 3 := Nat.pow_le_pow_right two_pos (by omega)
      omega
    have : 2 ≤ ceilLog2 3 := by
      by_contra h
      have h1' : 2 ^ ceilLog2 3 ≤ 2 ^ 1 := Nat.pow_le_pow_right two_pos (by omega)
      omega
    omega
  have h2 : powBelow (3 / 4) = 1 / 2 := by
    have ⟨hl, hu⟩ := powBelow_spec (x := 3 / 4) (by norm_num)
    have hcast : (powBelow (3 / 4) : ℝ) = (2 : ℝ) ^ Int.log 2 (3 / 4 : ℝ) := by
      rw [powBelow, Rat.cast_zpow, Rat.cast_ofNat]
    rw [hcast] at hl hu
    have hge : (-1 : ℤ) ≤ Int.log 2 (3 / 4 : ℝ) := by
      by_contra h
      have hle : (2 : ℝ) ^ Int.log 2 (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (-2 : ℤ) :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      norm_num at hle
      linarith
    have hlt : Int.log 2 (3 / 4 : ℝ) < 0 := by
      by_contra h
      have hge' : (2 : ℝ) ^ (0 : ℤ) ≤ (2 : ℝ) ^ Int.log 2 (3 / 4 : ℝ) :=
        zpow_le_zpow_right₀ one_le_two (by omega)
      rw [zpow_zero] at hge'
      linarith
    have hlog : Int.log 2 (3 / 4 : ℝ) = -1 := by omega
    rw [powBelow, hlog]
    norm_num
  exact ⟨h1, h2⟩

/-- Concrete non-vacuity witness for `ReductionParams.Ok`, `Fine`, and `Fine.threshold` at
`k = m = p = 1`, `n = 2 ^ 45`, `q = 2 ^ (2 ^ 45)`, `α = 1 / 2`. -/
private example :
    ∃ P : ReductionParams, P.Ok ∧ P.Fine ∧ P.Threshold (P.θf 1) := by
  suffices ∀ n q : ℕ, n = 2 ^ 45 → 2 ^ n ≤ q →
      ∃ P : ReductionParams, P.Ok ∧ P.Fine ∧ P.Threshold (P.θf 1) from
    this (2 ^ 45) (2 ^ (2 ^ 45)) rfl le_rfl
  intro n q hn hq
  have h2n : 2 ≤ n :=
    hn ▸ le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right two_pos (by norm_num))
  have h2q : 2 ≤ q := (le_trans (by norm_num : 2 ≤ 2 ^ 1)
    (Nat.pow_le_pow_right two_pos (by omega : 1 ≤ n))).trans hq
  have hn_real : (n : ℝ) = (2 : ℝ) ^ 45 := by rw [hn, Nat.cast_pow, Nat.cast_ofNat]
  let P₀ : ReductionParams :=
    ⟨1, 1, 1, n, q, 1 / 2, 0, le_rfl, le_rfl, le_rfl, h2n, h2q, by norm_num, by norm_num, false⟩
  let P : ReductionParams :=
    ⟨1, 1, 1, n, q, 1 / 2, 22 * 1 * P₀.lgM, le_rfl, le_rfl, le_rfl, h2n, h2q, by norm_num,
      by norm_num, false⟩
  have hC : (C₁ : ℝ) = 2 ^ 30 := by norm_num [C₁]
  have hlgM_le : P.lgM ≤ 79 := by
    have hM := P.le_M.2
    have hlog8 : Real.logb 2 (4 / (1 / 2 : ℝ)) = 3 := by
      rw [show (4 : ℝ) / (1 / 2 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.logb_two_pow]
      norm_num
    have hlt : ((2 : ℝ) ^ P.lgM) < (2 : ℝ) ^ (79 : ℕ) := by
      change ((2 ^ P.lgM : ℕ) : ℝ) < 2 * ((C₁ : ℝ) * (n : ℝ) * (1 : ℕ) * _) at hM
      push_cast at hM
      rw [hC, hn_real, hlog8] at hM
      linarith
    exact ((Nat.pow_lt_pow_iff_right one_lt_two).mp (by exact_mod_cast hlt : 2 ^ P.lgM < 2 ^ 79)).le
  have hfine : P.Fine := rfl
  refine ⟨P, ⟨?_, ?_, ?_⟩, hfine, hfine.threshold le_rfl⟩
  · have hsub : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr h2n
      linarith
    have hq_real : (2 : ℝ) ^ n ≤ q := by exact_mod_cast hq
    have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    calc (2 : ℝ) ^ ((n : ℝ) / 2)
        ≤ (2 : ℝ) ^ ((n - 1 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hsub
      _ = (2 : ℝ) ^ (n - 1) := Real.rpow_natCast 2 _
      _ ≤ (1 / 2 : ℝ) * q := by linarith
  · rw [ReductionParams.eps, ReductionParams.M]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hle : P.lgM ≤ P.lg := by
      change P.lgM ≤ 22 * 1 * P.lgM
      omega
    exact_mod_cast Nat.pow_le_pow_right two_pos hle
  · rw [ReductionParams.LargeRank, P.logb_eq]
    have hms : Real.logb 2 P.ms ≤ 14 := by
      have h := P.logb_ms_le
      change Real.logb 2 P.ms ≤ 14 + 8 * Real.log ((1 : ℕ) * (1 : ℕ)) at h
      simpa using h
    have hlg_nat : P.lg ≤ 22 * 79 := by
      change 22 * 1 * P.lgM ≤ 22 * 79
      omega
    change (C₁ : ℝ) * (Real.logb 2 P.ms + P.lg) ≤ (n : ℝ)
    rw [hC, hn_real]
    cast_linarith

/-- Concrete witness for `growing_bounds` at `c₀ = 1`, `n = 32` (`Nat.clog 2 32 = 5`,
`Nat.log 5 32 = 2`). -/
private example :
    Nat.log (Nat.clog 2 32) (32 ^ 1) = 2 ∧
      (1 : ℝ) / 6 * (Real.log 32 / Real.log (Real.log 32)) ≤ 2 := by
  have hval : Nat.log (Nat.clog 2 32) (32 ^ 1) = 2 := by decide
  refine ⟨hval, ?_⟩
  have hb := (growing_bounds (c₀ := 1) (n := 32) le_rfl (by omega)).1
  rw [hval] at hb
  simpa using hb

end Cslib.Crypto.LWE
