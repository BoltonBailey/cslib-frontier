/-
Copyright (c) 2026 Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.CountingScale
public import CslibFrontier.Foundations.Combinatorics.BinomialTail
public import Mathlib.Data.Nat.Log
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Foundations.Analysis.Asymptotics.CostBoundCombinators
import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The concrete replacement parameter schedule (Section 4.7, Lemma 4.8)

Section 4.7 of `[OpenAI2026ETH]` instantiates the general replacement-matrix hypotheses of
Lemma 4.7 in the polylogarithmic degree/occurrence regime `b, w ≤ λ ^ β`, where `λ = ⌈log₂ n⌉` and
`ν = ⌈log₂ λ⌉`. Equation (4.17) sets

* `r = ⌊√λ / ν²⌋` (`numGroups`),
* `Q = ⌊λ / (128 ν)⌋` (`numNodes`),
* `R = (β + 3) ⌈√λ⌉` (`rowBound`),
* `τ = 1 / (r λ)` (`tau`), `ε = 1 / (b r² λ)` (`tailBudget`), `D = r ^ (2 Q)` (`auxDim`),
* `μ = Q (r - 1) / (2 r)` (`mean`), `A₀ = ⌊μ - (R - 1) / 2⌋` (`intervalStart`), and
  `I = {A₀, …, A₀ + R - 1}` (`interval`).

This module gives computable integer definitions for the discrete parameters, proves their exact
identities with the real floor/ceiling formulas of equation (4.17), establishes the deterministic
containment, biased Binomial tail (`binomTail_lt_tailBudget`), and row-cost (`rowCost_le`) bounds
once `2 ≤ r`, `32 ≤ R`, and `6 R ≤ Q`, proves Lemma 4.8 (`exists_feasible`) for all sufficiently
large `n`, and connects `n * rowCost β n` to `interpolationScale` from `CountingScale.lean`.

## Main definitions

* `Cslib.Complexity.SubexponentialSAT.ReplacementParams.numGroups`: `r = ⌊√λ / ν²⌋`.
* `Cslib.Complexity.SubexponentialSAT.ReplacementParams.numNodes`: `Q = ⌊λ / (128 ν)⌋`.
* `Cslib.Complexity.SubexponentialSAT.ReplacementParams.rowBound`: `R = (β + 3) ⌈√λ⌉`.
* `Cslib.Complexity.SubexponentialSAT.ReplacementParams.auxDim`: `D = r ^ (2 Q)`.
* `Cslib.Complexity.SubexponentialSAT.ReplacementParams.interval`: `I = {A₀, …, A₀ + R - 1}`.
* `Cslib.Complexity.SubexponentialSAT.ReplacementParams.binomTail`: `Pr[W ∉ I]` under
  `Bin(Q, (r - 1) / (2 r))`.
* `Cslib.Complexity.SubexponentialSAT.ReplacementParams.rowCost`: the counting-exponent factor
  `(R / Q) log (2 Q / R) + τ log (2 D + 1) + 1 / r` of equation (4.18).
* `Cslib.Complexity.SubexponentialSAT.ReplacementParams.Feasible`: combined Lemma 4.7 and
  Lemma 4.8 numerical conditions.

## Main results

* `Cslib.Complexity.SubexponentialSAT.ReplacementParams.auxDim_le_two_pow`: `D ≤ 2 ^ (λ / 128)`.
* `Cslib.Complexity.SubexponentialSAT.ReplacementParams.binomTail_lt_tailBudget`:
  `Pr[W ∉ I] < 1 / (b r² λ) = τ / (r b)`.
* `Cslib.Complexity.SubexponentialSAT.ReplacementParams.rowCost_le`: deterministic `O_β(ν² / √λ)`
  bound on `rowCost`.
* `Cslib.Complexity.SubexponentialSAT.ReplacementParams.exists_feasible`: Lemma 4.8 for
  `1 ≤ b, w ≤ λ ^ β` (and `exists_feasible_of_le_const` for `1 ≤ b, w ≤ β`).
* `Cslib.Complexity.SubexponentialSAT.ReplacementParams.isBigO_mul_rowCost_interpolationScale` and
  `isLittleO_mul_rowCost`: asymptotic link to `interpolationScale`.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Section 4.6, Lemma 4.7,
  p. 33; Section 4.7, Lemma 4.8, pp. 34–35.
-/

@[expose] public section

namespace Cslib.Complexity.SubexponentialSAT

open Filter Finset Asymptotics Cslib.ForMathlib.Asymptotics
open scoped Topology

namespace ReplacementParams

/-! ### Schedule definitions (equation 4.17) -/

/-- Number of variable/factor groups `r = ⌊√λ / ν²⌋`, computed via integer square root and
division for `λ = Nat.clog 2 n` and `ν = Nat.clog 2 λ`. -/
def numGroups (n : ℕ) : ℕ :=
  (Nat.clog 2 n).sqrt / Nat.clog 2 (Nat.clog 2 n) ^ 2

/-- Number of interpolation nodes per block `Q = ⌊λ / (128 ν)⌋`. -/
def numNodes (n : ℕ) : ℕ :=
  Nat.clog 2 n / (128 * Nat.clog 2 (Nat.clog 2 n))

/-- Degree/interval length parameter `R = (β + 3) ⌈√λ⌉`. -/
def rowBound (β n : ℕ) : ℕ :=
  (β + 3) * (if Nat.clog 2 n = 0 then 0 else (Nat.clog 2 n - 1).sqrt + 1)

/-- Auxiliary replacement dimension `D = r ^ (2 Q)`. -/
def auxDim (n : ℕ) : ℕ :=
  numGroups n ^ (2 * numNodes n)

/-- Measurement step scale `τ = 1 / (r λ)`. -/
noncomputable def tau (n : ℕ) : ℝ :=
  1 / ((numGroups n : ℝ) * Nat.clog 2 n)

/-- Binomial tail budget `ε = 1 / (b r² λ)` of equation (4.17). -/
noncomputable def tailBudget (b n : ℕ) : ℝ :=
  1 / ((b : ℝ) * (numGroups n : ℝ) ^ 2 * Nat.clog 2 n)

/-- Single-trial bias `p = (r - 1) / (2 r)` of Lemma 4.7 and Lemma 4.8. -/
noncomputable def binomProb (n : ℕ) : ℝ :=
  ((numGroups n : ℝ) - 1) / (2 * numGroups n)

/-- Binomial mean `μ = Q (r - 1) / (2 r)` of Lemma 4.8. -/
noncomputable def mean (n : ℕ) : ℝ :=
  (numNodes n : ℝ) * binomProb n

/-- Left endpoint `A₀ = ⌊μ - (R - 1) / 2⌋` of the concentrated weight interval `I`. -/
def intervalStart (β n : ℕ) : ℕ :=
  (numNodes n * (numGroups n - 1) - numGroups n * (rowBound β n - 1)) / (2 * numGroups n)

/-- Discrete weight interval `I = {A₀, …, A₀ + R - 1}`. -/
def interval (β n : ℕ) : Finset ℕ :=
  Finset.Icc (intervalStart β n) (intervalStart β n + rowBound β n - 1)

/-- Binomial tail probability `Pr[W ∉ I]` for `W ~ Bin(Q, (r - 1) / (2 r))`. -/
noncomputable def binomTail (β n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (numNodes n + 1) with k ∉ interval β n,
    ((numNodes n).choose k : ℝ) * binomProb n ^ k * (1 - binomProb n) ^ (numNodes n - k)

/-- The three-term counting-exponent quantity `(R / Q) log (2 Q / R) + τ log (2 D + 1) + 1 / r`
bounded in equation (4.18). -/
noncomputable def rowCost (β n : ℕ) : ℝ :=
  (rowBound β n : ℝ) / numNodes n * Real.log (2 * (numNodes n : ℝ) / rowBound β n) +
    tau n * Real.log (2 * (auxDim n : ℝ) + 1) + 1 / numGroups n

/-! ### Exact floor/ceiling identities and unconditional `auxDim` bound -/

/-- `tailBudget b n` equals `τ / (r b)`, matching Lemma 4.7's tail threshold. -/
theorem tailBudget_eq_tau_div (b n : ℕ) :
    tailBudget b n = tau n / ((numGroups n : ℝ) * b) := by
  simp only [tailBudget, tau, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Lower integer comparison bound: `r² ν⁴ ≤ λ` for every `n`, where `r = numGroups n`,
`λ = Nat.clog 2 n`, and `ν = Nat.clog 2 λ` ([OpenAI2026ETH], Proposition 6.4, pp. 43–44). -/
theorem sq_mul_pow_four_le_clog (n : ℕ) :
    numGroups n ^ 2 * Nat.clog 2 (Nat.clog 2 n) ^ 4 ≤ Nat.clog 2 n := by
  set lam := Nat.clog 2 n
  set nu := Nat.clog 2 lam
  have hsq : (numGroups n * nu ^ 2) ^ 2 ≤ lam.sqrt ^ 2 :=
    Nat.pow_le_pow_left (Nat.div_mul_le_self lam.sqrt (nu ^ 2)) 2
  have hsqrt : lam.sqrt ^ 2 ≤ lam := Nat.sqrt_le' lam
  calc numGroups n ^ 2 * nu ^ 4 = (numGroups n * nu ^ 2) ^ 2 := by ring
    _ ≤ lam := hsq.trans hsqrt

/-- Upper integer comparison bound: `λ < (r + 1)² ν⁴` whenever `1 ≤ ν` (`3 ≤ n`), where
`r = numGroups n`, `λ = Nat.clog 2 n`, and `ν = Nat.clog 2 λ`
([OpenAI2026ETH], Proposition 6.4, pp. 43–44). -/
theorem clog_lt_succ_sq_mul_pow_four {n : ℕ} (hnu : 1 ≤ Nat.clog 2 (Nat.clog 2 n)) :
    Nat.clog 2 n < (numGroups n + 1) ^ 2 * Nat.clog 2 (Nat.clog 2 n) ^ 4 := by
  set lam := Nat.clog 2 n
  set nu := Nat.clog 2 lam
  have hdiv : lam.sqrt + 1 ≤ (numGroups n + 1) * nu ^ 2 :=
    (Nat.lt_mul_div_succ lam.sqrt (pow_pos hnu 2)).trans_eq (mul_comm _ _)
  calc lam < (lam.sqrt + 1) ^ 2 := Nat.lt_succ_sqrt' lam
    _ ≤ ((numGroups n + 1) * nu ^ 2) ^ 2 := Nat.pow_le_pow_left hdiv 2
    _ = (numGroups n + 1) ^ 2 * nu ^ 4 := by ring

/-- `numGroups n` agrees with the real floor `⌊√λ / ν²⌋₊` for every `n`. -/
theorem numGroups_eq_floor (n : ℕ) :
    numGroups n = ⌊Real.sqrt (Nat.clog 2 n) / (Nat.clog 2 (Nat.clog 2 n) : ℝ) ^ 2⌋₊ := by
  set lam := Nat.clog 2 n
  set nu := Nat.clog 2 lam
  rcases Nat.eq_zero_or_pos nu with hnu | hnu
  · simp [numGroups, lam, nu, hnu]
  symm
  rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity),
    Real.le_sqrt (by positivity) (Nat.cast_nonneg _), Real.sqrt_lt' (by positivity)]
  refine ⟨?_, ?_⟩
  · have h : ((numGroups n ^ 2 * nu ^ 4 : ℕ) : ℝ) ≤ lam := by
      exact_mod_cast sq_mul_pow_four_le_clog n
    push_cast at h
    linarith [show ((numGroups n : ℝ) * (nu : ℝ) ^ 2) ^ 2 =
      (numGroups n : ℝ) ^ 2 * (nu : ℝ) ^ 4 by ring]
  · have h : (lam : ℝ) < (((numGroups n + 1) ^ 2 * nu ^ 4 : ℕ) : ℝ) := by
      exact_mod_cast clog_lt_succ_sq_mul_pow_four hnu
    push_cast at h
    linarith [show (((numGroups n : ℝ) + 1) * (nu : ℝ) ^ 2) ^ 2 =
      ((numGroups n : ℝ) + 1) ^ 2 * (nu : ℝ) ^ 4 by ring]

/-- `numNodes n` agrees with the real floor `⌊λ / (128 ν)⌋₊` for every `n`. -/
theorem numNodes_eq_floor (n : ℕ) :
    numNodes n = ⌊(Nat.clog 2 n : ℝ) / (128 * Nat.clog 2 (Nat.clog 2 n))⌋₊ := by
  unfold numNodes
  set lam := Nat.clog 2 n
  set nu := Nat.clog 2 lam
  rcases Nat.eq_zero_or_pos nu with hnu | hnu
  · simp [hnu]
  symm
  rw [Nat.floor_eq_iff (by positivity), le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  have hlt : lam < (lam / (128 * nu) + 1) * (128 * nu) :=
    (Nat.lt_mul_div_succ lam (by positivity)).trans_eq (mul_comm _ _)
  exact ⟨by exact_mod_cast Nat.div_mul_le_self lam (128 * nu), by exact_mod_cast hlt⟩

/-- `rowBound β n` agrees with `(β + 3) * ⌈√λ⌉₊` for every `β` and `n`. -/
theorem rowBound_eq_mul_ceil (β n : ℕ) :
    rowBound β n = (β + 3) * ⌈Real.sqrt (Nat.clog 2 n)⌉₊ := by
  rw [rowBound, Real.natCeil_sqrt_eq]

/-- Once `1 ≤ λ`, the interval length is at most `2 (β + 3) √λ`: `⌈√λ⌉₊ ≤ √λ + 1 ≤ 2 √λ`. -/
private theorem rowBound_le_two_mul_sqrt {β n : ℕ} (hlam : 1 ≤ Nat.clog 2 n) :
    (rowBound β n : ℝ) ≤ 2 * ((β : ℝ) + 3) * Real.sqrt (Nat.clog 2 n) := by
  have hceil : (⌈Real.sqrt (Nat.clog 2 n)⌉₊ : ℝ) < Real.sqrt (Nat.clog 2 n) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have h1 : (1 : ℝ) ≤ Real.sqrt (Nat.clog 2 n) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast hlam)
  rw [rowBound_eq_mul_ceil, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  nlinarith [Nat.cast_nonneg (α := ℝ) β]

/-- Unconditional integer auxiliary dimension bound `D ≤ 2 ^ (λ / 128)` of Lemma 4.8. -/
theorem auxDim_le_two_pow (n : ℕ) : auxDim n ≤ 2 ^ (Nat.clog 2 n / 128) := by
  unfold auxDim numGroups numNodes
  set lam := Nat.clog 2 n
  set nu := Nat.clog 2 lam
  rcases Nat.eq_zero_or_pos nu with hnu | hnu
  · simp only [hnu, mul_zero, Nat.div_zero, pow_zero]
    exact Nat.one_le_two_pow
  have hr2 : (lam.sqrt / nu ^ 2) ^ 2 ≤ 2 ^ nu :=
    (Nat.pow_le_pow_left (Nat.div_le_self _ _) 2).trans
      ((Nat.sqrt_le' lam).trans (Nat.le_pow_clog one_lt_two lam))
  have hnuQ : nu * (lam / (128 * nu)) ≤ lam / 128 := by
    rw [← Nat.div_div_eq_div_mul]; exact Nat.mul_div_le (lam / 128) nu
  rw [pow_mul]
  nat_log

/-- Real-exponent form `D ≤ 2 ^ ((λ : ℝ) / 128)` of Lemma 4.8. -/
theorem auxDim_le_rpow (n : ℕ) :
    (auxDim n : ℝ) ≤ (2 : ℝ) ^ ((Nat.clog 2 n : ℝ) / 128) := by
  exact (by exact_mod_cast auxDim_le_two_pow n :
      (auxDim n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n / 128)).trans
    (by real_log [show ((Nat.clog 2 n / 128 : ℕ) : ℝ) ≤ (Nat.clog 2 n : ℝ) / 128 from
      Nat.cast_div_le])

/-! ### Deterministic interval, Binomial tail, and row-cost bounds -/

private theorem mul_sub_le_mul_sub {β n : ℕ} (hr : 2 ≤ numGroups n)
    (hRQ : 2 * rowBound β n ≤ numNodes n) :
    numGroups n * (rowBound β n - 1) ≤ numNodes n * (numGroups n - 1) := by
  have hr1 : numGroups n ≤ 2 * (numGroups n - 1) := by omega
  calc numGroups n * (rowBound β n - 1)
      ≤ numGroups n * rowBound β n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ 2 * (numGroups n - 1) * rowBound β n := Nat.mul_le_mul_right _ hr1
    _ = 2 * rowBound β n * (numGroups n - 1) := by ring
    _ ≤ numNodes n * (numGroups n - 1) := Nat.mul_le_mul_right _ hRQ

private theorem intervalStart_bounds {β n : ℕ} (hr : 2 ≤ numGroups n) (hR : 1 ≤ rowBound β n)
    (hRQ : 2 * rowBound β n ≤ numNodes n) :
    mean n - ((rowBound β n : ℝ) - 1) / 2 - 1 < (intervalStart β n : ℝ) ∧
      (intervalStart β n : ℝ) ≤ mean n - ((rowBound β n : ℝ) - 1) / 2 := by
  unfold intervalStart mean binomProb
  set r := numGroups n
  set Q := numNodes n
  set R := rowBound β n
  set num := Q * (r - 1) - r * (R - 1)
  have h2r_rpos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  have hmean_eq : (Q : ℝ) * (((r : ℝ) - 1) / (2 * r)) - ((R : ℝ) - 1) / 2 =
      (num : ℝ) / (2 * r) := by
    have hnum_cast : (num : ℝ) = (Q : ℝ) * ((r : ℝ) - 1) - (r : ℝ) * ((R : ℝ) - 1) := by
      rw [Nat.cast_sub (mul_sub_le_mul_sub hr hRQ), Nat.cast_mul, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub hR, Nat.cast_one]
    rw [hnum_cast]
    field_simp
  rw [hmean_eq]
  exact ⟨sub_lt_iff_lt_add.mpr ((div_lt_iff₀ h2r_rpos).mpr
      (by cast_linarith [Nat.lt_mul_div_succ num (by omega : 0 < 2 * r)])),
    (le_div_iff₀ h2r_rpos).mpr (by cast_linarith [Nat.mul_div_le num (2 * r)])⟩

/-- `intervalStart β n` equals the `ℕ`-floor `⌊μ - (R - 1) / 2⌋₊` once `2 ≤ r`, `1 ≤ R`, and
`2 R ≤ Q`. -/
theorem intervalStart_eq_natFloor {β n : ℕ} (hr : 2 ≤ numGroups n) (hR : 1 ≤ rowBound β n)
    (hRQ : 2 * rowBound β n ≤ numNodes n) :
    intervalStart β n = ⌊mean n - ((rowBound β n : ℝ) - 1) / 2⌋₊ := by
  obtain ⟨hlt, hle⟩ := intervalStart_bounds hr hR hRQ
  have hnonneg : 0 ≤ mean n - ((rowBound β n : ℝ) - 1) / 2 :=
    (Nat.cast_nonneg (intervalStart β n)).trans hle
  exact ((Nat.floor_eq_iff hnonneg).2 ⟨hle, by linarith⟩).symm

/-- `(intervalStart β n : ℤ)` equals the integer floor `⌊μ - (R - 1) / 2⌋` once `2 ≤ r`, `1 ≤ R`,
and `2 R ≤ Q`. -/
theorem intervalStart_eq_intFloor {β n : ℕ} (hr : 2 ≤ numGroups n) (hR : 1 ≤ rowBound β n)
    (hRQ : 2 * rowBound β n ≤ numNodes n) :
    (intervalStart β n : ℤ) = ⌊mean n - ((rowBound β n : ℝ) - 1) / 2⌋ := by
  obtain ⟨hlt, hle⟩ := intervalStart_bounds hr hR hRQ
  exact (Int.floor_eq_iff.2 ⟨by exact_mod_cast hle, by cast_linarith⟩).symm

/-- The interval `I = {A₀, …, A₀ + R - 1}` has exact cardinality `R` whenever `1 ≤ R`. -/
theorem card_interval {β n : ℕ} (hR : 1 ≤ rowBound β n) :
    #(interval β n) = rowBound β n := by
  unfold interval
  rw [Nat.card_Icc]
  omega

/-- Whenever `2 ≤ r`, `1 ≤ R`, and `2 R ≤ Q`, the interval `I` lies inside `{0, …, Q}`. -/
theorem interval_subset_range {β n : ℕ} (hr : 2 ≤ numGroups n) (hR : 1 ≤ rowBound β n)
    (hRQ : 2 * rowBound β n ≤ numNodes n) :
    interval β n ⊆ Finset.range (numNodes n + 1) := by
  intro k hk
  simp only [interval, mem_Icc, mem_range] at hk ⊢
  set r := numGroups n
  set Q := numNodes n
  set R := rowBound β n
  set A₀ := intervalStart β n
  have hA₀ : 2 * r * A₀ + r * (R - 1) ≤ Q * (r - 1) :=
    (Nat.add_le_add_right (Nat.mul_div_le _ (2 * r)) _).trans_eq
      (Nat.sub_add_cancel (mul_sub_le_mul_sub hr hRQ))
  have htop : 2 * r * (A₀ + R - 1) ≤ 2 * r * Q := by
    calc 2 * r * (A₀ + R - 1)
        = (2 * r * A₀ + r * (R - 1)) + r * (R - 1) := by
          rw [show A₀ + R - 1 = A₀ + (R - 1) by omega]; ring
      _ ≤ Q * (r - 1) + r * Q := Nat.add_le_add hA₀ (Nat.mul_le_mul_left r (by omega))
      _ ≤ Q * r + r * Q := Nat.add_le_add_right (Nat.mul_le_mul_left Q (Nat.sub_le r 1)) _
      _ = 2 * r * Q := by ring
  exact hk.2.trans_lt (Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left htop (by omega)))

/-- Whenever `2 ≤ r`, `32 ≤ R`, and `2 R ≤ Q`, every natural number within `R / 4` of `μ` belongs
to `interval β n`. -/
theorem mem_interval_of_abs_sub_le {β n k : ℕ} (hr : 2 ≤ numGroups n) (hR : 32 ≤ rowBound β n)
    (hRQ : 2 * rowBound β n ≤ numNodes n) (hk : |(k : ℝ) - mean n| ≤ (rowBound β n : ℝ) / 4) :
    k ∈ interval β n := by
  have hR1 : 1 ≤ rowBound β n := by omega
  obtain ⟨hlt, hle⟩ := intervalStart_bounds hr hR1 hRQ
  obtain ⟨hkl, hku⟩ := abs_sub_le_iff.mp hk
  have hk_low : (intervalStart β n : ℝ) ≤ k := by cast_linarith
  have hk_high : (k : ℝ) ≤ ((intervalStart β n + rowBound β n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    cast_linarith
  simp only [interval, mem_Icc]
  exact ⟨Nat.cast_le.mp hk_low, Nat.cast_le.mp hk_high⟩

private theorem one_le_iter_clog_of_numNodes_pos {n : ℕ} (hQ : 0 < numNodes n) :
    1 ≤ Nat.clog 2 (Nat.clog 2 n) := by
  by_contra h
  simp only [not_le, Nat.lt_one_iff] at h
  simp only [numNodes, h, mul_zero, Nat.div_zero, lt_self_iff_false] at hQ

/-- **Deterministic Binomial tail bound of Lemma 4.8**: once `1 ≤ β`, `2 ≤ r`, `32 ≤ R`, and
`6 R ≤ Q`, for every `1 ≤ b ≤ λ ^ β` the Binomial tail outside `interval β n` is strictly less than
`tailBudget b n = 1 / (b r² λ)`. -/
theorem binomTail_lt_tailBudget {β n b : ℕ} (hβ : 1 ≤ β) (hr : 2 ≤ numGroups n)
    (hR : 32 ≤ rowBound β n) (hRQ : 6 * rowBound β n ≤ numNodes n) (hb₁ : 1 ≤ b)
    (hb₂ : b ≤ Nat.clog 2 n ^ β) :
    binomTail β n < tailBudget b n := by
  set lam := Nat.clog 2 n
  set nu := Nat.clog 2 lam
  set r := numGroups n
  set Q := numNodes n
  set R := rowBound β n
  have hQ_pos : 0 < Q := by omega
  have hnu_pos : 1 ≤ nu := one_le_iter_clog_of_numNodes_pos hQ_pos
  have hlam_pos : 1 < lam := (Nat.lt_clog_iff_pow_lt one_lt_two).mp hnu_pos
  have hhoeff : binomTail β n ≤ 2 * Real.exp (-2 * ((R : ℝ) / 4) ^ 2 / Q) :=
    sum_filter_notMem_choose_mul_pow_le Q hQ_pos (interval β n)
      (div_nonneg (by cast_linarith) (by positivity))
      ((div_le_one (by positivity)).mpr (by cast_linarith)) (by positivity)
      fun k _ hk => mem_interval_of_abs_sub_le hr hR (by omega) hk
  have hR_sq : ((β : ℝ) + 3) ^ 2 * lam ≤ (R : ℝ) ^ 2 := by
    have hR_eq : R = (β + 3) * ⌈Real.sqrt lam⌉₊ := rowBound_eq_mul_ceil β n
    rw [hR_eq, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (lam : ℝ) = Real.sqrt lam ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg lam)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) 2
  have hexp_arg : 16 * ((β : ℝ) + 3) ^ 2 * nu ≤ 2 * ((R : ℝ) / 4) ^ 2 / Q := by
    have hQ_le : 128 * nu * Q ≤ lam := Nat.mul_div_le lam (128 * nu)
    rw [show 2 * ((R : ℝ) / 4) ^ 2 / Q = (R : ℝ) ^ 2 / (8 * Q) by ring, le_div_iff₀ (by positivity)]
    cast_nlinarith [hQ_le, sq_nonneg ((β : ℝ) + 3)]
  set m := (β + 2) * nu
  have hexp_lt_pow : 2 * Real.exp (-2 * ((R : ℝ) / 4) ^ 2 / Q) < 1 / (2 : ℝ) ^ m := by
    have hsq : (β : ℝ) + 3 ≤ ((β : ℝ) + 3) ^ 2 :=
      le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) β]) two_ne_zero
    have hm_lt : (m : ℝ) + 1 < 2 * ((R : ℝ) / 4) ^ 2 / Q := by
      have hm_eq : (m : ℝ) + nu = ((β : ℝ) + 3) * nu := by
        dsimp only [m]
        push_cast
        ring
      have hnu1 : (1 : ℝ) ≤ nu := Nat.one_le_cast.mpr hnu_pos
      have hmul : 16 * ((β : ℝ) + 3) * nu ≤ 16 * ((β : ℝ) + 3) ^ 2 * nu := by gcongr
      nlinarith [Nat.cast_nonneg (α := ℝ) β]
    rw [show -2 * ((R : ℝ) / 4) ^ 2 / Q = -(2 * ((R : ℝ) / 4) ^ 2 / Q) by ring]
    generalize 2 * ((R : ℝ) / 4) ^ 2 / Q = X at hm_lt ⊢
    real_log [show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)]]
  have hdenom_nat : b * r ^ 2 * lam ≤ 2 ^ m := by
    have hr2_lam : r ^ 2 ≤ lam :=
      (Nat.pow_le_pow_left (Nat.div_le_self _ _) 2).trans (Nat.sqrt_le' lam)
    have hm : m = nu * β + 2 * nu := by
      dsimp only [m]
      ring
    nat_log
  exact hhoeff.trans_lt (hexp_lt_pow.trans_le
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hdenom_nat)))

/-- Nonnegativity of `rowCost β n` whenever `1 ≤ rowBound β n` and
`rowBound β n ≤ 2 * numNodes n`. -/
theorem rowCost_nonneg {β n : ℕ} (hR : 1 ≤ rowBound β n)
    (hRQ : rowBound β n ≤ 2 * numNodes n) : 0 ≤ rowCost β n := by
  unfold rowCost tau
  have hlog1 : 0 ≤ Real.log (2 * (numNodes n : ℝ) / rowBound β n) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast hRQ))
  have hlog2 : 0 ≤ Real.log (2 * (auxDim n : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (auxDim n)])
  positivity

/-- **Deterministic row-cost bound (equation 4.18)**: whenever `2 ≤ r`, `32 ≤ R`, and `6 R ≤ Q`,
`rowCost β n` is bounded by `1028 (β + 3) ν² / √λ`. -/
theorem rowCost_le {β n : ℕ} (hr : 2 ≤ numGroups n) (hR : 32 ≤ rowBound β n)
    (hRQ : 6 * rowBound β n ≤ numNodes n) :
    rowCost β n ≤
      1028 * ((β : ℝ) + 3) * (Nat.clog 2 (Nat.clog 2 n) : ℝ) ^ 2 / Real.sqrt (Nat.clog 2 n) := by
  unfold rowCost
  set lam := Nat.clog 2 n
  set nu := Nat.clog 2 lam
  set r := numGroups n
  set Q := numNodes n
  set R := rowBound β n
  set D := auxDim n
  have hQ_pos : 0 < Q := by omega
  have hnu_pos : 1 ≤ nu := one_le_iter_clog_of_numNodes_pos hQ_pos
  have hlam_ge : 24576 ≤ lam := by
    have hQ_mul : Q * (128 * nu) ≤ lam := Nat.div_mul_le_self lam (128 * nu)
    nlinarith
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr (by positivity)
  have hinv_r : 1 / (r : ℝ) ≤ 2 * (nu : ℝ) ^ 2 / Real.sqrt lam := by
    have hlam_lt : lam ≤ (2 * r * nu ^ 2) ^ 2 := by
      have := clog_lt_succ_sq_mul_pow_four hnu_pos
      have : (r + 1) ^ 2 ≤ (2 * r) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    have hsqrt_le : Real.sqrt lam ≤ 2 * (r : ℝ) * (nu : ℝ) ^ 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hlam_lt⟩
    rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
    linarith
  have htau_term : tau n * Real.log (2 * (D : ℝ) + 1) ≤ 2 * (nu : ℝ) ^ 2 / Real.sqrt lam := by
    have h2D_nat : 2 * D + 1 ≤ 2 ^ lam := by
      have := auxDim_le_two_pow n
      nat_log
    have hlog_D : Real.log (2 * (D : ℝ) + 1) ≤ lam :=
      Real.log_le_of_le_two_pow (by positivity) (by exact_mod_cast h2D_nat)
    have hlam_ne : (lam : ℝ) ≠ 0 := by positivity
    calc tau n * Real.log (2 * (D : ℝ) + 1)
        ≤ (1 / ((r : ℝ) * lam)) * lam := by
          unfold tau
          gcongr
      _ = 1 / r := by field_simp
      _ ≤ 2 * (nu : ℝ) ^ 2 / Real.sqrt lam := hinv_r
  have hRQ_term : (R : ℝ) / Q * Real.log (2 * (Q : ℝ) / R) ≤
      1024 * ((β : ℝ) + 3) * (nu : ℝ) ^ 2 / Real.sqrt lam := by
    have hQ_lower : (lam : ℝ) ≤ 256 * (nu : ℝ) * Q := by
      have hQ_lt : lam < 128 * nu * (Q + 1) := Nat.lt_mul_div_succ lam (by positivity)
      have hle_nat : lam ≤ 256 * nu * Q := by nlinarith
      exact_mod_cast hle_nat
    have hratio : (R : ℝ) / Q ≤ 512 * ((β : ℝ) + 3) * nu / Real.sqrt lam := by
      rw [div_le_div_iff₀ (by positivity) hsqrt_pos]
      have hR_upper := rowBound_le_two_mul_sqrt (β := β) (by omega : 1 ≤ lam)
      nlinarith [mul_le_mul_of_nonneg_right hR_upper hsqrt_pos.le,
        Real.mul_self_sqrt (Nat.cast_nonneg lam), Nat.cast_nonneg (α := ℝ) β]
    have hlog_Q : Real.log (2 * (Q : ℝ) / R) ≤ 2 * nu := by
      have h2Q_nat : 2 * Q ≤ 2 ^ (2 * nu) := by
        have : Q ≤ lam := Nat.div_le_self _ _
        nat_log
      have hQR_le : 2 * (Q : ℝ) / R ≤ (2 : ℝ) ^ (2 * nu) :=
        (div_le_self (by positivity) (by exact_mod_cast (by omega : 1 ≤ R))).trans
          (by exact_mod_cast h2Q_nat)
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        Real.log_le_of_le_two_pow (by positivity) hQR_le
    have hlog_nn : 0 ≤ Real.log (2 * (Q : ℝ) / R) :=
      Real.log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast (by omega : R ≤ 2 * Q)))
    exact (mul_le_mul hratio hlog_Q hlog_nn (by positivity)).trans_eq (by ring)
  have h4_le : 4 * ((nu : ℝ) ^ 2 / Real.sqrt lam) ≤
      4 * ((β : ℝ) + 3) * ((nu : ℝ) ^ 2 / Real.sqrt lam) :=
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) β]) (by positivity)
  linarith [show 1028 * ((β : ℝ) + 3) * (nu : ℝ) ^ 2 / Real.sqrt lam =
      1024 * ((β : ℝ) + 3) * (nu : ℝ) ^ 2 / Real.sqrt lam +
        4 * ((β : ℝ) + 3) * ((nu : ℝ) ^ 2 / Real.sqrt lam) by ring,
    show 2 * (nu : ℝ) ^ 2 / Real.sqrt lam + 2 * (nu : ℝ) ^ 2 / Real.sqrt lam =
      4 * ((nu : ℝ) ^ 2 / Real.sqrt lam) by ring]

/-! ### Asymptotics and Lemma 4.8 master theorem -/

/-- Combined numerical guarantees of Lemma 4.7 and Lemma 4.8 for `(β, n, b, w, M)`. -/
structure Feasible (β n b w M : ℕ) : Prop where
  /-- Manuscript domain guard `20 ≤ n`. -/
  twenty_le : 20 ≤ n
  /-- At least two groups: `2 ≤ r`. -/
  two_le_numGroups : 2 ≤ numGroups n
  /-- Degree/interval lower bound `32 ≤ R`. -/
  thirtyTwo_le_rowBound : 32 ≤ rowBound β n
  /-- Block-length separation `6 R ≤ Q`. -/
  six_mul_rowBound_le_numNodes : 6 * rowBound β n ≤ numNodes n
  /-- Step size positivity `0 < τ`. -/
  tau_pos : 0 < tau n
  /-- Step size upper bound `τ ≤ 1 / 2`. -/
  tau_le_half : tau n ≤ 1 / 2
  /-- Auxiliary dimension power bound `D ≤ 2 ^ (λ / 128)`. -/
  auxDim_le : auxDim n ≤ 2 ^ (Nat.clog 2 n / 128)
  /-- First Lemma 4.7 balance inequality `2 (b + w) D² ≤ M`. -/
  aux_balance : 2 * (b + w) * auxDim n ^ 2 ≤ M
  /-- Second Lemma 4.7 balance inequality `2 Q r² ≤ n`. -/
  var_balance : 2 * numNodes n * numGroups n ^ 2 ≤ n
  /-- Exact interval cardinality `#I = R`. -/
  card_interval_eq : #(interval β n) = rowBound β n
  /-- Interval containment `I ⊆ {0, …, Q}`. -/
  interval_subset : interval β n ⊆ Finset.range (numNodes n + 1)
  /-- Concentration band `|k - μ| ≤ R / 4` lies in `I` and `{0, …, Q}`. -/
  mem_interval_of_close :
    ∀ k : ℕ, |(k : ℝ) - mean n| ≤ (rowBound β n : ℝ) / 4 → k ∈ interval β n ∧ k ≤ numNodes n
  /-- Strict Binomial tail bound `Pr[W ∉ I] < 1 / (b r² λ) = τ / (r b)`. -/
  binomTail_lt : binomTail β n < tailBudget b n
  /-- Counting-exponent bound (equation 4.18) `rowCost β n ≤ 1028 (β + 3) ν² / √λ`. -/
  rowCost_bound :
    rowCost β n ≤
      1028 * ((β : ℝ) + 3) * (Nat.clog 2 (Nat.clog 2 n) : ℝ) ^ 2 / Real.sqrt (Nat.clog 2 n)

/-- Eventually in `n`, all `n`-only structural thresholds of Lemma 4.8 hold simultaneously. -/
private theorem eventually_thresholds {β : ℕ} :
    ∀ᶠ n : ℕ in atTop,
      20 ≤ n ∧ 2 ≤ numGroups n ∧ 32 ≤ rowBound β n ∧ 6 * rowBound β n ≤ numNodes n ∧
        4 * Nat.clog 2 n ^ β * 2 ^ (2 * (Nat.clog 2 n / 128)) ≤ n ∧
        2 * numNodes n * numGroups n ^ 2 ≤ n := by
  have hclog := Nat.tendsto_clog_atTop one_lt_two
  let K := 1536 * (β + 3)
  filter_upwards [eventually_ge_atTop 20, hclog.eventually (eventually_ge_atTop 256),
    hclog.eventually (Nat.eventually_mul_pow_clog_le 4 4 one_lt_two),
    hclog.eventually (Nat.eventually_mul_pow_clog_le (K ^ 2) 2 one_lt_two)]
    with n hn20 hlam h4 hK
  set lam := Nat.clog 2 n
  set nu := Nat.clog 2 lam
  have hnu1 : 1 ≤ nu := Nat.clog_pos one_lt_two (by omega)
  have hsqrt1 : 1 ≤ lam.sqrt := Nat.le_sqrt.mpr (by omega)
  have hr : 2 ≤ numGroups n := (Nat.le_div_iff_mul_le (by positivity)).mpr <|
    Nat.le_sqrt'.mpr ((by ring : (2 * nu ^ 2) ^ 2 = 4 * nu ^ 4).trans_le h4)
  have hR_eq : rowBound β n = (β + 3) * ((lam - 1).sqrt + 1) := by
    unfold rowBound
    simp only [lam, show lam ≠ 0 by omega, ↓reduceIte]
  have hR : 32 ≤ rowBound β n := by
    have : 15 ≤ (lam - 1).sqrt := Nat.le_sqrt.mpr (by omega)
    rw [hR_eq]
    nlinarith
  have hKnu : K * nu ≤ lam.sqrt :=
    Nat.le_sqrt'.mpr ((by ring : (K * nu) ^ 2 = K ^ 2 * nu ^ 2).trans_le hK)
  have hRQ : 6 * rowBound β n ≤ numNodes n := by
    refine (Nat.le_div_iff_mul_le (by positivity : 0 < 128 * nu)).mpr ?_
    have hR_le : rowBound β n ≤ 2 * (β + 3) * lam.sqrt := by
      have := Nat.sqrt_le_sqrt (Nat.sub_le lam 1)
      rw [hR_eq]
      nlinarith
    have hmul : 6 * rowBound β n * (128 * nu) ≤ (K * nu) * lam.sqrt := by
      dsimp only [K]
      nlinarith
    exact hmul.trans ((Nat.mul_le_mul_right _ hKnu).trans (Nat.sqrt_le lam))
  have h2pow_n : 2 ^ (lam - 1) ≤ n := (Nat.pow_pred_clog_lt_self 2 (by omega)).le
  have hβnu_le : β * nu + nu ≤ lam / 4 := by
    refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
    have := Nat.sqrt_le_self lam
    dsimp only [K] at hKnu
    nlinarith
  have hbal1 : 4 * lam ^ β * 2 ^ (2 * (lam / 128)) ≤ n := by nat_log
  have hbal2 : 2 * numNodes n * numGroups n ^ 2 ≤ n := by
    have : numNodes n ≤ lam := Nat.div_le_self _ _
    have : numGroups n ^ 2 ≤ lam :=
      (Nat.pow_le_pow_left (Nat.div_le_self _ _) 2).trans (Nat.sqrt_le' lam)
    nat_log
  exact ⟨hn20, hr, hR, hRQ, hbal1, hbal2⟩

/-- **Lemma 4.8 of `[OpenAI2026ETH]`**: for every integer `1 ≤ β`, there exists `n₀ ≥ 20` such that
for all `n ≥ n₀`, `1 ≤ b ≤ λ ^ β`, `1 ≤ w ≤ λ ^ β`, and `n ≤ M ≤ b n`, the schedule (4.17)
satisfies every numerical requirement of Lemma 4.7 and Lemma 4.8. -/
theorem exists_feasible {β : ℕ} (hβ : 1 ≤ β) :
    ∃ n₀ : ℕ, 20 ≤ n₀ ∧ ∀ ⦃n b w M : ℕ⦄, n₀ ≤ n →
      1 ≤ b → b ≤ Nat.clog 2 n ^ β →
      1 ≤ w → w ≤ Nat.clog 2 n ^ β →
      n ≤ M → M ≤ b * n → Feasible β n b w M := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp eventually_thresholds
  refine ⟨max n₀ 20, le_max_right _ _, fun {n b w M} hn hb₁ hb₂ hw₁ hw₂ hnM _hMbn => ?_⟩
  obtain ⟨h20, hr, hR, hRQ, hbal1, hbal2⟩ := hn₀ n ((le_max_left _ _).trans hn)
  have hlam_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos one_lt_two (by omega)
  have htau_pos : 0 < tau n := by unfold tau; positivity
  have htau_le : tau n ≤ 1 / 2 := by
    unfold tau
    exact one_div_le_one_div_of_le zero_lt_two
      (by exact_mod_cast (show 2 ≤ numGroups n * Nat.clog 2 n from Nat.mul_le_mul hr hlam_pos))
  have haux_bal : 2 * (b + w) * auxDim n ^ 2 ≤ M := by
    have hbw : 2 * (b + w) ≤ 4 * Nat.clog 2 n ^ β := by omega
    have hD2 : auxDim n ^ 2 ≤ 2 ^ (2 * (Nat.clog 2 n / 128)) := by
      have := auxDim_le_two_pow n
      nat_log
    exact (Nat.mul_le_mul hbw hD2).trans (hbal1.trans hnM)
  have hsub := interval_subset_range (β := β) hr (by omega) (by omega)
  exact
    { twenty_le := h20
      two_le_numGroups := hr
      thirtyTwo_le_rowBound := hR
      six_mul_rowBound_le_numNodes := hRQ
      tau_pos := htau_pos
      tau_le_half := htau_le
      auxDim_le := auxDim_le_two_pow n
      aux_balance := haux_bal
      var_balance := hbal2
      card_interval_eq := card_interval (by omega)
      interval_subset := hsub
      mem_interval_of_close := fun k hk => by
        have hmem := mem_interval_of_abs_sub_le hr hR (by omega) hk
        exact ⟨hmem, Nat.lt_succ_iff.mp (mem_range.mp (hsub hmem))⟩
      binomTail_lt := binomTail_lt_tailBudget hβ hr hR hRQ hb₁ hb₂
      rowCost_bound := rowCost_le hr hR hRQ }

/-- Constant-occurrence specialization of `exists_feasible` for `1 ≤ b, w ≤ β`. -/
theorem exists_feasible_of_le_const {β : ℕ} (hβ : 1 ≤ β) :
    ∃ n₀ : ℕ, 20 ≤ n₀ ∧ ∀ ⦃n b w M : ℕ⦄, n₀ ≤ n →
      1 ≤ b → b ≤ β → 1 ≤ w → w ≤ β →
      n ≤ M → M ≤ b * n → Feasible β n b w M := by
  obtain ⟨n₀, hn₀20, hfeas⟩ := exists_feasible hβ
  refine ⟨n₀, hn₀20, fun {n b w M} hn hb₁ hb₂ hw₁ hw₂ hnM hMbn => ?_⟩
  have h2_le_lam : 2 ≤ Nat.clog 2 n := by nat_log
  have hβ_le_pow : β ≤ Nat.clog 2 n ^ β :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h2_le_lam β)
  exact hfeas hn hb₁ (hb₂.trans hβ_le_pow) hw₁ (hw₂.trans hβ_le_pow) hnM hMbn

/-- Equation (4.18) in `IsBigO` form: `rowCost β = O(ν² / √λ)`. -/
theorem isBigO_rowCost {β : ℕ} :
    rowCost β =O[atTop] fun n : ℕ =>
      (Nat.clog 2 (Nat.clog 2 n) : ℝ) ^ 2 / Real.sqrt (Nat.clog 2 n) :=
  IsBigO.of_eventually_le_mul (1028 * ((β : ℝ) + 3))
    ((eventually_thresholds (β := β)).mono fun _ ⟨_, _, hR, hRQ, _, _⟩ =>
      rowCost_nonneg (by omega) (by omega))
    ((eventually_thresholds (β := β)).mono fun _ ⟨_, hr, hR, hRQ, _, _⟩ => by
      rw [← mul_div_assoc]
      exact rowCost_le hr hR hRQ)

/-- `n * rowCost β n` is `O(interpolationScale n)`, linking Lemma 4.8 directly to the counting
scale of `CountingScale.lean`. -/
theorem isBigO_mul_rowCost_interpolationScale {β : ℕ} :
    (fun n : ℕ => (n : ℝ) * rowCost β n) =O[atTop] interpolationScale := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := 2 / Real.log 2 * (Real.log (2 / Real.log 2) + 1)
  have hscale : (fun n : ℕ =>
      (Nat.clog 2 (Nat.clog 2 n) : ℝ) ^ 2 / Real.sqrt (Nat.clog 2 n)) =O[atTop]
      fun n : ℕ => Real.log (Real.log ((n : ℝ) + 16)) ^ 2 /
        Real.sqrt (Real.log ((n : ℝ) + 16)) := by
    refine IsBigO.of_eventually_le_mul (K ^ 2 * Real.sqrt 2)
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [eventually_ge_atTop 16,
      (Nat.tendsto_clog_atTop one_lt_two).eventually (eventually_ge_atTop 3)] with n hn16 hlam3
    set L := Real.log ((n : ℝ) + 16)
    set LL := Real.log L
    set lam := Nat.clog 2 n
    set nu := Nat.clog 2 lam
    have hL_pos : 0 < L := log_add_sixteen_pos n
    have hLL_ge : 1 ≤ LL := (one_lt_log_log_add_sixteen n).le
    have hL_le_2lam : L ≤ 2 * (lam : ℝ) := by
      have hnat : n + 16 ≤ 2 ^ (2 * lam) := by
        have := Nat.le_pow_clog one_lt_two n
        nat_log
      have hr : (n : ℝ) + 16 ≤ (2 : ℝ) ^ (2 * lam) := by exact_mod_cast hnat
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.log_le_of_le_two_pow (by positivity) hr
    have hnu_le : (nu : ℝ) ≤ K * LL := by
      have hlam_le_L : (lam : ℝ) ≤ 2 / Real.log 2 * L :=
        (CostIsBigO.cast_clog_two_le_mul_log (by omega)).trans <|
          mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) (by positivity)
      have hpos_c : 0 ≤ Real.log (2 / Real.log 2) :=
        Real.log_nonneg ((one_le_div hlog2).mpr
          (by linarith [Real.log_le_sub_one_of_pos two_pos]))
      have hlog_lam : Real.log (lam : ℝ) ≤ (Real.log (2 / Real.log 2) + 1) * LL := by
        real_log [LL, hlam_le_L, hpos_c]
      exact (CostIsBigO.cast_clog_two_le_mul_log (by omega : 2 ≤ lam)).trans
        ((mul_le_mul_of_nonneg_left hlog_lam (by positivity)).trans_eq (by ring))
    have hsqrt_inv : 1 / Real.sqrt lam ≤ Real.sqrt 2 / Real.sqrt L := by real_log [hL_le_2lam]
    calc (nu : ℝ) ^ 2 / Real.sqrt lam = (nu : ℝ) ^ 2 * (1 / Real.sqrt lam) := div_eq_mul_one_div _ _
      _ ≤ (K * LL) ^ 2 * (Real.sqrt 2 / Real.sqrt L) := by gcongr
      _ = K ^ 2 * Real.sqrt 2 * (LL ^ 2 / Real.sqrt L) := by ring
  have hmul :=
    (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop).mul ((isBigO_rowCost (β := β)).trans hscale)
  unfold interpolationScale
  simpa only [mul_div_assoc] using hmul

/-- Multiplying `rowCost β n` by `n` gives a sublinear counting exponent `o(n)`. -/
theorem isLittleO_mul_rowCost {β : ℕ} :
    (fun n : ℕ => (n : ℝ) * rowCost β n) =o[atTop] fun n : ℕ => (n : ℝ) :=
  isBigO_mul_rowCost_interpolationScale.trans_isLittleO isLittleO_interpolationScale

/-- `rowCost β` is `o(1)` as `n → ∞`. -/
theorem isLittleO_rowCost_one {β : ℕ} :
    rowCost β =o[atTop] fun _ : ℕ => (1 : ℝ) := by
  refine ((isLittleO_mul_rowCost (β := β)).mul_isBigO
    (isBigO_refl (fun n : ℕ => (n : ℝ)⁻¹) atTop)).congr' ?_ ?_ <;>
    (filter_upwards [eventually_ge_atTop 1] with n hn
     have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
     field_simp)

/-- The counting-cost factor `rowCost β n` tends to `0` as `n → ∞`. -/
theorem tendsto_rowCost {β : ℕ} :
    Tendsto (rowCost β) atTop (𝓝 0) :=
  (isLittleO_one_iff ℝ).mp isLittleO_rowCost_one

end ReplacementParams

end Cslib.Complexity.SubexponentialSAT
