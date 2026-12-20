/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primal-dual optimality and Tauberian root dichotomy for `k`-step Toeplitz schedule LPs

This module solves the family of `k`-step lower-triangular Toeplitz block-schedule linear programs
arising in all-depth threshold circuit wire bounds ([ImpagliazzoPaturiSaks1997], [ChenTell2019]),
determines their exact asymptotic decay rate via the unique characteristic root `r > 1`,
establishes a Tauberian root dichotomy for Abel-summation weight profiles, and specializes the
theory to the Fibonacci schedule of [ImpagliazzoPaturiSaks1997] matching the parity circuit
exponent `1 / (F_{d+1} - 1)` in
`CslibFrontier/Computability/Circuit/Boolean/Threshold/Parity.lean`.

## Overview

Given `k ≥ 1`, a positive scale `s > 0`, and nonnegative step weights `α : Fin k → ℝ` with
`∑ j, α j > 1`, define the renewal sequence `u_0 = 1`, `u_m = ∑_{j < min(k, m)} α_j u_{m - 1 - j}`,
its partial sums `S_m = ∑_{i ≤ m} u_i`, and for `m ≥ 1` (representing `d - 1` constraints at depth
`d = m + 1 ≥ 2`) the Toeplitz operator
`L_ℓ(A) = s * (A_ℓ - ∑_{j : j + 1 ≤ ℓ} α_j A_{ℓ - (j + 1)})`.

1. **Exact primal-dual value (`isLeast_minFeasible`, `isGreatest_maxFeasible`):**
   Both the minimization LP (`L_ℓ(A) ≤ ε`, `A_{m-1} = 1`) and the monotone maximization LP
   (`ε ≤ L_ℓ(A)`, `0 ≤ A_0 ≤ ... ≤ A_{m-1} ≤ 1`) attain the same optimum `ε^*(m) = s / S_{m-1}`
   at the primal schedule `A_ℓ^* = S_ℓ / S_{m-1}`, certified by the nonnegative dual multipliers
   `y_ℓ = u_{m-1-ℓ} / S_{m-1}` summing to `1` with `∑ y_ℓ L_ℓ(A) = ε^*(m) A_{m-1}`.
2. **Characteristic root & asymptotic rate (`existsUnique_charRoot`, `tendsto_inv_optVal_rpow`):**
   The characteristic equation `∑_{j=0}^{k-1} α_j / r^{j+1} = 1` has a unique root `r > 1`.
   The partial sums obey `r^{m+1} / r^k ≤ S_m < r^{m+1} / (r - 1)` for every `m`, whence
   `(ε^*(m + 1)⁻¹)^{1 / (m + 1)} → r` as `m → ∞`.
3. **Abel-summation weights & Tauberian dichotomy (`tendsto_abelCharRoot_one_iff`):**
   For any non-increasing sequence `c : ℕ → ℝ≥0` with `c 0 > 1` converging to `c_∞`, the
   `k`-truncated Abel weights produce a non-increasing sequence of roots
   `r_k ∈ (1, c 0 / (c 0 - 1)]`
   of `(r - 1) ∑_{j=0}^{k-1} c_j / r^{j+1} = 1`, satisfying `r_k → 1 ↔ c_∞ ≥ 1`, with explicit
   lower bound `r_k > 1 + (1 - c_∞) / (2 J c 0)` when `c_∞ < 1`, and the geometric specialization
   `c_j = 3 / 2^{j+1}` giving `r_1 = 3` and `r_k ∈ (2 + 2 / 4^k, 2 + 3 / 4^k)` for `k ≥ 2`.
4. **IPS97 Fibonacci specialization (`ips97_isLeast_minFeasible`, `ips97_tendsto_goldenRatio`):**
   Setting `k = 2`, `s = 1`, `α = (1, 1)` recovers `u_m = F_{m+1}`, `S_m = F_{m+3} - 1`, exact LP
   value `ε_IPS(d) = 1 / (F_{d+1} - 1)`, characteristic root `Real.goldenRatio`, and
   `((F_{m+3} - 1) : ℝ)^{1 / (m + 1)} → Real.goldenRatio`.

## Main definitions

* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.renewalSeq`: the `k`-step renewal sequence `u_m`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.renewalPartialSum`: partial sums
  `S_m = ∑_{i ≤ m} u_i`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.toeplitzOp`: the Toeplitz schedule linear operator.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.optSchedule`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.dualMultiplier`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.optVal`: exact primal/dual certificates and LP value.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.minFeasible`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.maxFeasible`: primal/dual Toeplitz LP feasible sets.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.charFun`: characteristic function
  `∑_j α_j / r^{j+1}`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.abelAlpha`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.abelCharFn`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.abelCharRoot`: Abel-summation weights, characteristic
  function, and unique root `r_k > 1`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.ipsAlpha`: the IPS97 weight vector `(1, 1)`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.geomWeight`: the geometric profile `3 / 2^{j+1}`.

## Main results

* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.dual_telescoping`: exact dual-multiplier telescoping
  identity `∑ y_ℓ L_ℓ(A) = ε^*(m) A_{m-1}`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.isLeast_minFeasible`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.isGreatest_maxFeasible`: exact primal-dual LP value.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.existsUnique_charRoot`: existence and uniqueness of
  the characteristic root `r > 1`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.pow_div_le_renewalPartialSum`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.renewalPartialSum_lt_pow_div`: sharp finite-`m`
  exponential sandwich `r^{m+1} / r^k ≤ S_m < r^{m+1} / (r - 1)`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.tendsto_inv_optVal_rpow`: asymptotic growth rate
  `(ε^*(m+1)⁻¹)^{1 / (m+1)} → r`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.toeplitzOp_abelAlpha`: exact Abel summation form of
  `toeplitzOp`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.abelCharRoot_gt_of_eventually_le`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.tendsto_abelCharRoot_one_iff`: quantitative lower
  bound and Tauberian root dichotomy `r_k → 1 ↔ c_∞ ≥ 1`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.abelCharRoot_geom_one`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.abelCharRoot_geom_bounds`: sharp geometric root
  enclosure `r_1 = 3` and `r_k ∈ (2 + 2 / 4^k, 2 + 3 / 4^k)` for `k ≥ 2`.
* `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.optVal_ipsAlpha`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.ips97_isLeast_minFeasible`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.ips97_isGreatest_maxFeasible`,
  `Cslib.Circuits.Boolean.Threshold.ToeplitzLP.ips97_tendsto_goldenRatio`: exact Fibonacci
  primal-dual optimality and golden-ratio asymptotics for the IPS97 schedule LP.

## References

* [R. Impagliazzo, R. Paturi, M. E. Saks, *Size--Depth Tradeoffs for Threshold
  Circuits*][ImpagliazzoPaturiSaks1997]
* [L. Chen, R. Tell, *Bootstrapping Results for Threshold Circuits "Just Beyond" Known Lower
  Bounds*][ChenTell2019]
-/

public section

namespace Cslib.Circuits.Boolean.Threshold.ToeplitzLP

open Finset Filter Topology

/-! ### 1. Renewal sequence, partial sums, and Toeplitz operator -/

/-- The `k`-step renewal sequence `u_0 = 1`, `u_{m+1} = ∑_{j : j ≤ m} α_j u_{m - j}` for step
weights `α : Fin k → ℝ` (where `α j` is the weight at lag `j + 1`). -/
@[expose] noncomputable def renewalSeq {k : ℕ} (α : Fin k → ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 => ∑ j : Fin k, if j.val ≤ m then α j * renewalSeq α (m - j.val) else 0
termination_by m => m
decreasing_by omega

@[simp]
theorem renewalSeq_zero {k : ℕ} (α : Fin k → ℝ) : renewalSeq α 0 = 1 := by
  simp only [renewalSeq]

theorem renewalSeq_succ {k : ℕ} (α : Fin k → ℝ) (m : ℕ) :
    renewalSeq α (m + 1) =
      ∑ j : Fin k, if j.val ≤ m then α j * renewalSeq α (m - j.val) else 0 := by
  rw [renewalSeq]

/-- Partial sums `S_m = ∑_{i=0}^m u_i` of the `k`-step renewal sequence. -/
@[expose] noncomputable def renewalPartialSum {k : ℕ} (α : Fin k → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ range (m + 1), renewalSeq α i

@[simp]
theorem renewalPartialSum_zero {k : ℕ} (α : Fin k → ℝ) : renewalPartialSum α 0 = 1 := by
  simp only [renewalPartialSum, zero_add, range_one, sum_singleton, renewalSeq_zero]

theorem renewalPartialSum_succ {k : ℕ} (α : Fin k → ℝ) (m : ℕ) :
    renewalPartialSum α (m + 1) = renewalPartialSum α m + renewalSeq α (m + 1) := by
  simp only [renewalPartialSum, sum_range_succ]

theorem renewalSeq_nonneg {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) :
    ∀ m, 0 ≤ renewalSeq α m := fun m =>
  Nat.strongRecOn m fun
    | 0, _ => by simp only [renewalSeq_zero, zero_le_one]
    | m + 1, ih => by
      rw [renewalSeq_succ]
      exact sum_nonneg fun j _ => by
        split_ifs <;> [exact mul_nonneg (hα j) (ih _ (by omega)); exact le_rfl]

theorem one_le_renewalPartialSum {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) (m : ℕ) :
    1 ≤ renewalPartialSum α m := by
  simpa only [renewalPartialSum, renewalSeq_zero] using
    single_le_sum (fun i _ => renewalSeq_nonneg hα i) (mem_range.mpr (Nat.succ_pos m))

theorem renewalPartialSum_pos {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) (m : ℕ) :
    0 < renewalPartialSum α m :=
  lt_of_lt_of_le zero_lt_one (one_le_renewalPartialSum hα m)

theorem renewalPartialSum_mono {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) :
    Monotone (renewalPartialSum α) :=
  monotone_nat_of_le_succ fun m => by
    rw [renewalPartialSum_succ]
    linarith [renewalSeq_nonneg hα (m + 1)]

/-- Exact recurrence for the partial sums: `S_m = 1 + ∑_{j : j + 1 ≤ m} α_j S_{m - (j + 1)}`. -/
theorem renewalPartialSum_recurrence {k : ℕ} (α : Fin k → ℝ) (m : ℕ) :
    renewalPartialSum α m =
      1 + ∑ j : Fin k,
        if j.val + 1 ≤ m then α j * renewalPartialSum α (m - (j.val + 1)) else 0 := by
  induction m with
  | zero => simp [renewalPartialSum_zero]
  | succ m ih =>
    rw [renewalPartialSum_succ, ih, renewalSeq_succ, add_assoc, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [Nat.add_sub_add_right]
    split_ifs <;> try omega
    · rw [show m - j.val = (m - (j.val + 1)) + 1 by omega, renewalPartialSum_succ, mul_add]
    · simp only [show m - j.val = 0 by omega, renewalSeq_zero, renewalPartialSum_zero, zero_add]
    · simp only [add_zero]

/-- The `ℓ`-th Toeplitz schedule linear form
`L_ℓ(A) = s * (A_ℓ - ∑_{j : j + 1 ≤ ℓ} α_j A_{ℓ - (j + 1)})`. -/
@[expose] noncomputable def toeplitzOp {k m : ℕ} (s : ℝ) (α : Fin k → ℝ) (A : Fin m → ℝ)
    (ℓ : Fin m) : ℝ :=
  s * (A ℓ -
    ∑ j : Fin k, if h : j.val + 1 ≤ ℓ.val then α j * A ⟨ℓ.val - (j.val + 1), by omega⟩ else 0)

/-! ### 2. Exact primal-dual LP optimality -/

/-- Optimal primal schedule `A_ℓ^* = S_ℓ / S_{m - 1}` for `m ≥ 1`. -/
@[expose] noncomputable def optSchedule {k : ℕ} (α : Fin k → ℝ) (m : ℕ) (ℓ : Fin m) : ℝ :=
  renewalPartialSum α ℓ.val / renewalPartialSum α (m - 1)

/-- Optimal dual multipliers `y_ℓ = u_{m - 1 - ℓ} / S_{m - 1}` for `m ≥ 1`. -/
@[expose] noncomputable def dualMultiplier {k : ℕ} (α : Fin k → ℝ) (m : ℕ) (ℓ : Fin m) : ℝ :=
  renewalSeq α (m - 1 - ℓ.val) / renewalPartialSum α (m - 1)

/-- Exact primal-dual optimal value `ε^*(m) = s / S_{m - 1}`. -/
@[expose] noncomputable def optVal {k : ℕ} (s : ℝ) (α : Fin k → ℝ) (m : ℕ) : ℝ :=
  s / renewalPartialSum α (m - 1)

/-- Feasible objective values for the minimization Toeplitz LP `P_min`. -/
@[expose] def minFeasible {k : ℕ} (s : ℝ) (α : Fin k → ℝ) (m : ℕ) (hm : 0 < m) : Set ℝ :=
  {ε : ℝ | ∃ A : Fin m → ℝ, (∀ ℓ, toeplitzOp s α A ℓ ≤ ε) ∧ A ⟨m - 1, by omega⟩ = 1}

/-- Feasible objective values for the monotone maximization Toeplitz LP `P_max`. -/
@[expose] def maxFeasible {k : ℕ} (s : ℝ) (α : Fin k → ℝ) (m : ℕ) (hm : 0 < m) : Set ℝ :=
  {ε : ℝ | ∃ A : Fin m → ℝ, (∀ ℓ, ε ≤ toeplitzOp s α A ℓ) ∧
    (∀ ℓ, 0 ≤ A ℓ) ∧ Monotone A ∧ A ⟨m - 1, by omega⟩ ≤ 1}

theorem optSchedule_pos {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) (m : ℕ) (ℓ : Fin m) :
    0 < optSchedule α m ℓ :=
  div_pos (renewalPartialSum_pos hα ℓ.val) (renewalPartialSum_pos hα (m - 1))

theorem optSchedule_mono {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) (m : ℕ) :
    Monotone (optSchedule α m) := fun _ _ hij =>
  div_le_div_of_nonneg_right (renewalPartialSum_mono hα hij) (renewalPartialSum_pos hα (m - 1)).le

theorem optSchedule_last {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) {m : ℕ} (hm : 0 < m) :
    optSchedule α m ⟨m - 1, by omega⟩ = 1 :=
  div_self (renewalPartialSum_pos hα (m - 1)).ne'

theorem toeplitzOp_optSchedule {k : ℕ} (α : Fin k → ℝ) (s : ℝ) (m : ℕ) (ℓ : Fin m) :
    toeplitzOp s α (optSchedule α m) ℓ = optVal s α m := by
  simp only [toeplitzOp, optSchedule, optVal, dite_eq_ite]
  have hdiv : ∀ j : Fin k,
      (if j.val + 1 ≤ ℓ.val then
          α j * (renewalPartialSum α (ℓ.val - (j.val + 1)) / renewalPartialSum α (m - 1)) else 0) =
        (if j.val + 1 ≤ ℓ.val then α j * renewalPartialSum α (ℓ.val - (j.val + 1)) else 0) /
          renewalPartialSum α (m - 1) := fun j => by split_ifs <;> ring
  simp_rw [hdiv, ← sum_div]
  rw [renewalPartialSum_recurrence α ℓ.val]
  ring

theorem dualMultiplier_nonneg {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) (m : ℕ) (ℓ : Fin m) :
    0 ≤ dualMultiplier α m ℓ :=
  div_nonneg (renewalSeq_nonneg hα _) (renewalPartialSum_pos hα (m - 1)).le

theorem sum_dualMultiplier {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j) {m : ℕ} (hm : 0 < m) :
    ∑ ℓ : Fin m, dualMultiplier α m ℓ = 1 := by
  simp only [dualMultiplier, ← sum_div]
  have hrev : ∑ ℓ : Fin m, renewalSeq α (m - 1 - ℓ.val) = renewalPartialSum α (m - 1) := by
    rw [renewalPartialSum, show m - 1 + 1 = m by omega, ← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun ℓ => by
      simp only [Fin.revPerm_apply, Fin.val_rev, show m - (ℓ.val + 1) = m - 1 - ℓ.val by omega]
  rw [hrev, div_self (renewalPartialSum_pos hα (m - 1)).ne']

/-- Exact dual-multiplier telescoping identity:
`∑ ℓ, dualMultiplier α m ℓ * toeplitzOp s α A ℓ = optVal s α m * A_{m-1}` for every `A`. -/
theorem dual_telescoping {k m : ℕ} (hm : 0 < m) (s : ℝ) (α : Fin k → ℝ) (A : Fin m → ℝ) :
    ∑ ℓ : Fin m, dualMultiplier α m ℓ * toeplitzOp s α A ℓ =
      optVal s α m * A ⟨m - 1, by omega⟩ := by
  have hraw :
      ∑ ℓ : Fin m, renewalSeq α (m - 1 - ℓ.val) *
          (A ℓ - ∑ j : Fin k,
            if h : j.val + 1 ≤ ℓ.val then α j * A ⟨ℓ.val - (j.val + 1), by omega⟩ else 0) =
        A ⟨m - 1, by omega⟩ := by
    have hu (t : Fin m) :
        renewalSeq α (m - 1 - t.val) =
          (if t = ⟨m - 1, by omega⟩ then 1 else 0) +
            ∑ j : Fin k,
              if t.val + (j.val + 1) < m then
                α j * renewalSeq α (m - 1 - (t.val + (j.val + 1)))
              else 0 := by
      by_cases ht : t = ⟨m - 1, by omega⟩
      · subst ht
        simp [show ∀ j : Fin k, ¬ (m - 1 + (j.val + 1) < m) by omega]
      · have hlt : t.val < m - 1 := lt_of_le_of_ne (by omega) fun h => ht (Fin.ext h)
        simp only [ht, ↓reduceIte, zero_add]
        rw [show m - 1 - t.val = m - 2 - t.val + 1 by omega, renewalSeq_succ]
        refine sum_congr rfl fun j _ => ?_
        simp only [show j.val ≤ m - 2 - t.val ↔ t.val + (j.val + 1) < m by omega]
        split_ifs
        · congr 2
          omega
        · rfl
    simp_rw [mul_sub, sum_sub_distrib, mul_sum]
    conv_lhs =>
      arg 1
      simp only [hu, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
        ↓reduceIte, sum_mul]
    rw [add_sub_assoc, sub_eq_zero.mpr ?_, add_zero]
    rw [sum_comm (s := (univ : Finset (Fin m))), sum_comm (s := (univ : Finset (Fin m)))]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_filter, ← sum_subset (filter_subset (fun ℓ : Fin m => j.val + 1 ≤ ℓ.val) univ)]
    · refine sum_bij' (fun t ht => ⟨t.val + (j.val + 1), (mem_filter.mp ht).2⟩)
        (fun ℓ _ => ⟨ℓ.val - (j.val + 1), by omega⟩)
        (fun _ _ => mem_filter.mpr ⟨mem_univ _, Nat.le_add_left _ _⟩)
        (fun ℓ hℓ => mem_filter.mpr
          ⟨mem_univ _, (Nat.sub_add_cancel (mem_filter.mp hℓ).2).symm ▸ ℓ.isLt⟩)
        (fun _ _ => Fin.ext (Nat.add_sub_cancel _ _))
        (fun ℓ hℓ => Fin.ext (Nat.sub_add_cancel (mem_filter.mp hℓ).2))
        fun t _ => by
          simp only [Nat.le_add_left, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta]
          ring
    · intro ℓ _ hℓ
      have hnot : ¬ (j.val + 1 ≤ ℓ.val) := fun h => hℓ (mem_filter.mpr ⟨mem_univ _, h⟩)
      simp only [hnot, ↓reduceDIte, mul_zero]
  simp only [dualMultiplier, toeplitzOp, optVal]
  rw [← hraw]
  sum_ring

/-- Exact primal-dual optimality for the minimization Toeplitz LP `P_min`. -/
theorem isLeast_minFeasible {k m : ℕ} (hm : 0 < m) {s : ℝ} {α : Fin k → ℝ}
    (hα : ∀ j, 0 ≤ α j) :
    IsLeast (minFeasible s α m hm) (optVal s α m) := by
  refine ⟨⟨optSchedule α m, fun ℓ => (toeplitzOp_optSchedule α s m ℓ).le,
    optSchedule_last hα hm⟩, ?_⟩
  rintro ε ⟨A, hle, hlast⟩
  calc
    optVal s α m = ∑ ℓ : Fin m, dualMultiplier α m ℓ * toeplitzOp s α A ℓ := by
      rw [dual_telescoping hm s α A, hlast, mul_one]
    _ ≤ ∑ ℓ : Fin m, dualMultiplier α m ℓ * ε :=
      sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hle ℓ) (dualMultiplier_nonneg hα m ℓ)
    _ = ε := by rw [← sum_mul, sum_dualMultiplier hα hm, one_mul]

/-- Exact primal-dual optimality for the monotone maximization Toeplitz LP `P_max`. -/
theorem isGreatest_maxFeasible {k m : ℕ} (hm : 0 < m) {s : ℝ} (hs : 0 < s) {α : Fin k → ℝ}
    (hα : ∀ j, 0 ≤ α j) :
    IsGreatest (maxFeasible s α m hm) (optVal s α m) := by
  refine ⟨⟨optSchedule α m, fun ℓ => (toeplitzOp_optSchedule α s m ℓ).ge,
    fun ℓ => (optSchedule_pos hα m ℓ).le, optSchedule_mono hα m,
    (optSchedule_last hα hm).le⟩, ?_⟩
  rintro ε ⟨A, hge, _, _, hlast⟩
  calc
    ε = ∑ ℓ : Fin m, dualMultiplier α m ℓ * ε := by
      rw [← sum_mul, sum_dualMultiplier hα hm, one_mul]
    _ ≤ ∑ ℓ : Fin m, dualMultiplier α m ℓ * toeplitzOp s α A ℓ :=
      sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (hge ℓ) (dualMultiplier_nonneg hα m ℓ)
    _ = optVal s α m * A ⟨m - 1, by omega⟩ := dual_telescoping hm s α A
    _ ≤ optVal s α m :=
      mul_le_of_le_one_right (div_pos hs (renewalPartialSum_pos hα (m - 1))).le hlast

/-! ### 3. Characteristic root, exponential sandwich, and asymptotic rate -/

/-- Characteristic function `g(r) = ∑_{j=0}^{k-1} α_j / r^{j+1}` for `r > 0`. -/
@[expose] noncomputable def charFun {k : ℕ} (α : Fin k → ℝ) (r : ℝ) : ℝ :=
  ∑ j : Fin k, α j / r ^ (j.val + 1)

theorem charFun_one {k : ℕ} (α : Fin k → ℝ) : charFun α 1 = ∑ j : Fin k, α j := by
  simp only [charFun, one_pow, div_one]

theorem charFun_strictAntiOn {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hsum : 0 < ∑ j : Fin k, α j) :
    StrictAntiOn (charFun α) (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  obtain ⟨j₀, hj₀⟩ :=
    exists_lt_of_sum_lt (f := fun _ : Fin k => (0 : ℝ)) (by simpa only [sum_const_zero] using hsum)
  exact sum_lt_sum
    (fun j _ => div_le_div_of_nonneg_left (hα j) (pow_pos hr₁ _)
      (pow_le_pow_left₀ hr₁.le hlt.le _))
    ⟨j₀, mem_univ j₀, div_lt_div_of_pos_left hj₀.2 (pow_pos hr₁ _)
      (pow_lt_pow_left₀ hlt hr₁.le (Nat.succ_ne_zero _))⟩

theorem charFun_continuousOn {k : ℕ} (α : Fin k → ℝ) :
    ContinuousOn (charFun α) (Set.Ioi 0) := by
  unfold charFun
  refine Finset.induction_on univ (by simpa only [sum_empty] using continuousOn_const)
    fun a _ ha hs => ?_
  simp only [sum_insert ha]
  exact (continuousOn_const.div (continuousOn_pow (a.val + 1)) fun _ hr =>
    pow_ne_zero _ (ne_of_gt hr)).add hs

/-- Existence and uniqueness of the characteristic root `r > 1` solving `charFun α r = 1`. -/
theorem existsUnique_charRoot {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j)
    (hsum : 1 < ∑ j : Fin k, α j) :
    ∃! r : ℝ, 1 < r ∧ charFun α r = 1 := by
  set R : ℝ := ∑ j : Fin k, α j + 1
  have hR1 : 1 < R := by linarith
  have hR_le : charFun α R ≤ (∑ j : Fin k, α j) / R := by
    rw [charFun, sum_div]
    exact sum_le_sum fun j _ =>
      div_le_div_of_nonneg_left (hα j) (by linarith) (le_self_pow₀ hR1.le (Nat.succ_ne_zero _))
  have hR_lt : charFun α R < 1 :=
    hR_le.trans_lt ((div_lt_one (by linarith)).mpr (by linarith))
  obtain ⟨r, hrIcc, hr_eq⟩ := intermediate_value_Icc' hR1.le
    ((charFun_continuousOn α).mono fun _ hx => zero_lt_one.trans_le hx.1)
    ⟨hR_lt.le, (charFun_one α).symm ▸ hsum.le⟩
  have hr1 : 1 < r := hrIcc.1.lt_of_ne' fun h => by
    rw [h, charFun_one] at hr_eq
    linarith
  exact ⟨r, ⟨hr1, hr_eq⟩, fun r' ⟨hr'1, hr'_eq⟩ =>
    (charFun_strictAntiOn hα (by linarith)).injOn
      (zero_lt_one.trans hr'1) (zero_lt_one.trans hr1) (hr'_eq.trans hr_eq.symm)⟩

theorem renewalSeq_le_pow {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j)
    {r : ℝ} (hr : 1 < r) (hroot : charFun α r = 1) :
    ∀ m, renewalSeq α m ≤ r ^ m := fun m =>
  Nat.strongRecOn m fun
    | 0, _ => by simp only [renewalSeq_zero, pow_zero, le_rfl]
    | m + 1, ih => by
      rw [renewalSeq_succ]
      have hr0 : 0 < r := zero_lt_one.trans hr
      calc
        _ ≤ ∑ j : Fin k, α j * (r ^ (m + 1) / r ^ (j.val + 1)) :=
          sum_le_sum fun j _ => by
            split_ifs with h
            · rw [show r ^ (m + 1) / r ^ (j.val + 1) = r ^ (m - j.val) by
                rw [div_eq_iff (pow_ne_zero _ hr0.ne'), ← pow_add,
                  show m - j.val + (j.val + 1) = m + 1 by omega]]
              exact mul_le_mul_of_nonneg_left (ih _ (by omega)) (hα j)
            · exact mul_nonneg (hα j) (by positivity)
        _ = r ^ (m + 1) * charFun α r := by sum_ring [charFun]
        _ = r ^ (m + 1) := by rw [hroot, mul_one]

/-- Sharp upper bound on renewal partial sums: `S_m < r^{m + 1} / (r - 1)`. -/
theorem renewalPartialSum_lt_pow_div {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j)
    {r : ℝ} (hr : 1 < r) (hroot : charFun α r = 1) (m : ℕ) :
    renewalPartialSum α m < r ^ (m + 1) / (r - 1) := by
  calc
    renewalPartialSum α m ≤ ∑ i ∈ range (m + 1), r ^ i :=
      sum_le_sum fun i _ => renewalSeq_le_pow hα hr hroot i
    _ = (r ^ (m + 1) - 1) / (r - 1) := geom_sum_eq hr.ne' (m + 1)
    _ < r ^ (m + 1) / (r - 1) := div_lt_div_of_pos_right (by linarith) (by linarith)

/-- Sharp lower bound on renewal partial sums: `r^{m + 1} / r^k ≤ S_m`. -/
theorem pow_div_le_renewalPartialSum {k : ℕ} {α : Fin k → ℝ} (hα : ∀ j, 0 ≤ α j)
    {r : ℝ} (hr : 1 < r) (hroot : charFun α r = 1) :
    ∀ m, r ^ (m + 1) / r ^ k ≤ renewalPartialSum α m := fun m =>
  Nat.strongRecOn m fun m ih => by
    have hr0 : 0 < r := zero_lt_one.trans hr
    by_cases hmk : m + 1 ≤ k
    · exact ((div_le_one (pow_pos hr0 k)).mpr (pow_le_pow_right₀ hr.le hmk)).trans
        (one_le_renewalPartialSum hα m)
    · rw [renewalPartialSum_recurrence]
      have hge :
          r ^ (m + 1) / r ^ k ≤
            ∑ j : Fin k, if j.val + 1 ≤ m then
              α j * renewalPartialSum α (m - (j.val + 1)) else 0 := by
        calc
          r ^ (m + 1) / r ^ k = (r ^ (m + 1) / r ^ k) * charFun α r := by rw [hroot, mul_one]
          _ = ∑ j : Fin k, α j * (r ^ (m - (j.val + 1) + 1) / r ^ k) := by
            rw [charFun, mul_sum]
            refine sum_congr rfl fun j _ => ?_
            rw [show r ^ (m + 1) = r ^ (m - (j.val + 1) + 1) * r ^ (j.val + 1) by
              rw [← pow_add, show m - (j.val + 1) + 1 + (j.val + 1) = m + 1 by omega]]
            field_simp [pow_ne_zero _ hr0.ne']
          _ ≤ _ := sum_le_sum fun j _ => by
            simp only [show j.val + 1 ≤ m by omega, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left (ih _ (by omega)) (hα j)
      linarith

/-- Exact asymptotic growth rate of the inverse optimal LP value:
`(optVal s α (m + 1)⁻¹)^{1 / (m + 1)} → r` as `m → ∞`, where `r > 1` is the characteristic root. -/
theorem tendsto_inv_optVal_rpow {k : ℕ} {s : ℝ} (hs : 0 < s) {α : Fin k → ℝ}
    (hα : ∀ j, 0 ≤ α j) {r : ℝ} (hr : 1 < r) (hroot : charFun α r = 1) :
    Tendsto (fun m : ℕ => (optVal s α (m + 1))⁻¹ ^ ((m + 1 : ℝ)⁻¹)) atTop (nhds r) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have htend (c : ℝ) (hc : 0 < c) :
      Tendsto (fun m : ℕ => (c * r ^ (m + 1)) ^ ((m + 1 : ℝ)⁻¹)) atTop (nhds r) := by
    have hinv : Tendsto (fun m : ℕ => ((m + 1 : ℝ)⁻¹)) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcr : Tendsto (fun m : ℕ => c ^ ((m + 1 : ℝ)⁻¹) * r) atTop (nhds r) := by
      simpa only [Function.comp_def, Real.rpow_zero, one_mul] using
        ((Real.continuousAt_const_rpow hc.ne').tendsto.comp hinv).mul_const r
    refine hcr.congr fun m => ?_
    rw [Real.mul_rpow hc.le (pow_nonneg hr0.le _), ← Real.rpow_natCast r (m + 1),
      ← Real.rpow_mul hr0.le, Nat.cast_add, Nat.cast_one,
      mul_inv_cancel₀ (by positivity : (m : ℝ) + 1 ≠ 0), Real.rpow_one]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (htend (r ^ k * s)⁻¹ (by positivity))
    (htend ((r - 1) * s)⁻¹ (inv_pos.mpr (mul_pos (by linarith) hs)))
    (fun m => Real.rpow_le_rpow (by positivity) ?_ (by positivity))
    (fun m => Real.rpow_le_rpow ?_ ?_ (by positivity))
  · simp only [optVal, Nat.add_sub_cancel, inv_div, ← div_eq_inv_mul, ← div_div]
    exact div_le_div_of_nonneg_right (pow_div_le_renewalPartialSum hα hr hroot m) hs.le
  · simp only [optVal, Nat.add_sub_cancel, inv_div]
    exact div_nonneg (renewalPartialSum_pos hα m).le hs.le
  · simp only [optVal, Nat.add_sub_cancel, inv_div, ← div_eq_inv_mul, ← div_div]
    exact div_le_div_of_nonneg_right (renewalPartialSum_lt_pow_div hα hr hroot m).le hs.le

/-! ### 4. Abel-summation specialization and Tauberian root dichotomy -/

/-- `k`-truncated Abel-summation Toeplitz weights associated with a non-increasing sequence
`c : ℕ → ℝ` (0-indexed: `c 0` corresponds to `c_1`). -/
@[expose] noncomputable def abelAlpha (c : ℕ → ℝ) (k : ℕ) (j : Fin k) : ℝ :=
  if j.val + 1 < k then (c j.val - c (j.val + 1)) / (c 0 - 1) else c j.val / (c 0 - 1)

/-- Abel-summation characteristic function `f_k(r) = (r - 1) * ∑_{j=0}^{k-1} c_j / r^{j+1}`. -/
@[expose] noncomputable def abelCharFn (c : ℕ → ℝ) (k : ℕ) (r : ℝ) : ℝ :=
  (r - 1) * ∑ j : Fin k, c j.val / r ^ (j.val + 1)

theorem abelAlpha_nonneg {c : ℕ → ℝ} (hc_anti : Antitone c) (hc_nn : ∀ j, 0 ≤ c j)
    (hc0 : 1 < c 0) (k : ℕ) (j : Fin k) :
    0 ≤ abelAlpha c k j := by
  simp only [abelAlpha]
  split_ifs
  · exact div_nonneg (sub_nonneg.mpr (hc_anti (Nat.le_succ j.val))) (by linarith)
  · exact div_nonneg (hc_nn j.val) (by linarith)

theorem sum_abelAlpha {c : ℕ → ℝ} {k : ℕ} (hk : 0 < k) :
    ∑ j : Fin k, abelAlpha c k j = c 0 / (c 0 - 1) := by
  cases k with
  | zero => omega
  | succ p =>
    rw [Fin.sum_univ_castSucc]
    have hmain : ∑ j : Fin p, abelAlpha c (p + 1) j.castSucc = (c 0 - c p) / (c 0 - 1) := by
      simp only [abelAlpha, Fin.val_castSucc,
        show ∀ j : Fin p, j.val + 1 < p + 1 from fun j => by omega, ↓reduceIte, ← sum_div,
        Fin.sum_univ_eq_sum_range (fun j => c j - c (j + 1)), sum_range_sub']
    rw [hmain, abelAlpha, Fin.val_last]
    simp only [lt_self_iff_false, ↓reduceIte]
    ring

theorem one_lt_sum_abelAlpha {c : ℕ → ℝ} (hc0 : 1 < c 0) {k : ℕ} (hk : 0 < k) :
    1 < ∑ j : Fin k, abelAlpha c k j := by
  rw [sum_abelAlpha hk, one_lt_div (by linarith : 0 < c 0 - 1)]
  linarith

/-- Exact Abel-summation identity for `toeplitzOp (c 0 - 1) (abelAlpha c k)`. -/
theorem toeplitzOp_abelAlpha {c : ℕ → ℝ} (hc0 : 1 < c 0) {k m : ℕ} (hk : 0 < k)
    (A : Fin m → ℝ) (ℓ : Fin m) :
    toeplitzOp (c 0 - 1) (abelAlpha c k) A ℓ =
      (∑ j ∈ range (min k (ℓ.val + 1)),
        c j * (A ⟨ℓ.val - j, by omega⟩ -
          if h : j < ℓ.val then A ⟨ℓ.val - j - 1, by omega⟩ else 0)) - A ℓ := by
  cases k with
  | zero => omega
  | succ p =>
    have hs : c 0 - 1 ≠ 0 := by linarith
    let B : ℕ → ℝ := fun i => if h : 0 < i ∧ i ≤ m then A ⟨i - 1, by omega⟩ else 0
    have hBl : B (ℓ.val + 1) = A ℓ := by
      simp only [B, Nat.succ_pos, Nat.succ_le_of_lt ℓ.isLt, and_self, ↓reduceDIte,
        Nat.add_sub_cancel, Fin.eta]
    have hB_sub (i : ℕ) :
        B (ℓ.val - i) = if h : i < ℓ.val then A ⟨ℓ.val - i - 1, by omega⟩ else 0 := by
      by_cases hlt : i < ℓ.val
      · simp only [B, hlt, show 0 < ℓ.val - i ∧ ℓ.val - i ≤ m by omega, and_self, ↓reduceDIte]
      · simp only [B, hlt, show ¬ (0 < ℓ.val - i ∧ ℓ.val - i ≤ m) by omega, ↓reduceDIte]
    have hlhs :
        (∑ j ∈ range (min (p + 1) (ℓ.val + 1)),
          c j * (A ⟨ℓ.val - j, by omega⟩ -
            if h : j < ℓ.val then A ⟨ℓ.val - j - 1, by omega⟩ else 0)) =
        ∑ j ∈ range (p + 1), c j * (B (ℓ.val + 1 - j) - B (ℓ.val - j)) := by
      rw [← sum_subset (range_mono (min_le_left (p + 1) (ℓ.val + 1)))]
      · refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        rw [hB_sub j]
        simp only [B, show 0 < ℓ.val + 1 - j ∧ ℓ.val + 1 - j ≤ m by omega, and_self, ↓reduceDIte,
          show ℓ.val + 1 - j - 1 = ℓ.val - j by omega]
      · intro j hj hnot
        rw [mem_range] at hj hnot
        rw [show ℓ.val + 1 - j = 0 by omega, show ℓ.val - j = 0 by omega, sub_self, mul_zero]
    have htel :
        (∑ j ∈ range (p + 1), c j * (B (ℓ.val + 1 - j) - B (ℓ.val - j))) =
          c 0 * B (ℓ.val + 1) - (∑ j ∈ range p, (c j - c (j + 1)) * B (ℓ.val - j)) -
            c p * B (ℓ.val - p) := by
      simp_rw [mul_sub, sum_sub_distrib]
      rw [sum_range_succ' (fun j => c j * B (ℓ.val + 1 - j)), Nat.sub_zero,
        sum_range_succ (fun j => c j * B (ℓ.val - j))]
      simp_rw [Nat.add_sub_add_right]
      sum_ring
    have hrhs :
        toeplitzOp (c 0 - 1) (abelAlpha c (p + 1)) A ℓ =
          (c 0 - 1) * B (ℓ.val + 1) -
            ((∑ j ∈ range p, (c j - c (j + 1)) * B (ℓ.val - j)) + c p * B (ℓ.val - p)) := by
      rw [toeplitzOp, hBl, mul_sub, mul_sum, Fin.sum_univ_castSucc, ← Fin.sum_univ_eq_sum_range]
      congr 1
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        simp only [hB_sub, abelAlpha, Fin.val_castSucc, show j.val + 1 < p + 1 by omega, ↓reduceIte,
          Nat.succ_le_iff, Nat.sub_sub]
        split_ifs <;> [field_simp [hs]; simp only [mul_zero]]
      · simp only [hB_sub, abelAlpha, Fin.val_last, lt_self_iff_false, ↓reduceIte, Nat.succ_le_iff,
          Nat.sub_sub]
        split_ifs <;> [field_simp [hs]; simp only [mul_zero]]
    linarith

/-- Exact algebraic relation `f_k(r) = c_0 - (c_0 - 1) g_k(r)` for `r ≠ 0` and `k ≥ 1`. -/
theorem abelCharFn_eq {c : ℕ → ℝ} (hc0 : 1 < c 0) {k : ℕ} (hk : 0 < k) {r : ℝ} (hr : r ≠ 0) :
    abelCharFn c k r = c 0 - (c 0 - 1) * charFun (abelAlpha c k) r := by
  cases k with
  | zero => omega
  | succ p =>
    have hs : c 0 - 1 ≠ 0 := by linarith
    have hmul :
        (c 0 - 1) * charFun (abelAlpha c (p + 1)) r =
          (∑ j : Fin p, (c j.val - c (j.val + 1)) / r ^ (j.val + 1)) + c p / r ^ (p + 1) := by
      rw [charFun, mul_sum, Fin.sum_univ_castSucc]
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        simp only [abelAlpha, Fin.val_castSucc, show j.val + 1 < p + 1 by omega, ↓reduceIte]
        field_simp [hs]
      · simp only [abelAlpha, Fin.val_last, lt_self_iff_false, ↓reduceIte]
        field_simp [hs]
    have hfn :
        abelCharFn c (p + 1) r =
          c 0 - (∑ j : Fin p, (c j.val - c (j.val + 1)) / r ^ (j.val + 1)) - c p / r ^ (p + 1) := by
      have hexp :
          abelCharFn c (p + 1) r =
            (∑ j : Fin (p + 1), c j.val / r ^ j.val) -
              ∑ j : Fin (p + 1), c j.val / r ^ (j.val + 1) := by
        rw [abelCharFn, sub_mul, one_mul, mul_sum]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [pow_succ']
        field_simp [hr, pow_ne_zero _ hr]
      rw [hexp, Fin.sum_univ_succ (f := fun j : Fin (p + 1) => c j.val / r ^ j.val),
        Fin.sum_univ_castSucc (f := fun j : Fin (p + 1) => c j.val / r ^ (j.val + 1))]
      simp only [Fin.val_zero, pow_zero, div_one, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
      sum_ring
    linarith

theorem abelCharFn_strictMonoOn {c : ℕ → ℝ} (hc_anti : Antitone c) (hc_nn : ∀ j, 0 ≤ c j)
    (hc0 : 1 < c 0) {k : ℕ} (hk : 0 < k) :
    StrictMonoOn (abelCharFn c k) (Set.Ioi 0) := fun _ hr₁ _ hr₂ hlt => by
  rw [abelCharFn_eq hc0 hk hr₁.ne', abelCharFn_eq hc0 hk hr₂.ne']
  have := charFun_strictAntiOn (abelAlpha_nonneg hc_anti hc_nn hc0 k)
    (zero_lt_one.trans (one_lt_sum_abelAlpha hc0 hk)) hr₁ hr₂ hlt
  nlinarith

/-- Unique characteristic root `r_k > 1` of `abelCharFn c k r = 1` for a non-increasing
nonnegative sequence `c` with `c 0 > 1` and truncation order `k ≥ 1`. -/
@[expose] noncomputable def abelCharRoot (c : ℕ → ℝ) (hc_anti : Antitone c)
    (hc_nn : ∀ j, 0 ≤ c j) (hc0 : 1 < c 0) (k : ℕ) (hk : 0 < k) : ℝ :=
  (existsUnique_charRoot (abelAlpha_nonneg hc_anti hc_nn hc0 k)
    (one_lt_sum_abelAlpha hc0 hk)).exists.choose

theorem one_lt_abelCharRoot {c : ℕ → ℝ} (hc_anti : Antitone c) (hc_nn : ∀ j, 0 ≤ c j)
    (hc0 : 1 < c 0) {k : ℕ} (hk : 0 < k) :
    1 < abelCharRoot c hc_anti hc_nn hc0 k hk :=
  ((existsUnique_charRoot (abelAlpha_nonneg hc_anti hc_nn hc0 k)
    (one_lt_sum_abelAlpha hc0 hk)).exists.choose_spec).1

theorem abelCharFn_abelCharRoot {c : ℕ → ℝ} (hc_anti : Antitone c) (hc_nn : ∀ j, 0 ≤ c j)
    (hc0 : 1 < c 0) {k : ℕ} (hk : 0 < k) :
    abelCharFn c k (abelCharRoot c hc_anti hc_nn hc0 k hk) = 1 := by
  have hspec := (existsUnique_charRoot (abelAlpha_nonneg hc_anti hc_nn hc0 k)
    (one_lt_sum_abelAlpha hc0 hk)).exists.choose_spec
  rw [abelCharRoot, abelCharFn_eq hc0 hk (by linarith [hspec.1]), hspec.2]
  ring

theorem abelCharRoot_le {c : ℕ → ℝ} (hc_anti : Antitone c) (hc_nn : ∀ j, 0 ≤ c j)
    (hc0 : 1 < c 0) {k : ℕ} (hk : 0 < k) :
    abelCharRoot c hc_anti hc_nn hc0 k hk ≤ c 0 / (c 0 - 1) := by
  suffices ∀ r : ℝ, 1 < r → abelCharFn c k r = 1 → r ≤ c 0 / (c 0 - 1) from
    this _ (one_lt_abelCharRoot hc_anti hc_nn hc0 hk) (abelCharFn_abelCharRoot hc_anti hc_nn hc0 hk)
  intro r hr1 hfn
  have h0 : c 0 / r ≤ ∑ j : Fin k, c j.val / r ^ (j.val + 1) := by
    simpa only [zero_add, pow_one] using
      single_le_sum (f := fun j : Fin k => c j.val / r ^ (j.val + 1))
        (fun j _ => div_nonneg (hc_nn j.val) (by positivity)) (mem_univ ⟨0, hk⟩)
  have h1 : (r - 1) * (c 0 / r) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h0 (by linarith : 0 ≤ r - 1)).trans_eq hfn
  rw [← mul_div_assoc, div_le_one (by linarith : 0 < r)] at h1
  rw [le_div_iff₀ (by linarith : 0 < c 0 - 1)]
  linarith

theorem abelCharRoot_eq_of_abelCharFn_eq {c : ℕ → ℝ} (hc_anti : Antitone c)
    (hc_nn : ∀ j, 0 ≤ c j) (hc0 : 1 < c 0) {k : ℕ} (hk : 0 < k)
    {r : ℝ} (hr1 : 1 < r) (heq : abelCharFn c k r = 1) :
    abelCharRoot c hc_anti hc_nn hc0 k hk = r :=
  (abelCharFn_strictMonoOn hc_anti hc_nn hc0 hk).injOn
    (zero_lt_one.trans (one_lt_abelCharRoot hc_anti hc_nn hc0 hk))
    (zero_lt_one.trans hr1) ((abelCharFn_abelCharRoot hc_anti hc_nn hc0 hk).trans heq.symm)

theorem abelCharRoot_antitone {c : ℕ → ℝ} (hc_anti : Antitone c) (hc_nn : ∀ j, 0 ≤ c j)
    (hc0 : 1 < c 0) :
    Antitone (fun k : ℕ => abelCharRoot c hc_anti hc_nn hc0 (k + 1) (Nat.succ_pos k)) :=
  antitone_nat_of_succ_le fun k => by
    suffices ∀ r₁ r₂ : ℝ, 1 < r₁ → 1 < r₂ →
        abelCharFn c (k + 1) r₁ = 1 → abelCharFn c (k + 2) r₂ = 1 → r₂ ≤ r₁ from
      this _ _ (one_lt_abelCharRoot hc_anti hc_nn hc0 (Nat.succ_pos k))
        (one_lt_abelCharRoot hc_anti hc_nn hc0 (Nat.succ_pos (k + 1)))
        (abelCharFn_abelCharRoot hc_anti hc_nn hc0 (Nat.succ_pos k))
        (abelCharFn_abelCharRoot hc_anti hc_nn hc0 (Nat.succ_pos (k + 1)))
    intro r₁ r₂ hr₁ hr₂ h1 h2
    refine ((abelCharFn_strictMonoOn hc_anti hc_nn hc0 (Nat.succ_pos (k + 1))).le_iff_le
      (zero_lt_one.trans hr₂) (zero_lt_one.trans hr₁)).mp ?_
    rw [h2, ← h1]
    simp only [abelCharFn, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, mul_add]
    have : 0 ≤ (r₁ - 1) * (c (k + 1) / r₁ ^ (k + 2)) :=
      mul_nonneg (by linarith) (div_nonneg (hc_nn _) (by positivity))
    linarith

/-- Quantitative lower bound on `abelCharRoot`: whenever `c_j ≤ (1 + c_∞) / 2` for all `j ≥ J`
(with `J ≥ 1`), every root obeys `1 + (1 - c_∞) / (2 * J * c 0) < r_k`. -/
theorem abelCharRoot_gt_of_eventually_le {c : ℕ → ℝ} (hc_anti : Antitone c)
    (hc_nn : ∀ j, 0 ≤ c j) (hc0 : 1 < c 0) {c_inf : ℝ}
    {J : ℕ} (hJ : 1 ≤ J) (hJ_bound : ∀ j, J ≤ j → c j ≤ (1 + c_inf) / 2)
    {k : ℕ} (hk : 0 < k) :
    1 + (1 - c_inf) / (2 * (J : ℝ) * c 0) < abelCharRoot c hc_anti hc_nn hc0 k hk := by
  suffices ∀ r : ℝ, 1 < r → abelCharFn c k r = 1 →
      1 + (1 - c_inf) / (2 * (J : ℝ) * c 0) < r from
    this _ (one_lt_abelCharRoot hc_anti hc_nn hc0 hk) (abelCharFn_abelCharRoot hc_anti hc_nn hc0 hk)
  intro r hr1 hfn
  have hr0 : 0 < r := zero_lt_one.trans hr1
  have hhead : ∑ j ∈ range J, c j / r ^ (j + 1) < (J : ℝ) * c 0 := by
    calc
      ∑ j ∈ range J, c j / r ^ (j + 1) ≤ ∑ j ∈ range J, c 0 / r ^ (j + 1) :=
        sum_le_sum fun j _ => div_le_div_of_nonneg_right (hc_anti (Nat.zero_le j)) (by positivity)
      _ < ∑ _j ∈ range J, c 0 :=
        sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega)) fun j _ =>
          div_lt_self (by linarith) (one_lt_pow₀ hr1 (Nat.succ_ne_zero j))
      _ = (J : ℝ) * c 0 := by rw [sum_const, card_range, nsmul_eq_mul]
  have htail : (r - 1) * ∑ j ∈ range (max k J - J), c (J + j) / r ^ (J + j + 1) ≤
      (1 + c_inf) / 2 := by
    have hstep : ∀ j, (r - 1) * (c (J + j) / r ^ (J + j + 1)) =
        c (J + j) * (1 / r ^ (J + j) - 1 / r ^ (J + (j + 1))) := fun j => by
      rw [show J + (j + 1) = J + j + 1 by omega, pow_succ]
      field_simp [hr0.ne']
    have hsub_nn : ∀ j, 0 ≤ (1 : ℝ) / r ^ (J + j) - 1 / r ^ (J + (j + 1)) := fun j =>
      sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_right₀ hr1.le (by omega)))
    calc
      (r - 1) * ∑ j ∈ range (max k J - J), c (J + j) / r ^ (J + j + 1)
        = ∑ j ∈ range (max k J - J), c (J + j) * (1 / r ^ (J + j) - 1 / r ^ (J + (j + 1))) := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => hstep j
      _ ≤ ∑ j ∈ range (max k J - J),
            ((1 + c_inf) / 2) * (1 / r ^ (J + j) - 1 / r ^ (J + (j + 1))) :=
          sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hJ_bound _ (Nat.le_add_right J j)) (hsub_nn j)
      _ = ((1 + c_inf) / 2) * ((1 : ℝ) / r ^ J - 1 / r ^ (J + (max k J - J))) := by
          rw [← mul_sum, sum_range_sub' (fun j => (1 : ℝ) / r ^ (J + j)), Nat.add_zero]
      _ ≤ (1 + c_inf) / 2 := by
          refine mul_le_of_le_one_right (by linarith [hJ_bound J le_rfl, hc_nn J]) ?_
          have : (1 : ℝ) / r ^ J ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hr1.le) (by positivity)
          have : (0 : ℝ) ≤ 1 / r ^ (J + (max k J - J)) := by positivity
          linarith
  have hsum : ∑ j : Fin k, c j.val / r ^ (j.val + 1) ≤
      (∑ j ∈ range J, c j / r ^ (j + 1)) +
        ∑ j ∈ range (max k J - J), c (J + j) / r ^ (J + j + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => c j / r ^ (j + 1)), ← sum_range_add,
      show J + (max k J - J) = max k J by omega]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left k J)) fun j _ _ =>
      div_nonneg (hc_nn j) (by positivity)
  have h1 : (1 : ℝ) = (r - 1) * ∑ j : Fin k, c j.val / r ^ (j.val + 1) := hfn.symm
  have h2 : (r - 1) * ∑ j ∈ range J, c j / r ^ (j + 1) < (r - 1) * ((J : ℝ) * c 0) :=
    mul_lt_mul_of_pos_left hhead (by linarith)
  have h3 := mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ r - 1)
  have hJpos : (0 : ℝ) < J := Nat.cast_pos.2 (by omega)
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
  linarith

/-- Tauberian root dichotomy: for any non-increasing nonnegative sequence `c` with `c 0 > 1`
converging to `c_inf`, the sequence of truncated roots `abelCharRoot c ... (k + 1)` converges to
`1` if and only if `1 ≤ c_inf`. -/
theorem tendsto_abelCharRoot_one_iff {c : ℕ → ℝ} (hc_anti : Antitone c)
    (hc_nn : ∀ j, 0 ≤ c j) (hc0 : 1 < c 0) {c_inf : ℝ} (hc_lim : Tendsto c atTop (nhds c_inf)) :
    Tendsto (fun k : ℕ => abelCharRoot c hc_anti hc_nn hc0 (k + 1) (Nat.succ_pos k))
      atTop (nhds 1) ↔ 1 ≤ c_inf := by
  constructor
  · intro hr_lim
    by_contra hlt
    push Not at hlt
    obtain ⟨J₀, hJ₀⟩ := Filter.eventually_atTop.mp
      (hc_lim.eventually (gt_mem_nhds (by linarith : c_inf < (1 + c_inf) / 2)))
    set J := max 1 J₀
    have hlim_ge := ge_of_tendsto hr_lim <| Eventually.of_forall fun k =>
      (abelCharRoot_gt_of_eventually_le hc_anti hc_nn hc0 (le_max_left 1 J₀)
        (fun j hj => (hJ₀ j (le_trans (le_max_right 1 J₀) hj)).le) (Nat.succ_pos k)).le
    have hJpos : (0 : ℝ) < J := Nat.cast_pos.2 (lt_of_lt_of_le zero_lt_one (le_max_left 1 J₀))
    have : 0 < (1 - c_inf) / (2 * (J : ℝ) * c 0) := div_pos (by linarith) (by positivity)
    linarith
  · intro hc_ge
    have hcj : ∀ j, 1 ≤ c j := fun j =>
      hc_ge.trans (le_of_tendsto hc_lim (eventually_atTop.mpr ⟨j, fun _ hn => hc_anti hn⟩))
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun k =>
      ha.trans (one_lt_abelCharRoot hc_anti hc_nn hc0 (Nat.succ_pos k)), fun b hb => ?_⟩
    have hb0 : 0 < b := zero_lt_one.trans hb
    have hpow : Tendsto (fun k : ℕ => b⁻¹ ^ (k + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hb)).comp (tendsto_add_atTop_nat 1)
    have hpos : 0 < (c 0 - 1) * (b - 1) / b :=
      div_pos (mul_pos (by linarith) (by linarith)) hb0
    filter_upwards [hpow.eventually (gt_mem_nhds hpos)] with k hk
    have htel : (b - 1) * ∑ j ∈ range (k + 1), (1 : ℝ) / b ^ (j + 1) = 1 - b⁻¹ ^ (k + 1) := by
      rw [inv_pow, ← one_div, mul_sum]
      calc
        ∑ j ∈ range (k + 1), (b - 1) * (1 / b ^ (j + 1))
          = ∑ j ∈ range (k + 1), (1 / b ^ j - 1 / b ^ (j + 1)) :=
            sum_congr rfl fun j _ => by
              rw [pow_succ]
              field_simp [hb0.ne']
        _ = 1 / b ^ 0 - 1 / b ^ (k + 1) := sum_range_sub' (fun j => (1 : ℝ) / b ^ j) (k + 1)
        _ = 1 - 1 / b ^ (k + 1) := by simp only [pow_zero, div_one]
    have hge : (c 0 - 1) * (b - 1) / b + (1 - b⁻¹ ^ (k + 1)) ≤ abelCharFn c (k + 1) b := by
      rw [← htel, abelCharFn, Fin.sum_univ_eq_sum_range (fun j => c j / b ^ (j + 1)),
        sum_range_succ', sum_range_succ']
      have htail : ∑ j ∈ range k, (1 : ℝ) / b ^ (j + 1 + 1) ≤
          ∑ j ∈ range k, c (j + 1) / b ^ (j + 1 + 1) :=
        sum_le_sum fun j _ => div_le_div_of_nonneg_right (hcj _) (by positivity)
      simp only [zero_add, pow_one]
      have hhead : (c 0 - 1) * (b - 1) / b + (b - 1) * (1 / b) = (b - 1) * (c 0 / b) := by ring
      linarith [mul_le_mul_of_nonneg_left htail (by linarith : 0 ≤ b - 1)]
    have hlt : abelCharFn c (k + 1) (abelCharRoot c hc_anti hc_nn hc0 (k + 1) (Nat.succ_pos k)) <
        abelCharFn c (k + 1) b := by
      rw [abelCharFn_abelCharRoot]
      linarith
    exact ((abelCharFn_strictMonoOn hc_anti hc_nn hc0 (Nat.succ_pos k)).lt_iff_lt
      (zero_lt_one.trans (one_lt_abelCharRoot _ _ _ _)) hb0).mp hlt

/-- Explicit geometric profile `c_j = 3 / 2^{j+1}` (0-indexed: `c 0 = 3 / 2 > 1`). -/
@[expose] noncomputable def geomWeight (j : ℕ) : ℝ :=
  3 / 2 ^ (j + 1)

theorem geomWeight_antitone : Antitone geomWeight := fun _ _ hij =>
  div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hij 1))

theorem geomWeight_nonneg (j : ℕ) : 0 ≤ geomWeight j := by
  unfold geomWeight
  positivity

theorem one_lt_geomWeight_zero : 1 < geomWeight 0 := by
  unfold geomWeight
  norm_num

private theorem abelCharFn_geomWeight (k : ℕ) {r : ℝ} (hr : 1 < r) :
    abelCharFn geomWeight k r = 3 * (r - 1) * (1 - (2 * r)⁻¹ ^ k) / (2 * r - 1) := by
  have htel : (2 * r - 1) * ∑ j ∈ range k, (1 : ℝ) / (2 * r) ^ (j + 1) = 1 - (2 * r)⁻¹ ^ k := by
    rw [inv_pow, ← one_div, mul_sum]
    calc
      ∑ j ∈ range k, (2 * r - 1) * (1 / (2 * r) ^ (j + 1))
        = ∑ j ∈ range k, (1 / (2 * r) ^ j - 1 / (2 * r) ^ (j + 1)) :=
          sum_congr rfl fun j _ => by
            rw [pow_succ]
            field_simp [show 2 * r ≠ 0 by linarith]
      _ = 1 / (2 * r) ^ 0 - 1 / (2 * r) ^ k := sum_range_sub' (fun j => (1 : ℝ) / (2 * r) ^ j) k
      _ = 1 - 1 / (2 * r) ^ k := by simp only [pow_zero, div_one]
  have hsum : ∑ j : Fin k, geomWeight j.val / r ^ (j.val + 1) =
      3 * ∑ j ∈ range k, (1 : ℝ) / (2 * r) ^ (j + 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => geomWeight j / r ^ (j + 1)), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [geomWeight, mul_pow]
    ring
  rw [abelCharFn, hsum, ← htel, eq_div_iff (by linarith : 2 * r - 1 ≠ 0)]
  ring

theorem abelCharRoot_geom_one :
    abelCharRoot geomWeight geomWeight_antitone geomWeight_nonneg one_lt_geomWeight_zero 1
      Nat.one_pos = 3 := by
  refine abelCharRoot_eq_of_abelCharFn_eq _ _ _ _ (by norm_num) ?_
  rw [abelCharFn_geomWeight 1 (by norm_num)]
  norm_num

/-- Sharp geometric root enclosure: for all `k ≥ 2`,
`2 + 2 / 4^k < r_k < 2 + 3 / 4^k` for `geomWeight j = 3 / 2^{j+1}`. -/
theorem abelCharRoot_geom_bounds {k : ℕ} (hk : 2 ≤ k) :
    2 + 2 / (4 : ℝ) ^ k <
        abelCharRoot geomWeight geomWeight_antitone geomWeight_nonneg one_lt_geomWeight_zero k
          (by omega) ∧
      abelCharRoot geomWeight geomWeight_antitone geomWeight_nonneg one_lt_geomWeight_zero k
          (by omega) <
        2 + 3 / (4 : ℝ) ^ k := by
  have hk0 : 0 < k := by omega
  suffices ∀ r : ℝ, 1 < r → abelCharFn geomWeight k r = 1 →
      2 + 2 / (4 : ℝ) ^ k < r ∧ r < 2 + 3 / (4 : ℝ) ^ k from
    this _ (one_lt_abelCharRoot _ _ _ hk0) (abelCharFn_abelCharRoot _ _ _ hk0)
  intro r hr1 hfk
  rw [abelCharFn_geomWeight k hr1, div_eq_one_iff_eq (by linarith : 2 * r - 1 ≠ 0), inv_pow] at hfk
  have hdiff : (r - 2) * (2 * r) ^ k = 3 * (r - 1) := by
    field_simp [show (2 * r) ≠ 0 by linarith] at hfk
    rw [mul_comm r 2] at hfk
    linarith
  have hr2 : 2 < r := by
    have h2rk : (0 : ℝ) < (2 * r) ^ k := by positivity
    nlinarith only [hdiff, hr1, h2rk]
  have h4k : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have hub : r < 2 + 3 / (4 : ℝ) ^ k := by
    have h1t : r - 1 < (1 + (r - 2) / 2) ^ k :=
      lt_of_lt_of_le (by nlinarith only [hr2]) (pow_le_pow_right₀ (by linarith) hk)
    have hpow : (4 : ℝ) ^ k * (r - 1) < (2 * r) ^ k := by
      rw [show (2 * r) ^ k = (4 : ℝ) ^ k * (1 + (r - 2) / 2) ^ k by
        rw [← mul_pow, show (4 : ℝ) * (1 + (r - 2) / 2) = 2 * r by ring]]
      exact mul_lt_mul_of_pos_left h1t h4k
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ h4k]
    nlinarith only [hdiff, hpow, hr1, hr2]
  have hlb : 2 + 2 / (4 : ℝ) ^ k < r := by
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h8k : (8 : ℝ) * k ≤ (4 : ℝ) ^ k := by
      have h1 := one_add_mul_sub_le_pow (a := (4 : ℝ)) (by norm_num) (k - 1)
      have hpow4 : (4 : ℝ) ^ k = (4 : ℝ) ^ (k - 1) * 4 := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h1
      linarith
    set x : ℝ := 3 / (2 * (4 : ℝ) ^ k) with hx_def
    have hx_pos : 0 < x := by positivity
    have hkx : (k : ℝ) * x ≤ 3 / 16 := by
      rw [hx_def, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith
    have hx_le1 : x ≤ 1 := by nlinarith only [hk2, hkx, hx_pos]
    have h1sub : (13 / 16 : ℝ) ≤ (1 - x) ^ k := by
      have hbern := one_add_mul_sub_le_pow (a := 1 - x) (by linarith) k
      rw [show 1 - x - 1 = -x by ring, mul_neg] at hbern
      linarith
    have hprod : (1 + x) ^ k * (1 - x) ^ k < 1 := by
      rw [← mul_pow]
      exact pow_lt_one₀ (mul_nonneg (by linarith) (by linarith))
        (by nlinarith only [hx_pos]) hk0.ne'
    have h1add : (1 + x) ^ k < 3 / 2 := by nlinarith only [h1sub, hprod]
    have hr2x : r / 2 < 1 + x := by
      rw [hx_def, show 3 / (2 * (4 : ℝ) ^ k) = 3 / (4 : ℝ) ^ k / 2 by ring]
      linarith
    have hpow : (2 * r) ^ k < (4 : ℝ) ^ k * (3 / 2) := by
      rw [show (2 * r) ^ k = (4 : ℝ) ^ k * (r / 2) ^ k by
        rw [← mul_pow, show (4 : ℝ) * (r / 2) = 2 * r by ring]]
      exact mul_lt_mul_of_pos_left
        ((pow_lt_pow_left₀ hr2x (by linarith) hk0.ne').trans h1add) h4k
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ h4k]
    nlinarith only [hdiff, hr2, hpow]
  exact ⟨hlb, hub⟩

/-! ### 5. IPS97 Fibonacci specialization -/

/-- The 2-step IPS97 weight vector `α = (1, 1)` producing the Fibonacci schedule LP. -/
@[expose] def ipsAlpha : Fin 2 → ℝ := fun _ => 1

theorem ipsAlpha_nonneg (j : Fin 2) : 0 ≤ ipsAlpha j := by
  simp only [ipsAlpha, zero_le_one]

theorem sum_ipsAlpha : ∑ j : Fin 2, ipsAlpha j = 2 := by
  simp only [ipsAlpha, Fin.sum_univ_two]
  norm_num

theorem renewalSeq_ipsAlpha : ∀ m : ℕ, renewalSeq ipsAlpha m = (Nat.fib (m + 1) : ℝ)
  | 0 => by simp [renewalSeq_zero]
  | 1 => by simp [renewalSeq_succ, ipsAlpha]
  | m + 2 => by
    rw [renewalSeq_succ, Fin.sum_univ_two]
    simp only [ipsAlpha, Fin.val_zero, Fin.val_one, Nat.le_add_left, ↓reduceIte,
      one_mul, Nat.sub_zero, Nat.add_sub_cancel, renewalSeq_ipsAlpha (m + 1),
      renewalSeq_ipsAlpha m]
    push_cast [Nat.fib_add_two]
    ring

theorem renewalPartialSum_ipsAlpha (m : ℕ) :
    renewalPartialSum ipsAlpha m = (Nat.fib (m + 3) : ℝ) - 1 := by
  induction m with
  | zero =>
    rw [renewalPartialSum_zero, show Nat.fib 3 = 2 by decide]
    norm_num
  | succ m ih =>
    rw [renewalPartialSum_succ, ih, renewalSeq_ipsAlpha,
      show m + 1 + 3 = (m + 2) + 2 by omega, Nat.fib_add_two (n := m + 2)]
    push_cast
    ring

/-- Exact IPS97 LP optimal value `ε_IPS(d) = 1 / (F_{d+1} - 1)` for all depths `d ≥ 2`. -/
theorem optVal_ipsAlpha {d : ℕ} (hd : 2 ≤ d) :
    optVal 1 ipsAlpha (d - 1) = ((Nat.fib (d + 1) : ℝ) - 1)⁻¹ := by
  rw [optVal, renewalPartialSum_ipsAlpha, one_div, show d - 1 - 1 + 3 = d + 1 by omega]

theorem optSchedule_ipsAlpha {d : ℕ} (hd : 2 ≤ d) (ℓ : Fin (d - 1)) :
    optSchedule ipsAlpha (d - 1) ℓ =
      ((Nat.fib (ℓ.val + 3) : ℝ) - 1) / ((Nat.fib (d + 1) : ℝ) - 1) := by
  rw [optSchedule, renewalPartialSum_ipsAlpha, renewalPartialSum_ipsAlpha,
    show d - 1 - 1 + 3 = d + 1 by omega]

theorem dualMultiplier_ipsAlpha {d : ℕ} (hd : 2 ≤ d) (ℓ : Fin (d - 1)) :
    dualMultiplier ipsAlpha (d - 1) ℓ =
      (Nat.fib (d - 1 - ℓ.val) : ℝ) / ((Nat.fib (d + 1) : ℝ) - 1) := by
  rw [dualMultiplier, renewalSeq_ipsAlpha, renewalPartialSum_ipsAlpha,
    show d - 1 - 1 - ℓ.val + 1 = d - 1 - ℓ.val by omega, show d - 1 - 1 + 3 = d + 1 by omega]

/-- Exact Fibonacci primal-dual optimality for the IPS97 single-layer block-schedule minimization LP
for every depth `d ≥ 2`. -/
theorem ips97_isLeast_minFeasible {d : ℕ} (hd : 2 ≤ d) :
    IsLeast (minFeasible 1 ipsAlpha (d - 1) (by omega)) (((Nat.fib (d + 1) : ℝ) - 1)⁻¹) := by
  rw [← optVal_ipsAlpha hd]
  exact isLeast_minFeasible (by omega) ipsAlpha_nonneg

/-- Exact Fibonacci primal-dual optimality for the IPS97 monotone maximization LP for every
depth `d ≥ 2`. -/
theorem ips97_isGreatest_maxFeasible {d : ℕ} (hd : 2 ≤ d) :
    IsGreatest (maxFeasible 1 ipsAlpha (d - 1) (by omega)) (((Nat.fib (d + 1) : ℝ) - 1)⁻¹) := by
  rw [← optVal_ipsAlpha hd]
  exact isGreatest_maxFeasible (by omega) zero_lt_one ipsAlpha_nonneg

/-- The golden ratio `φ = (1 + √5) / 2` is the unique characteristic root `> 1` of the IPS97
Fibonacci schedule LP. -/
theorem charFun_ipsAlpha_goldenRatio : charFun ipsAlpha Real.goldenRatio = 1 := by
  set φ : ℝ := Real.goldenRatio
  have hφ : φ ≠ 0 := Real.goldenRatio_pos.ne'
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  rw [charFun, Fin.sum_univ_two]
  simp only [ipsAlpha, Fin.val_zero, Fin.val_one, zero_add, pow_one, Nat.reduceAdd]
  field_simp [hφ]
  linarith

/-- Exact golden-ratio asymptotic limit for the inverse IPS97 optimal exponent:
`((F_{m+3} - 1) : ℝ)^{1 / (m + 1)} → Real.goldenRatio` as `m → ∞`. -/
theorem ips97_tendsto_goldenRatio :
    Tendsto (fun m : ℕ => ((Nat.fib (m + 3) : ℝ) - 1) ^ ((m + 1 : ℝ)⁻¹))
      atTop (nhds Real.goldenRatio) :=
  (tendsto_inv_optVal_rpow zero_lt_one ipsAlpha_nonneg Real.one_lt_goldenRatio
    charFun_ipsAlpha_goldenRatio).congr fun m => by
      rw [optVal, Nat.add_sub_cancel, renewalPartialSum_ipsAlpha, one_div, inv_inv]

end Cslib.Circuits.Boolean.Threshold.ToeplitzLP
