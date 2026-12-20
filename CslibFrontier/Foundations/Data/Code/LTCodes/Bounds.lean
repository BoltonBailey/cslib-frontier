/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LTCodes.Basic

import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LT Codes: Robust Soliton Release-Rate and Coverage Bounds

This module proves the three non-asymptotic analytic estimates on the Robust Soliton distribution
(`robustSoliton`) powering LT peeling recovery [Luby2002].

## Main results

* `robustSoliton_release_ge_phase1A`: for `R ≤ L ≤ K - 1`, `K * β * q(L) ≥ 1 + R / (L + 1)`.
* `robustSoliton_release_ge_phase1B`: for `R / (8 * log (R / δ)) ≤ L ≤ R`,
  `K * β * q(L) ≥ 1 + 1 / 18`.
* `robustSoliton_cov_sum_ge`: for `1 ≤ L ≤ R / (4 * log (R / δ))`,
  `K * β * ltCoverageProb K (robustSoliton K R δ) L ≥ log (K / L) + log (R / δ) - 3 / 4`.

## References

* M. Luby, *LT Codes*, Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer
  Science (FOCS 2002), pp. 271–280, doi:10.1109/SFCS.2002.1181950 [Luby2002].
-/

public section

namespace Cslib.Code.LTCodes

open scoped BigOperators

/-! ### Analytic and Binomial Helpers -/

/-- Lower bound on a tail harmonic sum: `log (K / L) ≤ ∑_{m = L}^K 1 / m` for `1 ≤ L ≤ K`. -/
private theorem log_div_le_sum_inv {L K : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K) :
    Real.log ((K : ℝ) / (L : ℝ)) ≤ ∑ m ∈ Finset.Icc L K, (1 : ℝ) / (m : ℝ) := by
  have htele : Real.log ((K + 1 : ℕ) : ℝ) - Real.log (L : ℝ) ≤
      ∑ m ∈ Finset.Icc L K, (1 : ℝ) / (m : ℝ) := by
    have hK' : L - 1 ≤ K := by omega
    clear hLK
    induction K, hK' using Nat.le_induction with
    | base => simp [show L - 1 + 1 = L by omega, Finset.Icc_eq_empty (by omega : ¬ L ≤ L - 1)]
    | succ m hm ih =>
      have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / ((m + 1 : ℕ) : ℝ))
      conv_lhs at h => rw [one_add_div hm1.ne', Real.log_div (by positivity) hm1.ne']
      rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_succ (m + 1)]
      linarith
  rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))]
  linarith [Real.log_le_log (Nat.cast_pos.mpr (by omega : 0 < K))
    (by exact_mod_cast Nat.le_succ K : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ))]

/-- `exp (-x / (1 - x)) ≤ 1 - x` for `x < 1`. -/
private theorem exp_neg_div_le_one_sub {x : ℝ} (hx1 : x < 1) :
    Real.exp (-(x / (1 - x))) ≤ 1 - x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) h1x,
    show (1 - x)⁻¹ = x / (1 - x) + 1 by rw [add_comm, one_add_div h1x.ne', sub_add_cancel, one_div]]
  exact Real.add_one_le_exp _

/-! ### Phase 1A Release-Rate Lower Bound -/

/-- Normalization splitting for linear functionals of `robustSoliton`. -/
private theorem robustSolitonNorm_mul_sum {K : ℕ} {R δ : ℝ} (hβ0 : robustSolitonNorm K R δ ≠ 0)
    (s : Finset ℕ) (f : ℕ → ℝ) :
    (K : ℝ) * robustSolitonNorm K R δ * (∑ d ∈ s, robustSoliton K R δ d * f d) =
      (K : ℝ) * (∑ d ∈ s, idealSoliton K d * f d) +
        (K : ℝ) * (∑ d ∈ s, robustSolitonTau K R δ d * f d) := by
  rw [mul_assoc, ← mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun d _ => by
    unfold robustSoliton
    field_simp [hβ0]

/-- Exact evaluation of `robustSolitonTau` at the spike `M = ⌊K / R⌋₊` when `1 ≤ M ≤ K`. -/
private theorem tau_spike_apply {K M : ℕ} {R δ : ℝ} (hMK : M ≤ K) (hM1 : 1 ≤ M)
    (hM_eq : M = ⌊(K : ℝ) / R⌋₊) :
    robustSolitonTau K R δ M = R * Real.log (R / δ) / (K : ℝ) := by
  simp [robustSolitonTau, show K ≠ 0 by omega, show ¬ K < M by omega, ← hM_eq, hM1]

/-- Decomposition of `K * β * ltReleaseProb K (robustSoliton K R δ) L` into `1` plus the `τ`
release boost. -/
private theorem robustSoliton_release_decomp {K L : ℕ} {R δ : ℝ}
    (hL : 1 ≤ L) (hLK : L ≤ K - 1) (hδ : 0 < δ) (hδR : δ < R) :
    (K : ℝ) * robustSolitonNorm K R δ * ltReleaseProb K (robustSoliton K R δ) L =
      1 + (K : ℝ) * ltReleaseProb K (robustSolitonTau K R δ) L := by
  have hβ0 : robustSolitonNorm K R δ ≠ 0 := by linarith [one_le_robustSolitonNorm (K := K) hδ hδR]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ltReleaseProb, robustSolitonNorm_mul_sum hβ0, ← ltReleaseProb, ← ltReleaseProb,
    idealSoliton_release_prob_eq hL hLK]
  field_simp [hK0]

/-- Tail identity for the weighted hockey-stick sum
`∑_{d=M}^{K-L+1} (d - 1) * C(K - d, L - 1)`. -/
private theorem sum_Icc_tail_mul_choose {K L M : ℕ} (hL : 1 ≤ L) (hM : 2 ≤ M)
    (hML : M ≤ K - L + 1) :
    ∑ d ∈ Finset.Icc M (K - L + 1), (d - 1) * (K - d).choose (L - 1) =
      (M - 1) * (K - M + 1).choose L + (K - M + 1).choose (L + 1) := by
  obtain ⟨n, hn⟩ : ∃ n, K - L + 1 = M + n := ⟨K - L + 1 - M, by omega⟩
  induction n generalizing M with
  | zero =>
    rw [hn, add_zero, Finset.Icc_self, Finset.sum_singleton,
      show K - M = L - 1 by omega, show L - 1 + 1 = L by omega,
      Nat.choose_self, Nat.choose_self, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self L), add_zero]
  | succ n ih =>
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : M ≤ K - L + 1),
      Finset.sum_insert (by simp), ih (by omega) (by omega) (by omega),
      show K - (M + 1) + 1 = K - M by omega, Nat.add_sub_cancel]
    have h1 : (K - M + 1).choose L = (K - M).choose (L - 1) + (K - M).choose L := by
      simpa [show L - 1 + 1 = L by omega] using Nat.choose_succ_succ (K - M) (L - 1)
    rw [h1, Nat.choose_succ_succ (K - M) L]
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring

/-- Full weighted hockey-stick identity over `d ∈ Icc 2 (K - L + 1)`. -/
private theorem sum_Icc_full_mul_choose {K L : ℕ} (hL : 1 ≤ L) (hLK : L ≤ K - 1) :
    ∑ d ∈ Finset.Icc 2 (K - L + 1),
      ((d - 1 : ℕ) : ℝ) * (((K - d).choose (L - 1) : ℕ) : ℝ) =
        ((K.choose (L + 1) : ℕ) : ℝ) := by
  have h := sum_Icc_tail_mul_choose (K := K) (L := L) (M := 2) hL le_rfl (by omega)
  rw [show K - 2 + 1 = K - 1 by omega, show (2 : ℕ) - 1 = 1 by rfl, one_mul,
    ← Nat.choose_succ_succ, show (K - 1).succ = K by omega] at h
  exact_mod_cast h

/-- Elementary identity `k * C(n, k) = n * C(n - 1, k - 1)` in `ℝ` for `1 ≤ n, k`. -/
private theorem mul_choose_eq_choose_pred {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (k : ℝ) * (n.choose k : ℝ) = (n : ℝ) * (((n - 1).choose (k - 1) : ℕ) : ℝ) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact_mod_cast (by simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq n' k').symm :
    (k' + 1) * (n' + 1).choose (k' + 1) = (n' + 1) * n'.choose k')

/-- Normalization ratio `(R / (K * C(K - 1, L))) * C(K, L + 1) = R / (L + 1)`. -/
private theorem full_choose_ratio_eq {K L : ℕ} {R : ℝ} (hL : 1 ≤ L) (hLK : L ≤ K - 1) :
    (R / ((K : ℝ) * ((K - 1).choose L : ℝ))) * ((K.choose (L + 1) : ℕ) : ℝ) =
      R / ((L : ℝ) + 1) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcL : ((K - 1).choose L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hchR := mul_choose_eq_choose_pred (n := K) (k := L + 1) (by omega) (Nat.succ_pos L)
  push_cast at hchR
  field_simp [hK0, hcL]
  linear_combination R * hchR

/-- Spike-dominates-tail inequality for Phase 1A (`L ≥ R`, `M = ⌊K / R⌋₊ ≥ 2`,
`log (R / δ) ≥ 8`). -/
private theorem phase1A_spike_dominates_tail {K L M : ℕ} {R δ : ℝ}
    (hL : 1 ≤ L) (hM2 : 2 ≤ M) (hML : M ≤ K - L + 1) (hR0 : 0 < R)
    (hRL : R ≤ (L : ℝ)) (hKR_lt : (K : ℝ) / R ≤ (M : ℝ) + 1) (hlog : 8 ≤ Real.log (R / δ)) :
    ((M - 1 : ℕ) : ℝ) * (((K - M + 1).choose L : ℕ) : ℝ) +
      (((K - M + 1).choose (L + 1) : ℕ) : ℝ) ≤
      (M : ℝ) * ((M - 1 : ℕ) : ℝ) * Real.log (R / δ) *
        (((K - M).choose (L - 1) : ℕ) : ℝ) := by
  have hKM : (K : ℝ) ≤ (L : ℝ) * ((M : ℝ) + 1) := by nlinarith [(div_le_iff₀ hR0).mp hKR_lt]
  have hb1 : (((K - M + 1).choose L : ℕ) : ℝ) ≤
      ((M : ℝ) + 1) * (((K - M).choose (L - 1) : ℕ) : ℝ) := by
    have h1 : (L : ℝ) * (((K - M + 1).choose L : ℕ) : ℝ) =
        ((K - M + 1 : ℕ) : ℝ) * (((K - M).choose (L - 1) : ℕ) : ℝ) := by
      simpa using mul_choose_eq_choose_pred (n := K - M + 1) (k := L) (by omega) hL
    have : ((K - M + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : K - M + 1 ≤ K)
    have : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    nlinarith [Nat.cast_nonneg (α := ℝ) ((K - M).choose (L - 1))]
  have hb2 : (((K - M + 1).choose (L + 1) : ℕ) : ℝ) ≤
      ((M : ℝ) + 1) * (((K - M + 1).choose L : ℕ) : ℝ) := by
    have h2 : ((L : ℝ) + 1) * (((K - M + 1).choose (L + 1) : ℕ) : ℝ) =
        ((K - M + 1 - L : ℕ) : ℝ) * (((K - M + 1).choose L : ℕ) : ℝ) := by
      exact_mod_cast (by simpa [Nat.mul_comm] using Nat.choose_succ_right_eq (K - M + 1) L :
        (L + 1) * (K - M + 1).choose (L + 1) = (K - M + 1 - L) * (K - M + 1).choose L)
    have : ((K - M + 1 - L : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : K - M + 1 - L ≤ K)
    have : (0 : ℝ) ≤ (((K - M + 1).choose L : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  have hM2R : (2 : ℝ) ≤ M := by exact_mod_cast hM2
  have hcoef : 2 * ((M : ℝ) + 1) ≤ ((M : ℝ) - 1) * Real.log (R / δ) := by nlinarith
  have hMC : (0 : ℝ) ≤ (M : ℝ) * (((K - M).choose (L - 1) : ℕ) : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hcoef hMC]

/-- Sum rewrite for `∑_{d=2}^b K * τ(d) * releaseKernel` when `b ≤ K - L + 1` and `b < M`. -/
private theorem tau_body_sum_eq {K L b : ℕ} {R δ : ℝ} (hL : 1 ≤ L) (hbL : b + L ≤ K + 1)
    (hbM : b < ⌊(K : ℝ) / R⌋₊) :
    ∑ d ∈ Finset.Icc 2 b, (K : ℝ) * (robustSolitonTau K R δ d *
      (((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ))) =
      (R / ((K : ℝ) * ((K - 1).choose L : ℝ))) *
        ∑ d ∈ Finset.Icc 2 b, ((d - 1 : ℕ) : ℝ) * (((K - d).choose (L - 1) : ℕ) : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h2 := Finset.mem_Icc.mp hd
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcL : ((K - 1).choose L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  rw [release_kernel_eq hL h2.1 (by omega)]
  simp only [robustSolitonTau, show K ≠ 0 by omega, show ¬ K < d by omega, or_self, ↓reduceIte,
    show 1 ≤ d by omega, show d < ⌊(K : ℝ) / R⌋₊ by omega, and_self]
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  field_simp [hK0, hd0, hcL]

/-- Exact evaluation of the spike term `K * τ(M) * releaseKernel` in Phase 1A/1B. -/
private theorem tau_spike_term_eq {K L M : ℕ} {R δ : ℝ} (hL : 1 ≤ L) (hM2 : 2 ≤ M)
    (hML : M + L ≤ K + 1) (hM_eq : M = ⌊(K : ℝ) / R⌋₊) :
    (K : ℝ) * (robustSolitonTau K R δ M *
      (((L : ℝ) * ((K - L - 1).choose (M - 2) : ℝ)) / (K.choose M : ℝ))) =
      (R / ((K : ℝ) * ((K - 1).choose L : ℝ))) *
        ((M : ℝ) * ((M - 1 : ℕ) : ℝ) * Real.log (R / δ) *
          (((K - M).choose (L - 1) : ℕ) : ℝ)) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [release_kernel_eq hL hM2 hML, tau_spike_apply (by omega) (by omega) hM_eq,
    Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  field_simp [hK0]

/-- **Phase 1A release lower bound**: when `L ≥ R`, `2 * R ≤ K`, and `8 ≤ log (R / δ)`, the
Robust Soliton release rate satisfies `K * β * q(L) ≥ 1 + R / (L + 1)`. -/
theorem robustSoliton_release_ge_phase1A {K L : ℕ} {R δ : ℝ}
    (hLK : L ≤ K - 1) (hδ : 0 < δ) (hδR : δ < R)
    (hRL : R ≤ (L : ℝ)) (h2RK : 2 * R ≤ (K : ℝ)) (hlog : 8 ≤ Real.log (R / δ)) :
    1 + R / ((L : ℝ) + 1) ≤
      (K : ℝ) * robustSolitonNorm K R δ * ltReleaseProb K (robustSoliton K R δ) L := by
  have hR0 : 0 < R := hδ.trans hδR
  have hL : 1 ≤ L := Nat.cast_pos.mp (hR0.trans_le hRL)
  rw [robustSoliton_release_decomp hL hLK hδ hδR]
  suffices R / ((L : ℝ) + 1) ≤ (K : ℝ) * ltReleaseProb K (robustSolitonTau K R δ) L by linarith
  set M := ⌊(K : ℝ) / R⌋₊
  have hM2 : 2 ≤ M := Nat.le_floor (by exact_mod_cast ((le_div_iff₀ hR0).mpr h2RK))
  by_cases hML : M ≤ K - L + 1
  · set g : ℕ → ℝ := fun d => ((d - 1 : ℕ) : ℝ) * (((K - d).choose (L - 1) : ℕ) : ℝ)
    have hstep : ((K.choose (L + 1) : ℕ) : ℝ) ≤
        ∑ d ∈ Finset.Icc 2 (M - 1), g d +
          (M : ℝ) * ((M - 1 : ℕ) : ℝ) * Real.log (R / δ) * (((K - M).choose (L - 1) : ℕ) : ℝ) := by
      have htail : ∑ d ∈ Finset.Icc M (K - L + 1), g d =
          ((M - 1 : ℕ) : ℝ) * (((K - M + 1).choose L : ℕ) : ℝ) +
            (((K - M + 1).choose (L + 1) : ℕ) : ℝ) := by
        dsimp only [g]
        exact_mod_cast sum_Icc_tail_mul_choose hL hM2 hML
      have hsplit : ∑ d ∈ Finset.Icc 2 (M - 1), g d + ∑ d ∈ Finset.Icc M (K - L + 1), g d =
          ((K.choose (L + 1) : ℕ) : ℝ) := by
        rw [← sum_Icc_full_mul_choose hL hLK]
        simp only [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
          show M - 1 + 1 = M by omega]
        exact Finset.sum_Ico_consecutive g hM2 (by omega)
      linarith [phase1A_spike_dominates_tail hL hM2 hML hR0 hRL
        (Nat.lt_floor_add_one ((K : ℝ) / R)).le hlog]
    rw [← full_choose_ratio_eq hL hLK (R := R)]
    calc (R / ((K : ℝ) * ((K - 1).choose L : ℝ))) * ((K.choose (L + 1) : ℕ) : ℝ)
        ≤ (R / ((K : ℝ) * ((K - 1).choose L : ℝ))) * _ :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = ∑ d ∈ Finset.Icc 2 M, (K : ℝ) * (robustSolitonTau K R δ d *
            (((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ))) := by
          have hMeq : M - 1 + 1 = M := by omega
          rw [mul_add, ← tau_body_sum_eq (R := R) (δ := δ) hL (by omega) (by omega),
            ← tau_spike_term_eq (R := R) (δ := δ) hL hM2 (by omega) rfl]
          conv_rhs => rw [← hMeq, Finset.sum_Icc_succ_top (by omega), hMeq]
      _ ≤ _ := by
          rw [ltReleaseProb, Finset.mul_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hML) fun d _ _ =>
            mul_nonneg (Nat.cast_nonneg K)
              (mul_nonneg (robustSolitonTau_nonneg hδ hδR d) (by positivity))
  · rw [ltReleaseProb, Finset.mul_sum,
      tau_body_sum_eq (R := R) (δ := δ) hL (by omega) (by omega),
      sum_Icc_full_mul_choose hL hLK, full_choose_ratio_eq hL hLK]

/-! ### Phase 1B Release-Rate Lower Bound -/

/-- Lower bound `C(n - t, k - 1) / C(n, k) ≥ (k / n) * (1 - v / d) ^ (t - 1)` when `1 ≤ k, t`,
`k + t ≤ n + 1`, `k - 1 ≤ v ≤ d`, `0 < d`, and `d ≤ n - t`. -/
private theorem choose_spike_ratio_ge {n k t : ℕ} {v d : ℝ} (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hkt : k + t ≤ n + 1) (hv : ((k - 1 : ℕ) : ℝ) ≤ v) (hd0 : 0 < d) (hvd : v ≤ d)
    (hnt : d ≤ ((n - t : ℕ) : ℝ)) :
    ((k : ℝ) / (n : ℝ)) * (1 - v / d) ^ (t - 1) ≤
      (((n - t).choose (k - 1) : ℕ) : ℝ) / (n.choose k : ℝ) := by
  have hcn0 : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hv0 : 0 ≤ v := (Nat.cast_nonneg _).trans hv
  induction t, ht using Nat.le_induction with
  | base =>
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h1 := mul_choose_eq_choose_pred (n := n) (k := k) (by omega) hk
    rw [Nat.sub_self, pow_zero, mul_one]
    refine le_of_eq ?_
    field_simp [hn0, hcn0]
    linarith
  | succ t ht ih =>
    have hnt_le : d ≤ ((n - t : ℕ) : ℝ) :=
      hnt.trans (by exact_mod_cast (by omega : n - (t + 1) ≤ n - t))
    have hnt0 : ((n - t : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstep : (((n - (t + 1)).choose (k - 1) : ℕ) : ℝ) / (n.choose k : ℝ) =
        ((((n - t).choose (k - 1) : ℕ) : ℝ) / (n.choose k : ℝ)) *
          (1 - ((k - 1 : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)) := by
      have hR : (((n - (t + 1)).choose (k - 1) : ℕ) : ℝ) * ((n - t : ℕ) : ℝ) =
          (((n - t).choose (k - 1) : ℕ) : ℝ) * (((n - t : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ)) := by
        rw [← Nat.cast_sub (by omega : k - 1 ≤ n - t)]
        exact_mod_cast (show n - (t + 1) + 1 = n - t by omega) ▸
          Nat.choose_mul_succ_eq (n - (t + 1)) (k - 1)
      field_simp [hnt0, hcn0]
      linarith
    have h1v : 0 ≤ 1 - v / d := sub_nonneg.mpr ((div_le_one hd0).mpr hvd)
    have hfac : 1 - v / d ≤ 1 - ((k - 1 : ℕ) : ℝ) / ((n - t : ℕ) : ℝ) := by gcongr
    rw [hstep]
    conv_lhs => rw [Nat.add_sub_cancel, show t = (t - 1) + 1 by omega, pow_succ, ← mul_assoc]
    exact mul_le_mul (ih (by omega) hnt_le) hfac h1v (by positivity)

private theorem phase1B_falling_prod_bound {K L M : ℕ} {R δ : ℝ}
    (hR0 : 0 < R) (h8RK : 8 * R ≤ (K : ℝ)) (hlog : 8 ≤ Real.log (R / δ))
    (hM_le : (M : ℝ) ≤ (K : ℝ) / R) (hL_lo : R / (8 * Real.log (R / δ)) ≤ (L : ℝ))
    (hL_hi : (L : ℝ) ≤ R) :
    (1 / 18 : ℝ) ≤ (2 / 3 : ℝ) * ((L : ℝ) / R) * Real.log (R / δ) *
      (1 - (L : ℝ) / ((7 / 8 : ℝ) * (K : ℝ))) ^ (M - 2) := by
  set x := (L : ℝ) / ((7 / 8 : ℝ) * (K : ℝ))
  have hK0 : (0 : ℝ) < K := by linarith
  have hx_le : x ≤ 1 / 7 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hexp_le : Real.exp (-((4 / 3 : ℝ) * ((L : ℝ) / R))) ≤ (1 - x) ^ (M - 2) := calc
    Real.exp (-((4 / 3 : ℝ) * ((L : ℝ) / R)))
        ≤ Real.exp (-(((M - 2 : ℕ) : ℝ) * (x / (1 - x)))) := Real.exp_le_exp.mpr (by
          have hM2 : ((M - 2 : ℕ) : ℝ) ≤ (K : ℝ) / R :=
            (by exact_mod_cast Nat.sub_le M 2 : ((M - 2 : ℕ) : ℝ) ≤ M).trans hM_le
          have : (6 / 7 : ℝ) ≤ 1 - x := by linarith
          have : ((M - 2 : ℕ) : ℝ) * (x / (1 - x)) ≤ ((K : ℝ) / R) * (x / (6 / 7 : ℝ)) := by gcongr
          have : ((K : ℝ) / R) * (x / (6 / 7 : ℝ)) = (4 / 3 : ℝ) * ((L : ℝ) / R) := by
            dsimp only [x]
            field_simp [hR0.ne', hK0.ne']
            ring
          linarith)
    _ = (Real.exp (-(x / (1 - x)))) ^ (M - 2) := by rw [← Real.exp_natCast_mul, mul_neg]
    _ ≤ (1 - x) ^ (M - 2) :=
        pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_div_le_one_sub (by linarith)) _
  by_cases hL4 : (L : ℝ) / R ≤ 1 / 4
  · have h23 : (2 / 3 : ℝ) ≤ Real.exp (-((4 / 3 : ℝ) * ((L : ℝ) / R))) := by
      linarith [Real.add_one_le_exp (-((4 / 3 : ℝ) * ((L : ℝ) / R)))]
    have hLR : (1 / 8 : ℝ) ≤ ((L : ℝ) / R) * Real.log (R / δ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hR0]
      linarith [(div_le_iff₀ (by positivity : 0 < 8 * Real.log (R / δ))).mp hL_lo]
    nlinarith
  · have h19 : (1 / 9 : ℝ) ≤ Real.exp (-((4 / 3 : ℝ) * ((L : ℝ) / R))) := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by linarith [Real.add_one_le_exp (-(2 / 3 : ℝ))] :
          (1 / 3 : ℝ) ≤ Real.exp (-(2 / 3 : ℝ))) 2
      rw [← Real.exp_natCast_mul] at h
      exact (by norm_num : (1 / 9 : ℝ) ≤ (1 / 3 : ℝ) ^ 2).trans
        (h.trans (Real.exp_le_exp.mpr (by nlinarith [(div_le_one hR0).mpr hL_hi])))
    have hLRlog : (2 : ℝ) ≤ ((L : ℝ) / R) * Real.log (R / δ) := by nlinarith
    nlinarith

/-- Coefficient lower bound `(2 / 3) * ((K - 1) / R) * log (R / δ) ≤ spike prefix`. -/
private theorem phase1B_coef_le {K M : ℕ} {R δ : ℝ} (hR0 : 0 < R) (hK2 : 2 ≤ K)
    (hM8 : 8 ≤ M) (hKR_lt : (K : ℝ) / R ≤ (M : ℝ) + 1) (hlog : 0 ≤ Real.log (R / δ)) :
    (2 / 3 : ℝ) * (((K - 1 : ℕ) : ℝ) / R) * Real.log (R / δ) ≤
      (R * Real.log (R / δ) / (K : ℝ)) * ((M : ℝ) * ((M : ℝ) - 1)) := by
  have hK0 : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hMM : (2 / 3 : ℝ) * ((K : ℝ) / R) ^ 2 ≤ (M : ℝ) * ((M : ℝ) - 1) := by
    have : (8 / 9 : ℝ) * ((K : ℝ) / R) ≤ M := by cast_linarith [hM8]
    have : 0 ≤ (K : ℝ) / R := by positivity
    cast_nlinarith [hM8]
  have : ((K - 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast Nat.sub_le K 1
  calc (2 / 3 : ℝ) * (((K - 1 : ℕ) : ℝ) / R) * Real.log (R / δ)
      ≤ (2 / 3 : ℝ) * ((K : ℝ) / R) * Real.log (R / δ) := by gcongr
    _ = (R * Real.log (R / δ) / (K : ℝ)) * ((2 / 3 : ℝ) * ((K : ℝ) / R) ^ 2) := by
        field_simp [hR0.ne', hK0.ne']
    _ ≤ _ := by gcongr

/-- From `0 < R`, `0 < δ`, and `8 ≤ log (R / δ)`, deduce `δ < R`. -/
private theorem lt_of_log_ge_eight {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ)
    (hlog : 8 ≤ Real.log (R / δ)) : δ < R := by
  by_contra hle
  linarith [Real.log_nonpos (div_pos hR hδ).le ((div_le_one hδ).mpr (not_lt.mp hle))]

/-- **Phase 1B release lower bound**: for `L ∈ [R / (8 * log (R / δ)), R]` under `8 ≤ R`,
`8 * R ≤ K`, `8 ≤ log (R / δ)`, the spike guarantees `K * β * q(L) ≥ 1 + 1 / 18`. -/
theorem robustSoliton_release_ge_phase1B {K L : ℕ} {R δ : ℝ}
    (hδ : 0 < δ) (hR8 : 8 ≤ R) (h8RK : 8 * R ≤ (K : ℝ))
    (hlog : 8 ≤ Real.log (R / δ))
    (hL_lo : R / (8 * Real.log (R / δ)) ≤ (L : ℝ)) (hL_hi : (L : ℝ) ≤ R) :
    1 + (1 : ℝ) / 18 ≤
      (K : ℝ) * robustSolitonNorm K R δ * ltReleaseProb K (robustSoliton K R δ) L := by
  have hR0 : 0 < R := by linarith
  have hδR : δ < R := lt_of_log_ge_eight hR0 hδ hlog
  have hL : 1 ≤ L := Nat.cast_pos.mp (lt_of_lt_of_le (div_pos hR0 (by linarith)) hL_lo)
  have hLK : L ≤ K - 1 := Nat.le_sub_one_of_lt (by cast_linarith [hL_hi, hR8, h8RK])
  rw [robustSoliton_release_decomp hL hLK hδ hδR]
  set M := ⌊(K : ℝ) / R⌋₊
  have hK0 : (0 : ℝ) < K := by linarith
  have hM8 : 8 ≤ M := Nat.le_floor (by exact_mod_cast ((le_div_iff₀ hR0).mpr h8RK))
  have hM_le : (M : ℝ) ≤ (K : ℝ) / R := Nat.floor_le (by positivity)
  have h8MK : 8 * (M : ℝ) ≤ K := by nlinarith [div_mul_cancel₀ (K : ℝ) hR0.ne']
  have hML : M + L ≤ K + 1 := Nat.le_succ_of_le (by cast_linarith [h8MK, hL_hi, h8RK, hR8])
  have hrat := choose_spike_ratio_ge (n := K - 1) (k := L) (t := M - 1) (v := (L : ℝ))
    (d := (7 / 8 : ℝ) * (K : ℝ)) hL (by omega) (by omega) (by exact_mod_cast Nat.sub_le L 1)
    (by positivity) (by linarith) (by
      rw [show K - 1 - (M - 1) = K - M by omega, Nat.cast_sub (by omega : M ≤ K)]
      linarith)
  rw [show K - 1 - (M - 1) = K - M by omega, show M - 1 - 1 = M - 2 by omega] at hrat
  have hM1_0 : 0 ≤ (M : ℝ) - 1 := by cast_linarith [hM8]
  have hKm1 : ((K - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine add_le_add le_rfl (calc (1 / 18 : ℝ)
      ≤ _ := phase1B_falling_prod_bound hR0 h8RK hlog hM_le hL_lo hL_hi
    _ = ((2 / 3 : ℝ) * (((K - 1 : ℕ) : ℝ) / R) * Real.log (R / δ)) *
          (((L : ℝ) / ((K - 1 : ℕ) : ℝ)) * (1 - (L : ℝ) / ((7 / 8 : ℝ) * (K : ℝ))) ^ (M - 2)) := by
        field_simp [hR0.ne', hKm1]
    _ ≤ (R * Real.log (R / δ) / (K : ℝ)) * ((M : ℝ) * ((M : ℝ) - 1)) *
          ((((K - M).choose (L - 1) : ℕ) : ℝ) / (((K - 1).choose L : ℕ) : ℝ)) :=
        mul_le_mul (phase1B_coef_le hR0 (by omega) hM8 (Nat.lt_floor_add_one _).le (by linarith))
          hrat (mul_nonneg (by positivity)
            (pow_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))) _))
          (by positivity)
    _ = (K : ℝ) * (robustSolitonTau K R δ M *
          (((L : ℝ) * ((K - L - 1).choose (M - 2) : ℝ)) / (K.choose M : ℝ))) := by
        rw [tau_spike_term_eq (R := R) (δ := δ) hL (by omega) hML rfl,
          Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
        have hcL : (((K - 1).choose L : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
        field_simp [hK0.ne', hcL]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun d => robustSolitonTau K R δ d *
            (((L : ℝ) * ((K - L - 1).choose (d - 2) : ℝ)) / (K.choose d : ℝ)))
          (fun d _ => mul_nonneg (robustSolitonTau_nonneg hδ hδR d) (by positivity))
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hK0.le)

/-! ### Phase 2 Cumulative Coverage Lower Bound -/

/-- Spike coverage contribution is at least `log (R / δ) - 3 / 4`. -/
private theorem cov_spike_term_ge {K L M : ℕ} {R δ : ℝ} (hL : 1 ≤ L) (hM1 : 1 ≤ M)
    (hML : M + L ≤ K + 1) (hR8 : 8 ≤ R) (hK0 : (0 : ℝ) < (K : ℝ)) (hlog : 8 ≤ Real.log (R / δ))
    (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4) (hL_hi : (L : ℝ) ≤ R / (4 * Real.log (R / δ)))
    (hKL78 : (7 / 8 : ℝ) * (K : ℝ) ≤ ((K - L : ℕ) : ℝ))
    (hM_ge : (K : ℝ) / R - 1 ≤ (M : ℝ)) (hM_le : (M : ℝ) ≤ (K : ℝ) / R) :
    Real.log (R / δ) - 3 / 4 ≤
      (R * Real.log (R / δ)) * ((((K - L).choose (M - 1) : ℕ) : ℝ) / (K.choose M : ℝ)) := by
  have hR0 : 0 < R := by linarith
  have hlog0 : 0 ≤ Real.log (R / δ) := by linarith
  have hrat := choose_spike_ratio_ge (n := K) (k := M) (t := L) (v := (K : ℝ) / R)
    (d := (7 / 8 : ℝ) * (K : ℝ)) hM1 hL hML
    ((by exact_mod_cast Nat.sub_le M 1 : ((M - 1 : ℕ) : ℝ) ≤ M).trans hM_le) (by positivity)
    ((div_le_div_of_nonneg_left hK0.le (by norm_num) hR8).trans (by linarith)) hKL78
  rw [show ((K : ℝ) / R) / ((7 / 8 : ℝ) * (K : ℝ)) = (8 / 7 : ℝ) / R by
    field_simp [hR0.ne', hK0.ne']] at hrat
  have hpow : 1 - (8 / 7 : ℝ) * ((L : ℝ) / R) ≤ (1 - (8 / 7 : ℝ) / R) ^ (L - 1) := by
    have hb := one_add_mul_le_pow (a := -((8 / 7 : ℝ) / R))
      (by linarith [(div_le_one hR0).mpr (by linarith : (8 / 7 : ℝ) ≤ R)]) (L - 1)
    rw [← sub_eq_add_neg] at hb
    have : ((L - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 8 / 7) hR0.le,
      show (8 / 7 : ℝ) * ((L : ℝ) / R) = (L : ℝ) * ((8 / 7 : ℝ) / R) by ring]
  have hRM : 1 - R / (K : ℝ) ≤ R * (M : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hK0]
    nlinarith [mul_le_mul_of_nonneg_left hM_ge hR0.le, mul_div_cancel₀ (K : ℝ) hR0.ne',
      div_mul_cancel₀ R hK0.ne']
  have hLR_log : (L : ℝ) / R * Real.log (R / δ) ≤ 1 / 4 :=
    div_mul_eq_mul_div (L : ℝ) R _ ▸ (div_le_iff₀ hR0).mpr
      (by linarith [(le_div_iff₀ (by positivity : 0 < 4 * Real.log (R / δ))).mp hL_hi])
  have hRK_err : (R / (K : ℝ)) * Real.log (R / δ) ≤ 1 / 4 :=
    div_mul_eq_mul_div R (K : ℝ) _ ▸ (div_le_iff₀ hK0).mpr (by linarith)
  calc Real.log (R / δ) - 3 / 4
      ≤ (1 - R / (K : ℝ)) * Real.log (R / δ) * (1 - (8 / 7 : ℝ) * ((L : ℝ) / R)) := by
        have : 0 ≤ (8 / 7 : ℝ) * (R / (K : ℝ)) * ((L : ℝ) / R) * Real.log (R / δ) := by positivity
        linarith
    _ ≤ (R * (M : ℝ) / (K : ℝ)) * Real.log (R / δ) * (1 - (8 / 7 : ℝ) / R) ^ (L - 1) := by
        have : 0 ≤ 1 - (8 / 7 : ℝ) * ((L : ℝ) / R) := by
          nlinarith [div_nonneg (Nat.cast_nonneg L) hR0.le]
        gcongr
    _ = (R * Real.log (R / δ)) * (((M : ℝ) / (K : ℝ)) * (1 - (8 / 7 : ℝ) / R) ^ (L - 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrat (by positivity)

/-- **Phase 2 cumulative coverage lower bound**: at `L ≤ R / (4 * log (R / δ))`, combining the
ideal-Soliton tail `log (K / L)` and the Robust Soliton spike `τ(⌊K / R⌋₊)` yields
`K * β * ltCoverageProb K (robustSoliton K R δ) L ≥ log (K / L) + log (R / δ) - 3 / 4`. -/
theorem robustSoliton_cov_sum_ge {K L : ℕ} {R δ : ℝ}
    (hL : 1 ≤ L) (hδ : 0 < δ) (hlog : 8 ≤ Real.log (R / δ))
    (hRK_log : R * Real.log (R / δ) ≤ (K : ℝ) / 4)
    (hL_hi : (L : ℝ) ≤ R / (4 * Real.log (R / δ))) :
    Real.log ((K : ℝ) / (L : ℝ)) + Real.log (R / δ) - 3 / 4 ≤
      (K : ℝ) * robustSolitonNorm K R δ * ltCoverageProb K (robustSoliton K R δ) L := by
  have hR8 : 8 ≤ R := by
    linarith [(le_div_iff₀ (by positivity : 0 < 4 * Real.log (R / δ))).mp
      ((by exact_mod_cast hL : (1 : ℝ) ≤ L).trans hL_hi)]
  have hδR : δ < R := lt_of_log_ge_eight (by linarith) hδ hlog
  have hK0 : (0 : ℝ) < K := by nlinarith
  have h32RK : 32 * R ≤ K := by nlinarith
  have hLR : (L : ℝ) ≤ R := hL_hi.trans (div_le_self (by linarith) (by linarith))
  have hLK : L ≤ K := by cast_linarith [hLR, h32RK]
  rw [ltCoverageProb,
    robustSolitonNorm_mul_sum (by linarith [one_le_robustSolitonNorm (K := K) hδ hδR]),
    ← ltCoverageProb, ← ltCoverageProb, idealSoliton_cov_sum_eq hL hLK]
  set M := ⌊(K : ℝ) / R⌋₊
  have hM1 : 1 ≤ M :=
    Nat.le_floor (by exact_mod_cast (one_le_div (by linarith)).mpr (by linarith : R ≤ K))
  have hM_le : (M : ℝ) ≤ (K : ℝ) / R := Nat.floor_le (by positivity)
  have hML : M + L ≤ K + 1 := Nat.le_succ_of_le (by
    cast_linarith [hM_le.trans (div_le_div_of_nonneg_left hK0.le (by norm_num) hR8), hLR, h32RK])
  have hsp_ge := cov_spike_term_ge hL hM1 hML hR8 hK0 hlog hRK_log hL_hi
    (by
      rw [Nat.cast_sub hLK]
      nlinarith) (by linarith [Nat.lt_floor_add_one ((K : ℝ) / R)]) hM_le
  have hsp_le : (R * Real.log (R / δ)) * ((((K - L).choose (M - 1) : ℕ) : ℝ) / (K.choose M : ℝ)) ≤
      (K : ℝ) * ltCoverageProb K (robustSolitonTau K R δ) L := by
    rw [show (R * Real.log (R / δ)) * ((((K - L).choose (M - 1) : ℕ) : ℝ) / (K.choose M : ℝ)) =
        (K : ℝ) * (robustSolitonTau K R δ M *
          ((((K - L).choose (M - 1) : ℕ) : ℝ) / (K.choose M : ℝ))) by
      rw [tau_spike_apply (by omega) hM1 rfl]
      field_simp [hK0.ne']]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun d => robustSolitonTau K R δ d *
          ((((K - L).choose (d - 1) : ℕ) : ℝ) / (K.choose d : ℝ)))
        (fun d _ => mul_nonneg (robustSolitonTau_nonneg hδ hδR d) (by positivity))
        (Finset.mem_Icc.mpr ⟨hM1, by omega⟩)) hK0.le
  linarith [log_div_le_sum_inv hL hLK]

end Cslib.Code.LTCodes
