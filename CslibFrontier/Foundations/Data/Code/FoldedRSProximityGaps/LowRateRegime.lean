/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Low-Rate Regime Analytics for Folded Reed–Solomon Proximity Gaps

Analytic parameter bounds for iterated kernel shrinkage (IKS) in the low-rate regime of Folded
Reed–Solomon codes: polynomial error numerators in `n` and `r^(m + 1)`, strict separation beyond
the Johnson bound, and exact analytic dominance of the IKS exponent over point sampling.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.frs_low_rate_poly_error`: in the low-rate regime `k ≤ n / q₀`,
  the Guruswami–Wang and IKS preconditions hold with polynomial error numerator
  `errIKS n k s r t Δ m ≤ Δ * n^3 * r^(m + 1)`.
* `Cslib.Code.FoldedRSProximityGaps.frs_low_rate_beyond_johnson`: the parameter regime of
  `frs_low_rate_poly_error` lies strictly beyond the Johnson bound `(t / n)^2 < k / (s * n)`.
* `Cslib.Code.FoldedRSProximityGaps.iks_exponent_dominates_pts`: exact analytic exponent dominance
  `R * Real.log (1 / R) < 1 - R` on `(0, 1)`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

/-- Polynomial error `≤ Δ * n^3 * r^(m+1)` in the low-rate regime `k ≤ n / q₀`. -/
theorem frs_low_rate_poly_error {m q0 n k Δ : ℕ}
    (hm : 2 ≤ m) (hq0 : 2 ≤ q0) (hn : q0 ^ m ≤ n) (hk1 : 1 ≤ k) (hk : k * q0 ≤ n) :
    let r := q0 ^ m
    let s := 2 * r
    let t := (2 * n + r - 1) / r
    k - 1 ≤ n * (s - r + 1) ∧ gwD0 n k s r ≤ (s - r + 1) * t ∧ t ≤ n ∧
      (gwDMax k r : ℝ) * (MStar k s (gwDMax k r)) ^ m < (t : ℝ) ^ m ∧
      errIKS n k s r t Δ m ≤ (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) ^ (m + 1) := by
  intro r s t
  have hr4 : 4 ≤ r := (Nat.pow_le_pow_left hq0 2).trans (Nat.pow_le_pow_right (by omega) hm)
  have hs_sub : s - r + 1 = r + 1 := by omega
  have hkn : k ≤ n := (Nat.le_mul_of_pos_right k (by omega)).trans hk
  have hrt_ge : 2 * n ≤ r * t := by
    have := mul_comm t r ▸ Nat.lt_div_mul_add (a := 2 * n + r - 1) (by omega : 0 < r)
    omega
  have ⟨hrR, hnR, hq0R, hrtR, hkq0R, hkR⟩ : (4 : ℝ) ≤ r ∧ (r : ℝ) ≤ n ∧ (2 : ℝ) ≤ q0 ∧
      2 * (n : ℝ) ≤ r * t ∧ (k : ℝ) * q0 ≤ n ∧ (k : ℝ) ≤ n :=
    ⟨by exact_mod_cast hr4, by exact_mod_cast hn, by exact_mod_cast hq0,
      by exact_mod_cast hrt_ge, by exact_mod_cast hk, by exact_mod_cast hkn⟩
  have hd : (1 : ℝ) ≤ gwDMax k r ∧ (gwDMax k r : ℝ) + 1 ≤ r := by
    exact_mod_cast (by grind : 1 ≤ gwDMax k r ∧ gwDMax k r + 1 ≤ r)
  have h2m : (4 : ℝ) ≤ 2 ^ m :=
    (by norm_num : (4 : ℝ) = 2 ^ 2) ▸ pow_le_pow_right₀ (by norm_num) hm
  have ht2 : (2 : ℝ) ≤ t := by nlinarith only [hrtR, hrR, hnR]
  have hM_lt : MStar k s (gwDMax k r) < (t : ℝ) / (2 * q0) := by
    have hsR : (s : ℝ) = 2 * r := Nat.cast_mul 2 r
    rw [MStar, ite_eq_right (by grind), max_lt_iff, div_lt_div_iff₀ (by linarith) (by linarith),
      div_lt_div_iff₀ (by linarith) (by linarith)]
    exact ⟨by nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1], by nlinarith⟩
  have hpow_bound : (gwDMax k r : ℝ) * (MStar k s (gwDMax k r)) ^ m < (t : ℝ) ^ m / 4 :=
    ((mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (n := m) hM_lt (MStar_nonneg (by omega)) (by omega))
        (by linarith only [hd.1])).trans_le <|
      mul_le_mul_of_nonneg_right (by linarith only [hd.2]) (by positivity)).trans_le <|
      (show (r : ℝ) * ((t : ℝ) / (2 * q0)) ^ m = (t : ℝ) ^ m / 2 ^ m by
        rw [Nat.cast_pow q0 m, div_pow, mul_pow]
        field_simp [show (q0 : ℝ) ≠ 0 by linarith only [hq0R]]) ▸
      div_le_div_of_nonneg_left (by positivity) (by norm_num) h2m
  have hkdZ : (k : ℝ) * gwDZ n k s r Δ ≤ 5 / 4 * (Δ : ℝ) * n ^ 2 * r := by
    nlinarith only [show (gwDZ n k s r Δ : ℝ) ≤ (Δ : ℝ) * (n * ((r : ℝ) + 1)) by
        exact_mod_cast (hs_sub ▸ Nat.mul_le_mul_left Δ (Nat.min_le_left _ _) :
          gwDZ n k s r Δ ≤ Δ * (n * (r + 1))),
      hkR, hrR, hnR, show (0 : ℝ) ≤ (Δ : ℝ) * n ^ 2 by positivity,
      Nat.cast_nonneg (α := ℝ) (gwDZ n k s r Δ)]
  refine ⟨hs_sub ▸ (by nlinarith only [hk, hq0, hr4, hn, Nat.sub_le k 1]), by
      have := Nat.div_le_of_le_mul (m := n * (r + 1) + 1 - k) (k := r + 1) (n := n)
        (Nat.sub_le_of_le_add (by nlinarith only [hk1]))
      rw [gwD0, gwD1, hs_sub]
      nlinarith only [show (n * (r + 1) + 1 - k) / (r + 1) + 1 + k - 1 ≤ 2 * n by omega,
        hrt_ge, hr4],
    by nlinarith only [show r * t ≤ 2 * n + r from (Nat.mul_div_le _ _).trans (Nat.sub_le _ _),
      hr4, show r ≤ n from hn],
    by linarith only [hpow_bound, pow_pos (by linarith only [ht2] : (0 : ℝ) < t) m], ?_⟩
  have hsig_ge : 3 / (r : ℝ) ^ m ≤ sigmaIKS n k s r t m := by
    rw [sigmaIKS, div_le_div_iff₀ (pow_pos (by linarith only [hrR]) m)
      (pow_pos (by linarith only [hrR, hnR]) m)]
    have h2n := pow_le_pow_left₀ (by positivity) hrtR m
    rw [mul_pow, mul_pow] at h2n
    nlinarith only [h2n, h2m, hpow_bound, show (0 : ℝ) ≤ (n : ℝ) ^ m by positivity,
      show (0 : ℝ) ≤ (r : ℝ) ^ m by positivity]
  have hdiv : ((k : ℝ) * gwDZ n k s r Δ + ((n : ℝ) - t + 1) * gwBZ n k s r Δ) /
      sigmaIKS n k s r t m ≤ 2 / 3 * (Δ : ℝ) * n ^ 3 * (r : ℝ) ^ (m + 1) :=
    (div_le_div₀ (c := 2 * (Δ : ℝ) * n ^ 3 * r) (by positivity) (by
        have hbz : (gwBZ n k s r Δ : ℝ) = (k : ℝ) * gwDZ n k s r Δ + Δ := by simp [gwBZ]
        nlinarith [hkdZ, hbz, ht2, hrR, hnR,
          show (64 : ℝ) ≤ (n : ℝ) ^ 2 * r by nlinarith only [hrR, hnR],
          show (0 : ℝ) ≤ (Δ : ℝ) * n by positivity,
          show (0 : ℝ) ≤ (Δ : ℝ) * n ^ 3 * r by positivity,
          show (0 : ℝ) ≤ (k : ℝ) * gwDZ n k s r Δ by positivity])
      (div_pos (by norm_num) (pow_pos (by linarith only [hrR]) m)) hsig_ge).trans_eq <| by
      rw [div_div_eq_mul_div, pow_succ]
      ring
  rw [errIKS]
  rw [pow_succ (r : ℝ) m, show (n : ℝ) ^ 3 = (n : ℝ) ^ 2 * n by ring] at hdiv ⊢
  nlinarith only [hkdZ, hdiv, hrR, hnR,
    show (4 : ℝ) ≤ n * (r : ℝ) ^ m by
      nlinarith only [hrR, hnR, one_le_pow₀ (n := m) (by linarith only [hrR] : (1 : ℝ) ≤ r)],
    show (0 : ℝ) ≤ (Δ : ℝ) * n ^ 2 * r by positivity]

/-- The low-rate regime of `frs_low_rate_poly_error` lies strictly beyond the Johnson bound. -/
theorem frs_low_rate_beyond_johnson {m q0 n k : ℕ}
    (hm : 2 ≤ m) (hq0 : 2 ≤ q0) (hn : q0 ^ m ≤ n)
    (hklo : n ≤ 2 * q0 * k) (hgap : 36 < q0 ^ (m - 1)) :
    let r := q0 ^ m
    let s := 2 * r
    let t := (2 * n + r - 1) / r
    ((t : ℝ) / (n : ℝ)) ^ 2 < (k : ℝ) / ((s : ℝ) * (n : ℝ)) := by
  intro r s t
  have hr_pos : 0 < r := Nat.pow_pos (by omega)
  have hrt_lt : (r : ℝ) * t < 3 * n := by
    exact_mod_cast (Nat.mul_div_le (2 * n + r - 1) r).trans_lt (by omega : 2 * n + r - 1 < 3 * n)
  have ⟨hn_pos, hr_posR⟩ : (0 : ℝ) < n ∧ (0 : ℝ) < r :=
    ⟨by exact_mod_cast lt_of_lt_of_le hr_pos hn, Nat.cast_pos.2 hr_pos⟩
  have h36 : 36 * (q0 : ℝ) < r := by
    exact_mod_cast (show 36 * q0 < q0 ^ m from by
      conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      nlinarith only [hgap, hq0])
  exact (pow_lt_pow_left₀ ((div_lt_div_iff₀ hn_pos hr_posR).2 (by linarith only [hrt_lt]))
      (by positivity) (by norm_num)).trans <|
    (by
      rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos hr_posR) (by positivity)]
      nlinarith only [h36, hr_posR] : (3 / (r : ℝ)) ^ 2 < 1 / (4 * (q0 : ℝ) * r)).trans_le <| by
      rw [show (s : ℝ) = 2 * r from Nat.cast_mul 2 r,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [show (n : ℝ) ≤ 2 * (q0 : ℝ) * k by exact_mod_cast hklo, hr_posR]

/-- Exact analytic exponent dominance `R * log (1 / R) < 1 - R` on `(0, 1)`. -/
theorem iks_exponent_dominates_pts {R : ℝ} (h0 : 0 < R) (h1 : R < 1) :
    R * Real.log (1 / R) < 1 - R := by
  have hlog := Real.log_lt_sub_one_of_pos (div_pos one_pos h0)
    (fun h => by linarith only [h1, (div_eq_iff h0.ne').1 h])
  linarith only [mul_lt_mul_of_pos_left hlog h0, show R * (1 / R - 1) = 1 - R by field_simp]

end Cslib.Code.FoldedRSProximityGaps
