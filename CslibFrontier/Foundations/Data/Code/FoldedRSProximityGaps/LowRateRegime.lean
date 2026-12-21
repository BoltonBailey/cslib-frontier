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

/-- Arithmetic bound on `errIKS` in the low-rate parameter regime. -/
private lemma errIKS_low_rate_bound {m n k s r t Δ : ℕ}
    (hr4 : 4 ≤ r) (hrn : r ≤ n) (hkn : k ≤ n) (ht2 : 2 ≤ t) (htn : t ≤ n)
    (hs_sub : s - r + 1 = r + 1)
    (hsig_ge : 3 / (r : ℝ) ^ m ≤ sigmaIKS n k s r t m) :
    errIKS n k s r t Δ m ≤ (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) ^ (m + 1) := by
  have ⟨hrR, hnR, hkR⟩ : (4 : ℝ) ≤ r ∧ (r : ℝ) ≤ n ∧ (k : ℝ) ≤ n :=
    ⟨by exact_mod_cast hr4, by exact_mod_cast hrn, by exact_mod_cast hkn⟩
  set dZ : ℝ := (gwDZ n k s r Δ : ℝ)
  set BZ : ℝ := (gwBZ n k s r Δ : ℝ)
  have hkdZ_le : (k : ℝ) * dZ ≤ 5 / 4 * (Δ : ℝ) * n ^ 2 * r := by
    have h1 : dZ ≤ (Δ : ℝ) * (n * ((r : ℝ) + 1)) := by
      change (gwDZ n k s r Δ : ℝ) ≤ _
      exact_mod_cast (hs_sub ▸ Nat.mul_le_mul_left Δ (Nat.min_le_left _ _) :
        gwDZ n k s r Δ ≤ Δ * (n * (r + 1)))
    have hdZ : dZ ≤ 5 / 4 * (Δ : ℝ) * n * r := by
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) Δ) (show (0 : ℝ) ≤ n by linarith)]
    calc (k : ℝ) * dZ ≤ (n : ℝ) * (5 / 4 * (Δ : ℝ) * n * r) := by gcongr
      _ = 5 / 4 * (Δ : ℝ) * n ^ 2 * r := by ring
  have hnum_le : (k : ℝ) * dZ + ((n - t + 1 : ℕ) : ℝ) * BZ ≤ 2 * (Δ : ℝ) * n ^ 3 * r := by
    have hnt : ((n - t + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show n - t + 1 ≤ n by omega)
    have h64 : (64 : ℝ) ≤ (n : ℝ) ^ 2 * r := by nlinarith [show (16 : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith]
    calc (k : ℝ) * dZ + ((n - t + 1 : ℕ) : ℝ) * BZ
        ≤ (k : ℝ) * dZ + (n : ℝ) * ((k : ℝ) * dZ + Δ) := by
          rw [show (k : ℝ) * dZ + Δ = BZ by simp [BZ, dZ, gwBZ]]
          gcongr
      _ = ((n : ℝ) + 1) * ((k : ℝ) * dZ) + (n : ℝ) * Δ / 64 * 64 := by ring
      _ ≤ (5 / 4 * (n : ℝ)) * (5 / 4 * (Δ : ℝ) * n ^ 2 * r) +
            (n : ℝ) * Δ / 64 * ((n : ℝ) ^ 2 * r) := by
          gcongr
          linarith
      _ ≤ 2 * (Δ : ℝ) * n ^ 3 * r := by
          nlinarith [show (0 : ℝ) ≤ (Δ : ℝ) * n ^ 3 * r by positivity]
  calc errIKS n k s r t Δ m
      = (k : ℝ) * dZ + ((k : ℝ) * dZ + ((n - t + 1 : ℕ) : ℝ) * BZ) / sigmaIKS n k s r t m := by
          unfold errIKS dZ BZ
          rw [Nat.cast_add, Nat.cast_sub htn, Nat.cast_one]
    _ ≤ 5 / 4 * (Δ : ℝ) * n ^ 2 * r + (2 * (Δ : ℝ) * n ^ 3 * r) / (3 / (r : ℝ) ^ m) :=
          add_le_add hkdZ_le (div_le_div₀ (by positivity) hnum_le (by positivity) hsig_ge)
    _ = 5 / 16 * (Δ : ℝ) * n ^ 2 * 4 * r * 1 + 2 / 3 * (Δ : ℝ) * n ^ 3 * r ^ (m + 1) := by
          rw [pow_succ, div_div_eq_mul_div]
          ring
    _ ≤ 5 / 16 * (Δ : ℝ) * n ^ 2 * n * r * (r : ℝ) ^ m +
          2 / 3 * (Δ : ℝ) * n ^ 3 * r ^ (m + 1) := by
          gcongr
          · linarith
          · exact one_le_pow₀ (by linarith)
    _ ≤ (Δ : ℝ) * n ^ 3 * r ^ (m + 1) := by
          linarith [show 5 / 16 * (Δ : ℝ) * n ^ 2 * n * r * (r : ℝ) ^ m =
              5 / 16 * (Δ : ℝ) * n ^ 3 * r ^ (m + 1) by ring,
            show (0 : ℝ) ≤ (Δ : ℝ) * n ^ 3 * r ^ (m + 1) by positivity]

/-- Helper with abstract `r, s, t` parameters to keep `frs_low_rate_poly_error` fast. -/
private lemma frs_low_rate_poly_error_aux {m q0 n k Δ r s t : ℕ}
    (hm : 2 ≤ m) (hq0 : 2 ≤ q0) (hn : q0 ^ m ≤ n) (hk1 : 1 ≤ k) (hk : k * q0 ≤ n)
    (hr_def : r = q0 ^ m) (hs_def : s = 2 * r) (ht_def : t = (2 * n + r - 1) / r) :
    k - 1 ≤ n * (s - r + 1) ∧ gwD0 n k s r ≤ (s - r + 1) * t ∧ t ≤ n ∧
      (gwDMax k r : ℝ) * (MStar k s (gwDMax k r)) ^ m < (t : ℝ) ^ m ∧
      errIKS n k s r t Δ m ≤ (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) ^ (m + 1) := by
  have hr4 : 4 ≤ r :=
    hr_def ▸ (Nat.pow_le_pow_left hq0 2).trans (Nat.pow_le_pow_right (by omega) hm)
  have hrn : r ≤ n := hr_def ▸ hn
  have hs_sub : s - r + 1 = r + 1 := by omega
  have hkn : k ≤ n := by nlinarith
  have hrt_ge : 2 * n ≤ r * t := ht_def ▸ by
    linarith [Nat.div_add_mod (2 * n + r - 1) r, Nat.mod_lt (2 * n + r - 1) (by omega : 0 < r),
      show 2 * n + r - 1 + 1 = 2 * n + r by omega]
  have h3 : t ≤ n := by
    nlinarith [show r * t ≤ 2 * n + r from (ht_def ▸ Nat.mul_div_le _ _).trans (Nat.sub_le _ _)]
  have h2 : gwD0 n k s r ≤ (s - r + 1) * t := by
    rw [gwD0, gwD1, hs_sub]
    have : (n * (r + 1) + 1 - k) / (r + 1) ≤ n :=
      Nat.div_le_of_le_mul (by linarith [show n * (r + 1) + 1 - k ≤ n * (r + 1) by omega])
    nlinarith [show (n * (r + 1) + 1 - k) / (r + 1) + 1 + k - 1 ≤ 2 * n by omega]
  have ⟨hrR, hnR, hq0R, hrt_geR, hk_q0R⟩ :
      (4 : ℝ) ≤ r ∧ (r : ℝ) ≤ n ∧ (2 : ℝ) ≤ q0 ∧ 2 * (n : ℝ) ≤ r * t ∧ (k : ℝ) * q0 ≤ n :=
    ⟨by exact_mod_cast hr4, by exact_mod_cast hrn, by exact_mod_cast hq0,
      by exact_mod_cast hrt_ge, by exact_mod_cast hk⟩
  have hd : (1 : ℝ) ≤ gwDMax k r ∧ (gwDMax k r : ℝ) + 1 ≤ r := by
    exact_mod_cast (by unfold gwDMax; omega : 1 ≤ gwDMax k r ∧ gwDMax k r + 1 ≤ r)
  have hM_lt : MStar k s (gwDMax k r) < (t : ℝ) / (2 * q0) := by
    have hsR : (s : ℝ) = 2 * r := by exact_mod_cast hs_def
    refine lt_of_lt_of_le (b := (k : ℝ) / r) ?_
      ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith))
    rw [MStar, ite_eq_right (by unfold gwDMax; omega)]
    exact max_lt
      ((div_lt_div_iff₀ (by linarith) (by linarith)).mpr
        (by nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1]))
      ((div_lt_div_iff₀ (by linarith) (by linarith)).mpr
        (by nlinarith [Nat.cast_nonneg (α := ℝ) k]))
  have h2m : (4 : ℝ) ≤ (2 : ℝ) ^ m := by
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
  have hpow_bound : (gwDMax k r : ℝ) * (MStar k s (gwDMax k r)) ^ m < (t : ℝ) ^ m / 4 :=
    calc (gwDMax k r : ℝ) * (MStar k s (gwDMax k r)) ^ m
        < (gwDMax k r : ℝ) * ((t : ℝ) / (2 * q0)) ^ m :=
          mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hM_lt (MStar_nonneg (by omega)) (by omega))
            (by linarith)
      _ ≤ (r : ℝ) * ((t : ℝ) / (2 * q0)) ^ m :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (t : ℝ) ^ m / (2 : ℝ) ^ m := by
          rw [show (r : ℝ) = (q0 : ℝ) ^ m by exact_mod_cast hr_def, div_pow, mul_pow]
          field_simp
      _ ≤ (t : ℝ) ^ m / 4 := by gcongr
  have hsig_ge : 3 / (r : ℝ) ^ m ≤ sigmaIKS n k s r t m :=
    calc 3 / (r : ℝ) ^ m
        ≤ 3 / 4 * (2 / (r : ℝ)) ^ m := by
          rw [div_pow, mul_div_assoc']
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 3 / 4 * ((t : ℝ) / n) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)) m) (by norm_num)
      _ ≤ sigmaIKS n k s r t m := by
          rw [sigmaIKS, div_pow, mul_div_assoc']
          exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  exact ⟨hs_sub ▸ (by nlinarith [Nat.sub_le k 1]), h2, h3,
    by linarith [pow_pos (Nat.cast_pos.mpr (by nlinarith : 0 < t) : (0 : ℝ) < t) m],
    errIKS_low_rate_bound hr4 hrn hkn (by nlinarith) h3 hs_sub hsig_ge⟩

/-- Polynomial error `≤ Δ * n^3 * r^(m+1)` in the low-rate regime `k ≤ n / q₀`. -/
theorem frs_low_rate_poly_error {m q0 n k Δ : ℕ}
    (hm : 2 ≤ m) (hq0 : 2 ≤ q0) (hn : q0 ^ m ≤ n) (hk1 : 1 ≤ k) (hk : k * q0 ≤ n) :
    let r := q0 ^ m
    let s := 2 * r
    let t := (2 * n + r - 1) / r
    k - 1 ≤ n * (s - r + 1) ∧ gwD0 n k s r ≤ (s - r + 1) * t ∧ t ≤ n ∧
      (gwDMax k r : ℝ) * (MStar k s (gwDMax k r)) ^ m < (t : ℝ) ^ m ∧
      errIKS n k s r t Δ m ≤ (Δ : ℝ) * (n : ℝ) ^ 3 * (r : ℝ) ^ (m + 1) :=
  frs_low_rate_poly_error_aux hm hq0 hn hk1 hk rfl rfl rfl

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
    have : r * t < 3 * n :=
      (Nat.mul_div_le (2 * n + r - 1) r).trans_lt (by have : r ≤ n := hn; omega)
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hr_pos hn)
  have hr_posR : (0 : ℝ) < r := by exact_mod_cast hr_pos
  calc ((t : ℝ) / n) ^ 2
      < (3 / (r : ℝ)) ^ 2 :=
        pow_lt_pow_left₀ ((div_lt_div_iff₀ hn_pos hr_posR).mpr (by linarith)) (by positivity)
          (by norm_num)
    _ = 9 / (r : ℝ) ^ 2 := by ring
    _ < 1 / (4 * (q0 : ℝ) * r) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hgapR : (36 : ℝ) < (q0 : ℝ) ^ (m - 1) := by exact_mod_cast hgap
        have hr_eq : (r : ℝ) = (q0 : ℝ) * (q0 : ℝ) ^ (m - 1) := by
          exact_mod_cast (show q0 ^ m = q0 * q0 ^ (m - 1) by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ'])
        have h36 : 36 * (q0 : ℝ) < r := by
          rw [hr_eq]
          nlinarith [show (0 : ℝ) < q0 by positivity]
        nlinarith
    _ ≤ (k : ℝ) / ((s : ℝ) * n) := by
        rw [show (s : ℝ) = 2 * r by exact_mod_cast (rfl : s = 2 * r),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (n : ℝ) ≤ 2 * (q0 : ℝ) * k by exact_mod_cast hklo]

/-- Exact analytic exponent dominance `R * log (1 / R) < 1 - R` on `(0, 1)`. -/
theorem iks_exponent_dominates_pts {R : ℝ} (h0 : 0 < R) (h1 : R < 1) :
    R * Real.log (1 / R) < 1 - R := by
  have hlog := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 / R)
    (fun h => by linarith [(div_eq_iff h0.ne').mp h])
  linarith [mul_lt_mul_of_pos_left hlog h0, show R * (1 / R - 1) = 1 - R by field_simp]

end Cslib.Code.FoldedRSProximityGaps
