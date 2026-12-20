/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Combinatorics/Enumerative/Partition/Glaisher.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Analysis.Real.Sqrt
import CslibFrontier.Foundations.Combinatorics.Partition.AndrewsFinite
import CslibFrontier.Foundations.Combinatorics.Partition.AndrewsInequalities
import CslibFrontier.Foundations.Combinatorics.Partition.DivisorRecurrence
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.ZetaValues

/-!
# A lower bound for 3-regular partitions

Let `p₃(n)` be the number of partitions of `n` with no part divisible by `3`. This file proves
`exp (103/50 · √n) ≤ 403 p₃(n)` for every `n`, by strong induction on the recurrence
`n p₃(n) = ∑_{k ≤ n} σ₃(k) p₃(n - k)` (`Cslib.ForMathlib.Nat.Partition.mul_card_restricted`), where
`σ₃(k) = ∑_{d ∣ k, 3 ∤ d} d`. The cases `n < 10⁴` are a kernel computation
(`Cslib.ForMathlib.Nat.Partition.exp_le_card_restricted_of_lt_ten_thousand`).

For `n ≥ 10⁴` put `a = 103/50` and `s = a / (2√n)`. The bound
`a √(n - k) ≥ a √n - s k - s k² / (4n) - 3 s k³ / (4n²)` reduces the induction step to
`W - s/(4n) M₂ - 3s/(4n²) M₃ ≥ n`, where `W`, `M₂` and `M₃` are the finite sums
`∑_{k ≤ n} σ₃(k) kʲ e^(-sk)` for `j = 0, 2, 3`. Writing `k = m d`, each becomes a sum over `m` of
truncated Lambert sums in `y = e^(-sm)`, which
`Cslib.ForMathlib.Nat.Partition.Andrews.le_lambert_one` and
`Cslib.ForMathlib.Nat.Partition.Andrews.lambert_three_le` bound. The resulting inequality holds
with room `0.0034` at `n = 10⁴` and only improves for larger `n`.

## Main results

* `Cslib.ForMathlib.Nat.Partition.exp_le_card_restricted`: `exp (103/50 · √n) ≤ 403 p₃(n)` for
  every `n`.
-/

public section

open Finset Real Nat.Partition
open scoped Nat

namespace Cslib.ForMathlib.Nat.Partition

namespace Andrews

/-- `σ₃(k)`, the sum of the divisors of `k` that are not divisible by `3`. -/
private def sigma3 (k : ℕ) : ℕ := ∑ d ∈ k.divisors with ¬ 3 ∣ d, d

/-! ### Finite Lambert sums -/

private theorem sum_mul_pow_mul_sq (y : ℝ) (D : ℕ) :
    (∑ d ∈ range (D + 1), (d : ℝ) * y ^ d) * (1 - y) ^ 2 =
      y - (D + 1) * y ^ (D + 1) + D * y ^ (D + 2) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [sum_range_succ, add_mul, ih]
    push_cast
    ring

private theorem sum_mul_pow_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (D : ℕ) :
    ∑ d ∈ range (D + 1), (d : ℝ) * y ^ d ≤ y / (1 - y) ^ 2 := by
  have h1 : 0 < 1 - y := by linarith
  rw [le_div_iff₀ (by positivity), sum_mul_pow_mul_sq]
  have h2 : y ^ (D + 2) = y ^ (D + 1) * y := by ring
  have h3 : 0 ≤ y ^ (D + 1) := by positivity
  have h4 : (D : ℝ) * y ^ (D + 2) ≤ (D + 1) * y ^ (D + 1) := by
    rw [h2]
    nlinarith [mul_nonneg (Nat.cast_nonneg D) h3]
  linarith

private theorem sum_mul_pow_ge {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (D : ℕ) :
    (y - (D + 1) * y ^ (D + 1)) / (1 - y) ^ 2 ≤ ∑ d ∈ range (D + 1), (d : ℝ) * y ^ d := by
  have h1 : 0 < 1 - y := by linarith
  rw [div_le_iff₀ (by positivity), sum_mul_pow_mul_sq]
  have : 0 ≤ (D : ℝ) * y ^ (D + 2) := by positivity
  linarith

/-- The sum `∑_{d ≤ D, 3 ∤ d} d e^(-ud)` is at least `2 / (3u²) - 1 / 12` minus a tail term. -/
private theorem lambert_filter_ge {u : ℝ} (hu : 0 < u) (D : ℕ) :
    2 / (3 * u ^ 2) - 1 / 12 - (D + 1) * exp (-u) ^ (D + 1) / (1 - exp (-u)) ^ 2 ≤
      ∑ d ∈ range (D + 1) with ¬ 3 ∣ d, (d : ℝ) * exp (-u) ^ d := by
  have hy1 : exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hy0 : 0 < exp (-u) := exp_pos _
  have h3pos : 0 < 3 * u := by positivity
  have hsplit := sum_filter_add_sum_filter_not (range (D + 1)) (fun d => 3 ∣ d)
    (fun d => (d : ℝ) * exp (-u) ^ d)
  have hcube : exp (-u) ^ 3 = exp (-(3 * u)) := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  have h3 : ∑ d ∈ range (D + 1) with 3 ∣ d, (d : ℝ) * exp (-u) ^ d ≤ 1 / (3 * u ^ 2) := by
    have hsub : (range (D + 1)).filter (3 ∣ ·) ⊆ (range (D + 1)).image (fun e : ℕ => 3 * e) := by
      intro d hd
      rw [mem_filter, mem_range] at hd
      obtain ⟨e, rfl⟩ := hd.2
      exact mem_image.mpr ⟨e, mem_range.mpr (by omega), rfl⟩
    calc _ ≤ ∑ d ∈ (range (D + 1)).image (fun e : ℕ => 3 * e), (d : ℝ) * exp (-u) ^ d := by
          refine sum_le_sum_of_subset_of_nonneg hsub ?_
          intro i _ _
          positivity
      _ = 3 * ∑ e ∈ range (D + 1), (e : ℝ) * (exp (-u) ^ 3) ^ e := by
          rw [sum_image (fun a _ b _ h => by omega)]
          sum_ring [← pow_mul, Nat.cast_mul, Nat.cast_ofNat]
      _ ≤ 3 * (exp (-(3 * u)) / (1 - exp (-(3 * u))) ^ 2) := by
          rw [hcube]
          exact mul_le_mul_of_nonneg_left
            (sum_mul_pow_le (exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)) D) (by norm_num)
      _ ≤ 3 * (1 / (3 * u) ^ 2) :=
          mul_le_mul_of_nonneg_left (Andrews.lambert_one_le h3pos) (by norm_num)
      _ = 1 / (3 * u ^ 2) := by field_simp
  have hall := sum_mul_pow_ge hy0.le hy1 D
  have h1 := Andrews.le_lambert_one hu
  have heq : 2 / (3 * u ^ 2) = 1 / u ^ 2 - 1 / (3 * u ^ 2) := by field_simp; ring
  have htail : (exp (-u) - (D + 1) * exp (-u) ^ (D + 1)) / (1 - exp (-u)) ^ 2 =
      exp (-u) / (1 - exp (-u)) ^ 2 - (D + 1) * exp (-u) ^ (D + 1) / (1 - exp (-u)) ^ 2 := by
    rw [sub_div]
  linarith

/-! ### Rearranging the divisor sums -/

/-- Writing `k = m d`: `∑_{k ≤ n} σ₃(k) g(k) = ∑_{m ≤ n} ∑_{d ≤ n / m, 3 ∤ d} d g(m d)`. -/
private theorem sum_sigma3_mul (n : ℕ) (g : ℕ → ℝ) :
    ∑ k ∈ Icc 1 n, (sigma3 k : ℝ) * g k =
      ∑ m ∈ Icc 1 n, ∑ d ∈ range (n / m + 1) with ¬ 3 ∣ d, (d : ℝ) * g (m * d) := by
  simp only [sigma3, Nat.cast_sum, sum_mul]
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun x => ⟨x.1 / x.2, x.2⟩) (fun x => ⟨x.1 * x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, d⟩ h
    simp only [mem_sigma, mem_Icc, mem_filter, Nat.mem_divisors, mem_range] at h ⊢
    obtain ⟨⟨hk1, hkn⟩, ⟨⟨m, rfl⟩, -⟩, h3⟩ := h
    have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hk1)
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hk1)
    rw [Nat.mul_div_cancel_left m hd]
    exact ⟨⟨hm, le_trans (Nat.le_mul_of_pos_left m hd) hkn⟩,
      Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hm).mpr hkn), h3⟩
  · rintro ⟨m, d⟩ h
    simp only [mem_sigma, mem_Icc, mem_filter, Nat.mem_divisors, mem_range] at h ⊢
    obtain ⟨⟨hm1, -⟩, hdn, h3⟩ := h
    have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact h3 (dvd_zero 3))
    have hdm : d * m ≤ n := (Nat.le_div_iff_mul_le hm1).mp (Nat.lt_succ_iff.mp hdn)
    exact ⟨⟨Nat.mul_pos hm1 hd, by rw [mul_comm]; exact hdm⟩,
      ⟨Dvd.intro_left m rfl, (Nat.mul_pos hm1 hd).ne'⟩, h3⟩
  · rintro ⟨k, d⟩ h
    simp only [mem_sigma, mem_filter, Nat.mem_divisors] at h
    simp [Nat.div_mul_cancel h.2.1.1]
  · rintro ⟨m, d⟩ h
    simp only [mem_sigma, mem_filter] at h
    have hd : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; exact h.2.2 (dvd_zero 3))
    simp [Nat.mul_div_cancel _ hd]
  · rintro ⟨k, d⟩ h
    simp only [mem_sigma, mem_filter, Nat.mem_divisors] at h
    simp only [Nat.div_mul_cancel h.2.1.1]

/-! ### The sum `W = ∑ σ₃(k) e^(-sk)` -/

private theorem tail_le {n m : ℕ} {s : ℝ} (hs : 0 < s) (hm : 1 ≤ m) :
    (((n / m : ℕ) : ℝ) + 1) * exp (-(s * m)) ^ (n / m + 1) / (1 - exp (-(s * m))) ^ 2 ≤
      (n + 1) * (1 + 1 / s) ^ 2 * exp (-(s * n)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hD : ((n / m : ℕ) : ℝ) + 1 ≤ n + 1 := by
    have : ((n / m : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.div_le_self n m
    linarith
  have hE : exp (-(s * m)) ^ (n / m + 1) ≤ exp (-(s * n)) := by
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    have h2 : (n : ℝ) ≤ m * (((n / m : ℕ) : ℝ) + 1) := by
      exact_mod_cast (Nat.lt_mul_div_succ n hm).le
    push_cast
    nlinarith
  have hQ : s / (1 + s) ≤ 1 - exp (-(s * m)) := by
    have h1 := Real.add_one_le_exp (s * m)
    have h2 : exp (-(s * m)) = 1 / exp (s * m) := by rw [Real.exp_neg, one_div]
    have h3 : s / (1 + s) ≤ (s * m) / (1 + s * m) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h4 : 1 / exp (s * m) ≤ 1 / (1 + s * m) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h5 : (s * m) / (1 + s * m) = 1 - 1 / (1 + s * m) := by field_simp; ring
    linarith
  have hQ' : 1 / (1 - exp (-(s * m))) ^ 2 ≤ (1 + 1 / s) ^ 2 := by
    have := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hQ 2)
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  calc (((n / m : ℕ) : ℝ) + 1) * exp (-(s * m)) ^ (n / m + 1) / (1 - exp (-(s * m))) ^ 2
      = ((((n / m : ℕ) : ℝ) + 1) * exp (-(s * m)) ^ (n / m + 1)) *
          (1 / (1 - exp (-(s * m))) ^ 2) := by ring
    _ ≤ ((n + 1) * exp (-(s * n))) * (1 + 1 / s) ^ 2 :=
        mul_le_mul (mul_le_mul hD hE (by positivity) (by positivity)) hQ' (by positivity)
          (by positivity)
    _ = _ := by ring

/-- `W ≥ 2/(3s²) ∑_{m ≤ M} 1/m² - M/12 - M T`, from the terms `m ≤ M` of the rearranged sum. -/
private theorem W_ge {n M : ℕ} {s : ℝ} (hs : 0 < s) (hMn : M ≤ n) :
    2 / (3 * s ^ 2) * ∑ m ∈ Icc 1 M, 1 / (m : ℝ) ^ 2 - M / 12 -
        M * ((n + 1) * (1 + 1 / s) ^ 2 * exp (-(s * n))) ≤
      ∑ k ∈ Icc 1 n, (sigma3 k : ℝ) * exp (-(s * k)) := by
  rw [sum_sigma3_mul n (fun k => exp (-(s * k)))]
  set T := (n + 1) * (1 + 1 / s) ^ 2 * exp (-(s * n)) with hT
  calc 2 / (3 * s ^ 2) * ∑ m ∈ Icc 1 M, 1 / (m : ℝ) ^ 2 - M / 12 - M * T
      = ∑ m ∈ Icc 1 M, (2 / (3 * (s * m) ^ 2) - 1 / 12 - T) := by
        rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, Nat.card_Icc,
          Nat.add_sub_cancel]
        sum_ring
    _ ≤ ∑ m ∈ Icc 1 M, ∑ d ∈ range (n / m + 1) with ¬ 3 ∣ d,
          (d : ℝ) * exp (-(s * ((m * d : ℕ) : ℝ))) := by
        refine sum_le_sum fun m hm => ?_
        have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
        have hm' : (0 : ℝ) < m := by exact_mod_cast hm1
        have h := lambert_filter_ge (mul_pos hs hm') (n / m)
        have ht := tail_le (n := n) hs hm1
        have heq : ∀ d : ℕ, (d : ℝ) * exp (-(s * ((m * d : ℕ) : ℝ))) =
            (d : ℝ) * exp (-(s * m)) ^ d := fun d => by
          rw [← Real.exp_natCast_mul]
          push_cast
          ring_nf
        rw [sum_congr rfl fun d _ => heq d]
        linarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc le_rfl hMn)
        (fun _ _ _ => sum_nonneg fun _ _ => by positivity)

/-- `∑_{m ≤ M} 1/m² ≥ π²/6 - 1/M`. -/
private theorem sum_inv_sq_ge {M : ℕ} (hM : 1 ≤ M) :
    π ^ 2 / 6 - 1 / (M : ℝ) ≤ ∑ m ∈ Icc 1 M, 1 / (m : ℝ) ^ 2 := by
  have hrange : ∑ m ∈ range (M + 1), 1 / (m : ℝ) ^ 2 = ∑ m ∈ Icc 1 M, 1 / (m : ℝ) ^ 2 := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), Ico_add_one_right_eq_Icc]
    simp
  have h : π ^ 2 / 6 ≤ ∑ m ∈ Icc 1 M, 1 / (m : ℝ) ^ 2 + 1 / (M : ℝ) := by
    rw [← hasSum_zeta_two.tsum_eq]
    refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun N => ?_
    have htail : ∑ i ∈ Ico (M + 1) (max N (M + 1)), 1 / (i : ℝ) ^ 2 ≤ 1 / (M : ℝ) := by
      calc _ ≤ ∑ i ∈ Ioc M (max N (M + 1)), ((i : ℝ) ^ 2)⁻¹ := by
            simp only [one_div]
            refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun _ _ _ => by positivity)
            rw [mem_Ico] at hi
            rw [mem_Ioc]
            omega
        _ ≤ (M : ℝ)⁻¹ - ((max N (M + 1) : ℕ) : ℝ)⁻¹ :=
            sum_Ioc_inv_sq_le_sub (by omega) (by omega)
        _ ≤ 1 / (M : ℝ) := by
            rw [one_div]
            have : (0 : ℝ) ≤ ((max N (M + 1) : ℕ) : ℝ)⁻¹ := by positivity
            linarith
    calc ∑ i ∈ range N, 1 / (i : ℝ) ^ 2 ≤ ∑ i ∈ range (max N (M + 1)), 1 / (i : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (le_max_left _ _))
            (fun _ _ _ => by positivity)
      _ = ∑ i ∈ range (M + 1), 1 / (i : ℝ) ^ 2 +
            ∑ i ∈ Ico (M + 1) (max N (M + 1)), 1 / (i : ℝ) ^ 2 :=
          (sum_range_add_sum_Ico _ (le_max_right _ _)).symm
      _ ≤ _ := by rw [hrange]; linarith
  linarith

/-! ### The sums `M₂` and `M₃` -/

private theorem hasSum_cube {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    HasSum (fun d : ℕ => (d : ℝ) ^ 3 * y ^ d) (y * (1 + 4 * y + y ^ 2) / (1 - y) ^ 4) := by
  have hn : ‖y‖ < 1 := by rwa [Real.norm_of_nonneg hy0]
  have h := (((hasSum_choose_mul_geometric_of_norm_lt_one 3 hn).mul_left 6).sub
    ((hasSum_choose_mul_geometric_of_norm_lt_one 2 hn).mul_left 12)).add
    (((hasSum_choose_mul_geometric_of_norm_lt_one 1 hn).mul_left 7).sub
    (hasSum_choose_mul_geometric_of_norm_lt_one 0 hn))
  have h1 : 0 < 1 - y := by linarith
  convert h using 1
  · ext d
    have e : ∀ k : ℕ, (((d + k).choose k : ℕ) : ℝ) = (d + k)! / (d ! * k !) := fun k => by
      rw [← Nat.choose_symm_add, Nat.cast_add_choose]
    have f1 : ((d + 1)! : ℝ) = (d + 1) * d ! := by push_cast [Nat.factorial_succ]; ring
    have f2 : ((d + 2)! : ℝ) = (d + 2) * ((d + 1) * d !) := by
      rw [← f1, show d + 2 = d + 1 + 1 from rfl, Nat.factorial_succ]
      push_cast
      ring
    have f3 : ((d + 3)! : ℝ) = (d + 3) * ((d + 2) * ((d + 1) * d !)) := by
      rw [← f2, show d + 3 = d + 2 + 1 from rfl, Nat.factorial_succ]
      push_cast
      ring
    have hd : (d ! : ℝ) ≠ 0 := by positivity
    rw [e, e, e, e, f1, f2, f3, Nat.add_zero]
    norm_num [Nat.factorial]
    field_simp
    ring
  · field_simp
    ring

private theorem sum_range_sq (L : ℕ) :
    ∑ m ∈ range (L + 1), (m : ℝ) ^ 2 = L * (L + 1) * (2 * L + 1) / 6 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

/-- `M₂(σ) = ∑ σ₃(k) k² e^(-σk) ≤ π²/σ⁴ + (U/σ)(U/σ + 1)(2U/σ + 1)/720` with `U = 16`. -/
private theorem M2_le (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∑ k ∈ Icc 1 n, (sigma3 k : ℝ) * ((k : ℝ) ^ 2 * exp (-(σ * k))) ≤
      π ^ 2 / σ ^ 4 + 16 / σ * (16 / σ + 1) * (2 * (16 / σ) + 1) / 720 := by
  rw [sum_sigma3_mul n (fun k => (k : ℝ) ^ 2 * exp (-(σ * k)))]
  calc _ ≤ ∑ m ∈ Icc 1 n, (6 / σ ^ 4 * (1 / (m : ℝ) ^ 2) +
          if σ * (m : ℝ) < 16 then (m : ℝ) ^ 2 / 120 else 0) := by
        refine sum_le_sum fun m hm => ?_
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        have hu : 0 < σ * m := by positivity
        have hy0 : 0 ≤ exp (-(σ * m)) := (exp_pos _).le
        have hy1 : exp (-(σ * m)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        calc ∑ d ∈ range (n / m + 1) with ¬ 3 ∣ d,
              (d : ℝ) * (((m * d : ℕ) : ℝ) ^ 2 * exp (-(σ * ((m * d : ℕ) : ℝ))))
            = (m : ℝ) ^ 2 * ∑ d ∈ range (n / m + 1) with ¬ 3 ∣ d,
                (d : ℝ) ^ 3 * exp (-(σ * m)) ^ d := by
              rw [mul_sum]
              refine sum_congr rfl fun d _ => ?_
              rw [← Real.exp_natCast_mul]
              push_cast
              ring_nf
          _ ≤ (m : ℝ) ^ 2 * ∑ d ∈ range (n / m + 1), (d : ℝ) ^ 3 * exp (-(σ * m)) ^ d := by
              gcongr
              exact filter_subset _ _
          _ ≤ (m : ℝ) ^ 2 * (exp (-(σ * m)) * (1 + 4 * exp (-(σ * m)) + exp (-(σ * m)) ^ 2) /
                (1 - exp (-(σ * m))) ^ 4) := by
              gcongr
              exact sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_cube hy0 hy1)
          _ ≤ _ := by
              split_ifs with h
              · calc _ ≤ (m : ℝ) ^ 2 * (6 / (σ * m) ^ 4 + 1 / 120) := by
                      gcongr
                      exact Andrews.lambert_three_le hu
                  _ = _ := by field_simp
              · calc _ ≤ (m : ℝ) ^ 2 * (6 / (σ * m) ^ 4) :=
                      mul_le_mul_of_nonneg_left (Andrews.lambert_three_le_of_le (le_of_not_gt h))
                        (by positivity)
                  _ = _ := by field_simp; ring
    _ = 6 / σ ^ 4 * ∑ m ∈ Icc 1 n, 1 / (m : ℝ) ^ 2 +
          (∑ m ∈ Icc 1 n with σ * ((m : ℕ) : ℝ) < 16, ((m : ℕ) : ℝ) ^ 2) / 120 := by
        rw [sum_add_distrib, ← mul_sum, sum_ite, sum_const_zero, add_zero, sum_div]
    _ ≤ 6 / σ ^ 4 * (π ^ 2 / 6) + (∑ m ∈ range (⌊16 / σ⌋₊ + 1), (m : ℝ) ^ 2) / 120 := by
        gcongr
        · exact sum_le_hasSum _ (fun _ _ => by positivity) hasSum_zeta_two
        · intro m hm
          rw [mem_filter] at hm
          rw [mem_range, Nat.lt_succ_iff]
          exact Nat.le_floor ((le_div_iff₀ hσ).mpr (by linarith [hm.2]))
    _ ≤ _ := by
        rw [sum_range_sq]
        have hL : (⌊16 / σ⌋₊ : ℝ) ≤ 16 / σ := Nat.floor_le (by positivity)
        have hL0 : (0 : ℝ) ≤ ⌊16 / σ⌋₊ := Nat.cast_nonneg _
        have : 6 / σ ^ 4 * (π ^ 2 / 6) = π ^ 2 / σ ^ 4 := by ring
        rw [this, show ∀ x : ℝ, x / 6 / 120 = x / 720 from fun x => by ring]
        gcongr

/-- `M₃(s) ≤ 5/(e s) M₂(4s/5)`, from `k e^(-sk/5) ≤ 5/(e s)`. -/
private theorem M3_le (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∑ k ∈ Icc 1 n, (sigma3 k : ℝ) * ((k : ℝ) ^ 3 * exp (-(s * k))) ≤
      5 / (exp 1 * s) * ∑ k ∈ Icc 1 n, (sigma3 k : ℝ) * ((k : ℝ) ^ 2 * exp (-(4 * s / 5 * k))) := by
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (mem_Icc.mp hk).1
  have hk_bd : (k : ℝ) * exp (-(s / 5 * k)) ≤ 5 / (exp 1 * s) := by
    have hx : s / 5 * k ≤ exp (s / 5 * k - 1) := by
      linarith [Real.add_one_le_exp (s / 5 * k - 1)]
    real_log [hx]
  have hsplit : exp (-(s * k)) = exp (-(4 * s / 5 * k)) * exp (-(s / 5 * k)) := by real_log
  calc (sigma3 k : ℝ) * ((k : ℝ) ^ 3 * exp (-(s * k)))
      = (sigma3 k : ℝ) * ((k : ℝ) ^ 2 * exp (-(4 * s / 5 * k))) *
          ((k : ℝ) * exp (-(s / 5 * k))) := by rw [hsplit]; ring
    _ ≤ (sigma3 k : ℝ) * ((k : ℝ) ^ 2 * exp (-(4 * s / 5 * k))) * (5 / (exp 1 * s)) := by
        gcongr
    _ = _ := by ring

/-! ### The induction step -/

/-- The terms of `Φ(s)` for `0 < s ≤ 103/10000`, each increasing in `s`, bounded by their values
at `s = 103/10000`. -/
private theorem phi_le {s : ℝ} (hs : 0 < s) (hs0 : s ≤ 103 / 10000) :
    2 * s / (3 * (283 / 100)) + s * (283 / 100 + s) / 12 +
      (283 / 100 + s) * ((103 / 50) ^ 2 / 4 + s ^ 2) * (s + 1) ^ 2 * s ^ 5 *
        (40320 * 4 ^ 8 / (103 / 50) ^ 16) +
      (π ^ 2 * s / (103 / 50) ^ 2 + 16 * (16 + s) * (32 + s) * s ^ 2 / (720 * (103 / 50) ^ 2)) +
      60 / (exp 1 * (103 / 50) ^ 4) *
        (625 * π ^ 2 * s ^ 2 / 256 + 20 * (20 + s) * (40 + s) * s ^ 3 / 720) ≤ 0.0322786 := by
  have hπ2 := Real.pi_lt_d6
  have he : 2.7182818283 ≤ exp 1 := Real.exp_one_gt_d9.le
  have hP2 : π ^ 2 ≤ 9.86961 := by nlinarith [Real.pi_pos]
  have f1 : 2 * s / (3 * (283 / 100)) + s * (283 / 100 + s) / 12 ≤ 0.0048644 := by
    refine le_trans (b := 2 * (103 / 10000) / (3 * (283 / 100)) +
      103 / 10000 * (283 / 100 + 103 / 10000) / 12) ?_ (by norm_num)
    gcongr
  have f2 : (283 / 100 + s) * ((103 / 50) ^ 2 / 4 + s ^ 2) * (s + 1) ^ 2 * s ^ 5 *
      (40320 * 4 ^ 8 / (103 / 50) ^ 16) ≤ 0.00001 := by
    refine le_trans (b := (283 / 100 + 103 / 10000) * ((103 / 50) ^ 2 / 4 + (103 / 10000) ^ 2) *
      (103 / 10000 + 1) ^ 2 * (103 / 10000) ^ 5 * (40320 * 4 ^ 8 / (103 / 50) ^ 16)) ?_
      (by norm_num)
    gcongr
  have f4 : π ^ 2 * s / (103 / 50) ^ 2 + 16 * (16 + s) * (32 + s) * s ^ 2 / (720 * (103 / 50) ^ 2)
      ≤ 0.024241 := by
    refine le_trans (b := 9.86961 * (103 / 10000) / (103 / 50) ^ 2 + 16 * (16 + 103 / 10000) *
      (32 + 103 / 10000) * (103 / 10000) ^ 2 / (720 * (103 / 50) ^ 2)) ?_ (by norm_num)
    gcongr
  have f5 : 60 / (exp 1 * (103 / 50) ^ 4) *
      (625 * π ^ 2 * s ^ 2 / 256 + 20 * (20 + s) * (40 + s) * s ^ 3 / 720) ≤ 0.0031632 := by
    refine le_trans (b := 60 / (2.7182818283 * (103 / 50) ^ 4) *
      (625 * 9.86961 * (103 / 10000) ^ 2 / 256 +
      20 * (20 + 103 / 10000) * (40 + 103 / 10000) * (103 / 10000) ^ 3 / 720)) ?_ (by norm_num)
    gcongr
  linarith

/-- The numerical inequality behind the induction step, for `s = a / (2√n) ≤ 103/10000` and
`M = ⌈μ / s⌉`, where `a = 103/50` and `μ = 283/100`. Multiplied by `s²` it reads
`a² / 4 ≤ π² / 9 - Φ(s)`, with every term of `Φ` increasing in `s` (`phi_le`). -/
private theorem step_numeric {s n M T : ℝ} (hs : 0 < s) (hs0 : s ≤ 103 / 10000)
    (hns : n * s ^ 2 = (103 / 50) ^ 2 / 4) (hM1 : 283 / 100 / s ≤ M)
    (hM2 : M ≤ 283 / 100 / s + 1) (hT0 : 0 ≤ T)
    (hT : T ≤ (n + 1) * (1 + 1 / s) ^ 2 * (40320 * (4 * s / (103 / 50) ^ 2) ^ 8)) :
    n ≤ 2 / (3 * s ^ 2) * (π ^ 2 / 6 - 1 / M) - M / 12 - M * T -
      s / (4 * n) * (π ^ 2 / s ^ 4 + 16 / s * (16 / s + 1) * (2 * (16 / s) + 1) / 720) -
      3 * s / (4 * n ^ 2) * (5 / (exp 1 * s) * (π ^ 2 / (4 * s / 5) ^ 4 +
        16 / (4 * s / 5) * (16 / (4 * s / 5) + 1) * (2 * (16 / (4 * s / 5)) + 1) / 720)) := by
  have hπ1 := Real.pi_gt_d6
  have hP1 : 9.8696 < π ^ 2 := by nlinarith
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hM1
  have hn : n = (103 / 50) ^ 2 / (4 * s ^ 2) := by
    field_simp
    linarith
  have e1 : s ^ 2 * (2 / (3 * s ^ 2) * (π ^ 2 / 6 - 1 / M)) = π ^ 2 / 9 - 2 / (3 * M) := by
    field_simp
    ring
  have b1 : 2 / (3 * M) ≤ 2 * s / (3 * (283 / 100)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have := (div_le_iff₀ hs).mp hM1
    nlinarith
  have b2 : s ^ 2 * (M / 12) ≤ s * (283 / 100 + s) / 12 := by
    have h := mul_le_mul_of_nonneg_left hM2 hs.le
    rw [mul_add, mul_div_cancel₀ _ hs.ne', mul_one] at h
    nlinarith
  have b3 : s ^ 2 * (M * T) ≤ (283 / 100 + s) * ((103 / 50) ^ 2 / 4 + s ^ 2) * (s + 1) ^ 2 *
      s ^ 5 * (40320 * 4 ^ 8 / (103 / 50) ^ 16) := by
    calc s ^ 2 * (M * T) ≤ s ^ 2 * ((283 / 100 / s + 1) *
          ((n + 1) * (1 + 1 / s) ^ 2 * (40320 * (4 * s / (103 / 50) ^ 2) ^ 8))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hM2 hT hT0 (by positivity)) (by positivity)
      _ = _ := by
          rw [hn]
          field_simp
  have e4 : s ^ 2 * (s / (4 * n) *
      (π ^ 2 / s ^ 4 + 16 / s * (16 / s + 1) * (2 * (16 / s) + 1) / 720)) =
      π ^ 2 * s / (103 / 50) ^ 2 + 16 * (16 + s) * (32 + s) * s ^ 2 / (720 * (103 / 50) ^ 2) := by
    rw [hn]
    field_simp
    ring
  have e5 : s ^ 2 * (3 * s / (4 * n ^ 2) * (5 / (exp 1 * s) * (π ^ 2 / (4 * s / 5) ^ 4 +
      16 / (4 * s / 5) * (16 / (4 * s / 5) + 1) * (2 * (16 / (4 * s / 5)) + 1) / 720))) =
      60 / (exp 1 * (103 / 50) ^ 4) *
        (625 * π ^ 2 * s ^ 2 / 256 + 20 * (20 + s) * (40 + s) * s ^ 3 / 720) := by
    rw [hn]
    field_simp
    ring
  have hΦ := phi_le hs hs0
  refine le_of_mul_le_mul_left ?_ (pow_pos hs 2)
  have key : s ^ 2 * n = (103 / 50) ^ 2 / 4 := by linarith
  set X1 := 2 / (3 * s ^ 2) * (π ^ 2 / 6 - 1 / M)
  set X4 := s / (4 * n) * (π ^ 2 / s ^ 4 + 16 / s * (16 / s + 1) * (2 * (16 / s) + 1) / 720)
  set X5 := 3 * s / (4 * n ^ 2) * (5 / (exp 1 * s) * (π ^ 2 / (4 * s / 5) ^ 4 +
    16 / (4 * s / 5) * (16 / (4 * s / 5) + 1) * (2 * (16 / (4 * s / 5)) + 1) / 720))
  rw [show s ^ 2 * (X1 - M / 12 - M * T - X4 - X5) =
    s ^ 2 * X1 - s ^ 2 * (M / 12) - s ^ 2 * (M * T) - s ^ 2 * X4 - s ^ 2 * X5 by ring, key]
  linarith

/-- `e^(-sn) ≤ 8! / (sn)⁸ = 40320 (4s / a²)⁸` when `n s² = a² / 4`. -/
private theorem exp_neg_mul_le {n s : ℝ} (hs : 0 < s) (hns : n * s ^ 2 = (103 / 50) ^ 2 / 4) :
    exp (-(s * n)) ≤ 40320 * (4 * s / (103 / 50) ^ 2) ^ 8 := by
  have hsn : s * n = (103 / 50) ^ 2 / (4 * s) := by
    field_simp
    linarith
  have hx : 0 < s * n := by
    rw [hsn]
    positivity
  have h8 : (s * n) ^ 8 / 40320 ≤ exp (s * n) := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp _ hx.le 8
  real_log [h8, hsn]

/-- `e^(a√(n-k)) ≥ e^(a√n) (e^(-sk) - (s/(4n)) k² e^(-sk) - (3s/(4n²)) k³ e^(-sk))`
for `k ≤ n` and `s = a / (2√n)`, from `√(1 - x) ≥ 1 - x/2 - x²/8 - 3x³/8` and `e^(-δ) ≥ 1 - δ`. -/
private theorem exp_sqrt_sub_ge {n k : ℕ} {s : ℝ} (hn0 : (0 : ℝ) < n)
    (hs : s = 103 / 50 / (2 * √(n : ℝ))) (hk : k ≤ n) :
    exp (103 / 50 * √(n : ℝ)) * (exp (-(s * k)) - s / (4 * n) * ((k : ℝ) ^ 2 * exp (-(s * k))) -
      3 * s / (4 * n ^ 2) * ((k : ℝ) ^ 3 * exp (-(s * k)))) ≤
      exp (103 / 50 * √((n - k : ℕ) : ℝ)) := by
  set r := √(n : ℝ) with hr
  have hr2 : (n : ℝ) = r ^ 2 := (Real.sq_sqrt hn0.le).symm
  have hr0 : 0 < r := Real.sqrt_pos.mpr hn0
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hx0 : 0 ≤ (k : ℝ) / n := by positivity
  have hx1 : (k : ℝ) / n ≤ 1 := (div_le_one hn0).mpr hkn
  have hroot : √((n - k : ℕ) : ℝ) = r * √(1 - k / n) := by
    rw [Nat.cast_sub hk, hr, ← Real.sqrt_mul hn0.le]
    congr 1
    field_simp
  set δ := s * k ^ 2 / (4 * n) + 3 * s * k ^ 3 / (4 * n ^ 2) with hδ
  have hexp : 103 / 50 * r - s * k - δ ≤ 103 / 50 * √((n - k : ℕ) : ℝ) := by
    rw [hroot]
    have hid : 103 / 50 * r * (1 - k / n / 2 - (k / n) ^ 2 / 8 - 3 * (k / n) ^ 3 / 8) =
        103 / 50 * r - s * k - δ := by
      rw [hδ, hs, hr2]
      field_simp
      ring
    have := mul_le_mul_of_nonneg_left (Andrews.le_sqrt_one_sub hx0 hx1)
      (by positivity : (0 : ℝ) ≤ 103 / 50 * r)
    rw [hid] at this
    linarith
  calc _ = exp (103 / 50 * r) * exp (-(s * k)) * (1 - δ) := by rw [hδ]; ring
    _ ≤ exp (103 / 50 * r) * exp (-(s * k)) * exp (-δ) := by
        gcongr
        exact Real.one_sub_le_exp_neg δ
    _ ≤ _ := by real_log

/-- The bracket of the induction step: `W - (s/(4n)) M₂ - (3s/(4n²)) M₃ ≥ n` when `n s² = a²/4` and
`s ≤ 103/10000`, with the rearranged sums cut at `M = ⌈μ / s⌉`. -/
private theorem bracket_ge {n : ℕ} {s : ℝ} (hs : 0 < s) (hs0 : s ≤ 103 / 10000)
    (hns : (n : ℝ) * s ^ 2 = (103 / 50) ^ 2 / 4) :
    (n : ℝ) ≤ ∑ k ∈ Icc 1 n, (sigma3 k : ℝ) * exp (-(s * k)) -
      s / (4 * n) * ∑ k ∈ Icc 1 n, (sigma3 k : ℝ) * ((k : ℝ) ^ 2 * exp (-(s * k))) -
      3 * s / (4 * n ^ 2) * ∑ k ∈ Icc 1 n, (sigma3 k : ℝ) * ((k : ℝ) ^ 3 * exp (-(s * k))) := by
  set M := ⌈283 / 100 / s⌉₊ with hM
  have hM1 : 283 / 100 / s ≤ M := Nat.le_ceil _
  have hM2 : (M : ℝ) ≤ 283 / 100 / s + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hMpos : 1 ≤ M := Nat.one_le_ceil_iff.mpr (by positivity)
  have hMn : M ≤ n := by
    have e : (283 / 100 / s + 1) * s ^ 2 = 283 / 100 * s + s ^ 2 := by
      field_simp
    have : (M : ℝ) ≤ n := by
      nlinarith [mul_le_mul_of_nonneg_right hM2 (sq_nonneg s), pow_pos hs 2]
    exact_mod_cast this
  have hnum := step_numeric hs hs0 hns hM1 hM2
    (T := (n + 1) * (1 + 1 / s) ^ 2 * exp (-(s * n))) (by positivity)
    (mul_le_mul_of_nonneg_left (exp_neg_mul_le hs hns) (by positivity))
  have h1 := mul_le_mul_of_nonneg_left (M2_le n hs) (by positivity : (0 : ℝ) ≤ s / (4 * n))
  have h2 := mul_le_mul_of_nonneg_left
    ((M3_le n hs).trans (mul_le_mul_of_nonneg_left (M2_le n (σ := 4 * s / 5) (by positivity))
      (by positivity))) (by positivity : (0 : ℝ) ≤ 3 * s / (4 * n ^ 2))
  have h3 := mul_le_mul_of_nonneg_left (sum_inv_sq_ge hMpos)
    (by positivity : (0 : ℝ) ≤ 2 / (3 * s ^ 2))
  linarith [W_ge hs hMn]

/-- The induction step: `n e^(a√n) ≤ ∑_{k ≤ n} σ₃(k) e^(a√(n - k))` for `n ≥ 10⁴`. -/
private theorem step {n : ℕ} (hn : 10000 ≤ n) :
    (n : ℝ) * exp (103 / 50 * √n) ≤
      ∑ k ∈ Icc 1 n, (sigma3 k : ℝ) * exp (103 / 50 * √((n - k : ℕ) : ℝ)) := by
  have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set r := √(n : ℝ) with hr
  have hr2 : (n : ℝ) = r ^ 2 := (Real.sq_sqrt hn0.le).symm
  have hr100 : 100 ≤ r := Real.le_sqrt_of_sq_le (by linarith)
  set s : ℝ := 103 / 50 / (2 * r) with hs_def
  have hs : 0 < s := by positivity
  have hs0 : s ≤ 103 / 10000 := by
    rw [hs_def, div_le_iff₀ (by positivity)]
    nlinarith
  have hns : (n : ℝ) * s ^ 2 = (103 / 50) ^ 2 / 4 := by
    rw [hr2, hs_def]
    field_simp
    ring
  calc (n : ℝ) * exp (103 / 50 * r)
      ≤ exp (103 / 50 * r) * (∑ k ∈ Icc 1 n, (sigma3 k : ℝ) * exp (-(s * k)) -
          s / (4 * n) * ∑ k ∈ Icc 1 n, (sigma3 k : ℝ) * ((k : ℝ) ^ 2 * exp (-(s * k))) -
          3 * s / (4 * n ^ 2) *
            ∑ k ∈ Icc 1 n, (sigma3 k : ℝ) * ((k : ℝ) ^ 3 * exp (-(s * k)))) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (bracket_ge hs hs0 hns) (exp_pos _).le
    _ = ∑ k ∈ Icc 1 n, (sigma3 k : ℝ) * (exp (103 / 50 * r) * (exp (-(s * k)) -
          s / (4 * n) * ((k : ℝ) ^ 2 * exp (-(s * k))) -
          3 * s / (4 * n ^ 2) * ((k : ℝ) ^ 3 * exp (-(s * k))))) := by
        sum_ring
    _ ≤ _ := sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (exp_sqrt_sub_ge hn0 hs_def (mem_Icc.mp hk).2) (Nat.cast_nonneg _)

end Andrews

open Andrews in
/-- **The lower bound for 3-regular partitions**: `exp (103/50 · √n) ≤ 403 p₃(n)` for every `n`,
where `p₃(n)` is the number of partitions of `n` with no part divisible by `3` (`403 < e⁶`). -/
theorem exp_le_card_restricted (n : ℕ) :
    Real.exp (103 / 50 * √n) ≤ 403 * #(restricted n (¬ 3 ∣ ·)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n 10000 with hn | hn
    · exact exp_le_card_restricted_of_lt_ten_thousand hn
    have hrec : (n : ℝ) * #(restricted n (¬ 3 ∣ ·)) =
        ∑ k ∈ Icc 1 n, (sigma3 k : ℝ) * #(restricted (n - k) (¬ 3 ∣ ·)) := by
      have := mul_card_restricted (¬ 3 ∣ ·) n
      simp only [sigma3]
      exact_mod_cast this
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    refine le_of_mul_le_mul_left ?_ hn0
    calc (n : ℝ) * Real.exp (103 / 50 * √n)
        ≤ ∑ k ∈ Icc 1 n, (sigma3 k : ℝ) * Real.exp (103 / 50 * √((n - k : ℕ) : ℝ)) := step hn
      _ ≤ ∑ k ∈ Icc 1 n, (sigma3 k : ℝ) * (403 * #(restricted (n - k) (¬ 3 ∣ ·))) :=
          sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
            (ih (n - k) (by rw [mem_Icc] at hk; omega)) (Nat.cast_nonneg _)
      _ = n * (403 * #(restricted n (¬ 3 ∣ ·))) := by
          rw [mul_left_comm, hrec]
          sum_ring

end Cslib.ForMathlib.Nat.Partition
