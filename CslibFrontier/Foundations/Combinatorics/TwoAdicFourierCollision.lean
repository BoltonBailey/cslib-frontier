/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.TwoAdicFourierInversion
public import Mathlib.Data.Nat.Factorization.Basic

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fourier `2`-Adic Collision Lower Bound on `ℤ`

Establishes the polynomial-in-`W` Fourier collision probability lower bound for signed sums of
independent integer draws from `{-W, …, W}` when their heavy modes satisfy a `2`-adic valuation
separation or match condition (`twoAdicCollisionProb_ge`).

## Main results

* `Cslib.Combinatorics.twoAdicM_size_bounds`: explicit bounds
  `2400 ≤ twoAdicM W` and `twoAdicM W ≤ 601 * W³ * log (100 * W)` for `1 ≤ W`.
* `Cslib.Combinatorics.twoAdicCollisionProb_ge`: for `W ≥ 1`, `M = twoAdicM W`,
  `δ = twoAdicDelta W`, and `m₂ ∈ {2 * M, 2 * M + 1}`, heavy `2`-adic separation/matching
  (`v₂(a₁) > v₂(a₂)` at `m₂ = 2 * M`, or `v₂(a₁) = v₂(a₂)` at `m₂ = 2 * M + 1`) yields
  `1 / (12 * π * W * √M) ≤ twoAdicCollisionProb μ₁ μ₂ W (2 * M + 1) m₂`.
-/

public section

namespace Cslib.Combinatorics

open Finset Real
open scoped BigOperators

section TrigContradiction

private theorem cos_ge_phase_near_zero {x ε : ℝ} (hcos : 1 - ε ≤ Real.cos x) :
    ∃ (k : ℤ) (η : ℝ), x = (2 * k : ℝ) * Real.pi + η ∧ |η| ≤ Real.pi * Real.sqrt (ε / 2) := by
  let k : ℤ := round (x / (2 * Real.pi))
  let η : ℝ := x - (k : ℝ) * (2 * Real.pi)
  have heq : |x / (2 * Real.pi) - (k : ℝ)| * |2 * Real.pi| = |η| := by
    rw [← abs_mul, sub_mul, div_mul_cancel₀ _ Real.two_pi_pos.ne']
  rw [abs_of_pos Real.two_pi_pos] at heq
  have hbd := Real.cos_le_one_sub_mul_cos_sq (show |η| ≤ Real.pi by
    linarith [mul_le_mul_of_nonneg_right (abs_sub_round (x / (2 * Real.pi))) Real.two_pi_pos.le])
  rw [Real.cos_sub_int_mul_two_pi] at hbd
  have h1 : 2 / Real.pi ^ 2 * η ^ 2 ≤ ε := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos Real.pi_pos)] at h1
  refine ⟨k, η, by dsimp only [η]; ring, ?_⟩
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq Real.pi_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (by linarith)

private theorem weighted_cos_phase {W : ℕ} {μ : ℤ → ℝ} {δ ε₀ θ : ℝ}
    (hδ : 0 < δ) (hμ_nn : ∀ b, 0 ≤ μ b) (hμ_sum : ∑ b ∈ Icc (-(W : ℤ)) W, μ b = 1)
    {a : ℤ} (ha_mem : a ∈ Icc (-(W : ℤ)) W) (ha_ge : δ ≤ μ a)
    (havg : 1 - ε₀ ≤ |∑ b ∈ Icc (-(W : ℤ)) W, μ b * Real.cos (θ * (b : ℝ))|) :
    ∃ (k : ℤ) (η : ℝ), (a : ℝ) * θ = (k : ℝ) * Real.pi + η ∧
      (Even k ↔ 0 ≤ ∑ b ∈ Icc (-(W : ℤ)) W, μ b * Real.cos (θ * (b : ℝ))) ∧
      |η| ≤ Real.pi * Real.sqrt (ε₀ / (2 * δ)) := by
  have hstep {s : ℝ} (hs : s = 1 ∨ s = -1)
      (h : 1 - ε₀ ≤ s * ∑ b ∈ Icc (-(W : ℤ)) W, μ b * Real.cos (θ * (b : ℝ))) :
      1 - ε₀ / δ ≤ s * Real.cos (θ * (a : ℝ)) := by
    have hg (b : ℤ) : s * Real.cos (θ * (b : ℝ)) ≤ 1 := by
      rcases hs with rfl | rfl <;>
        linarith [Real.cos_le_one (θ * (b : ℝ)), Real.neg_one_le_cos (θ * (b : ℝ))]
    have hdiff : ∑ b ∈ Icc (-(W : ℤ)) W, μ b * (1 - s * Real.cos (θ * (b : ℝ))) ≤ ε₀ := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hμ_sum, ← mul_left_comm s,
        ← Finset.mul_sum]
      linarith
    have hpt := (mul_le_mul_of_nonneg_right ha_ge (sub_nonneg.mpr (hg a))).trans <|
      (Finset.single_le_sum (f := fun b => μ b * (1 - s * Real.cos (θ * (b : ℝ))))
        (fun b _ => mul_nonneg (hμ_nn b) (sub_nonneg.mpr (hg b))) ha_mem).trans hdiff
    linarith [(le_div_iff₀ hδ).mpr (by linarith : (1 - s * Real.cos (θ * (a : ℝ))) * δ ≤ ε₀)]
  rcases le_or_gt 0 (∑ b ∈ Icc (-(W : ℤ)) W, μ b * Real.cos (θ * (b : ℝ))) with hnn | hneg
  · have hc : 1 - ε₀ / δ ≤ Real.cos (θ * (a : ℝ)) := by
      simpa only [one_mul] using hstep (.inl rfl) (by rwa [one_mul, ← abs_of_nonneg hnn])
    obtain ⟨k, η, hx, hη⟩ := cos_ge_phase_near_zero hc
    refine ⟨2 * k, η, by simp only [Int.cast_mul, Int.cast_ofNat]; linarith,
      iff_of_true (even_two_mul k) hnn, by simpa only [div_div, mul_comm δ 2] using hη⟩
  · have hc : 1 - ε₀ / δ ≤ Real.cos (θ * (a : ℝ) - Real.pi) := by
      rw [Real.cos_sub_pi]
      linarith [hstep (.inr rfl) (by rwa [neg_one_mul, ← abs_of_neg hneg])]
    obtain ⟨k, η, hx, hη⟩ := cos_ge_phase_near_zero hc
    refine ⟨2 * k + 1, η,
      by simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]; linarith,
      iff_of_false (Int.not_even_iff_odd.mpr (odd_two_mul_add_one k)) hneg.not_ge,
      by simpa only [div_div, mul_comm δ 2] using hη⟩

private theorem phase_parity_contradiction {W : ℕ} (hW : 1 ≤ W) {δ ε₀ θ : ℝ}
    (hδ : 0 < δ) (hε₀ : ε₀ = δ / (4 * (W : ℝ) ^ 2)) {q₁ q₂ a₁ a₂ : ℤ}
    (hq₁ : |q₁| ≤ |a₁|) (hq₂ : |q₂| ≤ |a₂|)
    (ha₁ : a₁ ∈ Icc (-(W : ℤ)) W) (ha₂ : a₂ ∈ Icc (-(W : ℤ)) W) (hqa : q₂ * a₁ = q₁ * a₂)
    {k₁ k₂ : ℤ} (hodd : Odd (q₂ * k₁ - q₁ * k₂)) {η₁ η₂ : ℝ}
    (hθ₁ : (a₁ : ℝ) * θ = (k₁ : ℝ) * Real.pi + η₁)
    (hθ₂ : (a₂ : ℝ) * θ = (k₂ : ℝ) * Real.pi + η₂)
    (hη₁ : |η₁| ≤ Real.pi * Real.sqrt (ε₀ / (2 * δ)))
    (hη₂ : |η₂| ≤ Real.pi * Real.sqrt (ε₀ / (2 * δ))) : False := by
  have hcomb : ((q₂ * k₁ - q₁ * k₂ : ℤ) : ℝ) * Real.pi = (q₁ : ℝ) * η₂ - (q₂ : ℝ) * η₁ := by
    have hqa' : (q₂ : ℝ) * a₁ = q₁ * a₂ := by exact_mod_cast hqa
    have : (q₂ : ℝ) * (a₁ * θ) = (q₁ : ℝ) * (a₂ * θ) := by rw [← mul_assoc, ← mul_assoc, hqa']
    push_cast
    linarith [hθ₁ ▸ hθ₂ ▸ this]
  have h1 : (1 : ℝ) ≤ |((q₂ * k₁ - q₁ * k₂ : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs fun h => Int.not_odd_zero (h ▸ hodd)
  have hbd {q a : ℤ} {η : ℝ} (hq : |q| ≤ |a|) (ha : a ∈ Icc (-(W : ℤ)) W)
      (hη : |η| ≤ Real.pi * Real.sqrt (ε₀ / (2 * δ))) : |(q : ℝ) * η| < Real.pi / 2 :=
    (abs_mul _ _).le.trans_lt <|
      (mul_le_mul (by exact_mod_cast hq.trans (abs_le.mpr (mem_Icc.mp ha)))
        hη (abs_nonneg _) (Nat.cast_nonneg W)).trans_lt (hε₀ ▸ by real_log)
  linarith [(by rw [abs_mul, abs_of_pos Real.pi_pos]; exact le_mul_of_one_le_left Real.pi_pos.le h1
      : Real.pi ≤ |((q₂ * k₁ - q₁ * k₂ : ℤ) : ℝ) * Real.pi|),
    hcomb ▸ abs_sub ((q₁ : ℝ) * η₂) ((q₂ : ℝ) * η₁), hbd hq₁ ha₁ hη₂, hbd hq₂ ha₂ hη₁]

private theorem twoAdic_div {a : ℤ} {d : ℕ} (ha : a ≠ 0) (hd : d ≤ a.natAbs.factorization 2) :
    ∃ q : ℤ, a = (2 : ℤ) ^ d * q ∧ |q| ≤ |a| ∧ (Even q ↔ d < a.natAbs.factorization 2) := by
  obtain ⟨q, hq⟩ : (2 : ℤ) ^ d ∣ a := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using Int.natCast_dvd.mpr
      ((Nat.pow_dvd_pow 2 hd).trans (Nat.ordProj_dvd a.natAbs 2))
  refine ⟨q, hq, ?_, ?_⟩
  · rw [hq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ d)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Nat.one_le_two_pow)
  · rw [even_iff_two_dvd, ← mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ d ≠ 0),
      ← pow_succ, ← hq, ← Nat.cast_ofNat, ← Nat.cast_pow, Int.natCast_dvd,
      Nat.prime_two.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr ha)]
    omega

private theorem min_lt_of_twoAdic {W M m₂ : ℕ} (hW : 1 ≤ W) {μ₁ μ₂ : ℤ → ℝ}
    (hμ₁_nn : ∀ a, 0 ≤ μ₁ a) (hμ₂_nn : ∀ b, 0 ≤ μ₂ b)
    (hμ₁_sum : ∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a = 1)
    (hμ₂_sum : ∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b = 1)
    {a₁ a₂ : ℤ} (ha₁_mem : a₁ ∈ Icc (-(W : ℤ)) W) (ha₂_mem : a₂ ∈ Icc (-(W : ℤ)) W)
    (ha₁_ne : a₁ ≠ 0) (ha₂_ne : a₂ ≠ 0)
    (ha₁_ge : twoAdicDelta W ≤ μ₁ a₁) (ha₂_ge : twoAdicDelta W ≤ μ₂ a₂)
    (hcond : (m₂ = 2 * M ∧ a₂.natAbs.factorization 2 < a₁.natAbs.factorization 2) ∨
             (m₂ = 2 * M + 1 ∧ a₁.natAbs.factorization 2 = a₂.natAbs.factorization 2))
    (θ : ℝ)
    (hneg : (∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a * Real.cos (θ * (a : ℝ))) ^ (2 * M + 1) *
      (∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b * Real.cos (θ * (b : ℝ))) ^ m₂ < 0) :
    min |∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a * Real.cos (θ * (a : ℝ))|
        |∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b * Real.cos (θ * (b : ℝ))| <
      1 - twoAdicDelta W / (4 * (W : ℝ) ^ 2) := by
  refine lt_of_not_ge (le_min_iff.mp · |>.elim fun hf₁ hf₂ => ?_)
  have hδ : 0 < twoAdicDelta W := one_div_pos.mpr (by positivity)
  let d := a₂.natAbs.factorization 2
  obtain ⟨q₁, hq₁, hq₁_le, hq₁_ev⟩ := twoAdic_div (d := d) ha₁_ne (hcond.elim (·.2.le) (·.2.ge))
  obtain ⟨q₂, hq₂, hq₂_le, hq₂_ev⟩ := twoAdic_div (d := d) ha₂_ne le_rfl
  obtain ⟨k₁, η₁, hx₁, hp₁, hη₁⟩ := weighted_cos_phase hδ hμ₁_nn hμ₁_sum ha₁_mem ha₁_ge hf₁
  obtain ⟨k₂, η₂, hx₂, hp₂, hη₂⟩ := weighted_cos_phase hδ hμ₂_nn hμ₂_sum ha₂_mem ha₂_ge hf₂
  refine phase_parity_contradiction hW hδ rfl hq₁_le hq₂_le ha₁_mem ha₂_mem
    (by simp only [hq₁, hq₂]; ring) (Int.not_even_iff_odd.mp fun hev => ?_) hx₁ hx₂ hη₁ hη₂
  simp only [Int.even_sub, Int.even_mul, hq₂_ev, hq₁_ev, d, lt_irrefl, false_or, hp₁, hp₂] at hev
  rcases hcond with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
  · exact hneg.not_ge <| mul_nonneg (pow_nonneg (hev.mpr (.inl hv)) _) (Even.pow_nonneg (by simp) _)
  · simp only [hv, lt_self_iff_false, false_or] at hev
    exact not_le.mpr (mul_pow (M := ℝ) _ _ _ ▸ hneg) (pow_nonneg (by grind [mul_nonneg_iff]) _)

end TrigContradiction

section MainLowerBound

/-- Explicit polynomial upper and `2400`-lower bounds on `twoAdicM W` for `1 ≤ W`. -/
theorem twoAdicM_size_bounds {W : ℕ} (hW : 1 ≤ W) :
    2400 ≤ twoAdicM W ∧ (twoAdicM W : ℝ) ≤ 601 * (W : ℝ) ^ 3 * Real.log (100 * (W : ℝ)) := by
  have hW_r : (1 : ℝ) ≤ W := Nat.one_le_cast.mpr hW
  have hlog4 : 4 < Real.log (100 * (W : ℝ)) := by
    real_log [hW_r, show Real.exp 1 < 3 by linarith [Real.exp_one_lt_d9],
      show (3 : ℝ) ^ 4 < 100 by norm_num]
  have hW3 : (1 : ℝ) ≤ (W : ℝ) ^ 3 := one_le_pow₀ hW_r
  refine ⟨?_, ?_⟩
  · exact_mod_cast (show (2400 : ℝ) ≤ _ by nlinarith).trans (Nat.le_ceil _)
  · have hceil := Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 600 * (W : ℝ) ^ 3 * Real.log (100 * (W : ℝ)))
    unfold twoAdicM
    nlinarith

private theorem twoAdicM_tail_lt {W : ℕ} (hW : 1 ≤ W) :
    Real.exp (-2 * (twoAdicM W : ℝ) * (twoAdicDelta W / (4 * (W : ℝ) ^ 2))) <
      1 / (12 * Real.pi * (W : ℝ) * Real.sqrt (twoAdicM W)) := by
  have hW1 : (1 : ℝ) ≤ W := Nat.one_le_cast.mpr hW
  have hM_pos : (0 : ℝ) < twoAdicM W := Nat.cast_pos.mpr (by linarith [(twoAdicM_size_bounds hW).1])
  have hM_poly : (twoAdicM W : ℝ) ≤ 60100 * (W : ℝ) ^ 4 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 100 * W)
    nlinarith [(twoAdicM_size_bounds hW).2, pow_nonneg (by positivity : (0 : ℝ) ≤ W) 3]
  have hsq : 12 * Real.pi * (W : ℝ) * Real.sqrt (twoAdicM W) < (100 * (W : ℝ)) ^ 3 := by
    real_log [hM_poly, Real.pi_lt_four, show (48 : ℝ) ^ 2 * 60100 < (100 : ℝ) ^ 6 by norm_num]
  have hlog_pos : 0 < Real.log (100 * (W : ℝ)) := Real.log_pos (by linarith)
  have hexp_ge : 3 * Real.log (100 * (W : ℝ)) ≤
      2 * (twoAdicM W : ℝ) * (twoAdicDelta W / (4 * (W : ℝ) ^ 2)) := by
    unfold twoAdicDelta
    real_log [show 600 * (W : ℝ) ^ 3 * Real.log (100 * (W : ℝ)) ≤ twoAdicM W from Nat.le_ceil _,
      show (2 : ℝ) * W + 1 ≤ 3 * W by linarith, show (3 : ℝ) ≤ 25 / 2 by norm_num]
  real_log [hexp_ge, hsq]

private theorem bernoulli_central_lower {M : ℕ} (hM : 2 ≤ M) :
    (1 / 3 : ℝ) ≤ (1 - 1 / (8 * (M : ℝ))) ^ (4 * M + 2) := by
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : 1 / (8 * (M : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hb := one_add_mul_le_pow (a := -(1 / (8 * (M : ℝ)))) (by linarith) (4 * M + 2)
  have hlin : ((4 * M + 2 : ℕ) : ℝ) * (1 / (8 * (M : ℝ))) ≤ 2 / 3 := by
    push_cast
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  rw [← sub_eq_add_neg] at hb
  linarith

private theorem neg_tail_ge_of_min_lt {M m₂ : ℕ} {f₁ f₂ ε₀ : ℝ}
    (hf₁ : |f₁| ≤ 1) (hf₂ : |f₂| ≤ 1) (hm₂ : 2 * M ≤ m₂) (hε₀ : ε₀ ≤ 1)
    (hmin : min |f₁| |f₂| < 1 - ε₀) :
    -Real.exp (-2 * (M : ℝ) * ε₀) ≤ f₁ ^ (2 * M + 1) * f₂ ^ m₂ := by
  have hprod : |f₁ ^ (2 * M + 1) * f₂ ^ m₂| ≤ (1 - ε₀) ^ (2 * M) := by
    rw [abs_mul, abs_pow, abs_pow]
    rcases min_lt_iff.mp hmin with hlt | hlt
    · exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hf₂)).trans <|
        (pow_le_pow_of_le_one (abs_nonneg _) hf₁ (by omega)).trans
          (pow_le_pow_left₀ (abs_nonneg _) hlt.le _)
    · exact (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) hf₁)).trans <|
        (pow_le_pow_of_le_one (abs_nonneg _) hf₂ hm₂).trans
          (pow_le_pow_left₀ (abs_nonneg _) hlt.le _)
  have hexp : (1 - ε₀) ^ (2 * M) ≤ Real.exp (-2 * (M : ℝ) * ε₀) := by
    simpa only [neg_mul] using Real.one_sub_pow_le_exp (R := 2 * M) (c := 2 * (M : ℝ) * ε₀) hε₀
      (by simp)
  linarith [neg_abs_le (f₁ ^ (2 * M + 1) * f₂ ^ m₂), hprod.trans hexp]

private theorem central_cos_avg_ge {W M : ℕ} (hW : 1 ≤ W) {μ : ℤ → ℝ}
    (hnn : ∀ c, 0 ≤ μ c) (hs : ∑ c ∈ Icc (-(W : ℤ)) W, μ c = 1) {θ : ℝ}
    (hθ : |θ| ≤ 1 / (2 * (W : ℝ) * Real.sqrt M)) :
    1 - 1 / (8 * (M : ℝ)) ≤ ∑ c ∈ Icc (-(W : ℤ)) W, μ c * Real.cos (θ * (c : ℝ)) := by
  have hθ2 : θ ^ 2 * (W : ℝ) ^ 2 ≤ 1 / (4 * (M : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right (sq_abs θ ▸ pow_le_pow_left₀ (abs_nonneg θ) hθ 2)
      (sq_nonneg (W : ℝ))).trans_eq ?_
    simp only [div_pow, mul_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    field_simp [Nat.cast_pos.mpr hW |>.ne']
    ring
  refine (show 1 - 1 / (8 * (M : ℝ)) = ∑ c ∈ Icc (-(W : ℤ)) W, μ c * (1 - 1 / (8 * (M : ℝ))) by
    rw [← Finset.sum_mul, hs, one_mul]).trans_le (Finset.sum_le_sum fun c hc =>
      mul_le_mul_of_nonneg_left ?_ (hnn c))
  have hc2 : (c : ℝ) ^ 2 ≤ (W : ℝ) ^ 2 :=
    sq_abs (c : ℝ) ▸
      pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast abs_le.mpr (mem_Icc.mp hc)) 2
  have hsq : (θ * (c : ℝ)) ^ 2 ≤ 1 / (4 * (M : ℝ)) :=
    (mul_pow θ (c : ℝ) 2).le.trans <| (mul_le_mul_of_nonneg_left hc2 (sq_nonneg θ)).trans hθ2
  linarith [Real.one_sub_sq_div_two_le_cos (x := θ * (c : ℝ)),
    show 1 / (4 * (M : ℝ)) / 2 = 1 / (8 * (M : ℝ)) by ring]

private theorem central_pos_ge {W M m₂ : ℕ} (hW : 1 ≤ W) (hM : 2 ≤ M) (hm₂ : m₂ ≤ 2 * M + 1)
    {μ₁ μ₂ : ℤ → ℝ} (hμ₁_nn : ∀ a, 0 ≤ μ₁ a) (hμ₂_nn : ∀ b, 0 ≤ μ₂ b)
    (hμ₁_sum : ∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a = 1)
    (hμ₂_sum : ∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b = 1) {θ : ℝ}
    (hθ : |θ| ≤ 1 / (2 * (W : ℝ) * Real.sqrt M)) :
    (1 / 3 : ℝ) ≤ (∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a * Real.cos (θ * (a : ℝ))) ^ (2 * M + 1) *
      (∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b * Real.cos (θ * (b : ℝ))) ^ m₂ := by
  have hbase_nn : 0 ≤ 1 - 1 / (8 * (M : ℝ)) :=
    sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ 8 * M)) (by positivity))
  have h1 := central_cos_avg_ge hW hμ₁_nn hμ₁_sum hθ
  have h2 := central_cos_avg_ge hW hμ₂_nn hμ₂_sum hθ
  refine (bernoulli_central_lower hM).trans <|
    (pow_le_pow_of_le_one hbase_nn (by linarith [show (0 : ℝ) < 1 / (8 * M) by positivity])
      (by omega : 2 * M + 1 + m₂ ≤ 4 * M + 2)).trans ?_
  exact pow_add (1 - 1 / (8 * (M : ℝ))) _ _ ▸ mul_le_mul (pow_le_pow_left₀ hbase_nn h1 _)
    (pow_le_pow_left₀ hbase_nn h2 _) (by positivity) (pow_nonneg (hbase_nn.trans h1) _)

private theorem step_integral_eval {θ₀ E : ℝ} (hθ₀ : 0 < θ₀) (hθ₀_lt : θ₀ < Real.pi) :
    let g : ℝ → ℝ := fun θ => if |θ| < θ₀ then (1 / 3 : ℝ) else -E
    IntervalIntegrable g MeasureTheory.volume (-Real.pi) Real.pi ∧
      ∫ θ in (-Real.pi)..Real.pi, g θ = (2 * θ₀) / 3 - 2 * (Real.pi - θ₀) * E := by
  intro g
  have hpiece (a b c : ℝ) (hab : a ≤ b) (heq : Set.EqOn g (fun _ => c) (Set.Ioo a b)) :
      IntervalIntegrable g MeasureTheory.volume a b ∧ ∫ θ in a..b, g θ = (b - a) * c :=
    ⟨(intervalIntegrable_const (c := c)).congr_uIoo (Set.uIoo_of_le hab ▸ heq.symm),
      (intervalIntegral.integral_congr_Ioo_of_le hab heq).trans (by simp)⟩
  obtain ⟨hiL, heL⟩ := hpiece (-Real.pi) (-θ₀) (-E) (by linarith) fun θ hθ =>
    ite_eq_right_iff.mpr fun h => by linarith [neg_le_abs θ, hθ.2]
  obtain ⟨hiM, heM⟩ := hpiece (-θ₀) θ₀ (1 / 3) (by linarith) fun θ hθ =>
    ite_eq_left_iff.mpr fun h => absurd (abs_lt.mpr hθ) h
  obtain ⟨hiR, heR⟩ := hpiece θ₀ Real.pi (-E) hθ₀_lt.le fun θ hθ =>
    ite_eq_right_iff.mpr fun h => by linarith [le_abs_self θ, hθ.1]
  exact ⟨(hiL.trans hiM).trans hiR, by
    simp only [← intervalIntegral.integral_add_adjacent_intervals (hiL.trans hiM) hiR,
      ← intervalIntegral.integral_add_adjacent_intervals hiL hiM, heL, heM, heR]; ring⟩

private theorem step_combine_lower {W M : ℕ} (hW : 1 ≤ W) (hM : 2400 ≤ M) {E : ℝ}
    (hE_nonneg : 0 ≤ E) (hE_le : E ≤ 1 / (12 * Real.pi * (W : ℝ) * Real.sqrt M)) :
    let θ₀ : ℝ := 1 / (2 * (W : ℝ) * Real.sqrt M)
    θ₀ < Real.pi ∧
      1 / (12 * Real.pi * (W : ℝ) * Real.sqrt M) ≤
        (1 / (2 * Real.pi)) * ((2 * θ₀) / 3 - 2 * (Real.pi - θ₀) * E) := by
  intro θ₀
  have hW1 : (1 : ℝ) ≤ W := Nat.one_le_cast.mpr hW
  have hM1 : (1 : ℝ) ≤ Real.sqrt M := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ M))
  have hθ₀_lt : θ₀ < Real.pi := by
    have : θ₀ ≤ 1 / 2 := (one_div_le_one_div (by positivity) two_pos).mpr (by nlinarith)
    linarith [Real.two_le_pi]
  have hrewrite : (1 / (2 * Real.pi)) * ((2 * θ₀) / 3 - 2 * (Real.pi - θ₀) * E) =
      1 / (12 * Real.pi * (W : ℝ) * Real.sqrt M) +
        (1 / (12 * Real.pi * (W : ℝ) * Real.sqrt M) - E) + θ₀ * E / Real.pi := by
    dsimp only [θ₀]
    field_simp
    ring
  exact ⟨hθ₀_lt, by linarith [show (0 : ℝ) ≤ θ₀ * E / Real.pi by positivity]⟩

/-- **Fourier `2`-adic collision lower bound**: for `W ≥ 1` and `m₂ ∈ {2M, 2M + 1}`, heavy
`2`-adic separation/matching at density `δ = 1 / (8 * (2 * W + 1))` yields
`Pr[Z = 0] ≥ 1 / (12 * π * W * √M)`. -/
theorem twoAdicCollisionProb_ge {W m₂ : ℕ} (hW : 1 ≤ W) {μ₁ μ₂ : ℤ → ℝ}
    (hμ₁_nn : ∀ a, 0 ≤ μ₁ a) (hμ₂_nn : ∀ b, 0 ≤ μ₂ b)
    (hμ₁_sum : ∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a = 1)
    (hμ₂_sum : ∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b = 1)
    (h2adic : ∃ a₁ ∈ Icc (-(W : ℤ)) W, ∃ a₂ ∈ Icc (-(W : ℤ)) W, a₁ ≠ 0 ∧ a₂ ≠ 0 ∧
      twoAdicDelta W ≤ μ₁ a₁ ∧ twoAdicDelta W ≤ μ₂ a₂ ∧
      ((m₂ = 2 * twoAdicM W ∧ a₂.natAbs.factorization 2 < a₁.natAbs.factorization 2) ∨
       (m₂ = 2 * twoAdicM W + 1 ∧ a₁.natAbs.factorization 2 = a₂.natAbs.factorization 2))) :
    1 / (12 * Real.pi * (W : ℝ) * Real.sqrt (twoAdicM W)) ≤
      twoAdicCollisionProb μ₁ μ₂ W (2 * twoAdicM W + 1) m₂ := by
  let M := twoAdicM W
  let ε₀ := twoAdicDelta W / (4 * (W : ℝ) ^ 2)
  let θ₀ : ℝ := 1 / (2 * (W : ℝ) * Real.sqrt M)
  let E : ℝ := Real.exp (-2 * (M : ℝ) * ε₀)
  let I (θ : ℝ) : ℝ := (∑ a ∈ Icc (-(W : ℤ)) W, μ₁ a * Real.cos (θ * (a : ℝ))) ^ (2 * M + 1) *
    (∑ b ∈ Icc (-(W : ℤ)) W, μ₂ b * Real.cos (θ * (b : ℝ))) ^ m₂
  have hM2400 := (twoAdicM_size_bounds hW).1
  obtain ⟨a₁, ha₁_mem, a₂, ha₂_mem, ha₁_ne, ha₂_ne, ha₁_ge, ha₂_ge, hcond⟩ := h2adic
  obtain ⟨hθ₀_lt, hlow⟩ := step_combine_lower hW hM2400 (Real.exp_pos _).le (twoAdicM_tail_lt hW).le
  have hf_le {μ : ℤ → ℝ} (hnn : ∀ c, 0 ≤ μ c) (hs : ∑ c ∈ Icc (-(W : ℤ)) W, μ c = 1) (θ : ℝ) :
      |∑ c ∈ Icc (-(W : ℤ)) W, μ c * Real.cos (θ * (c : ℝ))| ≤ 1 :=
    (abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun c _ => by
      rw [abs_mul, abs_of_nonneg (hnn c)]
      exact mul_le_of_le_one_right (hnn c) (Real.abs_cos_le_one _)).trans_eq hs
  have ⟨hm₂_ge, hm₂_le⟩ : 2 * M ≤ m₂ ∧ m₂ ≤ 2 * M + 1 := by
    rcases hcond with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
  have hε₀_le : ε₀ ≤ 1 := by
    have hW1 : (1 : ℝ) ≤ W := Nat.one_le_cast.mpr hW
    have hδ1 : twoAdicDelta W ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)
  have hg_le (θ : ℝ) : (if |θ| < θ₀ then (1 / 3 : ℝ) else -E) ≤ I θ := by
    split_ifs with h
    · exact central_pos_ge hW (by omega) hm₂_le hμ₁_nn hμ₂_nn hμ₁_sum hμ₂_sum h.le
    · by_cases hn : I θ < 0
      · exact neg_tail_ge_of_min_lt (hf_le hμ₁_nn hμ₁_sum θ) (hf_le hμ₂_nn hμ₂_sum θ) hm₂_ge hε₀_le
          (min_lt_of_twoAdic hW hμ₁_nn hμ₂_nn hμ₁_sum hμ₂_sum ha₁_mem ha₂_mem ha₁_ne ha₂_ne
            ha₁_ge ha₂_ge hcond θ hn)
      · exact (neg_nonpos.mpr (Real.exp_pos _).le).trans (not_lt.mp hn)
  obtain ⟨hint_g, heval_g⟩ := step_integral_eval (by positivity) hθ₀_lt (E := E)
  have hmono := intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) hint_g
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ => hg_le θ
  rw [heval_g] at hmono
  rw [twoAdicCollisionProb_eq_integral]
  exact hlow.trans (mul_le_mul_of_nonneg_left hmono (by positivity))

end MainLowerBound

end Cslib.Combinatorics
