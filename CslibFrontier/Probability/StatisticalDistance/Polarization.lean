/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log
public import CslibFrontier.Probability.StatisticalDistance.DirectProduct
public import CslibFrontier.Probability.StatisticalDistance.XOR
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polarization of statistical distance

The Polarization Lemma of Sahai and Vadhan [SahaiVadhan2003, Lemma 3.3 and the remark after its
proof] turns a pair of distributions whose statistical distance is either at least `α` or at most
`β`, with `β < α²`, into a pair whose distance is either at least `1 - 2⁻ᵏ` or at most `2⁻ᵏ`. It
alternates the XOR construction (`Cslib.Probability.PMF.xorMix`), which pushes small distances to
`0`, with independent repetition (`Cslib.Probability.PMF.iid`), which pushes large distances to `1`:

`polarize p₀ p₁ λ ℓ k c = xorMix (iid (xorMix p₀ p₁ λ false) ℓ) (iid (xorMix p₀ p₁ λ true) ℓ) k c`.

For `δ = dist p₀ p₁` the distance of the polarized pair is at most `(ℓ δ^λ)^k`
(`dist_polarize_le`) and, for `λ, k ≥ 1`, at least `1 - 2 k exp (-ℓ δ^(2λ) / 2)`
(`one_sub_two_mul_mul_exp_le_dist_polarize`). With `λ = m (⌊log₂ k⌋ + 1)` and
`ℓ = 2 ^ (b (⌊log₂ k⌋ + 1))` for constants `m, b` depending only on `α` and `β`, both parameters
are polynomial in `k` and the two bounds give the error `2⁻ᵏ` on each side
(`exists_polarization`). Clients obtain the constants with
`obtain ⟨m, b, hm, hlam, hell, h⟩ := exists_polarization hβ hβα hα hα1`.

This file works with explicit distributions on finite types. The efficient version on pairs of
circuits, where the polarized pair is computed from the input pair in polynomial time, is in
`CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.PolyTime`. The source states
Lemma 3.3 for the thresholds `2/3` and `1/3`, and extends it to thresholds `α² > β` in the remark
after its proof. Its proof applies the XOR construction (Lemma 3.5), independent repetition
(Lemma 3.4) and the XOR construction again, as `polarize` does, with different parameters.

## Main definitions

* `Cslib.Probability.PMF.polarize`: the polarization construction.

## Main results

* `Cslib.Probability.PMF.dist_polarize_le`: the upper bound `(ℓ δ^λ)^k`.
* `Cslib.Probability.PMF.one_sub_two_mul_mul_exp_le_dist_polarize`: the lower bound
  `1 - 2 k exp (-ℓ δ^(2λ) / 2)`.
* `Cslib.Probability.PMF.exists_polarization`: the Polarization Lemma with polynomially bounded
  parameters, for constant thresholds `0 ≤ β < α² ≤ 1`.

## References

* [A. Sahai, S. Vadhan, *A complete problem for statistical zero knowledge*][SahaiVadhan2003]
-/

@[expose] public section

namespace Cslib.Probability.PMF

universe u

/-- The polarization construction [SahaiVadhan2003, proof of Lemma 3.3]: the XOR construction on `k`
coordinates applied to `ℓ` independent copies of the XOR construction on `λ` coordinates. -/
noncomputable def polarize {Ω : Type*} [Fintype Ω] (p₀ p₁ : PMF Ω) (lam ell k : ℕ) (c : Bool) :
    PMF (Fin k → Fin ell → Fin lam → Ω) :=
  xorMix (iid (xorMix p₀ p₁ lam false) ell) (iid (xorMix p₀ p₁ lam true) ell) k c

/-- **Polarization, upper bound**: the polarized pair is at distance at most `(ℓ δ^λ)^k`, where
`δ = dist p₀ p₁`. -/
theorem dist_polarize_le {Ω : Type*} [Fintype Ω] (p₀ p₁ : PMF Ω) (lam ell k : ℕ) :
    dist (polarize p₀ p₁ lam ell k false) (polarize p₀ p₁ lam ell k true) ≤
      (ell * dist p₀ p₁ ^ lam) ^ k := by
  refine (dist_xorMix_le _ _ k).trans (pow_le_pow_left₀ dist_nonneg ?_ k)
  exact (dist_iid_le _ _ ell).trans
    (mul_le_mul_of_nonneg_left (dist_xorMix_le p₀ p₁ lam) (Nat.cast_nonneg ell))

/-- **Polarization, lower bound**: for `λ, k ≥ 1` the polarized pair is at distance at least
`1 - 2 k exp (-ℓ δ^(2λ) / 2)`, where `δ = dist p₀ p₁`. -/
theorem one_sub_two_mul_mul_exp_le_dist_polarize {Ω : Type*} [Fintype Ω] (p₀ p₁ : PMF Ω) {lam : ℕ}
    (hlam : lam ≠ 0) (ell : ℕ) {k : ℕ} (hk : k ≠ 0) :
    1 - 2 * k * Real.exp (-(ell * dist p₀ p₁ ^ (2 * lam)) / 2) ≤
      dist (polarize p₀ p₁ lam ell k false) (polarize p₀ p₁ lam ell k true) := by
  have h := one_sub_two_mul_exp_le_dist_iid (xorMix p₀ p₁ lam false) (xorMix p₀ p₁ lam true) ell
  rw [dist_xorMix p₀ p₁ hlam, ← pow_mul, mul_comm lam 2] at h
  rw [polarize, polarize, dist_xorMix _ _ hk]
  set e := Real.exp (-(ell * dist p₀ p₁ ^ (2 * lam)) / 2)
  rcases le_or_gt (2 * e) 1 with he | he
  · calc 1 - 2 * k * e = 1 + k * -(2 * e) := by ring
      _ ≤ (1 + -(2 * e)) ^ k := one_add_mul_le_pow (by linarith) k
      _ ≤ _ := pow_le_pow_left₀ (by linarith) (by linarith) k
  · exact (show 1 - 2 * k * e ≤ 0 by cast_nlinarith [Nat.one_le_iff_ne_zero.2 hk]).trans
      (pow_nonneg dist_nonneg k)

/-- `2 k (1 / 2) ^ (2 k + 2) ≤ (1 / 2) ^ k`. -/
private theorem two_mul_half_pow_le (k : ℕ) :
    2 * k * (1 / 2 : ℝ) ^ (2 * k + 2) ≤ (1 / 2) ^ k := by
  have hk : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
  rw [show 2 * k + 2 = k + k + 2 by omega, pow_add, pow_add]
  have hkx : (k : ℝ) * (1 / 2 : ℝ) ^ k ≤ 1 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).2 hk
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]

/-- **Polarization Lemma** [SahaiVadhan2003, Lemma 3.3 and the remark after its proof], for constant
thresholds `0 ≤ β < α² ≤ 1`: there are constants `m ≥ 1` and `b` such that, with
`λ = m (⌊log₂ k⌋ + 1)` and `ℓ = 2 ^ (b (⌊log₂ k⌋ + 1))`, both polynomially bounded in `k`, every
pair at distance at least `α` polarizes to distance at least `1 - 2⁻ᵏ` and every pair at distance at
most `β` polarizes to distance at most `2⁻ᵏ`. -/
theorem exists_polarization {α β : ℝ} (hβ : 0 ≤ β) (hβα : β < α ^ 2) (hα : 0 ≤ α)
    (hα1 : α ≤ 1) :
    ∃ m b : ℕ, m ≠ 0 ∧
      PolynomiallyBounded (fun k => m * (Nat.log 2 k + 1)) ∧
      PolynomiallyBounded (fun k => 2 ^ (b * (Nat.log 2 k + 1))) ∧
      ∀ {Ω : Type u} [Fintype Ω] (p₀ p₁ : PMF Ω) (k : ℕ),
        (α ≤ dist p₀ p₁ →
          1 - (1 / 2) ^ k ≤ dist (polarize p₀ p₁ (m * (Nat.log 2 k + 1))
            (2 ^ (b * (Nat.log 2 k + 1))) k false) (polarize p₀ p₁ (m * (Nat.log 2 k + 1))
            (2 ^ (b * (Nat.log 2 k + 1))) k true)) ∧
        (dist p₀ p₁ ≤ β →
          dist (polarize p₀ p₁ (m * (Nat.log 2 k + 1)) (2 ^ (b * (Nat.log 2 k + 1))) k false)
            (polarize p₀ p₁ (m * (Nat.log 2 k + 1)) (2 ^ (b * (Nat.log 2 k + 1))) k true) ≤
            (1 / 2) ^ k) := by
  have hα0 : 0 < α := hα.lt_of_ne (by rintro rfl; norm_num at hβα; linarith)
  have hr1 : β / α ^ 2 < 1 := (div_lt_one (by positivity)).2 hβα
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 64 by norm_num) hr1
  let m := n + 1
  set A : ℝ := α ^ (2 * m)
  have hA0 : 0 < A := by positivity
  have hβm : β ^ m < A / 64 := by
    have hrm : (β / α ^ 2) ^ m < 1 / 64 :=
      (pow_le_pow_of_le_one (by positivity) hr1.le (Nat.le_succ n)).trans_lt hn
    rw [div_pow, ← pow_mul, div_lt_iff₀ hA0] at hrm
    linarith
  let b := Nat.clog 2 ⌈8 / A⌉₊
  have hfar : 8 ≤ (2 : ℝ) ^ b * A := (div_le_iff₀ hA0).1 <|
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two _)
  have hnear : (2 : ℝ) ^ b * β ^ m ≤ 1 / 2 := by
    have h₁ : (2 : ℝ) ^ b ≤ 2 * ⌈8 / A⌉₊ := by
      exact_mod_cast Nat.pow_clog_le_mul one_lt_two (Nat.ceil_pos.2 (by positivity)).ne'
    have h₂ := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 / A by positivity)
    have h₃ : 1 ≤ 1 / A := (le_div_iff₀ hA0).2 (by nlinarith [pow_le_one₀ hα hα1 (n := 2 * m)])
    have hb_lt : (2 : ℝ) ^ b < 18 / A := by
      linarith [show (18 : ℝ) / A = 2 * (8 / A + 1 / A) by ring]
    have := mul_le_mul hb_lt.le hβm.le (pow_nonneg hβ m) (by positivity)
    rw [show 18 / A * (A / 64) = 18 / 64 by field_simp] at this
    linarith
  refine ⟨m, b, Nat.succ_ne_zero n,
    by simpa only [Nat.log2_eq_log_two] using polynomiallyBounded_mul_log2_add_one m,
    polynomiallyBounded_two_pow_mul_log b, fun p₀ p₁ k => ?_⟩
  have hkj : (k + 1 : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 k + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two k
  generalize hj : Nat.log 2 k + 1 = j at hkj ⊢
  have hj0 : j ≠ 0 := by omega
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [pow_zero, sub_self]
    exact ⟨fun _ => dist_nonneg, fun _ => dist_le_one _ _⟩
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hk)
  constructor
  · intro hd
    refine (sub_le_sub_left ?_ 1).trans
      (one_sub_two_mul_mul_exp_le_dist_polarize p₀ p₁ (Nat.mul_ne_zero (Nat.succ_ne_zero n) hj0) _
        hk)
    have hX : (k + 1 : ℝ) ^ 3 ≤ ((2 ^ (b * j) : ℕ) : ℝ) * dist p₀ p₁ ^ (2 * (m * j)) := by
      calc (k + 1 : ℝ) ^ 3 ≤ ((2 : ℝ) ^ j) ^ 3 := pow_le_pow_left₀ (by positivity) hkj 3
        _ = 8 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (2 ^ b * A) ^ j := pow_le_pow_left₀ (by norm_num) hfar j
        _ = ((2 ^ (b * j) : ℕ) : ℝ) * A ^ j := by push_cast; rw [mul_pow, ← pow_mul]
        _ ≤ _ := by
          rw [← pow_mul, show 2 * m * j = 2 * (m * j) by ring]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα hd _) (by positivity)
    have hcube : 2 * (k + 1 : ℝ) ≤ (k + 1) ^ 3 / 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hk1) (show (0 : ℝ) ≤ (k + 1) * (k + 3) by positivity)]
    refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans (two_mul_half_pow_le k)
    calc Real.exp (-(((2 ^ (b * j) : ℕ) : ℝ) * dist p₀ p₁ ^ (2 * (m * j))) / 2)
        ≤ Real.exp (((2 * k + 2 : ℕ) : ℝ) * (-1)) := Real.exp_le_exp.2 (by cast_linarith)
      _ = Real.exp (-1) ^ (2 * k + 2) := Real.exp_natCast_mul _ _
      _ ≤ (1 / 2) ^ (2 * k + 2) :=
        pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_half.le _
  · intro hd
    refine (dist_polarize_le p₀ p₁ _ _ k).trans (pow_le_pow_left₀ (by positivity) ?_ k)
    calc ((2 ^ (b * j) : ℕ) : ℝ) * dist p₀ p₁ ^ (m * j)
        ≤ (2 ^ b * β ^ m) ^ j := by
          push_cast; rw [mul_pow, ← pow_mul, ← pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg hd _) (by positivity)
      _ ≤ 1 / 2 := (pow_le_pow_left₀ (by positivity) hnear j).trans
          (pow_le_of_le_one (by norm_num) (by norm_num) hj0)

end Cslib.Probability.PMF
