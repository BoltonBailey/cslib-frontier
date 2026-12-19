/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.Analytic.SaddlePoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm

import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Applications of Hayman Admissibility: Inverse Factorials and Involutions

This module applies the saddle-point framework of
`CslibFrontier.Foundations.Combinatorics.Analytic.SaddlePoint` to two classical entire generating
functions from `[FlajoletSedgewick2009, Chapter VIII]`:

* **Exponential generating function `e^z` and Stirling's formula** (`[FlajoletSedgewick2009,
  Section VIII.3, Example VIII.3 (pp. 555–557) & Proposition VIII.1 leading term (p. 557);
  Figure VIII.6 (p. 559); Section VIII.5.1 (p. 565)]`):
  `Cslib.Combinatorics.Analytic.haymanAdmissible_exp` proves `HaymanAdmissible Complex.exp ⊤`, and
  `Cslib.Combinatorics.Analytic.inv_factorial_isEquivalent` deduces
  `(1 / n! : ℝ) ~ e ^ n / (n ^ n * √(2 * π * n))` directly from `hayman_isEquivalent`.
* **Involutions `exp (z + z ^ 2 / 2)`** (`[FlajoletSedgewick2009, Section II.4.1 Example II.13
  Eq. (40) (p. 122); Section VIII.4 Figure VIII.6 (p. 559), Example VIII.5 & Proposition VIII.2
  Eq. (38) leading term (pp. 558–560); Section VIII.5.1 (p. 565)]`):
  `Cslib.Combinatorics.Analytic.involutionCount` counts involutions `{σ : Equiv.Perm (Fin n) //
  σ * σ = 1}`, `Cslib.Combinatorics.Analytic.hasFPowerSeriesOnBall_involutionEGF` proves its EGF
  is `exp (z + z ^ 2 / 2)`, `Cslib.Combinatorics.Analytic.haymanAdmissible_involutionEGF` proves
  `HaymanAdmissible involutionEGF ⊤`,
  `Cslib.Combinatorics.Analytic.involution_div_factorial_isEquivalent` derives the leading-term
  asymptotic of Proposition VIII.2 Eq. (38)
  (`I_n / n! ~ (e^{-1/4} / (2 √(π n))) n^{-n/2} e^{n/2 + √n}`), and
  `Cslib.Combinatorics.Analytic.involutionCount_isEquivalent` combines it with
  `inv_factorial_isEquivalent` (`Proposition VIII.1` leading term, p. 557) to deduce the classical
  Chowla–Herstein–Moore count asymptotic `I_n ~ (e^{-1/4} / √2) n^{n/2} e^{-n/2 + √n}`.

## Main definitions

* `Cslib.Combinatorics.Analytic.involutionEGF`: the exponential generating function
  `z ↦ Complex.exp (z + z ^ 2 / 2)` of involutions.
* `Cslib.Combinatorics.Analytic.involutionCount`: the number of involutions in
  `Equiv.Perm (Fin n)`.

## Main results

* `Cslib.Combinatorics.Analytic.haymanA_exp`, `Cslib.Combinatorics.Analytic.haymanB_exp`:
  exact Hayman auxiliary functions `a(r) = b(r) = r` for `Complex.exp`.
* `Cslib.Combinatorics.Analytic.haymanAdmissible_exp`: `Complex.exp` is Hayman admissible on
  `Metric.eball 0 ⊤`.
* `Cslib.Combinatorics.Analytic.inv_factorial_isEquivalent`: Stirling's inverse factorial
  asymptotic `(1 / n! : ℝ) ~ e ^ n / (n ^ n * √(2 * π * n))` via Hayman's theorem.
* `Cslib.Combinatorics.Analytic.involutionCount_zero`,
  `Cslib.Combinatorics.Analytic.involutionCount_one`,
  `Cslib.Combinatorics.Analytic.involutionCount_add_two`: initial values and recurrence
  `I_{n+2} = I_{n+1} + (n + 1) * I_n`.
* `Cslib.Combinatorics.Analytic.hasFPowerSeriesOnBall_involutionEGF`: exact Taylor series
  `exp (z + z ^ 2 / 2) = ∑ (I_n / n!) z^n` on `Metric.eball 0 ⊤`.
* `Cslib.Combinatorics.Analytic.haymanA_involutionEGF`,
  `Cslib.Combinatorics.Analytic.haymanB_involutionEGF`: exact Hayman auxiliary functions
  `a(r) = r + r ^ 2` and `b(r) = r + 2 * r ^ 2` for `involutionEGF`.
* `Cslib.Combinatorics.Analytic.haymanAdmissible_involutionEGF`: `involutionEGF` is Hayman
  admissible on `Metric.eball 0 ⊤`.
* `Cslib.Combinatorics.Analytic.involution_div_factorial_isEquivalent`: leading-term involution
  EGF coefficient asymptotic (`Proposition VIII.2`).
* `Cslib.Combinatorics.Analytic.involutionCount_isEquivalent`: Chowla–Herstein–Moore asymptotic
  for `involutionCount n`.

## References

* `[FlajoletSedgewick2009]`: Section II.4.1, Example II.13 (p. 122); Section VIII.3,
  Example VIII.3 (pp. 555–557) & Proposition VIII.1 (p. 557); Section VIII.4, Example VIII.5 &
  Proposition VIII.2 Eq. (38) (pp. 558–560), Figure VIII.6 (p. 559); Section VIII.5.1 (p. 565).
-/

public section

open Complex Metric Set Filter Asymptotics
open scoped Topology NNReal ENNReal Real

namespace Cslib.Combinatorics.Analytic

section SharedHelpers

private lemma one_sub_cos_ge_sq {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    2 / Real.pi ^ 2 * θ ^ 2 ≤ 1 - Real.cos θ := by
  have h1 : 2 / Real.pi * (|θ| / 2) ≤ Real.sin (|θ| / 2) :=
    Real.mul_le_sin (by positivity) (by linarith)
  have h2 : 1 - Real.cos θ = 2 * Real.sin (|θ| / 2) ^ 2 := by
    rw [← Real.cos_abs θ, Real.sin_sq_eq_half_sub, show 2 * (|θ| / 2) = |θ| by ring]
    ring
  rw [h2]
  have h3 : (2 / Real.pi * (|θ| / 2)) ^ 2 ≤ Real.sin (|θ| / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have h4 : 2 * (2 / Real.pi * (|θ| / 2)) ^ 2 = 2 / Real.pi ^ 2 * θ ^ 2 := by
    rw [mul_pow, div_pow, div_pow, sq_abs]
    ring
  linarith

private lemma rpow_neg_double_le_sq {r θ α : ℝ} (hr : 0 < r) (hθ : r ^ (-α) ≤ |θ|) :
    r ^ (-(2 * α)) ≤ θ ^ 2 := by
  calc r ^ (-(2 * α)) = (r ^ (-α)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
        congr 1
        ring
    _ ≤ |θ| ^ 2 := by gcongr
    _ = θ ^ 2 := sq_abs θ

private lemma rpow_mul_abs_cube_le {r θ k α : ℝ} (hr : 0 < r) (hθ : |θ| ≤ r ^ (-α)) :
    r ^ k * |θ| ^ 3 ≤ r ^ (k - 3 * α) := by
  calc r ^ k * |θ| ^ 3 ≤ r ^ k * (r ^ (-α)) ^ 3 := by gcongr
    _ = r ^ k * r ^ (-(3 * α)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
        congr 2
        ring
    _ = r ^ (k - 3 * α) := by
        rw [← Real.rpow_add hr, sub_eq_add_neg]

private lemma norm_mul_cexp_mul_I_sub_quad_le {c θ : ℝ} (hc : 0 ≤ c) (hθ : |θ| ≤ 1) :
    ‖(c : ℂ) * (Complex.exp ((θ : ℂ) * I) - (1 + (θ : ℂ) * I - (θ : ℂ) ^ 2 / 2))‖ ≤
      c * Real.exp 1 * |θ| ^ 3 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((θ : ℂ) * I) 3
  have hsum : ∑ m ∈ Finset.range 3, ((θ : ℂ) * I) ^ m / (m.factorial : ℂ) =
      1 + (θ : ℂ) * I - (θ : ℂ) ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
      pow_zero, pow_one, div_one]
    rw [mul_pow, Complex.I_sq]
    ring
  have hnorm : ‖(θ : ℂ) * I‖ = |θ| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hsum, hnorm] at h
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]
  calc c * ‖Complex.exp ((θ : ℂ) * I) - (1 + (θ : ℂ) * I - (θ : ℂ) ^ 2 / 2)‖
      ≤ c * (|θ| ^ 3 * Real.exp |θ|) := mul_le_mul_of_nonneg_left h hc
    _ ≤ c * (|θ| ^ 3 * Real.exp 1) := by gcongr
    _ = c * Real.exp 1 * |θ| ^ 3 := by ring

private lemma isEquivalent_of_ofReal {u v : ℕ → ℝ}
    (h : (fun n => (u n : ℂ)) ~[atTop] (fun n => (v n : ℂ))) :
    u ~[atTop] v := by
  rw [IsEquivalent, isLittleO_iff] at h ⊢
  intro c hc
  filter_upwards [h hc] with n hn
  simp only [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real] at hn ⊢
  exact hn

private lemma tendsto_rpow_mul_exp_neg_rpow {p q c : ℝ} (hq : 0 < q) (hc : 0 < c) :
    Tendsto (fun r : ℝ => r ^ p * Real.exp (-c * r ^ q)) atTop (𝓝 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p / q) c hc).comp
    (tendsto_rpow_atTop hq)
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  dsimp only [Function.comp_apply]
  rw [← Real.rpow_mul hr.le, mul_div_cancel₀ p hq.ne']

private lemma norm_exp_sub_exp_model_le {z : ℂ} {a b c ε : ℝ}
    (hδ : ‖z - ((a : ℂ) + ((b : ℂ) * I - (c : ℂ)))‖ ≤ min 1 (ε / 2)) :
    ‖Complex.exp z - Complex.exp (a : ℂ) * Complex.exp ((b : ℂ) * I - (c : ℂ))‖ ≤
      ε * (Real.exp a * Real.exp (-c)) := by
  set w : ℂ := (a : ℂ) + ((b : ℂ) * I - (c : ℂ))
  have hfac : Complex.exp z - Complex.exp w = Complex.exp w * (Complex.exp (z - w) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
  have h3 : ‖Complex.exp (z - w) - 1‖ ≤ ε := by
    linarith [Complex.norm_exp_sub_one_le (hδ.trans (min_le_left _ _)), hδ.trans (min_le_right _ _)]
  have hw_re : w.re = a + -c := by
    simp only [w, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [← Complex.exp_add, show (a : ℂ) + ((b : ℂ) * I - (c : ℂ)) = w from rfl, hfac, norm_mul,
    Complex.norm_exp, hw_re, Real.exp_add]
  exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (mul_comm _ _)

private lemma hayman_locality_of_exp_err {g : ℂ → ℂ} {g_re θ₀ : ℝ → ℝ} {C α R₁ : ℝ}
    (hC : 0 < C) (hα : 0 < α)
    (hfr : ∀ r, R₁ < r → (Complex.exp (g (r : ℂ))).re = Real.exp (g_re r) ∧
      Complex.exp (g (r : ℂ)) = Complex.exp (g_re r : ℂ))
    (herr : ∀ r, R₁ < r → ∀ θ, |θ| ≤ θ₀ r →
      ‖g ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) - ((g_re r : ℂ) +
        (((θ * haymanA (fun z => Complex.exp (g z)) r : ℝ) : ℂ) * I -
          ((θ ^ 2 * haymanB (fun z => Complex.exp (g z)) r / 2 : ℝ) : ℂ)))‖ ≤ C * r ^ (-α)) :
    ∀ ε > 0, ∀ᶠ r in tendstoRadiusFilter ⊤, ∀ θ : ℝ, |θ| ≤ θ₀ r →
      ‖Complex.exp (g ((r : ℂ) * Complex.exp ((θ : ℂ) * I))) -
        Complex.exp (g (r : ℂ)) *
          Complex.exp (((θ * haymanA (fun z => Complex.exp (g z)) r : ℝ) : ℂ) * I -
            ((θ ^ 2 * haymanB (fun z => Complex.exp (g z)) r / 2 : ℝ) : ℂ))‖ ≤
      ε * ((Complex.exp (g (r : ℂ))).re *
        Real.exp (-(θ ^ 2 * haymanB (fun z => Complex.exp (g z)) r / 2))) := by
  intro ε hε
  simp only [tendstoRadiusFilter_top]
  have hlim : Tendsto (fun r : ℝ => C * r ^ (-α)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hα).const_mul C
  have hev := (Metric.tendsto_atTop.mp hlim) (min 1 (ε / 2)) (by positivity)
  filter_upwards [eventually_gt_atTop (max R₁ 0), eventually_ge_atTop hev.choose] with r hr hge
  intro θ hθ
  have hr1 : R₁ < r := (le_max_left R₁ 0).trans_lt hr
  have hr0 : 0 < r := (le_max_right R₁ 0).trans_lt hr
  have hd := hev.choose_spec r hge
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hd
  rw [(hfr r hr1).1, (hfr r hr1).2]
  exact norm_exp_sub_exp_model_le ((herr r hr1 θ hθ).trans hd.le)

private lemma hayman_decay_of_exp_re {g : ℂ → ℂ} {g_re θ₀ : ℝ → ℝ} {M p q c R₁ : ℝ}
    (hM : 0 < M) (hq : 0 < q) (hc : 0 < c)
    (hfr : ∀ r, R₁ < r → (Complex.exp (g (r : ℂ))).re = Real.exp (g_re r))
    (hb_pos : ∀ r, R₁ < r → 0 < haymanB (fun z => Complex.exp (g z)) r)
    (hsqb : ∀ r, R₁ < r → Real.sqrt (haymanB (fun z => Complex.exp (g z)) r) ≤ M * r ^ p)
    (hre : ∀ r, R₁ < r → ∀ θ, θ₀ r ≤ |θ| → |θ| ≤ Real.pi →
      (g ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re ≤ g_re r - c * r ^ q) :
    ∀ ε > 0, ∀ᶠ r in tendstoRadiusFilter ⊤, ∀ θ : ℝ, θ₀ r ≤ |θ| → |θ| ≤ Real.pi →
      ‖Complex.exp (g ((r : ℂ) * Complex.exp ((θ : ℂ) * I)))‖ ≤
        ε * ((Complex.exp (g (r : ℂ))).re /
          Real.sqrt (haymanB (fun z => Complex.exp (g z)) r)) := by
  intro ε hε
  simp only [tendstoRadiusFilter_top]
  have hlim : Tendsto (fun r : ℝ => M * (r ^ p * Real.exp (-c * r ^ q))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_mul_exp_neg_rpow (p := p) hq hc).const_mul M
  have hev := (Metric.tendsto_atTop.mp hlim) ε hε
  filter_upwards [eventually_gt_atTop (max R₁ 0), eventually_ge_atTop hev.choose] with r hr hge
  intro θ hθ_low hθ_hi
  have hr1 : R₁ < r := (le_max_left R₁ 0).trans_lt hr
  have hr0 : 0 < r := (le_max_right R₁ 0).trans_lt hr
  have hd := hev.choose_spec r hge
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hd
  rw [Complex.norm_exp, hfr r hr1, mul_div_assoc', le_div_iff₀ (Real.sqrt_pos.mpr (hb_pos r hr1))]
  calc Real.exp (g ((r : ℂ) * Complex.exp ((θ : ℂ) * I))).re *
          Real.sqrt (haymanB (fun z => Complex.exp (g z)) r)
      ≤ Real.exp (g_re r - c * r ^ q) * (M * r ^ p) := by
        gcongr
        · exact hre r hr1 θ hθ_low hθ_hi
        · exact hsqb r hr1
    _ = Real.exp (g_re r) * (M * (r ^ p * Real.exp (-c * r ^ q))) := by
        rw [sub_eq_add_neg, Real.exp_add, neg_mul]
        ring
    _ ≤ Real.exp (g_re r) * ε := by gcongr
    _ = ε * Real.exp (g_re r) := mul_comm _ _

end SharedHelpers

section ExpStirling

/-- First Hayman auxiliary function of `Complex.exp`: `haymanA Complex.exp r = r`. -/
@[simp, scoped grind =]
theorem haymanA_exp (r : ℝ) : haymanA Complex.exp r = r := by
  have hfun : (fun x : ℝ => (Complex.exp (x : ℂ)).re) = Real.exp := by
    ext x
    exact Complex.exp_ofReal_re x
  rw [haymanA, hfun, Complex.exp_ofReal_re, Real.deriv_exp,
    mul_div_cancel_right₀ r (Real.exp_pos r).ne']

/-- Second Hayman auxiliary function of `Complex.exp`: `haymanB Complex.exp r = r`. -/
@[simp, scoped grind =]
theorem haymanB_exp (r : ℝ) : haymanB Complex.exp r = r := by
  have hfun : haymanA Complex.exp = id := funext haymanA_exp
  rw [haymanB, hfun, deriv_id, mul_one]

/-- **Hayman admissibility of `Complex.exp`** (`[FlajoletSedgewick2009, Section VIII.3
Example VIII.3, pp. 555–557; Section VIII.5.1, p. 565]`): `Complex.exp` is Hayman admissible on
`Metric.eball 0 ⊤` with cutoff angle `θ₀(r) = r ^ (-2 / 5)`. -/
theorem haymanAdmissible_exp : HaymanAdmissible Complex.exp ⊤ := by
  refine ⟨1, fun r => r ^ (-(2 : ℝ) / 5), zero_le_one, ENNReal.ofReal_lt_top,
    Complex.differentiable_exp.differentiableOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r _ _
    rw [Complex.exp_ofReal_re, Complex.exp_ofReal_im]
    exact ⟨Real.exp_pos r, rfl⟩
  · intro r hr _
    refine ⟨Real.rpow_pos_of_pos (zero_lt_one.trans hr) _, ?_⟩
    have h1 : r ^ (-(2 : ℝ) / 5) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hr (by norm_num)
    linarith [Real.two_le_pi]
  · simpa only [tendstoRadiusFilter_top] using tendsto_id.congr fun r => (haymanA_exp r).symm
  · simpa only [tendstoRadiusFilter_top] using tendsto_id.congr fun r => (haymanB_exp r).symm
  · refine hayman_locality_of_exp_err (g := id) (g_re := id) (C := Real.exp 1) (α := 1 / 5)
      (R₁ := 1) (Real.exp_pos 1) (by norm_num)
      (fun r _ => ⟨Complex.exp_ofReal_re r, rfl⟩) fun r hr θ hθ => ?_
    have hθ1 : |θ| ≤ 1 := hθ.trans (Real.rpow_lt_one_of_one_lt_of_neg hr (by norm_num)).le
    have hdiff : (r : ℂ) * Complex.exp ((θ : ℂ) * I) -
        ((r : ℂ) + (((θ * r : ℝ) : ℂ) * I - ((θ ^ 2 * r / 2 : ℝ) : ℂ))) =
        (r : ℂ) * (Complex.exp ((θ : ℂ) * I) - (1 + (θ : ℂ) * I - (θ : ℂ) ^ 2 / 2)) := by
      push_cast
      ring
    have hpow : r * |θ| ^ 3 ≤ r ^ (-(1 / 5 : ℝ)) := by
      simpa only [Real.rpow_one, show (1 : ℝ) - 3 * (2 / 5) = -(1 / 5) by norm_num] using
        rpow_mul_abs_cube_le (k := 1) (α := 2 / 5) (by positivity)
          (by simpa only [neg_div] using hθ)
    simp only [id, haymanA_exp, haymanB_exp]
    rw [hdiff]
    calc _ ≤ r * Real.exp 1 * |θ| ^ 3 := norm_mul_cexp_mul_I_sub_quad_le (by positivity) hθ1
      _ = Real.exp 1 * (r * |θ| ^ 3) := by ring
      _ ≤ Real.exp 1 * r ^ (-(1 / 5 : ℝ)) := by gcongr
  · refine hayman_decay_of_exp_re (g := id) (g_re := id) (M := 1) (p := 1 / 2) (q := 1 / 5)
      (c := 2 / Real.pi ^ 2) (R₁ := 1) one_pos (by norm_num) (by positivity)
      (fun r _ => Complex.exp_ofReal_re r)
      (fun r hr => by change 0 < haymanB Complex.exp r; rw [haymanB_exp]; linarith)
      (fun r _ => by change Real.sqrt (haymanB Complex.exp r) ≤ _; rw [haymanB_exp, one_mul,
        Real.sqrt_eq_rpow])
      fun r hr θ hθ_low hθ_hi => ?_
    have hsq : r ^ (-(4 : ℝ) / 5) ≤ θ ^ 2 := by
      rw [show (-(4 : ℝ) / 5) = -(2 * ((2 : ℝ) / 5)) by norm_num]
      exact rpow_neg_double_le_sq (by positivity) (by simpa only [neg_div] using hθ_low)
    have hr15 : r * r ^ (-(4 : ℝ) / 5) = r ^ ((1 : ℝ) / 5) := by
      rw [← Real.rpow_one_add' (by positivity) (by norm_num)]
      norm_num
    have hcos : 2 / Real.pi ^ 2 * r ^ ((1 : ℝ) / 5) ≤ r * (1 - Real.cos θ) := by
      calc 2 / Real.pi ^ 2 * r ^ ((1 : ℝ) / 5)
          = r * (2 / Real.pi ^ 2 * r ^ (-(4 : ℝ) / 5)) := by
            linear_combination -(2 / Real.pi ^ 2) * hr15
        _ ≤ r * (2 / Real.pi ^ 2 * θ ^ 2) := by gcongr
        _ ≤ r * (1 - Real.cos θ) :=
            mul_le_mul_of_nonneg_left (one_sub_cos_ge_sq hθ_hi) (by positivity)
    simp only [id, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    linarith

/-- **Stirling's inverse factorial asymptotic via Hayman admissibility** (`[FlajoletSedgewick2009,
Section VIII.3, Example VIII.3 (pp. 555–557) & Proposition VIII.1 leading term (p. 557);
Figure VIII.6 (p. 559); Section VIII.5.1 (p. 565)]`):
`(1 / n! : ℝ) ~ e ^ n / (n ^ n * √(2 * π * n))` as `n → ∞`. -/
theorem inv_factorial_isEquivalent :
    (fun n : ℕ => (1 / (n.factorial : ℝ))) ~[atTop]
      fun n : ℕ => Real.exp n / ((n : ℝ) ^ n * Real.sqrt (2 * Real.pi * n)) := by
  have hp : HasFPowerSeriesAt Complex.exp (NormedSpace.expSeries ℂ ℂ) 0 := by
    simpa only [Complex.exp_eq_exp_ℂ] using
      NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℂ) (𝔸 := ℂ)
  have h := hayman_isEquivalent haymanAdmissible_exp hp
    (ζ := fun n : ℕ => (n : ℝ))
    (by simpa only [tendstoRadiusFilter_top] using tendsto_natCast_atTop_atTop)
    (Eventually.of_forall fun n => haymanA_exp (n : ℝ))
  refine isEquivalent_of_ofReal ?_
  refine (h.congr_left (Eventually.of_forall fun n => ?_)).congr_right
    (Eventually.of_forall fun n => ?_)
  · change (NormedSpace.expSeries ℂ ℂ n) (fun _ => 1) = _
    rw [NormedSpace.expSeries_apply_eq]
    simp
  · simp only [haymanB_exp, Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_natCast]

end ExpStirling

section Involutions

/-- Exponential generating function `I(z) = exp (z + z ^ 2 / 2)` of involutions
(`[FlajoletSedgewick2009, Section II.4.1 Example II.13, p. 122; Section VIII.4 Eq. (33),
p. 558]`). -/
@[expose]
noncomputable def involutionEGF (z : ℂ) : ℂ :=
  Complex.exp (z + z ^ 2 / 2)

/-- Number of involutions in the symmetric group `Equiv.Perm (Fin n)`:
permutations `σ` satisfying `σ * σ = 1`. -/
@[expose]
noncomputable def involutionCount (n : ℕ) : ℕ :=
  Fintype.card {σ : Equiv.Perm (Fin n) // σ * σ = 1}

/-- There is a unique involution on `Fin 0`. -/
@[simp, scoped grind =]
theorem involutionCount_zero : involutionCount 0 = 1 := by
  rw [involutionCount, Fintype.card_eq_one_iff]
  exact ⟨⟨1, mul_one 1⟩, fun ⟨σ, _⟩ => Subtype.ext (Subsingleton.elim σ 1)⟩

/-- There is a unique involution on `Fin 1`. -/
@[simp, scoped grind =]
theorem involutionCount_one : involutionCount 1 = 1 := by
  rw [involutionCount, Fintype.card_eq_one_iff]
  exact ⟨⟨1, mul_one 1⟩, fun ⟨σ, _⟩ => Subtype.ext (Subsingleton.elim σ 1)⟩

private def involEquivOfEquiv {α β : Type*} (e : α ≃ β) :
    {σ : Equiv.Perm α // σ * σ = 1} ≃ {τ : Equiv.Perm β // τ * τ = 1} where
  toFun s := ⟨e.permCongr s.val, by
    rw [← Equiv.permCongr_mul, s.property]
    exact Equiv.ext fun x => by simp⟩
  invFun t := ⟨e.symm.permCongr t.val, by
    rw [← Equiv.permCongr_mul, t.property]
    exact Equiv.ext fun x => by simp⟩
  left_inv s := Subtype.ext (Equiv.ext fun x => by simp)
  right_inv t := Subtype.ext (Equiv.ext fun x => by simp)

private def mkTwoInvol {α : Type*} [DecidableEq α] (a : α)
    (τ : Equiv.Perm {x : α // x ≠ a}) (hτ : τ * τ = 1) :
    {σ : Equiv.Perm (Option α) // σ * σ = 1} :=
  let f : Option α → Option α
    | none => some a
    | some x => if hx : x = a then none else some (τ ⟨x, hx⟩).val
  have hf : Function.Involutive f := fun o => by
    cases o with
    | none => simp [f]
    | some x =>
      by_cases hx : x = a
      · subst hx
        simp [f]
      · have hne : (τ ⟨x, hx⟩).val ≠ a := (τ ⟨x, hx⟩).property
        have hsq : τ (τ ⟨x, hx⟩) = ⟨x, hx⟩ := by
          simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using
            Equiv.Perm.congr_fun hτ ⟨x, hx⟩
        simp [f, hx, hne, hsq]
  ⟨hf.toPerm f, Equiv.ext fun o => by
    simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Function.Involutive.coe_toPerm] using
      hf o⟩

private def optionInvolToSum {α : Type*} :
    {σ : Equiv.Perm (Option α) // σ * σ = 1} →
      {τ : Equiv.Perm α // τ * τ = 1} ⊕
        Σ a : α, {τ : Equiv.Perm {x : α // x ≠ a} // τ * τ = 1}
  | ⟨σ, hσ⟩ =>
    match h0 : σ none with
    | none =>
      let f : α → α := fun x => (σ (some x)).get (Option.isSome_iff_ne_none.mpr fun h =>
        Option.some_ne_none x (σ.injective (h.trans h0.symm)))
      have hf : Function.Involutive f := fun x => by
        have hsq : σ (σ (some x)) = some x := by
          simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using
            Equiv.Perm.congr_fun hσ (some x)
        exact Option.some.inj (by dsimp only [f]; rw [Option.some_get, Option.some_get, hsq])
      Sum.inl ⟨hf.toPerm f, Equiv.ext fun x => by
        simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Function.Involutive.coe_toPerm]
          using hf x⟩
    | some a =>
      have hsa : σ (some a) = none := by
        rw [← h0]
        simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using Equiv.Perm.congr_fun hσ none
      let g : {x : α // x ≠ a} → {x : α // x ≠ a} := fun ⟨x, hx⟩ =>
        have hne : σ (some x) ≠ none := fun h =>
          hx (Option.some.inj (σ.injective (h.trans hsa.symm)))
        ⟨(σ (some x)).get (Option.isSome_iff_ne_none.mpr hne), fun heq => by
          have hsome : σ (some x) = some a := by
            rw [← Option.some_get (Option.isSome_iff_ne_none.mpr hne), heq]
          exact Option.some_ne_none x (σ.injective (hsome.trans h0.symm))⟩
      have hg : Function.Involutive g := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        have hsq : σ (σ (some x)) = some x := by
          simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using
            Equiv.Perm.congr_fun hσ (some x)
        exact Option.some.inj (by dsimp only [g]; rw [Option.some_get, Option.some_get, hsq])
      Sum.inr ⟨a, ⟨hg.toPerm g, Equiv.ext fun x => by
        simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Function.Involutive.coe_toPerm]
          using hg x⟩⟩

private def optionInvolFromSum {α : Type*} [DecidableEq α] :
    ({τ : Equiv.Perm α // τ * τ = 1} ⊕
        Σ a : α, {τ : Equiv.Perm {x : α // x ≠ a} // τ * τ = 1}) →
      {σ : Equiv.Perm (Option α) // σ * σ = 1}
  | Sum.inl ⟨τ, hτ⟩ => ⟨Equiv.optionCongr τ, Equiv.ext fun o => by
      cases o with
      | none => rfl
      | some x =>
        simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, Equiv.optionCongr_apply,
          Option.map_some, Option.some.injEq] using Equiv.Perm.congr_fun hτ x⟩
  | Sum.inr ⟨a, ⟨τ, hτ⟩⟩ => mkTwoInvol a τ hτ

private theorem optionInvolEquiv_left_inv {α : Type*} [DecidableEq α]
    (s : {σ : Equiv.Perm (Option α) // σ * σ = 1}) :
    optionInvolFromSum (optionInvolToSum s) = s := by
  rcases s with ⟨σ, hσ⟩
  apply Subtype.ext
  refine Equiv.ext fun o => ?_
  dsimp only [optionInvolToSum]
  split
  · rename_i h0
    cases o with
    | none => simpa [optionInvolFromSum] using h0.symm
    | some x =>
      simp only [optionInvolFromSum, Equiv.optionCongr_apply, Option.map_some]
      exact Option.some_get _
  · rename_i a h0
    have hsa : σ (some a) = none := by
      rw [← h0]
      simpa only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using Equiv.Perm.congr_fun hσ none
    cases o with
    | none => simpa [optionInvolFromSum, mkTwoInvol] using h0.symm
    | some x =>
      by_cases hx : x = a
      · subst hx
        simpa [optionInvolFromSum, mkTwoInvol] using hsa.symm
      · simp only [optionInvolFromSum, mkTwoInvol]
        change (if hx' : x = a then none else some ((σ (some x)).get _)) = σ (some x)
        simp only [hx, ↓reduceDIte]
        exact Option.some_get _

private theorem optionInvolEquiv_right_inv {α : Type*} [DecidableEq α]
    (s : {τ : Equiv.Perm α // τ * τ = 1} ⊕
      Σ a : α, {τ : Equiv.Perm {x : α // x ≠ a} // τ * τ = 1}) :
    optionInvolToSum (optionInvolFromSum s) = s := by
  rcases s with ⟨τ, hτ⟩ | ⟨a, ⟨τ, hτ⟩⟩
  · dsimp only [optionInvolFromSum, optionInvolToSum]
    split
    · congr 1
      exact Subtype.ext (Equiv.ext fun x => by simp)
    · rename_i a h
      exact absurd h (by simp)
  · dsimp only [optionInvolFromSum, optionInvolToSum]
    have h0 : (mkTwoInvol a τ hτ).val none = some a := rfl
    split
    · rename_i h
      exact absurd (h.symm.trans h0) (Option.some_ne_none a).symm
    · rename_i a' h
      obtain rfl : a' = a := Option.some.inj (h.symm.trans h0)
      congr 2
      exact Subtype.ext (Equiv.ext fun ⟨x, hx⟩ =>
        Subtype.ext (by simp [mkTwoInvol, Function.Involutive.coe_toPerm]))

private def optionInvolEquiv {α : Type*} [DecidableEq α] :
    {σ : Equiv.Perm (Option α) // σ * σ = 1} ≃
      {τ : Equiv.Perm α // τ * τ = 1} ⊕
        Σ a : α, {τ : Equiv.Perm {x : α // x ≠ a} // τ * τ = 1} where
  toFun := optionInvolToSum
  invFun := optionInvolFromSum
  left_inv := optionInvolEquiv_left_inv
  right_inv := optionInvolEquiv_right_inv

/-- Standard combinatorial recurrence for the number of involutions,
`I_{n+2} = I_{n+1} + (n + 1) * I_n`, used below to derive the involution EGF of
`[FlajoletSedgewick2009, Section II.4.1 Example II.13 Eq. (40), p. 122]`. -/
@[simp, scoped grind =]
theorem involutionCount_add_two (n : ℕ) :
    involutionCount (n + 2) = involutionCount (n + 1) + (n + 1) * involutionCount n := by
  have h1 : involutionCount (n + 2) =
      Fintype.card {σ : Equiv.Perm (Option (Fin (n + 1))) // σ * σ = 1} :=
    Fintype.card_congr (involEquivOfEquiv (finSuccEquiv (n + 1)))
  rw [h1, Fintype.card_congr optionInvolEquiv, Fintype.card_sum, Fintype.card_sigma]
  have hterm : ∀ a : Fin (n + 1),
      Fintype.card {τ : Equiv.Perm {x : Fin (n + 1) // x ≠ a} // τ * τ = 1} =
        involutionCount n := fun a => by
    have hcard : Fintype.card {x : Fin (n + 1) // x ≠ a} = n := by
      simp [Fintype.card_subtype_compl]
    exact Fintype.card_congr (involEquivOfEquiv (Fintype.equivFinOfCardEq hcard))
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    involutionCount]

private lemma iteratedDeriv_involutionEGF (n : ℕ) :
    iteratedDeriv n involutionEGF 0 = (involutionCount n : ℂ) := by
  have hd : deriv involutionEGF = fun z : ℂ => (1 + z) * involutionEGF z := funext fun z => by
    have h1 : HasDerivAt (fun w : ℂ => w + w ^ 2 / 2) (1 + z) z :=
      (hasDerivAt_id' z).fun_add (by simpa using (hasDerivAt_pow 2 z).div_const (2 : ℂ))
    change deriv (fun w : ℂ => Complex.exp (w + w ^ 2 / 2)) z = _
    simpa only [involutionEGF, mul_comm] using h1.cexp.deriv
  have hcd_f : ContDiff ℂ (⊤ : WithTop ℕ∞) involutionEGF :=
    (contDiff_id.add ((contDiff_id.pow 2).div_const 2)).cexp
  have hcd_lin : ContDiff ℂ (⊤ : WithTop ℕ∞) (fun z : ℂ => (1 : ℂ) + z) :=
    contDiff_const.add contDiff_id
  have hlin_ge2 : ∀ m : ℕ, iteratedDeriv (m + 2) (fun z : ℂ => (1 : ℂ) + z) 0 = 0 := fun m => by
    rw [iteratedDeriv_succ', iteratedDeriv_succ',
      show deriv (fun z : ℂ => (1 : ℂ) + z) = fun _ => 1 from funext fun _ => by simp,
      show deriv (fun _ : ℂ => (1 : ℂ)) = 0 from funext fun _ => by simp,
      iteratedDeriv_const_zero]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [involutionEGF]
    | 1 =>
      rw [iteratedDeriv_one, hd]
      simp [involutionEGF]
    | k + 2 =>
      rw [iteratedDeriv_succ', hd,
        iteratedDeriv_fun_mul (hcd_lin.contDiffAt.of_le le_top) (hcd_f.contDiffAt.of_le le_top),
        Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_eq_zero fun i _ => by rw [hlin_ge2 i, mul_zero, zero_mul],
        zero_add, iteratedDeriv_zero, iteratedDeriv_one,
        show deriv (fun z : ℂ => (1 : ℂ) + z) 0 = 1 by simp]
      simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.sub_zero, zero_add,
        Nat.add_sub_cancel, add_zero, mul_one]
      rw [ih (k + 1) (by omega), ih k (by omega), involutionCount_add_two]
      push_cast
      ring

/-- **Exact Taylor series of the involution EGF** (`[FlajoletSedgewick2009, Section II.4.1
Example II.13, p. 122]`): `exp (z + z ^ 2 / 2) = ∑ (I_n / n!) z^n` on all of `ℂ`. -/
theorem hasFPowerSeriesOnBall_involutionEGF :
    HasFPowerSeriesOnBall involutionEGF
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (involutionCount n : ℂ) / n.factorial))
      0 ⊤ := by
  have hentire : Differentiable ℂ involutionEGF :=
    (differentiable_id.add ((differentiable_id.pow 2).div_const 2)).cexp
  have hsum : ∀ z : ℂ, HasSum
      (fun n => FormalMultilinearSeries.ofScalars ℂ
        (fun k => (involutionCount k : ℂ) / k.factorial) n (fun _ => z))
      (involutionEGF z) := fun z => by
    convert Complex.hasSum_taylorSeries_of_entire hentire (c := 0) z using 1
    ext n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, iteratedDeriv_involutionEGF, sub_zero,
      smul_eq_mul, smul_eq_mul, div_eq_inv_mul]
    ring
  refine ⟨?_, by simp, fun {y} _ => by simpa only [zero_add] using hsum y⟩
  rw [top_le_iff, eq_top_iff]
  refine le_of_forall_lt fun r hr => ?_
  obtain ⟨R, hR⟩ := exists_gt r.toNNReal
  have hrR : r < R := (ENNReal.coe_toNNReal hr.ne).symm.trans_lt (ENNReal.coe_lt_coe.mpr hR)
  refine lt_of_lt_of_le hrR (FormalMultilinearSeries.le_radius_of_summable_norm _ ?_)
  refine (Complex.reCLM.summable (hsum (R : ℂ)).summable).congr fun n => ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, FormalMultilinearSeries.ofScalars_norm,
    norm_div, Complex.norm_natCast, Complex.norm_natCast]
  simp only [Complex.reCLM_apply, smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- First Hayman auxiliary function of `involutionEGF`: `a(r) = r + r ^ 2`. -/
@[simp, scoped grind =]
theorem haymanA_involutionEGF (r : ℝ) : haymanA involutionEGF r = r + r ^ 2 := by
  have hfun : (fun x : ℝ => (involutionEGF (x : ℂ)).re) = fun x => Real.exp (x + x ^ 2 / 2) := by
    ext x
    rw [involutionEGF, show (x : ℂ) + (x : ℂ) ^ 2 / 2 = ((x + x ^ 2 / 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.exp_ofReal_re]
  have hd : HasDerivAt (fun x : ℝ => Real.exp (x + x ^ 2 / 2))
      ((1 + r) * Real.exp (r + r ^ 2 / 2)) r := by
    have h1 : HasDerivAt (fun x : ℝ => x + x ^ 2 / 2) (1 + r) r := by
      simpa using (hasDerivAt_id' r).fun_add ((hasDerivAt_pow 2 r).div_const 2)
    simpa only [mul_comm] using h1.exp
  rw [haymanA, hfun, show (involutionEGF (r : ℂ)).re = Real.exp (r + r ^ 2 / 2) from
    congr_fun hfun r, hd.deriv]
  field_simp [(Real.exp_pos (r + r ^ 2 / 2)).ne']

/-- Second Hayman auxiliary function of `involutionEGF`: `b(r) = r + 2 * r ^ 2`. -/
@[simp, scoped grind =]
theorem haymanB_involutionEGF (r : ℝ) : haymanB involutionEGF r = r + 2 * r ^ 2 := by
  have hfun : haymanA involutionEGF = fun x => x + x ^ 2 := funext haymanA_involutionEGF
  have hd : HasDerivAt (fun x : ℝ => x + x ^ 2) (1 + 2 * r) r := by
    simpa using (hasDerivAt_id' r).fun_add (hasDerivAt_pow 2 r)
  rw [haymanB, hfun, hd.deriv]
  ring

private lemma involutionEGF_re_bound {r θ : ℝ} (hr : 1 < r) (hθ_low : r ^ (-(4 : ℝ) / 5) ≤ |θ|)
    (hθ_hi : |θ| ≤ Real.pi) :
    4 / Real.pi ^ 2 * r ^ ((2 : ℝ) / 5) ≤
      r * (1 - Real.cos θ) + r ^ 2 / 2 * (1 - Real.cos (2 * θ)) := by
  by_cases hhalf : |θ| ≤ Real.pi / 2
  · have h2θ : |2 * θ| ≤ Real.pi := by
      rw [abs_mul, abs_of_pos (zero_lt_two (α := ℝ))]
      linarith
    have hsq : r ^ (-(8 : ℝ) / 5) ≤ θ ^ 2 := by
      rw [show (-(8 : ℝ) / 5) = -(2 * ((4 : ℝ) / 5)) by norm_num]
      exact rpow_neg_double_le_sq (by positivity) (by simpa only [neg_div] using hθ_low)
    refine le_trans ?_
      (le_add_of_nonneg_left (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one θ))))
    calc 4 / Real.pi ^ 2 * r ^ ((2 : ℝ) / 5)
        = 4 / Real.pi ^ 2 * (r ^ 2 * r ^ (-(8 : ℝ) / 5)) := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_add (by positivity)]
          norm_num
      _ ≤ 4 / Real.pi ^ 2 * (r ^ 2 * θ ^ 2) := by gcongr
      _ = r ^ 2 / 2 * (2 / Real.pi ^ 2 * (2 * θ) ^ 2) := by ring
      _ ≤ r ^ 2 / 2 * (1 - Real.cos (2 * θ)) := by gcongr; exact one_sub_cos_ge_sq h2θ
  · push Not at hhalf
    have hcos_le : Real.cos θ ≤ 0 :=
      Real.cos_abs θ ▸ Real.cos_nonpos_of_pi_div_two_le_of_le hhalf.le (by linarith [Real.pi_pos])
    have hr_pow : r ^ ((2 : ℝ) / 5) ≤ r :=
      (Real.rpow_le_rpow_of_exponent_le hr.le (by norm_num)).trans_eq (Real.rpow_one r)
    nlinarith [mul_le_mul ((div_le_one (by positivity)).mpr (by nlinarith [Real.two_le_pi]) :
        (4 : ℝ) / Real.pi ^ 2 ≤ 1) hr_pow (by positivity) zero_le_one,
      mul_nonneg (by positivity : 0 ≤ r ^ 2 / 2) (sub_nonneg.mpr (Real.cos_le_one (2 * θ)))]

/-- **Hayman admissibility of `involutionEGF`** (`[FlajoletSedgewick2009, Section VIII.4
Example VIII.5, pp. 558–560; Section VIII.5.1, p. 565]`): `z ↦ exp (z + z ^ 2 / 2)` is Hayman
admissible on `Metric.eball 0 ⊤` with cutoff angle `θ₀(r) = r ^ (-4 / 5)`. -/
theorem haymanAdmissible_involutionEGF : HaymanAdmissible involutionEGF ⊤ := by
  let g : ℂ → ℂ := fun z => z + z ^ 2 / 2
  have hfr : ∀ r : ℝ, involutionEGF (r : ℂ) = Complex.exp ((r + r ^ 2 / 2 : ℝ) : ℂ) := fun r => by
    rw [involutionEGF, show (r : ℂ) + (r : ℂ) ^ 2 / 2 = ((r + r ^ 2 / 2 : ℝ) : ℂ) by
      push_cast; ring]
  have hexp2 (θ : ℝ) :
      (Complex.exp ((θ : ℂ) * I)) ^ 2 = Complex.exp (((2 * θ : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_natCast_mul, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat,
      mul_assoc]
  refine ⟨1, fun r => r ^ (-(4 : ℝ) / 5), zero_le_one, ENNReal.ofReal_lt_top,
    ((differentiable_id.add ((differentiable_id.pow 2).div_const 2)).cexp).differentiableOn,
    (fun r _ _ => by
      rw [hfr r, Complex.exp_ofReal_re, Complex.exp_ofReal_im]
      exact ⟨Real.exp_pos _, rfl⟩),
    (fun r hr _ => ⟨Real.rpow_pos_of_pos (zero_lt_one.trans hr) _,
      (Real.rpow_lt_one_of_one_lt_of_neg hr (by norm_num)).trans (by linarith [Real.two_le_pi])⟩),
    (by simpa only [tendstoRadiusFilter_top] using tendsto_atTop_mono (fun r =>
          (haymanA_involutionEGF r).symm ▸ le_add_of_nonneg_right (sq_nonneg r)) tendsto_id),
    (by simpa only [tendstoRadiusFilter_top] using tendsto_atTop_mono (fun r =>
          (haymanB_involutionEGF r).symm ▸ le_add_of_nonneg_right (by positivity)) tendsto_id),
    ?_, ?_⟩
  · refine hayman_locality_of_exp_err (g := g) (g_re := fun r => r + r ^ 2 / 2)
      (C := 5 * Real.exp 1) (α := 2 / 5) (R₁ := 4) (by positivity) (by norm_num)
      (fun r _ => ⟨by rw [show Complex.exp (g (r : ℂ)) = involutionEGF (r : ℂ) from rfl, hfr r,
        Complex.exp_ofReal_re], hfr r⟩) fun r hr θ hθ => ?_
    have hθ_half : |θ| ≤ 1 / 2 := hθ.trans <|
      (Real.rpow_le_rpow_of_nonpos (by norm_num) hr.le (by norm_num)).trans <|
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by norm_num : -(4 : ℝ) / 5 ≤ -(1 / 2))).trans_eq
          (by rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]; norm_num)
    have h2θ1 : |2 * θ| ≤ 1 := by
      rw [abs_mul, abs_of_pos (zero_lt_two (α := ℝ))]
      linarith
    have hpow : r ^ 2 * |θ| ^ 3 ≤ r ^ (-(2 / 5 : ℝ)) := by
      simpa only [Real.rpow_ofNat, show (2 : ℝ) - 3 * (4 / 5) = -(2 / 5) by norm_num] using
        rpow_mul_abs_cube_le (k := 2) (α := 4 / 5) (by positivity) (neg_div 5 (4 : ℝ) ▸ hθ)
    have hdiff : g ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) - (((r + r ^ 2 / 2 : ℝ) : ℂ) +
        (((θ * (r + r ^ 2) : ℝ) : ℂ) * I - ((θ ^ 2 * (r + 2 * r ^ 2) / 2 : ℝ) : ℂ))) =
        (r : ℂ) * (Complex.exp ((θ : ℂ) * I) - (1 + (θ : ℂ) * I - (θ : ℂ) ^ 2 / 2)) +
        ((r ^ 2 / 2 : ℝ) : ℂ) * (Complex.exp (((2 * θ : ℝ) : ℂ) * I) -
          (1 + ((2 * θ : ℝ) : ℂ) * I - ((2 * θ : ℝ) : ℂ) ^ 2 / 2)) := by
      simp only [g, mul_pow, hexp2 θ]
      push_cast
      ring
    rw [show haymanA (fun z => Complex.exp (g z)) r = r + r ^ 2 from haymanA_involutionEGF r,
      show haymanB (fun z => Complex.exp (g z)) r = r + 2 * r ^ 2 from haymanB_involutionEGF r,
      hdiff]
    calc _ ≤ _ + _ := norm_add_le _ _
      _ ≤ r * Real.exp 1 * |θ| ^ 3 + (r ^ 2 / 2) * Real.exp 1 * |2 * θ| ^ 3 := add_le_add
          (norm_mul_cexp_mul_I_sub_quad_le (by positivity) (by linarith))
          (norm_mul_cexp_mul_I_sub_quad_le (by positivity) h2θ1)
      _ = Real.exp 1 * ((r + 4 * r ^ 2) * |θ| ^ 3) := by
          rw [abs_mul, abs_of_pos (zero_lt_two (α := ℝ))]
          ring
      _ ≤ 5 * Real.exp 1 * r ^ (-(2 / 5 : ℝ)) :=
          (mul_le_mul_of_nonneg_left (c := 5 * r ^ (-(2 / 5 : ℝ)))
            (by nlinarith [pow_nonneg (abs_nonneg θ) 3, show r ≤ r ^ 2 by nlinarith])
            (Real.exp_pos 1).le).trans_eq (by ring)
  · refine hayman_decay_of_exp_re (g := g) (g_re := fun r => r + r ^ 2 / 2)
      (M := 2) (p := 1) (q := 2 / 5) (c := 4 / Real.pi ^ 2) (R₁ := 1)
      zero_lt_two (by norm_num) (by positivity)
      (fun r _ => by rw [show Complex.exp (g (r : ℂ)) = involutionEGF (r : ℂ) from rfl, hfr r,
        Complex.exp_ofReal_re])
      (fun r hr => (haymanB_involutionEGF r).symm ▸ by positivity)
      (fun r hr => (haymanB_involutionEGF r).symm ▸ by
        rw [Real.rpow_one, Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩)
      fun r hr θ hθ_low hθ_hi => ?_
    dsimp only [g]
    rw [show ((r : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ 2 / 2 =
        ((r ^ 2 / 2 : ℝ) : ℂ) * Complex.exp (((2 * θ : ℝ) : ℂ) * I) by
      rw [mul_pow, hexp2 θ]; push_cast; ring]
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    linarith [involutionEGF_re_bound hr hθ_low hθ_hi]

private lemma involution_saddle_log_tendsto :
    Tendsto (fun r : ℝ =>
      let n := r + r ^ 2
      (r + r ^ 2 / 2) - n * Real.log r -
        (n / 2 + Real.sqrt n - 1 / 4 - (n / 2) * Real.log n)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    (by simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (3 : ℝ))
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with r hr
  set n := r + r ^ 2
  have hn_pos : 0 < n := by positivity
  have hr_ne : r ≠ 0 := by linarith
  have hr2 : 1 / r ≤ 1 / 2 := (div_le_div_iff₀ (by positivity) zero_lt_two).mpr (by linarith)
  have hident : (r + r ^ 2 / 2) - n * Real.log r -
      (n / 2 + Real.sqrt n - 1 / 4 - (n / 2) * Real.log n) =
      (r + 1 / 2 - Real.sqrt n) - (1 / 4) * r⁻¹ +
        (n / 2) * (Real.log (1 + 1 / r) - 1 / r + 1 / (2 * r ^ 2)) := by
    rw [show 1 + 1 / r = n / r ^ 2 by dsimp only [n]; field_simp [hr_ne]; ring,
      Real.log_div hn_pos.ne' (pow_ne_zero 2 hr_ne), Real.log_pow, Nat.cast_ofNat]
    dsimp only [n]
    field_simp [hr_ne]
    ring
  have hsqrt_bd : |r + 1 / 2 - Real.sqrt n| ≤ (1 / 4) * r⁻¹ := by
    have hdiff : (r + 1 / 2 - Real.sqrt n) * (r + 1 / 2 + Real.sqrt n) = 1 / 4 := by
      linear_combination -Real.sq_sqrt hn_pos.le
    rw [abs_of_nonneg (by nlinarith [Real.sqrt_nonneg n]), ← div_eq_mul_inv,
      le_div_iff₀ (by positivity)]
    nlinarith [Real.sqrt_nonneg n]
  have hlog_bd : |(n / 2) * (Real.log (1 + 1 / r) - 1 / r + 1 / (2 * r ^ 2))| ≤ 2 * r⁻¹ := by
    have ht := Real.abs_log_sub_add_sum_range_le
      (show |-(1 / r)| < 1 by rw [abs_neg, abs_of_pos (by positivity)]; linarith) 2
    rw [show (∑ i ∈ Finset.range 2, (-(1 / r)) ^ (i + 1) / (i + 1)) + Real.log (1 - -(1 / r)) =
          Real.log (1 + 1 / r) - 1 / r + 1 / (2 * r ^ 2) by
        rw [show 1 - -(1 / r) = 1 + 1 / r by ring]; simp [Finset.sum_range_succ]; ring,
      abs_neg, abs_of_pos (show (0 : ℝ) < 1 / r by positivity)] at ht
    rw [abs_mul, abs_of_pos (by positivity)]
    exact (mul_le_mul (by dsimp only [n]; nlinarith : n / 2 ≤ r ^ 2)
      (ht.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith))) (abs_nonneg _) (by positivity)).trans_eq
      (by rw [one_div_pow]; field_simp [hr_ne])
  rw [Real.norm_eq_abs, hident]
  calc _ ≤ |r + 1 / 2 - Real.sqrt n| + |(1 / 4) * r⁻¹| +
          |(n / 2) * (Real.log (1 + 1 / r) - 1 / r + 1 / (2 * r ^ 2))| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 3 * r⁻¹ := by
        rw [abs_of_pos (show (0 : ℝ) < (1 / 4) * r⁻¹ by positivity)]
        linarith [show (0 : ℝ) < r⁻¹ by positivity]

/-- **Leading-term asymptotic formula for involution EGF coefficients** (`[FlajoletSedgewick2009,
Section VIII.4, Figure VIII.6 (p. 559), Example VIII.5 & Proposition VIII.2 Eq. (38) leading term
(pp. 558–560); Section VIII.5.1 (p. 565)]`):
`I_n / n! ~ (e^{-1/4} / (2 √(π n))) * n^{-n/2} * e^{n/2 + √n}` as `n → ∞`. -/
theorem involution_div_factorial_isEquivalent :
    (fun n : ℕ => (involutionCount n : ℝ) / (n.factorial : ℝ)) ~[atTop]
      fun n : ℕ =>
        (Real.exp (-(1 : ℝ) / 4) / (2 * Real.sqrt (Real.pi * n))) *
          (n : ℝ) ^ (-(n : ℝ) / 2) * Real.exp ((n : ℝ) / 2 + Real.sqrt n) := by
  let ζ : ℕ → ℝ := fun n => (Real.sqrt (4 * (n : ℝ) + 1) - 1) / 2
  have hζ_sq : ∀ n : ℕ, ζ n + (ζ n) ^ 2 = n := fun n => by
    dsimp only [ζ]
    linear_combination (Real.sq_sqrt (show (0 : ℝ) ≤ 4 * n + 1 by positivity)) / 4
  have hζ_lim : Tendsto ζ atTop atTop :=
    ((Real.tendsto_sqrt_atTop.comp
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).atTop_add
        tendsto_const_nhds)).atTop_add tendsto_const_nhds).atTop_div_const zero_lt_two
  have hhay := hayman_isEquivalent haymanAdmissible_involutionEGF
    hasFPowerSeriesOnBall_involutionEGF.hasFPowerSeriesAt
    (ζ := ζ) (by simpa only [tendstoRadiusFilter_top] using hζ_lim)
    (Eventually.of_forall fun n => by rw [haymanA_involutionEGF, hζ_sq n])
  have hreal : (fun n : ℕ => (involutionCount n : ℝ) / (n.factorial : ℝ)) ~[atTop]
      fun n : ℕ => Real.exp (ζ n + (ζ n) ^ 2 / 2) /
        ((ζ n) ^ n * Real.sqrt (2 * Real.pi * (ζ n + 2 * (ζ n) ^ 2))) :=
    isEquivalent_of_ofReal <|
      (hhay.congr_left <| Eventually.of_forall fun n => by
        simp only [FormalMultilinearSeries.coeff, Pi.one_def,
          FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
          Complex.ofReal_div, Complex.ofReal_natCast]).congr_right <|
        Eventually.of_forall fun n => by
          simp only [involutionEGF, haymanB_involutionEGF, Complex.ofReal_div, Complex.ofReal_exp,
            Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_ofNat]
  refine hreal.trans ((Asymptotics.isEquivalent_iff_tendsto_one
    ((eventually_ge_atTop 1).mono fun n hn => by
      have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      positivity)).mpr ?_)
  have hinv := tendsto_inv_atTop_zero.comp hζ_lim
  have hinner : Tendsto (fun n : ℕ => (2 * (n : ℝ)) / (ζ n + 2 * (ζ n) ^ 2)) atTop (𝓝 1) := by
    refine Tendsto.congr' ?_ (by
      simpa only [mul_zero, add_zero, div_self (two_ne_zero (α := ℝ))] using
        ((tendsto_const_nhds (x := (2 : ℝ))).add (hinv.const_mul 2)).div
          ((tendsto_const_nhds (x := (2 : ℝ))).add hinv) (by norm_num))
    filter_upwards [hζ_lim.eventually (eventually_gt_atTop (0 : ℝ))] with n hζ_pos
    dsimp only [Pi.div_apply, Function.comp_apply]
    rw [← hζ_sq n]
    field_simp [hζ_pos.ne', show ζ n + 2 * (ζ n) ^ 2 ≠ 0 by positivity]
    ring
  refine Tendsto.congr' ?_ (by
    simpa only [mul_one, Function.comp_def, Real.exp_zero, Real.sqrt_one] using
      ((Real.continuous_exp.tendsto 0).comp (involution_saddle_log_tendsto.comp hζ_lim)).mul
        ((Real.continuous_sqrt.tendsto 1).comp hinner))
  filter_upwards [eventually_ge_atTop 1,
    hζ_lim.eventually (eventually_gt_atTop (0 : ℝ))] with n hn hζ_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsqrt_rat : Real.sqrt ((2 * (n : ℝ)) / (ζ n + 2 * (ζ n) ^ 2)) =
      2 * Real.sqrt (Real.pi * n) / Real.sqrt (2 * Real.pi * (ζ n + 2 * (ζ n) ^ 2)) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    conv_rhs => rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_ne_zero]
  dsimp only [Pi.div_apply]
  rw [hζ_sq n, show (ζ n) ^ n = Real.exp ((n : ℝ) * Real.log (ζ n)) by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hζ_pos, mul_comm],
    show (n : ℝ) ^ (-(n : ℝ) / 2) = Real.exp (-(((n : ℝ) / 2) * Real.log n)) by
      rw [Real.rpow_def_of_pos hn_pos]; congr 1; ring,
    show -(1 : ℝ) / 4 = -(1 / 4 : ℝ) by ring, hsqrt_rat]
  simp only [Real.exp_sub, Real.exp_neg]
  field_simp [(Real.exp_pos _).ne', (Real.sqrt_pos.mpr (by positivity)).ne']

/-- **Asymptotic for the number of involutions** (Chowla–Herstein–Moore):
`I_n ~ (e^{-1/4} / √2) * n^{n/2} * e^{-n/2 + √n}` as `n → ∞`, obtained as a corollary combining
`involution_div_factorial_isEquivalent` (`[FlajoletSedgewick2009, Section VIII.4 Figure VIII.6
(p. 559) & Proposition VIII.2 Eq. (38) leading term (p. 560)]`) with `inv_factorial_isEquivalent`
(`[FlajoletSedgewick2009, Section VIII.3 Proposition VIII.1 leading term, p. 557]`). -/
theorem involutionCount_isEquivalent :
    (fun n : ℕ => (involutionCount n : ℝ)) ~[atTop]
      fun n : ℕ =>
        (Real.exp (-(1 : ℝ) / 4) / Real.sqrt 2) *
          (n : ℝ) ^ ((n : ℝ) / 2) * Real.exp (-(n : ℝ) / 2 + Real.sqrt n) := by
  have hdiv := involution_div_factorial_isEquivalent.div inv_factorial_isEquivalent
  refine (hdiv.congr_left ?_).congr_right ?_
  · filter_upwards with n
    change ((involutionCount n : ℝ) / (n.factorial : ℝ)) / (1 / (n.factorial : ℝ)) = _
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    change ((Real.exp (-(1 : ℝ) / 4) / (2 * Real.sqrt (Real.pi * n))) *
        (n : ℝ) ^ (-(n : ℝ) / 2) * Real.exp ((n : ℝ) / 2 + Real.sqrt n)) /
        (Real.exp n / ((n : ℝ) ^ n * Real.sqrt (2 * Real.pi * n))) = _
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hpow : (n : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ n = (n : ℝ) ^ ((n : ℝ) / 2) := by
      rw [← Real.rpow_natCast (n : ℝ) n, ← Real.rpow_add hn_pos]
      congr 1
      ring
    have hexp : Real.exp ((n : ℝ) / 2 + Real.sqrt n) / Real.exp (n : ℝ) =
        Real.exp (-(n : ℝ) / 2 + Real.sqrt n) := by
      rw [← Real.exp_sub]
      congr 1
      ring
    have hsqrt : Real.sqrt (2 * Real.pi * n) / (2 * Real.sqrt (Real.pi * n)) =
        1 / Real.sqrt 2 := by
      rw [mul_assoc, Real.sqrt_mul zero_le_two]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < Real.pi * n)).ne',
        (Real.sqrt_pos.mpr zero_lt_two).ne']
      linarith
    have h1 : (Real.exp (-(1 : ℝ) / 4) / (2 * Real.sqrt (Real.pi * n))) *
        (n : ℝ) ^ (-(n : ℝ) / 2) * Real.exp ((n : ℝ) / 2 + Real.sqrt n) /
        (Real.exp n / ((n : ℝ) ^ n * Real.sqrt (2 * Real.pi * n))) =
        Real.exp (-(1 : ℝ) / 4) * (Real.sqrt (2 * Real.pi * n) / (2 * Real.sqrt (Real.pi * n))) *
        ((n : ℝ) ^ (-(n : ℝ) / 2) * (n : ℝ) ^ n) *
        (Real.exp ((n : ℝ) / 2 + Real.sqrt n) / Real.exp (n : ℝ)) := by
      field_simp [(Real.exp_pos (n : ℝ)).ne', pow_ne_zero n hn_pos.ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < Real.pi * n)).ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * n)).ne']
    rw [h1, hsqrt, hpow, hexp]
    ring

end Involutions

end Cslib.Combinatorics.Analytic
