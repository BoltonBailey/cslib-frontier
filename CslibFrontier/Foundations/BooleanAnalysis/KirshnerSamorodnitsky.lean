/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity.LpNorm
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Finset.Density
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.OneAddRpow
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kirshner–Samorodnitsky moment and tail bounds for low-degree Boolean polynomials

Let `f : (ι → Bool) → ℝ` be a polynomial of degree at most `w` on the `n`-dimensional Boolean cube
(`f ∈ BitString.lowDegree ℝ ι w`, `n = |ι|`), with `2 w ≤ n`. Kirshner and Samorodnitsky
[KirshnerSamorodnitsky2021, Theorem 1.3, Corollary 1.4, and Theorem 1.5] improve the Bonami–Beckner
hypercontractive moment ratio `𝔼 |f| ^ p / (𝔼 f ^ 2) ^ (p / 2) ≤ (p - 1) ^ (p w / 2)` to an
explicit exponent `ψ(p, w / n)` (in nats, `Cslib.BitString.ksPsi`):

* **Moment ratio bound** [KirshnerSamorodnitsky2021, Corollary 1.4]: for `p ≥ 2` and `2 w ≤ n`,
  `𝔼 |f| ^ p ≤ (𝔼 f ^ 2) ^ (p / 2) exp (n ψ(p, w / n))`
  (`Cslib.BitString.expect_abs_rpow_le_of_lowDegree`). At `p = 3` and `2 w ≤ n`, this specializes
  to `𝔼 |f| ^ 3 ≤ (𝔼 f ^ 2) ^ (3 / 2) exp (n (h(ρ) / 2 - γ(ρ)))` with `ρ = w / n` and
  `γ = Cslib.BitString.ksGamma` (`Cslib.BitString.expect_abs_pow_three_le_of_lowDegree`), matching
  [Saglam2027, Appendix A].
* **Upper tail bound** [KirshnerSamorodnitsky2021, Theorem 1.5]: for `0 < w`, `2 w ≤ n`, `f ≠ 0`,
  and `0 ≤ y ≤ 1 / 2`,
  `Pr[|f| ≥ ‖f‖₂ exp (n (τ(w / n, y) - h(w / n) / 2))] ≤ exp (n (h(y) - log 2))`
  (`Cslib.BitString.dens_ge_le_exp_binEntropy_sub_log_two`), where `τ = Cslib.BitString.ksTau`
  agrees with the integral exponent `Cslib.BitString.ksTailExponent` on `y ≤ 1 / 2 - √(ρ (1 - ρ))`
  and equals `(log 2 + h(ρ) - h(y)) / 2` beyond it. As printed, Theorem 1.5 fails at `w = 0` and
  `y = 0` (`f ≡ 1` has probability `1 > 2 ^ (-n)`), so `0 < w` is necessary for the `≥` event; on
  the non-Chebyshev integral sub-regime `0 ≤ y ≤ 1 / 2 - √(ρ (1 - ρ))` (where `τ` agrees with
  `Cslib.BitString.ksTailExponent`), the strict-event corollary
  `Cslib.BitString.dens_gt_le_exp_binEntropy_sub_log_two` drops both `0 < w` and `f ≠ 0`.

## Proof overview

Rather than inducting against Krawtchouk polynomials and tensorizing as in
[KirshnerSamorodnitsky2021, Section 4], we give a direct coordinate-by-coordinate proof via
two-point concavity and `L^{p/2}`-Minkowski:

1. For `p ≥ 2`, the function `v ↦ (((1 + √v) ^ p + (1 - √v) ^ p) / 2) ^ (2 / p)` is concave on
   `[0, 1]`: in `r = (1 - u) / (1 + u) ∈ (0, 1)`, the log-derivative of its slope reduces directly
   to `(p - 2) (1 - r ^ 2) r ^ (p - 2) ≤ (1 + r ^ p) (1 - r ^ (p - 2))`. Its tangent line at
   `v = t ^ 2`, combined with `(a, b)` symmetry and `c₀ ≤ c₁`, gives the two-point inequality
   `((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) ≤ c₀ a ^ 2 + c₁ b ^ 2`
   with `c₀ = h_p(t) ^ (2 / p) (1 - x_p(t))` and `c₁ = h_p(t) ^ (2 / p) x_p(t) / t ^ 2`.
2. Induction on `n` using Minkowski's inequality in `L^{p/2}` (`p / 2 ≥ 1`) tensorizes any such
   two-point bound into `‖f‖_p ^ 2 ≤ ∑_S c₀ ^ (n - |S|) c₁ ^ |S| f̂(S) ^ 2`
   (`Cslib.BitString.lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq`).
3. Since `c₀ ≤ c₁` (`(1 + t) ^ (p - 2) ≥ (1 - t) ^ (p - 2)`), every degree-`w` polynomial satisfies
   `𝔼 |f| ^ p ≤ (𝔼 f ^ 2) ^ (p / 2) exp (n · ksMomentExp p (w / n) t)` for every `t ∈ (0, 1)` by
   Gibbs' inequality (`Cslib.one_sub_pow_mul_pow_le_exp_neg_binEntropy`). Taking the infimum over
   `t` gives Corollary 1.4 (`ksPsi`).
4. For the tail bound on `0 < y < 1 / 2 - √(ρ (1 - ρ))`, the positive quadratic root
   `r = ((1 - 2 ρ) + √((1 - 2 ρ) ^ 2 - 4 y (1 - y))) / (2 (1 - y))` yields explicit parameters
   `p = log ((1 - y) / y) / log (1 / r) ≥ 2` and `t = (1 - r) / (1 + r) ∈ (0, 1)` realizing
   Legendre duality (`Cslib.BitString.exists_ksMomentExp_eq_ksTailExponent`). Markov's inequality on
   `|f| ^ p` then gives Theorem 1.5; the endpoint `y = 0` follows from the low-degree `L∞`/`L²`
   bound (`Cslib.BitString.abs_le_sqrt_sum_choose_mul_lpNorm_two`) and the strict entropy ball bound
   (`Cslib.sum_choose_lt_exp_mul_binEntropy`), and `y ≥ 1 / 2 - √(ρ (1 - ρ))` is Chebyshev's
   inequality (`p = 2`).

## Main definitions

* `Cslib.BitString.ksParam`: the auxiliary parameter `x_p(t) = a(p, (1 - t) / 2)`.
* `Cslib.BitString.ksMomentExp`, `Cslib.BitString.ksPsi`: the Kirshner–Samorodnitsky moment
  exponent `ψ(p, ρ)` in nats.
* `Cslib.BitString.ksGamma`: the `p = 3` excess exponent `γ(ρ) = h(ρ) / 2 - ψ(3, ρ)` in nats.
* `Cslib.BitString.ksTailIntegrand`, `Cslib.BitString.ksTailExponent`, `Cslib.BitString.ksTau`:
  the Kirshner–Samorodnitsky tail exponent `τ(ρ, y)` in nats.

## Main results

* `Cslib.BitString.two_point_tangent_le`: the two-point tangent inequality for `p ≥ 2` and
  `t ∈ (0, 1)`.
* `Cslib.BitString.lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq`: weighted Fourier `L^2`-to-`L^p`
  tensorization from any two-point bound.
* `Cslib.BitString.expect_abs_rpow_le_exp_ksMomentExp_of_lowDegree`: parametric moment bound for
  all `t ∈ (0, 1)`.
* `Cslib.BitString.expect_abs_rpow_le_of_lowDegree`: Kirshner–Samorodnitsky Corollary 1.4.
* `Cslib.BitString.expect_abs_pow_three_le_of_lowDegree`: third-moment specialization with
  `ksGamma`.
* `Cslib.BitString.abs_le_sqrt_sum_choose_mul_lpNorm_two`: low-degree `L∞`/`L²` bound.
* `Cslib.BitString.exists_ksMomentExp_eq_ksTailExponent`: Legendre-duality realization of the tail
  exponent.
* `Cslib.BitString.dens_ge_le_exp_binEntropy_sub_log_two`: Kirshner–Samorodnitsky Theorem 1.5
  (upper tail bound on `0 ≤ y ≤ 1 / 2` with `ksTau`, for `0 < w` and `f ≠ 0`).
* `Cslib.BitString.dens_gt_le_exp_binEntropy_sub_log_two`: strict-event upper tail bound on the
  non-Chebyshev integral sub-regime `0 ≤ y ≤ 1 / 2 - √((w / |ι|) (1 - w / |ι|))` with
  `ksTailExponent`, dropping `0 < w` and `f ≠ 0`.

## References

* [N. Kirshner and A. Samorodnitsky, *A moment ratio bound for polynomials and some extremal
  properties of Krawtchouk polynomials and Hamming spheres*][KirshnerSamorodnitsky2021],
  arXiv:1909.11929v1, Theorem 1.3, Corollary 1.4, Theorem 1.5, and Section 2.1.
* [M. Saglam, *Linear codes exceeding the Gilbert–Varshamov bound*][Saglam2027], STOC 2027
  submission 1516, Appendix A.
-/

public section

namespace Cslib.BitString

open Finset Real
open scoped BigOperators

private lemma binEntropy_eq (p : ℝ) :
    binEntropy p = -(p * log p) - (1 - p) * log (1 - p) := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  ring

private lemma rpow_eq_mul_rpow_sub_one {x : ℝ} (hx : 0 < x) (y : ℝ) :
    x ^ y = x * x ^ (y - 1) := by
  simpa only [sub_add_cancel, mul_comm _ x] using rpow_add_one hx.ne' (y - 1)

private lemma strictAntiOn_cayley :
    StrictAntiOn (fun x : ℝ => (1 - x) / (1 + x)) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [div_lt_div_iff₀ (by linarith [hb.out]) (by linarith [ha.out])]
  nlinarith

private lemma isMinOn_of_hasDerivAt_sign {f f' : ℝ → ℝ} {a b t₀ u : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo a b) (hu : u ∈ Set.Icc a b)
    (hcont : ContinuousOn f (Set.uIcc t₀ u))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f' x) x)
    (hle : ∀ x ∈ Set.Ioo a t₀, f' x ≤ 0) (hge : ∀ x ∈ Set.Ioo t₀ b, 0 ≤ f' x) :
    f t₀ ≤ f u := by
  rcases lt_trichotomy u t₀ with hlt | rfl | hgt
  · obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope f f' hlt (Set.uIcc_of_ge hlt.le ▸ hcont)
      fun x hx => hd x ⟨hu.1.trans_lt hx.1, hx.2.trans ht₀.2⟩
    linarith [(div_le_iff₀ (sub_pos.2 hlt)).1 (h ▸ hle c ⟨hu.1.trans_lt hc.1, hc.2⟩)]
  · exact le_rfl
  · obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope f f' hgt (Set.uIcc_of_le hgt.le ▸ hcont)
      fun x hx => hd x ⟨ht₀.1.trans hx.1, hx.2.trans_le hu.2⟩
    linarith [(le_div_iff₀ (sub_pos.2 hgt)).1 (h ▸ hge c ⟨hc.1, hc.2.trans_le hu.2⟩)]

/-! ### Kirshner–Samorodnitsky exponents -/

section Exponents

/-- The auxiliary parameter `x_p(t) = t ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) /
((1 + t) ^ p + (1 - t) ^ p)` of [KirshnerSamorodnitsky2021, Lemma 2.5], written in terms of
`t = 1 - 2 δ ∈ [0, 1]` so that `ksParam p (1 - 2 δ) = a(p, δ)`. -/
@[expose] noncomputable def ksParam (p t : ℝ) : ℝ :=
  t * ((1 + t) ^ (p - 1) - (1 - t) ^ (p - 1)) / ((1 + t) ^ p + (1 - t) ^ p)

/-- The parametric moment exponent `log (((1 + t) ^ p + (1 - t) ^ p) / 2) - (p / 2) h(ρ) -
p ρ log t` in nats, whose infimum over `t ∈ (0, 1)` is `ksPsi p ρ`
[KirshnerSamorodnitsky2021, Proposition 2.6]. -/
@[expose] noncomputable def ksMomentExp (p ρ t : ℝ) : ℝ :=
  log (((1 + t) ^ p + (1 - t) ^ p) / 2) - p / 2 * binEntropy ρ - p * ρ * log t

/-- The Kirshner–Samorodnitsky moment ratio exponent `ψ(p, ρ)` in nats
[KirshnerSamorodnitsky2021, Proposition 2.6]: the infimum of `ksMomentExp p ρ t` over
`t ∈ (0, 1)`. The paper's base-`2` exponent equals `ksPsi p ρ / log 2`. -/
@[expose] noncomputable def ksPsi (p ρ : ℝ) : ℝ :=
  sInf (ksMomentExp p ρ '' Set.Ioo 0 1)

/-- The exponent `γ` of the Kirshner–Samorodnitsky third-moment bound as specialized in
[Saglam2027, Appendix A], in nats:
`γ(ρ) = -(ρ / 2) log ρ - 2 (1 - ρ) log (1 - ρ) - log 2 + (1 - 3 ρ / 2) log (2 - 3 ρ)`.
It satisfies `ksPsi 3 ρ = binEntropy ρ / 2 - ksGamma ρ` for `0 ≤ ρ ≤ 1 / 2`. -/
@[expose] noncomputable def ksGamma (ρ : ℝ) : ℝ :=
  -(ρ / 2 * log ρ) - 2 * (1 - ρ) * log (1 - ρ) - log 2 + (1 - 3 * ρ / 2) * log (2 - 3 * ρ)

/-- The integrand `log ((1 - 2 ρ + √((1 - 2 ρ) ^ 2 - 4 z (1 - z))) / (2 (1 - z)))` of the
Kirshner–Samorodnitsky tail exponent [KirshnerSamorodnitsky2021, §2.1.1] [Saglam2027, Appendix A],
in nats. -/
@[expose] noncomputable def ksTailIntegrand (ρ z : ℝ) : ℝ :=
  log ((1 - 2 * ρ + √((1 - 2 * ρ) ^ 2 - 4 * z * (1 - z))) / (2 * (1 - z)))

/-- The Kirshner–Samorodnitsky tail exponent `T(ρ, y) = h(ρ) + ∫_0^y ksTailIntegrand ρ z dz`
on `0 ≤ y ≤ 1 / 2 - √(ρ (1 - ρ))` [KirshnerSamorodnitsky2021, §2.1.2] [Saglam2027, Appendix A],
in nats. -/
@[expose] noncomputable def ksTailExponent (ρ y : ℝ) : ℝ :=
  binEntropy ρ + ∫ z in (0 : ℝ)..y, ksTailIntegrand ρ z

/-- The full Kirshner–Samorodnitsky tail exponent `τ(ρ, y)` on `0 ≤ ρ, y ≤ 1 / 2`, in nats
[KirshnerSamorodnitsky2021, §2.1.2]: equal to `ksTailExponent ρ y` for `y ≤ 1 / 2 - √(ρ (1 - ρ))`
and to `(log 2 + h(ρ) - h(y)) / 2` otherwise. -/
@[expose] noncomputable def ksTau (ρ y : ℝ) : ℝ :=
  if y ≤ 1 / 2 - √(ρ * (1 - ρ)) then ksTailExponent ρ y
  else (log 2 + binEntropy ρ - binEntropy y) / 2

/-- Complement identity `1 - ksParam p t = ((1 + t) ^ (p - 1) + (1 - t) ^ (p - 1)) /
((1 + t) ^ p + (1 - t) ^ p)` for `t ∈ (0, 1)`. -/
private theorem one_sub_ksParam {p t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    1 - ksParam p t = ((1 + t) ^ (p - 1) + (1 - t) ^ (p - 1)) / ((1 + t) ^ p + (1 - t) ^ p) := by
  have h1p : 0 < 1 + t := by linarith
  have h1m : 0 < 1 - t := by linarith
  rw [ksParam, one_sub_div (by positivity)]
  congr 1
  linarith [rpow_eq_mul_rpow_sub_one h1p p, rpow_eq_mul_rpow_sub_one h1m p]

/-- `ksParam p t` lies in `(0, 1 / 2)` for `p ≥ 2` and `t ∈ (0, 1)`. -/
theorem ksParam_mem_Ioo {p t : ℝ} (hp : 2 ≤ p) (ht0 : 0 < t) (ht1 : t < 1) :
    ksParam p t ∈ Set.Ioo 0 (1 / 2) := by
  have h1p : 0 < 1 + t := by linarith
  have h1m : 0 < 1 - t := by linarith
  have hden : 0 < (1 + t) ^ p + (1 - t) ^ p := by positivity
  refine ⟨div_pos (mul_pos ht0 (sub_pos.2 (rpow_lt_rpow h1m.le (by linarith) (by linarith)))) hden,
    ?_⟩
  suffices ksParam p t < 1 - ksParam p t by linarith
  rw [one_sub_ksParam ht0 ht1, ksParam, div_lt_div_iff_of_pos_right hden]
  nlinarith [rpow_pos_of_pos h1p (p - 1), rpow_pos_of_pos h1m (p - 1)]

/-- Monotonicity of Fourier degree weights: `1 - ksParam p t ≤ ksParam p t / t ^ 2` for `p ≥ 2`
and `t ∈ (0, 1)`, equivalent to `(1 - t) ^ (p - 2) ≤ (1 + t) ^ (p - 2)`. -/
private theorem one_sub_ksParam_le_ksParam_div_sq {p t : ℝ} (hp : 2 ≤ p) (ht0 : 0 < t)
    (ht1 : t < 1) : 1 - ksParam p t ≤ ksParam p t / t ^ 2 := by
  have h1p : 0 < 1 + t := by linarith
  have h1m : 0 < 1 - t := by linarith
  have hden : 0 < (1 + t) ^ p + (1 - t) ^ p := by positivity
  rw [one_sub_ksParam ht0 ht1, ksParam, div_right_comm, div_le_div_iff_of_pos_right hden,
    le_div_iff₀ (sq_pos_of_pos ht0), rpow_eq_mul_rpow_sub_one h1p (p - 1),
    rpow_eq_mul_rpow_sub_one h1m (p - 1), show p - 1 - 1 = p - 2 by ring]
  nlinarith [rpow_le_rpow h1m.le (by linarith : 1 - t ≤ 1 + t) (by linarith : 0 ≤ p - 2),
    mul_pos ht0 (mul_pos h1p h1m)]

/-- For `p ≥ 2`, `ksParam p` is strictly increasing on `(0, 1)`
[KirshnerSamorodnitsky2021, Lemma 2.5]. -/
theorem strictMonoOn_ksParam {p : ℝ} (hp : 2 ≤ p) : StrictMonoOn (ksParam p) (Set.Ioo 0 1) := by
  let g : ℝ → ℝ := fun r => (r + r ^ (p - 1)) / (1 + r ^ p)
  have hdg : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g
      (((1 + (p - 1) * r ^ (p - 2)) * (1 + r ^ p) -
        (r + r ^ (p - 1)) * (p * r ^ (p - 1))) / (1 + r ^ p) ^ 2) r := fun r hr => by
    have hr0 : 0 < r := hr.1
    have hd1 : HasDerivAt (fun x : ℝ => x + x ^ (p - 1)) (1 + (p - 1) * r ^ (p - 2)) r :=
      ((hasDerivAt_id r).add (hasDerivAt_rpow_const (p := p - 1) (Or.inl hr0.ne'))).congr_deriv
        (by rw [show p - 1 - 1 = p - 2 by ring])
    exact hd1.div ((hasDerivAt_rpow_const (p := p) (Or.inl hr0.ne')).const_add 1) (by positivity)
  have hg : StrictMonoOn g (Set.Ioo 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun r hr => (hdg r hr).continuousAt.continuousWithinAt) fun r hr => ?_
    rw [interior_Ioo] at hr
    have hr0 : 0 < r := hr.1
    rw [(hdg r hr).deriv]
    refine div_pos ?_ (by positivity)
    have hrp : r ^ (p - 2) * r ^ p = (r ^ (p - 1)) ^ 2 := by real_log
    have hnum : (1 + (p - 1) * r ^ (p - 2)) * (1 + r ^ p) -
        (r + r ^ (p - 1)) * (p * r ^ (p - 1)) =
        (1 - (r ^ (p - 1)) ^ 2) + (p - 1) * (r ^ (p - 2) - r ^ p) := by
      linear_combination (p - 1) * hrp + p * rpow_eq_mul_rpow_sub_one hr0 p
    have hlt1 : r ^ (p - 1) < 1 := rpow_lt_one hr0.le hr.2 (by linarith)
    have hlt2 : r ^ p < r ^ (p - 2) := rpow_lt_rpow_of_exponent_gt hr0 hr.2 (by linarith)
    nlinarith [rpow_nonneg hr0.le (p - 1)]
  have hrel : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 1 - 2 * ksParam p t = g ((1 - t) / (1 + t)) := by
    intro t ht
    have h1p : 0 < 1 + t := by linarith [ht.1]
    set r := (1 - t) / (1 + t) with hr
    have hr0 : 0 < r := div_pos (by linarith [ht.2]) h1p
    have h1mr : 1 - t = r * (1 + t) := by rw [hr, div_mul_cancel₀ _ h1p.ne']
    dsimp only [g]
    rw [ksParam, h1mr, mul_rpow hr0.le h1p.le, mul_rpow hr0.le h1p.le]
    field_simp [show (1 + t) ^ p + r ^ p * (1 + t) ^ p ≠ 0 by positivity,
      show 1 + r ^ p ≠ 0 by positivity]
    rw [rpow_eq_mul_rpow_sub_one h1p p, rpow_eq_mul_rpow_sub_one hr0 p,
      show 2 * t = (1 + t) * (1 - r) by linarith [h1mr]]
    ring
  intro t₁ ht₁ t₂ ht₂ hlt
  have hmem {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : (1 - t) / (1 + t) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [ht.2]) (by linarith [ht.1]),
     (div_lt_one (by linarith [ht.1])).2 (by linarith [ht.1])⟩
  have hglt := hg (hmem ht₂) (hmem ht₁) (strictAntiOn_cayley ht₁.1.le ht₂.1.le hlt)
  rw [← hrel t₁ ht₁, ← hrel t₂ ht₂] at hglt
  linarith

/-- For `p ≥ 2` and `0 < ρ < 1 / 2`, `ksMomentExp p ρ` achieves its global minimum on `(0, 1)` at
any `t ∈ (0, 1)` solving `ksParam p t = ρ`, so `ksPsi p ρ = ksMomentExp p ρ t`. -/
theorem ksPsi_eq_ksMomentExp {p ρ t₀ : ℝ} (hp : 2 ≤ p) (ht₀ : t₀ ∈ Set.Ioo 0 1)
    (hparam : ksParam p t₀ = ρ) : ksPsi p ρ = ksMomentExp p ρ t₀ := by
  have hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (ksMomentExp p ρ) (p / t * (ksParam p t - ρ)) t := fun t ht => by
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have hden : 0 < (1 + t) ^ p + (1 - t) ^ p := by positivity
    refine ((((((hasDerivAt_one_add_rpow p (by linarith)).add
        (hasDerivAt_one_sub_rpow p ht.2)).div_const 2).log (div_pos hden two_pos).ne').sub
      (hasDerivAt_const t (p / 2 * binEntropy ρ))).sub
      ((hasDerivAt_log ht.1.ne').const_mul (p * ρ))).congr_deriv ?_
    dsimp only [Pi.add_apply]
    rw [ksParam]
    field_simp [ht.1.ne', hden.ne']
    ring
  have hmin : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ksMomentExp p ρ t₀ ≤ ksMomentExp p ρ t := fun t ht =>
    isMinOn_of_hasDerivAt_sign ht₀ ⟨ht.1.le, ht.2.le⟩
      (fun x hx => (hd x ⟨(lt_min ht₀.1 ht.1).trans_le hx.1,
        hx.2.trans_lt (max_lt ht₀.2 ht.2)⟩).continuousAt.continuousWithinAt)
      hd
      (fun x hx => mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by linarith) hx.1.le)
        (sub_nonpos.2 (hparam ▸ (strictMonoOn_ksParam hp ⟨hx.1, hx.2.trans ht₀.2⟩ ht₀ hx.2).le)))
      (fun x hx => mul_nonneg (div_nonneg (by linarith) (ht₀.1.trans hx.1).le)
        (sub_nonneg.2 (hparam ▸ (strictMonoOn_ksParam hp ht₀ ⟨ht₀.1.trans hx.1, hx.2⟩ hx.1).le)))
  exact le_antisymm
    (csInf_le ⟨ksMomentExp p ρ t₀, fun _ ⟨t, ht, h⟩ => h ▸ hmin t ht⟩ ⟨t₀, ht₀, rfl⟩)
    (le_csInf ⟨_, t₀, ht₀, rfl⟩ fun _ ⟨t, ht, h⟩ => h ▸ hmin t ht)

/-- For `p = 3` and `0 ≤ ρ ≤ 1 / 2`, `ksPsi 3 ρ = h(ρ) / 2 - ksGamma ρ` [Saglam2027, Appendix A]:
on `(0, 1 / 2)` the closed-form parameter `t = √(ρ / (2 - 3 ρ)) ∈ (0, 1)` solves `ksParam 3 t = ρ`,
while `ρ = 0` and `ρ = 1 / 2` follow as the `t → 0⁺` and `t → 1⁻` infima. -/
theorem ksPsi_three_eq {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) :
    ksPsi 3 ρ = binEntropy ρ / 2 - ksGamma ρ := by
  have havg3 (t : ℝ) : ((1 + t) ^ (3 : ℝ) + (1 - t) ^ (3 : ℝ)) / 2 = 1 + 3 * t ^ 2 := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast, rpow_natCast]
    ring
  have hsInf {ρ c : ℝ} (hlb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, c ≤ ksMomentExp 3 ρ t)
      (hub : ∀ ε > 0, ∃ t ∈ Set.Ioo (0 : ℝ) 1, ksMomentExp 3 ρ t ≤ c + ε) : ksPsi 3 ρ = c := by
    rw [ksPsi]
    exact le_antisymm (le_of_forall_pos_le_add fun ε hε =>
      let ⟨t, ht, hle⟩ := hub ε hε
      le_trans (csInf_le ⟨c, fun _ ⟨x, hx, h⟩ => h ▸ hlb x hx⟩ ⟨t, ht, rfl⟩) hle)
      (le_csInf ⟨ksMomentExp 3 ρ (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
        fun _ ⟨x, hx, h⟩ => h ▸ hlb x hx)
  rcases hρ0.eq_or_lt with rfl | hρ0
  · rw [show binEntropy 0 / 2 - ksGamma 0 = 0 by norm_num [ksGamma]]
    refine hsInf (fun t _ => ?_) fun ε hε => ?_
    · rw [ksMomentExp, havg3, binEntropy_zero]
      simpa only [mul_zero, sub_zero, zero_mul] using log_nonneg (by nlinarith : 1 ≤ 1 + 3 * t ^ 2)
    · set t := min (1 / 2) (ε / 3)
      have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
      refine ⟨t, ⟨ht0, (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
      rw [ksMomentExp, havg3, binEntropy_zero]
      nlinarith [log_le_sub_one_of_pos (show 0 < 1 + 3 * t ^ 2 by positivity),
        min_le_left (1 / 2) (ε / 3), min_le_right (1 / 2) (ε / 3)]
  rcases hρ.eq_or_lt with rfl | hρ
  · have hHhalf : binEntropy (1 / 2) = log 2 := by rw [one_div, binEntropy_two_inv]
    rw [show binEntropy (1 / 2) / 2 - ksGamma (1 / 2) = log 2 / 2 by
      rw [hHhalf, ksGamma]
      norm_num
      real_log]
    refine hsInf (fun t ht => ?_) fun ε hε => ?_
    · rw [ksMomentExp, havg3, hHhalf]
      have hs : 0 < √t := sqrt_pos.2 ht.1
      have ht_eq : t = √t ^ 2 := (sq_sqrt ht.1.le).symm
      have hamgm : 4 * √t ^ 3 ≤ 1 + 3 * t ^ 2 := by
        nth_rw 2 [ht_eq]
        nlinarith [mul_nonneg (sq_nonneg (√t - 1)) (show 0 ≤ 3 * √t ^ 2 + 2 * √t + 1 by positivity)]
      real_log [hamgm, ht_eq]
    · set t := (1 + ε / 2)⁻¹
      have ht1 : t < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      refine ⟨t, ⟨by positivity, ht1⟩, ?_⟩
      rw [ksMomentExp, havg3, hHhalf]
      have h1 : log (1 + 3 * t ^ 2) ≤ 2 * log 2 := by
        real_log [show 1 + 3 * t ^ 2 ≤ 4 by nlinarith [show 0 < t by positivity]]
      linarith [show -log t = log (1 + ε / 2) by simp [t],
        log_le_sub_one_of_pos (show 0 < 1 + ε / 2 by linarith)]
  have h23 : 0 < 2 - 3 * ρ := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  set t := √(ρ / (2 - 3 * ρ)) with htdef
  have ht2 : t ^ 2 = ρ / (2 - 3 * ρ) := sq_sqrt (by positivity)
  have ht0 : 0 < t := sqrt_pos.2 (by positivity)
  have ht1 : t < 1 := by
    simpa only [htdef, sqrt_lt' one_pos, one_pow, div_lt_one h23] using
      (show ρ < 2 - 3 * ρ by linarith)
  have havg_eq : 1 + 3 * t ^ 2 = 2 / (2 - 3 * ρ) := by
    rw [ht2]
    field_simp [h23.ne']
    ring
  have hparam : ksParam 3 t = ρ := by
    rw [ksParam, show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, rpow_natCast, rpow_natCast,
      show t * ((1 + t) ^ 2 - (1 - t) ^ 2) = 4 * t ^ 2 by ring,
      ((div_eq_iff two_ne_zero).1 (havg3 t)).trans (mul_comm _ 2), havg_eq, ht2]
    real_log
  rw [ksPsi_eq_ksMomentExp (by norm_num) ⟨ht0, ht1⟩ hparam, ksMomentExp, havg3, havg_eq,
    binEntropy_eq, ksGamma]
  real_log [ht2]

end Exponents

/-! ### Two-point concavity inequality -/

section TwoPoint

/-- Core algebraic inequality behind concavity of `v ↦ (((1 + √v)^p + (1 - √v)^p)/2)^(2/p)`:
for `p ≥ 2` and `0 < r < 1`, `(p - 2) (1 - r ^ 2) r ^ (p - 2) ≤ (1 + r ^ p) (1 - r ^ (p - 2))`. -/
private theorem sub_two_mul_rpow_le {p r : ℝ} (hp : 2 ≤ p) (hr0 : 0 < r) (hr1 : r < 1) :
    (p - 2) * (1 - r ^ 2) * r ^ (p - 2) ≤ (1 + r ^ p) * (1 - r ^ (p - 2)) := by
  let f : ℝ → ℝ := fun x => x ^ (p - 1) - x ^ (1 - p) + (p - 1) * (x⁻¹ - x)
  have hd : ∀ x ∈ Set.Icc r 1,
      HasDerivAt f ((p - 1) * (1 - x ^ (p - 2)) * (x ^ (-p) - 1)) x := fun x hx => by
    have hx0 : 0 < x := hr0.trans_le hx.1
    refine (((hasDerivAt_rpow_const (p := p - 1) (Or.inl hx0.ne')).sub
      (hasDerivAt_rpow_const (p := 1 - p) (Or.inl hx0.ne'))).add
      (((hasDerivAt_inv hx0.ne').sub (hasDerivAt_id x)).const_mul (p - 1))).congr_deriv ?_
    have hmul : x ^ (p - 2) * x ^ (-p) = (x ^ 2)⁻¹ := by real_log
    rw [show p - 1 - 1 = p - 2 by ring, show 1 - p - 1 = -p by ring]
    linear_combination (p - 1) * hmul
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hr1
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Set.Ioo_subset_Icc_self hx))
  have hc0 : 0 < c := hr0.trans hc.1
  have hfr : f r ≤ 0 := by
    have hnn : 0 ≤ (p - 1) * (1 - c ^ (p - 2)) * (c ^ (-p) - 1) :=
      mul_nonneg (mul_nonneg (by linarith)
        (sub_nonneg.2 (rpow_le_one hc0.le hc.2.le (by linarith))))
        (sub_nonneg.2 (by
          simpa only [one_rpow] using rpow_le_rpow_of_nonpos hc0 hc.2.le (by linarith)))
    have := (le_div_iff₀ (sub_pos.2 hr1)).1 (hslope ▸ hnn)
    simp only [f, one_rpow, inv_one, sub_self, mul_zero, add_zero] at this
    linarith
  have hexp : (1 + r ^ p) * (1 - r ^ (p - 2)) - (p - 2) * (1 - r ^ 2) * r ^ (p - 2) =
      -(r ^ (p - 1) * f r) := by
    dsimp only [f]
    linear_combination -(by real_log : r ^ (p - 1) * r ^ (1 - p) = 1) +
      (by real_log : r ^ (p - 1) * r ^ (p - 1) = r ^ p * r ^ (p - 2)) +
      (p - 1) * (by real_log : r ^ (p - 1) * r⁻¹ = r ^ (p - 2)) +
      (p - 1) * rpow_eq_mul_rpow_sub_one hr0 p +
      (p - 2) * (by real_log : r ^ 2 * r ^ (p - 2) = r ^ p)
  linarith [mul_nonpos_of_nonneg_of_nonpos (rpow_nonneg hr0.le (p - 1)) hfr]

/-- Slope function `φ_p(u) = (1 / (2 u)) (((1 + u)^p + (1 - u)^p) / 2)^(2/p - 1) *
((1 + u)^(p - 1) - (1 - u)^(p - 1))`, equal to `d/dv [G_p(v)]` at `v = u ^ 2`. -/
private noncomputable def ksSlope (p u : ℝ) : ℝ :=
  (((1 + u) ^ p + (1 - u) ^ p) / 2) ^ (2 / p - 1) * ((1 + u) ^ (p - 1) - (1 - u) ^ (p - 1)) /
    (2 * u)

/-- `ksSlope p` is antitone on `(0, 1]`: in `r = (1 - u) / (1 + u) ∈ [0, 1)`,
`ksSlope p u = 2 ^ (1 - 2 / p) * (1 + r ^ p) ^ (2 / p - 1) * (1 - r ^ (p - 1)) / (1 - r)`, whose
log-derivative numerator is `(1 + r ^ p) (1 - r ^ (p - 2)) - (p - 2) (1 - r ^ 2) r ^ (p - 2) ≥ 0`.
-/
private theorem antitoneOn_ksSlope {p : ℝ} (hp : 2 ≤ p) : AntitoneOn (ksSlope p) (Set.Ioc 0 1) := by
  have hp0 : 0 < p := by linarith
  let g : ℝ → ℝ := fun r => (2 / p - 1) * log (1 + r ^ p) + log (1 - r ^ (p - 1)) - log (1 - r)
  have h1p : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < 1 + r ^ p := fun r hr =>
    add_pos_of_pos_of_nonneg one_pos (rpow_nonneg hr.1 p)
  have h1m : ∀ r ∈ Set.Ico (0 : ℝ) 1, 0 < 1 - r ^ (p - 1) := fun r hr =>
    sub_pos.2 (rpow_lt_one hr.1 hr.2 (by linarith))
  have hdg : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g
      ((2 / p - 1) * (p * r ^ (p - 1) / (1 + r ^ p)) +
        -((p - 1) * r ^ (p - 1 - 1)) / (1 - r ^ (p - 1)) - (-1 / (1 - r))) r := fun r hr =>
    ((((hasDerivAt_rpow_const (p := p) (Or.inl hr.1.ne')).const_add 1).log
        (h1p r ⟨hr.1.le, hr.2⟩).ne').const_mul (2 / p - 1)).add
      (((hasDerivAt_rpow_const (p := p - 1) (Or.inl hr.1.ne')).const_sub 1).log
        (h1m r ⟨hr.1.le, hr.2⟩).ne') |>.sub
      (((hasDerivAt_id r).const_sub 1).log (show 1 - r ≠ 0 by linarith [hr.2]))
  have hg_mono : MonotoneOn g (Set.Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
      (((continuousOn_const.mul ((continuousOn_const.add
          (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith))).log
          fun r hr => (h1p r hr).ne')).add
        ((continuousOn_const.sub (continuousOn_id.rpow_const fun _ _ => Or.inr (by linarith))).log
          fun r hr => (h1m r hr).ne')).sub
        ((continuousOn_const.sub continuousOn_id).log fun r hr =>
          show 1 - r ≠ 0 by linarith [hr.2]))
      (fun r hr =>
        (hdg r (interior_Ico (a := (0 : ℝ)) (b := 1) ▸ hr)).differentiableAt.differentiableWithinAt)
      fun r hr => ?_
    rw [interior_Ico] at hr
    rw [(hdg r hr).deriv, show p - 1 - 1 = p - 2 by ring]
    have hr0 : 0 < r := hr.1
    have h1pr : 0 < 1 + r ^ p := h1p r ⟨hr0.le, hr.2⟩
    have h1mrp : 0 < 1 - r ^ (p - 1) := h1m r ⟨hr0.le, hr.2⟩
    have h1mr : 0 < 1 - r := by linarith [hr.2]
    rw [show (2 / p - 1) * (p * r ^ (p - 1) / (1 + r ^ p)) +
        -((p - 1) * r ^ (p - 2)) / (1 - r ^ (p - 1)) - (-1 / (1 - r)) =
        ((1 + r ^ p) * (1 - r ^ (p - 2)) - (p - 2) * (1 - r ^ 2) * r ^ (p - 2)) /
          ((1 + r ^ p) * (1 - r ^ (p - 1)) * (1 - r)) by
      field_simp [hp0.ne', h1pr.ne', h1mrp.ne', h1mr.ne']
      rw [show r ^ (p - 1) = r * r ^ (p - 2) by real_log,
        show r ^ p = r ^ 2 * r ^ (p - 2) by real_log]
      ring]
    exact div_nonneg (sub_nonneg.2 (sub_two_mul_rpow_le hp hr0 hr.2)) (by positivity)
  have hrep : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      ksSlope p u = (2 : ℝ) ^ (1 - 2 / p) * exp (g ((1 - u) / (1 + u))) := by
    intro u hu
    have h1u : 0 < 1 + u := by linarith [hu.1]
    set r := (1 - u) / (1 + u) with hrdef
    have hr0 : 0 ≤ r := div_nonneg (by linarith [hu.2]) h1u.le
    have hr1 : r < 1 := (div_lt_one h1u).2 (by linarith [hu.1])
    have h1mr : 1 - u = r * (1 + u) := by rw [hrdef, div_mul_cancel₀ _ h1u.ne']
    have h1pr : 0 < 1 + r ^ p := h1p r ⟨hr0, hr1⟩
    have h1mrp : 0 < 1 - r ^ (p - 1) := h1m r ⟨hr0, hr1⟩
    dsimp only [ksSlope, g]
    rw [h1mr, mul_rpow hr0 h1u.le, mul_rpow hr0 h1u.le,
      show 2 * u = (1 + u) * (1 - r) by linarith [h1mr],
      mul_comm (r ^ p), ← mul_one_add, mul_comm (r ^ (p - 1)), ← mul_one_sub]
    real_log
  intro u₁ hu₁ u₂ hu₂ hle
  rw [hrep u₁ hu₁, hrep u₂ hu₂]
  have hrmem {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) 1) : (1 - u) / (1 + u) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hu.2]) (by linarith [hu.1]),
     (div_lt_one (by linarith [hu.1])).2 (by linarith [hu.1])⟩
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.2 (hg_mono (hrmem hu₂) (hrmem hu₁)
      (strictAntiOn_cayley.antitoneOn hu₁.1.le hu₂.1.le hle)))
    (rpow_nonneg zero_le_two _)

/-- **Two-point tangent inequality**: for `p ≥ 2`, `t ∈ (0, 1)`, and all `a, b : ℝ`,
`((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) ≤ h_p(t) ^ (2 / p) ((1 - x) a ^ 2 + (x / t ^ 2) b ^ 2)`
where `h_p(t) = ((1 + t) ^ p + (1 - t) ^ p) / 2` and `x = ksParam p t`. -/
theorem two_point_tangent_le {p t : ℝ} (hp : 2 ≤ p) (ht0 : 0 < t) (ht1 : t < 1)
    (a b : ℝ) :
    ((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) ≤
      (((1 + t) ^ p + (1 - t) ^ p) / 2) ^ (2 / p) *
        ((1 - ksParam p t) * a ^ 2 + (ksParam p t / t ^ 2) * b ^ 2) := by
  have hp0 : 0 < p := by linarith
  set h := ((1 + t) ^ p + (1 - t) ^ p) / 2
  have hh : 0 < h :=
    div_pos (add_pos (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos (by linarith) _)) two_pos
  set c₀ := h ^ (2 / p) * (1 - ksParam p t)
  set c₁ := h ^ (2 / p) * (ksParam p t / t ^ 2)
  have hc01 : c₀ ≤ c₁ :=
    mul_le_mul_of_nonneg_left (one_sub_ksParam_le_ksParam_div_sq hp ht0 ht1) (rpow_nonneg hh.le _)
  have hc1_eq : c₁ = ksSlope p t := by
    dsimp only [c₁]
    rw [ksParam, ksSlope, rpow_eq_mul_rpow_sub_one hh (2 / p)]
    dsimp only [h]
    field_simp [show (1 + t) ^ p + (1 - t) ^ p ≠ 0 from
      (add_pos (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos (by linarith) _)).ne', ht0.ne']
  suffices hle : ∀ x y : ℝ, |y| ≤ |x| →
      ((|x + y| ^ p + |x - y| ^ p) / 2) ^ (2 / p) ≤ c₀ * x ^ 2 + c₁ * y ^ 2 by
    rcases le_total |b| |a| with hba | hab
    · exact (hle a b hba).trans_eq (by dsimp only [c₀, c₁, h]; ring)
    · have hswap := hle b a hab
      rw [add_comm b a, ← abs_neg (b - a), neg_sub] at hswap
      exact hswap.trans (by dsimp only [c₀, c₁, h]; nlinarith [sq_le_sq.2 hab])
  intro x y hyx
  by_cases hx : x = 0
  · simp [hx, abs_eq_zero.1 (le_antisymm (by simpa [hx] using hyx) (abs_nonneg y)),
      zero_rpow hp0.ne', zero_rpow (show 2 / p ≠ 0 by positivity)]
  have hx0 : 0 < |x| := abs_pos.2 hx
  set u := |y| / |x| with hudef
  have hu0 : 0 ≤ u := div_nonneg (abs_nonneg y) hx0.le
  have hu1 : u ≤ 1 := (div_le_one hx0).2 hyx
  rw [show ((|x + y| ^ p + |x - y| ^ p) / 2) ^ (2 / p) =
      x ^ 2 * (((1 + u) ^ p + (1 - u) ^ p) / 2) ^ (2 / p) by
    rw [abs_add_rpow_add_abs_sub_rpow hyx p,
      show |x| + |y| = |x| * (1 + u) by rw [mul_add, mul_one, mul_div_cancel₀ _ hx0.ne'],
      show |x| - |y| = |x| * (1 - u) by rw [mul_sub, mul_one, mul_div_cancel₀ _ hx0.ne'],
      mul_rpow hx0.le (by linarith), mul_rpow hx0.le (by linarith), ← mul_add, mul_div_assoc,
      mul_rpow (rpow_nonneg hx0.le p) (by positivity), ← rpow_mul hx0.le,
      mul_div_cancel₀ 2 hp0.ne', rpow_two, sq_abs],
    show c₀ * x ^ 2 + c₁ * y ^ 2 = x ^ 2 * (c₀ + c₁ * u ^ 2) by
      rw [hudef, div_pow, sq_abs, sq_abs, mul_add, mul_left_comm (x ^ 2) c₁,
        mul_div_cancel₀ _ (pow_ne_zero 2 hx), mul_comm c₀]]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg x)
  let D : ℝ → ℝ := fun z => (((1 + z) ^ p + (1 - z) ^ p) / 2) ^ (2 / p) - (c₀ + c₁ * z ^ 2)
  have hDt : D t = 0 := by
    simp only [D, c₀, c₁, h, mul_assoc, div_mul_cancel₀ _ (sq_pos_of_pos ht0).ne']
    ring
  have hDcont : ContinuousOn D (Set.Icc 0 1) :=
    ((((continuousOn_const.add continuousOn_id).rpow_const fun _ _ => Or.inr (by linarith)).add
      ((continuousOn_const.sub continuousOn_id).rpow_const
        fun _ _ => Or.inr (by linarith))).div_const 2 |>.rpow_const
      fun _ _ => Or.inr (by positivity)).sub
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_pow 2)))
  have hDderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt D (2 * z * (ksSlope p z - ksSlope p t)) z := fun z hz => by
    refine (((((hasDerivAt_one_add_rpow p (by linarith [hz.1])).add
      (hasDerivAt_one_sub_rpow p hz.2)).div_const 2).rpow_const (p := 2 / p)
        (Or.inl (div_pos (add_pos (rpow_pos_of_pos (by linarith [hz.1]) p)
          (rpow_pos_of_pos (by linarith [hz.2]) p)) two_pos).ne')).sub
      (((hasDerivAt_pow 2 z).const_mul c₁).const_add c₀)).congr_deriv ?_
    simp only [Pi.add_apply, Nat.cast_ofNat, hc1_eq, ksSlope]
    field_simp [hp0.ne', hz.1.ne', ht0.ne']
    ring
  have hmin := isMinOn_of_hasDerivAt_sign (f := fun z => -D z)
    (f' := fun z => -(2 * z * (ksSlope p z - ksSlope p t))) ⟨ht0, ht1⟩ ⟨hu0, hu1⟩
    (hDcont.neg.mono (Set.uIcc_subset_Icc ⟨ht0.le, ht1.le⟩ ⟨hu0, hu1⟩))
    (fun z hz => (hDderiv z hz).neg)
    (fun z hz => neg_nonpos.2 (mul_nonneg (by linarith [hz.1])
      (sub_nonneg.2 (antitoneOn_ksSlope hp ⟨hz.1, (hz.2.trans ht1).le⟩ ⟨ht0, ht1.le⟩ hz.2.le))))
    (fun z hz => neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht0, hz.1])
      (sub_nonpos.2 (antitoneOn_ksSlope hp ⟨ht0, ht1.le⟩ ⟨ht0.trans hz.1, hz.2.le⟩ hz.1.le))))
  linarith [show D u = (((1 + u) ^ p + (1 - u) ^ p) / 2) ^ (2 / p) - (c₀ + c₁ * u ^ 2) from rfl]

end TwoPoint

/-! ### Weighted Fourier `L^2`-to-`L^p` tensorization -/

section Tensorization

/-- `L^q` Minkowski inequality for uniform averages (`q ≥ 1`). -/
private theorem expect_add_rpow_le {α : Type*} [Fintype α] [Nonempty α] {q : ℝ} (hq : 1 ≤ q)
    {u v : α → ℝ} (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x) :
    (𝔼 x, (u x + v x) ^ q) ^ q⁻¹ ≤ (𝔼 x, u x ^ q) ^ q⁻¹ + (𝔼 x, v x ^ q) ^ q⁻¹ := by
  have hmink := Real.Lp_add_le (s := Finset.univ) (f := u) (g := v) hq
  simp only [abs_of_nonneg (hu _), abs_of_nonneg (hv _), abs_of_nonneg (add_nonneg (hu _) (hv _)),
    one_div] at hmink
  have hrew {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) :
      (𝔼 x, w x ^ q) ^ q⁻¹ = (∑ x, w x ^ q) ^ q⁻¹ / (Fintype.card α : ℝ) ^ q⁻¹ := by
    rw [Fintype.expect_eq_sum_div_card,
      div_rpow (sum_nonneg fun x _ => rpow_nonneg (hw x) q) (Nat.cast_nonneg _)]
  rw [hrew (fun x => add_nonneg (hu x) (hv x)), hrew hu, hrew hv, ← add_div]
  exact div_le_div_of_nonneg_right hmink (by positivity)

/-- Splitting Fourier coefficients of `f : (Fin (n + 1) → Bool) → ℝ` along coordinate `0`. -/
private theorem fourierCoeff_cons_split {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    let g₀ : (Fin n → Bool) → ℝ := fun y => (f (Fin.cons false y) + f (Fin.cons true y)) / 2
    let g₁ : (Fin n → Bool) → ℝ := fun y => (f (Fin.cons false y) - f (Fin.cons true y)) / 2
    (∀ S : Finset (Fin n), fourierCoeff f (S.map (Fin.succEmb n)) = fourierCoeff g₀ S) ∧
    (∀ S : Finset (Fin n),
      fourierCoeff f (insert 0 (S.map (Fin.succEmb n))) = fourierCoeff g₁ S) := by
  intro g₀ g₁
  have hchi0 (S : Finset (Fin n)) (b : Bool) (y : Fin n → Bool) :
      chi ℝ (S.map (Fin.succEmb n)) (Fin.cons b y) = chi ℝ S y := by
    simp [chi, prod_map]
  refine ⟨fun S => ?_, fun S => ?_⟩
  · rw [fourierCoeff, Fin.expect_univ_cons_bool]
    simp only [hchi0, fourierCoeff, g₀, ← expect_add_distrib, expect_div]
    exact expect_congr rfl fun y _ => by ring
  · have hchi1 (b : Bool) (y : Fin n → Bool) :
        chi ℝ (insert 0 (S.map (Fin.succEmb n))) (Fin.cons b y) =
          (-1 : ℝ) ^ b.toNat * chi ℝ S y := by
      rw [chi, prod_insert (by simp), Fin.cons_zero]
      exact congrArg _ (hchi0 S b y)
    rw [fourierCoeff, Fin.expect_univ_cons_bool]
    simp only [hchi1, Bool.toNat_false, pow_zero, one_mul, Bool.toNat_true, pow_one,
      fourierCoeff, g₁, ← expect_add_distrib, expect_div]
    exact expect_congr rfl fun y _ => by ring

/-- Rewriting `lpNorm p g ^ 2` as an `(p / 2)⁻¹`-power for Minkowski tensorization. -/
private lemma lpNorm_sq_eq {α : Type*} [Fintype α] [DecidableEq α] {p : ℝ} (g : (α → Bool) → ℝ) :
    lpNorm p g ^ 2 = (𝔼 x, |g x| ^ p) ^ (p / 2)⁻¹ := by
  rw [lpNorm, ← rpow_natCast, ← rpow_mul (expect_abs_rpow_nonneg p g), Nat.cast_ofNat,
    inv_div, div_eq_inv_mul, mul_comm]

/-- Weighted Fourier `L^2`-to-`L^p` tensorization on `Fin n → Bool`. -/
private theorem lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq_fin {p c₀ c₁ : ℝ} (hp : 2 ≤ p)
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁)
    (h1 : ∀ a b : ℝ, ((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) ≤ c₀ * a ^ 2 + c₁ * b ^ 2) :
    ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
      lpNorm p f ^ 2 ≤ ∑ S : Finset (Fin n), c₀ ^ (n - #S) * c₁ ^ #S * fourierCoeff f S ^ 2
  | 0, f => by
    have hconst : f = fun _ => f Fin.elim0 := funext fun x => congrArg f (Subsingleton.elim x _)
    rw [lpNorm_of_isEmpty (by linarith) f Fin.elim0, sq_abs, Finset.univ_unique, sum_singleton,
      Subsingleton.elim (default : Finset (Fin 0)) ∅, fourierCoeff, hconst]
    simp
  | n + 1, f => by
    have hp0 : 0 < p := by linarith
    let g₀ : (Fin n → Bool) → ℝ := fun y => (f (Fin.cons false y) + f (Fin.cons true y)) / 2
    let g₁ : (Fin n → Bool) → ℝ := fun y => (f (Fin.cons false y) - f (Fin.cons true y)) / 2
    have hpt (y : Fin n → Bool) :
        (|g₀ y + g₁ y| ^ p + |g₀ y - g₁ y| ^ p) / 2 ≤
          (c₀ * g₀ y ^ 2 + c₁ * g₁ y ^ 2) ^ (p / 2) := by
      have h := rpow_le_rpow (by positivity) (h1 (g₀ y) (g₁ y)) (by positivity : 0 ≤ p / 2)
      rwa [← rpow_mul (by positivity), div_mul_div_cancel₀ hp0.ne', div_self two_ne_zero,
        rpow_one] at h
    have hnorm : lpNorm p f ^ 2 ≤ c₀ * lpNorm p g₀ ^ 2 + c₁ * lpNorm p g₁ ^ 2 := by
      have hsplit : 𝔼 x, |f x| ^ p = 𝔼 y, (|g₀ y + g₁ y| ^ p + |g₀ y - g₁ y| ^ p) / 2 := by
        rw [Fin.expect_univ_cons_bool, ← expect_add_distrib, expect_div]
        exact expect_congr rfl fun y _ => by
          rw [show f (Fin.cons false y) = g₀ y + g₁ y by ring,
            show f (Fin.cons true y) = g₀ y - g₁ y by ring]
      have hterm {c : ℝ} (g : (Fin n → Bool) → ℝ) (hc : 0 ≤ c) :
          (𝔼 y, (c * g y ^ 2) ^ (p / 2)) ^ (p / 2)⁻¹ = c * lpNorm p g ^ 2 := by
        simp_rw [mul_rpow hc (sq_nonneg _), ← sq_abs (g _), ← rpow_natCast |g _| 2,
          ← rpow_mul (abs_nonneg _), Nat.cast_ofNat, mul_div_cancel₀ p two_ne_zero, ← mul_expect]
        rw [mul_rpow (rpow_nonneg hc _) (expect_abs_rpow_nonneg p g),
          rpow_rpow_inv hc (by positivity), lpNorm_sq_eq]
      rw [lpNorm_sq_eq, hsplit, ← hterm g₀ hc₀, ← hterm g₁ hc₁]
      exact (rpow_le_rpow (expect_nonneg fun _ _ => by positivity)
        (expect_le_expect fun y _ => hpt y) (by positivity)).trans
        (expect_add_rpow_le (by linarith) (fun _ => by positivity) (fun _ => by positivity))
    obtain ⟨hfc0, hfc1⟩ := fourierCoeff_cons_split f
    have hnot0 : (univ.filter fun T : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ T) =
        univ.image (Finset.map (Fin.succEmb n)) := by
      ext T
      simp only [mem_filter, mem_univ, true_and, mem_image]
      exact ⟨fun h0 => ⟨T.preimage Fin.succ (Fin.succ_injective n).injOn,
        Finset.ext (Fin.cases (by simp [h0]) fun _ => by simp)⟩, fun ⟨_, h⟩ => h ▸ by simp⟩
    refine (hnorm.trans (add_le_add
      (mul_le_mul_of_nonneg_left (lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq_fin hp hc₀ hc₁ h1 n g₀)
        hc₀)
      (mul_le_mul_of_nonneg_left (lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq_fin hp hc₀ hc₁ h1 n g₁)
        hc₁))).trans_eq ?_
    symm
    rw [← sum_filter_add_sum_filter_not univ
      (fun T : Finset (Fin (n + 1)) => (0 : Fin (n + 1)) ∉ T)]
    simp_rw [not_not]
    rw [sum_filter_mem_eq_sum_filter_notMem (0 : Fin (n + 1)), hnot0,
      sum_image (fun _ _ _ _ h => map_injective _ h),
      sum_image (fun _ _ _ _ h => map_injective _ h), mul_sum, mul_sum]
    congr 1 <;> refine sum_congr rfl fun S _ => ?_
    · rw [hfc0 S, card_map, Nat.sub_add_comm ((card_le_univ S).trans_eq (by simp)), pow_succ]
      ring
    · rw [hfc1 S, card_insert_of_notMem (by simp), card_map, Nat.add_sub_add_right, pow_succ]
      ring

/-- **Weighted Fourier `L^2`-to-`L^p` tensorization**: for `p ≥ 2`, any two-point inequality
`((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) ≤ c₀ a ^ 2 + c₁ b ^ 2` tensorizes across the
`n`-dimensional Boolean cube to `‖f‖_p ^ 2 ≤ ∑_S c₀ ^ (n - |S|) c₁ ^ |S| f̂(S) ^ 2`. -/
theorem lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p c₀ c₁ : ℝ} (hp : 2 ≤ p)
    (h1 : ∀ a b : ℝ, ((|a + b| ^ p + |a - b| ^ p) / 2) ^ (2 / p) ≤ c₀ * a ^ 2 + c₁ * b ^ 2)
    (f : (ι → Bool) → ℝ) :
    lpNorm p f ^ 2 ≤
      ∑ S : Finset ι, c₀ ^ (Fintype.card ι - #S) * c₁ ^ #S * fourierCoeff f S ^ 2 := by
  have hc₀ : 0 ≤ c₀ := by simpa using (rpow_nonneg (by positivity) (2 / p)).trans (h1 1 0)
  have hc₁ : 0 ≤ c₁ := by simpa using (rpow_nonneg (by positivity) (2 / p)).trans (h1 0 1)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ((lpNorm_comp_arrowCongr e.symm p f) ▸
    lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq_fin hp hc₀ hc₁ h1 (Fintype.card ι)
      (fun x => f fun i => x (e i))).trans_eq ?_
  refine sum_bij (fun S _ => S.map e.symm.toEmbedding) (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => map_injective _ h)
    (fun T _ => ⟨T.map e.toEmbedding, mem_univ _, by ext i; simp⟩) fun S _ => ?_
  rw [card_map]
  congr 2
  simpa only [Finset.map_eq_image, Equiv.symm_symm] using fourierCoeff_comp_arrowCongr e.symm f S

end Tensorization

/-! ### Kirshner–Samorodnitsky moment bound (Corollary 1.4) -/

section MomentBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Parametric Kirshner–Samorodnitsky moment bound**: for every `p ≥ 2`, every `t ∈ (0, 1)`,
every `w ≤ |ι|`, and every `f ∈ lowDegree ℝ ι w`,
`𝔼 |f| ^ p ≤ (𝔼 f ^ 2) ^ (p / 2) exp (|ι| · ksMomentExp p (w / |ι|) t)`. -/
theorem expect_abs_rpow_le_exp_ksMomentExp_of_lowDegree {p t : ℝ} (hp : 2 ≤ p) (ht0 : 0 < t)
    (ht1 : t < 1) {w : ℕ} (hwn : w ≤ Fintype.card ι) {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι w) :
    𝔼 x, |f x| ^ p ≤
      (𝔼 x, f x ^ 2) ^ (p / 2) * exp (Fintype.card ι * ksMomentExp p (w / Fintype.card ι) t) := by
  have hp0 : 0 < p := by linarith
  set n := Fintype.card ι
  set h := ((1 + t) ^ p + (1 - t) ^ p) / 2
  set x := ksParam p t
  have hh : 0 < h :=
    div_pos (add_pos (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos (by linarith) _)) two_pos
  obtain ⟨hx0, hx1⟩ := ksParam_mem_Ioo hp ht0 ht1
  have h1x : 0 < 1 - x := by linarith
  set c₀ := h ^ (2 / p) * (1 - x)
  set c₁ := h ^ (2 / p) * (x / t ^ 2)
  have hc₀ : 0 ≤ c₀ := by positivity
  have hc01 : c₀ ≤ c₁ :=
    mul_le_mul_of_nonneg_left (one_sub_ksParam_le_ksParam_div_sq hp ht0 ht1) (rpow_nonneg hh.le _)
  have h2 := lpNorm_sq_le_sum_pow_mul_fourierCoeff_sq (c₀ := c₀) (c₁ := c₁) hp
    (fun a b => (two_point_tangent_le hp ht0 ht1 a b).trans_eq (by dsimp only [c₀, c₁, h, x]; ring))
    f
  have hsum : ∑ S : Finset ι, c₀ ^ (n - #S) * c₁ ^ #S * fourierCoeff f S ^ 2 ≤
      c₀ ^ (n - w) * c₁ ^ w * (𝔼 y, f y ^ 2) := by
    rw [expect_sq_eq_sum_fourierCoeff_sq, mul_sum]
    refine sum_le_sum fun S _ => ?_
    by_cases hS : w < #S
    · simp [mem_lowDegree_iff_fourierCoeff_eq_zero.1 hf S hS]
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [show n - #S = (n - w) + (w - #S) by omega, pow_add, mul_right_comm,
        show c₁ ^ w = c₁ ^ #S * c₁ ^ (w - #S) by rw [← pow_add, Nat.add_sub_of_le (not_lt.1 hS)],
        ← mul_assoc]
      gcongr
  have hpow := rpow_le_rpow (sq_nonneg _) (h2.trans hsum) (by positivity : 0 ≤ p / 2)
  rw [lpNorm_sq_eq, rpow_inv_rpow (expect_abs_rpow_nonneg p f) (by positivity),
    mul_rpow (by positivity) (expect_nonneg fun _ _ => sq_nonneg _), mul_comm] at hpow
  refine hpow.trans (mul_le_mul_of_nonneg_left ?_
    (rpow_nonneg (expect_nonneg fun _ _ => sq_nonneg _) _))
  rcases Nat.eq_zero_or_pos n with hn0 | hn0
  · obtain rfl : w = 0 := by omega
    simp [hn0]
  · have hgibbs := Cslib.one_sub_pow_mul_pow_le_exp_neg_binEntropy hwn hx0.le (by linarith)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have hstep : c₀ ^ (n - w) * c₁ ^ w ≤
        (h ^ (2 / p)) ^ n * exp (-(n * binEntropy (w / n))) / t ^ (2 * w) := by
      dsimp only [c₀, c₁]
      rw [mul_pow, mul_pow, div_pow, ← pow_mul, mul_mul_mul_comm, ← pow_add,
        Nat.sub_add_cancel hwn, ← mul_div_assoc, ← mul_div_assoc]
      gcongr
    refine (rpow_le_rpow (by positivity) hstep (by positivity)).trans_eq ?_
    rw [ksMomentExp, show ((1 + t) ^ p + (1 - t) ^ p) / 2 = h from rfl]
    real_log

/-- **Kirshner–Samorodnitsky moment ratio bound** [KirshnerSamorodnitsky2021, Theorem 1.3 and
Corollary 1.4]: for every `p ≥ 2`, every `w` with `2 w ≤ |ι|`, and every polynomial
`f ∈ lowDegree ℝ ι w`, `𝔼 |f| ^ p ≤ (𝔼 f ^ 2) ^ (p / 2) exp (|ι| · ksPsi p (w / |ι|))`. -/
theorem expect_abs_rpow_le_of_lowDegree {p : ℝ} (hp : 2 ≤ p) {w : ℕ}
    (hwn : 2 * w ≤ Fintype.card ι) {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι w) :
    𝔼 x, |f x| ^ p ≤
      (𝔼 x, f x ^ 2) ^ (p / 2) * exp (Fintype.card ι * ksPsi p (w / Fintype.card ι)) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn0 | hn0
  · simpa only [hn0, Nat.cast_zero, zero_mul] using
      expect_abs_rpow_le_exp_ksMomentExp_of_lowDegree hp (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num) (by omega) hf
  set n := Fintype.card ι
  rcases (expect_nonneg fun x _ => sq_nonneg (f x)).eq_or_lt with hf0 | hfpos
  · have hf0' : 𝔼 x, f x ^ 2 = 0 := hf0.symm
    simpa only [hf0', zero_rpow (by positivity : p / 2 ≠ 0), zero_mul] using
      expect_abs_rpow_le_exp_ksMomentExp_of_lowDegree hp (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num) (by omega) hf
  rcases (expect_abs_rpow_nonneg p f).eq_or_lt with hEp0 | hEp
  · rw [← hEp0]
    positivity
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hinf : log ((𝔼 x, |f x| ^ p) / (𝔼 x, f x ^ 2) ^ (p / 2)) / n ≤ ksPsi p (w / n) :=
    le_csInf ⟨_, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩ fun _ ⟨t, ht, h⟩ => h ▸ by
      have hb := expect_abs_rpow_le_exp_ksMomentExp_of_lowDegree hp ht.1 ht.2 (by omega) hf
      real_log [hb]
  real_log [hinf]

/-- **Third-moment specialization** [KirshnerSamorodnitsky2021, Corollary 1.4 at `p = 3`]
[Saglam2027, Appendix A]: for `2 w ≤ |ι|` and `f ∈ lowDegree ℝ ι w`,
`𝔼 |f| ^ 3 ≤ (𝔼 f ^ 2) ^ (3 / 2) exp (|ι| (h(w / |ι|) / 2 - ksGamma (w / |ι|)))`. -/
theorem expect_abs_pow_three_le_of_lowDegree {w : ℕ} (hwn : 2 * w ≤ Fintype.card ι)
    {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι w) :
    𝔼 x, |f x| ^ 3 ≤
      (𝔼 x, f x ^ 2) ^ (3 / 2 : ℝ) *
        exp (Fintype.card ι *
          (binEntropy (w / Fintype.card ι) / 2 - ksGamma (w / Fintype.card ι))) := by
  have h := expect_abs_rpow_le_of_lowDegree (p := 3) (by norm_num) hwn hf
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hn0 | hn0
  · simpa only [hn0, Nat.cast_zero, zero_mul, show (3 : ℝ) = (3 : ℕ) by norm_num,
      rpow_natCast] using h
  · have hρ : (w : ℝ) / Fintype.card ι ≤ 1 / 2 :=
      (div_le_div_iff₀ (Nat.cast_pos.2 hn0) two_pos).2
        (by exact_mod_cast (by omega : w * 2 ≤ 1 * Fintype.card ι))
    rw [ksPsi_three_eq (by positivity) hρ] at h
    simpa only [show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast] using h

end MomentBound

/-! ### Kirshner–Samorodnitsky tail bound (Theorem 1.5) -/

section TailBound

/-- The larger quadratic root `r(ρ, z) = (1 - 2 ρ + √((1 - 2 ρ) ^ 2 - 4 z (1 - z))) / (2 (1 - z))`
entering `ksTailIntegrand ρ z = log (ksTailRoot ρ z)`. -/
private noncomputable def ksTailRoot (ρ z : ℝ) : ℝ :=
  (1 - 2 * ρ + √((1 - 2 * ρ) ^ 2 - 4 * z * (1 - z))) / (2 * (1 - z))

/-- The closed-form antiderivative
`Φ(ρ, y) = log 2 - (1 - ρ) log (1 + r) - ρ log (1 - r) + y log r` of `ksTailIntegrand ρ`. -/
private noncomputable def ksTailPhi (ρ y : ℝ) : ℝ :=
  log 2 - (1 - ρ) * log (1 + ksTailRoot ρ y) - ρ * log (1 - ksTailRoot ρ y) +
    y * log (ksTailRoot ρ y)

/-- Positivity of the tail-root discriminant strictly inside the integral region. -/
private lemma ksTailDisc_pos {ρ z : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2)
    (hz : z < 1 / 2 - √(ρ * (1 - ρ))) : 0 < (1 - 2 * ρ) ^ 2 - 4 * z * (1 - z) := by
  have hsq := pow_lt_pow_left₀ (show 2 * √(ρ * (1 - ρ)) < 1 - 2 * z by linarith)
    (by positivity) two_ne_zero
  rw [mul_pow, sq_sqrt (by nlinarith)] at hsq
  nlinarith

/-- Basic bounds and quadratic identity for `ksTailRoot ρ z` on
`0 ≤ z ≤ 1 / 2 - √(ρ (1 - ρ))`. -/
private theorem ksTailRoot_props {ρ z : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) (hz0 : 0 ≤ z)
    (hz : z ≤ 1 / 2 - √(ρ * (1 - ρ))) :
    0 ≤ (1 - 2 * ρ) ^ 2 - 4 * z * (1 - z) ∧
    0 < ksTailRoot ρ z ∧ ksTailRoot ρ z ≤ 1 - 2 * ρ ∧
    (1 - z) * ksTailRoot ρ z ^ 2 - (1 - 2 * ρ) * ksTailRoot ρ z + z = 0 := by
  have h1ρ : 0 < 1 - 2 * ρ := by linarith
  have hz_half : z ≤ 1 / 2 := hz.trans (sub_le_self _ (sqrt_nonneg _))
  have h1z : 0 < 1 - z := by linarith
  have hdisc : 0 ≤ (1 - 2 * ρ) ^ 2 - 4 * z * (1 - z) := by
    have hsq := pow_le_pow_left₀ (by positivity)
      (show 2 * √(ρ * (1 - ρ)) ≤ 1 - 2 * z by linarith) 2
    rw [mul_pow, sq_sqrt (by nlinarith)] at hsq
    nlinarith
  refine ⟨hdisc, div_pos (add_pos_of_pos_of_nonneg h1ρ (sqrt_nonneg _)) (mul_pos two_pos h1z),
    ?_, ?_⟩
  · rw [ksTailRoot, div_le_iff₀ (mul_pos two_pos h1z)]
    have hs : √((1 - 2 * ρ) ^ 2 - 4 * z * (1 - z)) ≤ (1 - 2 * ρ) * (1 - 2 * z) := by
      rw [sqrt_le_left (by nlinarith)]
      nlinarith [mul_nonneg (mul_nonneg hz0 h1z.le)
        (mul_nonneg hρ0.le (show 0 ≤ 1 - ρ by linarith))]
    linarith
  · have hsq := congrArg (· ^ 2) (show 2 * (1 - z) * ksTailRoot ρ z - (1 - 2 * ρ) =
        √((1 - 2 * ρ) ^ 2 - 4 * z * (1 - z)) by
      rw [ksTailRoot, mul_div_cancel₀ _ (mul_pos two_pos h1z).ne', add_sub_cancel_left])
    rw [sq_sqrt hdisc] at hsq
    nlinarith

/-- **Closed-form evaluation of `ksTailExponent`**: for `0 < ρ < 1 / 2` and
`0 ≤ y ≤ 1 / 2 - √(ρ (1 - ρ))`, `ksTailExponent ρ y = ksTailPhi ρ y`. -/
private theorem ksTailExponent_eq_ksTailPhi {ρ y : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2)
    (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2 - √(ρ * (1 - ρ))) :
    ksTailExponent ρ y = ksTailPhi ρ y := by
  have h1ρ : 0 < 1 - 2 * ρ := by linarith
  have h1ρ' : 0 < 1 - ρ := by linarith
  have hPhi0 : ksTailPhi ρ 0 = binEntropy ρ := by
    have hr0 : ksTailRoot ρ 0 = 1 - 2 * ρ := by simp [ksTailRoot, sqrt_sq h1ρ.le]
    rw [ksTailPhi, hr0, show 1 + (1 - 2 * ρ) = 2 * (1 - ρ) by ring,
      show 1 - (1 - 2 * ρ) = 2 * ρ by ring, binEntropy_eq]
    real_log
  have hprops {z : ℝ} (hz : z ∈ Set.Icc 0 y) := ksTailRoot_props hρ0 hρ hz.1 (hz.2.trans hy)
  have hr_cont : ContinuousOn (ksTailRoot ρ) (Set.Icc 0 y) :=
    (continuousOn_const.add (ContinuousOn.sqrt (by fun_prop))).div (by fun_prop) fun z hz => by
      linarith [(hz.2.trans hy).trans (sub_le_self _ (sqrt_nonneg _))]
  have hPhi_cont : ContinuousOn (ksTailPhi ρ) (Set.Icc 0 y) :=
    ((continuousOn_const.sub (continuousOn_const.mul ((continuousOn_const.add hr_cont).log
        fun z hz => (add_pos_of_pos_of_nonneg one_pos (hprops hz).2.1.le).ne'))).sub
      (continuousOn_const.mul ((continuousOn_const.sub hr_cont).log
        fun z hz => (sub_pos.2 ((hprops hz).2.2.1.trans_lt (by linarith))).ne'))).add
      (continuousOn_id.mul (hr_cont.log fun z hz => (hprops hz).2.1.ne'))
  have hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) y, HasDerivAt (ksTailPhi ρ) (ksTailIntegrand ρ z) z := by
    intro z hz
    have hz_lt : z < 1 / 2 - √(ρ * (1 - ρ)) := hz.2.trans_le hy
    obtain ⟨_, hrpos, hrle, hquad⟩ := ksTailRoot_props hρ0 hρ hz.1.le hz_lt.le
    have hr_diff : DifferentiableAt ℝ (ksTailRoot ρ) z := by
      unfold ksTailRoot
      refine DifferentiableAt.div ((differentiableAt_const _).add ?_) (by fun_prop)
        (by linarith [hz_lt.trans_le (sub_le_self _ (sqrt_nonneg _))])
      simp_rw [sqrt_eq_rpow]
      exact DifferentiableAt.rpow_const (by fun_prop) (Or.inl (ksTailDisc_pos hρ0 hρ hz_lt).ne')
    set r := ksTailRoot ρ z
    set r' := deriv (ksTailRoot ρ) z
    have hdr : HasDerivAt (ksTailRoot ρ) r' z := hr_diff.hasDerivAt
    refine ((((hasDerivAt_const z (log 2)).sub
        (((hdr.const_add 1).log (by linarith)).const_mul (1 - ρ))).sub
      (((hdr.const_sub 1).log (by linarith)).const_mul ρ)).add
      ((hasDerivAt_id z).mul (hdr.log hrpos.ne'))).congr_deriv ?_
    have hcoef : -((1 - ρ) / (1 + r)) + ρ / (1 - r) + z / r = 0 := by
      field_simp [show 1 + r ≠ 0 by linarith, show 1 - r ≠ 0 by linarith, hrpos.ne']
      linarith [hquad]
    change 0 - (1 - ρ) * (r' / (1 + r)) - ρ * (-r' / (1 - r)) + (1 * log r + z * (r' / r)) = log r
    linear_combination r' * hcoef
  rw [ksTailExponent, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy0 hPhi_cont hderiv
    ((hr_cont.log fun z hz => (hprops hz).2.1.ne').intervalIntegrable_of_Icc hy0), hPhi0]
  ring

/-- At `ρ = 0`, the tail exponent vanishes identically on `[0, 1 / 2]`. -/
theorem ksTailExponent_zero {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    ksTailExponent 0 y = 0 := by
  rw [ksTailExponent, binEntropy_zero, zero_add,
    intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
  intro z hz
  rw [Set.uIcc_of_le hy0] at hz
  rw [ksTailIntegrand, show (1 - 2 * (0 : ℝ)) ^ 2 - 4 * z * (1 - z) = (1 - 2 * z) ^ 2 by ring,
    sqrt_sq (by linarith [hz.2]), show 1 - 2 * (0 : ℝ) + (1 - 2 * z) = 2 * (1 - z) by ring,
    div_self (by linarith [hz.2]), log_one]

/-- Continuity of `ksTau` at the transition point `y = 1 / 2 - √(ρ (1 - ρ))`
[KirshnerSamorodnitsky2021, §2.1.2]: for `0 ≤ ρ ≤ 1 / 2`, the integral tail exponent agrees with
the Chebyshev branch `(log 2 + h(ρ) - h(y)) / 2`. -/
theorem ksTailExponent_half_sub_sqrt {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) :
    let y := 1 / 2 - √(ρ * (1 - ρ))
    ksTailExponent ρ y = (log 2 + binEntropy ρ - binEntropy y) / 2 := by
  intro y
  rcases hρ0.eq_or_lt with rfl | hρ0
  · simp [y, ksTailExponent_zero (by norm_num) (by norm_num : (2⁻¹ : ℝ) ≤ 1 / 2), one_div,
      binEntropy_two_inv]
  rcases hρ.eq_or_lt with rfl | hρ
  · have hy : y = 0 := by
      dsimp only [y]
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num), sub_self]
    rw [hy, ksTailExponent, intervalIntegral.integral_same, add_zero, one_div, binEntropy_two_inv,
      binEntropy_zero]
    ring
  have h1ρ : 0 < 1 - ρ := by linarith
  have hsq : √(ρ * (1 - ρ)) ^ 2 = ρ * (1 - ρ) := sq_sqrt (by positivity)
  have hy0 : 0 < y := sub_pos.2 ((sqrt_lt' (by norm_num)).2 (by nlinarith))
  have h1y : 0 < 1 - y := by
    dsimp only [y]
    linarith [sqrt_nonneg (ρ * (1 - ρ))]
  rw [ksTailExponent_eq_ksTailPhi hρ0 hρ hy0.le le_rfl]
  have hdisc0 : (1 - 2 * ρ) ^ 2 - 4 * y * (1 - y) = 0 := by
    dsimp only [y]
    linear_combination 4 * hsq
  have hr : ksTailRoot ρ y = (1 - 2 * ρ) / (2 * (1 - y)) := by
    rw [ksTailRoot, hdisc0, sqrt_zero, add_zero]
  have hsqs : ksTailRoot ρ y ^ 2 = y / (1 - y) ∧
      (1 + ksTailRoot ρ y) ^ 2 = 2 * (1 - ρ) / (1 - y) ∧
      (1 - ksTailRoot ρ y) ^ 2 = 2 * ρ / (1 - y) := by
    refine ⟨?_, ?_, ?_⟩ <;> rw [hr] <;> field_simp [h1y.ne'] <;> linarith [hdisc0]
  obtain ⟨_, hrpos, hrle, _⟩ := ksTailRoot_props hρ0 hρ hy0.le le_rfl
  have h1pr : 0 < 1 + ksTailRoot ρ y := by linarith
  have h1mr : 0 < 1 - ksTailRoot ρ y := by linarith
  rw [ksTailPhi, binEntropy_eq, binEntropy_eq]
  real_log [hsqs.1, hsqs.2.1, hsqs.2.2]

/-- **Legendre-duality realization of the tail exponent** [KirshnerSamorodnitsky2021, §2.1.4]:
for `0 < ρ < 1 / 2` and `0 < y < 1 / 2 - √(ρ (1 - ρ))`, there exist `p ≥ 2` and `t ∈ (0, 1)`
such that `ksMomentExp p ρ t = p * (ksTailExponent ρ y - h(ρ) / 2) + h(y) - log 2`. -/
theorem exists_ksMomentExp_eq_ksTailExponent {ρ y : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2)
    (hy0 : 0 < y) (hy : y < 1 / 2 - √(ρ * (1 - ρ))) :
    ∃ p ≥ 2, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      ksMomentExp p ρ t = p * (ksTailExponent ρ y - binEntropy ρ / 2) + binEntropy y - log 2 := by
  have hy_half : y < 1 / 2 := hy.trans_le (sub_le_self _ (sqrt_nonneg _))
  have h1y : 0 < 1 - y := by linarith
  have h1ρ : 0 < 1 - ρ := by linarith
  obtain ⟨_, hrpos, hrle, hquad⟩ := ksTailRoot_props hρ0 hρ hy0.le hy.le
  set r := ksTailRoot ρ y
  have hr1 : r < 1 := hrle.trans_lt (by linarith)
  have hr_gt_sqrt : y / (1 - y) < r ^ 2 := by
    have hpos_diff : 0 < 2 * (1 - y) * r - (1 - 2 * ρ) := by
      rw [show 2 * (1 - y) * r = 1 - 2 * ρ + √((1 - 2 * ρ) ^ 2 - 4 * y * (1 - y)) from
        mul_div_cancel₀ _ (by positivity)]
      linarith [sqrt_pos.2 (ksTailDisc_pos hρ0 hρ hy)]
    rw [div_lt_iff₀ h1y]
    nlinarith [hquad, mul_pos hrpos hpos_diff]
  have hlogr_pos : 0 < log (1 / r) := log_pos ((one_lt_div hrpos).2 hr1)
  set p := log ((1 - y) / y) / log (1 / r) with hpdef
  have hp2 : 2 ≤ p := by
    rw [hpdef, le_div_iff₀ hlogr_pos]
    have : 2 * log (1 / r) < log ((1 - y) / y) := by real_log [hr_gt_sqrt]
    linarith
  set t := (1 - r) / (1 + r) with htdef
  have h1r : 0 < 1 + r := by linarith
  have h1mr : 0 < 1 - r := by linarith
  have hplogr : p * log r = log y - log (1 - y) := by
    have hlogr : log (1 / r) = -log r := by real_log
    rw [hpdef, hlogr, div_neg, neg_mul, div_mul_cancel₀ _ (log_neg hrpos hr1).ne]
    real_log
  have hrp : r ^ p = y / (1 - y) := by real_log [hplogr]
  refine ⟨p, hp2, t, ⟨div_pos h1mr h1r, (div_lt_one h1r).2 (by linarith)⟩, ?_⟩
  have h1t : 1 + t = 2 / (1 + r) ∧ 1 - t = 2 * r / (1 + r) := by
    refine ⟨?_, ?_⟩ <;> rw [htdef] <;> field_simp [h1r.ne'] <;> ring
  have havg : ((1 + t) ^ p + (1 - t) ^ p) / 2 = 2 ^ (p - 1) / ((1 + r) ^ p * (1 - y)) := by
    rw [h1t.1, h1t.2, div_rpow zero_le_two h1r.le, div_rpow (by positivity) h1r.le,
      mul_rpow zero_le_two hrpos.le, hrp, rpow_eq_mul_rpow_sub_one two_pos p]
    field_simp [h1y.ne', show (1 + r) ^ p ≠ 0 by positivity]
    ring
  have hlogH : log (2 ^ (p - 1) / ((1 + r) ^ p * (1 - y))) =
      (p - 1) * log 2 - p * log (1 + r) - log (1 - y) := by real_log
  have hlogt : log ((1 - r) / (1 + r)) = log (1 - r) - log (1 + r) := by real_log
  rw [ksTailExponent_eq_ksTailPhi hρ0 hρ hy0.le hy.le, ksMomentExp, ksTailPhi, havg,
    binEntropy_eq y, htdef, hlogH, hlogt]
  linear_combination -y * hplogr

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Low-degree `L∞`/`L²` bound** [KirshnerSamorodnitsky2021, §1.2.2]: for every
`f ∈ lowDegree ℝ ι w` and every `x : ι → Bool`,
`|f x| ≤ √(∑_{j ≤ w} C(|ι|, j)) ‖f‖₂`, by Cauchy–Schwarz on the Fourier coefficients of degree at
most `w`. -/
theorem abs_le_sqrt_sum_choose_mul_lpNorm_two {w : ℕ} {f : (ι → Bool) → ℝ}
    (hf : f ∈ lowDegree ℝ ι w) (x : ι → Bool) :
    |f x| ≤ √(∑ j ∈ range (w + 1), ((Fintype.card ι).choose j : ℝ)) * lpNorm 2 f := by
  let W : Finset (Finset ι) := univ.filter fun S => #S ≤ w
  have hfexp : f x = ∑ S ∈ W, fourierCoeff f S * chi ℝ S x := by
    rw [← sum_fourierCoeff_mul_chi f x]
    exact (sum_subset (subset_univ W) fun S _ hSW => by
      rw [mem_lowDegree_iff_fourierCoeff_eq_zero.1 hf S (not_le.1 (by simpa [W] using hSW)),
        zero_mul]).symm
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt W (fun _ => (1 : ℝ)) (fun S => |fourierCoeff f S|)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hsum_sq : ∑ S ∈ W, fourierCoeff f S ^ 2 ≤ lpNorm 2 f ^ 2 := by
    rw [lpNorm_two_sq, expect_sq_eq_sum_fourierCoeff_sq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ W) fun _ _ _ => sq_nonneg _
  rw [show (∑ j ∈ range (w + 1), ((Fintype.card ι).choose j : ℝ)) = #W by
    exact_mod_cast (Finset.card_filter_card_le_eq_sum_choose (α := ι) w).symm]
  exact ((hfexp ▸ abs_sum_mul_chi_le W (fourierCoeff f) x).trans hcs).trans
    (mul_le_mul_of_nonneg_left ((sqrt_le_sqrt hsum_sq).trans_eq (sqrt_sq (lpNorm_nonneg 2 f)))
      (sqrt_nonneg _))

/-- Markov's inequality for `|f| ^ p` (`p > 0`): `Pr[T ≤ |f|] ≤ (𝔼 |f| ^ p) / T ^ p`. -/
private theorem dens_ge_le_div_rpow {f : (ι → Bool) → ℝ} {p T : ℝ} (hp : 0 < p) (hT : 0 < T) :
    (dens ({x : ι → Bool | T ≤ |f x|} : Finset _) : ℝ) ≤ (𝔼 x, |f x| ^ p) / T ^ p := by
  classical
  have hdens_le : (dens ({x : ι → Bool | T ≤ |f x|} : Finset _) : ℝ) ≤
      (dens ({x : ι → Bool | T ^ p ≤ |f x| ^ p} : Finset _) : ℝ) := by
    exact_mod_cast dens_le_dens fun x hx => by
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact rpow_le_rpow hT.le hx hp.le
  rw [le_div_iff₀ (rpow_pos_of_pos hT p), mul_comm]
  exact (mul_le_mul_of_nonneg_left hdens_le (by positivity)).trans
    (Fintype.mul_dens_filter_le_expect (fun _ => rpow_nonneg (abs_nonneg _) p) (T ^ p))

/-- **Kirshner–Samorodnitsky upper tail bound** [KirshnerSamorodnitsky2021, Theorem 1.5]: for
`0 < w`, `2 w ≤ |ι|`, every nonzero polynomial `f ∈ lowDegree ℝ ι w`, and every `0 ≤ y ≤ 1 / 2`,
`Pr[|f| ≥ ‖f‖₂ exp (|ι| (ksTau (w / |ι|) y - h(w / |ι|) / 2))] ≤ exp (|ι| (h(y) - log 2))`.

As printed in [KirshnerSamorodnitsky2021, Theorem 1.5], the `≥` event fails at `w = 0, y = 0`
(`f ≡ 1` has probability `1 > 2 ^ (-n)`) and at `f = 0` (threshold `0` has probability `1`). -/
theorem dens_ge_le_exp_binEntropy_sub_log_two {w : ℕ} (hw0 : 0 < w)
    (hwn : 2 * w ≤ Fintype.card ι) {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι w) (hf0 : f ≠ 0)
    {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    (dens ({x | lpNorm 2 f * exp (Fintype.card ι * (ksTau (w / Fintype.card ι) y -
        binEntropy (w / Fintype.card ι) / 2)) ≤ |f x|} : Finset (ι → Bool)) : ℝ) ≤
      exp (Fintype.card ι * (binEntropy y - log 2)) := by
  classical
  set n := Fintype.card ι
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  set ρ : ℝ := w / n
  have hρ0 : 0 < ρ := div_pos (Nat.cast_pos.2 hw0) hnR
  have hρle : ρ ≤ 1 / 2 := (div_le_div_iff₀ hnR two_pos).2
    (by exact_mod_cast (by omega : w * 2 ≤ 1 * n))
  have hNpos : 0 < lpNorm 2 f := lpNorm_two f ▸ sqrt_pos.2 (Fintype.expect_sq_pos hf0)
  by_cases hcheb : 1 / 2 - √(ρ * (1 - ρ)) ≤ y
  · rw [show ksTau ρ y = (log 2 + binEntropy ρ - binEntropy y) / 2 by
      rcases hcheb.eq_or_lt with rfl | hgt
      · simpa only [ksTau, le_rfl, ↓reduceIte] using ksTailExponent_half_sub_sqrt hρ0.le hρle
      · simp only [ksTau, not_le.2 hgt, ↓reduceIte]]
    refine (dens_ge_le_div_rpow (p := 2) two_pos (by positivity)).trans_eq ?_
    rw [show (𝔼 x, |f x| ^ (2 : ℝ)) = lpNorm 2 f ^ 2 by simp only [rpow_two, sq_abs, lpNorm_two_sq]]
    real_log
  push Not at hcheb
  have hρ : ρ < 1 / 2 := hρle.lt_of_ne fun h => by
    rw [h, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num),
      sub_self] at hcheb
    linarith
  simp only [ksTau, hcheb.le, ↓reduceIte]
  rcases hy0.eq_or_lt with rfl | hypos
  · rw [show ksTailExponent ρ 0 = binEntropy ρ by simp [ksTailExponent]]
    have hball : (∑ j ∈ range (w + 1), (n.choose j : ℝ)) < exp (n * binEntropy ρ) :=
      Cslib.sum_choose_lt_exp_mul_binEntropy hn0 hρ0 hρle (div_mul_cancel₀ (w : ℝ) hnR.ne').ge
    rw [filter_eq_empty_iff.2 fun x _ => not_le.2 <|
      (abs_le_sqrt_sum_choose_mul_lpNorm_two hf x).trans_lt <|
        (mul_lt_mul_of_pos_right (sqrt_lt_sqrt (by positivity) hball) hNpos).trans_eq
          (by real_log),
      dens_empty, NNRat.cast_zero]
    exact (exp_pos _).le
  obtain ⟨p, hp2, t, ⟨ht0, ht1⟩, hexp_id⟩ := exists_ksMomentExp_eq_ksTailExponent hρ0 hρ hypos hcheb
  have hmom := expect_abs_rpow_le_exp_ksMomentExp_of_lowDegree hp2 ht0 ht1 (by omega) hf
  rw [← lpNorm_two_sq f] at hmom
  refine (dens_ge_le_div_rpow (by linarith) (by positivity)).trans
    ((div_le_div_of_nonneg_right hmom (by positivity)).trans_eq ?_)
  rw [hexp_id]
  real_log

/-- **Strict-event Kirshner–Samorodnitsky upper tail bound**
[KirshnerSamorodnitsky2021, Theorem 1.5] [Saglam2027, Appendix A]: for `2 w ≤ |ι|`, every
`f ∈ lowDegree ℝ ι w` (including `w = 0` and `f = 0`), and every
`0 ≤ y ≤ 1 / 2 - √((w / |ι|) (1 - w / |ι|))` (the non-Chebyshev integral sub-regime where `ksTau`
agrees with `ksTailExponent`, as opposed to the full `[0, 1 / 2]` range covered by
`dens_ge_le_exp_binEntropy_sub_log_two` for `0 < w` and `f ≠ 0`),
`Pr[|f| > ‖f‖₂ exp (|ι| (ksTailExponent (w / |ι|) y - h(w / |ι|) / 2))] ≤`
`exp (|ι| (h(y) - log 2))`. -/
theorem dens_gt_le_exp_binEntropy_sub_log_two {w : ℕ} (hwn : 2 * w ≤ Fintype.card ι)
    {f : (ι → Bool) → ℝ} (hf : f ∈ lowDegree ℝ ι w) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ 1 / 2 - √((w : ℝ) / Fintype.card ι * (1 - (w : ℝ) / Fintype.card ι))) :
    (dens ({x | lpNorm 2 f * exp (Fintype.card ι * (ksTailExponent (w / Fintype.card ι) y -
        binEntropy (w / Fintype.card ι) / 2)) < |f x|} : Finset (ι → Bool)) : ℝ) ≤
      exp (Fintype.card ι * (binEntropy y - log 2)) := by
  classical
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · rw [filter_eq_empty_iff.2 fun x _ => not_lt.2 <| by
        simpa only [Nat.cast_zero, zero_div, ksTailExponent_zero hy0
          (hy.trans (sub_le_self _ (sqrt_nonneg _))), binEntropy_zero, sub_self, mul_zero,
          exp_zero, mul_one, zero_add, range_one, sum_singleton, Nat.choose_zero_right,
          Nat.cast_one, sqrt_one, one_mul] using abs_le_sqrt_sum_choose_mul_lpNorm_two hf x,
      dens_empty, NNRat.cast_zero]
    exact (exp_pos _).le
  by_cases hf0 : f = 0
  · subst hf0
    rw [filter_eq_empty_iff.2 fun x _ => by simp [lpNorm_two], dens_empty, NNRat.cast_zero]
    exact (exp_pos _).le
  have hge := dens_ge_le_exp_binEntropy_sub_log_two hw0 hwn hf hf0 hy0
    (hy.trans (sub_le_self _ (sqrt_nonneg _)))
  simp only [ksTau, hy, ↓reduceIte] at hge
  refine le_trans ?_ hge
  exact_mod_cast dens_le_dens fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hx.le

end TailBound

/-! ### Checked nonvacuous instances and boundary control -/

/-- Nonvacuous instance of the third-moment bound on a degree-1 linear form over 3 bits
(`w = 1, n = 3`). -/
private example :
    let f : (Fin 3 → Bool) → ℝ := chi ℝ {0} + chi ℝ {1} + chi ℝ {2}
    𝔼 x, |f x| ^ 3 ≤
      (𝔼 x, f x ^ 2) ^ (3 / 2 : ℝ) *
        exp ((3 : ℕ) *
          (binEntropy ((1 : ℕ) / (3 : ℕ)) / 2 - ksGamma ((1 : ℕ) / (3 : ℕ)))) := by
  have h0 : chi ℝ ({0} : Finset (Fin 3)) ∈ lowDegree ℝ (Fin 3) 1 := by
    simpa only [card_singleton] using chi_mem_lowDegree (F := ℝ) ({0} : Finset (Fin 3))
  have h1 : chi ℝ ({1} : Finset (Fin 3)) ∈ lowDegree ℝ (Fin 3) 1 := by
    simpa only [card_singleton] using chi_mem_lowDegree (F := ℝ) ({1} : Finset (Fin 3))
  have h2 : chi ℝ ({2} : Finset (Fin 3)) ∈ lowDegree ℝ (Fin 3) 1 := by
    simpa only [card_singleton] using chi_mem_lowDegree (F := ℝ) ({2} : Finset (Fin 3))
  have hdeg : (chi ℝ ({0} : Finset (Fin 3)) + chi ℝ {1} + chi ℝ {2}) ∈
      lowDegree ℝ (Fin 3) 1 :=
    Submodule.add_mem _ (Submodule.add_mem _ h0 h1) h2
  simpa only [Fintype.card_fin] using
    expect_abs_pow_three_le_of_lowDegree (ι := Fin 3) (w := 1) (by decide) hdeg

/-- Boundary control explaining why `0 < w` is necessary for the `≥` event in Theorem 1.5:
for the degree-0 constant function `f ≡ 1` on `n = 1` bit and `y = 0`, the `≥` event has density
`1`, which strictly exceeds `exp (1 * (h(0) - log 2)) = 1 / 2`. -/
private example :
    let f : (Fin 1 → Bool) → ℝ := fun _ => 1
    exp ((1 : ℕ) * (binEntropy 0 - log 2)) <
      (dens ({x | lpNorm 2 f * exp ((1 : ℕ) * (ksTau 0 0 - binEntropy 0 / 2)) ≤ |f x|} :
        Finset (Fin 1 → Bool)) : ℝ) := by
  intro f
  have hnorm : lpNorm 2 f = 1 := by simp [lpNorm_two, f]
  have htau : ksTau 0 0 = 0 := by simp [ksTau, ksTailExponent]
  rw [hnorm, htau, binEntropy_zero]
  simp only [Nat.cast_one, one_mul, zero_div, sub_self, mul_zero, exp_zero, mul_one, f,
    abs_one, le_refl, filter_true, dens_univ, NNRat.cast_one, zero_sub, exp_neg, exp_log two_pos]
  norm_num

end Cslib.BitString
