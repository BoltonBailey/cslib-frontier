/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import CslibFrontier.Foundations.Data.Nat.Choose.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimizing the error exponent for code concatenation

This is the scalar optimization in [Roth2006], §12.5, (12.14)–(12.15), pp. 380–381.
For a positive designed rate below capacity the maximum occurs at an interior inner rate.
Strict concavity of q-ary entropy puts the comparison probability on its increasing branch.
Existence of codes, the asymptotic rate bound and the algorithmic requirements of Theorem 12.7
remain separate questions (#5194).

## Main definitions

* `Cslib.Code.qaryInnerExponent` is the entropy expression for the inner exponent.

## Main results

* `Cslib.Code.qaryInnerExponent_spec` gives a comparison probability and a positive exponent.
* `Cslib.Code.exists_max_concatExponent` attains a positive maximum at an interior rate.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], pp. 117–118 and 380–381.
-/

public section

namespace Cslib.Code

open Real Set

/-- The inner exponent `E_q(p,r)` in [Roth2006], Theorem 4.17, p. 117. We use natural
logarithms throughout, dividing entropy by `log q` and multiplying both parts of the
quotient for `θ*_q(p,r)` by `log q`. The source formula assumes positive crossover.
For the noiseless endpoint we explicitly choose `1 - r` as a finite exponent. -/
@[expose] noncomputable def qaryInnerExponent (q : ℕ) (p r : ℝ) : ℝ :=
  if p = 0 then 1 - r else
    let θ := (log (1 - p) + (1 - r) * log q) / (log (q - 1 : ℝ) + log (1 - p) - log p)
    1 - qaryEntropy q θ / log q - r

/-- Continuity in the inner rate allows rounding the dimension of a finite code. -/
theorem continuous_qaryInnerExponent (q : ℕ) (p : ℝ) : Continuous (qaryInnerExponent q p) := by
  unfold qaryInnerExponent
  by_cases hp0 : p = 0 <;> simp only [hp0, ↓reduceIte] <;> fun_prop

/-- Below the uniform crossover, the log likelihood ratio is positive and gives
the slope of the tangent used in the inner exponent and noise comparison. -/
theorem qaryInnerExponent_slope {q : ℕ} {p : ℝ} (hq : 2 ≤ q)
    (hp : p ∈ Ioo 0 (1 - 1 / q : ℝ)) :
    let L := log (q - 1 : ℝ) + log (1 - p) - log p
    0 < L ∧ qaryEntropy q p = p * L - log (1 - p) := by
  have hp0 := hp.1
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hq0 := zero_lt_one.trans hq1
  have hp1 : p < 1 := hp.2.trans (sub_lt_self _ (by positivity))
  let L := log (q - 1 : ℝ) + log (1 - p) - log p
  have hlarge : log (1 - p) + log q < L := by
    have h := log_lt_log (mul_pos hp0 hq0)
      (show p * q < (q - 1 : ℝ) by
        linarith [(div_lt_iff₀ hq0).mp (show (1 : ℝ) / q < 1 - p by linarith [hp.2])])
    rw [log_mul hp0.ne' hq0.ne'] at h
    unfold L
    linarith
  have hL : 0 < L := by
    apply lt_trans _ hlarge
    rw [← log_mul (sub_pos.mpr hp1).ne' hq0.ne']
    exact log_pos ((div_lt_iff₀ hq0).mp (by linarith [hp.2]))
  have htangent : qaryEntropy q p = p * L - log (1 - p) := by
    rw [qaryEntropy_eq q hp0.le hp1.le, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      negMulLog, negMulLog]
    unfold L
    ring
  exact ⟨hL, htangent⟩

/-- The comparison distribution for the inner code. At weight fraction `θ`,
the log likelihood per channel use is `-(1-r) log q`. The entropy exponent
is positive and the comparison channel is below uniform crossover. -/
theorem qaryInnerExponent_spec {q : ℕ} {p r : ℝ} (hq : 2 ≤ q)
    (hp : p ∈ Ioo 0 (1 - 1 / q : ℝ)) (hr : r ∈ Ico 0 (1 - qaryEntropy q p / log q)) :
    0 < qaryInnerExponent q p r ∧ ∃ θ ∈ Ioo p (1 - 1 / q : ℝ),
      θ * (log (q - 1 : ℝ) + log (1 - p) - log p) = log (1 - p) + (1 - r) * log q ∧
      qaryInnerExponent q p r = 1 - qaryEntropy q θ / log q - r := by
  have hp0 := hp.1
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hlog := log_pos hq1
  let a := 1 - 1 / (q : ℝ)
  have ha : a < 1 := sub_lt_self _ (by positivity)
  have hp1 : p < 1 := hp.2.trans ha
  let L := log (q - 1 : ℝ) + log (1 - p) - log p
  obtain ⟨hL, htangent⟩ := qaryInnerExponent_slope hq hp
  change 0 < L at hL
  change _ = p * L - _ at htangent
  have tangent (x) (h : p < x) (hx : x < 1) : qaryEntropy q x < x * L - log (1 - p) := by
    have hs := strictConcaveOn_qaryEntropy.slope_lt_of_hasDerivAt
      ⟨hp0.le, hp1.le⟩ ⟨(hp0.trans h).le, hx.le⟩ h
      (hasDerivAt_qaryEntropy (q := q) hp0.ne' hp1.ne)
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h)] at hs
    change _ < L * _ at hs
    linarith
  let θ := (log (1 - p) + (1 - r) * log q) / L
  have hθ : p < θ := by
    apply (lt_div_iff₀ hL).mpr
    linarith [(div_lt_iff₀ hlog).mp
      (show qaryEntropy q p / log q < 1 - r by linarith [hr.2])]
  have heq : θ * L = log (1 - p) + (1 - r) * log q := div_mul_cancel₀ _ hL.ne'
  have hθa : θ < a := by
    have h := tangent a hp.2 ha
    rw [show qaryEntropy q a = log q from qaryEntropy_one_sub_one_div hq] at h
    apply (mul_lt_mul_iff_left₀ hL).mp
    linarith [mul_nonneg hr.1 hlog.le]
  simp only [qaryInnerExponent, ite_eq_right hp0.ne']
  refine ⟨?_, θ, ⟨hθ, hθa⟩, heq, rfl⟩
  change 0 < 1 - qaryEntropy q θ / log q - r
  have hs := tangent θ hθ (hθa.trans ha)
  linarith [(div_lt_iff₀ hlog).mpr
    (show qaryEntropy q θ < (1 - r) * log q by linarith)]

private theorem innerExponent_bounds {q : ℕ} {p : ℝ} (hq : 2 ≤ q)
    (hp : p ∈ Ico 0 (1 - 1 / q : ℝ)) :
    (∀ r ∈ Ico 0 (1 - qaryEntropy q p / log q), 0 < qaryInnerExponent q p r) ∧
    qaryInnerExponent q p (1 - qaryEntropy q p / log q) = 0 := by
  rcases hp.1.eq_or_lt with h | hp0
  · subst p
    simp [qaryInnerExponent, sub_pos]
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hlog := log_pos hq1
  obtain ⟨hL, htangent⟩ := qaryInnerExponent_slope hq ⟨hp0, hp.2⟩
  refine ⟨fun r hr => (qaryInnerExponent_spec hq ⟨hp0, hp.2⟩ hr).1, ?_⟩
  simp only [qaryInnerExponent, ite_eq_right hp0.ne']
  rw [sub_sub_cancel, div_mul_cancel₀ _ hlog.ne', htangent, add_sub_cancel,
    mul_div_cancel_right₀ _ hL.ne']
  rw [htangent, sub_self]

/-- Scalar step after [Roth2006], (12.14)–(12.15), pp. 380–381. At every positive designed
rate below capacity an interior inner rate maximizes the displayed exponent and gives a
positive value. Its distance parameter makes the limiting rate in (12.14) equal to `R`.
This is an optimization over real rates, with no integrality or code existence claim. -/
theorem exists_max_concatExponent {q : ℕ} {p R : ℝ} (hq : 2 ≤ q)
    (hp : p ∈ Ico 0 (1 - 1 / q : ℝ)) (hR : 0 < R)
    (hC : R < 1 - qaryEntropy q p / log q) :
    ∃ r ∈ Ioo R (1 - qaryEntropy q p / log q),
      let δ := (1 - √(R / r)) ^ 2
      δ ∈ Ioo 0 1 ∧ r * (1 - √δ) ^ 2 = R ∧ 0 < qaryInnerExponent q p r * δ / 2 ∧
        IsMaxOn (fun s => qaryInnerExponent q p s * (1 - √(R / s)) ^ 2 / 2)
          (Icc R (1 - qaryEntropy q p / log q)) r := by
  let C := 1 - qaryEntropy q p / log q
  let f (s : ℝ) := qaryInnerExponent q p s * (1 - √(R / s)) ^ 2 / 2
  have hn : ∀ s ∈ Icc R C, s ≠ 0 := fun _ hs => (hR.trans_le hs.1).ne'
  have hf : ContinuousOn f (Icc R C) := by
    unfold f
    exact ((continuous_qaryInnerExponent q p).continuousOn.mul ((continuousOn_const.sub
      (continuousOn_const.div continuousOn_id hn).sqrt).pow 2)).div_const 2
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hC.le) hf
  obtain ⟨hpos, hzero⟩ := innerExponent_bounds hq hp
  have hsqrt {s : ℝ} (hs : R < s) : 0 < 1 - √(R / s) := by
    rw [sub_pos, sqrt_lt' zero_lt_one, one_pow]
    exact (div_lt_one (hR.trans hs)).mpr hs
  have hfr : 0 < f r := by
    obtain ⟨s, hRs, hsC⟩ := exists_between hC
    have hs := hpos s ⟨(hR.trans hRs).le, hsC⟩
    exact lt_of_lt_of_le (div_pos (mul_pos hs (pow_pos (hsqrt hRs) 2)) (by norm_num))
      (hmax (show s ∈ Icc R C from ⟨hRs.le, hsC.le⟩))
  have hRr := hr.1.lt_of_ne fun h => by
    rw [← h] at hfr
    simp [f, hR.ne'] at hfr
  have hrC := hr.2.lt_of_ne fun h => by
    rw [h] at hfr
    simp [f, hzero] at hfr
  have hr0 := hR.trans hRr
  refine ⟨r, ⟨hRr, hrC⟩, ⟨pow_pos (hsqrt hRr) 2, ?_⟩, ?_, hfr, hmax⟩
  · exact pow_lt_one₀ (hsqrt hRr).le (sub_lt_self _ (sqrt_pos.2 (div_pos hR hr0)))
      (by decide)
  · rw [sqrt_sq (hsqrt hRr).le, sub_sub_cancel, sq_sqrt (div_pos hR hr0).le,
      mul_div_cancel₀ _ hr0.ne']

end Cslib.Code
