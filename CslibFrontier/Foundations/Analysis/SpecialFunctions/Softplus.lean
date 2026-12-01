/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Softplus and the logistic transport cost

The *softplus* `softplus s = log (1 + e^s)` has derivative the logistic function `Real.sigmoid`.
Its perspective `transportCost r t = r softplus (t / r)` is the cost of supplying a site with bias
`t` from distance `r` in the weighted spectral prices of [OpenAI2026HamiltonianPermanent, §11].
At `r = 1` its derivative in `r` is `softplusEntropy t = softplus t - t σ(t)`, the binary entropy
in nats of `σ(t)`.

The main estimate is a second-order expansion in the distance:
for `1/2 ≤ r ≤ 2`,
`transportCost r t ≤ softplus t + (r - 1) softplusEntropy t + 4 (r - 1)² ψ(t)`
with the envelope `ψ(t) = (1 + t²) e^{-|t|/2}` (`Real.transportCost_le`). The entropy is between
`1/4` and `1` near zero and at most `2 ψ(t)` everywhere.

## Main definitions

* `Real.softplus`, `Real.transportCost`, `Real.softplusEntropy`, `Real.logisticEnvelope`.

## Main results

* `Real.transportCost_le`: the second-order expansion in the distance.
* `Real.softplusEntropy_le_envelope`, `Real.softplusEntropy_le_one`,
  `Real.quarter_le_softplusEntropy`: bounds on the entropy.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, §11
  ][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Real

/-- The softplus `log (1 + e^s)`. -/
@[expose] noncomputable def softplus (s : ℝ) : ℝ := log (1 + exp s)

/-- The logistic transport cost `r softplus (t / r)`. -/
@[expose] noncomputable def transportCost (r t : ℝ) : ℝ := r * softplus (t / r)

/-- The derivative of the transport cost in the distance at `r = 1`: `softplus t - t σ(t)`. -/
@[expose] noncomputable def softplusEntropy (t : ℝ) : ℝ := softplus t - t * sigmoid t

/-- The envelope `(1 + t²) e^{-|t|/2}`. -/
@[expose] noncomputable def logisticEnvelope (t : ℝ) : ℝ := (1 + t ^ 2) * exp (-|t| / 2)

theorem hasDerivAt_softplus (s : ℝ) : HasDerivAt softplus (sigmoid s) s := by
  have h1 : (0 : ℝ) < 1 + exp s := by positivity
  have := ((hasDerivAt_exp s).const_add 1).log h1.ne'
  convert this using 1
  · funext y; rfl
  · rw [sigmoid_def, ← one_div, div_eq_div_iff (by positivity) h1.ne', exp_neg]
    field_simp
    ring

theorem softplus_pos (s : ℝ) : 0 < softplus s := by
  unfold softplus
  exact log_pos (by linarith [exp_pos s])

theorem softplus_transportCost_one (t : ℝ) : transportCost 1 t = softplus t := by
  simp [transportCost]

/-- `softplus s = s + softplus (-s)`. -/
theorem softplus_eq_add_softplus_neg (s : ℝ) : softplus s = s + softplus (-s) := by
  unfold softplus
  rw [show 1 + exp s = exp s * (1 + exp (-s)) by rw [mul_add, ← exp_add]; simp; ring,
    log_mul (exp_pos s).ne' (by positivity), log_exp]

/-- `softplus s ≤ e^s`. -/
theorem softplus_le_exp (s : ℝ) : softplus s ≤ exp s := by
  have := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + exp s)
  unfold softplus; linarith

/-- `σ(s) (1 - σ(s)) ≤ e^{-|s|}`. -/
theorem sigmoid_mul_one_sub_le (s : ℝ) : sigmoid s * (1 - sigmoid s) ≤ exp (-|s|) := by
  have key (u : ℝ) (hu : 0 ≤ u) : sigmoid u * (1 - sigmoid u) ≤ exp (-u) := by
    rw [sigmoid_def]
    have he : 0 < exp (-u) := exp_pos _
    have h1 : (1 : ℝ) - (1 + exp (-u))⁻¹ = exp (-u) * (1 + exp (-u))⁻¹ := by
      field_simp; ring
    rw [h1]
    have hinv : (1 + exp (-u))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hinv0 : 0 ≤ (1 + exp (-u))⁻¹ := by positivity
    calc (1 + exp (-u))⁻¹ * (exp (-u) * (1 + exp (-u))⁻¹)
        = exp (-u) * ((1 + exp (-u))⁻¹ * (1 + exp (-u))⁻¹) := by ring
      _ ≤ exp (-u) * (1 * 1) := by gcongr
      _ = exp (-u) := by ring
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]; exact key s hs
  · rw [abs_of_nonpos hs, neg_neg]
    have := key (-s) (by linarith)
    rw [sigmoid_neg, neg_neg] at this
    linarith

/-! ### The entropy -/

/-- For `t ≥ 0`, `softplusEntropy t = softplus (-t) + t σ(-t)`. -/
private theorem softplusEntropy_eq_of_nonneg (t : ℝ) :
    softplusEntropy t = softplus (-t) + t * sigmoid (-t) := by
  rw [softplusEntropy, softplus_eq_add_softplus_neg, sigmoid_neg]; ring

/-- The entropy is even. -/
theorem softplusEntropy_neg (t : ℝ) : softplusEntropy (-t) = softplusEntropy t := by
  rw [softplusEntropy_eq_of_nonneg t, softplusEntropy]; ring

theorem sigmoid_le_exp (s : ℝ) : sigmoid s ≤ exp s := by
  rw [sigmoid_def, inv_le_iff_one_le_mul₀' (by positivity)]
  have : (1 + exp (-s)) * exp s = exp s + 1 := by
    rw [add_mul, one_mul, ← exp_add, neg_add_cancel, exp_zero]
  rw [this]; linarith [exp_pos s]

/-- For `t ≥ 0`, the entropy is at most `(1 + t) e^{-t}`. -/
private theorem softplusEntropy_le_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    softplusEntropy t ≤ (1 + t) * exp (-t) := by
  rw [softplusEntropy_eq_of_nonneg]
  have h1 := softplus_le_exp (-t)
  have h2 := mul_le_mul_of_nonneg_left (sigmoid_le_exp (-t)) ht
  linarith

theorem softplusEntropy_nonneg (t : ℝ) : 0 ≤ softplusEntropy t := by
  have key (u : ℝ) (hu : 0 ≤ u) : 0 ≤ softplusEntropy u := by
    rw [softplusEntropy_eq_of_nonneg]
    have := softplus_pos (-u)
    have := mul_nonneg hu (sigmoid_nonneg (-u))
    linarith
  rcases le_total 0 t with ht | ht
  · exact key t ht
  · rw [← neg_neg t, softplusEntropy_neg]; exact key (-t) (by linarith)

/-- `(1 + x) e^{-x} ≤ 1` for every `x`. -/
private theorem one_add_mul_exp_neg_le (x : ℝ) : (1 + x) * exp (-x) ≤ 1 := by
  have := add_one_le_exp x
  have he : 0 < exp (-x) := exp_pos _
  calc (1 + x) * exp (-x) ≤ exp x * exp (-x) := by nlinarith
    _ = 1 := by rw [← exp_add]; simp

/-- The entropy is at most one. -/
theorem softplusEntropy_le_one (t : ℝ) : softplusEntropy t ≤ 1 := by
  rcases le_total 0 t with ht | ht
  · exact (softplusEntropy_le_of_nonneg ht).trans (one_add_mul_exp_neg_le t)
  · rw [← neg_neg t, softplusEntropy_neg]
    exact (softplusEntropy_le_of_nonneg (by linarith)).trans (one_add_mul_exp_neg_le _)

/-- The entropy is at most twice the envelope. -/
theorem softplusEntropy_le_envelope (t : ℝ) : softplusEntropy t ≤ 2 * logisticEnvelope t := by
  have key (u : ℝ) (hu : 0 ≤ u) : softplusEntropy u ≤ 2 * logisticEnvelope u := by
    refine (softplusEntropy_le_of_nonneg hu).trans ?_
    rw [logisticEnvelope, abs_of_nonneg hu]
    have h1 : exp (-u) ≤ exp (-u / 2) := exp_le_exp.mpr (by linarith)
    have h2 : 1 + u ≤ 2 * (1 + u ^ 2) := by nlinarith [sq_nonneg (u - 1)]
    have h3 : 0 ≤ exp (-u) := (exp_pos _).le
    calc (1 + u) * exp (-u) ≤ (2 * (1 + u ^ 2)) * exp (-u / 2) :=
          mul_le_mul h2 h1 h3 (by positivity)
      _ = 2 * ((1 + u ^ 2) * exp (-u / 2)) := by ring
  rcases le_total 0 t with ht | ht
  · exact key t ht
  · rw [← neg_neg t, softplusEntropy_neg]
    have := key (-t) (by linarith)
    simpa [logisticEnvelope, abs_neg] using this

/-- The entropy is at least `1/4` on `[-1, 1]`. -/
theorem quarter_le_softplusEntropy {t : ℝ} (ht : |t| ≤ 1) : 1 / 4 ≤ softplusEntropy t := by
  have key (u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) : 1 / 4 ≤ softplusEntropy u := by
    rw [softplusEntropy_eq_of_nonneg]
    have hs : 0 ≤ u * sigmoid (-u) := mul_nonneg hu (sigmoid_nonneg _)
    -- `softplus (-u) ≥ log (1 + e^{-1}) ≥ e^{-1} / (1 + e^{-1}) = 1 / (e + 1) ≥ 1 / 4`.
    have he : exp (-1) ≤ exp (-u) := exp_le_exp.mpr (by linarith)
    have hx : 0 < exp (-1) := exp_pos _
    have hlog : exp (-1) / (1 + exp (-1)) ≤ softplus (-u) := by
      unfold softplus
      have := one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 1 + exp (-u))
      have h2 : exp (-1) / (1 + exp (-1)) ≤ 1 - (1 + exp (-u))⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 + exp (-u))⁻¹ ≤ (1 + exp (-1))⁻¹ := by gcongr
        have h3 : (1 - (1 + exp (-1))⁻¹) * (1 + exp (-1)) = exp (-1) := by field_simp; ring
        nlinarith [inv_pos.mpr (by positivity : (0 : ℝ) < 1 + exp (-1))]
      linarith
    have he1 : exp (-1) * 3 ≥ 1 := by
      have h1 : exp (-1) * exp 1 = 1 := by rw [← exp_add]; simp
      have h2 := exp_one_lt_d9
      nlinarith [exp_pos (-1)]
    have : 1 / 4 ≤ exp (-1) / (1 + exp (-1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  rcases le_total 0 t with h0 | h0
  · exact key t h0 (by rwa [abs_of_nonneg h0] at ht)
  · rw [← neg_neg t, softplusEntropy_neg]
    exact key (-t) (by linarith) (by rw [abs_of_nonpos h0] at ht; linarith)

/-! ### The second-order expansion -/

/-- The derivative of the transport cost in the distance: `softplus (t / r) - (t / r) σ(t / r)`. -/
private theorem hasDerivAt_transportCost (t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => transportCost r t) (softplusEntropy (t / r)) r := by
  have hdiv : HasDerivAt (fun r => t / r) (-t / r ^ 2) r := by
    have := (hasDerivAt_inv hr).const_mul t
    simpa [div_eq_mul_inv, neg_div, mul_neg] using this
  have h : HasDerivAt (fun r => transportCost r t) _ r :=
    (hasDerivAt_id r).mul ((hasDerivAt_softplus (t / r)).comp r hdiv)
  convert h using 1
  simp only [id, softplusEntropy]
  field_simp
  ring

/-- The second derivative of the transport cost in the distance. -/
private theorem hasDerivAt_softplusEntropy_div (t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r => softplusEntropy (t / r))
      (t ^ 2 / r ^ 3 * (sigmoid (t / r) * (1 - sigmoid (t / r)))) r := by
  have hdiv : HasDerivAt (fun r => t / r) (-t / r ^ 2) r := by
    have := (hasDerivAt_inv hr).const_mul t
    simpa [div_eq_mul_inv, neg_div, mul_neg] using this
  have hσ : HasDerivAt sigmoid (sigmoid (t / r) * (1 - sigmoid (t / r))) (t / r) :=
    hasDerivAt_sigmoid _
  have h1 := (hasDerivAt_softplus (t / r)).comp r hdiv
  have h2 := hdiv.mul (hσ.comp r hdiv)
  have h : HasDerivAt (fun r => softplusEntropy (t / r)) _ r := h1.sub h2
  convert h using 1
  simp only [Function.comp_apply]
  field_simp
  ring

/-- The second derivative is at most `8 ψ(t)` for distances in `[1/2, 2]`. -/
private theorem second_deriv_le {t r : ℝ} (hr : 1 / 2 ≤ r) (hr2 : r ≤ 2) :
    t ^ 2 / r ^ 3 * (sigmoid (t / r) * (1 - sigmoid (t / r))) ≤ 8 * logisticEnvelope t := by
  have hr0 : 0 < r := by linarith
  have hs := sigmoid_mul_one_sub_le (t / r)
  have habs : |t| / 2 ≤ |t / r| := by
    rw [abs_div, abs_of_pos hr0]
    exact div_le_div_of_nonneg_left (abs_nonneg t) hr0 hr2
  have he : exp (-|t / r|) ≤ exp (-|t| / 2) := exp_le_exp.mpr (by linarith)
  have hr3 : 1 / r ^ 3 ≤ 8 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hr 3]
  have hσ0 : 0 ≤ sigmoid (t / r) * (1 - sigmoid (t / r)) :=
    mul_nonneg (sigmoid_nonneg _) (by linarith [sigmoid_le_one (t / r)])
  calc t ^ 2 / r ^ 3 * (sigmoid (t / r) * (1 - sigmoid (t / r)))
      = t ^ 2 * (1 / r ^ 3) * (sigmoid (t / r) * (1 - sigmoid (t / r))) := by ring
    _ ≤ t ^ 2 * 8 * exp (-|t| / 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr3 (sq_nonneg t)) (hs.trans he) hσ0
          (by positivity)
    _ ≤ 8 * logisticEnvelope t := by
        rw [logisticEnvelope]
        have := exp_pos (-|t| / 2)
        nlinarith

/-- The transport cost is smooth in the distance away from zero. -/
private theorem contDiffAt_transportCost (t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ 2 (fun r => transportCost r t) r := by
  unfold transportCost softplus
  refine contDiffAt_id.mul (ContDiffAt.log ?_ (by positivity))
  exact contDiffAt_const.add (Real.contDiff_exp.contDiffAt.comp _
    (contDiffAt_const.div contDiffAt_id hr))

/-- **Second-order expansion of the transport cost.** For distances `1/2 ≤ r ≤ 2`,
`transportCost r t ≤ softplus t + (r - 1) softplusEntropy t + 4 (r - 1)² ψ(t)`. The proof is
Taylor's theorem with the Lagrange remainder on the interval between `1` and `r`. -/
theorem transportCost_le (t : ℝ) {r : ℝ} (hr : 1 / 2 ≤ r) (hr2 : r ≤ 2) :
    transportCost r t ≤
      softplus t + (r - 1) * softplusEntropy t + 4 * (r - 1) ^ 2 * logisticEnvelope t := by
  rcases eq_or_ne r 1 with rfl | hr1
  · simp [softplus_transportCost_one]
  set f := fun x => transportCost x t
  have hsub : Set.uIcc 1 r ⊆ Set.Icc (1 / 2) 2 :=
    Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ ⟨hr, hr2⟩
  have hne (x : ℝ) (hx : x ∈ Set.uIcc 1 r) : x ≠ 0 := by
    have := (hsub hx).1; positivity
  obtain ⟨c, hc, hT⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (n := 1)
    (Ne.symm hr1) fun x hx => (contDiffAt_transportCost t (hne x hx)).contDiffWithinAt
  -- The Taylor polynomial of order one.
  have hd1 : derivWithin f (Set.uIcc 1 r) 1 = softplusEntropy t := by
    have := (hasDerivAt_transportCost t one_ne_zero).hasDerivWithinAt (s := Set.uIcc 1 r)
    rw [this.derivWithin (uniqueDiffOn_uIcc (Ne.symm hr1) 1 Set.left_mem_uIcc), div_one]
  have hpoly : taylorWithinEval f 1 (Set.uIcc 1 r) 1 r =
      softplus t + (r - 1) * softplusEntropy t := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hd1]
    simp [f, softplus_transportCost_one]
  -- The second derivative at the intermediate point.
  have hc' := hsub (Set.uIoo_subset_uIcc_self hc)
  have hc0 : c ≠ 0 := by have := hc'.1; positivity
  have h2 : iteratedDeriv 2 f c =
      t ^ 2 / c ^ 3 * (sigmoid (t / c) * (1 - sigmoid (t / c))) := by
    have hev : deriv f =ᶠ[nhds c] fun y => softplusEntropy (t / y) := by
      filter_upwards [isOpen_ne.mem_nhds hc0] with y hy
      exact (hasDerivAt_transportCost t hy).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
      (hasDerivAt_softplusEntropy_div t hc0).deriv]
  have hb := second_deriv_le (t := t) (r := c) hc'.1 hc'.2
  rw [hpoly, h2] at hT
  norm_num [Nat.factorial] at hT
  change transportCost r t - _ = _ at hT
  nlinarith [sq_nonneg (r - 1)]

end Real
