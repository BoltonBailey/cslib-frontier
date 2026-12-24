/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Fourier.DiscreteTime
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Filters with finitely many coefficients

A filter with a given frequency response usually has infinitely many coefficients, and a computer
can only use finitely many. This file shows what is lost. The frequency response is a function `H`
that is square integrable over one period, so it may have jumps, as the response of an ideal
low-pass filter does. Its coefficients are `impulseResponse H`.

If another filter with coefficients `g` is used in its place, the mean-square error of the frequency
response is the energy of the difference of the coefficients. When only the coefficients in a finite
set may be nonzero, this error is least if they are left unchanged and the others are dropped. The
root of this error, times the root of the input energy, bounds the error of every output sample, and
for some input the bound is reached.

## Main definitions

* `Cslib.DiscreteTime.impulseResponse`: the coefficients of the filter with a given frequency
  response. By `Cslib.DiscreteTime.impulseResponse_dtft` it undoes the transform `dtft`.

## Main results

* `Cslib.DiscreteTime.hasSum_norm_impulseResponse_sub_sq`: the mean-square error from the
  coefficients.
* `Cslib.DiscreteTime.integral_norm_sub_dtft_truncation_le`: truncation is the best choice, and the
  only one.
* `Cslib.DiscreteTime.norm_convolution_sub_le` and
  `Cslib.DiscreteTime.exists_norm_convolution_sub_eq`: the error of an output sample.

## References

* [A. V. Oppenheim and R. W. Schafer, *Discrete-Time Signal Processing*, third
  edition][OppenheimSchafer2026], equations (7.85) and (7.86) (p. 554): the rectangular window gives
  the best mean-square approximation; Problem 7.25 (p. 590): the error from the coefficients, by
  Parseval's relation, and the best coefficients.

The book writes the frequency as an angle `ω = 2 π f`, so its mean over `[-π, π]` is an integral
over `[-1 / 2, 1 / 2]` here. It uses the coefficients from `0` to `M`; here they are those in any
finite set, and the first result allows any summable `g`. That no other choice is as good, and the
bound on the output with its example, are not in these passages. The book adds that this criterion
behaves badly at jumps of the frequency response, and that others are often preferred.
-/

public section

open MeasureTheory Set
open scoped DiscreteConvolution FourierTransform ComplexConjugate

namespace Cslib.DiscreteTime

variable {H : ℝ → ℂ} {g h x : ℤ → ℂ}

/-- The impulse response of the filter with frequency response `H`, with the frequency in cycles per
sample. Only the values of `H` between `-1 / 2` and `1 / 2` are used. It is zero when `H` is not
integrable there. -/
@[expose] noncomputable def impulseResponse (H : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ f in (-(1 / 2) : ℝ)..(1 / 2), 𝐞 (n * f) * H f

private theorem half_lt : (-(1 / 2) : ℝ) < 1 / 2 := by norm_num

private theorem fourier_eq (n : ℤ) (f : ℝ) :
    AddCircle.fourier n (f : AddCircle (1 : ℝ)) = 𝐞 (n * f) := by
  rw [AddCircle.fourier_coe_apply, Real.fourierChar_apply]
  congr 1
  push_cast
  ring

private theorem impulseResponse_eq_fourierCoeff (F : AddCircle (1 : ℝ) → ℂ) (n : ℤ) :
    impulseResponse (fun f => F f) n = AddCircle.fourierCoeff F (-n) := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ (-(1 / 2)), impulseResponse]
  have e : (-(1 / 2) + 1 : ℝ) = 1 / 2 := by norm_num
  simp only [neg_neg, e, div_one, one_smul, fourier_eq, smul_eq_mul]

/-- The impulse response is recovered from the frequency response. -/
theorem impulseResponse_dtft (hg : Summable g) : impulseResponse (dtft g) = g := by
  have key := AddCircle.fourierCoeff_tsum_fourier_smul (T := 1) (c := fun n => g (-n))
    ((Equiv.neg ℤ).summable_iff.mpr hg.norm)
  have e : dtft g = fun f : ℝ =>
      ∑' n : ℤ, AddCircle.fourier n (f : AddCircle (1 : ℝ)) • g (-n) := by
    ext f
    rw [dtft, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [fourier_eq, smul_eq_mul, mul_comm]
    simp
  ext n
  rw [e, impulseResponse_eq_fourierCoeff
    (fun f => ∑' n : ℤ, AddCircle.fourier n f • g (-n)), key]
  exact congrArg g (neg_neg n)

private theorem fourierCoeffOn_eq (H : ℝ → ℂ) (n : ℤ) :
    AddCircle.fourierCoeffOn half_lt H n = impulseResponse H (-n) := by
  have one : (1 / 2 - -(1 / 2) : ℝ) = 1 := by norm_num
  rw [AddCircle.fourierCoeffOn_eq_integral, impulseResponse, one, div_one, one_smul]
  simp only [fourier_eq, smul_eq_mul]

/-- **The mean-square error of a filter.** The mean-square difference between the frequency response
`H` and that of the coefficients `g` is the energy of the difference of the coefficients. -/
theorem hasSum_norm_impulseResponse_sub_sq
    (hH : MemLp H 2 (volume.restrict (Ioc (-(1 / 2)) (1 / 2)))) (hg : Summable g) :
    HasSum (fun n => ‖impulseResponse H n - g n‖ ^ 2)
      (∫ f in (-(1 / 2) : ℝ)..(1 / 2), ‖H f - dtft g f‖ ^ 2) := by
  have hG : MemLp (dtft g) 2 (volume.restrict (Ioc (-(1 / 2)) (1 / 2))) :=
    .of_bound (continuous_dtft hg).aestronglyMeasurable _ (ae_of_all _ (norm_dtft_le hg))
  have h := AddCircle.hasSum_sq_fourierCoeffOn half_lt (hH.sub hG)
  have int {F : ℝ → ℂ} (hF : MemLp F 2 (volume.restrict (Ioc (-(1 / 2)) (1 / 2)))) (n : ℤ) :
      IntervalIntegrable (fun f : ℝ => 𝐞 (n * f) * F f) volume (-(1 / 2)) (1 / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le half_lt.le]
    refine (hF.integrable one_le_two).bdd_mul (c := 1) ?_ (ae_of_all _ fun f => by simp)
    exact (by have := Real.continuous_fourierChar; fun_prop : Continuous fun f : ℝ =>
      (𝐞 (n * f) : ℂ)).aestronglyMeasurable
  have e (n : ℤ) : AddCircle.fourierCoeffOn half_lt (H - dtft g) (-n) =
      impulseResponse H n - g n := by
    rw [fourierCoeffOn_eq, neg_neg, ← congrFun (impulseResponse_dtft hg) n, impulseResponse,
      impulseResponse, impulseResponse, ← intervalIntegral.integral_sub (int hH n) (int hG n)]
    simp [mul_sub]
  have h := (Equiv.neg ℤ).hasSum_iff.mpr h
  simp only [Function.comp_def, Equiv.neg_apply, e] at h
  have one : (1 / 2 - -(1 / 2) : ℝ)⁻¹ = 1 := by norm_num
  rwa [one, one_smul] at h

private theorem summable_truncation (S : Finset ℤ) (h : ℤ → ℂ) :
    Summable ((S : Set ℤ).indicator h) :=
  summable_of_ne_finset_zero (s := S) fun _ hn => indicator_of_notMem (by simpa using hn) _

/-- The mean-square error of a filter with coefficients in `S` is the error of the truncated
impulse response, plus the energy of the difference between the two. -/
private theorem integral_norm_sub_dtft_sq_eq
    (hH : MemLp H 2 (volume.restrict (Ioc (-(1 / 2)) (1 / 2)))) {S : Finset ℤ}
    (hg : ∀ n ∉ S, g n = 0) :
    ∫ f in (-(1 / 2) : ℝ)..(1 / 2), ‖H f - dtft g f‖ ^ 2 =
      (∫ f in (-(1 / 2) : ℝ)..(1 / 2),
        ‖H f - dtft ((S : Set ℤ).indicator (impulseResponse H)) f‖ ^ 2) +
      ∑ n ∈ S, ‖impulseResponse H n - g n‖ ^ 2 := by
  have fin : HasSum (fun n => if n ∈ S then ‖impulseResponse H n - g n‖ ^ 2 else 0)
      (∑ n ∈ S, ‖impulseResponse H n - g n‖ ^ 2) := by
    rw [← Finset.sum_congr rfl fun n hn => ite_eq_left hn]
    exact hasSum_sum_of_ne_finset_zero fun n hn => ite_eq_right hn
  refine ((hasSum_norm_impulseResponse_sub_sq hH
    (summable_of_ne_finset_zero hg)).congr_fun fun n => ?_).unique
    ((hasSum_norm_impulseResponse_sub_sq hH (summable_truncation S _)).add fin)
  by_cases hn : n ∈ S
  · simp [hn]
  · simp [hn, hg n hn]

/-- **The best finite filter.** Among the filters with coefficients in `S`, truncating the impulse
response gives the least mean-square error, and it is the only filter that does. -/
theorem integral_norm_sub_dtft_truncation_le
    (hH : MemLp H 2 (volume.restrict (Ioc (-(1 / 2)) (1 / 2)))) {S : Finset ℤ}
    (hg : ∀ n ∉ S, g n = 0) :
    (∫ f in (-(1 / 2) : ℝ)..(1 / 2),
        ‖H f - dtft ((S : Set ℤ).indicator (impulseResponse H)) f‖ ^ 2) ≤
      ∫ f in (-(1 / 2) : ℝ)..(1 / 2), ‖H f - dtft g f‖ ^ 2 ∧
    ((∫ f in (-(1 / 2) : ℝ)..(1 / 2), ‖H f - dtft g f‖ ^ 2 =
      ∫ f in (-(1 / 2) : ℝ)..(1 / 2),
        ‖H f - dtft ((S : Set ℤ).indicator (impulseResponse H)) f‖ ^ 2) ↔
      g = (S : Set ℤ).indicator (impulseResponse H)) := by
  rw [integral_norm_sub_dtft_sq_eq hH hg]
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity), ?_⟩
  rw [add_eq_left, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by positivity]
  refine ⟨fun h => funext fun n => ?_, fun h n hn => by simp [h, hn]⟩
  by_cases hn : n ∈ S
  · have := h n hn
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at this
    simp [hn, this]
  · simp [hn, hg n hn]

/-- The time-reversed conjugate of the coefficients is an input that reaches the bound. -/
private theorem exists_norm_convolution_eq (hh : Summable fun n => ‖h n‖ ^ 2) (n : ℤ) :
    ∃ x : ℤ → ℂ, x ≠ 0 ∧ (Summable fun k => ‖x k‖ ^ 2) ∧
      ‖(h ⋆ᵣ₊ x) n‖ = √(∑' k, ‖h k‖ ^ 2) * √(∑' k, ‖x k‖ ^ 2) := by
  rcases eq_or_ne h 0 with rfl | ne
  · refine ⟨Pi.single 0 1, by simp, summable_of_ne_finset_zero (s := {0}) fun k hk => ?_, ?_⟩
    · simp [Pi.single_eq_of_ne (by simpa using hk : k ≠ 0)]
    · simp
  refine ⟨fun k => conj (h (n - k)), fun e => ne ?_, ?_, ?_⟩
  · ext k
    simpa using congrFun e (n - k)
  · simp only [RCLike.norm_conj]
    exact (Equiv.subLeft n).summable_iff.mpr hh
  · simp only [convolution_apply, sub_sub_cancel, Complex.mul_conj', RCLike.norm_conj]
    have e : ∑' k, ‖h (n - k)‖ ^ 2 = ∑' k, ‖h k‖ ^ 2 :=
      (Equiv.subLeft n).tsum_eq fun k => ‖h k‖ ^ 2
    rw [e, Real.mul_self_sqrt (by positivity)]
    norm_cast
    exact abs_of_nonneg (tsum_nonneg fun _ => by positivity)

private theorem summable_norm_impulseResponse_sq
    (hH : MemLp H 2 (volume.restrict (Ioc (-(1 / 2)) (1 / 2)))) :
    Summable fun n => ‖impulseResponse H n‖ ^ 2 := by
  simpa using (hasSum_norm_impulseResponse_sub_sq hH (g := 0) summable_zero).summable

private theorem convolution_sub (hH : MemLp H 2 (volume.restrict (Ioc (-(1 / 2)) (1 / 2))))
    (hg : Summable g) (hx : Summable fun n => ‖x n‖ ^ 2) (n : ℤ) :
    (impulseResponse H ⋆ᵣ₊ x) n - (g ⋆ᵣ₊ x) n =
      ((fun k => impulseResponse H k - g k) ⋆ᵣ₊ x) n := by
  have d := (summable_and_norm_convolution_le
    (hasSum_norm_impulseResponse_sub_sq hH hg).summable hx n).1
  have i := (summable_and_norm_convolution_le (summable_norm_impulseResponse_sq hH) hx n).1
  have hgx : Summable fun k => g k * x (n - k) := (i.sub d).congr fun k => by ring
  simp only [convolution_apply]
  rw [← i.tsum_sub hgx]
  exact tsum_congr fun k => by ring

/-- **The output error of a filter.** If the coefficients `g` are used in place of those of the
filter with frequency response `H`, no output sample changes by more than the root mean-square error
of the frequency response times the square root of the input energy. -/
theorem norm_convolution_sub_le (hH : MemLp H 2 (volume.restrict (Ioc (-(1 / 2)) (1 / 2))))
    (hg : Summable g) (hx : Summable fun n => ‖x n‖ ^ 2) (n : ℤ) :
    ‖(impulseResponse H ⋆ᵣ₊ x) n - (g ⋆ᵣ₊ x) n‖ ≤
      √(∫ f in (-(1 / 2) : ℝ)..(1 / 2), ‖H f - dtft g f‖ ^ 2) * √(∑' k, ‖x k‖ ^ 2) := by
  have hd := hasSum_norm_impulseResponse_sub_sq hH hg
  rw [convolution_sub hH hg hx, ← hd.tsum_eq]
  exact (summable_and_norm_convolution_le hd.summable hx n).2

/-- **The bound on the output error is the best possible.** For any two filters and any time, some
nonzero input reaches the bound of `norm_convolution_sub_le`. -/
theorem exists_norm_convolution_sub_eq
    (hH : MemLp H 2 (volume.restrict (Ioc (-(1 / 2)) (1 / 2)))) (hg : Summable g) (n : ℤ) :
    ∃ x : ℤ → ℂ, x ≠ 0 ∧ (Summable fun k => ‖x k‖ ^ 2) ∧
      ‖(impulseResponse H ⋆ᵣ₊ x) n - (g ⋆ᵣ₊ x) n‖ =
        √(∫ f in (-(1 / 2) : ℝ)..(1 / 2), ‖H f - dtft g f‖ ^ 2) * √(∑' k, ‖x k‖ ^ 2) := by
  have hd := hasSum_norm_impulseResponse_sub_sq hH hg
  obtain ⟨x, ne, hx, eq⟩ := exists_norm_convolution_eq hd.summable n
  exact ⟨x, ne, hx, by rw [convolution_sub hH hg hx, eq, hd.tsum_eq]⟩

end Cslib.DiscreteTime
