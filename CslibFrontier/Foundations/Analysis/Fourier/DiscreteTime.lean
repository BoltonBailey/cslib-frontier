/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
import CslibFrontier.Foundations.RingTheory.RootsOfUnity.Principal
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The discrete-time Fourier transform

A discrete-time signal is a sequence `x : ℤ → ℂ`, and its discrete-time Fourier transform is the
function `f ↦ ∑ n, x n * e ^ (-2 π i n f)` of the frequency `f`, in cycles per sample. A linear
time-invariant filter is the convolution with its impulse response `h`, and the transform of `h` is
the frequency response of the filter.

## Main definitions

* `Cslib.DiscreteTime.dtft`: the discrete-time Fourier transform.
* `Cslib.DiscreteTime.decimate`: the signal that keeps every `M`th sample.

## Main results

* `Cslib.DiscreteTime.convolution_tone`: complex exponentials are eigenfunctions of every filter,
  and the frequency response is the eigenvalue.
* `Cslib.DiscreteTime.dtft_convolution`: the convolution theorem.
* `Cslib.DiscreteTime.dtft_decimate`: keeping every `M`th sample averages `M` shifted copies of the
  spectrum.
* `Cslib.DiscreteTime.dtft_decimate_of_bandLimited`: a signal with no spectrum from half the new
  sampling rate upwards is decimated without aliasing.

## References

* [A. V. Oppenheim and R. W. Schafer, *Discrete-Time Signal Processing*, third
  edition][OppenheimSchafer2026], equations (2.103) and (2.104) (p. 40), the convolution theorem
  (2.164) (p. 60), and downsampling (4.77) and (4.78) (p. 181). The book writes the frequency as an
  angle `ω = 2 π f`. Its sufficient condition for the transform to exist is absolute summability
  (pp. 48 and 50), which is the hypothesis here. Of the main results, only `convolution_tone` needs
  no hypothesis.
-/

@[expose] public section

open scoped DiscreteConvolution FourierTransform
open Finset

namespace Cslib.DiscreteTime

/-- The **discrete-time Fourier transform** of the signal `x`, with the frequency `f` in cycles per
sample. For the impulse response of a filter this is its frequency response. It is zero when `x` is
not summable. -/
noncomputable def dtft (x : ℤ → ℂ) (f : ℝ) : ℂ :=
  ∑' n, x n * 𝐞 (-(n * f))

/-- The signal that keeps every `M`th sample of `x`. -/
def decimate (M : ℕ) (x : ℤ → ℂ) (n : ℤ) : ℂ := x (M * n)

variable {h x : ℤ → ℂ} {M : ℕ}

/-- The character `𝐞` as a complex number turns sums into products. -/
theorem coe_fourierChar_add (a b : ℝ) : (𝐞 (a + b) : ℂ) = 𝐞 a * 𝐞 b := by
  rw [AddChar.map_add_eq_mul, Circle.coe_mul]

private theorem char_intCast (n : ℤ) : (𝐞 (n : ℝ) : ℂ) = 1 := by
  rw [Real.fourierChar_apply, Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

private theorem norm_term (x : ℤ → ℂ) (f : ℝ) (n : ℤ) : ‖x n * 𝐞 (-(n * f))‖ = ‖x n‖ := by
  rw [norm_mul, Circle.norm_coe, mul_one]

private theorem summable_term (hx : Summable x) (f : ℝ) :
    Summable fun n => x n * 𝐞 (-(n * f)) :=
  .of_norm (by simpa only [norm_term] using hx.norm)

/-- The transform of a summable signal is continuous. -/
theorem continuous_dtft (hx : Summable x) : Continuous (dtft x) := by
  have := Real.continuous_fourierChar
  exact continuous_tsum (fun n => by fun_prop) hx.norm fun n f => (norm_term x f n).le

/-- The transform of a summable signal is bounded by the sum of the magnitudes. -/
theorem norm_dtft_le (hx : Summable x) (f : ℝ) : ‖dtft x f‖ ≤ ∑' n, ‖x n‖ :=
  tsum_of_norm_bounded hx.norm.hasSum fun n => (norm_term x f n).le

/-- The pairs of integers with sum `n`, indexed by the first of them. -/
private def fiberEquiv (n : ℤ) : ℤ ≃ DiscreteConvolution.addFiber n where
  toFun k := ⟨(k, n - k), DiscreteConvolution.mem_addFiber.mpr (add_sub_cancel k n)⟩
  invFun p := p.val.1
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext rfl
    (sub_eq_iff_eq_add'.mpr (DiscreteConvolution.mem_addFiber.mp p.property).symm))

/-- The output of a filter as the convolution sum over the delays. -/
theorem convolution_apply (h x : ℤ → ℂ) (n : ℤ) : (h ⋆ᵣ₊ x) n = ∑' k, h k * x (n - k) := by
  rw [DiscreteConvolution.addRingConvolution_apply, ← (fiberEquiv n).tsum_eq]
  rfl

/-- **Cauchy-Schwarz inequality for filters.** If the impulse response and the input have finite
energy, the convolution sum converges absolutely, and no output sample exceeds the product of the
square roots of the two energies. -/
theorem summable_and_norm_convolution_le (hh : Summable fun n => ‖h n‖ ^ 2)
    (hx : Summable fun n => ‖x n‖ ^ 2) (n : ℤ) : Summable (fun k => h k * x (n - k)) ∧
      ‖(h ⋆ᵣ₊ x) n‖ ≤ √(∑' k, ‖h k‖ ^ 2) * √(∑' k, ‖x k‖ ^ 2) := by
  have hx' : Summable fun k => ‖x (n - k)‖ ^ 2 := (Equiv.subLeft n).summable_iff.mpr hx
  have e : ∑' k, ‖x (n - k)‖ ^ 2 = ∑' k, ‖x k‖ ^ 2 :=
    (Equiv.subLeft n).tsum_eq fun k => ‖x k‖ ^ 2
  have cs := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg Real.HolderConjugate.two_two
    (f := fun k => ‖h k‖) (g := fun k => ‖x (n - k)‖) (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) (by simpa using hh) (by simpa using hx')
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, ← norm_mul, e] at cs
  rw [convolution_apply]
  exact ⟨cs.1.of_norm, (norm_tsum_le_tsum_norm cs.1).trans cs.2⟩

/-- **Complex exponentials are eigenfunctions of every filter**, and the frequency response is the
eigenvalue. The source assumes a stable filter, that is, a summable `h`. For any other `h` both
sides are zero. -/
theorem convolution_tone (h : ℤ → ℂ) (f : ℝ) (n : ℤ) :
    (h ⋆ᵣ₊ fun m => (𝐞 (m * f) : ℂ)) n = dtft h f * 𝐞 (n * f) := by
  rw [convolution_apply, dtft, ← tsum_mul_right]
  refine tsum_congr fun k => ?_
  rw [mul_assoc, ← coe_fourierChar_add]
  congr 3
  push_cast
  ring

/-- **The convolution theorem.** Filtering multiplies the spectrum by the frequency response. -/
theorem dtft_convolution (hh : Summable h) (hx : Summable x) (f : ℝ) :
    dtft (h ⋆ᵣ₊ x) f = dtft h f * dtft x f := by
  have pair := summable_mul_of_summable_norm (summable_term hh f).norm (summable_term hx f).norm
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun p := (p.2, p.1 - p.2), invFun p := (p.1 + p.2, p.1)
      left_inv p := by simp
      right_inv p := by simp }
  have term (n k : ℤ) : h k * 𝐞 (-(k * f)) * (x (n - k) * 𝐞 (-((n - k : ℤ) * f))) =
      h k * x (n - k) * 𝐞 (-(n * f)) := by
    rw [mul_mul_mul_comm, ← coe_fourierChar_add]
    congr 3
    push_cast
    ring
  rw [dtft, dtft, dtft]
  refine Eq.trans ?_ (((tsum_mul_tsum_of_summable_norm (summable_term hh f).norm
    (summable_term hx f).norm).trans (e.tsum_eq _).symm).trans
    (e.summable_iff.mpr pair).tsum_prod).symm
  refine tsum_congr fun n => ?_
  rw [convolution_apply, ← tsum_mul_right]
  exact tsum_congr fun k => (term n k).symm

/-- Frequencies that differ by a whole number of cycles per sample are the same frequency. -/
theorem dtft_add_intCast (x : ℤ → ℂ) (f : ℝ) (j : ℤ) : dtft x (f + j) = dtft x f := by
  refine tsum_congr fun n => ?_
  rw [show -((n : ℝ) * (f + j)) = -(n * f) + ((-(n * j) : ℤ) : ℝ) by push_cast; ring,
    coe_fourierChar_add, char_intCast, mul_one]

/-- The `M` characters that agree on the multiples of `M` cancel elsewhere. -/
private theorem sum_char_div (hM : M ≠ 0) (n : ℤ) :
    ∑ i ∈ range M, (𝐞 (-(n * i / M)) : ℂ) = if (M : ℤ) ∣ n then (M : ℂ) else 0 := by
  have root (i : ℕ) : (𝐞 (-(n * i / M)) : ℂ) =
      (Complex.exp (2 * Real.pi * Complex.I / M) ^ (-n)) ^ i := by
    rw [Real.fourierChar_apply, ← zpow_natCast, ← zpow_mul, ← Complex.exp_intCast_mul]
    congr 1
    push_cast
    ring
  rw [sum_congr rfl fun i _ => root i,
    ForMathlib.IsPrimitiveRoot.geom_sum_zpow (Complex.isPrimitiveRoot_exp M hM)]
  simp only [dvd_neg]

/-- **Decimation folds the spectrum.** Keeping every `M`th sample averages the `M` parts of the
spectrum that fall on the same frequency at the lower rate. The source shifts by `-i / M` where this
statement shifts by `i / M`; the sums agree because the spectrum has period one. -/
theorem dtft_decimate (hM : M ≠ 0) (hx : Summable x) (f : ℝ) :
    dtft (decimate M x) f = (∑ i ∈ range M, dtft x ((f + i) / M)) / M := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  have hMC : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  have fold (n : ℤ) : ∑ i ∈ range M, x n * (𝐞 (-(n * ((f + i) / M))) : ℂ) =
      x n * 𝐞 (-(n * (f / M))) * if (M : ℤ) ∣ n then (M : ℂ) else 0 := by
    rw [← sum_char_div hM, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [show -((n : ℝ) * ((f + i) / M)) = -(n * (f / M)) + -(n * i / M) by ring,
      coe_fourierChar_add, mul_assoc]
  unfold dtft
  rw [← Summable.tsum_finsetSum fun i _ => summable_term hx _, eq_div_iff hMC, ← tsum_mul_right]
  simp only [fold]
  have inj : Function.Injective fun n : ℤ => (M : ℤ) * n :=
    mul_right_injective₀ (by exact_mod_cast hM)
  rw [← inj.tsum_eq (f := fun n => x n * (𝐞 (-(n * (f / M))) : ℂ) *
    if (M : ℤ) ∣ n then (M : ℂ) else 0)]
  · refine tsum_congr fun n => ?_
    rw [ite_eq_left (dvd_mul_right _ _), decimate,
      show -(((M * n : ℤ) : ℝ) * (f / M)) = -(n * f) by push_cast; field_simp]
  · intro n hn
    by_contra hd
    refine hn ?_
    beta_reduce
    rw [ite_eq_right (fun ⟨m, hm⟩ => hd ⟨m, hm.symm⟩), mul_zero]

/-- **Decimation without aliasing.** If the spectrum vanishes from half the new sampling rate
upwards, one copy remains and nothing folds onto it. The source allows any band edge up to that
frequency and says that aliasing is avoided; this is the largest edge, with the resulting spectrum
written out. -/
theorem dtft_decimate_of_bandLimited (hM : M ≠ 0) (hx : Summable x)
    (band : ∀ g : ℝ, 1 / (2 * M) ≤ |g| → |g| ≤ 1 / 2 → dtft x g = 0) {f : ℝ} (hf : |f| ≤ 1 / 2) :
    dtft (decimate M x) f = dtft x (f / M) / M := by
  have pos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  obtain ⟨lo, hi⟩ := abs_le.mp hf
  rw [dtft_decimate hM hx, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.pos_of_ne_zero hM)),
    Nat.cast_zero, add_zero]
  intro i hi' h0
  have one : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have top : (i : ℝ) + 1 ≤ M := by exact_mod_cast mem_range.mp hi'
  have low : 1 / (2 * M) ≤ (f + i) / M := by
    rw [← div_div]
    gcongr
    linarith
  have high : (f + i) / M ≤ 1 - 1 / (2 * M) := by
    rw [← div_div, le_sub_iff_add_le, ← add_div, div_le_one pos]
    linarith
  have edge : (0 : ℝ) < 1 / (2 * M) := by positivity
  rcases le_total ((f + i) / M) (1 / 2) with h | h
  · have := abs_of_pos (edge.trans_le low)
    exact band _ (by rwa [this]) (by rwa [this])
  · rw [← sub_add_cancel ((f + i) / M) 1, ← Int.cast_one, dtft_add_intCast, Int.cast_one]
    have : |(f + i) / M - 1| = 1 - (f + i) / M := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    exact band _ (by rw [this]; linarith) (by rw [this]; linarith)

end Cslib.DiscreteTime
