/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Analysis/ODE/Dissipation.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.TransferFunction
public import CslibFrontier.Foundations.Analysis.ODE.StateSpace
import CslibFrontier.Foundations.Analysis.ODE.LinearLyapunov
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quadratic storage functions of LTI systems

For an `LTISystem` `ẋ = A x + B u`, `y = C x + D u` and a real `n × n` matrix `P`, the quadratic
storage `V(x) = xᵀ P x` changes along the state equation at the rate
`ẋᵀ P x + xᵀ P ẋ` with `ẋ = A x + B u`. A *dissipation inequality* bounds this rate by a supply
rate `s(x, u)`. The bounded-real lemma (`CslibFrontier.Foundations.Analysis.ODE.BoundedReal`) and
the positive-real lemma (`CslibFrontier.Foundations.Analysis.ODE.PositiveReal`) both turn such an
inequality into a frequency-domain and a time-domain statement. This file holds the two steps
they share.

* **Time domain** (`Cslib.ForMathlib.LTISystem.integral_nonneg_of_storage_rate_le`). If `P ⪰ 0`
  and the storage rate along a solution on `[0, T]` from `x(0) = 0` is at most a continuous supply
  `s(t)`, then `0 ≤ ∫₀ᵀ s`: integrating gives `V(x(T)) - V(x(0)) ≤ ∫₀ᵀ s`, with
  `V(x(0)) = 0 ≤ V(x(T))`.
* **Frequency domain** (`Cslib.ForMathlib.LTISystem.exists_re_im_of_isUnit`). At `s = i ω` with
  `i ω I - A` invertible, the phasor state `z = (i ω I - A)⁻¹ B v` of a complex input `v = c + i d`
  has real and imaginary parts `a`, `b` with `A a + B c = -ω b` and `A b + B d = ω a`, and the real
  and imaginary parts of `H(i ω) v` are `C a + D c` and `C b + D d`. For every `P`, the storage
  rates at `(a, c)` and `(b, d)` then add up to `0`
  (`Cslib.ForMathlib.LTISystem.storage_rate_add_storage_rate`), so adding the dissipation inequality
  at both points leaves a statement about `H(i ω) v` alone.

## Main results

* `Cslib.ForMathlib.ContinuousOn.dotProduct`, `Cslib.ForMathlib.ContinuousOn.matrix_mulVec`
* `Cslib.ForMathlib.LTISystem.integral_nonneg_of_storage_rate_le`
* `Cslib.ForMathlib.LTISystem.exists_re_im_of_isUnit`,
  `Cslib.ForMathlib.LTISystem.storage_rate_add_storage_rate`
-/

public section

open Set Matrix Complex MeasureTheory LTISystem

namespace Cslib.ForMathlib

/-- The dot product of two vector-valued functions continuous on `s` is continuous on `s`
(`Continuous.dotProduct` for `ContinuousOn`). -/
protected theorem ContinuousOn.dotProduct {X R k : Type*} [TopologicalSpace X] [Fintype k]
    [Mul R] [AddCommMonoid R] [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]
    {f g : X → k → R} {s : Set X} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => f x ⬝ᵥ g x) s :=
  (continuous_fst.dotProduct continuous_snd).comp_continuousOn (hf.prodMk hg)

/-- The product of a matrix-valued and a vector-valued function, both continuous on `s`, is
continuous on `s` (`Continuous.matrix_mulVec` for `ContinuousOn`). -/
theorem ContinuousOn.matrix_mulVec {X R k l : Type*} [TopologicalSpace X] [Fintype l]
    [NonUnitalNonAssocSemiring R] [TopologicalSpace R] [ContinuousAdd R] [ContinuousMul R]
    {M : X → Matrix k l R} {f : X → l → R} {s : Set X} (hM : ContinuousOn M s)
    (hf : ContinuousOn f s) : ContinuousOn (fun x => M x *ᵥ f x) s :=
  (continuous_fst.matrix_mulVec continuous_snd).comp_continuousOn (hM.prodMk hf)

namespace LTISystem

variable {n m p : Type*} [Fintype n] [Fintype m] {S : LTISystem n m p} {P : Matrix n n ℝ}

/-! ### Time domain -/

/-- **Integrated dissipation inequality.** Let `P ⪰ 0` and let `x` solve the state equation on
`[0, T]` from `x(0) = 0`, driven by an input continuous on `[0, T]`. If the storage rate
`ẋᵀ P x + xᵀ P ẋ`, with `ẋ = A x + B u`, is at most `s(t)` at every `t ∈ [0, T]` for a supply `s`
continuous on `[0, T]`, then `0 ≤ ∫₀ᵀ s`. No stability hypothesis is needed. -/
theorem integral_nonneg_of_storage_rate_le (hP : P.PosSemidef) {u : ℝ → m → ℝ}
    {x : ℝ → n → ℝ} {T : ℝ} (hT : 0 ≤ T) (hx : S.IsSolutionOn u x (Icc 0 T))
    (hu : ContinuousOn u (Icc 0 T)) (hx₀ : x 0 = 0) {s : ℝ → ℝ} (hs : ContinuousOn s (Icc 0 T))
    (hrate : ∀ t ∈ Icc 0 T, (S.A *ᵥ x t + S.B *ᵥ u t) ⬝ᵥ (P *ᵥ x t) +
      x t ⬝ᵥ (P *ᵥ (S.A *ᵥ x t + S.B *ᵥ u t)) ≤ s t) :
    0 ≤ ∫ t in 0..T, s t := by
  set w : ℝ → n → ℝ := fun t => S.A *ᵥ x t + S.B *ᵥ u t
  set V' : ℝ → ℝ := fun t => w t ⬝ᵥ (P *ᵥ x t) + x t ⬝ᵥ (P *ᵥ w t)
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht => (hx t ht).continuousWithinAt
  have hwc : ContinuousOn w (Icc 0 T) := (ContinuousOn.matrix_mulVec continuousOn_const hxc).add
    (ContinuousOn.matrix_mulVec continuousOn_const hu)
  have hV'c : ContinuousOn V' (Icc 0 T) :=
    (ContinuousOn.dotProduct hwc (ContinuousOn.matrix_mulVec continuousOn_const hxc)).add
      (ContinuousOn.dotProduct hxc (ContinuousOn.matrix_mulVec continuousOn_const hwc))
  -- the storage `xᵀ P x` has derivative `V'`
  have hV : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun τ => x τ ⬝ᵥ (P *ᵥ x τ)) (V' t) (Icc 0 T) t :=
    fun t ht => hasDerivWithinAt_dotProduct_mulVec_of_hasDerivWithinAt (hx t ht)
  have hftc : ∫ t in 0..T, V' t = x T ⬝ᵥ (P *ᵥ x T) - x 0 ⬝ᵥ (P *ᵥ x 0) :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT
      (fun t ht => (hV t ht).continuousWithinAt)
      (fun t ht => ((hV t (Ioo_subset_Icc_self ht)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt)
      (hV'c.intervalIntegrable_of_Icc (μ := volume) hT)
  have hmono : ∫ t in 0..T, V' t ≤ ∫ t in 0..T, s t :=
    intervalIntegral.integral_mono_on hT (hV'c.intervalIntegrable_of_Icc (μ := volume) hT)
      (hs.intervalIntegrable_of_Icc (μ := volume) hT) hrate
  rw [hftc, hx₀, mulVec_zero, dotProduct_zero, sub_zero] at hmono
  have hPT := hP.dotProduct_mulVec_nonneg (x T)
  rw [star_trivial] at hPT
  linarith

/-! ### Frequency domain -/

omit [Fintype m] in
private theorem re_map_mulVec {k l : Type*} [Fintype l] (M : Matrix k l ℝ) (z : l → ℂ) (i : k) :
    ((M.map (algebraMap ℝ ℂ) *ᵥ z) i).re = (M *ᵥ fun j => (z j).re) i := by
  simp [mulVec, dotProduct, Complex.re_sum]

omit [Fintype m] in
private theorem im_map_mulVec {k l : Type*} [Fintype l] (M : Matrix k l ℝ) (z : l → ℂ) (i : k) :
    ((M.map (algebraMap ℝ ℂ) *ᵥ z) i).im = (M *ᵥ fun j => (z j).im) i := by
  simp [mulVec, dotProduct, Complex.im_sum]

variable [DecidableEq n]

/-- **Phasor states in real coordinates.** If `i ω I - A` is invertible, then for every complex
input phasor `v` with real part `c` and imaginary part `d` there are real vectors `a`, `b` (the
real and imaginary parts of the phasor state `(i ω I - A)⁻¹ B v`) with `A a + B c = -ω b`,
`A b + B d = ω a`, and `H(i ω) v = (C a + D c) + i (C b + D d)`, coordinatewise. -/
theorem exists_re_im_of_isUnit {ω : ℝ}
    (hω : IsUnit (((ω : ℂ) * I) • (1 : Matrix n n ℂ) - S.A.map (algebraMap ℝ ℂ))) (v : m → ℂ) :
    ∃ a b : n → ℝ, S.A *ᵥ a + S.B *ᵥ (fun j => (v j).re) = -ω • b ∧
      S.A *ᵥ b + S.B *ᵥ (fun j => (v j).im) = ω • a ∧
      (fun i => ((S.transferFunction (ω * I) *ᵥ v) i).re) =
        S.C *ᵥ a + S.D *ᵥ (fun j => (v j).re) ∧
      (fun i => ((S.transferFunction (ω * I) *ᵥ v) i).im) =
        S.C *ᵥ b + S.D *ᵥ (fun j => (v j).im) := by
  set K := ((ω : ℂ) * I) • (1 : Matrix n n ℂ) - S.A.map (algebraMap ℝ ℂ)
  set z := K⁻¹ *ᵥ (S.B.map (algebraMap ℝ ℂ) *ᵥ v)
  have hKz : K *ᵥ z = S.B.map (algebraMap ℝ ℂ) *ᵥ v := by
    rw [mulVec_mulVec, mul_nonsing_inv K ((isUnit_iff_isUnit_det K).1 hω), one_mulVec]
  have hH : S.transferFunction (ω * I) *ᵥ v =
      S.C.map (algebraMap ℝ ℂ) *ᵥ z + S.D.map (algebraMap ℝ ℂ) *ᵥ v := by
    rw [transferFunction, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  -- the state equation `i ω z = A z + B v`, split into real and imaginary parts
  have hz : ∀ i, (ω : ℂ) * I * z i =
      (S.A.map (algebraMap ℝ ℂ) *ᵥ z) i + (S.B.map (algebraMap ℝ ℂ) *ᵥ v) i := by
    intro i
    have := congrFun hKz i
    simp only [K, sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at this
    rw [← this]
    ring
  refine ⟨fun j => (z j).re, fun j => (z j).im, ?_, ?_, ?_, ?_⟩
  · ext i
    have := congrArg Complex.re (hz i)
    simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, mul_im,
      zero_mul, add_zero, zero_sub, add_re, re_map_mulVec] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · ext i
    have := congrArg Complex.im (hz i)
    simp only [mul_im, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
      zero_mul, add_zero, zero_add, add_im, im_map_mulVec] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · ext i; rw [hH]; simp only [Pi.add_apply, add_re, re_map_mulVec]
  · ext i; rw [hH]; simp only [Pi.add_apply, add_im, im_map_mulVec]

omit [DecidableEq n] in
/-- **The storage terms of a phasor cancel.** If `A a + B c = -ω b` and `A b + B d = ω a`, then
for every `P` the storage rates at `(a, c)` and at `(b, d)` add up to `0`. -/
theorem storage_rate_add_storage_rate {ω : ℝ} {a b : n → ℝ} {c d : m → ℝ}
    (h₁ : S.A *ᵥ a + S.B *ᵥ c = -ω • b) (h₂ : S.A *ᵥ b + S.B *ᵥ d = ω • a) :
    (S.A *ᵥ a + S.B *ᵥ c) ⬝ᵥ (P *ᵥ a) + a ⬝ᵥ (P *ᵥ (S.A *ᵥ a + S.B *ᵥ c)) +
      ((S.A *ᵥ b + S.B *ᵥ d) ⬝ᵥ (P *ᵥ b) + b ⬝ᵥ (P *ᵥ (S.A *ᵥ b + S.B *ᵥ d))) = 0 := by
  rw [h₁, h₂]
  simp only [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

end LTISystem

end Cslib.ForMathlib
