/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.SpecialFunctions.FejerKernel
public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real Trigonometric Polynomials, Vaaler's Kernel Weight, and Periodic Fejér Kernel

Foundational building blocks for [Vaaler1985]: degree-`≤ N` real `1`-periodic trigonometric
polynomials (`RealTrigPoly`), their algebra, differentiation, mean value, root counting, and sign
alternation, Vaaler's kernel weight `vaalerJHat`, and the periodic Fejér kernel
`periodicFejerKernel`.

## Main definitions

* `Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler.RealTrigPoly`: degree-`≤ N` real `1`-periodic
  trigonometric polynomials with evaluation, algebra, shift, and formal derivative `derivPoly`.
* `Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler.vaalerJHat`: Vaaler's kernel weight `Ĵ(t)`
  ([Vaaler1985], Theorem 6, eq. (2.28), p. 192).
* `Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler.periodicFejerKernel` and `fejerPoly`:
  `1`-periodic Fejér kernel `k_N` and its `RealTrigPoly` realization ([Vaaler1985], eq. (6.5)).

## Main results

* `RealTrigPoly.intervalIntegral_eval`, `RealTrigPoly.sum_root_weights_le`, and
  `RealTrigPoly.alternating_of_full_zeros`: mean value, multiplicity-`≤ 2` root bound, and strict
  sign alternation for full-zero trigonometric polynomials.
* `vaalerJHat_pos_of_abs_lt_one`, `vaalerJHat_nonneg`, and `vaalerJHat_le_one`: range bounds for
  `vaalerJHat`.
* `periodicFejerKernel_mul_sq_sin`: closed-form identity for `periodicFejerKernel`.

## References

* [J. D. Vaaler, *Some extremal functions in Fourier analysis*][Vaaler1985]
-/

public section

namespace Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler

open scoped BigOperators
open Finset Real

/-! ### Real `1`-periodic trigonometric polynomials -/

/-- A real-valued `1`-periodic trigonometric polynomial of degree at most `N`:
`a₀ + ∑ k : Fin N, (cosCoeff k * cos (2 π (k + 1) x) + sinCoeff k * sin (2 π (k + 1) x))`.
Indexing the non-constant harmonics by `Fin N` keeps frequencies strictly within `1, …, N` with no
out-of-range junk coefficients. -/
structure RealTrigPoly (N : ℕ) where
  /-- The constant (`0`-th Fourier) coefficient, equal to the integral over any unit interval. -/
  constTerm : ℝ
  /-- Coefficient of `cos (2 π (k + 1) x)`. -/
  cosCoeff : Fin N → ℝ
  /-- Coefficient of `sin (2 π (k + 1) x)`. -/
  sinCoeff : Fin N → ℝ

namespace RealTrigPoly

/-- Evaluate a real trigonometric polynomial of degree at most `N` at `x : ℝ`. -/
noncomputable def eval {N : ℕ} (p : RealTrigPoly N) (x : ℝ) : ℝ :=
  p.constTerm + ∑ k : Fin N,
    (p.cosCoeff k * Real.cos (2 * π * (k.val + 1 : ℝ) * x) +
      p.sinCoeff k * Real.sin (2 * π * (k.val + 1 : ℝ) * x))

/-- Unfolding equation for `RealTrigPoly.eval`. -/
theorem eval_eq {N : ℕ} (p : RealTrigPoly N) (x : ℝ) :
    p.eval x = p.constTerm + ∑ k : Fin N,
      (p.cosCoeff k * Real.cos (2 * π * (k.val + 1 : ℝ) * x) +
        p.sinCoeff k * Real.sin (2 * π * (k.val + 1 : ℝ) * x)) := by
  rfl

/-- Every `RealTrigPoly N` is `1`-periodic. -/
theorem periodic {N : ℕ} (p : RealTrigPoly N) : Function.Periodic p.eval 1 := fun x => by
  simp only [eval]
  refine congrArg (p.constTerm + ·) (sum_congr rfl fun k _ => ?_)
  have hc : 2 * π * (k.val + 1 : ℝ) * (x + 1) =
      2 * π * (k.val + 1 : ℝ) * x + ((k.val + 1 : ℕ) : ℝ) * (2 * π) := by push_cast; ring
  rw [hc, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- Constant trigonometric polynomial of degree at most `N`. -/
@[expose] noncomputable def const (N : ℕ) (c : ℝ) : RealTrigPoly N := ⟨c, 0, 0⟩

/-- Pointwise sum of two `RealTrigPoly N` polynomials. -/
@[expose] noncomputable def add {N : ℕ} (p q : RealTrigPoly N) : RealTrigPoly N :=
  ⟨p.constTerm + q.constTerm, p.cosCoeff + q.cosCoeff, p.sinCoeff + q.sinCoeff⟩

/-- Pointwise difference of two `RealTrigPoly N` polynomials. -/
@[expose] noncomputable def sub {N : ℕ} (p q : RealTrigPoly N) : RealTrigPoly N :=
  ⟨p.constTerm - q.constTerm, p.cosCoeff - q.cosCoeff, p.sinCoeff - q.sinCoeff⟩

/-- Scalar multiple of a `RealTrigPoly N` polynomial. -/
@[expose] noncomputable def smul {N : ℕ} (c : ℝ) (p : RealTrigPoly N) : RealTrigPoly N :=
  ⟨c * p.constTerm, fun k => c * p.cosCoeff k, fun k => c * p.sinCoeff k⟩

/-- Argument-negated polynomial `x ↦ p.eval (-x)`. -/
@[expose] noncomputable def negArg {N : ℕ} (p : RealTrigPoly N) : RealTrigPoly N :=
  ⟨p.constTerm, p.cosCoeff, fun k => -p.sinCoeff k⟩

/-- Argument-shifted polynomial `x ↦ p.eval (x - γ)`. -/
@[expose] noncomputable def shift {N : ℕ} (p : RealTrigPoly N) (γ : ℝ) : RealTrigPoly N where
  constTerm := p.constTerm
  cosCoeff k := p.cosCoeff k * Real.cos (2 * π * (k.val + 1 : ℝ) * γ) -
    p.sinCoeff k * Real.sin (2 * π * (k.val + 1 : ℝ) * γ)
  sinCoeff k := p.cosCoeff k * Real.sin (2 * π * (k.val + 1 : ℝ) * γ) +
    p.sinCoeff k * Real.cos (2 * π * (k.val + 1 : ℝ) * γ)

/-- Formal derivative of a `RealTrigPoly N`, satisfying `(p.derivPoly).eval = deriv p.eval`. -/
@[expose] noncomputable def derivPoly {N : ℕ} (p : RealTrigPoly N) : RealTrigPoly N where
  constTerm := 0
  cosCoeff k := 2 * π * (k.val + 1 : ℝ) * p.sinCoeff k
  sinCoeff k := -(2 * π * (k.val + 1 : ℝ) * p.cosCoeff k)

/-- Evaluation of `RealTrigPoly.const`. -/
@[simp]
theorem eval_const (N : ℕ) (c x : ℝ) : (const N c).eval x = c := by
  simp only [const, eval, Pi.zero_apply, zero_mul, add_zero, sum_const_zero]

/-- Evaluation of `RealTrigPoly.add`. -/
@[simp]
theorem eval_add {N : ℕ} (p q : RealTrigPoly N) (x : ℝ) :
    (p.add q).eval x = p.eval x + q.eval x := by
  simp only [add, eval, Pi.add_apply, add_mul, sum_add_distrib]
  ring

/-- Evaluation of `RealTrigPoly.sub`. -/
@[simp]
theorem eval_sub {N : ℕ} (p q : RealTrigPoly N) (x : ℝ) :
    (p.sub q).eval x = p.eval x - q.eval x := by
  simp only [sub, eval, Pi.sub_apply, sub_mul, sum_sub_distrib, sum_add_distrib]
  ring

/-- Evaluation of `RealTrigPoly.smul`. -/
@[simp]
theorem eval_smul {N : ℕ} (c : ℝ) (p : RealTrigPoly N) (x : ℝ) :
    (p.smul c).eval x = c * p.eval x := by
  simp only [smul, eval, mul_add, mul_sum, mul_assoc]

/-- Evaluation of `RealTrigPoly.negArg`. -/
@[simp]
theorem eval_negArg {N : ℕ} (p : RealTrigPoly N) (x : ℝ) :
    p.negArg.eval x = p.eval (-x) := by
  simp only [negArg, eval, mul_neg, Real.cos_neg, Real.sin_neg, neg_mul]

/-- Evaluation of `RealTrigPoly.shift`. -/
@[simp]
theorem eval_shift {N : ℕ} (p : RealTrigPoly N) (γ x : ℝ) :
    (p.shift γ).eval x = p.eval (x - γ) := by
  simp only [shift, eval]
  refine congrArg (p.constTerm + ·) (sum_congr rfl fun k _ => ?_)
  rw [mul_sub, Real.cos_sub, Real.sin_sub]
  ring

/-- `p.eval` has derivative `p.derivPoly.eval x` at every `x : ℝ`. -/
theorem hasDerivAt_eval {N : ℕ} (p : RealTrigPoly N) (x : ℝ) :
    HasDerivAt p.eval (p.derivPoly.eval x) x := by
  have hadd : HasDerivAt p.eval (0 + ∑ k : Fin N,
      (2 * π * (k.val + 1 : ℝ) * p.sinCoeff k * Real.cos (2 * π * (k.val + 1 : ℝ) * x) +
        -(2 * π * (k.val + 1 : ℝ) * p.cosCoeff k) *
          Real.sin (2 * π * (k.val + 1 : ℝ) * x))) x :=
    (hasDerivAt_const x p.constTerm).fun_add <| HasDerivAt.fun_sum fun k _ => by
      have ha := ((hasDerivAt_id' x).const_mul (2 * π * (k.val + 1 : ℝ))).congr_deriv (mul_one _)
      exact ((ha.cos.const_mul (p.cosCoeff k)).add
        (ha.sin.const_mul (p.sinCoeff k))).congr_deriv (by ring)
  simpa only [derivPoly, eval, zero_add] using hadd

/-- Every `RealTrigPoly N` is everywhere differentiable on `ℝ`. -/
theorem differentiable {N : ℕ} (p : RealTrigPoly N) : Differentiable ℝ p.eval :=
  fun x => (p.hasDerivAt_eval x).differentiableAt

/-- Derivative of `p.eval` equals `p.derivPoly.eval`. -/
theorem deriv_eval {N : ℕ} (p : RealTrigPoly N) (x : ℝ) :
    deriv p.eval x = p.derivPoly.eval x :=
  (p.hasDerivAt_eval x).deriv

/-- The integral of a `RealTrigPoly N` over any unit interval `[a, a + 1]` equals `p.constTerm`. -/
theorem intervalIntegral_eval {N : ℕ} (p : RealTrigPoly N) (a : ℝ) :
    ∫ x in a..(a + 1), p.eval x = p.constTerm := by
  let q : RealTrigPoly N :=
    ⟨0, fun k => -p.sinCoeff k / (2 * π * (k.val + 1 : ℝ)),
      fun k => p.cosCoeff k / (2 * π * (k.val + 1 : ℝ))⟩
  have hderiv (x : ℝ) : HasDerivAt (fun t => p.constTerm * t + q.eval t) (p.eval x) x := by
    have hq : p.constTerm * 1 + q.derivPoly.eval x = p.eval x := by
      simp only [q, derivPoly, eval, zero_add, mul_one]
      refine congrArg (p.constTerm + ·) (sum_congr rfl fun k _ => ?_)
      have hω : (2 : ℝ) * π * (k.val + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hω]
    exact hq ▸ (((hasDerivAt_id' x).const_mul p.constTerm).add (q.hasDerivAt_eval x))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (p.differentiable.continuous.intervalIntegrable _ _), q.periodic a]
  ring

private noncomputable def toComplexPoly {N : ℕ} (p : RealTrigPoly N) : Polynomial ℂ :=
  Polynomial.C (p.constTerm : ℂ) * Polynomial.X ^ N +
    ∑ k : Fin N,
      (Polynomial.C (((p.cosCoeff k : ℂ) - (p.sinCoeff k : ℂ) * Complex.I) / 2) *
          Polynomial.X ^ (N + (k.val + 1)) +
        Polynomial.C (((p.cosCoeff k : ℂ) + (p.sinCoeff k : ℂ) * Complex.I) / 2) *
          Polynomial.X ^ (N - (k.val + 1)))

private theorem natDegree_toComplexPoly_le {N : ℕ} (p : RealTrigPoly N) :
    p.toComplexPoly.natDegree ≤ 2 * N := by
  unfold toComplexPoly
  nat_degree

private theorem eval_toComplexPoly_fourierChar {N : ℕ} (p : RealTrigPoly N) (x : ℝ) :
    p.toComplexPoly.eval (Real.fourierChar x : ℂ) =
      (Real.fourierChar x : ℂ) ^ N * (p.eval x : ℂ) := by
  set z : ℂ := (Real.fourierChar x : ℂ)
  rw [toComplexPoly, eval, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, ← Polynomial.coe_evalRingHom, map_sum,
    Complex.ofReal_add, Complex.ofReal_sum, mul_add, mul_sum]
  refine congrArg₂ (· + ·) (mul_comm _ _) (sum_congr rfl fun k _ => ?_)
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  set m : ℕ := k.val + 1
  have hpow : z ^ m = Complex.exp (↑(2 * π * ((m : ℝ) * x)) * Complex.I) := by
    rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Real.fourierChar_apply]
  have hneg : z ^ (N - m) = z ^ N * Complex.exp (↑(-(2 * π * ((m : ℝ) * x))) * Complex.I) := by
    apply mul_right_cancel₀ (pow_ne_zero m (Circle.coe_ne_zero _))
    rw [← pow_add, Nat.sub_add_cancel k.isLt, mul_assoc, hpow, ← Complex.exp_add]
    simp
  rw [pow_add, hpow, hneg, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg,
    show 2 * π * ((m : ℝ) * x) = 2 * π * (k.val + 1 : ℝ) * x by
      simp only [m]
      push_cast
      ring]
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  linear_combination -(z ^ N * (p.sinCoeff k : ℂ) *
    (Real.sin (2 * π * (k.val + 1 : ℝ) * x) : ℂ)) * Complex.I_sq

private theorem injOn_fourierChar_Ico :
    Set.InjOn (fun x : ℝ => (Real.fourierChar x : ℂ)) (Set.Ico 0 1) := by
  intro x hx y hy hxy
  obtain ⟨k, hk⟩ :=
    Complex.exp_eq_exp_iff_exists_int.mp (by simpa [Real.fourierChar_apply] using hxy)
  have him := congrArg Complex.im hk
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, mul_one, mul_zero, add_zero, sub_zero] at him
  have hxyk : x - y = (k : ℝ) := mul_left_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0) (by linarith)
  have hk0 : (k : ℤ) = 0 := by
    have : (-1 : ℤ) < k := by exact_mod_cast (by linarith [hx.1, hy.2] : (-1 : ℝ) < k)
    have : k < (1 : ℤ) := by exact_mod_cast (by linarith [hx.2, hy.1] : (k : ℝ) < 1)
    omega
  simp only [hk0, Int.cast_zero] at hxyk
  linarith

private theorem isRoot_deriv_toComplexPoly {N : ℕ} (p : RealTrigPoly N) {t : ℝ}
    (ht : p.eval t = 0) (hdt : deriv p.eval t = 0) :
    p.toComplexPoly.derivative.IsRoot (Real.fourierChar t : ℂ) := by
  let e : ℝ → ℂ := fun x => (Real.fourierChar x : ℂ)
  have he_d : HasDerivAt e (e t * ((2 * π : ℂ) * Complex.I)) t := by
    have h1 := ((hasDerivAt_id' t).const_mul (2 * π)).congr_deriv (mul_one _)
    simpa only [e, Real.fourierChar_apply, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      (h1.ofReal_comp.mul_const Complex.I).cexp
  have hrhs : HasDerivAt (fun x => e x ^ N * (p.eval x : ℂ)) 0 t := by
    convert (he_d.pow N).mul
      (by simpa [← p.deriv_eval t, hdt] using (p.hasDerivAt_eval t).ofReal_comp) using 1
    simp [ht]
  have hlhs : HasDerivAt (fun x => e x ^ N * (p.eval x : ℂ))
      (p.toComplexPoly.derivative.eval (e t) * (e t * ((2 * π : ℂ) * Complex.I))) t :=
    ((p.toComplexPoly.hasDerivAt (e t)).comp t he_d).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x => (eval_toComplexPoly_fourierChar p x).symm)
  exact (mul_eq_zero.mp (hlhs.unique hrhs)).resolve_right
    (mul_ne_zero (Circle.coe_ne_zero _)
      (mul_ne_zero (by exact_mod_cast (by positivity : (2 : ℝ) * π ≠ 0)) Complex.I_ne_zero))

/-- Multiplicity-`≤ 2` root bound for a nonzero `RealTrigPoly N` on `[0, 1)`: a set `S ⊆ [0, 1)`
of zeros of `p.eval`, counting zeros where `deriv p.eval t = 0` with weight `2` and simple zeros
with weight `1`, has total weight at most `2 * N`. -/
theorem sum_root_weights_le {N : ℕ} (p : RealTrigPoly N)
    (hne : ∃ x₀ : ℝ, p.eval x₀ ≠ 0) (S : Finset ℝ) (hS_sub : ∀ t ∈ S, t ∈ Set.Ico (0 : ℝ) 1)
    (hS_zero : ∀ t ∈ S, p.eval t = 0) :
    ∑ t ∈ S, (if deriv p.eval t = 0 then (2 : ℕ) else 1) ≤ 2 * N := by
  let P := p.toComplexPoly
  let e : ℝ → ℂ := fun x => (Real.fourierChar x : ℂ)
  have hP0 : P ≠ 0 := fun h0 => by
    obtain ⟨x₀, hx₀⟩ := hne
    have h := eval_toComplexPoly_fourierChar p x₀
    rw [show p.toComplexPoly = P from rfl, h0, Polynomial.eval_zero] at h
    exact mul_ne_zero (pow_ne_zero N (Circle.coe_ne_zero _)) (Complex.ofReal_ne_zero.mpr hx₀) h.symm
  have hrt (t : ℝ) (ht : t ∈ S) : P.IsRoot (e t) := by
    simp [Polynomial.IsRoot, P, e, eval_toComplexPoly_fourierChar, hS_zero t ht]
  calc ∑ t ∈ S, (if deriv p.eval t = 0 then 2 else 1)
      ≤ ∑ t ∈ S, P.roots.count (e t) := sum_le_sum fun t ht => by
          rw [Polynomial.count_roots]
          split_ifs with hdt
          · exact (Polynomial.one_lt_rootMultiplicity_iff_isRoot hP0).mpr
              ⟨hrt t ht, isRoot_deriv_toComplexPoly p (hS_zero t ht) hdt⟩
          · exact (Polynomial.rootMultiplicity_pos hP0).mpr (hrt t ht)
    _ = ∑ z ∈ S.image e, P.roots.count z := (sum_image (f := fun z => P.roots.count z)
        fun x hx y hy => injOn_fourierChar_Ico (hS_sub x hx) (hS_sub y hy)).symm
    _ ≤ ∑ z ∈ P.roots.toFinset, P.roots.count z := sum_le_sum_of_subset fun z hz => by
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr (hrt t ht))
    _ = P.roots.card := Multiset.toFinset_sum_count_eq P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ 2 * N := natDegree_toComplexPoly_le p

private theorem sign_flip_across_simple_zero {h : ℝ → ℝ} {l a u : ℝ}
    (hd : Differentiable ℝ h) (hla : l < a) (hau : a < u) (ha : h a = 0) (hda : deriv h a ≠ 0)
    (hleft : ∀ x ∈ Set.Ioo l a, h x < 0) (hright_ne : ∀ x ∈ Set.Ioo a u, h x ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Ioo a u) : 0 < h x := by
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hd a).hasDerivAt).congr (slope_def_field h a)
  have hd_pos : 0 < deriv h a := lt_of_le_of_ne (ge_of_tendsto (hslope.mono_left
      (nhdsWithin_mono (s := Set.Iio a) a fun _ ht => ne_of_lt ht)) (by
    filter_upwards [Ioo_mem_nhdsLT hla] with t ht
    rw [ha, sub_zero]
    exact div_nonneg_of_nonpos (hleft t ht).le (by linarith [ht.2]))) hda.symm
  obtain ⟨y, hy_mem, hy_q⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hau)
    ((hslope.mono_left (nhdsWithin_mono (s := Set.Ioi a) a fun _ ht => ne_of_gt ht)).eventually
      (lt_mem_nhds hd_pos))).exists
  rw [ha, sub_zero] at hy_q
  have hy_pos : 0 < h y := (div_pos_iff_of_pos_right (by linarith [hy_mem.1])).mp hy_q
  by_contra hx_le
  obtain ⟨z, hz, hz0⟩ := isPreconnected_Ioo.intermediate_value hx hy_mem hd.continuous.continuousOn
    ⟨(lt_of_le_of_ne (not_lt.mp hx_le) (hright_ne x hx)).le, hy_pos.le⟩
  exact hright_ne z hz hz0

/-- Strict sign alternation for a `RealTrigPoly N` attaining all `2 * N` zeros inside `(0, 1)`:
if `fp.eval 0 < 0` and `fp.eval` vanishes at the `2 * N` strictly increasing interior nodes of a
partition `0 = p 0 < p 1 < ⋯ < p (2 * N + 1) = 1`, then `0 < (-1) ^ (j + 1) * fp.eval t` on every
open subinterval `(p j, p (j + 1))`. -/
theorem alternating_of_full_zeros {N : ℕ} {fp : RealTrigPoly N}
    {p : Fin (2 * N + 2) → ℝ} (hp : StrictMono p) (hp0 : p 0 = 0)
    (hp1 : p (Fin.last (2 * N + 1)) = 1) (hf0 : fp.eval 0 < 0)
    (hzero : ∀ i : Fin (2 * N), fp.eval (p i.castSucc.succ) = 0) :
    ∀ j : Fin (2 * N + 1), ∀ t ∈ Set.Ioo (p j.castSucc) (p j.succ),
      0 < (-1 : ℝ) ^ (j.val + 1) * fp.eval t := by
  let S : Finset ℝ := univ.image (p ∘ Fin.succ ∘ Fin.castSucc)
  have hS_card : S.card = 2 * N := by
    rw [card_image_of_injective _ (hp.injective.comp
      ((Fin.succ_injective _).comp (Fin.castSucc_injective _))), card_fin]
  have hS_sub : ∀ t ∈ S, t ∈ Set.Ico (0 : ℝ) 1 := forall_mem_image.mpr fun i _ =>
    ⟨hp0 ▸ (hp (Fin.succ_pos _)).le, hp1 ▸ hp (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_last i))⟩
  have hS_zero : ∀ t ∈ S, fp.eval t = 0 := forall_mem_image.mpr fun i _ => hzero i
  have hones (T : Finset ℝ) : T.card ≤ ∑ t ∈ T, (if deriv fp.eval t = 0 then (2 : ℕ) else 1) := by
    simpa using sum_le_sum (s := T) fun t _ =>
      (by split_ifs <;> decide : 1 ≤ if deriv fp.eval t = 0 then (2 : ℕ) else 1)
  have hsimple (i : Fin (2 * N)) : deriv fp.eval (p i.castSucc.succ) ≠ 0 := fun hdi => by
    have hmem : p i.castSucc.succ ∈ S := mem_image_of_mem _ (mem_univ i)
    have hbd := fp.sum_root_weights_le ⟨0, ne_of_lt hf0⟩ S hS_sub hS_zero
    rw [← add_sum_erase _ _ hmem] at hbd
    simp only [hdi, ↓reduceIte] at hbd
    have hge := hones (S.erase (p i.castSucc.succ))
    rw [card_erase_of_mem hmem, hS_card] at hge
    omega
  have honly (j : Fin (2 * N + 1)) {t : ℝ} (ht : t ∈ Set.Ioo (p j.castSucc) (p j.succ)) :
      fp.eval t ≠ 0 := fun hft => by
    have htS : t ∉ S := fun h => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp h
      have : j.val < i.val + 1 := hp.lt_iff_lt.mp ht.1
      have : i.val + 1 < j.val + 1 := hp.lt_iff_lt.mp ht.2
      omega
    have htI : t ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨(hp0 ▸ hp.monotone (Fin.zero_le j.castSucc)).trans ht.1.le,
        ht.2.trans_le (hp1 ▸ hp.monotone (Fin.le_last j.succ))⟩
    have hbd := fp.sum_root_weights_le ⟨0, ne_of_lt hf0⟩ (insert t S)
      (fun u hu => (mem_insert.mp hu).elim (· ▸ htI) (hS_sub u))
      (fun u hu => (mem_insert.mp hu).elim (· ▸ hft) (hS_zero u))
    have hge := hones (insert t S)
    rw [card_insert_of_notMem htS, hS_card] at hge
    omega
  intro j
  refine Fin.induction (fun t ht => ?_) (fun j ih t ht => ?_) j
  · simp only [Fin.val_zero, zero_add, pow_one, neg_mul, one_mul, Left.neg_pos_iff]
    by_contra hge
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Ioo ht.1.le fp.differentiable.continuous.continuousOn
      ⟨hp0.symm ▸ hf0, lt_of_le_of_ne (not_lt.mp hge) (honly 0 ht).symm⟩
    exact honly 0 ⟨hz.1, hz.2.trans ht.2⟩ hz0
  · let s : ℝ := (-1 : ℝ) ^ j.val
    have hs_ne : s ≠ 0 := pow_ne_zero j.val (by norm_num)
    rw [show (-1 : ℝ) ^ (j.succ.val + 1) = s by simp only [s, Fin.val_succ]; ring]
    refine sign_flip_across_simple_zero (h := fun u => s * fp.eval u)
      (fp.differentiable.const_mul s) (hp j.castSucc.castSucc_lt_succ)
      (hp (Fin.succ_lt_succ_iff.mpr j.castSucc_lt_succ)) (by simp [hzero j])
      (by
        rw [((fp.differentiable _).hasDerivAt.const_mul s).deriv]
        exact mul_ne_zero hs_ne (hsimple j))
      (fun u hu => by
        have := ih u hu
        simp only [Fin.val_castSucc, pow_succ, mul_neg_one] at this
        linarith)
      (fun u hu => mul_ne_zero hs_ne (honly j.succ (by rwa [Fin.succ_castSucc] at hu)))
      (by rwa [← Fin.succ_castSucc] at ht)

end RealTrigPoly

/-! ### Vaaler's kernel weight `Ĵ` -/

/-- Vaaler's function `Ĵ(t)` ([Vaaler1985], Theorem 6, eq. (2.28), p. 192):
`Ĵ(0) = 1`, `Ĵ(t) = π t (1 - |t|) cot (π t) + |t|` for `0 < |t| < 1`, and `Ĵ(t) = 0` for
`1 ≤ |t|`. -/
noncomputable def vaalerJHat (t : ℝ) : ℝ :=
  if t = 0 then 1
  else if |t| < 1 then π * t * (1 - |t|) * Real.cot (π * t) + |t|
  else 0

/-- Unfolding equation for `vaalerJHat`. -/
theorem vaalerJHat_eq (t : ℝ) :
    vaalerJHat t =
      if t = 0 then 1
      else if |t| < 1 then π * t * (1 - |t|) * Real.cot (π * t) + |t|
      else 0 := by
  rfl

/-- `vaalerJHat` is even. -/
theorem vaalerJHat_neg (t : ℝ) : vaalerJHat (-t) = vaalerJHat t := by
  simp only [vaalerJHat, neg_eq_zero, abs_neg, Real.cot_eq_cos_div_sin, mul_neg, Real.cos_neg,
    Real.sin_neg]
  split_ifs <;> ring

private theorem mul_cos_lt_sin {u : ℝ} (hu0 : 0 < u) (hupi : u < π) :
    u * Real.cos u < Real.sin u := by
  rcases lt_or_ge u (π / 2) with hlt | hge
  · have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith, hlt⟩
    exact (lt_div_iff₀ hcos).mp (Real.tan_eq_sin_div_cos u ▸ Real.lt_tan hu0 hlt)
  · have hcos : Real.cos u ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith)
    nlinarith [Real.sin_pos_of_pos_of_lt_pi hu0 hupi]

private theorem vaalerJHat_of_Ioo {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    vaalerJHat t =
      (π * t * (1 - t) * Real.cos (π * t) + t * Real.sin (π * t)) / Real.sin (π * t) := by
  have hsin : Real.sin (π * t) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0) (by nlinarith [Real.pi_pos]))
  simp only [vaalerJHat, ne_of_gt ht0, ↓reduceIte, abs_of_pos ht0, ht1, Real.cot_eq_cos_div_sin,
    ← mul_div_assoc]
  rw [div_add' _ _ _ hsin]

/-- `vaalerJHat t` is strictly positive on `(-1, 1)`. -/
theorem vaalerJHat_pos_of_abs_lt_one {t : ℝ} (ht : |t| < 1) : 0 < vaalerJHat t := by
  wlog ht0 : 0 ≤ t generalizing t
  · rw [← vaalerJHat_neg]
    exact this (by rwa [abs_neg]) (by linarith)
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · simp [vaalerJHat]
  have ht1 : t < 1 := by rwa [abs_of_pos hpos] at ht
  have hsin : 0 < Real.sin (π * t) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hpos) (by nlinarith [Real.pi_pos])
  have hkey := mul_cos_lt_sin (u := π * (1 - t)) (by nlinarith [Real.pi_pos])
    (by nlinarith [Real.pi_pos])
  rw [show π * (1 - t) = π - π * t by ring, Real.cos_pi_sub, Real.sin_pi_sub] at hkey
  rw [vaalerJHat_of_Ioo hpos ht1]
  exact div_pos (by nlinarith) hsin

/-- `vaalerJHat t` is everywhere nonnegative. -/
theorem vaalerJHat_nonneg (t : ℝ) : 0 ≤ vaalerJHat t := by
  by_cases ht : |t| < 1
  · exact (vaalerJHat_pos_of_abs_lt_one ht).le
  · simp only [vaalerJHat, ht, ↓reduceIte]
    split_ifs <;> norm_num

/-- `vaalerJHat t ≤ 1` for all `t : ℝ`. -/
theorem vaalerJHat_le_one (t : ℝ) : vaalerJHat t ≤ 1 := by
  wlog ht0 : 0 ≤ t generalizing t
  · rw [← vaalerJHat_neg]
    exact this (-t) (by linarith)
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · simp [vaalerJHat]
  by_cases ht1 : t < 1
  · have hsin : 0 < Real.sin (π * t) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hpos) (by nlinarith [Real.pi_pos])
    have hkey := mul_cos_lt_sin (u := π * t) (mul_pos Real.pi_pos hpos) (by nlinarith [Real.pi_pos])
    rw [vaalerJHat_of_Ioo hpos ht1, div_le_one hsin]
    nlinarith
  · simp [vaalerJHat, ne_of_gt hpos, abs_of_pos hpos, ht1]

/-! ### Periodic Fejér kernel -/

/-- The `1`-periodic Fejér kernel of degree at most `N` ([Vaaler1985], eq. (6.5), p. 206), expressed
via `Polynomial.fejerKernel`. -/
noncomputable def periodicFejerKernel (N : ℕ) (x : ℝ) : ℝ :=
  ((N + 1 : ℕ) : ℝ) * Polynomial.fejerKernel (N + 1) (2 * π * x)

/-- Definition of `periodicFejerKernel` in terms of `Polynomial.fejerKernel`. -/
theorem periodicFejerKernel_eq (N : ℕ) (x : ℝ) :
    periodicFejerKernel N x = ((N + 1 : ℕ) : ℝ) * Polynomial.fejerKernel (N + 1) (2 * π * x) := by
  rfl

/-- `periodicFejerKernel N x` is everywhere nonnegative. -/
theorem periodicFejerKernel_nonneg (N : ℕ) (x : ℝ) : 0 ≤ periodicFejerKernel N x :=
  mul_nonneg (by positivity) (Polynomial.fejerKernel_nonneg (Nat.succ_pos N) _)

/-- At `x = 0`, `periodicFejerKernel N 0 = N + 1`. -/
theorem periodicFejerKernel_zero (N : ℕ) : periodicFejerKernel N 0 = (N : ℝ) + 1 := by
  rw [periodicFejerKernel, mul_zero, Polynomial.fejerKernel_zero (Nat.succ_pos N), mul_one]
  push_cast
  rfl

/-- `periodicFejerKernel N` is even. -/
theorem periodicFejerKernel_neg (N : ℕ) (x : ℝ) :
    periodicFejerKernel N (-x) = periodicFejerKernel N x := by
  simp [periodicFejerKernel, mul_neg, Polynomial.fejerKernel_neg]

/-- Real trigonometric polynomial realization of `periodicFejerKernel N`. -/
@[expose] noncomputable def fejerPoly (N : ℕ) : RealTrigPoly N where
  constTerm := 1
  cosCoeff k := 2 * (1 - (k.val + 1 : ℝ) / ((N : ℝ) + 1))
  sinCoeff := 0

/-- Cosine-series expansion of `periodicFejerKernel N x` indexed by `Fin N`. -/
theorem periodicFejerKernel_eq_sum_cos (N : ℕ) (x : ℝ) :
    periodicFejerKernel N x =
      1 + 2 * ∑ k : Fin N, (1 - (k.val + 1 : ℝ) / ((N : ℝ) + 1)) *
        Real.cos (2 * π * (k.val + 1 : ℝ) * x) := by
  rw [periodicFejerKernel, Polynomial.mul_fejerKernel_eq (Nat.succ_pos N),
    Fin.sum_univ_eq_sum_range (fun k => (1 - (k + 1 : ℝ) / ((N : ℝ) + 1)) *
      Real.cos (2 * π * (k + 1 : ℝ) * x)),
    sum_Ico_eq_sum_range, Nat.succ_sub_one]
  congr 2
  refine sum_congr rfl fun k _ => ?_
  push_cast
  ring_nf

/-- Evaluation of `fejerPoly N` recovers `periodicFejerKernel N`. -/
@[simp]
theorem eval_fejerPoly (N : ℕ) (x : ℝ) : (fejerPoly N).eval x = periodicFejerKernel N x := by
  rw [periodicFejerKernel_eq_sum_cos, fejerPoly, RealTrigPoly.eval]
  simp only [Pi.zero_apply, zero_mul, add_zero, mul_sum, mul_assoc]

/-- Closed-form identity for the periodic Fejér kernel ([Vaaler1985], eq. (6.5), p. 206):
`k_N(x) * sin (π x) ^ 2 = sin (π (N + 1) x) ^ 2 / (N + 1)`. -/
theorem periodicFejerKernel_mul_sq_sin (N : ℕ) (x : ℝ) :
    periodicFejerKernel N x * Real.sin (π * x) ^ 2 =
      Real.sin (π * ((N : ℝ) + 1) * x) ^ 2 / ((N : ℝ) + 1) := by
  have h := congrArg (((N + 1 : ℕ) : ℝ) * ·)
    (Cslib.ForMathlib.Polynomial.fejerKernel_mul_one_sub_cos (Nat.succ_pos N) (2 * π * x))
  have hcos (θ : ℝ) : 1 - Real.cos (2 * θ) = 2 * Real.sin θ ^ 2 := by
    rw [Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq θ]
  have hM : (N : ℝ) + 1 ≠ 0 := by positivity
  rw [← mul_assoc, ← periodicFejerKernel, show 2 * π * x = 2 * (π * x) by ring,
    show ((N + 1 : ℕ) : ℝ) * (2 * (π * x)) = 2 * (π * ((N : ℝ) + 1) * x) by
      push_cast
      ring,
    hcos, hcos] at h
  push_cast at h
  field_simp [hM] at h ⊢
  linarith

-- Concrete values of `vaalerJHat` at interior, boundary, and exterior points.
private example : vaalerJHat 0 = 1 ∧ vaalerJHat (1 / 2) = 1 / 2 ∧ vaalerJHat 1 = 0 := by
  refine ⟨by simp [vaalerJHat], ?_, by simp [vaalerJHat]⟩
  have harg : π * (1 / 2 : ℝ) = π / 2 := by ring
  norm_num [vaalerJHat, Real.cot_eq_cos_div_sin, harg]

end Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler
