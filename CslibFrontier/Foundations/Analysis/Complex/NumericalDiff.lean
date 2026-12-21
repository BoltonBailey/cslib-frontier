/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, numerical differentiation on a disk)

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Foundations.Algebra.BigOperators.Intervals
import CslibFrontier.Foundations.Analysis.Calculus.CauchyInterpolation
import CslibFrontier.Foundations.Analysis.Complex.HolomorphicIntegral
import CslibFrontier.Foundations.Analysis.SpecialFunctions.StirlingUpper
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical differentiation on a disk and even-part holomorphic lifting

This module formalizes the one-sided numerical differentiation bound and even-part square-root
holomorphic lifting from Section 6.1 (Lemma 6.1) of Anthropic, *Public-key encryption from GapSVP,
classically* (2026), providing the analytic core of its first GapSVP-to-LWE reduction.

## Main definitions

* `Complex.NumericalDiff.node`: quadratic nodes `δ_i = i² / (4 J²)` (in `[0, 1/4]` for `i ≤ J`).
* `Complex.NumericalDiff.weight`: Lagrange differentiation weights
  `ν_i = (-1)^(i + 1) (8 J² / i²) (J!)² / ((J - i)! (J + i)!)`.
* `Complex.NumericalDiff.OnDisk`: holomorphic functions on `ball 0 (1/2)` that are real-valued on
  `(-1/2, 1/2)` and bounded in norm by `c`.
* `Complex.NumericalDiff.Extends`: real functions extending on `[0, 1/2)` to an `OnDisk` function
  with prescribed derivative at `0`.
* `Complex.NumericalDiff.evenPart`: radial symmetrization `ξ ↦ (a(√ξ • u) + a(-√ξ • u)) / 2`.

## Main results

* `Complex.NumericalDiff.sum_abs_weight_le`: `∑_{i=1}^J |ν_i| ≤ 14 J²`.
* `Complex.NumericalDiff.derivative_interpolant_zero`: the derivative at `0` of the degree-`J`
  Lagrange interpolant equals `∑_{i=1}^J ν_i (g(δ_i) - g(0))`.
* `Complex.NumericalDiff.norm_deriv_sub_sum_weight_le`: Section 6.1, Lemma 6.1,
  `‖deriv ψ 0 - ∑_{i=1}^J ν_i (ψ(δ_i) - ψ(0))‖ ≤ 4 e² J e^(-2 J) c`.
* `Complex.NumericalDiff.OnDisk.norm_deriv_le` and
  `Complex.NumericalDiff.OnDisk.norm_deriv_le_of_values`: difference- and value-to-derivative
  bounds at `0` (Section 6.1, before and at Lemma 6.1).
* `Complex.NumericalDiff.exists_evenPart` and `Complex.NumericalDiff.exists_extends_evenPart`:
  holomorphic square-root lifting with `deriv ψ 0 = (1/2) a''(0)` and Schwarz reflection.
* `Complex.NumericalDiff.exists_disk_of_strip`: rescaling a horizontal-strip holomorphic extension
  to `{η : ℂ | ‖η‖² < 1/2}` along vectors scaled by `s` with `s² ≤ 2`.

## References

* Anthropic (2026), *Public-key encryption from GapSVP, classically*, Section 6.1 (Lemma 6.1),
  in `anthropics/formal-math` (commit `6bb031d7ecd6f25331359cd20e5d4333f389da9b`,
  https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/papers/04-pke-from-gapsvp-classical.pdf).
-/

public section

namespace Complex.NumericalDiff

open Real Filter Metric Finset Polynomial
open Cslib.ForMathlib (exists_sub_interpolate_eq_iteratedDeriv)
open scoped Topology Nat

/-! ### Quadratic interpolation nodes and weights -/

/-- The `i`-th quadratic interpolation node `δ_i = i² / (4 J²)` (in `[0, 1/4]` for `i ≤ J`). -/
@[expose] noncomputable def node (J i : ℕ) : ℝ :=
  (i : ℝ) ^ 2 / (4 * (J : ℝ) ^ 2)

/-- The `i`-th differentiation weight
`ν_i = (-1)^(i + 1) (8 J² / i²) (J!)² / ((J - i)! (J + i)!)`. -/
@[expose] noncomputable def weight (J i : ℕ) : ℝ :=
  (-1 : ℝ) ^ (i + 1) * (8 * (J : ℝ) ^ 2 / (i : ℝ) ^ 2) *
    ((J ! : ℝ) ^ 2 / (((J - i)! : ℝ) * ((J + i)! : ℝ)))

/-- A holomorphic function on `ball 0 (1/2)` that is real-valued on `(-1/2, 1/2)` and bounded in
norm by `c`. -/
structure OnDisk (c : ℝ) (ψ : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ ψ (ball 0 (1 / 2))
  real : ∀ x : ℝ, |x| < 1 / 2 → (ψ x).im = 0
  bound : ∀ ξ ∈ ball (0 : ℂ) (1 / 2), ‖ψ ξ‖ ≤ c

/-- The real function `g` agrees on `[0, 1/2)` with a function `ψ` satisfying `OnDisk c ψ` whose
derivative at `0` equals `D`. -/
structure Extends (c : ℝ) (ψ : ℂ → ℂ) (g : ℝ → ℝ) (D : ℝ) : Prop extends OnDisk c ψ where
  eq : ∀ x : ℝ, 0 ≤ x → x < 1 / 2 → ψ x = g x
  deriv_eq : deriv ψ 0 = D

@[simp]
theorem node_zero (J : ℕ) : node J 0 = 0 := by
  simp [node]

theorem node_strictMono {J : ℕ} (hJ : 1 ≤ J) : StrictMono (node J) := by
  intro i j hij
  unfold node
  have hsq : (i : ℝ) ^ 2 < (j : ℝ) ^ 2 :=
    pow_lt_pow_left₀ (Nat.cast_lt.mpr hij) (Nat.cast_nonneg i) two_ne_zero
  exact div_lt_div_of_pos_right hsq (by positivity)

theorem node_mem {J i : ℕ} (hJ : 1 ≤ J) (hi : i ≤ J) : node J i ∈ Set.Icc (0 : ℝ) (1 / 4) := by
  have hmono := (node_strictMono hJ).monotone
  refine ⟨(node_zero J).ge.trans (hmono i.zero_le), (hmono hi).trans_eq ?_⟩
  unfold node
  have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

theorem sqrt_node (J i : ℕ) : Real.sqrt (node J i) = (i : ℝ) / (2 * (J : ℝ)) := by
  have hsq : node J i = ((i : ℝ) / (2 * (J : ℝ))) ^ 2 := by
    unfold node
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- The `ℓ¹` norm of the differentiation weights satisfies `∑_{i=1}^J |ν_i| ≤ 14 J²`. -/
theorem sum_abs_weight_le (J : ℕ) : ∑ i ∈ Icc 1 J, |weight J i| ≤ 14 * (J : ℝ) ^ 2 := by
  have hterm : ∀ i ∈ Icc 1 J, |weight J i| ≤ 8 * (J : ℝ) ^ 2 * (1 / (i : ℝ) ^ 2) := by
    intro i hi
    rw [weight, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), mul_one_div]
    refine mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ ?_ (by positivity))
    rw [sq]
    exact_mod_cast Nat.factorial_sq_le_sub_mul_add (mem_Icc.mp hi).2
  have hinv : ∑ i ∈ Icc 1 J, 1 / (i : ℝ) ^ 2 ≤ 7 / 4 := by
    have hsub : Icc 1 J ⊆ insert 1 (insert 2 (Ioc 2 (max 2 J))) := by
      intro i hi
      rcases mem_Icc.mp hi with ⟨h1, hJ⟩
      simp only [mem_insert, mem_Ioc]
      omega
    have htail : ∑ i ∈ Ioc 2 (max 2 J), ((i : ℝ) ^ 2)⁻¹ ≤ (2 : ℝ)⁻¹ :=
      (sum_Ioc_inv_sq_le_sub (by decide) (le_max_left 2 J)).trans (by
        have : (0 : ℝ) ≤ ((max 2 J : ℕ) : ℝ)⁻¹ := by positivity
        linarith)
    calc ∑ i ∈ Icc 1 J, 1 / (i : ℝ) ^ 2
        = ∑ i ∈ Icc 1 J, ((i : ℝ) ^ 2)⁻¹ := by simp only [one_div]
      _ ≤ ∑ i ∈ insert 1 (insert 2 (Ioc 2 (max 2 J))), ((i : ℝ) ^ 2)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 + 1 / 4 + ∑ i ∈ Ioc 2 (max 2 J), ((i : ℝ) ^ 2)⁻¹ := by
          rw [sum_insert (by simp), sum_insert (by simp)]
          norm_num
          ring
      _ ≤ 7 / 4 := by linarith
  calc ∑ i ∈ Icc 1 J, |weight J i|
      ≤ ∑ i ∈ Icc 1 J, 8 * (J : ℝ) ^ 2 * (1 / (i : ℝ) ^ 2) := sum_le_sum hterm
    _ = 8 * (J : ℝ) ^ 2 * ∑ i ∈ Icc 1 J, 1 / (i : ℝ) ^ 2 := by rw [← mul_sum]
    _ ≤ 8 * (J : ℝ) ^ 2 * (7 / 4) := by gcongr
    _ = 14 * (J : ℝ) ^ 2 := by ring

/-! ### Lagrange interpolation derivative identity and Stirling bound -/

private noncomputable abbrev nodePoly (J : ℕ) : ℝ[X] :=
  Lagrange.nodal (range (J + 1)) (node J)

private noncomputable abbrev interpolant (J : ℕ) (g : ℝ → ℝ) : ℝ[X] :=
  Lagrange.interpolate (range (J + 1)) (node J) (fun i => g (node J i))

private theorem prod_sq_sub_sq {i : ℕ} (hi : 1 ≤ i) (d : ℕ) :
    ∏ j ∈ (range (i + d + 1)).erase i, ((i : ℝ) ^ 2 - (j : ℝ) ^ 2) =
      1 / 2 * (-1 : ℝ) ^ d * ((d ! : ℝ) * ((i + d + i)! : ℝ)) := by
  induction d with
  | zero =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hdiff : ∏ j ∈ range (t + 1), (((t + 1 : ℕ) : ℝ) - (j : ℝ)) = ((t + 1)! : ℝ) := by
      rw [prod_range_natCast_sub, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
    have hsum : (t ! : ℝ) * ∏ j ∈ range (t + 1), (((t + 1 : ℕ) : ℝ) + (j : ℝ)) =
        ((t + (t + 1))! : ℝ) := by
      rw [← Nat.factorial_mul_ascFactorial, Nat.ascFactorial_eq_prod_range]
      push_cast
      rfl
    rw [add_zero, range_add_one, erase_insert notMem_range_self,
      show t + 1 + (t + 1) = (t + (t + 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, ← hsum]
    have hfac : ∏ j ∈ range (t + 1), (((t + 1 : ℕ) : ℝ) ^ 2 - (j : ℝ) ^ 2) =
        ((t + 1)! : ℝ) * ∏ j ∈ range (t + 1), (((t + 1 : ℕ) : ℝ) + (j : ℝ)) := by
      simp only [sq_sub_sq, prod_mul_distrib, hdiff, mul_comm]
    rw [hfac, Nat.factorial_succ t]
    push_cast
    ring
  | succ d ih =>
    rw [← add_assoc, range_add_one, erase_insert_of_ne (by omega), prod_insert (by simp), ih,
      show i + d + 1 + i = (i + d + i) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring

private theorem derivative_nodePoly_zero (J : ℕ) :
    (derivative (nodePoly J)).eval 0 = (-1 : ℝ) ^ J * (J ! : ℝ) ^ 2 / (4 * (J : ℝ) ^ 2) ^ J := by
  have hshift : (range (J + 1)).erase 0 = (range J).map ⟨(· + 1), add_left_injective 1⟩ := by
    rw [range_add_one', erase_insert (by simp)]
  rw [← node_zero J, Lagrange.eval_nodal_derivative_eval_node_eq (by simp), hshift,
    Lagrange.eval_nodal, prod_map]
  simp [node, ← neg_div, prod_div_distrib, prod_neg, prod_pow, ← prod_range_add_one_eq_factorial]

private theorem derivative_nodePoly_node {J i : ℕ} (hi : 1 ≤ i) (h : i ≤ J) :
    (derivative (nodePoly J)).eval (node J i) =
      1 / 2 * (-1 : ℝ) ^ (J - i) * (((J - i)! : ℝ) * ((J + i)! : ℝ)) /
        (4 * (J : ℝ) ^ 2) ^ J := by
  have hmem : i ∈ range (J + 1) := mem_range_succ_iff.mpr h
  have hprod := prod_sq_sub_sq hi (J - i)
  rw [Nat.add_sub_cancel' h] at hprod
  rw [← hprod, Lagrange.eval_nodal_derivative_eval_node_eq hmem, Lagrange.eval_nodal]
  simp only [node, ← sub_div, prod_div_distrib, prod_const, card_erase_of_mem hmem, card_range,
    Nat.add_sub_cancel]

private theorem derivative_basis_zero {J i : ℕ} (hi : 1 ≤ i) (h : i ≤ J) :
    (derivative (Lagrange.basis (range (J + 1)) (node J) i)).eval 0 = weight J i := by
  have hmem : i ∈ range (J + 1) := mem_range_succ_iff.mpr h
  have hpos : 0 < node J i := (node_zero J).ge.trans_lt (node_strictMono (hi.trans h) hi)
  have hroot : (Lagrange.nodal ((range (J + 1)).erase i) (node J)).eval 0 = 0 := by
    nth_rw 1 [← node_zero J]
    exact Lagrange.eval_nodal_at_node (mem_erase.mpr ⟨by omega, by simp⟩)
  have hquot : (derivative (Lagrange.nodal ((range (J + 1)).erase i) (node J))).eval 0 =
      -(derivative (nodePoly J)).eval 0 / node J i := by
    rw [nodePoly, Lagrange.nodal_eq_mul_nodal_erase hmem, eq_div_iff hpos.ne']
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, hroot, zero_sub, zero_add]
    ring
  have hsign : (-1 : ℝ) ^ J = (-1 : ℝ) ^ (J - i) * (-1 : ℝ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel h]
  rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hmem, ← Lagrange.nodal_erase_eq_nodal_div hmem,
    derivative_C_mul, eval_C_mul, hquot, Lagrange.nodalWeight_eq_eval_derivative_nodal hmem,
    derivative_nodePoly_node hi h, derivative_nodePoly_zero, weight, node, hsign]
  have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hine : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf1 : ((J - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((J + i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpowne : (-1 : ℝ) ^ (J - i) ≠ 0 := by positivity
  field_simp
  ring

/-- The derivative at `0` of the Lagrange interpolant on `δ_0, ..., δ_J` equals
`∑_{i=1}^J ν_i (g(δ_i) - g(0))`. -/
theorem derivative_interpolant_zero {J : ℕ} (hJ : 1 ≤ J) (g : ℝ → ℝ) :
    (derivative (Lagrange.interpolate (range (J + 1)) (node J) (fun i => g (node J i)))).eval 0 =
      ∑ i ∈ Icc 1 J, weight J i * (g (node J i) - g 0) := by
  have hind : range (J + 1) = insert 0 (Icc 1 J) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hexpand : ∀ h : ℝ → ℝ, (derivative (interpolant J h)).eval 0 =
      h 0 * (derivative (Lagrange.basis (range (J + 1)) (node J) 0)).eval 0 +
        ∑ i ∈ Icc 1 J, h (node J i) * weight J i := by
    intro h
    simp only [interpolant, Lagrange.interpolate_apply, derivative_sum, eval_finsetSum,
      derivative_C_mul, eval_C_mul]
    rw [sum_congr hind (fun _ _ => rfl), sum_insert (by simp), node_zero]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    rw [derivative_basis_zero (mem_Icc.mp hi).1 (mem_Icc.mp hi).2]
  have hconst := hexpand 1
  have h1 : interpolant J 1 = 1 :=
    Lagrange.interpolate_one (node_strictMono hJ).injective.injOn nonempty_range_add_one
  rw [h1, derivative_one, eval_zero] at hconst
  simp only [Pi.one_apply, one_mul] at hconst
  rw [hexpand, eq_neg_of_add_eq_zero_left hconst.symm, mul_neg, mul_sum, neg_add_eq_sub,
    ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

/-- Stirling upper bound on the derivative at `0` of the nodal polynomial
`w(ξ) = ∏_{i=0}^J (ξ - δ_i)`: `|w'(0)| ≤ e² J e^(-2 J) / 4^J`. -/
private theorem abs_derivative_nodal_zero_le {J : ℕ} (hJ : 1 ≤ J) :
    |(derivative (Lagrange.nodal (range (J + 1)) (node J))).eval 0| ≤
      Real.exp 2 * (J : ℝ) * Real.exp (-2 * (J : ℝ)) / 4 ^ J := by
  have hJne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp_sq : Real.exp 1 ^ 2 = Real.exp 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hexp_pow : (Real.exp 1 ^ J) ^ 2 = Real.exp (2 * (J : ℝ)) := by
    rw [← pow_mul, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  calc |(derivative (nodePoly J)).eval 0|
      = (J ! : ℝ) ^ 2 / (4 * (J : ℝ) ^ 2) ^ J := by
        rw [derivative_nodePoly_zero, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul, abs_of_nonneg (by positivity)]
    _ ≤ (Real.exp 1 * Real.sqrt J * ((J : ℝ) / Real.exp 1) ^ J) ^ 2 / (4 * (J : ℝ) ^ 2) ^ J := by
        gcongr
        exact Cslib.ForMathlib.Stirling.factorial_le_stirling hJ
    _ = Real.exp 2 * (J : ℝ) * Real.exp (-2 * (J : ℝ)) / 4 ^ J := by
        rw [mul_pow, mul_pow, hexp_sq, Real.sq_sqrt (Nat.cast_nonneg J), div_pow, div_pow,
          hexp_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 J,
          show (-2 : ℝ) * (J : ℝ) = -(2 * (J : ℝ)) by ring, Real.exp_neg]
        field_simp

/-! ### Interpolation error, Cauchy estimate, and Lemma 6.1 -/

namespace OnDisk

variable {c : ℝ} {ψ : ℂ → ℂ}

theorem differentiableAt_zero (h : OnDisk c ψ) : DifferentiableAt ℂ ψ 0 :=
  h.holo.differentiableAt (ball_mem_nhds 0 one_half_pos)

private theorem coe_re (h : OnDisk c ψ) {x : ℝ} (hx : |x| < 1 / 2) : ψ x = ((ψ x).re : ℂ) :=
  Complex.ext rfl (h.real x hx)

private theorem hasDerivAt_re (h : OnDisk c ψ) :
    HasDerivAt (fun x : ℝ => (ψ x).re) (deriv ψ 0).re 0 :=
  h.differentiableAt_zero.hasDerivAt.real_of_complex

theorem deriv_zero_eq_re (h : OnDisk c ψ) : deriv ψ 0 = ((deriv ψ 0).re : ℂ) := by
  refine (HasDerivAt.comp_ofReal (z := 0) h.differentiableAt_zero.hasDerivAt).unique
    (h.hasDerivAt_re.ofReal_comp.congr_of_eventuallyEq ?_)
  filter_upwards [ball_mem_nhds (0 : ℝ) one_half_pos] with x hx
  exact h.coe_re (by simpa using hx)

private theorem abs_iteratedDeriv_re_le_disk (h : OnDisk c ψ) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) (1 / 4)) (j : ℕ) :
    |iteratedDeriv j (fun x : ℝ => (ψ x).re) ξ| ≤ (j ! : ℝ) * (4 ^ j * c) := by
  have hlim : Tendsto (fun r : ℝ => (j ! : ℝ) * c / r ^ j) (𝓝[<] (1 / 4))
      (𝓝 ((j ! : ℝ) * c / (1 / 4) ^ j)) :=
    (ContinuousAt.tendsto (by fun_prop (disch := positivity))).mono_left nhdsWithin_le_nhds
  refine (ge_of_tendsto hlim ?_).trans_eq ?_
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 / 4 by norm_num)] with r hr
    have hsub : closedBall (ξ : ℂ) r ⊆ ball 0 (1 / 2) := by
      refine closedBall_subset_ball' ?_
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hξ.1]
      linarith [hξ.2, hr.2]
    exact Complex.abs_iteratedDeriv_re_le hr.1 (h.holo.diffContOnCl_ball hsub)
      (fun z hz => h.bound z (hsub (sphere_subset_closedBall hz))) j
  · simp only [one_div, inv_pow, div_inv_eq_mul]
    ring

end OnDisk

/-- Numerical differentiation on a disk (Section 6.1, Lemma 6.1): for any `J ≥ 1` and any
holomorphic `ψ` on `ball 0 (1/2)` that is real-valued on `(-1/2, 1/2)` with `‖ψ‖ ≤ c`, the
weighted difference sum approximates `deriv ψ 0` up to `4 e² J e^(-2 J) c`. -/
theorem norm_deriv_sub_sum_weight_le {J : ℕ} (hJ : 1 ≤ J) {c : ℝ} {ψ : ℂ → ℂ}
    (hψ : OnDisk c ψ) :
    ‖deriv ψ 0 - ∑ i ∈ Icc 1 J, (weight J i : ℂ) * (ψ (node J i) - ψ 0)‖ ≤
      4 * Real.exp 2 * (J : ℝ) * Real.exp (-2 * (J : ℝ)) * c := by
  have hc : 0 ≤ c := (norm_nonneg (ψ 0)).trans (hψ.bound 0 (mem_ball_self one_half_pos))
  let g : ℝ → ℝ := fun x => (ψ x).re
  have hinside : ∀ {x : ℝ}, x ∈ Set.Icc (0 : ℝ) (1 / 4) → |x| < 1 / 2 := fun hx => by
    rw [abs_of_nonneg hx.1]
    linarith [hx.2]
  have hcd : ContDiffOn ℝ ((range (J + 1)).card : ℕ) g (Set.Icc 0 (1 / 4)) := by
    have han : AnalyticOnNhd ℝ g (Set.Icc 0 (1 / 4)) := fun x hx =>
      ((hψ.holo.analyticOnNhd isOpen_ball x (by simpa using hinside hx)).contDiffAt (n := ⊤)
        ).real_of_complex.analyticAt
    exact (han.contDiffOn (uniqueDiffOn_Icc (by norm_num))).of_le le_top
  have hinj : Set.InjOn (node J) (range (J + 1) : Finset ℕ) := (node_strictMono hJ).injective.injOn
  set P : ℝ[X] := interpolant J g
  set w : ℝ[X] := nodePoly J
  have hP0 : P.eval 0 = g 0 := by
    simpa only [node_zero] using Lagrange.eval_interpolate_at_node (fun i => g (node J i)) hinj
      (mem_range.mpr (by omega : 0 < J + 1))
  have hw0 : w.eval 0 = 0 := by
    simpa only [node_zero] using
      Lagrange.eval_nodal_at_node (v := node J) (mem_range.mpr (by omega : 0 < J + 1))
  have hlim_l : Tendsto (fun x : ℝ => |x⁻¹ * (g x - P.eval x)|) (𝓝[>] 0)
      (𝓝 |(deriv ψ 0).re - P.derivative.eval 0|) := by
    simpa only [Pi.sub_apply, smul_eq_mul, hP0, sub_self, sub_zero, zero_add, g] using
      (hψ.hasDerivAt_re.sub (P.hasDerivAt 0)).tendsto_slope_zero_right.abs
  have hlim_r : Tendsto (fun x : ℝ => 4 ^ (J + 1) * c * |x⁻¹ * w.eval x|) (𝓝[>] 0)
      (𝓝 (4 ^ (J + 1) * c * |w.derivative.eval 0|)) := by
    simpa only [smul_eq_mul, hw0, sub_zero, zero_add] using
      ((w.hasDerivAt 0).tendsto_slope_zero_right.abs.const_mul (4 ^ (J + 1) * c))
  have hderiv_le : |(deriv ψ 0).re - P.derivative.eval 0| ≤
      4 ^ (J + 1) * c * |w.derivative.eval 0| := by
    refine le_of_tendsto_of_tendsto hlim_l hlim_r ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with x hx
    obtain ⟨ξ, hξ, hrem⟩ := exists_sub_interpolate_eq_iteratedDeriv hcd hinj
      (fun i hi => node_mem hJ (mem_range_succ_iff.mp hi)) (Set.Ioo_subset_Icc_self hx)
    rw [card_range, ← Lagrange.eval_nodal] at hrem
    change g x - P.eval x = iteratedDeriv (J + 1) g ξ / ((J + 1)! : ℝ) * w.eval x at hrem
    have hdiv : |iteratedDeriv (J + 1) g ξ / ((J + 1)! : ℝ)| ≤ 4 ^ (J + 1) * c := by
      rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity)]
      linarith [hψ.abs_iteratedDeriv_re_le_disk hξ (J + 1)]
    rw [abs_mul, abs_mul, hrem, abs_mul, abs_of_pos (inv_pos.mpr hx.1)]
    have hmul := mul_le_mul_of_nonneg_right hdiv (abs_nonneg (w.eval x))
    nlinarith [inv_pos.mpr hx.1, abs_nonneg (w.eval x)]
  have hsum : ∑ i ∈ Icc 1 J, (weight J i : ℂ) * (ψ (node J i) - ψ 0) =
      ((P.derivative.eval 0 : ℝ) : ℂ) := by
    rw [derivative_interpolant_zero hJ]
    push_cast
    have h0re : ψ 0 = (g 0 : ℂ) := by simpa [g] using hψ.coe_re (x := 0) (by norm_num)
    refine sum_congr rfl fun i hi => ?_
    rw [hψ.coe_re (hinside (node_mem hJ (mem_Icc.mp hi).2)), h0re]
  calc ‖deriv ψ 0 - ∑ i ∈ Icc 1 J, (weight J i : ℂ) * (ψ (node J i) - ψ 0)‖
      = |(deriv ψ 0).re - P.derivative.eval 0| := by
        rw [hsum, hψ.deriv_zero_eq_re, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, Complex.ofReal_re]
    _ ≤ 4 ^ (J + 1) * c * (Real.exp 2 * (J : ℝ) * Real.exp (-2 * (J : ℝ)) / 4 ^ J) :=
        hderiv_le.trans
          (mul_le_mul_of_nonneg_left (abs_derivative_nodal_zero_le hJ) (by positivity))
    _ = 4 * Real.exp 2 * (J : ℝ) * Real.exp (-2 * (J : ℝ)) * c := by
        rw [pow_succ]
        field_simp

/-- If `‖ψ(δ_i) - ψ(0)‖ ≤ b` for all `1 ≤ i ≤ J`, then
`‖deriv ψ 0‖ ≤ 14 J² b + 4 e² J e^(-2 J) c`. -/
theorem OnDisk.norm_deriv_le {J : ℕ} (hJ : 1 ≤ J) {c b : ℝ} {ψ : ℂ → ℂ} (h : OnDisk c ψ)
    (hval : ∀ i ∈ Icc 1 J, ‖ψ (node J i) - ψ 0‖ ≤ b) :
    ‖deriv ψ 0‖ ≤
      14 * (J : ℝ) ^ 2 * b + 4 * Real.exp 2 * (J : ℝ) * Real.exp (-2 * (J : ℝ)) * c := by
  have hb : 0 ≤ b := (norm_nonneg _).trans (hval 1 (mem_Icc.mpr ⟨le_rfl, hJ⟩))
  have hterm : ∀ i ∈ Icc 1 J, ‖(weight J i : ℂ) * (ψ (node J i) - ψ 0)‖ ≤ |weight J i| * b := by
    intro i hi
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hval i hi) (abs_nonneg _)
  calc ‖deriv ψ 0‖
      ≤ ‖deriv ψ 0 - ∑ i ∈ Icc 1 J, (weight J i : ℂ) * (ψ (node J i) - ψ 0)‖ +
          ‖∑ i ∈ Icc 1 J, (weight J i : ℂ) * (ψ (node J i) - ψ 0)‖ := norm_le_norm_sub_add _ _
    _ ≤ 4 * Real.exp 2 * (J : ℝ) * Real.exp (-2 * (J : ℝ)) * c +
          ∑ i ∈ Icc 1 J, |weight J i| * b :=
        add_le_add (norm_deriv_sub_sum_weight_le hJ h) (norm_sum_le_of_le _ hterm)
    _ ≤ 14 * (J : ℝ) ^ 2 * b + 4 * Real.exp 2 * (J : ℝ) * Real.exp (-2 * (J : ℝ)) * c := by
        rw [← sum_mul]
        linarith [mul_le_mul_of_nonneg_right (sum_abs_weight_le J) hb]

/-- Pointwise-value bound at the `J + 1` nodes (Section 6.1, before Lemma 6.1): if `‖ψ(δ_i)‖ ≤ ε'`
for all `0 ≤ i ≤ J`, then `‖deriv ψ 0‖ ≤ 28 J² ε' + 4 e² J e^(-2 J) c`. -/
theorem OnDisk.norm_deriv_le_of_values {J : ℕ} (hJ : 1 ≤ J) {c ε' : ℝ} {ψ : ℂ → ℂ} (h : OnDisk c ψ)
    (hval : ∀ i ≤ J, ‖ψ (node J i)‖ ≤ ε') :
    ‖deriv ψ 0‖ ≤
      28 * (J : ℝ) ^ 2 * ε' + 4 * Real.exp 2 * (J : ℝ) * Real.exp (-2 * (J : ℝ)) * c := by
  have h0 : ‖ψ 0‖ ≤ ε' := by
    simpa only [node_zero, Complex.ofReal_zero] using hval 0 J.zero_le
  refine (h.norm_deriv_le hJ fun i hi =>
    norm_sub_le_of_le (hval i (mem_Icc.mp hi).2) h0).trans_eq ?_
  ring

/-! ### Even-part square-root lifting -/

theorem Extends.sub {c c' D D' : ℝ} {ψ ψ' : ℂ → ℂ} {g g' : ℝ → ℝ}
    (h : Extends c ψ g D) (h' : Extends c' ψ' g' D') :
    Extends (c + c') (ψ - ψ') (g - g') (D - D') where
  holo := h.holo.sub h'.holo
  real x hx := by simp [h.real x hx, h'.real x hx]
  bound ξ hξ := norm_sub_le_of_le (h.bound ξ hξ) (h'.bound ξ hξ)
  eq x h0 h1 := by simp [h.eq x h0 h1, h'.eq x h0 h1]
  deriv_eq := by
    simp [deriv_sub h.differentiableAt_zero h'.differentiableAt_zero, h.deriv_eq, h'.deriv_eq]

/-- Node-difference bound for a real function admitting an `Extends` witness. -/
theorem Extends.abs_deriv_le {J : ℕ} (hJ : 1 ≤ J) {c b D : ℝ} {ψ : ℂ → ℂ} {g : ℝ → ℝ}
    (h : Extends c ψ g D) (hval : ∀ i ∈ Icc 1 J, |g (node J i) - g 0| ≤ b) :
    |D| ≤ 14 * (J : ℝ) ^ 2 * b + 4 * Real.exp 2 * (J : ℝ) * Real.exp (-2 * (J : ℝ)) * c := by
  have hdiff : ∀ i ∈ Icc 1 J, ‖ψ (node J i) - ψ 0‖ ≤ b := by
    intro i hi
    obtain ⟨h0, hle⟩ := node_mem hJ (mem_Icc.mp hi).2
    rw [h.eq _ h0 (by linarith), show ψ 0 = (g 0 : ℂ) from h.eq 0 le_rfl one_half_pos,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hval i hi
  calc |D| = ‖deriv ψ 0‖ := by rw [h.deriv_eq, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := h.toOnDisk.norm_deriv_le hJ hdiff

private theorem exists_comp_sq {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G {η | ‖η‖ ^ 2 < 1 / 2})
    (heven : ∀ η, G (-η) = G η) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 (1 / 2)) ∧ ∀ η, ψ (η ^ 2) = G η := by
  have hroot_sq : ∀ ξ : ℂ, ξ.sqrt ^ 2 = ξ := fun ξ => Complex.cpow_ofNat_inv_pow ξ 2
  have hnorm_root : ∀ ξ : ℂ, ‖ξ.sqrt‖ ^ 2 = ‖ξ‖ := fun ξ => by rw [← norm_pow, hroot_sq]
  have hof_sq : ∀ η : ℂ, G (η ^ 2).sqrt = G η := fun η => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hroot_sq (η ^ 2)) with heq | heq <;> simp [heq, heven]
  have hholo : ∀ η : ℂ, ‖η‖ ^ 2 < 1 / 2 → DifferentiableAt ℂ G η := fun η hη =>
    hG.differentiableAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hη)
  have hbranch : (fun ξ : ℂ => G ξ.sqrt) = fun ξ => G (Complex.I * (-ξ).sqrt) :=
    funext fun ξ => by
      rw [← hof_sq (Complex.I * (-ξ).sqrt), mul_pow, hroot_sq, Complex.I_sq, neg_mul, one_mul,
        neg_neg]
  have hoff : ∀ ξ : ℂ, ‖ξ‖ < 1 / 2 → ξ ≠ 0 → DifferentiableAt ℂ (fun z => G z.sqrt) ξ := by
    intro ξ hξ hne
    rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hne with hslit | hslit
    · exact (hholo _ (by rwa [hnorm_root])).comp ξ (Complex.differentiableAt_sqrt hslit)
    · rw [hbranch]
      refine (hholo _ ?_).comp ξ
        (((Complex.differentiableAt_sqrt hslit).comp ξ differentiableAt_id.neg).const_mul Complex.I)
      rwa [norm_mul, Complex.norm_I, one_mul, hnorm_root, norm_neg]
  have h0small : ‖(0 : ℂ).sqrt‖ ^ 2 < 1 / 2 := by
    rw [hnorm_root]
    norm_num
  have hat0 : ContinuousAt (fun ξ : ℂ => G ξ.sqrt) 0 :=
    (hholo (0 : ℂ).sqrt h0small).continuousAt.comp (Complex.continuousAt_sqrt (by simp))
  refine ⟨fun ξ => G ξ.sqrt, ?_, hof_sq⟩
  rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds 0 one_half_pos)]
  exact ⟨fun ξ hξ => (hoff ξ (mem_ball_zero_iff.mp hξ.1) hξ.2).differentiableWithinAt, hat0⟩

/-- Even-part holomorphic lifting: for any `a` holomorphic on `{η : ℂ | ‖η‖² < 1/2}`, the function
`ψ(ξ) = (a(√ξ) + a(-√ξ)) / 2` is holomorphic on `ball 0 (1/2)` and satisfies
`deriv ψ 0 = (1/2) * iteratedDeriv 2 a 0`. -/
theorem exists_evenPart {a : ℂ → ℂ} (ha : DifferentiableOn ℂ a {η | ‖η‖ ^ 2 < 1 / 2}) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 (1 / 2)) ∧
      (∀ η, ψ (η ^ 2) = 1 / 2 * (a η + a (-η))) ∧
      deriv ψ 0 = 1 / 2 * iteratedDeriv 2 a 0 := by
  have hmir : DifferentiableOn ℂ (fun η => a (-η)) {η | ‖η‖ ^ 2 < 1 / 2} :=
    ha.comp (by fun_prop) fun η hη => by simpa using hη
  obtain ⟨ψ, hψ, hof_sq⟩ := exists_comp_sq (G := fun η => 1 / 2 * (a η + a (-η)))
    ((ha.add hmir).const_mul _) fun η => by rw [neg_neg, add_comm]
  refine ⟨ψ, hψ, hof_sq, ?_⟩
  have hdisk : {η : ℂ | ‖η‖ ^ 2 < 1 / 2} ∈ 𝓝 (0 : ℂ) :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by norm_num)
  have heven : iteratedDeriv 2 (fun η => ψ (η ^ 2)) 0 = iteratedDeriv 2 a 0 := by
    rw [funext hof_sq, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_add (ha.analyticAt hdisk).contDiffAt (hmir.analyticAt hdisk).contDiffAt,
      iteratedDeriv_comp_neg]
    norm_num
    ring
  have han : AnalyticAt ℂ ψ 0 := hψ.analyticAt (ball_mem_nhds 0 one_half_pos)
  have hsq : ContinuousAt (fun η : ℂ => η ^ 2) 0 := by fun_prop
  have hfirst : deriv (fun η => ψ (η ^ 2)) =ᶠ[𝓝 (0 : ℂ)] fun η => deriv ψ (η ^ 2) * (2 * η) := by
    have hev : ∀ᶠ η : ℂ in 𝓝 0, AnalyticAt ℂ ψ (η ^ 2) :=
      (hsq.tendsto.mono_right (by simp)).eventually han.eventually_analyticAt
    filter_upwards [hev] with η hη
    have hcomp := (HasDerivAt.comp (h := (· ^ 2)) η hη.differentiableAt.hasDerivAt
      (hasDerivAt_pow 2 η)).deriv
    simpa [Function.comp_def, mul_comm] using hcomp
  have houter : DifferentiableAt ℂ (fun η : ℂ => deriv ψ (η ^ 2)) 0 :=
    .comp (g := deriv ψ) 0 (by simpa using han.deriv.differentiableAt) (by fun_prop)
  have hlin : deriv (fun η : ℂ => 2 * η) 0 = 2 := by
    simp
  rw [← heven, iteratedDeriv_succ, iteratedDeriv_one, hfirst.deriv_eq,
    deriv_fun_mul houter (by fun_prop), hlin]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
  ring

/-- By Schwarz reflection and the identity principle, a holomorphic function on `ball 0 (1/2)` that
is real-valued on `[0, 1/2)` is real-valued on the entire real diameter `(-1/2, 1/2)`. -/
private theorem im_eq_zero_of_nonneg {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 (1 / 2)))
    (h : ∀ x : ℝ, 0 ≤ x → x < 1 / 2 → (ψ x).im = 0) {x : ℝ} (hx : |x| < 1 / 2) :
    (ψ x).im = 0 := by
  have hmir : DifferentiableOn ℂ (starRingEnd ℂ ∘ ψ ∘ starRingEnd ℂ) (ball 0 (1 / 2)) :=
    fun z hz =>
      (differentiableAt_conj_conj_iff.mpr
        (hψ.differentiableAt (isOpen_ball.mem_nhds (by simpa using hz)))).differentiableWithinAt
  have happ : Tendsto Complex.ofReal (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun t ht =>
      Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
  have hagree : ∀ᶠ t : ℝ in 𝓝[>] 0, (starRingEnd ℂ ∘ ψ ∘ starRingEnd ℂ) t = ψ t := by
    filter_upwards [Ioo_mem_nhdsGT one_half_pos] with t ht
    simpa [Complex.conj_eq_iff_im] using h t ht.1.le ht.2
  have hid := (hmir.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hψ.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self one_half_pos)
    (happ.frequently hagree.frequently)
  simpa [Complex.conj_eq_iff_im] using hid (x := (x : ℂ)) (by simpa using hx)

/-- The symmetrized radial profile `ξ ↦ (a(√ξ • u) + a(-√ξ • u)) / 2` along a direction `u`. -/
@[expose] noncomputable def evenPart {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a : V → ℝ) (u : V) (ξ : ℝ) : ℝ :=
  1 / 2 * (a (Real.sqrt ξ • u) + a (-Real.sqrt ξ • u))

/-- Lifting a holomorphic directional extension `U` on `{η : ℂ | ‖η‖² < 1/2}` to an `Extends`
witness for `evenPart a u` with derivative `(1/2) * ∂_u² a(0)`. -/
theorem exists_extends_evenPart {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a : V → ℝ} {u : V} {U : ℂ → ℂ} {c : ℝ}
    (hU : DifferentiableOn ℂ U {η | ‖η‖ ^ 2 < 1 / 2})
    (hreal : ∀ t : ℝ, t ^ 2 < 1 / 2 → U t = (a (t • u) : ℂ))
    (hbound : ∀ η : ℂ, ‖η‖ ^ 2 < 1 / 2 → ‖U η‖ ≤ c) :
    ∃ ψ, Extends c ψ (evenPart a u)
      (1 / 2 * iteratedDeriv 2 (fun t : ℝ => a (t • u)) 0) := by
  obtain ⟨ψ, hψ, hof_sq, hsecond⟩ := exists_evenPart hU
  have hres : ∀ x : ℝ, 0 ≤ x → x < 1 / 2 → ψ x = (evenPart a u x : ℂ) := by
    intro x hx hxlt
    have hsq : Real.sqrt x ^ 2 < 1 / 2 := (Real.sq_sqrt hx).symm ▸ hxlt
    have hnsq : (-Real.sqrt x) ^ 2 < 1 / 2 := by rwa [neg_sq]
    rw [← congrArg (fun y : ℝ => ψ y) (Real.sq_sqrt hx), Complex.ofReal_pow, hof_sq,
      ← Complex.ofReal_neg, hreal _ hsq, hreal _ hnsq, evenPart]
    push_cast
    rfl
  have hdisk : OnDisk c ψ := by
    refine ⟨hψ, fun x hx => im_eq_zero_of_nonneg hψ (fun y hy hylt => by
      rw [hres y hy hylt, Complex.ofReal_im]) hx, fun ξ hξ => ?_⟩
    have hroot : ξ.sqrt ^ 2 = ξ := Complex.cpow_ofNat_inv_pow ξ 2
    have hsmall : ‖ξ.sqrt‖ ^ 2 < 1 / 2 := by
      rwa [← norm_pow, hroot, ← mem_ball_zero_iff]
    rw [← hroot, hof_sq, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    have hadd := norm_add_le_of_le (hbound _ hsmall) (hbound (-ξ.sqrt) (by rwa [norm_neg]))
    linarith
  refine ⟨ψ, hdisk, hres, ?_⟩
  have hline := Complex.iteratedDeriv_re
    (isOpen_lt (by fun_prop) continuous_const) hU 2 (x := 0) (by norm_num)
  have hev : (fun t : ℝ => (U t).re) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ => a (t • u) := by
    filter_upwards [ball_mem_nhds (0 : ℝ) one_half_pos] with t ht
    have htsq : t ^ 2 < 1 / 2 := by
      have habs : |t| < 1 / 2 := by simpa [Real.dist_eq] using ht
      nlinarith [sq_abs t, abs_nonneg t]
    rw [hreal t htsq, Complex.ofReal_re]
  rw [hev.iteratedDeriv_eq 2, Complex.ofReal_zero] at hline
  rw [hdisk.deriv_zero_eq_re, hsecond]
  have hre : (1 / 2 * iteratedDeriv 2 U 0).re = 1 / 2 * (iteratedDeriv 2 U 0).re := by
    simp
  rw [hre, ← hline]

/-- Rescaling a strip extension on `{ξ | |ξ.im| < 1}` along a direction `v` by a factor `s` with
`s² ≤ 2` yields a holomorphic extension on `{η : ℂ | ‖η‖² < 1/2}` along `s • v`. -/
theorem exists_disk_of_strip {V : Type*} [AddCommGroup V] [Module ℝ V]
    {a : V → ℝ} {v : V} {W : ℂ → ℂ} {c s : ℝ} (hs : s ^ 2 ≤ 2)
    (hW : DifferentiableOn ℂ W {ξ | |ξ.im| < 1})
    (hreal : ∀ t : ℝ, W t = (a (t • v) : ℂ))
    (hbound : ∀ ξ : ℂ, |ξ.im| < 1 → ‖W ξ‖ ≤ c) :
    ∃ U : ℂ → ℂ, DifferentiableOn ℂ U {η | ‖η‖ ^ 2 < 1 / 2} ∧
      (∀ t : ℝ, U t = (a (t • (s • v)) : ℂ)) ∧
      (∀ η : ℂ, ‖η‖ ^ 2 < 1 / 2 → ‖U η‖ ≤ c) := by
  have hstrip : ∀ η : ℂ, ‖η‖ ^ 2 < 1 / 2 → |((s : ℂ) * η).im| < 1 := by
    intro η hη
    refine (Complex.abs_im_le_norm _).trans_lt ?_
    have hsq : ‖(s : ℂ) * η‖ ^ 2 < 1 := by
      calc ‖(s : ℂ) * η‖ ^ 2 = s ^ 2 * ‖η‖ ^ 2 := by
            rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        _ ≤ 2 * ‖η‖ ^ 2 := mul_le_mul_of_nonneg_right hs (sq_nonneg _)
        _ < 2 * (1 / 2) := by linarith
        _ = 1 := by norm_num
    nlinarith [norm_nonneg ((s : ℂ) * η)]
  refine ⟨fun η => W ((s : ℂ) * η),
    hW.comp (by fun_prop) fun η hη => hstrip η hη, fun t => ?_,
    fun η hη => hbound _ (hstrip η hη)⟩
  dsimp only
  rw [← Complex.ofReal_mul, hreal, mul_comm s t, mul_smul]

/-! ### Concrete witnesses -/

/-- At `J = 1`, the unique positive node is `δ_1 = 1/4` with weight `ν_1 = 4`. -/
private example : node 1 1 = 1 / 4 ∧ weight 1 1 = 4 := by
  norm_num [node, weight]

/-- At `J = 2`, the nodes are `1/16, 1/4` and the weights are `64/3, -4/3`, whose `ℓ¹` norm
`68/3` lies below `14 * 2² = 56`. -/
private example :
    node 2 1 = 1 / 16 ∧ node 2 2 = 1 / 4 ∧ weight 2 1 = 64 / 3 ∧ weight 2 2 = -4 / 3 := by
  norm_num [node, weight, Nat.factorial]

/-- Concrete instantiation of `norm_deriv_sub_sum_weight_le` (Lemma 6.1) on `ψ(z) = z`,
`c = 1/2`, `J = 1`. -/
private example :
    ‖deriv (fun z : ℂ => z) 0 -
      ∑ i ∈ Icc 1 1, (weight 1 i : ℂ) * ((node 1 i : ℂ) - 0)‖ ≤
      4 * Real.exp 2 * (1 : ℕ) * Real.exp (-2 * (1 : ℕ)) * (1 / 2) :=
  norm_deriv_sub_sum_weight_le (J := 1) le_rfl (c := 1 / 2)
    ⟨differentiableOn_id, fun x _ => Complex.ofReal_im x, fun ξ hξ => by
      simpa using (mem_ball_zero_iff.mp hξ).le⟩

/-- Concrete instantiation of `exists_extends_evenPart` on the quadratic function `a(x) = x ^ 2`
along `u = 1 : ℝ`, witnessing `Extends (1 / 2)` for `evenPart (· ^ 2) 1`. -/
private example :
    ∃ ψ, Extends (1 / 2) ψ (evenPart (fun x : ℝ => x ^ 2) (1 : ℝ))
      (1 / 2 * iteratedDeriv 2 (fun t : ℝ => (t • (1 : ℝ)) ^ 2) 0) :=
  exists_extends_evenPart (U := fun η : ℂ => η ^ 2)
    (differentiableOn_pow 2) (fun t _ => by simp)
    (fun η hη => (norm_pow η 2).le.trans hη.le)

end Complex.NumericalDiff
