/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fejér–Riesz Trigonometric Interpolation and Multivariate Riesz–Bernstein Inequality

This module formalizes M. Riesz's `2m`-node positive-weight interpolation formula for the
derivative of a trigonometric polynomial of degree at most `m`, the associated Fejér kernel
closed form, Bernstein's complex and real trigonometric derivative inequalities (cf.
[BorweinErdelyi1995], §5.1), and their multivariate `d`-variate and `𝔽₂`-independent
block-structured extensions under standard Lean axioms.

## Main definitions

* `Cslib.Analysis.fejerRieszNode`, `Cslib.Analysis.fejerRieszWeight`: the `2m` interpolation nodes
  `t_k = (2k + 1) π / (2m)` and positive weights `w_k = 1 / (4 m^2 sin^2(t_k / 2))`.
* `Cslib.Analysis.fejerKernel`: the order-`m` Fejér kernel
  `K_m(θ) = ∑_{|j| < m} (1 - |j| / m) exp(i j θ)`.
* `Cslib.Analysis.trigPoly`, `Cslib.Analysis.trigPolyDeriv`, `Cslib.Analysis.realTrigPoly`:
  degree-`m` complex and real trigonometric polynomials and their derivatives.
* `Cslib.Analysis.mvTrigPoly`, `Cslib.Analysis.mvMixedDeriv`: `d`-variate trigonometric
  polynomials of coordinatewise degree `deg : Fin d → ℕ` and their mixed partial derivatives.
* `Cslib.Analysis.JointlyF2Independent`: `𝔽₂`-linear independence of indicator vectors of `d`
  coordinate blocks in `Fin n`.
* `Cslib.Analysis.ambientTrigPoly`, `Cslib.Analysis.blockMixedDeriv`,
  `Cslib.Analysis.blockStructuredTrigPoly`: ambient `n`-variate trigonometric polynomials, mixed
  block-directional derivatives, and block-structured trigonometric polynomials.

## Main results

* `Cslib.Analysis.fejerKernel_closed_form`: `K_m(θ) = (1 / m) (sin(m θ / 2) / sin(θ / 2))^2` for
  `sin(θ / 2) ≠ 0`.
* `Cslib.Analysis.sum_fejerRieszWeight`: `∑_{k < 2m} w_k = 1`.
* `Cslib.Analysis.riesz_interpolation_zero`, `Cslib.Analysis.riesz_interpolation`: exact `2m`-node
  Riesz interpolation formula for `P'(0)` and `P'(θ)`.
* `Cslib.Analysis.bernstein_ineq_zero`, `Cslib.Analysis.bernstein_ineq`,
  `Cslib.Analysis.bernstein_ineq_real_zero`: Bernstein's trigonometric derivative inequality
  `‖P'(θ)‖ ≤ m M` whenever `∀ φ, ‖P(φ)‖ ≤ M`.
* `Cslib.Analysis.mv_riesz_interpolation`, `Cslib.Analysis.mv_riesz_bernstein_ineq`: `d`-variate
  Riesz interpolation and mixed partial derivative bound `‖∂_1 ⋯ ∂_d P(θ)‖ ≤ (∏_r deg r) M`.
* `Cslib.Analysis.block_riesz_interpolation`, `Cslib.Analysis.block_riesz_bernstein_ineq`,
  `Cslib.Analysis.block_structured_riesz_bernstein_of_jointlyF2Independent`: block-directional
  and jointly `𝔽₂`-independent block-structured multivariate Riesz–Bernstein inequalities.

## References

* [P. Borwein, T. Erdélyi, *Polynomials and Polynomial Inequalities*][BorweinErdelyi1995]
-/

public section

namespace Cslib.Analysis

/-! ### Section 1: Fejér–Riesz Interpolation Nodes and Weights -/

/-- The $k$-th Fejér–Riesz interpolation node $t_k = \frac{(2k+1)\pi}{2m}$ for
$k \in \mathrm{Fin}(2m)$. -/
@[expose] noncomputable def fejerRieszNode (m : ℕ) (k : Fin (2 * m)) : ℝ :=
  ((2 * (k : ℕ) + 1 : ℝ) * Real.pi) / (2 * (m : ℝ))

/-- The $k$-th normalized Fejér–Riesz interpolation weight
$w_k = \frac{1}{4m^2 \sin^2(t_k / 2)}$. -/
@[expose] noncomputable def fejerRieszWeight (m : ℕ) (k : Fin (2 * m)) : ℝ :=
  1 / (4 * (m : ℝ) ^ 2 * (Real.sin (fejerRieszNode m k / 2)) ^ 2)

/-- Each Fejér–Riesz node is strictly positive when $m > 0$. -/
lemma fejerRieszNode_pos {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    0 < fejerRieszNode m k := by
  unfold fejerRieszNode
  positivity

/-- Each Fejér–Riesz node lies strictly below $2\pi$ when $m > 0$. -/
lemma fejerRieszNode_lt_two_pi {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    fejerRieszNode m k < 2 * Real.pi := by
  unfold fejerRieszNode
  rw [div_lt_iff₀ (by positivity)]
  have : (k : ℝ) + 1 ≤ 2 * (m : ℝ) := by exact_mod_cast k.isLt
  nlinarith [Real.pi_pos]

/-- At every Fejér–Riesz node, $\sin(t_k / 2) > 0$. -/
lemma sin_half_fejerRieszNode_pos {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    0 < Real.sin (fejerRieszNode m k / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (half_pos (fejerRieszNode_pos hm k))
    (by linarith [fejerRieszNode_lt_two_pi hm k])

/-- Every Fejér–Riesz weight is strictly positive when $m > 0$. -/
lemma fejerRieszWeight_pos {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    0 < fejerRieszWeight m k := by
  unfold fejerRieszWeight
  have hs := sin_half_fejerRieszNode_pos hm k
  positivity

private lemma mul_fejerRieszNode {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    (m : ℝ) * fejerRieszNode m k = (k : ℕ) * Real.pi + Real.pi / 2 := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  unfold fejerRieszNode
  field_simp [hm0]

/-- At every Fejér–Riesz node, $\sin(m t_k) = (-1)^k$. -/
lemma sin_mul_fejerRieszNode {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    Real.sin ((m : ℝ) * fejerRieszNode m k) = (-1 : ℝ) ^ (k : ℕ) := by
  rw [mul_fejerRieszNode hm k, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

/-- At every Fejér–Riesz node, $\sin^2(m t_k / 2) = 1 / 2$. -/
lemma sin_sq_half_mul_fejerRieszNode {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    (Real.sin ((m : ℝ) * fejerRieszNode m k / 2)) ^ 2 = 1 / 2 := by
  have hcos : Real.cos (2 * ((m : ℝ) * fejerRieszNode m k / 2)) = 0 := by
    rw [mul_div_cancel₀ _ two_ne_zero, mul_fejerRieszNode hm k,
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  linarith only [hcos, Real.cos_two_mul ((m : ℝ) * fejerRieszNode m k / 2),
    Real.sin_sq_add_cos_sq ((m : ℝ) * fejerRieszNode m k / 2)]

/-! ### Section 2: Fejér Kernel and Discrete Orthogonality -/

/-- The Fejér kernel of order $m$:
$K_m(\theta) = \sum_{j = -(m-1)}^{m-1} \left(1 - \frac{|j|}{m}\right) e^{ij\theta}$. -/
@[expose] noncomputable def fejerKernel (m : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
    ((1 - (|j| : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ))

/-- Double-sum factorization of the Fejér kernel:
$m K_m(\theta)
    = \left(\sum_{r=0}^{m-1} e^{ir\theta}\right)\left(\sum_{s=0}^{m-1} e^{-is\theta}\right)$. -/
lemma fejerKernel_eq_mul_geom_sums {m : ℕ} (hm : 0 < m) (θ : ℝ) :
    (m : ℂ) * fejerKernel m θ =
      (∑ r ∈ Finset.range m, Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ))) *
      (∑ s ∈ Finset.range m, Complex.exp (-Complex.I * (s : ℂ) * (θ : ℂ))) := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  rw [fejerKernel, Finset.mul_sum, Finset.sum_mul_sum, ← Finset.sum_product',
    ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => (p.1 : ℤ) - p.2)
      (t := Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1)) fun p hp => by
        simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
        omega]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_Icc] at hj
  have hterm : ∀ p ∈ (Finset.range m ×ˢ Finset.range m).filter (fun p => (p.1 : ℤ) - p.2 = j),
      Complex.exp (Complex.I * (p.1 : ℂ) * θ) * Complex.exp (-Complex.I * (p.2 : ℂ) * θ) =
        Complex.exp (Complex.I * (j : ℂ) * θ) := fun p hp => by
    rw [← Complex.exp_add]
    congr 1
    have hjp : (p.1 : ℂ) - p.2 = j := by exact_mod_cast (Finset.mem_filter.mp hp).2
    linear_combination Complex.I * θ * hjp
  have hcard :
      ((Finset.range m ×ˢ Finset.range m).filter (fun p => (p.1 : ℤ) - p.2 = j)).card =
        m - j.natAbs := by
    rw [← Finset.card_range (m - j.natAbs)]
    symm
    refine Finset.card_bij (fun k _ => (k + j.toNat, k + (-j).toNat)) (fun k hk => ?_)
      (fun _ _ _ _ h => by have := (Prod.mk.inj h).1; omega) (fun p hp => ?_)
    · simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_product] at hk ⊢
      omega
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact ⟨min p.1 p.2, Finset.mem_range.mpr (by omega), Prod.ext (by omega) (by omega)⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, hcard, ← mul_assoc]
  congr 1
  have hreal : (m : ℝ) * (1 - |(j : ℝ)| / m) = ((m - j.natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : j.natAbs ≤ m), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    field_simp [hm0]
  exact_mod_cast hreal

/-- Closed-form trigonometric identity for the Fejér kernel:
$K_m(\theta) = \frac{1}{m}\left(\frac{\sin(m\theta/2)}{\sin(\theta/2)}\right)^2$ whenever
$\sin(\theta/2) \ne 0$. -/
theorem fejerKernel_closed_form {m : ℕ} (hm : 0 < m) {θ : ℝ}
    (hθ : Real.sin (θ / 2) ≠ 0) :
    fejerKernel m θ =
      (((Real.sin ((m : ℝ) * θ / 2) / Real.sin (θ / 2)) ^ 2 / (m : ℝ) : ℝ) : ℂ) := by
  have h_prod (x : ℝ) :
      (Complex.exp (Complex.I * x) - 1) * (Complex.exp (-Complex.I * x) - 1) =
        4 * (Real.sin (x / 2) : ℂ) ^ 2 := by
    have h1 : Complex.exp (Complex.I * x) * Complex.exp (-Complex.I * x) = 1 := by
      rw [← Complex.exp_add, show Complex.I * x + -Complex.I * x = 0 by ring, Complex.exp_zero]
    have hcos : Complex.exp (Complex.I * x) + Complex.exp (-Complex.I * x) = 2 * Complex.cos x := by
      rw [Complex.cos, show (x : ℂ) * Complex.I = Complex.I * x by ring,
        show -(x : ℂ) * Complex.I = -Complex.I * x by ring]
      ring
    have htrig : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
      have hc := Real.cos_two_mul (x / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at hc
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    have htrigC : (1 : ℂ) - Complex.cos x = 2 * (Real.sin (x / 2) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_cos]
      exact_mod_cast htrig
    linear_combination h1 - hcos + 2 * htrigC
  have hpow (a : ℂ) (n : ℕ) : Complex.exp (a * n * θ) = Complex.exp (a * θ) ^ n := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  have hgeom := fejerKernel_eq_mul_geom_sums hm θ
  simp_rw [hpow] at hgeom
  set z : ℂ := Complex.exp (Complex.I * θ)
  set w : ℂ := Complex.exp (-Complex.I * θ)
  have hmul : (m : ℂ) * fejerKernel m θ * ((z - 1) * (w - 1)) = (z ^ m - 1) * (w ^ m - 1) := by
    rw [hgeom, show (∑ r ∈ Finset.range m, z ^ r) * (∑ s ∈ Finset.range m, w ^ s) *
      ((z - 1) * (w - 1)) = ((∑ r ∈ Finset.range m, z ^ r) * (z - 1)) *
        ((∑ s ∈ Finset.range m, w ^ s) * (w - 1)) by ring, geom_sum_mul, geom_sum_mul]
  rw [← hpow Complex.I m, ← hpow (-Complex.I) m,
    show Complex.I * m * θ = Complex.I * (((m : ℝ) * θ : ℝ) : ℂ) by push_cast; ring,
    show -Complex.I * m * θ = -Complex.I * (((m : ℝ) * θ : ℝ) : ℂ) by push_cast; ring,
    h_prod θ, h_prod ((m : ℝ) * θ)] at hmul
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hs_ne : (Real.sin (θ / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  field_simp [hm_ne, hs_ne]
  linear_combination hmul / 4

/-- Evaluation of the Fejér kernel at a Fejér–Riesz node:
$K_m(t_k) = 2m w_k = \frac{1}{2m \sin^2(t_k / 2)}$. -/
lemma fejerKernel_at_fejerRieszNode {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    fejerKernel m (fejerRieszNode m k) =
      ((2 * (m : ℝ) * fejerRieszWeight m k : ℝ) : ℂ) := by
  rw [fejerKernel_closed_form hm (sin_half_fejerRieszNode_pos hm k).ne']
  congr 1
  rw [div_pow, sin_sq_half_mul_fejerRieszNode hm k, fejerRieszWeight]
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hs : Real.sin (fejerRieszNode m k / 2) ≠ 0 := (sin_half_fejerRieszNode_pos hm k).ne'
  field_simp [hm', hs]
  ring

/-- Discrete orthogonality at the Fejér–Riesz nodes: if $2m \nmid j$, then
$\sum_{k=0}^{2m-1} e^{ij t_k} = 0$. -/
lemma sum_exp_fejerRieszNode_of_not_dvd {m : ℕ} (hm : 0 < m) {j : ℤ}
    (hj : ¬ ((2 * (m : ℤ)) ∣ j)) :
    ∑ k : Fin (2 * m), Complex.exp (Complex.I * (j : ℂ) * (fejerRieszNode m k : ℂ)) = 0 := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set ζ : ℂ := Complex.exp (Complex.I * j * Real.pi / m)
  set c : ℂ := Complex.exp (Complex.I * j * Real.pi / (2 * m))
  have hterm (k : Fin (2 * m)) :
      Complex.exp (Complex.I * j * fejerRieszNode m k) = c * ζ ^ (k : ℕ) := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    unfold fejerRieszNode
    push_cast
    field_simp [hm_ne]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  have hζ_pow : ζ ^ (2 * m) = 1 := by
    rw [← Complex.exp_natCast_mul,
      show ((2 * m : ℕ) : ℂ) * (Complex.I * j * Real.pi / m) = j * (2 * Real.pi * Complex.I) by
        push_cast
        field_simp [hm_ne],
      Complex.exp_int_mul_two_pi_mul_I]
  have hζ_ne : ζ ≠ 1 := by
    change Complex.exp _ ≠ 1
    rw [ne_eq, Complex.exp_eq_one_iff]
    rintro ⟨n, hn⟩
    refine hj ⟨n, Int.cast_injective (α := ℂ) ?_⟩
    have hpiI : (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
    rw [div_eq_iff hm_ne] at hn
    push_cast
    apply mul_right_cancel₀ hpiI
    linear_combination hn
  have hsum : ∑ k ∈ Finset.range (2 * m), ζ ^ k = 0 :=
    (mul_eq_zero.mp ((geom_sum_mul ζ (2 * m)).trans (by rw [hζ_pow, sub_self]))).resolve_right
      (sub_ne_zero.mpr hζ_ne)
  rw [hsum, mul_zero]

/-- Discrete exponential sum at the Fejér–Riesz nodes for multiples of $2m$:
$\sum_{k=0}^{2m-1} e^{i (2mq) t_k} = 2m (-1)^q$. -/
lemma sum_exp_fejerRieszNode_of_mul {m : ℕ} (hm : 0 < m) (q : ℤ) :
    ∑ k : Fin (2 * m),
      Complex.exp (Complex.I * ((2 * (m : ℤ) * q : ℤ) : ℂ) * (fejerRieszNode m k : ℂ)) =
      (2 * (m : ℂ)) * (-1 : ℂ) ^ q := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hterm (k : Fin (2 * m)) :
      Complex.exp (Complex.I * ((2 * (m : ℤ) * q : ℤ) : ℂ) * fejerRieszNode m k) =
        (-1 : ℂ) ^ q := by
    rw [show Complex.I * ((2 * (m : ℤ) * q : ℤ) : ℂ) * fejerRieszNode m k =
        q * (Real.pi * Complex.I) + ((q * (k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      unfold fejerRieszNode
      push_cast
      field_simp [hmC]
      ring, Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat]

private lemma int_not_dvd_of_abs_lt {d x : ℤ} (hx0 : x ≠ 0) (habs : |x| < d) : ¬ d ∣ x :=
  fun hd => not_le_of_gt habs (Int.le_of_dvd (abs_pos.mpr hx0) ((dvd_abs ..).mpr hd))

/-- The Fejér–Riesz weights form a probability distribution on $\mathrm{Fin}(2m)$:
$\sum_{k=0}^{2m-1} w_k = 1$. -/
theorem sum_fejerRieszWeight {m : ℕ} (hm : 0 < m) :
    ∑ k : Fin (2 * m), fejerRieszWeight m k = 1 := by
  have hsum : ∑ k : Fin (2 * m), fejerKernel m (fejerRieszNode m k) = 2 * (m : ℂ) := by
    simp_rw [fejerKernel]
    rw [Finset.sum_comm, Finset.sum_eq_single (0 : ℤ)]
    · simp [Nat.cast_mul]
    · intro j hj hne
      rw [Finset.mem_Icc] at hj
      rw [← Finset.mul_sum, sum_exp_fejerRieszNode_of_not_dvd hm
        (int_not_dvd_of_abs_lt hne (abs_lt.mpr (by omega))), mul_zero]
    · simp only [Finset.mem_Icc]
      omega
  have hreal : 2 * (m : ℝ) * ∑ k : Fin (2 * m), fejerRieszWeight m k = 2 * (m : ℝ) :=
    Complex.ofReal_injective <| by
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      simp_rw [← Complex.ofReal_mul, ← fejerKernel_at_fejerRieszNode hm]
      simpa using hsum
  exact mul_left_cancel₀ (by positivity : (2 * (m : ℝ)) ≠ 0) (hreal.trans (mul_one _).symm)

/-- Equivalent trigonometric sum identity:
$\sum_{k=0}^{2m-1} \frac{1}{\sin^2(t_k / 2)} = 4m^2$. -/
lemma sum_inv_sin_sq_half_fejerRieszNode {m : ℕ} (hm : 0 < m) :
    ∑ k : Fin (2 * m), 1 / (Real.sin (fejerRieszNode m k / 2)) ^ 2 = 4 * (m : ℝ) ^ 2 := by
  calc ∑ k : Fin (2 * m), 1 / Real.sin (fejerRieszNode m k / 2) ^ 2
      = (4 * (m : ℝ) ^ 2) * ∑ k : Fin (2 * m), fejerRieszWeight m k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        have hs : Real.sin (fejerRieszNode m k / 2) ≠ 0 := (sin_half_fejerRieszNode_pos hm k).ne'
        unfold fejerRieszWeight
        field_simp [hm0, hs]
    _ = 4 * (m : ℝ) ^ 2 := by rw [sum_fejerRieszWeight hm, mul_one]

/-! ### Section 3: Univariate Riesz Interpolation Formula and Bernstein's Inequality -/

/-- A complex trigonometric polynomial of degree at most $m$:
$P(\theta) = \sum_{n=-m}^{m} c_n e^{in\theta}$. -/
@[expose] noncomputable def trigPoly (m : ℕ) (c : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
    c n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))

/-- Formal derivative of a complex trigonometric polynomial of degree at most $m$:
$P'(\theta) = \sum_{n=-m}^{m} i n c_n e^{in\theta}$. -/
@[expose] noncomputable def trigPolyDeriv (m : ℕ) (c : ℤ → ℂ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
    (Complex.I * (n : ℂ)) * c n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))

/-- `trigPoly m c` has derivative `trigPolyDeriv m c θ` at every `θ : ℝ`. -/
lemma hasDerivAt_trigPoly (m : ℕ) (c : ℤ → ℂ) (θ : ℝ) :
    HasDerivAt (trigPoly m c) (trigPolyDeriv m c θ) θ := by
  refine HasDerivAt.fun_sum fun n _ ↦ ?_
  convert (((hasDerivAt_id' θ).ofReal_comp.const_mul (Complex.I * n)).cexp).const_mul (c n) using 1
  simp only [Complex.ofReal_one]
  ring

/-- The derivative of `trigPoly m c` at `θ` equals `trigPolyDeriv m c θ`. -/
lemma deriv_trigPoly (m : ℕ) (c : ℤ → ℂ) (θ : ℝ) :
    deriv (trigPoly m c) θ = trigPolyDeriv m c θ :=
  (hasDerivAt_trigPoly m c θ).deriv

/-- Core Fourier-mode identity for the Riesz interpolation formula: for every integer $n$
with $|n| \le m$,
$m \sum_{k=0}^{2m-1} (-1)^k w_k e^{in t_k} = i n$. -/
lemma riesz_mode_identity {m : ℕ} (hm : 0 < m) {n : ℤ} (hn : |n| ≤ (m : ℤ)) :
    (m : ℂ) * ∑ k : Fin (2 * m),
      (((-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k : ℝ) : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * (fejerRieszNode m k : ℂ)) =
      Complex.I * (n : ℂ) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hnb : -(m : ℤ) ≤ n ∧ n ≤ m := abs_le.mp hn
  apply mul_left_cancel₀ (show (4 * Complex.I : ℂ) ≠ 0 by simp)
  rw [show 4 * Complex.I * (Complex.I * n) = -4 * n by
      linear_combination 4 * (n : ℂ) * Complex.I_sq, ← mul_assoc, Finset.mul_sum]
  trans ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
      ((1 - (|j| : ℝ) / m : ℝ) : ℂ) *
        ((∑ k : Fin (2 * m),
            Complex.exp (Complex.I * ((j + n + m : ℤ) : ℂ) * fejerRieszNode m k)) -
          ∑ k : Fin (2 * m),
            Complex.exp (Complex.I * ((j + n - m : ℤ) : ℂ) * fejerRieszNode m k))
  · trans ∑ k : Fin (2 * m), ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
        ((1 - (|j| : ℝ) / m : ℝ) : ℂ) *
          (Complex.exp (Complex.I * ((j + n + m : ℤ) : ℂ) * fejerRieszNode m k) -
            Complex.exp (Complex.I * ((j + n - m : ℤ) : ℂ) * fejerRieszNode m k))
    · refine Finset.sum_congr rfl fun k _ => ?_
      set t : ℝ := fejerRieszNode m k
      have hsin : 2 * Complex.I * (((-1 : ℝ) ^ (k : ℕ) : ℝ) : ℂ) =
          Complex.exp (Complex.I * m * t) - Complex.exp (-Complex.I * m * t) := by
        rw [← sin_mul_fejerRieszNode hm k, Complex.ofReal_sin, Complex.sin,
          show ((m * t : ℝ) : ℂ) * Complex.I = Complex.I * m * t by push_cast; ring,
          show -((m * t : ℝ) : ℂ) * Complex.I = -Complex.I * m * t by push_cast; ring]
        linear_combination (Complex.exp (-Complex.I * m * t) - Complex.exp (Complex.I * m * t)) *
          Complex.I_sq
      have hker : 2 * (m : ℂ) * (fejerRieszWeight m k : ℂ) = fejerKernel m t := by
        simpa [t] using (fejerKernel_at_fejerRieszNode hm k).symm
      rw [show 4 * Complex.I * m * ((((-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k : ℝ) : ℂ) *
          Complex.exp (Complex.I * n * t)) =
          (Complex.exp (Complex.I * m * t) - Complex.exp (-Complex.I * m * t)) *
            fejerKernel m t * Complex.exp (Complex.I * n * t) by
          rw [Complex.ofReal_mul, ← hker, ← hsin]
          ring, fejerKernel, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmul_exp (s : ℤ) :
          Complex.exp (Complex.I * s * t) * Complex.exp (Complex.I * j * t) *
            Complex.exp (Complex.I * n * t) =
          Complex.exp (Complex.I * ((j + n + s : ℤ) : ℂ) * t) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have h1 := hmul_exp m
      have h2 := hmul_exp (-m)
      rw [Int.cast_neg, Int.cast_natCast,
        show Complex.I * -(m : ℂ) * t = -Complex.I * m * t by ring, ← sub_eq_add_neg] at h2
      linear_combination ((1 - (|j| : ℝ) / m : ℝ) : ℂ) * (h1 - h2)
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  · have h_eval (j₀ q₁ q₂ : ℤ) (hj₀ : j₀ ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1))
        (h1 : j₀ + n + m = 2 * m * q₁) (h2 : j₀ + n - m = 2 * m * q₂) :
        ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
          ((1 - (|j| : ℝ) / m : ℝ) : ℂ) *
            ((∑ k : Fin (2 * m),
                Complex.exp (Complex.I * ((j + n + m : ℤ) : ℂ) * fejerRieszNode m k)) -
              ∑ k : Fin (2 * m),
                Complex.exp (Complex.I * ((j + n - m : ℤ) : ℂ) * fejerRieszNode m k)) =
          ((1 - (|j₀| : ℝ) / m : ℝ) : ℂ) * (2 * m * ((-1 : ℂ) ^ q₁ - (-1 : ℂ) ^ q₂)) := by
      rw [Finset.sum_eq_single j₀]
      · rw [h1, h2, sum_exp_fejerRieszNode_of_mul hm q₁, sum_exp_fejerRieszNode_of_mul hm q₂]
        ring
      · intro j hj hne
        rw [Finset.mem_Icc] at hj hj₀
        have hndvd (s q : ℤ) (hs : j₀ + n + s = 2 * m * q) : ¬ ((2 * (m : ℤ)) ∣ (j + n + s)) := by
          rintro ⟨q', hq'⟩
          exact int_not_dvd_of_abs_lt (d := 2 * (m : ℤ)) (sub_ne_zero.mpr hne)
            (abs_lt.mpr (by omega)) ⟨q' - q, by linarith⟩
        rw [sum_exp_fejerRieszNode_of_not_dvd hm (hndvd m q₁ h1),
          show j + n - m = j + n + (-m) by ring,
          sum_exp_fejerRieszNode_of_not_dvd hm (hndvd (-m) q₂ (by omega)), sub_self, mul_zero]
      · exact fun h => absurd hj₀ h
    rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
    · rw [h_eval (-n - m) 0 (-1) (Finset.mem_Icc.mpr (by omega)) (by omega) (by omega),
        ← Int.cast_abs, show |-n - (m : ℤ)| = n + m by rw [abs_of_nonpos (by omega)]; ring]
      push_cast
      norm_num
      field_simp [hm_ne]
      ring
    · refine (Finset.sum_eq_zero fun j hj => ?_).trans (by simp)
      rw [Finset.mem_Icc] at hj
      have h1 := int_not_dvd_of_abs_lt (d := 2 * (m : ℤ)) (x := j + 0 + m)
        (by omega) (abs_lt.mpr (by omega))
      have h2 := int_not_dvd_of_abs_lt (d := 2 * (m : ℤ)) (x := j + 0 - m)
        (by omega) (abs_lt.mpr (by omega))
      rw [sum_exp_fejerRieszNode_of_not_dvd hm h1, sum_exp_fejerRieszNode_of_not_dvd hm h2,
        sub_self, mul_zero]
    · rw [h_eval (m - n) 1 0 (Finset.mem_Icc.mpr (by omega)) (by omega) (by omega),
        ← Int.cast_abs, abs_of_nonneg (by omega : (0 : ℤ) ≤ m - n)]
      push_cast
      norm_num
      field_simp [hm_ne]
      ring

/-- Exact Riesz interpolation formula for $P'(0)$:
$P'(0) = m \sum_{k=0}^{2m-1} (-1)^k w_k P(t_k)$. -/
theorem riesz_interpolation_zero {m : ℕ} (hm : 0 < m) (c : ℤ → ℂ) :
    deriv (trigPoly m c) 0 =
      (m : ℂ) * ∑ k : Fin (2 * m),
        (((-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k : ℝ) : ℂ) *
          trigPoly m c (fejerRieszNode m k) := by
  rw [deriv_trigPoly]
  unfold trigPolyDeriv trigPoly
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  conv_lhs => rw [← riesz_mode_identity hm (abs_le.mpr (Finset.mem_Icc.mp hn))]
  sum_ring

/-- Exact Riesz interpolation formula for $P'(0)$ in explicit $\sin^{-2}$ form:
$P'(0) = \frac{1}{4m} \sum_{k=0}^{2m-1} \frac{(-1)^k}{\sin^2(t_k / 2)} P(t_k)$. -/
lemma riesz_interpolation_zero_sin_sq {m : ℕ} (hm : 0 < m) (c : ℤ → ℂ) :
    deriv (trigPoly m c) 0 =
      (1 / (4 * (m : ℂ))) * ∑ k : Fin (2 * m),
        (((-1 : ℝ) ^ (k : ℕ) / (Real.sin (fejerRieszNode m k / 2)) ^ 2 : ℝ) : ℂ) *
          trigPoly m c (fejerRieszNode m k) := by
  rw [riesz_interpolation_zero hm c, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hs0 : (Real.sin (fejerRieszNode m k / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_half_fejerRieszNode_pos hm k).ne'
  unfold fejerRieszWeight
  push_cast
  field_simp [hm0, hs0]

/-- Exact Riesz interpolation formula at an arbitrary point $\theta \in \mathbb{R}$:
$P'(\theta) = m \sum_{k=0}^{2m-1} (-1)^k w_k P(\theta + t_k)$. -/
theorem riesz_interpolation {m : ℕ} (hm : 0 < m) (c : ℤ → ℂ) (θ : ℝ) :
    deriv (trigPoly m c) θ =
      (m : ℂ) * ∑ k : Fin (2 * m),
        (((-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k : ℝ) : ℂ) *
          trigPoly m c (θ + fejerRieszNode m k) := by
  let c' : ℤ → ℂ := fun n => c n * Complex.exp (Complex.I * n * θ)
  have hshift (u : ℝ) : trigPoly m c (θ + u) = trigPoly m c' u :=
    Finset.sum_congr rfl fun n _ => by
      simp only [c', Complex.ofReal_add, mul_add, Complex.exp_add]
      ring
  have hderiv : deriv (trigPoly m c) θ = deriv (trigPoly m c') 0 := by
    rw [deriv_trigPoly, deriv_trigPoly]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [c', Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    ring
  simp_rw [hderiv, riesz_interpolation_zero hm c', ← hshift]

private lemma norm_sum_fejerRieszWeight_le {m : ℕ} (hm : 0 < m) {f : Fin (2 * m) → ℂ} {M : ℝ}
    (hM : ∀ k, ‖f k‖ ≤ M) :
    ‖∑ k : Fin (2 * m),
      (((-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k : ℝ) : ℂ) * f k‖ ≤ M := by
  calc _ ≤ ∑ k : Fin (2 * m), ‖(((-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k : ℝ) : ℂ) * f k‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k : Fin (2 * m), fejerRieszWeight m k * M := Finset.sum_le_sum fun k _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_of_pos (fejerRieszWeight_pos hm k)]
        exact mul_le_mul_of_nonneg_left (hM k) (fejerRieszWeight_pos hm k).le
    _ = M := by rw [← Finset.sum_mul, sum_fejerRieszWeight hm, one_mul]

/-- Discrete Bernstein derivative inequality at $0$: if $\|P(t_k)\| \le M$ at all $2m$
Fejér–Riesz nodes, then $\|P'(0)\| \le m M$. -/
theorem bernstein_ineq_zero {m : ℕ} (hm : 0 < m) (c : ℤ → ℂ) {M : ℝ}
    (hM : ∀ k : Fin (2 * m), ‖trigPoly m c (fejerRieszNode m k)‖ ≤ M) :
    ‖deriv (trigPoly m c) 0‖ ≤ (m : ℝ) * M := by
  rw [riesz_interpolation_zero hm c, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_fejerRieszWeight_le hm hM) (Nat.cast_nonneg m)

/-- Bernstein's derivative inequality at an arbitrary point $\theta \in \mathbb{R}$:
if $\|P(x)\| \le M$ for all $x \in \mathbb{R}$, then $\|P'(\theta)\| \le m M$. -/
theorem bernstein_ineq {m : ℕ} (hm : 0 < m) (c : ℤ → ℂ) (θ : ℝ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖trigPoly m c x‖ ≤ M) :
    ‖deriv (trigPoly m c) θ‖ ≤ (m : ℝ) * M := by
  rw [riesz_interpolation hm c θ, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_fejerRieszWeight_le hm fun _ => hM _)
    (Nat.cast_nonneg m)

/-- A real trigonometric polynomial of degree at most $m$:
$P(\theta) = a_0 + \sum_{n=1}^{m} (a_n \cos(n\theta) + b_n \sin(n\theta))$. -/
@[expose] noncomputable def realTrigPoly (m : ℕ) (a b : ℕ → ℝ) (θ : ℝ) : ℝ :=
  a 0 + ∑ n ∈ Finset.Icc 1 m,
    (a n * Real.cos ((n : ℝ) * θ) + b n * Real.sin ((n : ℝ) * θ))

/-- Every real trigonometric polynomial of degree at most $m$ admits a complex exponential
representation of degree at most $m$. -/
lemma realTrigPoly_eq_trigPoly (m : ℕ) (a b : ℕ → ℝ) :
    ∃ c : ℤ → ℂ, ∀ θ : ℝ, (realTrigPoly m a b θ : ℂ) = trigPoly m c θ := by
  refine ⟨fun n =>
    if n = 0 then (a 0 : ℂ)
    else if 0 < n then ((a n.natAbs : ℂ) - Complex.I * (b n.natAbs : ℂ)) / 2
    else ((a n.natAbs : ℂ) + Complex.I * (b n.natAbs : ℂ)) / 2, fun θ => ?_⟩
  induction m with
  | zero => simp [realTrigPoly, trigPoly]
  | succ m ih =>
    have h1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h2 : Finset.Icc (-(↑(m + 1) : ℤ)) (↑(m + 1) : ℤ) =
        insert (↑(m + 1) : ℤ) (insert (-(↑(m + 1) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have h_lhs : (realTrigPoly (m + 1) a b θ : ℂ) =
        (realTrigPoly m a b θ : ℂ) +
          ((a (m + 1) : ℂ) * Complex.cos (((m + 1 : ℕ) : ℂ) * θ) +
            (b (m + 1) : ℂ) * Complex.sin (((m + 1 : ℕ) : ℂ) * θ)) := by
      unfold realTrigPoly
      rw [h1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      push_cast
      ring
    rw [h_lhs, ih]
    unfold trigPoly
    rw [h2, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    simp only [show (↑(m + 1) : ℤ) ≠ 0 by omega, show -(↑(m + 1) : ℤ) ≠ 0 by omega,
      show (0 : ℤ) < (↑(m + 1) : ℤ) by omega, show ¬ ((0 : ℤ) < -(↑(m + 1) : ℤ)) by omega,
      ↓reduceIte, Int.natAbs_natCast, Int.natAbs_neg, Complex.cos, Complex.sin,
      show ((↑(m + 1) : ℂ) * θ) * Complex.I = Complex.I * ((↑(m + 1) : ℤ) : ℂ) * θ by
        push_cast; ring,
      show -(((↑(m + 1) : ℂ) * θ)) * Complex.I = Complex.I * ((-(↑(m + 1) : ℤ) : ℤ) : ℂ) * θ by
        push_cast; ring]
    ring

/-- Exact Riesz interpolation formula for real trigonometric polynomials at $0$. -/
lemma riesz_interpolation_real_zero {m : ℕ} (hm : 0 < m) (a b : ℕ → ℝ) :
    deriv (realTrigPoly m a b) 0 =
      (m : ℝ) * ∑ k : Fin (2 * m),
        (-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k *
          realTrigPoly m a b (fejerRieszNode m k) := by
  obtain ⟨c, hc⟩ := realTrigPoly_eq_trigPoly m a b
  have hre : realTrigPoly m a b = fun θ => Complex.reCLM (trigPoly m c θ) := by
    ext θ
    simp [← hc θ]
  have hderiv : HasDerivAt (realTrigPoly m a b) (Complex.reCLM (trigPolyDeriv m c 0)) 0 :=
    hre ▸ Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_trigPoly m c 0)
  rw [hderiv.deriv, Complex.reCLM_apply, ← deriv_trigPoly, riesz_interpolation_zero hm c]
  simp only [← hc, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
    Complex.ofReal_re]

/-- Bernstein's derivative inequality for real trigonometric polynomials at $0$:
$|P'(0)| \le m M$ whenever $|P(x)| \le M$ for all $x \in \mathbb{R}$. -/
theorem bernstein_ineq_real_zero {m : ℕ} (hm : 0 < m) (a b : ℕ → ℝ) {M : ℝ}
    (hM : ∀ x : ℝ, |realTrigPoly m a b x| ≤ M) :
    |deriv (realTrigPoly m a b) 0| ≤ (m : ℝ) * M := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, riesz_interpolation_real_zero hm a b,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, norm_mul, Complex.norm_natCast,
    Finset.sum_congr rfl fun k _ => Complex.ofReal_mul _ (realTrigPoly m a b (fejerRieszNode m k))]
  exact mul_le_mul_of_nonneg_left
    (norm_sum_fejerRieszWeight_le hm fun k => by simpa [Complex.norm_real] using hM _)
    (Nat.cast_nonneg m)

/-! ### Section 4: Multivariate $d$-Variate Riesz Interpolation and Bernstein Inequality -/

/-- The coordinate-wise frequency box $\prod_{r=1}^d [-m_r, m_r] \subset \mathbb{Z}^d$. -/
@[expose] def multiIndexBox {d : ℕ} (deg : Fin d → ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun r => Finset.Icc (-(deg r : ℤ)) (deg r : ℤ))

/-- A $d$-variate complex trigonometric polynomial with coordinate degrees bounded by `deg`. -/
@[expose] noncomputable def mvTrigPoly {d : ℕ} (deg : Fin d → ℕ)
    (c : (Fin d → ℤ) → ℂ) (θ : Fin d → ℝ) : ℂ :=
  ∑ α ∈ multiIndexBox deg,
    c α * Complex.exp (Complex.I * ∑ r : Fin d, (α r : ℂ) * (θ r : ℂ))

/-- The mixed partial derivative $\partial_1 \cdots \partial_d P(\theta)$ of a $d$-variate
trigonometric polynomial. -/
@[expose] noncomputable def mvMixedDeriv {d : ℕ} (deg : Fin d → ℕ)
    (c : (Fin d → ℤ) → ℂ) (θ : Fin d → ℝ) : ℂ :=
  ∑ α ∈ multiIndexBox deg,
    (∏ r : Fin d, Complex.I * (α r : ℂ)) * c α *
      Complex.exp (Complex.I * ∑ r : Fin d, (α r : ℂ) * (θ r : ℂ))

/-- Product Fejér–Riesz node tuple on $\prod_{r=1}^d \mathrm{Fin}(2 m_r)$. -/
@[expose] noncomputable def mvFejerRieszNode {d : ℕ} (deg : Fin d → ℕ)
    (k : ∀ r : Fin d, Fin (2 * deg r)) (r : Fin d) : ℝ :=
  fejerRieszNode (deg r) (k r)

/-- Product Fejér–Riesz weight $\prod_{r=1}^d w_{k_r}^{(m_r)}$. -/
@[expose] noncomputable def mvFejerRieszWeight {d : ℕ} (deg : Fin d → ℕ)
    (k : ∀ r : Fin d, Fin (2 * deg r)) : ℝ :=
  ∏ r : Fin d, fejerRieszWeight (deg r) (k r)

/-- Product Fejér–Riesz sign $\prod_{r=1}^d (-1)^{k_r}$. -/
@[expose] def mvFejerRieszSign {d : ℕ} (deg : Fin d → ℕ)
    (k : ∀ r : Fin d, Fin (2 * deg r)) : ℝ :=
  ∏ r : Fin d, (-1 : ℝ) ^ (k r : ℕ)

/-- Every product Fejér–Riesz weight is strictly positive when all degrees are positive. -/
lemma mvFejerRieszWeight_pos {d : ℕ} {deg : Fin d → ℕ} (hdeg : ∀ r, 0 < deg r)
    (k : ∀ r : Fin d, Fin (2 * deg r)) :
    0 < mvFejerRieszWeight deg k := by
  unfold mvFejerRieszWeight
  exact Finset.prod_pos (fun r _ => fejerRieszWeight_pos (hdeg r) (k r))

/-- The product Fejér–Riesz weights sum to $1$. -/
lemma sum_mvFejerRieszWeight {d : ℕ} {deg : Fin d → ℕ} (hdeg : ∀ r, 0 < deg r) :
    ∑ k : (∀ r : Fin d, Fin (2 * deg r)), mvFejerRieszWeight deg k = 1 := by
  unfold mvFejerRieszWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun r _ => sum_fejerRieszWeight (hdeg r)

/-- Multivariate Fourier-mode identity for the $d$-variate Riesz interpolation formula. -/
lemma mv_riesz_mode_identity {d : ℕ} {deg : Fin d → ℕ} (hdeg : ∀ r, 0 < deg r)
    {α : Fin d → ℤ} (hα : ∀ r, |α r| ≤ (deg r : ℤ)) :
    (∏ r : Fin d, (deg r : ℂ)) *
      ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
        ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
          Complex.exp (Complex.I * ∑ r : Fin d, (α r : ℂ) * (mvFejerRieszNode deg k r : ℂ)) =
      ∏ r : Fin d, Complex.I * (α r : ℂ) := by
  trans ∏ r : Fin d, (deg r : ℂ) * ∑ j : Fin (2 * deg r),
      (((-1 : ℝ) ^ (j : ℕ) * fejerRieszWeight (deg r) j : ℝ) : ℂ) *
        Complex.exp (Complex.I * α r * fejerRieszNode (deg r) j)
  · rw [Finset.prod_mul_distrib, Fintype.prod_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mvFejerRieszSign, mvFejerRieszWeight, mvFejerRieszNode,
      Finset.mul_sum, Complex.exp_sum]
    push_cast
    simp only [Finset.prod_mul_distrib, mul_assoc]
  · exact Finset.prod_congr rfl fun r _ => riesz_mode_identity (hdeg r) (hα r)

/-- Exact $d$-variate Riesz interpolation formula for the mixed partial derivative
$\partial_1 \cdots \partial_d P(\theta)$. -/
theorem mv_riesz_interpolation {d : ℕ} {deg : Fin d → ℕ} (hdeg : ∀ r, 0 < deg r)
    (c : (Fin d → ℤ) → ℂ) (θ : Fin d → ℝ) :
    mvMixedDeriv deg c θ =
      (∏ r : Fin d, (deg r : ℂ)) *
        ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
          ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
            mvTrigPoly deg c (fun r => θ r + mvFejerRieszNode deg k r) := by
  unfold mvMixedDeriv mvTrigPoly
  symm
  have hexp (α : Fin d → ℤ) (k : ∀ r : Fin d, Fin (2 * deg r)) :
      Complex.exp (Complex.I *
          ∑ r : Fin d, (α r : ℂ) * ((θ r + mvFejerRieszNode deg k r : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ∑ r : Fin d, (α r : ℂ) * θ r) *
          Complex.exp (Complex.I * ∑ r : Fin d, (α r : ℂ) * mvFejerRieszNode deg k r) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    sum_ring
  calc _ = ∑ α ∈ multiIndexBox deg,
        ((∏ r : Fin d, (deg r : ℂ)) * ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
          ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
            Complex.exp (Complex.I * ∑ r : Fin d, (α r : ℂ) * mvFejerRieszNode deg k r)) *
          c α * Complex.exp (Complex.I * ∑ r : Fin d, (α r : ℂ) * θ r) := by
        sum_ring [hexp]
    _ = _ := Finset.sum_congr rfl fun α hα => by
        rw [mv_riesz_mode_identity hdeg fun r =>
          abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα r))]

private lemma norm_sum_mvFejerRieszWeight_le {d : ℕ} {deg : Fin d → ℕ} (hdeg : ∀ r, 0 < deg r)
    {f : (∀ r : Fin d, Fin (2 * deg r)) → ℂ} {M : ℝ} (hM : ∀ k, ‖f k‖ ≤ M) :
    ‖∑ k : (∀ r : Fin d, Fin (2 * deg r)),
      ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) * f k‖ ≤ M := by
  calc _ ≤ ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
        ‖((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) * f k‖ := norm_sum_le _ _
    _ ≤ ∑ k : (∀ r : Fin d, Fin (2 * deg r)), mvFejerRieszWeight deg k * M :=
        Finset.sum_le_sum fun k _ => by
          have hw := mvFejerRieszWeight_pos hdeg k
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            show |mvFejerRieszSign deg k| = 1 by simp [mvFejerRieszSign, Finset.abs_prod],
            one_mul, abs_of_pos hw]
          exact mul_le_mul_of_nonneg_left (hM k) hw.le
    _ = M := by rw [← Finset.sum_mul, sum_mvFejerRieszWeight hdeg, one_mul]

/-- Multivariate $d$-variate Riesz–Bernstein inequality:
$\|\partial_1 \cdots \partial_d P(\theta)\| \le \left(\prod_{r=1}^d m_r\right) M$ whenever
$\|P(y)\| \le M$ for all $y \in \mathbb{R}^d$. -/
theorem mv_riesz_bernstein_ineq {d : ℕ} {deg : Fin d → ℕ}
    (c : (Fin d → ℤ) → ℂ) (θ : Fin d → ℝ) {M : ℝ}
    (hM : ∀ y : Fin d → ℝ, ‖mvTrigPoly deg c y‖ ≤ M) :
    ‖mvMixedDeriv deg c θ‖ ≤ (∏ r : Fin d, (deg r : ℝ)) * M := by
  by_cases hdeg : ∀ r, 0 < deg r
  · rw [mv_riesz_interpolation hdeg c θ, norm_mul, norm_prod]
    simp only [Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_sum_mvFejerRieszWeight_le hdeg fun _ => hM _)
      (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
  · push Not at hdeg
    obtain ⟨r₀, hr₀⟩ := hdeg
    have hr₀' : deg r₀ = 0 := Nat.eq_zero_of_le_zero hr₀
    have hderiv : mvMixedDeriv deg c θ = 0 := Finset.sum_eq_zero fun α hα => by
      have hα0 : α r₀ = 0 := by simpa [hr₀'] using Fintype.mem_piFinset.mp hα r₀
      rw [Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hα0]), zero_mul, zero_mul]
    rw [hderiv, norm_zero, Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀']), zero_mul]

/-! ### Section 5: Jointly $\mathbb{F}_2$-Independent Blocks and Block-Structured Riesz–Bernstein -/

/-- The $\mathbb{F}_2$-valued indicator vector of a coordinate block $B \subseteq \mathrm{Fin}\,
    n$. -/
@[expose] def blockIndicatorZMod2 {n : ℕ} (B : Finset (Fin n)) : Fin n → ZMod 2 :=
  fun j => if j ∈ B then 1 else 0

/-- The real-valued indicator vector of a coordinate block $B \subseteq \mathrm{Fin}\, n$. -/
@[expose] def blockIndicatorReal {n : ℕ} (B : Finset (Fin n)) : Fin n → ℝ :=
  fun j => if j ∈ B then 1 else 0

/-- A family of $d$ coordinate blocks $B_1, \dots, B_d \subseteq \mathrm{Fin}\, n$ is
*jointly $\mathbb{F}_2$-independent* if their indicator vectors are linearly independent
over $\mathbb{F}_2 = \mathrm{ZMod}\, 2$. -/
@[expose] def JointlyF2Independent {d n : ℕ} (B : Fin d → Finset (Fin n)) : Prop :=
  LinearIndependent (ZMod 2) (fun r => blockIndicatorZMod2 (B r))

/-- Every block in a jointly $\mathbb{F}_2$-independent family is nonempty. -/
lemma JointlyF2Independent.nonempty {d n : ℕ} {B : Fin d → Finset (Fin n)}
    (hB : JointlyF2Independent B) (r : Fin d) :
    (B r).Nonempty := by
  by_contra h
  exact hB.ne_zero r (funext fun j => by
    simp [blockIndicatorZMod2, show j ∉ B r from fun hj => h ⟨j, hj⟩])

/-- Pairwise disjoint nonempty blocks are jointly $\mathbb{F}_2$-independent. -/
lemma jointlyF2Independent_of_pairwise_disjoint {d n : ℕ} {B : Fin d → Finset (Fin n)}
    (hne : ∀ r, (B r).Nonempty) (hdisj : Pairwise (fun r s => Disjoint (B r) (B s))) :
    JointlyF2Independent B := by
  rw [JointlyF2Independent, Fintype.linearIndependent_iff]
  intro c hc r
  obtain ⟨j, hj⟩ := hne r
  have h := congr_fun hc j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
    blockIndicatorZMod2] at h
  rw [Finset.sum_eq_single r
    (fun s _ hsr => by simp [Finset.disjoint_left.mp (hdisj hsr.symm) hj])
    (fun hr => absurd (Finset.mem_univ r) hr)] at h
  simpa [hj] using h

private lemma exists_dual_of_linearIndependent {K : Type*} [Field K] {d n : ℕ}
    {v : Fin d → Fin n → K} (hv : LinearIndependent K v) :
    ∃ u : Fin d → Fin n → K,
      ∀ r s : Fin d, ∑ j : Fin n, v r j * u s j = if r = s then 1 else 0 := by
  let f : (Fin d → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun x => ∑ r : Fin d, x r • v r
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.smul_sum, mul_smul] }
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.mpr fun x hx =>
    funext (Fintype.linearIndependent_iff.mp hv x hx))
  refine ⟨fun s j => g (Pi.single j 1) s, fun r s => ?_⟩
  have hdecomp : v r = ∑ j : Fin n, v r j • Pi.single j (1 : K) :=
    funext fun k => by simp [Pi.single_apply]
  have hgf : g (v r) s = if r = s then 1 else 0 := by
    have hfr : f (Pi.single r 1) = v r := by simp [f, Pi.single_apply]
    have h := LinearMap.congr_fun hg (Pi.single r 1)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, hfr] at h
    simpa [Pi.single_apply, eq_comm] using congr_fun h s
  rw [← hgf]
  conv_rhs => rw [hdecomp, map_sum]
  simp [map_smul]

/-- Joint $\mathbb{F}_2$-independence of blocks implies $\mathbb{Z}$-linear independence
of their integer indicator vectors. -/
lemma JointlyF2Independent.linearIndependent_int {d n : ℕ} {B : Fin d → Finset (Fin n)}
    (hB : JointlyF2Independent B) :
    LinearIndependent ℤ (fun r (j : Fin n) => if j ∈ B r then (1 : ℤ) else 0) := by
  rw [Fintype.linearIndependent_iff]
  suffices ∀ N (c : Fin d → ℤ), ∑ r, (c r).natAbs = N →
      (∀ j : Fin n, ∑ r, c r * (if j ∈ B r then (1 : ℤ) else 0) = 0) → ∀ r, c r = 0 from
    fun c hc => this _ c rfl fun j => by simpa [Finset.sum_apply, smul_eq_mul] using congr_fun hc j
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro c hN hc
    rcases eq_or_ne N 0 with rfl | hN0
    · exact fun r => Int.natAbs_eq_zero.mp ((Finset.sum_eq_zero_iff.mp hN) r (Finset.mem_univ r))
    · have hc_mod : ∑ r, (c r : ZMod 2) • blockIndicatorZMod2 (B r) = 0 := funext fun j => by
        simpa [blockIndicatorZMod2, Finset.sum_apply, smul_eq_mul, apply_ite] using
          congr_arg (Int.cast : ℤ → ZMod 2) (hc j)
      have hdvd (r : Fin d) : (2 : ℤ) ∣ c r := by
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (c r) 2).mp
          (Fintype.linearIndependent_iff.mp hB (fun r => (c r : ZMod 2)) hc_mod r)
      have hN_eq : N = 2 * ∑ r, (c r / 2).natAbs := by
        rw [← hN, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        conv_lhs => rw [← Int.mul_ediv_cancel' (hdvd r), Int.natAbs_mul]
        rfl
      have hc'0 := ih (∑ r, (c r / 2).natAbs) (by omega) (fun r => c r / 2) rfl fun j => by
        have h2 : (2 : ℤ) * ∑ r, (c r / 2) * (if j ∈ B r then (1 : ℤ) else 0) = 0 := by
          rw [Finset.mul_sum]
          simpa [mul_assoc, Int.mul_ediv_cancel' (hdvd _)] using hc j
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      exact fun r => by rw [← Int.mul_ediv_cancel' (hdvd r), hc'0 r, mul_zero]

/-- Joint $\mathbb{F}_2$-independence of blocks implies $\mathbb{R}$-linear independence
of their real indicator vectors. -/
lemma JointlyF2Independent.linearIndependent_real {d n : ℕ} {B : Fin d → Finset (Fin n)}
    (hB : JointlyF2Independent B) :
    LinearIndependent ℝ (fun r => blockIndicatorReal (B r)) := by
  let vQ : Fin d → Fin n → ℚ := fun r j => if j ∈ B r then (1 : ℚ) else 0
  have hvQ : LinearIndependent ℚ vQ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let D : ℕ := ∏ r : Fin d, (c r).den
    have hD_pos : 0 < D := Finset.prod_pos fun r _ => (c r).pos
    let z : Fin d → ℤ := fun r => (c r).num * ((∏ s ∈ Finset.univ.erase r, (c s).den : ℕ) : ℤ)
    have hz_cast (r : Fin d) : (z r : ℚ) = (D : ℚ) * c r := by
      have hD : (D : ℚ) = (c r).den * ∏ s ∈ Finset.univ.erase r, ((c s).den : ℚ) := by
        exact_mod_cast
          (Finset.mul_prod_erase Finset.univ (fun s => (c s).den) (Finset.mem_univ r)).symm
      have hden_ne : ((c r).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c r).pos.ne'
      rw [hD]
      conv_rhs =>
        arg 2
        rw [← Rat.num_div_den (c r)]
      dsimp only [z]
      push_cast
      field_simp [hden_ne]
    have hz_sum : ∑ r : Fin d, z r • (fun j : Fin n => if j ∈ B r then (1 : ℤ) else 0) = 0 := by
      ext j
      have hj : ∑ r : Fin d, c r * vQ r j = 0 := by
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hc j
      have hj' : ((∑ r : Fin d, z r * (if j ∈ B r then (1 : ℤ) else 0) : ℤ) : ℚ) = 0 := by
        simp only [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast : ℤ → ℚ), Int.cast_one,
          Int.cast_zero]
        simp_rw [hz_cast, mul_assoc, ← Finset.mul_sum]
        rw [hj, mul_zero]
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using Int.cast_eq_zero.mp hj'
    have hz_zero := Fintype.linearIndependent_iff.mp hB.linearIndependent_int z hz_sum
    intro r
    exact (mul_eq_zero.mp (by rw [← hz_cast r, hz_zero r, Int.cast_zero])).resolve_left
      (Nat.cast_ne_zero.mpr hD_pos.ne')
  obtain ⟨u, hu⟩ := exists_dual_of_linearIndependent hvQ
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  have h_ortho (s : Fin d) :
      ∑ j : Fin n, blockIndicatorReal (B s) j * (u r j : ℝ) = if s = r then 1 else 0 := by
    simpa [vQ, blockIndicatorReal, Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℝ)] using
      congrArg (Rat.cast : ℚ → ℝ) (hu s r)
  have h0 : ∑ j : Fin n, (∑ s : Fin d, c s * blockIndicatorReal (B s) j) * (u r j : ℝ) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      have hj := congr_fun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
      rw [hj, zero_mul]
  have h1 : ∑ j : Fin n, (∑ s : Fin d, c s * blockIndicatorReal (B s) j) * (u r j : ℝ) = c r := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, h_ortho]
    simp
  exact h1.symm.trans h0

/-! ### Section 1: Fejér–Riesz Interpolation Nodes and Weights -/

/-- Existence of a dual $\mathbb{F}_2$-biorthogonal family for jointly $\mathbb{F}_2$-independent
blocks. -/
lemma JointlyF2Independent.exists_dual_zmod2 {d n : ℕ} {B : Fin d → Finset (Fin n)}
    (hB : JointlyF2Independent B) :
    ∃ u : Fin d → Fin n → ZMod 2,
      ∀ r s : Fin d, (∑ j : Fin n, blockIndicatorZMod2 (B r) j * u s j) =
        if r = s then 1 else 0 :=
  exists_dual_of_linearIndependent hB

/-- Existence of a dual real biorthogonal family for jointly $\mathbb{F}_2$-independent
blocks. -/
lemma JointlyF2Independent.exists_dual_real {d n : ℕ} {B : Fin d → Finset (Fin n)}
    (hB : JointlyF2Independent B) :
    ∃ u : Fin d → Fin n → ℝ,
      ∀ r s : Fin d, (∑ j : Fin n, blockIndicatorReal (B r) j * u s j) =
        if r = s then 1 else 0 :=
  exists_dual_of_linearIndependent hB.linearIndependent_real

/-- An ambient $n$-variate trigonometric polynomial supported on a finite frequency set
$S \subseteq \mathbb{Z}^n$. -/
@[expose] noncomputable def ambientTrigPoly {n : ℕ} (S : Finset (Fin n → ℤ))
    (c : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∑ α ∈ S, c α * Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) * (x j : ℂ))

/-- The mixed block-directional derivative $D_{B_1} \cdots D_{B_d} P(x)$ along $d$ blocks
$B_1, \dots, B_d \subseteq \mathrm{Fin}\, n$. -/
@[expose] noncomputable def blockMixedDeriv {d n : ℕ} (B : Fin d → Finset (Fin n))
    (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∑ α ∈ S,
    (∏ r : Fin d, Complex.I * ∑ j ∈ B r, (α j : ℂ)) * c α *
      Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) * (x j : ℂ))

/-- Exact $d$-variate Riesz interpolation formula for the mixed block-directional derivative
$D_{B_1} \cdots D_{B_d} P(x)$ of an ambient $n$-variate trigonometric polynomial. -/
theorem block_riesz_interpolation {d n : ℕ} (B : Fin d → Finset (Fin n))
    {deg : Fin d → ℕ} (hdeg : ∀ r, 0 < deg r)
    (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (hS : ∀ α ∈ S, ∀ r : Fin d, |∑ j ∈ B r, α j| ≤ (deg r : ℤ)) (x : Fin n → ℝ) :
    blockMixedDeriv B S c x =
      (∏ r : Fin d, (deg r : ℂ)) *
        ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
          ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
            ambientTrigPoly S c
              (fun j => x j + ∑ r : Fin d,
                  mvFejerRieszNode deg k r * blockIndicatorReal (B r) j) := by
  unfold blockMixedDeriv ambientTrigPoly
  symm
  have hexp (α : Fin n → ℤ) (k : ∀ r : Fin d, Fin (2 * deg r)) :
      Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) *
        ((x j + ∑ r : Fin d, mvFejerRieszNode deg k r * blockIndicatorReal (B r) j : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) * x j) *
        Complex.exp (Complex.I * ∑ r : Fin d,
          ((∑ j ∈ B r, α j : ℤ) : ℂ) * mvFejerRieszNode deg k r) := by
    rw [← Complex.exp_add, ← mul_add]
    congr 2
    push_cast
    rw [show (∑ j : Fin n, (α j : ℂ) *
          ((x j : ℂ) + ∑ r : Fin d,
            (mvFejerRieszNode deg k r : ℂ) * (blockIndicatorReal (B r) j : ℂ))) =
        (∑ j : Fin n, (α j : ℂ) * x j) + ∑ r : Fin d, ∑ j : Fin n,
          (α j : ℂ) * ((mvFejerRieszNode deg k r : ℂ) * (blockIndicatorReal (B r) j : ℂ)) by
        sum_ring]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [blockIndicatorReal, Finset.sum_mul, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_mem, Finset.univ_inter]
  calc _ = ∑ α ∈ S, ((∏ r : Fin d, (deg r : ℂ)) *
        ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
          ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
            Complex.exp (Complex.I * ∑ r : Fin d,
              ((∑ j ∈ B r, α j : ℤ) : ℂ) * mvFejerRieszNode deg k r)) *
        c α * Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) * x j) := by
        sum_ring [hexp]
    _ = _ := Finset.sum_congr rfl fun α hα => by
        rw [mv_riesz_mode_identity hdeg (α := fun r => ∑ j ∈ B r, α j) (hS α hα)]
        simp_rw [Int.cast_sum]

/-- Multivariate $d$-variate Riesz–Bernstein inequality for mixed block-directional derivatives
along $d$ coordinate blocks $B_1, \dots, B_d \subseteq \mathrm{Fin}\, n$. -/
theorem block_riesz_bernstein_ineq {d n : ℕ} (B : Fin d → Finset (Fin n))
    {deg : Fin d → ℕ} (hdeg : ∀ r, 0 < deg r)
    (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → ℂ)
    (hS : ∀ α ∈ S, ∀ r : Fin d, |∑ j ∈ B r, α j| ≤ (deg r : ℤ))
    (x : Fin n → ℝ) {M : ℝ} (hM : ∀ y : Fin n → ℝ, ‖ambientTrigPoly S c y‖ ≤ M) :
    ‖blockMixedDeriv B S c x‖ ≤ (∏ r : Fin d, (deg r : ℝ)) * M := by
  rw [block_riesz_interpolation B hdeg S c hS x, norm_mul, norm_prod]
  simp only [Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_mvFejerRieszWeight_le hdeg fun _ => hM _)
    (by positivity)

/-- A block-structured $n$-variate trigonometric polynomial whose frequencies are integer
linear combinations of the block indicator vectors $\mathbf{1}_{B_1}, \dots, \mathbf{1}_{B_d}$:
$P(x) = \sum_{\beta \in \prod [-m_r,
    m_r]} c_\beta \exp\!\left(i \sum_{r=1}^d \beta_r \sum_{j \in B_r} x_j\right)$. -/
@[expose] noncomputable def blockStructuredTrigPoly {d n : ℕ} (B : Fin d → Finset (Fin n))
    (deg : Fin d → ℕ) (c : (Fin d → ℤ) → ℂ) (x : Fin n → ℝ) : ℂ :=
  ∑ β ∈ multiIndexBox deg,
    c β * Complex.exp
      (Complex.I * ∑ r : Fin d, (β r : ℂ) * ∑ j ∈ B r, (x j : ℂ))

/-- Pulling back a block-structured trigonometric polynomial along a real dual basis
recovers the underlying $d$-variate trigonometric polynomial `mvTrigPoly deg c`. -/
lemma blockStructuredTrigPoly_comp_dual {d n : ℕ} {B : Fin d → Finset (Fin n)}
    (deg : Fin d → ℕ) (c : (Fin d → ℤ) → ℂ) (u : Fin d → Fin n → ℝ)
    (hu : ∀ r s : Fin d, (∑ j : Fin n, blockIndicatorReal (B r) j * u s j) =
      if r = s then 1 else 0)
    (θ : Fin d → ℝ) :
    blockStructuredTrigPoly B deg c (fun j => ∑ s : Fin d, θ s * u s j) =
      mvTrigPoly deg c θ := by
  have hsum (r : Fin d) : ∑ j ∈ B r, ∑ s : Fin d, θ s * u s j = θ r := by
    rw [Finset.sum_comm]
    have hinner (s : Fin d) : ∑ j ∈ B r, θ s * u s j = θ s * (if r = s then 1 else 0) := by
      rw [← Finset.mul_sum, ← hu r s]
      simp [blockIndicatorReal, ite_mul, Finset.sum_ite_mem]
    simp [hinner]
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 3
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Complex.ofReal_sum, hsum r]

/-- Multivariate $d$-variate Riesz–Bernstein inequality for block-structured trigonometric
polynomials over jointly $\mathbb{F}_2$-independent blocks:
the mixed partial derivative of the underlying $d$-variate polynomial at any point $\theta$
is bounded by $\left(\prod_{r=1}^d m_r\right) M$ whenever $\|P(y)\| \le M$ on $\mathbb{R}^n$. -/
theorem block_structured_riesz_bernstein_of_jointlyF2Independent {d n : ℕ}
    {B : Fin d → Finset (Fin n)} (hB : JointlyF2Independent B)
    {deg : Fin d → ℕ} (c : (Fin d → ℤ) → ℂ) (θ : Fin d → ℝ) {M : ℝ}
    (hM : ∀ y : Fin n → ℝ, ‖blockStructuredTrigPoly B deg c y‖ ≤ M) :
    ‖mvMixedDeriv deg c θ‖ ≤ (∏ r : Fin d, (deg r : ℝ)) * M := by
  obtain ⟨u, hu⟩ := hB.exists_dual_real
  exact mv_riesz_bernstein_ineq c θ fun y =>
    (blockStructuredTrigPoly_comp_dual deg c u hu y).symm ▸ hM _

end Cslib.Analysis
