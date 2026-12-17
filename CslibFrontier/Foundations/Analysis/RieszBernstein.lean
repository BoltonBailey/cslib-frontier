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
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis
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
  have hk : 2 * (k : ℕ) + 1 < 4 * m := by
    have := k.isLt
    omega
  have hk' : (2 * (k : ℕ) + 1 : ℝ) < 4 * (m : ℝ) := by exact_mod_cast hk
  exact (mul_lt_mul_of_pos_right hk' Real.pi_pos).trans_eq (by ring)

/-- At every Fejér–Riesz node, $\sin(t_k / 2) > 0$. -/
lemma sin_half_fejerRieszNode_pos {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    0 < Real.sin (fejerRieszNode m k / 2) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · linarith [fejerRieszNode_pos hm k]
  · linarith [fejerRieszNode_lt_two_pi hm k]

/-- Every Fejér–Riesz weight is strictly positive when $m > 0$. -/
lemma fejerRieszWeight_pos {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    0 < fejerRieszWeight m k := by
  unfold fejerRieszWeight
  have hs := sin_half_fejerRieszNode_pos hm k
  positivity

/-- At every Fejér–Riesz node, $\sin(m t_k) = (-1)^k$. -/
lemma sin_mul_fejerRieszNode {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    Real.sin ((m : ℝ) * fejerRieszNode m k) = (-1 : ℝ) ^ (k : ℕ) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have harg : (m : ℝ) * fejerRieszNode m k = (k : ℕ) * Real.pi + Real.pi / 2 := by
    unfold fejerRieszNode
    field_simp [hm']
  rw [harg, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]

/-- At every Fejér–Riesz node, $\sin^2(m t_k / 2) = 1 / 2$. -/
lemma sin_sq_half_mul_fejerRieszNode {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    (Real.sin ((m : ℝ) * fejerRieszNode m k / 2)) ^ 2 = 1 / 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have harg : 2 * ((m : ℝ) * fejerRieszNode m k / 2) = (k : ℕ) * Real.pi + Real.pi / 2 := by
    unfold fejerRieszNode
    field_simp [hm0]
  have hcos : Real.cos (2 * ((m : ℝ) * fejerRieszNode m k / 2)) = 0 := by
    rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
  have h1 := Real.cos_two_mul ((m : ℝ) * fejerRieszNode m k / 2)
  have h2 := Real.sin_sq_add_cos_sq ((m : ℝ) * fejerRieszNode m k / 2)
  linarith only [hcos, h1, h2]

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
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  unfold fejerKernel
  rw [Finset.mul_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  have hprod :
      ∑ p ∈ Finset.range m ×ˢ Finset.range m,
        Complex.exp (Complex.I * (p.1 : ℂ) * (θ : ℂ)) *
        Complex.exp (-Complex.I * (p.2 : ℂ) * (θ : ℂ)) =
      ∑ p ∈ Finset.range m ×ˢ Finset.range m,
        Complex.exp (Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hprod]
  have hmaps : ∀ p ∈ Finset.range m ×ˢ Finset.range m,
      ((p.1 : ℤ) - (p.2 : ℤ)) ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1) := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j.natAbs ≤ m := by
    simp only [Finset.mem_Icc] at hj
    omega
  have hinner :
      ∑ p ∈ (Finset.range m ×ˢ Finset.range m).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = j),
        Complex.exp (Complex.I * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) =
      (((Finset.range m ×ˢ Finset.range m).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = j)).card : ℂ) *
        Complex.exp (Complex.I * (j : ℂ) * (θ : ℂ)) := by
    rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hinner]
  have hcard :
      ((Finset.range m ×ˢ Finset.range m).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = j)).card =
        m - j.natAbs := by
    rw [← Finset.card_range (m - j.natAbs)]
    symm
    by_cases hj0 : 0 ≤ j
    · refine Finset.card_bij (fun k _ => (k + j.natAbs, k)) (fun k hk => ?_)
        (fun _ _ _ _ h => (Prod.mk.inj h).2) (fun p hp => ?_)
      · simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_product] at hk ⊢
        omega
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        exact ⟨p.2, Finset.mem_range.mpr (by omega), Prod.ext (by omega) rfl⟩
    · refine Finset.card_bij (fun k _ => (k, k + j.natAbs)) (fun k hk => ?_)
        (fun _ _ _ _ h => (Prod.mk.inj h).1) (fun p hp => ?_)
      · simp only [Finset.mem_range, Finset.mem_filter, Finset.mem_product] at hk ⊢
        omega
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
        exact ⟨p.1, Finset.mem_range.mpr (by omega), Prod.ext rfl (by omega)⟩
  rw [hcard, ← mul_assoc]
  congr 1
  have hj_abs : |(j : ℝ)| = (j.natAbs : ℝ) := by
    rcases Int.natAbs_eq j with h | h <;> rw [h] <;> simp [abs_of_nonneg]
  have hreal : (m : ℝ) * (1 - |(j : ℝ)| / (m : ℝ)) = ((m - j.natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_sub hj_le, hj_abs, mul_sub, mul_one, mul_div_cancel₀ _ hm0]
  exact_mod_cast hreal

/-- Closed-form trigonometric identity for the Fejér kernel:
$K_m(\theta) = \frac{1}{m}\left(\frac{\sin(m\theta/2)}{\sin(\theta/2)}\right)^2$ whenever
$\sin(\theta/2) \ne 0$. -/
theorem fejerKernel_closed_form {m : ℕ} (hm : 0 < m) {θ : ℝ}
    (hθ : Real.sin (θ / 2) ≠ 0) :
    fejerKernel m θ =
      (((Real.sin ((m : ℝ) * θ / 2) / Real.sin (θ / 2)) ^ 2 / (m : ℝ) : ℝ) : ℂ) := by
  have h_prod (x : ℝ) :
      (Complex.exp (Complex.I * (x : ℂ)) - 1) * (Complex.exp (-Complex.I * (x : ℂ)) - 1) =
        4 * ((Real.sin (x / 2) : ℝ) : ℂ) ^ 2 := by
    have h1 : Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * (x : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      simp
    have h2 : Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ)) =
        2 * ((Real.cos x : ℝ) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      have hmul1 : (x : ℂ) * Complex.I = Complex.I * (x : ℂ) := mul_comm _ _
      have hmul2 : -(x : ℂ) * Complex.I = -Complex.I * (x : ℂ) := by ring
      rw [hmul1, hmul2]
      ring
    have h3 : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
      have hc : Real.cos x = Real.cos (2 * (x / 2)) := by congr 1; ring
      rw [hc, Real.cos_two_mul]
      have hsc := Real.sin_sq_add_cos_sq (x / 2)
      linarith
    calc (Complex.exp (Complex.I * (x : ℂ)) - 1) * (Complex.exp (-Complex.I * (x : ℂ)) - 1)
        = Complex.exp (Complex.I * (x : ℂ)) * Complex.exp (-Complex.I * (x : ℂ)) -
          (Complex.exp (Complex.I * (x : ℂ)) + Complex.exp (-Complex.I * (x : ℂ))) + 1 := by ring
      _ = 1 - 2 * ((Real.cos x : ℝ) : ℂ) + 1 := by rw [h1, h2]
      _ = 2 * ((1 - Real.cos x : ℝ) : ℂ) := by push_cast; ring
      _ = 2 * ((2 * Real.sin (x / 2) ^ 2 : ℝ) : ℂ) := by rw [h3]
      _ = 4 * ((Real.sin (x / 2) : ℝ) : ℂ) ^ 2 := by push_cast; ring
  have hgeom := fejerKernel_eq_mul_geom_sums hm θ
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  set w : ℂ := Complex.exp (-Complex.I * (θ : ℂ))
  have hsum1 : (∑ r ∈ Finset.range m, Complex.exp (Complex.I * (r : ℂ) * (θ : ℂ))) =
      ∑ r ∈ Finset.range m, z ^ r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Complex.exp_natCast_mul]
    congr 1; ring
  have hsum2 : (∑ s ∈ Finset.range m, Complex.exp (-Complex.I * (s : ℂ) * (θ : ℂ))) =
      ∑ s ∈ Finset.range m, w ^ s := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Complex.exp_natCast_mul]
    congr 1; ring
  rw [hsum1, hsum2] at hgeom
  have hmul : (m : ℂ) * fejerKernel m θ * ((z - 1) * (w - 1)) = (z ^ m - 1) * (w ^ m - 1) := by
    calc (m : ℂ) * fejerKernel m θ * ((z - 1) * (w - 1))
        = ((∑ r ∈ Finset.range m, z ^ r) * (z - 1)) *
          ((∑ s ∈ Finset.range m, w ^ s) * (w - 1)) := by rw [hgeom]; ring
      _ = (z ^ m - 1) * (w ^ m - 1) := by rw [geom_sum_mul, geom_sum_mul]
  have hzm : z ^ m = Complex.exp (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ)) := by
    rw [← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  have hwm : w ^ m = Complex.exp (-Complex.I * (((m : ℝ) * θ : ℝ) : ℂ)) := by
    rw [← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  rw [hzm, hwm, h_prod θ, h_prod ((m : ℝ) * θ)] at hmul
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  have hs_ne : ((Real.sin (θ / 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ
  simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  field_simp [hm_ne, hs_ne]
  linear_combination hmul / 4

/-- Evaluation of the Fejér kernel at a Fejér–Riesz node:
$K_m(t_k) = 2m w_k = \frac{1}{2m \sin^2(t_k / 2)}$. -/
lemma fejerKernel_at_fejerRieszNode {m : ℕ} (hm : 0 < m) (k : Fin (2 * m)) :
    fejerKernel m (fejerRieszNode m k) =
      ((2 * (m : ℝ) * fejerRieszWeight m k : ℝ) : ℂ) := by
  have hs : Real.sin (fejerRieszNode m k / 2) ≠ 0 :=
    ne_of_gt (sin_half_fejerRieszNode_pos hm k)
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  rw [fejerKernel_closed_form hm hs]
  congr 1
  rw [div_pow, sin_sq_half_mul_fejerRieszNode hm k, fejerRieszWeight]
  field_simp
  ring

/-- Discrete orthogonality at the Fejér–Riesz nodes: if $2m \nmid j$, then
$\sum_{k=0}^{2m-1} e^{ij t_k} = 0$. -/
lemma sum_exp_fejerRieszNode_of_not_dvd {m : ℕ} (hm : 0 < m) {j : ℤ}
    (hj : ¬ ((2 * (m : ℤ)) ∣ j)) :
    ∑ k : Fin (2 * m), Complex.exp (Complex.I * (j : ℂ) * (fejerRieszNode m k : ℂ)) = 0 := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  set ζ : ℂ := Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ)) with hζ_def
  set c : ℂ := Complex.exp (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (2 * (m : ℂ))) with hc_def
  have hterm : ∀ k : Fin (2 * m),
      Complex.exp (Complex.I * (j : ℂ) * (fejerRieszNode m k : ℂ)) = c * ζ ^ (k : ℕ) := by
    intro k
    rw [hc_def, hζ_def, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    unfold fejerRieszNode
    push_cast
    field_simp [hm_ne]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k)]
  have hζ_pow : ζ ^ (2 * m) = 1 := by
    rw [hζ_def, ← Complex.exp_natCast_mul]
    have harg : ((2 * m : ℕ) : ℂ) * (Complex.I * (j : ℂ) * (Real.pi : ℂ) / (m : ℂ)) =
        (j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      field_simp [hm_ne]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I j
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [hζ_def, Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hEq : (j : ℂ) = ((2 * (m : ℤ) * n : ℤ) : ℂ) := by
      have h1' : Complex.I * (j : ℂ) * (Real.pi : ℂ) =
          (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by
        exact (div_eq_iff hm_ne).mp hn
      have h2' : ((j : ℂ) - ((2 * (m : ℤ) * n : ℤ) : ℂ)) * ((Real.pi : ℂ) * Complex.I) = 0 := by
        push_cast
        linear_combination h1'
      have h3' : (Real.pi : ℂ) * Complex.I ≠ 0 := mul_ne_zero hpi hI
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2').resolve_right h3')
    have hj_eq : j = 2 * (m : ℤ) * n := Int.cast_injective hEq
    exact hj ⟨n, hj_eq⟩
  have hsum : ∑ k ∈ Finset.range (2 * m), ζ ^ k = 0 := by
    have hmul := geom_sum_mul ζ (2 * m)
    rw [hζ_pow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)
  rw [hsum, mul_zero]

/-- Discrete exponential sum at the Fejér–Riesz nodes for multiples of $2m$:
$\sum_{k=0}^{2m-1} e^{i (2mq) t_k} = 2m (-1)^q$. -/
lemma sum_exp_fejerRieszNode_of_mul {m : ℕ} (hm : 0 < m) (q : ℤ) :
    ∑ k : Fin (2 * m),
      Complex.exp (Complex.I * ((2 * (m : ℤ) * q : ℤ) : ℂ) * (fejerRieszNode m k : ℂ)) =
      (2 * (m : ℂ)) * (-1 : ℂ) ^ q := by
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hterm : ∀ k : Fin (2 * m),
      Complex.exp (Complex.I * ((2 * (m : ℤ) * q : ℤ) : ℂ) * (fejerRieszNode m k : ℂ)) =
        (-1 : ℂ) ^ q := by
    intro k
    have hexp :
        Complex.I * ((2 * (m : ℤ) * q : ℤ) : ℂ) * (fejerRieszNode m k : ℂ) =
          (q : ℂ) * (Real.pi * Complex.I) +
            ((q * (k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      unfold fejerRieszNode
      push_cast
      field_simp [hmC]
      ring
    rw [hexp, Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_pi_mul_I,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat]

private lemma int_not_dvd_of_abs_lt {d x : ℤ} (hx0 : x ≠ 0) (habs : |x| < d) : ¬ d ∣ x :=
  fun hd => not_le_of_gt habs (Int.le_of_dvd (abs_pos.mpr hx0) ((dvd_abs ..).mpr hd))

/-- The Fejér–Riesz weights form a probability distribution on $\mathrm{Fin}(2m)$:
$\sum_{k=0}^{2m-1} w_k = 1$. -/
theorem sum_fejerRieszWeight {m : ℕ} (hm : 0 < m) :
    ∑ k : Fin (2 * m), fejerRieszWeight m k = 1 := by
  have hsum : ∑ k : Fin (2 * m), fejerKernel m (fejerRieszNode m k) = (2 * (m : ℂ)) := by
    simp_rw [fejerKernel]
    rw [Finset.sum_comm]
    have hzero : (0 : ℤ) ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1) :=
      Finset.mem_Icc.mpr (by omega)
    rw [Finset.sum_eq_single (0 : ℤ)]
    · simp [Nat.cast_mul]
    · intro j hj hne
      rw [Finset.mem_Icc] at hj
      rw [← Finset.mul_sum, sum_exp_fejerRieszNode_of_not_dvd hm
        (int_not_dvd_of_abs_lt hne (abs_lt.mpr (by omega))), mul_zero]
    · exact fun h0 => absurd hzero h0
  have hreal : 2 * (m : ℝ) * ∑ k : Fin (2 * m), fejerRieszWeight m k = 2 * (m : ℝ) := by
    apply Complex.ofReal_injective
    calc
      ((2 * (m : ℝ) * ∑ k : Fin (2 * m), fejerRieszWeight m k : ℝ) : ℂ)
          = ∑ k : Fin (2 * m), ((2 * (m : ℝ) * fejerRieszWeight m k : ℝ) : ℂ) := by
            rw [Finset.mul_sum]; push_cast; rfl
      _ = ∑ k : Fin (2 * m), fejerKernel m (fejerRieszNode m k) :=
            Finset.sum_congr rfl fun k _ => (fejerKernel_at_fejerRieszNode hm k).symm
      _ = 2 * (m : ℂ) := hsum
      _ = ((2 * (m : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  exact mul_left_cancel₀ hm_pos.ne' (hreal.trans (mul_one _).symm)

/-- Equivalent trigonometric sum identity:
$\sum_{k=0}^{2m-1} \frac{1}{\sin^2(t_k / 2)} = 4m^2$. -/
lemma sum_inv_sin_sq_half_fejerRieszNode {m : ℕ} (hm : 0 < m) :
    ∑ k : Fin (2 * m), 1 / (Real.sin (fejerRieszNode m k / 2)) ^ 2 = 4 * (m : ℝ) ^ 2 := by
  have h := sum_fejerRieszWeight hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  calc
    ∑ k : Fin (2 * m), 1 / (Real.sin (fejerRieszNode m k / 2)) ^ 2
        = ∑ k : Fin (2 * m), (4 * (m : ℝ) ^ 2) * fejerRieszWeight m k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hs : Real.sin (fejerRieszNode m k / 2) ≠ 0 :=
            (sin_half_fejerRieszNode_pos hm k).ne'
          unfold fejerRieszWeight
          field_simp
    _ = (4 * (m : ℝ) ^ 2) * ∑ k : Fin (2 * m), fejerRieszWeight m k := by
          rw [Finset.mul_sum]
    _ = 4 * (m : ℝ) ^ 2 := by
          rw [h, mul_one]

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
  unfold trigPoly trigPolyDeriv
  refine HasDerivAt.fun_sum fun n _ ↦ ?_
  have h1 : HasDerivAt (fun t : ℝ ↦ Complex.I * (n : ℂ) * (t : ℂ))
      (Complex.I * (n : ℂ)) θ := by
    simpa using ((hasDerivAt_id θ).ofReal_comp).const_mul (Complex.I * (n : ℂ))
  have h2 := (h1.cexp).const_mul (c n)
  convert h2 using 1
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
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hm)
  have hm_int : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
  have hnb : -(m : ℤ) ≤ n ∧ n ≤ (m : ℤ) := abs_le.mp hn
  apply mul_left_cancel₀ (show (4 * Complex.I : ℂ) ≠ 0 by simp)
  have h_rhs : 4 * Complex.I * (Complex.I * (n : ℂ)) = -4 * (n : ℂ) := by
    linear_combination 4 * (n : ℂ) * Complex.I_sq
  rw [h_rhs, ← mul_assoc, Finset.mul_sum]
  have h_step1 :
      ∑ k : Fin (2 * m),
        4 * Complex.I * (m : ℂ) *
          ((((-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k : ℝ) : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * (fejerRieszNode m k : ℂ))) =
      ∑ k : Fin (2 * m),
        (Complex.exp (Complex.I * (m : ℂ) * (fejerRieszNode m k : ℂ)) -
          Complex.exp (-Complex.I * (m : ℂ) * (fejerRieszNode m k : ℂ))) *
          fejerKernel m (fejerRieszNode m k) *
          Complex.exp (Complex.I * (n : ℂ) * (fejerRieszNode m k : ℂ)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsin : 2 * Complex.I * (((-1 : ℝ) ^ (k : ℕ) : ℝ) : ℂ) =
        Complex.exp (Complex.I * (m : ℂ) * (fejerRieszNode m k : ℂ)) -
          Complex.exp (-Complex.I * (m : ℂ) * (fejerRieszNode m k : ℂ)) := by
      rw [← sin_mul_fejerRieszNode hm k, Complex.ofReal_sin, Complex.sin]
      have h1 : Complex.I * (m : ℂ) * (fejerRieszNode m k : ℂ) =
          (((m : ℝ) * fejerRieszNode m k : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have h2 : -Complex.I * (m : ℂ) * (fejerRieszNode m k : ℂ) =
          -(((m : ℝ) * fejerRieszNode m k : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [h1, h2]
      linear_combination
        (Complex.exp (-(((m : ℝ) * fejerRieszNode m k : ℝ) : ℂ) * Complex.I) -
          Complex.exp ((((m : ℝ) * fejerRieszNode m k : ℝ) : ℂ) * Complex.I)) * Complex.I_sq
    have hker : fejerKernel m (fejerRieszNode m k) =
        2 * (m : ℂ) * (fejerRieszWeight m k : ℂ) := by
      rw [fejerKernel_at_fejerRieszNode hm k]
      push_cast
      ring
    rw [Complex.ofReal_mul, hker]
    linear_combination (2 * (m : ℂ) * (fejerRieszWeight m k : ℂ) *
      Complex.exp (Complex.I * (n : ℂ) * (fejerRieszNode m k : ℂ))) * hsin
  rw [h_step1]
  have h_step2 :
      ∑ k : Fin (2 * m),
        (Complex.exp (Complex.I * (m : ℂ) * (fejerRieszNode m k : ℂ)) -
          Complex.exp (-Complex.I * (m : ℂ) * (fejerRieszNode m k : ℂ))) *
          fejerKernel m (fejerRieszNode m k) *
          Complex.exp (Complex.I * (n : ℂ) * (fejerRieszNode m k : ℂ)) =
      (∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
        ((1 - (|j| : ℝ) / (m : ℝ) : ℝ) : ℂ) *
          ∑ k : Fin (2 * m),
            Complex.exp (Complex.I * ((j + n + m : ℤ) : ℂ) * (fejerRieszNode m k : ℂ))) -
      (∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
        ((1 - (|j| : ℝ) / (m : ℝ) : ℝ) : ℂ) *
          ∑ k : Fin (2 * m),
            Complex.exp (Complex.I * ((j + n - m : ℤ) : ℂ) * (fejerRieszNode m k : ℂ))) := by
    rw [← Finset.sum_sub_distrib]
    have h_inner : ∀ k : Fin (2 * m),
        (Complex.exp (Complex.I * (m : ℂ) * (fejerRieszNode m k : ℂ)) -
          Complex.exp (-Complex.I * (m : ℂ) * (fejerRieszNode m k : ℂ))) *
          fejerKernel m (fejerRieszNode m k) *
          Complex.exp (Complex.I * (n : ℂ) * (fejerRieszNode m k : ℂ)) =
        ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
          ((1 - (|j| : ℝ) / (m : ℝ) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((j + n + m : ℤ) : ℂ) * (fejerRieszNode m k : ℂ)) -
              Complex.exp (Complex.I * ((j + n - m : ℤ) : ℂ) * (fejerRieszNode m k : ℂ))) := by
      intro k
      unfold fejerKernel
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp1 :
          Complex.exp (Complex.I * (m : ℂ) * (fejerRieszNode m k : ℂ)) *
            Complex.exp (Complex.I * (j : ℂ) * (fejerRieszNode m k : ℂ)) *
            Complex.exp (Complex.I * (n : ℂ) * (fejerRieszNode m k : ℂ)) =
          Complex.exp (Complex.I * ((j + n + m : ℤ) : ℂ) * (fejerRieszNode m k : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hexp2 :
          Complex.exp (-Complex.I * (m : ℂ) * (fejerRieszNode m k : ℂ)) *
            Complex.exp (Complex.I * (j : ℂ) * (fejerRieszNode m k : ℂ)) *
            Complex.exp (Complex.I * (n : ℂ) * (fejerRieszNode m k : ℂ)) =
          Complex.exp (Complex.I * ((j + n - m : ℤ) : ℂ) * (fejerRieszNode m k : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        (Complex.exp (Complex.I * (m : ℂ) * (fejerRieszNode m k : ℂ)) -
            Complex.exp (-Complex.I * (m : ℂ) * (fejerRieszNode m k : ℂ))) *
            (((1 - (|j| : ℝ) / (m : ℝ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (j : ℂ) * (fejerRieszNode m k : ℂ))) *
            Complex.exp (Complex.I * (n : ℂ) * (fejerRieszNode m k : ℂ))
          = ((1 - (|j| : ℝ) / (m : ℝ) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (m : ℂ) * (fejerRieszNode m k : ℂ)) *
                Complex.exp (Complex.I * (j : ℂ) * (fejerRieszNode m k : ℂ)) *
                Complex.exp (Complex.I * (n : ℂ) * (fejerRieszNode m k : ℂ)) -
               Complex.exp (-Complex.I * (m : ℂ) * (fejerRieszNode m k : ℂ)) *
                Complex.exp (Complex.I * (j : ℂ) * (fejerRieszNode m k : ℂ)) *
                Complex.exp (Complex.I * (n : ℂ) * (fejerRieszNode m k : ℂ))) := by ring
        _ = ((1 - (|j| : ℝ) / (m : ℝ) : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((j + n + m : ℤ) : ℂ) * (fejerRieszNode m k : ℂ)) -
                Complex.exp (Complex.I * ((j + n - m : ℤ) : ℂ) * (fejerRieszNode m k : ℂ))) := by
          rw [hexp1, hexp2]
    simp_rw [h_inner]
    rw [Finset.sum_comm]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h_step2]
  have hmul_w (a : ℂ) : (1 - a / (m : ℂ)) * (2 * (m : ℂ)) = 2 * ((m : ℂ) - a) := by
    rw [sub_mul, one_mul, mul_comm (2 : ℂ), ← mul_assoc, div_mul_cancel₀ _ hm_ne]
    ring
  have h_single (s j₀ q : ℤ) (hj₀ : j₀ ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1))
      (heq : j₀ + n + s = 2 * (m : ℤ) * q) :
      ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
        ((1 - (|j| : ℝ) / (m : ℝ) : ℝ) : ℂ) *
          ∑ k : Fin (2 * m),
            Complex.exp (Complex.I * ((j + n + s : ℤ) : ℂ) * (fejerRieszNode m k : ℂ)) =
        ((1 - (|j₀| : ℝ) / (m : ℝ) : ℝ) : ℂ) * (2 * (m : ℤ) * (-1 : ℂ) ^ q) := by
    rw [Finset.sum_eq_single j₀]
    · rw [heq, sum_exp_fejerRieszNode_of_mul hm q]; push_cast; ring
    · intro j hj hne
      rw [Finset.mem_Icc] at hj hj₀
      have hndvd : ¬ ((2 * (m : ℤ)) ∣ (j + n + s)) := by
        rintro ⟨q', hq'⟩
        exact int_not_dvd_of_abs_lt (d := 2 * (m : ℤ)) (sub_ne_zero.mpr hne)
          (abs_lt.mpr (by omega)) ⟨q' - q, by linarith only [heq, hq']⟩
      rw [sum_exp_fejerRieszNode_of_not_dvd hm hndvd, mul_zero]
    · exact fun hnot => absurd hj₀ hnot
  have h_shift (s q_neg q_pos : ℤ) (hqn : (-n - (m : ℤ)) + n + s = 2 * (m : ℤ) * q_neg)
      (hqp : ((m : ℤ) - n) + n + s = 2 * (m : ℤ) * q_pos)
      (hs : s = (m : ℤ) ∨ s = -(m : ℤ)) :
      ∑ j ∈ Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1),
        ((1 - (|j| : ℝ) / (m : ℝ) : ℝ) : ℂ) *
          ∑ k : Fin (2 * m),
            Complex.exp (Complex.I * ((j + n + s : ℤ) : ℂ) * (fejerRieszNode m k : ℂ)) =
        if n < 0 then -2 * (n : ℂ) * (-1 : ℂ) ^ q_neg
        else if n = 0 then 0
        else 2 * (n : ℂ) * (-1 : ℂ) ^ q_pos := by
    split_ifs with hn_neg hn_zero
    · rw [h_single s (-n - (m : ℤ)) q_neg (Finset.mem_Icc.mpr (by omega)) hqn]
      have habs : |-n - (m : ℤ)| = n + (m : ℤ) := by
        rw [show -n - (m : ℤ) = -(n + (m : ℤ)) by ring, abs_neg, abs_of_nonneg (by omega)]
      rw [← Int.cast_abs, habs]
      push_cast
      rw [← mul_assoc, hmul_w]
      ring
    · refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hndvd : ¬ ((2 * (m : ℤ)) ∣ (j + n + s)) :=
        int_not_dvd_of_abs_lt (by omega) (abs_lt.mpr (by omega))
      rw [sum_exp_fejerRieszNode_of_not_dvd hm hndvd, mul_zero]
    · rw [h_single s ((m : ℤ) - n) q_pos (Finset.mem_Icc.mpr (by omega)) hqp,
        ← Int.cast_abs, abs_of_nonneg (by omega : 0 ≤ (m : ℤ) - n)]
      push_cast
      rw [← mul_assoc, hmul_w]
      ring
  have h_plus := h_shift (m : ℤ) 0 1 (by omega) (by omega) (Or.inl rfl)
  have h_minus := h_shift (-(m : ℤ)) (-1) 0 (by omega) (by omega) (Or.inr rfl)
  simp only [← sub_eq_add_neg (b := (m : ℤ))] at h_minus
  rw [h_plus, h_minus]
  split_ifs with h1 h2
  · norm_num; ring
  · simp [h2]
  · norm_num; ring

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
  rw [Finset.mem_Icc] at hn
  have hmode := riesz_mode_identity hm (abs_le.mpr hn)
  calc
    Complex.I * (n : ℂ) * c n * Complex.exp (Complex.I * (n : ℂ) * ((0 : ℝ) : ℂ))
      = (Complex.I * (n : ℂ)) * c n := by simp
    _ = ((m : ℂ) * ∑ k : Fin (2 * m),
          (((-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k : ℝ) : ℂ) *
            Complex.exp (Complex.I * (n : ℂ) * (fejerRieszNode m k : ℂ))) * c n := by
          rw [hmode]
    _ = ∑ k : Fin (2 * m),
          (m : ℂ) * ((((-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k : ℝ) : ℂ) *
            (c n * Complex.exp (Complex.I * (n : ℂ) * (fejerRieszNode m k : ℂ)))) := by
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
  unfold fejerRieszWeight
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hs0 : (Real.sin (fejerRieszNode m k / 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sin_half_fejerRieszNode_pos hm k).ne'
  push_cast
  field_simp

/-- Exact Riesz interpolation formula at an arbitrary point $\theta \in \mathbb{R}$:
$P'(\theta) = m \sum_{k=0}^{2m-1} (-1)^k w_k P(\theta + t_k)$. -/
theorem riesz_interpolation {m : ℕ} (hm : 0 < m) (c : ℤ → ℂ) (θ : ℝ) :
    deriv (trigPoly m c) θ =
      (m : ℂ) * ∑ k : Fin (2 * m),
        (((-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k : ℝ) : ℂ) *
          trigPoly m c (θ + fejerRieszNode m k) := by
  let c' : ℤ → ℂ := fun n => c n * Complex.exp (Complex.I * (n : ℂ) * (θ : ℂ))
  have hshift : ∀ u : ℝ, trigPoly m c (θ + u) = trigPoly m c' u := by
    intro u
    unfold trigPoly
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [c', Complex.ofReal_add, mul_add, Complex.exp_add]
    ring
  have hderiv : deriv (trigPoly m c) θ = deriv (trigPoly m c') 0 := by
    rw [deriv_trigPoly, deriv_trigPoly]
    unfold trigPolyDeriv
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [c', Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    ring
  rw [hderiv, riesz_interpolation_zero hm c']
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hshift]

/-- Discrete Bernstein derivative inequality at $0$: if $\|P(t_k)\| \le M$ at all $2m$
Fejér–Riesz nodes, then $\|P'(0)\| \le m M$. -/
theorem bernstein_ineq_zero {m : ℕ} (hm : 0 < m) (c : ℤ → ℂ) {M : ℝ}
    (hM : ∀ k : Fin (2 * m), ‖trigPoly m c (fejerRieszNode m k)‖ ≤ M) :
    ‖deriv (trigPoly m c) 0‖ ≤ (m : ℝ) * M := by
  rw [riesz_interpolation_zero hm c, norm_mul, Complex.norm_natCast]
  calc
    (m : ℝ) *
        ‖∑ k : Fin (2 * m),
          (((-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k : ℝ) : ℂ) *
            trigPoly m c (fejerRieszNode m k)‖
      ≤ (m : ℝ) *
          ∑ k : Fin (2 * m),
            ‖(((-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k : ℝ) : ℂ) *
              trigPoly m c (fejerRieszNode m k)‖ := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ (m : ℝ) * ∑ k : Fin (2 * m), fejerRieszWeight m k * M := by
        gcongr with k _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_of_pos (fejerRieszWeight_pos hm k)]
        exact mul_le_mul_of_nonneg_left (hM k) (fejerRieszWeight_pos hm k).le
    _ = (m : ℝ) * M := by
        rw [← Finset.sum_mul, sum_fejerRieszWeight hm, one_mul]

/-- Bernstein's derivative inequality at an arbitrary point $\theta \in \mathbb{R}$:
if $\|P(x)\| \le M$ for all $x \in \mathbb{R}$, then $\|P'(\theta)\| \le m M$. -/
theorem bernstein_ineq {m : ℕ} (hm : 0 < m) (c : ℤ → ℂ) (θ : ℝ) {M : ℝ}
    (hM : ∀ x : ℝ, ‖trigPoly m c x‖ ≤ M) :
    ‖deriv (trigPoly m c) θ‖ ≤ (m : ℝ) * M := by
  rw [riesz_interpolation hm c θ, norm_mul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
  calc
    ‖∑ k : Fin (2 * m),
        (((-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k : ℝ) : ℂ) *
          trigPoly m c (θ + fejerRieszNode m k)‖
      ≤ ∑ k : Fin (2 * m),
          ‖(((-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k : ℝ) : ℂ) *
            trigPoly m c (θ + fejerRieszNode m k)‖ := norm_sum_le _ _
    _ ≤ ∑ k : Fin (2 * m), fejerRieszWeight m k * M := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_of_pos (fejerRieszWeight_pos hm k)]
        exact mul_le_mul_of_nonneg_left (hM _) (fejerRieszWeight_pos hm k).le
    _ = (∑ k : Fin (2 * m), fejerRieszWeight m k) * M := by
        rw [← Finset.sum_mul]
    _ = M := by
        rw [sum_fejerRieszWeight hm, one_mul]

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
  | zero =>
    simp [realTrigPoly, trigPoly]
  | succ m ih =>
    have h1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1' : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]; omega
    have h2 : Finset.Icc (-(↑(m + 1) : ℤ)) (↑(m + 1) : ℤ) =
        insert (↑(m + 1) : ℤ) (insert (-(↑(m + 1) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2a : (↑(m + 1) : ℤ) ∉ insert (-(↑(m + 1) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have h2b : (-(↑(m + 1) : ℤ)) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have h_lhs : (realTrigPoly (m + 1) a b θ : ℂ) =
        (realTrigPoly m a b θ : ℂ) +
          ((a (m + 1) : ℂ) * Complex.cos (((m + 1 : ℕ) : ℂ) * (θ : ℂ)) +
            (b (m + 1) : ℂ) * Complex.sin (((m + 1 : ℕ) : ℂ) * (θ : ℂ))) := by
      unfold realTrigPoly
      rw [h1, Finset.sum_insert h1']
      push_cast
      ring
    rw [h_lhs, ih]
    unfold trigPoly
    rw [h2, Finset.sum_insert h2a, Finset.sum_insert h2b]
    have hpos : (0 : ℤ) < (↑(m + 1) : ℤ) := by omega
    have hne1 : (↑(m + 1) : ℤ) ≠ 0 := by omega
    have hne2 : -(↑(m + 1) : ℤ) ≠ 0 := by omega
    have hnotpos : ¬ ((0 : ℤ) < -(↑(m + 1) : ℤ)) := by omega
    simp only [hne1, hne2, hpos, hnotpos, ↓reduceIte, Int.natAbs_natCast, Int.natAbs_neg]
    rw [Complex.cos, Complex.sin]
    have hexp1 : ((↑(m + 1) : ℂ) * (θ : ℂ)) * Complex.I =
        Complex.I * ((↑(m + 1) : ℤ) : ℂ) * (θ : ℂ) := by
      push_cast; ring
    have hexp2 : -(((↑(m + 1) : ℂ) * (θ : ℂ))) * Complex.I =
        Complex.I * ((-(↑(m + 1) : ℤ) : ℤ) : ℂ) * (θ : ℂ) := by
      push_cast; ring
    rw [hexp1, hexp2]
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
  have hderiv : HasDerivAt (realTrigPoly m a b) (Complex.reCLM (trigPolyDeriv m c 0)) 0 := by
    rw [hre]
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_trigPoly m c 0)
  rw [hderiv.deriv, Complex.reCLM_apply, ← deriv_trigPoly, riesz_interpolation_zero hm c]
  have hrhs : (m : ℂ) * ∑ k : Fin (2 * m),
      (((-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k : ℝ) : ℂ) *
        trigPoly m c (fejerRieszNode m k) =
    (((m : ℝ) * ∑ k : Fin (2 * m),
      (-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k *
        realTrigPoly m a b (fejerRieszNode m k) : ℝ) : ℂ) := by
    simp_rw [← hc]
    push_cast
    rfl
  rw [hrhs, Complex.ofReal_re]

/-- Bernstein's derivative inequality for real trigonometric polynomials at $0$:
$|P'(0)| \le m M$ whenever $|P(x)| \le M$ for all $x \in \mathbb{R}$. -/
theorem bernstein_ineq_real_zero {m : ℕ} (hm : 0 < m) (a b : ℕ → ℝ) {M : ℝ}
    (hM : ∀ x : ℝ, |realTrigPoly m a b x| ≤ M) :
    |deriv (realTrigPoly m a b) 0| ≤ (m : ℝ) * M := by
  rw [riesz_interpolation_real_zero hm a b, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg m)
  calc
    |∑ k : Fin (2 * m),
        (-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k *
          realTrigPoly m a b (fejerRieszNode m k)|
      ≤ ∑ k : Fin (2 * m),
          |(-1 : ℝ) ^ (k : ℕ) * fejerRieszWeight m k *
            realTrigPoly m a b (fejerRieszNode m k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (2 * m), fejerRieszWeight m k * M := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (fejerRieszWeight_pos hm k)]
        exact mul_le_mul_of_nonneg_left (hM _) (le_of_lt (fejerRieszWeight_pos hm k))
    _ = (∑ k : Fin (2 * m), fejerRieszWeight m k) * M := by
        rw [← Finset.sum_mul]
    _ = M := by
        rw [sum_fejerRieszWeight hm, one_mul]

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
  have hsum :
      ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
        ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
          Complex.exp (Complex.I * ∑ r : Fin d, (α r : ℂ) * (mvFejerRieszNode deg k r : ℂ)) =
      ∏ r : Fin d, ∑ j : Fin (2 * deg r),
        (((-1 : ℝ) ^ (j : ℕ) * fejerRieszWeight (deg r) j : ℝ) : ℂ) *
          Complex.exp (Complex.I * (α r : ℂ) * (fejerRieszNode (deg r) j : ℂ)) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [mvFejerRieszSign, mvFejerRieszWeight, mvFejerRieszNode,
      Finset.mul_sum, Complex.exp_sum]
    push_cast
    simp only [Finset.prod_mul_distrib, mul_assoc]
  rw [hsum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun r _ => ?_)
  exact riesz_mode_identity (hdeg r) (hα r)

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
  dsimp only
  rw [Finset.mul_sum]
  have hswap :
      (∑ k : (∀ r : Fin d, Fin (2 * deg r)),
        (∏ r : Fin d, (deg r : ℂ)) *
          (((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
            ∑ α ∈ multiIndexBox deg,
              c α * Complex.exp (Complex.I * ∑ r : Fin d, (α r : ℂ) * ((θ r
                  + mvFejerRieszNode deg k r : ℝ) : ℂ)))) =
      ∑ α ∈ multiIndexBox deg,
        ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
          (∏ r : Fin d, (deg r : ℂ)) *
            (((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
              (c α * Complex.exp (Complex.I * ∑ r : Fin d, (α r : ℂ) * ((θ r
                  + mvFejerRieszNode deg k r : ℝ) : ℂ)))) := by
    sum_ring
  rw [hswap]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hα' : ∀ r, |α r| ≤ (deg r : ℤ) := fun r =>
    abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hα r))
  have hmode := mv_riesz_mode_identity hdeg hα'
  have hexp : ∀ k : (∀ r : Fin d, Fin (2 * deg r)),
      Complex.exp (Complex.I * ∑ r : Fin d, (α r : ℂ) * ((θ r
          + mvFejerRieszNode deg k r : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ∑ r : Fin d, (α r : ℂ) * (θ r : ℂ)) *
          Complex.exp (Complex.I * ∑ r : Fin d, (α r : ℂ) * (mvFejerRieszNode deg k r : ℂ)) := by
    intro k
    rw [← Complex.exp_add]
    congr 1
    push_cast
    sum_ring
  trans ((∏ r : Fin d, (deg r : ℂ)) *
      ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
        ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
          Complex.exp (Complex.I * ∑ r : Fin d, (α r : ℂ) * (mvFejerRieszNode deg k r : ℂ))) *
      c α * Complex.exp (Complex.I * ∑ r : Fin d, (α r : ℂ) * (θ r : ℂ))
  · rw [hmode]
  · sum_ring [hexp]

/-- Multivariate $d$-variate Riesz–Bernstein inequality:
$\|\partial_1 \cdots \partial_d P(\theta)\| \le \left(\prod_{r=1}^d m_r\right) M$ whenever
$\|P(y)\| \le M$ for all $y \in \mathbb{R}^d$. -/
theorem mv_riesz_bernstein_ineq {d : ℕ} {deg : Fin d → ℕ}
    (c : (Fin d → ℤ) → ℂ) (θ : Fin d → ℝ) {M : ℝ}
    (hM : ∀ y : Fin d → ℝ, ‖mvTrigPoly deg c y‖ ≤ M) :
    ‖mvMixedDeriv deg c θ‖ ≤ (∏ r : Fin d, (deg r : ℝ)) * M := by
  by_cases hdeg : ∀ r, 0 < deg r
  swap
  · push Not at hdeg
    obtain ⟨r₀, hr₀⟩ := hdeg
    have hr₀' : deg r₀ = 0 := Nat.eq_zero_of_le_zero hr₀
    have hderiv : mvMixedDeriv deg c θ = 0 := Finset.sum_eq_zero fun α hα => by
      have hmem : α r₀ ∈ Finset.Icc (-(deg r₀ : ℤ)) (deg r₀ : ℤ) :=
        (Fintype.mem_piFinset.mp hα) r₀
      have hα0 : α r₀ = 0 := by simpa [hr₀'] using hmem
      have hprod0 : (∏ r : Fin d, Complex.I * (α r : ℂ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hα0])
      simp [hprod0]
    rw [hderiv, norm_zero, Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp [hr₀']), zero_mul]
  rw [mv_riesz_interpolation hdeg c θ, norm_mul]
  have hprod : ‖∏ r : Fin d, (deg r : ℂ)‖ = ∏ r : Fin d, (deg r : ℝ) := by
    rw [norm_prod]
    exact Finset.prod_congr rfl fun r _ => Complex.norm_natCast (deg r)
  rw [hprod]
  have hsum :
      ‖∑ k : (∀ r : Fin d, Fin (2 * deg r)),
          ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
            mvTrigPoly deg c (fun r => θ r + mvFejerRieszNode deg k r)‖ ≤ M := by
    calc
      ‖∑ k : (∀ r : Fin d, Fin (2 * deg r)),
          ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
            mvTrigPoly deg c (fun r => θ r + mvFejerRieszNode deg k r)‖
        ≤ ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
            ‖((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
              mvTrigPoly deg c (fun r => θ r + mvFejerRieszNode deg k r)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : (∀ r : Fin d, Fin (2 * deg r)), mvFejerRieszWeight deg k * M := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have hsign : |mvFejerRieszSign deg k| = 1 := by
            simp [mvFejerRieszSign, Finset.abs_prod]
          have hw : 0 < mvFejerRieszWeight deg k := mvFejerRieszWeight_pos hdeg k
          rw [hsign, one_mul, abs_of_pos hw]
          exact mul_le_mul_of_nonneg_left (hM _) hw.le
      _ = (∑ k : (∀ r : Fin d, Fin (2 * deg r)), mvFejerRieszWeight deg k) * M := by
          rw [Finset.sum_mul]
      _ = M := by
          rw [sum_mvFejerRieszWeight hdeg, one_mul]
  exact mul_le_mul_of_nonneg_left hsum (Finset.prod_nonneg fun r _ => Nat.cast_nonneg _)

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
  apply hB.ne_zero r
  funext j
  have hj : j ∉ B r := fun hj => h ⟨j, hj⟩
  simp [blockIndicatorZMod2, hj]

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
  rw [Finset.sum_eq_single r] at h
  · simpa [hj] using h
  · intro s _ hsr
    have hnot : j ∉ B s := Finset.disjoint_left.mp (hdisj hsr.symm) hj
    simp [hnot]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

/-- Joint $\mathbb{F}_2$-independence of blocks implies $\mathbb{Z}$-linear independence
of their integer indicator vectors. -/
lemma JointlyF2Independent.linearIndependent_int {d n : ℕ} {B : Fin d → Finset (Fin n)}
    (hB : JointlyF2Independent B) :
    LinearIndependent ℤ (fun r (j : Fin n) => if j ∈ B r then (1 : ℤ) else 0) := by
  rw [Fintype.linearIndependent_iff]
  suffices ∀ (N : ℕ) (c : Fin d → ℤ), ∑ r, (c r).natAbs = N →
      (∑ r, c r • fun (j : Fin n) => if j ∈ B r then (1 : ℤ) else 0) = 0 →
      ∀ r, c r = 0 by
    intro c hc
    exact this _ c rfl hc
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro c hN hc
    by_cases hN0 : N = 0
    · subst hN0
      intro r
      have h0 : (c r).natAbs = 0 :=
        (Finset.sum_eq_zero_iff.mp hN) r (Finset.mem_univ r)
      exact Int.natAbs_eq_zero.mp h0
    · have hc_mod : ∑ r, (c r : ZMod 2) • blockIndicatorZMod2 (B r) = 0 := by
        funext j
        have hcj : ∑ r, c r * (if j ∈ B r then (1 : ℤ) else 0) = 0 := by
          have := congr_fun hc j
          simpa [Finset.sum_apply, smul_eq_mul] using this
        have hcast := congr_arg (Int.cast : ℤ → ZMod 2) hcj
        simpa [blockIndicatorZMod2, Finset.sum_apply, smul_eq_mul, apply_ite] using hcast
      have hdvd : ∀ r, (2 : ℤ) ∣ c r := fun r => by
        have hr : (c r : ZMod 2) = 0 :=
          Fintype.linearIndependent_iff.mp hB (fun r => (c r : ZMod 2)) hc_mod r
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (c r) 2).mp hr
      let c' : Fin d → ℤ := fun r => c r / 2
      have hc_eq : ∀ r, c r = 2 * c' r := fun r => (Int.mul_ediv_cancel' (hdvd r)).symm
      have hc' : (∑ r, c' r • fun (j : Fin n) => if j ∈ B r then (1 : ℤ) else 0) = 0 := by
        funext j
        have hcj : ∑ r, c r * (if j ∈ B r then (1 : ℤ) else 0) = 0 := by
          have := congr_fun hc j
          simpa [Finset.sum_apply, smul_eq_mul] using this
        have h2 : (2 : ℤ) * ∑ r, c' r * (if j ∈ B r then (1 : ℤ) else 0) = 0 := by
          rw [Finset.mul_sum]
          simpa [hc_eq, mul_assoc] using hcj
        have h0 : ∑ r, c' r * (if j ∈ B r then (1 : ℤ) else 0) = 0 :=
          (mul_eq_zero.mp h2).resolve_left (by norm_num)
        simpa [Finset.sum_apply, smul_eq_mul] using h0
      have hN_eq : N = 2 * ∑ r, (c' r).natAbs := by
        rw [← hN, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hc_eq r, Int.natAbs_mul]
        rfl
      have hlt : ∑ r, (c' r).natAbs < N := by omega
      have hc'0 := ih _ hlt c' rfl hc'
      intro r
      rw [hc_eq r, hc'0 r, mul_zero]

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
    have hz_cast : ∀ r : Fin d, (z r : ℚ) = (D : ℚ) * c r := by
      intro r
      have hD_eq : D = (c r).den * ∏ s ∈ Finset.univ.erase r, (c s).den := by
        simpa [D] using
          (Finset.mul_prod_erase Finset.univ (fun s => (c s).den) (Finset.mem_univ r)).symm
      have hden_ne : ((c r).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c r).pos.ne'
      have hcr : ((c r).den : ℚ) * c r = ((c r).num : ℚ) := by
        have h := Rat.num_div_den (c r)
        calc ((c r).den : ℚ) * c r
            = ((c r).num : ℚ) / ((c r).den : ℚ) * ((c r).den : ℚ) := by rw [h, mul_comm]
          _ = ((c r).num : ℚ) := div_mul_cancel₀ _ hden_ne
      simp only [z, hD_eq, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      rw [← hcr]
      ring
    have hz_sum :
        ∑ r : Fin d, z r • (fun j : Fin n => if j ∈ B r then (1 : ℤ) else 0) = 0 := by
      ext j
      have hj : ∑ r : Fin d, c r * vQ r j = 0 := by
        have := congr_fun hc j
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      have hj' : ((∑ r : Fin d, z r * (if j ∈ B r then (1 : ℤ) else 0) : ℤ) : ℚ) = 0 := by
        simp only [Int.cast_sum, Int.cast_mul, apply_ite (Int.cast : ℤ → ℚ), Int.cast_one,
          Int.cast_zero]
        simp_rw [hz_cast, mul_assoc, ← Finset.mul_sum]
        rw [hj, mul_zero]
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using Int.cast_eq_zero.mp hj'
    have hz_zero : ∀ r : Fin d, z r = 0 :=
      Fintype.linearIndependent_iff.mp hB.linearIndependent_int z hz_sum
    intro r
    have hDc : (D : ℚ) * c r = 0 := by
      rw [← hz_cast r, hz_zero r, Int.cast_zero]
    exact (mul_eq_zero.mp hDc).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne')
  let b := Module.Basis.span hvQ
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  obtain ⟨f, hf⟩ := (b.coord r).exists_extend
  let u : Fin n → ℚ := fun j => f (Pi.single j 1)
  have hf_eq : ∀ x : Fin n → ℚ, f x = ∑ j : Fin n, x j * u j := by
    intro x
    have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ℚ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp [u, map_sum, map_smul, smul_eq_mul]
  have h_ortho_rat : ∀ s : Fin d, ∑ j : Fin n, vQ s j * u j = if s = r then 1 else 0 := by
    intro s
    rw [← hf_eq (vQ s)]
    have hs : f (vQ s) = b.coord r ⟨vQ s, Submodule.subset_span ⟨s, rfl⟩⟩ := by
      simpa using LinearMap.congr_fun hf ⟨vQ s, Submodule.subset_span ⟨s, rfl⟩⟩
    rw [hs]
    have hbs : (⟨vQ s, Submodule.subset_span ⟨s, rfl⟩⟩ : Submodule.span ℚ (Set.range vQ)) = b s
        := by
      simp [b, Module.Basis.span_apply]
    rw [hbs, b.coord_apply, b.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  have h_ortho_real :
      ∀ s : Fin d, ∑ j : Fin n, blockIndicatorReal (B s) j * (u j : ℝ) = if s = r then 1 else 0
          := by
    intro s
    have h := congrArg (Rat.cast : ℚ → ℝ) (h_ortho_rat s)
    simpa [vQ, blockIndicatorReal, Rat.cast_sum, Rat.cast_mul, apply_ite (Rat.cast : ℚ → ℝ)] using h
  have h0 : ∑ j : Fin n, (∑ s : Fin d, c s * blockIndicatorReal (B s) j) * (u j : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := congr_fun hc j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj
    rw [hj, zero_mul]
  have h1 : ∑ j : Fin n, (∑ s : Fin d, c s * blockIndicatorReal (B s) j) * (u j : ℝ) = c r := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, h_ortho_real]
    simp
  exact h1.symm.trans h0

/-! ### Section 1: Fejér–Riesz Interpolation Nodes and Weights -/

/-- Existence of a dual $\mathbb{F}_2$-biorthogonal family for jointly $\mathbb{F}_2$-independent
blocks. -/
lemma JointlyF2Independent.exists_dual_zmod2 {d n : ℕ} {B : Fin d → Finset (Fin n)}
    (hB : JointlyF2Independent B) :
    ∃ u : Fin d → Fin n → ZMod 2,
      ∀ r s : Fin d, (∑ j : Fin n, blockIndicatorZMod2 (B r) j * u s j) =
        if r = s then 1 else 0 := by
  let f : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
    { toFun := fun x => ∑ r : Fin d, x r • blockIndicatorZMod2 (B r)
      map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.smul_sum, mul_smul] }
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    ext r
    exact Fintype.linearIndependent_iff.mp hB x hx r
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hker
  refine ⟨fun s j => g (Pi.single j 1) s, fun r s => ?_⟩
  have hfr : f (Pi.single r 1) = blockIndicatorZMod2 (B r) := by
    simp [f, Pi.single_apply]
  have hdecomp : blockIndicatorZMod2 (B r) =
      ∑ j : Fin n, blockIndicatorZMod2 (B r) j • Pi.single j (1 : ZMod 2) := by
    ext k
    simp [Pi.single_apply]
  have hgf : g (blockIndicatorZMod2 (B r)) = Pi.single r 1 := by
    rw [← hfr]
    exact LinearMap.congr_fun hg (Pi.single r 1)
  have hval := congr_fun hgf s
  rw [hdecomp, map_sum] at hval
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hval
  rw [hval]
  by_cases h : r = s
  · simp [h]
  · simp [h, Ne.symm h]

/-- Existence of a dual real biorthogonal family for jointly $\mathbb{F}_2$-independent
blocks. -/
lemma JointlyF2Independent.exists_dual_real {d n : ℕ} {B : Fin d → Finset (Fin n)}
    (hB : JointlyF2Independent B) :
    ∃ u : Fin d → Fin n → ℝ,
      ∀ r s : Fin d, (∑ j : Fin n, blockIndicatorReal (B r) j * u s j) =
        if r = s then 1 else 0 := by
  have hli : LinearIndependent ℝ (fun r => blockIndicatorReal (B r)) := hB.linearIndependent_real
  let f : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x j => ∑ r : Fin d, x r * blockIndicatorReal (B r) j
      map_add' := fun x y => by ext j; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext j; simp [mul_assoc, Finset.mul_sum] }
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have hsum : ∑ r : Fin d, x r • blockIndicatorReal (B r) = 0 := by
      ext j
      simpa [f] using congr_fun hx j
    have h0 := Fintype.linearIndependent_iff.mp hli x hsum
    ext r
    exact h0 r
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hker
  refine ⟨fun s j => g (Pi.single j 1) s, fun r s => ?_⟩
  have hf : f (Pi.single r 1) = blockIndicatorReal (B r) := by
    ext j
    simp [f, Pi.single_apply]
  have hdecomp : blockIndicatorReal (B r) =
      ∑ j : Fin n, blockIndicatorReal (B r) j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  have h1 : g (blockIndicatorReal (B r)) s =
      ∑ j : Fin n, blockIndicatorReal (B r) j * g (Pi.single j 1) s := by
    conv_lhs => rw [hdecomp]
    simp [map_sum, map_smul]
  have h2 : g (blockIndicatorReal (B r)) s = if r = s then 1 else 0 := by
    rw [← hf]
    have hgf := LinearMap.congr_fun hg (Pi.single r 1)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hgf
    rw [hgf, Pi.single_apply]
    by_cases h : r = s
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [← h1, h2]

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
  trans ∑ α ∈ S, (∏ r : Fin d, (deg r : ℂ)) *
    ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
      ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
        (c α * Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) *
          ((x j + ∑ r : Fin d, mvFejerRieszNode deg k r * blockIndicatorReal (B r) j : ℝ) : ℂ)))
  · sum_ring
  · refine Finset.sum_congr rfl fun α hα => ?_
    have hexp : ∀ k : (∀ r : Fin d, Fin (2 * deg r)),
        Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) *
          ((x j + ∑ r : Fin d, mvFejerRieszNode deg k r * blockIndicatorReal (B r) j : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) * (x j : ℂ)) *
          Complex.exp (Complex.I * ∑ r : Fin d,
            ((∑ j ∈ B r, α j : ℤ) : ℂ) * (mvFejerRieszNode deg k r : ℂ)) := by
      intro k
      rw [← Complex.exp_add]
      congr 1
      rw [← mul_add]
      congr 1
      have h1 : ∑ j : Fin n, (α j : ℂ) *
          ((x j + ∑ r : Fin d, mvFejerRieszNode deg k r * blockIndicatorReal (B r) j : ℝ) : ℂ) =
          (∑ j : Fin n, (α j : ℂ) * (x j : ℂ)) +
          ∑ j : Fin n, ∑ r : Fin d,
            (α j : ℂ) * ((mvFejerRieszNode deg k r : ℂ) * (blockIndicatorReal (B r) j : ℂ)) := by
        push_cast
        sum_ring
      rw [h1, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Int.cast_sum, Finset.sum_mul]
      calc ∑ j : Fin n,
            (α j : ℂ) * ((mvFejerRieszNode deg k r : ℂ) * (blockIndicatorReal (B r) j : ℂ))
          = ∑ j : Fin n, if j ∈ B r then (α j : ℂ) * (mvFejerRieszNode deg k r : ℂ) else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              unfold blockIndicatorReal
              split_ifs <;> simp
        _ = ∑ j ∈ B r, (α j : ℂ) * (mvFejerRieszNode deg k r : ℂ) := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    have hmode := mv_riesz_mode_identity hdeg (α := fun r => ∑ j ∈ B r, α j) (hS α hα)
    calc (∏ r : Fin d, (deg r : ℂ)) *
          ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
            ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
              (c α * Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) *
                ((x j + ∑ r : Fin d,
                    mvFejerRieszNode deg k r * blockIndicatorReal (B r) j : ℝ) : ℂ)))
        = ((∏ r : Fin d, (deg r : ℂ)) *
            ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
              ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
                Complex.exp (Complex.I * ∑ r : Fin d,
                  ((∑ j ∈ B r, α j : ℤ) : ℂ) * (mvFejerRieszNode deg k r : ℂ))) *
            (c α * Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) * (x j : ℂ))) := by
          sum_ring [hexp]
      _ = (∏ r : Fin d, Complex.I * ((∑ j ∈ B r, α j : ℤ) : ℂ)) *
            (c α * Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) * (x j : ℂ))) := by
          rw [hmode]
      _ = (∏ r : Fin d, Complex.I * ∑ j ∈ B r, (α j : ℂ)) * c α *
            Complex.exp (Complex.I * ∑ j : Fin n, (α j : ℂ) * (x j : ℂ)) := by
          simp_rw [Int.cast_sum]
          ring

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
  have hprod_nonneg : 0 ≤ ∏ r : Fin d, (deg r : ℝ) := by positivity
  calc
    (∏ r : Fin d, (deg r : ℝ)) *
        ‖∑ k : (∀ r : Fin d, Fin (2 * deg r)),
          ((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
            ambientTrigPoly S c
              (fun j => x j + ∑ r : Fin d, mvFejerRieszNode deg k r * blockIndicatorReal (B r) j)‖
      ≤ (∏ r : Fin d, (deg r : ℝ)) *
        ∑ k : (∀ r : Fin d, Fin (2 * deg r)),
          ‖((mvFejerRieszSign deg k * mvFejerRieszWeight deg k : ℝ) : ℂ) *
            ambientTrigPoly S c
              (fun j => x j + ∑ r : Fin d,
                  mvFejerRieszNode deg k r * blockIndicatorReal (B r) j)‖ := by
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hprod_nonneg
    _ ≤ (∏ r : Fin d, (deg r : ℝ)) *
        ∑ k : (∀ r : Fin d, Fin (2 * deg r)), mvFejerRieszWeight deg k * M := by
        apply mul_le_mul_of_nonneg_left _ hprod_nonneg
        apply Finset.sum_le_sum
        intro k _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
        have hsign : |mvFejerRieszSign deg k| = 1 := by
          unfold mvFejerRieszSign
          rw [Finset.abs_prod]
          simp
        have hw : 0 < mvFejerRieszWeight deg k := mvFejerRieszWeight_pos hdeg k
        rw [hsign, one_mul, abs_of_pos hw]
        exact mul_le_mul_of_nonneg_left (hM _) hw.le
    _ = (∏ r : Fin d, (deg r : ℝ)) * M := by
        rw [← Finset.sum_mul, sum_mvFejerRieszWeight hdeg, one_mul]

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
  have hsum : ∀ r : Fin d, ∑ j ∈ B r, ∑ s : Fin d, θ s * u s j = θ r := by
    intro r
    rw [Finset.sum_comm]
    have hinner : ∀ s : Fin d, ∑ j ∈ B r, θ s * u s j = θ s * (if r = s then 1 else 0) := by
      intro s
      rw [← Finset.mul_sum, ← hu r s]
      congr 1
      simp only [blockIndicatorReal, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem,
        Finset.univ_inter]
    simp [hinner]
  unfold blockStructuredTrigPoly mvTrigPoly
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 3
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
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
  refine mv_riesz_bernstein_ineq c θ (fun y => ?_)
  rw [← blockStructuredTrigPoly_comp_dual deg c u hu y]
  exact hM _

end Cslib.Analysis
