/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.SiegelWeilEisenstein
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice

import CslibFrontier.Foundations.Analysis.Lattice.Dual
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The `E₈` Theta Series, `Θ_{E₈} = E₄`, and Exact Spherical Shell Counts

This module extends `CslibFrontier.Foundations.Analysis.Lattice.SiegelWeilEisenstein` to prove
self-duality of `e8Lattice`, identify its lattice theta series with the normalized weight-`4`
level-`1` Eisenstein series `E₄`, and derive the exact spherical shell count
`r_{E₈}(2 * a) = 240 * σ₃(a)` for every `a ≥ 1` (together with the singleton `{0}` at `a = 0`;
[Zagier2008], §3.2, pp. 33–34).

## Main definitions

* `Cslib.ForMathlib.ZLattice.e8ThetaForm`: the `E₈` theta series `(θ₃⁸ + θ₄⁸ + θ₂⁸) / 2` as a
  weight-`4` modular form for `SL(2, ℤ)` (`ModularForm 𝒮ℒ 4`).

## Main results

* `Cslib.ForMathlib.ZLattice.dualSubmodule_e8Lattice_eq`: `e8Lattice` is self-dual with respect to
  the Euclidean inner product.
* `Cslib.ForMathlib.ZLattice.hasSum_e8ThetaForm`,
  `Cslib.ForMathlib.ZLattice.e8ThetaForm_hasSum_qExpansion`: unconditional lattice-sum and
  shell-grouped `q`-expansion identities for `e8ThetaForm`.
* `Cslib.ForMathlib.ZLattice.e8ThetaForm_eq_E4`: `Θ_{E₈} = E₄` (`e8ThetaForm = ModularForm.E₄`).
* `Cslib.ForMathlib.ZLattice.e8Lattice_shell_zero`,
  `Cslib.ForMathlib.ZLattice.e8Lattice_shell_ncard`,
  `Cslib.ForMathlib.ZLattice.e8Lattice_shell_ncard_pos`: exact spherical shell counts `{0}` at
  `a = 0` and `240 * σ₃(a)` for all `a ≥ 1` (matching `e8Roots.card = 240` at `a = 1`).

## References

* D. Zagier, *Elliptic Modular Forms and Their Applications*, in *The 1-2-3 of Modular Forms*
  [Zagier2008]: §1.3 Proposition 2 Corollary 1 eq. (7) (p. 10) and §2.1 Proposition 4 Corollary
  (p. 15; recalled p. 18) for `dim M₄(Γ₁) = 1`, §2.2 Proposition 5 eq. (13) (pp. 16–17) for
  `E₄(z) = 1 + 240 ∑ σ₃(n) qⁿ`, §3.1 eq. (32) (pp. 27–28) for `θ₃`, `θ₄`, `θ₂`, the vanishing
  of `θ₁`, and the modular transformation laws of `(θ₂⁴, -θ₃⁴, θ₄⁴)`, and §3.2 (pp. 31–34) for
  `Λ₈ = E₈`, `Θ_{Λ₈} = E₄`, and `r_{E₈}(2n) = 240 σ₃(n)` (`n ≥ 1`).
-/

public section

noncomputable section

open MeasureTheory Module ArithmeticFunction ZLattice
open scoped BigOperators MatrixGroups Real RealInnerProductSpace
open scoped ArithmeticFunction.sigma

namespace Cslib.ForMathlib.ZLattice

/-! ### 1. Self-duality and shell finiteness of `e8Lattice` -/

/-- `e8Lattice` is self-dual with respect to the Euclidean inner product. -/
theorem dualSubmodule_e8Lattice_eq :
    LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 8))) e8Lattice =
      e8Lattice := by
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 8))) e8Lattice
  have hle : e8Lattice ≤ D := fun x hx y hy => by
    obtain ⟨z, hz⟩ := e8Lattice_inner_int hx hy
    exact Submodule.mem_one.mpr ⟨z, hz.symm⟩
  have : DiscreteTopology D := discreteTopology_dualSubmodule e8Lattice
  have : IsZLattice ℝ D := isZLattice_dualSubmodule e8Lattice
  have hidx := covolume_div_covolume_eq_relIndex' e8Lattice D hle
  rw [covolume_e8Lattice, covolume_dualSubmodule, covolume_e8Lattice, inv_one, div_one] at hidx
  have h1 : e8Lattice.toAddSubgroup.relIndex D.toAddSubgroup = 1 :=
    Nat.cast_injective (R := ℝ) (by simpa using hidx.symm)
  exact le_antisymm (AddSubgroup.relIndex_eq_one.mp h1) hle

private lemma e8Lattice_norm_sq_even_nat {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ e8Lattice) :
    ∃ a : ℕ, ‖x‖ ^ 2 = (2 * a : ℝ) := by
  obtain ⟨z, hz⟩ := e8Lattice_norm_sq_even hx
  have hz0 : 0 ≤ z := by
    have : (0 : ℝ) ≤ (z : ℝ) := by linarith [sq_nonneg ‖x‖]
    exact_mod_cast this
  exact ⟨z.toNat, by rw [hz, ← Int.cast_natCast z.toNat, Int.toNat_of_nonneg hz0]⟩

private lemma e8Lattice_shell_finite (a : ℕ) :
    Set.Finite {x : EuclideanSpace ℝ (Fin 8) | x ∈ e8Lattice ∧ ‖x‖ ^ 2 = (2 * a : ℝ)} := by
  have : DiscreteTopology e8Lattice.toAddSubgroup := inferInstanceAs (DiscreteTopology e8Lattice)
  exact (Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    (Metric.isBounded_closedBall :
      Bornology.IsBounded (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 8)) (Real.sqrt (2 * a))))
    e8Lattice.toAddSubgroup.isClosed_of_discreteTopology).subset fun _ hx =>
    ⟨by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact Real.le_sqrt_of_sq_le hx.2.le,
     hx.1⟩

/-- The squared-norm-`0` shell of `e8Lattice` is the singleton `{0}`. -/
theorem e8Lattice_shell_zero :
    {x : EuclideanSpace ℝ (Fin 8) | x ∈ e8Lattice ∧ ‖x‖ ^ 2 = 0} = {0} := by
  ext x
  simp only [Set.mem_ofPred_eq, sq_eq_zero_iff, norm_eq_zero, Set.mem_singleton_iff]
  exact ⟨And.right, fun hx => ⟨hx ▸ e8Lattice.zero_mem, hx⟩⟩

/-! ### 2. Jacobi theta functions, modularity, and `Θ_{E₈} = E₄` -/

section ThetaSeries

open Complex Filter Topology UpperHalfPlane ModularGroup ModularForm
open scoped Manifold UpperHalfPlane

private def e8Theta3 (τ : ℂ) : ℂ := jacobiTheta₂ 0 τ

private def e8Theta4 (τ : ℂ) : ℂ := jacobiTheta₂ (1 / 2) τ

private def e8Theta2 (τ : ℂ) : ℂ := cexp (π * I * τ / 4) * jacobiTheta₂ (τ / 2) τ

private def e8Theta (τ : ℂ) : ℂ := (e8Theta3 τ ^ 8 + e8Theta4 τ ^ 8 + e8Theta2 τ ^ 8) / 2

private lemma cexp_pi_I_int_mul (m : ℤ) : cexp (π * I * (m : ℂ)) = (-1 : ℂ) ^ m := by
  rw [mul_comm, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]

private lemma e8Theta3_eq (τ : ℂ) :
    e8Theta3 τ = ∑' n : ℤ, cexp (π * I * (n : ℂ) ^ 2 * τ) :=
  tsum_congr fun n => by simp [jacobiTheta₂_term]

private lemma e8Theta4_eq (τ : ℂ) :
    e8Theta4 τ = ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (π * I * (n : ℂ) ^ 2 * τ) := by
  refine tsum_congr fun n => ?_
  rw [jacobiTheta₂_term, Complex.exp_add, ← cexp_pi_I_int_mul n]
  congr 2
  ring

private lemma e8Theta2_eq (τ : ℂ) :
    e8Theta2 τ = ∑' n : ℤ, cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) := by
  rw [e8Theta2, jacobiTheta₂, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

private lemma cexp_pi_I_sq (n : ℤ) : cexp (π * I * (n : ℂ) ^ 2) = (-1 : ℂ) ^ n := by
  rw [show (π : ℂ) * I * (n : ℂ) ^ 2 = π * I * ((n ^ 2 : ℤ) : ℂ) by push_cast; ring,
    cexp_pi_I_int_mul]
  have hneg2 : ∀ k : ℤ, (-1 : ℂ) ^ (2 * k) = 1 := fun k => by rw [zpow_mul]; norm_num
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩ <;> subst hk
  · rw [show k + k = 2 * k by ring, show (2 * k) ^ 2 = 2 * (2 * k ^ 2) by ring, hneg2, hneg2]
  · rw [show (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 by ring, zpow_add_one₀ (by norm_num),
      zpow_add_one₀ (by norm_num), hneg2, hneg2]

private lemma e8Theta2_add_one (τ : ℂ) :
    e8Theta2 (τ + 1) = cexp (π * I / 4) * e8Theta2 τ := by
  rw [e8Theta2_eq, e8Theta2_eq, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hev : cexp (π * I * ((n : ℂ) ^ 2 + n)) = 1 := by
    have h2n : ∃ k : ℤ, n ^ 2 + n = 2 * k := by
      rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨2 * k ^ 2 + k, by rw [hk]; ring⟩
      · exact ⟨2 * k ^ 2 + 3 * k + 1, by rw [hk]; ring⟩
    obtain ⟨k, hk⟩ := h2n
    have hcast : ((n : ℂ) ^ 2 + n) = (2 * k : ℂ) := by exact_mod_cast hk
    rw [hcast, show (π : ℂ) * I * (2 * (k : ℂ)) = (k : ℂ) * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I]
  rw [← Complex.exp_add]
  calc
    cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * (τ + 1))
        = cexp (π * I * ((n : ℂ) ^ 2 + n) + (π * I / 4 + π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)) := by
          congr 1
          ring
    _ = cexp (π * I / 4 + π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) := by
          rw [Complex.exp_add, hev, one_mul]

private lemma e8Theta_add_one (τ : ℂ) : e8Theta (τ + 1) = e8Theta τ := by
  have h3 : e8Theta3 (τ + 1) = e8Theta4 τ := by
    rw [e8Theta3_eq, e8Theta4_eq]
    exact tsum_congr fun n => by rw [mul_add, mul_one, Complex.exp_add, cexp_pi_I_sq n, mul_comm]
  have h4 : e8Theta4 (τ + 1) = e8Theta3 τ := by
    rw [e8Theta4_eq, e8Theta3_eq]
    refine tsum_congr fun n => ?_
    rw [mul_add, mul_one, Complex.exp_add, cexp_pi_I_sq n, ← mul_assoc, ← mul_rotate,
      show (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 by rw [← mul_zpow]; norm_num, one_mul]
  have hzeta8 : cexp (π * I / 4) ^ 8 = 1 := by
    rw [← Complex.exp_natCast_mul,
      show ((8 : ℕ) : ℂ) * (π * I / 4) = 2 * π * I by push_cast; ring]
    exact Complex.exp_two_pi_mul_I
  simp only [e8Theta, h3, h4, e8Theta2_add_one, mul_pow, hzeta8, one_mul]
  ring

private lemma e8Theta_T_invariant :
    ((fun τ : ℍ => e8Theta τ) ∣[(4 : ℤ)] ModularGroup.T) = fun τ : ℍ => e8Theta τ := by
  ext τ
  rw [SL_slash_apply, denom, UpperHalfPlane.modular_T_smul]
  simpa [add_comm] using e8Theta_add_one τ

private lemma e8Theta_S_invariant :
    ((fun τ : ℍ => e8Theta τ) ∣[(4 : ℤ)] ModularGroup.S) = fun τ : ℍ => e8Theta τ := by
  ext τ
  rw [SL_slash_apply, UpperHalfPlane.modular_S_smul]
  simp only [denom_S, zpow_neg]
  change e8Theta (-(τ : ℂ))⁻¹ * ((τ : ℂ) ^ 4)⁻¹ = e8Theta τ
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hw0 : -I * (τ : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ0
  set w : ℂ := (-I * (τ : ℂ)) ^ (1 / 2 : ℂ)
  have hw8 : w ^ 8 = (τ : ℂ) ^ 4 := by
    have hw2 : w ^ 2 = -I * (τ : ℂ) := by
      rw [sq, ← Complex.cpow_add _ _ hw0]
      norm_num
    calc
      w ^ 8 = (w ^ 2) ^ 4 := by ring
      _ = (-I) ^ 4 * (τ : ℂ) ^ 4 := by rw [hw2, mul_pow]
      _ = (τ : ℂ) ^ 4 := by norm_num [show (-I : ℂ) ^ 4 = (I ^ 2) ^ 2 by ring]
  have hinv : (-(τ : ℂ))⁻¹ = -1 / (τ : ℂ) := by ring
  have h3 : e8Theta3 τ = 1 / w * e8Theta3 (-1 / τ) := by
    simpa [e8Theta3, w] using jacobiTheta₂_functional_equation 0 τ
  have h4 : e8Theta4 τ = 1 / w * e8Theta2 (-1 / τ) := by
    have hf := jacobiTheta₂_functional_equation (1 / 2) τ
    have hneg : jacobiTheta₂ ((1 / 2) / (τ : ℂ)) (-1 / τ) =
        jacobiTheta₂ ((-1 / τ) / 2) (-1 / τ) := by
      rw [show (1 / 2 : ℂ) / τ = -((-1 / τ) / 2) by ring, jacobiTheta₂_neg_left]
    rw [e8Theta4, hf, mul_assoc, hneg, e8Theta2]
    congr 3
    ring
  have h2 : e8Theta2 τ = 1 / w * e8Theta4 (-1 / τ) := by
    have hf := jacobiTheta₂_functional_equation (τ / 2) τ
    have hdiv : ((τ : ℂ) / 2) / τ = 1 / 2 := by field_simp
    have hexp : cexp (π * I * τ / 4) * cexp (-π * I * ((τ : ℂ) / 2) ^ 2 / τ) = 1 := by
      rw [← Complex.exp_add,
        show (π : ℂ) * I * τ / 4 + -π * I * ((τ : ℂ) / 2) ^ 2 / τ = 0 by field_simp; ring,
        Complex.exp_zero]
    rw [e8Theta2, hf, hdiv, e8Theta4]
    calc
      cexp (π * I * τ / 4) *
          (1 / w * cexp (-π * I * ((τ : ℂ) / 2) ^ 2 / τ) * jacobiTheta₂ (1 / 2) (-1 / τ))
          = 1 / w * (cexp (π * I * τ / 4) * cexp (-π * I * ((τ : ℂ) / 2) ^ 2 / τ)) *
              jacobiTheta₂ (1 / 2) (-1 / τ) := by ring
      _ = 1 / w * jacobiTheta₂ (1 / 2) (-1 / τ) := by rw [hexp, mul_one]
  have hpow : ∀ a b : ℂ, a = 1 / w * b → b ^ 8 = (τ : ℂ) ^ 4 * a ^ 8 := fun a b hab => by
    have hwne : w ≠ 0 := fun h => by
      simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hw8
      exact hτ0 (eq_zero_of_pow_eq_zero hw8.symm)
    rw [hab, mul_pow, one_div, inv_pow, hw8]
    field_simp
  simp only [e8Theta, hinv]
  rw [hpow _ _ h3, hpow _ _ h4, hpow _ _ h2]
  field_simp
  ring

private lemma e8Theta_holo : MDiff (fun τ : ℍ => e8Theta τ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hcomp : ∀ g : ℂ → ℂ, Differentiable ℂ g →
      DifferentiableOn ℂ (fun z => jacobiTheta₂ (g z) z) upperHalfPlaneSet := by
    intro g hg z hz
    have h2 : HasFDerivAt (fun w : ℂ => (g w, w)) _ z :=
      ((hg z).prodMk differentiableAt_id).hasFDerivAt
    have h1 : HasFDerivAt (fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
        (jacobiTheta₂_fderiv (g z) z) ((fun w : ℂ => (g w, w)) z) :=
      hasFDerivAt_jacobiTheta₂ (g z) hz
    exact (HasFDerivAt.comp (f := fun w : ℂ => (g w, w)) z h1
      h2).differentiableAt.differentiableWithinAt
  have hd : DifferentiableOn ℂ e8Theta upperHalfPlaneSet :=
    (((((hcomp _ (differentiable_const 0)).pow 8).add
      ((hcomp _ (differentiable_const _)).pow 8)).add
      (((Complex.differentiable_exp.comp
        ((differentiable_id.const_mul _).div_const 4)).differentiableOn.mul
        (hcomp _ (differentiable_id.div_const 2))).pow 8)).div_const 2)
  refine hd.congr fun z hz => ?_
  simp [UpperHalfPlane.ofComplex_apply_of_im_pos hz]

private lemma tendsto_exp_neg_pi_mul_atImInfty {c : ℝ} (hc : 0 < c) :
    Tendsto (fun τ : ℍ => Real.exp (-π * c * τ.im)) atImInfty (𝓝 0) := by
  have him : Tendsto (fun τ : ℍ => τ.im) atImInfty atTop := tendsto_comap
  refine Real.tendsto_exp_atBot.comp ?_
  simpa only [mul_comm (-π * c)] using
    him.atTop_mul_const_of_neg (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hc)

private lemma tendsto_jacobiTheta₂_atImInfty_of_im_zero {z : ℂ} (hz : z.im = 0) :
    Tendsto (fun τ : ℍ => jacobiTheta₂ z τ) atImInfty (𝓝 1) := by
  have hlim : (∑' n : ℤ, if n = 0 then (1 : ℂ) else 0) = 1 := by simp
  rw [← hlim]
  have hbound : Summable fun n : ℤ => Real.exp (-π * (1 * (n : ℝ) ^ 2 - 2 * 0 * |(n : ℝ)|)) := by
    simpa using summable_pow_mul_jacobiTheta₂_term_bound 0 one_pos 0
  refine tendsto_tsum_of_dominated_convergence hbound (fun n => ?_) ?_
  · by_cases hn : n = 0
    · subst hn
      simp [jacobiTheta₂_term]
    · simp only [hn, ↓reduceIte]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      simpa [norm_jacobiTheta₂_term, hz] using tendsto_exp_neg_pi_mul_atImInfty hn2
  · filter_upwards [(tendsto_comap : Tendsto (fun τ : ℍ => τ.im) atImInfty atTop).eventually
        (eventually_ge_atTop (1 : ℝ))] with τ hτ n
    simpa only [Int.cast_abs] using norm_jacobiTheta₂_term_le one_pos (by rw [hz, abs_zero])
      (by rw [UpperHalfPlane.coe_im]; exact hτ) n

private lemma tendsto_e8Theta2_atImInfty :
    Tendsto (fun τ : ℍ => e8Theta2 τ) atImInfty (𝓝 0) := by
  simp_rw [e8Theta2_eq]
  rw [show (0 : ℂ) = ∑' _n : ℤ, (0 : ℂ) by simp]
  have hb2 : Summable fun n : ℤ => Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2) := by
    have hbound : Summable fun n : ℤ =>
        Real.exp (-π * (1 * (n : ℝ) ^ 2 - 2 * (1 / 2 : ℝ) * |(n : ℝ)|)) := by
      simpa using summable_pow_mul_jacobiTheta₂_term_bound (1 / 2) one_pos 0
    refine hbound.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
    apply Real.exp_le_exp.mpr
    have : -|(n : ℝ)| ≤ (n : ℝ) := neg_abs_le _
    nlinarith [Real.pi_pos]
  refine tendsto_tsum_of_dominated_convergence hb2 (fun n => ?_) ?_
  · refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hpos : (0 : ℝ) < ((n : ℝ) + 1 / 2) ^ 2 := by
      have hne : (n : ℝ) + 1 / 2 ≠ 0 := fun h => by
        have : (2 * n : ℤ) = -1 := Int.cast_injective (α := ℝ) (by cast_linarith)
        omega
      positivity
    have hnorm : ∀ τ : ℍ,
        ‖cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)‖ =
          Real.exp (-π * ((n : ℝ) + 1 / 2) ^ 2 * τ.im) := fun τ => by
      rw [Complex.norm_exp]
      congr 1
      have : (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) =
          ((π * ((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) * τ * I := by push_cast; ring
      rw [this, mul_I_re, im_ofReal_mul, UpperHalfPlane.coe_im]
      ring
    simpa only [hnorm] using tendsto_exp_neg_pi_mul_atImInfty hpos
  · filter_upwards [(tendsto_comap : Tendsto (fun τ : ℍ => τ.im) atImInfty atTop).eventually
        (eventually_ge_atTop (1 : ℝ))] with τ hτ n
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have : (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) =
        ((π * ((n : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) * τ * I := by push_cast; ring
    rw [this, mul_I_re, im_ofReal_mul, UpperHalfPlane.coe_im]
    have hnn : 0 ≤ π * ((n : ℝ) + 1 / 2) ^ 2 := by positivity
    nlinarith

private lemma tendsto_e8Theta_atImInfty :
    Tendsto (fun τ : ℍ => e8Theta τ) atImInfty (𝓝 1) := by
  have hall := (((tendsto_jacobiTheta₂_atImInfty_of_im_zero (z := 0) (by simp)).pow 8).add
    ((tendsto_jacobiTheta₂_atImInfty_of_im_zero (z := 1 / 2) (by simp)).pow 8)).add
    (tendsto_e8Theta2_atImInfty.pow 8)
  simpa [e8Theta, e8Theta3, e8Theta4] using hall.div_const 2

/-- The `E₈` theta series `(θ₃⁸ + θ₄⁸ + θ₂⁸) / 2` as a level-`1`, weight-`4` modular form
`ModularForm 𝒮ℒ 4` ([Zagier2008], §3.2, p. 34). -/
def e8ThetaForm : ModularForm 𝒮ℒ 4 where
  toFun τ := e8Theta τ
  slash_action_eq' _ hA := by
    obtain ⟨A, rfl⟩ := hA
    exact SlashInvariantForm.slash_action_generators_SL2Z
      e8Theta_S_invariant e8Theta_T_invariant A
  holo' := e8Theta_holo
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [SlashInvariantForm.slash_action_generators_SL2Z e8Theta_S_invariant e8Theta_T_invariant]
    exact tendsto_e8Theta_atImInfty.isBigO_one ℝ

private lemma e8Theta2_alt_eq_zero (τ : ℂ) :
    ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ) = 0 := by
  let f : ℤ → ℂ := fun n => (-1 : ℂ) ^ n * cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)
  let e : ℤ ≃ ℤ := ⟨fun n => -n - 1, fun n => -n - 1, fun n => by dsimp; omega,
    fun n => by dsimp; omega⟩
  have hneg : (∑' n : ℤ, f n) = -(∑' n : ℤ, f n) := by
    conv_lhs => rw [← e.tsum_eq]
    rw [← tsum_neg]
    refine tsum_congr fun n => ?_
    have hsq : ((-n - 1 : ℤ) : ℂ) + 1 / 2 = -((n : ℂ) + 1 / 2) := by push_cast; ring
    have hsgn : (-1 : ℂ) ^ (-n - 1) = -(-1 : ℂ) ^ n := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, zpow_neg_one, ← inv_zpow]
      norm_num
    dsimp only [f, e, Equiv.coe_fn_mk]
    rw [hsgn, hsq, neg_sq]
    ring
  rw [eq_neg_iff_add_eq_zero, ← two_mul] at hneg
  exact (mul_eq_zero.mp hneg).resolve_left two_ne_zero

private lemma tsum_fin_pow {m : ℕ} {f : ℤ → ℂ} (hf : Summable fun n => ‖f n‖) :
    (Summable fun z : Fin m → ℤ => ‖∏ i, f (z i)‖) ∧
      (∑' n, f n) ^ m = ∑' z : Fin m → ℤ, ∏ i, f (z i) := by
  induction m with
  | zero => exact ⟨(hasSum_fintype _).summable, by simp⟩
  | succ m ih =>
    refine ⟨?_, ?_⟩
    · have hp := hf.mul_of_nonneg ih.1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      refine ((Fin.consEquiv (fun _ : Fin (m + 1) => ℤ)).summable_iff).mp (hp.congr fun p => ?_)
      simp [Fin.prod_univ_succ]
    · rw [pow_succ', ih.2, tsum_mul_tsum_of_summable_norm hf ih.1,
        ← (Fin.consEquiv (fun _ : Fin (m + 1) => ℤ)).tsum_eq]
      exact tsum_congr fun p => by simp [Fin.prod_univ_succ]

private lemma tsum_even_sum_pow_eight (g : ℤ → ℂ) (hg : Summable fun n => ‖g n‖) :
    (Summable fun z : {z : Fin 8 → ℤ | Even (∑ i, z i)} => ∏ i, g (z.val i)) ∧
      ((∑' n, g n) ^ 8 + (∑' n, (-1 : ℂ) ^ n * g n) ^ 8) / 2 =
        ∑' z : {z : Fin 8 → ℤ | Even (∑ i, z i)}, ∏ i, g (z.val i) := by
  let S : Set (Fin 8 → ℤ) := {z | Even (∑ i, z i)}
  have hgs : Summable fun n => ‖(-1 : ℂ) ^ n * g n‖ := hg.congr fun n => by simp
  obtain ⟨hp1, he1⟩ := tsum_fin_pow (m := 8) hg
  obtain ⟨hp2, he2⟩ := tsum_fin_pow (m := 8) hgs
  refine ⟨hp1.of_norm.subtype _, ?_⟩
  rw [he1, he2, ← hp1.of_norm.tsum_add hp2.of_norm, ← tsum_div_const,
    tsum_subtype (f := fun z : Fin 8 → ℤ => ∏ i, g (z i)) S]
  refine tsum_congr fun z => ?_
  have hzsum : ∀ t : Finset (Fin 8), ∏ i ∈ t, (-1 : ℂ) ^ z i = (-1 : ℂ) ^ (∑ i ∈ t, z i) :=
    fun t => Finset.induction_on t (by simp) fun a t ha ih => by
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (by norm_num)]
  rw [Finset.prod_mul_distrib, hzsum]
  by_cases hev : z ∈ S
  · have ⟨k, hk⟩ := hev
    have h1 : (-1 : ℂ) ^ (∑ i, z i) = 1 := by
      rw [hk, show k + k = 2 * k by ring, zpow_mul]
      norm_num
    simp only [Set.indicator_of_mem hev, h1, one_mul]
    ring
  · obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hev
    have h1 : (-1 : ℂ) ^ (∑ i, z i) = -1 := by
      rw [hk, zpow_add_one₀ (by norm_num), zpow_mul]
      norm_num
    simp only [Set.indicator_of_notMem hev, h1]
    ring

private def evenSumPhi0 : {z : Fin 8 → ℤ | Even (∑ i, z i)} → ↥e8Lattice := fun z =>
  ⟨WithLp.toLp 2 fun i => (z.val i : ℝ), mem_e8Lattice_iff.mpr
    ⟨Or.inl fun i => ⟨z.val i, rfl⟩, let ⟨k, hk⟩ := z.property; ⟨k, by
      rw [← Int.cast_sum, hk]
      push_cast
      ring⟩⟩⟩

private def evenSumPhi1 : {z : Fin 8 → ℤ | Even (∑ i, z i)} → ↥e8Lattice := fun z =>
  ⟨WithLp.toLp 2 fun i => (z.val i : ℝ) + 1 / 2, mem_e8Lattice_iff.mpr
    ⟨Or.inr fun i => ⟨z.val i, rfl⟩, let ⟨k, hk⟩ := z.property; ⟨k + 2, by
      rw [Finset.sum_add_distrib, ← Int.cast_sum, hk]
      norm_num
      ring⟩⟩⟩

private lemma evenSumPhi0_ne_evenSumPhi1 (z w : {z : Fin 8 → ℤ | Even (∑ i, z i)}) :
    evenSumPhi0 z ≠ evenSumPhi1 w := by
  intro h
  have hi := congrFun (congrArg (fun u : ↥e8Lattice => u.val.ofLp) h) 0
  dsimp only [evenSumPhi0, evenSumPhi1, WithLp.ofLp_toLp] at hi
  have : (2 * z.val 0 : ℤ) = 2 * w.val 0 + 1 :=
    Int.cast_injective (α := ℝ) (by cast_linarith)
  omega

private lemma bijective_sumElim_evenSum :
    Function.Bijective (Sum.elim evenSumPhi0 evenSumPhi1) := by
  refine ⟨?_, ?_⟩
  · rintro (z | z) (w | w) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext (funext fun i => Int.cast_injective (α := ℝ) <|
        congrFun (congrArg (fun u : ↥e8Lattice => u.val.ofLp) h) i))
    · exact absurd h (evenSumPhi0_ne_evenSumPhi1 z w)
    · exact absurd h.symm (evenSumPhi0_ne_evenSumPhi1 w z)
    · exact congrArg Sum.inr (Subtype.ext (funext fun i => Int.cast_injective (α := ℝ) <| by
        have := congrFun (congrArg (fun u : ↥e8Lattice => u.val.ofLp) h) i
        dsimp only [evenSumPhi1, WithLp.ofLp_toLp] at this
        linarith))
  · rintro ⟨x, hx⟩
    obtain ⟨hz | hz, s, hs⟩ := mem_e8Lattice_iff.mp hx
    · choose z hz using hz
      have hev : Even (∑ i, z i) := ⟨s, Int.cast_injective (α := ℝ) (by
        push_cast
        rw [← two_mul, ← hs]
        exact Finset.sum_congr rfl fun i _ => (hz i).symm)⟩
      exact ⟨Sum.inl ⟨z, hev⟩, Subtype.ext (by ext i; exact (hz i).symm)⟩
    · choose z hz using hz
      have hev : Even (∑ i, z i) := ⟨s - 2, Int.cast_injective (α := ℝ) (by
        have hsum : ∑ i : Fin 8, (z i : ℝ) + 4 = 2 * (s : ℝ) := by
          rw [← hs]
          simp_rw [hz, Finset.sum_add_distrib]
          norm_num
        cast_linarith)⟩
      exact ⟨Sum.inr ⟨z, hev⟩, Subtype.ext (by ext i; exact (hz i).symm)⟩

/-- Unconditional lattice-sum identity for `e8ThetaForm`: on the upper half-plane,
`e8ThetaForm τ = ∑' x : e8Lattice, cexp (π * I * ‖x‖² * τ)` (`= ∑' x : e8Lattice, q^(‖x‖² / 2)`). -/
theorem hasSum_e8ThetaForm (τ : ℍ) :
    HasSum (fun x : ↥e8Lattice =>
        cexp (π * I * ((‖(x : EuclideanSpace ℝ (Fin 8))‖ ^ 2 : ℝ) : ℂ) * τ))
      (e8ThetaForm τ) := by
  let f0 : ℤ → ℂ := fun n => cexp (π * I * (n : ℂ) ^ 2 * τ)
  let f1 : ℤ → ℂ := fun n => cexp (π * I * ((n : ℂ) + 1 / 2) ^ 2 * τ)
  have hf0 : Summable fun n => ‖f0 n‖ := by
    have h := (summable_jacobiTheta₂_term_iff 0 (τ : ℂ)).mpr τ.coe_im_pos
    exact (summable_norm_iff.mpr h).congr fun n => by simp [f0, jacobiTheta₂_term]
  have hf1 : Summable fun n => ‖f1 n‖ := by
    have h := ((summable_jacobiTheta₂_term_iff ((τ : ℂ) / 2) (τ : ℂ)).mpr
      τ.coe_im_pos).norm.mul_left ‖cexp (π * I * τ / 4)‖
    refine h.congr fun n => ?_
    rw [← norm_mul, jacobiTheta₂_term, ← Complex.exp_add]
    congr 2
    ring
  obtain ⟨hs0, he0⟩ := tsum_even_sum_pow_eight f0 hf0
  obtain ⟨hs1, he1⟩ := tsum_even_sum_pow_eight f1 hf1
  have hphi0 : ∀ z,
      cexp (π * I * ((‖(evenSumPhi0 z : EuclideanSpace ℝ (Fin 8))‖ ^ 2 : ℝ) : ℂ) * τ) =
        ∏ i, f0 (z.val i) := fun z => by
    simp only [evenSumPhi0, f0, ← Complex.exp_sum, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
      sq_abs]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  have hphi1 : ∀ z,
      cexp (π * I * ((‖(evenSumPhi1 z : EuclideanSpace ℝ (Fin 8))‖ ^ 2 : ℝ) : ℂ) * τ) =
        ∏ i, f1 (z.val i) := fun z => by
    simp only [evenSumPhi1, f1, ← Complex.exp_sum, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
      sq_abs]
    congr 1
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
  have heq_val : e8ThetaForm τ =
      (∑' z : {z : Fin 8 → ℤ | Even (∑ i, z i)}, ∏ i, f0 (z.val i)) +
        (∑' z : {z : Fin 8 → ℤ | Even (∑ i, z i)}, ∏ i, f1 (z.val i)) := by
    rw [← he0, ← he1, e8Theta2_alt_eq_zero]
    change (e8Theta3 τ ^ 8 + e8Theta4 τ ^ 8 + e8Theta2 τ ^ 8) / 2 = _
    rw [e8Theta3_eq, e8Theta4_eq, e8Theta2_eq]
    ring
  rw [heq_val, ← (Equiv.ofBijective _ bijective_sumElim_evenSum).hasSum_iff]
  exact HasSum.sum (hs0.hasSum.congr_fun hphi0) (hs1.hasSum.congr_fun hphi1)

/-- The `q`-expansion of `e8ThetaForm` groups lattice vectors into spherical shells
`{x ∈ e8Lattice | ‖x‖ ^ 2 = 2 * a}` ([Zagier2008], §3.2, eq. (36), pp. 31, 34). -/
theorem e8ThetaForm_hasSum_qExpansion (τ : ℍ) :
    HasSum (fun a : ℕ =>
        (Set.ncard {x : EuclideanSpace ℝ (Fin 8) | x ∈ e8Lattice ∧ ‖x‖ ^ 2 = (2 * a : ℝ)} : ℂ) •
          Function.Periodic.qParam (1 : ℝ) τ ^ a)
      (e8ThetaForm τ) := by
  let sigmaEquiv :
      (Σ a : ℕ, {x : EuclideanSpace ℝ (Fin 8) | x ∈ e8Lattice ∧ ‖x‖ ^ 2 = (2 * a : ℝ)}) ≃
        ↥e8Lattice :=
    { toFun := fun ⟨_, x, hx, _⟩ => ⟨x, hx⟩
      invFun := fun ⟨x, hx⟩ =>
        ⟨(e8Lattice_norm_sq_even_nat hx).choose, x, hx,
          (e8Lattice_norm_sq_even_nat hx).choose_spec⟩
      left_inv := fun ⟨a, x, hx, hax⟩ => by
        have ha : (e8Lattice_norm_sq_even_nat hx).choose = a := Nat.cast_injective (R := ℝ) (by
          linarith [(e8Lattice_norm_sq_even_nat hx).choose_spec])
        subst ha
        rfl
      right_inv := fun _ => rfl }
  refine (sigmaEquiv.hasSum_iff.mpr (hasSum_e8ThetaForm τ)).sigma fun a => ?_
  have : Fintype {x : EuclideanSpace ℝ (Fin 8) | x ∈ e8Lattice ∧ ‖x‖ ^ 2 = (2 * a : ℝ)} :=
    (e8Lattice_shell_finite a).fintype
  have hconst : ∀ x : {x : EuclideanSpace ℝ (Fin 8) | x ∈ e8Lattice ∧ ‖x‖ ^ 2 = (2 * a : ℝ)},
      cexp (π * I * ((‖(sigmaEquiv ⟨a, x⟩ : EuclideanSpace ℝ (Fin 8))‖ ^ 2 : ℝ) : ℂ) * τ) =
        Function.Periodic.qParam (1 : ℝ) τ ^ a := fun x => by
    simp only [sigmaEquiv, Equiv.coe_fn_mk, x.property.2, Function.Periodic.qParam, ofReal_one,
      div_one, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [show (Set.ncard {x : EuclideanSpace ℝ (Fin 8) | x ∈ e8Lattice ∧ ‖x‖ ^ 2 = (2 * a : ℝ)} : ℂ) •
        Function.Periodic.qParam (1 : ℝ) τ ^ a =
      ∑ _ : {x : EuclideanSpace ℝ (Fin 8) | x ∈ e8Lattice ∧ ‖x‖ ^ 2 = (2 * a : ℝ)},
        Function.Periodic.qParam (1 : ℝ) τ ^ a by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul,
      ← Nat.card_eq_fintype_card]
    rfl]
  exact (hasSum_fintype _).congr_fun hconst

/-- Identification of the `E₈` theta series with the normalized weight-`4` Eisenstein series:
`Θ_{E₈} = E₄` ([Zagier2008], §3.2, p. 34, via `dim M₄(Γ₁) = 1`, §1.3 p. 10 / §2.1 p. 15). -/
theorem e8ThetaForm_eq_E4 : e8ThetaForm = E₄ := by
  have hE4_ne : E₄ ≠ 0 := EisensteinSeries.E_ne_zero _ ⟨2, rfl⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' E₄ hE4_ne).mp
    (Module.rank_eq_one_iff_finrank_eq_one.mp ModularForm.levelOne_weight_four_rank_one)
    e8ThetaForm
  have hlim1 : Tendsto (fun τ : ℍ => (c • E₄) τ) atImInfty (𝓝 c) := by
    simpa [mul_one] using
      (EisensteinSeries.tendsto_E_atImInfty (k := 4) (by norm_num) ⟨2, rfl⟩).const_mul c
  have hlim2 : Tendsto (fun τ : ℍ => (c • E₄) τ) atImInfty (𝓝 1) := by
    rw [hc]
    exact tendsto_e8Theta_atImInfty
  have hc1 : c = 1 := tendsto_nhds_unique hlim1 hlim2
  rw [← hc, hc1, one_smul]

end ThetaSeries

/-! ### 3. Exact spherical shell counts of `e8Lattice` -/

/-- Exact positive-radius spherical shell count of `e8Lattice` ([Zagier2008], §3.2, p. 34;
combined with §2.2 Proposition 5 eq. (13), pp. 16–17): for every `a ≥ 1`,
`ncard {x ∈ e8Lattice | ‖x‖ ^ 2 = 2 * a} = 240 * σ₃(a)`. -/
theorem e8Lattice_shell_ncard_pos (a : ℕ) (ha : 1 ≤ a) :
    Set.ncard {x : EuclideanSpace ℝ (Fin 8) | x ∈ e8Lattice ∧ ‖x‖ ^ 2 = (2 * a : ℝ)} =
      240 * σ 3 a := by
  have hq := ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
    e8ThetaForm_hasSum_qExpansion a
  rw [e8ThetaForm_eq_E4] at hq
  have hE4 : (eisensteinCoeff 1 a : ℂ) = (UpperHalfPlane.qExpansion 1 ModularForm.E₄).coeff a :=
    eisensteinCoeff_eq_qExpansion_coeff (k := 1) le_rfl ha
  have hcoeff : (eisensteinCoeff 1 a : ℂ) = ((240 * σ 3 a : ℕ) : ℂ) := by
    rw [eisensteinCoeff_one_eq]
    push_cast
    rfl
  exact Nat.cast_injective (R := ℂ) (hq.trans (hE4.symm.trans hcoeff))

/-- Exact spherical shell count of `e8Lattice` for every `a : ℕ`: `1` at `a = 0`, and
`240 * σ₃(a)` for `a ≥ 1` ([Zagier2008], §3.2, pp. 33–34). -/
theorem e8Lattice_shell_ncard (a : ℕ) :
    Set.ncard {x : EuclideanSpace ℝ (Fin 8) | x ∈ e8Lattice ∧ ‖x‖ ^ 2 = (2 * a : ℝ)} =
      if a = 0 then 1 else 240 * σ 3 a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa using congrArg Set.ncard e8Lattice_shell_zero
  · rw [ite_eq_right ha]
    exact e8Lattice_shell_ncard_pos a (Nat.pos_of_ne_zero ha)

/-! ### 4. Boundary and shell witnesses -/

private example :
    Set.ncard {x : EuclideanSpace ℝ (Fin 8) | x ∈ e8Lattice ∧ ‖x‖ ^ 2 = (2 * (0 : ℕ) : ℝ)} = 1 ∧
      Set.ncard {x : EuclideanSpace ℝ (Fin 8) | x ∈ e8Lattice ∧ ‖x‖ ^ 2 = (2 * (1 : ℕ) : ℝ)} =
        e8Roots.card ∧
      Set.ncard {x : EuclideanSpace ℝ (Fin 8) | x ∈ e8Lattice ∧ ‖x‖ ^ 2 = (2 * (1 : ℕ) : ℝ)} =
        240 ∧
      Set.ncard {x : EuclideanSpace ℝ (Fin 8) | x ∈ e8Lattice ∧ ‖x‖ ^ 2 = (2 * (2 : ℕ) : ℝ)} =
        2160 := by
  have hs1 : σ 3 1 = 1 := by decide
  have hs2 : σ 3 2 = 9 := by decide
  refine ⟨by simpa using e8Lattice_shell_ncard 0, ?_, ?_, ?_⟩
  · rw [e8Lattice_shell_ncard_pos 1 le_rfl, hs1, mul_one, card_e8Roots]
  · rw [e8Lattice_shell_ncard_pos 1 le_rfl, hs1, mul_one]
  · rw [e8Lattice_shell_ncard_pos 2 (by decide), hs2]

private example :
    (Set.ncard {x : EuclideanSpace ℝ (Fin 8) | x ∈ e8Lattice ∧ ‖x‖ ^ 2 = (2 * (1 : ℕ) : ℝ)} : ℚ) =
        eisensteinCoeff 1 1 ∧
      (WithLp.toLp 2 (fun i : Fin 8 => if i = 0 then (2 : ℝ) else 0) : EuclideanSpace ℝ (Fin 8)) ∈
        {x : EuclideanSpace ℝ (Fin 8) | x ∈ e8Lattice ∧ ‖x‖ ^ 2 = (2 * (2 : ℕ) : ℝ)} ∧
      (WithLp.toLp 2 ![1, 0, 0, 0, 0, 0, 0, 0] : EuclideanSpace ℝ (Fin 8)) ∉
        LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin 8))) e8Lattice := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · have hs1 : σ 3 1 = 1 := by decide
    rw [e8Lattice_shell_ncard_pos 1 le_rfl, hs1, mul_one, eisensteinCoeff_small_values.1]
    norm_num
  · refine mem_e8Lattice_iff.mpr ⟨Or.inl fun i => ⟨if i = 0 then 2 else 0,
      by split_ifs with hi <;> simp [hi]⟩, ⟨1, ?_⟩⟩
    rw [Fin.sum_univ_eight]
    simp [Fin.ext_iff]
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
    simp [Fin.ext_iff]
    norm_num
  · rw [dualSubmodule_e8Lattice_eq]
    intro h
    obtain ⟨-, s, hs⟩ := mem_e8Lattice_iff.mp h
    rw [Fin.sum_univ_eight] at hs
    norm_num at hs
    have hs' : (1 : ℤ) = 2 * s := by exact_mod_cast hs
    omega

end Cslib.ForMathlib.ZLattice
