/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.MatrixCalculus
public import CslibFrontier.Probability.Product
import CslibFrontier.Foundations.LinearAlgebra.Matrix.OperatorJensen
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Master MGF Bound and Matrix Bernstein Inequalities

This module proves the master moment generating function bound and one-sided and two-sided
Matrix Bernstein tail inequalities for sums of independent Hermitian random matrices under
standard Lean axioms, building on Lieb's concavity theorem in
`CslibFrontier.Probability.MatrixCalculus` and operator monotonicity of `Real.log` in
`CslibFrontier.Foundations.LinearAlgebra.Matrix.OperatorJensen` ([Lieb1973]; [Tropp2012]).

## Main results

* `tropp_master_mgf`: master trace-exponential MGF inequality for sums of independent Hermitian
  random matrices ([Tropp2012, Theorem 3.6]).
* `matrix_bernstein_tail`: one-sided Matrix Bernstein tail inequality for the largest eigenvalue
  ([Tropp2012, Theorem 1.4]).
* `matrix_bernstein_abs_tail`: two-sided Matrix Bernstein tail inequality for the spectral radius.

## References

* [E. H. Lieb, *Convex trace functions and the Wigner–Yanase–Dyson conjecture*][Lieb1973]
* [J. A. Tropp, *User-Friendly Tail Bounds for Sums of Random Matrices*][Tropp2012]
-/

public section

namespace Cslib.Probability

open Cslib.Probability.PMF Finset Matrix MeasureTheory
open scoped BigOperators ComplexOrder

/-! ### Tropp's Master MGF Bound and Matrix Bernstein Inequality -/

private theorem tropp_master_mgf_shift.{u, v} {ι : Type u} [Fintype ι] [DecidableEq ι] :
    ∀ (m : ℕ) {α : Fin m → Type v} [∀ k, Fintype (α k)]
      (p : ∀ k : Fin m, PMF (α k)) (X : ∀ k : Fin m, α k → Matrix ι ι ℂ)
      (_ : ∀ k a, (X k a).IsHermitian) (H : Matrix ι ι ℂ) (_ : H.IsHermitian),
      ∑ ω : ∀ k, α k, (pi p ω).toReal * (matExp (H + ∑ k, X k (ω k))).trace.re ≤
        (matExp (H + ∑ k, matLog (∑ a, (p k a).toReal • matExp (X k a)))).trace.re := by
  intro m
  induction m with
  | zero =>
    intro α _ p X _ H _
    simp [pi_apply]
  | succ m ih =>
    intro α _ p X hX H hH
    let e : (∀ k : Fin (m + 1), α k) ≃ α 0 × (∀ k : Fin m, α k.succ) :=
      { toFun := fun ω ↦ (ω 0, fun k ↦ ω k.succ)
        invFun := fun q ↦ Fin.cons q.1 q.2
        left_inv := fun ω ↦ by ext k; refine Fin.cases rfl (fun _ ↦ rfl) k
        right_inv := fun q ↦ Prod.ext rfl (by ext _; rfl) }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hsplit_pi : ∀ a (τ : ∀ k : Fin m, α k.succ),
        (pi p (e.symm (a, τ))).toReal =
          (p 0 a).toReal * (pi (fun k : Fin m ↦ p k.succ) τ).toReal := by
      intro a τ
      simp only [e, Equiv.coe_fn_symm_mk, pi_apply, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ, ENNReal.toReal_mul]
    have hsplit_sum : ∀ a (τ : ∀ k : Fin m, α k.succ),
        H + ∑ k : Fin (m + 1), X k (e.symm (a, τ) k) =
        (H + X 0 a) + ∑ k : Fin m, X k.succ (τ k) := by
      intro a τ
      simp only [e, Equiv.coe_fn_symm_mk, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        add_assoc]
    have hstep1 : (∑ a : α 0, ∑ τ : ∀ k : Fin m, α k.succ,
          (pi p (e.symm (a, τ))).toReal * (matExp (H + ∑ k, X k (e.symm (a, τ) k))).trace.re) ≤
        ∑ a : α 0, (p 0 a).toReal *
          (matExp ((H + ∑ k : Fin m, matLog (∑ b, (p k.succ b).toReal • matExp (X k.succ b))) +
            matLog (matExp (X 0 a)))).trace.re := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      simp_rw [hsplit_pi, hsplit_sum, mul_assoc, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hih := ih (fun k : Fin m ↦ p k.succ) (fun k : Fin m ↦ X k.succ)
        (fun k b ↦ hX k.succ b) (H + X 0 a) (hH.add (hX 0 a))
      rw [matLog_matExp (hX 0 a)]
      have hcomm : (H + X 0 a) +
            ∑ k : Fin m, matLog (∑ b, (p k.succ b).toReal • matExp (X k.succ b)) =
          (H + ∑ k : Fin m, matLog (∑ b, (p k.succ b).toReal • matExp (X k.succ b))) + X 0 a := by
        abel
      rwa [hcomm] at hih
    refine hstep1.trans ?_
    have hHtail :
        (H + ∑ k : Fin m, matLog (∑ b, (p k.succ b).toReal • matExp (X k.succ b))).IsHermitian := by
      refine hH.add (isHermitian_finset_sum Finset.univ _ fun k _ ↦ ?_)
      rw [matLog_eq_cfc]
      exact cfc_predicate Real.log _
    have hlieb := lieb_concavity hHtail (fun a ↦ (p 0 a).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      (sum_toReal (p 0)) (fun a ↦ matExp (X 0 a)) (fun a ↦ posDef_matExp (hX 0 a))
    have hrew : (H + ∑ k : Fin m, matLog (∑ b, (p k.succ b).toReal • matExp (X k.succ b))) +
          matLog (∑ a, (p 0 a).toReal • matExp (X 0 a)) =
        H + ∑ k : Fin (m + 1), matLog (∑ a, (p k a).toReal • matExp (X k a)) := by
      rw [Fin.sum_univ_succ]; abel
    rwa [hrew] at hlieb

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Tropp's master moment generating function bound for sums of independent finite-support
Hermitian random matrices:
`\E \Tr \exp(\sum_{k=1}^m X_k) ≤ \Tr \exp(\sum_{k=1}^m \log \E \exp X_k)`. -/
theorem tropp_master_mgf {m : ℕ} {α : Fin m → Type*} [∀ k, Fintype (α k)]
    (p : ∀ k : Fin m, PMF (α k)) (X : ∀ k : Fin m, α k → Matrix ι ι ℂ)
    (hX : ∀ k a, (X k a).IsHermitian) :
    ∑ ω : ∀ k, α k, (pi p ω).toReal * (matExp (∑ k, X k (ω k))).trace.re ≤
      (matExp (∑ k, matLog (∑ a, (p k a).toReal • matExp (X k a)))).trace.re := by
  simpa using tropp_master_mgf_shift m p X hX 0 Matrix.isHermitian_zero

/-- `t ↦ 1 + t + t ^ 2 / 2 - exp t` is antitone on `ℝ` (its derivative `1 + t - exp t` is `≤ 0`),
giving both `exp u ≤ 1 + u + u ^ 2 / 2` for `u ≤ 0` and `1 + t + t ^ 2 / 2 ≤ exp t` for `t ≥ 0`. -/
private theorem antitone_one_add_add_sq_sub_exp :
    Antitone (fun t : ℝ ↦ 1 + t + t ^ 2 / 2 - Real.exp t) := by
  refine antitone_of_deriv_nonpos (by fun_prop) fun t ↦ ?_
  have hd : HasDerivAt (fun s : ℝ ↦ 1 + s + s ^ 2 / 2 - Real.exp s) (1 + t - Real.exp t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s + s ^ 2 / 2) (0 + 1 + (2 : ℕ) * t ^ 1 / 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).div_const 2)
    convert h1.sub (Real.hasDerivAt_exp t) using 1
    norm_num
  rw [hd.deriv]
  linarith [Real.add_one_le_exp t]

/-- Elementary Bernstein MGF scalar inequality: for `x ≤ L`, `0 < L`, `0 < θ`, and `θ L < 3`,
`\exp(\theta x) ≤ 1 + \theta x + \frac{\theta^2 / 2}{1 - \theta L / 3} x^2`. -/
private theorem exp_le_one_add_add_bernstein {x L θ : ℝ} (hL : 0 < L) (hθ : 0 < θ)
    (hθL : θ * L < 3) (hx : x ≤ L) :
    Real.exp (θ * x) ≤ 1 + θ * x + ((θ ^ 2 / 2) / (1 - θ * L / 3)) * x ^ 2 := by
  have hden : 0 < 1 - θ * L / 3 := by linarith
  set u := θ * x
  have hu : u ≤ θ * L := mul_le_mul_of_nonneg_left hx hθ.le
  suffices h : Real.exp u ≤ 1 + u + (u ^ 2 / 2) / (1 - θ * L / 3) by
    convert h using 1
    ring
  by_cases hu0 : u ≤ 0
  · have h0 := antitone_one_add_add_sq_sub_exp hu0
    simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      Real.exp_zero, sub_self] at h0
    have hge1 : 1 ≤ (1 - θ * L / 3)⁻¹ := (one_le_inv₀ hden).mpr (by linarith [mul_pos hθ hL])
    have hq : u ^ 2 / 2 ≤ (u ^ 2 / 2) / (1 - θ * L / 3) := by
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_right (by positivity) hge1
    linarith
  · push Not at hu0
    have hu3 : u < 3 := by linarith
    have hpsi : MonotoneOn
        (fun s : ℝ ↦ (1 + 2 * s / 3 + s ^ 2 / 6) * Real.exp (-s) - (1 - s / 3))
        (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun s hs ↦ ?_
      have hs0 : 0 ≤ s := Set.mem_Ici.mp (interior_subset hs)
      have hd : HasDerivAt
          (fun x : ℝ ↦ (1 + 2 * x / 3 + x ^ 2 / 6) * Real.exp (-x) - (1 - x / 3))
          ((1 - (1 + s + s ^ 2 / 2) * Real.exp (-s)) / 3) s := by
        have hp : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x / 3 + x ^ 2 / 6) (2 / 3 + s / 3) s := by
          have h1 : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x / 3) (0 + 2 * 1 / 3) s :=
            (hasDerivAt_const s (1 : ℝ)).add (((hasDerivAt_id s).const_mul 2).div_const 3)
          have h2 : HasDerivAt (fun x : ℝ ↦ 1 + 2 * x / 3 + x ^ 2 / 6)
              (0 + 2 * 1 / 3 + (2 : ℕ) * s ^ 1 / 6) s :=
            h1.add ((hasDerivAt_pow 2 s).div_const 6)
          convert h2 using 1
          norm_num
          ring
        have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
          simpa using (hasDerivAt_id s).neg.exp
        have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x / 3) (-(1 / 3)) s := by
          have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x / 3) (0 - 1 / 3) s :=
            (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).div_const 3)
          convert h1 using 1
          ring
        convert (hp.mul he).sub hlin using 1
        ring
      rw [hd.deriv]
      have hquad : 1 + s + s ^ 2 / 2 ≤ Real.exp s := by
        have h0 := antitone_one_add_add_sq_sub_exp hs0
        simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
          Real.exp_zero, sub_self] at h0
        linarith
      have hmul := mul_le_mul_of_nonneg_right hquad (Real.exp_pos (-s)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    have h0 := hpsi (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu0.le) hu0.le
    simp only [mul_zero, zero_div, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, neg_zero, Real.exp_zero, mul_one, sub_zero, sub_self] at h0
    have hmul := mul_le_mul_of_nonneg_right h0 (Real.exp_pos u).le
    rw [zero_mul, sub_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      mul_one] at hmul
    have hdenu : 0 < 1 - u / 3 := by linarith
    have hle_div : Real.exp u ≤ (1 + 2 * u / 3 + u ^ 2 / 6) / (1 - u / 3) :=
      (le_div_iff₀' hdenu).mpr (by linarith)
    have heq_rhs : (1 + 2 * u / 3 + u ^ 2 / 6) / (1 - u / 3) =
        1 + u + (u ^ 2 / 2) / (1 - u / 3) := by
      field_simp [hdenu.ne']
      ring
    have hmono_den : (u ^ 2 / 2) / (1 - u / 3) ≤ (u ^ 2 / 2) / (1 - θ * L / 3) :=
      div_le_div_of_nonneg_left (by positivity) hden (by linarith)
    linarith

/-- Quadratic continuous functional calculus identity for Hermitian matrices:
`cfc (fun x ↦ a + b * x + c * x ^ 2) A = a • 1 + b • A + c • (A * A)`. -/
private theorem cfc_quad_eq {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (a b c : ℝ) :
    cfc (fun x : ℝ ↦ a + b * x + c * x ^ 2) A = a • (1 : Matrix ι ι ℂ) + b • A + c • (A * A) := by
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := by
    rw [continuousOn_iff_continuous_domRestrict]
    fun_prop
  rw [cfc_add A (fun x : ℝ ↦ a + b * x) (fun x : ℝ ↦ c * x ^ 2) (hcont _) (hcont _),
    hA.cfc_affine a b, cfc_const_mul c (fun x : ℝ ↦ x ^ 2) A (hcont _),
    cfc_pow_id (R := ℝ) A 2 hA.isSelfAdjoint, sq]

/-- Zero-variance degenerate case of Matrix Bernstein: if `∑_k E[X_k^2] ⪯ 0`, every supported
summand vanishes, so the upper tail at any `t > 0` has probability `0`. -/
private theorem matrix_bernstein_tail_of_var_zero {m : ℕ} {α : Fin m → Type*} [∀ k, Fintype (α k)]
    (p : ∀ k : Fin m, PMF (α k)) (X : ∀ k : Fin m, α k → Matrix ι ι ℂ)
    (hX : ∀ k a, (X k a).IsHermitian) {t : ℝ} (ht : 0 < t)
    (hvar : (-(∑ k, ∑ a, (p k a).toReal • (X k a * X k a))).PosSemidef) :
    ((pi p).toOuterMeasure { ω | ∃ i : ι,
      t ≤ (isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k))
        (fun k _ ↦ hX k (ω k))).eigenvalues i }).toReal = 0 := by
  classical
  have hterm_nn (k : Fin m) (a : α k) : 0 ≤ (p k a).toReal * (X k a * X k a).trace.re := by
    have hsq : X k a * X k a = (X k a)ᴴ * X k a := by rw [(hX k a).eq]
    have hnn := (Complex.nonneg_iff.mp
      ((hsq ▸ Matrix.posSemidef_conjTranspose_mul_self (X k a)).trace_mul_nonneg
        Matrix.PosSemidef.one)).1
    simp only [Matrix.mul_one] at hnn
    exact mul_nonneg ENNReal.toReal_nonneg hnn
  have hsum_tr : ∑ k, ∑ a, (p k a).toReal * (X k a * X k a).trace.re = 0 := by
    have h1 : 0 ≤ ∑ k, ∑ a, (p k a).toReal * (X k a * X k a).trace.re :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun a _ ↦ hterm_nn k a
    have h2 : 0 ≤ (-(∑ k, ∑ a, (p k a).toReal • (X k a * X k a))).trace.re := by
      simpa using (Complex.nonneg_iff.mp (hvar.trace_mul_nonneg Matrix.PosSemidef.one)).1
    have hrew : (∑ k, ∑ a, (p k a).toReal • (X k a * X k a)).trace.re =
        ∑ k, ∑ a, (p k a).toReal * (X k a * X k a).trace.re := by
      simp only [Matrix.trace_sum, Complex.re_sum, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    simp only [Matrix.trace_neg, Complex.neg_re, hrew] at h2
    linarith
  have hsupp_zero (k : Fin m) (a : α k) (hpne : (p k a).toReal ≠ 0) : X k a = 0 := by
    have hle : (p k a).toReal * (X k a * X k a).trace.re ≤
        ∑ k', ∑ a', (p k' a').toReal * (X k' a' * X k' a').trace.re :=
      (Finset.single_le_sum (f := fun a' ↦ (p k a').toReal * (X k a' * X k a').trace.re)
        (fun a' _ ↦ hterm_nn k a') (Finset.mem_univ a)).trans
        (Finset.single_le_sum
          (f := fun k' ↦ ∑ a', (p k' a').toReal * (X k' a' * X k' a').trace.re)
          (fun k' _ ↦ Finset.sum_nonneg fun a' _ ↦ hterm_nn k' a') (Finset.mem_univ k))
    have htr_ka := (mul_eq_zero.mp (le_antisymm (hle.trans_eq hsum_tr) (hterm_nn k a))).resolve_left
      hpne
    exact (hX k a).eq_zero_of_re_trace_mul_self_eq_zero htr_ka
  rw [toOuterMeasure_toReal_eq_sum_ite]
  refine Finset.sum_eq_zero fun ω _ ↦ ?_
  by_cases hm : ∃ i : ι, t ≤ (isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k))
      (fun k _ ↦ hX k (ω k))).eigenvalues i
  · by_cases hpi : pi p ω = 0
    · simp [hm, hpi]
    · exfalso
      have hS0 : ∑ k, X k (ω k) = 0 := Finset.sum_eq_zero fun k _ ↦ hsupp_zero k (ω k) fun h0 ↦
        hpi (by
          rw [pi_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ k)
            ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (PMF.apply_ne_top _ _)))
      have hS := isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k)) (fun k _ ↦ hX k (ω k))
      rcases hm with ⟨i, hi⟩
      have hvec := hS.mulVec_eigenvectorBasis i
      have hmul0 : (∑ k, X k (ω k)) *ᵥ (hS.eigenvectorBasis i).ofLp = 0 := by
        conv_lhs => arg 1; rw [hS0]
        exact Matrix.zero_mulVec _
      rw [hmul0] at hvec
      have hne_v : (hS.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
        have h1 := hS.eigenvectorBasis.orthonormal.1 i
        have : ‖hS.eigenvectorBasis i‖ = 0 := by
          rw [PiLp.norm_eq_of_L2]
          simp [h0]
        linarith
      rcases Function.ne_iff.mp hne_v with ⟨j, hj⟩
      have hcoord := congrFun hvec j
      simp only [Pi.zero_apply, Pi.smul_apply, Complex.real_smul] at hcoord
      have heig0 : hS.eigenvalues i = 0 :=
        Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hcoord.symm).resolve_right hj)
      linarith
  · simp [hm]

/-- Matrix Laplace/Markov bound ([Tropp2012, Proposition 3.1]): for any Hermitian random matrix
`S ω` and `θ > 0`, `exp(θ t) · Pr[λ_max(S) ≥ t] ≤ E[Tr exp(θ S)]`. -/
private theorem exp_mul_prob_max_eig_ge_le_trace_matExp {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    (S : Ω → Matrix ι ι ℂ) (hS : ∀ ω, (S ω).IsHermitian) {θ t : ℝ} (hθ : 0 < θ) :
    Real.exp (θ * t) * (μ.toOuterMeasure { ω | ∃ i : ι, t ≤ (hS ω).eigenvalues i }).toReal ≤
      ∑ ω, (μ ω).toReal * (matExp (θ • S ω)).trace.re := by
  classical
  have hmeas : (μ.toOuterMeasure { ω | ∃ i : ι, t ≤ (hS ω).eigenvalues i }).toReal =
      ∑ ω, if ∃ i : ι, t ≤ (hS ω).eigenvalues i then (μ ω).toReal else 0 := by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    exact Finset.sum_congr rfl fun ω _ ↦ by
      simp only [Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
  rw [hmeas, Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  have hθS := isHermitian_real_smul θ (hS ω)
  have htr_pos : 0 ≤ (matExp (θ • S ω)).trace.re := by
    rw [matExp_eq_cfc, ← RCLike.re_to_complex, hθS.re_trace_cfc Real.exp]
    exact Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
  split_ifs with hev
  · rcases hev with ⟨i₀, hi₀⟩
    rw [mul_comm (Real.exp (θ * t))]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    have htr_eq : (matExp (θ • S ω)).trace.re = ∑ i, Real.exp (θ * (hS ω).eigenvalues i) := by
      rw [matExp_smul_eq_cfc (hS ω) θ]
      exact (hS ω).re_trace_cfc _
    rw [htr_eq]
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi₀ hθ.le)).trans
      (Finset.single_le_sum (f := fun i ↦ Real.exp (θ * (hS ω).eigenvalues i))
        (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i₀))
  · rw [mul_zero]
    exact mul_nonneg ENNReal.toReal_nonneg htr_pos

/-- Per-summand Matrix Bernstein CGF bound ([Tropp2012, Lemma 6.7]): for a zero-mean Hermitian
random matrix `X` with eigenvalues `≤ L`, `0 < θ`, and `θ L < 3`,
`log E[exp(θ X)] ⪯ ((θ^2 / 2) / (1 - θ L / 3)) • E[X^2]`. -/
private theorem matLog_expect_matExp_le_bernstein {β : Type*} [Fintype β] (q : PMF β)
    (Y : β → Matrix ι ι ℂ) (hY : ∀ a, (Y a).IsHermitian)
    (hmean : ∑ a, (q a).toReal • Y a = 0) {L θ : ℝ} (hL : 0 < L) (hθ : 0 < θ) (hθL : θ * L < 3)
    (hbound : ∀ a i, (hY a).eigenvalues i ≤ L) :
    (((θ ^ 2 / 2) / (1 - θ * L / 3)) • (∑ a, (q a).toReal • (Y a * Y a)) -
      matLog (∑ a, (q a).toReal • matExp (θ • Y a))).PosSemidef := by
  classical
  set g : ℝ := (θ ^ 2 / 2) / (1 - θ * L / 3)
  have hg_nonneg : 0 ≤ g := by
    have : 0 < 1 - θ * L / 3 := by linarith
    positivity
  have hw_sum : ∑ a : β, (q a).toReal = 1 := sum_toReal q
  have hE_pd : (∑ a, (q a).toReal • matExp (θ • Y a)).PosDef :=
    posDef_finset_sum_smul (fun a ↦ (q a).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
      (by rw [hw_sum]; exact zero_lt_one) (fun a ↦ matExp (θ • Y a))
      fun a ↦ posDef_matExp (isHermitian_real_smul θ (hY a))
  have hV_psd : (∑ a, (q a).toReal • (Y a * Y a)).PosSemidef := posSemidef_sum _ fun a _ ↦ by
    rw [show Y a * Y a = (Y a)ᴴ * Y a by rw [(hY a).eq]]
    exact (Matrix.posSemidef_conjTranspose_mul_self (Y a)).smul ENNReal.toReal_nonneg
  have hstepA : ((1 : Matrix ι ι ℂ) + g • (∑ a, (q a).toReal • (Y a * Y a)) -
      ∑ a, (q a).toReal • matExp (θ • Y a)).PosSemidef := by
    have hrew : (1 : Matrix ι ι ℂ) + g • (∑ a, (q a).toReal • (Y a * Y a)) -
        ∑ a, (q a).toReal • matExp (θ • Y a) =
        ∑ a, (q a).toReal •
          ((1 : Matrix ι ι ℂ) + θ • Y a + g • (Y a * Y a) - matExp (θ • Y a)) := by
      have h1_sum : (1 : Matrix ι ι ℂ) = ∑ a, (q a).toReal • (1 : Matrix ι ι ℂ) := by
        rw [← Finset.sum_smul, hw_sum, one_smul]
      have hzero : ∑ a, (q a).toReal • (θ • Y a) = 0 := by
        have h1 : θ • ∑ a, (q a).toReal • Y a = 0 := by rw [hmean, smul_zero]
        rw [Finset.smul_sum] at h1
        rw [← h1]
        exact Finset.sum_congr rfl fun a _ ↦ smul_comm _ _ _
      have hsum_g : g • ∑ a, (q a).toReal • (Y a * Y a) =
          ∑ a, (q a).toReal • (g • (Y a * Y a)) := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ smul_comm _ _ _
      simp_rw [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [← h1_sum, hzero, add_zero, hsum_g]
    rw [hrew]
    refine posSemidef_sum _ fun a _ ↦ Matrix.PosSemidef.smul ?_ ENNReal.toReal_nonneg
    have hpoly : (1 : Matrix ι ι ℂ) + θ • Y a + g • (Y a * Y a) =
        cfc (fun x : ℝ ↦ 1 + θ * x + g * x ^ 2) (Y a) := by
      simpa only [one_smul] using (cfc_quad_eq (hY a) 1 θ g).symm
    rw [hpoly, matExp_smul_eq_cfc (hY a) θ]
    exact Matrix.le_iff.mp ((hY a).cfc_le_cfc_iff.mpr fun i ↦
      exp_le_one_add_add_bernstein hL hθ hθL (hbound a i))
  set V := g • ∑ a, (q a).toReal • (Y a * Y a)
  have hVh : V.IsHermitian := (hV_psd.smul hg_nonneg).isHermitian
  have hstepB : (matExp V - ((1 : Matrix ι ι ℂ) + V)).PosSemidef := by
    have h1V : (1 : Matrix ι ι ℂ) + V = cfc (fun x : ℝ ↦ (1 : ℝ) + x) V := by
      simpa only [one_smul, one_mul] using (hVh.cfc_affine 1 1).symm
    rw [matExp_eq_cfc, h1V]
    exact Matrix.le_iff.mp (hVh.cfc_le_cfc_iff.mpr fun i ↦ by
      linarith [Real.add_one_le_exp (hVh.eigenvalues i)])
  have hle_exp : (matExp V - ∑ a, (q a).toReal • matExp (θ • Y a)).PosSemidef := by
    rw [show matExp V - ∑ a, (q a).toReal • matExp (θ • Y a) =
        (matExp V - ((1 : Matrix ι ι ℂ) + V)) +
        ((1 : Matrix ι ι ℂ) + V - ∑ a, (q a).toReal • matExp (θ • Y a)) by abel]
    exact hstepB.add hstepA
  exact (open scoped MatrixOrder in by
    have hmono := Cslib.ForMathlib.Matrix.loewnerHeinz_log hE_pd (Matrix.le_iff.mpr hle_exp)
    rw [← matLog_eq_cfc, ← matLog_eq_cfc, matLog_matExp hVh] at hmono
    exact Matrix.le_iff.mp hmono)

/-- Tropp's Matrix Bernstein Inequality (upper tail for largest eigenvalue, [Tropp2012,
Theorem 1.4]): for independent finite-support Hermitian matrices `X k` with zero mean, one-sided
eigenvalue bound `λ_max(X k) ≤ L`, and matrix variance `∑ k, E[(X k)^2] ⪯ v • I`, for every `t > 0`:
`\Pr(\lambda_{\max}(\sum_k X_k) ≥ t) ≤ d \exp\left(-\frac{t^2 / 2}{v + L t / 3}\right)`. -/
theorem matrix_bernstein_tail {m : ℕ} {α : Fin m → Type*} [∀ k, Fintype (α k)]
    (p : ∀ k : Fin m, PMF (α k)) (X : ∀ k : Fin m, α k → Matrix ι ι ℂ)
    (hX : ∀ k a, (X k a).IsHermitian)
    (hmean : ∀ k, ∑ a, (p k a).toReal • X k a = 0)
    {L v t : ℝ} (hL : 0 < L) (hv : 0 ≤ v) (ht : 0 < t)
    (hbound : ∀ k a i, (hX k a).eigenvalues i ≤ L)
    (hvar : ((v : ℝ) • (1 : Matrix ι ι ℂ) -
      ∑ k, ∑ a, (p k a).toReal • (X k a * X k a)).PosSemidef) :
    ((pi p).toOuterMeasure { ω | ∃ i : ι,
      t ≤ (isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k))
        (fun k _ ↦ hX k (ω k))).eigenvalues i }).toReal ≤
      (Fintype.card ι : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + L * t / 3)) := by
  classical
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp only [zero_smul, zero_sub] at hvar
    rw [matrix_bernstein_tail_of_var_zero p X hX ht hvar]
    positivity
  set θ : ℝ := t / (v + L * t / 3)
  have hden_pos : 0 < v + L * t / 3 := by positivity
  have hθ_pos : 0 < θ := div_pos ht hden_pos
  have hθL : θ * L < 3 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
    linarith
  have h1m : 0 < 1 - θ * L / 3 := by linarith
  set g : ℝ := (θ ^ 2 / 2) / (1 - θ * L / 3)
  have hg_nonneg : 0 ≤ g := by positivity
  have hmarkov := exp_mul_prob_max_eig_ge_le_trace_matExp (pi p)
    (fun ω ↦ ∑ k, X k (ω k)) (fun ω ↦ isHermitian_finset_sum _ _ fun k _ ↦ hX k (ω k)) (t := t)
    hθ_pos
  have hmgf := tropp_master_mgf p (fun k a ↦ θ • X k a) (fun k a ↦ isHermitian_real_smul θ (hX k a))
  simp_rw [← Finset.smul_sum] at hmgf
  have hlog_le (k : Fin m) :=
    matLog_expect_matExp_le_bernstein (p k) (X k) (hX k) (hmean k) hL hθ_pos hθL (hbound k)
  have hsum_psd : ((g * v) • (1 : Matrix ι ι ℂ) -
      ∑ k, matLog (∑ a, (p k a).toReal • matExp (θ • X k a))).PosSemidef := by
    have h1 : (g * v) • (1 : Matrix ι ι ℂ) -
        ∑ k, matLog (∑ a, (p k a).toReal • matExp (θ • X k a)) =
        g • (v • (1 : Matrix ι ι ℂ) - ∑ k, ∑ a, (p k a).toReal • (X k a * X k a)) +
        ∑ k, (g • (∑ a, (p k a).toReal • (X k a * X k a)) -
          matLog (∑ a, (p k a).toReal • matExp (θ • X k a))) := by
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, smul_sub, mul_smul]
      abel
    rw [h1]
    exact (hvar.smul hg_nonneg).add (posSemidef_sum _ fun k _ ↦ hlog_le k)
  have hL_herm : (∑ k, matLog (∑ a, (p k a).toReal • matExp (θ • X k a))).IsHermitian :=
    isHermitian_finset_sum Finset.univ _ fun k _ ↦ by
      rw [matLog_eq_cfc]
      exact cfc_predicate Real.log _
  have htr_mono := trace_matExp_mono hL_herm (isHermitian_real_smul (g * v) Matrix.isHermitian_one)
    hsum_psd
  have htr_const : (matExp ((g * v) • (1 : Matrix ι ι ℂ))).trace.re =
      (Fintype.card ι : ℝ) * Real.exp (g * v) := by
    rw [matExp_real_smul_one, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
  have hcomb := hmarkov.trans (hmgf.trans (htr_mono.trans htr_const.le))
  have hexp_eq : g * v - θ * t = -(t ^ 2 / 2) / (v + L * t / 3) := by
    dsimp only [g, θ]
    field_simp [hden_pos.ne', h1m.ne']
    ring
  calc ((pi p).toOuterMeasure { ω | ∃ i : ι,
        t ≤ (isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k))
          (fun k _ ↦ hX k (ω k))).eigenvalues i }).toReal
      ≤ ((Fintype.card ι : ℝ) * Real.exp (g * v)) / Real.exp (θ * t) :=
        (le_div_iff₀' (Real.exp_pos _)).mpr hcomb
    _ = (Fintype.card ι : ℝ) * Real.exp (g * v - θ * t) := by
        rw [mul_div_assoc, Real.exp_sub]
    _ = (Fintype.card ι : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + L * t / 3)) := by rw [hexp_eq]

private theorem neg_mem_spectrum_neg {A : Matrix ι ι ℂ} {r : ℝ}
    (hr : r ∈ spectrum ℝ A) : -r ∈ spectrum ℝ (-A) := by
  rw [spectrum.mem_iff] at hr ⊢
  intro hu
  apply hr
  have heq : algebraMap ℝ (Matrix ι ι ℂ) r - A = -(algebraMap ℝ (Matrix ι ι ℂ) (-r) - (-A)) := by
    simp [map_neg, sub_eq_add_neg, add_comm]
  rw [heq]
  exact hu.neg

/-- Two-sided Tropp Matrix Bernstein inequality for operator norm (max absolute eigenvalue). -/
theorem matrix_bernstein_abs_tail {m : ℕ} {α : Fin m → Type*} [∀ k, Fintype (α k)]
    (p : ∀ k : Fin m, PMF (α k)) (X : ∀ k : Fin m, α k → Matrix ι ι ℂ)
    (hX : ∀ k a, (X k a).IsHermitian)
    (hmean : ∀ k, ∑ a, (p k a).toReal • X k a = 0)
    {L v t : ℝ} (hL : 0 < L) (hv : 0 ≤ v) (ht : 0 < t)
    (hbound : ∀ k a i, |(hX k a).eigenvalues i| ≤ L)
    (hvar : ((v : ℝ) • (1 : Matrix ι ι ℂ) -
      ∑ k, ∑ a, (p k a).toReal • (X k a * X k a)).PosSemidef) :
    ((pi p).toOuterMeasure { ω | ∃ i : ι,
      t ≤ |(isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k))
        (fun k _ ↦ hX k (ω k))).eigenvalues i| }).toReal ≤
      2 * (Fintype.card ι : ℝ) * Real.exp (-(t ^ 2 / 2) / (v + L * t / 3)) := by
  classical
  have hpos := matrix_bernstein_tail p X hX hmean hL hv ht
    (fun k a i ↦ (le_abs_self _).trans (hbound k a i)) hvar
  have hnegX : ∀ k a, (-X k a).IsHermitian := fun k a ↦ (hX k a).neg
  have hneg_mean : ∀ k, ∑ a, (p k a).toReal • (-X k a) = 0 := by
    intro k; simp_rw [smul_neg, Finset.sum_neg_distrib, hmean k, neg_zero]
  have hneg_bound : ∀ k a i, (hnegX k a).eigenvalues i ≤ L := by
    intro k a i
    have hmem : (hnegX k a).eigenvalues i ∈ spectrum ℝ (-X k a) :=
      (hnegX k a).eigenvalues_mem_spectrum_real i
    have hneg_mem : -((hnegX k a).eigenvalues i) ∈ spectrum ℝ (X k a) := by
      simpa using neg_mem_spectrum_neg hmem
    rw [(hX k a).spectrum_real_eq_range_eigenvalues] at hneg_mem
    rcases hneg_mem with ⟨j, hj⟩
    have := (abs_le.mp (hbound k a j)).1
    linarith
  have hneg_var : ((v : ℝ) • (1 : Matrix ι ι ℂ) -
      ∑ k, ∑ a, (p k a).toReal • ((-X k a) * (-X k a))).PosSemidef := by
    simpa [neg_mul_neg] using hvar
  have hneg := matrix_bernstein_tail p (fun k a ↦ -X k a) hnegX hneg_mean hL hv ht
    hneg_bound hneg_var
  let evAll : Set (∀ k, α k) := { ω | ∃ i : ι,
    t ≤ |(isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k))
      (fun k _ ↦ hX k (ω k))).eigenvalues i| }
  let evA : Set (∀ k, α k) := { ω | ∃ i : ι,
    t ≤ (isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k))
      (fun k _ ↦ hX k (ω k))).eigenvalues i }
  let evB : Set (∀ k, α k) := { ω | ∃ i : ι,
    t ≤ (isHermitian_finset_sum Finset.univ (fun k ↦ -X k (ω k))
      (fun k _ ↦ hnegX k (ω k))).eigenvalues i }
  have hsub : evAll ⊆ evA ∪ evB := by
    intro ω ⟨i, hi⟩
    have hS := isHermitian_finset_sum Finset.univ (fun k ↦ X k (ω k)) (fun k _ ↦ hX k (ω k))
    rcases le_or_gt 0 (hS.eigenvalues i) with hge | hlt
    · left; exact ⟨i, by rwa [abs_of_nonneg hge] at hi⟩
    · right
      have hSn := isHermitian_finset_sum Finset.univ (fun k ↦ -X k (ω k))
        (fun k _ ↦ hnegX k (ω k))
      have hmem : hS.eigenvalues i ∈ spectrum ℝ (∑ k, X k (ω k)) :=
        hS.eigenvalues_mem_spectrum_real i
      have hneg_mem : -(hS.eigenvalues i) ∈ spectrum ℝ (∑ k, -X k (ω k)) := by
        rw [Finset.sum_neg_distrib]
        exact neg_mem_spectrum_neg hmem
      rw [hSn.spectrum_real_eq_range_eigenvalues] at hneg_mem
      rcases hneg_mem with ⟨j, hj⟩
      exact ⟨j, by rw [hj]; rwa [abs_of_neg hlt] at hi⟩
  have htoReal : ∀ s : Set (∀ k, α k),
      ((pi p).toOuterMeasure s).toReal =
        ∑ ω : ∀ k, α k, if ω ∈ s then (pi p ω).toReal else 0 := fun s ↦ by
    rw [toOuterMeasure_toReal_eq_sum_ite]
    exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp
  have hle : ((pi p).toOuterMeasure evAll).toReal ≤
      ((pi p).toOuterMeasure evA).toReal + ((pi p).toOuterMeasure evB).toReal := by
    rw [htoReal evAll, htoReal evA, htoReal evB, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    by_cases h1 : ω ∈ evAll
    · rcases hsub h1 with hA | hB
      · by_cases hB' : ω ∈ evB
        · simp only [h1, hA, hB', ↓reduceIte]; linarith [ENNReal.toReal_nonneg (a := pi p ω)]
        · simp [h1, hA, hB']
      · by_cases hA' : ω ∈ evA
        · simp only [h1, hA', hB, ↓reduceIte]; linarith [ENNReal.toReal_nonneg (a := pi p ω)]
        · simp [h1, hA', hB]
    · simp only [h1, ↓reduceIte]
      split_ifs <;> linarith [ENNReal.toReal_nonneg (a := pi p ω)]
  linarith

end Cslib.Probability
