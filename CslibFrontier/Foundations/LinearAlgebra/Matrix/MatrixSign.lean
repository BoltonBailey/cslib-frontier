/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
public import Mathlib.Analysis.CStarAlgebra.Matrix
import CslibFrontier.Foundations.Analysis.CubicSign
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Newton–Schulz Matrix-Sign Iteration and Perturbation Stability

This module formalizes the cubic Newton–Schulz matrix-sign iteration
`X_{k + 1} = (1 / 2) • X_k * (3 • 1 - X_k * X_k)` on finite-dimensional complex square matrices in
the `L2Operator` norm. For Hermitian contractions `A` (`‖A‖ ≤ 1`), `m` iterations preserve
Hermiticity and unit-ball membership while approximating the spectral sign / Helstrom observable
and the trace norm `A.traceNorm` via `(newtonSchulzSign m A * A).trace.re` within
`card ι * μ + κ * A.traceNorm` once `m ≥ ⌈5 * log (1 / μ)⌉₊ + ⌈4 * log (1 / κ)⌉₊`. It also proves
explicit Lipschitz stability under additive per-step `L2Operator` perturbations.

## Main definitions

* `Cslib.ForMathlib.Matrix.newtonSchulzStep`: one Newton–Schulz iteration step
  `(2 : ℝ)⁻¹ • (X * ((3 : ℝ) • 1 - X * X))`.
* `Cslib.ForMathlib.Matrix.newtonSchulzSign`: `m`-fold iterate `newtonSchulzStep^[m] A`.

## Main results

* `Cslib.ForMathlib.Matrix.isHermitian_newtonSchulzSign`,
  `Cslib.ForMathlib.Matrix.l2_opNorm_newtonSchulzSign_le_one`: preservation of Hermiticity and
  `‖·‖ ≤ 1`.
* `Cslib.ForMathlib.Matrix.re_trace_newtonSchulzSign_mul_bounds`: two-sided trace-norm overlap
  approximation for `newtonSchulzSign m A * A`.
* `Cslib.ForMathlib.Matrix.l2_opNorm_perturbed_newtonSchulz_le`: error amplification bound
  `5 ^ m * ρ₀ + (5 ^ m - 1) / 4 * ρ` for perturbed Newton–Schulz sequences.

## References

* [J. Watrous, *The Theory of Quantum Information*][Watrous2018] (§1.1, §3.1, trace-norm duality).
-/

public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Cslib.ForMathlib.Matrix

/-! ### Scalar Newton–Schulz Dynamics -/

section Scalar

private theorem continuous_cubicSignStep : Continuous cubicSignStep := by
  unfold cubicSignStep
  fun_prop

private theorem inv_le_pow_ceil_log {a t : ℝ} {k : ℕ} (ht : 0 < t) (ha1 : 1 < a)
    (ha : Real.exp 1 ≤ a ^ k) :
    (1 / t : ℝ) ≤ a ^ Nat.ceil ((k : ℝ) * Real.log (1 / t)) := by
  have hlog : (1 : ℝ) ≤ (k : ℝ) * Real.log a := by
    have h2 := Real.log_le_log (Real.exp_pos 1) ha
    rwa [Real.log_exp, Real.log_pow] at h2
  have h3 : Real.log (1 / t) ≤ (Nat.ceil ((k : ℝ) * Real.log (1 / t)) : ℝ) * Real.log a := by
    have hla : 0 < Real.log a := Real.log_pos ha1
    rcases le_total 0 (Real.log (1 / t)) with h | h
    · have h1 := mul_le_mul_of_nonneg_right hlog h
      have h2 := mul_le_mul_of_nonneg_right (Nat.le_ceil ((k : ℝ) * Real.log (1 / t))) hla.le
      nlinarith
    · exact h.trans (mul_nonneg (Nat.cast_nonneg _) hla.le)
  have h4 := Real.exp_le_exp.mpr h3
  rwa [Real.exp_log (one_div_pos.mpr ht), Real.exp_natCast_mul,
    Real.exp_log (zero_lt_one.trans ha1)] at h4

private theorem nsScalar_iter_close_of_ge {x μ κ : ℝ} (hxμ : μ ≤ x) (hx1 : x ≤ 1)
    (hμ0 : 0 < μ) (hκ0 : 0 < κ) {m : ℕ}
    (hm : Nat.ceil (5 * Real.log (1 / μ)) + Nat.ceil (4 * Real.log (1 / κ)) ≤ m) :
    1 - cubicSignStep^[m] x ≤ κ := by
  set k₁ : ℕ := Nat.ceil (5 * Real.log (1 / μ))
  set k₂ : ℕ := Nat.ceil (4 * Real.log (1 / κ))
  have hxpos : 0 < x := hμ0.trans_le hxμ
  have h54_pow : (1 / μ : ℝ) ≤ (5 / 4 : ℝ) ^ k₁ := by
    simpa only [Nat.cast_ofNat] using
      inv_le_pow_ceil_log (k := 5) hμ0 (by norm_num) (Real.exp_one_lt_three.le.trans (by norm_num))
  have hk₁ : (1 / 2 : ℝ) ≤ (11 / 8 : ℝ) ^ k₁ * μ := by
    have h1 := mul_le_mul_of_nonneg_right
      (h54_pow.trans (pow_le_pow_left₀ (b := 11 / 8) (by norm_num) (by norm_num) k₁)) hμ0.le
    rw [one_div_mul_cancel hμ0.ne'] at h1
    linarith
  have h34_pow : (3 / 4 : ℝ) ^ k₂ ≤ κ := by
    have h4 : (1 / κ : ℝ) ≤ (4 / 3 : ℝ) ^ k₂ := by
      simpa only [Nat.cast_ofNat] using inv_le_pow_ceil_log (k := 4) hκ0 (by norm_num)
        (Real.exp_one_lt_three.le.trans (by norm_num))
    have h5 := inv_anti₀ (one_div_pos.mpr hκ0) h4
    rwa [one_div, inv_inv, ← inv_pow, show ((4 / 3 : ℝ)⁻¹) = 3 / 4 by norm_num] at h5
  have habs := abs_cubicSignStep_iter_sub_sign_le (k₂ := k₂) hk₁
    (by rwa [abs_of_pos hxpos]) (by rwa [abs_of_pos hxpos])
  rw [ite_eq_left hxpos, abs_le] at habs
  have hc2 : (3 / 4 : ℝ) ^ (2 ^ k₂) ≤ (3 / 4 : ℝ) ^ k₂ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) Nat.lt_two_pow_self.le
  linarith [pow_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) k₂,
    cubicSignStep_iter_mono hxpos.le hx1 hm]

end Scalar

/-! ### Newton–Schulz Iteration -/

section MatrixIteration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- One Newton–Schulz matrix-sign iteration step `(1 / 2) • (X * (3 • 1 - X * X))`. -/
@[expose] noncomputable def newtonSchulzStep (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (2 : ℝ)⁻¹ • (X * ((3 : ℝ) • (1 : Matrix ι ι ℂ) - X * X))

/-- `m`-fold Newton–Schulz matrix-sign iterate `newtonSchulzStep^[m] A`. -/
@[expose] noncomputable def newtonSchulzSign (m : ℕ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  newtonSchulzStep^[m] A

private theorem newtonSchulzSign_eq_cfc (m : ℕ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    newtonSchulzSign m A = cfc (cubicSignStep^[m]) A := by
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  induction m with
  | zero => exact (cfc_id' ℝ A).symm
  | succ m ih =>
      have hc : ContinuousOn (cubicSignStep^[m]) (spectrum ℝ A) :=
        (continuous_cubicSignStep.iterate m).continuousOn
      have h3 : (3 : ℝ) • (1 : Matrix ι ι ℂ) = cfc (fun _ : ℝ => (3 : ℝ)) A := by
        simpa using (hA.cfc_affine 3 0).symm
      have hc2 :
          ContinuousOn (fun x => cubicSignStep^[m] x * cubicSignStep^[m] x) (spectrum ℝ A) :=
        hc.mul hc
      rw [newtonSchulzSign, Function.iterate_succ_apply', ← newtonSchulzSign, ih,
        newtonSchulzStep, ← cfc_mul (f := cubicSignStep^[m]) (g := cubicSignStep^[m]) A hc hc,
        h3, ← cfc_sub (f := fun _ => (3 : ℝ))
          (g := fun x => cubicSignStep^[m] x * cubicSignStep^[m] x) A continuousOn_const hc2,
        ← cfc_mul (f := cubicSignStep^[m])
          (g := fun x => 3 - cubicSignStep^[m] x * cubicSignStep^[m] x) A hc
          (continuousOn_const.sub hc2),
        ← cfc_smul (R := ℝ) (2 : ℝ)⁻¹
          (f := fun x => cubicSignStep^[m] x * (3 - cubicSignStep^[m] x * cubicSignStep^[m] x))
          A (hc.mul (continuousOn_const.sub hc2))]
      refine cfc_congr fun x _ => ?_
      simp only [Function.iterate_succ_apply', cubicSignStep]
      ring

/-- `newtonSchulzSign m A` is Hermitian whenever `A` is Hermitian. -/
theorem isHermitian_newtonSchulzSign (m : ℕ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (newtonSchulzSign m A).IsHermitian := by
  induction m with
  | zero => exact hA
  | succ m ih =>
      rw [newtonSchulzSign, Function.iterate_succ_apply', ← newtonSchulzSign, newtonSchulzStep,
        IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_mul, ih.eq,
        conjTranspose_sub, conjTranspose_smul, star_trivial, conjTranspose_one,
        conjTranspose_mul, ih.eq]
      congr 1
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]

/-- `newtonSchulzSign m A` remains a contraction in `L2Operator` norm whenever `A` is a Hermitian
contraction (`‖A‖ ≤ 1`). -/
theorem l2_opNorm_newtonSchulzSign_le_one (m : ℕ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hAn : ‖A‖ ≤ 1) : ‖newtonSchulzSign m A‖ ≤ 1 := by
  have hY := isHermitian_newtonSchulzSign m hA
  have hlo : -((1 : ℝ) • (1 : Matrix ι ι ℂ)) ≤ newtonSchulzSign m A := by
    rw [newtonSchulzSign_eq_cfc m hA, show -((1 : ℝ) • (1 : Matrix ι ι ℂ)) =
        cfc (fun _ : ℝ => (-1 : ℝ)) A by simpa using (hA.cfc_affine (-1) 0).symm,
      hA.cfc_le_cfc_iff]
    intro i
    exact (abs_le.mp (abs_cubicSignStep_iter_le_one m
      ((IsHermitian.abs_eigenvalues_le_opNorm hA i).trans hAn))).1
  have hhi : newtonSchulzSign m A ≤ (1 : ℝ) • (1 : Matrix ι ι ℂ) := by
    rw [newtonSchulzSign_eq_cfc m hA, show (1 : ℝ) • (1 : Matrix ι ι ℂ) =
        cfc (fun _ : ℝ => (1 : ℝ)) A by simpa using (hA.cfc_affine 1 0).symm,
      hA.cfc_le_cfc_iff]
    intro i
    exact (abs_le.mp (abs_cubicSignStep_iter_le_one m
      ((IsHermitian.abs_eigenvalues_le_opNorm hA i).trans hAn))).2
  rw [← neg_smul, hY.smul_one_le_iff_le_eigenvalues] at hlo
  rw [hY.le_smul_one_iff_eigenvalues_le] at hhi
  exact (IsHermitian.opNorm_toEuclideanCLM_le_iff hY zero_le_one).mpr fun i =>
    abs_le.mpr ⟨hlo i, hhi i⟩

/-- Trace-norm approximation of `newtonSchulzSign m A` paired with a Hermitian contraction `A`:
for `μ, κ > 0` and `m ≥ ⌈5 * log (1 / μ)⌉₊ + ⌈4 * log (1 / κ)⌉₊`,
`A.traceNorm - (card ι * μ + κ * A.traceNorm) ≤ Re Tr(newtonSchulzSign m A * A) ≤ A.traceNorm`. -/
theorem re_trace_newtonSchulzSign_mul_bounds {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hAn : ‖A‖ ≤ 1) {μ κ : ℝ} (hμ0 : 0 < μ) (hκ0 : 0 < κ) {m : ℕ}
    (hm : Nat.ceil (5 * Real.log (1 / μ)) + Nat.ceil (4 * Real.log (1 / κ)) ≤ m) :
    A.traceNorm - ((Fintype.card ι : ℝ) * μ + κ * A.traceNorm) ≤
        (newtonSchulzSign m A * A).trace.re ∧
      (newtonSchulzSign m A * A).trace.re ≤ A.traceNorm := by
  have hmul : newtonSchulzSign m A * A = cfc (fun x : ℝ => cubicSignStep^[m] x * x) A := by
    rw [newtonSchulzSign_eq_cfc m hA]
    nth_rw 2 [← cfc_id' ℝ A]
    exact (cfc_mul (f := cubicSignStep^[m]) (g := id) A
      (continuous_cubicSignStep.iterate m).continuousOn continuousOn_id).symm
  have htr : (newtonSchulzSign m A * A).trace.re =
      ∑ i : ι, cubicSignStep^[m] (hA.eigenvalues i) * hA.eigenvalues i := by
    simpa only [hmul, RCLike.re_to_complex] using
      hA.re_trace_cfc (fun x : ℝ => cubicSignStep^[m] x * x)
  have hpt (i : ι) :
      |hA.eigenvalues i| - (μ + κ * |hA.eigenvalues i|) ≤
        cubicSignStep^[m] (hA.eigenvalues i) * hA.eigenvalues i ∧
      cubicSignStep^[m] (hA.eigenvalues i) * hA.eigenvalues i ≤ |hA.eigenvalues i| := by
    set x := hA.eigenvalues i
    have hax : |x| ≤ 1 := (IsHermitian.abs_eigenvalues_le_opNorm hA i).trans hAn
    have hpair : cubicSignStep^[m] x * x = cubicSignStep^[m] |x| * |x| := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · conv_lhs =>
          rw [show x = -|x| by rw [abs_of_nonpos hx, neg_neg], cubicSignStep_iter_neg]
        ring
    have hbd := cubicSignStep_iter_mem_Icc m (abs_nonneg x) hax
    rw [hpair]
    refine ⟨?_, by nlinarith [abs_nonneg x]⟩
    by_cases hbig : μ ≤ |x|
    · have hcl := nsScalar_iter_close_of_ge hbig hax hμ0 hκ0 hm
      nlinarith [abs_nonneg x, hμ0]
    · nlinarith [abs_nonneg x, hκ0, not_le.mp hbig]
  rw [htr, hA.traceNorm_eq_sum_abs_eigenvalues]
  refine ⟨?_, Finset.sum_le_sum fun i _ => (hpt i).2⟩
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => (hpt i).1
  simpa [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] using hsum

private theorem l2_opNorm_newtonSchulzStep_sub_le {X Y : Matrix ι ι ℂ}
    (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 2) :
    ‖newtonSchulzStep Y - newtonSchulzStep X‖ ≤ 5 * ‖Y - X‖ := by
  have hid : Y * ((3 : ℝ) • (1 : Matrix ι ι ℂ) - Y * Y) -
      X * ((3 : ℝ) • (1 : Matrix ι ι ℂ) - X * X) =
      (3 : ℝ) • (Y - X) - ((Y - X) * (Y * Y) + X * (Y - X) * Y + (X * X) * (Y - X)) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, smul_sub,
      Matrix.mul_assoc]
    abel
  rw [newtonSchulzStep, newtonSchulzStep, ← smul_sub, hid, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by norm_num)]
  have h1 : ‖(3 : ℝ) • (Y - X)‖ ≤ 3 * ‖Y - X‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  have hYY : ‖Y‖ * ‖Y‖ ≤ 4 := by nlinarith [norm_nonneg Y]
  have hXY : ‖X‖ * ‖Y‖ ≤ 2 := by nlinarith [norm_nonneg X, norm_nonneg Y]
  have hXX : ‖X‖ * ‖X‖ ≤ 1 := by nlinarith [norm_nonneg X]
  have h2 : ‖(Y - X) * (Y * Y)‖ ≤ 4 * ‖Y - X‖ :=
    (norm_mul_le _ _).trans <| (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans hYY)
      (norm_nonneg _)).trans_eq (mul_comm _ _)
  have h3 : ‖X * (Y - X) * Y‖ ≤ 2 * ‖Y - X‖ :=
    (norm_mul_le _ _).trans <| (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans
      <| (by ring : ‖X‖ * ‖Y - X‖ * ‖Y‖ = (‖X‖ * ‖Y‖) * ‖Y - X‖) ▸
        mul_le_mul_of_nonneg_right hXY (norm_nonneg _)
  have h4 : ‖(X * X) * (Y - X)‖ ≤ 1 * ‖Y - X‖ :=
    (norm_mul_le _ _).trans <| mul_le_mul_of_nonneg_right ((norm_mul_le _ _).trans hXX)
      (norm_nonneg _)
  have htri : ‖(3 : ℝ) • (Y - X) -
      ((Y - X) * (Y * Y) + X * (Y - X) * Y + (X * X) * (Y - X))‖ ≤
      10 * ‖Y - X‖ := by
    have h23 := (norm_add_le ((Y - X) * (Y * Y)) (X * (Y - X) * Y)).trans (add_le_add h2 h3)
    have h234 := (norm_add_le _ ((X * X) * (Y - X))).trans (add_le_add h23 h4)
    linarith [norm_sub_le ((3 : ℝ) • (Y - X))
      ((Y - X) * (Y * Y) + X * (Y - X) * Y + (X * X) * (Y - X))]
  linarith

/-- Perturbation stability of `newtonSchulzSign`: if `A` is a Hermitian contraction and `Z` tracks
`newtonSchulzStep` with initial error `ρ₀` and per-step error `ρ` satisfying
`5 ^ m * ρ₀ + (5 ^ m - 1) / 4 * ρ ≤ 1`, then
`‖Z m - newtonSchulzSign m A‖ ≤ 5 ^ m * ρ₀ + (5 ^ m - 1) / 4 * ρ`. -/
theorem l2_opNorm_perturbed_newtonSchulz_le {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAn : ‖A‖ ≤ 1)
    {Z : ℕ → Matrix ι ι ℂ} {ρ₀ ρ : ℝ} {m : ℕ}
    (hρ₀ : ‖Z 0 - A‖ ≤ ρ₀) (hstep : ∀ j < m, ‖Z (j + 1) - newtonSchulzStep (Z j)‖ ≤ ρ)
    (hsmall : 5 ^ m * ρ₀ + (5 ^ m - 1) / 4 * ρ ≤ 1) :
    ‖Z m - newtonSchulzSign m A‖ ≤ 5 ^ m * ρ₀ + (5 ^ m - 1) / 4 * ρ := by
  induction m with
  | zero => simpa [newtonSchulzSign] using hρ₀
  | succ m ih =>
      have hρ₀_nn : 0 ≤ ρ₀ := (norm_nonneg _).trans hρ₀
      have hρ_nn : 0 ≤ ρ := (norm_nonneg _).trans (hstep 0 m.succ_pos)
      have h5m : (1 : ℝ) ≤ 5 ^ m := one_le_pow₀ (by norm_num)
      have hsmall_m : 5 ^ m * ρ₀ + (5 ^ m - 1) / 4 * ρ ≤ 1 := by
        rw [pow_succ'] at hsmall
        nlinarith
      have ihm := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj)) hsmall_m
      have hXm : ‖newtonSchulzSign m A‖ ≤ 1 := l2_opNorm_newtonSchulzSign_le_one m hA hAn
      have hZm : ‖Z m‖ ≤ 2 := by
        have := norm_sub_norm_le (Z m) (newtonSchulzSign m A)
        linarith
      have hlip := l2_opNorm_newtonSchulzStep_sub_le hXm hZm
      have htri : ‖Z (m + 1) - newtonSchulzSign (m + 1) A‖ ≤
          ‖Z (m + 1) - newtonSchulzStep (Z m)‖ +
            ‖newtonSchulzStep (Z m) - newtonSchulzStep (newtonSchulzSign m A)‖ := by
        simpa [newtonSchulzSign, Function.iterate_succ_apply'] using
          norm_sub_le_norm_sub_add_norm_sub (Z (m + 1)) (newtonSchulzStep (Z m))
            (newtonSchulzStep (newtonSchulzSign m A))
      have hst := hstep m (Nat.lt_succ_self m)
      rw [pow_succ']
      linarith

end MatrixIteration

end Cslib.ForMathlib.Matrix
