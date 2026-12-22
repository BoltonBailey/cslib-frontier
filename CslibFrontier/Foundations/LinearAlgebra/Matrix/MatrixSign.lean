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

private noncomputable def nsScalar (x : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * (x * (3 - x ^ 2))

private theorem continuous_nsScalar : Continuous nsScalar := by
  unfold nsScalar
  fun_prop

private theorem nsScalar_neg (x : ℝ) : nsScalar (-x) = -nsScalar x := by
  simp only [nsScalar]
  ring

private theorem nsScalar_iter_neg (m : ℕ) (x : ℝ) : nsScalar^[m] (-x) = -nsScalar^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, nsScalar_neg]

private theorem nsScalar_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x ≤ nsScalar x ∧ nsScalar x ≤ 1 := by
  unfold nsScalar
  constructor <;> nlinarith [sq_nonneg (1 - x), sq_nonneg x]

private theorem nsScalar_iter_mem_Icc (m : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ nsScalar^[m] x ∧ nsScalar^[m] x ≤ 1 := by
  induction m with
  | zero => exact ⟨hx0, hx1⟩
  | succ m ih =>
      rw [Function.iterate_succ_apply']
      have h := nsScalar_mem_Icc ih.1 ih.2
      exact ⟨ih.1.trans h.1, h.2⟩

private theorem nsScalar_iter_mono {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    nsScalar^[a] x ≤ nsScalar^[b] x := by
  induction hab with
  | refl => exact le_rfl
  | @step m' _ ih =>
      rw [Function.iterate_succ_apply']
      have hm := nsScalar_iter_mem_Icc m' hx0 hx1
      exact ih.trans (nsScalar_mem_Icc hm.1 hm.2).1

private theorem nsScalar_iter_escape (k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 / 2 : ℝ) ≤ nsScalar^[k] x ∨ (5 / 4 : ℝ) ^ k * x ≤ nsScalar^[k] x := by
  induction k with
  | zero => exact Or.inr (by simp)
  | succ k ih =>
      have hm := nsScalar_iter_mem_Icc k hx0 hx1
      have hstep := nsScalar_mem_Icc hm.1 hm.2
      rw [Function.iterate_succ_apply']
      rcases ih with hge | hgrow
      · exact Or.inl (hge.trans hstep.1)
      · by_cases hhalf : (1 / 2 : ℝ) ≤ nsScalar^[k] x
        · exact Or.inl (hhalf.trans hstep.1)
        · right
          have hlt : nsScalar^[k] x < 1 / 2 := not_le.mp hhalf
          have h54 : (5 / 4 : ℝ) * nsScalar^[k] x ≤ nsScalar (nsScalar^[k] x) := by
            set y := nsScalar^[k] x
            change (5 / 4 : ℝ) * y ≤ (2 : ℝ)⁻¹ * (y * (3 - y ^ 2))
            nlinarith [hm.1, hlt, sq_nonneg y]
          rw [pow_succ', mul_assoc]
          exact (mul_le_mul_of_nonneg_left hgrow (by norm_num)).trans h54

private theorem nsScalar_iter_contract (k : ℕ) {x : ℝ} (hx0 : (1 / 2 : ℝ) ≤ x) (hx1 : x ≤ 1) :
    (1 / 2 : ℝ) ≤ nsScalar^[k] x ∧ nsScalar^[k] x ≤ 1 ∧ 1 - nsScalar^[k] x ≤ (3 / 4 : ℝ) ^ k := by
  induction k with
  | zero => exact ⟨hx0, hx1, by simp; linarith⟩
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hstep := nsScalar_mem_Icc (by linarith [ih.1]) ih.2.1
      have hcon : 1 - nsScalar (nsScalar^[k] x) ≤ (3 / 4 : ℝ) * (1 - nsScalar^[k] x) := by
        set y := nsScalar^[k] x
        change 1 - (2 : ℝ)⁻¹ * (y * (3 - y ^ 2)) ≤ (3 / 4 : ℝ) * (1 - y)
        nlinarith [ih.1, ih.2.1]
      refine ⟨ih.1.trans hstep.1, hstep.2, hcon.trans ?_⟩
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left ih.2.2 (by norm_num)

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
    1 - nsScalar^[m] x ≤ κ := by
  set k₁ : ℕ := Nat.ceil (5 * Real.log (1 / μ))
  set k₂ : ℕ := Nat.ceil (4 * Real.log (1 / κ))
  have hx0 : 0 ≤ x := hμ0.le.trans hxμ
  have h54_pow : (1 / μ : ℝ) ≤ (5 / 4 : ℝ) ^ k₁ := by
    simpa only [Nat.cast_ofNat] using
      inv_le_pow_ceil_log (k := 5) hμ0 (by norm_num) (Real.exp_one_lt_three.le.trans (by norm_num))
  have hmid : (1 / 2 : ℝ) ≤ nsScalar^[k₁] x ∧ nsScalar^[k₁] x ≤ 1 := by
    refine ⟨?_, (nsScalar_iter_mem_Icc k₁ hx0 hx1).2⟩
    rcases nsScalar_iter_escape k₁ hx0 hx1 with hge | hgrow
    · exact hge
    · have h1 := mul_le_mul h54_pow hxμ hμ0.le (pow_nonneg (by norm_num) _)
      rw [one_div_mul_cancel hμ0.ne'] at h1
      linarith
  have h34_pow : (3 / 4 : ℝ) ^ k₂ ≤ κ := by
    have h4 : (1 / κ : ℝ) ≤ (4 / 3 : ℝ) ^ k₂ := by
      simpa only [Nat.cast_ofNat] using
        inv_le_pow_ceil_log (k := 4) hκ0 (by norm_num)
          (Real.exp_one_lt_three.le.trans (by norm_num))
    have h5 := inv_anti₀ (one_div_pos.mpr hκ0) h4
    rw [one_div, inv_inv, ← inv_pow, show ((4 / 3 : ℝ)⁻¹) = 3 / 4 by norm_num] at h5
    exact h5
  have hc := (nsScalar_iter_contract k₂ hmid.1 hmid.2).2.2.trans h34_pow
  rw [← Function.iterate_add_apply, add_comm] at hc
  linarith [nsScalar_iter_mono hx0 hx1 hm]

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
    newtonSchulzSign m A = cfc (nsScalar^[m]) A := by
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  induction m with
  | zero => exact (cfc_id' ℝ A).symm
  | succ m ih =>
      have hc : ContinuousOn (nsScalar^[m]) (spectrum ℝ A) :=
        (continuous_nsScalar.iterate m).continuousOn
      have h3 : (3 : ℝ) • (1 : Matrix ι ι ℂ) = cfc (fun _ : ℝ => (3 : ℝ)) A := by
        simpa using (hA.cfc_affine 3 0).symm
      have hc2 : ContinuousOn (fun x => nsScalar^[m] x * nsScalar^[m] x) (spectrum ℝ A) :=
        hc.mul hc
      rw [newtonSchulzSign, Function.iterate_succ_apply', ← newtonSchulzSign, ih,
        newtonSchulzStep, ← cfc_mul (f := nsScalar^[m]) (g := nsScalar^[m]) A hc hc,
        h3, ← cfc_sub (f := fun _ => (3 : ℝ)) (g := fun x => nsScalar^[m] x * nsScalar^[m] x)
          A continuousOn_const hc2,
        ← cfc_mul (f := nsScalar^[m]) (g := fun x => 3 - nsScalar^[m] x * nsScalar^[m] x)
          A hc (continuousOn_const.sub hc2),
        ← cfc_smul (R := ℝ) (2 : ℝ)⁻¹
          (f := fun x => nsScalar^[m] x * (3 - nsScalar^[m] x * nsScalar^[m] x))
          A (hc.mul (continuousOn_const.sub hc2))]
      refine cfc_congr fun x _ => ?_
      simp [Function.iterate_succ_apply', nsScalar, sq]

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
    have hi : |hA.eigenvalues i| ≤ 1 := (IsHermitian.abs_eigenvalues_le_opNorm hA i).trans hAn
    have hpos := nsScalar_iter_mem_Icc m (abs_nonneg (hA.eigenvalues i)) hi
    rcases le_total 0 (hA.eigenvalues i) with h | h
    · rw [abs_of_nonneg h] at hpos
      linarith
    · rw [show hA.eigenvalues i = -|hA.eigenvalues i| by rw [abs_of_nonpos h, neg_neg],
        nsScalar_iter_neg]
      linarith
  have hhi : newtonSchulzSign m A ≤ (1 : ℝ) • (1 : Matrix ι ι ℂ) := by
    rw [newtonSchulzSign_eq_cfc m hA, show (1 : ℝ) • (1 : Matrix ι ι ℂ) =
        cfc (fun _ : ℝ => (1 : ℝ)) A by simpa using (hA.cfc_affine 1 0).symm,
      hA.cfc_le_cfc_iff]
    intro i
    have hi : |hA.eigenvalues i| ≤ 1 := (IsHermitian.abs_eigenvalues_le_opNorm hA i).trans hAn
    have hpos := nsScalar_iter_mem_Icc m (abs_nonneg (hA.eigenvalues i)) hi
    rcases le_total 0 (hA.eigenvalues i) with h | h
    · rw [abs_of_nonneg h] at hpos
      linarith
    · rw [show hA.eigenvalues i = -|hA.eigenvalues i| by rw [abs_of_nonpos h, neg_neg],
        nsScalar_iter_neg]
      linarith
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
  have hmul : newtonSchulzSign m A * A = cfc (fun x : ℝ => nsScalar^[m] x * x) A := by
    rw [newtonSchulzSign_eq_cfc m hA]
    nth_rw 2 [← cfc_id' ℝ A]
    exact (cfc_mul (f := nsScalar^[m]) (g := id) A
      (continuous_nsScalar.iterate m).continuousOn continuousOn_id).symm
  have htr : (newtonSchulzSign m A * A).trace.re =
      ∑ i : ι, nsScalar^[m] (hA.eigenvalues i) * hA.eigenvalues i := by
    simpa only [hmul, RCLike.re_to_complex] using
      hA.re_trace_cfc (fun x : ℝ => nsScalar^[m] x * x)
  have hpt (i : ι) :
      |hA.eigenvalues i| - (μ + κ * |hA.eigenvalues i|) ≤
        nsScalar^[m] (hA.eigenvalues i) * hA.eigenvalues i ∧
      nsScalar^[m] (hA.eigenvalues i) * hA.eigenvalues i ≤ |hA.eigenvalues i| := by
    set x := hA.eigenvalues i
    have hax : |x| ≤ 1 := (IsHermitian.abs_eigenvalues_le_opNorm hA i).trans hAn
    have hpair : nsScalar^[m] x * x = nsScalar^[m] |x| * |x| := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · conv_lhs => rw [show x = -|x| by rw [abs_of_nonpos hx, neg_neg], nsScalar_iter_neg]
        ring
    have hbd := nsScalar_iter_mem_Icc m (abs_nonneg x) hax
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
