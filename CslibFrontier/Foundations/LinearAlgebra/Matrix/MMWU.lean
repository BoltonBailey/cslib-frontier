/-
Copyright (c) 2026 Edward Lockhart, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpLogQuadratic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.GoldenThompson
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matrix Multiplicative Weights Update (MMWU) Regret and Perturbation Stability

This module develops the finite-dimensional Matrix Multiplicative Weights Update (MMWU) method
for bounded Hermitian gain matrices over `Matrix ι ι ℂ` ([AroraHazanKale2012]) together with
controlled-precision perturbation stability for approximate matrix exponentials (as used in the
Jain–Ji–Upadhyay–Watrous parallel SDP framework toward `QIP = PSPACE`).

## Main definitions

* `Cslib.Matrix.MMWU.traceNormalize`: trace normalization `((W.trace.re)⁻¹ : ℂ) • W`.
* `Cslib.Matrix.MMWU.mmwuLogPotential`: accumulated log-potential `ε • ∑ s ∈ range t, M s`.
* `Cslib.Matrix.MMWU.expTrunc`: truncated matrix-exponential Taylor sum
  `∑ k ∈ range K, (k! : ℝ)⁻¹ • H ^ k`.
* `Cslib.Matrix.MMWU.expTruncOrder`: explicit truncation order ensuring operator-norm error `≤ η`
  on matrices with `‖H‖ ≤ r`.

## Main results

* `Cslib.Matrix.MMWU.isHermitian_traceNormalize`,
  `Cslib.Matrix.MMWU.posSemidef_traceNormalize`,
  `Cslib.Matrix.MMWU.trace_traceNormalize`: density-matrix preservation under trace normalization.
* `Cslib.Matrix.MMWU.l2_opNorm_le_iff_loewner`: equivalence between `‖M‖ ≤ r` in the `L2Operator`
  norm and `-r • 1 ≤ M ≤ r • 1` for Hermitian `M`.
* `Cslib.Matrix.MMWU.abs_re_trace_le_card_mul_l2_opNorm`: `|A.trace.re| ≤ |ι| * ‖A‖`.
* `Cslib.Matrix.MMWU.posDef_of_l2_opNorm_sub_exp_lt`,
  `Cslib.Matrix.MMWU.posDef_of_mmwuLogPotential_approx`: spectral positivity transfer under
  `L2Operator` perturbations smaller than `exp (-r)` when `‖H‖ ≤ r`, and along MMWU rounds `t < T`.
* `Cslib.Matrix.MMWU.isHermitian_expTrunc`,
  `Cslib.Matrix.MMWU.l2_opNorm_expTrunc_sub_exp_le`,
  `Cslib.Matrix.MMWU.l2_opNorm_expTrunc_order_le`,
  `Cslib.Matrix.MMWU.l2_opNorm_expTrunc_sub_expTrunc_le`: Hermiticity, `L2Operator`-norm Taylor
  tail bounds, and Lipschitz stability for `expTrunc`.
* `Cslib.Matrix.MMWU.mmwu_regret_le`: exact MMWU regret inequality proved via
  `Matrix.trace_exp_add_le_trace_exp_mul_exp`.
* `Cslib.Matrix.MMWU.mmwu_perturbed_regret_le`: controlled-precision MMWU regret bound when each
  step's matrix exponential is approximated within `η ≤ (δ / 3) * Real.exp (-(ε * T))`.

## References

* [S. Arora, E. Hazan, S. Kale, *The Multiplicative Weights Update Method: a Meta-Algorithm and
  Applications*][AroraHazanKale2012].
* [P. J. Forrester, C. J. Thompson, *The Golden–Thompson inequality — historical aspects and
  random matrix applications*][ForresterThompson2014].
-/

public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Cslib.Matrix.MMWU

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For Hermitian `M` and `0 ≤ r`, `‖M‖ ≤ r` in the `L2Operator` norm holds iff
`-(r • 1) ≤ M ∧ M ≤ r • 1` in the Loewner order. -/
theorem l2_opNorm_le_iff_loewner {M : Matrix ι ι ℂ} (hM : M.IsHermitian) {r : ℝ} (hr : 0 ≤ r) :
    ‖M‖ ≤ r ↔ -(r • (1 : Matrix ι ι ℂ)) ≤ M ∧ M ≤ r • (1 : Matrix ι ι ℂ) := by
  rw [← neg_smul, hM.smul_one_le_iff_le_eigenvalues, hM.le_smul_one_iff_eigenvalues_le,
    ← forall_and]
  exact (Cslib.ForMathlib.Matrix.IsHermitian.opNorm_toEuclideanCLM_le_iff hM hr).trans
    (forall_congr' fun _ => abs_le)

private theorem abs_re_trace_mul_le_of_l2_opNorm_le {W M : Matrix ι ι ℂ}
    (hW : W.PosSemidef) (hM : M.IsHermitian) {r : ℝ} (hr : 0 ≤ r) (hMr : ‖M‖ ≤ r) :
    |(W * M).trace.re| ≤ r * W.trace.re := by
  obtain ⟨hlo, hhi⟩ := (l2_opNorm_le_iff_loewner hM hr).mp hMr
  have h1 : 0 ≤ (W * (r • (1 : Matrix ι ι ℂ) - M)).trace.re :=
    hW.re_trace_mul_nonneg (Matrix.le_iff.mp hhi)
  have h2 : 0 ≤ (W * (M - -(r • (1 : Matrix ι ι ℂ)))).trace.re :=
    hW.re_trace_mul_nonneg (Matrix.le_iff.mp hlo)
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    Complex.sub_re, Complex.smul_re, smul_eq_mul] at h1
  rw [sub_neg_eq_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
    Matrix.trace_smul, Complex.add_re, Complex.smul_re, smul_eq_mul] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Real trace magnitude is at most `|ι| * ‖A‖` in the `L2Operator` norm. -/
theorem abs_re_trace_le_card_mul_l2_opNorm (A : Matrix ι ι ℂ) :
    |A.trace.re| ≤ (Fintype.card ι : ℝ) * ‖A‖ := by
  calc |A.trace.re|
      = |∑ i : ι, (A i i).re| := by simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    _ ≤ ∑ i : ι, |(A i i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : ι, ‖A i i‖ := Finset.sum_le_sum fun i _ => Complex.abs_re_le_norm _
    _ ≤ ∑ _i : ι, ‖A‖ := Finset.sum_le_sum fun i _ => Matrix.norm_apply_le_l2_opNorm A i i
    _ = (Fintype.card ι : ℝ) * ‖A‖ := by simp

private theorem hermitian_exp_loewner_lower {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {r : ℝ} (hHr : ‖H‖ ≤ r) :
    Real.exp (-r) • (1 : Matrix ι ι ℂ) ≤ NormedSpace.exp H := by
  rw [← CFC.real_exp_eq_normedSpace_exp hH.isSelfAdjoint]
  have haff : Real.exp (-r) • (1 : Matrix ι ι ℂ) = cfc (fun _ : ℝ => Real.exp (-r)) H := by
    simpa using (hH.cfc_affine (Real.exp (-r)) 0).symm
  rw [haff, hH.cfc_le_cfc_iff]
  intro i
  exact Real.exp_le_exp.mpr
    (abs_le.mp ((Cslib.ForMathlib.Matrix.IsHermitian.abs_eigenvalues_le_opNorm hH i).trans hHr)).1

private theorem loewner_sub_of_l2_opNorm_sub_le {W W' : Matrix ι ι ℂ}
    (hW : W.IsHermitian) (hW' : W'.IsHermitian) {c η : ℝ}
    (hW_lo : c • (1 : Matrix ι ι ℂ) ≤ W) (herr : ‖W' - W‖ ≤ η) :
    (c - η) • (1 : Matrix ι ι ℂ) ≤ W' := by
  have hdiff_lo :=
    (l2_opNorm_le_iff_loewner (hW'.sub hW) ((norm_nonneg _).trans herr)).mp herr |>.1
  rw [Matrix.le_iff] at hdiff_lo hW_lo ⊢
  rw [show W' - (c - η) • (1 : Matrix ι ι ℂ) =
      (W - c • (1 : Matrix ι ι ℂ)) + ((W' - W) - -(η • (1 : Matrix ι ι ℂ))) by
    rw [sub_smul, sub_neg_eq_add]
    abel]
  exact hW_lo.add hdiff_lo

omit [DecidableEq ι] in
/-- A positive definite complex matrix on a nonempty finite index type has strictly positive real
trace. -/
theorem re_trace_pos_of_posDef [Nonempty ι] {W : Matrix ι ι ℂ} (hW : W.PosDef) :
    0 < W.trace.re := by
  classical
  have hcfc := hW.isHermitian.re_trace_cfc id
  rw [cfc_id ℝ W hW.isHermitian.isSelfAdjoint, RCLike.re_to_complex] at hcfc
  exact hcfc ▸ Finset.sum_pos (fun i _ => hW.eigenvalues_pos i) Finset.univ_nonempty

/-- Spectral positivity transfer: if `H` is Hermitian with `‖H‖ ≤ r`, and `W'` is Hermitian
within operator-norm error `‖W' - exp H‖ ≤ η < exp (-r)`, then `W'` is positive definite. -/
theorem posDef_of_l2_opNorm_sub_exp_lt {H W' : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hW' : W'.IsHermitian) {r η : ℝ} (hHr : ‖H‖ ≤ r)
    (hη_lt : η < Real.exp (-r)) (happrox : ‖W' - NormedSpace.exp H‖ ≤ η) :
    W'.PosDef := by
  have hW'_lo := loewner_sub_of_l2_opNorm_sub_le hH.posSemidef_exp.isHermitian hW'
    (hermitian_exp_loewner_lower hH hHr) happrox
  exact hW'.posDef_iff_eigenvalues_pos.mpr fun i =>
    (sub_pos.mpr hη_lt).trans_le (hW'.smul_one_le_iff_le_eigenvalues.mp hW'_lo i)

end Helpers

/-! ### Trace Normalization -/

section TraceNormalize

variable {ι : Type*} [Fintype ι]

/-- Real trace normalization `((W.trace.re)⁻¹ : ℂ) • W` for matrices with positive trace. -/
@[expose] noncomputable def traceNormalize (W : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ((W.trace.re)⁻¹ : ℂ) • W

/-- `traceNormalize` preserves Hermiticity. -/
theorem isHermitian_traceNormalize {W : Matrix ι ι ℂ} (hW : W.IsHermitian) :
    (traceNormalize W).IsHermitian := by
  simp only [traceNormalize, IsHermitian, conjTranspose_smul, Complex.star_def, map_inv₀,
    Complex.conj_ofReal, hW.eq]

/-- `traceNormalize` preserves positive semidefiniteness for positive semidefinite matrices. -/
theorem posSemidef_traceNormalize {W : Matrix ι ι ℂ} (hW : W.PosSemidef) :
    (traceNormalize W).PosSemidef := by
  have hre_nn : 0 ≤ (W.trace.re)⁻¹ := inv_nonneg.mpr (Complex.nonneg_iff.mp hW.trace_nonneg).1
  have heq : traceNormalize W = (W.trace.re)⁻¹ • W := by
    ext i j
    simp only [traceNormalize, Matrix.smul_apply, Complex.real_smul, Complex.ofReal_inv,
      smul_eq_mul]
  rw [heq]
  exact hW.smul hre_nn

/-- `traceNormalize W` has trace `1` whenever `W` is positive definite on a nonempty register. -/
theorem trace_traceNormalize [Nonempty ι] {W : Matrix ι ι ℂ} (hW : W.PosDef) :
    (traceNormalize W).trace = 1 := by
  classical
  rw [traceNormalize, Matrix.trace_smul, smul_eq_mul]
  nth_rw 2 [← hW.isHermitian.ofReal_re_trace]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (re_trace_pos_of_posDef hW).ne')

end TraceNormalize

/-! ### Exact and Perturbed MMWU Regret Bounds -/

section Regret

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Accumulated MMWU log-potential `ε • ∑ s ∈ range t, M s`. -/
@[expose] noncomputable def mmwuLogPotential (ε : ℝ) (M : ℕ → Matrix ι ι ℂ) (t : ℕ) :
    Matrix ι ι ℂ :=
  ε • ∑ s ∈ Finset.range t, M s

omit [Fintype ι] [DecidableEq ι] in
/-- `mmwuLogPotential ε M t` is Hermitian when every matrix `M s` (`s < t`) is Hermitian. -/
theorem isHermitian_mmwuLogPotential (ε : ℝ) {M : ℕ → Matrix ι ι ℂ} {t : ℕ}
    (hM : ∀ s < t, (M s).IsHermitian) :
    (mmwuLogPotential ε M t).IsHermitian := by
  unfold mmwuLogPotential
  rw [IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_sum]
  congr 1
  exact Finset.sum_congr rfl fun s hs => (hM s (Finset.mem_range.mp hs)).eq

/-- Accumulated MMWU log-potential satisfies `‖mmwuLogPotential ε M t‖ ≤ ε * t` when `0 ≤ ε`
and `‖M s‖ ≤ 1` for all `s < t`. -/
theorem l2_opNorm_mmwuLogPotential_le {ε : ℝ} (hε : 0 ≤ ε)
    {M : ℕ → Matrix ι ι ℂ} {t : ℕ} (hM : ∀ s < t, ‖M s‖ ≤ 1) :
    ‖mmwuLogPotential ε M t‖ ≤ ε * t := by
  unfold mmwuLogPotential
  calc ‖ε • ∑ s ∈ Finset.range t, M s‖
      = ε * ‖∑ s ∈ Finset.range t, M s‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
    _ ≤ ε * ∑ s ∈ Finset.range t, ‖M s‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hε
    _ ≤ ε * ∑ _s ∈ Finset.range t, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs => hM s (Finset.mem_range.mp hs)) hε
    _ = ε * t := by simp

private theorem exp_smul_le_one_add_sq_add_smul {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hMn : ‖M‖ ≤ 1) :
    NormedSpace.exp (ε • M) ≤ (1 + ε ^ 2) • (1 : Matrix ι ι ℂ) + ε • M := by
  rw [← CFC.real_exp_eq_normedSpace_exp (hM.smul (IsSelfAdjoint.all ε)).isSelfAdjoint,
    ← cfc_comp_const_mul (p := IsSelfAdjoint) ε Real.exp M Real.continuous_exp.continuousOn hM,
    ← hM.cfc_affine (1 + ε ^ 2) ε, hM.cfc_le_cfc_iff]
  intro i
  have habs : |hM.eigenvalues i| ≤ 1 :=
    (Cslib.ForMathlib.Matrix.IsHermitian.abs_eigenvalues_le_opNorm hM i).trans hMn
  have hxlo : -1 ≤ hM.eigenvalues i := (abs_le.mp habs).1
  have hxhi : hM.eigenvalues i ≤ 1 := (abs_le.mp habs).2
  have hsq : hM.eigenvalues i ^ 2 ≤ 1 := by nlinarith
  have hexp := Cslib.ForMathlib.Real.exp_neg_le_one_sub_add_sq (y := -(ε * hM.eigenvalues i))
    (by linarith [(mul_le_of_le_one_right hε0 hxhi).trans hε1])
  rw [neg_neg, sub_neg_eq_add, neg_sq] at hexp
  nlinarith [sq_nonneg ε]

private theorem trace_exp_mmwuLogPotential_le [Nonempty ι] {M : ℕ → Matrix ι ι ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∀ t : ℕ,
      (∀ s < t, (M s).IsHermitian) →
      (∀ s < t, ‖M s‖ ≤ 1) →
      (NormedSpace.exp (mmwuLogPotential ε M t)).trace.re ≤
        (Fintype.card ι : ℝ) *
          Real.exp (ε ^ 2 * t +
            ε * ∑ s ∈ Finset.range t,
              (traceNormalize (NormedSpace.exp (mmwuLogPotential ε M s)) * M s).trace.re)
  | 0, _, _ => by
      simp [mmwuLogPotential, NormedSpace.exp_zero, Matrix.trace_one]
  | t + 1, hM_herm, hM_norm => by
      have hHt_herm : (mmwuLogPotential ε M t).IsHermitian :=
        isHermitian_mmwuLogPotential ε fun s hs => hM_herm s (Nat.lt_succ_of_lt hs)
      have hεMt_herm : (ε • M t).IsHermitian := by
        rw [IsHermitian, conjTranspose_smul, star_trivial, (hM_herm t (Nat.lt_succ_self t)).eq]
      have hgt : (NormedSpace.exp (mmwuLogPotential ε M (t + 1))).trace.re ≤
          (NormedSpace.exp (mmwuLogPotential ε M t) * NormedSpace.exp (ε • M t)).trace.re := by
        rw [show mmwuLogPotential ε M (t + 1) = mmwuLogPotential ε M t + ε • M t by
          simp [mmwuLogPotential, Finset.sum_range_succ, smul_add]]
        exact Matrix.trace_exp_add_le_trace_exp_mul_exp hHt_herm hεMt_herm
      let Wt := NormedSpace.exp (mmwuLogPotential ε M t)
      have hWt_psd : Wt.PosSemidef := hHt_herm.posSemidef_exp
      have hWt_pos : 0 < Wt.trace.re :=
        re_trace_pos_of_posDef (hWt_psd.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _))
      have hdiff_nn : 0 ≤ (Wt * (((1 + ε ^ 2) • (1 : Matrix ι ι ℂ) + ε • M t) -
          NormedSpace.exp (ε • M t))).trace.re :=
        hWt_psd.re_trace_mul_nonneg (Matrix.le_iff.mp (exp_smul_le_one_add_sq_add_smul
          (hM_herm t (Nat.lt_succ_self t)) hε0.le hε1 (hM_norm t (Nat.lt_succ_self t))))
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hdiff_nn
      have hmul_rhs :
          (Wt * ((1 + ε ^ 2) • (1 : Matrix ι ι ℂ) + ε • M t)).trace.re =
            Wt.trace.re * (1 + ε ^ 2 + ε * (traceNormalize Wt * M t).trace.re) := by
        simp only [traceNormalize, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, ← Complex.ofReal_inv,
          Complex.real_smul, Complex.add_re, Complex.re_ofReal_mul, smul_eq_mul]
        field_simp [hWt_pos.ne']
      have hstep : (NormedSpace.exp (mmwuLogPotential ε M (t + 1))).trace.re ≤
          Wt.trace.re * Real.exp (ε ^ 2 + ε * (traceNormalize Wt * M t).trace.re) := by
        have h1 := hgt.trans (sub_nonneg.mp hdiff_nn)
        rw [hmul_rhs] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (by linarith [Real.add_one_le_exp (ε ^ 2 + ε * (traceNormalize Wt * M t).trace.re)])
          hWt_pos.le)
      have hih := trace_exp_mmwuLogPotential_le hε0 hε1 t
        (fun s hs => hM_herm s (Nat.lt_succ_of_lt hs))
        (fun s hs => hM_norm s (Nat.lt_succ_of_lt hs))
      calc (NormedSpace.exp (mmwuLogPotential ε M (t + 1))).trace.re
          ≤ Wt.trace.re * Real.exp (ε ^ 2 + ε * (traceNormalize Wt * M t).trace.re) := hstep
        _ ≤ ((Fintype.card ι : ℝ) * Real.exp (ε ^ 2 * t + ε * ∑ s ∈ Finset.range t,
              (traceNormalize (NormedSpace.exp (mmwuLogPotential ε M s)) * M s).trace.re)) *
            Real.exp (ε ^ 2 + ε * (traceNormalize Wt * M t).trace.re) :=
          mul_le_mul_of_nonneg_right hih (Real.exp_pos _).le
        _ = (Fintype.card ι : ℝ) * Real.exp (ε ^ 2 * ((t + 1 : ℕ) : ℝ) +
              ε * ∑ s ∈ Finset.range (t + 1),
                (traceNormalize (NormedSpace.exp (mmwuLogPotential ε M s)) * M s).trace.re) := by
          rw [mul_assoc, ← Real.exp_add, Finset.sum_range_succ]
          congr 2
          push_cast
          ring

/-- **Exact MMWU regret inequality** (maximizing form): for Hermitian gain matrices `M t` with
`‖M t‖ ≤ 1`, any step size `ε ∈ (0, 1]`, and any density matrix `u` (`u.PosSemidef`, `u.trace = 1`),
`Re Tr(u * ∑ t < T, M t) ≤ ∑ t < T, Re Tr(ρ_t * M t) + log |ι| / ε + ε * T`, where
`ρ_t = traceNormalize (exp (mmwuLogPotential ε M t))`. -/
theorem mmwu_regret_le {M : ℕ → Matrix ι ι ℂ} {ε : ℝ} {T : ℕ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hM_herm : ∀ t < T, (M t).IsHermitian) (hM_norm : ∀ t < T, ‖M t‖ ≤ 1)
    {u : Matrix ι ι ℂ} (hu_psd : u.PosSemidef) (hu_tr : u.trace = 1) :
    (u * ∑ t ∈ Finset.range T, M t).trace.re ≤
      (∑ t ∈ Finset.range T,
        (traceNormalize (NormedSpace.exp (mmwuLogPotential ε M t)) * M t).trace.re) +
        Real.log (Fintype.card ι) / ε + ε * T := by
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Matrix.trace] at hu_tr
  let S : Matrix ι ι ℂ := ∑ t ∈ Finset.range T, M t
  have hS_herm : S.IsHermitian := by
    rw [IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun t ht => (hM_herm t (Finset.mem_range.mp ht)).eq
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_max_image Finset.univ hS_herm.eigenvalues Finset.univ_nonempty
  have hu_le : (u * S).trace.re ≤ hS_herm.eigenvalues i₀ := by
    have hS_le : S ≤ (hS_herm.eigenvalues i₀) • (1 : Matrix ι ι ℂ) :=
      hS_herm.le_smul_one_iff_eigenvalues_le.mpr fun i => hi₀ i (Finset.mem_univ i)
    have hnn : 0 ≤ (u * ((hS_herm.eigenvalues i₀) • (1 : Matrix ι ι ℂ) - S)).trace.re :=
      hu_psd.re_trace_mul_nonneg (Matrix.le_iff.mp hS_le)
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      hu_tr, Complex.real_smul, Complex.sub_re, Complex.ofReal_re, mul_one] at hnn
    linarith
  have hcfc : NormedSpace.exp (mmwuLogPotential ε M T) =
      cfc (fun x : ℝ => Real.exp (ε * x)) S := by
    rw [mmwuLogPotential, ← CFC.real_exp_eq_normedSpace_exp
        (hS_herm.smul (IsSelfAdjoint.all ε)).isSelfAdjoint,
      ← cfc_comp_const_mul (p := IsSelfAdjoint) ε Real.exp S Real.continuous_exp.continuousOn
        hS_herm]
  have htr_lo : Real.exp (ε * (u * S).trace.re) ≤
      (NormedSpace.exp (mmwuLogPotential ε M T)).trace.re := by
    have hre := hS_herm.re_trace_cfc (fun x : ℝ => Real.exp (ε * x))
    rw [← hcfc, RCLike.re_to_complex] at hre
    rw [hre]
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_le hε0.le)).trans
      (Finset.single_le_sum (f := fun i => Real.exp (ε * hS_herm.eigenvalues i))
        (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i₀))
  have htr_hi := trace_exp_mmwuLogPotential_le hε0 hε1 T hM_herm hM_norm
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hlin : ε * (u * S).trace.re ≤ Real.log (Fintype.card ι) + ε ^ 2 * T +
      ε * ∑ t ∈ Finset.range T,
        (traceNormalize (NormedSpace.exp (mmwuLogPotential ε M t)) * M t).trace.re := by
    refine Real.exp_le_exp.mp (htr_lo.trans (htr_hi.trans_eq ?_))
    conv_lhs => rw [← Real.exp_log hcard_pos]
    rw [← Real.exp_add]
    congr 1
    ring
  have hdiv := mul_le_mul_of_nonneg_right hlin (inv_nonneg.mpr hε0.le)
  have h1 : (ε * (u * S).trace.re) * ε⁻¹ = (u * S).trace.re := by field_simp [hε0.ne']
  have h2 : (Real.log (Fintype.card ι) + ε ^ 2 * T +
        ε * ∑ t ∈ Finset.range T,
          (traceNormalize (NormedSpace.exp (mmwuLogPotential ε M t)) * M t).trace.re) * ε⁻¹ =
      (∑ t ∈ Finset.range T,
        (traceNormalize (NormedSpace.exp (mmwuLogPotential ε M t)) * M t).trace.re) +
        Real.log (Fintype.card ι) / ε + ε * T := by
    field_simp [hε0.ne']
    ring
  linarith

private theorem abs_re_trace_traceNormalize_sub_le [Nonempty ι]
    {W W' A : Matrix ι ι ℂ} (hW : W.PosDef) (hW' : W'.IsHermitian)
    (hA_herm : A.IsHermitian) (hAn : ‖A‖ ≤ 1)
    {c η : ℝ} (hW_lo : c • (1 : Matrix ι ι ℂ) ≤ W)
    (hη_lt : η < c) (herr : ‖W' - W‖ ≤ η) :
    |(traceNormalize W' * A).trace.re - (traceNormalize W * A).trace.re| ≤
      2 * η / (c - η) := by
  let Δ := W' - W
  have hW'_tr_lo : (Fintype.card ι : ℝ) * (c - η) ≤ W'.trace.re := by
    have hnn := (Complex.nonneg_iff.mp (Matrix.le_iff.mp
      (loewner_sub_of_l2_opNorm_sub_le hW.isHermitian hW' hW_lo herr)).trace_nonneg).1
    simp only [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Complex.real_smul,
      Complex.sub_re, Complex.re_ofReal_mul, Complex.natCast_re] at hnn
    linarith
  have hW_pos : 0 < W.trace.re := re_trace_pos_of_posDef hW
  have hW'_pos : 0 < W'.trace.re :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (sub_pos.mpr hη_lt)) hW'_tr_lo
  have hΔ_tr : |Δ.trace.re| ≤ (Fintype.card ι : ℝ) * η :=
    (abs_re_trace_le_card_mul_l2_opNorm Δ).trans
      (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg _))
  have hΔA_tr : |(Δ * A).trace.re| ≤ (Fintype.card ι : ℝ) * η :=
    (abs_re_trace_le_card_mul_l2_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_mul_le _ _).trans (by nlinarith [norm_nonneg Δ])) (Nat.cast_nonneg _))
  have hWA_tr : |(W * A).trace.re| ≤ W.trace.re := by
    simpa only [one_mul] using
      abs_re_trace_mul_le_of_l2_opNorm_le hW.posSemidef hA_herm zero_le_one hAn
  have h1 : W'.trace.re = W.trace.re + Δ.trace.re := by
    rw [← add_sub_cancel W W', Matrix.trace_add, Complex.add_re]
  have hdiff_eq : (traceNormalize W' * A).trace.re - (traceNormalize W * A).trace.re =
      ((Δ * A).trace.re * W.trace.re - (W * A).trace.re * Δ.trace.re) /
        (W'.trace.re * W.trace.re) := by
    have h2 : (W' * A).trace.re = (W * A).trace.re + (Δ * A).trace.re := by
      rw [← add_sub_cancel W W', Matrix.add_mul, Matrix.trace_add, Complex.add_re]
    simp only [traceNormalize, Matrix.smul_mul, Matrix.trace_smul, ← Complex.ofReal_inv,
      smul_eq_mul, Complex.re_ofReal_mul, h1, h2]
    field_simp [h1 ▸ hW'_pos.ne', hW_pos.ne']
    ring
  rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hW'_pos hW_pos)]
  refine (div_le_div₀ (c := 2 * ((Fintype.card ι : ℝ) * η) * W.trace.re)
    (by nlinarith [hΔ_tr, abs_nonneg Δ.trace.re, hW_pos]) ?_
    (mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (sub_pos.mpr hη_lt)) hW_pos)
    (mul_le_mul_of_nonneg_right hW'_tr_lo hW_pos.le)).trans_eq
    (by field_simp [(Nat.cast_pos.mpr Fintype.card_pos).ne', hW_pos.ne'])
  have h1 := mul_le_mul_of_nonneg_right hΔA_tr hW_pos.le
  have h2 := mul_le_mul hWA_tr hΔ_tr (abs_nonneg _) hW_pos.le
  have hsub := abs_sub ((Δ * A).trace.re * W.trace.re) ((W * A).trace.re * Δ.trace.re)
  simp only [abs_mul, abs_of_pos hW_pos] at hsub
  linarith

/-- **Controlled-precision MMWU regret bound**: if each approximate weight matrix `W' t` is
Hermitian and approximates `exp (mmwuLogPotential ε M t)` within operator norm
`η ≤ (δ / 3) * Real.exp (-(ε * T))` (`δ ≤ 1`), then every `W' t` is positive definite and the
normalized states `traceNormalize (W' t)` satisfy the MMWU regret inequality up to additional linear
drift `δ * T`. -/
theorem mmwu_perturbed_regret_le {M W' : ℕ → Matrix ι ι ℂ} {ε η δ : ℝ} {T : ℕ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hδ1 : δ ≤ 1)
    (hM_herm : ∀ t < T, (M t).IsHermitian) (hM_norm : ∀ t < T, ‖M t‖ ≤ 1)
    (hW'_herm : ∀ t < T, (W' t).IsHermitian)
    (hη : η ≤ (δ / 3) * Real.exp (-(ε * T)))
    (happrox : ∀ t < T, ‖W' t - NormedSpace.exp (mmwuLogPotential ε M t)‖ ≤ η)
    {u : Matrix ι ι ℂ} (hu_psd : u.PosSemidef) (hu_tr : u.trace = 1) :
    (∀ t < T, (W' t).PosDef) ∧
      (u * ∑ t ∈ Finset.range T, M t).trace.re ≤
        (∑ t ∈ Finset.range T, (traceNormalize (W' t) * M t).trace.re) +
          Real.log (Fintype.card ι) / ε + (ε + δ) * T := by
  have hne : Nonempty ι := not_isEmpty_iff.mp fun _ => by simp [Matrix.trace] at hu_tr
  rcases Nat.eq_zero_or_pos T with rfl | _
  · exact ⟨fun _ h => absurd h (Nat.not_lt_zero _), by
      simpa using div_nonneg
        (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos)) hε0.le⟩
  have hη_lt : η < Real.exp (-(ε * T)) := by nlinarith [Real.exp_pos (-(ε * T))]
  have hstep (t : ℕ) (ht : t < T) :
      (W' t).PosDef ∧
        (traceNormalize (NormedSpace.exp (mmwuLogPotential ε M t)) * M t).trace.re -
          (traceNormalize (W' t) * M t).trace.re ≤ δ := by
    have hH_herm := isHermitian_mmwuLogPotential ε fun s hs => hM_herm s (hs.trans ht)
    have hH_norm : ‖mmwuLogPotential ε M t‖ ≤ ε * T :=
      (l2_opNorm_mmwuLogPotential_le hε0.le fun s hs => hM_norm s (hs.trans ht)).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht.le) hε0.le)
    refine ⟨posDef_of_l2_opNorm_sub_exp_lt hH_herm (hW'_herm t ht) hH_norm hη_lt (happrox t ht),
      (le_abs_self _).trans ?_⟩
    rw [abs_sub_comm]
    exact (abs_re_trace_traceNormalize_sub_le
      (hH_herm.posSemidef_exp.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _))
      (hW'_herm t ht) (hM_herm t ht) (hM_norm t ht)
      (hermitian_exp_loewner_lower hH_herm hH_norm) hη_lt (happrox t ht)).trans
      ((div_le_iff₀ (sub_pos.mpr hη_lt)).mpr (by nlinarith [(norm_nonneg _).trans (happrox t ht)]))
  have hsum_diff : (∑ t ∈ Finset.range T,
      (traceNormalize (NormedSpace.exp (mmwuLogPotential ε M t)) * M t).trace.re) -
      ∑ t ∈ Finset.range T, (traceNormalize (W' t) * M t).trace.re ≤ δ * T := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum fun t ht => (hstep t (Finset.mem_range.mp ht)).2).trans_eq
      (by simp [mul_comm])
  refine ⟨fun t ht => (hstep t ht).1, ?_⟩
  linarith [mmwu_regret_le hε0 hε1 hM_herm hM_norm hu_psd hu_tr]

/-- Any Hermitian matrix `W` within `L2Operator`-norm error `η ≤ (ε / 3) * exp (-(ε * T))` of
`exp (mmwuLogPotential ε G t)` at round `t < T` for a Hermitian contractive prefix `G` is positive
definite. -/
theorem posDef_of_mmwuLogPotential_approx {G : ℕ → Matrix ι ι ℂ} {W : Matrix ι ι ℂ} {ε η : ℝ}
    {T t : ℕ} (ht : t < T)
    (hG_herm : ∀ s < t, (G s).IsHermitian) (hG_norm : ∀ s < t, ‖G s‖ ≤ 1)
    (hW_herm : W.IsHermitian) (hη : η ≤ (ε / 3) * Real.exp (-(ε * T)))
    (happrox : ‖W - NormedSpace.exp (mmwuLogPotential ε G t)‖ ≤ η) :
    W.PosDef := by
  have hε0 : 0 ≤ ε := by
    have hη0 : 0 ≤ (ε / 3) * Real.exp (-(ε * T)) := ((norm_nonneg _).trans happrox).trans hη
    linarith [nonneg_of_mul_nonneg_left hη0 (Real.exp_pos _)]
  have ht1 : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ht
  have hexp_le : Real.exp (-(ε * T)) ≤ Real.exp (-ε) * Real.exp (-(ε * t)) :=
    (Real.exp_le_exp.mpr (by nlinarith : -(ε * T) ≤ -ε + -(ε * t))).trans_eq (Real.exp_add _ _)
  have hε_exp : ε * Real.exp (-ε) < 1 :=
    (mul_lt_mul_of_pos_right (by linarith [Real.add_one_le_exp ε] : ε < Real.exp ε)
      (Real.exp_pos _)).trans_eq (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])
  have hη_lt : η < Real.exp (-(ε * t)) := by
    have h1 : (ε / 3) * Real.exp (-(ε * T)) ≤ ((ε / 3) * Real.exp (-ε)) * Real.exp (-(ε * t)) :=
      (mul_le_mul_of_nonneg_left hexp_le (by linarith)).trans_eq (by ring)
    exact (hη.trans h1).trans_lt <|
      (mul_lt_mul_of_pos_right (by linarith [Real.exp_pos (-ε)]) (Real.exp_pos _)).trans_eq
        (one_mul _)
  exact posDef_of_l2_opNorm_sub_exp_lt (isHermitian_mmwuLogPotential ε hG_herm) hW_herm
    (l2_opNorm_mmwuLogPotential_le hε0 hG_norm) hη_lt happrox

end Regret

/-! ### Truncated Matrix-Exponential Taylor Approximants -/

section ExpTrunc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Truncated Taylor series `∑ k ∈ range K, (k! : ℝ)⁻¹ • H ^ k` of the matrix exponential. -/
@[expose] noncomputable def expTrunc (K : ℕ) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k ∈ Finset.range K, (k.factorial : ℝ)⁻¹ • H ^ k

/-- Explicit Taylor truncation order `⌈2 * r⌉₊ + ⌈(r + log (2 / η)) / log 2⌉₊` guaranteeing
`‖expTrunc (expTruncOrder r η) H - exp H‖ ≤ η` whenever `‖H‖ ≤ r` and `0 < η`. -/
@[expose] noncomputable def expTruncOrder (r η : ℝ) : ℕ :=
  Nat.ceil (2 * r) + Nat.ceil ((r + Real.log (2 / η)) / Real.log 2)

/-- `expTrunc K H` is Hermitian whenever `H` is Hermitian. -/
theorem isHermitian_expTrunc (K : ℕ) {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (expTrunc K H).IsHermitian := by
  rw [expTrunc, IsHermitian, conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [conjTranspose_smul, star_trivial, conjTranspose_pow, hH.eq]

/-- `L2Operator`-norm Taylor remainder bound for `expTrunc K H`: if `‖H‖ ≤ r` and
`2 * r ≤ K + 1`, then `‖expTrunc K H - exp H‖ ≤ 2 * (r ^ K / K!)`. -/
theorem l2_opNorm_expTrunc_sub_exp_le {H : Matrix ι ι ℂ} {r : ℝ} {K : ℕ}
    (hHr : ‖H‖ ≤ r) (hK : 2 * r ≤ (K + 1 : ℝ)) :
    ‖expTrunc K H - NormedSpace.exp H‖ ≤ 2 * (r ^ K / (K.factorial : ℝ)) := by
  have hr0 : 0 ≤ r := (norm_nonneg H).trans hHr
  have hsumH : Summable fun k : ℕ => ((k.factorial : ℂ)⁻¹ • H ^ k) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) H).of_norm
  have hsumH_norm : Summable fun k : ℕ => ‖(k.factorial : ℂ)⁻¹ • H ^ k‖ :=
    hsumH.norm
  have hsumR : Summable fun k : ℕ => r ^ k / (k.factorial : ℝ) :=
    NormedSpace.expSeries_div_summable r
  have hsub : NormedSpace.exp H - expTrunc K H =
      ∑' j : ℕ, ((j + K).factorial : ℂ)⁻¹ • H ^ (j + K) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    dsimp only
    rw [← hsumH.sum_add_tsum_nat_add K, show (∑ k ∈ Finset.range K,
        (k.factorial : ℂ)⁻¹ • H ^ k) = expTrunc K H from
      Finset.sum_congr rfl fun k _ => by ext i j; simp [Complex.real_smul], add_sub_cancel_left]
  have hsubR : Real.exp r - ∑ k ∈ Finset.range K, r ^ k / (k.factorial : ℝ) =
      ∑' j : ℕ, r ^ (j + K) / ((j + K).factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    dsimp only
    rw [← hsumR.sum_add_tsum_nat_add K, add_sub_cancel_left]
  have hterm (k : ℕ) : ‖(k.factorial : ℂ)⁻¹ • H ^ k‖ ≤ r ^ k / (k.factorial : ℝ) := by
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    cases k with
    | zero => simpa using (IsStarProjection.one (R := Matrix ι ι ℂ)).norm_le
    | succ k => exact (norm_pow_le' H k.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg H) hHr _)
  have hdivK : r / (K.succ : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr K.succ_pos) two_pos, Nat.cast_succ]
    linarith
  have hc : ‖Complex.exp (r : ℂ) - ∑ k ∈ Finset.range K, (r : ℂ) ^ k / (k.factorial : ℂ)‖ ≤
      r ^ K / (K.factorial : ℝ) * 2 := by
    simpa [Real.norm_of_nonneg hr0] using
      Complex.exp_bound' (x := (r : ℂ)) (n := K)
        (by rwa [Complex.norm_real, Real.norm_of_nonneg hr0])
  have hc' : Real.exp r - ∑ k ∈ Finset.range K, r ^ k / (k.factorial : ℝ) ≤
      2 * (r ^ K / (K.factorial : ℝ)) := by
    have hcast : Complex.exp (r : ℂ) - ∑ k ∈ Finset.range K, (r : ℂ) ^ k / (k.factorial : ℂ) =
        ((Real.exp r - ∑ k ∈ Finset.range K, r ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hc
    linarith [le_abs_self (Real.exp r - ∑ k ∈ Finset.range K, r ^ k / (k.factorial : ℝ))]
  rw [norm_sub_rev, hsub]
  refine (norm_tsum_le_tsum_norm (hsumH_norm.comp_injective (add_left_injective K))).trans ?_
  refine ((hsumH_norm.comp_injective (add_left_injective K)).tsum_le_tsum
    (fun j => hterm (j + K)) (hsumR.comp_injective (add_left_injective K))).trans ?_
  rwa [← hsubR]

private theorem pow_div_factorial_add_le {r : ℝ} (hr0 : 0 ≤ r) {m : ℕ} (hm : 2 * r ≤ (m : ℝ)) :
    ∀ b : ℕ, r ^ (m + b) / ((m + b).factorial : ℝ) ≤
      (r ^ m / (m.factorial : ℝ)) * (1 / 2 : ℝ) ^ b
  | 0 => by simp
  | b + 1 => by
      have ih := pow_div_factorial_add_le hr0 hm b
      have hden : (0 : ℝ) < (m + b + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hrat : r / ((m + b + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hden two_pos, Nat.cast_succ, Nat.cast_add]
        linarith
      have hlhs : r ^ (m + (b + 1)) / ((m + (b + 1)).factorial : ℝ) =
          (r ^ (m + b) / ((m + b).factorial : ℝ)) * (r / ((m + b + 1 : ℕ) : ℝ)) := by
        rw [← add_assoc, pow_succ, Nat.factorial_succ, Nat.cast_mul]
        ring
      rw [hlhs, pow_succ, ← mul_assoc]
      exact mul_le_mul ih hrat (div_nonneg hr0 hden.le)
        (mul_nonneg (div_nonneg (pow_nonneg hr0 _) (Nat.cast_nonneg _))
          (pow_nonneg (by norm_num) _))

/-- Evaluating `expTrunc` at any order `K ≥ expTruncOrder r η` achieves `L2Operator`-norm error
at most `η` whenever `‖H‖ ≤ r` and `0 < η`. -/
theorem l2_opNorm_expTrunc_order_le {H : Matrix ι ι ℂ} {r η : ℝ} {K : ℕ}
    (hHr : ‖H‖ ≤ r) (hη : 0 < η) (hK : expTruncOrder r η ≤ K) :
    ‖expTrunc K H - NormedSpace.exp H‖ ≤ η := by
  have hr0 : 0 ≤ r := (norm_nonneg H).trans hHr
  set m : ℕ := Nat.ceil (2 * r)
  set b : ℕ := Nat.ceil ((r + Real.log (2 / η)) / Real.log 2)
  set b' : ℕ := K - m
  have hm : 2 * r ≤ (m : ℝ) := Nat.le_ceil _
  have hmb : m + b' = K := Nat.add_sub_of_le (le_trans (Nat.le_add_right m b) hK)
  have hbb' : b ≤ b' := Nat.le_sub_of_add_le' hK
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb : r + Real.log (2 / η) ≤ (b : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).mp (Nat.le_ceil _)
  have hexp_b : Real.exp r * (2 / η) ≤ (2 : ℝ) ^ b := by
    have h1 := Real.exp_le_exp.mpr hb
    rwa [Real.exp_add, Real.exp_log (div_pos two_pos hη), Real.exp_natCast_mul,
      Real.exp_log two_pos] at h1
  have htail := l2_opNorm_expTrunc_sub_exp_le (K := m + b') hHr (by
    rw [Nat.cast_add]
    linarith)
  have hpow_le : (1 / 2 : ℝ) ^ b' ≤ (1 / 2 : ℝ) ^ b :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hbb'
  have hdecay := (pow_div_factorial_add_le hr0 hm b').trans <|
    (mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp r hr0 m)
      (pow_nonneg (by norm_num) _)).trans
      (mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos r).le)
  rw [← hmb]
  refine htail.trans <| (mul_le_mul_of_nonneg_left hdecay (by norm_num)).trans ?_
  have h2b : (0 : ℝ) < (2 : ℝ) ^ b := pow_pos two_pos b
  rw [one_div, inv_pow, ← mul_assoc, mul_inv_le_iff₀ h2b]
  have h2 := mul_le_mul_of_nonneg_right hexp_b hη.le
  rwa [mul_assoc, div_mul_cancel₀ 2 hη.ne', mul_comm (Real.exp r) 2, mul_comm ((2 : ℝ) ^ b) η] at h2

private theorem l2_opNorm_pow_sub_pow_le {H H' : Matrix ι ι ℂ} {r : ℝ}
    (hH : ‖H‖ ≤ r) (hH' : ‖H'‖ ≤ r) :
    ∀ k : ℕ, ‖H' ^ (k + 1) - H ^ (k + 1)‖ ≤ ((k + 1 : ℕ) : ℝ) * r ^ k * ‖H' - H‖
  | 0 => by simp
  | k + 1 => by
      have hr0 : 0 ≤ r := (norm_nonneg H).trans hH
      have hsplit : H' ^ (k + 2) - H ^ (k + 2) =
          (H' - H) * H' ^ (k + 1) + H * (H' ^ (k + 1) - H ^ (k + 1)) := by
        rw [pow_succ' H' (k + 1), pow_succ' H (k + 1), Matrix.sub_mul, Matrix.mul_sub]
        abel
      have h1 : ‖(H' - H) * H' ^ (k + 1)‖ ≤ r ^ (k + 1) * ‖H' - H‖ := by
        calc ‖(H' - H) * H' ^ (k + 1)‖
            ≤ ‖H' - H‖ * ‖H' ^ (k + 1)‖ := norm_mul_le _ _
          _ ≤ ‖H' - H‖ * r ^ (k + 1) := mul_le_mul_of_nonneg_left
              ((norm_pow_le' H' k.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg H') hH' _))
              (norm_nonneg _)
          _ = r ^ (k + 1) * ‖H' - H‖ := mul_comm _ _
      have h2 : ‖H * (H' ^ (k + 1) - H ^ (k + 1))‖ ≤
          ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) * ‖H' - H‖ := by
        calc ‖H * (H' ^ (k + 1) - H ^ (k + 1))‖
            ≤ ‖H‖ * ‖H' ^ (k + 1) - H ^ (k + 1)‖ := norm_mul_le _ _
          _ ≤ r * (((k + 1 : ℕ) : ℝ) * r ^ k * ‖H' - H‖) :=
              mul_le_mul hH (l2_opNorm_pow_sub_pow_le hH hH' k) (norm_nonneg _) hr0
          _ = ((k + 1 : ℕ) : ℝ) * r ^ (k + 1) * ‖H' - H‖ := by
              rw [pow_succ']
              ring
      rw [hsplit]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      push_cast
      ring

/-- `L2Operator`-norm Lipschitz bound for `expTrunc K`: for any square matrices `H, H'` with
`‖H‖ ≤ r` and `‖H'‖ ≤ r`, `‖expTrunc K H' - expTrunc K H‖ ≤ ‖H' - H‖ * Real.exp r`. -/
theorem l2_opNorm_expTrunc_sub_expTrunc_le (K : ℕ) {H H' : Matrix ι ι ℂ} {r : ℝ}
    (hH : ‖H‖ ≤ r) (hH' : ‖H'‖ ≤ r) :
    ‖expTrunc K H' - expTrunc K H‖ ≤ ‖H' - H‖ * Real.exp r := by
  have hr0 : 0 ≤ r := (norm_nonneg H).trans hH
  cases K with
  | zero =>
      simp only [expTrunc, Finset.range_zero, Finset.sum_empty, sub_self, norm_zero]
      exact mul_nonneg (norm_nonneg _) (Real.exp_nonneg r)
  | succ K =>
      have hsub : expTrunc (K + 1) H' - expTrunc (K + 1) H =
          ∑ k ∈ Finset.range K, (((k + 1).factorial : ℝ)⁻¹ • (H' ^ (k + 1) - H ^ (k + 1))) := by
        rw [expTrunc, expTrunc, Finset.sum_range_succ', Finset.sum_range_succ',
          pow_zero, pow_zero, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => (smul_sub _ _ _).symm
      rw [hsub]
      refine (norm_sum_le _ _).trans ?_
      have hterm (k : ℕ) :
          ‖((k + 1).factorial : ℝ)⁻¹ • (H' ^ (k + 1) - H ^ (k + 1))‖ ≤
            ‖H' - H‖ * (r ^ k / (k.factorial : ℝ)) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left (l2_opNorm_pow_sub_pow_le hH hH' k)
          (by positivity)).trans_eq ?_
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hk]
      refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hr0 K) (norm_nonneg _)

end ExpTrunc

end Cslib.Matrix.MMWU
