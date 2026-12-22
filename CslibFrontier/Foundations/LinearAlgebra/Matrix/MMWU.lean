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

## Main results

* `Cslib.Matrix.MMWU.isHermitian_traceNormalize`,
  `Cslib.Matrix.MMWU.posSemidef_traceNormalize`,
  `Cslib.Matrix.MMWU.trace_traceNormalize`: density-matrix preservation under trace normalization.
* `Cslib.Matrix.MMWU.l2_opNorm_le_iff_loewner`: equivalence between `‖M‖ ≤ r` in the `L2Operator`
  norm and `-r • 1 ≤ M ≤ r • 1` for Hermitian `M`.
* `Cslib.Matrix.MMWU.posDef_of_l2_opNorm_sub_exp_lt`: spectral positivity transfer under
  `L2Operator` perturbations smaller than `exp (-r)` when `‖H‖ ≤ r`.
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

private theorem abs_re_trace_le_card_mul_l2_opNorm (A : Matrix ι ι ℂ) :
    |A.trace.re| ≤ (Fintype.card ι : ℝ) * ‖A‖ := by
  calc |A.trace.re|
      = |∑ i : ι, (A i i).re| := by rw [Matrix.trace, Complex.re_sum]; rfl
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
private theorem re_trace_pos_of_posDef [Nonempty ι] {W : Matrix ι ι ℂ} (hW : W.PosDef) :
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

end Regret

end Cslib.Matrix.MMWU
