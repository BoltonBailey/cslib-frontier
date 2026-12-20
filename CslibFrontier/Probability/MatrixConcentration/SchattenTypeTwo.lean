/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schatten-`2^m` Trace Hölder, Binomial Smoothness, and Type-2 Matrix Concentration

This module develops an elementary, self-contained Schatten-`2^m` smoothness / type-2 framework
for finite sums of independent centered complex matrices without Lieb's concavity theorem,
Golden–Thompson, or symmetrization:

1. **Reflection-Doubling Schatten-`2^m` Trace Hölder (`schatten_trace_holder`)**:
   for every `m : ℕ` (`p = 2 ^ m`, including `m = 0` via polar decomposition) and every `p`-tuple
   of square complex matrices `M`, `‖(List.ofFn M).prod.trace‖ ≤ ∏ k, schattenNorm (2 ^ m) (M k)`.
2. **Scalar Binomial Smoothness (`scalar_binomial_smoothness`)**:
   for every `t ≥ 1` and all `a, b : ℝ`,
   `(a + b) ^ (2 * t) - 2 * t * a ^ (2 * t - 1) * b ≤ (a ^ 2 + 2 * (2 * t - 1) * b ^ 2) ^ t`.
3. **Schatten-`2^m` Type-2 Inequality (`expect_schattenNorm_sq_sum_le`)**:
   for `m ≥ 1` and independent centered finite-support Hermitian random matrices `H_i` bounded in
   Schatten-`2^m` norm by `M_i`,
   `𝔼[schattenNorm (2 ^ m) (∑ i, H_i) ^ 2] ≤ 2 * (2 ^ m - 1) * ∑ i, M_i ^ 2`.
4. **Scalar-Variance Complex Rectangular Type-2 Bound
   (`expect_l2OpNorm_sum_le_schatten_type_two`)**:
   via Hermitian block dilation (`hermitianDilation`) and `p = 2 ^ m` optimization, for complex
   rectangular matrices `X_1, ..., X_k : Matrix ιL ιR ℂ` and
   independent zero-mean bounded complex random variables `‖ζ_i‖ ≤ 1`,
   `𝔼[‖∑ i, ζ_i • X_i‖] ≤ √2 * e * √(log (|ιL| + |ιR|)) * √(∑ i, ‖X_i‖ ^ 2)`.
   This is an elementary Schatten-`2^m` type-2 / scalar-variance bound using the scalar proxy
   `√(∑ i, ‖X_i‖ ^ 2)`, rather than the tighter matrix-variance proxy
   `max(‖∑ X_i X_iᴴ‖, ‖∑ X_iᴴ X_i‖) ^ (1 / 2)` of Rectangular Matrix Khintchine.

## Main definitions

* `Cslib.Probability.MatrixConcentration.schattenPow`: the `2t`-th power of the
  Schatten-`2t` norm, `((Mᴴ * M) ^ t).trace.re`.
* `Cslib.Probability.MatrixConcentration.schattenNorm`: the Schatten-`p` norm
  `(∑ i, (λ_i(Mᴴ * M)) ^ (p / 2)) ^ (1 / p)` for real `p > 0`.
* `Cslib.Probability.MatrixConcentration.hermitianDilation`: Hermitian block dilation
  `fromBlocks 0 M Mᴴ 0` of a rectangular complex matrix `M`.

## Main results

* `Cslib.Probability.MatrixConcentration.schatten_trace_holder`: reflection-doubling
  Schatten-`2^m` trace Hölder inequality for all `m : ℕ`.
* `Cslib.Probability.MatrixConcentration.scalar_binomial_smoothness`: elementary scalar
  binomial smoothness inequality for all `t ≥ 1` and `a, b : ℝ`.
* `Cslib.Probability.MatrixConcentration.l2OpNorm_hermitianDilation`: Hermitian block dilation
  preserves the `ℓ²`-operator norm.
* `Cslib.Probability.MatrixConcentration.expect_schattenNorm_sq_sum_le`: Schatten-`2^m` type-2
  second-moment inequality for sums of independent centered Hermitian random matrices.
* `Cslib.Probability.MatrixConcentration.expect_l2OpNorm_sum_le_schatten_type_two`:
  non-symmetrized Schatten-`2^m` type-2 scalar-variance operator-norm expectation bound for
  complex rectangular random matrix sums.
-/

public section

namespace Cslib.Probability.MatrixConcentration

open Finset Matrix
open scoped BigOperators ComplexOrder Matrix Matrix.Norms.L2Operator

/-! ### Schatten norms and Hermitian spectral helpers -/

/-- The `2t`-th power of the Schatten-`2t` norm of a square complex matrix `M`:
`Tr((Mᴴ * M)^t).re`. -/
@[expose] noncomputable def schattenPow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℕ) (M : Matrix ι ι ℂ) : ℝ :=
  ((Mᴴ * M) ^ t).trace.re

/-- The Schatten-`p` norm of a square complex matrix `M`, defined for `p > 0` via the
eigenvalues of `Mᴴ * M`: `(∑ i, (λ_i(Mᴴ * M)) ^ (p / 2)) ^ (1 / p)`.
For even integer orders `p = 2 * t`, this agrees with `(schattenPow t M) ^ (1 / (2 * t))`. -/
@[expose] noncomputable def schattenNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℝ) (M : Matrix ι ι ℂ) : ℝ :=
  (∑ i : ι,
    ((Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues i) ^ (p / 2)) ^ (1 / p)

section SpectralHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma schattenPow_eq_sum_eigenvalues (t : ℕ) (M : Matrix ι ι ℂ) :
    schattenPow t M =
      ∑ i : ι, ((Matrix.posSemidef_conjTranspose_mul_self M).isHermitian.eigenvalues i) ^ t := by
  have hH := (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian
  rw [schattenPow, ← cfc_pow_id (R := ℝ) (Mᴴ * M) t hH.isSelfAdjoint,
    ← RCLike.re_to_complex, hH.re_trace_cfc]

theorem schattenPow_nonneg (t : ℕ) (M : Matrix ι ι ℂ) : 0 ≤ schattenPow t M := by
  rw [schattenPow_eq_sum_eigenvalues]
  exact Finset.sum_nonneg fun i _ =>
    pow_nonneg ((Matrix.posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg i) t

theorem schattenNorm_nonneg (p : ℝ) (M : Matrix ι ι ℂ) : 0 ≤ schattenNorm p M :=
  Real.rpow_nonneg
    (Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg ((Matrix.posSemidef_conjTranspose_mul_self M).eigenvalues_nonneg i) _) _

/-- At even integer orders `2 * t`, `schattenNorm` coincides with
`(schattenPow t M) ^ (1 / (2 * t))`. -/
theorem schattenNorm_two_mul_eq (t : ℕ) (M : Matrix ι ι ℂ) :
    schattenNorm (2 * (t : ℝ)) M = (schattenPow t M) ^ ((1 : ℝ) / (2 * (t : ℝ))) := by
  rw [schattenNorm, schattenPow_eq_sum_eigenvalues]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.rpow_natCast]

theorem schattenNorm_pow_two_mul {t : ℕ} (ht : 1 ≤ t) (M : Matrix ι ι ℂ) :
    schattenNorm (2 * (t : ℝ)) M ^ (2 * t) = schattenPow t M := by
  have h2t : (2 * (t : ℝ)) ≠ 0 := by positivity
  rw [schattenNorm_two_mul_eq, ← Real.rpow_natCast, ← Real.rpow_mul (schattenPow_nonneg t M),
    show (1 : ℝ) / (2 * (t : ℝ)) * ((2 * t : ℕ) : ℝ) = 1 by
      push_cast
      field_simp [h2t],
    Real.rpow_one]

/-- Operator norm is bounded by the Schatten-`p` norm for every `p > 0`. -/
theorem l2OpNorm_le_schattenNorm {p : ℝ} (hp : 0 < p) (M : Matrix ι ι ℂ) :
    ‖M‖ ≤ schattenNorm p M := by
  have hPSD := Matrix.posSemidef_conjTranspose_mul_self M
  have hH := hPSD.isHermitian
  set S : ℝ := ∑ i : ι, (hH.eigenvalues i) ^ (p / 2)
  have hS_nn : 0 ≤ S :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hPSD.eigenvalues_nonneg i) _
  have hMsq : ‖M‖ ^ 2 ≤ S ^ (2 / p) := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, ← cfc_id ℝ (Mᴴ * M) hH.isSelfAdjoint]
    refine norm_cfc_le (by positivity) fun x hx => ?_
    obtain ⟨i, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hx
    have hnn : 0 ≤ hH.eigenvalues i := hPSD.eigenvalues_nonneg i
    rw [id_eq, Real.norm_of_nonneg hnn]
    have hsingle : (hH.eigenvalues i) ^ (p / 2) ≤ S :=
      Finset.single_le_sum (f := fun j => (hH.eigenvalues j) ^ (p / 2))
        (fun j _ => Real.rpow_nonneg (hPSD.eigenvalues_nonneg j) _) (Finset.mem_univ i)
    have hpow := Real.rpow_le_rpow (by positivity) hsingle (by positivity : (0 : ℝ) ≤ 2 / p)
    rwa [← Real.rpow_mul hnn, show (p / 2) * (2 / p) = 1 by field_simp, Real.rpow_one] at hpow
  have hsq_eq : S ^ (2 / p) = schattenNorm p M ^ 2 := by
    rw [schattenNorm, ← Real.rpow_natCast, ← Real.rpow_mul hS_nn]
    congr 1
    norm_num
    ring
  rw [hsq_eq] at hMsq
  exact (sq_le_sq₀ (norm_nonneg M) (schattenNorm_nonneg p M)).mp hMsq

theorem l2OpNorm_pow_le_schattenPow {t : ℕ} (ht : 1 ≤ t) (M : Matrix ι ι ℂ) :
    ‖M‖ ^ (2 * t) ≤ schattenPow t M := by
  rw [← schattenNorm_pow_two_mul ht]
  gcongr
  exact l2OpNorm_le_schattenNorm (by positivity) M

/-- For any square complex matrix `M` and `p > 0`, `‖M‖_{S_p} ≤ d^{1/p} ‖M‖`. -/
theorem schattenNorm_le {p : ℝ} (hp : 0 < p) (M : Matrix ι ι ℂ) :
    schattenNorm p M ≤ (Fintype.card ι : ℝ) ^ (1 / p) * ‖M‖ := by
  have hPSD := Matrix.posSemidef_conjTranspose_mul_self M
  have hH := hPSD.isHermitian
  have hsum : ∑ i : ι, (hH.eigenvalues i) ^ (p / 2) ≤ (Fintype.card ι : ℝ) * ‖M‖ ^ p := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    have hnn : 0 ≤ hH.eigenvalues i := hPSD.eigenvalues_nonneg i
    have heig : hH.eigenvalues i ≤ ‖M‖ ^ 2 := by
      have h1 : |hH.eigenvalues i| ≤ ‖Mᴴ * M‖ :=
        Real.norm_eq_abs _ ▸ spectrum.norm_le_norm_of_mem (hH.eigenvalues_mem_spectrum_real i)
      rwa [abs_of_nonneg hnn, Matrix.l2_opNorm_conjTranspose_mul_self, ← sq] at h1
    calc (hH.eigenvalues i) ^ (p / 2)
        ≤ (‖M‖ ^ 2) ^ (p / 2) := by gcongr
      _ = ‖M‖ ^ p := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg M)]
          congr 1
          norm_num
          ring
  have hS_nn : 0 ≤ ∑ i : ι, (hH.eigenvalues i) ^ (p / 2) :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hPSD.eigenvalues_nonneg i) _
  calc schattenNorm p M
      ≤ ((Fintype.card ι : ℝ) * ‖M‖ ^ p) ^ (1 / p) := Real.rpow_le_rpow hS_nn hsum (by positivity)
    _ = (Fintype.card ι : ℝ) ^ (1 / p) * (‖M‖ ^ p) ^ (1 / p) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ = (Fintype.card ι : ℝ) ^ (1 / p) * ‖M‖ := by
        rw [← Real.rpow_mul (norm_nonneg M), mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma mul_conjTranspose_pow {t : ℕ} (M : Matrix ι ι ℂ) :
    (M * Mᴴ) ^ (t + 1) = M * (Mᴴ * M) ^ t * Mᴴ := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [Matrix.mul_assoc]

/-- Adjoint invariance of `schattenPow`. -/
theorem schattenPow_conjTranspose (t : ℕ) (M : Matrix ι ι ℂ) :
    schattenPow t Mᴴ = schattenPow t M := by
  cases t with
  | zero => simp [schattenPow]
  | succ k =>
    simp only [schattenPow, Matrix.conjTranspose_conjTranspose]
    rw [mul_conjTranspose_pow M, Matrix.trace_mul_cycle, ← pow_succ']

/-- Homogeneity of `schattenPow` under real scalar multiplication. -/
theorem schattenPow_smul_real (t : ℕ) (c : ℝ) (M : Matrix ι ι ℂ) :
    schattenPow t ((c : ℂ) • M) = c ^ (2 * t) * schattenPow t M := by
  have hmul : ((c : ℂ) • M)ᴴ * ((c : ℂ) • M) = ((c ^ 2 : ℝ) : ℂ) • (Mᴴ * M) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, sq, Complex.ofReal_mul]
  rw [schattenPow, hmul, smul_pow, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, ← pow_mul, schattenPow]

theorem schattenNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (M : Matrix ι ι ℂ) :
    schattenNorm p M = 0 ↔ M = 0 := by
  constructor
  · intro h
    have hnorm : ‖M‖ ≤ 0 := h ▸ l2OpNorm_le_schattenNorm hp M
    exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg M))
  · rintro rfl
    refine le_antisymm ?_ (schattenNorm_nonneg p 0)
    simpa only [norm_zero, mul_zero] using schattenNorm_le hp (0 : Matrix ι ι ℂ)

open scoped MatrixOrder in
private lemma schattenNorm_one_eq_traceNorm (M : Matrix ι ι ℂ) :
    schattenNorm 1 M = M.traceNorm := by
  have hPSD := Matrix.posSemidef_conjTranspose_mul_self M
  have hsqrt : CFC.sqrt (Mᴴ * M) = cfc Real.sqrt (Mᴴ * M) := by
    rw [CFC.sqrt_eq_real_sqrt (Mᴴ * M) hPSD.nonneg,
      cfcₙ_eq_cfc Real.continuous_sqrt.continuousOn Real.sqrt_zero]
  rw [Matrix.traceNorm, hsqrt, ← RCLike.re_to_complex, hPSD.isHermitian.re_trace_cfc,
    schattenNorm, div_one, Real.rpow_one]
  exact Finset.sum_congr rfl fun i _ => (Real.sqrt_eq_rpow _).symm

omit [Fintype ι] [DecidableEq ι] in
private lemma exists_unit_phase_mul_re (z : ℂ) :
    ∃ u : ℂ, star u * u = 1 ∧ (u * z).re = ‖z‖ := by
  by_cases h0 : z = 0
  · exact ⟨1, by simp, by simp [h0]⟩
  · have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
    refine ⟨star z / (‖z‖ : ℂ), ?_, ?_⟩
    · simp only [map_div₀, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj,
        div_mul_div_comm, Complex.mul_conj', sq, div_self (mul_ne_zero hn hn)]
    · rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq,
        mul_div_cancel_right₀ _ hn, Complex.ofReal_re]

omit [DecidableEq ι] in
/-- Trace Cauchy–Schwarz inequality derived from `Matrix.sq_re_trace_mul_conjTranspose_le`
via complex phase rotation. -/
private lemma norm_trace_mul_sq_le (X Y : Matrix ι ι ℂ) :
    ‖(X * Y).trace‖ ^ 2 ≤ (Xᴴ * X).trace.re * (Yᴴ * Y).trace.re := by
  obtain ⟨u, hu, hre⟩ := exists_unit_phase_mul_re (X * Y).trace
  have hcs := Matrix.sq_re_trace_mul_conjTranspose_le (u • X) Yᴴ
  have hX : ((u • X) * (u • X)ᴴ).trace.re = (Xᴴ * X).trace.re := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm, hu,
      one_smul, Matrix.trace_mul_comm]
  rw [Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at hcs
  simpa only [RCLike.re_to_complex, hre, hX] using hcs

private lemma conjTranspose_listProd (L : List (Matrix ι ι ℂ)) :
    L.prodᴴ = (L.reverse.map Matrix.conjTranspose).prod := by
  induction L with
  | nil => simp
  | cons A L ih =>
    simp only [List.prod_cons, Matrix.conjTranspose_mul, ih, List.reverse_cons,
      List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]

/-- Alternating sequence of `n` consecutive pairs `(Aᴴ, A)`. -/
private def altPairs (A : Matrix ι ι ℂ) : ℕ → List (Matrix ι ι ℂ)
  | 0 => []
  | n + 1 => Aᴴ :: A :: altPairs A n

omit [Fintype ι] [DecidableEq ι] in
private lemma altPairs_length (A : Matrix ι ι ℂ) (n : ℕ) :
    (altPairs A n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [altPairs, List.length_cons, ih]
    omega

omit [Fintype ι] [DecidableEq ι] in
private lemma altPairs_append (A : Matrix ι ι ℂ) (a b : ℕ) :
    altPairs A a ++ altPairs A b = altPairs A (a + b) := by
  induction a with
  | zero => simp [altPairs]
  | succ a ih =>
    simp only [altPairs, List.cons_append, ih]
    rw [Nat.succ_add]
    rfl

omit [Fintype ι] [DecidableEq ι] in
private lemma altPairs_reverse_map (A : Matrix ι ι ℂ) (n : ℕ) :
    (altPairs A n).reverse.map Matrix.conjTranspose = altPairs A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [altPairs, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      Matrix.conjTranspose_conjTranspose, ih]
    rw [show altPairs A n ++ [Aᴴ] ++ [A] = altPairs A n ++ altPairs A 1 by simp [altPairs],
      altPairs_append]
    rfl

private lemma altPairs_prod (A : Matrix ι ι ℂ) (n : ℕ) :
    (altPairs A n).prod = (Aᴴ * A) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [altPairs, List.prod_cons, ih, pow_succ', Matrix.mul_assoc]

omit [DecidableEq ι] in
@[local fun_prop]
private lemma continuous_matrix_trace :
    Continuous (fun N : Matrix ι ι ℂ => N.trace) := by
  change Continuous (fun N : Matrix ι ι ℂ => ∑ i : ι, N i i)
  fun_prop

private lemma continuous_schattenPow (t : ℕ) :
    Continuous (schattenPow (ι := ι) t) := by
  unfold schattenPow
  fun_prop

private lemma continuous_listProd_trace (p : ℕ) :
    Continuous (fun M : Fin p → Matrix ι ι ℂ => ‖(List.ofFn M).prod.trace‖) := by
  have hprod : Continuous (fun M : Fin p → Matrix ι ι ℂ => (List.ofFn M).prod) := by
    induction p with
    | zero =>
      simp only [List.ofFn_zero, List.prod_nil]
      fun_prop
    | succ p ih =>
      simp only [List.ofFn_succ, List.prod_cons]
      exact (continuous_apply 0).mul (ih.comp (by fun_prop))
  fun_prop

private lemma list_trace_append_comm (L₁ L₂ : List (Matrix ι ι ℂ)) :
    (L₁ ++ L₂).prod.trace = (L₂ ++ L₁).prod.trace := by
  rw [List.prod_append, List.prod_append, Matrix.trace_mul_comm]

private lemma isCompact_schattenUnitBall {t : ℕ} (ht : 1 ≤ t) :
    IsCompact {A : Matrix ι ι ℂ | schattenPow t A ≤ 1} := by
  have hsub : {A : Matrix ι ι ℂ | schattenPow t A ≤ 1} ⊆ Metric.closedBall 0 1 := fun A hA => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_pow_le_pow_left₀ (by omega : 2 * t ≠ 0) zero_le_one
      (by simpa only [one_pow] using (l2OpNorm_pow_le_schattenPow ht A).trans hA)
  exact (isCompact_closedBall 0 1).of_isClosed_subset
    (isClosed_le (continuous_schattenPow t) continuous_const) hsub

private lemma schattenUnitBall_mem_ref {t : ℕ} {K : List (Matrix ι ι ℂ)}
    (hK : ∀ A ∈ K, schattenPow t A ≤ 1) :
    ∀ A ∈ K.reverse.map Matrix.conjTranspose ++ K, schattenPow t A ≤ 1 := fun A hA => by
  rcases List.mem_append.mp hA with hA1 | hA2
  · obtain ⟨X, hX, rfl⟩ := List.mem_map.mp hA1
    rw [schattenPow_conjTranspose]
    exact hK X (List.mem_reverse.mp hX)
  · exact hK A hA2

private lemma schattenUnitBall_reflect_max {m : ℕ} (hm : 1 ≤ m) {C : ℝ}
    (hmax : ∀ L' : List (Matrix ι ι ℂ), L'.length = 2 ^ m →
      (∀ A ∈ L', schattenPow (2 ^ (m - 1)) A ≤ 1) → ‖L'.prod.trace‖ ≤ C)
    {L' : List (Matrix ι ι ℂ)} (hlen : L'.length = 2 ^ m)
    (hmem : ∀ A ∈ L', schattenPow (2 ^ (m - 1)) A ≤ 1) (hF : ‖L'.prod.trace‖ = C) :
    let L₁ := L'.take (2 ^ (m - 1))
    let Lref := L₁.reverse.map Matrix.conjTranspose ++ L₁
    Lref.length = 2 ^ m ∧ (∀ A ∈ Lref, schattenPow (2 ^ (m - 1)) A ≤ 1) ∧
      ‖Lref.prod.trace‖ = C := by
  set t : ℕ := 2 ^ (m - 1)
  have hp_eq : 2 ^ m = 2 * t := (mul_pow_sub_one (by omega : m ≠ 0) 2).symm
  set L₁ := L'.take t
  set L₂ := L'.drop t
  set LrefL := L₁.reverse.map Matrix.conjTranspose ++ L₁
  set LrefR := L₂.reverse.map Matrix.conjTranspose ++ L₂
  have hlenL : LrefL.length = 2 ^ m := by
    simp only [LrefL, L₁, List.length_append, List.length_map, List.length_reverse,
      List.length_take, hlen, hp_eq]
    omega
  have hlenR : LrefR.length = 2 ^ m := by
    simp only [LrefR, L₂, List.length_append, List.length_map, List.length_reverse,
      List.length_drop, hlen, hp_eq]
    omega
  have hmemL : ∀ A ∈ LrefL, schattenPow t A ≤ 1 :=
    schattenUnitBall_mem_ref fun A hA => hmem A (List.mem_of_mem_take hA)
  have hmemR : ∀ A ∈ LrefR, schattenPow t A ≤ 1 :=
    schattenUnitBall_mem_ref fun A hA => hmem A (List.mem_of_mem_drop hA)
  have hcs : C ^ 2 ≤ ‖LrefL.prod.trace‖ * ‖LrefR.prod.trace‖ := by
    rw [← hF, show L'.prod = L₁.prod * L₂.prod by rw [← List.prod_append, List.take_append_drop],
      List.prod_append, ← conjTranspose_listProd, List.prod_append, ← conjTranspose_listProd]
    exact (norm_trace_mul_sq_le L₁.prod L₂.prod).trans (mul_le_mul (Complex.re_le_norm _)
      (Complex.re_le_norm _)
      (by simpa only [schattenPow, pow_one] using schattenPow_nonneg 1 L₂.prod)
      (norm_nonneg _))
  have hleL : ‖LrefL.prod.trace‖ ≤ C := hmax LrefL hlenL hmemL
  have hleR : ‖LrefR.prod.trace‖ ≤ C := hmax LrefR hlenR hmemR
  refine ⟨hlenL, hmemL, le_antisymm hleL ?_⟩
  rcases eq_or_lt_of_le (hF ▸ norm_nonneg _) with hC0 | hCpos
  · exact hC0 ▸ norm_nonneg _
  · exact le_of_mul_le_mul_right ((sq C ▸ hcs).trans
      (mul_le_mul_of_nonneg_left hleR (norm_nonneg _))) hCpos

private lemma cyclic_swap_preserves {P : Matrix ι ι ℂ → Prop} {len : ℕ} {C : ℝ}
    {A B : List (Matrix ι ι ℂ)}
    (hlen : (A ++ B).length = len) (hmem : ∀ X ∈ A ++ B, P X)
    (hC : ‖(A ++ B).prod.trace‖ = C) :
    (B ++ A).length = len ∧ (∀ X ∈ B ++ A, P X) ∧ ‖(B ++ A).prod.trace‖ = C :=
  ⟨by simpa only [List.length_append, add_comm] using hlen,
    fun X hX => hmem X (List.mem_append.mpr (List.mem_append.mp hX).symm),
    by rwa [list_trace_append_comm]⟩

private lemma schattenUnitBall_double_altPairs {m : ℕ} (hm : 1 ≤ m) {C : ℝ}
    (hmax : ∀ L' : List (Matrix ι ι ℂ), L'.length = 2 ^ m →
      (∀ A ∈ L', schattenPow (2 ^ (m - 1)) A ≤ 1) → ‖L'.prod.trace‖ ≤ C)
    (M₀ : Fin (2 ^ m) → Matrix ι ι ℂ)
    (hM₀_mem : ∀ k, schattenPow (2 ^ (m - 1)) (M₀ k) ≤ 1)
    (hM₀_C : ‖(List.ofFn M₀).prod.trace‖ = C) :
    ∀ k : ℕ, 1 ≤ k → k ≤ m →
      ∃ Lk : List (Matrix ι ι ℂ), Lk.length = 2 ^ m ∧
        (∀ X ∈ Lk, schattenPow (2 ^ (m - 1)) X ≤ 1) ∧ ‖Lk.prod.trace‖ = C ∧
        Lk.take (2 ^ k) = altPairs (M₀ ⟨0, Nat.two_pow_pos m⟩) (2 ^ (k - 1)) := by
  set t : ℕ := 2 ^ (m - 1)
  have ht_pos : 1 ≤ t := Nat.one_le_pow _ _ two_pos
  have hp_eq : 2 ^ m = 2 * t := (mul_pow_sub_one (by omega : m ≠ 0) 2).symm
  let A : Matrix ι ι ℂ := M₀ ⟨0, Nat.two_pow_pos m⟩
  intro k hk1 hkm
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      obtain ⟨href_len, href_mem, href_C⟩ := schattenUnitBall_reflect_max hm hmax List.length_ofFn
        (fun X hX => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hX; exact hM₀_mem j) hM₀_C
      set T := (List.ofFn M₀).take t
      have hT_len : T.length = t := by
        simp only [T, List.length_take, List.length_ofFn, hp_eq]
        omega
      have hT_eq : T = A :: T.drop 1 := by
        have h0 : T[0]'(by omega) = A := by simp [T, A]
        rw [← h0, ← List.drop_eq_getElem_cons (by omega), List.drop_zero]
      set R := T.drop 1
      have href_eq : T.reverse.map Matrix.conjTranspose ++ T =
          R.reverse.map Matrix.conjTranspose ++ (altPairs A 1 ++ R) := by
        rw [hT_eq]
        simp [altPairs, List.append_assoc]
      rw [href_eq] at href_len href_mem href_C
      obtain ⟨h1, h2, h3⟩ := cyclic_swap_preserves href_len href_mem href_C
      exact ⟨(altPairs A 1 ++ R) ++ R.reverse.map Matrix.conjTranspose, h1, h2, h3, by
        simp only [altPairs, List.cons_append, List.nil_append]
        rfl⟩
    · obtain ⟨Lk, hlen, hmem, hC_eq, htake⟩ := ih (by omega) (by omega)
      obtain ⟨href_len, href_mem, href_C⟩ :=
        schattenUnitBall_reflect_max hm hmax hlen hmem hC_eq
      set T := Lk.take t
      have hT_split : T = altPairs A (2 ^ (k - 1)) ++ T.drop (2 ^ k) := by
        have hpow_le : 2 ^ k ≤ t := Nat.pow_le_pow_right two_pos (by omega)
        have htakeT : T.take (2 ^ k) = altPairs A (2 ^ (k - 1)) := by
          rw [List.take_take, Nat.min_eq_left hpow_le, htake]
        rw [← htakeT, List.take_append_drop]
      set R := T.drop (2 ^ k)
      have hpow_add : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
        rw [← two_mul, mul_pow_sub_one (by omega : k ≠ 0) 2]
      have href_eq : T.reverse.map Matrix.conjTranspose ++ T =
          R.reverse.map Matrix.conjTranspose ++ (altPairs A (2 ^ k) ++ R) := by
        conv_lhs => rw [hT_split]
        rw [List.reverse_append, List.map_append, altPairs_reverse_map, List.append_assoc,
          ← List.append_assoc (altPairs A (2 ^ (k - 1))), altPairs_append, hpow_add]
      rw [href_eq] at href_len href_mem href_C
      obtain ⟨h1, h2, h3⟩ := cyclic_swap_preserves href_len href_mem href_C
      refine ⟨(altPairs A (2 ^ k) ++ R) ++ R.reverse.map Matrix.conjTranspose, h1, h2, h3, ?_⟩
      rw [Nat.add_sub_cancel, List.append_assoc,
        List.take_left' (by rw [altPairs_length, pow_succ'])]

private lemma schatten_trace_holder_unitBall {m : ℕ} (hm : 1 ≤ m)
    {L : List (Matrix ι ι ℂ)} (hlen : L.length = 2 ^ m)
    (hmem : ∀ A ∈ L, schattenPow (2 ^ (m - 1)) A ≤ 1) :
    ‖L.prod.trace‖ ≤ 1 := by
  set t : ℕ := 2 ^ (m - 1)
  have ht_pos : 1 ≤ t := Nat.one_le_pow _ _ two_pos
  have h0B : schattenPow t (0 : Matrix ι ι ℂ) ≤ 1 := by
    rw [schattenPow, Matrix.conjTranspose_zero, Matrix.zero_mul, zero_pow (by omega),
      Matrix.trace_zero, Complex.zero_re]
    exact zero_le_one
  obtain ⟨M₀, hM₀_mem, hM₀_max⟩ :=
    (isCompact_univ_pi fun _ : Fin (2 ^ m) =>
      isCompact_schattenUnitBall (ι := ι) ht_pos).exists_isMaxOn
      ⟨fun _ => 0, fun _ _ => h0B⟩ (continuous_listProd_trace (2 ^ m)).continuousOn
  set C : ℝ := ‖(List.ofFn M₀).prod.trace‖
  have hmax_list : ∀ L' : List (Matrix ι ι ℂ), L'.length = 2 ^ m →
      (∀ A ∈ L', schattenPow t A ≤ 1) → ‖L'.prod.trace‖ ≤ C := fun L' hlen' hmem' => by
    let f : Fin (2 ^ m) → Matrix ι ι ℂ := fun k => L'[k.val]'(by omega)
    have hf_list : List.ofFn f = L' :=
      List.ext_getElem (by simp [hlen']) fun i _ _ => by simp [f]
    exact hf_list ▸ hM₀_max fun k _ => hmem' _ (List.getElem_mem _)
  obtain ⟨Lm, hLm_len, _, hLm_C, hLm_take⟩ :=
    schattenUnitBall_double_altPairs hm hmax_list M₀ (fun k => hM₀_mem k (Set.mem_univ k)) rfl
      m hm le_rfl
  have hLm_eq : Lm = altPairs (M₀ ⟨0, Nat.two_pow_pos m⟩) t :=
    (hLm_len ▸ List.take_length).symm.trans hLm_take
  have hC_le_one : C ≤ 1 := by
    rw [← hLm_C, hLm_eq, altPairs_prod]
    have hPSD := Matrix.posSemidef_conjTranspose_mul_self (M₀ ⟨0, Nat.two_pow_pos m⟩)
    rw [← (hPSD.isHermitian.pow t).ofReal_re_trace, RCLike.norm_ofReal, RCLike.re_to_complex]
    change ‖schattenPow t (M₀ ⟨0, Nat.two_pow_pos m⟩)‖ ≤ 1
    rw [Real.norm_of_nonneg (schattenPow_nonneg t _)]
    exact hM₀_mem _ (Set.mem_univ _)
  exact (hmax_list L hlen hmem).trans hC_le_one

private lemma listProd_ofFn_smul : ∀ (n : ℕ) (c : Fin n → ℂ) (F : Fin n → Matrix ι ι ℂ),
    (List.ofFn fun k => c k • F k).prod = (∏ k : Fin n, c k) • (List.ofFn F).prod
  | 0, _, _ => by simp
  | n + 1, c, F => by
    rw [List.ofFn_succ, List.prod_cons,
      listProd_ofFn_smul n (fun j => c j.succ) (fun j => F j.succ),
      List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]

/-- **Reflection-Doubling Schatten-`2^m` Trace Hölder Inequality:**
For every `m : ℕ` (`p = 2 ^ m`) and every `p`-tuple of square complex matrices `M`,
`‖(M_0 * ... * M_{p-1}).trace‖ ≤ ∏ k, schattenNorm (2 ^ m) (M k)`. -/
theorem schatten_trace_holder (m : ℕ) (M : Fin (2 ^ m) → Matrix ι ι ℂ) :
    ‖(List.ofFn M).prod.trace‖ ≤ ∏ k : Fin (2 ^ m), schattenNorm (2 ^ m : ℝ) (M k) := by
  cases m with
  | zero =>
    set A : Matrix ι ι ℂ := M 0
    have hprodL : (List.ofFn M).prod = A := by simp [List.ofFn_succ, A]
    have hprodR : ∏ k : Fin (2 ^ 0), schattenNorm (2 ^ 0 : ℝ) (M k) = A.traceNorm := by
      simp [schattenNorm_one_eq_traceNorm, A]
    rw [hprodL, hprodR]
    obtain ⟨u, hu, hre⟩ := exists_unit_phase_mul_re A.trace
    have hU : (star u • (1 : Matrix ι ι ℂ)) ∈ unitaryGroup ι ℂ := by
      simp only [Matrix.mem_unitaryGroup_iff', star_smul, star_one, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, Matrix.one_mul, star_star, hu, one_smul]
    have htr : ((star u • (1 : Matrix ι ι ℂ))ᴴ * A).trace.re = ‖A.trace‖ := by
      simp [Matrix.conjTranspose_smul, Matrix.trace_smul, hre]
    exact htr ▸ A.re_trace_conjTranspose_mul_le_traceNorm (star u • 1) hU
  | succ m =>
    have hm : 1 ≤ m + 1 := Nat.succ_pos m
    by_cases hne : IsEmpty ι
    · simp only [trace_eq_zero_of_isEmpty, norm_zero]
      exact Finset.prod_nonneg fun k _ => schattenNorm_nonneg _ _
    set t : ℕ := 2 ^ m
    have ht_pos : 1 ≤ t := Nat.one_le_pow _ _ two_pos
    have hp_eq : 2 ^ (m + 1) = 2 * t := by rw [pow_succ']
    have hp_real : (2 ^ (m + 1) : ℝ) = 2 * (t : ℝ) := by exact_mod_cast hp_eq
    by_cases hzero : ∃ k : Fin (2 ^ (m + 1)), schattenNorm (2 ^ (m + 1) : ℝ) (M k) = 0
    · obtain ⟨k₀, hk₀⟩ := hzero
      have hMk0 : M k₀ = 0 := (schattenNorm_eq_zero_iff (by positivity) (M k₀)).mp hk₀
      have hmem0 : (0 : Matrix ι ι ℂ) ∈ List.ofFn M := List.mem_ofFn.mpr ⟨k₀, hMk0⟩
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem0
      rw [hl, List.prod_append, List.prod_cons, zero_mul, mul_zero, Matrix.trace_zero, norm_zero]
      exact Finset.prod_nonneg fun k _ => schattenNorm_nonneg _ _
    push Not at hzero
    have hpos : ∀ k : Fin (2 ^ (m + 1)), 0 < schattenNorm (2 ^ (m + 1) : ℝ) (M k) := fun k =>
      lt_of_le_of_ne (schattenNorm_nonneg _ _) (Ne.symm (hzero k))
    let N : Fin (2 ^ (m + 1)) → Matrix ι ι ℂ :=
      fun k => (((schattenNorm (2 ^ (m + 1) : ℝ) (M k))⁻¹ : ℝ) : ℂ) • M k
    have hN_mem : ∀ X ∈ List.ofFn N, schattenPow t X ≤ 1 := fun X hX => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hX
      rw [schattenPow_smul_real, inv_pow, ← hp_eq]
      have hpow : schattenNorm (2 ^ (m + 1) : ℝ) (M k) ^ (2 ^ (m + 1)) = schattenPow t (M k) := by
        rw [hp_eq, hp_real, schattenNorm_pow_two_mul ht_pos]
      rw [hpow, inv_mul_cancel₀ (hpow ▸ pow_pos (hpos k) _).ne']
    have hscale : (List.ofFn N).prod =
        (((∏ k : Fin (2 ^ (m + 1)), (schattenNorm (2 ^ (m + 1) : ℝ) (M k))⁻¹ : ℝ) : ℂ)) •
          (List.ofFn M).prod := by
      simpa only [← Complex.ofReal_prod] using listProd_ofFn_smul (2 ^ (m + 1))
        (fun k => (((schattenNorm (2 ^ (m + 1) : ℝ) (M k))⁻¹ : ℝ) : ℂ)) M
    have hbound := schatten_trace_holder_unitBall hm (L := List.ofFn N) List.length_ofFn hN_mem
    rw [hscale, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Finset.prod_nonneg fun k _ => inv_nonneg.mpr (hpos k).le),
      Finset.prod_inv_distrib] at hbound
    rwa [inv_mul_le_iff₀ (Finset.prod_pos fun k _ => hpos k), mul_one] at hbound

end SpectralHelpers

/-! ### Scalar Binomial Smoothness -/

/-- **Scalar Binomial Smoothness:**
For every `t ≥ 1` and all `a, b : ℝ`,
`(a + b)^(2t) - 2t * a^(2t - 1) * b ≤ (a^2 + 2 * (2t - 1) * b^2)^t`. -/
theorem scalar_binomial_smoothness {t : ℕ} (ht : 1 ≤ t) (a b : ℝ) :
    (a + b) ^ (2 * t) - 2 * (t : ℝ) * a ^ (2 * t - 1) * b ≤
      (a ^ 2 + 2 * (2 * (t : ℝ) - 1) * b ^ 2) ^ t := by
  by_cases ht1 : t = 1
  · subst ht1
    norm_num
    nlinarith
  have ht2 : 2 ≤ t := by omega
  have ht_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  set c : ℝ := 2 * (2 * (t : ℝ) - 1)
  have hc1 : 1 ≤ c := by cast_linarith
  have hc_pos : 0 < c := by linarith
  have hunit : ∀ x : ℝ, (1 + x) ^ (2 * t) - 2 * (t : ℝ) * x ≤ (1 + c * x ^ 2) ^ t := by
    let g : ℝ → ℝ := fun x => (1 + c * x ^ 2) ^ t - (1 + x) ^ (2 * t) + 2 * (t : ℝ) * x
    let g' : ℝ → ℝ := fun x =>
      2 * (t : ℝ) * (c * x * (1 + c * x ^ 2) ^ (t - 1) - (1 + x) ^ (2 * t - 1) + 1)
    have hdg : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x => by
      have h : HasDerivAt g _ x :=
        (((((hasDerivAt_pow 2 x).const_mul c).const_add (1 : ℝ)).pow t).sub
          (((hasDerivAt_id x).const_add (1 : ℝ)).pow (2 * t))).add
          ((hasDerivAt_id x).const_mul (2 * (t : ℝ)))
      refine h.congr_deriv ?_
      simp only [g', id_eq, Nat.cast_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      ring
    have hpow_bound (x : ℝ) : (1 + x) ^ (2 * t - 2) ≤ 2 * (1 + c * x ^ 2) ^ (t - 1) := by
      have hcs : (1 + x) ^ 2 ≤ (1 + c⁻¹) * (1 + c * x ^ 2) := by
        have hdiff : (1 + c⁻¹) * (1 + c * x ^ 2) - (1 + x) ^ 2 = c⁻¹ * (c * x - 1) ^ 2 := by
          field_simp
          ring
        linarith [show 0 ≤ c⁻¹ * (c * x - 1) ^ 2 by positivity]
      have hexp : (1 + c⁻¹) ^ (t - 1) ≤ 2 := by
        calc (1 + c⁻¹) ^ (t - 1)
            ≤ Real.exp c⁻¹ ^ (t - 1) := by
              gcongr
              linarith [Real.add_one_le_exp c⁻¹]
          _ = Real.exp (((t - 1 : ℕ) : ℝ) * c⁻¹) := (Real.exp_natCast_mul _ _).symm
          _ ≤ Real.exp (1 / 2) := by
              gcongr
              rw [Nat.cast_sub (by omega), Nat.cast_one, ← div_eq_mul_inv, div_le_iff₀ hc_pos]
              dsimp only [c]
              linarith
          _ ≤ 2 := le_of_pow_le_pow_left₀ two_ne_zero zero_le_two (by
              rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
              linarith [Real.exp_one_lt_d9])
      calc (1 + x) ^ (2 * t - 2)
          = ((1 + x) ^ 2) ^ (t - 1) := by rw [← pow_mul, show 2 * (t - 1) = 2 * t - 2 by omega]
        _ ≤ ((1 + c⁻¹) * (1 + c * x ^ 2)) ^ (t - 1) := by gcongr
        _ = (1 + c⁻¹) ^ (t - 1) * (1 + c * x ^ 2) ^ (t - 1) := mul_pow _ _ _
        _ ≤ 2 * (1 + c * x ^ 2) ^ (t - 1) := by gcongr
    have hg'_mono : Monotone g' := by
      refine monotone_of_deriv_nonneg (by fun_prop) fun x => ?_
      have hd : HasDerivAt g' _ x :=
        (((((hasDerivAt_id x).const_mul c).mul
            ((((hasDerivAt_pow 2 x).const_mul c).const_add (1 : ℝ)).pow (t - 1))).sub
          (((hasDerivAt_id x).const_add (1 : ℝ)).pow (2 * t - 1))).add
          (hasDerivAt_const x (1 : ℝ))).const_mul (2 * (t : ℝ))
      have h2t1 : ((2 * t - 1 : ℕ) : ℝ) = 2 * (t : ℝ) - 1 := by
        simp only [Nat.cast_sub (by omega : 1 ≤ 2 * t), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hd.deriv, show t - 1 - 1 = t - 2 by omega, show 2 * t - 1 - 1 = 2 * t - 2 by omega, h2t1]
      refine mul_nonneg (by positivity) ?_
      simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, add_zero]
      nlinarith [hpow_bound x, show c = 2 * (2 * (t : ℝ) - 1) from rfl,
        show 0 ≤ 2 * c ^ 2 * ((t - 1 : ℕ) : ℝ) * x ^ 2 * (1 + c * x ^ 2) ^ (t - 2) by positivity]
    have hdiff : Differentiable ℝ g := fun y => (hdg y).differentiableAt
    intro x
    have hgx : 0 ≤ g x := by
      have hg0 : g 0 = 0 := by simp [g]
      have hg'0 : g' 0 = 0 := by simp [g']
      rcases le_total 0 x with hx | hx
      · exact hg0 ▸ monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
          hdiff.differentiableOn
          (fun y hy => (hdg y).deriv.symm ▸ hg'0 ▸ hg'_mono (interior_subset hy))
          le_rfl hx hx
      · exact hg0 ▸ antitoneOn_of_deriv_nonpos (convex_Iic 0) hdiff.continuous.continuousOn
          hdiff.differentiableOn
          (fun y hy => (hdg y).deriv.symm ▸ hg'0 ▸ hg'_mono (interior_subset hy))
          hx le_rfl hx
    dsimp only [g] at hgx
    linarith
  by_cases ha : a = 0
  · subst ha
    rw [zero_add, zero_pow (by omega : 2 * t - 1 ≠ 0), mul_zero, zero_mul, sub_zero,
      zero_pow two_ne_zero, zero_add, show b ^ (2 * t) = (b ^ 2) ^ t by rw [← pow_mul]]
    gcongr
    nlinarith [sq_nonneg b]
  · have hmul := mul_le_mul_of_nonneg_left (hunit (b / a)) (pow_nonneg (sq_nonneg a) t)
    have hlhs : (a ^ 2) ^ t * ((1 + b / a) ^ (2 * t) - 2 * (t : ℝ) * (b / a)) =
        (a + b) ^ (2 * t) - 2 * (t : ℝ) * a ^ (2 * t - 1) * b := by
      rw [mul_sub, ← pow_mul, ← mul_pow, mul_add, mul_one, mul_div_cancel₀ _ ha,
        show a ^ (2 * t) = a ^ (2 * t - 1) * a by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
      field_simp [ha]
    have hrhs : (a ^ 2) ^ t * (1 + c * (b / a) ^ 2) ^ t = (a ^ 2 + c * b ^ 2) ^ t := by
      rw [← mul_pow]
      congr 1
      field_simp [ha]
    rwa [hlhs, hrhs] at hmul

/-! ### Hermitian Dilation -/

/-- Hermitian block dilation `[[0, M], [Mᴴ, 0]]` of a rectangular complex matrix `M`. -/
@[expose] def hermitianDilation {ιL ιR : Type*} (M : Matrix ιL ιR ℂ) :
    Matrix (ιL ⊕ ιR) (ιL ⊕ ιR) ℂ :=
  Matrix.fromBlocks 0 M Mᴴ 0

section Dilation

variable {ιL ιR : Type*}

theorem isHermitian_hermitianDilation (M : Matrix ιL ιR ℂ) :
    (hermitianDilation M).IsHermitian := by
  simp only [Matrix.IsHermitian, hermitianDilation, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_conjTranspose]

theorem hermitianDilation_zero :
    hermitianDilation (0 : Matrix ιL ιR ℂ) = 0 := by
  ext (i | i) (j | j) <;> simp [hermitianDilation]

theorem hermitianDilation_add (M N : Matrix ιL ιR ℂ) :
    hermitianDilation (M + N) = hermitianDilation M + hermitianDilation N := by
  ext (i | i) (j | j) <;> simp [hermitianDilation]

theorem hermitianDilation_sum {κ : Type*} (s : Finset κ) (M : κ → Matrix ιL ιR ℂ) :
    hermitianDilation (∑ i ∈ s, M i) = ∑ i ∈ s, hermitianDilation (M i) := by
  ext (i | i) (j | j) <;> simp [hermitianDilation, Matrix.sum_apply, Matrix.conjTranspose_sum]

theorem hermitianDilation_real_smul (c : ℝ) (M : Matrix ιL ιR ℂ) :
    hermitianDilation ((c : ℂ) • M) = c • hermitianDilation M := by
  ext (i | i) (j | j) <;> simp [hermitianDilation, Complex.real_smul]

/-- Hermitian block dilation preserves the `ℓ²`-operator norm: `‖fromBlocks 0 M Mᴴ 0‖ = ‖M‖`. -/
theorem l2OpNorm_hermitianDilation [Fintype ιL] [Fintype ιR] [DecidableEq ιL] [DecidableEq ιR]
    (M : Matrix ιL ιR ℂ) :
    ‖hermitianDilation M‖ = ‖M‖ := by
  have hmulVec (w : EuclideanSpace ℂ (ιL ⊕ ιR)) :
      ‖Matrix.toEuclideanLin (hermitianDilation M) w‖ ^ 2 =
        ‖Matrix.toEuclideanLin M (WithLp.toLp 2 fun j => w (Sum.inr j))‖ ^ 2 +
          ‖Matrix.toEuclideanLin Mᴴ (WithLp.toLp 2 fun i => w (Sum.inl i))‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ => congrArg (‖·‖ ^ 2) (by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, hermitianDilation,
        Fintype.sum_sum_type])
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun w => ?_
    change ‖Matrix.toEuclideanLin (hermitianDilation M) w‖ ≤ ‖M‖ * ‖w‖
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, hmulVec]
    have hw_sq : ‖w‖ ^ 2 = ‖WithLp.toLp 2 (fun i => w (Sum.inl i))‖ ^ 2 +
        ‖WithLp.toLp 2 (fun j => w (Sum.inr j))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type]
    have hMv : ‖Matrix.toEuclideanLin M (WithLp.toLp 2 fun j => w (Sum.inr j))‖ ≤
        ‖M‖ * ‖WithLp.toLp 2 (fun j => w (Sum.inr j))‖ :=
      Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 fun j => w (Sum.inr j))
    have hMu : ‖Matrix.toEuclideanLin Mᴴ (WithLp.toLp 2 fun i => w (Sum.inl i))‖ ≤
        ‖M‖ * ‖WithLp.toLp 2 (fun i => w (Sum.inl i))‖ :=
      Matrix.l2_opNorm_conjTranspose M ▸
        Matrix.l2_opNorm_mulVec Mᴴ (WithLp.toLp 2 fun i => w (Sum.inl i))
    rw [hw_sq]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hMv 2, pow_le_pow_left₀ (norm_nonneg _) hMu 2]
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    change ‖Matrix.toEuclideanLin M v‖ ≤ ‖hermitianDilation M‖ * ‖v‖
    let w : EuclideanSpace ℂ (ιL ⊕ ιR) := WithLp.toLp 2 (Sum.elim (fun _ => 0) fun j => v j)
    have hw_norm : ‖w‖ = ‖v‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
      simp [w]
    have hMv_le : ‖Matrix.toEuclideanLin M v‖ ≤
        ‖Matrix.toEuclideanLin (hermitianDilation M) w‖ := by
      have hwr : WithLp.toLp 2 (fun j => w (Sum.inr j)) = v := rfl
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hmulVec, hwr]
      linarith [sq_nonneg ‖Matrix.toEuclideanLin Mᴴ (WithLp.toLp 2 fun i => w (Sum.inl i))‖]
    exact hMv_le.trans (hw_norm ▸ Matrix.l2_opNorm_mulVec (hermitianDilation M) w)

end Dilation

/-! ### Schatten-`2^m` Type-2 Inequality and Scalar-Variance Expectation Bound -/

section TypeTwoInduction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma add_pow_eq_sum_words (A B : Matrix ι ι ℂ) (p : ℕ) :
    (A + B) ^ p = ∑ f : Fin p → Bool, (List.ofFn fun j : Fin p => if f j then B else A).prod := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum,
      ← (Fin.consEquiv (fun _ : Fin (p + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, add_comm]
    congr 1 <;> exact Finset.sum_congr rfl fun g _ => by simp [Fin.consEquiv_apply, List.ofFn_succ]

private lemma ofFn_ite_eq_replicate {α : Type*} (A B : α) :
    ∀ {p : ℕ} (j₀ : Fin p),
      List.ofFn (fun j : Fin p => if j = j₀ then B else A) =
        List.replicate j₀.val A ++ B :: List.replicate (p - 1 - j₀.val) A
  | 0, j₀ => j₀.elim0
  | p + 1, j₀ => by
    refine Fin.cases ?_ (fun j => ?_) j₀
    · simp [List.ofFn_succ, List.ofFn_const]
    · simp only [List.ofFn_succ, Fin.succ_inj, (Fin.succ_ne_zero j).symm, ↓reduceIte,
        ofFn_ite_eq_replicate A B j, Fin.val_succ, List.replicate_succ, List.cons_append]
      rw [show p + 1 - 1 - (j.val + 1) = p - 1 - j.val by omega]

private lemma trace_word_single_true (A B : Matrix ι ι ℂ) (p : ℕ) (f : Fin p → Bool)
    (j₀ : Fin p) (hf : ∀ j : Fin p, f j = true ↔ j = j₀) :
    (List.ofFn fun j : Fin p => if f j then B else A).prod.trace = (A ^ (p - 1) * B).trace := by
  simp_rw [hf, ofFn_ite_eq_replicate A B j₀]
  have hassoc : List.replicate j₀.val A ++ B :: List.replicate (p - 1 - j₀.val) A =
      (List.replicate j₀.val A ++ [B]) ++ List.replicate (p - 1 - j₀.val) A := by simp
  rw [hassoc, list_trace_append_comm, List.prod_append, List.prod_append, List.prod_replicate,
    List.prod_replicate, List.prod_singleton, ← Matrix.mul_assoc, ← pow_add,
    show p - 1 - j₀.val + j₀.val = p - 1 by omega]

private lemma card_boolFun_count_eq (p r : ℕ) :
    (Finset.univ.filter fun f : Fin p → Bool =>
      (Finset.univ.filter fun j : Fin p => f j = true).card = r).card = Nat.choose p r := by
  let e : (Fin p → Bool) ≃ Finset (Fin p) :=
    { toFun := fun f => Finset.univ.filter fun j => f j = true
      invFun := fun s j => decide (j ∈ s)
      left_inv := fun f => by ext j; simp
      right_inv := fun s => by ext j; simp }
  conv_rhs => rw [← Fintype.card_fin p, ← Finset.card_univ, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun f _ => e f)
    (fun f hf => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩)
    (fun _ _ _ _ h => e.injective h) (fun s hs =>
      ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change (e (e.symm s)).card = r
        rw [e.apply_symm_apply]
        exact (Finset.mem_powersetCard.mp hs).2⟩, e.apply_symm_apply s⟩)

private lemma word_trace_single_true_expect_zero {p : ℕ} {α : Type*} [Fintype α]
    (w : α → ℝ) (A : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ) (hmean : ∑ a : α, w a • B a = 0)
    (f : Fin p → Bool) (hf : (Finset.univ.filter fun j : Fin p => f j = true).card = 1) :
    ∑ a : α, w a * ((List.ofFn fun j : Fin p => if f j then B a else A).prod.trace).re = 0 := by
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hf
  have hiff : ∀ j : Fin p, f j = true ↔ j = j₀ := fun j => by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using
      Finset.ext_iff.mp hj₀ j
  simp_rw [fun a => congrArg Complex.re (trace_word_single_true A (B a) p f j₀ hiff)]
  have hlin : ∑ a : α, w a * (A ^ (p - 1) * B a).trace.re =
      (A ^ (p - 1) * ∑ a : α, w a • B a).trace.re := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
  rw [hlin, hmean, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

private lemma word_trace_expect_le {m r : ℕ} {α : Type*} [Fintype α]
    (w : α → ℝ) (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : α, w a = 1)
    (A : Matrix ι ι ℂ) (B : α → Matrix ι ι ℂ) (M : ℝ)
    (hB_bound : ∀ a, schattenNorm (2 ^ m) (B a) ≤ M)
    (f : Fin (2 ^ m) → Bool)
    (hf : (Finset.univ.filter fun j : Fin (2 ^ m) => f j = true).card = r) :
    ∑ a : α, w a * ((List.ofFn fun j : Fin (2 ^ m) => if f j then B a else A).prod.trace).re ≤
      schattenNorm (2 ^ m) A ^ (2 ^ m - r) * M ^ r := by
  have hc2 : (Finset.univ.filter fun j : Fin (2 ^ m) => f j ≠ true).card = 2 ^ m - r := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 ^ m)))) (p := fun j => f j = true)
    simp only [← ne_eq, Finset.card_univ, Fintype.card_fin, hf] at hadd
    omega
  have ha_le (a : α) :
      ((List.ofFn fun j : Fin (2 ^ m) => if f j then B a else A).prod.trace).re ≤
        schattenNorm (2 ^ m) A ^ (2 ^ m - r) * M ^ r := by
    refine (Complex.re_le_norm _).trans ((schatten_trace_holder m _).trans ?_)
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin (2 ^ m) => f j = true),
      Finset.prod_congr rfl (g := fun _ => schattenNorm (2 ^ m) (B a)) fun j hj => by
        simp [(Finset.mem_filter.mp hj).2],
      Finset.prod_const, hf,
      Finset.prod_congr rfl (g := fun _ => schattenNorm (2 ^ m) A) fun j hj => by
        simp [(Finset.mem_filter.mp hj).2],
      Finset.prod_const, hc2, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (schattenNorm_nonneg _ _) (hB_bound a) r)
      (pow_nonneg (schattenNorm_nonneg _ _) _)
  exact (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ha_le a) (hw_nn a)).trans_eq
    (by rw [← Finset.sum_mul, hw_sum, one_mul])

private lemma schatten_sq_expect_step {m : ℕ} (hm : 1 ≤ m) {α : Type*} [Fintype α]
    (w : α → ℝ) (hw_nn : ∀ a, 0 ≤ w a) (hw_sum : ∑ a : α, w a = 1)
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (B : α → Matrix ι ι ℂ) (hB : ∀ a, (B a).IsHermitian)
    (hmean : ∑ a : α, w a • B a = 0)
    (M : ℝ) (hB_bound : ∀ a, schattenNorm (2 ^ m) (B a) ≤ M) :
    ∑ a : α, w a * schattenNorm (2 ^ m) (A + B a) ^ 2 ≤
      schattenNorm (2 ^ m) A ^ 2 + 2 * ((2 ^ m : ℝ) - 1) * M ^ 2 := by
  set p : ℕ := 2 ^ m
  set t : ℕ := 2 ^ (m - 1)
  have ht_pos : 1 ≤ t := Nat.one_le_pow _ _ two_pos
  have hp_eq : p = 2 * t := (mul_pow_sub_one (by omega : m ≠ 0) 2).symm
  have hp_real : (2 ^ m : ℝ) = 2 * (t : ℝ) := by exact_mod_cast hp_eq
  have hpow_step : ∑ a : α, w a * schattenNorm (2 ^ m : ℝ) (A + B a) ^ p ≤
      (schattenNorm (2 ^ m : ℝ) A ^ 2 + 2 * ((2 ^ m : ℝ) - 1) * M ^ 2) ^ t := by
    have hterm (a : α) : schattenNorm (2 ^ m : ℝ) (A + B a) ^ p =
        ∑ f : Fin p → Bool,
          ((List.ofFn fun j : Fin p => if f j then B a else A).prod.trace).re := by
      rw [hp_eq, hp_real, schattenNorm_pow_two_mul ht_pos, schattenPow,
        show ((A + B a)ᴴ * (A + B a)) ^ t = (A + B a) ^ (2 * t) by
          rw [(hA.add (hB a)).eq, ← sq, ← pow_mul],
        ← hp_eq, add_pow_eq_sum_words, Matrix.trace_sum, Complex.re_sum]
    simp_rw [hterm, Finset.mul_sum]
    rw [Finset.sum_comm]
    let cnt : (Fin p → Bool) → ℕ := fun f => (Finset.univ.filter fun j => f j = true).card
    rw [← Finset.sum_fiberwise_of_maps_to (g := cnt) (t := Finset.range (p + 1)) fun f _ =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans
        (by rw [Finset.card_univ, Fintype.card_fin])))]
    have hfiber : ∀ r ∈ Finset.range (p + 1),
        ∑ f ∈ Finset.univ.filter (fun f : Fin p → Bool => cnt f = r),
          ∑ a : α, w a * ((List.ofFn fun j : Fin p => if f j then B a else A).prod.trace).re ≤
        if r = 1 then 0 else
          (Nat.choose p r : ℝ) * schattenNorm (2 ^ m : ℝ) A ^ (p - r) * M ^ r := by
      intro r _
      by_cases hr1 : r = 1
      · subst hr1
        simp only [↓reduceIte]
        rw [Finset.sum_eq_zero fun f hf =>
          word_trace_single_true_expect_zero w A B hmean f (Finset.mem_filter.mp hf).2]
      · simp only [hr1, ↓reduceIte]
        refine (Finset.sum_le_sum fun f hf => word_trace_expect_le w hw_nn hw_sum A B M hB_bound f
          (Finset.mem_filter.mp hf).2).trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul, card_boolFun_count_eq p r, mul_assoc]
    have homit : (∑ r ∈ Finset.range (p + 1),
        if r = 1 then (0 : ℝ) else
          (Nat.choose p r : ℝ) * schattenNorm (2 ^ m : ℝ) A ^ (p - r) * M ^ r) =
        (schattenNorm (2 ^ m : ℝ) A + M) ^ p -
          (p : ℝ) * schattenNorm (2 ^ m : ℝ) A ^ (p - 1) * M := by
      rw [add_comm (schattenNorm (2 ^ m : ℝ) A), add_pow, eq_sub_iff_add_eq, eq_comm,
        ← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
      · simp [Nat.choose_one_right]
        ring
      · intro r _ hr1
        simp [hr1]
        ring
      · intro h
        exact absurd (Finset.mem_range.mpr (by omega)) h
    refine (Finset.sum_le_sum hfiber).trans (homit.le.trans ?_)
    have hsm := scalar_binomial_smoothness ht_pos (schattenNorm (2 ^ m : ℝ) A) M
    have hp_nat : (p : ℝ) = (2 ^ m : ℝ) := by simp [p]
    rw [hp_nat]
    rwa [← hp_eq, ← hp_real] at hsm
  have hjensen : (∑ a : α, w a * schattenNorm (2 ^ m) (A + B a) ^ 2) ^ t ≤
      ∑ a : α, w a * schattenNorm (2 ^ m) (A + B a) ^ p := by
    simpa only [smul_eq_mul, ← pow_mul, ← hp_eq] using
      (convexOn_pow (𝕜 := ℝ) t).map_sum_le (t := Finset.univ) (w := w)
        (p := fun a => schattenNorm (2 ^ m) (A + B a) ^ 2)
        (fun a _ => hw_nn a) hw_sum (fun a _ => Set.mem_Ici.mpr (sq_nonneg _))
  have hrhs_nn : 0 ≤ schattenNorm (2 ^ m) A ^ 2 + 2 * ((2 ^ m : ℝ) - 1) * M ^ 2 := by
    cast_nlinarith [Nat.one_le_pow m 2 two_pos, sq_nonneg (schattenNorm (2 ^ m) A), sq_nonneg M]
  exact le_of_pow_le_pow_left₀ (by omega : t ≠ 0) hrhs_nn (hjensen.trans hpow_step)

/-- **Schatten-`2^m` Type-2 Second-Moment Inequality:**
for `1 ≤ m` and mutually independent finite-support centered Hermitian random matrices `H i`
bounded in Schatten-`2^m` norm by `M i`,
`𝔼[schattenNorm (2 ^ m) (∑ i, H i) ^ 2] ≤ 2 * (2 ^ m - 1) * ∑ i, M i ^ 2`. -/
theorem expect_schattenNorm_sq_sum_le {m : ℕ} (hm : 1 ≤ m) :
    ∀ (k : ℕ) {α : Fin k → Type*} [∀ i, Fintype (α i)]
      (w : ∀ i : Fin k, α i → ℝ) (_ : ∀ i a, 0 ≤ w i a) (_ : ∀ i, ∑ a : α i, w i a = 1)
      (H : ∀ i : Fin k, α i → Matrix ι ι ℂ) (_ : ∀ i a, (H i a).IsHermitian)
      (_ : ∀ i, ∑ a : α i, w i a • H i a = 0)
      (M : Fin k → ℝ) (_ : ∀ i a, schattenNorm (2 ^ m) (H i a) ≤ M i),
      ∑ ω : ∀ i : Fin k, α i, (∏ i : Fin k, w i (ω i)) *
          schattenNorm (2 ^ m) (∑ i : Fin k, H i (ω i)) ^ 2 ≤
        2 * ((2 ^ m : ℝ) - 1) * ∑ i : Fin k, M i ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro α _ w _ _ H _ _ M _
    have h0 : schattenNorm (2 ^ m : ℝ) (0 : Matrix ι ι ℂ) = 0 :=
      (schattenNorm_eq_zero_iff (by positivity) (0 : Matrix ι ι ℂ)).mpr rfl
    simp [h0]
  | succ k ih =>
    intro α _ w hw_nn hw_sum H hH hmean M hbound
    rw [← (Fin.snocEquiv α).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    have hsplit (τ : ∀ i : Fin k, α i.castSucc) (a : α (Fin.last k)) :
        (∏ i : Fin (k + 1), w i (Fin.snocEquiv α (a, τ) i)) *
          schattenNorm (2 ^ m) (∑ i : Fin (k + 1), H i (Fin.snocEquiv α (a, τ) i)) ^ 2 =
        (∏ i : Fin k, w i.castSucc (τ i)) *
          (w (Fin.last k) a *
            schattenNorm (2 ^ m) ((∑ i : Fin k, H i.castSucc (τ i)) + H (Fin.last k) a) ^ 2) := by
      rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
      simp [Fin.snocEquiv_apply, mul_assoc]
    simp_rw [hsplit, ← Finset.mul_sum]
    have hA_herm (τ : ∀ i : Fin k, α i.castSucc) :
        (∑ i : Fin k, H i.castSucc (τ i)).IsHermitian :=
      isSelfAdjoint_sum Finset.univ fun i _ => hH i.castSucc (τ i)
    have hstep_le := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left
        (schatten_sq_expect_step hm (w (Fin.last k)) (hw_nn (Fin.last k)) (hw_sum (Fin.last k))
          (∑ i : Fin k, H i.castSucc (τ i)) (hA_herm τ)
          (H (Fin.last k)) (hH (Fin.last k)) (hmean (Fin.last k))
          (M (Fin.last k)) (hbound (Fin.last k)))
        (Finset.prod_nonneg (s := Finset.univ) fun i _ => hw_nn i.castSucc (τ i))
    have hprod_sum_one : ∑ τ : ∀ i : Fin k, α i.castSucc, ∏ i : Fin k, w i.castSucc (τ i) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun i _ => hw_sum i.castSucc
    have hih := ih (fun i => w i.castSucc) (fun i => hw_nn i.castSucc) (fun i => hw_sum i.castSucc)
      (fun i => H i.castSucc) (fun i => hH i.castSucc) (fun i => hmean i.castSucc)
      (fun i => M i.castSucc) (fun i => hbound i.castSucc)
    refine hstep_le.trans ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hprod_sum_one, one_mul]
    rw [Fin.sum_univ_castSucc]
    linarith

end TypeTwoInduction

/-- Parameter optimization for `d ≥ 2`: choosing `m = 1` for `2 ≤ d < 8` and
`m = ⌈log₂(ln d)⌉` for `d ≥ 8` yields `√(2 * (2^m - 1)) * d^(1/2^m) ≤ √2 * e * √(ln d)`. -/
private lemma exists_pow_two_type_two_factor {d : ℕ} (hd : 2 ≤ d) :
    ∃ m : ℕ, 1 ≤ m ∧
      Real.sqrt (2 * ((2 ^ m : ℝ) - 1)) * (d : ℝ) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) ≤
        Real.sqrt 2 * Real.exp 1 * Real.sqrt (Real.log (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  by_cases hd8 : d < 8
  · refine ⟨1, le_rfl, ?_⟩
    have hde : (d : ℝ) ≤ Real.exp 1 ^ 2 * Real.log (d : ℝ) := by
      by_cases hd4 : d < 4
      · cast_nlinarith [Real.exp_one_gt_d9, Real.log_two_gt_d9,
          Real.log_le_log two_pos (by exact_mod_cast hd : (2 : ℝ) ≤ d)]
      · have hle : 2 * Real.log 2 ≤ Real.log (d : ℝ) := by
          rw [← Nat.cast_ofNat (n := 2), ← Real.log_pow]
          exact Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ d))
        cast_nlinarith [Real.exp_one_gt_d9, Real.log_two_gt_d9, hle]
    rw [show (2 * ((2 ^ 1 : ℝ) - 1)) = 2 by norm_num,
      show ((1 : ℝ) / ((2 ^ 1 : ℕ) : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, mul_assoc,
      ← Real.sqrt_sq (Real.exp_pos 1).le, ← Real.sqrt_mul (sq_nonneg _)]
    gcongr
  · have hlog2 : (2 : ℝ) < Real.log (d : ℝ) := by
      have he2 : Real.exp 2 < (d : ℝ) := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
        cast_nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) he2
    have hlog_pos : 0 < Real.log (d : ℝ) := by linarith
    let m : ℕ := Nat.ceil (Real.logb 2 (Real.log (d : ℝ)))
    have hm_ge1 : 1 ≤ m := by
      have h1 : (1 : ℝ) < Real.logb 2 (Real.log (d : ℝ)) := by
        rwa [Real.lt_logb_iff_rpow_lt one_lt_two hlog_pos, Real.rpow_one]
      have : 1 < m := by exact_mod_cast h1.trans_le (Nat.le_ceil _)
      omega
    refine ⟨m, hm_ge1, ?_⟩
    set p : ℝ := ((2 ^ m : ℕ) : ℝ)
    have hp_val : p = (2 : ℝ) ^ m := by simp [p]
    have hp_ge : Real.log (d : ℝ) ≤ p := by
      rw [hp_val, ← Real.rpow_natCast]
      exact (Real.logb_le_iff_le_rpow one_lt_two hlog_pos).mp (Nat.le_ceil _)
    have hp_lt : p < 2 * Real.log (d : ℝ) := by
      have hlt : ((m - 1 : ℕ) : ℝ) < Real.logb 2 (Real.log (d : ℝ)) :=
        lt_of_not_ge fun h => (by omega : ¬ m ≤ m - 1) (Nat.ceil_le.mpr h)
      have hrpow : (2 : ℝ) ^ (m - 1) < Real.log (d : ℝ) := by
        simpa only [Real.rpow_natCast] using
          (Real.lt_logb_iff_rpow_lt one_lt_two hlog_pos).mp hlt
      rw [hp_val, ← Nat.sub_add_cancel hm_ge1, pow_succ']
      linarith
    set x : ℝ := p / Real.log (d : ℝ)
    have hx_ge1 : 1 ≤ x := (one_le_div hlog_pos).mpr hp_ge
    have hx_le2 : x ≤ 2 := (div_le_iff₀ hlog_pos).mpr hp_lt.le
    have hx_pos : 0 < x := by linarith
    have hexp_bound : Real.exp (1 / x) * Real.sqrt x ≤ Real.exp 1 := by
      rw [show Real.exp (1 / x) * Real.sqrt x = Real.exp (1 / x + (1 / 2) * Real.log x) by
        rw [Real.exp_add, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx_pos, mul_comm (1 / 2)]]
      gcongr
      have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx_pos)
      rw [Real.log_sqrt hx_pos.le] at h1
      have halg : 1 / x + (Real.sqrt x - 1) ≤ 1 := by
        rw [div_add' _ _ _ hx_pos.ne', div_le_iff₀ hx_pos]
        have hsq_ge1 : 1 ≤ Real.sqrt x := Real.sqrt_one ▸ Real.sqrt_le_sqrt hx_ge1
        nlinarith [Real.mul_self_sqrt hx_pos.le,
          mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ Real.sqrt x - 1 by linarith)
            (show x - Real.sqrt x - 1 ≤ 0 by linarith)]
      linarith
    have hd_rpow : (d : ℝ) ^ ((1 : ℝ) / p) = Real.exp (1 / x) := by
      rw [Real.rpow_def_of_pos hd_pos]
      congr 1
      dsimp only [x]
      field_simp [hlog_pos.ne', (show p ≠ 0 by linarith)]
    have hsqrt_le : Real.sqrt (2 * ((2 ^ m : ℝ) - 1)) ≤
        Real.sqrt 2 * Real.sqrt x * Real.sqrt (Real.log (d : ℝ)) := by
      calc Real.sqrt (2 * ((2 ^ m : ℝ) - 1))
          ≤ Real.sqrt (2 * p) := Real.sqrt_le_sqrt (by linarith [hp_val])
        _ = Real.sqrt ((2 * x) * Real.log (d : ℝ)) := by
            congr 1
            dsimp only [x]
            field_simp [hlog_pos.ne']
        _ = Real.sqrt 2 * Real.sqrt x * Real.sqrt (Real.log (d : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul two_pos.le]
    calc Real.sqrt (2 * ((2 ^ m : ℝ) - 1)) * (d : ℝ) ^ ((1 : ℝ) / p)
        ≤ (Real.sqrt 2 * Real.sqrt x * Real.sqrt (Real.log (d : ℝ))) * Real.exp (1 / x) := by
          rw [← hd_rpow]
          gcongr
      _ = Real.sqrt 2 * (Real.exp (1 / x) * Real.sqrt x) * Real.sqrt (Real.log (d : ℝ)) := by ring
      _ ≤ Real.sqrt 2 * Real.exp 1 * Real.sqrt (Real.log (d : ℝ)) := by gcongr

/-- **Schatten-`2^m` Type-2 Scalar-Variance Bound for Complex Rectangular Matrix Sums:**
Let `X_1, ..., X_k ∈ ℂ^{N_L × N_R}`, and let `ζ_1, ..., ζ_k` be mutually
independent finite-support complex random variables with `𝔼[ζ_i] = 0` and `‖ζ_i‖ ≤ 1`. Then
`𝔼[‖∑ i, ζ_i • X_i‖] ≤ √2 * e * √(ln (N_L + N_R)) * (∑ i, ‖X_i‖^2)^(1/2)`.
This is an elementary Schatten-`2^m` smoothness / type-2 bound with the scalar proxy
`√(∑ i, ‖X_i‖^2)` (distinct from the matrix-variance Rectangular Matrix Khintchine proxy
`max(‖∑ X_i X_iᴴ‖, ‖∑ X_iᴴ X_i‖)^(1/2)`). -/
theorem expect_l2OpNorm_sum_le_schatten_type_two
    {ιL ιR : Type*} [Fintype ιL] [Fintype ιR] [DecidableEq ιR]
    {k : ℕ} {α : Fin k → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i : Fin k, α i → ℝ) (hw_nn : ∀ i a, 0 ≤ w i a) (hw_sum : ∀ i, ∑ a : α i, w i a = 1)
    (ζ : ∀ i : Fin k, α i → ℂ)
    (hmean : ∀ i, ∑ a : α i, (w i a : ℂ) * ζ i a = 0)
    (hbound : ∀ i a, ‖ζ i a‖ ≤ 1)
    (X : Fin k → Matrix ιL ιR ℂ) :
    ∑ ω : ∀ i : Fin k, α i,
        (∏ i : Fin k, w i (ω i)) * ‖∑ i : Fin k, ζ i (ω i) • X i‖ ≤
      Real.sqrt 2 * Real.exp 1 *
        Real.sqrt (Real.log ((Fintype.card ιL + Fintype.card ιR : ℕ) : ℝ)) *
        Real.sqrt (∑ i : Fin k, ‖X i‖ ^ 2) := by
  classical
  let d : ℕ := Fintype.card ιL + Fintype.card ιR
  by_cases hd2 : d < 2
  · have hzero : ∀ M : Matrix ιL ιR ℂ, ‖M‖ = 0 := fun M => by
      rcases Nat.eq_zero_or_pos (Fintype.card ιL) with hL | hL
      · have := Fintype.card_eq_zero_iff.mp hL
        rw [Subsingleton.elim M 0, norm_zero]
      · have := Fintype.card_eq_zero_iff.mp (by omega : Fintype.card ιR = 0)
        rw [Subsingleton.elim M 0, norm_zero]
    simp only [hzero, mul_zero, Finset.sum_const_zero]
    positivity
  have hd_card : Fintype.card (ιL ⊕ ιR) = d := Fintype.card_sum
  obtain ⟨m, hm1, hfac⟩ := exists_pow_two_type_two_factor (by omega : 2 ≤ d)
  let H : ∀ i : Fin k, α i → Matrix (ιL ⊕ ιR) (ιL ⊕ ιR) ℂ :=
    fun i a => hermitianDilation (ζ i a • X i)
  have hH_mean : ∀ i, ∑ a : α i, w i a • H i a = 0 := fun i => by
    have h1 : ∀ a : α i, w i a • H i a = hermitianDilation (((w i a : ℂ) * ζ i a) • X i) :=
      fun a => by simp only [H, ← hermitianDilation_real_smul, smul_smul]
    simp_rw [h1, ← hermitianDilation_sum, ← Finset.sum_smul, hmean i, zero_smul,
      hermitianDilation_zero]
  let M : Fin k → ℝ := fun i => (d : ℝ) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) * ‖X i‖
  have hH_bound : ∀ i a, schattenNorm (2 ^ m : ℝ) (H i a) ≤ M i := fun i a => by
    have h1 : schattenNorm (2 ^ m : ℝ) (H i a) ≤
        (d : ℝ) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) * ‖H i a‖ := by
      simpa only [hd_card, Nat.cast_pow, Nat.cast_ofNat] using
        schattenNorm_le (p := (2 ^ m : ℝ)) (by positivity) (H i a)
    have h2 : ‖H i a‖ ≤ ‖X i‖ := by
      rw [l2OpNorm_hermitianDilation, norm_smul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hbound i a) (norm_nonneg _)
    refine h1.trans ?_
    dsimp only [M]
    gcongr
  have hsum_sq := expect_schattenNorm_sq_sum_le hm1 k w hw_nn hw_sum H
    (fun _ _ => isHermitian_hermitianDilation _) hH_mean M hH_bound
  have hprod_nn (ω : ∀ i : Fin k, α i) : 0 ≤ ∏ i : Fin k, w i (ω i) :=
    Finset.prod_nonneg fun i _ => hw_nn i (ω i)
  have hprod_sum : ∑ ω : ∀ i : Fin k, α i, ∏ i : Fin k, w i (ω i) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => hw_sum i
  have hE_le : ∑ ω : ∀ i : Fin k, α i,
        (∏ i : Fin k, w i (ω i)) * ‖∑ i : Fin k, ζ i (ω i) • X i‖ ≤
      Real.sqrt (∑ ω : ∀ i : Fin k, α i,
        (∏ i : Fin k, w i (ω i)) * schattenNorm (2 ^ m) (∑ i : Fin k, H i (ω i)) ^ 2) := by
    have h1 : ∑ ω : ∀ i : Fin k, α i,
          (∏ i : Fin k, w i (ω i)) * ‖∑ i : Fin k, ζ i (ω i) • X i‖ ≤
        ∑ ω : ∀ i : Fin k, α i,
          (∏ i : Fin k, w i (ω i)) * schattenNorm (2 ^ m) (∑ i : Fin k, H i (ω i)) := by
      gcongr with ω
      · exact hprod_nn ω
      · rw [← l2OpNorm_hermitianDilation, hermitianDilation_sum]
        exact l2OpNorm_le_schattenNorm (by positivity) _
    refine h1.trans (Real.le_sqrt_of_sq_le ?_)
    simpa only [smul_eq_mul] using (convexOn_pow (𝕜 := ℝ) 2).map_sum_le (t := Finset.univ)
      (w := fun ω : ∀ i : Fin k, α i => ∏ i : Fin k, w i (ω i))
      (p := fun ω => schattenNorm (2 ^ m) (∑ i : Fin k, H i (ω i)))
      (fun ω _ => hprod_nn ω) hprod_sum (fun ω _ => Set.mem_Ici.mpr (schattenNorm_nonneg _ _))
  have hM_sum : 2 * ((2 ^ m : ℝ) - 1) * (∑ i : Fin k, M i ^ 2) =
      (Real.sqrt (2 * ((2 ^ m : ℝ) - 1)) * (d : ℝ) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ))) ^ 2 *
        (∑ i : Fin k, ‖X i‖ ^ 2) := by
    have h2m1 : (0 : ℝ) ≤ 2 * ((2 ^ m : ℝ) - 1) := by
      cast_linarith [Nat.one_le_pow m 2 two_pos]
    simp only [M, mul_pow, ← Finset.mul_sum, Real.sq_sqrt h2m1]
    ring
  calc ∑ ω : ∀ i : Fin k, α i, (∏ i : Fin k, w i (ω i)) * ‖∑ i : Fin k, ζ i (ω i) • X i‖
      ≤ Real.sqrt (∑ ω : ∀ i : Fin k, α i,
          (∏ i : Fin k, w i (ω i)) * schattenNorm (2 ^ m) (∑ i : Fin k, H i (ω i)) ^ 2) := hE_le
    _ ≤ Real.sqrt (2 * ((2 ^ m : ℝ) - 1) * ∑ i : Fin k, M i ^ 2) := by gcongr
    _ = Real.sqrt (2 * ((2 ^ m : ℝ) - 1)) * (d : ℝ) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) *
          Real.sqrt (∑ i : Fin k, ‖X i‖ ^ 2) := by
        rw [hM_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    _ ≤ Real.sqrt 2 * Real.exp 1 * Real.sqrt (Real.log (d : ℝ)) *
          Real.sqrt (∑ i : Fin k, ‖X i‖ ^ 2) := by gcongr

/-! ### Boundary and non-vacuity witnesses -/

/-- Boundary witness: odd-order `schattenNorm` vanishes on `0`. -/
private example : schattenNorm 1 (0 : Matrix (Fin 4) (Fin 4) ℂ) = 0 ∧
    schattenNorm 3 (0 : Matrix (Fin 4) (Fin 4) ℂ) = 0 :=
  ⟨(schattenNorm_eq_zero_iff one_pos 0).mpr rfl,
    (schattenNorm_eq_zero_iff (by norm_num) 0).mpr rfl⟩

/-- Boundary witness: `schatten_trace_holder` at `m = 0` (`2 ^ 0 = 1`). -/
private example (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖(List.ofFn (fun _ : Fin (2 ^ 0) => A)).prod.trace‖ ≤
      ∏ _ : Fin (2 ^ 0), schattenNorm (2 ^ 0 : ℝ) A :=
  schatten_trace_holder 0 (fun _ => A)

/-- Boundary witness: `scalar_binomial_smoothness` holds for negative `a, b`. -/
private example :
    ((-1 : ℝ) + (-2)) ^ (2 * 2) - 2 * (2 : ℝ) * (-1) ^ (2 * 2 - 1) * (-2) ≤
      ((-1 : ℝ) ^ 2 + 2 * (2 * (2 : ℝ) - 1) * (-2) ^ 2) ^ 2 :=
  scalar_binomial_smoothness (t := 2) (by omega) (-1) (-2)

/-- Boundary witness: `expect_l2OpNorm_sum_le_schatten_type_two` at `d = 2` (`Fin 1`, `Fin 1`). -/
private example :
    ∑ ω : ∀ _ : Fin 1, Bool,
        (∏ _ : Fin 1, (1 / 2 : ℝ)) *
          ‖∑ i : Fin 1, (if ω i then (1 : ℂ) else -1) • (1 : Matrix (Fin 1) (Fin 1) ℂ)‖ ≤
      Real.sqrt 2 * Real.exp 1 *
        Real.sqrt (Real.log ((Fintype.card (Fin 1) + Fintype.card (Fin 1) : ℕ) : ℝ)) *
        Real.sqrt (∑ _ : Fin 1, ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ ^ 2) :=
  expect_l2OpNorm_sum_le_schatten_type_two (ιL := Fin 1) (ιR := Fin 1) (k := 1)
    (α := fun _ => Bool) (fun _ _ => (1 / 2 : ℝ))
    (fun _ _ => by norm_num) (fun _ => by norm_num) (fun _ b => if b then (1 : ℂ) else -1)
    (fun _ => by norm_num) (fun _ b => by cases b <;> simp) (fun _ => 1)

end Cslib.Probability.MatrixConcentration
