/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive-Definite Matrix Calculus and Cone Openness

Unified real positive-definite and positive-semidefinite matrix calculus over arbitrary finite
index types `ι`:

* PSD/PD structural helpers: entrywise Cauchy–Schwarz (`Matrix.PosSemidef.sq_le_diag_mul_diag`)
  and convexity of the PD cone (`Matrix.PosDef.convex_combo`).
* PD-cone spectral lower bound (`Matrix.PosDef.exists_sub_smul_one_posSemidef`) and directional
  openness (`Matrix.PosDef.eventually_posDef_add_smul`).
* Jacobi's determinant and log-determinant derivative formulas via the Leibniz expansion
  (`Cslib.ForMathlib.Matrix.hasDerivAt_det_one_add_smul`, `Matrix.hasDerivAt_det_add_smul`,
  `Matrix.hasDerivAt_log_det_add_smul`, `Matrix.hasDerivAt_log_det_of_entries`).
* Eigenvalue `log det` trace inequalities and strict concavity
  (`Cslib.ForMathlib.Matrix.PosDef.log_det_le_trace_sub_card`,
  `Cslib.ForMathlib.Matrix.PosDef.log_det_eq_trace_sub_card_iff`,
  `Matrix.PosDef.log_det_sub_log_det_le_trace`,
  `Matrix.PosDef.log_det_sub_log_det_eq_trace_iff`, `Matrix.PosDef.log_det_le_of_le`,
  `Matrix.PosDef.log_det_concave`, `Matrix.PosDef.log_det_strictConcave`).
-/

open Finset Filter Topology
open scoped BigOperators MatrixOrder

public section

namespace Matrix

section BasicHelpers

variable {ι : Type*}

/-- Off-diagonal entry bound for a real positive semidefinite matrix: `(M i j)² ≤ M i i * M j j`. -/
theorem PosSemidef.sq_le_diag_mul_diag {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (i j : ι) : (M i j) ^ 2 ≤ M i i * M j j := by
  have h := hM.norm_apply_le_sqrt_mul_sqrt i j
  rw [Real.norm_eq_abs, RCLike.re_to_real, RCLike.re_to_real] at h
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (hM.diag_nonneg (i := i)),
    Real.sq_sqrt (hM.diag_nonneg (i := j))] at hsq
  exact hsq

/-- Positive definiteness of a convex combination of positive definite matrices. -/
theorem PosDef.convex_combo {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (s • A + t • B).PosDef := by
  rcases hs.eq_or_lt with rfl | hspos
  · have : t = 1 := by linarith
    simpa only [zero_smul, zero_add, this, one_smul] using hB
  · exact (hA.smul hspos).add_posSemidef (hB.posSemidef.smul ht)

/-- Every real positive definite matrix dominates a positive scalar multiple of the identity:
there exists `c > 0` such that `(A - c • 1).PosSemidef`. -/
theorem PosDef.exists_sub_smul_one_posSemidef [Finite ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ (A - c • (1 : Matrix ι ι ℝ)).PosSemidef := by
  have := Fintype.ofFinite ι
  obtain ⟨c, hc, hlb⟩ := hA.exists_pos_mul_re_dotProduct_self_le
  refine ⟨c, hc, PosSemidef.of_dotProduct_mulVec_nonneg
    (hA.isHermitian.sub (isHermitian_one.smul (IsSelfAdjoint.all c))) fun v => ?_⟩
  have hv := hlb v
  simp only [RCLike.re_to_real, star_trivial] at hv ⊢
  rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  linarith

/-- Positive definiteness is open along every symmetric line `t ↦ M + t • H`. -/
theorem PosDef.eventually_posDef_add_smul [Finite ι] {M H : Matrix ι ι ℝ}
    (hM : M.PosDef) (hH : Hᵀ = H) :
    ∀ᶠ t : ℝ in 𝓝 0, (M + t • H).PosDef := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨c, hc, hlb⟩ := hM.exists_pos_mul_re_dotProduct_self_le
  have hH_herm : H.IsHermitian := by
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  let B : ℝ := 1 + ∑ i : ι, ∑ j : ι, |H i j|
  have hB : 0 < B := by positivity
  have hH_bound : ∀ v : ι → ℝ, |v ⬝ᵥ (H *ᵥ v)| ≤ B * (v ⬝ᵥ v) := fun v => by
    have hv_sq : ∀ i : ι, v i ^ 2 ≤ v ⬝ᵥ v := fun i => by
      simpa only [dotProduct, sq] using Finset.single_le_sum (f := fun k => v k * v k)
        (fun k _ => mul_self_nonneg (v k)) (Finset.mem_univ i)
    calc |v ⬝ᵥ (H *ᵥ v)|
        = |∑ i : ι, ∑ j : ι, H i j * (v i * v j)| := by
          congr 1
          simp only [dotProduct, mulVec, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i : ι, ∑ j : ι, |H i j * (v i * v j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : ι, ∑ j : ι, |H i j| * (v ⬝ᵥ v) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have h1 : |v i * v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
            rw [abs_mul]
            nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
          linarith [hv_sq i, hv_sq j]
      _ ≤ B * (v ⬝ᵥ v) := by
          have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ => mul_self_nonneg (v k)
          simp only [← Finset.sum_mul, B]
          nlinarith
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hc hB)] with t ht
  have htabs : |t| < c / B := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht
  have htB : |t| * B < c := (lt_div_iff₀ hB).mp htabs
  refine PosDef.of_dotProduct_mulVec_pos
    (hM.isHermitian.add (hH_herm.smul (IsSelfAdjoint.all t))) fun v hv => ?_
  have hvv : 0 < v ⬝ᵥ v := by
    simpa only [star_trivial, one_mulVec] using
      (PosDef.one (n := ι) (R := ℝ)).dotProduct_mulVec_pos hv
  have hMv : c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v) := by
    simpa only [RCLike.re_to_real, star_trivial] using hlb v
  have htH : -(|t| * (B * (v ⬝ᵥ v))) ≤ t * (v ⬝ᵥ (H *ᵥ v)) :=
    (abs_le.mp <| by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hH_bound v) (abs_nonneg t)).1
  simp only [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  linarith [mul_lt_mul_of_pos_right htB hvv]

end BasicHelpers

end Matrix

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

section JacobiCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Jacobi's determinant derivative at the identity: `d/dt|_{t=0} det (1 + t • M) = tr M`. -/
theorem hasDerivAt_det_one_add_smul (M : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => ((1 : Matrix ι ι ℝ) + t • M).det) M.trace 0 := by
  have hdet_eq : ∀ t : ℝ, ((1 : Matrix ι ι ℝ) + t • M).det =
      ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℝ) *
        ∏ i : ι, ((if σ i = i then (1 : ℝ) else 0) + t * M (σ i) i) := fun t => by
    simp only [det_apply, Units.smul_def, zsmul_eq_mul, _root_.Matrix.add_apply,
      _root_.Matrix.smul_apply, _root_.Matrix.one_apply, smul_eq_mul]
  simp_rw [hdet_eq]
  have hterm : ∀ σ : Equiv.Perm ι,
      HasDerivAt (fun t : ℝ => (Equiv.Perm.sign σ : ℝ) *
        ∏ i : ι, ((if σ i = i then (1 : ℝ) else 0) + t * M (σ i) i))
        (if σ = 1 then M.trace else 0) 0 := by
    intro σ
    have hfac : ∀ i ∈ (Finset.univ : Finset ι),
        HasDerivAt (fun t : ℝ => (if σ i = i then (1 : ℝ) else 0) + t * M (σ i) i)
          (M (σ i) i) 0 := fun i _ => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (M (σ i) i)).const_add
        (if σ i = i then (1 : ℝ) else 0)
    have hprod := (HasDerivAt.fun_finsetProd hfac).const_mul (Equiv.Perm.sign σ : ℝ)
    convert hprod using 1
    by_cases hσ : σ = 1
    · subst hσ
      simp only [ite_true, map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply,
        zero_mul, add_zero, smul_eq_mul, Finset.prod_const_one, _root_.Matrix.trace,
        _root_.Matrix.diag]
    · simp only [hσ, ite_false]
      obtain ⟨a, ha⟩ : ∃ a : ι, σ a ≠ a := by
        by_contra! hall
        exact hσ (Equiv.Perm.ext hall)
      have hzero : ∀ i ∈ (Finset.univ : Finset ι),
          (∏ j ∈ Finset.univ.erase i,
            ((if σ j = j then (1 : ℝ) else 0) + 0 * M (σ j) j)) = 0 := by
        intro i _
        have hj : ∃ j ∈ Finset.univ.erase i, σ j ≠ j := by
          by_cases hia : a = i
          · subst hia
            exact ⟨σ a, mem_erase.mpr ⟨ha, Finset.mem_univ _⟩, fun h => ha (σ.injective h)⟩
          · exact ⟨a, mem_erase.mpr ⟨hia, Finset.mem_univ _⟩, ha⟩
        obtain ⟨j, hj_mem, hj_ne⟩ := hj
        refine prod_eq_zero hj_mem ?_
        simp only [hj_ne, ite_false, zero_mul, add_zero]
      simp only [smul_eq_mul]
      rw [sum_congr rfl fun i hi => by rw [hzero i hi, zero_mul], sum_const_zero, mul_zero]
  have hsum := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm ι)))
    fun σ _ => hterm σ
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hsum

end JacobiCalculus

end Cslib.ForMathlib.Matrix

namespace Matrix

section JacobiCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Jacobi's determinant derivative at any invertible matrix `A`:
`d/dt|_{t=0} det (A + t • H) = det A * tr (A⁻¹ H)`. -/
theorem hasDerivAt_det_add_smul {A : Matrix ι ι ℝ} (hA : IsUnit A.det) (H : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => (A + t • H).det) (A.det * (A⁻¹ * H).trace) 0 := by
  have hEq : (fun t : ℝ => (A + t • H).det) =
      fun t : ℝ => A.det * ((1 : Matrix ι ι ℝ) + t • (A⁻¹ * H)).det := by
    ext t
    rw [← det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hA, Matrix.one_mul]
  rw [hEq]
  exact (Cslib.ForMathlib.Matrix.hasDerivAt_det_one_add_smul (A⁻¹ * H)).const_mul A.det

/-- 1D Jacobi formula for `log det` along any line `t ↦ A + t • H` at an invertible matrix `A`:
`d/dt|_{t=0} log det (A + t • H) = tr (A⁻¹ H)`. -/
theorem hasDerivAt_log_det_add_smul {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    (H : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (A + t • H).det) (A⁻¹ * H).trace 0 := by
  have h := (hasDerivAt_det_add_smul hA H).log
    (by simpa only [zero_smul, add_zero] using hA.ne_zero)
  simpa only [zero_smul, add_zero, mul_div_cancel_left₀ _ hA.ne_zero] using h

/-- General 1D Jacobi formula for any entrywise differentiable matrix curve `A : ℝ → Matrix ι ι ℝ`
with `A 0` invertible and `A'(0) = B`:
`d/dt|_{t=0} log det (A t) = tr ((A 0)⁻¹ B)`. -/
theorem hasDerivAt_log_det_of_entries {A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ}
    (hA0 : IsUnit (A 0).det)
    (hdiff : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) 0) :
    HasDerivAt (fun t => Real.log (A t).det) ((A 0)⁻¹ * B).trace 0 := by
  let raw (M H : Matrix ι ι ℝ) : ℝ :=
    ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∑ i : ι, (∏ j ∈ univ.erase i, M (σ j) j) * H (σ i) i
  have hraw : ∀ (F : ℝ → Matrix ι ι ℝ) (H : Matrix ι ι ℝ),
      (∀ i j, HasDerivAt (fun t => F t i j) (H i j) 0) →
      HasDerivAt (fun t => (F t).det) (raw (F 0) H) 0 := fun F H hF => by
    have heq : (fun t => (F t).det) = fun t =>
        ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, F t (σ i) i :=
      funext fun t => by simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    refine HasDerivAt.fun_sum fun σ _ => ?_
    have hprod := (HasDerivAt.fun_finsetProd (u := (univ : Finset ι))
      (f := fun i t => F t (σ i) i) (f' := fun i => H (σ i) i)
      fun i _ => hF (σ i) i).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
    convert hprod using 1
  have hlin_det := hasDerivAt_det_add_smul hA0 B
  have hlin_raw : HasDerivAt (fun t : ℝ => (A 0 + t • B).det) (raw (A 0) B) 0 := by
    have h := hraw (fun t : ℝ => A 0 + t • B) B fun i j => by
      have h1 := (hasDerivAt_const (0 : ℝ) (A 0 i j)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (B i j))
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, id_eq, zero_add, one_mul]
        using h1
    simpa only [zero_smul, add_zero] using h
  have hAdet := hraw A B hdiff
  rw [hlin_raw.unique hlin_det] at hAdet
  have hlog := hAdet.log hA0.ne_zero
  rwa [mul_div_cancel_left₀ _ hA0.ne_zero] at hlog

end JacobiCalculus

section LogDetInequalities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Helper whitening `S = C * B * C` with `C * C = A⁻¹` for `A, B ≻ 0`. -/
private theorem exists_whitened_posDef {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    ∃ C : Matrix ι ι ℝ, C.PosDef ∧ C * C = A⁻¹ ∧ (C * B * C).PosDef ∧
      (C * B * C).det = B.det / A.det ∧ (C * B * C).trace = (A⁻¹ * B).trace := by
  let C : Matrix ι ι ℝ := CFC.sqrt A⁻¹
  have hCpd : C.PosDef := IsStrictlyPositive.posDef hA.inv.isStrictlyPositive.sqrt
  have hCsq : C * C = A⁻¹ := CFC.sqrt_mul_sqrt_self A⁻¹ hA.inv.posSemidef.nonneg
  have hstar : star C = C := hCpd.isHermitian
  have hSpd : (C * B * C).PosDef := by
    have h := (IsUnit.posDef_star_right_conjugate_iff hCpd.isUnit).mpr hB
    simpa only [hstar] using h
  have hSdet : (C * B * C).det = B.det / A.det := by
    have hCdet : C.det * C.det = A.det⁻¹ := by
      rw [← det_mul, hCsq, det_nonsing_inv, Ring.inverse_eq_inv']
    rw [det_mul, det_mul, show C.det * B.det * C.det = B.det * (C.det * C.det) by ring, hCdet,
      div_eq_mul_inv]
  have hStr : (C * B * C).trace = (A⁻¹ * B).trace := by
    rw [Matrix.trace_mul_cycle C B C, hCsq]
  exact ⟨C, hCpd, hCsq, hSpd, hSdet, hStr⟩

end LogDetInequalities

end Matrix

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

section LogDetInequalities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fundamental eigenvalue `log det` inequality: `log (det A) ≤ tr A - |ι|` for `A ≻ 0`. -/
theorem PosDef.log_det_le_trace_sub_card {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    Real.log A.det ≤ A.trace - Fintype.card ι := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues, hA.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod fun i _ => (hA.eigenvalues_pos i).ne']
  have h := Finset.sum_le_sum fun i (_ : i ∈ univ) =>
    Real.log_le_sub_one_of_pos (hA.eigenvalues_pos i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at h
  exact h

/-- Equality in `log (det A) ≤ tr A - |ι|` holds if and only if `A = 1`. -/
theorem PosDef.log_det_eq_trace_sub_card_iff {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    Real.log A.det = A.trace - Fintype.card ι ↔ A = 1 := by
  constructor
  · intro heq
    rw [hA.isHermitian.det_eq_prod_eigenvalues, hA.isHermitian.trace_eq_sum_eigenvalues] at heq
    simp only [RCLike.ofReal_real_eq_id, id_eq] at heq
    rw [Real.log_prod fun i _ => (hA.eigenvalues_pos i).ne'] at heq
    have hdiff : ∑ i : ι, (hA.isHermitian.eigenvalues i - 1 -
        Real.log (hA.isHermitian.eigenvalues i)) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      linarith
    have heig : ∀ i, hA.isHermitian.eigenvalues i = 1 := fun i => by
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hA.eigenvalues_pos j))).mp hdiff i (mem_univ i)
      by_contra hne
      linarith [Real.log_lt_sub_one_of_pos (hA.eigenvalues_pos i) hne]
    rw [hA.isHermitian.spectral_theorem]
    have hd : diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) = (1 : Matrix ι ι ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp only [diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_real_eq_id,
          id_eq, heig, _root_.Matrix.one_apply_eq]
      · simp only [diagonal_apply_ne _ hij, _root_.Matrix.one_apply_ne hij]
    rw [hd, map_one]
  · rintro rfl
    simp only [_root_.Matrix.det_one, _root_.Matrix.trace_one, Real.log_one, sub_self]

end LogDetInequalities

end Cslib.ForMathlib.Matrix

namespace Matrix

open Cslib.ForMathlib.Matrix.PosDef (log_det_le_trace_sub_card log_det_eq_trace_sub_card_iff)

section LogDetInequalities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Relative `log det` inequality: `log (det B) - log (det A) ≤ tr (A⁻¹ B) - |ι|`
for `A, B ≻ 0`. -/
theorem PosDef.log_det_sub_log_det_le_trace {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log B.det - Real.log A.det ≤ (A⁻¹ * B).trace - Fintype.card ι := by
  obtain ⟨_, _, _, hSpd, hSdet, hStr⟩ := exists_whitened_posDef hA hB
  have h := log_det_le_trace_sub_card hSpd
  rwa [hSdet, hStr, Real.log_div hB.det_pos.ne' hA.det_pos.ne'] at h

/-- Equality in `log (det B) - log (det A) ≤ tr (A⁻¹ B) - |ι|` holds iff `A = B`. -/
theorem PosDef.log_det_sub_log_det_eq_trace_iff {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    Real.log B.det - Real.log A.det = (A⁻¹ * B).trace - Fintype.card ι ↔ A = B := by
  constructor
  · intro heq
    obtain ⟨C, hCpd, hCsq, hSpd, hSdet, hStr⟩ := exists_whitened_posDef hA hB
    have hS1 : C * B * C = 1 := (log_det_eq_trace_sub_card_iff hSpd).mp (by
      rw [hSdet, hStr, Real.log_div hB.det_pos.ne' hA.det_pos.ne']; exact heq)
    have hCinv : C * C⁻¹ = 1 := mul_nonsing_inv C hCpd.det_pos.ne'.isUnit
    have hAB : A⁻¹ * B = 1 := by
      calc A⁻¹ * B = C * (C * B * C) * C⁻¹ := by
            rw [← hCsq]; simp only [Matrix.mul_assoc, hCinv, Matrix.mul_one]
        _ = C * 1 * C⁻¹ := by rw [hS1]
        _ = 1 := by rw [Matrix.mul_one, hCinv]
    calc A = A * 1 := (Matrix.mul_one A).symm
      _ = A * (A⁻¹ * B) := by rw [hAB]
      _ = B := by rw [← Matrix.mul_assoc, mul_nonsing_inv A hA.det_pos.ne'.isUnit, Matrix.one_mul]
  · rintro rfl
    rw [nonsing_inv_mul _ hA.det_pos.ne'.isUnit, Matrix.trace_one, sub_self, sub_self]

/-- Loewner monotonicity of `log det` on real positive-definite matrices: if `A.PosDef` and
`A ≤ B`, then `Real.log A.det ≤ Real.log B.det`. -/
theorem PosDef.log_det_le_of_le {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hAB : A ≤ B) :
    Real.log A.det ≤ Real.log B.det := by
  have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hB : B.PosDef := by
    have hEq : B = A + (B - A) := (add_sub_cancel A B).symm
    rw [hEq]
    exact hA.add_posSemidef hBA
  have hrel := hB.log_det_sub_log_det_le_trace hA
  have htr_nonneg : 0 ≤ (B⁻¹ * (B - A)).trace := hB.inv.posSemidef.trace_mul_nonneg hBA
  have htr : (B⁻¹ * A).trace ≤ Fintype.card ι := by
    have h1 : (B⁻¹ * B).trace = Fintype.card ι := by
      rw [nonsing_inv_mul B hB.det_pos.ne'.isUnit, Matrix.trace_one]
    have h2 : (B⁻¹ * (B - A)).trace = (B⁻¹ * B).trace - (B⁻¹ * A).trace := by
      rw [Matrix.mul_sub, Matrix.trace_sub]
    linarith
  linarith

/-- Trace identity `s tr (M⁻¹ A) + t tr (M⁻¹ B) = |ι|` for `M = s • A + t • B ≻ 0`. -/
private theorem trace_inv_convex_combo {A B : Matrix ι ι ℝ} {s t : ℝ}
    (hM : (s • A + t • B).PosDef) :
    s * ((s • A + t • B)⁻¹ * A).trace + t * ((s • A + t • B)⁻¹ * B).trace = Fintype.card ι := by
  calc s * ((s • A + t • B)⁻¹ * A).trace + t * ((s • A + t • B)⁻¹ * B).trace
      = (s • ((s • A + t • B)⁻¹ * A) + t • ((s • A + t • B)⁻¹ * B)).trace := by
        simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    _ = ((s • A + t • B)⁻¹ * (s • A + t • B)).trace := by
        simp only [Matrix.mul_add, Matrix.mul_smul]
    _ = Fintype.card ι := by rw [nonsing_inv_mul _ hM.det_pos.ne'.isUnit, Matrix.trace_one]

/-- Concavity of `log det` on positive definite matrices. -/
theorem PosDef.log_det_concave {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s * Real.log A.det + t * Real.log B.det ≤ Real.log (s • A + t • B).det := by
  set M := s • A + t • B
  have hM : M.PosDef := hA.convex_combo hB hs ht hst
  have h1 := mul_le_mul_of_nonneg_left (hM.log_det_sub_log_det_le_trace hA) hs
  have h2 := mul_le_mul_of_nonneg_left (hM.log_det_sub_log_det_le_trace hB) ht
  have htr : s * (M⁻¹ * A).trace + t * (M⁻¹ * B).trace = Fintype.card ι :=
    trace_inv_convex_combo hM
  linear_combination h1 + h2 + htr + (Real.log M.det - Fintype.card ι) * hst

/-- Strict concavity of `log det` on positive definite matrices: for `s, t > 0` with `s + t = 1`,
if `s * log (det A) + t * log (det B) = log (det (s • A + t • B))`, then `A = B`. -/
theorem PosDef.log_det_strictConcave {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (heq : s * Real.log A.det + t * Real.log B.det = Real.log (s • A + t • B).det) :
    A = B := by
  set M := s • A + t • B
  have hM : M.PosDef := hA.convex_combo hB hs.le ht.le hst
  have h1 := hM.log_det_sub_log_det_le_trace hA
  have h2 := hM.log_det_sub_log_det_le_trace hB
  have htr : s * (M⁻¹ * A).trace + t * (M⁻¹ * B).trace = Fintype.card ι :=
    trace_inv_convex_combo hM
  have hcomb : s * ((M⁻¹ * A).trace - Fintype.card ι - (Real.log A.det - Real.log M.det)) +
      t * ((M⁻¹ * B).trace - Fintype.card ι - (Real.log B.det - Real.log M.det)) = 0 := by
    linear_combination htr - heq + (Real.log M.det - Fintype.card ι) * hst
  have h1eq : Real.log A.det - Real.log M.det = (M⁻¹ * A).trace - Fintype.card ι := by
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h1), mul_nonneg ht.le (sub_nonneg.mpr h2)]
  have h2eq : Real.log B.det - Real.log M.det = (M⁻¹ * B).trace - Fintype.card ι := by
    nlinarith [mul_nonneg hs.le (sub_nonneg.mpr h1), mul_nonneg ht.le (sub_nonneg.mpr h2)]
  exact ((hM.log_det_sub_log_det_eq_trace_iff hA).mp h1eq).symm.trans
    ((hM.log_det_sub_log_det_eq_trace_iff hB).mp h2eq)

end LogDetInequalities

end Matrix
