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
  simpa only [sq_abs, mul_pow, Real.sq_sqrt (hM.diag_nonneg (i := i)),
    Real.sq_sqrt (hM.diag_nonneg (i := j))] using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- Positive definiteness of a convex combination of positive definite matrices. -/
theorem PosDef.convex_combo {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (s • A + t • B).PosDef := by
  rcases hs.eq_or_lt with rfl | hspos
  · simpa only [zero_smul, zero_add, show t = 1 by linarith, one_smul] using hB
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
  simpa only [RCLike.re_to_real, star_trivial, sub_mulVec, smul_mulVec, one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] using hlb v

/-- Positive definiteness is open along every symmetric line `t ↦ M + t • H`. -/
theorem PosDef.eventually_posDef_add_smul [Finite ι] {M H : Matrix ι ι ℝ}
    (hM : M.PosDef) (hH : Hᵀ = H) :
    ∀ᶠ t : ℝ in 𝓝 0, (M + t • H).PosDef := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨c, hc, hMc⟩ := hM.exists_sub_smul_one_posSemidef
  have hH_herm : H.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  let B : ℝ := 1 + ∑ i : ι, |hH_herm.eigenvalues i|
  have hB : 0 < B := by positivity
  have hle_B (i : ι) : |hH_herm.eigenvalues i| ≤ B :=
    (Finset.single_le_sum (f := fun k => |hH_herm.eigenvalues k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (by linarith)
  have hH_lo : (B • (1 : Matrix ι ι ℝ) + H).PosSemidef := by
    simpa only [Matrix.le_iff, neg_smul, sub_neg_eq_add, add_comm] using
      hH_herm.smul_one_le_iff_le_eigenvalues.mpr fun i => (abs_le.mp (hle_B i)).1
  have hH_hi : (B • (1 : Matrix ι ι ℝ) - H).PosSemidef :=
    Matrix.le_iff.mp (hH_herm.le_smul_one_iff_eigenvalues_le.mpr fun i => (abs_le.mp (hle_B i)).2)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hc hB)] with t ht
  have htB : |t| * B < c := (lt_div_iff₀ hB).mp
    (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using ht)
  have htH : ((|t| * B) • (1 : Matrix ι ι ℝ) + t • H).PosSemidef := by
    rcases le_total 0 t with ht0 | ht0
    · simpa only [abs_of_nonneg ht0, smul_add, mul_smul] using hH_lo.smul ht0
    · convert hH_hi.smul (neg_nonneg.mpr ht0) using 1
      rw [abs_of_nonpos ht0, neg_mul, neg_smul, mul_smul, neg_smul, smul_sub]
      abel
  rw [show M + t • H = (c - |t| * B) • 1 + ((M - c • 1) + ((|t| * B) • 1 + t • H)) by
    rw [sub_smul]
    abel]
  exact (PosDef.one.smul (by linarith)).add_posSemidef (hMc.add htH)

end BasicHelpers

end Matrix

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

section JacobiCalculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise derivative of `det (F t)` at `0` via the Leibniz expansion. -/
private theorem hasDerivAt_det_of_entries {F : ℝ → Matrix ι ι ℝ} {H : Matrix ι ι ℝ}
    (hF : ∀ i j, HasDerivAt (fun t => F t i j) (H i j) 0) :
    HasDerivAt (fun t => (F t).det)
      (∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∑ i : ι, (∏ j ∈ univ.erase i, F 0 (σ j) j) * H (σ i) i) 0 := by
  have heq : (fun t => (F t).det) = fun t =>
      ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, F t (σ i) i :=
    funext fun t => by simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine HasDerivAt.fun_sum fun σ _ => ?_
  simpa only [smul_eq_mul] using
    (HasDerivAt.fun_finsetProd (u := (univ : Finset ι)) (fun i _ => hF (σ i) i)).const_mul
      ((Equiv.Perm.sign σ : ℤ) : ℝ)

/-- Jacobi's determinant derivative at the identity: `d/dt|_{t=0} det (1 + t • M) = tr M`. -/
theorem hasDerivAt_det_one_add_smul (M : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => ((1 : Matrix ι ι ℝ) + t • M).det) M.trace 0 := by
  have h := hasDerivAt_det_of_entries (F := fun t : ℝ => (1 : Matrix ι ι ℝ) + t • M) (H := M)
    fun i j => by
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, id_eq, zero_add, one_mul] using
        (hasDerivAt_const (0 : ℝ) ((1 : Matrix ι ι ℝ) i j)).fun_add
          ((hasDerivAt_id (0 : ℝ)).mul_const (M i j))
  convert h using 1
  symm
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι)]
  · simp only [zero_smul, add_zero, map_one, Units.val_one, Int.cast_one, one_mul,
      Equiv.Perm.one_apply, Matrix.one_apply_eq, Finset.prod_const_one, Matrix.trace, Matrix.diag]
  · intro σ _ hσ
    obtain ⟨a, ha⟩ : ∃ a : ι, σ a ≠ a := not_forall.mp fun hall => hσ (Equiv.Perm.ext hall)
    have hzero (k : ι) : ∏ j ∈ univ.erase k, ((1 : Matrix ι ι ℝ) + (0 : ℝ) • M) (σ j) j = 0 := by
      refine prod_eq_zero (i := if a = k then σ a else a) ?_ ?_
      · split_ifs with h
        · exact mem_erase.mpr ⟨h ▸ ha, mem_univ _⟩
        · exact mem_erase.mpr ⟨h, mem_univ _⟩
      · split_ifs with h <;>
          simp only [zero_smul, add_zero, Matrix.one_apply_ne (σ.injective.ne ha),
            Matrix.one_apply_ne ha]
    simp only [hzero, zero_mul, sum_const_zero, mul_zero]
  · simp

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
      fun t : ℝ => A.det * ((1 : Matrix ι ι ℝ) + t • (A⁻¹ * H)).det := funext fun t => by
    rw [← det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc,
      mul_nonsing_inv _ hA, Matrix.one_mul]
  rw [hEq]
  exact (Cslib.ForMathlib.Matrix.hasDerivAt_det_one_add_smul (A⁻¹ * H)).const_mul A.det

/-- 1D Jacobi formula for `log det` along any line `t ↦ A + t • H` at an invertible matrix `A`:
`d/dt|_{t=0} log det (A + t • H) = tr (A⁻¹ H)`. -/
theorem hasDerivAt_log_det_add_smul {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    (H : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (A + t • H).det) (A⁻¹ * H).trace 0 := by
  simpa only [zero_smul, add_zero, mul_div_cancel_left₀ _ hA.ne_zero] using
    (hasDerivAt_det_add_smul hA H).log (by simpa only [zero_smul, add_zero] using hA.ne_zero)

/-- General 1D Jacobi formula for any entrywise differentiable matrix curve `A : ℝ → Matrix ι ι ℝ`
with `A 0` invertible and `A'(0) = B`:
`d/dt|_{t=0} log det (A t) = tr ((A 0)⁻¹ B)`. -/
theorem hasDerivAt_log_det_of_entries {A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ}
    (hA0 : IsUnit (A 0).det)
    (hdiff : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) 0) :
    HasDerivAt (fun t => Real.log (A t).det) ((A 0)⁻¹ * B).trace 0 := by
  have hlin_raw := Cslib.ForMathlib.Matrix.hasDerivAt_det_of_entries
    (F := fun t : ℝ => A 0 + t • B) (H := B) fun i j => by
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, id_eq, zero_add, one_mul] using
        (hasDerivAt_const (0 : ℝ) (A 0 i j)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (B i j))
  simp only [zero_smul, add_zero] at hlin_raw
  have hAdet := Cslib.ForMathlib.Matrix.hasDerivAt_det_of_entries hdiff
  rw [hlin_raw.unique (hasDerivAt_det_add_smul hA0 B)] at hAdet
  simpa only [mul_div_cancel_left₀ _ hA0.ne_zero] using hAdet.log hA0.ne_zero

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
  refine ⟨C, hCpd, hCsq, ?_, ?_, by rw [Matrix.trace_mul_cycle C B C, hCsq]⟩
  · simpa only [show star C = C from hCpd.isHermitian] using
      (IsUnit.posDef_star_right_conjugate_iff hCpd.isUnit).mpr hB
  · have hCdet : C.det * C.det = A.det⁻¹ := by
      rw [← det_mul, hCsq, det_nonsing_inv, Ring.inverse_eq_inv']
    rw [det_mul, det_mul, show C.det * B.det * C.det = B.det * (C.det * C.det) by ring, hCdet,
      div_eq_mul_inv]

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
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] using Finset.sum_le_sum fun i (_ : i ∈ univ) =>
    Real.log_le_sub_one_of_pos (hA.eigenvalues_pos i)

/-- Equality in `log (det A) ≤ tr A - |ι|` holds if and only if `A = 1`. -/
theorem PosDef.log_det_eq_trace_sub_card_iff {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    Real.log A.det = A.trace - Fintype.card ι ↔ A = 1 := by
  refine ⟨fun heq => ?_, fun h => by simp [h]⟩
  rw [hA.isHermitian.det_eq_prod_eigenvalues, hA.isHermitian.trace_eq_sum_eigenvalues] at heq
  simp only [RCLike.ofReal_real_eq_id, id_eq] at heq
  rw [Real.log_prod fun i _ => (hA.eigenvalues_pos i).ne'] at heq
  have hdiff : ∑ i : ι, (hA.isHermitian.eigenvalues i - 1 -
      Real.log (hA.isHermitian.eigenvalues i)) = 0 := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith
  have heig (i : ι) : hA.isHermitian.eigenvalues i = 1 := by
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hA.eigenvalues_pos j))).mp hdiff i (mem_univ i)
    by_contra hne
    linarith [Real.log_lt_sub_one_of_pos (hA.eigenvalues_pos i) hne]
  rw [hA.isHermitian.spectral_theorem,
    show RCLike.ofReal ∘ hA.isHermitian.eigenvalues = fun _ => (1 : ℝ) from
      funext fun i => by simp [heig],
    diagonal_one, map_one]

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
  simpa only [hSdet, hStr, Real.log_div hB.det_pos.ne' hA.det_pos.ne'] using
    log_det_le_trace_sub_card hSpd

/-- Equality in `log (det B) - log (det A) ≤ tr (A⁻¹ B) - |ι|` holds iff `A = B`. -/
theorem PosDef.log_det_sub_log_det_eq_trace_iff {A B : Matrix ι ι ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    Real.log B.det - Real.log A.det = (A⁻¹ * B).trace - Fintype.card ι ↔ A = B := by
  refine ⟨fun heq => ?_, by
    rintro rfl
    rw [nonsing_inv_mul _ hA.det_pos.ne'.isUnit, Matrix.trace_one, sub_self, sub_self]⟩
  obtain ⟨C, hCpd, hCsq, hSpd, hSdet, hStr⟩ := exists_whitened_posDef hA hB
  have hS1 : C * B * C = 1 := (log_det_eq_trace_sub_card_iff hSpd).mp
    (by rwa [hSdet, hStr, Real.log_div hB.det_pos.ne' hA.det_pos.ne'])
  have hCinv : C * C⁻¹ = 1 := mul_nonsing_inv C hCpd.det_pos.ne'.isUnit
  have hAB : A⁻¹ * B = 1 := by
    calc A⁻¹ * B = C * (C * B * C) * C⁻¹ := by
          rw [← hCsq]
          simp only [Matrix.mul_assoc, hCinv, Matrix.mul_one]
      _ = 1 := by rw [hS1, Matrix.mul_one, hCinv]
  calc A = A * (A⁻¹ * B) := by rw [hAB, Matrix.mul_one]
    _ = B := by rw [← Matrix.mul_assoc, mul_nonsing_inv A hA.det_pos.ne'.isUnit, Matrix.one_mul]

/-- Loewner monotonicity of `log det` on real positive-definite matrices: if `A.PosDef` and
`A ≤ B`, then `Real.log A.det ≤ Real.log B.det`. -/
theorem PosDef.log_det_le_of_le {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hAB : A ≤ B) :
    Real.log A.det ≤ Real.log B.det := by
  have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hB : B.PosDef := (add_sub_cancel A B) ▸ hA.add_posSemidef hBA
  have htr : 0 ≤ (B⁻¹ * (B - A)).trace := hB.inv.posSemidef.trace_mul_nonneg hBA
  rw [Matrix.mul_sub, Matrix.trace_sub, nonsing_inv_mul B hB.det_pos.ne'.isUnit,
    Matrix.trace_one] at htr
  linarith [hB.log_det_sub_log_det_le_trace hA]

/-- Trace identity `s tr (M⁻¹ A) + t tr (M⁻¹ B) = |ι|` for `M = s • A + t • B ≻ 0`. -/
private theorem trace_inv_convex_combo {A B : Matrix ι ι ℝ} {s t : ℝ}
    (hM : (s • A + t • B).PosDef) :
    s * ((s • A + t • B)⁻¹ * A).trace + t * ((s • A + t • B)⁻¹ * B).trace = Fintype.card ι := by
  simpa only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul] using
    (congrArg Matrix.trace (nonsing_inv_mul _ hM.det_pos.ne'.isUnit)).trans Matrix.trace_one

/-- Concavity of `log det` on positive definite matrices. -/
theorem PosDef.log_det_concave {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s * Real.log A.det + t * Real.log B.det ≤ Real.log (s • A + t • B).det := by
  set M := s • A + t • B
  have hM : M.PosDef := hA.convex_combo hB hs ht hst
  linear_combination mul_le_mul_of_nonneg_left (hM.log_det_sub_log_det_le_trace hA) hs +
    mul_le_mul_of_nonneg_left (hM.log_det_sub_log_det_le_trace hB) ht +
    trace_inv_convex_combo hM + (Real.log M.det - Fintype.card ι) * hst

/-- Strict concavity of `log det` on positive definite matrices: for `s, t > 0` with `s + t = 1`,
if `s * log (det A) + t * log (det B) = log (det (s • A + t • B))`, then `A = B`. -/
theorem PosDef.log_det_strictConcave {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (heq : s * Real.log A.det + t * Real.log B.det = Real.log (s • A + t • B).det) :
    A = B := by
  set M := s • A + t • B
  have hM : M.PosDef := hA.convex_combo hB hs.le ht.le hst
  have h1 := sub_nonneg.mpr (hM.log_det_sub_log_det_le_trace hA)
  have h2 := sub_nonneg.mpr (hM.log_det_sub_log_det_le_trace hB)
  have hcomb : s * ((M⁻¹ * A).trace - Fintype.card ι - (Real.log A.det - Real.log M.det)) +
      t * ((M⁻¹ * B).trace - Fintype.card ι - (Real.log B.det - Real.log M.det)) = 0 := by
    linear_combination trace_inv_convex_combo hM - heq + (Real.log M.det - Fintype.card ι) * hst
  exact ((hM.log_det_sub_log_det_eq_trace_iff hA).mp (by nlinarith)).symm.trans
    ((hM.log_det_sub_log_det_eq_trace_iff hB).mp (by nlinarith))

end LogDetInequalities

end Matrix
