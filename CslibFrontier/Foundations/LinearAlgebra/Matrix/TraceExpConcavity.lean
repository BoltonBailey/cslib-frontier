/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Probability.MatrixCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith

/-!
# Klein's Inequality, Trace-Exponential Monotonicity, and Lieb's Concavity over `ℝ`

Transfers Klein's inequality, trace-exponential Loewner monotonicity, and Lieb's concavity theorem
[Lieb1973], [Ruskai2007], [Tropp2012] from complex Hermitian matrices
(`CslibFrontier.Probability.MatrixCalculus`) to real symmetric matrices (`Matrix ι ι ℝ`) using
Mathlib's `NormedSpace.exp` and `CFC.log` directly via the continuous `ℝ`-`StarAlgHom`
`Matrix.map Complex.ofReal`, and proves the matrix log-cosh bound needed for matrix Azuma/Freedman
martingales.

## Main results

* `Cslib.ForMathlib.Matrix.posDef_exp_of_isHermitian`: `NormedSpace.exp A ≻ 0` for real symmetric
  `A`.
* `Cslib.ForMathlib.Matrix.trace_mul_sub_log_add_one_le_trace_exp`: Klein's inequality over `ℝ`,
  `Tr(A (M - log A + 1)) ≤ Tr(exp M)` [Lieb1973], [Ruskai2007].
* `Cslib.ForMathlib.Matrix.trace_exp_mono_of_le`: Loewner monotonicity
  `P ≤ Q → Tr(exp P) ≤ Tr(exp Q)` [Tropp2012].
* `Cslib.ForMathlib.Matrix.trace_exp_add_log_sum_le`: Lieb's concavity theorem over `ℝ`,
  `∑ k, w k * Tr(exp(H + log (B k))) ≤ Tr(exp(H + log(∑ k, w k • B k)))` [Lieb1973], [Tropp2012].
* `Cslib.ForMathlib.Matrix.trace_exp_add_log_midpoint_le`: midpoint specialization of Lieb's
  concavity theorem.
* `Cslib.ForMathlib.Matrix.log_midpoint_exp_neg_le_sq_div_two`: matrix log-cosh bound
  `log((exp A + exp (-A)) / 2) ≤ (1 / 2) • A ^ 2` [Tropp2012].

## References

* [E. H. Lieb, *Convex trace functions and the Wigner–Yanase–Dyson conjecture*][Lieb1973]
* [M. B. Ruskai, *Another short and elementary proof of strong subadditivity of quantum
  entropy*][Ruskai2007]
* [J. A. Tropp, *User-Friendly Tail Bounds for Sums of Random Matrices*][Tropp2012]
-/

public section

open Matrix

namespace Cslib.ForMathlib.Matrix

open Finset Cslib.Probability
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator

section RealToComplex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise coercion `Matrix ι ι ℝ →⋆ₐ[ℝ] Matrix ι ι ℂ`. -/
private def ofRealStarAlgHom : Matrix ι ι ℝ →⋆ₐ[ℝ] Matrix ι ι ℂ where
  toFun A := A.map Complex.ofReal
  map_one' := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  map_mul' A B := by
    ext i j
    simp [Matrix.mul_apply]
  map_zero' := by
    ext i j
    simp
  map_add' A B := by
    ext i j
    simp
  commutes' r := by
    ext i j
    by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, h]
  map_star' A := by
    ext i j
    simp [Matrix.star_eq_conjTranspose]

private theorem ofRealStarAlgHom_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (ofRealStarAlgHom A).IsHermitian :=
  (map_star ofRealStarAlgHom A).symm.trans (congrArg ofRealStarAlgHom hA)

private theorem ofRealStarAlgHom_trace_re (A : Matrix ι ι ℝ) :
    (ofRealStarAlgHom A).trace.re = A.trace := by
  simp [ofRealStarAlgHom, Matrix.trace]

private theorem ofRealStarAlgHom_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    (ofRealStarAlgHom A).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hB, map_mul, map_star]
  exact posSemidef_conjTranspose_mul_self _

private theorem ofRealStarAlgHom_cfc {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    ofRealStarAlgHom (cfc f A) = cfc f (ofRealStarAlgHom A) :=
  StarAlgHom.map_cfc _ f A (Cslib.ForMathlib.Matrix.continuousOn_spectrum_matrix A f)
    ofRealStarAlgHom.toLinearMap.continuous_of_finiteDimensional hA (hA.isSelfAdjoint.map _)

private theorem ofRealStarAlgHom_exp {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ofRealStarAlgHom (NormedSpace.exp A) = matExp (ofRealStarAlgHom A) := by
  rw [← CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint, matExp_eq_cfc, ofRealStarAlgHom_cfc hA]

private theorem ofRealStarAlgHom_log {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ofRealStarAlgHom (CFC.log A) = matLog (ofRealStarAlgHom A) := by
  rw [CFC.log, matLog_eq_cfc, ofRealStarAlgHom_cfc hA]

end RealToComplex

section TraceExpResults

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `NormedSpace.exp A` is positive definite for every real symmetric matrix `A`. -/
theorem posDef_exp_of_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    (NormedSpace.exp A).PosDef := by
  rw [← CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint]
  exact hA.posDef_cfc_iff.mpr fun _ => Real.exp_pos _

/-- **Klein's inequality** over `ℝ` [Lieb1973], [Ruskai2007]: for `A ≻ 0` and real symmetric `M`,
`Tr(A * (M - log A + 1)) ≤ Tr(exp M)`. -/
theorem trace_mul_sub_log_add_one_le_trace_exp {A M : Matrix ι ι ℝ}
    (hA : A.PosDef) (hM : M.IsHermitian) :
    (A * (M - CFC.log A + 1)).trace ≤ (NormedSpace.exp M).trace := by
  have hklein := klein_inequality (ofRealStarAlgHom_posSemidef hA.posSemidef)
    (posDef_matExp (ofRealStarAlgHom_isHermitian hM))
  rw [Cslib.Quantum.relativeEntropyReal, ← matLog_eq_cfc, ← matLog_eq_cfc,
    matLog_matExp (ofRealStarAlgHom_isHermitian hM), ← ofRealStarAlgHom_log hA.isHermitian,
    ← map_sub, ← map_mul, ← ofRealStarAlgHom_exp hM] at hklein
  simp only [ofRealStarAlgHom_trace_re, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
    Matrix.trace_add, Matrix.trace_sub] at hklein ⊢
  linarith

/-- **Trace-exponential Loewner monotonicity** over `ℝ` [Tropp2012]: if `P` is real symmetric and
`P ≤ Q` in Loewner order, then `Tr(exp P) ≤ Tr(exp Q)`. -/
theorem trace_exp_mono_of_le {P Q : Matrix ι ι ℝ} (hP : P.IsHermitian) (hPQ : P ≤ Q) :
    (NormedSpace.exp P).trace ≤ (NormedSpace.exp Q).trace := by
  have hsub := Matrix.le_iff.mp hPQ
  have hQ : Q.IsHermitian := by simpa [sub_add_cancel] using hsub.isHermitian.add hP
  simpa only [← ofRealStarAlgHom_exp hP, ← ofRealStarAlgHom_exp hQ, ofRealStarAlgHom_trace_re] using
    trace_matExp_mono (ofRealStarAlgHom_isHermitian hP) (ofRealStarAlgHom_isHermitian hQ)
      (map_sub ofRealStarAlgHom Q P ▸ ofRealStarAlgHom_posSemidef hsub)

/-- **Lieb's concavity theorem** over `ℝ` [Lieb1973], [Tropp2012]: for real symmetric `H`, finite
nonnegative weights `w` summing to `1`, and positive definite `B k`,
`∑ k, w k * Tr(exp(H + log (B k))) ≤ Tr(exp(H + log(∑ k, w k • B k)))`. -/
theorem trace_exp_add_log_sum_le {κ : Type*} [Fintype κ] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (B : κ → Matrix ι ι ℝ) (hB : ∀ k, (B k).PosDef) :
    ∑ k, w k * (NormedSpace.exp (H + CFC.log (B k))).trace ≤
      (NormedSpace.exp (H + CFC.log (∑ k, w k • B k))).trace := by
  have htr {M : Matrix ι ι ℝ} (hM : M.IsHermitian) :
      (matExp (ofRealStarAlgHom H + matLog (ofRealStarAlgHom M))).trace.re =
        (NormedSpace.exp (H + CFC.log M)).trace := by
    rw [← ofRealStarAlgHom_log hM, ← map_add,
      ← ofRealStarAlgHom_exp (hH.add (IsSelfAdjoint.log : (CFC.log M).IsHermitian)),
      ofRealStarAlgHom_trace_re]
  simpa only [← map_smul, ← map_sum, htr (hB _).isHermitian,
      htr (posSemidef_sum _ fun k _ => (hB k).posSemidef.smul (hw k)).isHermitian] using
    lieb_concavity (ofRealStarAlgHom_isHermitian hH) w hw hsum (fun k => ofRealStarAlgHom (B k))
      fun k => (ofRealStarAlgHom_posSemidef (hB k).posSemidef).posDef_iff_isUnit.mpr
        ((hB k).isUnit.map ofRealStarAlgHom)

/-- **Midpoint specialization of Lieb's concavity theorem** over `ℝ` [Lieb1973], [Tropp2012]:
for real symmetric `H` and positive definite `B₀, B₁`,
`(1 / 2) * (Tr(exp(H + log B₀)) + Tr(exp(H + log B₁))) ≤ Tr(exp(H + log((1 / 2) • (B₀ + B₁))))`. -/
theorem trace_exp_add_log_midpoint_le {H B₀ B₁ : Matrix ι ι ℝ}
    (hH : H.IsHermitian) (hB₀ : B₀.PosDef) (hB₁ : B₁.PosDef) :
    (1 / 2 : ℝ) * ((NormedSpace.exp (H + CFC.log B₀)).trace +
        (NormedSpace.exp (H + CFC.log B₁)).trace) ≤
      (NormedSpace.exp (H + CFC.log ((1 / 2 : ℝ) • (B₀ + B₁)))).trace := by
  simpa [Fintype.sum_bool, smul_add, mul_add, add_comm] using
    trace_exp_add_log_sum_le hH (fun _ : Bool => (1 / 2 : ℝ))
      (fun _ => by norm_num) (by norm_num) (fun b => cond b B₁ B₀)
      (fun b => by cases b <;> assumption)

/-- **Log-cosh matrix inequality** over `ℝ` [Tropp2012]: `(exp A + exp (-A)) / 2 ≻ 0` and
`log((exp A + exp (-A)) / 2) ≤ (1 / 2) • A ^ 2`. -/
theorem log_midpoint_exp_neg_le_sq_div_two {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    ((1 / 2 : ℝ) • (NormedSpace.exp A + NormedSpace.exp (-A))).PosDef ∧
      CFC.log ((1 / 2 : ℝ) • (NormedSpace.exp A + NormedSpace.exp (-A))) ≤ (1 / 2 : ℝ) • A ^ 2 := by
  have hX : (1 / 2 : ℝ) • (NormedSpace.exp A + NormedSpace.exp (-A)) = cfc Real.cosh A := by
    rw [← CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint,
      ← CFC.real_exp_eq_normedSpace_exp hA.neg.isSelfAdjoint, ← cfc_comp_neg Real.exp A,
      ← cfc_add (R := ℝ) A Real.exp _, ← cfc_smul (R := ℝ) (1 / 2 : ℝ) _ A]
    exact cfc_congr fun _ _ => by rw [Real.cosh_eq, smul_eq_mul, one_div_mul_eq_div]
  rw [hX, CFC.log, ← cfc_comp' Real.log Real.cosh A
      (Real.continuousOn_log.mono fun _ ⟨u, _, hu⟩ => hu ▸ (Real.cosh_pos u).ne'),
    show (1 / 2 : ℝ) • A ^ 2 = cfc (fun u : ℝ => u ^ 2 / 2) A by
      rw [← cfc_pow_id (R := ℝ) A 2 hA.isSelfAdjoint, ← cfc_smul (R := ℝ) (1 / 2 : ℝ) _ A]
      exact cfc_congr fun _ _ => by rw [smul_eq_mul, one_div_mul_eq_div]]
  exact ⟨hA.posDef_cfc_iff.mpr fun _ => Real.cosh_pos _,
    hA.cfc_le_cfc_iff.mpr fun _ =>
      (Real.log_le_iff_le_exp (Real.cosh_pos _)).mpr (Real.cosh_le_exp_half_sq _)⟩

end TraceExpResults

end Cslib.ForMathlib.Matrix
