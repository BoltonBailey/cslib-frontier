/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropy
public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyConvexity

/-!
# Matrix Functional Calculus, Lieb's Concavity Theorem, and Operator Monotonicity

This module develops Hermitian matrix exponential and logarithm calculus and proves Lieb's
concavity theorem and operator monotonicity of the matrix logarithm under standard Lean axioms,
building on joint convexity of Umegaki relative entropy
(`Cslib.Quantum.relativeEntropy_sum_smul_le`):

- `matExp`, `matLog`: matrix exponential and logarithm via Hermitian continuous functional
  calculus (`cfc`).
- `klein_inequality`: trace inequality `Tr(A - B) ≤ D(A ‖ B)` for `A ⪰ 0`, `B ≻ 0`.
- `gibbs_variational_le`, `gibbs_variational_eq`: variational characterization of
  `Tr exp(H + log A)`.
- `lieb_concavity`: Lieb's concavity theorem via relative-entropy duality.
- `trace_matExp_mono`: trace monotonicity of matrix exponential.

## References

* [E. H. Lieb, *Convex trace functions and the Wigner–Yanase–Dyson conjecture*][Lieb1973]
* [M. B. Ruskai, *Another short and elementary proof of strong subadditivity of quantum
  entropy*][Ruskai2007]
* [J. A. Tropp, *User-Friendly Tail Bounds for Sums of Random Matrices*][Tropp2012]
-/

public section

namespace Cslib.Probability

open Cslib.Quantum Finset Matrix
open scoped BigOperators ComplexOrder MatrixOrder

section Helpers

variable {ι : Type*}

/-- Real scalar multiple of a Hermitian complex matrix is Hermitian. -/
theorem isHermitian_real_smul {A : Matrix ι ι ℂ} (c : ℝ) (hA : A.IsHermitian) :
    (c • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hA.eq]

/-- Finite sum of Hermitian complex matrices is Hermitian. -/
theorem isHermitian_finset_sum {κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ)
    (hf : ∀ k ∈ s, (f k).IsHermitian) : (∑ k ∈ s, f k).IsHermitian :=
  (Matrix.conjTranspose_sum ..).trans (Finset.sum_congr rfl fun k hk ↦ (hf k hk).eq)

/-- Positive real multiple of a positive definite complex matrix is positive definite. -/
theorem posDef_real_smul [Finite ι] {A : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c) (hA : A.PosDef) :
    (c • A).PosDef := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨isHermitian_real_smul c hA.1, fun x hx ↦ ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul]
  exact mul_pos (RCLike.ofReal_pos.mpr hc) (hA.2 hx)

/-- Positive-weight finite sum of positive definite complex matrices with positive total weight is
positive definite. -/
theorem posDef_finset_sum_smul [Finite ι] {κ : Type*} [Fintype κ] (w : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hpos : 0 < ∑ k, w k) (A : κ → Matrix ι ι ℂ) (hA : ∀ k, (A k).PosDef) :
    (∑ k, w k • A k).PosDef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨k₀, _, hk₀⟩ : ∃ k₀ ∈ Finset.univ, (0 : ℝ) < w k₀ :=
    Finset.exists_lt_of_sum_lt (by simpa only [Finset.sum_const_zero] using hpos)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
  exact (posDef_real_smul hk₀ (hA k₀)).add_posSemidef
    (posSemidef_sum _ fun k _ ↦ (hA k).posSemidef.smul (hw k))

end Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem relativeEntropy_posDef_eq {A B : Matrix ι ι ℂ} (hB : B.PosDef) :
    relativeEntropy A B = (relativeEntropyReal A B : WithTop ℝ) :=
  relativeEntropy_of_supportLE fun v hv ↦ by
    by_contra hne
    have hv0 : v ≠ 0 := fun h ↦ hne (by simp [h])
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hv0
    rw [hv, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos

/-- Matrix exponential `cfc Real.exp A` for Hermitian matrices. -/
@[expose] noncomputable def matExp (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc Real.exp A

/-- Matrix logarithm `cfc Real.log A` for positive definite matrices. -/
@[expose] noncomputable def matLog (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc Real.log A

/-- Functional-calculus formula for `matExp`. -/
theorem matExp_eq_cfc (A : Matrix ι ι ℂ) : matExp A = cfc Real.exp A := rfl

/-- Functional-calculus formula for `matLog`. -/
theorem matLog_eq_cfc (A : Matrix ι ι ℂ) : matLog A = cfc Real.log A := rfl

/-! ### Spectral calculus lemmas for `matExp` and `matLog` -/

/-- `matExp A` is positive definite for any Hermitian `A`. -/
theorem posDef_matExp {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (matExp A).PosDef :=
  hA.posDef_cfc_iff.mpr fun _ ↦ Real.exp_pos _

/-- `matLog (matExp A) = A` for any Hermitian `A`. -/
theorem matLog_matExp {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : matLog (matExp A) = A :=
  ((cfc_comp Real.log Real.exp A
    (hg := Real.continuousOn_log.mono fun _ ⟨x, _, hx⟩ ↦ hx ▸ (Real.exp_pos x).ne')
    (hf := Real.continuous_exp.continuousOn) (ha := hA)).symm.trans
    (cfc_congr fun x _ ↦ Real.log_exp x)).trans (cfc_id ℝ A)

/-- `matExp (matLog A) = A` for any positive definite `A`. -/
theorem matExp_matLog {A : Matrix ι ι ℂ} (hA : A.PosDef) : matExp (matLog A) = A := by
  have hAh := hA.isHermitian
  refine ((cfc_comp Real.exp Real.log A (hg := Real.continuous_exp.continuousOn)
    (hf := Cslib.ForMathlib.Matrix.continuousOn_spectrum_matrix A Real.log)
    (ha := hAh)).symm.trans (cfc_congr fun x hx ↦ ?_)).trans (cfc_id ℝ A)
  obtain ⟨i, rfl⟩ := hAh.spectrum_real_eq_range_eigenvalues ▸ hx
  exact Real.exp_log (hA.eigenvalues_pos i)

/-- `matExp (c • 1) = (exp c : ℂ) • 1`. -/
theorem matExp_real_smul_one (c : ℝ) :
    matExp (c • (1 : Matrix ι ι ℂ)) = ((Real.exp c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  rw [matExp, ← Algebra.algebraMap_eq_smul_one (A := Matrix ι ι ℂ), cfc_algebraMap,
    Algebra.algebraMap_eq_smul_one]
  exact Complex.coe_smul (Real.exp c) 1

/-- Functional-calculus formula for the scaled matrix exponential:
`matExp (θ • A) = cfc (fun x ↦ Real.exp (θ * x)) A`. -/
theorem matExp_smul_eq_cfc {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (θ : ℝ) :
    matExp (θ • A) = cfc (fun x ↦ Real.exp (θ * x)) A := by
  rw [matExp_eq_cfc, ← cfc_comp_const_mul (p := IsSelfAdjoint) θ Real.exp A
    Real.continuous_exp.continuousOn hA]

/-! ### Klein's inequality, Gibbs variational formula, and Lieb's concavity theorem -/

/-- Klein's inequality: for `A ⪰ 0` and `B ≻ 0`, `\Tr(A - B) ≤ D(A ‖ B)`. -/
theorem klein_inequality {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosDef) :
    A.trace.re - B.trace.re ≤ relativeEntropyReal A B := by
  have hAh := hA.isHermitian
  have hBh := hB.isHermitian
  let W : Matrix ι ι ℂ := (hAh.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
    (hBh.eigenvectorUnitary : Matrix ι ι ℂ)
  let w (i j : ι) : ℝ := Complex.normSq (W i j)
  have hrow : ∀ i, ∑ j, w i j = 1 := sum_eigenbasis_overlap_row hAh hBh
  have hcol (j : ι) : ∑ i, w i j = 1 := by
    have hW : W = ((hBh.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
        (hAh.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ := by
      simp only [W, conjTranspose_mul, conjTranspose_conjTranspose]
    simpa only [w, hW, conjTranspose_apply, Complex.star_def, Complex.normSq_conj] using
      sum_eigenbasis_overlap_row hBh hAh j
  rw [relativeEntropyReal_eq_sum_eigenbasis hAh hBh,
    show A.trace.re - B.trace.re = ∑ i, ∑ j, (hAh.eigenvalues i - hBh.eigenvalues j) * w i j by
      simp_rw [← RCLike.re_to_complex]
      rw [hAh.trace_eq_sum_eigenvalues, hBh.trace_eq_sum_eigenvalues]
      simp only [map_sum, RCLike.ofReal_re, sub_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hrow, mul_one]
      rw [Finset.sum_comm (f := fun i j ↦ hBh.eigenvalues j * w i j)]
      simp only [← Finset.mul_sum, hcol, mul_one]]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  have hb : 0 < hBh.eigenvalues j := hB.eigenvalues_pos j
  rcases eq_or_lt_of_le (hA.eigenvalues_nonneg i) with ha0 | hapos
  · rw [← ha0]
    linarith
  · have hmul := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hb hapos)) hapos.le
    rw [Real.log_div hb.ne' hapos.ne', mul_sub, mul_sub, mul_div_cancel₀ _ hapos.ne', mul_one]
      at hmul
    linarith

private theorem gibbs_variational_real_le {H A Y : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (hY : Y.PosSemidef) :
    (Y * H).trace.re + Y.trace.re ≤ (matExp (H + matLog A)).trace.re + relativeEntropyReal Y A := by
  have hHL : (H + matLog A).IsHermitian := hH.add (cfc_predicate Real.log A)
  have hrel : relativeEntropyReal Y (matExp (H + matLog A)) =
      relativeEntropyReal Y A - (Y * H).trace.re := by
    change (Y * (matLog Y - matLog (matExp (H + matLog A)))).trace.re =
      (Y * (matLog Y - matLog A)).trace.re - (Y * H).trace.re
    rw [matLog_matExp hHL, show matLog Y - (H + matLog A) = (matLog Y - matLog A) - H by abel,
      Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith [klein_inequality hY (posDef_matExp hHL)]

private theorem gibbs_variational_real_eq {H A : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (matExp (H + matLog A) * H).trace.re = relativeEntropyReal (matExp (H + matLog A)) A := by
  have hHL : (H + matLog A).IsHermitian := hH.add (cfc_predicate Real.log A)
  change (_ * H).trace.re = (_ * (matLog (matExp (H + matLog A)) - matLog A)).trace.re
  rw [matLog_matExp hHL, add_sub_cancel_right]

/-- Gibbs variational inequality: for Hermitian `H`, `A ≻ 0`, and `Y ⪰ 0`,
`\Tr(Y H) + \Tr Y ≤ \Tr \exp(H + \log A) + D(Y ‖ A)` in `WithTop ℝ`, where `D(Y ‖ A)` is
Umegaki relative entropy (`Cslib.Quantum.relativeEntropy`). -/
theorem gibbs_variational_le {H A Y : Matrix ι ι ℂ} (hH : H.IsHermitian) (hA : A.PosDef)
    (hY : Y.PosSemidef) :
    (((Y * H).trace.re + Y.trace.re : ℝ) : WithTop ℝ) ≤
      ((matExp (H + matLog A)).trace.re : WithTop ℝ) + relativeEntropy Y A := by
  rw [relativeEntropy_posDef_eq hA, ← WithTop.coe_add, WithTop.coe_le_coe]
  exact gibbs_variational_real_le hH hY

/-- Equality case of the Gibbs variational formula at `Y = \exp(H + \log A)`:
`\Tr(Y H) + \Tr Y = \Tr Y + D(Y ‖ A)` in `WithTop ℝ` for Hermitian `H` and `A ≻ 0`. -/
theorem gibbs_variational_eq {H A : Matrix ι ι ℂ} (hH : H.IsHermitian) (hA : A.PosDef) :
    let Y := matExp (H + matLog A)
    (((Y * H).trace.re + Y.trace.re : ℝ) : WithTop ℝ) =
      (Y.trace.re : WithTop ℝ) + relativeEntropy Y A := by
  dsimp only
  rw [relativeEntropy_posDef_eq hA, ← WithTop.coe_add, WithTop.coe_eq_coe,
    gibbs_variational_real_eq hH, add_comm]

/-- Lieb's concavity theorem via joint convexity of Umegaki relative entropy:
for any Hermitian `H`, finite nonnegative weights summing to `1`, and positive definite `A k`,
`\sum_k w_k \Tr \exp(H + \log A_k) ≤ \Tr \exp(H + \log(\sum_k w_k A_k))`. -/
theorem lieb_concavity {κ : Type*} [Fintype κ] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (A : κ → Matrix ι ι ℂ) (hA : ∀ k, (A k).PosDef) :
    ∑ k, w k * (matExp (H + matLog (A k))).trace.re ≤
      (matExp (H + matLog (∑ k, w k • A k))).trace.re := by
  classical
  let Y (k : κ) := matExp (H + matLog (A k))
  have hYpd (k : κ) : (Y k).PosDef := posDef_matExp (hH.add (cfc_predicate Real.log (A k)))
  have hYbar : (∑ k, w k • Y k).PosSemidef :=
    posSemidef_sum _ fun k _ ↦ (hYpd k).posSemidef.smul (hw k)
  have hAbar : (∑ k, w k • A k).PosDef := posDef_finset_sum_smul w hw (by linarith) A hA
  have hconv := relativeEntropy_sum_smul_le w hw Y A (fun k ↦ (hYpd k).posSemidef)
    (fun k ↦ (hA k).posSemidef)
  simp only [relativeEntropy_posDef_eq hAbar, relativeEntropy_posDef_eq (hA _), ← WithTop.coe_mul,
    ← WithTop.coe_sum, WithTop.coe_le_coe] at hconv
  have hgibbs := gibbs_variational_real_le (A := ∑ k, w k • A k) hH hYbar
  have hLHS : ((∑ k, w k • Y k) * H).trace.re = ∑ k, w k * relativeEntropyReal (Y k) (A k) := by
    simp only [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum, Matrix.smul_mul,
      Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (w k * ·) (gibbs_variational_real_eq hH)
  have hYtr : (∑ k, w k • Y k).trace.re = ∑ k, w k * (Y k).trace.re := by
    simp only [Matrix.trace_sum, Complex.re_sum, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  linarith

/-- Trace monotonicity of `matExp`: if `H₁ ⪯ H₂`, then `\Tr \exp H₁ ≤ \Tr \exp H₂`. -/
theorem trace_matExp_mono {H₁ H₂ : Matrix ι ι ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hle : (H₂ - H₁).PosSemidef) : (matExp H₁).trace.re ≤ (matExp H₂).trace.re := by
  have hlog1 : matLog (1 : Matrix ι ι ℂ) = 0 := by
    have h0 := matExp_real_smul_one (ι := ι) 0
    simp only [zero_smul, Real.exp_zero, Complex.ofReal_one, one_smul] at h0
    rw [← h0, matLog_matExp Matrix.isHermitian_zero]
  have heq := gibbs_variational_real_eq (A := (1 : Matrix ι ι ℂ)) hH₁
  have hgibbs := gibbs_variational_real_le (A := (1 : Matrix ι ι ℂ)) hH₂
    (posDef_matExp hH₁).posSemidef
  rw [hlog1, add_zero] at heq hgibbs
  have htr_diff := (posDef_matExp hH₁).posSemidef.re_trace_mul_nonneg hle
  rw [RCLike.re_to_complex, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at htr_diff
  linarith

end Cslib.Probability
