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
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Order
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyConvexity
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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
- `trace_matExp_mono`, `matLog_mono`: trace monotonicity of matrix exponential and operator
  monotonicity of matrix logarithm.

## References

* [E. H. Lieb, *Convex trace functions and the Wigner–Yanase–Dyson conjecture*][Lieb1973]
* [M. B. Ruskai, *Another short and elementary proof of strong subadditivity of quantum
  entropy*][Ruskai2007]
* [J. A. Tropp, *User-Friendly Tail Bounds for Sums of Random Matrices*][Tropp2012]
-/

public section

namespace Cslib.Probability

open Cslib.ForMathlib.Matrix (continuousOn_spectrum_matrix inv_le_inv_of_le)
open Cslib.Quantum Finset Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder

section Helpers

variable {ι : Type*}

/-- Real scalar multiple of a Hermitian complex matrix is Hermitian. -/
theorem isHermitian_real_smul {A : Matrix ι ι ℂ} (c : ℝ) (hA : A.IsHermitian) :
    (c • A).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, star_trivial, hA.eq]

/-- Finite sum of Hermitian complex matrices is Hermitian. -/
theorem isHermitian_finset_sum {κ : Type*} (s : Finset κ) (f : κ → Matrix ι ι ℂ)
    (hf : ∀ k ∈ s, (f k).IsHermitian) : (∑ k ∈ s, f k).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun k hk ↦ (hf k hk).eq

/-- Positive real multiple of a positive definite complex matrix is positive definite. -/
theorem posDef_real_smul [Finite ι] {A : Matrix ι ι ℂ} {c : ℝ} (hc : 0 < c) (hA : A.PosDef) :
    (c • A).PosDef := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨isHermitian_real_smul c hA.1, fun x hx ↦ ?_⟩
  have hmul : (c • A) *ᵥ x = (c : ℂ) • (A *ᵥ x) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, Complex.real_smul,
      smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [hmul, dotProduct_smul, smul_eq_mul]
  have hpos := hA.2 hx
  rw [Complex.pos_iff] at hpos ⊢
  refine ⟨?_, ?_⟩
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos hc hpos.1
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← hpos.2,
      mul_zero]

/-- Positive-weight finite sum of positive definite complex matrices with positive total weight is
positive definite. -/
theorem posDef_finset_sum_smul [Finite ι] {κ : Type*} [Fintype κ] (w : κ → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hpos : 0 < ∑ k, w k) (A : κ → Matrix ι ι ℂ) (hA : ∀ k, (A k).PosDef) :
    (∑ k, w k • A k).PosDef := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hne : ∃ k₀, 0 < w k₀ := by
    by_contra hall
    push Not at hall
    linarith [Finset.sum_nonpos (s := Finset.univ) fun k _ ↦ hall k]
  rcases hne with ⟨k₀, hk₀⟩
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ w k • A k) (Finset.mem_univ k₀)]
  exact (posDef_real_smul hk₀ (hA k₀)).add_posSemidef
    (posSemidef_sum _ fun k _ ↦ (hA k).posSemidef.smul (hw k))

/-- `SupportLE A B` holds automatically whenever `B` is positive definite. -/
private theorem supportLE_of_posDef [Fintype ι] {A B : Matrix ι ι ℂ} (hB : B.PosDef) :
    SupportLE A B := by
  intro v hv
  have h0 : v = 0 := by
    by_contra hne
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hne
    rw [hv, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [h0, Matrix.mulVec_zero]

end Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem relativeEntropy_posDef_eq {A B : Matrix ι ι ℂ} (hB : B.PosDef) :
    relativeEntropy A B = (relativeEntropyReal A B : WithTop ℝ) :=
  relativeEntropy_of_supportLE (supportLE_of_posDef hB)

/-- Matrix exponential `cfc Real.exp A` for Hermitian matrices. -/
@[expose] noncomputable def matExp (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc Real.exp A

/-- Matrix logarithm `cfc Real.log A` for positive definite matrices. -/
@[expose] noncomputable def matLog (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc Real.log A

/-- Functional-calculus formula for `matExp`. -/
theorem matExp_eq_cfc (A : Matrix ι ι ℂ) : matExp A = cfc Real.exp A := by rfl

/-- Functional-calculus formula for `matLog`. -/
theorem matLog_eq_cfc (A : Matrix ι ι ℂ) : matLog A = cfc Real.log A := by rfl

/-! ### Spectral calculus lemmas for `matExp` and `matLog` -/

private theorem quadForm_cfc_re {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) (v : ι → ℂ) :
    (star v ⬝ᵥ cfc f A *ᵥ v).re =
      ∑ i, Complex.normSq (((hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) i) *
        f (hA.eigenvalues i) := by
  simpa only [RCLike.re_to_complex, Complex.normSq_eq_norm_sq, mul_comm] using
    hA.re_star_dotProduct_cfc_mulVec f v

/-- `matExp A` is positive definite for any Hermitian `A`. -/
theorem posDef_matExp {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (matExp A).PosDef :=
  hA.posDef_cfc_iff.mpr fun _ ↦ Real.exp_pos _

/-- `matLog (matExp A) = A` for any Hermitian `A`. -/
theorem matLog_matExp {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : matLog (matExp A) = A := by
  have hcomp : cfc Real.log (cfc Real.exp A) = cfc (fun x ↦ Real.log (Real.exp x)) A := by
    refine (cfc_comp Real.log Real.exp A (ha := hA) (hf := Real.continuous_exp.continuousOn)
      (hg := ?_)).symm
    exact Real.continuousOn_log.mono fun y hy ↦ by
      rcases hy with ⟨x, _, rfl⟩; exact (Real.exp_pos x).ne'
  unfold matLog matExp
  rw [hcomp]
  have hid : cfc (fun x ↦ Real.log (Real.exp x)) A = cfc id A :=
    cfc_congr fun x _ ↦ Real.log_exp x
  rw [hid]
  exact cfc_id ℝ A

/-- `matExp (matLog A) = A` for any positive definite `A`. -/
theorem matExp_matLog {A : Matrix ι ι ℂ} (hA : A.PosDef) : matExp (matLog A) = A := by
  have hAh : A.IsHermitian := hA.isHermitian
  have hlog_cont : ContinuousOn Real.log (spectrum ℝ A) :=
    Real.continuousOn_log.mono fun x hx ↦ by
      rw [hAh.spectrum_real_eq_range_eigenvalues] at hx
      rcases hx with ⟨i, rfl⟩
      exact (hA.eigenvalues_pos i).ne'
  have hcomp : cfc Real.exp (cfc Real.log A) = cfc (fun x ↦ Real.exp (Real.log x)) A :=
    (cfc_comp Real.exp Real.log A (ha := hAh)
      (hg := Real.continuous_exp.continuousOn) (hf := hlog_cont)).symm
  unfold matExp matLog
  rw [hcomp]
  have hid : cfc (fun x ↦ Real.exp (Real.log x)) A = cfc (id : ℝ → ℝ) A := by
    refine cfc_congr fun x hx ↦ ?_
    rw [hAh.spectrum_real_eq_range_eigenvalues] at hx
    rcases hx with ⟨i, rfl⟩
    exact Real.exp_log (hA.eigenvalues_pos i)
  rw [hid]
  exact cfc_id ℝ A

/-- `matExp (c • 1) = (exp c : ℂ) • 1`. -/
theorem matExp_real_smul_one (c : ℝ) :
    matExp (c • (1 : Matrix ι ι ℂ)) = ((Real.exp c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
  unfold matExp
  rw [← Algebra.algebraMap_eq_smul_one (A := Matrix ι ι ℂ),
    cfc_algebraMap c Real.exp, Algebra.algebraMap_eq_smul_one]
  ext i j
  simp [Complex.real_smul]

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
  rw [relativeEntropyReal_eq_sum_eigenbasis hAh hBh]
  let W : Matrix ι ι ℂ := (hAh.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *
    (hBh.eigenvectorUnitary : Matrix ι ι ℂ)
  let w (i j : ι) : ℝ := Complex.normSq (W i j)
  have hrow : ∀ i, ∑ j, w i j = 1 := sum_eigenbasis_overlap_row hAh hBh
  have hcol : ∀ j, ∑ i, w i j = 1 := by
    intro j
    have hW : Wᴴ * W = 1 := by
      simp only [W, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (hAh.eigenvectorUnitary : Matrix ι ι ℂ)
          (hAh.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ (hBh.eigenvectorUnitary : Matrix ι ι ℂ),
        show (hAh.eigenvectorUnitary : Matrix ι ι ℂ) *
          (hAh.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ = 1
          from Unitary.coe_mul_star_self hAh.eigenvectorUnitary,
        Matrix.one_mul]
      simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hBh.eigenvectorUnitary
    have hdiag := congrFun (congrFun hW j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
    have hre := congrArg Complex.re hdiag
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have htrA : A.trace.re = ∑ i, hAh.eigenvalues i := by
    have := hAh.re_trace_cfc id
    rwa [cfc_id ℝ A] at this
  have htrB : B.trace.re = ∑ j, hBh.eigenvalues j := by
    have := hBh.re_trace_cfc id
    rwa [cfc_id ℝ B] at this
  have hLHS : A.trace.re - B.trace.re =
      ∑ i, ∑ j, (hAh.eigenvalues i - hBh.eigenvalues j) * w i j := by
    rw [htrA, htrB]
    have h1 : (∑ i, hAh.eigenvalues i) = ∑ i, ∑ j, hAh.eigenvalues i * w i j := by
      refine Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum, hrow i, mul_one]
    have h2 : (∑ j, hBh.eigenvalues j) = ∑ i, ∑ j, hBh.eigenvalues j * w i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, hcol j, mul_one]
    sum_ring [h1, h2]
  rw [hLHS]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
  have ha : 0 ≤ hAh.eigenvalues i := hA.eigenvalues_nonneg i
  have hb : 0 < hBh.eigenvalues j := hB.eigenvalues_pos j
  rcases eq_or_lt_of_le ha with ha0 | hapos
  · rw [← ha0]; linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hb hapos)
    rw [Real.log_div hb.ne' hapos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hapos.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hapos.ne', mul_one] at hmul
    linarith

/-- Gibbs variational inequality: for Hermitian `H`, `A ≻ 0`, and `Y ⪰ 0`,
`\Tr(Y H) + \Tr Y ≤ \Tr \exp(H + \log A) + D(Y ‖ A)` in `WithTop ℝ`, where `D(Y ‖ A)` is
Umegaki relative entropy (`Cslib.Quantum.relativeEntropy`). -/
theorem gibbs_variational_le {H A Y : Matrix ι ι ℂ} (hH : H.IsHermitian) (hA : A.PosDef)
    (hY : Y.PosSemidef) :
    (((Y * H).trace.re + Y.trace.re : ℝ) : WithTop ℝ) ≤
      ((matExp (H + matLog A)).trace.re : WithTop ℝ) + relativeEntropy Y A := by
  rw [relativeEntropy_posDef_eq hA, ← WithTop.coe_add, WithTop.coe_le_coe]
  have hHL : (H + matLog A).IsHermitian := hH.add (cfc_predicate Real.log A)
  set B := matExp (H + matLog A)
  have hB : B.PosDef := posDef_matExp hHL
  have hlogB : matLog B = H + matLog A := matLog_matExp hHL
  have hrel : relativeEntropyReal Y B = relativeEntropyReal Y A - (Y * H).trace.re := by
    unfold relativeEntropyReal
    change (Y * (matLog Y - matLog B)).trace.re =
      (Y * (matLog Y - matLog A)).trace.re - (Y * H).trace.re
    rw [hlogB, show matLog Y - (H + matLog A) = (matLog Y - matLog A) - H by abel,
      Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  linarith [klein_inequality hY hB]

/-- Equality case of the Gibbs variational formula at `Y = \exp(H + \log A)`:
`\Tr(Y H) + \Tr Y = \Tr Y + D(Y ‖ A)` in `WithTop ℝ` for Hermitian `H` and `A ≻ 0`. -/
theorem gibbs_variational_eq {H A : Matrix ι ι ℂ} (hH : H.IsHermitian) (hA : A.PosDef) :
    let Y := matExp (H + matLog A)
    (((Y * H).trace.re + Y.trace.re : ℝ) : WithTop ℝ) =
      (Y.trace.re : WithTop ℝ) + relativeEntropy Y A := by
  dsimp only
  have hHL : (H + matLog A).IsHermitian := hH.add (cfc_predicate Real.log A)
  set Y := matExp (H + matLog A)
  have hlogY : matLog Y = H + matLog A := matLog_matExp hHL
  rw [relativeEntropy_posDef_eq hA, ← WithTop.coe_add]
  congr 1
  have hrel : relativeEntropyReal Y A = (Y * H).trace.re := by
    unfold relativeEntropyReal
    change (Y * (matLog Y - matLog A)).trace.re = (Y * H).trace.re
    rw [hlogY, add_sub_cancel_right]
  linarith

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
  have hHL (k : κ) : (H + matLog (A k)).IsHermitian :=
    hH.add (cfc_predicate Real.log (A k))
  have hYpd (k : κ) : (Y k).PosDef := posDef_matExp (hHL k)
  let Ybar := ∑ k, w k • Y k
  let Abar := ∑ k, w k • A k
  have hYbar : Ybar.PosSemidef := posSemidef_sum _ fun k _ ↦ (hYpd k).posSemidef.smul (hw k)
  have hAbar : Abar.PosDef :=
    posDef_finset_sum_smul w hw (by linarith) A hA
  have hconv := relativeEntropy_sum_smul_le w hw Y A (fun k ↦ (hYpd k).posSemidef)
    (fun k ↦ (hA k).posSemidef)
  rw [relativeEntropy_posDef_eq hAbar] at hconv
  have hconvR : relativeEntropyReal Ybar Abar ≤ ∑ k, w k * relativeEntropyReal (Y k) (A k) := by
    have hrhs : (∑ k, (w k : WithTop ℝ) * relativeEntropy (Y k) (A k)) =
        ((∑ k, w k * relativeEntropyReal (Y k) (A k) : ℝ) : WithTop ℝ) := by
      rw [WithTop.coe_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [relativeEntropy_posDef_eq (hA k), WithTop.coe_mul]
    rw [hrhs, WithTop.coe_le_coe] at hconv
    exact hconv
  have hlin1 : (Ybar * H).trace.re = ∑ k, w k * (Y k * H).trace.re := by
    simp only [Ybar, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  have hlin2 : Ybar.trace.re = ∑ k, w k * (Y k).trace.re := by
    simp only [Ybar, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  have hLHS : ∑ k, w k * (Y k).trace.re =
      (Ybar * H).trace.re + Ybar.trace.re - ∑ k, w k * relativeEntropyReal (Y k) (A k) := by
    rw [hlin1, hlin2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have heq := gibbs_variational_eq hH (hA k)
    dsimp only at heq
    rw [relativeEntropy_posDef_eq (hA k), ← WithTop.coe_add, WithTop.coe_eq_coe] at heq
    have hscaled := congrArg (w k * ·) heq
    linarith
  have hgibbs := gibbs_variational_le hH hAbar hYbar
  rw [relativeEntropy_posDef_eq hAbar, ← WithTop.coe_add, WithTop.coe_le_coe] at hgibbs
  linarith

/-- Trace monotonicity of `matExp`: if `H₁ ⪯ H₂`, then `\Tr \exp H₁ ≤ \Tr \exp H₂`. -/
theorem trace_matExp_mono {H₁ H₂ : Matrix ι ι ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hle : (H₂ - H₁).PosSemidef) : (matExp H₁).trace.re ≤ (matExp H₂).trace.re := by
  have h1pd : (1 : Matrix ι ι ℂ).PosDef := Matrix.PosDef.one
  have hlog1 : matLog (1 : Matrix ι ι ℂ) = 0 := by
    have h0 : matExp (0 : Matrix ι ι ℂ) = 1 := by
      have := matExp_real_smul_one (ι := ι) 0
      simpa using this
    rw [← h0, matLog_matExp Matrix.isHermitian_zero]
  have heq := gibbs_variational_eq hH₁ h1pd
  dsimp only at heq
  rw [hlog1, add_zero, relativeEntropy_posDef_eq h1pd, ← WithTop.coe_add,
    WithTop.coe_eq_coe] at heq
  have hgibbs := gibbs_variational_le hH₂ h1pd (posDef_matExp hH₁).posSemidef
  rw [hlog1, add_zero, relativeEntropy_posDef_eq h1pd, ← WithTop.coe_add,
    WithTop.coe_le_coe] at hgibbs
  have htr_diff : 0 ≤ (matExp H₁ * (H₂ - H₁)).trace.re :=
    (Complex.nonneg_iff.mp ((posDef_matExp hH₁).posSemidef.trace_mul_nonneg hle)).1
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at htr_diff
  linarith

/-! ### Operator monotonicity of `matLog` -/

/-- Spectral quadratic form of `(t + 1)⁻¹ I - (t I + X)⁻¹` for positive definite `X` and `t ≥ 0`. -/
private theorem quadForm_resolvent_eq {X : Matrix ι ι ℂ} (hX : X.PosDef) (v : ι → ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    (star v ⬝ᵥ (((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) -
      (t • (1 : Matrix ι ι ℂ) + X)⁻¹) *ᵥ v).re =
    ∑ i, Complex.normSq (((hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) i) *
      ((t + 1)⁻¹ - (t + hX.isHermitian.eigenvalues i)⁻¹) := by
  have hinv : (t • (1 : Matrix ι ι ℂ) + X)⁻¹ = cfc (fun x : ℝ ↦ (t + x)⁻¹) X := by
    have htX : t • (1 : Matrix ι ι ℂ) + X = cfc (fun x : ℝ ↦ t + x) X := by
      simpa only [one_mul, one_smul] using (hX.isHermitian.cfc_affine t 1).symm
    rw [htX]
    exact hX.isHermitian.inv_cfc fun i ↦
      (add_pos_of_nonneg_of_pos ht (hX.eigenvalues_pos i)).ne'
  have hres : ((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) - (t • (1 : Matrix ι ι ℂ) + X)⁻¹ =
      cfc (fun x : ℝ ↦ (t + 1)⁻¹ - (t + x)⁻¹) X := by
    rw [hinv, cfc_sub (fun _ : ℝ ↦ (t + 1)⁻¹) (fun x : ℝ ↦ (t + x)⁻¹) X
      (continuousOn_spectrum_matrix X _) (continuousOn_spectrum_matrix X _),
      cfc_const (t + 1)⁻¹ X (ha := hX.isHermitian.isSelfAdjoint),
      Algebra.algebraMap_eq_smul_one]
  rw [hres]
  exact quadForm_cfc_re hX.isHermitian _ v

private theorem continuousOn_inv_add_sub_inv_add {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    ContinuousOn (fun t : ℝ ↦ (t + 1)⁻¹ - (t + a)⁻¹) (Set.uIcc 0 R) := by
  rw [Set.uIcc_of_le hR]
  exact ((continuous_id.add continuous_const).continuousOn.inv₀ fun t (ht : t ∈ Set.Icc 0 R) ↦
    (add_pos_of_nonneg_of_pos ht.1 zero_lt_one).ne').sub
    ((continuous_id.add continuous_const).continuousOn.inv₀ fun t (ht : t ∈ Set.Icc 0 R) ↦
      (add_pos_of_nonneg_of_pos ht.1 ha).ne')

private theorem intervalIntegral_inv_add_sub_inv_add {a R : ℝ} (ha : 0 < a) (hR : 0 ≤ R) :
    ∫ t in (0 : ℝ)..R, ((t + 1)⁻¹ - (t + a)⁻¹) = Real.log a + Real.log ((R + 1) / (R + a)) := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt (fun s ↦ Real.log (s + 1) - Real.log (s + a)) ((t + 1)⁻¹ - (t + a)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hR] at ht
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (s + 1)) (t + 1)⁻¹ t := by
      simpa only [one_div, id_eq] using ((hasDerivAt_id t).add_const (1 : ℝ)).log
        (add_pos_of_nonneg_of_pos ht.1 zero_lt_one).ne'
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (s + a)) (t + a)⁻¹ t := by
      simpa only [one_div, id_eq] using ((hasDerivAt_id t).add_const a).log
        (add_pos_of_nonneg_of_pos ht.1 ha).ne'
    exact h1.sub h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuousOn_inv_add_sub_inv_add ha hR).intervalIntegrable,
    zero_add, zero_add, Real.log_one, zero_sub, Real.log_div (by linarith) (by linarith)]
  ring

private theorem tendsto_integral_resolvent_quadForm {X : Matrix ι ι ℂ} (hX : X.PosDef)
    (v : ι → ℂ) :
    Filter.Tendsto
      (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R,
        (star v ⬝ᵥ (((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) -
          (t • (1 : Matrix ι ι ℂ) + X)⁻¹) *ᵥ v).re)
      Filter.atTop (nhds (star v ⬝ᵥ matLog X *ᵥ v).re) := by
  let c (i : ι) : ℝ :=
    Complex.normSq (((hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) i)
  have hint_eq : ∀ R : ℝ, 0 ≤ R →
      (∫ t in (0 : ℝ)..R,
        (star v ⬝ᵥ (((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) -
          (t • (1 : Matrix ι ι ℂ) + X)⁻¹) *ᵥ v).re) =
      ∑ i, c i * (Real.log (hX.isHermitian.eigenvalues i) +
        Real.log ((R + 1) / (R + hX.isHermitian.eigenvalues i))) := by
    intro R hR
    rw [intervalIntegral.integral_congr fun t ht ↦
        quadForm_resolvent_eq hX v (Set.uIcc_of_le hR ▸ ht).1,
      intervalIntegral.integral_finsetSum fun i _ ↦
        ((continuousOn_inv_add_sub_inv_add (hX.eigenvalues_pos i) hR).intervalIntegrable.const_mul
          (c i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_inv_add_sub_inv_add (hX.eigenvalues_pos i) hR]
  have hlim_sum : Filter.Tendsto
      (fun R : ℝ ↦ ∑ i, c i * (Real.log (hX.isHermitian.eigenvalues i) +
        Real.log ((R + 1) / (R + hX.isHermitian.eigenvalues i))))
      Filter.atTop (nhds (∑ i, c i * Real.log (hX.isHermitian.eigenvalues i))) := by
    refine tendsto_finsetSum Finset.univ fun i _ ↦ ?_
    have hfrac : Filter.Tendsto (fun R : ℝ ↦ (R + 1) / (R + hX.isHermitian.eigenvalues i))
        Filter.atTop (nhds 1) := by
      have hrew : (fun R : ℝ ↦ (R + 1) / (R + hX.isHermitian.eigenvalues i)) =ᶠ[Filter.atTop]
          (fun R : ℝ ↦ (1 + R⁻¹) / (1 + hX.isHermitian.eigenvalues i * R⁻¹)) := by
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
        field_simp [hR.ne']
      have hdiv : Filter.Tendsto
          (fun R : ℝ ↦ (1 + R⁻¹) / (1 + hX.isHermitian.eigenvalues i * R⁻¹))
          Filter.atTop (nhds ((1 + 0) / (1 + hX.isHermitian.eigenvalues i * 0))) :=
        (tendsto_const_nhds.add tendsto_inv_atTop_zero).div
          (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)) (by norm_num)
      exact Filter.Tendsto.congr' hrew.symm (by simpa only [add_zero, mul_zero, div_one] using hdiv)
    simpa using tendsto_const_nhds.mul
      (tendsto_const_nhds.add ((Real.continuousAt_log one_ne_zero).tendsto.comp hfrac))
  rw [matLog_eq_cfc, quadForm_cfc_re hX.isHermitian Real.log v]
  refine hlim_sum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
  exact (hint_eq R hR).symm

/-- Operator monotonicity of `matLog`: if `0 ≺ A ⪯ B`, then `\log A ⪯ \log B`. -/
theorem matLog_mono {A B : Matrix ι ι ℂ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : (B - A).PosSemidef) : (matLog B - matLog A).PosSemidef := by
  have hBh : (matLog B).IsHermitian := cfc_predicate Real.log B
  have hAh : (matLog A).IsHermitian := cfc_predicate Real.log A
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hBh.sub hAh, fun v ↦ ?_⟩
  rw [Complex.nonneg_iff]
  have him : (star v ⬝ᵥ (matLog B - matLog A) *ᵥ v).im = 0 := by
    have hconj := congrArg Complex.im ((hBh.sub hAh).star_dotProduct_mulVec_comm v v)
    simp only [Complex.star_def, Complex.conj_im] at hconj
    linarith
  refine ⟨?_, him.symm⟩
  have hle_int : ∀ᶠ R : ℝ in Filter.atTop,
      (∫ t in (0 : ℝ)..R,
        (star v ⬝ᵥ (((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) -
          (t • (1 : Matrix ι ι ℂ) + A)⁻¹) *ᵥ v).re) ≤
      (∫ t in (0 : ℝ)..R,
        (star v ⬝ᵥ (((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) -
          (t • (1 : Matrix ι ι ℂ) + B)⁻¹) *ᵥ v).re) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    have hpt : ∀ t ∈ Set.uIcc (0 : ℝ) R,
        (star v ⬝ᵥ (((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) -
          (t • (1 : Matrix ι ι ℂ) + A)⁻¹) *ᵥ v).re ≤
        (star v ⬝ᵥ (((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) -
          (t • (1 : Matrix ι ι ℂ) + B)⁻¹) *ᵥ v).re := by
      intro t ht
      rw [Set.uIcc_of_le hR] at ht
      have htA : (t • (1 : Matrix ι ι ℂ) + A).PosDef :=
        add_comm (t • (1 : Matrix ι ι ℂ)) A ▸ hA.add_posSemidef (Matrix.PosSemidef.one.smul ht.1)
      have htAB : ((t • (1 : Matrix ι ι ℂ) + B) - (t • (1 : Matrix ι ι ℂ) + A)).PosSemidef := by
        simpa [add_sub_add_left_eq_sub] using hAB
      have hanti := (Matrix.le_iff.mp (inv_le_inv_of_le htA
        (Matrix.le_iff.mpr htAB))).re_dotProduct_nonneg v
      simp only [RCLike.re_to_complex, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
        at hanti ⊢
      linarith
    have hint (X : Matrix ι ι ℂ) (hX : X.PosDef) :
        IntervalIntegrable (fun t : ℝ ↦
          (star v ⬝ᵥ (((t + 1)⁻¹ : ℝ) • (1 : Matrix ι ι ℂ) -
            (t • (1 : Matrix ι ι ℂ) + X)⁻¹) *ᵥ v).re) volume 0 R := by
      have hcont : ContinuousOn (fun t : ℝ ↦
          ∑ i, Complex.normSq (((hX.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ *ᵥ v) i) *
            ((t + 1)⁻¹ - (t + hX.isHermitian.eigenvalues i)⁻¹)) (Set.uIcc 0 R) :=
        continuousOn_finsetSum Finset.univ fun i _ ↦
          continuousOn_const.mul (continuousOn_inv_add_sub_inv_add (hX.eigenvalues_pos i) hR)
      refine hcont.intervalIntegrable.congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le hR] at ht
      exact (quadForm_resolvent_eq hX v ht.1.le).symm
    exact intervalIntegral.integral_mono_on hR (hint A hA) (hint B hB) (fun t ht ↦
      hpt t (by rwa [Set.uIcc_of_le hR]))
  have hle_fin := le_of_tendsto_of_tendsto
    (tendsto_integral_resolvent_quadForm hA v) (tendsto_integral_resolvent_quadForm hB v) hle_int
  simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  linarith

end Cslib.Probability
