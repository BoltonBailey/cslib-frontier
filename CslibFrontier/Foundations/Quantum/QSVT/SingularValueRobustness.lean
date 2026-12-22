/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.Hadamard
public import CslibFrontier.Foundations.Quantum.QSVT.BlockEncoding
public import CslibFrontier.Foundations.Quantum.QSVT.QSPPolynomials
public import CslibFrontier.Foundations.Quantum.QSVT.SingularValueTransformation
public import Mathlib.LinearAlgebra.UnitaryGroup
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.Quantum.QSVT.QuantumSignalProcessing
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robustness and Uniform Real-Polynomial QSVT

This module formalizes robustness of singular value transformations with respect to operator-norm
perturbations (**Lemma 22** of [GilyenSuLowWiebe2019], pp. 23–24) via LCU mixing (`lcuUnitary`) and
a 2×2 rotation (`twoRot`), its rectangular generalization `l2_opNorm_svTransform_sub_le_sqrt`,
deterministic QSVT block encoding `IsBlockEncoding.svTransform_of_qspReflect`, and real-polynomial
QSVT (`exists_svTransform_of_real`, Corollary 18, p. 19).

## Main definitions

* `Cslib.Quantum.QSVT.qspRealBlockUnitary`: Hadamard LCU block encoding mixing `altPhaseSeq` over
  `Φ` and `-Φ` ([GilyenSuLowWiebe2019], Corollary 18, p. 19).

## Main results

* `Cslib.Quantum.QSVT.l2_opNorm_svTransform_sub_le_sqrt`: perturbation bound
  `‖f^{(SV)}(A) - f^{(SV)}(Ã)‖ ≤ 4 d √‖A - Ã‖` for rectangular contractions
  ([GilyenSuLowWiebe2019], Lemma 22, pp. 23–24).
* `Cslib.Quantum.QSVT.IsBlockEncoding.svTransform_of_qspReflect`: deterministic QSVT block-encoding
  error transfer from a known `qspReflect` phase sequence.
* `Cslib.Quantum.QSVT.exists_svTransform_of_real`: uniform real-polynomial QSVT block encoding
  ([GilyenSuLowWiebe2019], Corollary 18 and Lemma 22, pp. 19, 23–24).

## References

* [A. Gilyén, Y. Su, G. H. Low, N. Wiebe, *Quantum singular value transformation and beyond:
  exponential improvements for quantum matrix arithmetics*][GilyenSuLowWiebe2019], §3.2–§3.3.
-/

@[expose] public section

namespace Cslib.Quantum.QSVT

open Matrix Finset
open scoped BigOperators Kronecker Matrix.Norms.L2Operator

/-! ### Real-Polynomial QSVT Block Unitary -/

section RealBlockUnitary

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- Unitary `(1, Bool × κ, (false, k₀))`-block-encoding real-polynomial QSVT by Hadamard LCU over
`Φ` and `-Φ` ([GilyenSuLowWiebe2019], Corollary 18, p. 19). -/
noncomputable def qspRealBlockUnitary (U : Matrix (κ × ι) (κ × ι) ℂ) (k₀ : κ) {d : ℕ}
    (Φ : Fin d → ℝ) : Matrix ((Bool × κ) × ι) ((Bool × κ) × ι) ℂ :=
  let P₀ := OrthogonalProj.ancilla (ι := ι) k₀
  lcuUnitary Cslib.Quantum.Gate.hadamardMatrix Cslib.Quantum.Gate.hadamardMatrix
    fun b : Bool => altPhaseSeq U P₀ P₀ (if b then -Φ else Φ)

theorem qspRealBlockUnitary_mem_unitaryGroup {U : Matrix (κ × ι) (κ × ι) ℂ}
    (hU : U ∈ unitaryGroup (κ × ι) ℂ) (k₀ : κ) {d : ℕ} (Φ : Fin d → ℝ) :
    qspRealBlockUnitary U k₀ Φ ∈ unitaryGroup ((Bool × κ) × ι) ℂ :=
  lcuUnitary_mem_unitaryGroup Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
    Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup fun _ =>
    altPhaseSeq_mem_unitaryGroup hU _ _ _

end RealBlockUnitary

/-! ### Robustness of Singular Value Transformation (`Lemma 22`) -/

section Robustness

private noncomputable def twoRot (ε : ℝ) : Matrix Bool Bool ℂ := fun i j =>
  if i = j then (Real.sqrt (1 / (1 + ε)) : ℂ)
  else if i then (Real.sqrt (ε / (1 + ε)) : ℂ)
  else -(Real.sqrt (ε / (1 + ε)) : ℂ)

private lemma twoRot_mem_unitaryGroup {ε : ℝ} (hε : 0 ≤ ε) :
    twoRot ε ∈ unitaryGroup Bool ℂ := by
  have hden : 0 < 1 + ε := by linarith
  have hcsC : (Real.sqrt (1 / (1 + ε)) : ℂ) ^ 2 + (Real.sqrt (ε / (1 + ε)) : ℂ) ^ 2 = 1 := by
    norm_cast
    rw [Real.sq_sqrt (div_nonneg zero_le_one hden.le), Real.sq_sqrt (div_nonneg hε hden.le)]
    field_simp
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [twoRot, Matrix.mul_apply, Fintype.sum_bool, conjTranspose_apply, Matrix.one_apply,
      ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, Complex.star_def, Complex.conj_ofReal,
      map_neg]
  · linear_combination hcsC
  · ring
  · ring
  · linear_combination hcsC

private lemma l2_opNorm_twoRot_sub_one_le {ε : ℝ} (hε : 0 ≤ ε) :
    ‖twoRot ε - 1‖ ≤ Real.sqrt ε := by
  have hden : 0 < 1 + ε := by linarith
  set c := Real.sqrt (1 / (1 + ε))
  set s := Real.sqrt (ε / (1 + ε))
  have hc1 : c ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hden).mpr (by linarith))
  have hcsC : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by
    norm_cast
    rw [Real.sq_sqrt (div_nonneg zero_le_one hden.le), Real.sq_sqrt (div_nonneg hε hden.le)]
    field_simp
  have hprod : (twoRot ε - 1)ᴴ * (twoRot ε - 1) = ((2 - 2 * c : ℝ) : ℂ) • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [twoRot, Matrix.mul_apply, Fintype.sum_bool, conjTranspose_apply, Matrix.sub_apply,
        Matrix.one_apply, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, Complex.star_def,
        Complex.conj_ofReal, map_sub, map_one, map_neg, map_zero, sub_zero,
        Matrix.smul_apply, smul_eq_mul, mul_zero, mul_one, mul_neg, neg_mul, neg_neg] <;>
      push_cast
    · linear_combination hcsC
    · ring
    · ring
    · linear_combination hcsC
  have h2c : 2 - 2 * c ≤ ε := by
    by_cases h2 : 2 ≤ ε
    · have : 0 ≤ c := Real.sqrt_nonneg _; linarith
    · have h1ε : 0 ≤ 1 - ε / 2 := by linarith
      have h3 : 0 ≤ 3 - ε := by linarith
      have hsq : (1 - ε / 2) ^ 2 ≤ 1 / (1 + ε) := by
        rw [le_div_iff₀ hden]
        have hpoly : (1 - ε / 2) ^ 2 * (1 + ε) = 1 - ε ^ 2 * (3 - ε) / 4 := by ring
        have hrem : 0 ≤ ε ^ 2 * (3 - ε) / 4 := by positivity
        linarith
      linarith [Real.le_sqrt_of_sq_le hsq]
  have hsq : ‖twoRot ε - 1‖ ^ 2 ≤ ε := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, hprod, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
    have h1 : ‖(1 : Matrix Bool Bool ℂ)‖ ≤ 1 :=
      Cslib.ForMathlib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup (Submonoid.one_mem _)
    exact ((mul_le_mul_of_nonneg_left h1 (by linarith)).trans_eq (mul_one _)).trans h2c
  exact Real.le_sqrt_of_sq_le hsq

private lemma l2_opNorm_lcuUnitary_twoRot_sub_le {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] (V : Bool → Matrix (κ × ι) (κ × ι) ℂ)
    (hV : ∀ g, V g ∈ unitaryGroup (κ × ι) ℂ) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖lcuUnitary (twoRot ε) (twoRot ε) V - lcuUnitary 1 1 V‖ ≤ 2 * Real.sqrt ε := by
  let R := twoRot ε; let S := lcuSelect V
  let e := Equiv.prodAssoc Bool κ ι
  have hS : ‖S‖ ≤ 1 :=
    Cslib.ForMathlib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup (lcuSelect_mem_unitaryGroup hV)
  have hR1 : ‖R ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ)‖ ≤ 1 :=
    (Matrix.l2_opNorm_kronecker_one_le R).trans
      (Cslib.ForMathlib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup (twoRot_mem_unitaryGroup hε))
  have hI1 : ‖(1 : Matrix Bool Bool ℂ)ᴴ ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ)‖ ≤ 1 := by
    rw [conjTranspose_one]
    exact (Matrix.l2_opNorm_kronecker_one_le _).trans
      (Cslib.ForMathlib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup (Submonoid.one_mem _))
  have hsubR : ∀ X Y : Matrix Bool Bool ℂ,
      (X - Y) ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ) = X ⊗ₖ 1 - Y ⊗ₖ 1 := fun X Y => by
    ext ⟨a, b⟩ ⟨c, d⟩; simp [sub_mul]
  have hdiffR : ‖R ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ) - 1 ⊗ₖ 1‖ ≤ Real.sqrt ε := by
    rw [← hsubR R 1]
    exact (Matrix.l2_opNorm_kronecker_one_le (R - 1)).trans (l2_opNorm_twoRot_sub_one_le hε)
  have hdiffRh : ‖Rᴴ ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ) - 1ᴴ ⊗ₖ 1‖ ≤ Real.sqrt ε := by
    rw [← hsubR Rᴴ 1ᴴ, ← conjTranspose_sub]
    exact (Matrix.l2_opNorm_kronecker_one_le (R - 1)ᴴ).trans
      (by rw [l2_opNorm_conjTranspose]; exact l2_opNorm_twoRot_sub_one_le hε)
  have hsubm : lcuUnitary (twoRot ε) (twoRot ε) V - lcuUnitary 1 1 V =
      (((Rᴴ ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ) - 1ᴴ ⊗ₖ 1) * S * (R ⊗ₖ 1)) +
        (((1 : Matrix Bool Bool ℂ)ᴴ ⊗ₖ 1) * S * (R ⊗ₖ 1 - 1 ⊗ₖ 1))).submatrix e e := by
    have hrw :
        (Rᴴ ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ)) * S * (R ⊗ₖ 1) -
          ((1 : Matrix Bool Bool ℂ)ᴴ ⊗ₖ 1) * S * (1 ⊗ₖ 1) =
        ((Rᴴ ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ) - 1ᴴ ⊗ₖ 1) * S * (R ⊗ₖ 1)) +
          (((1 : Matrix Bool Bool ℂ)ᴴ ⊗ₖ 1) * S * (R ⊗ₖ 1 - 1 ⊗ₖ 1)) := by
      noncomm_ring
    ext p q
    simpa only [lcuUnitary, reindex_apply, Equiv.symm_symm, submatrix_apply, Matrix.sub_apply,
      R, S, e] using congrFun (congrFun hrw (e p)) (e q)
  rw [hsubm, Matrix.l2_opNorm_submatrix_equiv]
  have hm : ∀ (A B C : Matrix (Bool × (κ × ι)) (Bool × (κ × ι)) ℂ) (a b c : ℝ),
      ‖A‖ ≤ a → ‖B‖ ≤ b → ‖C‖ ≤ c → 0 ≤ b → 0 ≤ c → ‖A * B * C‖ ≤ a * b * c :=
    fun A B C a b c ha hb hc hb0 hc0 => (l2_opNorm_mul _ _).trans
      (mul_le_mul ((l2_opNorm_mul _ _).trans (mul_le_mul ha hb (norm_nonneg _)
        ((norm_nonneg _).trans ha))) hc (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans ha)
        hb0))
  have h1 := hm _ _ _ _ _ _ hdiffRh hS hR1 zero_le_one zero_le_one
  have h2 := hm _ _ _ _ _ _ hI1 hS hdiffR zero_le_one (Real.sqrt_nonneg _)
  linarith [norm_add_le ((Rᴴ ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ) - 1ᴴ ⊗ₖ 1) * S * (R ⊗ₖ 1))
    (((1 : Matrix Bool Bool ℂ)ᴴ ⊗ₖ (1 : Matrix (κ × ι) (κ × ι) ℂ)) * S * (R ⊗ₖ 1 - 1 ⊗ₖ 1))]

private lemma svTransform_step_le_sqrt_of_qspReflect {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (P : Polynomial ℂ) (Φ : Fin d → ℝ)
    (hΦ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ))
    {A Δ : Matrix ι ι ℂ} (hA : ‖A‖ ≤ 1) (hΔ : ‖Δ‖ ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    let M := ((1 / (1 + ε) : ℝ) : ℂ) • A + ((ε / (1 + ε) : ℝ) : ℂ) • Δ
    (Odd d → ‖svTransformOdd (fun x => P.eval (x : ℂ)) A -
        svTransformOdd (fun x => P.eval (x : ℂ)) M‖ ≤ 2 * (d : ℝ) * Real.sqrt ε) ∧
    (Even d → ‖svTransformEven (fun x => P.eval (x : ℂ)) A -
        svTransformEven (fun x => P.eval (x : ℂ)) M‖ ≤ 2 * (d : ℝ) * Real.sqrt ε) := by
  let V : Bool → Matrix (Bool × ι) (Bool × ι) ℂ := fun b => halmosUnitary (if b then Δ else A) 1
  have hV : ∀ g, V g ∈ unitaryGroup (Bool × ι) ℂ := fun g =>
    halmosUnitary_mem_unitaryGroup (by cases g <;> simp [hA, hΔ])
  let U₀ := lcuUnitary 1 1 V; let U₁ := lcuUnitary (twoRot ε) (twoRot ε) V
  have hU₀ := lcuUnitary_mem_unitaryGroup (Submonoid.one_mem _) (Submonoid.one_mem _) hV
  have hU₁ :=
    lcuUnitary_mem_unitaryGroup (twoRot_mem_unitaryGroup hε) (twoRot_mem_unitaryGroup hε) hV
  have hblk0 : blockExtract (false, false) U₀ = A := by
    rw [blockExtract_lcuUnitary, Fintype.sum_bool]
    simp [V, blockExtract_halmosUnitary_of_ne_zero A one_ne_zero]
  have hden : 0 < 1 + ε := by linarith
  have hblk1 : blockExtract (false, false) U₁ =
      ((1 / (1 + ε) : ℝ) : ℂ) • A + ((ε / (1 + ε) : ℝ) : ℂ) • Δ := by
    rw [blockExtract_lcuUnitary, Fintype.sum_bool]
    simp only [V, twoRot, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
      blockExtract_halmosUnitary_of_ne_zero _ one_ne_zero, Complex.ofReal_one, inv_one, one_smul,
      Complex.star_def, Complex.conj_ofReal]
    rw [add_comm]
    congr 1
    · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg zero_le_one hden.le)]
    · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg hε hden.le)]
  let P₀ := OrthogonalProj.ancilla (ι := ι) (false, false)
  have hbound : ‖blockExtract (false, false) (altPhaseSeq U₀ P₀ P₀ Φ) -
      blockExtract (false, false) (altPhaseSeq U₁ P₀ P₀ Φ)‖ ≤ 2 * (d : ℝ) * Real.sqrt ε := by
    rw [show blockExtract (false, false) (altPhaseSeq U₀ P₀ P₀ Φ) -
        blockExtract (false, false) (altPhaseSeq U₁ P₀ P₀ Φ) =
        blockExtract (false, false) (altPhaseSeq U₀ P₀ P₀ Φ - altPhaseSeq U₁ P₀ P₀ Φ) by
      ext i j; simp [blockExtract_apply]]
    calc ‖blockExtract (false, false) (altPhaseSeq U₀ P₀ P₀ Φ - altPhaseSeq U₁ P₀ P₀ Φ)‖
        ≤ ‖altPhaseSeq U₀ P₀ P₀ Φ - altPhaseSeq U₁ P₀ P₀ Φ‖ := l2_opNorm_blockExtract_le _ _
      _ ≤ (d : ℝ) * ‖U₀ - U₁‖ := l2_opNorm_altPhaseSeq_sub_le hU₀ hU₁ P₀ P₀ Φ
      _ ≤ (d : ℝ) * (2 * Real.sqrt ε) := by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_left (l2_opNorm_lcuUnitary_twoRot_sub_le V hV hε)
            (Nat.cast_nonneg _)
      _ = 2 * (d : ℝ) * Real.sqrt ε := by ring
  have hstep : ∀ T : Matrix ι ι ℂ → Matrix ι ι ℂ,
      (∀ W, W ∈ unitaryGroup ((Bool × Bool) × ι) ℂ →
        blockExtract (false, false) (altPhaseSeq W P₀ P₀ Φ) = T (blockExtract (false, false) W)) →
      ‖T A - T (((1 / (1 + ε) : ℝ) : ℂ) • A + ((ε / (1 + ε) : ℝ) : ℂ) • Δ)‖ ≤
        2 * (d : ℝ) * Real.sqrt ε := fun T hT => by
    rw [← hblk1, ← hblk0, ← hT U₀ hU₀, ← hT U₁ hU₁]; exact hbound
  exact ⟨fun hd => hstep _ fun W hW => blockExtract_altPhaseSeq_odd hW _ hd P Φ hΦ,
    fun hd => hstep _ fun W hW => blockExtract_altPhaseSeq_even hW _ hd P Φ hΦ⟩

private lemma svTransform_sub_le_sqrt_of_qspReflect {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (P : Polynomial ℂ) (Φ : Fin d → ℝ)
    (hΦ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ))
    {A Atilde : Matrix ι ι ℂ} (hA : ‖A‖ ≤ 1) (hAtilde : ‖Atilde‖ ≤ 1) :
    (Odd d →
      ‖svTransformOdd (fun x => P.eval (x : ℂ)) A -
        svTransformOdd (fun x => P.eval (x : ℂ)) Atilde‖ ≤
        4 * (d : ℝ) * Real.sqrt ‖A - Atilde‖) ∧
    (Even d →
      ‖svTransformEven (fun x => P.eval (x : ℂ)) A -
        svTransformEven (fun x => P.eval (x : ℂ)) Atilde‖ ≤
        4 * (d : ℝ) * Real.sqrt ‖A - Atilde‖) := by
  by_cases hEq : A = Atilde
  · subst hEq; constructor <;> intro _ <;> simp only [sub_self, norm_zero, Real.sqrt_zero, mul_zero,
      le_rfl]
  · set ε := ‖A - Atilde‖ / 2
    have hδpos : 0 < ‖A - Atilde‖ := norm_sub_pos_iff.mpr hEq
    have hε : 0 < ε := half_pos hδpos
    let Δ₁ := ((ε⁻¹ : ℝ) : ℂ) • (((1 / 2 : ℝ) : ℂ) • (Atilde - A))
    let Δ₂ := ((ε⁻¹ : ℝ) : ℂ) • (((1 / 2 : ℝ) : ℂ) • (A - Atilde))
    have hΔ₁ : ‖Δ₁‖ ≤ 1 := by
      dsimp only [Δ₁]
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hε.le), Real.norm_of_nonneg (by positivity),
        norm_sub_rev]
      exact le_of_eq (by dsimp only [ε]; field_simp)
    have hΔ₂ : ‖Δ₂‖ ≤ 1 := by
      dsimp only [Δ₂]
      rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hε.le), Real.norm_of_nonneg (by positivity)]
      exact le_of_eq (by dsimp only [ε]; field_simp)
    have hmid : ((1 / (1 + ε) : ℝ) : ℂ) • A + ((ε / (1 + ε) : ℝ) : ℂ) • Δ₁ =
        ((1 / (1 + ε) : ℝ) : ℂ) • Atilde + ((ε / (1 + ε) : ℝ) : ℂ) • Δ₂ := by
      ext i j
      simp only [Δ₁, Δ₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
      push_cast; field_simp; ring
    have hS₁ := svTransform_step_le_sqrt_of_qspReflect P Φ hΦ hA hΔ₁ hε.le
    have hS₂ := svTransform_step_le_sqrt_of_qspReflect P Φ hΦ hAtilde hΔ₂ hε.le
    have hsqrt : Real.sqrt ε ≤ Real.sqrt ‖A - Atilde‖ :=
      Real.sqrt_le_sqrt (half_le_self (norm_nonneg _))
    have htri : ∀ (X Y Z : Matrix ι ι ℂ), ‖X - Z‖ ≤ 2 * (d : ℝ) * Real.sqrt ε →
        ‖Y - Z‖ ≤ 2 * (d : ℝ) * Real.sqrt ε →
        ‖X - Y‖ ≤ 4 * (d : ℝ) * Real.sqrt ‖A - Atilde‖ :=
      fun X Y Z hXZ hYZ =>
        calc ‖X - Y‖ = ‖(X - Z) - (Y - Z)‖ := by rw [sub_sub_sub_cancel_right]
          _ ≤ ‖X - Z‖ + ‖Y - Z‖ := norm_sub_le _ _
          _ ≤ 2 * (d : ℝ) * Real.sqrt ε + 2 * (d : ℝ) * Real.sqrt ε := add_le_add hXZ hYZ
          _ = 4 * (d : ℝ) * Real.sqrt ε := by ring
          _ ≤ 4 * (d : ℝ) * Real.sqrt ‖A - Atilde‖ :=
              mul_le_mul_of_nonneg_left hsqrt (by positivity)
    exact ⟨fun hd => htri _ _ _ (hS₁.1 hd) (by rw [hmid]; exact hS₂.1 hd),
      fun hd => htri _ _ _ (hS₁.2 hd) (by rw [hmid]; exact hS₂.2 hd)⟩

private lemma l2_opNorm_fromBlocks_zero_topRight {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) :
    ‖Matrix.fromBlocks (0 : Matrix m m ℂ) A (0 : Matrix n m ℂ) (0 : Matrix n n ℂ)‖ ≤ ‖A‖ := by
  let B := Matrix.fromBlocks (0 : Matrix m m ℂ) A (0 : Matrix n m ℂ) (0 : Matrix n n ℂ)
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  have hx : ∀ i : m,
      ((toEuclideanLin B x).ofLp (Sum.inl i)) = (A *ᵥ (x.ofLp ∘ Sum.inr)) i := fun i => by
    change (B *ᵥ x.ofLp) (Sum.inl i) = _
    simp only [B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
      Function.comp_apply]
  have hy : ∀ j : n, ((toEuclideanLin B x).ofLp (Sum.inr j)) = 0 := fun j => by
    change (B *ᵥ x.ofLp) (Sum.inr j) = 0
    simp [B, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  let y : EuclideanSpace ℂ n := WithLp.toLp 2 (x.ofLp ∘ Sum.inr)
  have hnorm_y : ‖y‖ ≤ ‖x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hmul : ‖Matrix.toEuclideanLin A y‖ ≤ ‖A‖ * ‖x‖ := by
    have hAop : ‖(Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A y‖ ≤ ‖A‖ * ‖y‖ := by
      rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.le_opNorm _ y
    exact hAop.trans (mul_le_mul_of_nonneg_left hnorm_y (norm_nonneg _))
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
    EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  calc (∑ i : m, ‖(toEuclideanLin B x).ofLp (Sum.inl i)‖ ^ 2) +
        ∑ j : n, ‖(toEuclideanLin B x).ofLp (Sum.inr j)‖ ^ 2
      = ∑ i : m, ‖(A *ᵥ y.ofLp) i‖ ^ 2 := by simp [hx, hy, y]
    _ = ‖Matrix.toEuclideanLin A y‖ ^ 2 :=
        (EuclideanSpace.norm_sq_eq (Matrix.toEuclideanLin A y)).symm
    _ ≤ (‖A‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmul 2

private def inlEmb (m n : Type*) [DecidableEq m] [DecidableEq n] : Matrix (m ⊕ n) m ℂ :=
  fun p i => if p = Sum.inl i then 1 else 0

private def inrEmb (m n : Type*) [DecidableEq m] [DecidableEq n] : Matrix (m ⊕ n) n ℂ :=
  fun p j => if p = Sum.inr j then 1 else 0

private lemma inlEmb_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] : (inlEmb m n)ᴴ * inlEmb m n = 1 := by
  ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, inlEmb]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply, Ne.symm]

private lemma inrEmb_conjTranspose_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] : (inrEmb m n)ᴴ * inrEmb m n = 1 := by
  ext i j; simp only [Matrix.mul_apply, conjTranspose_apply, inrEmb]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply, Ne.symm]

private lemma inlEmb_mul_inrEmb_conjTranspose {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (X : Matrix m n ℂ) :
    inlEmb m n * X * (inrEmb m n)ᴴ =
      Matrix.fromBlocks (0 : Matrix m m ℂ) X (0 : Matrix n m ℂ) (0 : Matrix n n ℂ) := by
  ext p q
  rw [Matrix.mul_apply]
  cases p <;> cases q <;> simp [inlEmb, inrEmb, Matrix.mul_apply, conjTranspose_apply]

private lemma l2_opNorm_isometry_conj_sub_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq m] [DecidableEq n] {L : Matrix (m ⊕ n) m ℂ} {K : Matrix (m ⊕ n) n ℂ}
    (E : Matrix (m ⊕ n) p ℂ) (σ : p → m ⊕ n) (hσ : Function.Injective σ)
    (hE : ∀ Z : Matrix (m ⊕ n) (m ⊕ n) ℂ, Eᴴ * Z * K = Z.submatrix σ Sum.inr)
    {d : ℕ} {A Atilde : Matrix m n ℂ} (hdiff : ‖L * A * Kᴴ - L * Atilde * Kᴴ‖ ≤ ‖A - Atilde‖)
    {M₁ M₂ : Matrix p n ℂ} {N₁ N₂ : Matrix (m ⊕ n) (m ⊕ n) ℂ}
    (h1 : M₁ = Eᴴ * N₁ * K) (h2 : M₂ = Eᴴ * N₂ * K)
    (hb : ‖N₁ - N₂‖ ≤ 4 * (d : ℝ) * Real.sqrt ‖L * A * Kᴴ - L * Atilde * Kᴴ‖) :
    ‖M₁ - M₂‖ ≤ 4 * (d : ℝ) * Real.sqrt ‖A - Atilde‖ := by
  rw [h1, h2, ← Matrix.sub_mul, ← Matrix.mul_sub, hE]
  exact (Cslib.ForMathlib.Matrix.l2_opNorm_submatrix_le_of_injective hσ Sum.inr_injective _).trans
    (hb.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdiff) (by positivity)))

/-- Perturbation bound for QSVT (`‖f^{(SV)}(A) - f^{(SV)}(Ã)‖ ≤ 4 d √‖A - Ã‖`) on rectangular
matrices ([GilyenSuLowWiebe2019], Lemma 22, pp. 23–24). -/
theorem l2_opNorm_svTransform_sub_le_sqrt {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {d : ℕ} (P : Polynomial ℂ) (hP_deg : P.natDegree ≤ d) (hP_par : HasParity P d)
    (hP_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1)
    (hP_ge : ∀ x : ℝ, 1 ≤ |x| → 1 ≤ ‖P.eval (x : ℂ)‖)
    (hP_imag : Even d → ∀ x : ℝ, 1 ≤ ‖P.eval (Complex.I * (x : ℂ))‖)
    {A Atilde : Matrix m n ℂ} (hA : ‖A‖ ≤ 1) (hAtilde : ‖Atilde‖ ≤ 1) :
    (Odd d →
      ‖svTransformOdd (fun x => P.eval (x : ℂ)) A -
        svTransformOdd (fun x => P.eval (x : ℂ)) Atilde‖ ≤
        4 * (d : ℝ) * Real.sqrt ‖A - Atilde‖) ∧
    (Even d →
      ‖svTransformEven (fun x => P.eval (x : ℂ)) A -
        svTransformEven (fun x => P.eval (x : ℂ)) Atilde‖ ≤
        4 * (d : ℝ) * Real.sqrt ‖A - Atilde‖) := by
  classical
  by_cases hd0 : d = 0
  · subst hd0
    have hc : P = Polynomial.C (P.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.mp hP_deg)
    have hconst : ∀ X : Matrix m n ℂ,
        svTransformEven (fun _ : ℝ => P.coeff 0) X = P.coeff 0 • 1 := fun X => by
      dsimp only [svTransformEven]
      rw [show (fun _ : n => P.coeff 0) = P.coeff 0 • (1 : n → ℂ) by ext; simp,
        diagonal_smul, show diagonal (1 : n → ℂ) = 1 from Matrix.diagonal_one,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff.mp (Subtype.coe_prop _)]
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    rw [hc]
    simp only [Polynomial.eval_C, hconst, sub_self, norm_zero, Nat.cast_zero, mul_zero,
      zero_mul, le_rfl]
  · obtain ⟨Φ, hΦ, _, _⟩ :=
      exists_qspReflect_of_P (Nat.one_le_iff_ne_zero.mpr hd0) P hP_deg hP_par hP_le hP_ge hP_imag
    let L := inlEmb m n; let K := inrEmb m n
    have hLL : Lᴴ * L = 1 := inlEmb_conjTranspose_mul
    have hKK : Kᴴ * K = 1 := inrEmb_conjTranspose_mul
    have hdiff : ‖L * A * Kᴴ - L * Atilde * Kᴴ‖ ≤ ‖A - Atilde‖ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, inlEmb_mul_inrEmb_conjTranspose]
      exact l2_opNorm_fromBlocks_zero_topRight (A - Atilde)
    have hsq := svTransform_sub_le_sqrt_of_qspReflect P Φ hΦ (A := L * A * Kᴴ)
      (Atilde := L * Atilde * Kᴴ)
      (by simp only [L, K, inlEmb_mul_inrEmb_conjTranspose]
          exact (l2_opNorm_fromBlocks_zero_topRight A).trans hA)
      (by simp only [L, K, inlEmb_mul_inrEmb_conjTranspose]
          exact (l2_opNorm_fromBlocks_zero_topRight Atilde).trans hAtilde)
    refine ⟨fun hodd => l2_opNorm_isometry_conj_sub_le L Sum.inl Sum.inl_injective (fun Z => by
          ext i j; simp [L, K, Matrix.mul_apply, conjTranspose_apply, inlEmb, inrEmb]) hdiff
        (svTransformOdd_isometry_conj hLL hKK A (fun x => P.eval (x : ℂ))).symm
        (svTransformOdd_isometry_conj hLL hKK Atilde (fun x => P.eval (x : ℂ))).symm (hsq.1 hodd),
      fun hev => l2_opNorm_isometry_conj_sub_le K Sum.inr Sum.inr_injective (fun Z => by
          ext i j; simp [K, Matrix.mul_apply, conjTranspose_apply, inrEmb]) hdiff
        (svTransformEven_isometry_conj hLL hKK A (fun x => P.eval (x : ℂ))).symm
        (svTransformEven_isometry_conj hLL hKK Atilde (fun x => P.eval (x : ℂ))).symm (hsq.2 hev)⟩

end Robustness

/-! ### Deterministic and Uniform Real-Polynomial QSVT Block Encodings -/

section RealQSVT

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- Deterministic QSVT block encoding from a known phase sequence `Φ` satisfying `qspReflect`
([GilyenSuLowWiebe2019], Theorem 17 & Lemma 22). -/
theorem IsBlockEncoding.svTransform_of_qspReflect {U : Matrix (κ × ι) (κ × ι) ℂ} {k₀ : κ}
    {A : Matrix ι ι ℂ} {α ε : ℝ} (hU : IsBlockEncoding U k₀ A α ε) (hα : 0 < α)
    (hA : ‖A‖ ≤ α) {d : ℕ} (P : Polynomial ℂ) (Φ : Fin d → ℝ)
    (hΦ : ∀ x ∈ Set.Icc (-1 : ℝ) 1, qspReflect Φ x false false = P.eval (x : ℂ)) :
    (Odd d → IsBlockEncoding
      (altPhaseSeq U (OrthogonalProj.ancilla k₀) (OrthogonalProj.ancilla k₀) Φ) k₀
      (svTransformOdd (fun x => P.eval (x : ℂ)) ((α⁻¹ : ℂ) • A)) 1
      (4 * (d : ℝ) * Real.sqrt (ε / α))) ∧
    (Even d → IsBlockEncoding
      (altPhaseSeq U (OrthogonalProj.ancilla k₀) (OrthogonalProj.ancilla k₀) Φ) k₀
      (svTransformEven (fun x => P.eval (x : ℂ)) ((α⁻¹ : ℂ) • A)) 1
      (4 * (d : ℝ) * Real.sqrt (ε / α))) := by
  let P₀ := OrthogonalProj.ancilla (ι := ι) k₀
  have hU_seq := altPhaseSeq_mem_unitaryGroup hU.unitary P₀ P₀ Φ
  have hAn : ‖(α⁻¹ : ℂ) • A‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα.le]
    exact (mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hα.le)).trans_eq (inv_mul_cancel₀ hα.ne')
  have hBn : ‖blockExtract k₀ U‖ ≤ 1 := (l2_opNorm_blockExtract_le k₀ U).trans
    (Cslib.ForMathlib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup hU.unitary)
  have hdiff : ‖(α⁻¹ : ℂ) • A - blockExtract k₀ U‖ ≤ ε / α := by
    have heq : (α⁻¹ : ℂ) • A - blockExtract k₀ U =
        (α⁻¹ : ℂ) • (A - (α : ℂ) • blockExtract k₀ U) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hα.ne'), one_smul]
    rw [heq, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hα.le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hU.approx (inv_nonneg.mpr hα.le)
  have hsq := svTransform_sub_le_sqrt_of_qspReflect P Φ hΦ hAn hBn
  have hsqrt : Real.sqrt ‖(α⁻¹ : ℂ) • A - blockExtract k₀ U‖ ≤ Real.sqrt (ε / α) :=
    Real.sqrt_le_sqrt hdiff
  have hd0 : 0 ≤ 4 * (d : ℝ) := by positivity
  refine ⟨fun hodd => ⟨hU_seq, zero_le_one, ?_⟩, fun hev => ⟨hU_seq, zero_le_one, ?_⟩⟩
  · rw [Complex.ofReal_one, one_smul, blockExtract_altPhaseSeq_odd hU.unitary k₀ hodd P Φ hΦ]
    exact (hsq.1 hodd).trans (mul_le_mul_of_nonneg_left hsqrt hd0)
  · rw [Complex.ofReal_one, one_smul, blockExtract_altPhaseSeq_even hU.unitary k₀ hev P Φ hΦ]
    exact (hsq.2 hev).trans (mul_le_mul_of_nonneg_left hsqrt hd0)

/-- Uniform real-polynomial QSVT block encoding ([GilyenSuLowWiebe2019], Corollary 18 & Lemma 22):
the phase angles `Φ : Fin d → ℝ` depend only on `P_R` and apply to any block encoding `U` of `A`.
-/
theorem exists_svTransform_of_real {d : ℕ} (hd : 1 ≤ d) (P_R : Polynomial ℝ)
    (hP_deg : P_R.natDegree ≤ d) (hP_par : HasParity P_R d)
    (hP_le : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P_R.eval x| ≤ 1) :
    ∃ Φ : Fin d → ℝ, ∀ {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
      {U : Matrix (κ × ι) (κ × ι) ℂ} {k₀ : κ} {A : Matrix ι ι ℂ} {α ε : ℝ},
      IsBlockEncoding U k₀ A α ε → 0 < α → ‖A‖ ≤ α →
      (Odd d → IsBlockEncoding (qspRealBlockUnitary U k₀ Φ) (false, k₀)
        (svTransformOdd (fun x => Complex.ofReal (P_R.eval x)) ((α⁻¹ : ℂ) • A)) 1
        (4 * (d : ℝ) * Real.sqrt (ε / α))) ∧
      (Even d → IsBlockEncoding (qspRealBlockUnitary U k₀ Φ) (false, k₀)
        (svTransformEven (fun x => Complex.ofReal (P_R.eval x)) ((α⁻¹ : ℂ) • A)) 1
        (4 * (d : ℝ) * Real.sqrt (ε / α))) := by
  obtain ⟨P, Φ, _, _, hreP, hΦ, _⟩ := exists_qspReflect_of_real hd P_R hP_deg hP_par hP_le
  have hΦs : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      qspReflect (-Φ) x false false = (starPoly P).eval (x : ℂ) := fun x hx => by
    rw [qspReflect_neg, hΦ x hx, starPoly_eval_ofReal]
  have hre : (fun x : ℝ => (1 / 2 : ℂ) * (P.eval (x : ℂ) + (starPoly P).eval (x : ℂ))) =
      fun x => Complex.ofReal (P_R.eval x) := by
    ext x; exact half_eval_add_starPoly_eq_rePoly hreP x
  refine ⟨Φ, fun {κ} {ι} _ _ _ _ {U} {k₀} {A} {α} {ε} hU hα hA => ?_⟩
  have hU_mix := qspRealBlockUnitary_mem_unitaryGroup hU.unitary k₀ Φ
  have hH_w : ∀ b : Bool, star (Cslib.Quantum.Gate.hadamardMatrix b false) *
      Cslib.Quantum.Gate.hadamardMatrix b false = (1 / 2 : ℂ) := fun b => by
    cases b <;> simp [Cslib.Quantum.Gate.hadamardMatrix, ← Complex.ofReal_mul, ← mul_inv]
  have hblk : blockExtract (false, k₀) (qspRealBlockUnitary U k₀ Φ) =
      (1 / 2 : ℂ) • (blockExtract k₀ (altPhaseSeq U (OrthogonalProj.ancilla k₀)
          (OrthogonalProj.ancilla k₀) Φ) +
        blockExtract k₀ (altPhaseSeq U (OrthogonalProj.ancilla k₀)
          (OrthogonalProj.ancilla k₀) (-Φ))) := by
    dsimp only [qspRealBlockUnitary]
    rw [blockExtract_lcuUnitary, Fintype.sum_bool]
    simp only [hH_w, Bool.false_eq_true, ↓reduceIte, ← smul_add]
    rw [add_comm]
  have hT₁ := hU.svTransform_of_qspReflect hα hA P Φ hΦ
  have hT₂ := hU.svTransform_of_qspReflect hα hA (starPoly P) (-Φ) hΦs
  have htri : ∀ (X₁ X₂ Y₁ Y₂ : Matrix ι ι ℂ),
      ‖X₁ - Y₁‖ ≤ 4 * (d : ℝ) * Real.sqrt (ε / α) →
      ‖X₂ - Y₂‖ ≤ 4 * (d : ℝ) * Real.sqrt (ε / α) →
      ‖(1 / 2 : ℂ) • (X₁ + X₂) - (1 / 2 : ℂ) • (Y₁ + Y₂)‖ ≤
        4 * (d : ℝ) * Real.sqrt (ε / α) := fun X₁ X₂ Y₁ Y₂ h₁ h₂ => by
    rw [← smul_sub, norm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num,
      show X₁ + X₂ - (Y₁ + Y₂) = (X₁ - Y₁) + (X₂ - Y₂) by abel]
    linarith [norm_add_le (X₁ - Y₁) (X₂ - Y₂)]
  refine ⟨fun hodd => ⟨hU_mix, zero_le_one, ?_⟩, fun hev => ⟨hU_mix, zero_le_one, ?_⟩⟩
  · rw [Complex.ofReal_one, one_smul, hblk, ← hre, svTransformOdd_smul, svTransformOdd_add]
    have e₁ := (hT₁.1 hodd).approx; have e₂ := (hT₂.1 hodd).approx
    rw [Complex.ofReal_one, one_smul] at e₁ e₂
    exact htri _ _ _ _ e₁ e₂
  · rw [Complex.ofReal_one, one_smul, hblk, ← hre, svTransformEven_smul, svTransformEven_add]
    have e₁ := (hT₁.2 hev).approx; have e₂ := (hT₂.2 hev).approx
    rw [Complex.ofReal_one, one_smul] at e₁ e₂
    exact htri _ _ _ _ e₁ e₂

end RealQSVT

end Cslib.Quantum.QSVT
