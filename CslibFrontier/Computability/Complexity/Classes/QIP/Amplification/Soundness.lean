/-
Copyright (c) 2026 Karn Seth, Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.Basic
public import CslibFrontier.Computability.Complexity.Classes.QIP.Amplification.ParallelRepeat
import CslibFrontier.Computability.Complexity.Classes.QIP.Amplification.DualCertificate
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefClosure
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Tactic.SumRing

/-!
# Parallel-Repetition Soundness and Error Amplification for 3-Message QIP

This module lifts the single-copy SDP dual certificate of
`CslibFrontier/Computability/Complexity/Classes/QIP/Amplification/DualCertificate.lean` to
`k`-fold parallel repetition via `Matrix.kroneckerPow`, establishing exact `s ^ k` soundness
against arbitrary entangled finite-dimensional provers and arbitrary soundness error amplification
while preserving perfect completeness `1` ([KitaevWatrous2000], [Watrous2008]).

This is a single-instance finite-dimensional step toward uniform `QIP(3, 1, b) ⊆ QIP(3, 1, b ^ k)`
(#12378); it does not prove the uniform complexity-class theorem over `UniformInteractiveVerifier`
/ `Cslib.Complexity.QIP`.

## Main results

* `Cslib.Quantum.qip3_parallel_soundness`: `k`-fold parallel repetition achieves soundness at most
  `s ^ k` against arbitrary entangled provers.
* `Cslib.Quantum.qip3_parallel_amplification_arbitrary`: a single verifier-independent repetition
  count `k` driving arbitrary soundness `s < 1` below any `ε > 0` while preserving perfect
  completeness `1`.

## Implementation notes

Given a single-copy `QIP3DualCertificate V` with matrices `(Z₁, Z₂)` and scalars `(μ₁, μ₂)`,
weak duality for `parallelRepeatVerifier V k` lifts the adjoint channel bounds
`M₁(Z₁) ≼ μ₁ I` and `M₂(Z₂) ≼ μ₂ I` to `k`-fold Kronecker powers via
`Matrix.PosSemidef.kroneckerPow_sub`. Applying Cauchy–Schwarz to the verifier-register operators
`(Z₂^{-1/2})^{⊗ k}` and `(Z₂^{1/2})^{⊗ k}` yields `P.acceptProb ≤ (μ₁ * μ₂) ^ k` for every
entangled prover `P`, and taking `λ ↓ √s` recovers `s ^ k`.

## References

* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
* [J. Watrous, *The Theory of Quantum Information*][Watrous2018]
-/

public section

namespace Cslib.Quantum

open Finset Matrix
open scoped Kronecker InnerProductSpace ComplexOrder MatrixOrder

section SoundnessHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Scaling a Hermitian quadratic form bound from unit vectors to arbitrary nonzero vectors. -/
private theorem re_quad_le_of_unit_bound (M : Matrix ι ι ℂ) {μ : ℝ} {y : ι → ℂ} (hy : y ≠ 0)
    (hunit : ∀ u : EuclideanSpace ℂ ι, ‖u‖ = 1 →
      (∃ c : ℝ, 0 < c ∧ u.ofLp = (c : ℂ) • y) → (star u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)).re ≤ μ) :
    (star y ⬝ᵥ (M *ᵥ y)).re ≤ μ * (star y ⬝ᵥ y).re := by
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 y
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr fun h => hy (congrArg WithLp.ofLp h)
  let u : EuclideanSpace ℂ ι := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hle := hunit u hu_norm ⟨‖v‖⁻¹, inv_pos.mpr hv_pos, rfl⟩
  have hscale : (star y ⬝ᵥ (M *ᵥ y)).re = ‖v‖ ^ 2 * (star u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)).re := by
    have hyv : y = ((‖v‖ : ℝ) : ℂ) • u.ofLp := by
      ext p
      simp only [u, v, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul, ← mul_assoc,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hv_pos.ne', Complex.ofReal_one, one_mul]
    conv_lhs => rw [hyv]
    simp only [star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.mulVec_smul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← sq, Complex.re_ofReal_mul]
  have hyy : (star y ⬝ᵥ y).re = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, v]
    exact sum_congr rfl fun p _ => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
  rw [hscale, hyy]
  nlinarith [sq_nonneg ‖v‖]

omit [Fintype ι] in
private theorem isHermitian_realSmul_one_sub (μ : ℝ) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ((μ : ℂ) • (1 : Matrix ι ι ℂ) - A).IsHermitian := by
  rw [IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, Complex.star_def,
    Complex.conj_ofReal, hA.eq]

private theorem re_trace_kroneckerPow_le_of_le_smul_one {A : Matrix ι ι ℂ} {μ : ℝ} (k : ℕ)
    (hA : A.PosSemidef) (hAle : ((μ : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef)
    {ρk : Matrix (Fin k → ι) (Fin k → ι) ℂ} (hρk : IsDensityMatrix ρk) :
    (kroneckerPow A k * ρk).trace.re ≤ μ ^ k := by
  have hAk_le :
      (((μ ^ k : ℝ) : ℂ) • (1 : Matrix (Fin k → ι) (Fin k → ι) ℂ) -
        kroneckerPow A k).PosSemidef := by
    have hpow := hA.kroneckerPow_sub hAle k
    rwa [kroneckerPow_smul, kroneckerPow_one_matrix, ← Complex.ofReal_pow] at hpow
  have hnonneg :
      0 ≤ ((((μ ^ k : ℝ) : ℂ) • (1 : Matrix (Fin k → ι) (Fin k → ι) ℂ) -
        kroneckerPow A k) * ρk).trace.re :=
    hAk_le.re_trace_mul_nonneg hρk.posSemidef
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, hρk.trace_eq_one, mul_one, Complex.sub_re, Complex.ofReal_re] at hnonneg
  linarith

private theorem projSubset_kron_one_mulVec_apply {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : Finset ι) (x : ι × κ → ℂ) (p : ι × κ) :
    ((projSubset S ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ x) p = if p.fst ∈ S then x p else 0 := by
  simp only [Matrix.mulVec, dotProduct, kroneckerMap_apply, projSubset, diagonal_apply,
    Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, mem_univ, ite_true]
  split_ifs <;> simp

omit [DecidableEq ι] in
private theorem pureState_fixed_by_hermitian_proj {P : Matrix ι ι ℂ} (hPherm : P.IsHermitian)
    {u : EuclideanSpace ℂ ι} (hPu : P *ᵥ u.ofLp = u.ofLp) :
    P * pureState u * P = pureState u := by
  have hleft : P * pureState u = pureState u := by
    ext a b
    have := congrFun hPu a
    simp only [Matrix.mul_apply, pureState_apply, Matrix.mulVec, dotProduct] at this ⊢
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, this]
  rw [hleft]
  ext a b
  have := congrArg star (congrFun hPu b)
  simp only [Matrix.mul_apply, pureState_apply, Matrix.mulVec, dotProduct, star_sum,
    star_mul'] at this ⊢
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← this]
  refine congrArg (u.ofLp a * ·) (sum_congr rfl fun c _ => ?_)
  have hcb := congrFun (congrFun hPherm.eq c) b
  simp only [conjTranspose_apply] at hcb
  rw [← hcb]
  ring

end SoundnessHelpers

/-! ### Lifting dual channel bounds to `k`-fold Kronecker powers -/

section KroneckerDualLift

variable {VReg MReg : Type*} [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

/-- Adjoint of `qip3Channel1 V` on `MReg`: `M₁(Z₁) = (⟨v0| ⊗ I) V_0ᴴ (Z₁ ⊗ I) V_0 (|v0⟩ ⊗ I)`. -/
private noncomputable def qip3Channel1Adjoint (V : QIPVerifier 3 VReg MReg)
    (Z₁ : Matrix VReg VReg ℂ) : Matrix MReg MReg ℂ :=
  ((V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)ᴴ *
      (Z₁ ⊗ₖ (1 : Matrix MReg MReg ℂ)) *
      (V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)).submatrix
    (Prod.mk V.v0) (Prod.mk V.v0)

/-- Adjoint of `qip3Channel2 V` restricted to the accepting subspace `V.acc × MReg`:
`M₂(Z₂) = P_acc V_1 (Z₂ ⊗ I) V_1ᴴ P_acc`. -/
private noncomputable def qip3Channel2Adjoint (V : QIPVerifier 3 VReg MReg)
    (Z₂ : Matrix VReg VReg ℂ) : Matrix (VReg × MReg) (VReg × MReg) ℂ :=
  qip3AccProj V *
    ((V.step ⟨1, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ) *
      (Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) *
      (V.step ⟨1, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)ᴴ) *
    qip3AccProj V

private theorem kroneckerPow_qip3Channel1Adjoint (V : QIPVerifier 3 VReg MReg)
    (Z₁ : Matrix VReg VReg ℂ) (k : ℕ) :
    kroneckerPow (qip3Channel1Adjoint V Z₁) k =
      qip3Channel1Adjoint (parallelRepeatVerifier V k) (kroneckerPow Z₁ k) := by
  ext m₁ m₂
  symm
  unfold qip3Channel1Adjoint
  rw [← kroneckerPow_one_matrix (m := MReg) (R := ℂ) k]
  simp only [kroneckerPow_apply, Matrix.submatrix_apply, Matrix.mul_apply, conjTranspose_apply,
    kroneckerMap_apply, Matrix.one_apply, parallelRepeatVerifier_v0, parallelRepeatVerifier_step,
    Equiv.arrowProdEquivProdArrow_symm_apply]
  simp_rw [star_prod, ← Finset.prod_mul_distrib]
  have hinner (x : (Fin k → VReg) × (Fin k → MReg)) :
      (∑ y : (Fin k → VReg) × (Fin k → MReg),
        ∏ i : Fin k,
          star ((V.step ⟨0, by decide⟩ : Matrix _ _ ℂ) (y.fst i, y.snd i) (V.v0, m₁ i)) *
            (Z₁ (y.fst i) (x.fst i) * if y.snd i = x.snd i then 1 else 0)) =
      ∏ i : Fin k, ∑ y : VReg × MReg,
        star ((V.step ⟨0, by decide⟩ : Matrix _ _ ℂ) y (V.v0, m₁ i)) *
          (Z₁ y.fst (x.fst i) * if y.snd = x.snd i then 1 else 0) := by
    rw [Fintype.prod_sum]
    exact ((Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => VReg) (fun _ => MReg)).sum_comp fun y =>
      ∏ i : Fin k, star ((V.step ⟨0, by decide⟩ : Matrix _ _ ℂ) (y.fst i, y.snd i) (V.v0, m₁ i)) *
        (Z₁ (y.fst i) (x.fst i) * if y.snd i = x.snd i then 1 else 0)).symm
  simp_rw [hinner, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]
  exact ((Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => VReg) (fun _ => MReg)).sum_comp fun x =>
    ∏ i : Fin k, (∑ y : VReg × MReg,
      star ((V.step ⟨0, by decide⟩ : Matrix _ _ ℂ) y (V.v0, m₁ i)) *
        (Z₁ y.fst (x.fst i) * if y.snd = x.snd i then 1 else 0)) *
      (V.step ⟨0, by decide⟩ : Matrix _ _ ℂ) (x.fst i, x.snd i) (V.v0, m₂ i)).symm

/-- Operator bound `Tr(Z₁ Φ₁(σ)) ≤ μ₁` lifts to `k`-fold tensor power
`Tr(Z₁^{⊗ k} Φ₁^{(k)}(σ_k)) ≤ μ₁ ^ k`. -/
private theorem channel1_kroneckerPow_bound (V : QIPVerifier 3 VReg MReg)
    {Z₁ : Matrix VReg VReg ℂ} (hZ₁ : Z₁.PosSemidef) {μ₁ : ℝ}
    (hbound : ∀ ρ₁ ∈ qip3StateSet1 V, (Z₁ * ρ₁).trace.re ≤ μ₁) (k : ℕ)
    (σk : Matrix (Fin k → MReg) (Fin k → MReg) ℂ) (hσk : IsDensityMatrix σk) :
    (kroneckerPow Z₁ k * qip3Channel1 (parallelRepeatVerifier V k) σk).trace.re ≤ μ₁ ^ k := by
  let U0 : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨0, by decide⟩
  let A₁ : Matrix MReg MReg ℂ := qip3Channel1Adjoint V Z₁
  have hA₁_psd : A₁.PosSemidef :=
    ((hZ₁.kronecker Matrix.PosSemidef.one).conjTranspose_mul_mul_same U0).submatrix
      (fun m => (V.v0, m))
  -- Establish single-copy operator domination `A₁ ≼ μ₁ I`.
  have hA₁_le : ((μ₁ : ℂ) • (1 : Matrix MReg MReg ℂ) - A₁).PosSemidef := by
    refine Matrix.PosSemidef.of_re_dotProduct_mulVec_nonneg
      (isHermitian_realSmul_one_sub μ₁ hA₁_psd.isHermitian) fun x => ?_
    by_cases hx : x = 0
    · subst hx
      simp
    · have hle := re_quad_le_of_unit_bound A₁ hx fun u hu_norm _ => by
        have htr_u := hbound _ ⟨pureState u, isDensityMatrix_pureState hu_norm, rfl⟩
        have htr_eq : (Z₁ * qip3Channel1 V (pureState u)).trace =
            star u.ofLp ⬝ᵥ (A₁ *ᵥ u.ofLp) := by
          unfold qip3Channel1
          rw [← trace_kronecker_one_mul]
          calc ((Z₁ ⊗ₖ (1 : Matrix MReg MReg ℂ)) *
                  (U0 * (pureState (ket V.v0) ⊗ₖ pureState u) * U0ᴴ)).trace
              = ((U0ᴴ * (Z₁ ⊗ₖ (1 : Matrix MReg MReg ℂ)) * U0) *
                  (pureState (ket V.v0) ⊗ₖ pureState u)).trace := by
                rw [← Matrix.mul_assoc (Z₁ ⊗ₖ 1), Matrix.trace_mul_comm]
                simp only [Matrix.mul_assoc]
            _ = (A₁ * pureState u).trace :=
                trace_mul_pureState_ket_kronecker _ V.v0 (pureState u)
            _ = star u.ofLp ⬝ᵥ (A₁ *ᵥ u.ofLp) := trace_mul_pureState A₁ u
        rwa [← htr_eq]
      rw [RCLike.re_to_complex, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
      linarith
  -- Lift `A₁ ≼ μ₁ I` to `A₁^{⊗ k} ≼ μ₁^k I` and pair against `σk`.
  have htr_k :
      (kroneckerPow Z₁ k * qip3Channel1 (parallelRepeatVerifier V k) σk).trace =
        (kroneckerPow A₁ k * σk).trace := by
    let Uk : Matrix ((Fin k → VReg) × (Fin k → MReg)) ((Fin k → VReg) × (Fin k → MReg)) ℂ :=
      (parallelRepeatVerifier V k).step ⟨0, by decide⟩
    unfold qip3Channel1
    rw [← trace_kronecker_one_mul]
    calc ((kroneckerPow Z₁ k ⊗ₖ (1 : Matrix (Fin k → MReg) _ ℂ)) *
            (Uk * (pureState (ket (parallelRepeatVerifier V k).v0) ⊗ₖ σk) * Ukᴴ)).trace
        = ((Ukᴴ * (kroneckerPow Z₁ k ⊗ₖ (1 : Matrix (Fin k → MReg) _ ℂ)) * Uk) *
            (pureState (ket (parallelRepeatVerifier V k).v0) ⊗ₖ σk)).trace := by
          rw [← Matrix.mul_assoc (kroneckerPow Z₁ k ⊗ₖ 1), Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = (qip3Channel1Adjoint (parallelRepeatVerifier V k) (kroneckerPow Z₁ k) * σk).trace :=
          trace_mul_pureState_ket_kronecker _ (parallelRepeatVerifier V k).v0 σk
      _ = (kroneckerPow A₁ k * σk).trace := by
          rw [← kroneckerPow_qip3Channel1Adjoint V Z₁ k]
  rw [htr_k]
  exact re_trace_kroneckerPow_le_of_le_smul_one k hA₁_psd hA₁_le hσk

private theorem qip3AccProj_parallelRepeat_submatrix (V : QIPVerifier 3 VReg MReg) (k : ℕ) :
    (qip3AccProj (parallelRepeatVerifier V k)).submatrix
        (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => VReg) (fun _ => MReg))
        (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => VReg) (fun _ => MReg)) =
      kroneckerPow (qip3AccProj V) k := by
  ext x y
  simp only [submatrix_apply, qip3AccProj, kroneckerMap_apply, projSubset, diagonal_apply,
    Matrix.one_apply, kroneckerPow_apply, Equiv.arrowProdEquivProdArrow_apply,
    mem_parallelRepeatVerifier_acc]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, mul_one]
    by_cases hacc : ∀ i : Fin k, (x i).fst ∈ V.acc
    · simp [hacc]
    · rw [ite_eq_right hacc]
      push Not at hacc
      obtain ⟨i, hi⟩ := hacc
      exact (Finset.prod_eq_zero (mem_univ i) (by simp [hi])).symm
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    have hne : (fun j => (x j).fst) ≠ (fun j => (y j).fst) ∨
        (fun j => (x j).snd) ≠ (fun j => (y j).snd) := by
      by_contra hboth
      push Not at hboth
      exact hi (Prod.ext (congrFun hboth.1 i) (congrFun hboth.2 i))
    have hrhs : ∏ j : Fin k,
        (if (x j).fst = (y j).fst then if (x j).fst ∈ V.acc then (1 : ℂ) else 0 else 0) *
          (if (x j).snd = (y j).snd then 1 else 0) = 0 := by
      refine Finset.prod_eq_zero (mem_univ i) ?_
      by_cases hf : (x i).fst = (y i).fst
      · have hs : (x i).snd ≠ (y i).snd := fun hs => hi (Prod.ext hf hs)
        simp [hs]
      · simp [hf]
    rw [hrhs]
    rcases hne with hf' | hs'
    · simp [hf']
    · simp [hs']

omit [Fintype VReg] [DecidableEq VReg] [Fintype MReg] in
private theorem kroneckerPow_kron_one_submatrix (Z₂ : Matrix VReg VReg ℂ) (k : ℕ) :
    (kroneckerPow Z₂ k ⊗ₖ (1 : Matrix (Fin k → MReg) (Fin k → MReg) ℂ)).submatrix
        (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => VReg) (fun _ => MReg))
        (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => VReg) (fun _ => MReg)) =
      kroneckerPow (Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) k := by
  rw [← kroneckerPow_one_matrix (m := MReg) (R := ℂ) k]
  ext x y
  simp only [submatrix_apply, kroneckerMap_apply, kroneckerPow_apply,
    Equiv.arrowProdEquivProdArrow_apply, Finset.prod_mul_distrib]

/-- Single-copy operator upper bound for the adjoint of `qip3Channel2` restricted to `V.acc`. -/
private theorem channel2_op_le_scalar (V : QIPVerifier 3 VReg MReg)
    {Z₂ : Matrix VReg VReg ℂ} (hZ₂ : Z₂.PosSemidef) {μ₂ : ℝ} (hμ₂ : 0 ≤ μ₂)
    (hbound : ∀ ρ₂ ∈ qip3StateSet2 V, (Z₂ * ρ₂).trace.re ≤ μ₂) :
    (qip3Channel2Adjoint V Z₂).PosSemidef ∧
      ((μ₂ : ℂ) • (1 : Matrix (VReg × MReg) (VReg × MReg) ℂ) -
        qip3Channel2Adjoint V Z₂).PosSemidef := by
  let U1 : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨1, by decide⟩
  let Pacc : Matrix (VReg × MReg) (VReg × MReg) ℂ := qip3AccProj V
  let B₂ : Matrix (VReg × MReg) (VReg × MReg) ℂ := qip3Channel2Adjoint V Z₂
  have hPacc_herm : Pacc.IsHermitian := by
    dsimp only [Pacc, qip3AccProj]
    rw [IsHermitian, conjTranspose_kronecker, (isHermitian_projSubset V.acc).eq, conjTranspose_one]
  have hB₂_psd : B₂.PosSemidef := by
    have hB₂_eq : B₂ = Pacc * (U1 * (Z₂ ⊗ₖ 1) * U1ᴴ) * Paccᴴ := by
      dsimp only [B₂, qip3Channel2Adjoint, Pacc, U1]
      rw [hPacc_herm.eq]
    rw [hB₂_eq]
    exact ((hZ₂.kronecker Matrix.PosSemidef.one).mul_mul_conjTranspose_same U1
      ).mul_mul_conjTranspose_same Pacc
  refine ⟨hB₂_psd, Matrix.PosSemidef.of_re_dotProduct_mulVec_nonneg
    (isHermitian_realSmul_one_sub μ₂ hB₂_psd.isHermitian) fun x => ?_⟩
  -- Project `x` onto `V.acc × MReg` and reduce to unit vectors in the image of `Pacc`.
  let y : VReg × MReg → ℂ := Pacc *ᵥ x
  have hxy : star x ⬝ᵥ (B₂ *ᵥ x) = star y ⬝ᵥ ((U1 * (Z₂ ⊗ₖ 1) * U1ᴴ) *ᵥ y) := by
    dsimp only [B₂, qip3Channel2Adjoint, Pacc, U1, y]
    rw [Matrix.mul_assoc (qip3AccProj V), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.star_mulVec, dotProduct_mulVec, hPacc_herm.eq]
  have hynorm_le : (star y ⬝ᵥ y).re ≤ (star x ⬝ᵥ x).re := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, y, Pacc, qip3AccProj,
      projSubset_kron_one_mulVec_apply]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs
    · exact le_rfl
    · simp only [star_zero, zero_mul, Complex.zero_re]
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
      exact sq_nonneg _
  have hre_bound : (star x ⬝ᵥ (B₂ *ᵥ x)).re ≤ μ₂ * (star x ⬝ᵥ x).re := by
    by_cases hy0 : y = 0
    · rw [hxy, hy0, Matrix.mulVec_zero, dotProduct_zero, Complex.zero_re]
      exact mul_nonneg hμ₂ (by
        simpa only [Matrix.one_mulVec, RCLike.re_to_complex] using
          Matrix.PosSemidef.one.re_dotProduct_nonneg x)
    · have hle := re_quad_le_of_unit_bound (U1 * (Z₂ ⊗ₖ 1) * U1ᴴ) hy0
          fun u hu_norm ⟨c, _, hc⟩ => by
        have hPy : Pacc *ᵥ y = y := by
          dsimp only [y]
          rw [Matrix.mulVec_mulVec]
          have hP2 : Pacc * Pacc = Pacc := by
            dsimp only [Pacc, qip3AccProj]
            rw [← mul_kronecker_mul, projSubset_mul_self, Matrix.one_mul]
          rw [hP2]
        have hPu : Pacc *ᵥ u.ofLp = u.ofLp := by
          rw [hc, Matrix.mulVec_smul, hPy]
        have htr_u := hbound _ ⟨pureState u,
          ⟨isDensityMatrix_pureState hu_norm, pureState_fixed_by_hermitian_proj hPacc_herm hPu⟩,
          rfl⟩
        have htr_eq : (Z₂ * qip3Channel2 V (pureState u)).trace =
            star u.ofLp ⬝ᵥ ((U1 * (Z₂ ⊗ₖ 1) * U1ᴴ) *ᵥ u.ofLp) := by
          unfold qip3Channel2
          rw [← trace_kronecker_one_mul]
          calc ((Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) * (U1ᴴ * pureState u * U1)).trace
              = ((U1 * (Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) * U1ᴴ) * pureState u).trace := by
                rw [← Matrix.mul_assoc (Z₂ ⊗ₖ 1), Matrix.trace_mul_comm]
                simp only [Matrix.mul_assoc]
            _ = star u.ofLp ⬝ᵥ ((U1 * (Z₂ ⊗ₖ 1) * U1ᴴ) *ᵥ u.ofLp) :=
                trace_mul_pureState _ u
        rwa [← htr_eq]
      rw [hxy]
      exact hle.trans (mul_le_mul_of_nonneg_left hynorm_le hμ₂)
  rw [RCLike.re_to_complex, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul]
  linarith

/-- Operator bound `Tr(Z₂ Φ₂(τ)) ≤ μ₂` lifts to `k`-fold tensor power
`Tr(Z₂^{⊗ k} Φ₂^{(k)}(τ_k)) ≤ μ₂ ^ k`. -/
private theorem channel2_kroneckerPow_bound (V : QIPVerifier 3 VReg MReg)
    {Z₂ : Matrix VReg VReg ℂ} (hZ₂ : Z₂.PosSemidef) {μ₂ : ℝ} (hμ₂ : 0 ≤ μ₂)
    (hbound : ∀ ρ₂ ∈ qip3StateSet2 V, (Z₂ * ρ₂).trace.re ≤ μ₂) (k : ℕ)
    (τk : Matrix ((Fin k → VReg) × (Fin k → MReg)) ((Fin k → VReg) × (Fin k → MReg)) ℂ)
    (hτk : IsAcceptingDensity (parallelRepeatVerifier V k) τk) :
    (kroneckerPow Z₂ k * qip3Channel2 (parallelRepeatVerifier V k) τk).trace.re ≤ μ₂ ^ k := by
  let U1 : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨1, by decide⟩
  let Pacc : Matrix (VReg × MReg) (VReg × MReg) ℂ := qip3AccProj V
  let B₂ : Matrix (VReg × MReg) (VReg × MReg) ℂ := qip3Channel2Adjoint V Z₂
  obtain ⟨hB₂_psd, hB₂_le⟩ := channel2_op_le_scalar V hZ₂ hμ₂ hbound
  -- Reindex `τk` along `arrowProdEquivProdArrow` so the channel factors as a Kronecker power.
  let e := Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => VReg) (fun _ => MReg)
  let τk' : Matrix (Fin k → VReg × MReg) (Fin k → VReg × MReg) ℂ := τk.submatrix e e
  have hτk'_dm : IsDensityMatrix τk' := hτk.isDensityMatrix.submatrix_equiv e
  have htr_k :
      (kroneckerPow Z₂ k * qip3Channel2 (parallelRepeatVerifier V k) τk).trace =
        (kroneckerPow B₂ k * τk').trace := by
    unfold qip3Channel2
    rw [← trace_kronecker_one_mul]
    have hPk_sub := qip3AccProj_parallelRepeat_submatrix V k
    have hZ2k_sub := kroneckerPow_kron_one_submatrix (MReg := MReg) Z₂ k
    have hUk_sub :
        ((parallelRepeatVerifier V k).step ⟨1, by decide⟩ : Matrix _ _ ℂ).submatrix e e =
          kroneckerPow U1 k := by
      ext x y
      simp [parallelRepeatVerifier_step, e, U1]
    have hτk'_acc : kroneckerPow Pacc k * τk' * kroneckerPow Pacc k = τk' := by
      rw [← hPk_sub]
      dsimp only [τk', e]
      rw [submatrix_mul_equiv, submatrix_mul_equiv, hτk.fixed_by_acc]
    have hH : (((parallelRepeatVerifier V k).step ⟨1, by decide⟩ : Matrix _ _ ℂ)ᴴ).submatrix e e =
        (kroneckerPow U1 k)ᴴ := by
      rw [← hUk_sub]
      rfl
    have hBk_eq : kroneckerPow B₂ k =
        kroneckerPow Pacc k * (kroneckerPow U1 k * kroneckerPow (Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) k *
          (kroneckerPow U1 k)ᴴ) * kroneckerPow Pacc k := by
      dsimp only [B₂, qip3Channel2Adjoint, Pacc, U1]
      rw [kroneckerPow_mul, kroneckerPow_mul, kroneckerPow_mul, kroneckerPow_mul,
        kroneckerPow_conjTranspose]
    have htr_sub (M : Matrix ((Fin k → VReg) × (Fin k → MReg)) _ ℂ) :
        (M.submatrix e e).trace = M.trace := e.sum_comp fun x => M x x
    rw [← htr_sub, ← submatrix_mul_equiv (e₂ := e),
      ← submatrix_mul_equiv (e₂ := e), ← submatrix_mul_equiv (e₂ := e), hZ2k_sub, hH, hUk_sub]
    change (kroneckerPow (Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) k *
      ((kroneckerPow U1 k)ᴴ * τk' * kroneckerPow U1 k)).trace = _
    conv_lhs => rw [← hτk'_acc]
    rw [hBk_eq]
    calc (kroneckerPow (Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) k *
            ((kroneckerPow U1 k)ᴴ * (kroneckerPow Pacc k * τk' * kroneckerPow Pacc k) *
              kroneckerPow U1 k)).trace
        = ((kroneckerPow U1 k * kroneckerPow (Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) k *
              (kroneckerPow U1 k)ᴴ) *
            (kroneckerPow Pacc k * τk' * kroneckerPow Pacc k)).trace := by
          rw [← Matrix.mul_assoc (kroneckerPow (Z₂ ⊗ₖ 1) k), Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = ((kroneckerPow Pacc k * (kroneckerPow U1 k *
              kroneckerPow (Z₂ ⊗ₖ (1 : Matrix MReg MReg ℂ)) k * (kroneckerPow U1 k)ᴴ) *
              kroneckerPow Pacc k) * τk').trace := by
          rw [← Matrix.mul_assoc _ (kroneckerPow Pacc k * τk'), Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
  rw [htr_k]
  exact re_trace_kroneckerPow_le_of_le_smul_one k hB₂_psd hB₂_le hτk'_dm

end KroneckerDualLift

/-! ### Weak duality, exact `s ^ k` soundness, and arbitrary error amplification -/

section ParallelSoundness

variable {VReg MReg : Type*} [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

/-- Action of a verifier-register matrix `M` lifted to `(V × M_reg) × P`. -/
private noncomputable def liftVOp {ι κ τ : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) :
    EuclideanSpace ℂ ((ι × κ) × τ) :=
  WithLp.toLp 2 fun ((v, m), p) => ∑ v' : ι, M v v' * ψ.ofLp ((v', m), p)

private theorem inner_liftVOp {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (M₁ M₂ : Matrix ι ι ℂ) (ψ₁ ψ₂ : EuclideanSpace ℂ ((ι × κ) × τ)) :
    ⟪liftVOp M₂ ψ₂, liftVOp M₁ ψ₁⟫_ℂ =
      ∑ m : κ, ∑ p : τ, ∑ v₁ : ι, ∑ v₂ : ι,
        (M₂ᴴ * M₁) v₂ v₁ * (ψ₁.ofLp ((v₁, m), p) * star (ψ₂.ofLp ((v₂, m), p))) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, liftVOp, Fintype.sum_prod_type]
  sum_ring [map_sum, map_mul, Complex.star_def, Matrix.mul_apply, conjTranspose_apply]

private theorem norm_sq_liftVOp {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ]
    (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) :
    ‖liftVOp M ψ‖ ^ 2 =
      ((Mᴴ * M) * partialTraceRight (partialTraceRight (pureState ψ))).trace.re := by
  have h1 : ((‖liftVOp M ψ‖ ^ 2 : ℝ) : ℂ) = ⟪liftVOp M ψ, liftVOp M ψ⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    exact Complex.ofReal_pow _ 2
  rw [inner_liftVOp] at h1
  have h2 :
      (∑ m : κ, ∑ p : τ, ∑ v₁ : ι, ∑ v₂ : ι,
        (Mᴴ * M) v₂ v₁ * (ψ.ofLp ((v₁, m), p) * star (ψ.ofLp ((v₂, m), p)))) =
      ((Mᴴ * M) * partialTraceRight (partialTraceRight (pureState ψ))).trace := by
    sum_ring [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceRight_apply,
      pureState_apply]
  rw [h2] at h1
  simpa only [Complex.ofReal_re] using congrArg Complex.re h1

private theorem partialTraceRight_qip3_afterP {V' M' P' : Type*}
    [Fintype V'] [DecidableEq V'] [Fintype M'] [DecidableEq M'] [Fintype P'] [DecidableEq P']
    (V : QIPVerifier 3 V' M') (P : UnitaryProver V P') :
    partialTraceRight (partialTraceRight (pureState
        (unitaryEquiv (unitaryRight (P.turn ⟨0, by decide⟩)) (P.stateAfter 0 (by decide))))) =
      qip3Channel1 V (partialTraceRight (pureState P.initState)) := by
  let φ₁_joint := P.stateAfter 0 (by decide)
  let φ₁_afterP := unitaryEquiv (unitaryRight (P.turn ⟨0, by decide⟩)) φ₁_joint
  -- No-signaling: the prover's turn on `M' × P'` preserves the verifier marginal on `V'`.
  have hno_sig :
      partialTraceRight (partialTraceRight (pureState φ₁_afterP)) =
        partialTraceRight (partialTraceRight (pureState φ₁_joint)) := by
    let eA := Equiv.prodAssoc V' M' P'
    let ρ₀ := pureState (reindexVec eA φ₁_joint)
    have h1 : pureState (reindexVec eA φ₁_afterP) =
        ((1 : Matrix V' _ ℂ) ⊗ₖ (P.turn ⟨0, by decide⟩ : Matrix _ _ ℂ)) * ρ₀ *
          ((1 : Matrix V' _ ℂ) ⊗ₖ (P.turn ⟨0, by decide⟩ : Matrix _ _ ℂ))ᴴ := by
      have hvec : reindexVec eA φ₁_afterP =
          unitaryEquiv (kronUnitary (1 : unitaryGroup V' ℂ) (P.turn ⟨0, by decide⟩))
            (reindexVec eA φ₁_joint) := by
        dsimp only [φ₁_afterP, unitaryRight]
        rw [unitaryEquiv_reindexUnitary]
        ext ⟨v, mp⟩
        simp only [reindexVec_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
          Equiv.prodAssoc_symm_apply, eA]
        congr 1
      rw [hvec, unitaryEquiv_pureState]
      rfl
    have hns := partialTraceRight_kraus (s := {()})
      (K := fun _ => (P.turn ⟨0, by decide⟩ : Matrix _ _ ℂ))
      (by rw [Finset.sum_singleton, ← star_eq_conjTranspose]
          exact mem_unitaryGroup_iff'.mp (P.turn ⟨0, by decide⟩).property) ρ₀
    rw [Finset.sum_singleton, ← h1] at hns
    ext v₁ v₂
    simpa only [partialTraceRight_apply, pureState_apply, reindexVec_apply,
      Fintype.sum_prod_type, ρ₀, eA, Equiv.prodAssoc_symm_apply] using
      congrFun (congrFun hns v₁) v₂
  rw [hno_sig]
  -- Evaluate the reduced state after verifier step 0.
  have hodd : (3 : ℕ) % 2 = 1 := by decide
  have hpt_joint :
      partialTraceRight (pureState φ₁_joint) =
        (V.step ⟨0, by decide⟩ : Matrix _ _ ℂ) *
          (pureState (ket V.v0) ⊗ₖ partialTraceRight (pureState P.initState)) *
          (V.step ⟨0, by decide⟩ : Matrix _ _ ℂ)ᴴ := by
    dsimp only [φ₁_joint, UnitaryProver.stateAfter]
    rw [unitaryEquiv_pureState, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
      conjTranspose_kronecker, conjTranspose_one, partialTraceRight_mul_kronecker_one,
      partialTraceRight_kronecker_one_mul]
    congr 2
    ext ⟨v₁, m₁⟩ ⟨v₂, m₂⟩
    sum_ring [UnitaryProver.initVec, hodd, ↓reduceIte, partialTraceRight_apply, pureState_apply,
      reindexVec_apply, prodState_apply, kroneckerMap_apply, Equiv.symm_symm,
      Equiv.prodAssoc_apply, star_mul']
  rw [hpt_joint]
  rfl

private theorem isAcceptingDensity_accVec {V' M' P' : Type*}
    [Fintype V'] [DecidableEq V'] [Fintype M'] [DecidableEq M'] [Fintype P'] [DecidableEq P']
    (V : QIPVerifier 3 V' M') (P : UnitaryProver V P') (hp_pos : 0 < P.acceptProb) :
    IsAcceptingDensity V
      (((P.acceptProb⁻¹ : ℝ) : ℂ) • partialTraceRight (pureState (acceptingFinalVec P))) := by
  refine ⟨⟨(posSemidef_partialTraceRight (posSemidef_pureState (acceptingFinalVec P))).smul
      (Complex.zero_le_real.mpr (inv_nonneg.mpr hp_pos.le)), ?_⟩, ?_⟩
  · rw [Matrix.trace_smul, trace_partialTraceRight, trace_pureState, norm_sq_acceptingFinalVec,
      smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ hp_pos.ne', Complex.ofReal_one]
  · ext ⟨v₁, m₁⟩ ⟨v₂, m₂⟩
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    congr 1
    have hmul (x y : V' × M') (M : Matrix (V' × M') (V' × M') ℂ) :
        (qip3AccProj V * M * qip3AccProj V) x y =
        (if x.fst ∈ V.acc then (1 : ℂ) else 0) * M x y * (if y.fst ∈ V.acc then 1 else 0) := by
      simp only [qip3AccProj, Matrix.mul_apply, kroneckerMap_apply, projSubset, diagonal_apply,
        Matrix.one_apply, Fintype.sum_prod_type, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', mem_univ, ite_true]
    rw [hmul]
    simp only [partialTraceRight_apply, pureState_apply, acceptingFinalVec]
    by_cases hv₁ : v₁ ∈ V.acc <;> by_cases hv₂ : v₂ ∈ V.acc <;> simp [hv₁, hv₂]

/-- Marginal of the back-propagated accepting projection equals `P.acceptProb • qip3Channel2`. -/
private theorem partialTraceRight_qip3_accStep {V' M' P' : Type*}
    [Fintype V'] [DecidableEq V'] [Fintype M'] [DecidableEq M'] [Fintype P'] [DecidableEq P']
    (V : QIPVerifier 3 V' M') (P : UnitaryProver V P') (hp_pos : 0 < P.acceptProb) :
    partialTraceRight (partialTraceRight (pureState
        (unitaryEquiv (unitaryLeft (star (V.step ⟨1, by decide⟩))) (acceptingFinalVec P)))) =
      (P.acceptProb : ℂ) •
        qip3Channel2 V
          (((P.acceptProb⁻¹ : ℝ) : ℂ) • partialTraceRight (pureState (acceptingFinalVec P))) := by
  have hstar :
      ((star (V.step ⟨1, by decide⟩) : unitaryGroup (V' × M') ℂ) : Matrix (V' × M') (V' × M') ℂ) =
        (V.step ⟨1, by decide⟩ : Matrix (V' × M') (V' × M') ℂ)ᴴ :=
    star_eq_conjTranspose (V.step ⟨1, by decide⟩).val
  have hscale :
      partialTraceRight (pureState (acceptingFinalVec P)) =
        (P.acceptProb : ℂ) •
          (((P.acceptProb⁻¹ : ℝ) : ℂ) • partialTraceRight (pureState (acceptingFinalVec P))) := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hp_pos.ne', Complex.ofReal_one, one_smul]
  rw [unitaryEquiv_pureState, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
    conjTranspose_kronecker, conjTranspose_one, partialTraceRight_mul_kronecker_one,
    partialTraceRight_kronecker_one_mul, hstar, conjTranspose_conjTranspose]
  conv_lhs => rw [hscale]
  rw [Matrix.mul_smul, Matrix.smul_mul, partialTraceRight_smul]
  rfl

/-- **Weak duality for `k`-fold parallel QIP(3)**: any single-copy dual certificate
`w : QIP3DualCertificate V` bounds the acceptance probability of every entangled prover on
`parallelRepeatVerifier V k` by `(w.μ₁ * w.μ₂) ^ k`. -/
private theorem acceptProb_le_of_dual_witness (V : QIPVerifier 3 VReg MReg) {k d : ℕ}
    (P : UnitaryProver (parallelRepeatVerifier V k) (Fin (d + 1))) (hp_pos : 0 < P.acceptProb)
    (w : QIP3DualCertificate V) :
    P.acceptProb ≤ (w.μ₁ * w.μ₂) ^ k := by
  let Vk := parallelRepeatVerifier V k
  let φ₁_afterP :=
    unitaryEquiv (unitaryRight (P.turn ⟨0, by decide⟩)) (P.stateAfter 0 (by decide))
  let accVec := acceptingFinalVec P
  have hτk_dm := isAcceptingDensity_accVec Vk P hp_pos
  let φ₂_joint := unitaryEquiv (unitaryLeft (star (Vk.step ⟨1, by decide⟩))) accVec
  -- Express `P.acceptProb` as the inner product `⟪φ₂_joint, φ₁_afterP⟫`.
  have hinner_p : ⟪φ₂_joint, φ₁_afterP⟫_ℂ = (P.acceptProb : ℂ) := by
    have h1 :=
      (unitaryEquiv (unitaryLeft (τ := Fin (d + 1)) (Vk.step ⟨1, by decide⟩))).inner_map_map
        φ₂_joint φ₁_afterP
    have hcancel :
        unitaryEquiv (unitaryLeft (τ := Fin (d + 1)) (Vk.step ⟨1, by decide⟩)) φ₂_joint =
          accVec := by
      dsimp only [φ₂_joint]
      rw [← unitaryLeft_star, unitaryEquiv_star_eq_symm, LinearIsometryEquiv.apply_symm_apply]
    have hfinal :
        unitaryEquiv (unitaryLeft (τ := Fin (d + 1)) (Vk.step ⟨1, by decide⟩)) φ₁_afterP =
          P.finalState := rfl
    rw [hcancel, hfinal] at h1
    rw [← h1, ← norm_sq_acceptingFinalVec P, EuclideanSpace.norm_sq_eq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, accVec, acceptingFinalVec, Complex.ofReal_sum]
    refine sum_congr rfl fun ((v, m), r) _ => ?_
    by_cases hv : v ∈ (parallelRepeatVerifier V k).acc
    · simp only [hv, ↓reduceIte]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · simp [hv]
  -- Insert canceling dual operators `Aop = (Z₂^{-1/2})^{⊗ k}` and `Bop = (Z₂^{1/2})^{⊗ k}`.
  have hsqrt_pd : (CFC.sqrt w.Z₂).PosDef := by
    rw [CFC.sqrt_eq_real_sqrt w.Z₂ w.posDef₂.posSemidef.nonneg,
      cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]
    exact w.posDef₂.isHermitian.posDef_cfc_iff.mpr fun i =>
      Real.sqrt_pos.mpr (w.posDef₂.eigenvalues_pos i)
  let Aop : Matrix (Fin k → VReg) (Fin k → VReg) ℂ := kroneckerPow (CFC.sqrt w.Z₂)⁻¹ k
  let Bop : Matrix (Fin k → VReg) (Fin k → VReg) ℂ := kroneckerPow (CFC.sqrt w.Z₂) k
  have hinner_lift :
      ⟪liftVOp Bop φ₂_joint, liftVOp Aop φ₁_afterP⟫_ℂ = ⟪φ₂_joint, φ₁_afterP⟫_ℂ := by
    have hBA : Bopᴴ * Aop = 1 := by
      dsimp only [Aop, Bop]
      rw [kroneckerPow_conjTranspose, hsqrt_pd.isHermitian.eq, ← kroneckerPow_mul,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hsqrt_pd.isUnit),
        kroneckerPow_one_matrix]
    rw [inner_liftVOp, hBA]
    sum_ring [PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type, Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ite_true, Complex.star_def]
  -- Bound the two lifted norms via the Kronecker-lifted channel bounds and apply Cauchy–Schwarz.
  have hbound1 : ‖liftVOp Aop φ₁_afterP‖ ^ 2 ≤ w.μ₁ ^ k := by
    have hAA : Aopᴴ * Aop = kroneckerPow w.Z₂⁻¹ k := by
      dsimp only [Aop]
      rw [kroneckerPow_conjTranspose, hsqrt_pd.inv.isHermitian.eq, ← kroneckerPow_mul,
        ← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self w.Z₂ w.posDef₂.posSemidef.nonneg]
    rw [norm_sq_liftVOp, hAA, partialTraceRight_qip3_afterP]
    have hσk_dm := (isDensityMatrix_pureState P.norm_initState).partialTraceRight
    have hdiff_nn :
        0 ≤ ((kroneckerPow w.Z₁ k - kroneckerPow w.Z₂⁻¹ k) *
          qip3Channel1 Vk (partialTraceRight (pureState P.initState))).trace.re :=
      (w.posDef₂.inv.posSemidef.kroneckerPow_sub w.dom k).re_trace_mul_nonneg
        (isDensityMatrix_qip3Channel1 Vk hσk_dm).posSemidef
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at hdiff_nn
    linarith [channel1_kroneckerPow_bound V w.posDef₁.posSemidef w.bound₁ k _ hσk_dm]
  have hbound2 : ‖liftVOp Bop φ₂_joint‖ ^ 2 ≤ P.acceptProb * w.μ₂ ^ k := by
    have hBB : Bopᴴ * Bop = kroneckerPow w.Z₂ k := by
      dsimp only [Bop]
      rw [kroneckerPow_conjTranspose, hsqrt_pd.isHermitian.eq, ← kroneckerPow_mul,
        CFC.sqrt_mul_sqrt_self w.Z₂ w.posDef₂.posSemidef.nonneg]
    rw [norm_sq_liftVOp, hBB, partialTraceRight_qip3_accStep Vk P hp_pos, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left
      (channel2_kroneckerPow_bound V w.posDef₂.posSemidef w.pos₂.le w.bound₂ k _ hτk_dm) hp_pos.le
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (liftVOp Bop φ₂_joint) (liftVOp Aop φ₁_afterP)
  rw [hinner_lift, hinner_p, Complex.norm_real, Real.norm_of_nonneg hp_pos.le] at hcs
  have hsq_le : P.acceptProb * P.acceptProb ≤ P.acceptProb * (w.μ₁ * w.μ₂) ^ k :=
    calc P.acceptProb * P.acceptProb = P.acceptProb ^ 2 := (sq _).symm
      _ ≤ (‖liftVOp Bop φ₂_joint‖ * ‖liftVOp Aop φ₁_afterP‖) ^ 2 :=
        pow_le_pow_left₀ hp_pos.le hcs 2
      _ = ‖liftVOp Bop φ₂_joint‖ ^ 2 * ‖liftVOp Aop φ₁_afterP‖ ^ 2 := mul_pow _ _ 2
      _ ≤ (P.acceptProb * w.μ₂ ^ k) * w.μ₁ ^ k :=
        mul_le_mul hbound2 hbound1 (sq_nonneg _)
          (mul_nonneg hp_pos.le (pow_nonneg w.pos₂.le k))
      _ = P.acceptProb * (w.μ₁ * w.μ₂) ^ k := by
        rw [mul_pow]
        ring
  exact le_of_mul_le_mul_left hsq_le hp_pos

/-- Single-instance finite-dimensional parallel-repetition soundness step toward uniform
`QIP(3, 1, b) ⊆ QIP(3, 1, b ^ k)` (#12378; not the uniform complexity-class theorem of
[KitaevWatrous2000] Theorem 6 or [Watrous2008] Theorem 12): for any fixed 3-message
finite-dimensional verifier `V` with `qipUnitaryValue V ≤ s` (`0 ≤ s`) and any `k : ℕ`, the
`k`-fold parallel AND verifier `parallelRepeatVerifier V k` has soundness at most `s ^ k` against
arbitrary entangled finite-dimensional provers. -/
theorem qip3_parallel_soundness (V : QIPVerifier 3 VReg MReg) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : qipUnitaryValue V ≤ s) (k : ℕ) :
    qipUnitaryValue (parallelRepeatVerifier V k) ≤ s ^ k := by
  cases k with
  | zero => simpa only [pow_zero] using qipUnitaryValue_le_one (parallelRepeatVerifier V 0)
  | succ k' =>
    let k := k' + 1
    rw [qipUnitaryValue_le_iff]
    intro d P
    by_contra hgt
    push Not at hgt
    have hp_pos : 0 < P.acceptProb := lt_of_le_of_lt (pow_nonneg hs0 k) hgt
    have h2k_pos : (0 : ℝ) < 2 * k := by positivity
    have h2k_cast : (2 * k : ℝ) = ((2 * k : ℕ) : ℝ) := by
      push_cast
      ring
    have hrt : Real.sqrt s < P.acceptProb ^ ((1 : ℝ) / (2 * k)) := by
      rw [← Real.rpow_lt_rpow_iff (Real.sqrt_nonneg s) (Real.rpow_nonneg hp_pos.le _) h2k_pos,
        ← Real.rpow_mul hp_pos.le, one_div_mul_cancel h2k_pos.ne', Real.rpow_one,
        h2k_cast, Real.rpow_natCast, pow_mul, Real.sq_sqrt hs0]
      exact hgt
    let lam : ℝ := (Real.sqrt s + P.acceptProb ^ ((1 : ℝ) / (2 * k))) / 2
    have hlam_gt : Real.sqrt s < lam := by
      dsimp only [lam]
      linarith
    have hlam_lt : lam < P.acceptProb ^ ((1 : ℝ) / (2 * k)) := by
      dsimp only [lam]
      linarith
    have hlam_pow_lt : (lam ^ 2) ^ k < P.acceptProb := by
      have h := Real.rpow_lt_rpow (lt_of_le_of_lt (Real.sqrt_nonneg s) hlam_gt).le
        hlam_lt h2k_pos
      rwa [← Real.rpow_mul hp_pos.le, one_div_mul_cancel h2k_pos.ne', Real.rpow_one,
        h2k_cast, Real.rpow_natCast, pow_mul] at h
    obtain ⟨w, hw_prod⟩ := exists_dual_witness V hs hlam_gt
    have hle := acceptProb_le_of_dual_witness V P hp_pos w
    have hprod_le := pow_le_pow_left₀ (mul_nonneg w.pos₁.le w.pos₂.le) hw_prod k
    linarith [hle.trans hprod_le]

end ParallelSoundness

universe u

/-- Single-instance finite-dimensional error-amplification step toward uniform
`QIP(3, 1, b) ⊆ QIP(3, 1, 2 ^ (-r))` (#12378; not the uniform complexity-class theorem): for any
soundness threshold `s ∈ [0, 1)` and any target error `ε > 0`, there exists a single repetition
count `k` (depending only on `s` and `ε`) such that for every fixed 3-message finite-dimensional
verifier `V`, `parallelRepeatVerifier V k` preserves perfect completeness `1` and drives any
soundness bound `qipUnitaryValue V ≤ s` to at most `ε` against arbitrary entangled provers. -/
theorem qip3_parallel_amplification_arbitrary {s ε : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hε : 0 < ε) :
    ∃ k : ℕ,
      ∀ {VReg MReg : Type u} [Fintype VReg] [DecidableEq VReg]
        [Fintype MReg] [DecidableEq MReg] (V : QIPVerifier 3 VReg MReg),
        ((∃ (d : ℕ) (P : UnitaryProver V (Fin (d + 1))), P.acceptProb = 1) →
          qipUnitaryValue (parallelRepeatVerifier V k) = 1) ∧
        (qipUnitaryValue V ≤ s →
          qipUnitaryValue (parallelRepeatVerifier V k) ≤ ε) := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hs1
  refine ⟨k, fun V => ⟨?_, fun hs => (qip3_parallel_soundness V hs0 hs k).trans hk.le⟩⟩
  rintro ⟨_, P, hP⟩
  exact (qip3_parallel_perfect_completeness hP k).2

end Cslib.Quantum
