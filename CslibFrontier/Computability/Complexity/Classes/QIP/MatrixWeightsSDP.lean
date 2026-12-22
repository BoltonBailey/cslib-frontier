/-
Copyright (c) 2026 Karn Seth, Johannes Bausch, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.QIP.Amplification.PrimalChannels
public import CslibFrontier.Computability.Complexity.Classes.QIP.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.MMWU
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Exponential
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerNorm
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Multiplicative Weights SDP Separation for 3-Message `QIP`

This module formalizes the primal Matrix Multiplicative Weights Update (MMWU) semidefinite-program
separation for finite-dimensional 3-message quantum interactive proof verifiers
(`QIPVerifier 3 VReg MReg`), following the Jain–Ji–Upadhyay–Watrous / Watrous minimax SDP
framework ([Watrous2008], [Watrous2018], [KitaevWatrous2000], [AroraHazanKale2012]).

## Scope

This module proves the **single-instance, finite-dimensional** `QIPVerifier 3 VReg MReg`
equivalence and MMWU decision separation:

* `Cslib.Quantum.exists_feasible_of_prover` maps any `UnitaryProver V PReg` to a primal density
  pair `(ξ, σ)` on `(VReg × MReg)` and `MReg` satisfying `partialTraceRight ξ = qip3Channel1 V σ`
  and `(qip3AcceptOp V * ξ).trace.re = P.acceptProb`.
* `Cslib.Quantum.exists_prover_of_nearFeasible`,
  `Cslib.Quantum.sqrt_qipUnitaryValue_ge_of_nearFeasible`, and
  `Cslib.Quantum.not_nearFeasible_of_qipUnitaryValue_le` prove via `exists_purification` and
  `exists_localUnitary_norm_sub_sq_le_traceNorm` that any pair `(ξ, σ)` with
  `γ ≤ (qip3AcceptOp V * ξ).trace.re` and
  `Matrix.traceNorm (partialTraceRight ξ - qip3Channel1 V σ) ≤ η` yields a unitary prover achieving
  `√γ ≤ √(qipUnitaryValue V) + √η` (with `PReg = MReg × (VReg × MReg)`).
* `Cslib.Quantum.qip3MMWU_separates` and `Cslib.Quantum.qip3ExactMMWU_separates` separate
  `c ≤ qipUnitaryValue V` from `qipUnitaryValue V ≤ s` (`s < c`) in
  `T = qip3MMWURounds VReg MReg c s = O(log (|VReg| * |MReg|²) / (c - s)⁴)` MMWU steps using both
  exact matrix exponentials and any `η`-accurate Hermitian matrix-exponential oracle within
  `η ≤ qip3MMWUTol VReg MReg c s = ((c - s)² / 1536) * exp (-((c - s)² / 512) * T)`.

Bridging uniform `UniformInteractiveVerifier` families to `QIPVerifier 3` with completeness
amplification and constructing `NC`/`PolySpace` truncated matrix-exponential approximants remain
separate follow-up steps toward uniform `QIP ⊆ PSPACE`.
-/

public section

open Finset Matrix Cslib.Matrix.MMWU
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

namespace Cslib.Quantum

/-! ### Primal SDP Operators and Adjoint Identities -/

section PrimalOperators

variable {VReg MReg : Type*} [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

/-- Effective acceptance observable `V₁ᴴ (Π_acc ⊗ I_M) V₁` acting on the pre-final joint
register `VReg × MReg` of a 3-message verifier `V`. -/
@[expose] noncomputable def qip3AcceptOp (V : QIPVerifier 3 VReg MReg) :
    Matrix (VReg × MReg) (VReg × MReg) ℂ :=
  (V.step ⟨1, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)ᴴ * qip3AccProj V *
    (V.step ⟨1, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)

/-- Adjoint of `qip3Channel1 V`, mapping Hermitian operators on `VReg` to Hermitian operators on
`MReg` via `Φ₁ᴴ(Y) = ⟨v₀| V₀ᴴ (Y ⊗ I_M) V₀ |v₀⟩`. -/
@[expose] noncomputable def qip3InitChannelAdjoint (V : QIPVerifier 3 VReg MReg)
    (Y : Matrix VReg VReg ℂ) : Matrix MReg MReg ℂ :=
  ((V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)ᴴ *
      (Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) *
      (V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)).submatrix
    (Prod.mk V.v0) (Prod.mk V.v0)

private theorem isHermitian_kronecker {α β : Type*}
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).IsHermitian := by
  rw [IsHermitian, conjTranspose_kronecker, hA.eq, hB.eq]

/-- `qip3AcceptOp V` is Hermitian. -/
theorem isHermitian_qip3AcceptOp (V : QIPVerifier 3 VReg MReg) :
    (qip3AcceptOp V).IsHermitian := by
  let V₁ : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨1, by decide⟩
  have hP : (qip3AccProj V).IsHermitian :=
    isHermitian_kronecker (isHermitian_projSubset V.acc) isHermitian_one
  change (V₁ᴴ * qip3AccProj V * V₁)ᴴ = V₁ᴴ * qip3AccProj V * V₁
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hP.eq, Matrix.mul_assoc]

private theorem posSemidef_qip3AcceptOp (V : QIPVerifier 3 VReg MReg) :
    (qip3AcceptOp V).PosSemidef := by
  let V₁ : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨1, by decide⟩
  have hdiag : (projSubset V.acc).PosSemidef :=
    Matrix.PosSemidef.diagonal fun v => by by_cases hv : v ∈ V.acc <;> simp [hv]
  have hP_pos : (qip3AccProj V).PosSemidef := by
    simpa only [qip3AccProj] using hdiag.kronecker Matrix.PosSemidef.one
  simpa only [qip3AcceptOp, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using
    hP_pos.conjTranspose_mul_mul_same V₁

/-- `qip3AcceptOp V` has `L2Operator` norm at most `1`. -/
theorem l2_opNorm_qip3AcceptOp_le_one (V : QIPVerifier 3 VReg MReg) :
    ‖qip3AcceptOp V‖ ≤ 1 := by
  let V₁ : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨1, by decide⟩
  have hV₁ : V₁ᴴ * V₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp (V.step ⟨1, by decide⟩).property
  have hP_le : (1 - qip3AccProj V).PosSemidef := by
    have hsub_pos : (1 - projSubset V.acc).PosSemidef := by
      have h1 : (1 - projSubset V.acc : Matrix VReg VReg ℂ) =
          diagonal fun v => if v ∈ V.acc then (0 : ℂ) else 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij
          by_cases hi : i ∈ V.acc <;> simp [projSubset, hi]
        · simp [projSubset, hij]
      rw [h1]
      exact Matrix.PosSemidef.diagonal fun v => by by_cases hv : v ∈ V.acc <;> simp [hv]
    have hkr_eq : (1 - projSubset V.acc) ⊗ₖ (1 : Matrix MReg MReg ℂ) = 1 - qip3AccProj V := by
      ext ⟨v, m⟩ ⟨v', m'⟩
      by_cases hv : v = v' <;> by_cases hm : m = m' <;>
        simp [qip3AccProj, projSubset, Matrix.kroneckerMap_apply, hv, hm]
    exact hkr_eq ▸ hsub_pos.kronecker Matrix.PosSemidef.one
  have hlo : -((1 : ℝ) • (1 : Matrix (VReg × MReg) (VReg × MReg) ℂ)) ≤ qip3AcceptOp V := by
    rw [Matrix.le_iff, sub_neg_eq_add, one_smul]
    exact (posSemidef_qip3AcceptOp V).add Matrix.PosSemidef.one
  have hhi : qip3AcceptOp V ≤ (1 : ℝ) • (1 : Matrix (VReg × MReg) (VReg × MReg) ℂ) := by
    rw [Matrix.le_iff, one_smul]
    have hconj : V₁ᴴ * (1 - qip3AccProj V) * V₁ = 1 - qip3AcceptOp V := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV₁, qip3AcceptOp]
    rw [← hconj]
    simpa only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc] using
      hP_le.conjTranspose_mul_mul_same V₁
  exact (l2_opNorm_le_iff_loewner (isHermitian_qip3AcceptOp V) zero_le_one).mpr ⟨hlo, hhi⟩

/-- `qip3InitChannelAdjoint V Y` is Hermitian whenever `Y` is Hermitian. -/
theorem isHermitian_qip3InitChannelAdjoint (V : QIPVerifier 3 VReg MReg) {Y : Matrix VReg VReg ℂ}
    (hY : Y.IsHermitian) : (qip3InitChannelAdjoint V Y).IsHermitian := by
  let V₀ : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨0, by decide⟩
  have hY1 : (Y ⊗ₖ (1 : Matrix MReg MReg ℂ)).IsHermitian :=
    isHermitian_kronecker hY isHermitian_one
  have hmid : (V₀ᴴ * (Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) * V₀).IsHermitian := by
    change (V₀ᴴ * (Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) * V₀)ᴴ = _
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hY1.eq, Matrix.mul_assoc]
  exact hmid.submatrix (Prod.mk V.v0)

/-- `qip3InitChannelAdjoint V` is a contraction: `‖Φ₁ᴴ(Y)‖ ≤ ‖Y‖`. -/
theorem l2_opNorm_qip3InitChannelAdjoint_le (V : QIPVerifier 3 VReg MReg)
    (Y : Matrix VReg VReg ℂ) :
    ‖qip3InitChannelAdjoint V Y‖ ≤ ‖Y‖ := by
  let V₀ : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨0, by decide⟩
  have hV₀_mem : V₀ ∈ unitaryGroup (VReg × MReg) ℂ := (V.step ⟨0, by decide⟩).property
  have hV₀ : ‖V₀‖ ≤ 1 := Cslib.ForMathlib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup hV₀_mem
  have hV₀_ct : ‖V₀ᴴ‖ ≤ 1 := by
    change ‖((star (V.step ⟨0, by decide⟩) : unitaryGroup (VReg × MReg) ℂ) :
      Matrix (VReg × MReg) (VReg × MReg) ℂ)‖ ≤ 1
    exact Cslib.ForMathlib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup
      (star (V.step ⟨0, by decide⟩)).property
  calc ‖qip3InitChannelAdjoint V Y‖
      ≤ ‖V₀ᴴ * (Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) * V₀‖ :=
        Cslib.ForMathlib.Matrix.l2_opNorm_submatrix_le_of_injective
          (Prod.mk_right_injective V.v0) (Prod.mk_right_injective V.v0) _
    _ ≤ ‖V₀ᴴ * (Y ⊗ₖ (1 : Matrix MReg MReg ℂ))‖ * ‖V₀‖ := norm_mul_le _ _
    _ ≤ (‖V₀ᴴ‖ * ‖Y ⊗ₖ (1 : Matrix MReg MReg ℂ)‖) * ‖V₀‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖Y‖) * 1 := by
        gcongr
        exact Matrix.l2_opNorm_kronecker_one_le Y
    _ = ‖Y‖ := by ring

/-- Trace duality `Tr(Φ₁ᴴ(Y) σ) = Tr(Y Φ₁(σ))`. -/
theorem trace_qip3InitChannelAdjoint_mul (V : QIPVerifier 3 VReg MReg)
    (Y : Matrix VReg VReg ℂ) (σ : Matrix MReg MReg ℂ) :
    (qip3InitChannelAdjoint V Y * σ).trace = (Y * qip3Channel1 V σ).trace := by
  let V₀ : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨0, by decide⟩
  calc (qip3InitChannelAdjoint V Y * σ).trace
      = ((V₀ᴴ * (Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) * V₀) * (pureState (ket V.v0) ⊗ₖ σ)).trace := by
          symm
          exact trace_mul_pureState_ket_kronecker _ V.v0 σ
    _ = ((Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) * (V₀ * (pureState (ket V.v0) ⊗ₖ σ) * V₀ᴴ)).trace := by
          rw [Matrix.mul_assoc V₀ᴴ, Matrix.mul_assoc V₀ᴴ, Matrix.trace_mul_comm V₀ᴴ]
          simp only [Matrix.mul_assoc]
    _ = (Y * qip3Channel1 V σ).trace := trace_kronecker_one_mul Y _

end PrimalOperators

/-! ### Exact Primal SDP Characterization of `qipUnitaryValue` -/

section PrimalEquivalence

variable {VReg MReg PReg : Type*} [Fintype VReg] [DecidableEq VReg]
  [Fintype MReg] [DecidableEq MReg] [Fintype PReg] [DecidableEq PReg]

omit [Fintype VReg] in
private theorem partialTraceRight_partialTraceRight_eq {ι κ τ : Type*}
    [Fintype κ] [Fintype τ] (ρ : Matrix ((ι × κ) × τ) ((ι × κ) × τ) ℂ) :
    partialTraceRight (partialTraceRight ρ) =
      partialTraceRight (ρ.submatrix (Equiv.prodAssoc ι κ τ).symm
        (Equiv.prodAssoc ι κ τ).symm) := by
  ext i₁ i₂
  simp only [partialTraceRight_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply]
  rw [Fintype.sum_prod_type]

private theorem qip3_acceptOp_eq (V : QIPVerifier 3 VReg MReg)
    (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    acceptProbVec V.acc (unitaryEquiv (unitaryLeft (V.step ⟨1, by decide⟩)) ψ) =
      (qip3AcceptOp V * partialTraceRight (pureState ψ)).trace.re := by
  rw [← acceptProbDensity_pureState, unitaryEquiv_pureState]
  let V₁ : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨1, by decide⟩
  have hL : (unitaryLeft (τ := PReg) (V.step ⟨1, by decide⟩) :
      Matrix ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) ℂ) =
      V₁ ⊗ₖ (1 : Matrix PReg PReg ℂ) := rfl
  unfold acceptProbDensity
  rw [hL, trace_kronecker_one_mul, partialTraceRight_kronecker_conj_unitary _ (one_mem _)]
  congr 1
  calc (qip3AccProj V * (V₁ * partialTraceRight (pureState ψ) * V₁ᴴ)).trace
      = ((qip3AccProj V * V₁ * partialTraceRight (pureState ψ)) * V₁ᴴ).trace := by
          simp only [Matrix.mul_assoc]
    _ = (V₁ᴴ * (qip3AccProj V * V₁ * partialTraceRight (pureState ψ))).trace :=
          Matrix.trace_mul_comm _ V₁ᴴ
    _ = (qip3AcceptOp V * partialTraceRight (pureState ψ)).trace := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
          rfl

private theorem partialTraceRight_initVec (V : QIPVerifier 3 VReg MReg)
    (P : UnitaryProver V PReg) :
    partialTraceRight (pureState P.initVec) =
      pureState (ket V.v0) ⊗ₖ partialTraceRight (pureState P.initState) := by
  ext ⟨v₁, m₁⟩ ⟨v₂, m₂⟩
  simp only [UnitaryProver.initVec, show (3 : ℕ) % 2 = 1 by decide, ↓reduceIte,
    partialTraceRight_apply, pureState_apply, reindexVec_apply, Equiv.symm_symm,
    prodState_apply, kroneckerMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Equiv.prodAssoc_apply, star_mul']
  ring

private theorem partialTraceRight_stateAfter_zero (V : QIPVerifier 3 VReg MReg)
    (P : UnitaryProver V PReg) :
    partialTraceRight (pureState (P.stateAfter 0 (by decide))) =
      (V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ) *
        (pureState (ket V.v0) ⊗ₖ partialTraceRight (pureState P.initState)) *
        (V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)ᴴ := by
  have hψ₀_eq : pureState (P.stateAfter 0 (by decide)) =
      ((V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ) ⊗ₖ
        (1 : Matrix PReg PReg ℂ)) * pureState P.initVec *
      ((V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ) ⊗ₖ
        (1 : Matrix PReg PReg ℂ))ᴴ := by
    simpa only [UnitaryProver.stateAfter, unitaryLeft, kronUnitary, OneMemClass.coe_one] using
      unitaryEquiv_pureState (unitaryLeft (τ := PReg) (V.step ⟨0, by decide⟩)) P.initVec
  rw [hψ₀_eq, partialTraceRight_kronecker_conj_unitary _ (one_mem _), partialTraceRight_initVec]

/-- Every `UnitaryProver V PReg` yields a feasible primal SDP pair `(ξ, σ)` with
`partialTraceRight ξ = qip3Channel1 V σ` and `(qip3AcceptOp V * ξ).trace.re = P.acceptProb`. -/
theorem exists_feasible_of_prover (V : QIPVerifier 3 VReg MReg) (P : UnitaryProver V PReg) :
    ∃ (ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ) (σ : Matrix MReg MReg ℂ),
      IsDensityMatrix ξ ∧ IsDensityMatrix σ ∧
        partialTraceRight ξ = qip3Channel1 V σ ∧
        (qip3AcceptOp V * ξ).trace.re = P.acceptProb := by
  let ψ₀ : EuclideanSpace ℂ ((VReg × MReg) × PReg) := P.stateAfter 0 (by decide)
  let ψ₁ : EuclideanSpace ℂ ((VReg × MReg) × PReg) :=
    unitaryEquiv (unitaryRight (P.turn ⟨0, by decide⟩)) ψ₀
  let ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ := partialTraceRight (pureState ψ₁)
  let σ : Matrix MReg MReg ℂ := partialTraceRight (pureState P.initState)
  have hψ₁_norm : ‖ψ₁‖ = 1 := by
    simpa only [ψ₁, LinearIsometryEquiv.norm_map] using P.norm_stateAfter 0 (by decide)
  refine ⟨ξ, σ, (isDensityMatrix_pureState hψ₁_norm).partialTraceRight,
    (isDensityMatrix_pureState P.norm_initState).partialTraceRight, ?_, ?_⟩
  · let e : (VReg × MReg) × PReg ≃ VReg × (MReg × PReg) := Equiv.prodAssoc VReg MReg PReg
    let U : unitaryGroup (MReg × PReg) ℂ := P.turn ⟨0, by decide⟩
    have hU : (U : Matrix (MReg × PReg) (MReg × PReg) ℂ)ᴴ *
        (U : Matrix (MReg × PReg) (MReg × PReg) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp U.property
    have hR : ((unitaryRight (ι := VReg) U :
        Matrix ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) ℂ)).submatrix e.symm e.symm =
        (1 : Matrix VReg VReg ℂ) ⊗ₖ (U : Matrix (MReg × PReg) (MReg × PReg) ℂ) := by
      ext ⟨v, mp⟩ ⟨v', mp'⟩
      simp [unitaryRight, reindexUnitary, kronUnitary, e, Matrix.submatrix_apply]
    have hR_ct : ((unitaryRight (ι := VReg) U :
        Matrix ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) ℂ)ᴴ).submatrix e.symm e.symm =
        ((1 : Matrix VReg VReg ℂ) ⊗ₖ
          (U : Matrix (MReg × PReg) (MReg × PReg) ℂ))ᴴ := by
      ext ⟨v, mp⟩ ⟨v', mp'⟩
      simp [unitaryRight, reindexUnitary, kronUnitary, e, Matrix.submatrix_apply]
    have hsub_mul (A B : Matrix ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) ℂ) :
        (A * B).submatrix e.symm e.symm =
          A.submatrix e.symm e.symm * B.submatrix e.symm e.symm := by
      simpa only [Equiv.apply_symm_apply] using
        (Matrix.submatrix_mul_equiv A B e.symm e.symm e.symm).symm
    have hψ₁_re : partialTraceRight ξ = partialTraceRight (partialTraceRight (pureState ψ₀)) := by
      rw [show ξ = partialTraceRight (pureState ψ₁) from rfl,
        partialTraceRight_partialTraceRight_eq]
      rw [show pureState ψ₁ = _ from unitaryEquiv_pureState _ _]
      rw [hsub_mul, hsub_mul, hR, hR_ct]
      have hkraus := partialTraceRight_kraus (ι := VReg) (Finset.univ : Finset Unit)
        (fun _ => (U : Matrix (MReg × PReg) (MReg × PReg) ℂ))
        (by simpa only [Finset.univ_unique, Finset.sum_singleton] using hU)
        ((pureState ψ₀).submatrix e.symm e.symm)
      simp only [Finset.univ_unique, Finset.sum_singleton] at hkraus
      rw [hkraus, ← partialTraceRight_partialTraceRight_eq]
    rw [hψ₁_re, show partialTraceRight (pureState ψ₀) = _ from
      partialTraceRight_stateAfter_zero V P]
    rfl
  · symm
    have hfinal : P.finalState = unitaryEquiv (unitaryLeft (V.step ⟨1, by decide⟩)) ψ₁ := rfl
    rw [UnitaryProver.acceptProb, hfinal, qip3_acceptOp_eq]

omit [DecidableEq MReg] [DecidableEq PReg] in
private theorem sqrt_acceptProbVec_sub_le (acc : Finset VReg)
    (x y : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    Real.sqrt (acceptProbVec acc x) - Real.sqrt (acceptProbVec acc y) ≤ ‖x - y‖ := by
  let proj (z : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
      EuclideanSpace ℂ ((VReg × MReg) × PReg) :=
    WithLp.toLp 2 fun p => if p.1.1 ∈ acc then z.ofLp p else 0
  have hnorm (z : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
      ‖proj z‖ = Real.sqrt (acceptProbVec acc z) := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp only [acceptProbVec, measureProb, Finset.sum_filter]
    exact congrArg Real.sqrt <| Finset.sum_congr rfl fun p _ => by
      by_cases hp : p.1.1 ∈ acc <;> simp [proj, hp]
  have hproj_sub : ‖proj x - proj y‖ ≤ ‖x - y‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_le_sum fun p _ => by by_cases hp : p.1.1 ∈ acc <;> simp [proj, hp]
  exact hnorm x ▸ hnorm y ▸ (norm_sub_norm_le (proj x) (proj y)).trans hproj_sub

/-- Explicit prover construction from any near-feasible primal SDP pair `(ξ, σ)`. -/
theorem exists_prover_of_nearFeasible (V : QIPVerifier 3 VReg MReg)
    {ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ} {σ : Matrix MReg MReg ℂ}
    (hξ : IsDensityMatrix ξ) (hσ : IsDensityMatrix σ) {γ η : ℝ}
    (hacc : γ ≤ (qip3AcceptOp V * ξ).trace.re)
    (htr : Matrix.traceNorm (partialTraceRight ξ - qip3Channel1 V σ) ≤ η) :
    ∃ P : UnitaryProver V (MReg × (VReg × MReg)),
      Real.sqrt γ ≤ Real.sqrt P.acceptProb + Real.sqrt η := by
  obtain ⟨φσ, hφσ_norm, hφσ_tr⟩ := exists_purification hσ
  obtain ⟨φξ, hφξ_norm, hφξ_tr⟩ := exists_purification hξ
  let Anc := MReg × (VReg × MReg)
  let e : (VReg × MReg) × Anc ≃ VReg × (MReg × Anc) := Equiv.prodAssoc VReg MReg Anc
  let initS : EuclideanSpace ℂ (MReg × Anc) :=
    reindexVec (Equiv.prodAssoc _ _ _) (prodState φσ (ket (V.v0, V.m0)))
  have hinitS_norm : ‖initS‖ = 1 := by simp [initS, norm_prodState, hφσ_norm]
  have hinitS_pt : partialTraceRight (pureState initS) = σ := Matrix.ext fun m₁ m₂ => by
    simpa [initS, Anc, partialTraceRight_apply, pureState_apply, ket_apply,
      Fintype.sum_prod_type] using congrFun (congrFun hφσ_tr m₁) m₂
  let P₀ : UnitaryProver V Anc := ⟨(V.m0, (V.v0, V.m0)), initS, hinitS_norm, fun _ => 1⟩
  let ψ₀_V : EuclideanSpace ℂ (VReg × (MReg × Anc)) := reindexVec e (P₀.stateAfter 0 (by decide))
  have hψ₀_V_tr : partialTraceRight (pureState ψ₀_V) = qip3Channel1 V σ := by
    rw [pureState_reindexVec, ← partialTraceRight_partialTraceRight_eq,
      partialTraceRight_stateAfter_zero V P₀, hinitS_pt]
    rfl
  let ψ₁' : EuclideanSpace ℂ ((VReg × MReg) × Anc) :=
    reindexVec ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (.refl _) (Equiv.prodComm _ _)))
      (prodState φξ (ket V.m0))
  have hψ₁'_pt : partialTraceRight (pureState ψ₁') = ξ := Matrix.ext fun vm₁ vm₂ => by
    simpa [ψ₁', Anc, partialTraceRight_apply, pureState_apply, ket_apply,
      Fintype.sum_prod_type] using congrFun (congrFun hφξ_tr vm₁) vm₂
  obtain ⟨U, hU, hdist⟩ := exists_localUnitary_norm_sub_sq_le_traceNorm ψ₀_V (reindexVec e ψ₁')
    (by simpa only [ψ₀_V, LinearIsometryEquiv.norm_map] using P₀.norm_stateAfter 0 (by decide))
    (by simp [ψ₁', norm_prodState, hφξ_norm])
  let P : UnitaryProver V Anc := ⟨(V.m0, (V.v0, V.m0)), initS, hinitS_norm, fun _ => ⟨U, hU⟩⟩
  let ψ₁_P : EuclideanSpace ℂ ((VReg × MReg) × Anc) :=
    unitaryEquiv (unitaryRight (ι := VReg) ⟨U, hU⟩) (P.stateAfter 0 (by decide))
  have hdiff_norm : ‖ψ₁' - ψ₁_P‖ ≤ Real.sqrt η := by
    have hre : ψ₁_P - ψ₁' = reindexVec e.symm
        (WithLp.toLp 2 (((1 : Matrix VReg VReg ℂ) ⊗ₖ U) *ᵥ ψ₀_V.ofLp) - reindexVec e ψ₁') := by
      rw [show ψ₁_P = reindexVec e.symm (unitaryEquiv (kronUnitary 1 ⟨U, hU⟩) ψ₀_V) from
        unitaryEquiv_reindexUnitary _ _ _, show ψ₁' = reindexVec e.symm (reindexVec e ψ₁') from
        ((reindexVec e).symm_apply_apply ψ₁').symm, ← map_sub]
      rfl
    refine (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt ?_)
    rw [norm_sub_rev, hre, LinearIsometryEquiv.norm_map]
    refine hdist.trans ?_
    rw [hψ₀_V_tr, pureState_reindexVec, ← partialTraceRight_partialTraceRight_eq,
      hψ₁'_pt, ← neg_sub, traceNorm_neg]
    exact htr
  refine ⟨P, ?_⟩
  have hacc_ψ₁' : γ ≤
      acceptProbVec V.acc (unitaryEquiv (unitaryLeft (V.step ⟨1, by decide⟩)) ψ₁') := by
    rwa [qip3_acceptOp_eq, hψ₁'_pt]
  have hsub := sqrt_acceptProbVec_sub_le V.acc
    (unitaryEquiv (unitaryLeft (V.step ⟨1, by decide⟩)) ψ₁') P.finalState
  have hnorm_final :
      ‖unitaryEquiv (unitaryLeft (V.step ⟨1, by decide⟩)) ψ₁' - P.finalState‖ = ‖ψ₁' - ψ₁_P‖ := by
    rw [show P.finalState = unitaryEquiv (unitaryLeft (V.step ⟨1, by decide⟩)) ψ₁_P from rfl,
      ← map_sub]
    exact (unitaryEquiv (unitaryLeft (τ := Anc) (V.step ⟨1, by decide⟩))).norm_map _
  change Real.sqrt (acceptProbVec V.acc _) - Real.sqrt P.acceptProb ≤ _ at hsub
  linarith [Real.sqrt_le_sqrt hacc_ψ₁']

/-- **Primal SDP soundness**: any density-matrix pair `(ξ, σ)` achieving acceptance `≥ γ` and
marginal trace-norm violation `Matrix.traceNorm (Tr_M(ξ) - Φ₁(σ)) ≤ η` satisfies
`√γ ≤ √(qipUnitaryValue V) + √η`. -/
theorem sqrt_qipUnitaryValue_ge_of_nearFeasible (V : QIPVerifier 3 VReg MReg)
    {ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ} {σ : Matrix MReg MReg ℂ}
    (hξ : IsDensityMatrix ξ) (hσ : IsDensityMatrix σ) {γ η : ℝ}
    (hacc : γ ≤ (qip3AcceptOp V * ξ).trace.re)
    (htr : Matrix.traceNorm (partialTraceRight ξ - qip3Channel1 V σ) ≤ η) :
    Real.sqrt γ ≤ Real.sqrt (qipUnitaryValue V) + Real.sqrt η := by
  obtain ⟨P, hP⟩ := exists_prover_of_nearFeasible V hξ hσ hacc htr
  have : Nonempty (MReg × (VReg × MReg)) := ⟨(V.m0, (V.v0, V.m0))⟩
  have hP_sqrt : Real.sqrt P.acceptProb ≤ Real.sqrt (qipUnitaryValue V) :=
    Real.sqrt_le_sqrt (acceptProb_le_qipUnitaryValue V P)
  linarith

/-- No density pair `(ξ, σ)` can simultaneously achieve acceptance `≥ (c + s) / 2` and
marginal trace-norm violation `≤ (c - s)² / 64` when `qipUnitaryValue V ≤ s` (`s < c`). -/
theorem not_nearFeasible_of_qipUnitaryValue_le (V : QIPVerifier 3 VReg MReg) {c s : ℝ}
    (hsc : s < c) (hno : qipUnitaryValue V ≤ s)
    {ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ} {σ : Matrix MReg MReg ℂ}
    (hξ : IsDensityMatrix ξ) (hσ : IsDensityMatrix σ)
    (hacc : (c + s) / 2 ≤ (qip3AcceptOp V * ξ).trace.re) :
    (c - s) ^ 2 / 64 < Matrix.traceNorm (partialTraceRight ξ - qip3Channel1 V σ) := by
  by_contra hle
  push Not at hle
  have hs0 : 0 ≤ s := (qipUnitaryValue_nonneg V).trans hno
  have hacc_le : (qip3AcceptOp V * ξ).trace.re ≤ 1 := by
    have hle_one := ((l2_opNorm_le_iff_loewner (isHermitian_qip3AcceptOp V) zero_le_one).mp
      (l2_opNorm_qip3AcceptOp_le_one V)).2
    rw [one_smul] at hle_one
    have hnn : 0 ≤ (ξ * (1 - qip3AcceptOp V)).trace.re :=
      hξ.posSemidef.re_trace_mul_nonneg (Matrix.le_iff.mp hle_one)
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Complex.sub_re, hξ.trace_eq_one,
      Complex.one_re, Matrix.trace_mul_comm ξ] at hnn
    linarith
  let g : ℝ := c - s
  have hg_pos : 0 < g := sub_pos.mpr hsc
  have hbound := sqrt_qipUnitaryValue_ge_of_nearFeasible V hξ hσ hacc hle
  have hsqrt_eta : Real.sqrt (g ^ 2 / 64) = g / 8 := by
    rw [show g ^ 2 / 64 = (g / 8) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hsqrt_val : Real.sqrt (qipUnitaryValue V) ≤ Real.sqrt s := Real.sqrt_le_sqrt hno
  have hdiff : Real.sqrt ((c + s) / 2) - Real.sqrt s ≤ g / 8 := by
    linarith [hbound, hsqrt_eta, hsqrt_val]
  have hsum_le : Real.sqrt ((c + s) / 2) + Real.sqrt s ≤ 2 := by
    have h1 : Real.sqrt ((c + s) / 2) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    have h2 : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
    linarith
  have hprod : (Real.sqrt ((c + s) / 2) - Real.sqrt s) * (Real.sqrt ((c + s) / 2) + Real.sqrt s) =
      g / 2 := by
    have ha : Real.sqrt ((c + s) / 2) ^ 2 = (c + s) / 2 := Real.sq_sqrt (by linarith)
    have hb : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0
    nlinarith
  have hsum_nn : 0 ≤ Real.sqrt ((c + s) / 2) + Real.sqrt s := by positivity
  have hmul := mul_le_mul_of_nonneg_right hdiff hsum_nn
  have hrhs : (g / 8) * (Real.sqrt ((c + s) / 2) + Real.sqrt s) ≤ g / 4 := by
    nlinarith
  linarith

end PrimalEquivalence

/-! ### Oracle Separation, Exact & Controlled-Precision MMWU Certificates -/

section MMWUSeparation

variable {VReg MReg : Type*} [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

/-- Honest MMWU separation threshold: `(c + s) / 2 ≤ Re Tr(Q ξ)` and
`Matrix.traceNorm (Tr_M(ξ) - Φ₁(σ)) ≤ (c - s)² / 64`. -/
@[expose] noncomputable def qip3FeasibleCert (V : QIPVerifier 3 VReg MReg) (c s : ℝ)
    (ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ) (σ : Matrix MReg MReg ℂ) : Prop :=
  (c + s) / 2 ≤ (qip3AcceptOp V * ξ).trace.re ∧
    Matrix.traceNorm (partialTraceRight ξ - qip3Channel1 V σ) ≤ (c - s) ^ 2 / 64

/-- Number of primal MMWU rounds `T = ⌈65536 * log(|VReg| * |MReg|²) / (c - s)⁴⌉ + 1`. -/
@[expose] noncomputable def qip3MMWURounds (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    (c s : ℝ) : ℕ :=
  Nat.ceil (65536 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2) / (c - s) ^ 4) + 1

/-- Required matrix-exponential `L2Operator`-norm accuracy for perturbed MMWU:
`((c - s)² / 1536) * exp (-((c - s)² / 512) * qip3MMWURounds VReg MReg c s)`. -/
@[expose] noncomputable def qip3MMWUTol (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    (c s : ℝ) : ℝ :=
  ((c - s) ^ 2 / 1536) *
    Real.exp (-((c - s) ^ 2 / 512 * qip3MMWURounds VReg MReg c s))

open Classical in
/-- Separating gain matrices `(A, B)` for `(ξ, σ)` against threshold `γ`:
if acceptance `< γ`, returns `(qip3AcceptOp V, 0)`; otherwise returns the Helstrom separation pair
`(-(Y ⊗ I_M), Φ₁ᴴ(Y))` where `Y = helstromObservable (Tr_M(ξ) - Φ₁(σ))`. -/
@[expose] noncomputable def qip3OracleGain (V : QIPVerifier 3 VReg MReg) (γ : ℝ)
    (ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ) (σ : Matrix MReg MReg ℂ) :
    Matrix (VReg × MReg) (VReg × MReg) ℂ × Matrix MReg MReg ℂ :=
  if (qip3AcceptOp V * ξ).trace.re < γ then (qip3AcceptOp V, 0)
  else if hΔ : (partialTraceRight ξ - qip3Channel1 V σ).IsHermitian then
    let Y := helstromObservable hΔ
    (-(Y ⊗ₖ (1 : Matrix MReg MReg ℂ)), qip3InitChannelAdjoint V Y)
  else (0, 0)

omit [Fintype VReg] in
private theorem isHermitian_partialTraceRight {ι κ : Type*} [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.IsHermitian) :
    (partialTraceRight ρ).IsHermitian := by
  ext i j
  simp only [partialTraceRight_apply, conjTranspose_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simpa only [Matrix.conjTranspose_apply] using congr_fun (congr_fun hρ.eq (i, k)) (j, k)

private theorem isHermitian_qip3Channel1 (V : QIPVerifier 3 VReg MReg) {σ : Matrix MReg MReg ℂ}
    (hσ : σ.IsHermitian) : (qip3Channel1 V σ).IsHermitian := by
  let V₀ : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨0, by decide⟩
  have hk : (pureState (ket V.v0) ⊗ₖ σ).IsHermitian :=
    isHermitian_kronecker (posSemidef_pureState (ket V.v0)).isHermitian hσ
  have hmid : (V₀ * (pureState (ket V.v0) ⊗ₖ σ) * V₀ᴴ).IsHermitian := by
    change (V₀ * (pureState (ket V.v0) ⊗ₖ σ) * V₀ᴴ)ᴴ = _
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hk.eq, Matrix.mul_assoc]
  exact isHermitian_partialTraceRight hmid

private theorem l2_opNorm_le_one_of_sq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y : Matrix ι ι ℂ} (hY : Y.IsHermitian) (hY2 : Y * Y = 1) : ‖Y‖ ≤ 1 :=
  Cslib.ForMathlib.Matrix.l2_opNorm_le_one_of_mem_unitaryGroup
    (hY.mem_unitaryGroup_of_mul_self hY2)

/-- `qip3OracleGain` always produces Hermitian matrices with `L2Operator` norm at most `1`. -/
theorem qip3OracleGain_isHermitian_and_norm_le_one (V : QIPVerifier 3 VReg MReg) (γ : ℝ)
    (ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ) (σ : Matrix MReg MReg ℂ) :
    let g := qip3OracleGain V γ ξ σ
    (g.1.IsHermitian ∧ g.2.IsHermitian) ∧ (‖g.1‖ ≤ 1 ∧ ‖g.2‖ ≤ 1) := by
  dsimp only [qip3OracleGain]
  split_ifs with h1 hΔ
  · exact ⟨⟨isHermitian_qip3AcceptOp V, Matrix.isHermitian_zero⟩,
      ⟨l2_opNorm_qip3AcceptOp_le_one V, by simp⟩⟩
  · have hYh : (helstromObservable hΔ).IsHermitian := isHermitian_helstromObservable hΔ
    have hYn : ‖helstromObservable hΔ‖ ≤ 1 :=
      l2_opNorm_le_one_of_sq_eq_one hYh (helstromObservable_mul_self hΔ)
    exact ⟨⟨(isHermitian_kronecker hYh isHermitian_one).neg,
      isHermitian_qip3InitChannelAdjoint V hYh⟩,
      ⟨(norm_neg _).trans_le ((Matrix.l2_opNorm_kronecker_one_le _).trans hYn),
      (l2_opNorm_qip3InitChannelAdjoint_le V _).trans hYn⟩⟩
  · exact ⟨⟨Matrix.isHermitian_zero, Matrix.isHermitian_zero⟩, ⟨by simp, by simp⟩⟩

private theorem qip3OracleGain_gap_of_fail (V : QIPVerifier 3 VReg MReg) {γ η_tr : ℝ}
    {ξ_star ξ : Matrix (VReg × MReg) (VReg × MReg) ℂ} {σ_star σ : Matrix MReg MReg ℂ}
    (hξ_herm : ξ.IsHermitian) (hσ_herm : σ.IsHermitian)
    (hfeas_ch : partialTraceRight ξ_star = qip3Channel1 V σ_star)
    (hfeas_acc : γ + η_tr ≤ (qip3AcceptOp V * ξ_star).trace.re)
    (hfail : ¬ (γ ≤ (qip3AcceptOp V * ξ).trace.re ∧
      Matrix.traceNorm (partialTraceRight ξ - qip3Channel1 V σ) ≤ η_tr)) :
    let g := qip3OracleGain V γ ξ σ
    η_tr ≤ ((ξ_star * g.1).trace.re - (ξ * g.1).trace.re) +
      ((σ_star * g.2).trace.re - (σ * g.2).trace.re) := by
  have hΔ_herm : (partialTraceRight ξ - qip3Channel1 V σ).IsHermitian :=
    (isHermitian_partialTraceRight hξ_herm).sub (isHermitian_qip3Channel1 V hσ_herm)
  by_cases hacc : (qip3AcceptOp V * ξ).trace.re < γ
  · simp only [qip3OracleGain, hacc, ↓reduceIte, Matrix.mul_zero, Matrix.trace_zero,
      Complex.zero_re, sub_self, add_zero]
    rw [Matrix.trace_mul_comm ξ_star, Matrix.trace_mul_comm ξ]
    linarith
  · have htr_gt : η_tr < Matrix.traceNorm (partialTraceRight ξ - qip3Channel1 V σ) :=
      not_le.mp fun h => hfail ⟨le_of_not_gt hacc, h⟩
    let Y := helstromObservable hΔ_herm
    have hpair (A : Matrix (VReg × MReg) (VReg × MReg) ℂ) (B : Matrix MReg MReg ℂ) :
        (A * -(Y ⊗ₖ (1 : Matrix MReg MReg ℂ))).trace.re +
          (B * qip3InitChannelAdjoint V Y).trace.re =
          -(Y * (partialTraceRight A - qip3Channel1 V B)).trace.re := by
      rw [Matrix.trace_mul_comm A, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re,
        trace_kronecker_one_mul, Matrix.trace_mul_comm B, trace_qip3InitChannelAdjoint_mul,
        Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      ring
    simp only [qip3OracleGain, hacc, ↓reduceIte, hΔ_herm, ↓reduceDIte]
    have h1 := hpair ξ_star σ_star
    have h2 := hpair ξ σ
    rw [hfeas_ch, sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, neg_zero] at h1
    rw [re_trace_helstromObservable_mul hΔ_herm] at h2
    linarith

private theorem isDensityMatrix_traceNormalize_of_approx {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {G W : ℕ → Matrix ι ι ℂ} {ε η : ℝ} {T : ℕ}
    (hε0 : 0 < ε)
    (hG_herm : ∀ t < T, (G t).IsHermitian) (hG_norm : ∀ t < T, ‖G t‖ ≤ 1)
    (hW_herm : ∀ t < T, (W t).IsHermitian)
    (hη : η ≤ (ε / 3) * Real.exp (-(ε * T)))
    (happrox : ∀ t < T, ‖W t - NormedSpace.exp (mmwuLogPotential ε G t)‖ ≤ η)
    {t : ℕ} (ht : t < T) :
    (W t).PosDef ∧ IsDensityMatrix (traceNormalize (W t)) := by
  have hH_herm : (mmwuLogPotential ε G t).IsHermitian :=
    isHermitian_mmwuLogPotential ε fun s hs => hG_herm s (hs.trans ht)
  have hH_norm : ‖mmwuLogPotential ε G t‖ ≤ ε * t :=
    l2_opNorm_mmwuLogPotential_le hε0.le fun s hs => hG_norm s (hs.trans ht)
  have ht1 : (t : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast Nat.succ_le_of_lt ht
  have hexp_le : Real.exp (-(ε * T)) ≤ Real.exp (-ε) * Real.exp (-(ε * t)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hε_exp : ε * Real.exp (-ε) < 1 := by
    have h1 : ε < Real.exp ε := by linarith [Real.add_one_le_exp ε]
    calc ε * Real.exp (-ε) < Real.exp ε * Real.exp (-ε) :=
          mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hη_lt : η < Real.exp (-(ε * t)) := by
    calc η ≤ (ε / 3) * Real.exp (-(ε * T)) := hη
      _ ≤ (ε / 3) * (Real.exp (-ε) * Real.exp (-(ε * t))) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = ((ε / 3) * Real.exp (-ε)) * Real.exp (-(ε * t)) := by ring
      _ < 1 * Real.exp (-(ε * t)) :=
          mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
      _ = Real.exp (-(ε * t)) := one_mul _
  have hpd := posDef_of_l2_opNorm_sub_exp_lt hH_herm (hW_herm t ht) hH_norm hη_lt (happrox t ht)
  exact ⟨hpd, ⟨posSemidef_traceNormalize hpd.posSemidef, trace_traceNormalize hpd⟩⟩

private theorem qip3MMWU_iterate_isDensityMatrix (V : QIPVerifier 3 VReg MReg) {c s η : ℝ}
    (hsc : s < c)
    {W₁ : ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ} {W₂ : ℕ → Matrix MReg MReg ℂ}
    (hW₁_herm : ∀ t < qip3MMWURounds VReg MReg c s, (W₁ t).IsHermitian)
    (hW₂_herm : ∀ t < qip3MMWURounds VReg MReg c s, (W₂ t).IsHermitian)
    (hη : η ≤ qip3MMWUTol VReg MReg c s)
    (happrox₁ : ∀ t < qip3MMWURounds VReg MReg c s,
      ‖W₁ t - NormedSpace.exp (mmwuLogPotential ((c - s) ^ 2 / 512)
        (fun u => (qip3OracleGain V ((c + s) / 2)
          (traceNormalize (W₁ u)) (traceNormalize (W₂ u))).1) t)‖ ≤ η)
    (happrox₂ : ∀ t < qip3MMWURounds VReg MReg c s,
      ‖W₂ t - NormedSpace.exp (mmwuLogPotential ((c - s) ^ 2 / 512)
        (fun u => (qip3OracleGain V ((c + s) / 2)
          (traceNormalize (W₁ u)) (traceNormalize (W₂ u))).2) t)‖ ≤ η)
    {t : ℕ} (ht : t < qip3MMWURounds VReg MReg c s) :
    IsDensityMatrix (traceNormalize (W₁ t)) ∧ IsDensityMatrix (traceNormalize (W₂ t)) := by
  have : Nonempty (VReg × MReg) := ⟨(V.v0, V.m0)⟩
  have : Nonempty MReg := ⟨V.m0⟩
  have hε0 : 0 < (c - s) ^ 2 / 512 := by have := sub_pos.mpr hsc; positivity
  have hη_fmt : η ≤ (((c - s) ^ 2 / 512) / 3) *
      Real.exp (-(((c - s) ^ 2 / 512) * qip3MMWURounds VReg MReg c s)) := by
    simpa only [qip3MMWUTol, show (c - s) ^ 2 / 512 / 3 = (c - s) ^ 2 / 1536 by ring] using hη
  have hG (u : ℕ) := qip3OracleGain_isHermitian_and_norm_le_one V ((c + s) / 2)
    (traceNormalize (W₁ u)) (traceNormalize (W₂ u))
  exact ⟨(isDensityMatrix_traceNormalize_of_approx hε0 (fun u _ => (hG u).1.1)
      (fun u _ => (hG u).2.1) hW₁_herm hη_fmt happrox₁ ht).2,
    (isDensityMatrix_traceNormalize_of_approx hε0 (fun u _ => (hG u).1.2)
      (fun u _ => (hG u).2.2) hW₂_herm hη_fmt happrox₂ ht).2⟩

private theorem mmwu_twoTrack_contradiction (V : QIPVerifier 3 VReg MReg)
    {c s : ℝ} (hsc : s < c) (hg16 : c - s ≤ 16)
    {W₁ : ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ} {W₂ : ℕ → Matrix MReg MReg ℂ}
    (hc_val : c ≤ qipUnitaryValue V)
    (hreg₁ : ∀ {ξ_star : Matrix (VReg × MReg) (VReg × MReg) ℂ},
      ξ_star.PosSemidef → ξ_star.trace = 1 →
      (ξ_star * ∑ t ∈ Finset.range (qip3MMWURounds VReg MReg c s),
        (qip3OracleGain V ((c + s) / 2) (traceNormalize (W₁ t))
          (traceNormalize (W₂ t))).1).trace.re ≤
        (∑ t ∈ Finset.range (qip3MMWURounds VReg MReg c s),
          (traceNormalize (W₁ t) * (qip3OracleGain V ((c + s) / 2)
            (traceNormalize (W₁ t)) (traceNormalize (W₂ t))).1).trace.re) +
          Real.log (Fintype.card (VReg × MReg)) / ((c - s) ^ 2 / 512) +
            ((c - s) ^ 2 / 512 + (c - s) ^ 2 / 512) * qip3MMWURounds VReg MReg c s)
    (hreg₂ : ∀ {σ_star : Matrix MReg MReg ℂ},
      σ_star.PosSemidef → σ_star.trace = 1 →
      (σ_star * ∑ t ∈ Finset.range (qip3MMWURounds VReg MReg c s),
        (qip3OracleGain V ((c + s) / 2) (traceNormalize (W₁ t))
          (traceNormalize (W₂ t))).2).trace.re ≤
        (∑ t ∈ Finset.range (qip3MMWURounds VReg MReg c s),
          (traceNormalize (W₂ t) * (qip3OracleGain V ((c + s) / 2)
            (traceNormalize (W₁ t)) (traceNormalize (W₂ t))).2).trace.re) +
          Real.log (Fintype.card MReg) / ((c - s) ^ 2 / 512) +
            ((c - s) ^ 2 / 512 + (c - s) ^ 2 / 512) * qip3MMWURounds VReg MReg c s)
    (hW₁_herm : ∀ t < qip3MMWURounds VReg MReg c s, (W₁ t).IsHermitian)
    (hW₂_herm : ∀ t < qip3MMWURounds VReg MReg c s, (W₂ t).IsHermitian)
    (hnone : ∀ t < qip3MMWURounds VReg MReg c s,
      ¬ qip3FeasibleCert V c s (traceNormalize (W₁ t)) (traceNormalize (W₂ t))) :
    False := by
  let g : ℝ := c - s
  let T : ℕ := qip3MMWURounds VReg MReg c s
  have hg_pos : 0 < g := sub_pos.mpr hsc
  obtain ⟨_, P, hP_gt⟩ : ∃ (d : ℕ) (P : UnitaryProver V (Fin (d + 1))), c - g / 4 < P.acceptProb :=
    by_contra fun hall => absurd ((qipUnitaryValue_le_iff V).mpr (by push Not at hall; exact hall))
      (not_le.mpr (by linarith))
  obtain ⟨ξ_star, σ_star, hξ_star, hσ_star, hch_star, hacc_star⟩ := exists_feasible_of_prover V P
  have hgap : (c + s) / 2 + g ^ 2 / 64 ≤ (qip3AcceptOp V * ξ_star).trace.re := by
    nlinarith [hg_pos, hg16, hacc_star, hP_gt]
  let gain := fun t =>
    qip3OracleGain V ((c + s) / 2) (traceNormalize (W₁ t)) (traceNormalize (W₂ t))
  have hsum_gap : (T : ℝ) * (g ^ 2 / 64) ≤
      (∑ t ∈ range T, (ξ_star * (gain t).1).trace.re -
        ∑ t ∈ range T, (traceNormalize (W₁ t) * (gain t).1).trace.re) +
      (∑ t ∈ range T, (σ_star * (gain t).2).trace.re -
        ∑ t ∈ range T, (traceNormalize (W₂ t) * (gain t).2).trace.re) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun t ht => qip3OracleGain_gap_of_fail V
      (isHermitian_traceNormalize (hW₁_herm t (mem_range.mp ht)))
      (isHermitian_traceNormalize (hW₂_herm t (mem_range.mp ht)))
      hch_star hgap (hnone t (mem_range.mp ht))).trans_eq' (by simp [T, g, mul_comm])
  have hsumA := hreg₁ hξ_star.posSemidef hξ_star.trace_eq_one
  have hsumB := hreg₂ hσ_star.posSemidef hσ_star.trace_eq_one
  simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum] at hsumA hsumB
  let L : ℝ := Real.log (Fintype.card VReg * Fintype.card MReg ^ 2)
  have hlog : Real.log (Fintype.card (VReg × MReg)) + Real.log (Fintype.card MReg) = L := by
    rw [← Real.log_mul (Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨(V.v0, V.m0)⟩)).ne'
      (Nat.cast_pos.mpr (@Fintype.card_pos _ _ ⟨V.m0⟩)).ne', Fintype.card_prod]
    exact congrArg Real.log (by push_cast; ring)
  have hlt : 512 * L / g ^ 2 < g ^ 2 / 128 * T :=
    (by field_simp [hg_pos.ne']; ring : g ^ 2 / 128 * (65536 * L / g ^ 4) = 512 * L / g ^ 2) ▸
      mul_lt_mul_of_pos_left ((Nat.le_ceil _).trans_lt (by simp [T, qip3MMWURounds, g, L]))
        (by positivity)
  have hsplit : 512 * L / g ^ 2 + g ^ 2 / 128 * T =
      (Real.log (Fintype.card (VReg × MReg)) / (g ^ 2 / 512) + (g ^ 2 / 512 + g ^ 2 / 512) * T) +
      (Real.log (Fintype.card MReg) / (g ^ 2 / 512) + (g ^ 2 / 512 + g ^ 2 / 512) * T) := by
    rw [← hlog]
    field_simp [hg_pos.ne']
    ring
  linarith [show (T : ℝ) * (g ^ 2 / 64) = g ^ 2 / 128 * T + g ^ 2 / 128 * T by ring]

/-- **Controlled-precision MMWU completeness**: if `c ≤ qipUnitaryValue V` (`s < c`) and
`W₁ t, W₂ t` are Hermitian matrices within operator norm `η ≤ qip3MMWUTol VReg MReg c s` of the
MMWU matrix exponentials generated by `qip3OracleGain`, then every iterate's trace normalization is
a density matrix and some iterate `t < qip3MMWURounds VReg MReg c s` satisfies
`qip3FeasibleCert V c s`. -/
theorem qip3MMWU_perturbed_complete (V : QIPVerifier 3 VReg MReg) {c s η : ℝ}
    (hsc : s < c)
    {W₁ : ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ} {W₂ : ℕ → Matrix MReg MReg ℂ}
    (hW₁_herm : ∀ t < qip3MMWURounds VReg MReg c s, (W₁ t).IsHermitian)
    (hW₂_herm : ∀ t < qip3MMWURounds VReg MReg c s, (W₂ t).IsHermitian)
    (hη : η ≤ qip3MMWUTol VReg MReg c s)
    (happrox₁ : ∀ t < qip3MMWURounds VReg MReg c s,
      ‖W₁ t - NormedSpace.exp (mmwuLogPotential ((c - s) ^ 2 / 512)
        (fun u => (qip3OracleGain V ((c + s) / 2)
          (traceNormalize (W₁ u)) (traceNormalize (W₂ u))).1) t)‖ ≤ η)
    (happrox₂ : ∀ t < qip3MMWURounds VReg MReg c s,
      ‖W₂ t - NormedSpace.exp (mmwuLogPotential ((c - s) ^ 2 / 512)
        (fun u => (qip3OracleGain V ((c + s) / 2)
          (traceNormalize (W₁ u)) (traceNormalize (W₂ u))).2) t)‖ ≤ η)
    (hc_val : c ≤ qipUnitaryValue V) :
    (∀ t < qip3MMWURounds VReg MReg c s,
      IsDensityMatrix (traceNormalize (W₁ t)) ∧ IsDensityMatrix (traceNormalize (W₂ t))) ∧
      ∃ t < qip3MMWURounds VReg MReg c s,
        qip3FeasibleCert V c s (traceNormalize (W₁ t)) (traceNormalize (W₂ t)) := by
  have hdm (t : ℕ) (ht : t < qip3MMWURounds VReg MReg c s) :=
    qip3MMWU_iterate_isDensityMatrix V hsc hW₁_herm hW₂_herm hη happrox₁ happrox₂ ht
  refine ⟨hdm, ?_⟩
  by_cases hg16 : c - s ≤ 16
  · have hε0 : 0 < (c - s) ^ 2 / 512 := by have := sub_pos.mpr hsc; positivity
    have hε1 : (c - s) ^ 2 / 512 ≤ 1 := by nlinarith [sub_pos.mpr hsc]
    have hη_fmt : η ≤ (((c - s) ^ 2 / 512) / 3) *
        Real.exp (-(((c - s) ^ 2 / 512) * qip3MMWURounds VReg MReg c s)) := by
      simpa only [qip3MMWUTol, show (c - s) ^ 2 / 512 / 3 = (c - s) ^ 2 / 1536 by ring] using hη
    have hG (t : ℕ) := qip3OracleGain_isHermitian_and_norm_le_one V ((c + s) / 2)
      (traceNormalize (W₁ t)) (traceNormalize (W₂ t))
    by_contra hnone
    push Not at hnone
    exact mmwu_twoTrack_contradiction V hsc hg16 hc_val
      (fun hξ_psd hξ_tr => (mmwu_perturbed_regret_le hε0 hε1 hε1
        (fun u _ => (hG u).1.1) (fun u _ => (hG u).2.1) hW₁_herm hη_fmt happrox₁ hξ_psd hξ_tr).2)
      (fun hσ_psd hσ_tr => (mmwu_perturbed_regret_le hε0 hε1 hε1
        (fun u _ => (hG u).1.2) (fun u _ => (hG u).2.2) hW₂_herm hη_fmt happrox₂ hσ_psd hσ_tr).2)
      hW₁_herm hW₂_herm hnone
  · refine ⟨0, Nat.succ_pos _, ?_, ?_⟩
    · have hacc : 0 ≤ (qip3AcceptOp V * traceNormalize (W₁ 0)).trace.re :=
        (posSemidef_qip3AcceptOp V).re_trace_mul_nonneg (hdm 0 (Nat.succ_pos _)).1.posSemidef
      linarith [hc_val.trans (qipUnitaryValue_le_one V), not_le.mp hg16]
    · have htd := traceDistance_le_one (hdm 0 (Nat.succ_pos _)).1.partialTraceRight
        (isDensityMatrix_qip3Channel1 V (hdm 0 (Nat.succ_pos _)).2)
      rw [traceDistance] at htd
      nlinarith [not_le.mp hg16]

/-- **Controlled-precision MMWU soundness**: if `qipUnitaryValue V ≤ s` (`s < c`), then no iterate
`t < qip3MMWURounds VReg MReg c s` of any `η`-accurate Hermitian MMWU trajectory can satisfy
`qip3FeasibleCert V c s`. -/
theorem qip3MMWU_perturbed_sound (V : QIPVerifier 3 VReg MReg) {c s η : ℝ}
    (hsc : s < c)
    {W₁ : ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ} {W₂ : ℕ → Matrix MReg MReg ℂ}
    (hW₁_herm : ∀ t < qip3MMWURounds VReg MReg c s, (W₁ t).IsHermitian)
    (hW₂_herm : ∀ t < qip3MMWURounds VReg MReg c s, (W₂ t).IsHermitian)
    (hη : η ≤ qip3MMWUTol VReg MReg c s)
    (happrox₁ : ∀ t < qip3MMWURounds VReg MReg c s,
      ‖W₁ t - NormedSpace.exp (mmwuLogPotential ((c - s) ^ 2 / 512)
        (fun u => (qip3OracleGain V ((c + s) / 2)
          (traceNormalize (W₁ u)) (traceNormalize (W₂ u))).1) t)‖ ≤ η)
    (happrox₂ : ∀ t < qip3MMWURounds VReg MReg c s,
      ‖W₂ t - NormedSpace.exp (mmwuLogPotential ((c - s) ^ 2 / 512)
        (fun u => (qip3OracleGain V ((c + s) / 2)
          (traceNormalize (W₁ u)) (traceNormalize (W₂ u))).2) t)‖ ≤ η)
    (hs_val : qipUnitaryValue V ≤ s) :
    ∀ t < qip3MMWURounds VReg MReg c s,
      ¬ qip3FeasibleCert V c s (traceNormalize (W₁ t)) (traceNormalize (W₂ t)) := by
  intro t ht hcert
  have hdm := qip3MMWU_iterate_isDensityMatrix V hsc hW₁_herm hW₂_herm hη happrox₁ happrox₂ ht
  have hgt := not_nearFeasible_of_qipUnitaryValue_le V hsc hs_val hdm.1 hdm.2 hcert.1
  linarith [hcert.2, hgt]

/-- **Main controlled-precision MMWU separation theorem**: under promise
`c ≤ qipUnitaryValue V ∨ qipUnitaryValue V ≤ s` (`s < c`), any `η`-accurate Hermitian MMWU
trajectory (`η ≤ qip3MMWUTol VReg MReg c s`) hits `qip3FeasibleCert V c s` within
`qip3MMWURounds VReg MReg c s` iterations if and only if `c ≤ qipUnitaryValue V`. -/
theorem qip3MMWU_separates (V : QIPVerifier 3 VReg MReg) {c s η : ℝ}
    (hsc : s < c)
    (hpromise : c ≤ qipUnitaryValue V ∨ qipUnitaryValue V ≤ s)
    {W₁ : ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ} {W₂ : ℕ → Matrix MReg MReg ℂ}
    (hW₁_herm : ∀ t < qip3MMWURounds VReg MReg c s, (W₁ t).IsHermitian)
    (hW₂_herm : ∀ t < qip3MMWURounds VReg MReg c s, (W₂ t).IsHermitian)
    (hη : η ≤ qip3MMWUTol VReg MReg c s)
    (happrox₁ : ∀ t < qip3MMWURounds VReg MReg c s,
      ‖W₁ t - NormedSpace.exp (mmwuLogPotential ((c - s) ^ 2 / 512)
        (fun u => (qip3OracleGain V ((c + s) / 2)
          (traceNormalize (W₁ u)) (traceNormalize (W₂ u))).1) t)‖ ≤ η)
    (happrox₂ : ∀ t < qip3MMWURounds VReg MReg c s,
      ‖W₂ t - NormedSpace.exp (mmwuLogPotential ((c - s) ^ 2 / 512)
        (fun u => (qip3OracleGain V ((c + s) / 2)
          (traceNormalize (W₁ u)) (traceNormalize (W₂ u))).2) t)‖ ≤ η) :
    (∃ t < qip3MMWURounds VReg MReg c s,
      qip3FeasibleCert V c s (traceNormalize (W₁ t)) (traceNormalize (W₂ t))) ↔
      c ≤ qipUnitaryValue V := by
  constructor
  · rintro ⟨t, ht, hcert⟩
    rcases hpromise with hc_val | hs_val
    · exact hc_val
    · exact False.elim (qip3MMWU_perturbed_sound V hsc hW₁_herm hW₂_herm hη
        happrox₁ happrox₂ hs_val t ht hcert)
  · intro hc_val
    exact (qip3MMWU_perturbed_complete V hsc hW₁_herm hW₂_herm hη
      happrox₁ happrox₂ hc_val).2

/-- Cumulative exact MMWU gain sums `(∑_{s < t} A_s, ∑_{s < t} B_s)` along the deterministic
exact-exponential trajectory. -/
@[expose] noncomputable def qip3ExactAcc (V : QIPVerifier 3 VReg MReg) (ε γ : ℝ) :
    ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ × Matrix MReg MReg ℂ
  | 0 => (0, 0)
  | t + 1 =>
      let prev := qip3ExactAcc V ε γ t
      let g := qip3OracleGain V γ (traceNormalize (NormedSpace.exp (ε • prev.1)))
        (traceNormalize (NormedSpace.exp (ε • prev.2)))
      (prev.1 + g.1, prev.2 + g.2)

/-- Exact-exponential primal MMWU state `ξ_t` at iteration `t`. -/
@[expose] noncomputable def qip3ExactXi (V : QIPVerifier 3 VReg MReg) (ε γ : ℝ) (t : ℕ) :
    Matrix (VReg × MReg) (VReg × MReg) ℂ :=
  traceNormalize (NormedSpace.exp (ε • (qip3ExactAcc V ε γ t).1))

/-- Exact-exponential channel-input MMWU state `σ_t` at iteration `t`. -/
@[expose] noncomputable def qip3ExactSigma (V : QIPVerifier 3 VReg MReg) (ε γ : ℝ) (t : ℕ) :
    Matrix MReg MReg ℂ :=
  traceNormalize (NormedSpace.exp (ε • (qip3ExactAcc V ε γ t).2))

private theorem qip3ExactAcc_eq_sum (V : QIPVerifier 3 VReg MReg) (ε γ : ℝ) (t : ℕ) :
    (qip3ExactAcc V ε γ t).1 =
        ∑ u ∈ Finset.range t,
          (qip3OracleGain V γ (qip3ExactXi V ε γ u) (qip3ExactSigma V ε γ u)).1 ∧
      (qip3ExactAcc V ε γ t).2 =
        ∑ u ∈ Finset.range t,
          (qip3OracleGain V γ (qip3ExactXi V ε γ u) (qip3ExactSigma V ε γ u)).2 := by
  induction t with
  | zero => simp [qip3ExactAcc]
  | succ t ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih.1, ← ih.2]
      exact ⟨rfl, rfl⟩

/-- **Exact MMWU completeness**: if `c ≤ qipUnitaryValue V` (`s < c`), the deterministic
exact-exponential trajectory hits `qip3FeasibleCert V c s` within `qip3MMWURounds VReg MReg c s`
steps. -/
theorem qip3ExactMMWU_complete (V : QIPVerifier 3 VReg MReg) {c s : ℝ}
    (hsc : s < c) (hc_val : c ≤ qipUnitaryValue V) :
    ∃ t < qip3MMWURounds VReg MReg c s,
      qip3FeasibleCert V c s
        (qip3ExactXi V ((c - s) ^ 2 / 512) ((c + s) / 2) t)
        (qip3ExactSigma V ((c - s) ^ 2 / 512) ((c + s) / 2) t) := by
  let ε : ℝ := (c - s) ^ 2 / 512
  let γ : ℝ := (c + s) / 2
  let W₁ : ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ := fun t =>
    NormedSpace.exp (ε • (qip3ExactAcc V ε γ t).1)
  let W₂ : ℕ → Matrix MReg MReg ℂ := fun t =>
    NormedSpace.exp (ε • (qip3ExactAcc V ε γ t).2)
  have hlog (t : ℕ) :
      mmwuLogPotential ε (fun u =>
        (qip3OracleGain V γ (traceNormalize (W₁ u)) (traceNormalize (W₂ u))).1) t =
        ε • (qip3ExactAcc V ε γ t).1 ∧
      mmwuLogPotential ε (fun u =>
        (qip3OracleGain V γ (traceNormalize (W₁ u)) (traceNormalize (W₂ u))).2) t =
        ε • (qip3ExactAcc V ε γ t).2 := by
    have hs := qip3ExactAcc_eq_sum V ε γ t
    exact ⟨congrArg (ε • ·) hs.1.symm, congrArg (ε • ·) hs.2.symm⟩
  exact (qip3MMWU_perturbed_complete V hsc (W₁ := W₁) (W₂ := W₂)
    (fun t _ => by
      rw [show W₁ t = NormedSpace.exp (mmwuLogPotential ε _ t) from by rw [(hlog t).1]]
      exact (isHermitian_mmwuLogPotential ε fun u _ =>
        (qip3OracleGain_isHermitian_and_norm_le_one V _ _ _).1.1).posSemidef_exp.isHermitian)
    (fun t _ => by
      rw [show W₂ t = NormedSpace.exp (mmwuLogPotential ε _ t) from by rw [(hlog t).2]]
      exact (isHermitian_mmwuLogPotential ε fun u _ =>
        (qip3OracleGain_isHermitian_and_norm_le_one V _ _ _).1.2).posSemidef_exp.isHermitian)
    (by unfold qip3MMWUTol; positivity)
    (fun t _ => by rw [(hlog t).1]; simp [W₁])
    (fun t _ => by rw [(hlog t).2]; simp [W₂])
    hc_val).2

/-- **Exact MMWU soundness**: if `qipUnitaryValue V ≤ s` (`s < c`), no iterate of the
exact-exponential trajectory satisfies `qip3FeasibleCert V c s`. -/
theorem qip3ExactMMWU_sound (V : QIPVerifier 3 VReg MReg) {c s : ℝ}
    (hsc : s < c) (hs_val : qipUnitaryValue V ≤ s) (t : ℕ) :
    ¬ qip3FeasibleCert V c s
      (qip3ExactXi V ((c - s) ^ 2 / 512) ((c + s) / 2) t)
      (qip3ExactSigma V ((c - s) ^ 2 / 512) ((c + s) / 2) t) := by
  have : Nonempty (VReg × MReg) := ⟨(V.v0, V.m0)⟩
  have : Nonempty MReg := ⟨V.m0⟩
  let ε : ℝ := (c - s) ^ 2 / 512
  let γ : ℝ := (c + s) / 2
  let A : ℕ → Matrix (VReg × MReg) (VReg × MReg) ℂ := fun u =>
    (qip3OracleGain V γ (qip3ExactXi V ε γ u) (qip3ExactSigma V ε γ u)).1
  let B : ℕ → Matrix MReg MReg ℂ := fun u =>
    (qip3OracleGain V γ (qip3ExactXi V ε γ u) (qip3ExactSigma V ε γ u)).2
  have hW₁_pd : (NormedSpace.exp (mmwuLogPotential ε A t)).PosDef :=
    ((isHermitian_mmwuLogPotential ε fun u _ => (qip3OracleGain_isHermitian_and_norm_le_one V
      _ _ _).1.1).posSemidef_exp.posDef_iff_isUnit).mpr (Matrix.isUnit_exp _)
  have hW₂_pd : (NormedSpace.exp (mmwuLogPotential ε B t)).PosDef :=
    ((isHermitian_mmwuLogPotential ε fun u _ => (qip3OracleGain_isHermitian_and_norm_le_one V
      _ _ _).1.2).posSemidef_exp.posDef_iff_isUnit).mpr (Matrix.isUnit_exp _)
  have hξ_eq : traceNormalize (NormedSpace.exp (mmwuLogPotential ε A t)) = qip3ExactXi V ε γ t := by
    rw [show NormedSpace.exp (mmwuLogPotential ε A t) =
        NormedSpace.exp (ε • (qip3ExactAcc V ε γ t).1) by
      dsimp only [mmwuLogPotential, A]
      rw [(qip3ExactAcc_eq_sum V ε γ t).1]]
    rfl
  have hσ_eq : traceNormalize (NormedSpace.exp (mmwuLogPotential ε B t)) =
      qip3ExactSigma V ε γ t := by
    rw [show NormedSpace.exp (mmwuLogPotential ε B t) =
        NormedSpace.exp (ε • (qip3ExactAcc V ε γ t).2) by
      dsimp only [mmwuLogPotential, B]
      rw [(qip3ExactAcc_eq_sum V ε γ t).2]]
    rfl
  have hξ_d : IsDensityMatrix (qip3ExactXi V ε γ t) :=
    hξ_eq ▸ ⟨posSemidef_traceNormalize hW₁_pd.posSemidef, trace_traceNormalize hW₁_pd⟩
  have hσ_d : IsDensityMatrix (qip3ExactSigma V ε γ t) :=
    hσ_eq ▸ ⟨posSemidef_traceNormalize hW₂_pd.posSemidef, trace_traceNormalize hW₂_pd⟩
  intro hcert
  have hgt := not_nearFeasible_of_qipUnitaryValue_le V hsc hs_val hξ_d hσ_d hcert.1
  linarith [hcert.2, hgt]

/-- **Exact MMWU separation theorem**: under promise
`c ≤ qipUnitaryValue V ∨ qipUnitaryValue V ≤ s` (`s < c`), the deterministic exact
exponential MMWU trajectory `(qip3ExactXi, qip3ExactSigma)` finds `qip3FeasibleCert V c s`
within `qip3MMWURounds VReg MReg c s` steps if and only if `c ≤ qipUnitaryValue V`. -/
theorem qip3ExactMMWU_separates (V : QIPVerifier 3 VReg MReg) {c s : ℝ}
    (hsc : s < c)
    (hpromise : c ≤ qipUnitaryValue V ∨ qipUnitaryValue V ≤ s) :
    (∃ t < qip3MMWURounds VReg MReg c s,
      qip3FeasibleCert V c s
        (qip3ExactXi V ((c - s) ^ 2 / 512) ((c + s) / 2) t)
        (qip3ExactSigma V ((c - s) ^ 2 / 512) ((c + s) / 2) t)) ↔
      c ≤ qipUnitaryValue V := by
  constructor
  · rintro ⟨t, _, hcert⟩
    rcases hpromise with hc_val | hs_val
    · exact hc_val
    · exact False.elim (qip3ExactMMWU_sound V hsc hs_val t hcert)
  · exact qip3ExactMMWU_complete V hsc

end MMWUSeparation

end Cslib.Quantum
