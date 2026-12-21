/-
Copyright (c) 2026 Karn Seth, Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.Basic
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import CslibFrontier.Tactic.SumRing

/-!
# 3-Message QIP Verifier Channels and Primal SDP Feasibility

This module develops `2 × 2` block matrices, forward and backward 3-message verifier channels,
and the primal semidefinite-programming feasibility bound needed for exact `s ^ k`
parallel-repetition soundness ([KitaevWatrous2000], [Watrous2008]).

For a fixed finite-dimensional 3-message verifier `V`, the round-1 forward channel
`Φ₁(σ) = Tr_M(V_0 (|v0⟩⟨v0| ⊗ σ) V_0ᴴ)` and the backward accepting channel
`Φ₂(τ) = Tr_M(V_1ᴴ τ V_1)` define two convex sets `qip3StateSet1 V` and `qip3StateSet2 V` of
verifier density matrices. By Uhlmann-style purification alignment, any positive semidefinite
block matrix `[[ρ₁, X], [Xᴴ, ρ₂]]` with `ρ₁ ∈ K₁` and `ρ₂ ∈ K₂` satisfies
`Re Tr(X) ≤ √(qipUnitaryValue V)` (`Cslib.Quantum.re_trace_le_sqrt_of_block_posSemidef`).

## Main definitions

* `Cslib.Quantum.block2x2`: `2 × 2` Hermitian block matrix `[[A₁, X], [Xᴴ, A₂]]`.
* `Cslib.Quantum.qip3AccProj`: accepting-subspace projector `P_acc ⊗ I_M` on `VReg × MReg`.
* `Cslib.Quantum.qip3Channel1`, `Cslib.Quantum.qip3Channel2`: forward round-1 and backward
  accepting verifier channels.
* `Cslib.Quantum.IsAcceptingDensity`: density matrix supported on `V.acc × MReg`.
* `Cslib.Quantum.qip3StateSet1`, `Cslib.Quantum.qip3StateSet2`: images of `Φ₁` and `Φ₂`.
* `Cslib.Quantum.acceptingFinalVec`: projection of a prover's final state onto `V.acc`.

## Main results

* `Cslib.Quantum.re_trace_le_sqrt_of_block_posSemidef`: primal SDP feasibility bound
  `Re Tr(X) ≤ √s` whenever `qipUnitaryValue V ≤ s`.

## Implementation notes

Ancilla reindexing equivalences in `re_trace_le_sqrt_of_block_posSemidef` use pattern matching
rather than nested positional projections.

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

/-! ### 2×2 block matrices, 3-message QIP channels, and primal feasibility -/

section ChannelsAndPrimal

/-- The 2×2 block matrix `[[A₁, X], [Xᴴ, A₂]]` indexed by `Bool × ι`. -/
@[expose] def block2x2 {ι : Type*} (A₁ A₂ X : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ
  | (false, i), (false, j) => A₁ i j
  | (false, i), (true, j) => X i j
  | (true, i), (false, j) => Xᴴ i j
  | (true, i), (true, j) => A₂ i j

/-- Addition distributes entrywise across `block2x2`. -/
theorem block2x2_add {ι : Type*} (A₁ A₂ X B₁ B₂ Y : Matrix ι ι ℂ) :
    block2x2 (A₁ + B₁) (A₂ + B₂) (X + Y) = block2x2 A₁ A₂ X + block2x2 B₁ B₂ Y := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [block2x2]

/-- Real scalar multiplication pulls out of `block2x2`. -/
theorem block2x2_smul {ι : Type*} (r : ℝ) (A₁ A₂ X : Matrix ι ι ℂ) :
    block2x2 ((r : ℂ) • A₁) ((r : ℂ) • A₂) ((r : ℂ) • X) = (r : ℂ) • block2x2 A₁ A₂ X := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [block2x2]

/-- Zero blocks assemble to the zero matrix. -/
theorem block2x2_zero {ι : Type*} :
    block2x2 (0 : Matrix ι ι ℂ) 0 0 = 0 := by
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [block2x2]

/-- For vectors `v, w : ι → ℂ`, `[[v vᴴ, v wᴴ], [w vᴴ, w wᴴ]]` is positive semidefinite. -/
theorem posSemidef_block2x2_outer {ι : Type*} (v w : ι → ℂ) :
    (block2x2 (vecMulVec v (star v)) (vecMulVec w (star w)) (vecMulVec v (star w))).PosSemidef := by
  let z : Bool × ι → ℂ := fun p => if p.fst then w p.snd else v p.snd
  convert posSemidef_vecMulVec_self_star z
  ext ⟨b₁, i⟩ ⟨b₂, j⟩
  cases b₁ <;> cases b₂ <;> simp [block2x2, vecMulVec_apply, conjTranspose_apply, z, mul_comm]

variable {VReg MReg : Type*} [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

omit [Fintype VReg] [Fintype MReg] in
/-- The accepting-subspace projector `P_acc ⊗ I_M` on `VReg × MReg`. -/
@[expose] def qip3AccProj (V : QIPVerifier 3 VReg MReg) :
    Matrix (VReg × MReg) (VReg × MReg) ℂ :=
  projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ)

/-- The channel `Φ₁(σ) = Tr_M(V_0 (|v0⟩⟨v0| ⊗ σ) V_0ᴴ)` for a 3-message verifier `V`. -/
@[expose] noncomputable def qip3Channel1 (V : QIPVerifier 3 VReg MReg)
    (σ : Matrix MReg MReg ℂ) : Matrix VReg VReg ℂ :=
  partialTraceRight
    ((V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ) *
      (pureState (ket V.v0) ⊗ₖ σ) *
      (V.step ⟨0, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)ᴴ)

/-- The channel `Φ₂(τ) = Tr_M(V_1ᴴ τ V_1)` for a 3-message verifier `V`. -/
@[expose] noncomputable def qip3Channel2 (V : QIPVerifier 3 VReg MReg)
    (τ : Matrix (VReg × MReg) (VReg × MReg) ℂ) : Matrix VReg VReg ℂ :=
  partialTraceRight
    ((V.step ⟨1, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ)ᴴ *
      τ *
      (V.step ⟨1, by decide⟩ : Matrix (VReg × MReg) (VReg × MReg) ℂ))

/-- `qip3Channel1 V` maps density matrices on `MReg` to density matrices on `VReg`. -/
theorem isDensityMatrix_qip3Channel1 (V : QIPVerifier 3 VReg MReg)
    {σ : Matrix MReg MReg ℂ} (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (qip3Channel1 V σ) :=
  (((isDensityMatrix_pureState (norm_ket V.v0)).kronecker hσ).conj_unitary
    (V.step ⟨0, by decide⟩).property).partialTraceRight

/-- `qip3Channel2 V` maps density matrices on `VReg × MReg` to density matrices on `VReg`. -/
theorem isDensityMatrix_qip3Channel2 (V : QIPVerifier 3 VReg MReg)
    {τ : Matrix (VReg × MReg) (VReg × MReg) ℂ} (hτ : IsDensityMatrix τ) :
    IsDensityMatrix (qip3Channel2 V τ) := by
  simpa [qip3Channel2, Matrix.star_eq_conjTranspose] using
    (hτ.conj_unitary (star (V.step ⟨1, by decide⟩)).property).partialTraceRight

/-- A density matrix on `VReg × MReg` supported on the verifier's accepting subspace `V.acc`. -/
structure IsAcceptingDensity (V : QIPVerifier 3 VReg MReg)
    (τ : Matrix (VReg × MReg) (VReg × MReg) ℂ) : Prop where
  /-- `τ` is a density matrix (positive semidefinite with unit trace). -/
  isDensityMatrix : IsDensityMatrix τ
  /-- `τ` is fixed under conjugation by the accepting-subspace projector `qip3AccProj V`. -/
  fixed_by_acc : qip3AccProj V * τ * qip3AccProj V = τ

/-- Image `K₁` of `qip3Channel1 V` on density matrices of `MReg`. -/
@[expose] def qip3StateSet1 (V : QIPVerifier 3 VReg MReg) : Set (Matrix VReg VReg ℂ) :=
  {ρ | ∃ σ : Matrix MReg MReg ℂ, IsDensityMatrix σ ∧ qip3Channel1 V σ = ρ}

/-- Image `K₂` of `qip3Channel2 V` on accepting density matrices of `VReg × MReg`. -/
@[expose] def qip3StateSet2 (V : QIPVerifier 3 VReg MReg) : Set (Matrix VReg VReg ℂ) :=
  {ρ | ∃ τ : Matrix (VReg × MReg) (VReg × MReg) ℂ, IsAcceptingDensity V τ ∧ qip3Channel2 V τ = ρ}

/-- Projection of a prover's final state onto the verifier's accepting subspace `V.acc`. -/
@[expose] noncomputable def acceptingFinalVec {PReg : Type*} [Fintype PReg] [DecidableEq PReg]
    {V : QIPVerifier 3 VReg MReg} (P : UnitaryProver V PReg) :
    EuclideanSpace ℂ ((VReg × MReg) × PReg) :=
  WithLp.toLp 2 fun ((v, m), p) => if v ∈ V.acc then P.finalState.ofLp ((v, m), p) else 0

/-- Squared norm of `acceptingFinalVec P` equals `P.acceptProb`. -/
theorem norm_sq_acceptingFinalVec {PReg : Type*} [Fintype PReg] [DecidableEq PReg]
    {V : QIPVerifier 3 VReg MReg} (P : UnitaryProver V PReg) :
    ‖acceptingFinalVec P‖ ^ 2 = P.acceptProb := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold UnitaryProver.acceptProb acceptProbVec measureProb
  rw [Finset.sum_filter]
  refine sum_congr rfl fun ((v, m), p) _ => ?_
  dsimp only [acceptingFinalVec]
  split_ifs <;> simp

private theorem partialTraceRight_reindex_unitaryLeft {Anc : Type*} [Fintype Anc] [DecidableEq Anc]
    (U : unitaryGroup (VReg × MReg) ℂ) (ψ : EuclideanSpace ℂ ((VReg × MReg) × Anc)) :
    partialTraceRight (pureState (reindexVec (Equiv.prodAssoc VReg MReg Anc)
        (unitaryEquiv (unitaryLeft U) ψ))) =
      partialTraceRight ((U : Matrix _ _ ℂ) * partialTraceRight (pureState ψ) *
        (U : Matrix _ _ ℂ)ᴴ) := by
  have hpt : partialTraceRight (pureState (unitaryEquiv (unitaryLeft U) ψ)) =
      (U : Matrix _ _ ℂ) * partialTraceRight (pureState ψ) * (U : Matrix _ _ ℂ)ᴴ := by
    rw [unitaryEquiv_pureState, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
      conjTranspose_kronecker, conjTranspose_one, partialTraceRight_mul_kronecker_one,
      partialTraceRight_kronecker_one_mul]
  rw [← hpt]
  ext v₁ v₂
  simp only [partialTraceRight_apply, pureState_apply, reindexVec_apply,
    Equiv.prodAssoc_symm_apply, Fintype.sum_prod_type]

/-- If `ψτ` purifies a density `τ` supported on the accepting subspace `V.acc`, then the inner
product of `ψτ` with any prover's final state is bounded in norm by `√(P.acceptProb)`. -/
private theorem norm_inner_le_sqrt_acceptProb {Anc : Type*} [Fintype Anc] [DecidableEq Anc]
    (V : QIPVerifier 3 VReg MReg) (P : UnitaryProver V Anc)
    {τ : Matrix (VReg × MReg) (VReg × MReg) ℂ}
    (hτ_acc : qip3AccProj V * τ * qip3AccProj V = τ)
    {ψτ : EuclideanSpace ℂ ((VReg × MReg) × Anc)} (hψτ_norm : ‖ψτ‖ = 1)
    (hψτ_pt : partialTraceRight (pureState ψτ) = τ) :
    ‖⟪ψτ, P.finalState⟫_ℂ‖ ≤ Real.sqrt P.acceptProb := by
  have hacc_inner : ⟪ψτ, acceptingFinalVec P⟫_ℂ = ⟪ψτ, P.finalState⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, acceptingFinalVec]
    refine sum_congr rfl fun ((v, m), r) _ => ?_
    by_cases hv : v ∈ V.acc
    · simp only [hv, ↓reduceIte]
    · have h0 := (Finset.sum_eq_zero_iff_of_nonneg (f := fun r' : Anc => ‖ψτ.ofLp ((v, m), r')‖ ^ 2)
          fun _ _ => sq_nonneg _).mp (Complex.ofReal_eq_zero.mp <| by
            simpa [qip3AccProj, Matrix.mul_apply, kroneckerMap_apply, projSubset, diagonal_apply,
              Matrix.one_apply, hv, partialTraceRight_apply, pureState_apply, Complex.mul_conj,
              Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← Complex.ofReal_sum] using
              (congrFun (congrFun hψτ_pt (v, m)) (v, m)).trans
                (congrFun (congrFun hτ_acc (v, m)) (v, m)).symm) r (mem_univ _)
      simp [hv, norm_eq_zero.mp (sq_eq_zero_iff.mp h0)]
  simpa only [hacc_inner, hψτ_norm, one_mul, ← norm_sq_acceptingFinalVec P,
    Real.sqrt_sq (norm_nonneg _)] using norm_inner_le_norm (𝕜 := ℂ) ψτ (acceptingFinalVec P)

/-- The real trace of the off-diagonal block of a PSD 2×2 block matrix is bounded by the root
fidelity of its diagonal blocks. -/
private theorem re_trace_le_rootFidelity_of_block2x2_posSemidef {ι : Type*} [Fintype ι]
    [DecidableEq ι] {ρ₁ ρ₂ X : Matrix ι ι ℂ} (hblk : (block2x2 ρ₁ ρ₂ X).PosSemidef) :
    X.trace.re ≤ rootFidelity ρ₁ ρ₂ := by
  let R := CFC.sqrt (block2x2 ρ₁ ρ₂ X)
  have hRR : R * Rᴴ = block2x2 ρ₁ ρ₂ X := (Matrix.nonneg_iff_posSemidef.mp
    (CFC.sqrt_nonneg (block2x2 ρ₁ ρ₂ X))).isHermitian.eq ▸ CFC.sqrt_mul_sqrt_self _ hblk.nonneg
  let u (b : Bool) : EuclideanSpace ℂ (ι × (Bool × ι)) := WithLp.toLp 2 fun (v, k) => R (b, v) k
  have hu (b : Bool) : partialTraceRight (pureState (u b)) = cond b ρ₂ ρ₁ :=
    Matrix.ext fun v₁ v₂ => by
    cases b <;> simpa [partialTraceRight_apply, pureState_apply, Matrix.mul_apply,
      conjTranspose_apply, u, block2x2] using congrFun (congrFun hRR (_, v₁)) (_, v₂)
  have hinner : inner ℂ (u false) (u true) = star X.trace := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.trace, star_sum]
    exact sum_congr rfl fun v _ => by simpa [u, RCLike.inner_apply, Matrix.mul_apply,
      conjTranspose_apply, block2x2, mul_comm] using congrFun (congrFun hRR (true, v)) (false, v)
  simpa only [one_kronecker_one, Matrix.one_mulVec, hinner, Complex.star_def, Complex.conj_re,
    hu false, hu true, Bool.cond_false, Bool.cond_true] using
    inner_localUnitary_re_le_rootFidelity (u false) (u true) 1 (one_mem _)

/-- **Primal feasibility bound**: if `qipUnitaryValue V ≤ s`, then any PSD block matrix
`[[ρ₁, X], [Xᴴ, ρ₂]]` with `ρ₁ ∈ K₁` and `ρ₂ ∈ K₂` satisfies `Re Tr(X) ≤ √s`. -/
theorem re_trace_le_sqrt_of_block_posSemidef (V : QIPVerifier 3 VReg MReg)
    {s : ℝ} (hs : qipUnitaryValue V ≤ s)
    {ρ₁ ρ₂ X : Matrix VReg VReg ℂ}
    (hρ₁ : ρ₁ ∈ qip3StateSet1 V) (hρ₂ : ρ₂ ∈ qip3StateSet2 V)
    (hblk : (block2x2 ρ₁ ρ₂ X).PosSemidef) :
    X.trace.re ≤ Real.sqrt s := by
  obtain ⟨σ, hσ, rfl⟩ := hρ₁
  obtain ⟨τ, ⟨hτ, hτ_acc⟩, rfl⟩ := hρ₂
  obtain ⟨ψσ, hψσ_norm, hψσ_pt⟩ := exists_purification hσ
  obtain ⟨ψτ, hψτ_norm, hψτ_pt⟩ := exists_purification hτ
  let Anc := MReg × (VReg × MReg)
  let init₁ : EuclideanSpace ℂ (MReg × Anc) :=
    reindexVec (Equiv.prodAssoc _ _ _) (prodState ψσ (ket (V.v0, V.m0)))
  let ψτ_emb : EuclideanSpace ℂ ((VReg × MReg) × Anc) :=
    reindexVec ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (.refl _) (Equiv.prodComm _ _)))
      (prodState ψτ (ket V.m0))
  have hinit₁_pt : partialTraceRight (pureState init₁) = σ := Matrix.ext fun m₁ m₂ => by
    simpa [init₁, Anc, partialTraceRight_apply, pureState_apply, ket_apply,
      Fintype.sum_prod_type] using congrFun (congrFun hψσ_pt m₁) m₂
  have hψτ_emb_pt : partialTraceRight (pureState ψτ_emb) = τ := Matrix.ext fun vm₁ vm₂ => by
    simpa [ψτ_emb, Anc, partialTraceRight_apply, pureState_apply, ket_apply,
      Fintype.sum_prod_type] using congrFun (congrFun hψτ_pt vm₁) vm₂
  let φ₁_joint := unitaryEquiv (unitaryLeft (V.step ⟨0, by decide⟩))
    (reindexVec (Equiv.prodAssoc VReg MReg Anc).symm (prodState (ket V.v0) init₁))
  let φ₁ := reindexVec (Equiv.prodAssoc VReg MReg Anc) φ₁_joint
  let φ₂_joint := unitaryEquiv (unitaryLeft (star (V.step ⟨1, by decide⟩))) ψτ_emb
  let φ₂ := reindexVec (Equiv.prodAssoc VReg MReg Anc) φ₂_joint
  have hφ₁_pt : partialTraceRight (pureState φ₁) = qip3Channel1 V σ := by
    rw [partialTraceRight_reindex_unitaryLeft]
    congr 3
    ext ⟨v₁, m₁⟩ ⟨v₂, m₂⟩
    simp only [partialTraceRight_apply, pureState_apply, reindexVec_apply, prodState_apply,
      kroneckerMap_apply, Equiv.symm_symm, Equiv.prodAssoc_apply, ← hinit₁_pt]
    sum_ring [star_mul']
  have hφ₂_pt : partialTraceRight (pureState φ₂) = qip3Channel2 V τ := by
    simpa [φ₂, φ₂_joint, qip3Channel2, Matrix.star_eq_conjTranspose, hψτ_emb_pt] using
      partialTraceRight_reindex_unitaryLeft (star (V.step ⟨1, by decide⟩)) ψτ_emb
  obtain ⟨Um, hUm, hU⟩ := exists_localUnitary_inner_eq_rootFidelity φ₁ φ₂
  let U : unitaryGroup (MReg × Anc) ℂ := ⟨Um, hUm⟩
  have : Nonempty Anc := ⟨(V.m0, (V.v0, V.m0))⟩
  let P : UnitaryProver V Anc := ⟨(V.m0, (V.v0, V.m0)), init₁,
    by rw [LinearIsometryEquiv.norm_map, norm_prodState, hψσ_norm, norm_ket, mul_one], fun _ => U⟩
  have hP_inner : ⟪P.finalState, ψτ_emb⟫_ℂ =
      (rootFidelity (qip3Channel1 V σ) (qip3Channel2 V τ) : ℂ) := by
    rw [← hφ₁_pt, ← hφ₂_pt, ← hU]
    trans ⟪unitaryEquiv (unitaryRight U) φ₁_joint, φ₂_joint⟫_ℂ
    · conv_lhs =>
        rw [show ψτ_emb = unitaryEquiv (unitaryLeft (τ := Anc) (V.step ⟨1, by decide⟩)) φ₂_joint by
          dsimp only [φ₂_joint]
          rw [← unitaryLeft_star, unitaryEquiv_star_eq_symm, LinearIsometryEquiv.apply_symm_apply]]
      exact (unitaryEquiv (unitaryLeft (τ := Anc) (V.step ⟨1, by decide⟩))).inner_map_map _ _
    · rw [← (reindexVec (Equiv.prodAssoc VReg MReg Anc)).inner_map_map,
        unitaryRight, unitaryEquiv_reindexUnitary]
      congr 1
  have hle := norm_inner_le_sqrt_acceptProb V P hτ_acc (ψτ := ψτ_emb)
    (by rw [LinearIsometryEquiv.norm_map, norm_prodState, hψτ_norm, norm_ket, mul_one]) hψτ_emb_pt
  rw [norm_inner_symm, hP_inner] at hle
  exact (re_trace_le_rootFidelity_of_block2x2_posSemidef hblk).trans
    (((Complex.re_le_norm _).trans hle).trans
      (Real.sqrt_le_sqrt ((acceptProb_le_qipUnitaryValue V P).trans hs)))

end ChannelsAndPrimal

end Cslib.Quantum
