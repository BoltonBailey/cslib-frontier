/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.DensityMatrix.ClassicalQuantumEntropy
public import CslibFrontier.Foundations.Quantum.POVM.Density
public import CslibFrontier.Probability.MutualInformation
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockCFC
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonal
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyDataProcessing
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyDomination
import CslibFrontier.Probability.Divergence

/-!
# Von Neumann entropy, Holevo's bound, and superdense-coding optimality

For a density matrix `ρ` on `ℂ^ι`, the **von Neumann entropy**
`S(ρ) = -tr(ρ log₂ ρ)` (`Cslib.Quantum.vonNeumannEntropy`) equals the Shannon entropy of its
eigenvalues (`vonNeumannEntropy_eq_sum_eigenvalues`), vanishes on pure states
(`vonNeumannEntropy_pureState`), is invariant under rectangular isometries
(`vonNeumannEntropy_conj_isometry`), is additive on Kronecker products
(`vonNeumannEntropy_kronecker`), and satisfies subadditivity (`vonNeumannEntropy_subadditivity`)
and the Araki–Lieb triangle inequality (`vonNeumannEntropy_arakiLieb`).

For a finite ensemble `(p, ρ)` of states `ρ_x` drawn according to `p : PMF X`, the **Holevo
information** `χ(p, ρ) = S(∑_x p(x) ρ_x) - ∑_x p(x) S(ρ_x)` (`Cslib.Quantum.holevoInformation`)
equals the classical–quantum mutual information `mutualInformation (classicalQuantumState p ρ)`
converted from nats to bits (`mutualInformation_classicalQuantumState_eq_holevoInformation`).
Combining Stinespring isometric invariance with partial-trace monotonicity
(`relativeEntropy_partialTraceRight_le`) gives monotonicity of quantum relative entropy and of
Holevo information under arbitrary trace-preserving Kraus channels (`relativeEntropy_kraus_le`,
`holevoInformation_kraus_le`).

Specializing Kraus monotonicity to the quantum-to-classical POVM measurement channel proves
**Holevo's bound** ([Holevo][Holevo1973]; [Nielsen and Chuang][NielsenChuang2010], Theorem 12.1;
[Watrous][Watrous2018], Theorem 5.49): for every prior `p : PMF X`, density-matrix ensemble `ρ`,
and POVM `M : POVM Y ι`, the classical mutual information between `X` and `M`'s outcome `Y`
satisfies `I(X : Y) ≤ χ(p, ρ)` (`mutualInfo_measureDensity_le_holevoInformation`).

Two communication bounds follow immediately:
* **Unassisted quantum communication** ([Watrous][Watrous2018], Corollary 5.50;
  [de Wolf][deWolf2019], Chapter 15, Theorem 3, part 1): without prior entanglement, sending a
  register on `ℂ^ι` conveys at most `log₂ |ι|` bits (`mutualInfo_measureDensity_le_logb_card`),
  and sending `n` qubits conveys at most `n` bits (`mutualInfo_measureDensity_qubits_le`).
* **Entanglement-assisted quantum communication and superdense-coding optimality**
  ([de Wolf][deWolf2019], Chapter 15, Theorem 3, part 2): even when Alice and Bob share an
  arbitrary prior bipartite state `σ` on `ℂ^{ι₀ × κ}` (with Bob's system `ℂ^κ` of arbitrary finite
  dimension) and Alice encodes `x` by any trace-preserving Kraus channel from `ℂ^{ι₀}` to `ℂ^ι`
  before sending the `ι` register to Bob, no-signalling (`partialTraceLeft_kraus`) together with
  subadditivity and Araki–Lieb caps the Holevo information at `2 log₂ |ι|`
  (`holevoInformation_kraus_onFirst_le`), so Bob's joint measurement on `ι × κ` extracts at most
  `2 log₂ |ι|` bits (`mutualInfo_entanglementAssisted_le`), or `2n` bits for `n` transmitted
  qubits (`mutualInfo_entanglementAssisted_qubits_le`). For one qubit (`ι = Bool`) this upper
  bound is `2` bits, attained by superdense coding ([Bennett and Wiesner][BennettWiesner1992]).

## Main definitions

* `Cslib.Quantum.vonNeumannEntropy`: von Neumann entropy `S(ρ) = -tr(ρ log₂ ρ)` in bits.
* `Cslib.Quantum.holevoInformation`: Holevo's `χ` quantity `S(∑_x p_x ρ_x) - ∑_x p_x S(ρ_x)`.

## Main results

* `Cslib.Quantum.relativeEntropy_conj_isometry`, `Cslib.Quantum.relativeEntropy_kraus_le`:
  isometric invariance and Kraus-channel monotonicity of quantum relative entropy.
* `Cslib.Quantum.vonNeumannEntropy_subadditivity`, `Cslib.Quantum.vonNeumannEntropy_arakiLieb`:
  subadditivity and Araki–Lieb triangle inequality for von Neumann entropy.
* `Cslib.Quantum.holevoInformation_nonneg`, `Cslib.Quantum.holevoInformation_le_logb_card`,
  `Cslib.Quantum.holevoInformation_le_entropy`, `Cslib.Quantum.holevoInformation_kraus_le`:
  fundamental bounds and data processing for Holevo information.
* `Cslib.Quantum.mutualInfo_measureDensity_le_holevoInformation`: Holevo's bound `I(X : Y) ≤ χ`.
* `Cslib.Quantum.mutualInfo_measureDensity_le_logb_card`,
  `Cslib.Quantum.mutualInfo_measureDensity_qubits_le`: unassisted `log₂ |ι|` and `n`-qubit caps.
* `Cslib.Quantum.holevoInformation_kraus_onFirst_le`,
  `Cslib.Quantum.mutualInfo_entanglementAssisted_le`,
  `Cslib.Quantum.mutualInfo_entanglementAssisted_qubits_le`,
  `Cslib.Quantum.mutualInfo_unitary_onFirst_le`: entanglement-assisted `2 log₂ |ι|` and `2n`-qubit
  caps (optimality of superdense coding).

## References

* [A. S. Holevo, *Bounds for the Quantity of Information Transmitted by a Quantum Communication
  Channel*][Holevo1973]
* [M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*][NielsenChuang2010],
  Section 12.1.1, Theorem 12.1.
* [J. Watrous, *The Theory of Quantum Information*][Watrous2018], Chapter 5, Proposition 5.19,
  Theorems 5.23–5.25, 5.35, and 5.49, Corollary 5.50.
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019], Chapter 15, Theorem 3.
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open Cslib.Probability.PMF
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### Isometric invariance and Kraus monotonicity of quantum relative entropy -/

section KrausDataProcessing

variable {ι ι' κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem cfc_conj_isometry {f : ℝ → ℝ} (hf0 : f 0 = 0) {V : Matrix κ ι ℂ}
    (hV : Vᴴ * V = 1) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    cfc f (V * A * Vᴴ) = V * cfc f A * Vᴴ := by
  let Q := V * A * Vᴴ
  have hQ : Q.IsHermitian := by
    change (V * A * Vᴴ)ᴴ = V * A * Vᴴ
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  have hQV : Q * V = V * A := by
    simp only [Q, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hPQ : (1 - V * Vᴴ) * Q = 0 := by
    simp only [Q, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul, sub_self]
  let U : Matrix κ κ ℂ := hQ.eigenvectorUnitary
  have hP_cfc : (1 - V * Vᴴ) * cfc f Q = 0 := by
    have hspec : Q = U * diagonal (fun j => (hQ.eigenvalues j : ℂ)) * Uᴴ := hQ.spectral_theorem
    have hcfc : cfc f Q = U * diagonal (fun j => (f (hQ.eigenvalues j) : ℂ)) * Uᴴ := hQ.cfc_eq f
    have hPU_diag : (1 - V * Vᴴ) * U * diagonal (fun j => (hQ.eigenvalues j : ℂ)) = 0 := by
      have hU1 : Uᴴ * U = 1 := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
      have := congrArg (· * U) hPQ
      rw [Matrix.zero_mul, hspec] at this
      simpa only [Matrix.mul_assoc, hU1, Matrix.mul_one] using this
    rw [hcfc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    suffices h : (1 - V * Vᴴ) * U * diagonal (fun j => (f (hQ.eigenvalues j) : ℂ)) = 0 by
      rw [h, Matrix.zero_mul]
    ext i j
    simp only [mul_diagonal, Matrix.zero_apply]
    by_cases hev : hQ.eigenvalues j = 0
    · simp [hev, hf0]
    · have hij := congrFun (congrFun hPU_diag i) j
      simp only [mul_diagonal, Matrix.zero_apply] at hij
      have hz : (((1 : Matrix κ κ ℂ) - V * Vᴴ) * U) i j = 0 :=
        (mul_eq_zero.mp hij).resolve_right (Complex.ofReal_ne_zero.mpr hev)
      rw [hz, zero_mul]
  have hP_left : V * Vᴴ * cfc f Q = cfc f Q := by
    rwa [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at hP_cfc
  have hP_right : cfc f Q * (V * Vᴴ) = cfc f Q := by
    have hcfc_herm : (cfc f Q)ᴴ = cfc f Q := cfc_predicate f Q
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose, hcfc_herm, Matrix.mul_assoc] using
      congrArg conjTranspose hP_left
  calc cfc f Q
      = V * Vᴴ * cfc f Q * (V * Vᴴ) := by rw [hP_left, hP_right]
    _ = V * (Vᴴ * cfc f Q * V) * Vᴴ := by simp only [Matrix.mul_assoc]
    _ = V * cfc f A * Vᴴ := by
        rw [Cslib.ForMathlib.Matrix.conjTranspose_mul_cfc_mul_of_mul_eq f hV hQ hQV]

omit [DecidableEq κ] in
private theorem supportLE_conj_isometry_iff {V : Matrix κ ι ℂ} (hV : Vᴴ * V = 1)
    {ρ σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) :
    SupportLE (V * ρ * Vᴴ) (V * σ * Vᴴ) ↔ SupportLE ρ σ := by
  constructor
  · intro h v hv
    have hVv : Vᴴ *ᵥ (V *ᵥ v) = v := by rw [mulVec_mulVec, hV, one_mulVec]
    have hρw := h (V *ᵥ v) (by rw [← mulVec_mulVec, hVv, ← mulVec_mulVec, hv, mulVec_zero])
    rw [← mulVec_mulVec, hVv, ← mulVec_mulVec] at hρw
    have hmul := congrArg (Vᴴ *ᵥ ·) hρw
    rwa [mulVec_mulVec, hV, one_mulVec, mulVec_zero] at hmul
  · intro h w hw
    have hdot : star (Vᴴ *ᵥ w) ⬝ᵥ (σ *ᵥ (Vᴴ *ᵥ w)) = 0 := by
      rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec, vecMul_vecMul,
        ← dotProduct_mulVec, mulVec_mulVec, hw, dotProduct_zero]
    rw [← mulVec_mulVec, ← mulVec_mulVec, h (Vᴴ *ᵥ w) (hσ.dotProduct_mulVec_zero_iff.mp hdot),
      mulVec_zero]

omit [DecidableEq κ] in
private theorem trace_conj_isometry_mul {V : Matrix κ ι ℂ} (hV : Vᴴ * V = 1)
    (A B : Matrix ι ι ℂ) : ((V * A * Vᴴ) * (V * B * Vᴴ)).trace = (A * B).trace := by
  rw [isometry_mul_conjTranspose_mul hV, trace_isometry_mul_conjTranspose hV]

private theorem relativeEntropyReal_conj_isometry {V : Matrix κ ι ℂ} (hV : Vᴴ * V = 1)
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    relativeEntropyReal (V * ρ * Vᴴ) (V * σ * Vᴴ) = relativeEntropyReal ρ σ := by
  unfold relativeEntropyReal
  rw [cfc_conj_isometry Real.log_zero hV hρ, cfc_conj_isometry Real.log_zero hV hσ,
    ← Matrix.sub_mul, ← Matrix.mul_sub, trace_conj_isometry_mul hV]

/-- Rectangular isometries preserve quantum relative entropy, including infinite divergence. -/
theorem relativeEntropy_conj_isometry {V : Matrix κ ι ℂ} (hV : Vᴴ * V = 1)
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy (V * ρ * Vᴴ) (V * σ * Vᴴ) = relativeEntropy ρ σ := by
  have hiff : SupportLE (V * ρ * Vᴴ) (V * σ * Vᴴ) ↔ SupportLE ρ σ :=
    supportLE_conj_isometry_iff hV hσ
  by_cases hs : SupportLE ρ σ
  · rw [relativeEntropy_of_supportLE (hiff.mpr hs), relativeEntropy_of_supportLE hs,
      relativeEntropyReal_conj_isometry hV hρ.isHermitian hσ.isHermitian]
  · rw [relativeEntropy_of_not_supportLE (mt hiff.mp hs), relativeEntropy_of_not_supportLE hs]

/-- **Data processing for Kraus channels**: applying a trace-preserving Kraus operation
`ρ ↦ ∑_{a ∈ s} K_a ρ K_aᴴ` with `∑_{a ∈ s} K_aᴴ K_a = 1` cannot increase quantum relative entropy.
Proved via the Stinespring isometry into `ℂ^{ι' × s}` followed by `partialTraceRight`. -/
theorem relativeEntropy_kraus_le [Fintype ι'] [DecidableEq ι']
    {α : Type*} (s : Finset α) (K : α → Matrix ι' ι ℂ) (hK : ∑ a ∈ s, (K a)ᴴ * K a = 1)
    {ρ σ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relativeEntropy (∑ a ∈ s, K a * ρ * (K a)ᴴ) (∑ a ∈ s, K a * σ * (K a)ᴴ) ≤
      relativeEntropy ρ σ := by
  classical
  let V := stinespringIsometry s K
  have hV : Vᴴ * V = 1 := conjTranspose_stinespringIsometry_mul s K hK
  rw [← partialTraceRight_stinespringIsometry_conj s K ρ,
    ← partialTraceRight_stinespringIsometry_conj s K σ,
    ← relativeEntropy_conj_isometry hV hρ hσ]
  exact relativeEntropy_partialTraceRight_le
    (hρ.mul_mul_conjTranspose_same V) (hσ.mul_mul_conjTranspose_same V)

end KrausDataProcessing

/-! ### Von Neumann entropy -/

section VonNeumannEntropy

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Von Neumann entropy** `S(ρ) = -tr(ρ log₂ ρ)` of a matrix on `ℂ^ι`, in bits. -/
@[expose] noncomputable def vonNeumannEntropy (ρ : Matrix ι ι ℂ) : ℝ :=
  -(ρ * cfc Real.log ρ).trace.re / Real.log 2

private theorem isHermitian_diagonal_real {μ : Type*} [DecidableEq μ] (d : μ → ℝ) :
    (diagonal fun i => (d i : ℂ)).IsHermitian := by
  refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
  ext i
  simp

/-- Von Neumann entropy of the zero operator is zero. -/
@[simp] theorem vonNeumannEntropy_zero : vonNeumannEntropy (0 : Matrix ι ι ℂ) = 0 := by
  simp [vonNeumannEntropy]

/-- Von Neumann entropy of a real diagonal matrix is the binary Shannon sum of its entries. -/
theorem vonNeumannEntropy_diagonal (d : ι → ℝ) :
    vonNeumannEntropy (diagonal fun i => (d i : ℂ)) =
      (∑ i, Real.negMulLog (d i)) / Real.log 2 := by
  have hcfc : cfc Real.log (diagonal fun i => (d i : ℂ)) =
      diagonal fun i => (Real.log (d i) : ℂ) := by
    simpa only [RCLike.ofReal_eq_complex_ofReal] using
      Cslib.ForMathlib.Matrix.cfc_diagonal_real (𝕜 := ℂ) Real.log d
  simp only [vonNeumannEntropy, hcfc, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re, Real.negMulLog, Finset.sum_neg_distrib, neg_mul]

private theorem vonNeumannEntropy_fromBlocks_diagonal {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    vonNeumannEntropy (fromBlocks A 0 0 B) = vonNeumannEntropy A + vonNeumannEntropy B := by
  simp only [vonNeumannEntropy, Cslib.ForMathlib.Matrix.cfc_fromBlocks_diagonal Real.log hA hB,
    fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, trace_fromBlocks,
    Complex.add_re]
  ring

/-- Rectangular isometries preserve von Neumann entropy. -/
theorem vonNeumannEntropy_conj_isometry {V : Matrix κ ι ℂ} (hV : Vᴴ * V = 1)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    vonNeumannEntropy (V * ρ * Vᴴ) = vonNeumannEntropy ρ := by
  unfold vonNeumannEntropy
  rw [cfc_conj_isometry Real.log_zero hV hρ, trace_conj_isometry_mul hV]

/-- Von Neumann entropy equals `-∑_i λ_i log₂ λ_i` for the eigenvalues `λ_i` of `ρ`. -/
theorem vonNeumannEntropy_eq_sum_eigenvalues {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    vonNeumannEntropy ρ = (∑ i, Real.negMulLog (hρ.eigenvalues i)) / Real.log 2 := by
  let U : Matrix ι ι ℂ := hρ.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
  have hspec : ρ = U * diagonal (fun i => (hρ.eigenvalues i : ℂ)) * Uᴴ := hρ.spectral_theorem
  conv_lhs => rw [hspec]
  rw [vonNeumannEntropy_conj_isometry hU (isHermitian_diagonal_real _), vonNeumannEntropy_diagonal]

private noncomputable def eigenvaluePMF {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) : PMF ι :=
  PMF.ofFintype (fun i => ENNReal.ofReal (hρ.posSemidef.isHermitian.eigenvalues i)) <| by
    have hsum : ∑ i, hρ.posSemidef.isHermitian.eigenvalues i = 1 := by
      have ht := hρ.posSemidef.isHermitian.trace_eq_sum_eigenvalues
      rw [hρ.trace_eq_one] at ht
      change (1 : ℂ) = ∑ i, (hρ.posSemidef.isHermitian.eigenvalues i : ℂ) at ht
      exact_mod_cast ht.symm
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hρ.posSemidef.eigenvalues_nonneg i), hsum,
      ENNReal.ofReal_one]

private theorem eigenvaluePMF_apply_toReal {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (i : ι) :
    (eigenvaluePMF hρ i).toReal = hρ.posSemidef.isHermitian.eigenvalues i :=
  ENNReal.toReal_ofReal (hρ.posSemidef.eigenvalues_nonneg i)

private theorem vonNeumannEntropy_eq_entropy_eigenvaluePMF {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropy ρ = entropy (eigenvaluePMF hρ) := by
  rw [vonNeumannEntropy_eq_sum_eigenvalues hρ.posSemidef.isHermitian, entropy_eq_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [eigenvaluePMF_apply_toReal]

/-- Von Neumann entropy of a density matrix is nonnegative. -/
theorem vonNeumannEntropy_nonneg {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ vonNeumannEntropy ρ := by
  rw [vonNeumannEntropy_eq_entropy_eigenvaluePMF hρ]
  exact entropy_nonneg _

/-- Von Neumann entropy of a real scalar multiple of a unit pure state is `-c log₂ c`. -/
theorem vonNeumannEntropy_smul_pureState (c : ℝ) {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    vonNeumannEntropy (c • pureState ψ) = Real.negMulLog c / Real.log 2 := by
  let V : Matrix ι Unit ℂ := Matrix.of fun i _ => ψ.ofLp i
  have hV : Vᴴ * V = 1 := by
    ext ⟨⟩ ⟨⟩
    have hnorm : ∑ i : ι, ‖ψ.ofLp i‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hψ, one_pow]
    rw [Matrix.mul_apply, Matrix.one_apply_eq]
    have hterm (i : ι) : Vᴴ () i * V i () = ((‖ψ.ofLp i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [V, conjTranspose_apply, of_apply]
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm, ← Complex.ofReal_sum, hnorm, Complex.ofReal_one]
  have hpure : c • pureState ψ = V * (diagonal fun _ : Unit => (c : ℂ)) * Vᴴ := by
    ext i j
    simp [pureState_apply, V, Matrix.mul_apply, conjTranspose_apply, Complex.real_smul]
    ring
  rw [hpure, vonNeumannEntropy_conj_isometry hV (isHermitian_diagonal_real _),
    vonNeumannEntropy_diagonal]
  simp

/-- Every pure state has zero von Neumann entropy. -/
theorem vonNeumannEntropy_pureState {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    vonNeumannEntropy (pureState ψ) = 0 := by
  simpa [Real.negMulLog] using vonNeumannEntropy_smul_pureState 1 hψ

/-- The maximally mixed state `(1 / |ι|) • 1` on a nonempty register has von Neumann entropy
`log₂ |ι|`. -/
theorem vonNeumannEntropy_maximallyMixed [Nonempty ι] :
    vonNeumannEntropy ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) =
      Real.logb 2 (Fintype.card ι) := by
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hdiag : ((Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)) =
      diagonal fun _ : ι => (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hdiag, vonNeumannEntropy_diagonal]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog, Real.log_inv,
    Real.logb]
  field_simp [hcard_pos.ne']

/-- Von Neumann entropy of any density matrix on `ℂ^ι` is at most `log₂ |ι|`. -/
theorem vonNeumannEntropy_le_logb_card {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropy ρ ≤ Real.logb 2 (Fintype.card ι) := by
  rw [vonNeumannEntropy_eq_entropy_eigenvaluePMF hρ]
  simpa only [Finset.card_univ] using
    entropy_le_logb_card_of_support_subset (eigenvaluePMF hρ) (s := Finset.univ)
      (fun _ _ => Finset.mem_univ _)

/-- Von Neumann entropy is additive across Kronecker products of density matrices. -/
theorem vonNeumannEntropy_kronecker {ρ : Matrix ι ι ℂ} {σ : Matrix κ κ ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    vonNeumannEntropy (ρ ⊗ₖ σ) = vonNeumannEntropy ρ + vonNeumannEntropy σ := by
  let hA := hρ.posSemidef.isHermitian
  let hB := hσ.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let W : Matrix κ κ ℂ := hB.eigenvectorUnitary
  let D : Matrix ι ι ℂ := diagonal fun i => (hA.eigenvalues i : ℂ)
  let E : Matrix κ κ ℂ := diagonal fun k => (hB.eigenvalues k : ℂ)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hW : Wᴴ * W = 1 := Unitary.coe_star_mul_self hB.eigenvectorUnitary
  have hUW : (U ⊗ₖ W)ᴴ * (U ⊗ₖ W) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hW, one_kronecker_one]
  have hkr : ρ ⊗ₖ σ = (U ⊗ₖ W) * (D ⊗ₖ E) * (U ⊗ₖ W)ᴴ := by
    conv_lhs => rw [hA.spectral_theorem, hB.spectral_theorem]
    change (U * D * Uᴴ) ⊗ₖ (W * E * Wᴴ) = _
    rw [conjTranspose_kronecker, mul_kronecker_mul, mul_kronecker_mul]
  have hDE_diag : D ⊗ₖ E =
      diagonal fun p : ι × κ => ((hA.eigenvalues p.1 * hB.eigenvalues p.2 : ℝ) : ℂ) := by
    ext ⟨i, k⟩ ⟨i', k'⟩
    by_cases hi : i = i' <;> by_cases hk : k = k' <;> simp [D, E, kroneckerMap_apply, hi, hk]
  rw [hkr, hDE_diag, vonNeumannEntropy_conj_isometry hUW (isHermitian_diagonal_real _),
    vonNeumannEntropy_diagonal, vonNeumannEntropy_eq_entropy_eigenvaluePMF hρ,
    vonNeumannEntropy_eq_entropy_eigenvaluePMF hσ]
  rw [← entropy_prod (eigenvaluePMF hρ) (eigenvaluePMF hσ), entropy_eq_sum]
  congr 1
  refine sum_congr rfl fun ⟨i, k⟩ _ => ?_
  simp only [bind_map_prodMk_apply, ENNReal.toReal_mul, eigenvaluePMF_apply_toReal]

private theorem vonNeumannEntropy_transpose {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    vonNeumannEntropy ρᵀ = vonNeumannEntropy ρ := by
  let U : Matrix ι ι ℂ := hρ.eigenvectorUnitary
  let f := (starRingEnd ℂ).mapMatrix (m := ι)
  have hconj (A : Matrix ι ι ℂ) : f Aᴴ = (f A)ᴴ := by
    ext i j
    simp [f, conjTranspose_apply]
  have hV : (f U)ᴴ * f U = 1 := by
    have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hρ.eigenvectorUnitary
    simpa only [← hconj, ← map_mul, map_one] using congrArg f hU
  have hρT : ρᵀ = f ρ := by
    ext i j
    simpa [f, transpose_apply, conjTranspose_apply] using (congrFun (congrFun hρ.eq j) i).symm
  have hspec : f ρ = f U * diagonal (fun i => (hρ.eigenvalues i : ℂ)) * (f U)ᴴ := by
    have hρ_spec : ρ = U * diagonal (fun i => (hρ.eigenvalues i : ℂ)) * Uᴴ := hρ.spectral_theorem
    conv_lhs => rw [hρ_spec]
    rw [map_mul, map_mul, hconj]
    congr 2
    ext i j
    by_cases h : i = j <;> simp [f, h]
  rw [hρT, hspec, vonNeumannEntropy_conj_isometry hV (isHermitian_diagonal_real _),
    vonNeumannEntropy_diagonal, vonNeumannEntropy_eq_sum_eigenvalues hρ]

private theorem vonNeumannEntropy_mul_conjTranspose (M : Matrix ι κ ℂ) :
    vonNeumannEntropy (M * Mᴴ) = vonNeumannEntropy (Mᴴ * M) := by
  let B : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := fromBlocks 0 M 0 0
  obtain ⟨U, hU, hpolar⟩ := B.exists_unitary_polar
  have hBB : B * Bᴴ = U * (Bᴴ * B) * Uᴴ := by
    have hH := (CFC.sqrt_nonneg (Bᴴ * B)).posSemidef.isHermitian.eq
    conv_lhs => rw [← hpolar]
    rw [conjTranspose_mul, hH, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt _),
      CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self B).nonneg, ← Matrix.mul_assoc]
  have h1 : B * Bᴴ = fromBlocks (M * Mᴴ) 0 0 0 := by
    simp [B, fromBlocks_conjTranspose, fromBlocks_multiply]
  have h2 : Bᴴ * B = fromBlocks 0 0 0 (Mᴴ * M) := by
    simp [B, fromBlocks_conjTranspose, fromBlocks_multiply]
  have heq := congrArg vonNeumannEntropy hBB
  rw [vonNeumannEntropy_conj_isometry ((mem_unitaryGroup_iff').mp hU)
      (posSemidef_conjTranspose_mul_self B).isHermitian,
    h1, h2,
    vonNeumannEntropy_fromBlocks_diagonal (posSemidef_self_mul_conjTranspose M).isHermitian
      isHermitian_zero,
    vonNeumannEntropy_fromBlocks_diagonal isHermitian_zero
      (posSemidef_conjTranspose_mul_self M).isHermitian] at heq
  simpa using heq

/-- Both reduced states of a bipartite pure state have equal von Neumann entropy. -/
theorem vonNeumannEntropy_partialTrace_pureState_eq (ψ : EuclideanSpace ℂ (ι × κ)) :
    vonNeumannEntropy (partialTraceRight (pureState ψ)) =
      vonNeumannEntropy (partialTraceLeft (pureState ψ)) := by
  rw [partialTraceRight_pureState_eq_coefficients, partialTraceLeft_pureState_eq_coefficients,
    vonNeumannEntropy_transpose (posSemidef_conjTranspose_mul_self _).isHermitian,
    vonNeumannEntropy_mul_conjTranspose]

private theorem sum_single_conj_eq_diagonal (A : Matrix ι ι ℂ) :
    ∑ i : ι, single i i (1 : ℂ) * A * (single i i (1 : ℂ))ᴴ = diagonal fun i => A i i := by
  simp only [conjTranspose_single, star_one, Matrix.single_mul_mul_single, one_mul, mul_one,
    Matrix.sum_single_eq_diagonal]

private theorem vonNeumannEntropy_le_vonNeumannEntropy_diag {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy (diagonal fun i => ((ρ i i).re : ℂ)) := by
  have : Nonempty ι := nonempty_of_isDensityMatrix hρ
  let K (i : ι) : Matrix ι ι ℂ := single i i 1
  have hK : ∑ i : ι, (K i)ᴴ * K i = 1 := by
    simp only [K, conjTranspose_single, star_one, single_mul_single_same, mul_one, sum_single_one]
  let π : Matrix ι ι ℂ := (Fintype.card ι : ℝ)⁻¹ • (1 : Matrix ι ι ℂ)
  have hπ_psd : π.PosSemidef := PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg _))
  let Δρ := diagonal fun i => ((ρ i i).re : ℂ)
  have hΔρ : ∑ i : ι, K i * ρ * (K i)ᴴ = Δρ := by
    rw [sum_single_conj_eq_diagonal]
    congr 1
    funext j
    exact Complex.ext rfl (by
      rw [Complex.ofReal_im]
      have hh := congrFun (congrFun hρ.posSemidef.isHermitian.eq j) j
      simpa only [conjTranspose_apply, Complex.star_def, Complex.conj_im, neg_eq_self] using
        (Complex.ext_iff.mp hh).2)
  have hΔπ : ∑ i : ι, K i * π * (K i)ᴴ = π := by
    rw [sum_single_conj_eq_diagonal]
    ext j k
    by_cases h : j = k <;> simp [π, h]
  have hk := relativeEntropy_kraus_le Finset.univ K hK hρ.posSemidef hπ_psd
  rw [hΔρ, hΔπ] at hk
  have hΔ_tr : Δρ.trace.re = 1 := by
    have ht := congrArg Complex.re hρ.trace_eq_one
    rw [Matrix.trace, Complex.re_sum, Complex.one_re] at ht
    simpa only [Δρ, trace_diagonal, Complex.re_sum, Complex.ofReal_re, diag_apply] using ht
  have hpos : (0 : ℝ) < (Fintype.card ι : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hsupp (A : Matrix ι ι ℂ) : SupportLE A 1 := fun v hv => by
    rw [one_mulVec] at hv
    simp [hv]
  have hcfc1 : cfc Real.log (1 : Matrix ι ι ℂ) = 0 := by simp [Real.log_one]
  rw [relativeEntropy_smul_right (isHermitian_diagonal_real _) isHermitian_one hpos,
    relativeEntropy_smul_right hρ.posSemidef.isHermitian isHermitian_one hpos,
    relativeEntropy_of_supportLE (hsupp Δρ), relativeEntropy_of_supportLE (hsupp ρ),
    hΔ_tr, hρ.trace_eq_one, Complex.one_re, ← WithTop.coe_add, ← WithTop.coe_add,
    WithTop.coe_le_coe] at hk
  simp only [relativeEntropyReal, hcfc1, sub_zero] at hk
  rw [vonNeumannEntropy, vonNeumannEntropy,
    div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))]
  linarith

private theorem conjTranspose_eigenvectorUnitary_mul {μ : Type*} [Fintype μ] [DecidableEq μ]
    {M : Matrix μ μ ℂ} (hM : M.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix μ μ ℂ)ᴴ * M * (hM.eigenvectorUnitary : Matrix μ μ ℂ) =
      diagonal fun j => (hM.eigenvalues j : ℂ) := by
  simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, star_eq_conjTranspose,
    conjTranspose_conjTranspose, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
    hM.conjStarAlgAut_star_eigenvectorUnitary

/-- **Subadditivity of von Neumann entropy** ([Watrous][Watrous2018], Theorem 5.24):
`S(ρ_{AB}) ≤ S(ρ_A) + S(ρ_B)` for every bipartite density matrix `ρ`. -/
theorem vonNeumannEntropy_subadditivity {ρ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropy ρ ≤
      vonNeumannEntropy (partialTraceRight ρ) + vonNeumannEntropy (partialTraceLeft ρ) := by
  let hA := hρ.partialTraceRight.posSemidef.isHermitian
  let hB := hρ.partialTraceLeft.posSemidef.isHermitian
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let W : Matrix κ κ ℂ := hB.eigenvectorUnitary
  have hU_mem : Uᴴ ∈ unitaryGroup ι ℂ := Unitary.star_mem hA.eigenvectorUnitary.property
  have hW_mem : Wᴴ ∈ unitaryGroup κ ℂ := Unitary.star_mem hB.eigenvectorUnitary.property
  have hV_mem : (Uᴴ ⊗ₖ Wᴴ) ∈ unitaryGroup (ι × κ) ℂ := kronecker_mem_unitary hU_mem hW_mem
  let σ : Matrix (ι × κ) (ι × κ) ℂ := (Uᴴ ⊗ₖ Wᴴ) * ρ * (Uᴴ ⊗ₖ Wᴴ)ᴴ
  have hσ : IsDensityMatrix σ := hρ.conj_unitary hV_mem
  let q : PMF (ι × κ) := POVM.basis.measureDensity σ hσ
  have hnonneg (p : ι × κ) : 0 ≤ (σ p p).re := by
    simpa only [POVM.densityProb_basis] using POVM.densityProb_nonneg POVM.basis hσ.posSemidef p
  have hdiag : (diagonal fun p : ι × κ => ((σ p p).re : ℂ)) =
      diagonal fun p : ι × κ => ((q p).toReal : ℂ) := by
    ext p p'
    by_cases hp : p = p'
    · subst hp
      simp [q, POVM.measureDensity_apply, POVM.densityProb_basis, ENNReal.toReal_ofReal (hnonneg p)]
    · simp [hp]
  have hfst : q.map Prod.fst = eigenvaluePMF hρ.partialTraceRight := by
    ext i
    rw [PMF.map_apply, tsum_fintype, eigenvaluePMF, PMF.ofFintype_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single i (fun _ _ h => by simp [Ne.symm h]) (by simp)]
    simp only [ite_true, q, POVM.measureDensity_apply, POVM.densityProb_basis]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hnonneg (i, k), ← Complex.re_sum,
      ← partialTraceRight_apply]
    have h1 : partialTraceRight σ = Uᴴ * partialTraceRight ρ * U := by
      simpa only [σ, conjTranspose_conjTranspose] using
        partialTraceRight_kronecker_conj_unitary Uᴴ hW_mem ρ
    rw [h1, show Uᴴ * partialTraceRight ρ * U = _ from conjTranspose_eigenvectorUnitary_mul hA,
      diagonal_apply_eq, Complex.ofReal_re]
  have hsnd : q.map Prod.snd = eigenvaluePMF hρ.partialTraceLeft := by
    ext k
    rw [PMF.map_apply, tsum_fintype, eigenvaluePMF, PMF.ofFintype_apply,
      Fintype.sum_prod_type_right,
      Finset.sum_eq_single k (fun _ _ h => by simp [Ne.symm h]) (by simp)]
    simp only [ite_true, q, POVM.measureDensity_apply, POVM.densityProb_basis]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hnonneg (i, k), ← Complex.re_sum,
      ← partialTraceLeft_apply]
    have h1 : partialTraceLeft σ = Wᴴ * partialTraceLeft ρ * W := by
      simpa only [σ, conjTranspose_conjTranspose] using
        partialTraceLeft_kronecker_conj_unitary hU_mem Wᴴ ρ
    rw [h1, show Wᴴ * partialTraceLeft ρ * W = _ from conjTranspose_eigenvectorUnitary_mul hB,
      diagonal_apply_eq, Complex.ofReal_re]
  calc
    vonNeumannEntropy ρ = vonNeumannEntropy σ :=
        (vonNeumannEntropy_conj_isometry ((mem_unitaryGroup_iff').mp hV_mem)
          hρ.posSemidef.isHermitian).symm
    _ ≤ vonNeumannEntropy (diagonal fun p : ι × κ => ((σ p p).re : ℂ)) :=
        vonNeumannEntropy_le_vonNeumannEntropy_diag hσ
    _ = entropy q := by rw [hdiag, vonNeumannEntropy_diagonal, entropy_eq_sum]
    _ ≤ entropy (q.map Prod.fst) + entropy (q.map Prod.snd) :=
        entropy_le_entropy_map_fst_add_entropy_map_snd q
    _ = vonNeumannEntropy (partialTraceRight ρ) + vonNeumannEntropy (partialTraceLeft ρ) := by
        rw [hfst, hsnd, ← vonNeumannEntropy_eq_entropy_eigenvaluePMF hρ.partialTraceRight,
          ← vonNeumannEntropy_eq_entropy_eigenvaluePMF hρ.partialTraceLeft]

/-- **Araki–Lieb triangle inequality** ([Watrous][Watrous2018], Theorem 5.25):
`S(ρ_B) - S(ρ_A) ≤ S(ρ_{AB})` for every bipartite density matrix `ρ`. -/
theorem vonNeumannEntropy_arakiLieb {ρ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropy (partialTraceLeft ρ) - vonNeumannEntropy (partialTraceRight ρ) ≤
      vonNeumannEntropy ρ := by
  let S := CFC.sqrt ρ
  have hS_herm : Sᴴ = S := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian.eq
  have hS_sq : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  let e : ((ι × κ) × (ι × κ)) ≃ (κ × (ι × (ι × κ))) :=
    { toFun := fun ⟨⟨i, k⟩, r⟩ => ⟨k, ⟨i, r⟩⟩
      invFun := fun ⟨k, ⟨i, r⟩⟩ => ⟨⟨i, k⟩, r⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  let Ψ := matrixPurification S
  let Φ : EuclideanSpace ℂ (κ × (ι × (ι × κ))) := WithLp.toLp 2 fun p => Ψ.ofLp (e.symm p)
  have hR_Ψ : partialTraceRight (pureState Ψ) = ρ :=
    partialTraceRight_pureState_sqrtPurification hρ.posSemidef
  have hR_Φ : partialTraceRight (pureState Φ) = partialTraceLeft ρ := by
    ext k₁ k₂
    simp only [← hR_Ψ, partialTraceLeft_apply, partialTraceRight_apply, pureState_apply,
      Fintype.sum_prod_type]
    rfl
  let ω := partialTraceLeft (pureState Φ)
  have hΦ_norm : ‖Φ‖ = 1 := by
    have hsq : ‖Φ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, show (∑ p, ‖Φ.ofLp p‖ ^ 2) = ∑ pq, ‖Ψ.ofLp pq‖ ^ 2 from
        e.symm.sum_comp (fun pq => ‖Ψ.ofLp pq‖ ^ 2), ← EuclideanSpace.norm_sq_eq,
        norm_sqrtPurification hρ, one_pow]
    nlinarith [norm_nonneg Φ]
  have hω_A : partialTraceRight ω = partialTraceRight ρ := by
    ext i₁ i₂
    simp only [ω, ← hR_Ψ, partialTraceRight_apply, partialTraceLeft_apply, pureState_apply]
    rw [Finset.sum_comm]
    rfl
  have hω_R : partialTraceLeft ω = ρᵀ := by
    ext r₁ r₂
    simp only [ω, partialTraceLeft_apply, pureState_apply, transpose_apply, ← hS_sq,
      Matrix.mul_apply, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun k _ => ?_
    change S (i, k) r₁ * star (S (i, k) r₂) = S r₂ (i, k) * S (i, k) r₁
    have hs2 : star (S (i, k) r₂) = S r₂ (i, k) := by
      simpa only [conjTranspose_apply] using congrFun (congrFun hS_herm r₂) (i, k)
    rw [hs2, mul_comm]
  have hsub := vonNeumannEntropy_subadditivity (isDensityMatrix_pureState hΦ_norm).partialTraceLeft
  rw [hω_A, hω_R, vonNeumannEntropy_transpose hρ.posSemidef.isHermitian,
    ← vonNeumannEntropy_partialTrace_pureState_eq Φ, hR_Φ] at hsub
  linarith

end VonNeumannEntropy

/-! ### Holevo information and Holevo's bound -/

section HolevoBound

variable {X Y ι ι' κ : Type*} [Fintype ι] [DecidableEq ι]

/-- **Holevo information** `χ(p, ρ) = S(∑_x p(x) ρ_x) - ∑_x p(x) S(ρ_x)` of a finite ensemble
of states on `ℂ^ι`, in bits ([Holevo][Holevo1973]; [Nielsen and Chuang][NielsenChuang2010],
Section 12.1.1). -/
@[expose] noncomputable def holevoInformation [Fintype X] (p : PMF X) (ρ : X → Matrix ι ι ℂ) : ℝ :=
  vonNeumannEntropy (∑ x, (p x).toReal • ρ x) -
    ∑ x, (p x).toReal * vonNeumannEntropy (ρ x)

/-- Classical–quantum mutual information (in nats) equals `ln 2` times the Holevo information
(in bits). -/
theorem mutualInformation_classicalQuantumState_eq_holevoInformation [Fintype X] [DecidableEq X]
    (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    mutualInformation (classicalQuantumState p ρ) =
      ((Real.log 2 * holevoInformation p ρ : ℝ) : WithTop ℝ) := by
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [mutualInformation_classicalQuantumState_eq_coe_sum p hρ]
  congr 1
  let μ := partialTraceRight (classicalQuantumState p ρ)
  have hμ : μ = ∑ x, (p x).toReal • ρ x := partialTraceRight_classicalQuantumState p ρ
  have hlin : (μ * cfc Real.log μ).trace.re =
      ∑ x, (p x).toReal * (ρ x * cfc Real.log μ).trace.re := by
    rw [hμ, Finset.sum_mul, trace_sum, Complex.re_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [Matrix.smul_mul, trace_smul, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsum_diff :
      ∑ x, (p x).toReal * relativeEntropyReal (ρ x) μ =
        (∑ x, (p x).toReal * (ρ x * cfc Real.log (ρ x)).trace.re) -
          (μ * cfc Real.log μ).trace.re := by
    rw [hlin, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [relativeEntropyReal, mul_sub, trace_sub, Complex.sub_re]
  rw [hsum_diff, holevoInformation, ← hμ, vonNeumannEntropy]
  simp only [vonNeumannEntropy]
  rw [mul_sub, mul_div_cancel₀ _ hlog2, mul_sum]
  have hterm (x : X) :
      Real.log 2 * ((p x).toReal * (-(ρ x * cfc Real.log (ρ x)).trace.re / Real.log 2)) =
        -((p x).toReal * (ρ x * cfc Real.log (ρ x)).trace.re) := by
    field_simp [hlog2]
  simp_rw [hterm, Finset.sum_neg_distrib]
  ring

private theorem log_two_mul_holevoInformation_eq_sum [Fintype X] [DecidableEq X]
    (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    Real.log 2 * holevoInformation p ρ =
      ∑ x, (p x).toReal *
        relativeEntropyReal (ρ x) (partialTraceRight (classicalQuantumState p ρ)) := by
  have h := mutualInformation_classicalQuantumState_eq_holevoInformation p hρ
  rw [mutualInformation_classicalQuantumState_eq_coe_sum p hρ, WithTop.coe_eq_coe] at h
  exact h.symm

/-- Holevo information is nonnegative (equivalently, von Neumann entropy is concave). -/
theorem holevoInformation_nonneg [Fintype X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) : 0 ≤ holevoInformation p ρ := by
  classical
  refine nonneg_of_mul_nonneg_right ?_ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  rw [log_two_mul_holevoInformation_eq_sum p hρ]
  refine Finset.sum_nonneg fun x _ => ?_
  by_cases hx : x ∈ p.support
  · exact mul_nonneg ENNReal.toReal_nonneg
      (relativeEntropyReal_nonneg (hρ x)
        (isDensityMatrix_classicalQuantumState p hρ).partialTraceRight
        (supportLE_partialTraceRight_classicalQuantumState p hρ hx))
  · simp [(p.apply_eq_zero_iff x).mpr hx]

/-- Holevo information is at most the von Neumann entropy of the ensemble average. -/
theorem holevoInformation_le_vonNeumannEntropy [Fintype X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    holevoInformation p ρ ≤ vonNeumannEntropy (∑ x, (p x).toReal • ρ x) := by
  rw [holevoInformation]
  have hsum : 0 ≤ ∑ x, (p x).toReal * vonNeumannEntropy (ρ x) :=
    Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (vonNeumannEntropy_nonneg (hρ x))
  linarith

/-- Holevo information on `ℂ^ι` is at most `log₂ |ι|`. -/
theorem holevoInformation_le_logb_card [Fintype X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    holevoInformation p ρ ≤ Real.logb 2 (Fintype.card ι) := by
  classical
  have havg : IsDensityMatrix (∑ x, (p x).toReal • ρ x) := by
    rw [← partialTraceRight_classicalQuantumState p ρ]
    exact (isDensityMatrix_classicalQuantumState p hρ).partialTraceRight
  exact (holevoInformation_le_vonNeumannEntropy p hρ).trans (vonNeumannEntropy_le_logb_card havg)

/-- Holevo information is at most the Shannon entropy of the mixing weights:
`S(∑_x p(x) ρ_x) - ∑_x p(x) S(ρ_x) ≤ H(p)`. -/
theorem holevoInformation_le_entropy [Fintype X] (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    holevoInformation p ρ ≤ entropy p := by
  classical
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine le_of_mul_le_mul_left ?_ hlog2
  rw [log_two_mul_holevoInformation_eq_sum p hρ, entropy_eq_sum, mul_div_cancel₀ _ hlog2.ne']
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ p.support
  · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hx (p.apply_ne_top x)
    have hw := relativeEntropy_le_neg_log_weight (fun y => (p y).toReal)
      (fun _ => ENNReal.toReal_nonneg) ρ (fun y => (hρ y).posSemidef) x hp_pos (hρ x)
    rw [← partialTraceRight_classicalQuantumState p ρ,
      relativeEntropy_of_supportLE (supportLE_partialTraceRight_classicalQuantumState p hρ hx),
      WithTop.coe_le_coe] at hw
    simpa only [Real.negMulLog, neg_mul, mul_neg] using mul_le_mul_of_nonneg_left hw hp_pos.le
  · simp [(p.apply_eq_zero_iff x).mpr hx, Real.negMulLog]

/-- **Data processing for Holevo information** ([Watrous][Watrous2018], Section 5.3, eq. (5.272)
and Theorem 5.35): applying a trace-preserving Kraus channel to every state of an ensemble cannot
increase its Holevo information. -/
theorem holevoInformation_kraus_le [Fintype X] [Fintype ι'] [DecidableEq ι']
    {α : Type*} (s : Finset α) (K : α → Matrix ι' ι ℂ) (hK : ∑ a ∈ s, (K a)ᴴ * K a = 1)
    (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    holevoInformation p (fun x => ∑ a ∈ s, K a * ρ x * (K a)ᴴ) ≤ holevoInformation p ρ := by
  classical
  let Φ (A : Matrix ι ι ℂ) : Matrix ι' ι' ℂ := ∑ a ∈ s, K a * A * (K a)ᴴ
  have hΦ_dens (x : X) : IsDensityMatrix (Φ (ρ x)) := (hρ x).kraus s K hK
  have hΦ_avg : partialTraceRight (classicalQuantumState p (fun x => Φ (ρ x))) =
      Φ (partialTraceRight (classicalQuantumState p ρ)) := by
    rw [partialTraceRight_classicalQuantumState, partialTraceRight_classicalQuantumState]
    simp only [Φ, Finset.smul_sum, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact Finset.sum_comm
  refine le_of_mul_le_mul_left ?_ (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  rw [log_two_mul_holevoInformation_eq_sum p hΦ_dens, log_two_mul_holevoInformation_eq_sum p hρ]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ p.support
  · have hkraus := relativeEntropy_kraus_le s K hK (hρ x).posSemidef
      (isDensityMatrix_classicalQuantumState p hρ).partialTraceRight.posSemidef
    change relativeEntropy (Φ (ρ x)) (Φ (partialTraceRight (classicalQuantumState p ρ))) ≤ _
      at hkraus
    rw [← hΦ_avg,
      relativeEntropy_of_supportLE (supportLE_partialTraceRight_classicalQuantumState p hΦ_dens hx),
      relativeEntropy_of_supportLE (supportLE_partialTraceRight_classicalQuantumState p hρ hx),
      WithTop.coe_le_coe] at hkraus
    exact mul_le_mul_of_nonneg_left hkraus ENNReal.toReal_nonneg
  · simp [(p.apply_eq_zero_iff x).mpr hx]

/-- **Holevo's bound** ([Holevo][Holevo1973]; [Nielsen and Chuang][NielsenChuang2010],
Theorem 12.1; [Watrous][Watrous2018], Theorem 5.49): if Alice samples `x` from `p : PMF X` and
prepares the density matrix `ρ x` on `ℂ^ι`, and Bob measures with any POVM `M : POVM Y ι`, the
classical mutual information between `X` and `Y` is at most the Holevo information `χ(p, ρ)`. -/
theorem mutualInfo_measureDensity_le_holevoInformation [Fintype X] [Fintype Y]
    (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) (M : POVM Y ι) :
    mutualInfo (p.bind fun x => (M.measureDensity (ρ x) (hρ x)).map (x, ·)) ≤
      holevoInformation p ρ := by
  classical
  let L (y : Y) : Matrix ι ι ℂ := CFC.sqrt (M.effect y)
  have hL (y : Y) : (L y)ᴴ * L y = M.effect y := by
    rw [(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq,
      CFC.sqrt_mul_sqrt_self _ (M.posSemidef y).nonneg]
  let K (yi : Y × ι) : Matrix Y ι ℂ := single yi.1 yi.2 (1 : ℂ) * L yi.1
  have hK : ∑ yi : Y × ι, (K yi)ᴴ * K yi = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [K, sum_conjTranspose_single_mul_self, hL]
    exact M.sum_effect
  have hchannel (x : X) :
      ∑ yi : Y × ι, K yi * ρ x * (K yi)ᴴ =
        diagonal fun y => ((M.densityProb (ρ x) y : ℝ) : ℂ) := by
    rw [Fintype.sum_prod_type]
    simp_rw [K, sum_single_mul_conj_eq_single_trace]
    rw [Matrix.sum_single_eq_diagonal]
    congr 1
    funext y
    rw [trace_mul_comm (L y * ρ x) (L y)ᴴ, ← Matrix.mul_assoc, hL y]
    exact (Cslib.ForMathlib.Matrix.IsHermitian.ofReal_re_trace_mul
      (M.posSemidef y).isHermitian (hρ x).posSemidef.isHermitian).symm
  let q (x : X) : PMF Y := M.measureDensity (ρ x) (hρ x)
  let joint : PMF (X × Y) := p.bind fun x => (q x).map (x, ·)
  have hsnd : joint.map Prod.snd = p.bind q := by
    simp only [joint, PMF.map_bind, PMF.map_comp, Function.comp_def]
    exact congrArg p.bind (funext fun x => PMF.map_id (q x))
  have hq_toReal (x : X) (y : Y) : (q x y).toReal = M.densityProb (ρ x) y := by
    rw [show q x y = M.measureDensity (ρ x) (hρ x) y from rfl, POVM.measureDensity_apply,
      ENNReal.toReal_ofReal (M.densityProb_nonneg (hρ x).posSemidef y)]
  have havg_diag :
      (∑ x, (p x).toReal • diagonal fun y : Y => ((M.densityProb (ρ x) y : ℝ) : ℂ)) =
        diagonal fun y : Y => (((p.bind q) y).toReal : ℂ) := by
    ext y₁ y₂
    by_cases hy : y₁ = y₂
    · subst hy
      rw [Matrix.sum_apply, diagonal_apply_eq, bind_apply_toReal]
      push_cast
      exact sum_congr rfl fun x _ => by simp [Complex.real_smul, hq_toReal]
    · simp [hy]
  have hmut : mutualInfo joint =
      entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
    simpa only [show joint.map (fun ab : X × Y => (ab.1, ab.2)) = joint from PMF.map_id joint]
      using mutualInfo_map joint Prod.fst Prod.snd
  have hHolevo_out :
      holevoInformation p (fun x => ∑ yi : Y × ι, K yi * ρ x * (K yi)ᴴ) = mutualInfo joint := by
    simp_rw [hchannel]
    have hcond : (∑ x, (p x).toReal *
        vonNeumannEntropy (diagonal fun y : Y => ((M.densityProb (ρ x) y : ℝ) : ℂ))) =
          ∑ x, (p x).toReal * entropy (q x) :=
      sum_congr rfl fun x _ => by
        simp only [vonNeumannEntropy_diagonal, entropy_eq_sum, hq_toReal]
    rw [holevoInformation, havg_diag, vonNeumannEntropy_diagonal, ← entropy_eq_sum,
      hcond, hmut, map_fst_bind_pair, hsnd, entropy_bind_pair]
    ring
  rw [← hHolevo_out]
  exact holevoInformation_kraus_le Finset.univ K hK p hρ

/-- **Unassisted quantum communication bound** ([Watrous][Watrous2018], Corollary 5.50;
[de Wolf][deWolf2019], Chapter 15, Theorem 3, part 1): without prior entanglement, sending a state
on `ℂ^ι` conveys at most `log₂ |ι|` bits of mutual information for any POVM readout. -/
theorem mutualInfo_measureDensity_le_logb_card [Finite X] [Fintype Y]
    (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) (M : POVM Y ι) :
    mutualInfo (p.bind fun x => (M.measureDensity (ρ x) (hρ x)).map (x, ·)) ≤
      Real.logb 2 (Fintype.card ι) := by
  let := Fintype.ofFinite X
  exact (mutualInfo_measureDensity_le_holevoInformation p hρ M).trans
    (holevoInformation_le_logb_card p hρ)

/-- **Unassisted `n`-qubit transmission bound** ([de Wolf][deWolf2019], Chapter 15, Theorem 3,
part 1): sending `n = |α|` qubits without prior entanglement conveys at most `n` classical bits of
mutual information under any POVM measurement. -/
theorem mutualInfo_measureDensity_qubits_le {α : Type*} [Fintype α] [DecidableEq α]
    [Finite X] [Fintype Y] (p : PMF X)
    {ρ : X → Matrix (α → Bool) (α → Bool) ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x))
    (M : POVM Y (α → Bool)) :
    mutualInfo (p.bind fun x => (M.measureDensity (ρ x) (hρ x)).map (x, ·)) ≤ Fintype.card α := by
  refine (mutualInfo_measureDensity_le_logb_card p hρ M).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb, div_self (Real.log_pos (by norm_num)).ne', mul_one]

/-! ### Entanglement-assisted quantum communication and superdense-coding optimality -/

omit [DecidableEq ι] in
/-- Applying a trace-preserving Kraus operation to the first factor of a joint density matrix
produces a joint density matrix. -/
theorem isDensityMatrix_kraus_onFirst {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Fintype κ] [DecidableEq κ] {β : Type*} (s : Finset β) (K : β → Matrix ι ι₀ ℂ)
    (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1) {σ : Matrix (ι₀ × κ) (ι₀ × κ) ℂ}
    (hσ : IsDensityMatrix σ) :
    IsDensityMatrix
      (∑ j ∈ s, (K j ⊗ₖ (1 : Matrix κ κ ℂ)) * σ * (K j ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) := by
  constructor
  · exact posSemidef_sum _ fun j _ =>
      hσ.posSemidef.mul_mul_conjTranspose_same (K j ⊗ₖ (1 : Matrix κ κ ℂ))
  · rw [← trace_partialTraceLeft, partialTraceLeft_kraus s K hK σ, trace_partialTraceLeft,
      hσ.trace_eq_one]

/-- **Entanglement-assisted Holevo bound** ([de Wolf][deWolf2019], Chapter 15, Theorem 3, part 2):
if Alice and Bob share any bipartite state `σ` on `ℂ^{ι₀ × κ}` and Alice encodes `x` by applying a
trace-preserving Kraus channel `K x` from `ℂ^{ι₀}` to `ℂ^ι` on her share, the resulting joint
ensemble on `ℂ^{ι × κ}` has Holevo information at most `2 log₂ |ι|`, independent of `ι₀` and `κ`. -/
theorem holevoInformation_kraus_onFirst_le {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Fintype κ] [DecidableEq κ] [Fintype X] {β : Type*} (s : Finset β)
    (K : X → β → Matrix ι ι₀ ℂ) (hK : ∀ x, ∑ j ∈ s, (K x j)ᴴ * K x j = 1)
    (p : PMF X) {σ : Matrix (ι₀ × κ) (ι₀ × κ) ℂ} (hσ : IsDensityMatrix σ) :
    holevoInformation p
      (fun x => ∑ j ∈ s, (K x j ⊗ₖ (1 : Matrix κ κ ℂ)) * σ * (K x j ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) ≤
      2 * Real.logb 2 (Fintype.card ι) := by
  classical
  let τ (x : X) : Matrix (ι × κ) (ι × κ) ℂ :=
    ∑ j ∈ s, (K x j ⊗ₖ (1 : Matrix κ κ ℂ)) * σ * (K x j ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ
  have hτ (x : X) : IsDensityMatrix (τ x) := isDensityMatrix_kraus_onFirst s (K x) (hK x) hσ
  have hτ_B (x : X) : partialTraceLeft (τ x) = partialTraceLeft σ :=
    partialTraceLeft_kraus s (K x) (hK x) σ
  let bar_τ := ∑ x, (p x).toReal • τ x
  have hbar : IsDensityMatrix bar_τ := by
    rw [show bar_τ = partialTraceRight (classicalQuantumState p τ) from
      (partialTraceRight_classicalQuantumState p τ).symm]
    exact (isDensityMatrix_classicalQuantumState p hτ).partialTraceRight
  have hbar_B : partialTraceLeft bar_τ = partialTraceLeft σ := by
    ext k₁ k₂
    simp only [bar_τ, partialTraceLeft_apply, Matrix.sum_apply, Matrix.smul_apply,
      Complex.real_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← partialTraceLeft_apply, hτ_B, ← Finset.sum_mul]
    have hsum : (∑ x : X, ((p x).toReal : ℂ)) = 1 := by exact_mod_cast sum_toReal p
    rw [hsum, one_mul]
  have hupper : vonNeumannEntropy bar_τ ≤
      Real.logb 2 (Fintype.card ι) + vonNeumannEntropy (partialTraceLeft σ) := by
    have hsub := vonNeumannEntropy_subadditivity hbar
    rw [hbar_B] at hsub
    linarith [vonNeumannEntropy_le_logb_card hbar.partialTraceRight]
  have hlower_each (x : X) :
      vonNeumannEntropy (partialTraceLeft σ) - Real.logb 2 (Fintype.card ι) ≤
        vonNeumannEntropy (τ x) := by
    have hal := vonNeumannEntropy_arakiLieb (hτ x)
    rw [hτ_B x] at hal
    linarith [vonNeumannEntropy_le_logb_card (hτ x).partialTraceRight]
  have hlower_avg :
      vonNeumannEntropy (partialTraceLeft σ) - Real.logb 2 (Fintype.card ι) ≤
        ∑ x, (p x).toReal * vonNeumannEntropy (τ x) := by
    calc
      vonNeumannEntropy (partialTraceLeft σ) - Real.logb 2 (Fintype.card ι)
          = (∑ x : X, (p x).toReal) *
              (vonNeumannEntropy (partialTraceLeft σ) - Real.logb 2 (Fintype.card ι)) := by
            rw [sum_toReal p, one_mul]
      _ = ∑ x : X, (p x).toReal *
            (vonNeumannEntropy (partialTraceLeft σ) - Real.logb 2 (Fintype.card ι)) := by
            rw [Finset.sum_mul]
      _ ≤ ∑ x : X, (p x).toReal * vonNeumannEntropy (τ x) :=
            Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (hlower_each x) ENNReal.toReal_nonneg
  change vonNeumannEntropy bar_τ - ∑ x, (p x).toReal * vonNeumannEntropy (τ x) ≤ _
  linarith

/-- **Entanglement-assisted classical communication cap** ([de Wolf][deWolf2019], Chapter 15,
Theorem 3, part 2): even with an arbitrary shared bipartite state `σ` on `ℂ^{ι₀ × κ}` and arbitrary
local Kraus encoding `K x` into a register `ℂ^ι` sent to Bob, any joint POVM `M` on `ℂ^{ι × κ}`
extracts at most `2 log₂ |ι|` bits of classical mutual information. -/
theorem mutualInfo_entanglementAssisted_le {ι₀ : Type*} [Fintype ι₀] [DecidableEq ι₀]
    [Fintype κ] [DecidableEq κ] [Finite X] [Fintype Y] {β : Type*} (s : Finset β)
    (K : X → β → Matrix ι ι₀ ℂ) (hK : ∀ x, ∑ j ∈ s, (K x j)ᴴ * K x j = 1)
    (p : PMF X) {σ : Matrix (ι₀ × κ) (ι₀ × κ) ℂ} (hσ : IsDensityMatrix σ)
    (M : POVM Y (ι × κ)) :
    mutualInfo (p.bind fun x =>
      (M.measureDensity
        (∑ j ∈ s, (K x j ⊗ₖ (1 : Matrix κ κ ℂ)) * σ * (K x j ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ)
        (isDensityMatrix_kraus_onFirst s (K x) (hK x) hσ)).map (x, ·)) ≤
      2 * Real.logb 2 (Fintype.card ι) := by
  let := Fintype.ofFinite X
  exact (mutualInfo_measureDensity_le_holevoInformation p
    (fun x => isDensityMatrix_kraus_onFirst s (K x) (hK x) hσ) M).trans
    (holevoInformation_kraus_onFirst_le s K hK p hσ)

/-- **Optimality of superdense coding for `n` qubits** ([de Wolf][deWolf2019], Chapter 15,
Theorem 3, part 2): sending `n = |α|` qubits with arbitrary prior entanglement and local Kraus
encoding conveys at most `2n` classical bits of mutual information. -/
theorem mutualInfo_entanglementAssisted_qubits_le {α ι₀ : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι₀] [DecidableEq ι₀] [Fintype κ] [DecidableEq κ] [Finite X] [Fintype Y]
    {β : Type*} (s : Finset β) (K : X → β → Matrix (α → Bool) ι₀ ℂ)
    (hK : ∀ x, ∑ j ∈ s, (K x j)ᴴ * K x j = 1) (p : PMF X)
    {σ : Matrix (ι₀ × κ) (ι₀ × κ) ℂ} (hσ : IsDensityMatrix σ)
    (M : POVM Y ((α → Bool) × κ)) :
    mutualInfo (p.bind fun x =>
      (M.measureDensity
        (∑ j ∈ s, (K x j ⊗ₖ (1 : Matrix κ κ ℂ)) * σ * (K x j ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ)
        (isDensityMatrix_kraus_onFirst s (K x) (hK x) hσ)).map (x, ·)) ≤
      2 * (Fintype.card α : ℝ) := by
  refine (mutualInfo_entanglementAssisted_le s K hK p hσ M).trans_eq ?_
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb, div_self (Real.log_pos (by norm_num)).ne', mul_one]

/-- **Local-unitary entanglement-assisted communication cap**: when Alice encodes `x` by applying a
local unitary `U x` to her `ℂ^ι` share of `σ` and sends that share to Bob, Bob's joint POVM on
`ℂ^{ι × κ}` yields at most `2 log₂ |ι|` bits of mutual information (`2` bits for a single qubit
`ι = Bool`, matching `Cslib.Quantum.superdense_coding`). -/
theorem mutualInfo_unitary_onFirst_le [Fintype κ] [DecidableEq κ] [Finite X] [Fintype Y]
    (U : X → unitaryGroup ι ℂ) (p : PMF X) {σ : Matrix (ι × κ) (ι × κ) ℂ}
    (hσ : IsDensityMatrix σ) (M : POVM Y (ι × κ)) :
    mutualInfo (p.bind fun x =>
      (M.measureDensity
        (((U x : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) * σ *
          ((U x : Matrix ι ι ℂ) ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ)
        (hσ.conj_unitary (kronecker_mem_unitary (U x).property (one_mem _)))).map (x, ·)) ≤
      2 * Real.logb 2 (Fintype.card ι) := by
  have hK (x : X) :
      ∑ _j ∈ ({()} : Finset Unit), ((U x : Matrix ι ι ℂ))ᴴ * (U x : Matrix ι ι ℂ) = 1 := by
    rw [Finset.sum_singleton]
    exact (mem_unitaryGroup_iff').mp (U x).property
  have h := mutualInfo_entanglementAssisted_le ({()} : Finset Unit)
    (fun x _ => (U x : Matrix ι ι ℂ)) hK p hσ M
  simpa only [Finset.sum_singleton] using h

end HolevoBound

end Cslib.Quantum
