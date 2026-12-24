/-
Copyright (c) 2026 Karn Seth, Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Register
public import CslibFrontier.Computability.Circuit.Quantum.Basic
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition
import CslibFrontier.Tactic.SumRing

/-!
# Finite-Dimensional Quantum Interactive Proof Verifiers and Prover Models

This module defines single-instance, finite-dimensional `m`-message quantum interactive proof
(`QIP`) verifiers, both purified unitary provers and general completely-positive trace-preserving
(`CPTP`) channel provers, and their optimal acceptance probabilities ([KitaevWatrous2000],
[Watrous2008]).

## Relationship to uniform circuit-family `QIP` and Kraus-channel APIs

* **Finite-dimensional value model vs. uniform complexity classes:**
  `CslibFrontier.Computability.Complexity.Classes.QIP` defines the uniform complexity classes
  `Cslib.Complexity.PromiseQIP` and `Cslib.Complexity.QIP` over polynomial-time generated qubit
  circuit families `Cslib.Quantum.UniformInteractiveVerifier`
  (`CslibFrontier.Computability.Circuit.Quantum.Interactive`, with `QMA ⊆ QIP` in
  `CslibFrontier.Computability.Complexity.Classes.QIP.QMA`). By contrast, this module and its
  companions (`QIP.Purification`, `QIP.Parallelization`, `QIP.Amplification`) model a **single
  fixed instance** over arbitrary finite-dimensional Hilbert spaces `VReg`, `MReg`, `PReg` and
  arbitrary unitary / CPTP operations without a fixed universal gate set or polynomial-time
  uniformity constraint. Fixing an input `x` of a `UniformInteractiveVerifier` induces a
  finite-dimensional verifier on `VReg = BitString (V.privateWidth x.length)`,
  `MReg = BitString (V.messageWidth x.length)`; the Kitaev–Watrous purification, `m`-to-`3`
  parallelization, and SDP parallel-repetition theorems operate directly on these single-instance
  optimal acceptance values.
* **Bundled `CPTPChannel` vs. unbundled Kraus families:**
  `CslibFrontier.Foundations.Quantum.DensityMatrix` (`partialTraceLeft_kraus`),
  `CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing`
  (`traceDistance_kraus_le`), and `CslibFrontier.Foundations.Quantum.ErrorCorrection.KnillLaflamme`
  (`ErrorCorrection.krausApply`, `ErrorCorrection.IsCPTP`) work with unbundled Kraus families
  indexed by an arbitrary ambient type. `CPTPChannel` here packages a finite `Fin krausCount`-
  indexed Kraus family as a first-class data structure in a fixed universe so that `ChannelProver`
  can quantify over arbitrary prover channels at each round without universe polymorphism issues
  and `stinespring_dilation` (`QIP.Purification`) can use `Fin Φ.krausCount` directly as the finite
  ancilla register.

An `m`-message verifier (`Cslib.Quantum.QIPVerifier`) operates on a finite verifier private
register `VReg` and message register `MReg` via `m / 2 + 1` unitary transformations
`step : Fin (m / 2 + 1) → unitaryGroup (VReg × MReg) ℂ`:
* when `m` is even (`m = 2 r`, verifier sends the first message), the joint register starts in
  `|v0, m0, p0⟩`, followed by `V_0, P_1, V_1, …, P_r, V_r`;
* when `m` is odd (`m = 2 r + 1`, prover sends the first message), the prover prepares an initial
  state on `MReg × PReg` tensored with `|v0⟩` on `VReg`, followed by `V_0, P_1, V_1, …, P_r, V_r`.
In both cases the verifier accepts when measuring `VReg` yields an outcome in `acc : Finset VReg`.

## Main definitions

* `Cslib.Quantum.CPTPChannel`: finite `Fin`-indexed Kraus representation of a CPTP channel.
* `Cslib.Quantum.QIPVerifier`: an `m`-message finite-dimensional quantum interactive verifier.
* `Cslib.Quantum.QIPVerifier.reindex`: reindex a verifier's private and message registers along
  bijections.
* `Cslib.Quantum.UnitaryProver`: a purified unitary prover strategy.
* `Cslib.Quantum.ChannelProver`: a general CPTP-channel prover strategy.
* `Cslib.Quantum.qipUnitaryValue`, `Cslib.Quantum.qipUnitaryValueBounded`,
  `Cslib.Quantum.qipChannelValue`: supremum acceptance probabilities over unitary,
  bounded-ancilla unitary, and general CPTP provers.

## Main results

* `Cslib.Quantum.pureState_reindexVec`: reindexing a pure state vector equals submatrix
  reindexing by `e.symm`.
* `Cslib.Quantum.exists_unitary_of_inner_eq`: any Gram-preserving correspondence between two
  finite families of vectors extends to a unitary matrix.
* `Cslib.Quantum.trace_mul_pureState_ket_kronecker`: trace compression against
  `pureState (ket a₀) ⊗ₖ σ`.
* `Cslib.Quantum.ChannelProver.acceptProb_toChannelProver`: unitary provers embed faithfully into
  CPTP channel provers with identical acceptance probability.
* `Cslib.Quantum.qipUnitaryValue_le_qipChannelValue`: unitary value is bounded by channel value.
* `Cslib.Quantum.qipUnitaryValue_reindex`: reindexing a verifier's private and message registers
  preserves `qipUnitaryValue`.

## References

* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
* [J. Watrous, *The Theory of Quantum Information*][Watrous2018]
-/

public section

namespace Cslib.Quantum

open Finset Matrix
open scoped Kronecker InnerProductSpace ComplexOrder

section LinearAlgebraHelpers

variable {ι κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]

private theorem kronUnitary_star (U : unitaryGroup ι ℂ) (V : unitaryGroup κ ℂ) :
    star (kronUnitary U V) = kronUnitary (star U) (star V) := by
  apply Subtype.ext
  change ((U : Matrix ι ι ℂ) ⊗ₖ (V : Matrix κ κ ℂ))ᴴ = _
  simp only [conjTranspose_kronecker, kronUnitary_coe]
  rfl

private theorem reindexUnitary_mul (e : ι ≃ κ) (U V : unitaryGroup ι ℂ) :
    reindexUnitary e (U * V) = reindexUnitary e U * reindexUnitary e V := by
  apply Subtype.ext
  simp only [reindexUnitary_coe, Submonoid.coe_mul, submatrix_mul_equiv]

private theorem reindexUnitary_one (e : ι ≃ κ) :
    reindexUnitary e (1 : unitaryGroup ι ℂ) = 1 := by
  apply Subtype.ext
  simp only [reindexUnitary_coe, OneMemClass.coe_one, submatrix_one_equiv]

private theorem reindexUnitary_star (e : ι ≃ κ) (U : unitaryGroup ι ℂ) :
    star (reindexUnitary e U) = reindexUnitary e (star U) := by
  apply Subtype.ext
  ext i j
  rfl

/-- Lift a unitary on `V × M` to `(V × M) × P` acting trivially on `P`. -/
@[expose] noncomputable def unitaryLeft (U : unitaryGroup (ι × κ) ℂ) :
    unitaryGroup ((ι × κ) × τ) ℂ :=
  kronUnitary U 1

/-- Lift a unitary on `M × P` to `(V × M) × P` acting trivially on `V`. -/
@[expose] noncomputable def unitaryRight (U : unitaryGroup (κ × τ) ℂ) :
    unitaryGroup ((ι × κ) × τ) ℂ :=
  reindexUnitary (Equiv.prodAssoc ι κ τ).symm (kronUnitary (1 : unitaryGroup ι ℂ) U)

theorem unitaryLeft_mul (U V : unitaryGroup (ι × κ) ℂ) :
    unitaryLeft (τ := τ) (U * V) = unitaryLeft U * unitaryLeft V := by
  simp only [unitaryLeft, ← kronUnitary_mul, mul_one]

theorem unitaryLeft_one : unitaryLeft (τ := τ) (1 : unitaryGroup (ι × κ) ℂ) = 1 :=
  kronUnitary_one

theorem unitaryLeft_star (U : unitaryGroup (ι × κ) ℂ) :
    star (unitaryLeft (τ := τ) U) = unitaryLeft (star U) := by
  simp only [unitaryLeft, kronUnitary_star, star_one]

theorem unitaryRight_mul (U V : unitaryGroup (κ × τ) ℂ) :
    unitaryRight (ι := ι) (U * V) = unitaryRight U * unitaryRight V := by
  simp only [unitaryRight, ← reindexUnitary_mul, ← kronUnitary_mul, mul_one]

theorem unitaryRight_one : unitaryRight (ι := ι) (1 : unitaryGroup (κ × τ) ℂ) = 1 := by
  simp only [unitaryRight, kronUnitary_one, reindexUnitary_one]

theorem unitaryRight_star (U : unitaryGroup (κ × τ) ℂ) :
    star (unitaryRight (ι := ι) U) = unitaryRight (star U) := by
  simp only [unitaryRight, reindexUnitary_star, kronUnitary_star, star_one]

theorem unitaryEquiv_reindexUnitary (e : ι ≃ κ) (U : unitaryGroup ι ℂ)
    (ψ : EuclideanSpace ℂ κ) :
    unitaryEquiv (reindexUnitary e U) ψ =
      reindexVec e (unitaryEquiv U ((reindexVec e).symm ψ)) := by
  ext k
  simp only [unitaryEquiv_apply, reindexUnitary_coe, reindexVec_apply, Matrix.mulVec, dotProduct,
    Matrix.submatrix_apply]
  change ∑ j : κ, (U : Matrix ι ι ℂ) (e.symm k) (e.symm j) * ψ.ofLp j =
    ∑ i : ι, (U : Matrix ι ι ℂ) (e.symm k) i * ψ.ofLp (e i)
  exact (e.sum_comp fun j => (U : Matrix ι ι ℂ) (e.symm k) (e.symm j) * ψ.ofLp j).symm.trans
    (sum_congr rfl fun i _ => by simp)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
private theorem pureState_prodState (u : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ) :
    pureState (prodState u v) = pureState u ⊗ₖ pureState v := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  simp only [pureState_apply, prodState_apply, kroneckerMap_apply, star_mul']
  ring

theorem unitaryEquiv_kronUnitary_prodState (U : unitaryGroup ι ℂ) (V : unitaryGroup κ ℂ)
    (u : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ) :
    unitaryEquiv (kronUnitary U V) (prodState u v) =
      prodState (unitaryEquiv U u) (unitaryEquiv V v) := by
  ext ⟨i, k⟩
  sum_ring [unitaryEquiv_apply, kronUnitary_coe, prodState_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, kroneckerMap_apply]

theorem unitaryEquiv_pureState (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    pureState (unitaryEquiv U ψ) =
      (U : Matrix ι ι ℂ) * pureState ψ * (U : Matrix ι ι ℂ)ᴴ := by
  ext i j
  sum_ring [pureState_apply, unitaryEquiv_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct,
    conjTranspose_apply, star_sum, star_mul']

omit [DecidableEq ι] [DecidableEq κ] in
/-- Reindexing a vector commutes with `pureState` via submatrix indexing by `e.symm`. -/
theorem pureState_reindexVec (e : ι ≃ κ) (ψ : EuclideanSpace ℂ ι) :
    pureState (reindexVec e ψ) = (pureState ψ).submatrix e.symm e.symm := by
  ext k k'
  simp only [pureState_apply, reindexVec_apply, submatrix_apply]

theorem unitaryEquiv_star_eq_symm (U : unitaryGroup ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    unitaryEquiv (star U) ψ = (unitaryEquiv U).symm ψ := by
  apply (unitaryEquiv U).injective
  have hmul : U * star U = 1 := Subtype.ext (mem_unitaryGroup_iff.mp U.property)
  rw [LinearIsometryEquiv.apply_symm_apply, ← unitaryEquiv_mul, hmul, unitaryEquiv_one]

/-- Acceptance probability of a pure joint state `ψ` on `(V × M) × P` when measuring `V` against
`acc`. -/
@[expose] noncomputable def acceptProbVec (acc : Finset ι)
    (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) : ℝ :=
  measureProb ψ (univ.filter fun ⟨⟨v, _⟩, _⟩ => v ∈ acc)

/-- Acceptance probability of a joint density matrix `ρ` on `(V × M) × P` when measuring `V`
against `acc`. -/
@[expose] noncomputable def acceptProbDensity (acc : Finset ι)
    (ρ : Matrix ((ι × κ) × τ) ((ι × κ) × τ) ℂ) : ℝ :=
  (((projSubset acc ⊗ₖ (1 : Matrix κ κ ℂ)) ⊗ₖ (1 : Matrix τ τ ℂ)) * ρ).trace.re

omit [DecidableEq κ] [DecidableEq τ] in
private theorem acceptProbVec_nonneg (acc : Finset ι) (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) :
    0 ≤ acceptProbVec acc ψ :=
  measureProb_nonneg _ _

omit [DecidableEq κ] [DecidableEq τ] in
private theorem acceptProbVec_le_norm_sq (acc : Finset ι) (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) :
    acceptProbVec acc ψ ≤ ‖ψ‖ ^ 2 := by
  unfold acceptProbVec
  simpa only [measureProb_univ] using measureProb_le_measureProb_univ ψ _

omit [DecidableEq κ] [DecidableEq τ] in
theorem acceptProbVec_le_one (acc : Finset ι) {ψ : EuclideanSpace ℂ ((ι × κ) × τ)}
    (hψ : ‖ψ‖ = 1) : acceptProbVec acc ψ ≤ 1 := by
  have := acceptProbVec_le_norm_sq acc ψ
  rw [hψ, one_pow] at this
  exact this

theorem acceptProbDensity_pureState (acc : Finset ι)
    (ψ : EuclideanSpace ℂ ((ι × κ) × τ)) :
    acceptProbDensity acc (pureState ψ) = acceptProbVec acc ψ := by
  unfold acceptProbDensity acceptProbVec measureProb
  rw [Matrix.trace, Complex.re_sum, Finset.sum_filter]
  refine sum_congr rfl fun x _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply, projSubset, diagonal_apply,
    Matrix.one_apply, pureState_apply]
  have hsingle :
      (∑ y : (ι × κ) × τ,
        (if x.fst.fst = y.fst.fst then if x.fst.fst ∈ acc then (1 : ℂ) else 0 else 0) *
          (if x.fst.snd = y.fst.snd then 1 else 0) *
          (if x.snd = y.snd then 1 else 0) *
          (ψ.ofLp y * star (ψ.ofLp x))) =
      (if x.fst.fst ∈ acc then (1 : ℂ) else 0) * (ψ.ofLp x * star (ψ.ofLp x)) := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      have hne : x.fst.fst ≠ y.fst.fst ∨ x.fst.snd ≠ y.fst.snd ∨ x.snd ≠ y.snd := by
        by_contra hall
        push Not at hall
        apply hy
        exact Prod.ext (Prod.ext hall.1.symm hall.2.1.symm) hall.2.2.symm
      rcases hne with h | h | h <;> simp [h]
    · intro hx; exact absurd (mem_univ x) hx
  rw [hsingle]
  split_ifs with hx
  · rw [one_mul, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  · simp

theorem acceptProbDensity_eq_partialTrace (acc : Finset ι)
    (ρ : Matrix ((ι × κ) × τ) ((ι × κ) × τ) ℂ) :
    acceptProbDensity acc ρ =
      (projSubset acc * partialTraceRight (partialTraceRight ρ)).trace.re := by
  unfold acceptProbDensity
  rw [trace_kronecker_one_mul, trace_kronecker_one_mul]

/-- Any two finite families of vectors in `ℂ^κ` with identical Gram matrices are mapped to one
another by a unitary matrix in `unitaryGroup κ ℂ`. -/
theorem exists_unitary_of_inner_eq {α : Type*} [Finite α]
    (u w : α → EuclideanSpace ℂ κ)
    (hinner : ∀ i j, ⟪u i, u j⟫_ℂ = ⟪w i, w j⟫_ℂ) :
    ∃ U : unitaryGroup κ ℂ, ∀ i, unitaryEquiv U (u i) = w i := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let A : Matrix κ α ℂ := Matrix.of fun q i => (u i).ofLp q
  let B : Matrix κ α ℂ := Matrix.of fun q i => (w i).ofLp q
  have hgram : Aᴴ * A = Bᴴ * B := by
    ext i j
    have h := hinner i j
    simp only [PiLp.inner_apply, RCLike.inner_apply] at h
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [conjTranspose_apply, Matrix.of_apply, A, B, Complex.star_def]
    simpa only [mul_comm] using h
  obtain ⟨U, hU, hUA⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq A B hgram
  refine ⟨⟨U, hU⟩, fun i => ?_⟩
  ext q
  have hq := congrFun (congrFun hUA q) i
  rw [Matrix.mul_apply] at hq
  simpa only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, A, B] using hq

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] in
/-- The trace of `M * (pureState (ket a₀) ⊗ₖ σ)` equals the trace of the `(a₀, a₀)` block of
`M` multiplied by `σ`. -/
theorem trace_mul_pureState_ket_kronecker {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (M : Matrix (α × β) (α × β) ℂ) (a₀ : α) (σ : Matrix β β ℂ) :
    (M * (pureState (ket a₀) ⊗ₖ σ)).trace =
      (M.submatrix (Prod.mk a₀) (Prod.mk a₀) * σ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, pureState_apply, ket_apply, Matrix.submatrix_apply,
    mul_ite, mul_zero, ite_mul, zero_mul, one_mul, star_ite, star_one, star_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end LinearAlgebraHelpers

section CPTPChannels

variable {ι₁ ι₂ ι₃ κ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι₃] [DecidableEq ι₃] [Fintype κ] [DecidableEq κ]

/-- A finite-dimensional **completely-positive trace-preserving (CPTP) channel** in Kraus
representation: a finite `Fin`-indexed family of Kraus operators `K_j : Matrix ι₂ ι₁ ℂ` satisfying
`∑_j K_jᴴ K_j = 1`. Bundled as data (complementing the unbundled Kraus lemmas in
`CslibFrontier.Foundations.Quantum.DensityMatrix` and
`CslibFrontier.Foundations.Quantum.ErrorCorrection.KnillLaflamme`) so that
`ChannelProver` can quantify over arbitrary channels at fixed universe level and
`stinespring_dilation` can take `Fin krausCount` as the finite ancilla register. -/
structure CPTPChannel (ι₁ ι₂ : Type*) [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] where
  /-- Number of Kraus operators. -/
  krausCount : ℕ
  /-- The Kraus operators `K_j : ι₂ × ι₁`. -/
  kraus : Fin krausCount → Matrix ι₂ ι₁ ℂ
  /-- Trace-preservation condition `∑_j K_jᴴ K_j = 1`. -/
  isTracePreserving : ∑ j, (kraus j)ᴴ * kraus j = 1

namespace CPTPChannel

/-- Action of a CPTP channel on a matrix: `Φ(ρ) = ∑_j K_j ρ K_jᴴ`. -/
@[expose] def apply (Φ : CPTPChannel ι₁ ι₂) (ρ : Matrix ι₁ ι₁ ℂ) : Matrix ι₂ ι₂ ℂ :=
  ∑ j, Φ.kraus j * ρ * (Φ.kraus j)ᴴ

private theorem trace_apply (Φ : CPTPChannel ι₁ ι₂) (ρ : Matrix ι₁ ι₁ ℂ) :
    (Φ.apply ρ).trace = ρ.trace := by
  simp only [apply, Matrix.trace_sum]
  calc ∑ j, (Φ.kraus j * ρ * (Φ.kraus j)ᴴ).trace
      = ∑ j, (((Φ.kraus j)ᴴ * Φ.kraus j) * ρ).trace := by
        refine sum_congr rfl fun j _ => ?_
        rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = ((∑ j, (Φ.kraus j)ᴴ * Φ.kraus j) * ρ).trace := by
        rw [Finset.sum_mul, Matrix.trace_sum]
    _ = ρ.trace := by
        rw [Φ.isTracePreserving, Matrix.one_mul]

private theorem posSemidef_apply (Φ : CPTPChannel ι₁ ι₂) {ρ : Matrix ι₁ ι₁ ℂ} (hρ : ρ.PosSemidef) :
    (Φ.apply ρ).PosSemidef :=
  posSemidef_sum _ fun j _ => hρ.mul_mul_conjTranspose_same (Φ.kraus j)

private theorem isDensityMatrix_apply (Φ : CPTPChannel ι₁ ι₂) {ρ : Matrix ι₁ ι₁ ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (Φ.apply ρ) :=
  ⟨Φ.posSemidef_apply hρ.posSemidef, by rw [Φ.trace_apply, hρ.trace_eq_one]⟩

/-- A unitary matrix as a single-Kraus CPTP channel. -/
@[expose] def ofUnitary (U : unitaryGroup ι₁ ℂ) : CPTPChannel ι₁ ι₁ where
  krausCount := 1
  kraus _ := (U : Matrix ι₁ ι₁ ℂ)
  isTracePreserving := by
    simp only [Fin.sum_univ_one]
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U.property

/-- Tensor a CPTP channel on the right with the identity on `κ`: `I_κ ⊗ Φ`. -/
@[expose] def tensorIdLeft (κ : Type*) [Fintype κ] [DecidableEq κ] (Φ : CPTPChannel ι₁ ι₂) :
    CPTPChannel (κ × ι₁) (κ × ι₂) where
  krausCount := Φ.krausCount
  kraus j := (1 : Matrix κ κ ℂ) ⊗ₖ Φ.kraus j
  isTracePreserving := by
    have hmul (j : Fin Φ.krausCount) :
        ((1 : Matrix κ κ ℂ) ⊗ₖ Φ.kraus j)ᴴ * ((1 : Matrix κ κ ℂ) ⊗ₖ Φ.kraus j) =
          (1 : Matrix κ κ ℂ) ⊗ₖ ((Φ.kraus j)ᴴ * Φ.kraus j) := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    simp_rw [hmul]
    ext ⟨k₁, i₁⟩ ⟨k₂, i₂⟩
    simp only [Matrix.sum_apply, kroneckerMap_apply, ← Finset.mul_sum]
    have htp := congrFun (congrFun Φ.isTracePreserving i₁) i₂
    simp only [Matrix.sum_apply] at htp
    rw [htp]
    simp only [Matrix.one_apply, Prod.mk.injEq]
    by_cases hk : k₁ = k₂ <;> by_cases hi : i₁ = i₂ <;> simp [hk, hi]

/-- Reindex a CPTP channel along equivalences on input and output spaces. -/
@[expose] def reindex (e₁ : ι₁ ≃ ι₃) (e₂ : ι₂ ≃ κ) (Φ : CPTPChannel ι₁ ι₂) :
    CPTPChannel ι₃ κ where
  krausCount := Φ.krausCount
  kraus j := (Φ.kraus j).submatrix e₂.symm e₁.symm
  isTracePreserving := by
    ext a b
    have htp := congrFun (congrFun Φ.isTracePreserving (e₁.symm a)) (e₁.symm b)
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, submatrix_apply,
      Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq] at htp ⊢
    rw [← htp]
    refine sum_congr rfl fun j _ => ?_
    exact e₂.symm.sum_comp fun y =>
      star (Φ.kraus j y (e₁.symm a)) * Φ.kraus j y (e₁.symm b)

/-- Lift a prover channel on `M × P` to act on `(V × M) × P` trivially on `V`. -/
@[expose] def liftRight (VReg MReg PReg : Type*) [Fintype VReg] [DecidableEq VReg]
    [Fintype MReg] [DecidableEq MReg] [Fintype PReg] [DecidableEq PReg]
    (Φ : CPTPChannel (MReg × PReg) (MReg × PReg)) :
    CPTPChannel ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) :=
  (Φ.tensorIdLeft VReg).reindex (Equiv.prodAssoc VReg MReg PReg).symm
    (Equiv.prodAssoc VReg MReg PReg).symm

private theorem liftRight_ofUnitary {VReg MReg PReg : Type*} [Fintype VReg] [DecidableEq VReg]
    [Fintype MReg] [DecidableEq MReg] [Fintype PReg] [DecidableEq PReg]
    (U : unitaryGroup (MReg × PReg) ℂ)
    (ρ : Matrix ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) ℂ) :
    (liftRight VReg MReg PReg (ofUnitary U)).apply ρ =
      (unitaryRight (ι := VReg) U : Matrix _ _ ℂ) * ρ *
        (unitaryRight (ι := VReg) U : Matrix _ _ ℂ)ᴴ := by
  simp only [apply, liftRight, reindex, tensorIdLeft, ofUnitary]
  exact Fin.sum_univ_one _

end CPTPChannel

end CPTPChannels

section QIPDefinitions

/-- An **`m`-message finite-dimensional quantum interactive proof verifier** on verifier private
register `VReg` and message register `MReg` (single-instance non-uniform value model, in contrast
to the uniform polynomial-time qubit-circuit family `UniformInteractiveVerifier` used to define
`Cslib.Complexity.PromiseQIP` / `Cslib.Complexity.QIP` in
`CslibFrontier.Computability.Complexity.Classes.QIP`).

* For even `m = 2 r`, the verifier sends the first message: starting in `|v0, m0⟩`, the protocol
  alternates `V_0, P_1, V_1, …, P_r, V_r`.
* For odd `m = 2 r + 1`, the prover sends the first message: the prover prepares an initial state
  on `MReg × PReg` tensored with `|v0⟩` on `VReg`, then the protocol alternates
  `V_0, P_1, V_1, …, P_r, V_r`.
In both cases `step : Fin (m / 2 + 1) → unitaryGroup (VReg × MReg) ℂ` gives the verifier's
unitaries, and the verifier accepts iff measuring `VReg` yields an outcome in `acc`. -/
structure QIPVerifier (m : ℕ) (VReg MReg : Type*) [Fintype VReg] [DecidableEq VReg]
    [Fintype MReg] [DecidableEq MReg] where
  /-- Initial private basis state of the verifier. -/
  v0 : VReg
  /-- Initial message basis state (used when `m` is even). -/
  m0 : MReg
  /-- Accepting subset of verifier private basis states. -/
  acc : Finset VReg
  /-- Verifier's `m / 2 + 1` unitary transformations on `VReg × MReg`. -/
  step : Fin (m / 2 + 1) → unitaryGroup (VReg × MReg) ℂ

variable {m : ℕ} {VReg MReg PReg PReg' : Type*}
  [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
  [Fintype PReg] [DecidableEq PReg] [Fintype PReg'] [DecidableEq PReg']

/-- A purified **unitary prover** interacting with `V` using private register `PReg`. -/
structure UnitaryProver (V : QIPVerifier m VReg MReg) (PReg : Type*)
    [Fintype PReg] [DecidableEq PReg] where
  /-- Initial private basis state (used when `m` is even). -/
  p0 : PReg
  /-- Initial pure state on `MReg × PReg` (used when `m` is odd). -/
  initState : EuclideanSpace ℂ (MReg × PReg)
  /-- The initial state is normalized. -/
  norm_initState : ‖initState‖ = 1
  /-- Prover's `m / 2` intermediate unitary turns on `MReg × PReg`. -/
  turn : Fin (m / 2) → unitaryGroup (MReg × PReg) ℂ

/-- A general **CPTP-channel prover** interacting with `V` using private register `PReg`. -/
structure ChannelProver (V : QIPVerifier m VReg MReg) (PReg : Type*)
    [Fintype PReg] [DecidableEq PReg] where
  /-- Initial private basis state (used when `m` is even). -/
  p0 : PReg
  /-- Initial density matrix on `MReg × PReg` (used when `m` is odd). -/
  initDensity : Matrix (MReg × PReg) (MReg × PReg) ℂ
  /-- The initial state is a valid density matrix. -/
  isDensity_init : IsDensityMatrix initDensity
  /-- Prover's `m / 2` intermediate CPTP channels on `MReg × PReg`. -/
  turn : Fin (m / 2) → CPTPChannel (MReg × PReg) (MReg × PReg)

namespace UnitaryProver

variable {V : QIPVerifier m VReg MReg}

/-- Initial joint pure state on `(VReg × MReg) × PReg` prior to `V.step 0`. -/
@[expose] noncomputable def initVec (P : UnitaryProver V PReg) :
    EuclideanSpace ℂ ((VReg × MReg) × PReg) :=
  if m % 2 = 1 then
    reindexVec (Equiv.prodAssoc VReg MReg PReg).symm (prodState (ket V.v0) P.initState)
  else
    ket ((V.v0, V.m0), P.p0)

theorem norm_initVec (P : UnitaryProver V PReg) : ‖P.initVec‖ = 1 := by
  unfold initVec
  split_ifs
  · rw [LinearIsometryEquiv.norm_map, norm_prodState, norm_ket, P.norm_initState, mul_one]
  · exact norm_ket _

/-- Joint pure state immediately after verifier step `t` (`0 ≤ t ≤ m / 2`). -/
@[expose] noncomputable def stateAfter (P : UnitaryProver V PReg) :
    (t : ℕ) → t ≤ m / 2 → EuclideanSpace ℂ ((VReg × MReg) × PReg)
  | 0, _ => unitaryEquiv (unitaryLeft (V.step ⟨0, Nat.succ_pos _⟩)) P.initVec
  | t + 1, ht =>
      unitaryEquiv (unitaryLeft (V.step ⟨t + 1, Nat.lt_succ_of_le ht⟩))
        (unitaryEquiv (unitaryRight (P.turn ⟨t, ht⟩))
          (P.stateAfter t (Nat.le_of_succ_le ht)))

theorem norm_stateAfter (P : UnitaryProver V PReg) :
    ∀ (t : ℕ) (ht : t ≤ m / 2), ‖P.stateAfter t ht‖ = 1
  | 0, _ => by
      simp only [stateAfter, LinearIsometryEquiv.norm_map, norm_initVec]
  | t + 1, ht => by
      simp only [stateAfter, LinearIsometryEquiv.norm_map,
        norm_stateAfter P t (Nat.le_of_succ_le ht)]

/-- Final joint pure state after the last verifier unitary `V.step (m / 2)`. -/
@[expose] noncomputable def finalState (P : UnitaryProver V PReg) :
    EuclideanSpace ℂ ((VReg × MReg) × PReg) :=
  P.stateAfter (m / 2) le_rfl

private theorem norm_finalState (P : UnitaryProver V PReg) : ‖P.finalState‖ = 1 :=
  P.norm_stateAfter (m / 2) le_rfl

/-- Acceptance probability of the verifier `V` interacting with unitary prover `P`. -/
@[expose] noncomputable def acceptProb (P : UnitaryProver V PReg) : ℝ :=
  acceptProbVec V.acc P.finalState

private theorem acceptProb_nonneg (P : UnitaryProver V PReg) : 0 ≤ P.acceptProb :=
  acceptProbVec_nonneg V.acc P.finalState

private theorem acceptProb_le_one (P : UnitaryProver V PReg) : P.acceptProb ≤ 1 :=
  acceptProbVec_le_one V.acc P.norm_finalState

/-- Reindex a unitary prover's private register along a bijection `e : PReg ≃ PReg'`. -/
@[expose] noncomputable def reindex (e : PReg ≃ PReg') (P : UnitaryProver V PReg) :
    UnitaryProver V PReg' where
  p0 := e P.p0
  initState := reindexVec (Equiv.prodCongr (Equiv.refl MReg) e) P.initState
  norm_initState := by rw [LinearIsometryEquiv.norm_map, P.norm_initState]
  turn t := reindexUnitary (Equiv.prodCongr (Equiv.refl MReg) e) (P.turn t)

private theorem unitaryLeft_reindexVec (e : PReg ≃ PReg')
    (U : unitaryGroup (VReg × MReg) ℂ) (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    unitaryEquiv (unitaryLeft (τ := PReg') U)
        (reindexVec (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e) ψ) =
      reindexVec (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e)
        (unitaryEquiv (unitaryLeft (τ := PReg) U) ψ) := by
  ext ⟨vm, p⟩
  simp only [unitaryEquiv_apply, unitaryLeft, kronUnitary_coe, OneMemClass.coe_one,
    reindexVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    mem_univ, ite_true, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
    Equiv.refl_apply, Prod.map_apply]

private theorem unitaryRight_reindexVec (e : PReg ≃ PReg')
    (U : unitaryGroup (MReg × PReg) ℂ) (ψ : EuclideanSpace ℂ ((VReg × MReg) × PReg)) :
    unitaryEquiv (unitaryRight (ι := VReg) (reindexUnitary (Equiv.prodCongr (Equiv.refl MReg) e) U))
        (reindexVec (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e) ψ) =
      reindexVec (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e)
        (unitaryEquiv (unitaryRight (ι := VReg) U) ψ) := by
  ext ⟨⟨v, m⟩, p⟩
  simp only [unitaryEquiv_apply, unitaryRight, reindexUnitary_coe, kronUnitary_coe,
    OneMemClass.coe_one, reindexVec_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    submatrix_apply, kroneckerMap_apply, Matrix.one_apply, Equiv.symm_symm,
    Equiv.prodAssoc_apply, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
    Equiv.refl_apply, Prod.map_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, mem_univ, ite_true]
  refine sum_congr rfl fun m' _ => ?_
  exact e.symm.sum_comp fun p' =>
    (U : Matrix _ _ ℂ) (m, e.symm p) (m', p') * ψ.ofLp ((v, m'), p')

private theorem stateAfter_reindex (e : PReg ≃ PReg') (P : UnitaryProver V PReg) :
    ∀ (t : ℕ) (ht : t ≤ m / 2),
      (P.reindex e).stateAfter t ht =
        reindexVec (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e) (P.stateAfter t ht)
  | 0, _ => by
      have hinit : (P.reindex e).initVec =
          reindexVec (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e) P.initVec := by
        unfold initVec reindex
        split_ifs
        · ext ⟨⟨v, m⟩, p⟩
          simp [reindexVec_apply, prodState_apply]
        · ext ⟨⟨v, m⟩, p⟩
          simp [reindexVec_apply, ket_apply, Equiv.symm_apply_eq]
      simp only [stateAfter, hinit, unitaryLeft_reindexVec]
  | t + 1, ht => by
      rw [stateAfter, stateAfter, stateAfter_reindex e P t (Nat.le_of_succ_le ht)]
      change unitaryEquiv (unitaryLeft (V.step ⟨t + 1, Nat.lt_succ_of_le ht⟩))
          (unitaryEquiv (unitaryRight
            (reindexUnitary (Equiv.prodCongr (Equiv.refl MReg) e) (P.turn ⟨t, ht⟩)))
            (reindexVec (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e)
              (P.stateAfter t (Nat.le_of_succ_le ht)))) = _
      rw [unitaryRight_reindexVec, unitaryLeft_reindexVec]

theorem acceptProb_reindex (e : PReg ≃ PReg') (P : UnitaryProver V PReg) :
    (P.reindex e).acceptProb = P.acceptProb := by
  unfold acceptProb finalState acceptProbVec measureProb
  rw [stateAfter_reindex]
  refine Finset.sum_bij (fun x _ => (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e).symm x)
    ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hx
  · intro x₁ _ x₂ _ h
    exact (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e).symm.injective h
  · intro y hy
    refine ⟨Equiv.prodCongr (Equiv.refl (VReg × MReg)) e y, ?_,
      (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e).symm_apply_apply y⟩
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact hy
  · intro x _
    simp [reindexVec_apply]

/-- Embed a unitary prover as a CPTP-channel prover with the same private register. -/
@[expose] noncomputable def toChannelProver (P : UnitaryProver V PReg) :
    ChannelProver V PReg where
  p0 := P.p0
  initDensity := pureState P.initState
  isDensity_init := isDensityMatrix_pureState P.norm_initState
  turn t := CPTPChannel.ofUnitary (P.turn t)

end UnitaryProver

namespace ChannelProver

variable {V : QIPVerifier m VReg MReg}

/-- Initial joint density matrix on `(VReg × MReg) × PReg` prior to `V.step 0`. -/
@[expose] noncomputable def initMatrix (P : ChannelProver V PReg) :
    Matrix ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) ℂ :=
  if m % 2 = 1 then
    (pureState (ket V.v0) ⊗ₖ P.initDensity).submatrix
      (Equiv.prodAssoc VReg MReg PReg) (Equiv.prodAssoc VReg MReg PReg)
  else
    pureState (ket ((V.v0, V.m0), P.p0))

private theorem isDensityMatrix_initMatrix (P : ChannelProver V PReg) :
    IsDensityMatrix P.initMatrix := by
  unfold initMatrix
  split_ifs
  · have hkron : IsDensityMatrix (pureState (ket V.v0) ⊗ₖ P.initDensity) :=
      ⟨(posSemidef_pureState _).kronecker P.isDensity_init.posSemidef,
        by rw [Matrix.trace_kronecker, trace_pureState, norm_ket, one_pow,
          Complex.ofReal_one, one_mul, P.isDensity_init.trace_eq_one]⟩
    refine ⟨hkron.posSemidef.submatrix _, ?_⟩
    rw [Matrix.trace, ← hkron.trace_eq_one, Matrix.trace]
    exact (Equiv.prodAssoc VReg MReg PReg).sum_comp fun x =>
      (pureState (ket V.v0) ⊗ₖ P.initDensity) x x
  · exact isDensityMatrix_pureState (norm_ket _)

/-- Joint density matrix immediately after verifier step `t` (`0 ≤ t ≤ m / 2`). -/
@[expose] noncomputable def densityAfter (P : ChannelProver V PReg) :
    (t : ℕ) → t ≤ m / 2 → Matrix ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) ℂ
  | 0, _ =>
      (unitaryLeft (τ := PReg) (V.step ⟨0, Nat.succ_pos _⟩) : Matrix _ _ ℂ) *
        P.initMatrix * (unitaryLeft (τ := PReg) (V.step ⟨0, Nat.succ_pos _⟩) : Matrix _ _ ℂ)ᴴ
  | t + 1, ht =>
      (unitaryLeft (τ := PReg) (V.step ⟨t + 1, Nat.lt_succ_of_le ht⟩) : Matrix _ _ ℂ) *
        ((CPTPChannel.liftRight VReg MReg PReg (P.turn ⟨t, ht⟩)).apply
          (P.densityAfter t (Nat.le_of_succ_le ht))) *
        (unitaryLeft (τ := PReg) (V.step ⟨t + 1, Nat.lt_succ_of_le ht⟩) : Matrix _ _ ℂ)ᴴ

private theorem isDensityMatrix_densityAfter (P : ChannelProver V PReg) :
    ∀ (t : ℕ) (ht : t ≤ m / 2), IsDensityMatrix (P.densityAfter t ht)
  | 0, _ =>
      P.isDensityMatrix_initMatrix.conj_unitary
        (unitaryLeft (τ := PReg) (V.step ⟨0, Nat.succ_pos _⟩)).property
  | t + 1, ht =>
      ((CPTPChannel.liftRight VReg MReg PReg (P.turn ⟨t, ht⟩)).isDensityMatrix_apply
        (P.isDensityMatrix_densityAfter t (Nat.le_of_succ_le ht))).conj_unitary
        (unitaryLeft (τ := PReg) (V.step ⟨t + 1, Nat.lt_succ_of_le ht⟩)).property

/-- Final joint density matrix after the last verifier unitary `V.step (m / 2)`. -/
@[expose] noncomputable def finalDensity (P : ChannelProver V PReg) :
    Matrix ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) ℂ :=
  P.densityAfter (m / 2) le_rfl

private theorem isDensityMatrix_finalDensity (P : ChannelProver V PReg) :
    IsDensityMatrix P.finalDensity :=
  P.isDensityMatrix_densityAfter (m / 2) le_rfl

/-- Acceptance probability of verifier `V` interacting with CPTP-channel prover `P`. -/
@[expose] noncomputable def acceptProb (P : ChannelProver V PReg) : ℝ :=
  acceptProbDensity V.acc P.finalDensity

private theorem densityAfter_toChannelProver (P : UnitaryProver V PReg) :
    ∀ (t : ℕ) (ht : t ≤ m / 2),
      P.toChannelProver.densityAfter t ht = pureState (P.stateAfter t ht)
  | 0, _ => by
      have hinit : P.toChannelProver.initMatrix = pureState P.initVec := by
        unfold initMatrix UnitaryProver.initVec UnitaryProver.toChannelProver
        split_ifs
        · rw [pureState_reindexVec, pureState_prodState]
          rfl
        · rfl
      rw [densityAfter, UnitaryProver.stateAfter, hinit, unitaryEquiv_pureState]
  | t + 1, ht => by
      rw [densityAfter, UnitaryProver.stateAfter,
        densityAfter_toChannelProver P t (Nat.le_of_succ_le ht)]
      change (unitaryLeft (τ := PReg) (V.step ⟨t + 1, Nat.lt_succ_of_le ht⟩) : Matrix _ _ ℂ) *
          ((CPTPChannel.liftRight VReg MReg PReg (CPTPChannel.ofUnitary (P.turn ⟨t, ht⟩))).apply
            (pureState (P.stateAfter t (Nat.le_of_succ_le ht)))) *
          (unitaryLeft (τ := PReg) (V.step ⟨t + 1, Nat.lt_succ_of_le ht⟩) : Matrix _ _ ℂ)ᴴ = _
      rw [CPTPChannel.liftRight_ofUnitary, ← unitaryEquiv_pureState, ← unitaryEquiv_pureState]

/-- A unitary prover embedded as a CPTP-channel prover achieves the exact same acceptance
probability. -/
theorem acceptProb_toChannelProver (P : UnitaryProver V PReg) :
    P.toChannelProver.acceptProb = P.acceptProb := by
  unfold acceptProb UnitaryProver.acceptProb finalDensity UnitaryProver.finalState
  rw [densityAfter_toChannelProver, acceptProbDensity_pureState]

/-- Reindex a channel prover's private register along a bijection `e : PReg ≃ PReg'`. -/
@[expose] noncomputable def reindex (e : PReg ≃ PReg') (P : ChannelProver V PReg) :
    ChannelProver V PReg' where
  p0 := e P.p0
  initDensity := P.initDensity.submatrix
    (Equiv.prodCongr (Equiv.refl MReg) e).symm (Equiv.prodCongr (Equiv.refl MReg) e).symm
  isDensity_init := by
    refine ⟨P.isDensity_init.posSemidef.submatrix _, ?_⟩
    rw [Matrix.trace, ← P.isDensity_init.trace_eq_one, Matrix.trace]
    exact (Equiv.prodCongr (Equiv.refl MReg) e).symm.sum_comp fun x => P.initDensity x x
  turn t := (P.turn t).reindex (Equiv.prodCongr (Equiv.refl MReg) e)
    (Equiv.prodCongr (Equiv.refl MReg) e)

private theorem conj_unitaryLeft_submatrix (e : PReg ≃ PReg')
    (U : unitaryGroup (VReg × MReg) ℂ)
    (ρ : Matrix ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) ℂ) :
    (unitaryLeft (τ := PReg') U : Matrix _ _ ℂ) *
        ρ.submatrix (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e).symm
          (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e).symm *
        (unitaryLeft (τ := PReg') U : Matrix _ _ ℂ)ᴴ =
      ((unitaryLeft (τ := PReg) U : Matrix _ _ ℂ) * ρ *
          (unitaryLeft (τ := PReg) U : Matrix _ _ ℂ)ᴴ).submatrix
        (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e).symm
        (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e).symm := by
  let σ := Equiv.prodCongr (Equiv.refl (VReg × MReg)) e
  have hU : (unitaryLeft (τ := PReg') U : Matrix _ _ ℂ) =
      (unitaryLeft (τ := PReg) U : Matrix _ _ ℂ).submatrix σ.symm σ.symm := by
    ext ⟨vm₁, p₁⟩ ⟨vm₂, p₂⟩
    simp [unitaryLeft, kronUnitary_coe, σ, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [hU, show ((unitaryLeft (τ := PReg) U : Matrix _ _ ℂ).submatrix σ.symm σ.symm)ᴴ =
      ((unitaryLeft (τ := PReg) U : Matrix _ _ ℂ)ᴴ).submatrix σ.symm σ.symm by rfl]
  rw [← submatrix_mul_equiv (e₂ := σ.symm), ← submatrix_mul_equiv (e₂ := σ.symm)]

private theorem liftRight_reindex_submatrix (e : PReg ≃ PReg')
    (Φ : CPTPChannel (MReg × PReg) (MReg × PReg))
    (ρ : Matrix ((VReg × MReg) × PReg) ((VReg × MReg) × PReg) ℂ) :
    (CPTPChannel.liftRight VReg MReg PReg'
        (Φ.reindex (Equiv.prodCongr (Equiv.refl MReg) e)
          (Equiv.prodCongr (Equiv.refl MReg) e))).apply
        (ρ.submatrix (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e).symm
          (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e).symm) =
      ((CPTPChannel.liftRight VReg MReg PReg Φ).apply ρ).submatrix
        (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e).symm
        (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e).symm := by
  let σ := Equiv.prodCongr (Equiv.refl (VReg × MReg)) e
  have hK (j : Fin Φ.krausCount) :
      (CPTPChannel.liftRight VReg MReg PReg'
        (Φ.reindex (Equiv.prodCongr (Equiv.refl MReg) e)
          (Equiv.prodCongr (Equiv.refl MReg) e))).kraus j =
      ((CPTPChannel.liftRight VReg MReg PReg Φ).kraus j).submatrix σ.symm σ.symm := by
    ext ⟨⟨v₁, m₁⟩, p₁⟩ ⟨⟨v₂, m₂⟩, p₂⟩
    simp [CPTPChannel.liftRight, CPTPChannel.reindex, CPTPChannel.tensorIdLeft, σ]
  simp only [CPTPChannel.apply]
  change ∑ j : Fin Φ.krausCount, _ =
    Matrix.submatrix (∑ j : Fin Φ.krausCount,
      (CPTPChannel.liftRight VReg MReg PReg Φ).kraus j * ρ *
        ((CPTPChannel.liftRight VReg MReg PReg Φ).kraus j)ᴴ) σ.symm σ.symm
  have hsub_sum :
      Matrix.submatrix (∑ j : Fin Φ.krausCount,
        (CPTPChannel.liftRight VReg MReg PReg Φ).kraus j * ρ *
          ((CPTPChannel.liftRight VReg MReg PReg Φ).kraus j)ᴴ) σ.symm σ.symm =
      ∑ j : Fin Φ.krausCount,
        ((CPTPChannel.liftRight VReg MReg PReg Φ).kraus j * ρ *
          ((CPTPChannel.liftRight VReg MReg PReg Φ).kraus j)ᴴ).submatrix σ.symm σ.symm := by
    ext x y
    simp [Matrix.sum_apply]
  rw [hsub_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hK j, show (((CPTPChannel.liftRight VReg MReg PReg Φ).kraus j).submatrix σ.symm σ.symm)ᴴ =
      (((CPTPChannel.liftRight VReg MReg PReg Φ).kraus j)ᴴ).submatrix σ.symm σ.symm by rfl]
  rw [← submatrix_mul_equiv (e₂ := σ.symm), ← submatrix_mul_equiv (e₂ := σ.symm)]

private theorem densityAfter_reindex (e : PReg ≃ PReg') (P : ChannelProver V PReg) :
    ∀ (t : ℕ) (ht : t ≤ m / 2),
      (P.reindex e).densityAfter t ht =
        (P.densityAfter t ht).submatrix
          (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e).symm
          (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e).symm
  | 0, _ => by
      have hinit : (P.reindex e).initMatrix =
          P.initMatrix.submatrix
            (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e).symm
            (Equiv.prodCongr (Equiv.refl (VReg × MReg)) e).symm := by
        unfold initMatrix reindex
        split_ifs
        · ext ⟨⟨v₁, m₁⟩, p₁⟩ ⟨⟨v₂, m₂⟩, p₂⟩
          simp [submatrix_apply, kroneckerMap_apply]
        · ext ⟨⟨v₁, m₁⟩, p₁⟩ ⟨⟨v₂, m₂⟩, p₂⟩
          simp [submatrix_apply, pureState_apply, ket_apply, Equiv.symm_apply_eq]
      rw [densityAfter, densityAfter, hinit, conj_unitaryLeft_submatrix]
  | t + 1, ht => by
      rw [densityAfter, densityAfter, densityAfter_reindex e P t (Nat.le_of_succ_le ht)]
      change (unitaryLeft (τ := PReg') (V.step ⟨t + 1, Nat.lt_succ_of_le ht⟩) : Matrix _ _ ℂ) *
          ((CPTPChannel.liftRight VReg MReg PReg'
            ((P.turn ⟨t, ht⟩).reindex (Equiv.prodCongr (Equiv.refl MReg) e)
              (Equiv.prodCongr (Equiv.refl MReg) e))).apply _) * _ = _
      rw [liftRight_reindex_submatrix, conj_unitaryLeft_submatrix]

theorem acceptProb_reindex (e : PReg ≃ PReg') (P : ChannelProver V PReg) :
    (P.reindex e).acceptProb = P.acceptProb := by
  let σ := Equiv.prodCongr (Equiv.refl (VReg × MReg)) e
  unfold acceptProb finalDensity acceptProbDensity
  rw [densityAfter_reindex]
  have hP : ((projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ)) ⊗ₖ (1 : Matrix PReg' PReg' ℂ)) =
      ((projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ)) ⊗ₖ (1 : Matrix PReg PReg ℂ)).submatrix
        σ.symm σ.symm := by
    ext ⟨⟨v₁, m₁⟩, p₁⟩ ⟨⟨v₂, m₂⟩, p₂⟩
    simp [σ, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  rw [hP]
  have hmul :
      ((projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ)) ⊗ₖ (1 : Matrix PReg PReg ℂ)).submatrix
          σ.symm σ.symm * P.finalDensity.submatrix σ.symm σ.symm =
        (((projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ)) ⊗ₖ (1 : Matrix PReg PReg ℂ)) *
          P.finalDensity).submatrix σ.symm σ.symm := by
    rw [← submatrix_mul_equiv (e₂ := σ.symm)]
  change ((((projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ)) ⊗ₖ (1 : Matrix PReg PReg ℂ)).submatrix
      σ.symm σ.symm) * (P.finalDensity.submatrix σ.symm σ.symm)).trace.re = _
  rw [hmul]
  congr 1
  rw [Matrix.trace, Matrix.trace]
  exact σ.symm.sum_comp fun x =>
    (((projSubset V.acc ⊗ₖ (1 : Matrix MReg MReg ℂ)) ⊗ₖ (1 : Matrix PReg PReg ℂ)) *
      P.finalDensity) x x

end ChannelProver

/-! ### Optimal acceptance values -/

variable (V : QIPVerifier m VReg MReg)

/-- Set of acceptance probabilities achievable by unitary provers on finite private registers. -/
@[expose] def unitaryAcceptProbs : Set ℝ :=
  {p | ∃ (d : ℕ) (P : UnitaryProver V (Fin (d + 1))), P.acceptProb = p}

/-- Set of acceptance probabilities achievable by unitary provers with private register
`Fin (D + 1)`. -/
@[expose] def unitaryAcceptProbsBounded (D : ℕ) : Set ℝ :=
  {p | ∃ (P : UnitaryProver V (Fin (D + 1))), P.acceptProb = p}

/-- Set of acceptance probabilities achievable by general CPTP-channel provers on finite private
registers. -/
@[expose] def channelAcceptProbs : Set ℝ :=
  {p | ∃ (d : ℕ) (P : ChannelProver V (Fin (d + 1))), P.acceptProb = p}

/-- Supremum acceptance probability of `V` over all finite-dimensional unitary provers. -/
@[expose] noncomputable def qipUnitaryValue : ℝ :=
  sSup (unitaryAcceptProbs V)

/-- Supremum acceptance probability of `V` over unitary provers with bounded private register
`Fin (D + 1)`. -/
@[expose] noncomputable def qipUnitaryValueBounded (D : ℕ) : ℝ :=
  sSup (unitaryAcceptProbsBounded V D)

/-- Supremum acceptance probability of `V` over all finite-dimensional CPTP-channel provers. -/
@[expose] noncomputable def qipChannelValue : ℝ :=
  sSup (channelAcceptProbs V)

/-- Trivial unitary prover on `Fin 1` using identity turns and initial state `|m0, 0⟩`. -/
@[expose] noncomputable def trivialUnitaryProver : UnitaryProver V (Fin 1) where
  p0 := 0
  initState := ket (V.m0, (0 : Fin 1))
  norm_initState := norm_ket _
  turn _ := 1

private theorem unitaryAcceptProbs_nonempty : (unitaryAcceptProbs V).Nonempty :=
  ⟨(trivialUnitaryProver V).acceptProb, 0, trivialUnitaryProver V, rfl⟩

private theorem unitaryAcceptProbs_bddAbove : BddAbove (unitaryAcceptProbs V) :=
  ⟨1, by rintro p ⟨d, P, rfl⟩; exact P.acceptProb_le_one⟩

private noncomputable def equivFinPred (α : Type*) [Fintype α] [Nonempty α] :
    α ≃ Fin ((Fintype.card α - 1) + 1) :=
  (Fintype.equivFin α).trans (finCongr (Nat.sub_add_cancel Fintype.card_pos).symm)

theorem acceptProb_mem_unitaryAcceptProbs [Nonempty PReg] (P : UnitaryProver V PReg) :
    P.acceptProb ∈ unitaryAcceptProbs V :=
  ⟨Fintype.card PReg - 1, P.reindex (equivFinPred PReg), P.acceptProb_reindex (equivFinPred PReg)⟩

theorem unitaryAcceptProbsBounded_subset (D : ℕ) :
    unitaryAcceptProbsBounded V D ⊆ unitaryAcceptProbs V :=
  fun _ ⟨P, hp⟩ => ⟨D, P, hp⟩

theorem unitaryAcceptProbs_subset_channelAcceptProbs :
    unitaryAcceptProbs V ⊆ channelAcceptProbs V :=
  fun _ ⟨d, P, hp⟩ => ⟨d, P.toChannelProver, by rw [ChannelProver.acceptProb_toChannelProver, hp]⟩

theorem acceptProb_le_qipUnitaryValue [Nonempty PReg] (P : UnitaryProver V PReg) :
    P.acceptProb ≤ qipUnitaryValue V :=
  le_csSup (unitaryAcceptProbs_bddAbove V) (acceptProb_mem_unitaryAcceptProbs V P)

theorem qipUnitaryValue_nonneg : 0 ≤ qipUnitaryValue V :=
  (trivialUnitaryProver V).acceptProb_nonneg.trans
    (acceptProb_le_qipUnitaryValue V (trivialUnitaryProver V))

theorem qipUnitaryValue_le_one : qipUnitaryValue V ≤ 1 :=
  csSup_le (unitaryAcceptProbs_nonempty V) fun _ ⟨_, P, hp⟩ => hp ▸ P.acceptProb_le_one

theorem qipUnitaryValue_le_iff {s : ℝ} :
    qipUnitaryValue V ≤ s ↔
      ∀ (d : ℕ) (P : UnitaryProver V (Fin (d + 1))), P.acceptProb ≤ s := by
  constructor
  · intro h d P
    exact (acceptProb_le_qipUnitaryValue V P).trans h
  · intro h
    exact csSup_le (unitaryAcceptProbs_nonempty V) fun _ ⟨d, P, hp⟩ => hp ▸ h d P

private theorem channelAcceptProbs_le_one {p : ℝ} (hp : p ∈ channelAcceptProbs V) : p ≤ 1 := by
  obtain ⟨d, P, rfl⟩ := hp
  set σ := partialTraceRight (partialTraceRight P.finalDensity)
  have hdm : IsDensityMatrix σ := P.isDensityMatrix_finalDensity.partialTraceRight.partialTraceRight
  rw [ChannelProver.acceptProb, acceptProbDensity_eq_partialTrace]
  have hmul_diag (i : VReg) :
      (projSubset V.acc * σ) i i = if i ∈ V.acc then σ i i else 0 := by
    simp [projSubset, Matrix.diagonal_mul]
  have htr : (projSubset V.acc * σ).trace.re = ∑ i ∈ V.acc, (σ i i).re := by
    rw [Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply, hmul_diag, apply_ite Complex.re, Complex.zero_re]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr (by ext i; simp) fun i _ => rfl
  have hdiag_nonneg (i : VReg) : 0 ≤ (σ i i).re := by
    have h0 := hdm.posSemidef.diag_nonneg (i := i)
    exact (Complex.zero_le_real.mp (by
      rw [Complex.nonneg_iff] at h0
      rw [show σ i i = ((σ i i).re : ℂ) from Complex.ext rfl h0.2.symm] at h0
      exact Complex.nonneg_iff.mpr ⟨h0.1, rfl⟩))
  have htot : ∑ i : VReg, (σ i i).re = 1 := by
    have h1 := congrArg Complex.re hdm.trace_eq_one
    rw [Matrix.trace, Complex.re_sum, Complex.one_re] at h1
    exact h1
  rw [htr, ← htot]
  exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ V.acc) fun i _ _ => hdiag_nonneg i

private theorem channelAcceptProbs_bddAbove : BddAbove (channelAcceptProbs V) :=
  ⟨1, fun _ hp => channelAcceptProbs_le_one V hp⟩

theorem qipUnitaryValue_le_qipChannelValue :
    qipUnitaryValue V ≤ qipChannelValue V :=
  csSup_le_csSup (channelAcceptProbs_bddAbove V) (unitaryAcceptProbs_nonempty V)
    (unitaryAcceptProbs_subset_channelAcceptProbs V)

end QIPDefinitions

section ReindexVerifier

variable {m : ℕ} {VReg MReg VReg' MReg' : Type*}
  [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
  [Fintype VReg'] [DecidableEq VReg'] [Fintype MReg'] [DecidableEq MReg']

/-- Reindex a verifier's private and message registers along bijections `eV` and `eM`. -/
@[expose] noncomputable def QIPVerifier.reindex (eV : VReg ≃ VReg') (eM : MReg ≃ MReg')
    (V : QIPVerifier m VReg MReg) : QIPVerifier m VReg' MReg' where
  v0 := eV V.v0
  m0 := eM V.m0
  acc := V.acc.map eV.toEmbedding
  step i := reindexUnitary (eV.prodCongr eM) (V.step i)

private theorem QIPVerifier.reindex_symm_reindex (eV : VReg ≃ VReg') (eM : MReg ≃ MReg')
    (V : QIPVerifier m VReg MReg) :
    (V.reindex eV eM).reindex eV.symm eM.symm = V := by
  rcases V with ⟨v0, m0, acc, step⟩
  simp only [QIPVerifier.reindex, Equiv.symm_apply_apply, QIPVerifier.mk.injEq, true_and]
  refine ⟨?_, funext fun i => Subtype.ext ?_⟩
  · ext v
    simp
  · ext ⟨v, k⟩ ⟨v', k'⟩
    simp [reindexUnitary_coe]

private theorem qipUnitaryValue_le_reindex (eV : VReg ≃ VReg') (eM : MReg ≃ MReg')
    (V : QIPVerifier m VReg MReg) :
    qipUnitaryValue V ≤ qipUnitaryValue (V.reindex eV eM) := by
  refine (qipUnitaryValue_le_iff V).mpr fun d P => ?_
  let eMP := eM.prodCongr (Equiv.refl (Fin (d + 1)))
  let σ := (eV.prodCongr eM).prodCongr (Equiv.refl (Fin (d + 1)))
  let Q : UnitaryProver (V.reindex eV eM) (Fin (d + 1)) :=
    { p0 := P.p0
      initState := reindexVec eMP P.initState
      norm_initState := by rw [LinearIsometryEquiv.norm_map, P.norm_initState]
      turn := fun t => reindexUnitary eMP (P.turn t) }
  have hL (U : unitaryGroup (VReg × MReg) ℂ) :
      unitaryLeft (τ := Fin (d + 1)) (reindexUnitary (eV.prodCongr eM) U) =
        reindexUnitary σ (unitaryLeft (τ := Fin (d + 1)) U) := by
    apply Subtype.ext
    ext ⟨⟨v, k⟩, p⟩ ⟨⟨v', k'⟩, p'⟩
    simp [unitaryLeft, reindexUnitary_coe, kronUnitary_coe, σ]
  have hR (U : unitaryGroup (MReg × Fin (d + 1)) ℂ) :
      unitaryRight (ι := VReg') (reindexUnitary eMP U) =
        reindexUnitary σ (unitaryRight (ι := VReg) U) := by
    apply Subtype.ext
    ext ⟨⟨v, k⟩, p⟩ ⟨⟨v', k'⟩, p'⟩
    simp [unitaryRight, reindexUnitary_coe, kronUnitary_coe, Matrix.one_apply, σ, eMP]
  have hinit : Q.initVec = reindexVec σ P.initVec := by
    unfold UnitaryProver.initVec
    split_ifs <;> ext ⟨⟨v, k⟩, p⟩
    · simp [Q, QIPVerifier.reindex, σ, eMP, reindexVec_apply, prodState_apply, ket_apply,
        Equiv.symm_apply_eq]
    · simp [Q, QIPVerifier.reindex, σ, reindexVec_apply, ket_apply, Equiv.symm_apply_eq]
  have hstate : ∀ (t : ℕ) (ht : t ≤ m / 2),
      Q.stateAfter t ht = reindexVec σ (P.stateAfter t ht) := by
    intro t
    induction t with
    | zero =>
      intro ht
      rw [UnitaryProver.stateAfter, UnitaryProver.stateAfter, hinit]
      simp only [QIPVerifier.reindex, hL, unitaryEquiv_reindexUnitary,
        LinearIsometryEquiv.symm_apply_apply]
    | succ t ih =>
      intro ht
      rw [UnitaryProver.stateAfter, UnitaryProver.stateAfter, ih (Nat.le_of_succ_le ht)]
      simp only [QIPVerifier.reindex, Q, hR, hL, unitaryEquiv_reindexUnitary,
        LinearIsometryEquiv.symm_apply_apply]
  have hacc : Q.acceptProb = P.acceptProb := by
    unfold UnitaryProver.acceptProb UnitaryProver.finalState acceptProbVec
    rw [hstate, measureProb_reindexVec]
    congr 1
    ext ⟨⟨v, k⟩, p⟩
    simp [QIPVerifier.reindex, σ]
  exact hacc ▸ acceptProb_le_qipUnitaryValue (V.reindex eV eM) Q

/-- Reindexing a verifier's private and message registers preserves `qipUnitaryValue` exactly. -/
theorem qipUnitaryValue_reindex (eV : VReg ≃ VReg') (eM : MReg ≃ MReg')
    (V : QIPVerifier m VReg MReg) :
    qipUnitaryValue (V.reindex eV eM) = qipUnitaryValue V := by
  refine le_antisymm ?_ (qipUnitaryValue_le_reindex eV eM V)
  simpa only [QIPVerifier.reindex_symm_reindex] using
    qipUnitaryValue_le_reindex eV.symm eM.symm (V.reindex eV eM)

end ReindexVerifier

end Cslib.Quantum
