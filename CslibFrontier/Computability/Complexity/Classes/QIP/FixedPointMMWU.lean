/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.Params
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.GaussianDyadic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.KroneckerNorm
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Finite-Precision Gaussian-Dyadic MMWU SDP Gap Solver for 3-Message `QIP`

Computable finite-precision realization of the single-instance, finite-dimensional `QIP(3)` MMWU
SDP gap solver (`ROADMAP.md`), building on
`CslibFrontier.Computability.Complexity.Classes.QIP.MMWUGapSolver`,
`CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU.Params`, and
`CslibFrontier.Foundations.LinearAlgebra.Matrix.GaussianDyadic` (after [AroraHazanKale2012],
[KitaevWatrous2000], [Watrous2008], and [Watrous2018]).

## Scope

This module proves **computable finite-precision single-instance separation** together with
explicit **polynomial bit-precision and intermediate entry-magnitude bounds** for `QIPVerifier 3`:

* All solver parameters (`FixedPointMMWU.Params`), verifier matrix operations
  (`qip3FpAcceptOp`, `qip3FpChannel1`, `qip3FpInitChannelAdjoint`), round evaluator
  (`qip3FpEvalRound`, `qip3FpAcc`, `qip3FpRound`), and `Bool` decision procedure
  (`qip3FpRoundAccepts`, `qip3FpDecides`) are **computable** over `GaussianInt`, `ℤ`, `ℕ`, and
  `ℚ` (no `Real.log`, `Real.exp`, or `Nat.ceil` on `ℝ`).
* `qip3FpTrace_isValid`, `qip3FpDecides_complete`, `qip3FpDecides_sound`, and
  `qip3FpDecides_separates` certify end-to-end promise-gap separation for any `p`-bit-approximated
  input (`QIP3FixedPointInput.Approximates`, witnessed for arbitrary `QIPVerifier 3` gate sets
  including `1 / √2` by `QIP3FixedPointInput.approximates_ofVerifier`) by plugging directly into
  `qip3ApproxTrace_isValid_of_perturbed` and `qip3ApproxTrace_separates`.
* `qip3FpSolver_entry_bounds` bounds the integer magnitudes of every intermediate rounded matrix
  entry across all `T` rounds, all `K` Taylor steps, and all `m'` cubic Newton–Schulz iterations
  by `2 ^ (p + 2 * R + 3)` (polynomial bit width `O(log (|VReg| * |MReg|²) / (c - s)² +
  log (1 / (c - s)))`, with no exponential bit-length blowup).

This module does **not** prove uniform `Cslib.Complexity.QIP ⊆ PSPACE`, `UniformInteractiveVerifier`
to `QIPVerifier 3` round reduction/amplification, or native `PSPACE` Turing-machine / `UniformNC`
recursive evaluation; those remain open follow-up steps toward `QIP = PSPACE`.

## Main definitions

* `Cslib.Quantum.QIP3FixedPointInput`, `Cslib.Quantum.QIP3FixedPointInput.Approximates`,
  `Cslib.Quantum.QIP3FixedPointInput.ofVerifier`: `p`-bit Gaussian-dyadic verifier input contract.
* `Cslib.Quantum.qip3FpAcceptOp`, `Cslib.Quantum.qip3FpChannel1`,
  `Cslib.Quantum.qip3FpInitChannelAdjoint`: computable Hermitian-preserving verifier operators.
* `Cslib.Quantum.QIP3FpAcc`, `Cslib.Quantum.QIP3FpRound`, `Cslib.Quantum.qip3FpEvalRound`,
  `Cslib.Quantum.qip3FpStepAcc`, `Cslib.Quantum.qip3FpAcc`, `Cslib.Quantum.qip3FpRound`,
  `Cslib.Quantum.qip3FpRoundAccepts`, `Cslib.Quantum.qip3FpDecides`: computable fixed-point MMWU
  loop and `Bool` decision procedure.
* `Cslib.Quantum.qip3FpTrace`: decoded `QIP3ApproxTrace` view of the fixed-point trajectory.

## Main results

* `Cslib.Quantum.QIP3FixedPointInput.approximates_ofVerifier`: every `QIPVerifier 3` admits a
  valid `p`-bit fixed-point input.
* `Cslib.Quantum.l2_opNorm_qip3FpAcceptOp_sub_le`,
  `Cslib.Quantum.l2_opNorm_qip3FpInitChannelAdjoint_sub_le`,
  `Cslib.Quantum.l2_opNorm_qip3FpChannel1_sub_le`: `L2Operator`-norm error bounds for the
  computable verifier operators.
* `Cslib.Quantum.qip3FpTrace_isValid`, `Cslib.Quantum.qip3FpDecides_complete`,
  `Cslib.Quantum.qip3FpDecides_sound`, `Cslib.Quantum.qip3FpDecides_separates`: end-to-end
  completeness, soundness, and promise-gap separation of `qip3FpDecides`.
* `Cslib.Quantum.qip3FpSolver_entry_bounds`: explicit integer entry-magnitude bounds across all
  rounds, Taylor steps, and Newton–Schulz iterations.

## References

* [S. Arora, E. Hazan, S. Kale, *The Multiplicative Weights Update Method: a Meta-Algorithm and
  Applications*][AroraHazanKale2012]
* [A. Kitaev, J. Watrous, *Parallelization, Amplification, and Exponential Time Simulation of
  Quantum Interactive Proof Systems*][KitaevWatrous2000]
* [J. Watrous, *Quantum Computational Complexity*][Watrous2008]
* [J. Watrous, *The Theory of Quantum Information*][Watrous2018]
-/

public section

open Finset Matrix Cslib.Matrix.MMWU Cslib.Matrix.GaussianDyadic Cslib.ForMathlib.Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder Kronecker

namespace Cslib.Quantum

/-! ### Fixed-Point Input Contract and Computable Verifier Operators -/

section FixedPointOps

variable {VReg MReg : Type*}

/-- Finite-precision Gaussian-dyadic input approximating a 3-message verifier `V` at scale
`2 ^ (-p)`. -/
structure QIP3FixedPointInput (VReg MReg : Type*) where
  /-- Initial private basis state `v₀`. -/
  v0 : VReg
  /-- Accepting verifier basis states. -/
  acc : Finset VReg
  /-- Fixed-point approximation to `V.step 0` at scale `2 ^ (-p)`. -/
  step0 : Matrix (VReg × MReg) (VReg × MReg) GaussianInt
  /-- Fixed-point approximation to `V.step 1` at scale `2 ^ (-p)`. -/
  step1 : Matrix (VReg × MReg) (VReg × MReg) GaussianInt

private theorem isHermitian_gDiag_zero_one [DecidableEq VReg] (P : VReg → Prop)
    [DecidablePred P] :
    (Matrix.diagonal fun v => if P v then (1 : GaussianInt) else 0).IsHermitian := by
  refine Matrix.ext fun i j => ?_
  by_cases hij : i = j
  · subst hij
    by_cases hp : P i <;> simp [hp]
  · simp [hij, Ne.symm hij]

/-- Computable fixed-point acceptance operator `round(step1ᴴ * (Π_acc ⊗ I_M) * step1)` at scale
`2 ^ (-p)`. -/
@[expose] def qip3FpAcceptOp [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]
    (inp : QIP3FixedPointInput VReg MReg) (p : ℕ) :
    Matrix (VReg × MReg) (VReg × MReg) GaussianInt :=
  let proj : Matrix VReg VReg GaussianInt := Matrix.diagonal fun v => if v ∈ inp.acc then 1 else 0
  fpMatDiv ((2 : ℕ) ^ p : ℤ) (inp.step1ᴴ * (proj ⊗ₖ (1 : Matrix MReg MReg GaussianInt)) * inp.step1)

/-- Computable fixed-point round-1 forward channel
`Tr_M(round(step0 * (|v₀⟩⟨v₀| ⊗ σ) * step0ᴴ))` at scale `2 ^ (-p)`. -/
@[expose] def qip3FpChannel1 [Fintype VReg] [DecidableEq VReg] [Fintype MReg]
    (inp : QIP3FixedPointInput VReg MReg) (p : ℕ) (σ : Matrix MReg MReg GaussianInt) :
    Matrix VReg VReg GaussianInt :=
  let ketP : Matrix VReg VReg GaussianInt := Matrix.diagonal fun v => if v = inp.v0 then 1 else 0
  partialTraceRight (fpMatDiv ((2 : ℕ) ^ (2 * p) : ℤ) (inp.step0 * (ketP ⊗ₖ σ) * inp.step0ᴴ))

/-- Computable fixed-point adjoint channel
`round((step0ᴴ * (Y ⊗ I_M) * step0)[v₀, v₀])` at scale `2 ^ (-p)`. -/
@[expose] def qip3FpInitChannelAdjoint [Fintype VReg] [Fintype MReg] [DecidableEq MReg]
    (inp : QIP3FixedPointInput VReg MReg) (p : ℕ) (Y : Matrix VReg VReg GaussianInt) :
    Matrix MReg MReg GaussianInt :=
  fpMatDiv ((2 : ℕ) ^ (2 * p) : ℤ)
    ((inp.step0ᴴ * (Y ⊗ₖ (1 : Matrix MReg MReg GaussianInt)) * inp.step0).submatrix
      (Prod.mk inp.v0) (Prod.mk inp.v0))

/-- `qip3FpAcceptOp` is Hermitian. -/
theorem isHermitian_qip3FpAcceptOp [Fintype VReg] [DecidableEq VReg] [Fintype MReg]
    [DecidableEq MReg] (inp : QIP3FixedPointInput VReg MReg) (p : ℕ) :
    (qip3FpAcceptOp inp p).IsHermitian := by
  have hP : ((Matrix.diagonal fun v => if v ∈ inp.acc then (1 : GaussianInt) else 0) ⊗ₖ
      (1 : Matrix MReg MReg GaussianInt)).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one]
    congr 1
    exact (isHermitian_gDiag_zero_one (· ∈ inp.acc)).eq
  refine isHermitian_fpMatDiv _ ?_
  change (inp.step1ᴴ * _ * inp.step1)ᴴ = _
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hP.eq, Matrix.mul_assoc]

/-- `qip3FpChannel1` preserves Hermiticity. -/
theorem isHermitian_qip3FpChannel1 [Fintype VReg] [DecidableEq VReg] [Fintype MReg]
    (inp : QIP3FixedPointInput VReg MReg) (p : ℕ) {σ : Matrix MReg MReg GaussianInt}
    (hσ : σ.IsHermitian) : (qip3FpChannel1 inp p σ).IsHermitian := by
  have hK : ((Matrix.diagonal fun v => if v = inp.v0 then (1 : GaussianInt) else 0) ⊗ₖ
      σ).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, hσ.eq]
    congr 1
    exact (isHermitian_gDiag_zero_one (· = inp.v0)).eq
  refine isHermitian_partialTraceRight (isHermitian_fpMatDiv _ ?_)
  change (inp.step0 * _ * inp.step0ᴴ)ᴴ = _
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hK.eq, Matrix.mul_assoc]

/-- `qip3FpInitChannelAdjoint` preserves Hermiticity. -/
theorem isHermitian_qip3FpInitChannelAdjoint [Fintype VReg] [Fintype MReg] [DecidableEq MReg]
    (inp : QIP3FixedPointInput VReg MReg) (p : ℕ) {Y : Matrix VReg VReg GaussianInt}
    (hY : Y.IsHermitian) : (qip3FpInitChannelAdjoint inp p Y).IsHermitian := by
  have hY1 : (Y ⊗ₖ (1 : Matrix MReg MReg GaussianInt)).IsHermitian := by
    rw [IsHermitian, conjTranspose_kronecker, hY.eq, conjTranspose_one]
  refine isHermitian_fpMatDiv _ ?_
  have hmid : (inp.step0ᴴ * (Y ⊗ₖ (1 : Matrix MReg MReg GaussianInt)) * inp.step0).IsHermitian := by
    change (inp.step0ᴴ * _ * inp.step0)ᴴ = _
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hY1.eq, Matrix.mul_assoc]
  exact hmid.submatrix (Prod.mk inp.v0)

variable [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

/-- Approximation contract stating that `inp` matches `V.v0`, `V.acc`, and both verifier unitaries
within `L2Operator` norm `δ` at precision `p`. -/
structure QIP3FixedPointInput.Approximates (inp : QIP3FixedPointInput VReg MReg)
    (V : QIPVerifier 3 VReg MReg) (p : ℕ) (δ : ℝ) : Prop where
  /-- Initial verifier basis state matches `V.v0`. -/
  v0_eq : inp.v0 = V.v0
  /-- Accepting subset matches `V.acc`. -/
  acc_eq : inp.acc = V.acc
  /-- First verifier unitary is approximated within `δ` in `L2Operator` norm. -/
  step0_approx : ‖fpMatDecode p inp.step0 - (V.step ⟨0, by decide⟩ : Matrix _ _ ℂ)‖ ≤ δ
  /-- Final verifier unitary is approximated within `δ` in `L2Operator` norm. -/
  step1_approx : ‖fpMatDecode p inp.step1 - (V.step ⟨1, by decide⟩ : Matrix _ _ ℂ)‖ ≤ δ

/-- Entrywise `2 ^ (-p)`-rounded fixed-point input for any finite-dimensional `QIPVerifier 3`. -/
@[expose] noncomputable def QIP3FixedPointInput.ofVerifier
    (V : QIPVerifier 3 VReg MReg) (p : ℕ) : QIP3FixedPointInput VReg MReg where
  v0 := V.v0
  acc := V.acc
  step0 := fpRoundMatrix p (V.step ⟨0, by decide⟩ : Matrix _ _ ℂ)
  step1 := fpRoundMatrix p (V.step ⟨1, by decide⟩ : Matrix _ _ ℂ)

/-- `QIP3FixedPointInput.ofVerifier V p` approximates `V` within `2 * |VReg| * |MReg| / 2 ^ p` in
`L2Operator` norm (showing arbitrary gate sets including `1 / √2` satisfy the input contract). -/
theorem QIP3FixedPointInput.approximates_ofVerifier (V : QIPVerifier 3 VReg MReg) (p : ℕ) :
    (QIP3FixedPointInput.ofVerifier V p).Approximates V p
      (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p) := by
  have h0 := l2_opNorm_fpRoundMatrix_sub_le p (V.step ⟨0, by decide⟩).val
  have h1 := l2_opNorm_fpRoundMatrix_sub_le p (V.step ⟨1, by decide⟩).val
  rw [Fintype.card_prod, Nat.cast_mul] at h0 h1
  exact ⟨rfl, rfl, h0, h1⟩

private theorem l2_opNorm_conj_sub_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U U' A A' : Matrix κ κ ℂ} {δ δA : ℝ}
    (hU : ‖U‖ ≤ 1) (hU' : ‖U'‖ ≤ 2) (hdU : ‖U' - U‖ ≤ δ)
    (hA : ‖A‖ ≤ 1) (hA' : ‖A'‖ ≤ 2) (hdA : ‖A' - A‖ ≤ δA) :
    ‖U'ᴴ * A' * U' - Uᴴ * A * U‖ ≤ 5 * δ + 2 * δA ∧
      ‖U' * A' * U'ᴴ - U * A * Uᴴ‖ ≤ 5 * δ + 2 * δA := by
  have hstep {L L' M M' R R' : Matrix κ κ ℂ}
      (hL : ‖L‖ ≤ 1) (hM : ‖M‖ ≤ 1) (hM' : ‖M'‖ ≤ 2) (hR' : ‖R'‖ ≤ 2)
      (hdL : ‖L' - L‖ ≤ δ) (hdM : ‖M' - M‖ ≤ δA) (hdR : ‖R' - R‖ ≤ δ) :
      ‖L' * M' * R' - L * M * R‖ ≤ 5 * δ + 2 * δA := by
    have hsplit : L' * M' * R' - L * M * R =
        (L' - L) * (M' * R') + L * (M' - M) * R' + (L * M) * (R' - R) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    have h1 : ‖(L' - L) * (M' * R')‖ ≤ 4 * δ := by
      have hMR : ‖M' * R'‖ ≤ 4 :=
        (norm_mul_le _ _).trans (by nlinarith [norm_nonneg M', norm_nonneg R'])
      exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (L' - L), norm_nonneg (M' * R')])
    have h2 : ‖L * (M' - M) * R'‖ ≤ 2 * δA := by
      have hLM : ‖L * (M' - M)‖ ≤ δA :=
        (norm_mul_le _ _).trans (by nlinarith [norm_nonneg L, norm_nonneg (M' - M)])
      exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (L * (M' - M)), norm_nonneg R'])
    have h3 : ‖(L * M) * (R' - R)‖ ≤ δ := by
      have hLM : ‖L * M‖ ≤ 1 :=
        (norm_mul_le _ _).trans (by nlinarith [norm_nonneg L, norm_nonneg M])
      exact (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (L * M), norm_nonneg (R' - R)])
    rw [hsplit]
    have ht1 := norm_add_le ((L' - L) * (M' * R') + L * (M' - M) * R') ((L * M) * (R' - R))
    have ht2 := norm_add_le ((L' - L) * (M' * R')) (L * (M' - M) * R')
    linarith
  have hU_ct : ‖Uᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hU'_ct : ‖U'ᴴ‖ ≤ 2 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hdU_ct : ‖U'ᴴ - Uᴴ‖ ≤ δ := by rwa [← conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
  exact ⟨hstep hU_ct hA hA' hU' hdU_ct hdA hdU, hstep hU hA hA' hU'_ct hdU hdA hdU_ct⟩

/-- `L2Operator`-norm error bound for `qip3FpAcceptOp inp p` relative to `qip3AcceptOp V`. -/
theorem l2_opNorm_qip3FpAcceptOp_sub_le {inp : QIP3FixedPointInput VReg MReg}
    {V : QIPVerifier 3 VReg MReg} {p : ℕ} {δ : ℝ}
    (happrox : inp.Approximates V p δ) (hδ1 : δ ≤ 1) :
    ‖fpMatDecode p (qip3FpAcceptOp inp p) - qip3AcceptOp V‖ ≤
      2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p + 5 * δ := by
  have hd : (0 : ℤ) < ((2 : ℕ) ^ p : ℤ) := by positivity
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  let projG : Matrix (VReg × MReg) (VReg × MReg) GaussianInt :=
    (Matrix.diagonal fun v => if v ∈ inp.acc then (1 : GaussianInt) else 0) ⊗ₖ 1
  have hproj_map : projG.map GaussianInt.toComplex = qip3AccProj V := by
    ext ⟨v₁, m₁⟩ ⟨v₂, m₂⟩
    simp only [projG, qip3AccProj, projSubset, Matrix.map_apply, Matrix.kroneckerMap_apply,
      Matrix.diagonal_apply, Matrix.one_apply, happrox.acc_eq]
    by_cases hv : v₁ = v₂ <;> by_cases hm : m₁ = m₂ <;> simp [hv, hm]
  have hdec : (((((2 : ℕ) ^ p : ℤ) : ℝ))⁻¹ : ℝ) •
      fpMatDecode p (inp.step1ᴴ * projG * inp.step1) =
      (fpMatDecode p inp.step1)ᴴ * qip3AccProj V * fpMatDecode p inp.step1 := by
    have hmap : (inp.step1ᴴ * projG * inp.step1).map GaussianInt.toComplex =
        (inp.step1.map GaussianInt.toComplex)ᴴ * qip3AccProj V *
          inp.step1.map GaussianInt.toComplex := by
      rw [Matrix.map_mul, Matrix.map_mul, hproj_map,
        Matrix.conjTranspose_map _ GaussianInt.toComplex_star]
    rw [fpMatDecode, hmap, smul_smul, fpMatDecode, conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    push_cast
    field_simp [h2p.ne']
  let U1 : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨1, by decide⟩
  have hU1 : ‖U1‖ ≤ 1 := l2_opNorm_le_one_of_mem_unitaryGroup (V.step ⟨1, by decide⟩).property
  have hU1' : ‖fpMatDecode p inp.step1‖ ≤ 2 := by
    linarith [norm_sub_norm_le (fpMatDecode p inp.step1) U1, happrox.step1_approx]
  have hPnorm : ‖qip3AccProj V‖ ≤ 1 := by
    refine (Matrix.l2_opNorm_kronecker_one_le _).trans ?_
    rw [projSubset, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun v => by
      by_cases hv : v ∈ V.acc <;> simp [hv]
  have hconj : ‖(fpMatDecode p inp.step1)ᴴ * qip3AccProj V * fpMatDecode p inp.step1 -
      qip3AcceptOp V‖ ≤ 5 * δ := by
    have h := (l2_opNorm_conj_sub_le hU1 hU1' happrox.step1_approx hPnorm
      (hPnorm.trans (by norm_num)) (by simp : ‖qip3AccProj V - qip3AccProj V‖ ≤ 0)).1
    simpa only [qip3AcceptOp, U1, mul_zero, add_zero] using h
  have hdiv : ‖fpMatDecode p (qip3FpAcceptOp inp p) -
      (fpMatDecode p inp.step1)ᴴ * qip3AccProj V * fpMatDecode p inp.step1‖ ≤
      2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p := by
    rw [qip3FpAcceptOp, ← hdec]
    simpa only [Fintype.card_prod, Nat.cast_mul] using
      l2_opNorm_fpMatDiv_sub_le p hd (inp.step1ᴴ * projG * inp.step1)
  have htri := norm_sub_le_norm_sub_add_norm_sub (fpMatDecode p (qip3FpAcceptOp inp p))
    ((fpMatDecode p inp.step1)ᴴ * qip3AccProj V * fpMatDecode p inp.step1) (qip3AcceptOp V)
  linarith

/-- `L2Operator`-norm error bound for `qip3FpInitChannelAdjoint inp p Y` relative to
`qip3InitChannelAdjoint V (fpMatDecode p Y)` for contractive `fpMatDecode p Y`. -/
theorem l2_opNorm_qip3FpInitChannelAdjoint_sub_le {inp : QIP3FixedPointInput VReg MReg}
    {V : QIPVerifier 3 VReg MReg} {p : ℕ} {δ : ℝ}
    (happrox : inp.Approximates V p δ) (hδ1 : δ ≤ 1)
    {Y : Matrix VReg VReg GaussianInt} (hYn : ‖fpMatDecode p Y‖ ≤ 1) :
    ‖fpMatDecode p (qip3FpInitChannelAdjoint inp p Y) -
      qip3InitChannelAdjoint V (fpMatDecode p Y)‖ ≤
      2 * (Fintype.card MReg : ℝ) / (2 : ℝ) ^ p + 5 * δ := by
  have hd : (0 : ℤ) < ((2 : ℕ) ^ (2 * p) : ℤ) := by positivity
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  let Y1 : Matrix (VReg × MReg) (VReg × MReg) GaussianInt := Y ⊗ₖ 1
  have hdec : (((((2 : ℕ) ^ (2 * p) : ℤ) : ℝ))⁻¹ : ℝ) •
      fpMatDecode p ((inp.step0ᴴ * Y1 * inp.step0).submatrix (Prod.mk inp.v0) (Prod.mk inp.v0)) =
      ((fpMatDecode p inp.step0)ᴴ * (fpMatDecode p Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) *
        fpMatDecode p inp.step0).submatrix (Prod.mk V.v0) (Prod.mk V.v0) := by
    rw [fpMatDecode_submatrix, happrox.v0_eq]
    have hsm : ∀ (c : ℝ) (M : Matrix (VReg × MReg) (VReg × MReg) ℂ),
        c • M.submatrix (Prod.mk V.v0) (Prod.mk V.v0) =
          (c • M).submatrix (Prod.mk V.v0) (Prod.mk V.v0) := fun _ _ => rfl
    rw [hsm]
    congr 1
    rw [← fpMatDecode_kronecker_one p Y, ← fpMatDecode_conjTranspose, fpMatDecode_mul,
      Matrix.smul_mul, fpMatDecode_mul, smul_smul]
    congr 1
    push_cast
    rw [two_mul, pow_add]
    field_simp [h2p.ne']
  let U0 : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨0, by decide⟩
  have hU0 : ‖U0‖ ≤ 1 := l2_opNorm_le_one_of_mem_unitaryGroup (V.step ⟨0, by decide⟩).property
  have hU0' : ‖fpMatDecode p inp.step0‖ ≤ 2 := by
    linarith [norm_sub_norm_le (fpMatDecode p inp.step0) U0, happrox.step0_approx]
  have hY1n : ‖fpMatDecode p Y ⊗ₖ (1 : Matrix MReg MReg ℂ)‖ ≤ 1 :=
    (Matrix.l2_opNorm_kronecker_one_le _).trans hYn
  have hconj := (l2_opNorm_conj_sub_le hU0 hU0' happrox.step0_approx hY1n
    (hY1n.trans (by norm_num)) (by simp : ‖_ - _‖ ≤ 0)).1
  have hsub : ‖((fpMatDecode p inp.step0)ᴴ * (fpMatDecode p Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) *
        fpMatDecode p inp.step0).submatrix (Prod.mk V.v0) (Prod.mk V.v0) -
      qip3InitChannelAdjoint V (fpMatDecode p Y)‖ ≤ 5 * δ := by
    change ‖(((fpMatDecode p inp.step0)ᴴ * (fpMatDecode p Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) *
        fpMatDecode p inp.step0) -
      (U0ᴴ * (fpMatDecode p Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) * U0)).submatrix
        (Prod.mk V.v0) (Prod.mk V.v0)‖ ≤ 5 * δ
    exact (l2_opNorm_submatrix_le_of_injective (Prod.mk_right_injective V.v0)
      (Prod.mk_right_injective V.v0) _).trans (by linarith)
  have hdiv : ‖fpMatDecode p (qip3FpInitChannelAdjoint inp p Y) -
      ((fpMatDecode p inp.step0)ᴴ * (fpMatDecode p Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) *
        fpMatDecode p inp.step0).submatrix (Prod.mk V.v0) (Prod.mk V.v0)‖ ≤
      2 * (Fintype.card MReg : ℝ) / (2 : ℝ) ^ p := by
    rw [qip3FpInitChannelAdjoint, ← hdec]
    exact l2_opNorm_fpMatDiv_sub_le p hd _
  have htri := norm_sub_le_norm_sub_add_norm_sub (fpMatDecode p (qip3FpInitChannelAdjoint inp p Y))
    (((fpMatDecode p inp.step0)ᴴ * (fpMatDecode p Y ⊗ₖ (1 : Matrix MReg MReg ℂ)) *
      fpMatDecode p inp.step0).submatrix (Prod.mk V.v0) (Prod.mk V.v0))
    (qip3InitChannelAdjoint V (fpMatDecode p Y))
  linarith

/-- `L2Operator`-norm error bound for `qip3FpChannel1 inp p σFp` relative to `qip3Channel1 V σ`. -/
theorem l2_opNorm_qip3FpChannel1_sub_le {inp : QIP3FixedPointInput VReg MReg}
    {V : QIPVerifier 3 VReg MReg} {p : ℕ} {δ δσ : ℝ}
    (happrox : inp.Approximates V p δ) (hδ1 : δ ≤ 1)
    {σ : Matrix MReg MReg ℂ} {σFp : Matrix MReg MReg GaussianInt}
    (hσn : ‖σ‖ ≤ 1) (hσ_err : ‖fpMatDecode p σFp - σ‖ ≤ δσ) (hδσ1 : δσ ≤ 1) :
    ‖fpMatDecode p (qip3FpChannel1 inp p σFp) - qip3Channel1 V σ‖ ≤
      (Fintype.card MReg : ℝ) *
        (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p + 5 * δ + 2 * δσ) := by
  have hd : (0 : ℤ) < ((2 : ℕ) ^ (2 * p) : ℤ) := by positivity
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  let ketG : Matrix VReg VReg GaussianInt := Matrix.diagonal fun v => if v = inp.v0 then 1 else 0
  have hket_map : ketG.map GaussianInt.toComplex = pureState (ket V.v0) := by
    ext v₁ v₂
    simp only [ketG, Matrix.map_apply, Matrix.diagonal_apply, pureState_apply, ket_apply,
      happrox.v0_eq]
    split_ifs <;> simp_all
  have hkron_dec : fpMatDecode p (ketG ⊗ₖ σFp) = pureState (ket V.v0) ⊗ₖ fpMatDecode p σFp := by
    ext ⟨v₁, m₁⟩ ⟨v₂, m₂⟩
    simp only [fpMatDecode_apply, Matrix.kroneckerMap_apply, ← hket_map, Matrix.map_apply,
      GaussianInt.toComplex_mul, Complex.real_smul]
    ring
  let M : Matrix (VReg × MReg) (VReg × MReg) GaussianInt := inp.step0 * (ketG ⊗ₖ σFp) * inp.step0ᴴ
  let M' : Matrix (VReg × MReg) (VReg × MReg) ℂ :=
    fpMatDecode p inp.step0 * (pureState (ket V.v0) ⊗ₖ fpMatDecode p σFp) *
      (fpMatDecode p inp.step0)ᴴ
  have hdec : (((((2 : ℕ) ^ (2 * p) : ℤ) : ℝ))⁻¹ : ℝ) • fpMatDecode p M = M' := by
    dsimp only [M, M']
    rw [← hkron_dec, ← fpMatDecode_conjTranspose, fpMatDecode_mul, Matrix.smul_mul,
      fpMatDecode_mul, smul_smul]
    congr 1
    push_cast
    rw [two_mul, pow_add]
    field_simp [h2p.ne']
  let U0 : Matrix (VReg × MReg) (VReg × MReg) ℂ := V.step ⟨0, by decide⟩
  have hU0 : ‖U0‖ ≤ 1 := l2_opNorm_le_one_of_mem_unitaryGroup (V.step ⟨0, by decide⟩).property
  have hU0' : ‖fpMatDecode p inp.step0‖ ≤ 2 := by
    linarith [norm_sub_norm_le (fpMatDecode p inp.step0) U0, happrox.step0_approx]
  have hket_n : ‖pureState (ket V.v0)‖ ≤ 1 := by
    have hdiag : pureState (ket V.v0) =
        Matrix.diagonal fun v => if v = V.v0 then (1 : ℂ) else 0 := by
      ext v₁ v₂
      simp only [Matrix.diagonal_apply, pureState_apply, ket_apply]
      split_ifs <;> simp_all
    rw [hdiag, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun v => by
      by_cases hv : v = V.v0 <;> simp [hv]
  have hσ'n : ‖fpMatDecode p σFp‖ ≤ 2 := by linarith [norm_sub_norm_le (fpMatDecode p σFp) σ]
  have hk_le {B : Matrix MReg MReg ℂ} {b : ℝ} (hB : ‖B‖ ≤ b) : ‖pureState (ket V.v0) ⊗ₖ B‖ ≤ b :=
    (l2_opNorm_kronecker_le _ _).trans
      (by nlinarith [norm_nonneg (pureState (ket V.v0)), norm_nonneg B])
  have hdA : ‖pureState (ket V.v0) ⊗ₖ fpMatDecode p σFp - pureState (ket V.v0) ⊗ₖ σ‖ ≤ δσ := by
    rw [← Matrix.kronecker_sub]
    exact hk_le hσ_err
  have hconj := (l2_opNorm_conj_sub_le hU0 hU0' happrox.step0_approx (hk_le hσn) (hk_le hσ'n) hdA).2
  have hdiv : ‖fpMatDecode p (fpMatDiv ((2 : ℕ) ^ (2 * p) : ℤ) M) - M'‖ ≤
      2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p := by
    rw [← hdec]
    simpa only [Fintype.card_prod, Nat.cast_mul] using l2_opNorm_fpMatDiv_sub_le p hd M
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (fpMatDecode p (fpMatDiv ((2 : ℕ) ^ (2 * p) : ℤ) M)) M' (U0 * (pureState (ket V.v0) ⊗ₖ σ) * U0ᴴ)
  rw [qip3FpChannel1, qip3Channel1, fpMatDecode_partialTraceRight, ← partialTraceRight_sub]
  exact (l2_opNorm_partialTraceRight_le _).trans
    (mul_le_mul_of_nonneg_left (htri.trans ((add_le_add hdiv hconj).trans_eq (by ring)))
      (Nat.cast_nonneg _))

end FixedPointOps

/-! ### Computable Fixed-Point MMWU Loop and `Bool` Decider -/

section Solver

variable {VReg MReg : Type*} [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

/-- Accumulated fixed-point gain sums `(sum₁, sum₂)` at scale `2 ^ (-p)`. -/
structure QIP3FpAcc (VReg MReg : Type*) where
  /-- Accumulated primal gain sum on `VReg × MReg`. -/
  sum₁ : Matrix (VReg × MReg) (VReg × MReg) GaussianInt
  /-- Accumulated channel-input gain sum on `MReg`. -/
  sum₂ : Matrix MReg MReg GaussianInt

/-- All intermediate fixed-point matrices and scalar readouts computed in one MMWU round. -/
structure QIP3FpRound (VReg MReg : Type*) where
  /-- Scaled primal log-potential `round(ε • sum₁)` at scale `2 ^ (-p)`. -/
  logPot₁ : Matrix (VReg × MReg) (VReg × MReg) GaussianInt
  /-- Scaled channel-input log-potential `round(ε • sum₂)` at scale `2 ^ (-p)`. -/
  logPot₂ : Matrix MReg MReg GaussianInt
  /-- Approximate primal weight `fpExpTrunc p K logPot₁`. -/
  weight₁ : Matrix (VReg × MReg) (VReg × MReg) GaussianInt
  /-- Approximate channel-input weight `fpExpTrunc p K logPot₂`. -/
  weight₂ : Matrix MReg MReg GaussianInt
  /-- Normalized primal state estimate `fpTraceNormalize p weight₁`. -/
  xi : Matrix (VReg × MReg) (VReg × MReg) GaussianInt
  /-- Normalized channel-input state estimate `fpTraceNormalize p weight₂`. -/
  sigma : Matrix MReg MReg GaussianInt
  /-- Initial scaled marginal difference `round((Tr_M xi - Φ₁ sigma) / 2)`. -/
  signInit : Matrix VReg VReg GaussianInt
  /-- Final Newton–Schulz matrix-sign iterate `fpNewtonSchulzSign p m' signInit`. -/
  signFinal : Matrix VReg VReg GaussianInt
  /-- Contracted Hermitian separating observable `round((1 - 2^(-sShr)) • signFinal)`. -/
  signObs : Matrix VReg VReg GaussianInt
  /-- Scaled acceptance readout integer (`acceptEst = acceptInt / 2 ^ p`). -/
  acceptInt : ℤ
  /-- Scaled overlap readout integer (`traceNormEst = traceNormInt / 2 ^ p`). -/
  traceNormInt : ℤ

/-- Computable single-round evaluator of the fixed-point `QIP(3)` MMWU solver. -/
@[expose] def qip3FpEvalRound (inp : QIP3FixedPointInput VReg MReg) (c s : ℚ)
    (acc : QIP3FpAcc VReg MReg) : QIP3FpRound VReg MReg :=
  let p := qip3FpPrecision VReg MReg c s
  let K := qip3FpExpOrder VReg MReg c s
  let m' := qip3FpSignIters VReg c s
  let sShr := qip3FpShrinkBits c s
  let eps : ℚ := (c - s) ^ 2 / 2048
  let logPot₁ := fpMatDiv (eps.den : ℤ) (eps.num • acc.sum₁)
  let logPot₂ := fpMatDiv (eps.den : ℤ) (eps.num • acc.sum₂)
  let weight₁ := fpExpTrunc p K logPot₁
  let weight₂ := fpExpTrunc p K logPot₂
  let xi := fpTraceNormalize p weight₁
  let sigma := fpTraceNormalize p weight₂
  let diff := partialTraceRight xi - qip3FpChannel1 inp p sigma
  let signInit := fpMatDiv 2 diff
  let signFinal := fpNewtonSchulzSign p m' signInit
  let shrinkNum : ℤ := ((2 : ℕ) ^ sShr : ℤ) - 1
  let signObs := fpMatDiv ((2 : ℕ) ^ sShr : ℤ) (shrinkNum • signFinal)
  let qOp := qip3FpAcceptOp inp p
  let acceptInt := (qOp * xi).trace.re.tdiv ((2 : ℕ) ^ p : ℤ)
  let traceNormInt := (signObs * diff).trace.re.tdiv ((2 : ℕ) ^ p : ℤ)
  ⟨logPot₁, logPot₂, weight₁, weight₂, xi, sigma, signInit, signFinal, signObs,
    acceptInt, traceNormInt⟩

/-- Computable accumulator update for one round of the fixed-point `QIP(3)` MMWU solver. -/
@[expose] def qip3FpStepAcc (inp : QIP3FixedPointInput VReg MReg) (c s : ℚ)
    (acc : QIP3FpAcc VReg MReg) : QIP3FpAcc VReg MReg :=
  let p := qip3FpPrecision VReg MReg c s
  let r := qip3FpEvalRound inp c s acc
  if (r.acceptInt : ℚ) / (2 : ℚ) ^ p < (c + s) / 2 + (c - s) ^ 2 / 256 then
    ⟨acc.sum₁ + qip3FpAcceptOp inp p, acc.sum₂⟩
  else
    ⟨acc.sum₁ + -(r.signObs ⊗ₖ (1 : Matrix MReg MReg GaussianInt)),
      acc.sum₂ + qip3FpInitChannelAdjoint inp p r.signObs⟩

/-- Computable fixed-point MMWU gain accumulator after `t` rounds. -/
@[expose] def qip3FpAcc (inp : QIP3FixedPointInput VReg MReg) (c s : ℚ) (t : ℕ) :
    QIP3FpAcc VReg MReg :=
  (qip3FpStepAcc inp c s)^[t] ⟨0, 0⟩

/-- Computable fixed-point MMWU round record at round `t`. -/
@[expose] def qip3FpRound (inp : QIP3FixedPointInput VReg MReg) (c s : ℚ) (t : ℕ) :
    QIP3FpRound VReg MReg :=
  qip3FpEvalRound inp c s (qip3FpAcc inp c s t)

/-- Computable per-round acceptance check at round `t`. -/
@[expose] def qip3FpRoundAccepts (inp : QIP3FixedPointInput VReg MReg) (c s : ℚ) (t : ℕ) :
    Bool :=
  let p := qip3FpPrecision VReg MReg c s
  let r := qip3FpRound inp c s t
  decide (((c + s) / 2 + (c - s) ^ 2 / 256 : ℚ) ≤ (r.acceptInt : ℚ) / (2 : ℚ) ^ p ∧
    (r.traceNormInt : ℚ) / (2 : ℚ) ^ p ≤ (c - s) ^ 2 / 128)

/-- **Computable finite-precision `QIP(3)` MMWU decision procedure**: evaluates all
`qip3FpRounds VReg MReg c s` fixed-point rounds and returns `true` iff some round passes both
acceptance and marginal-consistency thresholds. -/
@[expose] def qip3FpDecides (inp : QIP3FixedPointInput VReg MReg) (c s : ℚ) : Bool :=
  (List.range (qip3FpRounds VReg MReg c s)).any (qip3FpRoundAccepts inp c s)

end Solver

/-! ### Decoded Trace, Perturbation Transfer, Separation, and Entry Bounds -/

section Correctness

variable {VReg MReg : Type*} [Fintype VReg] [DecidableEq VReg] [Fintype MReg] [DecidableEq MReg]

/-- Decoded complex `QIP3ApproxTrace` corresponding to the computable fixed-point solver. -/
@[expose] noncomputable def qip3FpTrace (inp : QIP3FixedPointInput VReg MReg) (c s : ℚ) :
    QIP3ApproxTrace VReg MReg where
  weight₁ t := fpMatDecode (qip3FpPrecision VReg MReg c s) (qip3FpRound inp c s t).weight₁
  weight₂ t := fpMatDecode (qip3FpPrecision VReg MReg c s) (qip3FpRound inp c s t).weight₂
  signObs t := fpMatDecode (qip3FpPrecision VReg MReg c s) (qip3FpRound inp c s t).signObs
  acceptEst t :=
    ((qip3FpRound inp c s t).acceptInt : ℝ) / (2 : ℝ) ^ qip3FpPrecision VReg MReg c s
  traceNormEst t :=
    ((qip3FpRound inp c s t).traceNormInt : ℝ) / (2 : ℝ) ^ qip3FpPrecision VReg MReg c s

private theorem qip3FpRoundAccepts_eq_true_iff (inp : QIP3FixedPointInput VReg MReg) (c s : ℚ)
    (t : ℕ) :
    qip3FpRoundAccepts inp c s t = true ↔
      (qip3FpTrace inp c s).acceptsAt (c : ℝ) (s : ℝ) t := by
  simp only [qip3FpRoundAccepts, decide_eq_true_eq, QIP3ApproxTrace.acceptsAt, qip3FpTrace]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private theorem qip3FpDecides_eq_true_iff (inp : QIP3FixedPointInput VReg MReg) (c s : ℚ) :
    qip3FpDecides inp c s = true ↔
      ∃ t < qip3FpRounds VReg MReg c s, (qip3FpTrace inp c s).acceptsAt (c : ℝ) (s : ℝ) t := by
  simp only [qip3FpDecides, List.any_eq_true, List.mem_range, qip3FpRoundAccepts_eq_true_iff]

private theorem qip3FpAcc_and_round_isHermitian (inp : QIP3FixedPointInput VReg MReg) (c s : ℚ) :
    ∀ t : ℕ,
      (qip3FpAcc inp c s t).sum₁.IsHermitian ∧ (qip3FpAcc inp c s t).sum₂.IsHermitian ∧
      (qip3FpRound inp c s t).logPot₁.IsHermitian ∧ (qip3FpRound inp c s t).logPot₂.IsHermitian ∧
      (qip3FpRound inp c s t).weight₁.IsHermitian ∧ (qip3FpRound inp c s t).weight₂.IsHermitian ∧
      (qip3FpRound inp c s t).signObs.IsHermitian := by
  have hround (acc : QIP3FpAcc VReg MReg) (h1 : acc.sum₁.IsHermitian) (h2 : acc.sum₂.IsHermitian) :
      let r := qip3FpEvalRound inp c s acc
      r.logPot₁.IsHermitian ∧ r.logPot₂.IsHermitian ∧
        r.weight₁.IsHermitian ∧ r.weight₂.IsHermitian ∧ r.signObs.IsHermitian := by
    dsimp only [qip3FpEvalRound]
    have hlp1 := isHermitian_fpMatDiv (((c - s) ^ 2 / 2048 : ℚ).den : ℤ)
      (isHermitian_zsmul (((c - s) ^ 2 / 2048 : ℚ).num) h1)
    have hlp2 := isHermitian_fpMatDiv (((c - s) ^ 2 / 2048 : ℚ).den : ℤ)
      (isHermitian_zsmul (((c - s) ^ 2 / 2048 : ℚ).num) h2)
    have hw1 := isHermitian_fpExpTrunc (qip3FpPrecision VReg MReg c s)
      (qip3FpExpOrder VReg MReg c s) hlp1
    have hw2 := isHermitian_fpExpTrunc (qip3FpPrecision VReg MReg c s)
      (qip3FpExpOrder VReg MReg c s) hlp2
    have hxi := isHermitian_fpTraceNormalize (qip3FpPrecision VReg MReg c s) hw1
    have hsig := isHermitian_fpTraceNormalize (qip3FpPrecision VReg MReg c s) hw2
    have hdiff := (isHermitian_partialTraceRight hxi).sub
      (isHermitian_qip3FpChannel1 inp (qip3FpPrecision VReg MReg c s) hsig)
    have hinit := isHermitian_fpMatDiv 2 hdiff
    have hfin := isHermitian_fpNewtonSchulzSign (qip3FpPrecision VReg MReg c s)
      (qip3FpSignIters VReg c s) hinit
    have hobs := isHermitian_fpMatDiv ((2 : ℕ) ^ qip3FpShrinkBits c s : ℤ)
      (isHermitian_zsmul (((2 : ℕ) ^ qip3FpShrinkBits c s : ℤ) - 1) hfin)
    exact ⟨hlp1, hlp2, hw1, hw2, hobs⟩
  have hacc : ∀ t, (qip3FpAcc inp c s t).sum₁.IsHermitian ∧
      (qip3FpAcc inp c s t).sum₂.IsHermitian := by
    intro t
    induction t with
    | zero => exact ⟨Matrix.isHermitian_zero, Matrix.isHermitian_zero⟩
    | succ t ih =>
        have hr := hround (qip3FpAcc inp c s t) ih.1 ih.2
        rw [qip3FpAcc, Function.iterate_succ_apply', ← qip3FpAcc]
        dsimp only [qip3FpStepAcc]
        split_ifs
        · exact ⟨ih.1.add (isHermitian_qip3FpAcceptOp inp _), ih.2⟩
        · refine ⟨ih.1.add (IsHermitian.neg ?_),
            ih.2.add (isHermitian_qip3FpInitChannelAdjoint inp _ hr.2.2.2.2)⟩
          rw [IsHermitian, conjTranspose_kronecker, hr.2.2.2.2.eq, conjTranspose_one]
  intro t
  obtain ⟨h1, h2⟩ := hacc t
  exact ⟨h1, h2, hround _ h1 h2⟩

private theorem l2_opNorm_isDensityMatrix_le_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {ρ : Matrix κ κ ℂ} (hρ : IsDensityMatrix ρ) : ‖ρ‖ ≤ 1 := by
  have htr : ρ.traceNorm = 1 := by
    have h := hρ.posSemidef.traceNorm_eq_trace_re
    rw [hρ.trace_eq_one, Complex.one_re] at h
    exact h
  exact (l2_opNorm_le_traceNorm ρ).trans htr.le

omit [DecidableEq VReg] [DecidableEq MReg] in
private theorem card_M_div_le_card_VM_div [Nonempty VReg] (p : ℕ) :
    2 * (Fintype.card MReg : ℝ) / (2 : ℝ) ^ p ≤
      2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p :=
  div_le_div_of_nonneg_right
    (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card MReg),
      Nat.one_le_cast (α := ℝ).mpr (Fintype.card_pos (α := VReg))])
    (by positivity)

omit [DecidableEq VReg] [DecidableEq MReg] in
private theorem one_le_sq_card_M [Nonempty MReg] : (1 : ℝ) ≤ (Fintype.card MReg : ℝ) ^ 2 :=
  one_le_pow₀ (Nat.one_le_cast (α := ℝ).mpr Fintype.card_pos)

private theorem qip3FpGain_props (inp : QIP3FixedPointInput VReg MReg)
    (V : QIPVerifier 3 VReg MReg) (c s : ℚ) {u : ℕ}
    (hYn : ‖(qip3FpTrace inp c s).signObs u‖ ≤ 1) :
    ((qip3FpTrace inp c s).gain₁ V c s u).IsHermitian ∧
      ((qip3FpTrace inp c s).gain₂ V c s u).IsHermitian ∧
      ‖(qip3FpTrace inp c s).gain₁ V c s u‖ ≤ 1 ∧
      ‖(qip3FpTrace inp c s).gain₂ V c s u‖ ≤ 1 := by
  have hYh : ((qip3FpTrace inp c s).signObs u).IsHermitian :=
    isHermitian_fpMatDecode _ (qip3FpAcc_and_round_isHermitian inp c s u).2.2.2.2.2.2
  dsimp only [QIP3ApproxTrace.gain₁, QIP3ApproxTrace.gain₂]
  split_ifs
  · exact ⟨isHermitian_qip3AcceptOp V, Matrix.isHermitian_zero,
      l2_opNorm_qip3AcceptOp_le_one V, by simp⟩
  · refine ⟨IsHermitian.neg ?_, isHermitian_qip3InitChannelAdjoint V hYh,
      (norm_neg _).trans_le ((Matrix.l2_opNorm_kronecker_one_le _).trans hYn),
      (l2_opNorm_qip3InitChannelAdjoint_le V _).trans hYn⟩
    rw [IsHermitian, conjTranspose_kronecker, hYh.eq, conjTranspose_one]

private theorem qip3FpAcc_approx (inp : QIP3FixedPointInput VReg MReg)
    (V : QIPVerifier 3 VReg MReg) {c s : ℚ}
    (happrox : inp.Approximates V (qip3FpPrecision VReg MReg c s)
      (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) /
        (2 : ℝ) ^ qip3FpPrecision VReg MReg c s))
    (hδ1 : 2 * (Fintype.card VReg * Fintype.card MReg : ℝ) /
      (2 : ℝ) ^ qip3FpPrecision VReg MReg c s ≤ 1) :
    let p := qip3FpPrecision VReg MReg c s
    let δV := 2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p
    ∀ t : ℕ,
      (∀ u < t, ‖(qip3FpTrace inp c s).signObs u‖ ≤ 1) →
      ‖fpMatDecode p (qip3FpAcc inp c s t).sum₁ -
          ∑ u ∈ range t, (qip3FpTrace inp c s).gain₁ V (c : ℝ) (s : ℝ) u‖ ≤ (t : ℝ) * (6 * δV) ∧
      ‖fpMatDecode p (qip3FpAcc inp c s t).sum₂ -
          ∑ u ∈ range t, (qip3FpTrace inp c s).gain₂ V (c : ℝ) (s : ℝ) u‖ ≤ (t : ℝ) * (6 * δV)
  | 0, _ => by simp [qip3FpAcc]
  | t + 1, hobs => by
      set p := qip3FpPrecision VReg MReg c s
      set δV := 2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p
      have hδ0 : 0 ≤ δV := by positivity
      obtain ⟨ih1, ih2⟩ :=
        qip3FpAcc_approx inp V happrox hδ1 t (fun u hu => hobs u (Nat.lt_succ_of_lt hu))
      rw [qip3FpAcc, Function.iterate_succ_apply', ← qip3FpAcc,
        Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
      set tr := qip3FpTrace inp c s
      set a := qip3FpAcc inp c s t
      set r := qip3FpEvalRound inp c s a
      change ‖fpMatDecode p a.sum₁ - ∑ u ∈ range t, tr.gain₁ V c s u‖ ≤ (t : ℝ) * (6 * δV) at ih1
      change ‖fpMatDecode p a.sum₂ - ∑ u ∈ range t, tr.gain₂ V c s u‖ ≤ (t : ℝ) * (6 * δV) at ih2
      have hcond : ((r.acceptInt : ℚ) / (2 : ℚ) ^ p < (c + s) / 2 + (c - s) ^ 2 / 256) ↔
          ((r.acceptInt : ℝ) / (2 : ℝ) ^ p <
            ((c : ℝ) + (s : ℝ)) / 2 + ((c : ℝ) - (s : ℝ)) ^ 2 / 256) :=
        ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
      have hQ := l2_opNorm_qip3FpAcceptOp_sub_le happrox hδ1
      have hAdj : ‖fpMatDecode p (qip3FpInitChannelAdjoint inp p r.signObs) -
          qip3InitChannelAdjoint V (tr.signObs t)‖ ≤
          2 * (Fintype.card MReg : ℝ) / (2 : ℝ) ^ p + 5 * δV :=
        l2_opNorm_qip3FpInitChannelAdjoint_sub_le happrox hδ1 (hobs t (Nat.lt_succ_self t))
      have : Nonempty VReg := ⟨V.v0⟩
      have hdM : 2 * (Fintype.card MReg : ℝ) / (2 : ℝ) ^ p ≤ δV :=
        card_M_div_le_card_VM_div (VReg := VReg) (MReg := MReg) p
      by_cases h1 : (r.acceptInt : ℚ) / (2 : ℚ) ^ p < (c + s) / 2 + (c - s) ^ 2 / 256
      · have h2 := hcond.mp h1
        rw [show qip3FpStepAcc inp c s a = ⟨a.sum₁ + qip3FpAcceptOp inp p, a.sum₂⟩ by
              simp only [qip3FpStepAcc, h1, ↓reduceIte, p, r],
          show tr.gain₁ V c s t = qip3AcceptOp V by
            simp only [QIP3ApproxTrace.gain₁, tr, qip3FpTrace, qip3FpRound, h2, ↓reduceIte,
              p, a, r],
          show tr.gain₂ V c s t = 0 by
            simp only [QIP3ApproxTrace.gain₂, tr, qip3FpTrace, qip3FpRound, h2, ↓reduceIte,
              p, a, r], add_zero]
        refine ⟨?_, by linarith⟩
        rw [fpMatDecode_add, add_sub_add_comm]
        linarith [norm_add_le (fpMatDecode p a.sum₁ - ∑ u ∈ range t, tr.gain₁ V c s u)
          (fpMatDecode p (qip3FpAcceptOp inp p) - qip3AcceptOp V)]
      · have h2 := mt hcond.mpr h1
        rw [show qip3FpStepAcc inp c s a = ⟨a.sum₁ + -(r.signObs ⊗ₖ 1),
              a.sum₂ + qip3FpInitChannelAdjoint inp p r.signObs⟩ by
              simp only [qip3FpStepAcc, h1, ↓reduceIte, p, r],
          show tr.gain₁ V c s t = -(tr.signObs t ⊗ₖ 1) by
            simp only [QIP3ApproxTrace.gain₁, tr, qip3FpTrace, qip3FpRound, h2, ↓reduceIte,
              p, a, r],
          show tr.gain₂ V c s t = qip3InitChannelAdjoint V (tr.signObs t) by
            simp only [QIP3ApproxTrace.gain₂, tr, qip3FpTrace, qip3FpRound, h2, ↓reduceIte,
              p, a, r]]
        refine ⟨?_, ?_⟩
        · rw [fpMatDecode_add, fpMatDecode_neg, fpMatDecode_kronecker_one,
            show fpMatDecode p r.signObs = tr.signObs t from rfl, add_sub_add_right_eq_sub]
          linarith
        · rw [fpMatDecode_add, add_sub_add_comm]
          linarith [norm_add_le (fpMatDecode p a.sum₂ - ∑ u ∈ range t, tr.gain₂ V c s u)
            (fpMatDecode p (qip3FpInitChannelAdjoint inp p r.signObs) -
              qip3InitChannelAdjoint V (tr.signObs t))]

omit [DecidableEq VReg] [DecidableEq MReg] in
private theorem qip3FpExp_approx {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : Matrix κ κ GaussianInt} {S_ex : Matrix κ κ ℂ} {c s : ℚ} {p K R t : ℕ}
    {δV ηT : ℝ} (hsc : s < c) (ht : t < qip3FpRounds VReg MReg c s)
    (hcard : 2 * (Fintype.card κ : ℝ) / (2 : ℝ) ^ p ≤ δV)
    (hS : ‖fpMatDecode p S - S_ex‖ ≤ (t : ℝ) * (6 * δV))
    (hHex : ‖(((c : ℝ) - (s : ℝ)) ^ 2 / 2048) • S_ex‖ ≤ (R : ℝ))
    (hR : ((c : ℝ) - (s : ℝ)) ^ 2 / 2048 * (qip3FpRounds VReg MReg c s : ℝ) ≤ (R : ℝ))
    (hsmall : (6 * (R : ℝ) + 1) * δV ≤ 1)
    (hbound : ((K : ℝ) + 6 * (R : ℝ) + 1) * δV * Real.exp ((R : ℝ) + 1) ≤ ηT / 2) :
    let eps : ℚ := (c - s) ^ 2 / 2048
    let H := fpMatDiv (eps.den : ℤ) (eps.num • S)
    ‖fpMatDecode p H‖ ≤ (R : ℝ) + 1 ∧
      ‖fpMatDecode p (fpExpTrunc p K H) -
        expTrunc K ((((c : ℝ) - (s : ℝ)) ^ 2 / 2048) • S_ex)‖ ≤ ηT / 2 := by
  intro eps H
  have hε0 : (0 : ℝ) < ((c : ℝ) - (s : ℝ)) ^ 2 / 2048 := by
    have : 0 < (c : ℝ) - (s : ℝ) := by exact_mod_cast sub_pos.mpr hsc
    positivity
  have hden : (0 : ℤ) < (eps.den : ℤ) := Int.natCast_pos.mpr eps.pos
  have heps_eq : (((eps.den : ℤ) : ℝ)⁻¹ : ℝ) * (eps.num : ℝ) = ((c : ℝ) - (s : ℝ)) ^ 2 / 2048 := by
    have h1 : (eps : ℝ) = ((c : ℝ) - (s : ℝ)) ^ 2 / 2048 := by
      dsimp only [eps]
      push_cast
      rfl
    rw [← h1, Rat.cast_def, inv_mul_eq_div, Int.cast_natCast]
  have hdiv : ‖fpMatDecode p H - (((c : ℝ) - (s : ℝ)) ^ 2 / 2048) • fpMatDecode p S‖ ≤ δV := by
    have h := l2_opNorm_fpMatDiv_sub_le p hden (eps.num • S)
    rw [fpMatDecode_zsmul, smul_smul, heps_eq] at h
    exact h.trans hcard
  have hprop : ‖(((c : ℝ) - (s : ℝ)) ^ 2 / 2048) • fpMatDecode p S -
      (((c : ℝ) - (s : ℝ)) ^ 2 / 2048) • S_ex‖ ≤ 6 * (R : ℝ) * δV := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
    have hεt : (((c : ℝ) - (s : ℝ)) ^ 2 / 2048) * (t : ℝ) ≤ (R : ℝ) :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht.le) hε0.le).trans hR
    have hδ0 : 0 ≤ δV := (div_nonneg (by positivity) (by positivity)).trans hcard
    calc (((c : ℝ) - (s : ℝ)) ^ 2 / 2048) * ‖fpMatDecode p S - S_ex‖
        ≤ (((c : ℝ) - (s : ℝ)) ^ 2 / 2048) * ((t : ℝ) * (6 * δV)) :=
          mul_le_mul_of_nonneg_left hS hε0.le
      _ = ((((c : ℝ) - (s : ℝ)) ^ 2 / 2048) * (t : ℝ)) * (6 * δV) := by ring
      _ ≤ (R : ℝ) * (6 * δV) := mul_le_mul_of_nonneg_right hεt (by positivity)
      _ = 6 * (R : ℝ) * δV := by ring
  have hHerr : ‖fpMatDecode p H - (((c : ℝ) - (s : ℝ)) ^ 2 / 2048) • S_ex‖ ≤
      (6 * (R : ℝ) + 1) * δV := by
    have htri := norm_sub_le_norm_sub_add_norm_sub (fpMatDecode p H)
      ((((c : ℝ) - (s : ℝ)) ^ 2 / 2048) • fpMatDecode p S)
      ((((c : ℝ) - (s : ℝ)) ^ 2 / 2048) • S_ex)
    linarith
  have hHn : ‖fpMatDecode p H‖ ≤ (R : ℝ) + 1 := by
    linarith [norm_sub_norm_le (fpMatDecode p H) ((((c : ℝ) - (s : ℝ)) ^ 2 / 2048) • S_ex)]
  have hexp_fp : ‖fpMatDecode p (fpExpTrunc p K H) - expTrunc K (fpMatDecode p H)‖ ≤
      (K : ℝ) * δV * Real.exp ((R : ℝ) + 1) :=
    (l2_opNorm_fpExpTrunc_sub_le p K hHn).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg K)) (Real.exp_nonneg _))
  have hlip := (l2_opNorm_expTrunc_sub_expTrunc_le K (by linarith : ‖_‖ ≤ (R : ℝ) + 1) hHn).trans
    (mul_le_mul_of_nonneg_right hHerr (Real.exp_nonneg _))
  have htri := norm_sub_le_norm_sub_add_norm_sub (fpMatDecode p (fpExpTrunc p K H))
    (expTrunc K (fpMatDecode p H)) (expTrunc K ((((c : ℝ) - (s : ℝ)) ^ 2 / 2048) • S_ex))
  exact ⟨hHn, by linarith⟩

private theorem qip3FpDiff_approx (inp : QIP3FixedPointInput VReg MReg)
    (V : QIPVerifier 3 VReg MReg) {c s : ℚ}
    (happrox : inp.Approximates V (qip3FpPrecision VReg MReg c s)
      (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) /
        (2 : ℝ) ^ qip3FpPrecision VReg MReg c s))
    (hδ1 : 2 * (Fintype.card VReg * Fintype.card MReg : ℝ) /
      (2 : ℝ) ^ qip3FpPrecision VReg MReg c s ≤ 1)
    {t : ℕ}
    (hW1_pd : ((qip3FpTrace inp c s).weight₁ t).PosDef)
    (hW2_pd : ((qip3FpTrace inp c s).weight₂ t).PosDef) :
    let p := qip3FpPrecision VReg MReg c s
    let δV : ℝ := 2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p
    let r := qip3FpRound inp c s t
    let ξ := traceNormalize ((qip3FpTrace inp c s).weight₁ t)
    let σ := traceNormalize ((qip3FpTrace inp c s).weight₂ t)
    ‖fpMatDecode p r.xi - ξ‖ ≤ δV ∧ ‖fpMatDecode p r.sigma - σ‖ ≤ δV ∧
      ‖fpMatDecode p (partialTraceRight r.xi - qip3FpChannel1 inp p r.sigma) -
        (partialTraceRight ξ - qip3Channel1 V σ)‖ ≤ 9 * (Fintype.card MReg : ℝ) * δV := by
  intro p δV r ξ σ
  have : Nonempty VReg := ⟨V.v0⟩
  have : Nonempty (VReg × MReg) := ⟨(V.v0, V.m0)⟩
  have : Nonempty MReg := ⟨V.m0⟩
  have hσ_dm : IsDensityMatrix σ :=
    ⟨posSemidef_traceNormalize hW2_pd.posSemidef, trace_traceNormalize hW2_pd⟩
  have hξ_err : ‖fpMatDecode p r.xi - ξ‖ ≤ δV := by
    simpa only [r, ξ, qip3FpRound, qip3FpEvalRound, qip3FpTrace, Fintype.card_prod, Nat.cast_mul]
      using l2_opNorm_fpTraceNormalize_sub_le p (re_trace_pos_of_posDef hW1_pd)
  have hdM : 2 * (Fintype.card MReg : ℝ) / (2 : ℝ) ^ p ≤ δV :=
    card_M_div_le_card_VM_div (VReg := VReg) (MReg := MReg) p
  have hσ_err : ‖fpMatDecode p r.sigma - σ‖ ≤ δV :=
    (l2_opNorm_fpTraceNormalize_sub_le p (re_trace_pos_of_posDef hW2_pd)).trans hdM
  have hpt : ‖partialTraceRight (fpMatDecode p r.xi) - partialTraceRight ξ‖ ≤
      (Fintype.card MReg : ℝ) * δV := by
    rw [← partialTraceRight_sub]
    exact (l2_opNorm_partialTraceRight_le _).trans
      (mul_le_mul_of_nonneg_left hξ_err (Nat.cast_nonneg _))
  have hch := l2_opNorm_qip3FpChannel1_sub_le happrox hδ1
    (l2_opNorm_isDensityMatrix_le_one hσ_dm) hσ_err hδ1
  refine ⟨hξ_err, hσ_err, ?_⟩
  rw [fpMatDecode_sub, fpMatDecode_partialTraceRight, sub_sub_sub_comm]
  have htri := norm_sub_le (partialTraceRight (fpMatDecode p r.xi) - partialTraceRight ξ)
    (fpMatDecode p (qip3FpChannel1 inp p r.sigma) - qip3Channel1 V σ)
  have h8 : (Fintype.card MReg : ℝ) * (δV + 5 * δV + 2 * δV) =
      8 * (Fintype.card MReg : ℝ) * δV := by ring
  linarith

omit [DecidableEq VReg] [DecidableEq MReg] in
private theorem qip3FpSignErr_le [Nonempty VReg] [Nonempty MReg] {c s : ℚ} (hsc : s < c) :
    let p := qip3FpPrecision VReg MReg c s
    let m' := qip3FpSignIters VReg c s
    let sShr := qip3FpShrinkBits c s
    (5 : ℝ) ^ m' *
        (12 * (Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ) ^ 2 / (2 : ℝ) ^ p) +
      ((5 : ℝ) ^ m' - 1) / 4 * (2 * (Fintype.card VReg : ℝ) / (2 : ℝ) ^ p) ≤
      ((2 : ℝ) ^ sShr)⁻¹ / 4 := by
  intro p m' sShr
  have hρ_bd := (qip3FpPrecision_sign_bounds VReg MReg hsc).2.1
  have h5m : (1 : ℝ) ≤ (5 : ℝ) ^ m' := one_le_pow₀ (by norm_num)
  have hm1 : (1 : ℝ) ≤ (Fintype.card MReg : ℝ) ^ 2 := one_le_sq_card_M (MReg := MReg)
  have hρ_le : 2 * (Fintype.card VReg : ℝ) / (2 : ℝ) ^ p ≤
      12 * (Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ) ^ 2 / (2 : ℝ) ^ p :=
    div_le_div_of_nonneg_right
      (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card VReg)]) (by positivity)
  exact (by nlinarith [show (0 : ℝ) ≤ 2 * (Fintype.card VReg : ℝ) / (2 : ℝ) ^ p by positivity] :
    _ ≤ 2 * (5 : ℝ) ^ m' *
      (12 * (Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ) ^ 2 / (2 : ℝ) ^ p)).trans hρ_bd

omit [DecidableEq MReg] in
private theorem qip3FpSignInit_approx {p : ℕ} {A_fp : Matrix VReg VReg GaussianInt}
    {Δ : Matrix VReg VReg ℂ} [Nonempty MReg]
    (hΔ : ‖fpMatDecode p A_fp - Δ‖ ≤
      9 * (Fintype.card MReg : ℝ) *
        (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p)) :
    ‖fpMatDecode p (fpMatDiv 2 A_fp) - (2 : ℝ)⁻¹ • Δ‖ ≤
      12 * (Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ) ^ 2 / (2 : ℝ) ^ p := by
  have hm1 : (1 : ℝ) ≤ (Fintype.card MReg : ℝ) ^ 2 := one_le_sq_card_M (MReg := MReg)
  have hdiv : ‖fpMatDecode p (fpMatDiv 2 A_fp) - (2 : ℝ)⁻¹ • fpMatDecode p A_fp‖ ≤
      2 * (Fintype.card VReg : ℝ) / (2 : ℝ) ^ p := by
    simpa only [Int.cast_ofNat] using l2_opNorm_fpMatDiv_sub_le p (by norm_num : (0 : ℤ) < 2) A_fp
  have hsc : ‖(2 : ℝ)⁻¹ • fpMatDecode p A_fp - (2 : ℝ)⁻¹ • Δ‖ ≤
      9 * (Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ) ^ 2 / (2 : ℝ) ^ p := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    refine (mul_le_mul_of_nonneg_left hΔ (by norm_num)).trans_eq ?_
    ring
  have hdv : 2 * (Fintype.card VReg : ℝ) / (2 : ℝ) ^ p ≤
      3 * (Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ) ^ 2 / (2 : ℝ) ^ p :=
    div_le_div_of_nonneg_right
      (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card VReg)]) (by positivity)
  have htri := norm_sub_le_norm_sub_add_norm_sub (fpMatDecode p (fpMatDiv 2 A_fp))
    ((2 : ℝ)⁻¹ • fpMatDecode p A_fp) ((2 : ℝ)⁻¹ • Δ)
  have hsum : 3 * (Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ) ^ 2 / (2 : ℝ) ^ p +
      9 * (Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ) ^ 2 / (2 : ℝ) ^ p =
      12 * (Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ) ^ 2 / (2 : ℝ) ^ p := by ring
  linarith

private theorem qip3FpSignObs_props {Z : Matrix VReg VReg GaussianInt}
    {X : Matrix VReg VReg ℂ} {p sShr : ℕ} {ρ_out : ℝ}
    (hXn : ‖X‖ ≤ 1) (hZX : ‖fpMatDecode p Z - X‖ ≤ ρ_out)
    (hρ_bd : ρ_out ≤ ((2 : ℝ) ^ sShr)⁻¹ / 4)
    (hdiv_bd : 2 * (Fintype.card VReg : ℝ) / (2 : ℝ) ^ p ≤ ((2 : ℝ) ^ sShr)⁻¹ / 4) :
    let shrinkNum : ℤ := ((2 : ℕ) ^ sShr : ℤ) - 1
    let Y := fpMatDiv ((2 : ℕ) ^ sShr : ℤ) (shrinkNum • Z)
    ‖fpMatDecode p Y‖ ≤ 1 ∧
      ‖fpMatDecode p Y - fpMatDecode p Z‖ ≤ (11 / 4 : ℝ) * ((2 : ℝ) ^ sShr)⁻¹ := by
  intro shrinkNum Y
  have h2s : (0 : ℝ) < (2 : ℝ) ^ sShr := by positivity
  have hinv_le1 : ((2 : ℝ) ^ sShr)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have hZn : ‖fpMatDecode p Z‖ ≤ 1 + ρ_out := by linarith [norm_sub_norm_le (fpMatDecode p Z) X]
  have hdiv : ‖fpMatDecode p Y - (1 - ((2 : ℝ) ^ sShr)⁻¹) • fpMatDecode p Z‖ ≤
      ((2 : ℝ) ^ sShr)⁻¹ / 4 := by
    have h := l2_opNorm_fpMatDiv_sub_le p (by positivity : (0 : ℤ) < ((2 : ℕ) ^ sShr : ℤ))
      (shrinkNum • Z)
    have hsc : (((((2 : ℕ) ^ sShr : ℤ) : ℝ))⁻¹ : ℝ) * (shrinkNum : ℝ) =
        1 - ((2 : ℝ) ^ sShr)⁻¹ := by
      dsimp only [shrinkNum]
      push_cast
      field_simp [h2s.ne']
    rw [fpMatDecode_zsmul, smul_smul, hsc] at h
    exact h.trans hdiv_bd
  have hscaled_n : ‖(1 - ((2 : ℝ) ^ sShr)⁻¹) • fpMatDecode p Z‖ ≤
      (1 - ((2 : ℝ) ^ sShr)⁻¹) * (1 + ρ_out) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left hZn (by linarith)
  have hshift : ‖(1 - ((2 : ℝ) ^ sShr)⁻¹) • fpMatDecode p Z - fpMatDecode p Z‖ ≤
      ((2 : ℝ) ^ sShr)⁻¹ * (1 + ρ_out) := by
    have heq : (1 - ((2 : ℝ) ^ sShr)⁻¹) • fpMatDecode p Z - fpMatDecode p Z =
        (-((2 : ℝ) ^ sShr)⁻¹) • fpMatDecode p Z := by
      rw [sub_smul, one_smul, neg_smul]
      abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (inv_nonneg.mpr h2s.le)]
    exact mul_le_mul_of_nonneg_left hZn (inv_nonneg.mpr h2s.le)
  have hρ0 : 0 ≤ ρ_out := (norm_nonneg _).trans hZX
  have h1 := norm_sub_norm_le (fpMatDecode p Y) ((1 - ((2 : ℝ) ^ sShr)⁻¹) • fpMatDecode p Z)
  have htri := norm_sub_le_norm_sub_add_norm_sub (fpMatDecode p Y)
    ((1 - ((2 : ℝ) ^ sShr)⁻¹) • fpMatDecode p Z) (fpMatDecode p Z)
  exact ⟨by nlinarith [inv_pos.mpr h2s], by nlinarith [inv_pos.mpr h2s]⟩

private theorem qip3FpSignStep_inv (inp : QIP3FixedPointInput VReg MReg)
    (V : QIPVerifier 3 VReg MReg) {c s : ℚ} (hsc : s < c)
    (happrox : inp.Approximates V (qip3FpPrecision VReg MReg c s)
      (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) /
        (2 : ℝ) ^ qip3FpPrecision VReg MReg c s))
    {t : ℕ}
    (hW1_pd : ((qip3FpTrace inp c s).weight₁ t).PosDef)
    (hW2_pd : ((qip3FpTrace inp c s).weight₂ t).PosDef) :
    let p := qip3FpPrecision VReg MReg c s
    let m' := qip3FpSignIters VReg c s
    let sShr := qip3FpShrinkBits c s
    let r := qip3FpRound inp c s t
    let Δ := partialTraceRight (traceNormalize ((qip3FpTrace inp c s).weight₁ t)) -
      qip3Channel1 V (traceNormalize ((qip3FpTrace inp c s).weight₂ t))
    ‖fpMatDecode p r.signInit - (2 : ℝ)⁻¹ • Δ‖ ≤
        12 * (Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ) ^ 2 / (2 : ℝ) ^ p ∧
      (∀ j ≤ m', ‖fpMatDecode p ((fpNewtonSchulzStep p)^[j] r.signInit)‖ ≤ 2) ∧
      ‖(qip3FpTrace inp c s).signObs t‖ ≤ 1 ∧
      ‖(qip3FpTrace inp c s).signObs t - fpMatDecode p r.signFinal‖ ≤
        (11 / 4 : ℝ) * ((2 : ℝ) ^ sShr)⁻¹ := by
  intro p m' sShr r Δ
  have : Nonempty VReg := ⟨V.v0⟩
  have : Nonempty MReg := ⟨V.m0⟩
  let ρ0 : ℝ := 12 * (Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ) ^ 2 / (2 : ℝ) ^ p
  let ρs : ℝ := 2 * (Fintype.card VReg : ℝ) / (2 : ℝ) ^ p
  have hδ1 := (qip3FpPrecision_exp_bounds VReg MReg hsc).1
  have hdiv_bd := (qip3FpPrecision_sign_bounds VReg MReg hsc).1
  have hρ_out_le : (5 : ℝ) ^ m' * ρ0 + ((5 : ℝ) ^ m' - 1) / 4 * ρs ≤ ((2 : ℝ) ^ sShr)⁻¹ / 4 :=
    qip3FpSignErr_le (VReg := VReg) (MReg := MReg) hsc
  obtain ⟨_, _, hΔ_err⟩ := qip3FpDiff_approx inp V happrox hδ1 hW1_pd hW2_pd
  have hξ_dm : IsDensityMatrix (traceNormalize ((qip3FpTrace inp c s).weight₁ t)) :=
    ⟨posSemidef_traceNormalize hW1_pd.posSemidef, trace_traceNormalize hW1_pd⟩
  have hσ_dm : IsDensityMatrix (traceNormalize ((qip3FpTrace inp c s).weight₂ t)) :=
    ⟨posSemidef_traceNormalize hW2_pd.posSemidef, trace_traceNormalize hW2_pd⟩
  have hAh : ((2 : ℝ)⁻¹ • Δ).IsHermitian :=
    (hξ_dm.partialTraceRight.posSemidef.isHermitian.sub
      (isDensityMatrix_qip3Channel1 V hσ_dm).posSemidef.isHermitian).smul (IsSelfAdjoint.all _)
  have hAn : ‖(2 : ℝ)⁻¹ • Δ‖ ≤ 1 := by
    have htd := traceDistance_le_one hξ_dm.partialTraceRight (isDensityMatrix_qip3Channel1 V hσ_dm)
    rw [traceDistance] at htd
    refine (l2_opNorm_le_traceNorm _).trans ?_
    rw [show (2 : ℝ)⁻¹ • Δ = ((2⁻¹ : ℝ) : ℂ) • Δ by rfl, traceNorm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    linarith
  have hZ0 : ‖fpMatDecode p r.signInit - (2 : ℝ)⁻¹ • Δ‖ ≤ ρ0 := qip3FpSignInit_approx hΔ_err
  have hinv_le1 : ((2 : ℝ) ^ sShr)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  set Zseq : ℕ → Matrix VReg VReg ℂ :=
    fun i => fpMatDecode p ((fpNewtonSchulzStep p)^[i] r.signInit)
  have hZstep : ∀ j < m', ‖Zseq (j + 1) - newtonSchulzStep (Zseq j)‖ ≤ ρs := fun j _ => by
    dsimp only [Zseq]
    rw [Function.iterate_succ_apply']
    exact l2_opNorm_fpNewtonSchulzStep_sub_le p _
  have hsm {j : ℕ} (hj : j ≤ m') : (5 : ℝ) ^ j * ρ0 + ((5 : ℝ) ^ j - 1) / 4 * ρs ≤ 1 := by
    have h5j : (5 : ℝ) ^ j ≤ (5 : ℝ) ^ m' := pow_le_pow_right₀ (by norm_num) hj
    nlinarith [show (0 : ℝ) ≤ ρ0 by positivity, show (0 : ℝ) ≤ ρs by positivity]
  have hZj : ∀ j ≤ m', ‖Zseq j‖ ≤ 2 := fun j hj => by
    have hns := l2_opNorm_perturbed_newtonSchulz_le (Z := Zseq) hAh hAn hZ0
      (fun i hi => hZstep i (hi.trans_le hj)) (hsm hj)
    linarith [norm_sub_norm_le (Zseq j) (newtonSchulzSign j ((2 : ℝ)⁻¹ • Δ)),
      l2_opNorm_newtonSchulzSign_le_one j hAh hAn, hsm hj]
  have hns_f : ‖fpMatDecode p r.signFinal - newtonSchulzSign m' ((2 : ℝ)⁻¹ • Δ)‖ ≤
      (5 : ℝ) ^ m' * ρ0 + ((5 : ℝ) ^ m' - 1) / 4 * ρs :=
    l2_opNorm_perturbed_newtonSchulz_le (Z := Zseq) hAh hAn hZ0 hZstep (hsm le_rfl)
  have hobs := qip3FpSignObs_props (Z := r.signFinal) (p := p) (sShr := sShr)
    (l2_opNorm_newtonSchulzSign_le_one m' hAh hAn) hns_f hρ_out_le hdiv_bd
  exact ⟨hZ0, hZj, hobs.1, hobs.2⟩

private theorem abs_tdiv_trace_approx {κ : Type*} [Fintype κ]
    {p : ℕ} {A B : Matrix κ κ GaussianInt} {M : Matrix κ κ ℂ} {E : ℝ}
    (hop : |(fpMatDecode p A * fpMatDecode p B).trace.re - M.trace.re| ≤ E / (2 : ℝ) ^ p) :
    |(((A * B).trace.re.tdiv ((2 : ℕ) ^ p : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ p - M.trace.re| ≤
      (E + 1) / (2 : ℝ) ^ p := by
  have hrd := abs_tdiv_trace_sub_le p A B
  have htri := abs_sub_le
    ((((A * B).trace.re.tdiv ((2 : ℕ) ^ p : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ p)
    (fpMatDecode p A * fpMatDecode p B).trace.re M.trace.re
  have hsum : (E + 1) / (2 : ℝ) ^ p = 1 / (2 : ℝ) ^ p + E / (2 : ℝ) ^ p := by ring
  linarith

private theorem qip3FpAcceptEst_approx (inp : QIP3FixedPointInput VReg MReg)
    (V : QIPVerifier 3 VReg MReg) {c s : ℚ}
    (happrox : inp.Approximates V (qip3FpPrecision VReg MReg c s)
      (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) /
        (2 : ℝ) ^ qip3FpPrecision VReg MReg c s))
    (hδ1 : 2 * (Fintype.card VReg * Fintype.card MReg : ℝ) /
      (2 : ℝ) ^ qip3FpPrecision VReg MReg c s ≤ 1)
    {t : ℕ}
    (hW1_pd : ((qip3FpTrace inp c s).weight₁ t).PosDef)
    (hW2_pd : ((qip3FpTrace inp c s).weight₂ t).PosDef) :
    let p := qip3FpPrecision VReg MReg c s
    |(qip3FpTrace inp c s).acceptEst t -
        (qip3AcceptOp V * traceNormalize ((qip3FpTrace inp c s).weight₁ t)).trace.re| ≤
      (26 * ((Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ)) ^ 2 + 1) / (2 : ℝ) ^ p := by
  intro p
  have : Nonempty (VReg × MReg) := ⟨(V.v0, V.m0)⟩
  obtain ⟨hξ_err, _, _⟩ := qip3FpDiff_approx inp V happrox hδ1 hW1_pd hW2_pd
  have hξ_dm : IsDensityMatrix (traceNormalize ((qip3FpTrace inp c s).weight₁ t)) :=
    ⟨posSemidef_traceNormalize hW1_pd.posSemidef, trace_traceNormalize hW1_pd⟩
  have hξ'n : ‖fpMatDecode p (qip3FpRound inp c s t).xi‖ ≤ 2 := by
    linarith [norm_sub_norm_le (fpMatDecode p (qip3FpRound inp c s t).xi)
      (traceNormalize ((qip3FpTrace inp c s).weight₁ t)), l2_opNorm_isDensityMatrix_le_one hξ_dm]
  have hQ_err : ‖fpMatDecode p (qip3FpAcceptOp inp p) - qip3AcceptOp V‖ ≤
      6 * (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p) := by
    linarith [l2_opNorm_qip3FpAcceptOp_sub_le happrox hδ1]
  have hnm : ‖fpMatDecode p (qip3FpAcceptOp inp p) * fpMatDecode p (qip3FpRound inp c s t).xi -
      qip3AcceptOp V * traceNormalize ((qip3FpTrace inp c s).weight₁ t)‖ ≤
      13 * (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p) := by
    have hsplit : fpMatDecode p (qip3FpAcceptOp inp p) * fpMatDecode p (qip3FpRound inp c s t).xi -
        qip3AcceptOp V * traceNormalize ((qip3FpTrace inp c s).weight₁ t) =
        (fpMatDecode p (qip3FpAcceptOp inp p) - qip3AcceptOp V) *
          fpMatDecode p (qip3FpRound inp c s t).xi +
          qip3AcceptOp V * (fpMatDecode p (qip3FpRound inp c s t).xi -
            traceNormalize ((qip3FpTrace inp c s).weight₁ t)) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]
      abel
    have h1 := (norm_mul_le (fpMatDecode p (qip3FpAcceptOp inp p) - qip3AcceptOp V)
      (fpMatDecode p (qip3FpRound inp c s t).xi)).trans
      (mul_le_mul hQ_err hξ'n (norm_nonneg _) (by positivity))
    have h2 := (norm_mul_le (qip3AcceptOp V) (fpMatDecode p (qip3FpRound inp c s t).xi -
      traceNormalize ((qip3FpTrace inp c s).weight₁ t))).trans
      (mul_le_mul (l2_opNorm_qip3AcceptOp_le_one V) hξ_err (norm_nonneg _) zero_le_one)
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  refine abs_tdiv_trace_approx (A := qip3FpAcceptOp inp p) (B := (qip3FpRound inp c s t).xi) ?_
  have htr := abs_re_trace_le_card_mul_l2_opNorm
    (fpMatDecode p (qip3FpAcceptOp inp p) * fpMatDecode p (qip3FpRound inp c s t).xi -
      qip3AcceptOp V * traceNormalize ((qip3FpTrace inp c s).weight₁ t))
  rw [Matrix.trace_sub, Complex.sub_re, Fintype.card_prod, Nat.cast_mul] at htr
  exact htr.trans ((mul_le_mul_of_nonneg_left hnm (by positivity)).trans_eq (by ring))

private theorem qip3FpTraceNormEst_approx (inp : QIP3FixedPointInput VReg MReg)
    (V : QIPVerifier 3 VReg MReg) {c s : ℚ}
    (happrox : inp.Approximates V (qip3FpPrecision VReg MReg c s)
      (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) /
        (2 : ℝ) ^ qip3FpPrecision VReg MReg c s))
    (hδ1 : 2 * (Fintype.card VReg * Fintype.card MReg : ℝ) /
      (2 : ℝ) ^ qip3FpPrecision VReg MReg c s ≤ 1)
    {t : ℕ}
    (hW1_pd : ((qip3FpTrace inp c s).weight₁ t).PosDef)
    (hW2_pd : ((qip3FpTrace inp c s).weight₂ t).PosDef)
    (hYn : ‖(qip3FpTrace inp c s).signObs t‖ ≤ 1) :
    let p := qip3FpPrecision VReg MReg c s
    let Δ := partialTraceRight (traceNormalize ((qip3FpTrace inp c s).weight₁ t)) -
      qip3Channel1 V (traceNormalize ((qip3FpTrace inp c s).weight₂ t))
    |(qip3FpTrace inp c s).traceNormEst t - ((qip3FpTrace inp c s).signObs t * Δ).trace.re| ≤
      (26 * ((Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ)) ^ 2 + 1) / (2 : ℝ) ^ p := by
  intro p Δ
  obtain ⟨_, _, hΔ_err⟩ := qip3FpDiff_approx inp V happrox hδ1 hW1_pd hW2_pd
  have hYn' : ‖fpMatDecode p (qip3FpRound inp c s t).signObs‖ ≤ 1 := hYn
  set diffG := partialTraceRight (qip3FpRound inp c s t).xi -
    qip3FpChannel1 inp p (qip3FpRound inp c s t).sigma
  refine abs_tdiv_trace_approx (A := (qip3FpRound inp c s t).signObs) (B := diffG) ?_
  have htr := abs_re_trace_le_card_mul_l2_opNorm
    (fpMatDecode p (qip3FpRound inp c s t).signObs * fpMatDecode p diffG -
      fpMatDecode p (qip3FpRound inp c s t).signObs * Δ)
  rw [Matrix.trace_sub, Complex.sub_re, ← Matrix.mul_sub] at htr
  have hmul : ‖fpMatDecode p (qip3FpRound inp c s t).signObs * (fpMatDecode p diffG - Δ)‖ ≤
      9 * (Fintype.card MReg : ℝ) *
        (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p) :=
    (norm_mul_le _ _).trans (by nlinarith [norm_nonneg (fpMatDecode p diffG - Δ)])
  have hle := htr.trans (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _))
  have h18 : (Fintype.card VReg : ℝ) * (9 * (Fintype.card MReg : ℝ) *
      (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p)) =
      18 * ((Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ)) ^ 2 / (2 : ℝ) ^ p := by ring
  have hdiff_26 : 18 * ((Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ)) ^ 2 / (2 : ℝ) ^ p +
      8 * (((Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ)) ^ 2 / (2 : ℝ) ^ p) =
      26 * ((Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ)) ^ 2 / (2 : ℝ) ^ p := by ring
  exact hle.trans (by linarith [show (0 : ℝ) ≤
    ((Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ)) ^ 2 / (2 : ℝ) ^ p by positivity])

private theorem qip3FpRound_inv (inp : QIP3FixedPointInput VReg MReg)
    (V : QIPVerifier 3 VReg MReg) {c s : ℚ} (hsc : s < c)
    (happrox : inp.Approximates V (qip3FpPrecision VReg MReg c s)
      (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) /
        (2 : ℝ) ^ qip3FpPrecision VReg MReg c s)) :
    let p := qip3FpPrecision VReg MReg c s
    let T := qip3FpRounds VReg MReg c s
    let R := qip3FpRadius VReg MReg c s
    let K := qip3FpExpOrder VReg MReg c s
    let ηT := (((c : ℝ) - (s : ℝ)) ^ 2 / 6144) *
      Real.exp (-(((c : ℝ) - (s : ℝ)) ^ 2 / 2048 * T))
    ∀ t < T,
      ‖fpMatDecode p (qip3FpRound inp c s t).logPot₁‖ ≤ (R : ℝ) + 1 ∧
      ‖fpMatDecode p (qip3FpRound inp c s t).logPot₂‖ ≤ (R : ℝ) + 1 ∧
      ‖(qip3FpTrace inp c s).weight₁ t - expTrunc K
        (mmwuLogPotential (((c : ℝ) - (s : ℝ)) ^ 2 / 2048)
          ((qip3FpTrace inp c s).gain₁ V c s) t)‖ ≤ ηT / 2 ∧
      ‖(qip3FpTrace inp c s).weight₂ t - expTrunc K
        (mmwuLogPotential (((c : ℝ) - (s : ℝ)) ^ 2 / 2048)
          ((qip3FpTrace inp c s).gain₂ V c s) t)‖ ≤ ηT / 2 ∧
      ((qip3FpTrace inp c s).weight₁ t).PosDef ∧
      ((qip3FpTrace inp c s).weight₂ t).PosDef ∧
      ‖(qip3FpTrace inp c s).signObs t‖ ≤ 1 := by
  intro p T R K ηT t
  have : Nonempty VReg := ⟨V.v0⟩
  have : Nonempty MReg := ⟨V.m0⟩
  have hg0 : 0 < (c : ℝ) - (s : ℝ) := by exact_mod_cast sub_pos.mpr hsc
  have hε0 : 0 < ((c : ℝ) - (s : ℝ)) ^ 2 / 2048 := by positivity
  have hη0 : 0 < ηT := mul_pos (by positivity) (Real.exp_pos _)
  obtain ⟨hδ1, hK6R1, hwt_bd, _⟩ := qip3FpPrecision_exp_bounds VReg MReg hsc
  have h6R1 : (6 * (R : ℝ) + 1) * (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) /
      (2 : ℝ) ^ p) ≤ 1 := by
    have hδ0 : 0 ≤ 2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) K]
  have hdM : 2 * (Fintype.card MReg : ℝ) / (2 : ℝ) ^ p ≤
      2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p :=
    card_M_div_le_card_VM_div (VReg := VReg) (MReg := MReg) p
  have hK := expTruncOrder_le_qip3FpExpOrder VReg MReg hsc
  have hη_eq : ηT = (((c : ℝ) - (s : ℝ)) ^ 2 / 2048 / 3) *
      Real.exp (-(((c : ℝ) - (s : ℝ)) ^ 2 / 2048 * T)) := by
    dsimp only [ηT]
    ring
  induction t using Nat.strong_induction_on with
  | ind t ih =>
      intro ht
      have hobs_prev : ∀ u < t, ‖(qip3FpTrace inp c s).signObs u‖ ≤ 1 :=
        fun u hu => (ih u hu (hu.trans ht)).2.2.2.2.2.2
      have hGp : ∀ u < t, _ := fun u hu => qip3FpGain_props inp V c s (hobs_prev u hu)
      obtain ⟨hS1, hS2⟩ := qip3FpAcc_approx inp V happrox hδ1 t hobs_prev
      have hH1_t := (l2_opNorm_mmwuLogPotential_le hε0.le fun u hu => (hGp u hu).2.2.1).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht.le) hε0.le)
      have hH2_t := (l2_opNorm_mmwuLogPotential_le hε0.le fun u hu => (hGp u hu).2.2.2).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht.le) hε0.le)
      have hhh := qip3FpAcc_and_round_isHermitian inp c s t
      obtain ⟨hLP1, hw1⟩ := qip3FpExp_approx (VReg := VReg) (MReg := MReg) hsc ht
        (by simp [Fintype.card_prod]) hS1
        (hH1_t.trans (qip3FpRadius_bounds VReg MReg c s).1)
        (qip3FpRadius_bounds VReg MReg c s).1 h6R1 hwt_bd
      obtain ⟨hLP2, hw2⟩ := qip3FpExp_approx (VReg := VReg) (MReg := MReg) hsc ht
        hdM hS2 (hH2_t.trans (qip3FpRadius_bounds VReg MReg c s).1)
        (qip3FpRadius_bounds VReg MReg c s).1 h6R1 hwt_bd
      have ht1 := l2_opNorm_expTrunc_order_le hH1_t (half_pos hη0) hK
      have ht2 := l2_opNorm_expTrunc_order_le hH2_t (half_pos hη0) hK
      have hpd1 := posDef_of_mmwuLogPotential_approx ht (fun u hu => (hGp u hu).1)
        (fun u hu => (hGp u hu).2.2.1) (isHermitian_fpMatDecode p hhh.2.2.2.2.1) hη_eq.le
        (((norm_sub_le_norm_sub_add_norm_sub ((qip3FpTrace inp c s).weight₁ t) _ _).trans
          (add_le_add hw1 ht1)).trans_eq (add_halves _))
      have hpd2 := posDef_of_mmwuLogPotential_approx ht (fun u hu => (hGp u hu).2.1)
        (fun u hu => (hGp u hu).2.2.2) (isHermitian_fpMatDecode p hhh.2.2.2.2.2.1) hη_eq.le
        (((norm_sub_le_norm_sub_add_norm_sub ((qip3FpTrace inp c s).weight₂ t) _ _).trans
          (add_le_add hw2 ht2)).trans_eq (add_halves _))
      exact ⟨hLP1, hLP2, hw1, hw2, hpd1, hpd2,
        (qip3FpSignStep_inv inp V hsc happrox hpd1 hpd2).2.2.1⟩

/-- The decoded fixed-point MMWU trace `qip3FpTrace inp c s` satisfies `QIP3ApproxTrace.IsValid`
across all `qip3FpRounds VReg MReg c s` rounds whenever `inp` approximates `V` at precision
`qip3FpPrecision VReg MReg c s` within `2 * |VReg| * |MReg| / 2 ^ p`. -/
theorem qip3FpTrace_isValid (inp : QIP3FixedPointInput VReg MReg)
    (V : QIPVerifier 3 VReg MReg) {c s : ℚ} (hsc : s < c)
    (happrox : inp.Approximates V (qip3FpPrecision VReg MReg c s)
      (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) /
        (2 : ℝ) ^ qip3FpPrecision VReg MReg c s)) :
    (qip3FpTrace inp c s).IsValid V (c : ℝ) (s : ℝ) (qip3FpRounds VReg MReg c s) := by
  have : Nonempty VReg := ⟨V.v0⟩
  have : Nonempty MReg := ⟨V.m0⟩
  set p := qip3FpPrecision VReg MReg c s
  set sShr := qip3FpShrinkBits c s
  have hδ1 := (qip3FpPrecision_exp_bounds VReg MReg hsc).1
  have hshr_bd := (qip3FpPrecision_sign_bounds VReg MReg hsc).2.2
  have hrd_bd := qip3FpPrecision_readout_bounds VReg MReg hsc
  have hinv := qip3FpRound_inv inp V hsc happrox
  have hρ_out := qip3FpSignErr_le (VReg := VReg) (MReg := MReg) hsc
  have hinv_le1 : ((2 : ℝ) ^ sShr)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  have h4 : 4 * (((c : ℝ) - (s : ℝ)) ^ 2 / 4096) = ((c : ℝ) - (s : ℝ)) ^ 2 / 1024 := by ring
  refine qip3ApproxTrace_isValid_of_perturbed V (qip3FpTrace inp c s) (by exact_mod_cast hsc)
    (expTruncOrder_le_qip3FpExpOrder VReg MReg hsc)
    (qip3GapSignIters_add_seven_le_qip3FpSignIters VReg hsc)
    (fun t j => fpMatDecode p ((fpNewtonSchulzStep p)^[j] (qip3FpRound inp c s t).signInit))
    (fun t _ => isHermitian_fpMatDecode p (qip3FpAcc_and_round_isHermitian inp c s t).2.2.2.2.1)
    (fun t _ => isHermitian_fpMatDecode p (qip3FpAcc_and_round_isHermitian inp c s t).2.2.2.2.2.1)
    (fun t ht => (hinv t ht).2.2.1)
    (fun t ht => (hinv t ht).2.2.2.1)
    (fun t ht => (qip3FpSignStep_inv inp V hsc happrox
      (hinv t ht).2.2.2.2.1 (hinv t ht).2.2.2.2.2.1).1)
    (fun t _ j _ => by
      rw [Function.iterate_succ_apply']
      exact l2_opNorm_fpNewtonSchulzStep_sub_le p _)
    (fun t _ => isHermitian_fpMatDecode p (qip3FpAcc_and_round_isHermitian inp c s t).2.2.2.2.2.2)
    (fun t ht _ => (hinv t ht).2.2.2.2.2.2)
    (fun t ht _ => (qip3FpSignStep_inv inp V hsc happrox
      (hinv t ht).2.2.2.2.1 (hinv t ht).2.2.2.2.2.1).2.2.2)
    (by
      dsimp only [p, sShr] at hρ_out hinv_le1 ⊢
      linarith)
    (by
      dsimp only [p, sShr] at hρ_out hshr_bd h4 ⊢
      have hinv0 : (0 : ℝ) ≤ ((2 : ℝ) ^ qip3FpShrinkBits c s)⁻¹ := by positivity
      linarith)
    (fun t ht => (qip3FpAcceptEst_approx inp V happrox hδ1
      (hinv t ht).2.2.2.2.1 (hinv t ht).2.2.2.2.2.1).trans hrd_bd)
    (fun t ht => (qip3FpTraceNormEst_approx inp V happrox hδ1
      (hinv t ht).2.2.2.2.1 (hinv t ht).2.2.2.2.2.1 (hinv t ht).2.2.2.2.2.2).trans hrd_bd)

/-- **Completeness of the computable finite-precision `QIP(3)` MMWU decider**: if
`0 ≤ s < c ≤ qipUnitaryValue V` and `inp` approximates `V` at precision `qip3FpPrecision`, then
`qip3FpDecides inp c s = true`. -/
theorem qip3FpDecides_complete (inp : QIP3FixedPointInput VReg MReg)
    (V : QIPVerifier 3 VReg MReg) {c s : ℚ} (hs0 : 0 ≤ s) (hsc : s < c)
    (happrox : inp.Approximates V (qip3FpPrecision VReg MReg c s)
      (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) /
        (2 : ℝ) ^ qip3FpPrecision VReg MReg c s))
    (hc_val : (c : ℝ) ≤ qipUnitaryValue V) :
    qip3FpDecides inp c s = true := by
  have : Nonempty VReg := ⟨V.v0⟩
  have : Nonempty MReg := ⟨V.m0⟩
  have hT := qip3GapRounds_le_qip3FpRounds VReg MReg hsc
  obtain ⟨t, ht, hacc⟩ := qip3ApproxTrace_complete V (by exact_mod_cast hs0) (by exact_mod_cast hsc)
    hT (qip3FpTrace_isValid inp V hsc happrox) hc_val
  exact (qip3FpDecides_eq_true_iff inp c s).mpr ⟨t, ht.trans_le hT, hacc⟩

/-- **Soundness of the computable finite-precision `QIP(3)` MMWU decider**: if
`qipUnitaryValue V ≤ s < c` and `inp` approximates `V` at precision `qip3FpPrecision`, then
`qip3FpDecides inp c s = false`. -/
theorem qip3FpDecides_sound (inp : QIP3FixedPointInput VReg MReg)
    (V : QIPVerifier 3 VReg MReg) {c s : ℚ} (hsc : s < c)
    (happrox : inp.Approximates V (qip3FpPrecision VReg MReg c s)
      (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) /
        (2 : ℝ) ^ qip3FpPrecision VReg MReg c s))
    (hs_val : qipUnitaryValue V ≤ (s : ℝ)) :
    qip3FpDecides inp c s = false := by
  rw [Bool.eq_false_iff]
  intro htrue
  obtain ⟨t, ht, hacc⟩ := (qip3FpDecides_eq_true_iff inp c s).mp htrue
  exact qip3ApproxTrace_sound V (by exact_mod_cast hsc)
    (qip3FpTrace_isValid inp V hsc happrox) hs_val t ht hacc

/-- **End-to-end promise-gap separation of the computable finite-precision `QIP(3)` MMWU decider**:
under promise `(c : ℝ) ≤ qipUnitaryValue V ∨ qipUnitaryValue V ≤ (s : ℝ)` with `0 ≤ s < c`,
`qip3FpDecides inp c s = true ↔ (c : ℝ) ≤ qipUnitaryValue V`. -/
theorem qip3FpDecides_separates (inp : QIP3FixedPointInput VReg MReg)
    (V : QIPVerifier 3 VReg MReg) {c s : ℚ} (hs0 : 0 ≤ s) (hsc : s < c)
    (happrox : inp.Approximates V (qip3FpPrecision VReg MReg c s)
      (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) /
        (2 : ℝ) ^ qip3FpPrecision VReg MReg c s))
    (hpromise : (c : ℝ) ≤ qipUnitaryValue V ∨ qipUnitaryValue V ≤ (s : ℝ)) :
    qip3FpDecides inp c s = true ↔ (c : ℝ) ≤ qipUnitaryValue V := by
  have : Nonempty VReg := ⟨V.v0⟩
  have : Nonempty MReg := ⟨V.m0⟩
  rw [qip3FpDecides_eq_true_iff]
  exact qip3ApproxTrace_separates V (by exact_mod_cast hs0) (by exact_mod_cast hsc)
    (qip3GapRounds_le_qip3FpRounds VReg MReg hsc) (qip3FpTrace_isValid inp V hsc happrox) hpromise

private theorem natAbs_both_le_of_l2_opNorm {κ : Type*} [Fintype κ] [DecidableEq κ]
    {p : ℕ} {A : Matrix κ κ GaussianInt} {B : ℕ} (hB : ‖fpMatDecode p A‖ ≤ (B : ℝ)) :
    ∀ i j, (A i j).re.natAbs ≤ 2 ^ p * B ∧ (A i j).im.natAbs ≤ 2 ^ p * B := fun i j => by
  have hre : ((A i j).re.natAbs : ℝ) ≤ ((2 ^ p * B : ℕ) : ℝ) := by
    push_cast
    exact natAbs_re_le_of_l2_opNorm hB i j
  have him : ((A i j).im.natAbs : ℝ) ≤ ((2 ^ p * B : ℕ) : ℝ) := by
    push_cast
    exact natAbs_im_le_of_l2_opNorm hB i j
  exact ⟨by exact_mod_cast hre, by exact_mod_cast him⟩

private theorem fpExpState_entry_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    {p R K k : ℕ} {H : Matrix κ κ GaussianInt}
    (hHn : ‖fpMatDecode p H‖ ≤ (R : ℝ) + 1)
    (hδ1 : 2 * (Fintype.card κ : ℝ) / (2 : ℝ) ^ p ≤ 1)
    (hKδ : (K : ℝ) * (2 * (Fintype.card κ : ℝ) / (2 : ℝ) ^ p) ≤ 1)
    (hexpR1 : Real.exp ((R : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * R + 2)) (hk : k ≤ K) :
    let st := (fpExpTruncStep p H)^[k] (fpExpTruncInit p)
    (∀ i j, (st.term i j).re.natAbs ≤ 2 ^ (p + 2 * R + 3) ∧
      (st.term i j).im.natAbs ≤ 2 ^ (p + 2 * R + 3)) ∧
    (∀ i j, (st.acc i j).re.natAbs ≤ 2 ^ (p + 2 * R + 3) ∧
      (st.acc i j).im.natAbs ≤ 2 ^ (p + 2 * R + 3)) := by
  intro st
  obtain ⟨hterm, hacc⟩ := l2_opNorm_fpExpTrunc_state_le p k hHn
  have hkδ : (k : ℝ) * (2 * (Fintype.card κ : ℝ) / (2 : ℝ) ^ p) ≤ 1 := by
    have hkK : (k : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr hk
    have hδ0 : 0 ≤ 2 * (Fintype.card κ : ℝ) / (2 : ℝ) ^ p := by positivity
    nlinarith
  have h2e : 2 * Real.exp ((R : ℝ) + 1) ≤ ((2 ^ (2 * R + 3) : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ']
    linarith
  have htn : ‖fpMatDecode p st.term‖ ≤ ((2 ^ (2 * R + 3) : ℕ) : ℝ) :=
    hterm.trans ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)).trans h2e)
  have han : ‖fpMatDecode p st.acc‖ ≤ ((2 ^ (2 * R + 3) : ℕ) : ℝ) :=
    hacc.trans ((mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)).trans h2e)
  have hp_eq : 2 ^ p * 2 ^ (2 * R + 3) = 2 ^ (p + 2 * R + 3) := by
    rw [← pow_add, add_assoc]
  exact ⟨fun i j => by simpa only [hp_eq] using natAbs_both_le_of_l2_opNorm htn i j,
    fun i j => by simpa only [hp_eq] using natAbs_both_le_of_l2_opNorm han i j⟩

private theorem fpAcc_entry_bound {κ : Type*} [Fintype κ] [DecidableEq κ]
    {p T t : ℕ} {δ : ℝ} {A : Matrix κ κ GaussianInt} {f : ℕ → Matrix κ κ ℂ}
    (ht : t < T) (hδ1 : δ ≤ 1) (hf : ∀ u < t, ‖f u‖ ≤ 1)
    (herr : ‖fpMatDecode p A - ∑ u ∈ range t, f u‖ ≤ (t : ℝ) * (6 * δ)) :
    ∀ i j, (A i j).re.natAbs ≤ 2 ^ p * (7 * T) ∧ (A i j).im.natAbs ≤ 2 ^ p * (7 * T) := by
  have hsum : ‖∑ u ∈ range t, f u‖ ≤ (t : ℝ) := (norm_sum_le _ _).trans <|
    (Finset.sum_le_sum fun u hu => hf u (Finset.mem_range.mp hu)).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one])
  have htT : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ht.le
  have hn : ‖fpMatDecode p A‖ ≤ ((7 * T : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    nlinarith [norm_sub_norm_le (fpMatDecode p A) (∑ u ∈ range t, f u)]
  exact natAbs_both_le_of_l2_opNorm hn

private theorem fpState_entry_bound {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    {p : ℕ} {δ : ℝ} {W : Matrix κ κ ℂ} {A : Matrix κ κ GaussianInt}
    (hpd : W.PosDef) (hδ1 : δ ≤ 1) (herr : ‖fpMatDecode p A - traceNormalize W‖ ≤ δ) :
    ∀ i j, (A i j).re.natAbs ≤ 2 ^ (p + 1) ∧ (A i j).im.natAbs ≤ 2 ^ (p + 1) := by
  have hdm : IsDensityMatrix (traceNormalize W) :=
    ⟨posSemidef_traceNormalize hpd.posSemidef, trace_traceNormalize hpd⟩
  have hn : ‖fpMatDecode p A‖ ≤ ((2 : ℕ) : ℝ) := by
    rw [Nat.cast_ofNat]
    linarith [norm_sub_norm_le (fpMatDecode p A) (traceNormalize W),
      l2_opNorm_isDensityMatrix_le_one hdm]
  have hp1 : 2 ^ p * 2 = 2 ^ (p + 1) := by rw [pow_succ]
  exact fun i j => by simpa only [hp1] using natAbs_both_le_of_l2_opNorm hn i j

/-- **Intermediate entry-magnitude / bit-width bounds**: across every round `t < T`, every
Taylor step `k ≤ K`, and every cubic Newton–Schulz step `j ≤ m'`, every intermediate rounded
matrix entry (`sum₁`, `sum₂`, `logPot₁`, `logPot₂`, Taylor terms and partial sums of `weight₁`
and `weight₂`, `xi`, `sigma`, Newton–Schulz iterates `Z_j`, and `signObs`) has real and imaginary
integer magnitudes bounded polynomially in `2 ^ p` and `2 ^ (2 * R)` (specifically
`≤ 2 ^ (p + 2 * R + 3)` for exponential states, `≤ 2 ^ (p + 1)` for normalized states and
Newton–Schulz iterates, and `≤ 2 ^ p * (7 * T)` for gain accumulators — zero exponential bit-width
blowup). -/
theorem qip3FpSolver_entry_bounds (inp : QIP3FixedPointInput VReg MReg)
    (V : QIPVerifier 3 VReg MReg) {c s : ℚ} (hsc : s < c)
    (happrox : inp.Approximates V (qip3FpPrecision VReg MReg c s)
      (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) /
        (2 : ℝ) ^ qip3FpPrecision VReg MReg c s)) :
    let p := qip3FpPrecision VReg MReg c s
    let T := qip3FpRounds VReg MReg c s
    let R := qip3FpRadius VReg MReg c s
    let K := qip3FpExpOrder VReg MReg c s
    let m' := qip3FpSignIters VReg c s
    ∀ t < T,
      let acc := qip3FpAcc inp c s t
      let r := qip3FpRound inp c s t
      (∀ i j, (acc.sum₁ i j).re.natAbs ≤ 2 ^ p * (7 * T) ∧
        (acc.sum₁ i j).im.natAbs ≤ 2 ^ p * (7 * T)) ∧
      (∀ i j, (acc.sum₂ i j).re.natAbs ≤ 2 ^ p * (7 * T) ∧
        (acc.sum₂ i j).im.natAbs ≤ 2 ^ p * (7 * T)) ∧
      (∀ i j, (r.logPot₁ i j).re.natAbs ≤ 2 ^ p * (R + 1) ∧
        (r.logPot₁ i j).im.natAbs ≤ 2 ^ p * (R + 1)) ∧
      (∀ i j, (r.logPot₂ i j).re.natAbs ≤ 2 ^ p * (R + 1) ∧
        (r.logPot₂ i j).im.natAbs ≤ 2 ^ p * (R + 1)) ∧
      (∀ k ≤ K,
        let st₁ := (fpExpTruncStep p r.logPot₁)^[k] (fpExpTruncInit p)
        let st₂ := (fpExpTruncStep p r.logPot₂)^[k] (fpExpTruncInit p)
        (∀ i j, (st₁.term i j).re.natAbs ≤ 2 ^ (p + 2 * R + 3) ∧
          (st₁.term i j).im.natAbs ≤ 2 ^ (p + 2 * R + 3)) ∧
        (∀ i j, (st₁.acc i j).re.natAbs ≤ 2 ^ (p + 2 * R + 3) ∧
          (st₁.acc i j).im.natAbs ≤ 2 ^ (p + 2 * R + 3)) ∧
        (∀ i j, (st₂.term i j).re.natAbs ≤ 2 ^ (p + 2 * R + 3) ∧
          (st₂.term i j).im.natAbs ≤ 2 ^ (p + 2 * R + 3)) ∧
        (∀ i j, (st₂.acc i j).re.natAbs ≤ 2 ^ (p + 2 * R + 3) ∧
          (st₂.acc i j).im.natAbs ≤ 2 ^ (p + 2 * R + 3))) ∧
      (∀ i j, (r.xi i j).re.natAbs ≤ 2 ^ (p + 1) ∧ (r.xi i j).im.natAbs ≤ 2 ^ (p + 1)) ∧
      (∀ i j, (r.sigma i j).re.natAbs ≤ 2 ^ (p + 1) ∧ (r.sigma i j).im.natAbs ≤ 2 ^ (p + 1)) ∧
      (∀ j ≤ m',
        let Zj := (fpNewtonSchulzStep p)^[j] r.signInit
        ∀ i₁ i₂, (Zj i₁ i₂).re.natAbs ≤ 2 ^ (p + 1) ∧ (Zj i₁ i₂).im.natAbs ≤ 2 ^ (p + 1)) ∧
      (∀ i j, (r.signObs i j).re.natAbs ≤ 2 ^ p ∧ (r.signObs i j).im.natAbs ≤ 2 ^ p) := by
  intro p T R K m' t ht
  dsimp only
  have : Nonempty VReg := ⟨V.v0⟩
  have : Nonempty MReg := ⟨V.m0⟩
  have : Nonempty (VReg × MReg) := ⟨(V.v0, V.m0)⟩
  obtain ⟨hδ1, hK6R1, _, hexpR1⟩ := qip3FpPrecision_exp_bounds VReg MReg hsc
  have hinv := qip3FpRound_inv inp V hsc happrox
  obtain ⟨hLP1, hLP2, _, _, hpd1, hpd2, hobs_n⟩ := hinv t ht
  obtain ⟨hS1_err, hS2_err⟩ := qip3FpAcc_approx inp V happrox hδ1 t
    (fun u hu => (hinv u (hu.trans ht)).2.2.2.2.2.2)
  have hδ0 : 0 ≤ 2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p := by positivity
  have hKδ : (K : ℝ) * (2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p) ≤ 1 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) R]
  have hdM : 2 * (Fintype.card MReg : ℝ) / (2 : ℝ) ^ p ≤
      2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p :=
    card_M_div_le_card_VM_div (VReg := VReg) (MReg := MReg) p
  obtain ⟨hξ_err, hσ_err, _⟩ := qip3FpDiff_approx inp V happrox hδ1 hpd1 hpd2
  have hZj := (qip3FpSignStep_inv inp V hsc happrox hpd1 hpd2).2.1
  have hp1 : 2 ^ p * 2 = 2 ^ (p + 1) := by rw [pow_succ]
  exact ⟨fpAcc_entry_bound ht hδ1 (fun u hu =>
      (qip3FpGain_props inp V c s (hinv u (hu.trans ht)).2.2.2.2.2.2).2.2.1) hS1_err,
    fpAcc_entry_bound ht hδ1 (fun u hu =>
      (qip3FpGain_props inp V c s (hinv u (hu.trans ht)).2.2.2.2.2.2).2.2.2) hS2_err,
    natAbs_both_le_of_l2_opNorm (B := R + 1) (by simpa [Nat.cast_add, Nat.cast_one] using hLP1),
    natAbs_both_le_of_l2_opNorm (B := R + 1) (by simpa [Nat.cast_add, Nat.cast_one] using hLP2),
    fun k hk =>
      let e1 := fpExpState_entry_bound hLP1 (by simpa [Fintype.card_prod] using hδ1)
        (by simpa [Fintype.card_prod] using hKδ) hexpR1 hk
      let e2 := fpExpState_entry_bound hLP2 (hdM.trans hδ1)
        ((mul_le_mul_of_nonneg_left hdM (Nat.cast_nonneg K)).trans hKδ) hexpR1 hk
      ⟨e1.1, e1.2, e2.1, e2.2⟩,
    fpState_entry_bound hpd1 hδ1 hξ_err,
    fpState_entry_bound hpd2 hδ1 hσ_err,
    fun j hj i₁ i₂ => by
      have hZ2 : ‖fpMatDecode p ((fpNewtonSchulzStep p)^[j] (qip3FpRound inp c s t).signInit)‖ ≤
          ((2 : ℕ) : ℝ) := by simpa using hZj j hj
      simpa only [hp1] using natAbs_both_le_of_l2_opNorm hZ2 i₁ i₂,
    fun i j => by
      have hO1 : ‖fpMatDecode p (qip3FpRound inp c s t).signObs‖ ≤ ((1 : ℕ) : ℝ) := by
        simpa [qip3FpTrace] using hobs_n
      simpa only [mul_one] using natAbs_both_le_of_l2_opNorm hO1 i j⟩

end Correctness

end Cslib.Quantum
