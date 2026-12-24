/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.Information.MinEntropy
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Foundations.LinearAlgebra.Matrix.BlockDiagonalOrder
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.PairwiseIndependentHash.Affine
import CslibFrontier.Probability.PairwiseIndependentHash.Universal
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Leftover Hash Lemma with Quantum Side Information

This module proves the **Leftover Hash Lemma with Quantum Side Information** (Renner 2005,
*Security of Quantum Key Distribution*, PhD thesis, ETH Zurich, `arXiv:quant-ph/0512258v2`,
Sections 5.5–5.6, Theorem 5.5.1, Corollary 5.5.2, and Corollary 5.6.1, printed pp. 86–88 / PDF
pp. 88–90; Tomamichel, Schaffner, Smith, and Renner 2011, *Leftover Hashing Against Quantum Side
Information*, IEEE Trans. Inf. Theory 57(8), verified in `arXiv:1002.2436v1`, Section I.D, Lemma 2,
Eq. (8), printed/PDF p. 3, and Section III, Theorem 6, printed/PDF p. 6), for any finite
two-universal hash family `Cslib.Probability.IsTwoUniversal`
([CarterWegman1979]) and finite-dimensional classical–quantum state `classicalQuantumState p ρ`.

Given a classical–quantum state `ρ_{XE}` and an independent seed `S ~ seed` for a two-universal
hash family `H : S → X → Y`, the post-hashing state `hashedCQState seed H p ρ` (`ρ_{E, S, H(S, X)}`)
is within trace distance
`(1 / 2) * √(|Y| * 2^{-H_min(X | E)_ρ})`
of the ideal uniform-key state `idealHashedCQState seed p ρ` (`ρ_E ⊗ ρ_S ⊗ τ_Y`).
Smoothing over the `ε`-ball of normalized classical–quantum states yields the smooth version
`≤ (1 / 2) * √(|Y| * 2^{-H_min^ε(X | E)_ρ}) + 2 * ε`.

## Proof strategy

Given a witness density matrix `σ` with `(p x).toReal • ρ x ≤ c • σ`, we regularize `σ` to the
strictly positive definite density matrix `σ_δ = (1 - δ) • σ + (δ / |ι|) • 1` for `δ ∈ (0, 1)`.
Continuous functional calculus on `σ_δ` yields strictly positive definite roots `σ_δ^{±1/4}` and
`σ_δ^{1/2}` without singular-support issues. Applying Frobenius Cauchy–Schwarz twice gives the
weighted trace-norm bound `‖Δ‖₁² ≤ Re Tr(σ_δ) · Re Tr((σ_δ^{-1/4} Δ σ_δ^{-1/4})²)`. Working
directly on the rescaled PSD blocks `M x = σ_δ^{-1/4} ((p x).toReal • ρ x) σ_δ^{-1/4}`, we apply
the standalone Hilbert–Schmidt two-universal variance inequality (`hilbertSchmidt_twoUniversal_le`,
Renner 2005, Lemma 5.4.3), bound the diagonal sum by `c / (1 - δ)`, and take the limit `δ → 0⁺`
via `ge_of_tendsto`.

## Main definitions

* `Cslib.Crypto.Quantum.Information.hashedBlock`,
  `Cslib.Crypto.Quantum.Information.hashedCQState`: the post-hashing classical–quantum state
  `ρ_{E, S, H(S, X)}`.
* `Cslib.Crypto.Quantum.Information.idealHashedBlock`,
  `Cslib.Crypto.Quantum.Information.idealHashedCQState`: the ideal uniform-key state
  `ρ_E ⊗ ρ_S ⊗ τ_Y`.

## Main results

* `Cslib.Crypto.Quantum.Information.hilbertSchmidt_twoUniversal_le`: Hilbert–Schmidt two-universal
  variance inequality (Renner 2005, Lemma 5.4.3) for arbitrary PSD matrix families.
* `Cslib.Crypto.Quantum.Information.quantumLeftoverHashLemma`: the Quantum Leftover Hash Lemma
  in terms of `condMinEntropy p ρ`.
* `Cslib.Crypto.Quantum.Information.quantumLeftoverHashLemma_of_card_eq_two_pow`: bit-length
  specialization for any output type `Y` of cardinality `2 ^ m`.
* `Cslib.Crypto.Quantum.Information.quantumLeftoverHashLemma_smooth`,
  `Cslib.Crypto.Quantum.Information.quantumLeftoverHashLemma_smooth_of_card_eq_two_pow`: smooth
  Quantum Leftover Hash Lemma in terms of `smoothMinEntropy ε p ρ`.

## References

* [J. L. Carter, M. N. Wegman, *Universal Classes of Hash Functions*][CarterWegman1979]
* [R. Renner, *Security of Quantum Key Distribution*][Renner2005], PhD thesis, ETH Zurich,
  Diss. ETH No. 16242, 2005 (`arXiv:quant-ph/0512258v2`), Section 5.1 (Lemma 5.1.3, printed p. 82 /
  PDF p. 84), Section 5.4 (Lemma 5.4.3, printed pp. 85-86 / PDF pp. 87-88), Section 5.5
  (Theorem 5.5.1 and Corollary 5.5.2, printed p. 87 / PDF p. 89; section begins on printed p. 86 /
  PDF p. 88), and Section 5.6 (Corollary 5.6.1, printed p. 88 / PDF p. 90).
* [M. Tomamichel, C. Schaffner, A. Smith, R. Renner,
  *Leftover Hashing Against Quantum Side Information*][TomamichelSchaffnerSmithRenner2011],
  IEEE Trans. Inf. Theory 57(8), pp. 5524-5535, 2011 (verified in `arXiv:1002.2436v1`,
  Section I.D, Lemma 2, Eq. (8), printed/PDF p. 3, deduced on printed/PDF p. 7, and Section III,
  Lemmas 4-5 and Theorem 6, printed/PDF pp. 5-6).
-/

public section

namespace Cslib.Crypto.Quantum.Information

open Matrix Finset Cslib.Quantum Cslib.Probability
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Post-hashing and ideal classical–quantum states -/

section Definitions

variable {ι S X Y : Type*} [Fintype X] [DecidableEq Y]

/-- The unnormalized quantum block at `(s, y)` in the post-hashing state `ρ_{E, S, H(S, X)}`. -/
@[expose] noncomputable def hashedBlock (seed : PMF S) (H : S → X → Y) (p : PMF X)
    (ρ : X → Matrix ι ι ℂ) (sy : S × Y) : Matrix ι ι ℂ :=
  (seed sy.1).toReal • ∑ x ∈ Finset.univ.filter (fun x => H sy.1 x = sy.2), (p x).toReal • ρ x

/-- The post-hashing classical–quantum state `ρ_{E, S, H(S, X)}` with quantum register `ι` first
and classical pair `(s, y) : S × Y` second. -/
@[expose] noncomputable def hashedCQState [DecidableEq S] (seed : PMF S) (H : S → X → Y)
    (p : PMF X) (ρ : X → Matrix ι ι ℂ) : Matrix (ι × (S × Y)) (ι × (S × Y)) ℂ :=
  Matrix.blockDiagonal (hashedBlock seed H p ρ)

/-- The unnormalized quantum block at `(s, y)` in the ideal uniform-key state `ρ_E ⊗ ρ_S ⊗ τ_Y`. -/
@[expose] noncomputable def idealHashedBlock [DecidableEq X] [Fintype Y] (seed : PMF S)
    (p : PMF X) (ρ : X → Matrix ι ι ℂ) (sy : S × Y) : Matrix ι ι ℂ :=
  ((seed sy.1).toReal * (Fintype.card Y : ℝ)⁻¹) • partialTraceRight (classicalQuantumState p ρ)

/-- The ideal uniform-key classical–quantum state `ρ_E ⊗ ρ_S ⊗ τ_Y` on `ι × (S × Y)`. -/
@[expose] noncomputable def idealHashedCQState [DecidableEq S] [DecidableEq X] [Fintype Y]
    (seed : PMF S) (p : PMF X) (ρ : X → Matrix ι ι ℂ) : Matrix (ι × (S × Y)) (ι × (S × Y)) ℂ :=
  Matrix.blockDiagonal (idealHashedBlock (Y := Y) seed p ρ)

/-- The post-hashing state `hashedCQState` is a density matrix. -/
theorem isDensityMatrix_hashedCQState [Fintype ι] [Fintype S] [DecidableEq S] [Fintype Y]
    (seed : PMF S) (H : S → X → Y) (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    IsDensityMatrix (hashedCQState seed H p ρ) := by
  refine ⟨Matrix.posSemidef_blockDiagonal fun sy => ?_, ?_⟩
  · exact (Matrix.posSemidef_sum _ fun x _ =>
      (hρ x).posSemidef.smul ENNReal.toReal_nonneg).smul ENNReal.toReal_nonneg
  · rw [hashedCQState, Matrix.trace_blockDiagonal, Fintype.sum_prod_type]
    have hinner (s : S) : ∑ y : Y, (hashedBlock seed H p ρ (s, y)).trace =
        ((seed s).toReal : ℂ) := by
      simp only [hashedBlock, Matrix.trace_smul, Matrix.trace_sum, Complex.real_smul,
        (hρ _).trace_eq_one, mul_one]
      rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
      have hsum : (∑ x : X, ((p x).toReal : ℂ)) = 1 := by
        exact_mod_cast Cslib.Probability.PMF.sum_toReal p
      rw [hsum, mul_one]
    rw [Finset.sum_congr rfl fun s _ => hinner s]
    exact_mod_cast Cslib.Probability.PMF.sum_toReal seed

/-- The ideal uniform-key state `idealHashedCQState` is a density matrix when `Y` is nonempty. -/
theorem isDensityMatrix_idealHashedCQState [Fintype ι] [Fintype S] [DecidableEq S]
    [DecidableEq X] [Fintype Y] [Nonempty Y] (seed : PMF S) (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    IsDensityMatrix (idealHashedCQState (Y := Y) seed p ρ) := by
  have hmarg : IsDensityMatrix (partialTraceRight (classicalQuantumState p ρ)) :=
    (isDensityMatrix_classicalQuantumState p hρ).partialTraceRight
  refine ⟨Matrix.posSemidef_blockDiagonal fun sy =>
    hmarg.posSemidef.smul (mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))),
    ?_⟩
  rw [idealHashedCQState, Matrix.trace_blockDiagonal, Fintype.sum_prod_type]
  have hY_ne : (Fintype.card Y : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hinner (s : S) : ∑ y : Y, (idealHashedBlock (Y := Y) seed p ρ (s, y)).trace =
      ((seed s).toReal : ℂ) := by
    simp only [idealHashedBlock, Matrix.trace_smul, hmarg.trace_eq_one, Complex.real_smul, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    field_simp [hY_ne]
  rw [Finset.sum_congr rfl fun s _ => hinner s]
  exact_mod_cast Cslib.Probability.PMF.sum_toReal seed

end Definitions

/-! ### Weighted trace-norm Cauchy–Schwarz inequality -/

section WeightedCauchySchwarz

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem continuousOn_spectrum (A : Matrix ι ι ℂ) (f : ℝ → ℝ) :
    ContinuousOn f (spectrum ℝ A) := by
  rw [continuousOn_iff_continuous_domRestrict]
  fun_prop

/-- For a positive definite matrix `σ`, `Q = σ^{1/4}`, `Qinv = σ^{-1/4}`, and `R = σ^{1/2}`
satisfy `Q * Q = R`, `R * R = σ`, `Q * Qinv = 1`, `Qinv * Q = 1`, and
`Qinv * Qinv * σ * Qinv * Qinv = 1`. -/
private theorem cfc_posDef_fourth_root {σ : Matrix ι ι ℂ} (hσ : σ.PosDef) :
    let Q := cfc (fun t : ℝ => Real.sqrt (Real.sqrt t)) σ
    let Qinv := cfc (fun t : ℝ => (Real.sqrt (Real.sqrt t))⁻¹) σ
    let R := cfc Real.sqrt σ
    Q * Q = R ∧ R * R = σ ∧ Q * Qinv = 1 ∧ Qinv * Q = 1 ∧
      Qinv * Qinv * σ * Qinv * Qinv = 1 := by
  intro Q Qinv R
  have hσH := hσ.isHermitian
  have hQ_pos (i : ι) : 0 < Real.sqrt (Real.sqrt (hσH.eigenvalues i)) :=
    Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hσ.eigenvalues_pos i))
  have hQinv_eq : Q⁻¹ = Qinv := hσH.inv_cfc fun i => (hQ_pos i).ne'
  have hQ_det : IsUnit Q.det :=
    (Matrix.isUnit_iff_isUnit_det Q).mp (hσH.posDef_cfc_iff.mpr hQ_pos).isUnit
  have hQQ : Q * Q = R := by
    rw [← cfc_mul _ _ σ (continuousOn_spectrum σ _) (continuousOn_spectrum σ _)]
    exact cfc_congr fun t _ => Real.mul_self_sqrt (Real.sqrt_nonneg t)
  have hRR : R * R = σ := by
    rw [← cfc_mul _ _ σ (continuousOn_spectrum σ _) (continuousOn_spectrum σ _)]
    refine (cfc_congr fun t ht => ?_).trans (cfc_id' ℝ σ (ha := hσH.isSelfAdjoint))
    obtain ⟨i, rfl⟩ := hσH.spectrum_real_eq_range_eigenvalues ▸ ht
    exact Real.mul_self_sqrt (hσ.eigenvalues_pos i).le
  have hQQinv : Q * Qinv = 1 := hQinv_eq ▸ Matrix.mul_nonsing_inv Q hQ_det
  have hQinvQ : Qinv * Q = 1 := hQinv_eq ▸ Matrix.nonsing_inv_mul Q hQ_det
  have hQ4 : Qinv * Qinv * σ * Qinv * Qinv = 1 := by
    calc Qinv * Qinv * σ * Qinv * Qinv
        = Qinv * (Qinv * Q) * Q * Q * (Q * Qinv) * Qinv := by
          rw [← hRR, ← hQQ]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hQinvQ, hQQinv, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc, hQinvQ, hQQinv,
            Matrix.one_mul]
  exact ⟨hQQ, hRR, hQQinv, hQinvQ, hQ4⟩

/-- **Weighted trace-norm Cauchy–Schwarz inequality** (Renner 2005, Section 5.1, Lemma 5.1.3,
printed p. 82 / `arXiv:quant-ph/0512258v2` PDF p. 84):
for any strictly positive definite matrix `σ` and any Hermitian matrix `Δ`,
`‖Δ‖₁² ≤ Re Tr(σ) · Re Tr((σ^{-1/4} Δ σ^{-1/4})²)`. -/
private theorem traceNorm_sq_le_re_trace_inv_fourth_sq {σ Δ : Matrix ι ι ℂ}
    (hσ : σ.PosDef) (hΔ : Δ.IsHermitian) :
    Δ.traceNorm ^ 2 ≤
      σ.trace.re *
        ((cfc (fun t : ℝ => (Real.sqrt (Real.sqrt t))⁻¹) σ * Δ *
            cfc (fun t : ℝ => (Real.sqrt (Real.sqrt t))⁻¹) σ) *
          (cfc (fun t : ℝ => (Real.sqrt (Real.sqrt t))⁻¹) σ * Δ *
            cfc (fun t : ℝ => (Real.sqrt (Real.sqrt t))⁻¹) σ)).trace.re := by
  let Q : Matrix ι ι ℂ := cfc (fun t : ℝ => Real.sqrt (Real.sqrt t)) σ
  let Qinv : Matrix ι ι ℂ := cfc (fun t : ℝ => (Real.sqrt (Real.sqrt t))⁻¹) σ
  let R : Matrix ι ι ℂ := cfc Real.sqrt σ
  obtain ⟨hQQ, hRR, hQQinv, hQinvQ, _⟩ := cfc_posDef_fourth_root hσ
  have hQ_herm : Q.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ σ)
  have hQinv_herm : Qinv.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ σ)
  have hR_herm : R.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ σ)
  obtain ⟨U, hU, hU_eq, _⟩ := Matrix.traceNorm_eq_max_re_trace Δ
  let M : Matrix ι ι ℂ := Q * Uᴴ * Q
  let N : Matrix ι ι ℂ := Qinv * Δ * Qinv
  have hN_herm : Nᴴ = N := by
    simp only [N, Matrix.conjTranspose_mul, hQinv_herm.eq, hΔ.eq, Matrix.mul_assoc]
  have htrace_eq : (M * Nᴴ).trace = (Uᴴ * Δ).trace := by
    rw [hN_herm]
    dsimp only [M, N]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Q Qinv, hQQinv, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm _ Qinv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQinvQ, Matrix.one_mul]
  have hcs1 : Δ.traceNorm ^ 2 ≤ (M * Mᴴ).trace.re * (N * N).trace.re := by
    rw [← hU_eq, ← htrace_eq]
    simpa only [RCLike.re_to_complex, hN_herm] using Matrix.sq_re_trace_mul_conjTranspose_le M N
  have hMM_le : (M * Mᴴ).trace.re ≤ σ.trace.re := by
    have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    let W : Matrix ι ι ℂ := Uᴴ * R * U
    have hW_herm : Wᴴ = W := by
      simp only [W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hR_herm.eq,
        Matrix.mul_assoc]
    have hMM : (M * Mᴴ).trace = (R * W).trace := by
      simp only [M, W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hQ_herm.eq,
        ← Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm _ Q, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hQQ, Matrix.mul_assoc (R * Uᴴ), hQQ]
    have hWW : (W * W).trace = σ.trace := by
      simp only [W, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc U Uᴴ, hUU, Matrix.one_mul, ← Matrix.mul_assoc R R, hRR,
        ← Matrix.mul_assoc, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
    have hcs2 := Matrix.sq_re_trace_mul_conjTranspose_le R W
    rw [RCLike.re_to_complex, RCLike.re_to_complex, RCLike.re_to_complex, hW_herm, hR_herm.eq,
      hRR, hWW] at hcs2
    have hσ_nn : 0 ≤ σ.trace.re := (Complex.nonneg_iff.mp hσ.posSemidef.trace_nonneg).1
    rw [hMM]
    nlinarith [sq_nonneg ((R * W).trace.re - σ.trace.re)]
  have hNN_nn : 0 ≤ (N * N).trace.re := by
    simpa only [hN_herm] using
      (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose N).trace_nonneg).1
  exact hcs1.trans (mul_le_mul_of_nonneg_right hMM_le hNN_nn)

/-- If `A` is positive semidefinite and `A ≤ c • σ` with `σ` positive definite, then conjugating
`A` by `σ^{-1/4}` satisfies `Re Tr((σ^{-1/4} A σ^{-1/4})²) ≤ c * Re Tr(A)`. -/
private theorem re_trace_sq_inv_fourth_conj_le {σ A : Matrix ι ι ℂ} {c : ℝ}
    (hσ : σ.PosDef) (hA : A.PosSemidef) (hle : A ≤ c • σ) :
    let Qinv := cfc (fun t : ℝ => (Real.sqrt (Real.sqrt t))⁻¹) σ
    ((Qinv * A * Qinv) * (Qinv * A * Qinv)).trace.re ≤ c * A.trace.re := by
  intro Qinv
  have hQinv_herm : Qinv.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ σ)
  obtain ⟨_, _, _, _, hQ4⟩ := cfc_posDef_fourth_root hσ
  have hM_psd : (Qinv * A * Qinv).PosSemidef := by
    simpa only [hQinv_herm.eq] using hA.mul_mul_conjTranspose_same Qinv
  have hpsd : (c • (Qinv * σ * Qinv) - Qinv * A * Qinv).PosSemidef := by
    simpa only [hQinv_herm.eq, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc] using
      (Matrix.le_iff.mp hle).mul_mul_conjTranspose_same Qinv
  have hnn := hpsd.re_trace_mul_nonneg hM_psd
  have htr : ((Qinv * σ * Qinv) * (Qinv * A * Qinv)).trace = A.trace := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm _ Qinv, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ4, Matrix.one_mul]
  rw [RCLike.re_to_complex, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub,
    Matrix.trace_smul, htr, Complex.sub_re, Complex.smul_re, smul_eq_mul] at hnn
  linarith

end WeightedCauchySchwarz

/-! ### Contractivity of hashing and idealization under trace distance -/

section Contractivity

variable {ι S X Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Hashing a classical–quantum state with an independent public seed cannot increase trace
distance. -/
private theorem traceDistance_hashedCQState_le (seed : PMF S) (H : S → X → Y) (p p' : PMF X)
    (ρ ρ' : X → Matrix ι ι ℂ) :
    traceDistance (hashedCQState seed H p ρ) (hashedCQState seed H p' ρ') ≤
      traceDistance (classicalQuantumState p ρ) (classicalQuantumState p' ρ') := by
  rw [hashedCQState, hashedCQState, traceDistance_blockDiagonal, Fintype.sum_prod_type,
    traceDistance_classicalQuantumState]
  have hinner (s : S) :
      ∑ y : Y, traceDistance (hashedBlock seed H p ρ (s, y)) (hashedBlock seed H p' ρ' (s, y)) ≤
        (seed s).toReal *
          ∑ x : X, traceDistance ((p x).toReal • ρ x) ((p' x).toReal • ρ' x) := by
    have hterm (y : Y) :
        traceDistance (hashedBlock seed H p ρ (s, y)) (hashedBlock seed H p' ρ' (s, y)) ≤
          (seed s).toReal *
            ∑ x ∈ Finset.univ.filter (fun x => H s x = y),
              traceDistance ((p x).toReal • ρ x) ((p' x).toReal • ρ' x) := by
      have hrew (q : PMF X) (σ : X → Matrix ι ι ℂ) :
          hashedBlock seed H q σ (s, y) =
            ∑ x ∈ Finset.univ.filter (fun x => H s x = y),
              ((seed s).toReal : ℂ) • ((q x).toReal • σ x) := by
        unfold hashedBlock
        rw [← Complex.coe_smul, Finset.smul_sum]
      rw [hrew p ρ, hrew p' ρ', Finset.mul_sum]
      exact traceDistance_sum_smul_le _ (fun _ => (seed s).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) _ _
    calc ∑ y : Y, traceDistance (hashedBlock seed H p ρ (s, y)) (hashedBlock seed H p' ρ' (s, y))
        ≤ ∑ y : Y, (seed s).toReal *
            ∑ x ∈ Finset.univ.filter (fun x => H s x = y),
              traceDistance ((p x).toReal • ρ x) ((p' x).toReal • ρ' x) :=
          Finset.sum_le_sum fun y _ => hterm y
      _ = (seed s).toReal *
            ∑ y : Y, ∑ x ∈ Finset.univ.filter (fun x => H s x = y),
              traceDistance ((p x).toReal • ρ x) ((p' x).toReal • ρ' x) := by
          rw [Finset.mul_sum]
      _ = (seed s).toReal *
            ∑ x : X, traceDistance ((p x).toReal • ρ x) ((p' x).toReal • ρ' x) := by
          rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  calc ∑ s : S, ∑ y : Y,
        traceDistance (hashedBlock seed H p ρ (s, y)) (hashedBlock seed H p' ρ' (s, y))
      ≤ ∑ s : S, (seed s).toReal *
          ∑ x : X, traceDistance ((p x).toReal • ρ x) ((p' x).toReal • ρ' x) :=
        Finset.sum_le_sum fun s _ => hinner s
    _ = (∑ s : S, (seed s).toReal) *
          ∑ x : X, traceDistance ((p x).toReal • ρ x) ((p' x).toReal • ρ' x) := by
        rw [Finset.sum_mul]
    _ = ∑ x : X, traceDistance ((p x).toReal • ρ x) ((p' x).toReal • ρ' x) := by
        rw [Cslib.Probability.PMF.sum_toReal seed, one_mul]

/-- Replacing `ρ_{XE}` by `ρ'_{XE}` in the ideal state `ρ_E ⊗ ρ_S ⊗ τ_Y` changes the state by
at most `traceDistance (classicalQuantumState p ρ) (classicalQuantumState p' ρ')`. -/
private theorem traceDistance_idealHashedCQState_le [Nonempty Y] (seed : PMF S) (p p' : PMF X)
    (ρ ρ' : X → Matrix ι ι ℂ) :
    traceDistance (idealHashedCQState (Y := Y) seed p ρ) (idealHashedCQState (Y := Y) seed p' ρ') ≤
      traceDistance (classicalQuantumState p ρ) (classicalQuantumState p' ρ') := by
  rw [idealHashedCQState, idealHashedCQState, traceDistance_blockDiagonal, Fintype.sum_prod_type]
  have hY_ne : (Fintype.card Y : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hblock (s : S) (y : Y) :
      traceDistance (idealHashedBlock (Y := Y) seed p ρ (s, y))
          (idealHashedBlock (Y := Y) seed p' ρ' (s, y)) =
        (seed s).toReal * (Fintype.card Y : ℝ)⁻¹ *
          traceDistance (partialTraceRight (classicalQuantumState p ρ))
            (partialTraceRight (classicalQuantumState p' ρ')) := by
    unfold traceDistance idealHashedBlock
    rw [← smul_sub, ← Complex.coe_smul, Matrix.traceNorm_smul,
      Complex.norm_of_nonneg
        (mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))),
      mul_div_assoc]
  simp_rw [hblock]
  have hsum : (∑ s : S, ∑ _y : Y,
      (seed s).toReal * (Fintype.card Y : ℝ)⁻¹ *
        traceDistance (partialTraceRight (classicalQuantumState p ρ))
          (partialTraceRight (classicalQuantumState p' ρ'))) =
      traceDistance (partialTraceRight (classicalQuantumState p ρ))
        (partialTraceRight (classicalQuantumState p' ρ')) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul,
      ← Finset.mul_sum]
    have h1 : (∑ s : S, (seed s).toReal) = 1 := Cslib.Probability.PMF.sum_toReal seed
    rw [h1]
    field_simp [hY_ne]
  rw [hsum]
  exact traceDistance_partialTraceRight_le _ _

end Contractivity

/-! ### Leftover Hash Lemma with Quantum Side Information -/

section QuantumLHL

variable {ι S X Y : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

omit [DecidableEq ι] [DecidableEq S] [DecidableEq X] in
/-- **Hilbert–Schmidt two-universal variance inequality** (Renner 2005, Section 5.4, Lemma 5.4.3,
printed pp. 85–86 / `arXiv:quant-ph/0512258v2` PDF pp. 87–88): for any family of positive
semidefinite matrices `M : X → Matrix ι ι ℂ` and any
two-universal hash family `H : S → X → Y`, the expected squared Hilbert–Schmidt deviation of
hashed fiber sums from the uniform average `|Y|⁻¹ • ∑ x, M x` is at most
`∑ x, Re Tr(M x * M x)`. -/
theorem hilbertSchmidt_twoUniversal_le {seed : PMF S} {H : S → X → Y}
    (hH : IsTwoUniversal seed H) {M : X → Matrix ι ι ℂ} (hM : ∀ x, (M x).PosSemidef) :
    ∑ s : S, (seed s).toReal * ∑ y : Y,
        (((∑ x ∈ Finset.univ.filter (fun x => H s x = y), M x) -
            (Fintype.card Y : ℝ)⁻¹ • ∑ x : X, M x) *
          ((∑ x ∈ Finset.univ.filter (fun x => H s x = y), M x) -
            (Fintype.card Y : ℝ)⁻¹ • ∑ x : X, M x)).trace.re ≤
      ∑ x : X, (M x * M x).trace.re := by
  classical
  by_cases hY_empty : IsEmpty Y
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun x _ => by
      simpa only [RCLike.re_to_complex] using (hM x).re_trace_mul_nonneg (hM x)
  have : Nonempty Y := not_isEmpty_iff.mp hY_empty
  have hY_pos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  let N : Matrix ι ι ℂ := ∑ x : X, M x
  let B (s : S) (y : Y) : Matrix ι ι ℂ := ∑ x ∈ Finset.univ.filter (fun x => H s x = y), M x
  have hvar (s : S) :
      ∑ y : Y, ((B s y - (Fintype.card Y : ℝ)⁻¹ • N) *
          (B s y - (Fintype.card Y : ℝ)⁻¹ • N)).trace.re =
        (∑ y : Y, (B s y * B s y).trace.re) - (Fintype.card Y : ℝ)⁻¹ * (N * N).trace.re := by
    have hexp (y : Y) : ((B s y - (Fintype.card Y : ℝ)⁻¹ • N) *
        (B s y - (Fintype.card Y : ℝ)⁻¹ • N)).trace.re =
        (B s y * B s y).trace.re - 2 * (Fintype.card Y : ℝ)⁻¹ * (B s y * N).trace.re +
          ((Fintype.card Y : ℝ)⁻¹ * (Fintype.card Y : ℝ)⁻¹) * (N * N).trace.re := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re, Complex.smul_re, smul_eq_mul,
        Matrix.trace_mul_comm N (B s y)]
      ring
    have hsumB : ∑ y : Y, B s y = N :=
      Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    have hBN : ∑ y : Y, (B s y * N).trace.re = (N * N).trace.re := by
      rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hsumB]
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hBN, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hY_pos.ne']
    ring
  have hfib (s : S) : ∑ y : Y, (B s y * B s y).trace.re =
      ∑ x₁ : X, ∑ x₂ : X, if H s x₁ = H s x₂ then (M x₁ * M x₂).trace.re else 0 := by
    have h1 (y : Y) : (B s y * B s y).trace.re =
        ∑ x₁ ∈ Finset.univ.filter (fun x => H s x = y),
          ∑ x₂ : X, if H s x₁ = H s x₂ then (M x₁ * M x₂).trace.re else 0 := by
      dsimp only [B]
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun x₁ hx₁ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [(Finset.mem_filter.mp hx₁).2]
      simp only [eq_comm]
    rw [Finset.sum_congr rfl fun y _ => h1 y]
    exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
  have hlhs :
      ∑ s : S, (seed s).toReal * ∑ y : Y, ((B s y - (Fintype.card Y : ℝ)⁻¹ • N) *
          (B s y - (Fintype.card Y : ℝ)⁻¹ • N)).trace.re =
        (∑ x₁ : X, ∑ x₂ : X,
          (∑ s : S, if H s x₁ = H s x₂ then (seed s).toReal else 0) * (M x₁ * M x₂).trace.re) -
          (Fintype.card Y : ℝ)⁻¹ * (N * N).trace.re := by
    simp_rw [hvar, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal seed, one_mul, hfib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
  have hNN : (N * N).trace.re = ∑ x₁ : X, ∑ x₂ : X, (M x₁ * M x₂).trace.re := by
    dsimp only [N]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  have hbound : ∑ x₁ : X, ∑ x₂ : X,
      (∑ s : S, if H s x₁ = H s x₂ then (seed s).toReal else 0) * (M x₁ * M x₂).trace.re ≤
      (∑ x : X, (M x * M x).trace.re) + (Fintype.card Y : ℝ)⁻¹ * (N * N).trace.re := by
    rw [hNN, Finset.mul_sum]
    have hrhs : (∑ x : X, (M x * M x).trace.re) +
        ∑ x₁ : X, (Fintype.card Y : ℝ)⁻¹ * ∑ x₂ : X, (M x₁ * M x₂).trace.re =
        ∑ x₁ : X, ∑ x₂ : X,
          ((if x₁ = x₂ then (1 : ℝ) else 0) + (Fintype.card Y : ℝ)⁻¹) * (M x₁ * M x₂).trace.re := by
      simp_rw [add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, ← Finset.mul_sum]
    rw [hrhs]
    refine Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ =>
      mul_le_mul_of_nonneg_right ?_ (by
        simpa only [RCLike.re_to_complex] using (hM x₁).re_trace_mul_nonneg (hM x₂))
    by_cases h12 : x₁ = x₂
    · subst h12
      simp only [ite_true, Cslib.Probability.PMF.sum_toReal seed, le_add_iff_nonneg_right]
      exact inv_nonneg.mpr hY_pos.le
    · simp only [h12, ite_false, zero_add]
      convert hH.sum_ite_le h12
  linarith

/-- **Leftover Hash Lemma with Quantum Side Information** (Renner 2005, Section 5.5, Theorem 5.5.1
and Corollary 5.5.2, printed p. 87 / `arXiv:quant-ph/0512258v2` PDF p. 89; Tomamichel, Schaffner,
Smith, and Renner 2011, `arXiv:1002.2436v1`, Section I.D, Lemma 2, Eq. (8), printed/PDF p. 3, and
Section III, Theorem 6, printed/PDF p. 6): hashing a classical–quantum state `ρ_{XE}` with
an independent two-universal hash family `H : S → X → Y` produces a key within trace distance
`(1 / 2) * √(|Y| * 2^{-H_min(X | E)_ρ})` of uniform independent of `(S, E)`. -/
theorem quantumLeftoverHashLemma {seed : PMF S} {H : S → X → Y}
    (hH : IsTwoUniversal seed H) (p : PMF X) {ρ : X → Matrix ι ι ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    traceDistance (hashedCQState seed H p ρ) (idealHashedCQState seed p ρ) ≤
      (1 / 2 : ℝ) * Real.sqrt (Fintype.card Y * (2 : ℝ) ^ (-condMinEntropy p ρ)) := by
  have : Nonempty Y := ⟨H seed.support_nonempty.some p.support_nonempty.some⟩
  obtain ⟨σ, hσ, hle⟩ := exists_witness_condMinEntropy p hρ
  set c : ℝ := (2 : ℝ) ^ (-condMinEntropy p ρ)
  have hc : 0 < c := Real.rpow_pos_of_pos two_pos _
  have hι : Nonempty ι := nonempty_of_isDensityMatrix hσ
  have hι_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hY_pos : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  set td := traceDistance (hashedCQState seed H p ρ) (idealHashedCQState seed p ρ)
  let A (x : X) : Matrix ι ι ℂ := (p x).toReal • ρ x
  have hA_psd (x : X) : (A x).PosSemidef := (hρ x).posSemidef.smul ENNReal.toReal_nonneg
  let ρE : Matrix ι ι ℂ := partialTraceRight (classicalQuantumState p ρ)
  let Δ (s : S) (y : Y) : Matrix ι ι ℂ :=
    (∑ x ∈ Finset.univ.filter (fun x => H s x = y), A x) - (Fintype.card Y : ℝ)⁻¹ • ρE
  have hΔ_herm (s : S) (y : Y) : (Δ s y).IsHermitian :=
    (Matrix.posSemidef_sum _ fun x _ => hA_psd x).isHermitian.sub
      ((isDensityMatrix_classicalQuantumState p hρ).partialTraceRight.posSemidef.smul
        (inv_nonneg.mpr hY_pos.le)).isHermitian
  have h2td : 2 * td = ∑ s : S, (seed s).toReal * ∑ y : Y, (Δ s y).traceNorm := by
    simp only [td, hashedCQState, idealHashedCQState, traceDistance_blockDiagonal,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun y _ => ?_
    have hdiff : hashedBlock seed H p ρ (s, y) - idealHashedBlock (Y := Y) seed p ρ (s, y) =
        ((seed s).toReal : ℂ) • Δ s y := by
      simp only [hashedBlock, idealHashedBlock, Δ, A, ρE, mul_smul, ← smul_sub, Complex.coe_smul]
    simp only [traceDistance, hdiff, Matrix.traceNorm_smul,
      Complex.norm_of_nonneg ENNReal.toReal_nonneg]
    ring
  have h4td_sq : 4 * td ^ 2 ≤
      Fintype.card Y * ∑ s : S, (seed s).toReal * ∑ y : Y, (Δ s y).traceNorm ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (S × Y))
      (fun sy => Real.sqrt (seed sy.1).toReal)
      (fun sy => Real.sqrt (seed sy.1).toReal * (Δ sy.1 sy.2).traceNorm)
    simp only [Fintype.sum_prod_type, ← mul_assoc, mul_pow,
      Real.mul_self_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
      Cslib.Probability.PMF.sum_toReal seed, mul_one, ← h2td] at hcs
    linarith
  have hreg (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
      4 * td ^ 2 ≤ Fintype.card Y * (c / (1 - δ)) := by
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
    let σδ : Matrix ι ι ℂ := (1 - δ) • σ + (δ / Fintype.card ι) • (1 : Matrix ι ι ℂ)
    have hσδ_pd : σδ.PosDef := by
      have h2 : ((δ / Fintype.card ι) • (1 : Matrix ι ι ℂ)).PosDef := by
        rw [← Complex.coe_smul]
        exact Matrix.PosDef.one.smul (RCLike.ofReal_pos.mpr (div_pos hδ0 hι_pos))
      simpa only [σδ, add_comm] using h2.add_posSemidef (hσ.posSemidef.smul h1δ.le)
    have hσδ_tr : σδ.trace.re = 1 := by
      simp only [σδ, Matrix.trace_add, Matrix.trace_smul, hσ.trace_eq_one, Matrix.trace_one,
        Complex.add_re, Complex.smul_re, Complex.one_re, Complex.natCast_re, smul_eq_mul, mul_one,
        div_mul_cancel₀ _ hι_pos.ne', sub_add_cancel]
    have hA_le_σδ (x : X) : A x ≤ (c / (1 - δ)) • σδ := by
      refine (hle x).trans (Matrix.le_iff.mpr ?_)
      have hsub : (c / (1 - δ)) • σδ - c • σ =
          (c / (1 - δ) * (δ / Fintype.card ι)) • (1 : Matrix ι ι ℂ) := by
        simp only [σδ, smul_add, smul_smul, div_mul_cancel₀ c h1δ.ne', add_sub_cancel_left]
      exact hsub ▸ Matrix.PosSemidef.one.smul (by positivity)
    let Qinv : Matrix ι ι ℂ := cfc (fun t : ℝ => (Real.sqrt (Real.sqrt t))⁻¹) σδ
    have hQinv_herm : Qinv.IsHermitian := isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ σδ)
    let M (x : X) : Matrix ι ι ℂ := Qinv * A x * Qinv
    have hstep1 : ∑ s : S, (seed s).toReal * ∑ y : Y, (Δ s y).traceNorm ^ 2 ≤
        ∑ x : X, (M x * M x).trace.re := by
      refine (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun y _ => ?_) ENNReal.toReal_nonneg).trans
        (hilbertSchmidt_twoUniversal_le hH fun x => by
          simpa only [hQinv_herm.eq] using (hA_psd x).mul_mul_conjTranspose_same Qinv)
      have hcs := traceNorm_sq_le_re_trace_inv_fourth_sq hσδ_pd (hΔ_herm s y)
      simpa only [hσδ_tr, one_mul, Δ, M, A, ρE, partialTraceRight_classicalQuantumState,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum,
        Finset.sum_mul] using hcs
    have hsum_diag : ∑ x : X, (M x * M x).trace.re ≤ c / (1 - δ) := by
      refine (Finset.sum_le_sum fun x _ =>
        re_trace_sq_inv_fourth_conj_le hσδ_pd (hA_psd x) (hA_le_σδ x)).trans_eq ?_
      simp only [A, Matrix.trace_smul, (hρ _).trace_eq_one, Complex.real_smul, mul_one,
        Complex.ofReal_re, ← Finset.mul_sum, Cslib.Probability.PMF.sum_toReal p]
    exact h4td_sq.trans (mul_le_mul_of_nonneg_left (hstep1.trans hsum_diag) hY_pos.le)
  have h0 : Filter.Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))) Filter.atTop
      (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim : Filter.Tendsto
      (fun n : ℕ => Fintype.card Y * (c / (1 - (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1)))))
      Filter.atTop (nhds (Fintype.card Y * c)) := by
    simpa only [Pi.div_apply, sub_zero, div_one] using
      (tendsto_const_nhds (x := (Fintype.card Y : ℝ))).mul
        ((tendsto_const_nhds (x := c)).div ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
          (by norm_num))
  have hsq : 4 * td ^ 2 ≤ Fintype.card Y * c :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall fun n =>
      hreg _ (by positivity) (by
        have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        linarith))
  have hle_sqrt : 2 * td ≤ Real.sqrt (Fintype.card Y * c) :=
    Real.le_sqrt_of_sq_le (by linarith)
  linarith

/-- Bit-length specialization of the Quantum Leftover Hash Lemma for any output type `Y` of
cardinality `2 ^ m`. -/
theorem quantumLeftoverHashLemma_of_card_eq_two_pow {m : ℕ} (hY : Fintype.card Y = 2 ^ m)
    {seed : PMF S} {H : S → X → Y} (hH : IsTwoUniversal seed H) (p : PMF X)
    {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    traceDistance (hashedCQState seed H p ρ) (idealHashedCQState seed p ρ) ≤
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ((m : ℝ) - condMinEntropy p ρ)) := by
  have h := quantumLeftoverHashLemma hH p hρ
  have hcard : (Fintype.card Y : ℝ) * (2 : ℝ) ^ (-condMinEntropy p ρ) =
      (2 : ℝ) ^ ((m : ℝ) - condMinEntropy p ρ) := by
    rw [hY, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_add two_pos,
      sub_eq_add_neg]
  rwa [hcard] at h

/-- **Smooth Leftover Hash Lemma with Quantum Side Information** (Renner 2005, Section 5.6,
Corollary 5.6.1, printed p. 88 / `arXiv:quant-ph/0512258v2` PDF p. 90; cf. Tomamichel, Schaffner,
Smith, and Renner 2011, `arXiv:1002.2436v1`, Section III, Theorem 6, printed/PDF p. 6, under
purified-distance smoothing): for any `0 ≤ ε`, the trace distance
between `hashedCQState seed H p ρ` and `idealHashedCQState seed p ρ` is at most
`(1 / 2) * √(|Y| * 2^{-H_min^ε}) + 2 * ε`. -/
theorem quantumLeftoverHashLemma_smooth {ε : ℝ} (hε : 0 ≤ ε)
    {seed : PMF S} {H : S → X → Y} (hH : IsTwoUniversal seed H) (p : PMF X)
    {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    traceDistance (hashedCQState seed H p ρ) (idealHashedCQState seed p ρ) ≤
      (1 / 2 : ℝ) * Real.sqrt (Fintype.card Y * (2 : ℝ) ^ (-smoothMinEntropy ε p ρ)) + 2 * ε := by
  have : Nonempty Y := ⟨H seed.support_nonempty.some p.support_nonempty.some⟩
  set td := traceDistance (hashedCQState seed H p ρ) (idealHashedCQState seed p ρ)
  have hY_nn : (0 : ℝ) ≤ Fintype.card Y := Nat.cast_nonneg _
  -- For any `h' < smoothMinEntropy ε p ρ`, we get the bound with `h'`.
  have happrox : ∀ h' : ℝ, h' < smoothMinEntropy ε p ρ →
      td ≤ (1 / 2 : ℝ) * Real.sqrt (Fintype.card Y * (2 : ℝ) ^ (-h')) + 2 * ε := by
    intro h' hh'
    obtain ⟨p', ρ', hρ', hd, hh_gt⟩ := exists_lt_smoothMinEntropy hε p hρ hh'
    have htri1 := traceDistance_triangle
      (hashedCQState seed H p ρ) (hashedCQState seed H p' ρ') (idealHashedCQState seed p ρ)
    have htri2 := traceDistance_triangle
      (hashedCQState seed H p' ρ') (idealHashedCQState seed p' ρ') (idealHashedCQState seed p ρ)
    have hd1 : traceDistance (hashedCQState seed H p ρ) (hashedCQState seed H p' ρ') ≤ ε :=
      (traceDistance_hashedCQState_le seed H p p' ρ ρ').trans hd
    have hd2 : traceDistance (hashedCQState seed H p' ρ') (idealHashedCQState seed p' ρ') ≤
        (1 / 2 : ℝ) * Real.sqrt (Fintype.card Y * (2 : ℝ) ^ (-condMinEntropy p' ρ')) :=
      quantumLeftoverHashLemma hH p' hρ'
    have hd3 : traceDistance (idealHashedCQState (Y := Y) seed p' ρ')
        (idealHashedCQState (Y := Y) seed p ρ) ≤ ε := by
      rw [traceDistance_comm]
      exact (traceDistance_idealHashedCQState_le (Y := Y) seed p p' ρ ρ').trans hd
    have hmono : Real.sqrt (Fintype.card Y * (2 : ℝ) ^ (-condMinEntropy p' ρ')) ≤
        Real.sqrt (Fintype.card Y * (2 : ℝ) ^ (-h')) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hh_gt.le)) hY_nn)
    linarith
  -- Pass to the limit `h' ↑ smoothMinEntropy ε p ρ` by continuity.
  let g : ℝ → ℝ := fun x => (1 / 2 : ℝ) * Real.sqrt (Fintype.card Y * (2 : ℝ) ^ (-x)) + 2 * ε
  have hg_cont : Continuous g := by
    dsimp only [g]
    refine Continuous.add (continuous_const.mul (Real.continuous_sqrt.comp
      (continuous_const.mul (Continuous.rpow continuous_const continuous_neg
        (fun _ => Or.inl (by norm_num)))))) continuous_const
  have hseq : Filter.Tendsto (fun n : ℕ => smoothMinEntropy ε p ρ - (1 : ℝ) / ((n : ℝ) + 1))
      Filter.atTop (nhds (smoothMinEntropy ε p ρ)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  exact ge_of_tendsto (hg_cont.continuousAt.tendsto.comp hseq)
    (Filter.Eventually.of_forall fun n => happrox _ (by
      have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
      linarith))

/-- Bit-length specialization of the smooth Quantum Leftover Hash Lemma for any output type `Y`
of cardinality `2 ^ m`. -/
theorem quantumLeftoverHashLemma_smooth_of_card_eq_two_pow {m : ℕ} (hY : Fintype.card Y = 2 ^ m)
    {ε : ℝ} (hε : 0 ≤ ε) {seed : PMF S} {H : S → X → Y} (hH : IsTwoUniversal seed H)
    (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    traceDistance (hashedCQState seed H p ρ) (idealHashedCQState seed p ρ) ≤
      (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ((m : ℝ) - smoothMinEntropy ε p ρ)) + 2 * ε := by
  have h := quantumLeftoverHashLemma_smooth hε hH p hρ
  have hcard : (Fintype.card Y : ℝ) * (2 : ℝ) ^ (-smoothMinEntropy ε p ρ) =
      (2 : ℝ) ^ ((m : ℝ) - smoothMinEntropy ε p ρ) := by
    rw [hY, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_add two_pos,
      sub_eq_add_neg]
  rwa [hcard] at h

end QuantumLHL

/-! ### Inline concrete non-vacuity witness -/

/-- Witness: applying the concrete two-universal affine hash family `affineHash` over `ZMod 2`
from `8` bits to `2` bits on a uniform independent classical–quantum state yields an explicit
trace-distance bound `≤ 1 / 16 < 1`. -/
private example :
    let seed := PMF.uniformOfFintype (Matrix (Fin 2) (Fin 8) (ZMod 2) × (Fin 2 → ZMod 2))
    let p := PMF.uniformOfFintype (Fin 8 → ZMod 2)
    let ρ : (Fin 8 → ZMod 2) → Matrix (Fin 2) (Fin 2) ℂ := fun _ => pureState (ket (0 : Fin 2))
    traceDistance (hashedCQState seed affineHash p ρ)
      (idealHashedCQState (Y := Fin 2 → ZMod 2) seed p ρ) ≤ 1 / 16 := by
  intro seed p ρ
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hH : IsTwoUniversal seed
      (affineHash : Matrix (Fin 2) (Fin 8) (ZMod 2) × (Fin 2 → ZMod 2) →
        (Fin 8 → ZMod 2) → Fin 2 → ZMod 2) :=
    (isPairwiseIndependentHash_affineHash (F := ZMod 2) (m := Fin 2) (n := Fin 8)).isTwoUniversal
  have hcardY : Fintype.card (Fin 2 → ZMod 2) = 2 ^ 2 := by
    simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcardX : Fintype.card (Fin 8 → ZMod 2) = 2 ^ 8 := by
    simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hρ : ∀ x, IsDensityMatrix (ρ x) := fun _ => isDensityMatrix_pureState (norm_ket (0 : Fin 2))
  have hlhl := quantumLeftoverHashLemma_of_card_eq_two_pow hcardY hH p hρ
  have hent : condMinEntropy p ρ = 8 := by
    rw [condMinEntropy_const p (isDensityMatrix_pureState (norm_ket (0 : Fin 2))),
      Cslib.Probability.PMF.minEntropy_uniformOfFintype, hcardX, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_num
  rw [hent] at hlhl
  have heval : (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ((2 : ℝ) - 8)) = 1 / 16 := by
    have hpow : (2 : ℝ) ^ ((2 : ℝ) - 8) = (1 / 8 : ℝ) ^ 2 := by
      have : (2 : ℝ) - 8 = ((-6 : ℤ) : ℝ) := by norm_num
      rw [this, Real.rpow_intCast]
      norm_num
    rw [hpow, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    norm_num
  linarith

/-- Non-commuting quantum side-information witness: hashing `8` uniform bits to `2` bits with
`affineHash` when Eve receives non-commuting qubit states (`|0⟩⟨0|` vs `|+⟩⟨+|` depending on
`x 0`) yields trace distance `≤ 1 / 8 < 1`. -/
private example :
    let seed := PMF.uniformOfFintype (Matrix (Fin 2) (Fin 8) (ZMod 2) × (Fin 2 → ZMod 2))
    let p := PMF.uniformOfFintype (Fin 8 → ZMod 2)
    let ρ : (Fin 8 → ZMod 2) → Matrix (Fin 2) (Fin 2) ℂ :=
      fun x => if x 0 = 0 then pureState (ket (0 : Fin 2))
        else (1 / 2 : ℝ) • pureState (WithLp.toLp 2 ![(1 : ℂ), 1])
    ρ (fun _ => 0) * ρ (fun _ => 1) ≠ ρ (fun _ => 1) * ρ (fun _ => 0) ∧
      traceDistance (hashedCQState seed affineHash p ρ)
        (idealHashedCQState (Y := Fin 2 → ZMod 2) seed p ρ) ≤ 1 / 8 := by
  intro seed p ρ
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun hcomm => ?_, ?_⟩
  · have h := congrFun (congrFun hcomm 0) 1
    simp only [ρ, ite_true, one_ne_zero, ite_false, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, pureState_apply, ket_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_zero, star_one, Complex.real_smul] at h
    norm_num at h
  · have hcard (k : ℕ) : Fintype.card (Fin k → ZMod 2) = 2 ^ k := by
      simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hρ : ∀ x, IsDensityMatrix (ρ x) := fun x => by
      dsimp only [ρ]
      split_ifs
      · exact isDensityMatrix_pureState (norm_ket (0 : Fin 2))
      · exact ⟨(posSemidef_pureState _).smul (by norm_num), by
          simp only [Matrix.trace_smul, trace_pureState, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.real_smul]
          norm_num⟩
    have hent : (7 : ℝ) ≤ condMinEntropy p ρ := by
      rw [le_condMinEntropy_iff p hρ]
      refine ⟨(Fintype.card (Fin 2) : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ),
        isDensityMatrix_invCard_smul_one, fun x => ?_⟩
      have hρ_le : ρ x ≤ 1 := by
        rw [Matrix.le_iff]
        dsimp only [ρ]
        split_ifs
        · convert posSemidef_pureState (ket (1 : Fin 2)) using 1
          ext i j
          fin_cases i <;> fin_cases j <;> simp [pureState_apply, ket_apply]
        · convert (posSemidef_pureState (WithLp.toLp 2 ![(1 : ℂ), -1])).smul
              (by norm_num : (0 : ℝ) ≤ 1 / 2) using 1
          ext i j
          fin_cases i <;> fin_cases j <;> simp [pureState_apply, Complex.real_smul] <;> norm_num
      have hfac : (p x).toReal = (2 : ℝ) ^ (-(8 : ℝ)) := by
        simp only [p, PMF.uniformOfFintype_apply, hcard 8, ENNReal.toReal_inv, Nat.cast_pow,
          Nat.cast_ofNat, show (-(8 : ℝ)) = ((-8 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
        norm_num
      have hscale : (2 : ℝ) ^ (-(7 : ℝ)) •
          ((Fintype.card (Fin 2) : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
          (2 : ℝ) ^ (-(8 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j
        simp only [Matrix.smul_apply, Complex.real_smul, Fintype.card_fin, Nat.cast_ofNat,
          smul_eq_mul, show (-(7 : ℝ)) = ((-7 : ℤ) : ℝ) by norm_num,
          show (-(8 : ℝ)) = ((-8 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
        norm_num
        ring
      rw [hfac, hscale, Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp hρ_le).smul (Real.rpow_pos_of_pos two_pos _).le
    have hlhl := quantumLeftoverHashLemma_of_card_eq_two_pow (hcard 2)
      (isPairwiseIndependentHash_affineHash (F := ZMod 2) (m := Fin 2) (n := Fin 8)).isTwoUniversal
      p hρ
    have hle2 : (2 : ℝ) ^ ((2 : ℝ) - condMinEntropy p ρ) ≤ (1 / 4 : ℝ) ^ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith : (2 : ℝ) - condMinEntropy p ρ ≤ (2 : ℝ) - 7)).trans (by
          rw [show (2 : ℝ) - 7 = ((-5 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
          norm_num)
    have hmono := (Real.sqrt_le_sqrt hle2).trans_eq (Real.sqrt_sq (by norm_num))
    linarith

end Cslib.Crypto.Quantum.Information
