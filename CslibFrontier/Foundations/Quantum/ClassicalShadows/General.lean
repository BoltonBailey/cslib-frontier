/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.ClassicalShadows.Projective3Design

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# General Classical Shadow Ensembles, Channel Inversion, and Variance Bounds

This module formalizes the abstract randomized unitary classical shadow measurement primitive of
[Huang, Kueng, and Preskill][HuangKuengPreskill2020] (Supplementary Information §1.A–1.B,
pp. 11–12; `arXiv:2002.08953v2`), together with the projective 3-design shadow-norm equivalence
(Supplementary Information §5.B, Proposition 1, p. 24):

## Main definitions

* `Cslib.Quantum.ShadowEnsemble`: a finite weighted unitary ensemble `(weight, unitary)` rotated
  prior to computational-basis measurement.
* `Cslib.Quantum.ShadowEnsemble.toPOVM`: the induced POVM on `ω × ι` with effects
  `w_u U_u† |b⟩⟨b| U_u`.
* `Cslib.Quantum.ShadowEnsemble.channel`: the linear measurement channel `M(A)`
  ([HuangKuengPreskill2020], Eq. (S2), p. 11).
* `Cslib.Quantum.ShadowEnsemble.IsTomographicallyComplete`, `channelEquiv`, `channelInv`:
  tomographic completeness yields linear invertibility of `M`
  ([HuangKuengPreskill2020], Definition 1 & Eq. (S3), p. 11).
* `Cslib.Quantum.ShadowEnsemble.snapshot`, `shadowSecondMoment`, `shadowNormSq`, `shadowNorm`:
  inverted classical shadow snapshot `M⁻¹(U_u† |b⟩⟨b| U_u)` and shadow norm `‖O‖_shadow`
  ([HuangKuengPreskill2020], Eqs. (S3)–(S7), pp. 11–12).
* `Cslib.Quantum.Projective3Design.shadowNormSq`, `Projective3Design.shadowNorm`:
  shadow norm for arbitrary finite `d`-dimensional projective 3-designs.

## Main results

* `Cslib.Quantum.ShadowEnsemble.expect_snapshot`, `expect_estimator`: unbiasedness of the
  inverted classical shadow estimator under any left inverse `M⁻¹` of `M`.
* `Cslib.Quantum.ShadowEnsemble.variance_estimator_le_shadowNormSq`
  ([HuangKuengPreskill2020], Lemma 1, Eq. (S6), p. 11): for any density matrix `ρ` and Hermitian
  observable `O`, `Var(Tr(O ρ̂)) ≤ ‖tracelessPart O‖_shadow^2`.
* `Cslib.Quantum.Projective3Design.trace_sq_tracelessPart_le_shadowNormSq`,
  `Projective3Design.shadowNormSq_tracelessPart_le`
  ([HuangKuengPreskill2020], Proposition 1, Eq. (S39), p. 24):
  `Tr(O₀²) ≤ ‖tracelessPart O‖_shadow^2 ≤ 3 Tr(O₀²)` for any projective 3-design (and hence
  for any unitary 3-design `ShadowEnsemble`).
* `Cslib.Quantum.ShadowEnsemble.depolShadowChannelInvLinear_comp_channel`,
  `Cslib.Quantum.ShadowEnsemble.shadowNormSq_depol_bounds`
  ([HuangKuengPreskill2020], §5.A–5.B, Eqs. (S37), (S39), (S41), p. 24):
  depolarizing channel inversion and Proposition 1 shadow-norm bounds for unitary 3-design
  `ShadowEnsemble`s.
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open scoped MatrixOrder ComplexOrder

/-- A finite weighted ensemble of unitary matrices rotated prior to computational-basis readout
([HuangKuengPreskill2020], Definition 1, p. 11). -/
structure ShadowEnsemble (ι ω : Type*) [Fintype ι] [DecidableEq ι] [Fintype ω] where
  /-- Probability weights assigned to each ensemble unitary. -/
  weight : ω → ℝ
  /-- Unitary matrix applied before measuring in the computational basis. -/
  unitary : ω → Matrix ι ι ℂ
  /-- Ensemble weights are nonnegative. -/
  weight_nonneg : ∀ u, 0 ≤ weight u
  /-- Ensemble weights sum to `1`. -/
  sum_weight : ∑ u, weight u = 1
  /-- Every ensemble matrix is unitary on `ℂ^ι`. -/
  unitary_mem : ∀ u, unitary u ∈ Matrix.unitaryGroup ι ℂ

namespace ShadowEnsemble

variable {ι ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype ω]

private theorem unitary_conjTranspose_mul (E : ShadowEnsemble ι ω) (u : ω) :
    (E.unitary u)ᴴ * E.unitary u = 1 :=
  (Matrix.mem_unitaryGroup_iff'.mp (E.unitary_mem u))

private theorem unitary_mul_conjTranspose (E : ShadowEnsemble ι ω) (u : ω) :
    E.unitary u * (E.unitary u)ᴴ = 1 :=
  (Matrix.mem_unitaryGroup_iff.mp (E.unitary_mem u))

/-- POVM `E.toPOVM : POVM (ω × ι) ι` implementing randomized unitary measurement followed by
computational-basis readout. -/
noncomputable def toPOVM (E : ShadowEnsemble ι ω) : POVM (ω × ι) ι where
  effect ub := (E.weight ub.1 : ℂ) •
    (POVM.basis.comap (E.unitary ub.1) (E.unitary_mem ub.1)).effect ub.2
  posSemidef ub := by
    change ((E.weight ub.1 : ℝ) •
      (POVM.basis.comap (E.unitary ub.1) (E.unitary_mem ub.1)).effect ub.2).PosSemidef
    exact ((POVM.basis.comap (E.unitary ub.1) (E.unitary_mem ub.1)).posSemidef ub.2).smul
      (E.weight_nonneg ub.1)
  sum_effect := by
    rw [Fintype.sum_prod_type]
    have hinner (u : ω) :
        ∑ b : ι, (E.weight u : ℂ) •
            (POVM.basis.comap (E.unitary u) (E.unitary_mem u)).effect b =
          (E.weight u : ℂ) • (1 : Matrix ι ι ℂ) := by
      rw [← Finset.smul_sum, (POVM.basis.comap (E.unitary u) (E.unitary_mem u)).sum_effect]
    simp_rw [hinner, ← Finset.sum_smul, ← Complex.ofReal_sum, E.sum_weight, Complex.ofReal_one,
      one_smul]

/-- Effect formula for `ShadowEnsemble.toPOVM`. -/
@[simp]
theorem toPOVM_effect (E : ShadowEnsemble ι ω) (u : ω) (b : ι) :
    E.toPOVM.effect (u, b) =
      (E.weight u : ℂ) • ((E.unitary u)ᴴ * Matrix.single b b 1 * E.unitary u) := by
  simp [toPOVM, POVM.comap, POVM.basis_effect]

private theorem trace_mul_conjTranspose_single_mul (A U : Matrix ι ι ℂ) (b : ι) :
    (A * (Uᴴ * Matrix.single b b (1 : ℂ) * U)).trace = (U * A * Uᴴ) b b := by
  calc (A * (Uᴴ * Matrix.single b b (1 : ℂ) * U)).trace
      = (A * Uᴴ * (Matrix.single b b (1 : ℂ) * U)).trace := by simp only [Matrix.mul_assoc]
    _ = ((Matrix.single b b (1 : ℂ) * U) * (A * Uᴴ)).trace := Matrix.trace_mul_comm _ _
    _ = (Matrix.single b b (1 : ℂ) * (U * A * Uᴴ)).trace := by simp only [Matrix.mul_assoc]
    _ = (U * A * Uᴴ) b b := by simp [Matrix.trace_single_mul]

/-- Outcome probability `w_u * Re ((U_u ρ U_u†)_{b,b})` for `ShadowEnsemble.toPOVM`. -/
theorem densityProb_toPOVM (E : ShadowEnsemble ι ω) (ρ : Matrix ι ι ℂ) (u : ω) (b : ι) :
    E.toPOVM.densityProb ρ (u, b) =
      E.weight u * ((E.unitary u * ρ * (E.unitary u)ᴴ) b b).re := by
  rw [POVM.densityProb, toPOVM_effect, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, Matrix.trace_mul_comm _ ρ,
    trace_mul_conjTranspose_single_mul ρ (E.unitary u) b]

/-! ### Measurement channel and tomographic completeness inversion (HKP Eqs. (S2)–(S3)) -/

/-- Linear measurement channel `M(A) = ∑_{u, b} w_u ⟨b| U_u A U_u† |b⟩ U_u† |b⟩⟨b| U_u`
([HuangKuengPreskill2020], Eq. (S2), p. 11). -/
noncomputable def channel (E : ShadowEnsemble ι ω) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun A := ∑ u : ω, (E.weight u : ℂ) • ∑ b : ι,
    ((E.unitary u * A * (E.unitary u)ᴴ) b b) •
      ((E.unitary u)ᴴ * Matrix.single b b (1 : ℂ) * E.unitary u)
  map_add' A B := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, add_smul, Finset.sum_add_distrib,
      smul_add]
  map_smul' c A := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    ring

/-- Explicit summation formula for `ShadowEnsemble.channel`. -/
theorem channel_apply (E : ShadowEnsemble ι ω) (A : Matrix ι ι ℂ) :
    E.channel A = ∑ u : ω, (E.weight u : ℂ) • ∑ b : ι,
      ((E.unitary u * A * (E.unitary u)ᴴ) b b) •
        ((E.unitary u)ᴴ * Matrix.single b b (1 : ℂ) * E.unitary u) := by
  rfl

/-- Every classical shadow measurement channel is unital: `M(I) = I`. -/
theorem channel_one (E : ShadowEnsemble ι ω) : E.channel 1 = 1 := by
  rw [channel_apply]
  have hterm (u : ω) :
      (∑ b : ι, ((E.unitary u * (1 : Matrix ι ι ℂ) * (E.unitary u)ᴴ) b b) •
          ((E.unitary u)ᴴ * Matrix.single b b (1 : ℂ) * E.unitary u)) = 1 := by
    have hdiag (b : ι) : (E.unitary u * (1 : Matrix ι ι ℂ) * (E.unitary u)ᴴ) b b = 1 := by
      rw [Matrix.mul_one, E.unitary_mul_conjTranspose u, Matrix.one_apply_eq]
    simp_rw [hdiag, one_smul, Matrix.mul_assoc]
    rw [← Finset.mul_sum, ← Finset.sum_mul, Matrix.sum_single_one, Matrix.one_mul,
      E.unitary_conjTranspose_mul u]
  simp_rw [hterm, ← Finset.sum_smul, ← Complex.ofReal_sum, E.sum_weight, Complex.ofReal_one,
    one_smul]

/-- Every classical shadow measurement channel preserves matrix trace. -/
theorem trace_channel (E : ShadowEnsemble ι ω) (A : Matrix ι ι ℂ) :
    (E.channel A).trace = A.trace := by
  rw [channel_apply, Matrix.trace_sum]
  have hinner (u : ω) :
      (∑ b : ι, ((E.unitary u * A * (E.unitary u)ᴴ) b b) •
          ((E.unitary u)ᴴ * Matrix.single b b (1 : ℂ) * E.unitary u)).trace = A.trace := by
    rw [Matrix.trace_sum]
    have hterm (b : ι) :
        (((E.unitary u * A * (E.unitary u)ᴴ) b b) •
          ((E.unitary u)ᴴ * Matrix.single b b (1 : ℂ) * E.unitary u)).trace =
          (E.unitary u * A * (E.unitary u)ᴴ) b b := by
      have htr : ((E.unitary u)ᴴ * Matrix.single b b (1 : ℂ) * E.unitary u).trace = 1 := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, E.unitary_mul_conjTranspose u,
          Matrix.one_mul, Matrix.trace_single_eq_same]
      rw [Matrix.trace_smul, htr, smul_eq_mul, mul_one]
    simp_rw [hterm]
    change (E.unitary u * A * (E.unitary u)ᴴ).trace = A.trace
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, E.unitary_conjTranspose_mul u, Matrix.one_mul]
  simp_rw [Matrix.trace_smul, hinner, smul_eq_mul, ← Finset.sum_mul, ← Complex.ofReal_sum,
    E.sum_weight, Complex.ofReal_one, one_mul]

/-- The shadow channel commutes with conjugate transpose: `M(Aᴴ) = M(A)ᴴ`. -/
theorem channel_conjTranspose (E : ShadowEnsemble ι ω) (A : Matrix ι ι ℂ) :
    E.channel Aᴴ = (E.channel A)ᴴ := by
  simp only [channel_apply, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_single,
    star_one, Complex.star_def, Matrix.mul_assoc]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Complex.conj_ofReal]
  have hdiag (b : ι) : (E.unitary u * (Aᴴ * (E.unitary u)ᴴ)) b b =
      star ((E.unitary u * (A * (E.unitary u)ᴴ)) b b) := by
    have hconj : E.unitary u * (Aᴴ * (E.unitary u)ᴴ) =
        (E.unitary u * (A * (E.unitary u)ᴴ))ᴴ := by
      simp [Matrix.mul_assoc]
    rw [hconj, Matrix.conjTranspose_apply]
  refine congrArg ((E.weight u : ℂ) • ·) (Finset.sum_congr rfl fun b _ => ?_)
  rw [hdiag b, Complex.star_def]

/-- The shadow channel preserves Hermitian matrices. -/
theorem channel_isHermitian (E : ShadowEnsemble ι ω) {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (E.channel A).IsHermitian := by
  rw [Matrix.IsHermitian, ← E.channel_conjTranspose A, hA.eq]

/-- Symmetric trace pairing identity for `ShadowEnsemble.channel`. -/
theorem trace_mul_channel_eq (E : ShadowEnsemble ι ω) (A B : Matrix ι ι ℂ) :
    (A * E.channel B).trace =
      ∑ u : ω, (E.weight u : ℂ) * ∑ b : ι,
        (E.unitary u * A * (E.unitary u)ᴴ) b b * (E.unitary u * B * (E.unitary u)ᴴ) b b := by
  rw [channel_apply, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_mul_conjTranspose_single_mul A (E.unitary u) b, mul_comm]

/-- `ShadowEnsemble.channel` is self-adjoint with respect to `Tr(A * B)`. -/
theorem channel_selfAdjoint (E : ShadowEnsemble ι ω) (A B : Matrix ι ι ℂ) :
    (A * E.channel B).trace = (E.channel A * B).trace := by
  rw [E.trace_mul_channel_eq A B, Matrix.trace_mul_comm, E.trace_mul_channel_eq B A]
  refine Finset.sum_congr rfl fun u _ => congrArg ((E.weight u : ℂ) * ·) ?_
  exact Finset.sum_congr rfl fun b _ => mul_comm _ _

/-- Quadratic form of `ShadowEnsemble.channel`:
`Re Tr(Aᴴ * M(A)) = ∑_{u, b} w_u ‖(U_u A U_u†)_{b, b}‖^2`. -/
theorem re_trace_conjTranspose_mul_channel (E : ShadowEnsemble ι ω) (A : Matrix ι ι ℂ) :
    (Aᴴ * E.channel A).trace.re =
      ∑ u : ω, E.weight u * ∑ b : ι, ‖(E.unitary u * A * (E.unitary u)ᴴ) b b‖ ^ 2 := by
  rw [E.trace_mul_channel_eq Aᴴ A, Complex.re_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Complex.re_ofReal_mul]
  congr 1
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hdiag : (E.unitary u * Aᴴ * (E.unitary u)ᴴ) b b =
      star ((E.unitary u * A * (E.unitary u)ᴴ) b b) := by
    have hconj : E.unitary u * Aᴴ * (E.unitary u)ᴴ = (E.unitary u * A * (E.unitary u)ᴴ)ᴴ := by
      simp [Matrix.mul_assoc]
    rw [hconj, Matrix.conjTranspose_apply]
  rw [hdiag, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- A shadow ensemble is **tomographically complete** if its induced measurement POVM distinguishes
all pairs of quantum states ([HuangKuengPreskill2020], Definition 1, p. 11). -/
@[expose] def IsTomographicallyComplete (E : ShadowEnsemble ι ω) : Prop :=
  ∀ ⦃ρ σ : Matrix ι ι ℂ⦄, IsDensityMatrix ρ → IsDensityMatrix σ →
    (∀ u b, E.toPOVM.densityProb ρ (u, b) = E.toPOVM.densityProb σ (u, b)) → ρ = σ

omit [Fintype ι] [DecidableEq ι] in
private theorem isHermitian_diag_im_zero {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (b : ι) :
    (M b b).im = 0 := by
  have hstar : star (M b b) = M b b := congrFun (congrFun hM.eq b) b
  exact Complex.conj_eq_iff_im.mp (by simpa only [Complex.star_def] using hstar)

private theorem hermitian_eq_zero_of_channel_eq_zero [Nonempty ι]
    (E : ShadowEnsemble ι ω) (hcomp : E.IsTomographicallyComplete)
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (hEH : E.channel H = 0) : H = 0 := by
  have htr : H.trace = 0 := by
    rw [← E.trace_channel H, hEH, Matrix.trace_zero]
  have hquad :
      ∑ u : ω, E.weight u * ∑ b : ι, ‖(E.unitary u * H * (E.unitary u)ᴴ) b b‖ ^ 2 = 0 := by
    rw [← E.re_trace_conjTranspose_mul_channel H, hEH, Matrix.mul_zero, Matrix.trace_zero,
      Complex.zero_re]
  have hdiag (u : ω) (b : ι) :
      E.weight u * ((E.unitary u * H * (E.unitary u)ᴴ) b b).re = 0 := by
    have hu := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
      mul_nonneg (E.weight_nonneg v) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hquad u
      (Finset.mem_univ u)
    rcases mul_eq_zero.mp hu with hw0 | hsum0
    · simp [hw0]
    · have hb := norm_eq_zero.mp (sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
          hsum0 b (Finset.mem_univ b)))
      simp [hb]
  let s : ℝ := 1 + ∑ j : ι, |hH.eigenvalues j|
  have hs_pos : 0 < s := by positivity
  let c : ℝ := ((Fintype.card ι : ℝ) * s)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hs_pos)
  let σ : Matrix ι ι ℂ := (Fintype.card ι : ℂ)⁻¹ • 1
  let ρ : Matrix ι ι ℂ := σ + (c : ℂ) • H
  have hσ : IsDensityMatrix σ := isDensityMatrix_invCard_smul_one
  have hρ_eq : ρ = cfc (fun x : ℝ => (Fintype.card ι : ℝ)⁻¹ + c * x) H := by
    rw [hH.cfc_affine]
    ext i j
    simp [ρ, σ]
  have hρ_psd : ρ.PosSemidef := by
    rw [hρ_eq]
    refine (hH.posDef_cfc_iff.mpr fun i => ?_).posSemidef
    have hi : |hH.eigenvalues i| < s := by
      have hle := Finset.single_le_sum (fun j _ => abs_nonneg (hH.eigenvalues j))
        (Finset.mem_univ i)
      linarith
    have hcs : c * s = (Fintype.card ι : ℝ)⁻¹ := by
      dsimp only [c]
      field_simp [hs_pos.ne']
    have hdiff_pos : 0 < c * (s - |hH.eigenvalues i|) := mul_pos hc_pos (sub_pos.mpr hi)
    have hmul_le : c * (-|hH.eigenvalues i|) ≤ c * hH.eigenvalues i :=
      mul_le_mul_of_nonneg_left (neg_abs_le _) hc_pos.le
    linarith
  have hρ : IsDensityMatrix ρ := by
    refine ⟨hρ_psd, ?_⟩
    simp only [ρ, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hσ.trace_eq_one, htr,
      mul_zero, add_zero]
  have hprob (u : ω) (b : ι) : E.toPOVM.densityProb ρ (u, b) = E.toPOVM.densityProb σ (u, b) := by
    rw [densityProb_toPOVM, densityProb_toPOVM]
    simp only [ρ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    rw [mul_add, mul_left_comm (E.weight u) c, hdiag u b, mul_zero, add_zero]
  have hsmul0 : (c : ℂ) • H = 0 := by
    have hEq : σ + (c : ℂ) • H = σ := hcomp hρ hσ hprob
    simpa only [add_eq_left] using hEq
  exact (smul_eq_zero.mp hsmul0).resolve_left (Complex.ofReal_ne_zero.mpr hc_pos.ne')

/-- Tomographic completeness implies injectivity of `ShadowEnsemble.channel` on `Matrix ι ι ℂ`
([HuangKuengPreskill2020], Eq. (S3), p. 11). -/
theorem channel_injective_of_isTomographicallyComplete (E : ShadowEnsemble ι ω)
    (hcomp : E.IsTomographicallyComplete) : Function.Injective E.channel := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro A hEA
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · ext i
    exact isEmptyElim i
  · let H₁ : Matrix ι ι ℂ := (2 : ℂ)⁻¹ • (A + Aᴴ)
    let H₂ : Matrix ι ι ℂ := (-Complex.I * (2 : ℂ)⁻¹) • (A - Aᴴ)
    have hH₁ : H₁.IsHermitian := by
      ext i j
      simp [H₁, add_comm]
    have hH₂ : H₂.IsHermitian := by
      ext i j
      simp [H₂]
      ring
    have hdecomp : A = H₁ + Complex.I • H₂ := by
      ext i j
      simp only [H₁, H₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.conjTranspose_apply, smul_eq_mul]
      rw [← mul_assoc Complex.I (-Complex.I * (2 : ℂ)⁻¹), ← mul_assoc Complex.I (-Complex.I),
        mul_neg, Complex.I_mul_I, neg_neg, one_mul]
      ring
    have hE_adj : E.channel Aᴴ = 0 := by
      rw [E.channel_conjTranspose, hEA, Matrix.conjTranspose_zero]
    have hEH₁ : E.channel H₁ = 0 := by
      simp only [H₁, map_smul, map_add, hEA, hE_adj, add_zero, smul_zero]
    have hEH₂ : E.channel H₂ = 0 := by
      simp only [H₂, map_smul, map_sub, hEA, hE_adj, sub_zero, smul_zero]
    rw [hdecomp, hermitian_eq_zero_of_channel_eq_zero E hcomp hH₁ hEH₁,
      hermitian_eq_zero_of_channel_eq_zero E hcomp hH₂ hEH₂, smul_zero, add_zero]

/-- Tomographic completeness implies bijectivity of `ShadowEnsemble.channel` on `Matrix ι ι ℂ`. -/
theorem channel_bijective_of_isTomographicallyComplete (E : ShadowEnsemble ι ω)
    (hcomp : E.IsTomographicallyComplete) : Function.Bijective E.channel :=
  have hinj := E.channel_injective_of_isTomographicallyComplete hcomp
  ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Linear equivalence `M : Matrix ι ι ℂ ≃ₗ[ℂ] Matrix ι ι ℂ` induced by tomographic
completeness. -/
noncomputable def channelEquiv (E : ShadowEnsemble ι ω)
    (hcomp : E.IsTomographicallyComplete) : Matrix ι ι ℂ ≃ₗ[ℂ] Matrix ι ι ℂ :=
  LinearEquiv.ofBijective E.channel (E.channel_bijective_of_isTomographicallyComplete hcomp)

/-- Canonical inverse channel `M⁻¹` associated with a tomographically complete shadow ensemble
([HuangKuengPreskill2020], Eq. (S3), p. 11). -/
noncomputable def channelInv (E : ShadowEnsemble ι ω)
    (hcomp : E.IsTomographicallyComplete) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  (E.channelEquiv hcomp).symm.toLinearMap

/-- Left inverse property `M⁻¹(M(A)) = A` of `ShadowEnsemble.channelInv`. -/
theorem channelInv_comp (E : ShadowEnsemble ι ω) (hcomp : E.IsTomographicallyComplete)
    (A : Matrix ι ι ℂ) : E.channelInv hcomp (E.channel A) = A :=
  (E.channelEquiv hcomp).left_inv A

/-! ### Left-inverse API, classical snapshots, and unbiasedness -/

/-- On finite-dimensional `Matrix ι ι ℂ`, any left inverse `M_inv` of `E.channel` is also a right
inverse. -/
theorem channel_comp_leftInv (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hinv : ∀ A, M_inv (E.channel A) = A)
    (B : Matrix ι ι ℂ) : E.channel (M_inv B) = B := by
  have hinj : Function.Injective E.channel := fun A₁ A₂ h => by
    have := congrArg M_inv h
    rwa [hinv A₁, hinv A₂] at this
  have hsurj : Function.Surjective E.channel := LinearMap.injective_iff_surjective.mp hinj
  obtain ⟨A, rfl⟩ := hsurj B
  rw [hinv A]

/-- Any left inverse of `E.channel` commutes with conjugate transpose. -/
theorem leftInv_conjTranspose (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hinv : ∀ A, M_inv (E.channel A) = A)
    (B : Matrix ι ι ℂ) : M_inv Bᴴ = (M_inv B)ᴴ := by
  have h : E.channel (M_inv Bᴴ) = E.channel ((M_inv B)ᴴ) := by
    rw [E.channel_comp_leftInv M_inv hinv Bᴴ, E.channel_conjTranspose,
      E.channel_comp_leftInv M_inv hinv B]
  have := congrArg M_inv h
  rwa [hinv _, hinv _] at this

/-- Any left inverse of `E.channel` preserves Hermitian matrices. -/
theorem leftInv_isHermitian (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hinv : ∀ A, M_inv (E.channel A) = A)
    {B : Matrix ι ι ℂ} (hB : B.IsHermitian) : (M_inv B).IsHermitian := by
  rw [Matrix.IsHermitian, ← E.leftInv_conjTranspose M_inv hinv B, hB.eq]

/-- Any left inverse of `E.channel` preserves trace. -/
theorem trace_leftInv (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hinv : ∀ A, M_inv (E.channel A) = A)
    (B : Matrix ι ι ℂ) : (M_inv B).trace = B.trace := by
  rw [← E.trace_channel (M_inv B), E.channel_comp_leftInv M_inv hinv B]

/-- Self-adjointness of any left inverse `M_inv` with respect to `Tr(A * B)`. -/
theorem leftInv_selfAdjoint (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hinv : ∀ A, M_inv (E.channel A) = A)
    (A B : Matrix ι ι ℂ) : (A * M_inv B).trace = (M_inv A * B).trace := by
  conv_lhs => rw [← E.channel_comp_leftInv M_inv hinv A]
  conv_rhs => rw [← E.channel_comp_leftInv M_inv hinv B]
  rw [Matrix.trace_mul_comm (E.channel (M_inv A)), E.channel_selfAdjoint, Matrix.trace_mul_comm]

/-- Classical shadow snapshot `ρ̂_{u, b} = M⁻¹(U_u† |b⟩⟨b| U_u)` ([HuangKuengPreskill2020],
Eq. (S3), p. 11). -/
noncomputable def snapshot (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (ub : ω × ι) : Matrix ι ι ℂ :=
  M_inv ((E.unitary ub.1)ᴴ * Matrix.single ub.2 ub.2 (1 : ℂ) * E.unitary ub.1)

/-- Defining equation for `ShadowEnsemble.snapshot`. -/
@[simp] theorem snapshot_apply (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (ub : ω × ι) :
    E.snapshot M_inv ub =
      M_inv ((E.unitary ub.1)ᴴ * Matrix.single ub.2 ub.2 (1 : ℂ) * E.unitary ub.1) := by rfl

/-- Every classical shadow snapshot under a left inverse `M_inv` is Hermitian. -/
theorem snapshot_isHermitian (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hinv : ∀ A, M_inv (E.channel A) = A)
    (ub : ω × ι) : (E.snapshot M_inv ub).IsHermitian := by
  refine E.leftInv_isHermitian M_inv hinv ?_
  have heff : (E.unitary ub.1)ᴴ * Matrix.single ub.2 ub.2 (1 : ℂ) * E.unitary ub.1 =
      (POVM.basis.comap (E.unitary ub.1) (E.unitary_mem ub.1)).effect ub.2 := by
    simp [POVM.comap, POVM.basis_effect]
  rw [heff]
  exact ((POVM.basis.comap (E.unitary ub.1) (E.unitary_mem ub.1)).posSemidef ub.2).isHermitian

/-- Every classical shadow snapshot under a left inverse `M_inv` has trace `1`. -/
theorem trace_snapshot (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hinv : ∀ A, M_inv (E.channel A) = A)
    (ub : ω × ι) : (E.snapshot M_inv ub).trace = 1 := by
  rw [snapshot, E.trace_leftInv M_inv hinv, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    E.unitary_mul_conjTranspose ub.1, Matrix.one_mul, Matrix.trace_single_eq_same]

/-- **Unbiasedness of classical shadow snapshots**: `E[ρ̂_{u, b}] = ρ` for any density matrix `ρ`
and any left inverse `M_inv` of `E.channel` ([HuangKuengPreskill2020], Eq. (S3), p. 11). -/
theorem expect_snapshot (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hinv : ∀ A, M_inv (E.channel A) = A)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    (∑ ub : ω × ι, (E.toPOVM.densityProb ρ ub : ℂ) • E.snapshot M_inv ub) = ρ := by
  rw [Fintype.sum_prod_type]
  have hprob (u : ω) (b : ι) : (E.toPOVM.densityProb ρ (u, b) : ℂ) =
      (E.weight u : ℂ) * (E.unitary u * ρ * (E.unitary u)ᴴ) b b := by
    rw [E.densityProb_toPOVM]
    push_cast
    congr 1
    have hH : (E.unitary u * ρ * (E.unitary u)ᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hρ.posSemidef.isHermitian.eq, Matrix.mul_assoc]
    exact Complex.ext rfl (isHermitian_diag_im_zero hH b).symm
  simp_rw [hprob, snapshot, ← smul_smul, ← map_smul]
  have hinner (u : ω) :
      (∑ b : ι, M_inv ((E.weight u : ℂ) • ((E.unitary u * ρ * (E.unitary u)ᴴ) b b •
          ((E.unitary u)ᴴ * Matrix.single b b (1 : ℂ) * E.unitary u)))) =
        M_inv ((E.weight u : ℂ) • ∑ b : ι, (E.unitary u * ρ * (E.unitary u)ᴴ) b b •
          ((E.unitary u)ᴴ * Matrix.single b b (1 : ℂ) * E.unitary u)) := by
    rw [← map_sum]
    congr 1
    exact Finset.smul_sum.symm
  simp_rw [hinner, ← map_sum, ← E.channel_apply]
  exact hinv ρ

/-- **Unbiasedness of linear observable estimation**: `E[Tr(O ρ̂_{u, b})] = Re Tr(O ρ)`
([HuangKuengPreskill2020], Eq. (S5), p. 11). -/
theorem expect_estimator (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hinv : ∀ A, M_inv (E.channel A) = A)
    {ρ : Matrix ι ι ℂ} (O : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ) :
    (∑ ub : ω × ι, E.toPOVM.densityProb ρ ub * (O * E.snapshot M_inv ub).trace.re) =
      (O * ρ).trace.re := by
  have hC : (∑ ub : ω × ι, (E.toPOVM.densityProb ρ ub : ℂ) * (O * E.snapshot M_inv ub).trace) =
      (O * ρ).trace := by
    conv_rhs => rw [← E.expect_snapshot M_inv hinv hρ]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun ub _ => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre
  simpa only [Complex.re_ofReal_mul] using hre

/-! ### Shadow norm `‖O‖_shadow` and variance bound Lemma 1 (HKP Eqs. (S6)–(S7)) -/

/-- The positive semidefinite second-moment operator
`∑_{u, b} w_u |⟨b| U_u M⁻¹(O) U_u† |b⟩|² U_u† |b⟩⟨b| U_u` whose operator norm equals
`shadowNormSq E M_inv O`. -/
noncomputable def shadowSecondMoment (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (O : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ u : ω, (E.weight u : ℂ) • ∑ b : ι,
    (‖(E.unitary u * M_inv O * (E.unitary u)ᴴ) b b‖ ^ 2 : ℝ) •
      ((E.unitary u)ᴴ * Matrix.single b b (1 : ℂ) * E.unitary u)

/-- `shadowSecondMoment` is positive semidefinite for every matrix `O`. -/
theorem shadowSecondMoment_posSemidef (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (O : Matrix ι ι ℂ) :
    (E.shadowSecondMoment M_inv O).PosSemidef := by
  refine Finset.sum_induction _ (fun M => Matrix.PosSemidef M) (fun _ _ ha hb => ha.add hb)
    Matrix.PosSemidef.zero fun u _ => ?_
  change Matrix.PosSemidef ((E.weight u : ℝ) • _)
  refine Matrix.PosSemidef.smul ?_ (E.weight_nonneg u)
  refine Finset.sum_induction _ (fun M => Matrix.PosSemidef M) (fun _ _ ha hb => ha.add hb)
    Matrix.PosSemidef.zero fun b _ => ?_
  have hpsd := ((POVM.basis.comap (E.unitary u) (E.unitary_mem u)).posSemidef b).smul
    (sq_nonneg ‖(E.unitary u * M_inv O * (E.unitary u)ᴴ) b b‖)
  simpa [POVM.comap, POVM.basis_effect] using hpsd

/-- Exact evaluation `Re Tr(ρ * shadowSecondMoment E M_inv O) = E_ρ[(Tr(O ρ̂))²]` for any
left inverse `M_inv` and Hermitian `O`. -/
theorem re_trace_mul_shadowSecondMoment_eq (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hinv : ∀ A, M_inv (E.channel A) = A)
    (ρ : Matrix ι ι ℂ) {O : Matrix ι ι ℂ} (hO : O.IsHermitian) :
    (ρ * E.shadowSecondMoment M_inv O).trace.re =
      ∑ ub : ω × ι, E.toPOVM.densityProb ρ ub * ((O * E.snapshot M_inv ub).trace.re) ^ 2 := by
  rw [Fintype.sum_prod_type, shadowSecondMoment, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.mul_sum,
    Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have htr1 : (ρ * ((E.unitary u)ᴴ * Matrix.single b b (1 : ℂ) * E.unitary u)).trace =
      (E.unitary u * ρ * (E.unitary u)ᴴ) b b :=
    trace_mul_conjTranspose_single_mul ρ (E.unitary u) b
  have htr2 : (O * E.snapshot M_inv (u, b)).trace =
      (E.unitary u * M_inv O * (E.unitary u)ᴴ) b b := by
    rw [snapshot, E.leftInv_selfAdjoint M_inv hinv O _,
      trace_mul_conjTranspose_single_mul (M_inv O) (E.unitary u) b]
  have hMO : (E.unitary u * M_inv O * (E.unitary u)ᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (E.leftInv_isHermitian M_inv hinv hO).eq,
      Matrix.mul_assoc]
  have himMO := isHermitian_diag_im_zero hMO b
  have hnorm_sq : ‖(E.unitary u * M_inv O * (E.unitary u)ᴴ) b b‖ ^ 2 =
      ((O * E.snapshot M_inv (u, b)).trace.re) ^ 2 := by
    rw [htr2, Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by positivity), himMO]
    ring
  rw [E.densityProb_toPOVM, Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, htr1,
    Complex.re_ofReal_mul, hnorm_sq]
  ring

/-- Squared **shadow norm**
`‖O‖_shadow^2 := sup_{σ : state} ∑_{u, b} P_σ(u, b) (Tr(O ρ̂_{u, b}))²`
([HuangKuengPreskill2020], Eq. (S7), p. 12). -/
noncomputable def shadowNormSq (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (O : Matrix ι ι ℂ) : ℝ :=
  sSup { r : ℝ | ∃ σ : Matrix ι ι ℂ, IsDensityMatrix σ ∧
    r = ∑ ub : ω × ι, E.toPOVM.densityProb σ ub * ((O * E.snapshot M_inv ub).trace.re) ^ 2 }

/-- **Shadow norm** `‖O‖_shadow = √(shadowNormSq E M_inv O)` ([HuangKuengPreskill2020],
Eq. (S7)). -/
noncomputable def shadowNorm (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (O : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (E.shadowNormSq M_inv O)

private theorem bddAbove_shadowNormSqSet (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (O : Matrix ι ι ℂ) :
    BddAbove { r : ℝ | ∃ σ : Matrix ι ι ℂ, IsDensityMatrix σ ∧
      r = ∑ ub : ω × ι, E.toPOVM.densityProb σ ub * ((O * E.snapshot M_inv ub).trace.re) ^ 2 } := by
  refine ⟨∑ ub : ω × ι, ((O * E.snapshot M_inv ub).trace.re) ^ 2, ?_⟩
  rintro r ⟨σ, hσ, rfl⟩
  refine Finset.sum_le_sum fun ub _ => ?_
  have hp_le : E.toPOVM.densityProb σ ub ≤ 1 := by
    calc E.toPOVM.densityProb σ ub ≤ ∑ x : ω × ι, E.toPOVM.densityProb σ x :=
          Finset.single_le_sum (fun x _ => E.toPOVM.densityProb_nonneg hσ.posSemidef x)
            (Finset.mem_univ ub)
      _ = 1 := by rw [POVM.sum_densityProb, hσ.trace_eq_one, Complex.one_re]
  exact mul_le_of_le_one_left (sq_nonneg _) hp_le

/-- `shadowNormSq E M_inv O` is always nonnegative. -/
theorem shadowNormSq_nonneg (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (O : Matrix ι ι ℂ) :
    0 ≤ E.shadowNormSq M_inv O := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · have he : { r : ℝ | ∃ σ : Matrix ι ι ℂ, IsDensityMatrix σ ∧
        r = ∑ ub : ω × ι, E.toPOVM.densityProb σ ub * ((O * E.snapshot M_inv ub).trace.re) ^ 2 } =
        ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro σ hσ _
      exact (nonempty_of_isDensityMatrix hσ).elim fun x => hEmpty.false x
    rw [shadowNormSq, he, Real.sSup_empty]
  · let σ : Matrix ι ι ℂ := (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)
    have hσ : IsDensityMatrix σ := isDensityMatrix_invCard_smul_one
    have h0 : 0 ≤ ∑ ub : ω × ι, E.toPOVM.densityProb σ ub *
        ((O * E.snapshot M_inv ub).trace.re) ^ 2 :=
      Finset.sum_nonneg fun ub _ =>
        mul_nonneg (E.toPOVM.densityProb_nonneg hσ.posSemidef ub) (sq_nonneg _)
    exact h0.trans (le_csSup (E.bddAbove_shadowNormSqSet M_inv O) ⟨σ, hσ, rfl⟩)

/-- `shadowNorm E M_inv O ^ 2 = shadowNormSq E M_inv O`. -/
theorem sq_shadowNorm (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (O : Matrix ι ι ℂ) :
    (E.shadowNorm M_inv O) ^ 2 = E.shadowNormSq M_inv O :=
  Real.sq_sqrt (E.shadowNormSq_nonneg M_inv O)

/-- Upper bound for `shadowNormSq` from a uniform density-matrix bound. -/
theorem shadowNormSq_le_of_forall (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (O : Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ σ : Matrix ι ι ℂ, IsDensityMatrix σ →
      (∑ ub : ω × ι, E.toPOVM.densityProb σ ub * ((O * E.snapshot M_inv ub).trace.re) ^ 2) ≤ C) :
    E.shadowNormSq M_inv O ≤ C := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · have he : { r : ℝ | ∃ σ : Matrix ι ι ℂ, IsDensityMatrix σ ∧
        r = ∑ ub : ω × ι, E.toPOVM.densityProb σ ub * ((O * E.snapshot M_inv ub).trace.re) ^ 2 } =
        ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro σ hσ _
      exact (nonempty_of_isDensityMatrix hσ).elim fun x => hEmpty.false x
    rw [shadowNormSq, he, Real.sSup_empty]
    exact hC
  · let σ : Matrix ι ι ℂ := (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)
    refine csSup_le ⟨_, ⟨σ, isDensityMatrix_invCard_smul_one, rfl⟩⟩ ?_
    rintro r ⟨τ, hτ, rfl⟩
    exact hbound τ hτ

/-- The second moment on any density matrix is at most `shadowNormSq`. -/
theorem secondMoment_le_shadowNormSq (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (O : Matrix ι ι ℂ)
    (hρ : IsDensityMatrix ρ) :
    (∑ ub : ω × ι, E.toPOVM.densityProb ρ ub * ((O * E.snapshot M_inv ub).trace.re) ^ 2) ≤
      E.shadowNormSq M_inv O :=
  le_csSup (E.bddAbove_shadowNormSqSet M_inv O) ⟨ρ, hρ, rfl⟩

/-- **Classical shadow variance bound** ([HuangKuengPreskill2020], Lemma 1, Eq. (S6), p. 11):
for any left inverse `M_inv` of `E.channel`, any density matrix `ρ`, and any observable `O`,
the single-shot estimator variance satisfies `Var_ρ(Tr(O ρ̂)) ≤ ‖tracelessPart O‖_shadow^2`. -/
theorem variance_estimator_le_shadowNormSq (E : ShadowEnsemble ι ω)
    (M_inv : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (hinv : ∀ A, M_inv (E.channel A) = A)
    {ρ : Matrix ι ι ℂ} (O : Matrix ι ι ℂ) (hρ : IsDensityMatrix ρ) :
    (∑ ub : ω × ι, E.toPOVM.densityProb ρ ub *
        ((O * E.snapshot M_inv ub).trace.re - (O * ρ).trace.re) ^ 2) ≤
      E.shadowNormSq M_inv (tracelessPart O) := by
  let O0 := tracelessPart O
  have hshift (ub : ω × ι) :
      (O * E.snapshot M_inv ub).trace.re - (O * ρ).trace.re =
        (O0 * E.snapshot M_inv ub).trace.re - (O0 * ρ).trace.re := by
    have h1 : (O * E.snapshot M_inv ub).trace - (O * ρ).trace =
        (O0 * E.snapshot M_inv ub).trace - (O0 * ρ).trace := by
      simp only [O0, tracelessPart_eq, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_sub, Matrix.trace_smul, E.trace_snapshot M_inv hinv ub, hρ.trace_eq_one]
      ring
    simpa only [Complex.sub_re] using congrArg Complex.re h1
  have hsumP : ∑ ub : ω × ι, E.toPOVM.densityProb ρ ub = 1 := by
    rw [POVM.sum_densityProb, hρ.trace_eq_one, Complex.one_re]
  have hexp := E.expect_estimator M_inv hinv O0 hρ
  have hvar :
      (∑ ub : ω × ι, E.toPOVM.densityProb ρ ub *
          ((O * E.snapshot M_inv ub).trace.re - (O * ρ).trace.re) ^ 2) =
        (∑ ub : ω × ι, E.toPOVM.densityProb ρ ub * ((O0 * E.snapshot M_inv ub).trace.re) ^ 2) -
          ((O0 * ρ).trace.re) ^ 2 := by
    calc _ = (∑ ub : ω × ι, E.toPOVM.densityProb ρ ub * ((O0 * E.snapshot M_inv ub).trace.re) ^ 2) -
          2 * (O0 * ρ).trace.re *
            (∑ ub : ω × ι, E.toPOVM.densityProb ρ ub * (O0 * E.snapshot M_inv ub).trace.re) +
          ((O0 * ρ).trace.re) ^ 2 * (∑ ub : ω × ι, E.toPOVM.densityProb ρ ub) := by
          simp_rw [hshift]
          sum_ring
      _ = _ := by rw [hexp, hsumP]; ring
  rw [hvar]
  linarith [sq_nonneg ((O0 * ρ).trace.re), E.secondMoment_le_shadowNormSq M_inv O0 hρ]

/-! ### Unitary 3-design ensembles and `depolShadowChannelInv` -/

/-- The `ℂ`-linear inverse `depolShadowChannelInv` (`B ↦ (d + 1) B - Tr(B) I`). -/
noncomputable def depolShadowChannelInvLinear (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun := depolShadowChannelInv
  map_add' A B := by simp only [depolShadowChannelInv, Matrix.trace_add]; module
  map_smul' c A := by
    simp only [depolShadowChannelInv, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply]; module

/-- Application formula for `depolShadowChannelInvLinear`. -/
@[simp]
theorem depolShadowChannelInvLinear_apply (B : Matrix ι ι ℂ) :
    depolShadowChannelInvLinear ι B = depolShadowChannelInv B := by
  rfl

/-- Unit ket `(U_u† |b⟩)` corresponding to measurement outcome `(u, b)`. -/
noncomputable def basisVector (E : ShadowEnsemble ι ω) (u : ω) (b : ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 (fun j => star (E.unitary u b j))

/-- Each outcome vector `basisVector u b` has unit Euclidean norm. -/
theorem norm_basisVector (E : ShadowEnsemble ι ω) (u : ω) (b : ι) :
    ‖E.basisVector u b‖ = 1 := by
  have hsq : ‖E.basisVector u b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [basisVector, WithLp.ofLp_toLp, norm_star]
    have h1 : (E.unitary u * (E.unitary u)ᴴ) b b = 1 := by
      rw [E.unitary_mul_conjTranspose u, Matrix.one_apply_eq]
    have hsum : ∑ j : ι, E.unitary u b j * star (E.unitary u b j) = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h1
    have hre := congrArg Complex.re hsum
    rw [Complex.re_sum, Complex.one_re] at hre
    simpa only [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      using hre
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (E.basisVector u b)])

/-- Rank-1 projector `|basisVector u b⟩⟨basisVector u b| = U_u† |b⟩⟨b| U_u`. -/
theorem pureState_basisVector (E : ShadowEnsemble ι ω) (u : ω) (b : ι) :
    pureState (E.basisVector u b) =
      (E.unitary u)ᴴ * Matrix.single b b (1 : ℂ) * E.unitary u := by
  ext i j
  simp only [pureState_apply, basisVector, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.single_apply]
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun k _ hkb => by simp [hkb.symm]]
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b) fun k _ hkb => by simp [hkb.symm]]
  simp

/-- Projective 3-design structure induced by a unitary 3-design `ShadowEnsemble`. -/
noncomputable def toProjective3Design [Nonempty ι] (E : ShadowEnsemble ι ω)
    (h3 : (∑ ub : ω × ι, ((Fintype.card ι : ℂ)⁻¹ * (E.weight ub.1 : ℂ)) •
        matrixTensorPow 3 (pureState (E.basisVector ub.1 ub.2))) =
      (((Nat.ascFactorial (Fintype.card ι) 3 : ℕ) : ℂ))⁻¹ •
        ∑ π : Equiv.Perm (Fin 3), permOperator (ι := ι) 3 π) :
    Projective3Design ι (ω × ι) where
  weight ub := (Fintype.card ι : ℝ)⁻¹ * E.weight ub.1
  state ub := E.basisVector ub.1 ub.2
  weight_nonneg ub := mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (E.weight_nonneg ub.1)
  sum_weight := by
    rw [Fintype.sum_prod_type]
    have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul, E.sum_weight]
  norm_state ub := E.norm_basisVector ub.1 ub.2
  thirdMoment := by
    convert h3 using 2
    push_cast
    rfl

end ShadowEnsemble

/-! ### Projective 3-design shadow-norm equivalence (HKP Proposition 1, Eq. (S39)) -/

namespace Projective3Design

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty ι]

/-- Squared shadow norm `‖O‖_shadow^2` for a projective 3-design
([HuangKuengPreskill2020], Eq. (S7) & Proposition 1, p. 24). -/
noncomputable def shadowNormSq (D : Projective3Design ι α) (O : Matrix ι ι ℂ) : ℝ :=
  sSup { r : ℝ | ∃ σ : Matrix ι ι ℂ, IsDensityMatrix σ ∧
    r = ∑ x : α, D.toPOVM.densityProb σ x * ((O * D.snapshot x).trace.re) ^ 2 }

/-- Shadow norm `‖O‖_shadow = √(D.shadowNormSq O)` for a projective 3-design. -/
noncomputable def shadowNorm (D : Projective3Design ι α) (O : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (D.shadowNormSq O)

private theorem bddAbove_shadowNormSqSet (D : Projective3Design ι α) (O : Matrix ι ι ℂ) :
    BddAbove { r : ℝ | ∃ σ : Matrix ι ι ℂ, IsDensityMatrix σ ∧
      r = ∑ x : α, D.toPOVM.densityProb σ x * ((O * D.snapshot x).trace.re) ^ 2 } := by
  refine ⟨∑ x : α, ((O * D.snapshot x).trace.re) ^ 2, ?_⟩
  rintro r ⟨σ, hσ, rfl⟩
  refine Finset.sum_le_sum fun x _ => mul_le_of_le_one_left (sq_nonneg _) ?_
  calc D.toPOVM.densityProb σ x ≤ ∑ y : α, D.toPOVM.densityProb σ y :=
        Finset.single_le_sum (fun y _ => D.toPOVM.densityProb_nonneg hσ.posSemidef y)
          (Finset.mem_univ x)
    _ = 1 := by rw [POVM.sum_densityProb, hσ.trace_eq_one, Complex.one_re]

/-- `D.shadowNormSq O` is nonnegative. -/
theorem shadowNormSq_nonneg (D : Projective3Design ι α) (O : Matrix ι ι ℂ) :
    0 ≤ D.shadowNormSq O := by
  let σ : Matrix ι ι ℂ := (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)
  have hσ : IsDensityMatrix σ := isDensityMatrix_invCard_smul_one
  have h0 : 0 ≤ ∑ x : α, D.toPOVM.densityProb σ x * ((O * D.snapshot x).trace.re) ^ 2 :=
    Finset.sum_nonneg fun x _ =>
      mul_nonneg (D.toPOVM.densityProb_nonneg hσ.posSemidef x) (sq_nonneg _)
  exact h0.trans (le_csSup (D.bddAbove_shadowNormSqSet O) ⟨σ, hσ, rfl⟩)

/-- `D.shadowNorm O ^ 2 = D.shadowNormSq O`. -/
theorem sq_shadowNorm (D : Projective3Design ι α) (O : Matrix ι ι ℂ) :
    (D.shadowNorm O) ^ 2 = D.shadowNormSq O :=
  Real.sq_sqrt (D.shadowNormSq_nonneg O)

/-- **Lower bound of Proposition 1** ([HuangKuengPreskill2020], Eq. (S39), p. 24; proved via
Eq. (S43)): `Tr(O₀²) ≤ ‖tracelessPart O‖_shadow^2` (tested on the maximally mixed state `d⁻¹ I`,
which attains `((d + 1) / d) Tr(O₀²)`). -/
theorem trace_sq_tracelessPart_le_shadowNormSq (D : Projective3Design ι α)
    {O : Matrix ι ι ℂ} (hO : O.IsHermitian) :
    (tracelessPart O * tracelessPart O).trace.re ≤ D.shadowNormSq (tracelessPart O) := by
  let O0 := tracelessPart O
  have hO0 : O0.IsHermitian := isHermitian_tracelessPart hO
  have hO0sq_psd : (O0 * O0).PosSemidef := by
    simpa [hO0.eq] using Matrix.posSemidef_conjTranspose_mul_self O0
  have htr_nn : 0 ≤ (O0 * O0).trace.re := (Complex.nonneg_iff.mp hO0sq_psd.trace_nonneg).1
  let σ : Matrix ι ι ℂ := (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)
  have hσ : IsDensityMatrix σ := isDensityMatrix_invCard_smul_one
  have hsecond := D.secondMoment_traceless_estimator_eq hσ hO
  have htr_σ : (σ * (O0 * O0)).trace.re = (Fintype.card ι : ℝ)⁻¹ * (O0 * O0).trace.re := by
    simp only [σ, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, smul_eq_mul, Complex.re_ofReal_mul]
  rw [show tracelessPart O = O0 from rfl, htr_σ] at hsecond
  have hd_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcoef :
      ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) + 2) *
          ((O0 * O0).trace.re + 2 * ((Fintype.card ι : ℝ)⁻¹ * (O0 * O0).trace.re)) =
        ((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ) * (O0 * O0).trace.re := by
    field_simp [hd_pos.ne']
  rw [hcoef] at hsecond
  have h1le : (1 : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ) := by
    rw [one_le_div hd_pos]; linarith
  have hlow : (O0 * O0).trace.re ≤
      ∑ x : α, D.toPOVM.densityProb σ x * ((O0 * D.snapshot x).trace.re) ^ 2 := by
    calc (O0 * O0).trace.re = 1 * (O0 * O0).trace.re := (one_mul _).symm
      _ ≤ ((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ) * (O0 * O0).trace.re :=
        mul_le_mul_of_nonneg_right h1le htr_nn
      _ = _ := by rw [← hsecond]
  exact hlow.trans (le_csSup (D.bddAbove_shadowNormSqSet O0) ⟨σ, hσ, rfl⟩)

/-- **Upper bound of Proposition 1** ([HuangKuengPreskill2020], Eq. (S39), p. 24; proved via
Eq. (S43)): `‖tracelessPart O‖_shadow^2 ≤ 3 Tr(O₀²)` for every projective 3-design. -/
theorem shadowNormSq_tracelessPart_le (D : Projective3Design ι α)
    {O : Matrix ι ι ℂ} (hO : O.IsHermitian) :
    D.shadowNormSq (tracelessPart O) ≤ 3 * (tracelessPart O * tracelessPart O).trace.re := by
  let O0 := tracelessPart O
  have hO0 : O0.IsHermitian := isHermitian_tracelessPart hO
  have hO0sq_psd : (O0 * O0).PosSemidef := by
    simpa [hO0.eq] using Matrix.posSemidef_conjTranspose_mul_self O0
  have htr_nn : 0 ≤ (O0 * O0).trace.re := (Complex.nonneg_iff.mp hO0sq_psd.trace_nonneg).1
  let σ₀ : Matrix ι ι ℂ := (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)
  refine csSup_le ⟨_, ⟨σ₀, isDensityMatrix_invCard_smul_one, rfl⟩⟩ ?_
  rintro r ⟨σ, hσ, rfl⟩
  have hsecond := D.secondMoment_traceless_estimator_eq hσ hO
  have htr_le : (σ * (O0 * O0)).trace.re ≤ (O0 * O0).trace.re := by
    have hre : 0 ≤ (((1 : Matrix ι ι ℂ) - σ) * (O0 * O0)).trace.re :=
      (isDensityMatrix_posSemidef_one_sub hσ).re_trace_mul_nonneg hO0sq_psd
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at hre
    linarith
  have htr_nn2 : 0 ≤ (σ * (O0 * O0)).trace.re := hσ.posSemidef.re_trace_mul_nonneg hO0sq_psd
  have hcoef_le : ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity : (0 : ℝ) < (Fintype.card ι : ℝ) + 2)]
    linarith
  have hmul : ((Fintype.card ι : ℝ) + 1) / ((Fintype.card ι : ℝ) + 2) *
      ((O0 * O0).trace.re + 2 * (σ * (O0 * O0)).trace.re) ≤ 1 * (3 * (O0 * O0).trace.re) :=
    mul_le_mul hcoef_le (by linarith) (by linarith) (by positivity)
  change (∑ x : α, D.toPOVM.densityProb σ x * ((O0 * D.snapshot x).trace.re) ^ 2) ≤
    3 * (O0 * O0).trace.re
  linarith [hsecond, hmul]

end Projective3Design

namespace ShadowEnsemble

variable {ι ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype ω] [Nonempty ι]

/-- Any unitary 3-design `ShadowEnsemble` has measurement channel equal to `depolShadowChannel`,
so `depolShadowChannelInvLinear ι` is a left inverse of `E.channel`
([HuangKuengPreskill2020], §5.A–5.B, Eqs. (S37), (S41), p. 24). -/
theorem depolShadowChannelInvLinear_comp_channel (E : ShadowEnsemble ι ω)
    (h3 : (∑ ub : ω × ι, ((Fintype.card ι : ℂ)⁻¹ * (E.weight ub.1 : ℂ)) •
        matrixTensorPow 3 (pureState (E.basisVector ub.1 ub.2))) =
      (((Nat.ascFactorial (Fintype.card ι) 3 : ℕ) : ℂ))⁻¹ •
        ∑ π : Equiv.Perm (Fin 3), permOperator (ι := ι) 3 π)
    (A : Matrix ι ι ℂ) :
    depolShadowChannelInvLinear ι (E.channel A) = A := by
  let D := E.toProjective3Design h3
  have hch : E.channel A = depolShadowChannel A := by
    have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [E.channel_apply]
    simp_rw [Finset.smul_sum, smul_smul]
    refine (Fintype.sum_prod_type (fun ub : ω × ι =>
      ((E.weight ub.1 : ℂ) * (E.unitary ub.1 * A * (E.unitary ub.1)ᴴ) ub.2 ub.2) •
        ((E.unitary ub.1)ᴴ * Matrix.single ub.2 ub.2 (1 : ℂ) * E.unitary ub.1))).symm.trans ?_
    have hcongr :
        (∑ ub : ω × ι, ((E.weight ub.1 : ℂ) * (E.unitary ub.1 * A * (E.unitary ub.1)ᴴ) ub.2 ub.2) •
            ((E.unitary ub.1)ᴴ * Matrix.single ub.2 ub.2 (1 : ℂ) * E.unitary ub.1)) =
          ∑ x : ω × ι,
            ((Fintype.card ι : ℂ) * (D.weight x : ℂ) * (pureState (D.state x) * A).trace) •
              pureState (D.state x) := by
      refine Finset.sum_congr rfl fun ub _ => ?_
      have hw : (Fintype.card ι : ℂ) * (D.weight ub : ℂ) = (E.weight ub.1 : ℂ) := by
        dsimp only [D, toProjective3Design]
        push_cast
        rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
      have hst : pureState (D.state ub) =
          (E.unitary ub.1)ᴴ * Matrix.single ub.2 ub.2 (1 : ℂ) * E.unitary ub.1 :=
        E.pureState_basisVector ub.1 ub.2
      have htr : (pureState (D.state ub) * A).trace =
          (E.unitary ub.1 * A * (E.unitary ub.1)ᴴ) ub.2 ub.2 := by
        rw [Matrix.trace_mul_comm, hst]
        exact trace_mul_conjTranspose_single_mul A (E.unitary ub.1) ub.2
      rw [hw, htr, hst]
    exact hcongr.trans (D.channel_eq A)
  rw [hch, depolShadowChannelInvLinear_apply, depolShadowChannelInv_comp]

/-- Any unitary 3-design `ShadowEnsemble` induces `D = E.toProjective3Design h3` whose POVM equals
`E.toPOVM` and whose `shadowNormSq` under `depolShadowChannelInvLinear` satisfies Proposition 1:
`Tr(O₀²) ≤ ‖tracelessPart O‖_shadow^2 ≤ 3 Tr(O₀²)` ([HuangKuengPreskill2020], Proposition 1,
Eq. (S39), p. 24). -/
theorem shadowNormSq_depol_bounds (E : ShadowEnsemble ι ω)
    (h3 : (∑ ub : ω × ι, ((Fintype.card ι : ℂ)⁻¹ * (E.weight ub.1 : ℂ)) •
        matrixTensorPow 3 (pureState (E.basisVector ub.1 ub.2))) =
      (((Nat.ascFactorial (Fintype.card ι) 3 : ℕ) : ℂ))⁻¹ •
        ∑ π : Equiv.Perm (Fin 3), permOperator (ι := ι) 3 π)
    {O : Matrix ι ι ℂ} (hO : O.IsHermitian) :
    (tracelessPart O * tracelessPart O).trace.re ≤
        E.shadowNormSq (depolShadowChannelInvLinear ι) (tracelessPart O) ∧
      E.shadowNormSq (depolShadowChannelInvLinear ι) (tracelessPart O) ≤
        3 * (tracelessPart O * tracelessPart O).trace.re := by
  let D := E.toProjective3Design h3
  have hpovm : D.toPOVM = E.toPOVM := by
    ext ub
    simp only [D, toProjective3Design, Projective3Design.toPOVM_effect, E.toPOVM_effect]
    have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul, E.pureState_basisVector ub.1 ub.2]
  have hsnap (ub : ω × ι) :
      D.snapshot ub = E.snapshot (depolShadowChannelInvLinear ι) ub := by
    rw [Projective3Design.snapshot, snapshot, depolShadowChannelInvLinear_apply,
      show D.state ub = E.basisVector ub.1 ub.2 from rfl, E.pureState_basisVector ub.1 ub.2]
  have hshadow : E.shadowNormSq (depolShadowChannelInvLinear ι) (tracelessPart O) =
      D.shadowNormSq (tracelessPart O) := by
    simp only [shadowNormSq, Projective3Design.shadowNormSq, hpovm, hsnap]
  rw [hshadow]
  exact ⟨D.trace_sq_tracelessPart_le_shadowNormSq hO, D.shadowNormSq_tracelessPart_le hO⟩

end ShadowEnsemble

end Cslib.Quantum
