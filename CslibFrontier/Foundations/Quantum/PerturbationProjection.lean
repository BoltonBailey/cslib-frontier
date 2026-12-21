/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Spectrum
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import CslibFrontier.Tactic.SumRing

/-!
# Ground-State Variational Principle and the Kempe–Kitaev–Regev Projection Lemma

This module provides the foundational spectral machinery for perturbative gadgets and local
Hamiltonian ground-state analysis:

1. **Ground-state energy and Rayleigh–Ritz characterization** (`Cslib.Quantum.groundEnergy`,
   `Cslib.Quantum.groundEnergy_mul_norm_sq_le`, `Cslib.Quantum.groundEnergy_le_rayleigh`,
   `Cslib.Quantum.exists_groundState`, `Cslib.Quantum.isEigenvector_of_rayleigh_eq_groundEnergy`):
   the minimum eigenvalue `λ_min(H)` of a finite-dimensional Hermitian matrix `H`, together with
   its exact variational bound `λ_min(H) ‖ψ‖² ≤ Re ⟪ψ, H ψ⟫`, attainment by a unit eigenvector,
   and the rigidity statement that any vector attaining the Rayleigh minimum is a ground-state
   eigenvector.
2. **Kempe–Kitaev–Regev Projection Lemma** (`Cslib.Quantum.kkr_projection_lemma_rayleigh`,
   `Cslib.Quantum.kkr_projection_lemma`, [KempeKitaevRegev2006]): for self-adjoint operators
   `H₁, H₂` and an orthogonal projection `P` onto `ker H₁` such that `H₁` has spectral gap at least
   `Δ > 2 J` on `(ker H₁)⊥` and `‖H₂‖ ≤ J`, the ground-state energy of `H₁ + H₂` is enclosed in
   `[λ_S - J² / (Δ - 2 J), λ_S]`, where `λ_S` is the ground-state energy of `H₂` restricted to the
   low-energy subspace `S = range P`. The proof uses only the orthogonal decomposition
   `ψ = P ψ + (1 - P) ψ`, Cauchy–Schwarz, and a 2×2 quadratic completion.

## Main definitions

* `Cslib.Quantum.groundEnergy`: minimum eigenvalue of a Hermitian matrix `H : Matrix ι ι ℂ`.

## Main results

* `Cslib.Quantum.groundEnergy_mul_norm_sq_le`: `groundEnergy hH * ‖ψ‖² ≤ Re ⟪ψ, H ψ⟫`.
* `Cslib.Quantum.groundEnergy_le_rayleigh`: `groundEnergy hH ≤ Re ⟪ψ, H ψ⟫` for unit `ψ`.
* `Cslib.Quantum.exists_groundState`: existence of a unit ground-state eigenvector attaining
  `groundEnergy hH`.
* `Cslib.Quantum.isEigenvector_of_rayleigh_eq_groundEnergy`: any state attaining the Rayleigh
  minimum is a ground-state eigenvector.
* `Cslib.Quantum.kkr_projection_lemma_rayleigh`: operator-form Kempe–Kitaev–Regev projection
  lemma on any complex Hilbert space ([KempeKitaevRegev2006]).
* `Cslib.Quantum.kkr_projection_lemma`: matrix-form two-sided ground-energy enclosure
  `λS - J² / (Δ - 2 J) ≤ groundEnergy (hH₁.add hH₂) ≤ λS`.

## References

* [J. Kempe, A. Kitaev, O. Regev, *The Complexity of the Local Hamiltonian Problem*]
  [KempeKitaevRegev2006].
* [A. Yu. Kitaev, A. H. Shen, M. N. Vyalyi, *Classical and Quantum Computation*]
  [KitaevShenVyalyi2002].
* [S. Bravyi, D. P. DiVincenzo, R. Oliveira, B. M. Terhal,
  *The Complexity of Stoquastic Local Hamiltonian Problems*][BravyiDiVincenzoOliveiraTerhal2008].
-/

public section

namespace Cslib.Quantum

open Finset Matrix
open scoped InnerProductSpace

/-! ### Elementary inner-product and matrix helpers -/

section Helpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

private theorem re_inner_self_eq_norm_sq (x : V) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖x‖ : ℂ) ^ 2).re = ‖x‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- A Hermitian matrix induces a self-adjoint continuous linear endomorphism on `EuclideanSpace`. -/
theorem adjoint_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℂ) H) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) H := by
  change star (Matrix.toEuclideanCLM (𝕜 := ℂ) H) = Matrix.toEuclideanCLM (𝕜 := ℂ) H
  rw [← map_star]
  exact congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ)) hH.eq

/-- Entrywise expansion of the complex inner product `⟪ψ, H φ⟫` on `EuclideanSpace ℂ ι`. -/
theorem inner_toEuclideanCLM_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (ψ φ : EuclideanSpace ℂ ι) :
    ⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) H φ⟫_ℂ =
      ∑ i : ι, ∑ j : ι, star (ψ.ofLp i) * H i j * φ.ofLp j := by
  sum_ring [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct,
    Matrix.mulVec, Pi.star_apply]

end Helpers

/-! ### Ground-state energy and Rayleigh–Ritz characterization -/

section GroundEnergy

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The **ground-state energy** of a Hermitian matrix `H : Matrix ι ι ℂ`, defined as the minimum
of its real eigenvalues `hH.eigenvalues`. -/
noncomputable def groundEnergy {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues

/-- Unfolding equation for the opaque `groundEnergy` definition. -/
theorem groundEnergy_eq_inf' {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    groundEnergy hH = Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues := by
  rfl

/-- Every eigenvalue of a Hermitian matrix is at least `groundEnergy hH`. -/
theorem groundEnergy_le_eigenvalue {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    groundEnergy hH ≤ hH.eigenvalues i :=
  Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)

/-- Spectral gap decomposition of the Rayleigh excess `Re ⟪ψ, H ψ⟫ - λ_min ‖ψ‖²`. -/
private theorem rayleigh_sub_groundEnergy_mul_norm_sq {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ ι) :
    (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ⟫_ℂ).re - groundEnergy hH * ‖ψ‖ ^ 2 =
      ∑ i : ι, (hH.eigenvalues i - groundEnergy hH) * ‖hH.eigenvectorBasis.repr ψ i‖ ^ 2 := by
  have hre : (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ⟫_ℂ).re =
      ∑ i : ι, hH.eigenvalues i * ‖hH.eigenvectorBasis.repr ψ i‖ ^ 2 := by
    rw [Cslib.ForMathlib.Matrix.IsHermitian.toEuclideanCLM_eq_sum_eigenvectorBasis hH ψ,
      inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, mul_assoc, hH.eigenvectorBasis.repr_apply_apply, ← inner_conj_symm,
      RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_to_complex.symm, RCLike.re_ofReal_mul,
      RCLike.ofReal_re, RCLike.norm_conj]
  have hnorm : ‖ψ‖ ^ 2 = ∑ i : ι, ‖hH.eigenvectorBasis.repr ψ i‖ ^ 2 := by
    rw [← hH.eigenvectorBasis.repr.norm_map ψ, PiLp.norm_sq_eq_of_L2]
  sum_ring [hre, hnorm]

/-- Variational Rayleigh–Ritz lower bound for arbitrary vectors:
`groundEnergy hH * ‖ψ‖² ≤ Re ⟪ψ, H ψ⟫`. -/
theorem groundEnergy_mul_norm_sq_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (ψ : EuclideanSpace ℂ ι) :
    groundEnergy hH * ‖ψ‖ ^ 2 ≤ (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ⟫_ℂ).re := by
  have hnonneg :
      0 ≤ ∑ i : ι, (hH.eigenvalues i - groundEnergy hH) *
        ‖hH.eigenvectorBasis.repr ψ i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (groundEnergy_le_eigenvalue hH i)) (sq_nonneg _)
  linarith [rayleigh_sub_groundEnergy_mul_norm_sq hH ψ]

/-- Unit-vector Rayleigh–Ritz lower bound: for any normalized state `‖ψ‖ = 1`,
`groundEnergy hH ≤ Re ⟪ψ, H ψ⟫`. -/
theorem groundEnergy_le_rayleigh {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    groundEnergy hH ≤ (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ⟫_ℂ).re := by
  have h := groundEnergy_mul_norm_sq_le hH ψ
  rw [hψ, one_pow, mul_one] at h
  exact h

/-- Existence of a unit ground-state eigenvector attaining `groundEnergy hH`. -/
theorem exists_groundState {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    ∃ ψ : EuclideanSpace ℂ ι,
      ‖ψ‖ = 1 ∧
      Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ = (groundEnergy hH : ℂ) • ψ ∧
      (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ⟫_ℂ).re = groundEnergy hH := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues
  have heig : hH.eigenvalues i₀ = groundEnergy hH := hi₀.symm
  refine ⟨hH.eigenvectorBasis i₀, hH.eigenvectorBasis.orthonormal.1 i₀, ?_, ?_⟩
  · rw [Cslib.ForMathlib.Matrix.IsHermitian.toEuclideanCLM_eigenvectorBasis hH i₀,
      RCLike.ofReal_eq_complex_ofReal, heig]
  · rw [Cslib.ForMathlib.Matrix.IsHermitian.toEuclideanCLM_eigenvectorBasis hH i₀,
      RCLike.ofReal_eq_complex_ofReal, heig,
      inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      re_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 i₀]
    ring

/-- Any state attaining the Rayleigh minimum `Re ⟪ψ, H ψ⟫ = groundEnergy hH * ‖ψ‖²` is a
ground-state eigenvector of `H`. -/
theorem isEigenvector_of_rayleigh_eq_groundEnergy {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ ι}
    (hmin : (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ⟫_ℂ).re = groundEnergy hH * ‖ψ‖ ^ 2) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ = (groundEnergy hH : ℂ) • ψ := by
  set b := hH.eigenvectorBasis
  have hsum0 :
      ∑ i : ι, (hH.eigenvalues i - groundEnergy hH) * ‖b.repr ψ i‖ ^ 2 = 0 := by
    linarith [rayleigh_sub_groundEnergy_mul_norm_sq hH ψ]
  have hterm0 :
      ∀ i ∈ (Finset.univ : Finset ι),
        (hH.eigenvalues i - groundEnergy hH) * ‖b.repr ψ i‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (sub_nonneg.mpr (groundEnergy_le_eigenvalue hH i)) (sq_nonneg _)).mp hsum0
  rw [Cslib.ForMathlib.Matrix.IsHermitian.toEuclideanCLM_eq_sum_eigenvectorBasis hH ψ]
  conv_rhs => rw [← b.sum_repr ψ, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, RCLike.ofReal_eq_complex_ofReal]
  rcases mul_eq_zero.mp (hterm0 i (Finset.mem_univ i)) with hdiff | hnorm
  · rw [sub_eq_zero.mp hdiff]
  · rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm), mul_zero, mul_zero]

/-- If `μ * ‖ψ‖² ≤ Re ⟪ψ, H ψ⟫` for every `ψ`, then `μ ≤ groundEnergy hH`. -/
theorem le_groundEnergy_of_rayleigh {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {μ : ℝ}
    (hbound : ∀ ψ : EuclideanSpace ℂ ι,
      μ * ‖ψ‖ ^ 2 ≤ (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ⟫_ℂ).re) :
    μ ≤ groundEnergy hH := by
  obtain ⟨ψ, hψ_norm, _, hψ_ray⟩ := exists_groundState hH
  have h := hbound ψ
  rw [hψ_norm, one_pow, mul_one, hψ_ray] at h
  exact h

/-- Variational pinning: if `μ` is a universal Rayleigh lower bound and is attained by a unit
state, then `groundEnergy hH = μ`. -/
theorem groundEnergy_eq_of_rayleigh {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {μ : ℝ}
    (hlow : ∀ ψ : EuclideanSpace ℂ ι,
      μ * ‖ψ‖ ^ 2 ≤ (⟪ψ, Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ⟫_ℂ).re)
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀_norm : ‖ψ₀‖ = 1)
    (hψ₀_ray : (⟪ψ₀, Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ₀⟫_ℂ).re = μ) :
    groundEnergy hH = μ :=
  le_antisymm (hψ₀_ray ▸ groundEnergy_le_rayleigh hH hψ₀_norm)
    (le_groundEnergy_of_rayleigh hH hlow)

/-- Any nonzero eigenvector of `H` with real eigenvalue `μ` certifies `groundEnergy hH ≤ μ`. -/
theorem groundEnergy_le_of_eigenvector {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {ψ : EuclideanSpace ℂ ι} {μ : ℝ} (hψ : ψ ≠ 0)
    (heig : Matrix.toEuclideanCLM (𝕜 := ℂ) H ψ = (μ : ℂ) • ψ) :
    groundEnergy hH ≤ μ := by
  have h := groundEnergy_mul_norm_sq_le hH ψ
  rw [heig, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    re_inner_self_eq_norm_sq] at h
  have hpos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  nlinarith

end GroundEnergy

/-! ### Kempe–Kitaev–Regev (2006) Projection Lemma -/

section ProjectionLemma

/-- Cauchy–Schwarz lower bound on `Re ⟪x, H₂ y⟫` from an operator-norm bound `‖H₂ y‖ ≤ J ‖y‖`. -/
private theorem neg_mul_norm_le_re_inner
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {H₂ : V →L[ℂ] V} {J : ℝ} (hH₂_norm : ∀ ψ, ‖H₂ ψ‖ ≤ J * ‖ψ‖) (x y : V) :
    -(J * ‖x‖ * ‖y‖) ≤ (⟪x, H₂ y⟫_ℂ).re := by
  have h1 : -(⟪x, H₂ y⟫_ℂ).re ≤ ‖⟪x, H₂ y⟫_ℂ‖ := by
    have hneg := Complex.re_le_norm (-⟪x, H₂ y⟫_ℂ)
    rwa [Complex.neg_re, norm_neg] at hneg
  have h2 : ‖⟪x, H₂ y⟫_ℂ‖ ≤ ‖x‖ * ‖H₂ y‖ := norm_inner_le_norm x (H₂ y)
  have h3 : ‖x‖ * ‖H₂ y‖ ≤ ‖x‖ * (J * ‖y‖) :=
    mul_le_mul_of_nonneg_left (hH₂_norm y) (norm_nonneg x)
  linarith

/-- Quadratic completion step of the KKR projection lemma:
`D * (quad - bound) = (J a - D b)² + D (J - λ_S) b² + J² b² ≥ 0` where `D = Δ - 2 J > 0`. -/
private theorem kkr_quadratic_completion {Δ J lamS a b : ℝ}
    (hΔ : 2 * J < Δ) (hlamS_le_J : lamS ≤ J) :
    (lamS - J ^ 2 / (Δ - 2 * J)) * (a ^ 2 + b ^ 2) ≤
      lamS * a ^ 2 - 2 * J * a * b + (Δ - J) * b ^ 2 := by
  have hD_pos : 0 < Δ - 2 * J := sub_pos.mpr hΔ
  have hD_ne : Δ - 2 * J ≠ 0 := ne_of_gt hD_pos
  have hid :
      (Δ - 2 * J) *
        ((lamS * a ^ 2 - 2 * J * a * b + (Δ - J) * b ^ 2) -
          (lamS - J ^ 2 / (Δ - 2 * J)) * (a ^ 2 + b ^ 2)) =
      (J * a - (Δ - 2 * J) * b) ^ 2 + (Δ - 2 * J) * (J - lamS) * b ^ 2 + J ^ 2 * b ^ 2 := by
    field_simp [hD_ne]
    ring
  have hquad_nonneg :
      0 ≤ (Δ - 2 * J) *
        ((lamS * a ^ 2 - 2 * J * a * b + (Δ - J) * b ^ 2) -
          (lamS - J ^ 2 / (Δ - 2 * J)) * (a ^ 2 + b ^ 2)) := by
    rw [hid]
    have ht1 : 0 ≤ (J * a - (Δ - 2 * J) * b) ^ 2 := sq_nonneg _
    have ht2 : 0 ≤ (Δ - 2 * J) * (J - lamS) * b ^ 2 :=
      mul_nonneg (mul_nonneg (le_of_lt hD_pos) (sub_nonneg.mpr hlamS_le_J)) (sq_nonneg _)
    have ht3 : 0 ≤ J ^ 2 * b ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hsub := nonneg_of_mul_nonneg_right hquad_nonneg hD_pos
  linarith

/-- **Kempe–Kitaev–Regev Projection Lemma** (operator Rayleigh form, [KempeKitaevRegev2006]): let
`H₁, H₂` be self-adjoint bounded operators on a complex Hilbert space `V`, and let `P` be an
orthogonal projection onto a subspace `S ⊆ ker H₁` such that:
- `H₁` has spectral gap at least `Δ > 2 J` on `S⊥ = ker P`,
- `‖H₂ ψ‖ ≤ J ‖ψ‖` for all `ψ` (`J ≥ 0`), and
- `H₂` is bounded below by `λS ≤ J` on `S`.

Then for every `ψ : V`,
`(λS - J² / (Δ - 2 J)) * ‖ψ‖² ≤ Re ⟪ψ, (H₁ + H₂) ψ⟫`. -/
theorem kkr_projection_lemma_rayleigh
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (H₁ H₂ P : V →L[ℂ] V)
    (hH₁_sa : ContinuousLinearMap.adjoint H₁ = H₁)
    (hH₂_sa : ContinuousLinearMap.adjoint H₂ = H₂)
    (hP_idemp : P * P = P)
    (hP_sa : ContinuousLinearMap.adjoint P = P)
    (hH₁_ker : ∀ u, H₁ (P u) = 0)
    {Δ J lamS : ℝ} (hΔ : 2 * J < Δ)
    (hgap : ∀ v, P v = 0 → Δ * ‖v‖ ^ 2 ≤ (⟪v, H₁ v⟫_ℂ).re)
    (hH₂_norm : ∀ ψ, ‖H₂ ψ‖ ≤ J * ‖ψ‖)
    (hlamS_le_J : lamS ≤ J)
    (hlamS : ∀ u, P u = u → lamS * ‖u‖ ^ 2 ≤ (⟪u, H₂ u⟫_ℂ).re)
    (ψ : V) :
    (lamS - J ^ 2 / (Δ - 2 * J)) * ‖ψ‖ ^ 2 ≤ (⟪ψ, (H₁ + H₂) ψ⟫_ℂ).re := by
  set u : V := P ψ
  set v : V := ψ - P ψ
  have hψ_eq : ψ = u + v := by simp only [u, v, add_sub_cancel]
  have hP_apply : ∀ w : V, P (P w) = P w := fun w =>
    congrArg (fun f : V →L[ℂ] V => f w) hP_idemp
  have hPv : P v = 0 := by simp only [v, map_sub, hP_apply, sub_self]
  have huv_orth : ⟪u, v⟫_ℂ = 0 := by
    have hadj := ContinuousLinearMap.adjoint_inner_right P ψ v
    rw [hP_sa] at hadj
    rw [show u = P ψ from rfl, ← hadj, hPv, inner_zero_right]
  have hpyth : ‖ψ‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have h1 := congrArg Complex.re (inner_add_add_self (𝕜 := ℂ) u v)
    have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv_orth, map_zero]
    rw [hψ_eq]
    simp only [re_inner_self_eq_norm_sq, Complex.add_re, huv_orth, hvu, Complex.zero_re] at h1
    linarith
  have hH₁_re : Δ * ‖v‖ ^ 2 ≤ (⟪ψ, H₁ ψ⟫_ℂ).re := by
    have hH₁u : H₁ u = 0 := hH₁_ker ψ
    have hinner : ⟪ψ, H₁ ψ⟫_ℂ = ⟪v, H₁ v⟫_ℂ := by
      rw [hψ_eq, map_add, hH₁u, zero_add, inner_add_left]
      have hu_H₁v : ⟪u, H₁ v⟫_ℂ = 0 := by
        have hadj := ContinuousLinearMap.adjoint_inner_right H₁ u v
        rw [hH₁_sa] at hadj
        rw [hadj, hH₁u, inner_zero_left]
      rw [hu_H₁v, zero_add]
    rw [hinner]
    exact hgap v hPv
  have hH₂_symm : (⟪v, H₂ u⟫_ℂ).re = (⟪u, H₂ v⟫_ℂ).re := by
    have hadj := ContinuousLinearMap.adjoint_inner_right H₂ v u
    rw [hH₂_sa] at hadj
    rw [hadj, ← inner_conj_symm, Complex.conj_re]
  have hH₂_expand :
      (⟪ψ, H₂ ψ⟫_ℂ).re =
        (⟪u, H₂ u⟫_ℂ).re + 2 * (⟪u, H₂ v⟫_ℂ).re + (⟪v, H₂ v⟫_ℂ).re := by
    rw [hψ_eq, map_add, inner_add_left, inner_add_right, inner_add_right]
    simp only [Complex.add_re]
    linarith [hH₂_symm]
  have hu_H₂ : lamS * ‖u‖ ^ 2 ≤ (⟪u, H₂ u⟫_ℂ).re := hlamS u (hP_apply ψ)
  have hcross : -(J * ‖u‖ * ‖v‖) ≤ (⟪u, H₂ v⟫_ℂ).re := neg_mul_norm_le_re_inner hH₂_norm u v
  have hv_H₂ : -(J * ‖v‖ ^ 2) ≤ (⟪v, H₂ v⟫_ℂ).re := by
    have hv := neg_mul_norm_le_re_inner hH₂_norm v v
    nlinarith
  have htotal :
      lamS * ‖u‖ ^ 2 - 2 * J * ‖u‖ * ‖v‖ + (Δ - J) * ‖v‖ ^ 2 ≤ (⟪ψ, (H₁ + H₂) ψ⟫_ℂ).re := by
    rw [add_apply, inner_add_right, Complex.add_re]
    linarith
  rw [hpyth]
  exact (kkr_quadratic_completion hΔ hlamS_le_J).trans htotal

/-- **Kempe–Kitaev–Regev Projection Lemma** (matrix-form two-sided enclosure,
[KempeKitaevRegev2006]): for Hermitian matrices `H₁, H₂ : Matrix ι ι ℂ` and an orthogonal
projection `P` onto `S ⊆ ker H₁` with spectral gap `Δ > 2 J` on `S⊥` and perturbation bound
`‖H₂‖ ≤ J`, if `lamS` is the minimum Rayleigh quotient of `H₂` on `S` (attained at a unit vector
`u ∈ S`), then `lamS - J² / (Δ - 2 J) ≤ groundEnergy (hH₁.add hH₂) ≤ lamS`. -/
theorem kkr_projection_lemma {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {H₁ H₂ : Matrix ι ι ℂ} (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (P : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hP_idemp : P * P = P)
    (hP_sa : ContinuousLinearMap.adjoint P = P)
    (hH₁_ker : ∀ u, Matrix.toEuclideanCLM (𝕜 := ℂ) H₁ (P u) = 0)
    {Δ J lamS : ℝ} (hΔ : 2 * J < Δ)
    (hgap : ∀ v, P v = 0 →
      Δ * ‖v‖ ^ 2 ≤ (⟪v, Matrix.toEuclideanCLM (𝕜 := ℂ) H₁ v⟫_ℂ).re)
    (hH₂_norm : ∀ ψ, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H₂ ψ‖ ≤ J * ‖ψ‖)
    (hlamS_le : ∀ u, P u = u →
      lamS * ‖u‖ ^ 2 ≤ (⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) H₂ u⟫_ℂ).re)
    (hlamS_att : ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ P u = u ∧
      (⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) H₂ u⟫_ℂ).re = lamS) :
    lamS - J ^ 2 / (Δ - 2 * J) ≤ groundEnergy (hH₁.add hH₂) ∧
      groundEnergy (hH₁.add hH₂) ≤ lamS := by
  obtain ⟨u, hu_norm, hu_P, hu_ray⟩ := hlamS_att
  have hlamS_le_J : lamS ≤ J := by
    have h1 : (⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) H₂ u⟫_ℂ).re ≤
        ‖⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) H₂ u⟫_ℂ‖ := Complex.re_le_norm _
    have h2 : ‖⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) H₂ u⟫_ℂ‖ ≤
        ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H₂ u‖ := norm_inner_le_norm _ _
    have h3 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) H₂ u‖ ≤ J * ‖u‖ := hH₂_norm u
    rw [hu_norm, one_mul] at h2
    rw [hu_norm, mul_one] at h3
    linarith
  constructor
  · refine le_groundEnergy_of_rayleigh (hH₁.add hH₂) fun ψ => ?_
    rw [map_add (Matrix.toEuclideanCLM (𝕜 := ℂ)) H₁ H₂]
    exact kkr_projection_lemma_rayleigh
      (Matrix.toEuclideanCLM (𝕜 := ℂ) H₁) (Matrix.toEuclideanCLM (𝕜 := ℂ) H₂) P
      (adjoint_toEuclideanCLM hH₁) (adjoint_toEuclideanCLM hH₂)
      hP_idemp hP_sa hH₁_ker hΔ hgap hH₂_norm hlamS_le_J hlamS_le ψ
  · have hray_add : (⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) (H₁ + H₂) u⟫_ℂ).re = lamS := by
      rw [map_add, add_apply, ← hu_P, hH₁_ker u, zero_add, hu_P]
      exact hu_ray
    exact hray_add ▸ groundEnergy_le_rayleigh (hH₁.add hH₂) hu_norm

end ProjectionLemma

end Cslib.Quantum

end
