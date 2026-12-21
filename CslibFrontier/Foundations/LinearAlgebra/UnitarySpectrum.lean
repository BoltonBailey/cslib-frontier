/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/InnerProductSpace/Spectrum.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Spectral decomposition of finite-dimensional complex unitaries

Any linear isometry equivalence `R : E ≃ₗᵢ[ℂ] E` on a finite-dimensional complex inner product
space admits an orthonormal basis of eigenvectors with unit-modulus eigenvalues `μ k + I * ν k`
(`LinearIsometryEquiv.exists_orthonormalBasis_eigenvectors`), constructed by simultaneously
diagonalizing its commuting Hermitian part `(R + R⁻¹) / 2` and skew-Hermitian part
`-I (R - R⁻¹) / 2`.

## Main results

* `LinearIsometryEquiv.exists_orthonormalBasis_eigenvectors`: unitary diagonalization on
  finite-dimensional complex inner product spaces.
-/

public section

namespace LinearIsometryEquiv

/-- Any unitary on a finite-dimensional complex inner product space has an orthonormal basis of
eigenvectors with unit-modulus eigenvalues `μ k + I * ν k`. -/
theorem exists_orthonormalBasis_eigenvectors
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (R : E ≃ₗᵢ[ℂ] E) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ E)) ℂ E)
      (μ ν : Fin (Module.finrank ℂ E) → ℝ),
      (∀ k, (μ k) ^ 2 + (ν k) ^ 2 = 1) ∧
      (∀ k, R (b k) = ((μ k : ℂ) + Complex.I * (ν k : ℂ)) • b k) := by
  let H : E →ₗ[ℂ] E := (1 / 2 : ℂ) • (R.toLinearMap + R.symm.toLinearMap)
  let K : E →ₗ[ℂ] E := (-Complex.I / 2 : ℂ) • (R.toLinearMap - R.symm.toLinearMap)
  have hR_star : star R.toLinearMap = R.symm.toLinearMap := R.adjoint_toLinearMap_eq_symm
  have hRm_star : star R.symm.toLinearMap = R.toLinearMap := by rw [← hR_star, star_star]
  have hR_apply : ∀ x, R.toLinearMap x = R x := fun _ => rfl
  have hRm_apply : ∀ x, R.symm.toLinearMap x = R.symm x := fun _ => rfl
  have hHsym : H.IsSymmetric := (LinearMap.isSymmetric_iff_isSelfAdjoint H).mpr <| by
    simp only [IsSelfAdjoint, H, star_smul, star_add, hR_star, hRm_star, add_comm,
      show star (1 / 2 : ℂ) = 1 / 2 by simp]
  have hKsym : K.IsSymmetric := (LinearMap.isSymmetric_iff_isSelfAdjoint K).mpr <| by
    simp only [IsSelfAdjoint, K, star_smul, star_sub, hR_star, hRm_star,
      show star (-Complex.I / 2 : ℂ) = -(-Complex.I / 2) by
        simp only [Complex.star_def, map_div₀, map_neg, Complex.conj_I, map_ofNat]
        ring,
      neg_smul, ← smul_neg, neg_sub]
  have hHK (x : E) : H (K x) = K (H x) := by
    simp only [H, K, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      map_smul, map_add, map_sub, hR_apply, hRm_apply, R.apply_symm_apply, R.symm_apply_apply]
    module
  have hR_decomp (x : E) : R x = H x + Complex.I • K x := by
    simp only [H, K, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      hR_apply, hRm_apply, smul_smul,
      show Complex.I * (-Complex.I / 2) = 1 / 2 by
        linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I]
    module
  have hKS (lam : Module.End.Eigenvalues H) :
      ∀ x ∈ Module.End.eigenspace H (lam : ℂ), K x ∈ Module.End.eigenspace H (lam : ℂ) :=
    fun x hx => by
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      rw [hHK, hx, K.map_smul]
  let v_family (lam : Module.End.Eigenvalues H) :=
    (hKsym.restrict_invariant (hKS lam)).eigenvectorBasis rfl
  let bSig := hHsym.direct_sum_isInternal.collectedOrthonormalBasis
    hHsym.orthogonalFamily_eigenspaces' v_family
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis bSig.toBasis).symm
  let b := bSig.reindex e
  let μ (k : Fin (Module.finrank ℂ E)) := Complex.re ((e.symm k).1 : ℂ)
  let ν (k : Fin (Module.finrank ℂ E)) :=
    (hKsym.restrict_invariant (hKS (e.symm k).1)).eigenvalues rfl (e.symm k).2
  have hb_eq (k) : b k = (v_family (e.symm k).1 (e.symm k).2 : E) := by
    simp [b, bSig, DirectSum.IsInternal.collectedOrthonormalBasis]
  have heig (k) : R (b k) = ((μ k : ℂ) + Complex.I * (ν k : ℂ)) • b k := by
    rw [hR_decomp,
      show H (b k) = (μ k : ℂ) • b k by
        have hre : (μ k : ℂ) = ((e.symm k).1 : ℂ) :=
          Complex.conj_eq_iff_re.mp (hHsym.conj_eigenvalue_eq_self (e.symm k).1.property)
        rw [hre, hb_eq]
        exact Module.End.mem_eigenspace_iff.mp (v_family (e.symm k).1 (e.symm k).2).property,
      show K (b k) = (ν k : ℂ) • b k from hb_eq k ▸ congrArg Subtype.val
        ((hKsym.restrict_invariant (hKS (e.symm k).1)).apply_eigenvectorBasis rfl (e.symm k).2),
      smul_smul, ← add_smul]
  refine ⟨b, μ, ν, fun k => ?_, heig⟩
  have hnorm : ‖((μ k : ℂ) + Complex.I * (ν k : ℂ))‖ = 1 := by
    simpa only [heig k, norm_smul, b.orthonormal.1 k, mul_one] using R.norm_map (b k)
  rw [← Complex.normSq_add_mul_I (μ k) (ν k), mul_comm (ν k : ℂ) Complex.I, ← Complex.sq_norm,
    hnorm, one_pow]

end LinearIsometryEquiv
