/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Quantum.DensityMatrix
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral

/-!
# Vector expectations and scalar invariance of pure states

The projector of a scalar multiple scales by the scalar times its conjugate. In particular,
global phases disappear from the existing density-matrix representation. Pairing a pure
state with an operator under the trace gives the corresponding vector expectation.

## Main results

* `Cslib.Quantum.pureState_smul`: the exact scalar multiplication rule.
* `Cslib.Quantum.pureState_smul_of_norm_eq_one`: global phases leave the projector unchanged.
* `Cslib.Quantum.trace_mul_pureState`: the trace pairing is the vector expectation.
* `Cslib.Quantum.trace_pureState_mul_pureState`: the trace of a product of two pure states is the
  squared inner-product modulus.
* `Cslib.Quantum.mul_pureState_mul_conjTranspose`: conjugation of a pure state by a matrix.
* `Cslib.Quantum.hermitian_eq_sum_pureState`: spectral decomposition of a Hermitian matrix as a
  weighted sum of pure-state projectors.
* `Cslib.Quantum.isDensityMatrix_posSemidef_one_sub`: any density matrix `ρ` satisfies `0 ≤ I - ρ`.
-/

public section

namespace Cslib.Quantum

open Matrix

variable {ι : Type*}

/-- The outer product of a unit vector is idempotent. -/
theorem pureState_mul_self_of_norm_eq_one [Fintype ι] (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    pureState ψ * pureState ψ = pureState ψ := by
  have h : pureState ψ = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by
    ext i j
    simp only [pureState_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [h, Matrix.vecMulVec_mul_vecMulVec,
    Cslib.ForMathlib.EuclideanSpace.star_dotProduct_self_eq_norm_sq,
    hψ, Complex.ofReal_one, one_pow, one_smul]

/-- Multiplying a vector by a scalar scales its projector by the squared scalar modulus. -/
theorem pureState_smul (c : ℂ) (ψ : EuclideanSpace ℂ ι) :
    pureState (c • ψ) = (c * star c) • pureState ψ := by
  ext i j
  simp [pureState_apply, mul_mul_mul_comm]

/-- A real scalar multiplies the pure-state matrix by its square. -/
theorem pureState_real_smul (r : ℝ) (ψ : EuclideanSpace ℂ ι) :
    pureState (r • ψ) = r ^ 2 • pureState ψ := by
  rw [← algebraMap_smul ℂ r ψ, pureState_smul, ← algebraMap_smul ℂ (r ^ 2) (pureState ψ)]
  change (((r : ℂ) * star (r : ℂ)) • pureState ψ) = ((↑(r ^ 2) : ℂ) • pureState ψ)
  rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow, pow_two]

/-- A global phase has no effect on a pure-state density matrix. -/
theorem pureState_smul_of_norm_eq_one (c : ℂ) (hc : ‖c‖ = 1)
    (ψ : EuclideanSpace ℂ ι) : pureState (c • ψ) = pureState ψ := by
  rw [pureState_smul]
  have h : c * star c = 1 := by
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
  rw [h, one_smul]

/-- The zero vector determines the zero pure-state matrix. -/
@[simp] theorem pureState_zero : pureState (0 : EuclideanSpace ℂ ι) = 0 := by
  ext i j
  simp [pureState_apply]

/-- The signs of a vector determine the same pure-state density matrix. -/
@[simp] theorem pureState_neg (ψ : EuclideanSpace ℂ ι) : pureState (-ψ) = pureState ψ := by
  simpa only [neg_one_smul] using
    pureState_smul_of_norm_eq_one (-1) (by simp) ψ

/-- The trace pairing with a pure-state density matrix is the vector expectation. -/
theorem trace_mul_pureState [Fintype ι] (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (M * pureState ψ).trace = star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp) := by
  have hp : pureState ψ = Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by
    ext i j
    exact pureState_apply ψ i j
  rw [hp, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

/-- The trace of the product of two pure-state projectors is their squared overlap:
`Tr(|ψ⟩⟨ψ| |φ⟩⟨φ|) = |⟨ψ, φ⟩|²`. -/
theorem trace_pureState_mul_pureState [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) :
    (pureState ψ * pureState φ).trace = ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) := by
  have h (u : EuclideanSpace ℂ ι) : pureState u = Matrix.vecMulVec u.ofLp (star u.ofLp) := by
    ext i j
    exact pureState_apply u i j
  rw [h ψ, h φ, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul,
    smul_eq_mul, dotProduct_comm (v := star ψ.ofLp), ← EuclideanSpace.inner_eq_star_dotProduct,
    ← EuclideanSpace.inner_eq_star_dotProduct, ← inner_conj_symm, Complex.conj_mul',
    Complex.norm_conj, Complex.ofReal_pow]

/-- Conjugating a pure-state projector `|ψ⟩⟨ψ|` by a matrix `M` gives `|M ψ⟩⟨M ψ|`. -/
theorem mul_pureState_mul_conjTranspose [Fintype ι] (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    M * pureState ψ * Mᴴ = pureState (WithLp.toLp 2 (M.mulVec ψ.ofLp)) := by
  ext a b
  simp only [Matrix.mul_apply, pureState_apply, conjTranspose_apply, mulVec, dotProduct]
  rw [Finset.sum_mul]
  conv_lhs => arg 2; ext j; rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_mul, mul_assoc, mul_assoc, ← mul_assoc (M a j)]

/-- Spectral decomposition of a Hermitian matrix as a real-weighted sum of pure-state projectors
onto its orthonormal eigenbasis. -/
theorem hermitian_eq_sum_pureState [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}
    (hH : H.IsHermitian) :
    H = ∑ i : ι, ((hH.eigenvalues i : ℝ) : ℂ) • pureState (hH.eigenvectorBasis i) := by
  let U : Matrix ι ι ℂ := hH.eigenvectorUnitary
  have hspec : H = U * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := hH.spectral_theorem
  ext a b
  have hab := congrFun (congrFun hspec a) b
  rw [hab]
  simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, pureState_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hva : U a i = (hH.eigenvectorBasis i).ofLp a := hH.eigenvectorUnitary_apply a i
  have hvb : U b i = (hH.eigenvectorBasis i).ofLp b := hH.eigenvectorUnitary_apply b i
  rw [hva, hvb, mul_assoc, mul_left_comm]

section
open scoped MatrixOrder ComplexOrder

/-- A density matrix satisfies `0 ≤ I - ρ`. -/
theorem isDensityMatrix_posSemidef_one_sub [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : ((1 : Matrix ι ι ℂ) - ρ).PosSemidef := by
  have hH : ρ.IsHermitian := hρ.posSemidef.isHermitian
  have hnn : ∀ i, 0 ≤ hH.eigenvalues i := hH.posSemidef_iff_eigenvalues_nonneg.mp hρ.posSemidef
  have hsum : ∑ i, hH.eigenvalues i = 1 := by
    have htr := congrArg Complex.re hH.trace_eq_sum_eigenvalues
    rw [hρ.trace_eq_one, Complex.one_re, Complex.re_sum] at htr
    simpa [RCLike.ofReal_re] using htr.symm
  have hle1 (i : ι) : hH.eigenvalues i ≤ 1 :=
    hsum ▸ Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
  exact Matrix.le_iff.mp (by simpa only [one_smul] using hH.le_smul_one_iff_eigenvalues_le.mpr hle1)

end

end Cslib.Quantum
