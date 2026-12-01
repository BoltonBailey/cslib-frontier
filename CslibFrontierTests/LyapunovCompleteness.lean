/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests of the completeness of the Lyapunov certificates)

import CslibFrontier.Algorithms.LinearAlgebra.SparseLyapunovCertificate
import CslibFrontier.Algorithms.LinearAlgebra.ImpulseCertificate

/-! # Completeness of the dense Lyapunov certificate, and a stable matrix with no banded one

The companion matrix `A = !![0, 1, 0; 0, 0, 1; -1, -2, -2]` of `(s + 1) (s² + s + 1)`, with
eigenvalues `-1` and `(-1 ± i √3) / 2`, is Hurwitz by the definition. No certificate is written
by hand:

* `exists_cert`: the completeness theorem `LyapunovCert.exists_check_iff_isHurwitz` gives a
  dense `P` and accepted `LDLᵀ` witnesses;
* `sparse_check_eq_false_of_tridiagonal`: no sparse certificate whose `P` is tridiagonal is
  accepted. Entry `(0, 0)` of `-(Aᵀ P + P A)` is `-2 A₂₀ P₂₀ = 2 P₂₀`, since column `0` of `A`
  has its only nonzero entry in row `2`; a tridiagonal `P` has `P₂₀ = 0`, so the residual is not
  positive definite. Completeness of the banded checker can therefore only be relative to the
  pattern of `P`;
* `exists_energyCert`: with `B = e₂` and `C = e₀ᵀ`, the transfer function
  `1 / ((s + 1) (s² + s + 1))` has an accepted exact energy certificate, by
  `EnergyCert.exists_check_iff_isHurwitz`, and its energy is the integral of `h²`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LyapunovCompleteness

open Matrix Mathlib.Tactic.Matrix Cslib.LinearAlgebra

/-- The rows of the companion matrix of `s³ + 2 s² + 2 s + 1 = (s + 1) (s² + s + 1)`. -/
def Arows : List (List ℚ) := [[0, 1, 0], [0, 0, 1], [-1, -2, -2]]

/-- The companion matrix over `ℝ`. -/
abbrev Areal : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; -1, -2, -2]

theorem map_Arows : (ofLists 3 3 Arows).map ((↑) : ℚ → ℝ) = Areal := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Arows, ofLists_apply, ofList_apply]

/-- A root of `μ² + μ + 1` has real part `-1/2`, in particular negative. -/
theorem re_neg_of_sq_add_add_one {μ : ℂ} (h : μ ^ 2 + μ + 1 = 0) : μ.re < 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re, Complex.add_im,
    Complex.mul_im, Complex.one_im, Complex.zero_im] at hre him
  by_contra hx
  have hy : μ.im = 0 := by
    have : μ.im * (2 * μ.re + 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · linarith
  rw [hy] at hre
  nlinarith

/-- `Areal` is Hurwitz from the definition: `det (μ I - A) = (μ + 1) (μ² + μ + 1)`. -/
theorem isHurwitz_Areal : Areal.IsHurwitz := by
  intro μ hμ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not, det_fin_three] at hμ
  have h : (μ + 1) * (μ ^ 2 + μ + 1) = 0 := by
    rw [← hμ]
    simp [Areal]
    ring
  rcases mul_eq_zero.1 h with h | h
  · rw [eq_neg_of_add_eq_zero_left h]
    norm_num
  · exact re_neg_of_sq_add_add_one h

/-- **A certificate from completeness.** Some `P` and some `LDLᵀ` witnesses are accepted for the
companion matrix. -/
theorem exists_cert : ∃ (P : List (List ℚ)) (c : LyapunovCert), c.check 3 Arows P = true :=
  LyapunovCert.exists_check_iff_isHurwitz.2 ⟨by decide +kernel, map_Arows ▸ isHurwitz_Areal⟩

/-- The sparse rows of the companion matrix. -/
def Asparse : List (List (ℕ × ℚ)) := [[(1, 1)], [(2, 1)], [(0, -1), (1, -2), (2, -2)]]

/-- **No tridiagonal certificate.** No sparse Lyapunov certificate whose `P` vanishes outside the
tridiagonal band is accepted for the companion matrix, although the matrix is Hurwitz and has a
dense certificate (`exists_cert`). -/
theorem sparse_check_eq_false_of_tridiagonal (c : SparseLyapunovCert) (P : List (List (ℕ × ℚ)))
    (hP : ∀ i j : Fin 3, (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i → ofSparse 3 3 P i j = 0) :
    c.check 3 Asparse P = false := by
  by_contra h
  obtain ⟨-, hQ⟩ := SparseLyapunovCert.posDef_of_check (Bool.eq_true_of_not_eq_false h)
  have h₂₀ := hP 2 0 (by decide)
  have h₀₂ := hP 0 2 (by decide)
  have hpos := hQ.dotProduct_mulVec_pos (x := ![1, 0, 0]) (by simp)
  simp [ofSparse_apply] at h₂₀ h₀₂
  simp [Asparse, ofSparse_apply, sparseGet_cons, dotProduct, mulVec, Fin.sum_univ_three,
    Matrix.mul_apply, h₂₀, h₀₂] at hpos

/-- The model `ẋ = A x + e₂ u`, `y = x₀` with the companion matrix. -/
def companion : RatLTI 3 1 1 := ⟨Arows, [[0], [0], [1]], [[1, 0, 0]], [[0]]⟩

/-- **An exact energy certificate from completeness**, whose energy is the impulse-response
energy. -/
theorem exists_energyCert : ∃ c : EnergyCert, c.check companion = true ∧
    ∫ t in Set.Ioi 0, ∑ i, ∑ j, companion.toSystem.responseKernel t i j ^ 2 = c.energy := by
  obtain ⟨c, hc⟩ := (EnergyCert.exists_check_iff_isHurwitz (G := companion)).2
    ⟨by decide +kernel, by
      rw [show companion.toSystem.A = Areal from map_Arows]
      exact isHurwitz_Areal⟩
  exact ⟨c, hc, (EnergyCert.integrableOn_Ioi_and_integral_eq hc).2⟩

end CslibFrontierTests.LyapunovCompleteness
