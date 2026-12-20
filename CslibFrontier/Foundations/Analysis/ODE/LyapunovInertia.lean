/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, next to `Mathlib/Analysis/ODE/Hurwitz.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.Hurwitz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Indefinite Lyapunov functions for matrices with an unstable eigenvalue

If the real square matrix `A` has an eigenvalue `μ` with `re μ > 0`, this module constructs the
data of a Lyapunov instability argument: a rational rate `0 < ε < re μ`, a symmetric `P` with

  `(A - ε • 1)ᵀ P + P (A - ε • 1) = -1`

and a vector `x₀` with `x₀ᵀ P x₀ < 0`
(`Cslib.ForMathlib.Matrix.exists_shift_lyapunov_eq_neg_one_of_re_pos`). For a rational `A`, `P` and
`x₀` are rational too (`Cslib.ForMathlib.Matrix.exists_shift_lyapunov_eq_neg_one_of_map_ratCast`).
This is the existence half of the classical inertia theory of the Lyapunov equation
(Ostrowski–Schneider; Taussky), in the form the instability certificates of
`Cslib.LinearAlgebra.InstabilityCert` need.

## Proof route

*The Lyapunov map off opposite eigenvalue pairs.* `Bᵀ X + X B = 0` reads `X B = (-Bᵀ) X`, a
Sylvester equation. If `M` and `N` have no common eigenvalue, `X M = N X` forces `X = 0`
(`Cslib.ForMathlib.Matrix.eq_zero_of_mul_eq_mul_of_disjoint`): `X p(M) = p(N) X` for every
polynomial `p`, the characteristic polynomial of `M` kills `M`, and it is invertible at `N` by the
spectral mapping theorem. So the Lyapunov map of `B` is injective, hence bijective, as soon as no
two eigenvalues of `B` sum to `0`
(`Cslib.ForMathlib.Matrix.existsUnique_lyapunov_eq_of_add_ne_zero`).

*The shift.* The eigenvalues of `A - ε • 1` are `μ - ε`, so two of them sum to `0` only if
`2 ε = re (μ₁ + μ₂)` for eigenvalues `μ₁`, `μ₂` of `A`: finitely many values, which a rational
`ε ∈ (0, re μ)` avoids. For such `ε` the equation `(A - ε • 1)ᵀ P + P (A - ε • 1) = -1` has a
unique solution, symmetric, and rational when `A` is.

*Inertia.* If `P` is symmetric, `-(Bᵀ P + P B) ≻ 0` and `B` is not Hurwitz, then some
`xᵀ P x < 0` (`Cslib.ForMathlib.Matrix.exists_dotProduct_mulVec_neg_of_not_isHurwitz`): otherwise
`P ⪰ 0`, hence `P ≻ 0` (`Matrix.PosSemidef.posDef_of_lyapunov`), and Lyapunov's theorem
(`Matrix.isHurwitz_iff_exists_posDef`) makes `B` Hurwitz. `A - ε • 1` is not Hurwitz, since
`μ - ε` has positive real part. A rational `x₀` exists by density
(`Cslib.ForMathlib.Matrix.exists_dotProduct_mulVec_neg_of_map_ratCast`).

This avoids the splitting of `ℝⁿ` into stable and antistable invariant subspaces. It does not
give a solution of `Bᵀ P + P B = -Q` for *every* `B` without eigenvalues on the imaginary axis,
and no such statement holds: for `B = diagonal ![-1, 1]` the off-diagonal entry of `Bᵀ P + P B`
is `0`, so `Q = !![1, 1/2; 1/2, 1] ≻ 0` has no solution. The inertia theorem only gives some `P`
with `Bᵀ P + P B ≺ 0`; the free choice of `ε` makes that unnecessary here.

## Main results

* `Cslib.ForMathlib.Matrix.eq_zero_of_mul_eq_mul_of_disjoint`: uniqueness for the Sylvester
  equation
* `Cslib.ForMathlib.Matrix.eq_zero_of_lyapunov_eq_zero_of_add_ne_zero`,
  `Cslib.ForMathlib.Matrix.existsUnique_lyapunov_eq_of_add_ne_zero`: the Lyapunov equation of a
  real `B` with no two eigenvalues summing to `0` has exactly one solution
* `Cslib.ForMathlib.Matrix.exists_dotProduct_mulVec_neg_of_not_isHurwitz`: the inertia lemma
* `Cslib.ForMathlib.Matrix.exists_shift_lyapunov_eq_neg_one_of_re_pos`,
  `Cslib.ForMathlib.Matrix.exists_shift_lyapunov_eq_neg_one_of_map_ratCast`: the instability data,
  over `ℝ` and over `ℚ`
* `Cslib.ForMathlib.Matrix.exists_dotProduct_mulVec_neg_of_map_ratCast`: a rational quadratic form
  negative somewhere over `ℝ` is negative at a rational vector

## References

* A. Ostrowski and H. Schneider, "Some theorems on the inertia of general matrices",
  *J. Math. Anal. Appl.* 4 (1962); O. Taussky, "A generalization of a theorem of Lyapunov",
  *J. SIAM* 9 (1961). Cited for context; the results here are proved directly and do not follow
  either paper.
-/

public section

namespace Cslib.ForMathlib.Matrix

open Polynomial _root_.Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Uniqueness for the Sylvester equation.** Over an algebraically closed field, if `M` and `N`
have no common eigenvalue, then `X * M = N * X` forces `X = 0`: `X p(M) = p(N) X` for every
polynomial `p`; for the characteristic polynomial `p` of `M` the left side vanishes
(Cayley–Hamilton), while `p(N)` is invertible, its eigenvalues `p(ν)` being nonzero by the
spectral mapping theorem. -/
theorem eq_zero_of_mul_eq_mul_of_disjoint {K : Type*} [Field K] [IsAlgClosed K]
    {M N X : Matrix n n K} (hMN : Disjoint (spectrum K M) (spectrum K N)) (hX : X * M = N * X) :
    X = 0 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · ext i; exact isEmptyElim i
  have hp : ∀ p : K[X], X * aeval M p = aeval N p * X := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, mul_add, add_mul, hp, hq]
    | monomial k a =>
      induction k with
      | zero =>
        simp only [aeval_monomial, pow_zero, mul_one]
        exact (Algebra.commutes a X).symm
      | succ k ih =>
        rw [← monomial_mul_X, map_mul, map_mul, aeval_X, aeval_X, ← mul_assoc, ih, mul_assoc,
          hX, ← mul_assoc]
  have h0 : aeval N M.charpoly * X = 0 := by rw [← hp, aeval_self_charpoly, mul_zero]
  have hu : IsUnit (aeval N M.charpoly) := by
    by_contra hnu
    have h0mem : (0 : K) ∈ spectrum K (aeval N M.charpoly) := (spectrum.zero_mem_iff K).2 hnu
    rw [spectrum.map_polynomial_aeval_of_nonempty _ _
      (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K N)] at h0mem
    obtain ⟨ν, hν, hν0⟩ := h0mem
    exact hMN.ne_of_mem (mem_spectrum_iff_isRoot_charpoly.2 hν0) hν rfl
  exact hu.mul_right_eq_zero.1 h0

/-- **The Lyapunov map off opposite eigenvalue pairs.** If no two complex eigenvalues of the real
matrix `B`, equal or not, sum to `0`, then `Bᵀ X + X B = 0` forces `X = 0`: this is the
Sylvester equation `X B = (-Bᵀ) X`, and the spectrum of `-Bᵀ` is the negated spectrum of `B`
(`Cslib.ForMathlib.Matrix.eq_zero_of_mul_eq_mul_of_disjoint`). A Hurwitz `B` satisfies the
hypothesis. A `B` without eigenvalues on the imaginary axis need not: `1` and `-1` sum to `0`. -/
theorem eq_zero_of_lyapunov_eq_zero_of_add_ne_zero {B X : Matrix n n ℝ}
    (hB : ∀ μ ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ)), ∀ ν ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ)),
      μ + ν ≠ 0)
    (hX : Bᵀ * X + X * B = 0) : X = 0 := by
  set Bc := B.map (algebraMap ℝ ℂ)
  have hXc : X.map (algebraMap ℝ ℂ) * Bc = -Bcᵀ * X.map (algebraMap ℝ ℂ) := by
    have h := congrArg (algebraMap ℝ ℂ).mapMatrix hX
    simp only [map_add, map_mul, map_zero, RingHom.mapMatrix_apply, transpose_map] at h
    rw [neg_mul, eq_neg_iff_add_eq_zero, add_comm]
    exact h
  have hd : Disjoint (spectrum ℂ Bc) (spectrum ℂ (-Bcᵀ)) := by
    rw [← spectrum.neg_eq, spectrum_transpose, Set.disjoint_left]
    exact fun μ hμ hμ' => hB μ hμ (-μ) (Set.mem_neg.1 hμ') (add_neg_cancel μ)
  have h0 := eq_zero_of_mul_eq_mul_of_disjoint hd hXc
  ext i j
  simpa using congrFun (congrFun h0 i) j

/-- **Existence and uniqueness off opposite eigenvalue pairs.** If no two complex eigenvalues of
the real matrix `B` sum to `0`, then for every `Q` the Lyapunov equation `Bᵀ P + P B = -Q` has
exactly one real solution; it is symmetric when `Q` is (`Matrix.transpose_eq_of_lyapunov_eq`).
For a Hurwitz `B` this is `Cslib.ForMathlib.Matrix.IsHurwitz.existsUnique_lyapunov_eq`. -/
theorem existsUnique_lyapunov_eq_of_add_ne_zero {B : Matrix n n ℝ}
    (hB : ∀ μ ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ)), ∀ ν ∈ spectrum ℂ (B.map (algebraMap ℝ ℂ)),
      μ + ν ≠ 0)
    (Q : Matrix n n ℝ) : ∃! P : Matrix n n ℝ, Bᵀ * P + P * B = -Q :=
  existsUnique_lyapunov_eq_of_injective (fun _ => eq_zero_of_lyapunov_eq_zero_of_add_ne_zero hB) Q

/-- **Inertia: a strict Lyapunov inequality for a non-Hurwitz matrix needs negative energy.** If
`P` is symmetric, `-(Bᵀ P + P B) ≻ 0` and `B` is not Hurwitz, then `xᵀ P x < 0` for some real
`x`. Otherwise `P ⪰ 0`, hence `P ≻ 0` (`Matrix.PosSemidef.posDef_of_lyapunov`), and Lyapunov's
theorem (`Matrix.isHurwitz_iff_exists_posDef`) makes `B` Hurwitz. -/
theorem exists_dotProduct_mulVec_neg_of_not_isHurwitz {B P : Matrix n n ℝ} (hP : P.IsHermitian)
    (hR : (-(Bᵀ * P + P * B)).PosDef) (hB : ¬IsHurwitz B) : ∃ x : n → ℝ, x ⬝ᵥ P *ᵥ x < 0 := by
  by_contra! hx
  have hpsd : P.PosSemidef := .of_dotProduct_mulVec_nonneg hP (by simpa using hx)
  exact hB (isHurwitz_iff_exists_posDef.2 ⟨P, hpsd.posDef_of_lyapunov hR, hR⟩)

/-- The eigenvalues of `A - σ • 1` are those of `A` shifted by `-σ`. -/
private theorem mem_spectrum_sub_smul_one_iff {A : Matrix n n ℝ} {σ : ℝ} {ν : ℂ} :
    ν ∈ spectrum ℂ ((A - σ • 1).map (algebraMap ℝ ℂ)) ↔
      ν + σ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
  have hA : (A - σ • 1).map (algebraMap ℝ ℂ) =
      A.map (algebraMap ℝ ℂ) - algebraMap ℂ _ (σ : ℂ) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [algebraMap_eq_diagonal]
    · simp [algebraMap_eq_diagonal, one_apply_ne hij, hij]
  rw [hA, ← spectrum.sub_singleton_eq, Set.sub_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · exact fun h => ⟨ν + σ, h, add_sub_cancel_right ν σ⟩

/-- **A rational shift with an injective Lyapunov map.** If the real matrix `A` has an eigenvalue
`μ` with `re μ > 0`, some rational `ε` with `0 < ε < re μ` leaves `A - ε • 1` with the
eigenvalue `μ - ε` in the right half-plane, so not Hurwitz, while no two eigenvalues of
`A - ε • 1` sum to `0`, so its Lyapunov map is injective: `ε` only has to avoid the finitely many
numbers `re (μ₁ + μ₂) / 2` for eigenvalues `μ₁`, `μ₂` of `A`. -/
private theorem exists_rat_shift {A : Matrix n n ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) (hre : 0 < μ.re) :
    ∃ ε : ℚ, 0 < ε ∧ (ε : ℝ) < μ.re ∧ ¬IsHurwitz (A - (ε : ℝ) • 1) ∧
      ∀ X : Matrix n n ℝ, (A - (ε : ℝ) • 1)ᵀ * X + X * (A - (ε : ℝ) • 1) = 0 → X = 0 := by
  set S := spectrum ℂ (A.map (algebraMap ℝ ℂ))
  have hfin : (Set.image2 (fun a b : ℂ => (a + b).re / 2) S S).Finite :=
    (finite_spectrum _).image2 _ (finite_spectrum _)
  obtain ⟨q, hq0, hqμ⟩ := exists_rat_btwn hre
  obtain ⟨ε, ⟨hε0, hεq⟩, hεS⟩ :=
    ((Set.Ioo_infinite (Rat.cast_pos.1 hq0)).sdiff
      (hfin.preimage Rat.cast_injective.injOn)).nonempty
  have hεμ : (ε : ℝ) < μ.re := (Rat.cast_lt.2 hεq).trans hqμ
  refine ⟨ε, hε0, hεμ, fun h => ?_, fun X =>
    eq_zero_of_lyapunov_eq_zero_of_add_ne_zero fun ν₁ h₁ ν₂ h₂ hsum => hεS ?_⟩
  · have := h (μ - ((ε : ℝ) : ℂ))
      (mem_spectrum_sub_smul_one_iff.2 (by rw [sub_add_cancel]; exact hμ))
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    linarith
  · refine ⟨ν₁ + ((ε : ℝ) : ℂ), mem_spectrum_sub_smul_one_iff.1 h₁, ν₂ + ((ε : ℝ) : ℂ),
      mem_spectrum_sub_smul_one_iff.1 h₂, ?_⟩
    have hre0 : ν₁.re + ν₂.re = 0 := by simpa using congrArg Complex.re hsum
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith

/-- **Instability data over `ℝ`.** If the real matrix `A` has an eigenvalue `μ` with `re μ > 0`,
there are a rational `ε` with `0 < ε < re μ`, a symmetric `P` with
`(A - ε • 1)ᵀ P + P (A - ε • 1) = -1` and an `x₀` with `x₀ᵀ P x₀ < 0`: `P` is the unique solution
for a rational shift with an injective Lyapunov map, and `x₀` comes from the inertia lemma
`Cslib.ForMathlib.Matrix.exists_dotProduct_mulVec_neg_of_not_isHurwitz`. -/
theorem exists_shift_lyapunov_eq_neg_one_of_re_pos {A : Matrix n n ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) (hre : 0 < μ.re) :
    ∃ ε : ℚ, 0 < ε ∧ (ε : ℝ) < μ.re ∧ ∃ P : Matrix n n ℝ, P.IsHermitian ∧
      (A - (ε : ℝ) • 1)ᵀ * P + P * (A - (ε : ℝ) • 1) = -1 ∧ ∃ x₀ : n → ℝ, x₀ ⬝ᵥ P *ᵥ x₀ < 0 := by
  obtain ⟨ε, hε0, hεμ, hB, hinj⟩ := exists_rat_shift hμ hre
  obtain ⟨P, hP, -⟩ := existsUnique_lyapunov_eq_of_injective hinj 1
  have hPh : P.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact transpose_eq_of_lyapunov_eq hinj transpose_one hP
  exact ⟨ε, hε0, hεμ, P, hPh, hP, exists_dotProduct_mulVec_neg_of_not_isHurwitz hPh
    (by rw [hP, neg_neg]; exact PosDef.one) hB⟩

omit [DecidableEq n] in
/-- **Negative energy at a rational vector.** If the real cast of a rational matrix `P` has
`xᵀ P x < 0` at some real `x`, then `yᵀ P y < 0` at some rational `y`: the set where the form is
negative is open, and `ℚⁿ` is dense in `ℝⁿ`. -/
theorem exists_dotProduct_mulVec_neg_of_map_ratCast {P : Matrix n n ℚ} {x : n → ℝ}
    (hx : x ⬝ᵥ P.map ((↑) : ℚ → ℝ) *ᵥ x < 0) : ∃ y : n → ℚ, y ⬝ᵥ P *ᵥ y < 0 := by
  have hc : Continuous fun z : n → ℝ => z ⬝ᵥ P.map ((↑) : ℚ → ℝ) *ᵥ z :=
    continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hd : DenseRange (Pi.map fun _ : n => ((↑) : ℚ → ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)
  obtain ⟨y, hy⟩ := hd.exists_mem_open (isOpen_lt hc continuous_const) ⟨x, hx⟩
  refine ⟨y, ?_⟩
  have h : ((y ⬝ᵥ P *ᵥ y : ℚ) : ℝ) < 0 := by
    simpa [dotProduct, mulVec, Rat.cast_sum, Rat.cast_mul] using hy
  exact_mod_cast h

/-- **Instability data over `ℚ`.** If a rational matrix `A` has, read over `ℝ`, an eigenvalue `μ`
with `re μ > 0`, there are a rational `ε` with `0 < ε < re μ`, a symmetric rational `P` with
`(A - ε • 1)ᵀ P + P (A - ε • 1) = -1` and a rational `x₀` with `x₀ᵀ P x₀ < 0`. The Lyapunov map of
the rational shift is injective (`Matrix.eq_zero_of_lyapunov_eq_zero_of_map_ratCast`), so the
solution is rational, and no rounding is needed. -/
theorem exists_shift_lyapunov_eq_neg_one_of_map_ratCast {A : Matrix n n ℚ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((A.map ((↑) : ℚ → ℝ)).map (algebraMap ℝ ℂ))) (hre : 0 < μ.re) :
    ∃ ε : ℚ, 0 < ε ∧ (ε : ℝ) < μ.re ∧ ∃ P : Matrix n n ℚ, Pᵀ = P ∧
      (A - ε • 1)ᵀ * P + P * (A - ε • 1) = -1 ∧ ∃ x₀ : n → ℚ, x₀ ⬝ᵥ P *ᵥ x₀ < 0 := by
  obtain ⟨ε, hε0, hεμ, hB, hinj⟩ := exists_rat_shift hμ hre
  have hmap : (A - ε • 1).map ((↑) : ℚ → ℝ) = A.map ((↑) : ℚ → ℝ) - (ε : ℝ) • 1 := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [one_apply_ne hij]
  have hinjℚ : ∀ X : Matrix n n ℚ, (A - ε • 1)ᵀ * X + X * (A - ε • 1) = 0 → X = 0 :=
    fun _ => eq_zero_of_lyapunov_eq_zero_of_map_ratCast (by rw [hmap]; exact hinj)
  obtain ⟨P, hP, -⟩ := existsUnique_lyapunov_eq_of_injective hinjℚ 1
  have hPt : Pᵀ = P := transpose_eq_of_lyapunov_eq hinjℚ transpose_one hP
  have hPℝ : (A.map ((↑) : ℚ → ℝ) - (ε : ℝ) • 1)ᵀ * P.map ((↑) : ℚ → ℝ) +
      P.map ((↑) : ℚ → ℝ) * (A.map ((↑) : ℚ → ℝ) - (ε : ℝ) • 1) = -1 := by
    rw [← hmap]
    simpa only [map_add, map_mul, map_neg, map_one, RingHom.mapMatrix_apply, Rat.coe_castHom,
      transpose_map] using congrArg (Rat.castHom ℝ).mapMatrix hP
  have hPh : (P.map ((↑) : ℚ → ℝ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, hPt]
  obtain ⟨x, hx⟩ := exists_dotProduct_mulVec_neg_of_not_isHurwitz hPh
    (by rw [hPℝ, neg_neg]; exact PosDef.one) hB
  exact ⟨ε, hε0, hεμ, P, hPt, hP, exists_dotProduct_mulVec_neg_of_map_ratCast hx⟩

end Cslib.ForMathlib.Matrix
