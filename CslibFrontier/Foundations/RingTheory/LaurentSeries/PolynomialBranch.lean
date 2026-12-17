/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.LaurentSeries.CartierAdjunction
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivDegree
import CslibFrontier.Tactic.TotalDegree

/-!
# Polynomial equations on a Laurent branch

The cleared chart equations of Section 17 of [OpenAI2026HamiltonianPermanent] use
natural exponents. Section 18 uses integer exponent vectors for Cartier extraction.
The embedding below identifies evaluation and the ordinary Jacobian in both descriptions.

## Main results

* `evaluate_polynomialAmbient` preserves evaluation after changing exponent types.
* `jacobian_polynomialAmbient` identifies the resulting branch Jacobian.
* `exists_test_quotient` represents a test monomial divided by the Jacobian as a quotient
  of polynomials with explicit degree bounds.
-/

public section

namespace Cslib.CartierRow

open Finset MvPolynomial
variable {k R σ ι : Type*}

section

variable [CommSemiring k] [CommSemiring R]

private def intExponents (σ : Type*) : (σ →₀ ℕ) →+ (σ → ℤ) where
  toFun m i := m i
  map_zero' := rfl
  map_add' m n := funext fun i => by simp

/-- Embed ordinary polynomials in the algebra of Laurent exponent vectors. -/
noncomputable def polynomialAmbient : MvPolynomial σ k →+* AddMonoidAlgebra k (σ → ℤ) :=
  AddMonoidAlgebra.mapDomainRingHom k (intExponents σ)

/-- An ordinary monomial becomes a single Laurent monomial with the same coefficient. -/
theorem polynomialAmbient_monomial (d : σ →₀ ℕ) (b : k) :
    polynomialAmbient (MvPolynomial.monomial d b) =
      AddMonoidAlgebra.single (fun i => (d i : ℤ)) b := by
  change AddMonoidAlgebra.mapDomain (intExponents σ) (AddMonoidAlgebra.single d b) = _
  exact AddMonoidAlgebra.mapDomain_single

/-- Each coordinate of a Laurent exponent coming from a polynomial is bounded by the
total degree, including the time coordinate. -/
theorem polynomialAmbient_support (P : MvPolynomial σ k) {m : σ → ℤ}
    (hm : m ∈ (polynomialAmbient P).coeff.support) (i : σ) :
    0 ≤ m i ∧ m i ≤ P.totalDegree := by
  classical
  change m ∈ (P.coeff.mapDomain (intExponents σ)).support at hm
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hm)
  change 0 ≤ (d i : ℤ) ∧ (d i : ℤ) ≤ P.totalDegree
  exact ⟨by positivity, by exact_mod_cast (Finsupp.le_degree i d).trans (le_totalDegree hd)⟩

theorem ordinary_polynomialAmbient (P : MvPolynomial (Option ι) k) :
    Ordinary (polynomialAmbient P) := fun _ hm i => (polynomialAmbient_support P hm (some i)).1

namespace BranchEvaluation

variable [Fintype ι] (e : BranchEvaluation k R ι)

/-- Values of the time and ordinary variables together. -/
@[expose] def values (j : Option ι) : R := j.elim (e.parameter : R) e.coordinates

/-- Evaluation of an embedded polynomial agrees with ordinary polynomial evaluation
at all branch coordinates, including time. -/
theorem evaluate_polynomialAmbient (P : MvPolynomial (Option ι) k) :
    e.evaluate (polynomialAmbient P) = eval₂Hom e.constants e.values P := by
  classical
  have hX (i : Option ι) : e.evaluate (polynomialAmbient (X i)) = e.values i := by
    rw [MvPolynomial.X, polynomialAmbient_monomial, evaluate_single, map_one, one_mul]
    cases i with
    | none => simp [monomial, values]
    | some j =>
      simp only [monomial, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, Nat.cast_zero,
        zpow_zero, Units.val_one, one_mul, Option.some.injEq, values, Option.elim_some]
      rw [Finset.prod_eq_single j]
      · simp
      · intro i _ hi; simp [hi]
      · simp
  induction P using MvPolynomial.induction_on with
  | C b =>
    rw [← monomial_zero', polynomialAmbient_monomial, evaluate_single]
    simp [monomial]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P j hP =>
    rw [map_mul, e.evaluate_mul _ _ (ordinary_polynomialAmbient _) (ordinary_polynomialAmbient _),
      hP, hX, map_mul, eval₂Hom_X']

omit [Fintype ι] in
private theorem pderiv_specialize_time (P : MvPolynomial (Option ι) k) (j : ι) :
    pderiv j (eval₂Hom e.parameterPolynomial.constants e.parameterPolynomial.values P) =
      eval₂Hom e.parameterPolynomial.constants e.parameterPolynomial.values
        (pderiv (some j) P) := by
  classical
  let φ := eval₂Hom e.parameterPolynomial.constants e.parameterPolynomial.values
  have hX (i : Option ι) : pderiv j (φ (X i)) = φ (pderiv (some j) (X i)) := by
    cases i with
    | none => simp [φ, values, parameterPolynomial, pderiv_X]
    | some i =>
      by_cases h : i = j <;> simp [φ, values, parameterPolynomial, pderiv_X, h]
  induction P using MvPolynomial.induction_on with
  | C b => simp [parameterPolynomial]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP =>
    change pderiv j (φ (P * X i)) = φ (pderiv (some j) (P * X i))
    rw [map_mul, pderiv_mul, hP, hX, pderiv_mul, map_add, map_mul, map_mul]

end BranchEvaluation

end

namespace BranchEvaluation

variable [CommRing k] [CommRing R] [Fintype ι] (e : BranchEvaluation k R ι)

/-- The ordinary Jacobian along the embedded branch is evaluation of the polynomial
Jacobian determinant with the time variable held fixed. -/
theorem jacobian_polynomialAmbient [DecidableEq ι] (g : ι → MvPolynomial (Option ι) k) :
    e.jacobian (fun i => polynomialAmbient (g i)) =
      eval₂Hom e.constants e.values
        (Matrix.of (fun i j => pderiv (some j) (g i))).det := by
  rw [jacobian, RingHom.map_det]
  congr 1
  ext i j : 1
  change eval e.coordinates (pderiv j (e.parameterPolynomial.evaluate (polynomialAmbient (g i)))) =
    eval₂Hom e.constants e.values (pderiv (some j) (g i))
  rw [evaluate_polynomialAmbient, pderiv_specialize_time, ← evaluate_polynomialAmbient]
  exact (eval_parameterPolynomial e _).trans (e.evaluate_polynomialAmbient _)

/-- A degree bound for the polynomial Jacobian which records the degree of each equation
separately. The time variable counts towards total degree. -/
private theorem totalDegree_jacobian_le [DecidableEq ι] (g : ι → MvPolynomial (Option ι) k) :
    (Matrix.of (fun i j => pderiv (some j) (g i))).det.totalDegree ≤ ∑ i, (g i).totalDegree := by
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro π _
  apply (totalDegree_smul_le _ _).trans
  exact (totalDegree_finsetProd _ _).trans ((sum_le_sum fun i _ =>
    (Cslib.ForMathlib.MvPolynomial.totalDegree_pderiv_le (g (π i)) (some i)).trans
      (Nat.sub_le ..)).trans_eq
    (Equiv.sum_comp π (fun i => (g i).totalDegree)))

/-- A test monomial divided by the Jacobian is a quotient of two ordinary polynomials
of degree at most (h+2)H plus the sum of the equation degrees. Its denominator is
nonzero everywhere on the branch where the Jacobian is nonzero. -/
theorem exists_test_quotient [DecidableEq ι] {F : Type*} [Field F] (φ : BranchEvaluation k F ι)
    (g : ι → MvPolynomial (Option ι) k) (hJ : φ.jacobian (polynomialAmbient ∘ g) ≠ 0)
    (H : ℕ) (m : Option ι → ℤ) (hm : InBox H m) (b : k) :
    let bound := (Fintype.card ι + 2) * H + ∑ i, (g i).totalDegree
    ∃ U V : MvPolynomial (Option ι) k, U.totalDegree ≤ bound ∧ V.totalDegree ≤ bound ∧
      eval₂Hom φ.constants φ.values V ≠ 0 ∧
      φ.evaluate (AddMonoidAlgebra.single m b) / φ.jacobian (polynomialAmbient ∘ g) =
        eval₂Hom φ.constants φ.values U / eval₂Hom φ.constants φ.values V := by
  classical
  let J := (Matrix.of (fun i j => pderiv (some j) (g i))).det
  let T : MvPolynomial (Option ι) k := X none
  let W : MvPolynomial (Option ι) k := ∏ i : ι, X (some i) ^ (m (some i)).toNat
  let M := (m none + H).toNat
  let ev := eval₂Hom φ.constants φ.values
  have ht : (φ.parameter : F) ≠ 0 := φ.parameter.ne_zero
  have hjac : φ.jacobian (polynomialAmbient ∘ g) = ev J := φ.jacobian_polynomialAmbient g
  have hV : ev (T ^ H * J) ≠ 0 := by
    rw [map_mul, map_pow, ← hjac]
    exact mul_ne_zero (pow_ne_zero _ (by simp [ev, T, values])) hJ
  have hM : M ≤ 2 * H := by
    have := hm.2.2 none
    dsimp [M]; omega
  have hdegW : W.totalDegree ≤ Fintype.card ι * H := by
    rw [← Finset.card_univ]
    apply totalDegree_finsetProd_le_card_mul
    intro i _
    exact (totalDegree_X_pow_le ..).trans (by have := hm.2.2 (some i); omega)
  refine ⟨C b * T ^ M * W, T ^ H * J, ?_, ?_, hV, ?_⟩
  · rw [Nat.add_mul]
    unfold T
    total_degree
  · have hd : J.totalDegree ≤ _ := totalDegree_jacobian_le g
    rw [Nat.add_mul]
    unfold T
    total_degree
  · have he : (M : ℤ) = m none + H := Int.toNat_of_nonneg (by have := hm.2.1; omega)
    have htM : (φ.parameter : F) ^ M = (φ.parameter : F) ^ (m none) * (φ.parameter : F) ^ H := by
      rw [← zpow_natCast, he, zpow_add₀ ht, zpow_natCast]
    rw [hjac]
    simp only [evaluate_single, monomial, Units.val_zpow_eq_zpow_val, map_mul, map_pow,
      map_prod, eval₂Hom_C, eval₂Hom_X', ev, T, W, values, Option.elim_none, Option.elim_some]
    rw [htM]
    field_simp

end BranchEvaluation
end Cslib.CartierRow
