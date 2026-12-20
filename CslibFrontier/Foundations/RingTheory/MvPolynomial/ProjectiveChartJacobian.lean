/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib, Jacobian criteria on projective charts)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Nullstellensatz
import CslibFrontier.Foundations.Data.MvPolynomial.AffineLine
import CslibFrontier.Foundations.Data.MvPolynomial.Determinant
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivDegree
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.Tactic.LinearCombination

/-!
# Cleared Jacobians of standard projective chart changes

Give projective space the homogeneous coordinates `(1 : x)` with `x : I → L`. The standard chart
`none` is the affine chart with coordinates `x`; for `a : I` the chart `some a` is `x a ≠ 0`, with
coordinates `1 / x a` at `a` and `x i / x a` at `i ≠ a`. Each chart coordinate is the quotient
`chartNumerator a i / chartDenominator a` of polynomials of degree at most one.

For a system `N / δ` with common denominator `δ`, the quotient rule gives the Jacobian entries
`(δ ∂ⱼ Nᵢ - Nᵢ ∂ⱼ δ) / δ²`. The numerator matrix `quotientJacobianNumerator x δ N` is defined over
every commutative ring and at every point, also where `δ` vanishes. For a chart change its
determinant is `1` or `-(x a ^ (|I| - 1))`, so over a ring without zero divisors the change has
invertible Jacobian wherever its denominator is nonzero, in every characteristic.

At a zero `(t, x)` of the cleared deformed equations `Nᵢ + t (uᵢ - vᵢ δ)`, the quotient-rule
numerators of `N` and `u` combine to `δ(x)` times the Jacobian of these equations. The determinant
of that combination, with `t` as an extra variable, is the polynomial `clearedDeformationJacobian`,
whose degree is bounded in terms of the degrees of `δ`, `N` and `u`.

These are the coordinate computations in the proof of [OpenAI2026HamiltonianPermanent,
Proposition 17.2] (Section 17.2, p. 70): the chart coordinates `zᵢ = uᵢ(X) / δ(X)`, the cleared
equations `gᵢ = δ Dᵢ + t (uᵢ - vᵢ δ)`, the invertible Jacobian of the change from `z` to `X`, the
scaling of the Jacobian rows by the unit `δ` at a common zero, and the degree of the determinant
after clearing denominators. The paper bounds the critical locus in the chart coordinates `z`,
where `det (t I + ∂D̃/∂z)` is monic in `t`. In the original parameters `X`, as here, the top
coefficient in `t` of the cleared determinant is instead the chart change's determinant
`det (quotientJacobianNumerator x δ u)`, which is nonzero on the overlap.

If polynomials `g i` vanish at `x` with invertible Jacobian, deforming `x` along the first-order
normal coordinates of `exists_jacobian_normal_deformation` turns each `g i` into `T` times a
polynomial with constant coefficient `X i`. Reading off a coefficient of lowest normal degree shows
that products `P b * ∏ i, g i ^ a i` are linearly independent whenever the values `P b` at `x` are.
The library uses this to bound the Hilbert function of a curve component with a nonsingular point,
in place of the paper's Bézout bound "Its degree is at most `(d + 2) ^ h`" in the proof of
Proposition 17.2; that argument is not in the paper.

## Main definitions

* `Cslib.ForMathlib.MvPolynomial.chartDenominator`, `Cslib.ForMathlib.MvPolynomial.chartNumerator`:
  a standard chart coordinate as a quotient of polynomials.
* `Cslib.ForMathlib.MvPolynomial.quotientJacobianNumerator`: the quotient-rule numerator matrix of
  a system with a common denominator.
* `Cslib.ForMathlib.MvPolynomial.clearedDeformationJacobian`: the determinant of the cleared
  quotient-rule matrix of a linear deformation, as a polynomial in the parameters and the
  deformation variable.

## Main results

* `Cslib.ForMathlib.MvPolynomial.det_quotientJacobianNumerator_chart`: the determinant of the
  quotient-rule numerator of a chart change is `1` on the chart `none` and `-(x a ^ (|I| - 1))` on
  the chart `some a`.
* `Cslib.ForMathlib.MvPolynomial.det_quotientJacobianNumerator_chart_ne_zero`: it is nonzero on the
  overlap.
* `Cslib.ForMathlib.MvPolynomial.quotientJacobianNumerator_deformation_at_zero`: at a zero of the
  cleared deformed equations, the quotient-rule numerators give `δ` times their Jacobian.
* `Cslib.ForMathlib.MvPolynomial.aeval_clearedDeformationJacobian`,
  `Cslib.ForMathlib.MvPolynomial.totalDegree_clearedDeformationJacobian_le`: evaluation and degree
  of the cleared determinant.
* `Cslib.ForMathlib.MvPolynomial.exists_jacobian_normal_deformation`: first-order normal
  coordinates at a nonsingular point in every characteristic.
* `Cslib.ForMathlib.MvPolynomial.linearIndependent_mul_normal_powers`: products of an independent
  family with distinct monomials in transverse equations are independent.
* `Cslib.ForMathlib.MvPolynomial.algebraMap_comp_mem_zeroLocus_vanishingIdeal`: affine closures are
  preserved under extension of the base field.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 3.2 (p. 11),
  Section 16 (p. 65), and Section 17.2, proof of Proposition 17.2,
  p. 70][OpenAI2026HamiltonianPermanent]
-/

public section

open _root_.MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

variable {k I L : Type*} [CommRing k] [CommRing L] [Algebra k L]

/-- The common denominator of the coordinates of the standard projective chart `a`, as a
polynomial in the affine coordinates of the chart `none`: `1` on that chart and `X a` on the
chart `some a`. -/
@[expose] noncomputable def chartDenominator (a : Option I) : MvPolynomial I k := a.elim 1 X

/-- The numerator of the `i`th coordinate of the standard projective chart `a`: `1` for the
coordinate `1 / X a` of the chart `some a`, and `X i` otherwise. -/
@[expose] noncomputable def chartNumerator [DecidableEq I] (a : Option I) (i : I) :
    MvPolynomial I k :=
  if a = some i then 1 else X i

/-- The quotient-rule numerator matrix at `x` of the system `N / δ`. Where `δ` is invertible,
each entry is `δ ^ 2` times the corresponding partial derivative of `N / δ`. -/
noncomputable def quotientJacobianNumerator (x : I → L) (δ : MvPolynomial I k)
    (N : I → MvPolynomial I k) : Matrix I I L :=
  Matrix.of fun i j => aeval x δ * aeval x (pderiv j (N i)) - aeval x (N i) * aeval x (pderiv j δ)

/-- The entries of the quotient-rule numerator matrix. -/
theorem quotientJacobianNumerator_apply (x : I → L) (δ : MvPolynomial I k)
    (N : I → MvPolynomial I k) (i j : I) :
    quotientJacobianNumerator x δ N i j =
      aeval x δ * aeval x (pderiv j (N i)) - aeval x (N i) * aeval x (pderiv j δ) := by
  rw [quotientJacobianNumerator, Matrix.of_apply]

/-- The quotient-rule numerator commutes with algebra maps of the evaluation ring. -/
theorem quotientJacobianNumerator_map {L' : Type*} [CommRing L'] [Algebra k L']
    (φ : L →ₐ[k] L') (x : I → L) (δ : MvPolynomial I k) (N : I → MvPolynomial I k) :
    (quotientJacobianNumerator x δ N).map φ = quotientJacobianNumerator (φ ∘ x) δ N := by
  ext i j
  simp [quotientJacobianNumerator_apply, comp_aeval_apply, Function.comp_def]

/-- At a zero `(t, x)` of the cleared deformed equations `Nᵢ + t (uᵢ - vᵢ δ)`, the combination
`t • Q(u) + Q(N)` of quotient-rule numerators is `δ(x)` times the Jacobian of these equations in
the original parameters. -/
theorem quotientJacobianNumerator_deformation_at_zero (x : I → L) (t : L)
    (δ : MvPolynomial I k) (N u : I → MvPolynomial I k) (v : I → k)
    (h : ∀ i, aeval x (N i) + t * (aeval x (u i) - algebraMap k L (v i) * aeval x δ) = 0) :
    t • quotientJacobianNumerator x δ u + quotientJacobianNumerator x δ N =
      aeval x δ • Matrix.of (fun i j => aeval (fun o => o.elim t x) (pderiv (some j)
        (rename some (N i) + X none * rename some (u i - C (v i) * δ)))) := by
  ext i j : 1
  have he (q : MvPolynomial I k) :
      pderiv (some j) (rename some q) = rename some (pderiv j q) :=
    pderiv_rename (Option.some_injective I) j q
  have htime : pderiv (some j) (X none : MvPolynomial (Option I) k) = 0 :=
    pderiv_X_of_ne (by simp)
  simp only [quotientJacobianNumerator_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, map_add, pderiv_mul, he, htime, zero_mul, zero_add,
    aeval_rename, Function.comp_def, Option.elim_some, Option.elim_none, map_mul, aeval_X,
    pderiv_C, map_sub, aeval_C, map_zero]
  linear_combination -(aeval x (pderiv j δ)) * h i

variable [Fintype I] [DecidableEq I]

/-- The quotient-rule numerator of a standard chart change has determinant `1` on the chart
`none` and `-(x a ^ (|I| - 1))` on the chart `some a`. -/
theorem det_quotientJacobianNumerator_chart (x : I → L) (a : Option I) :
    (quotientJacobianNumerator x (chartDenominator (k := k) a) (chartNumerator a)).det =
      a.elim 1 fun a => -x a ^ (Fintype.card I - 1) := by
  cases a with
  | none =>
    have h : quotientJacobianNumerator x (chartDenominator (k := k) none) (chartNumerator none) =
        1 := by
      ext i j
      simp [quotientJacobianNumerator_apply, chartDenominator, chartNumerator, Pi.single_apply,
        apply_ite (aeval x), Matrix.one_apply]
    rw [h, Matrix.det_one, Option.elim_none]
  | some a =>
    let w (i : I) : L := if i = a then 1 else x i
    have h : quotientJacobianNumerator x (chartDenominator (k := k) (some a))
        (chartNumerator (some a)) = (1 : Matrix I I L).updateCol a w *
          Matrix.diagonal fun j => if j = a then -1 else x a := by
      ext i j
      rw [Matrix.mul_diagonal, Matrix.updateCol_apply, quotientJacobianNumerator_apply]
      by_cases hi : i = a
      · subst hi
        by_cases hj : j = i
        · simp [chartDenominator, chartNumerator, w, hj]
        · simp [chartDenominator, chartNumerator, w, hj, Ne.symm hj]
      · by_cases hj : j = a
        · simp [chartDenominator, chartNumerator, w, hi, hj, Ne.symm hi]
        · simp [chartDenominator, chartNumerator, Matrix.one_apply, hj, Ne.symm hi,
            Pi.single_apply, apply_ite (aeval x)]
    have hw : ((1 : Matrix I I L).updateCol a w).det = 1 := by
      simpa [Matrix.one_apply, w] using Matrix.det_updateCol_sum (1 : Matrix I I L) a w
    rw [h, Matrix.det_mul, hw, Matrix.det_diagonal,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
      Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)]
    simp [Finset.card_erase_of_mem]

/-- On the overlap of two standard charts, the quotient-rule numerator of the chart change has
nonzero determinant. -/
theorem det_quotientJacobianNumerator_chart_ne_zero [NoZeroDivisors L] (x : I → L)
    (a : Option I) (ha : aeval x (chartDenominator (k := k) a) ≠ 0) :
    (quotientJacobianNumerator x (chartDenominator (k := k) a) (chartNumerator a)).det ≠ 0 := by
  rw [det_quotientJacobianNumerator_chart]
  cases a with
  | none => simpa [chartDenominator] using ha
  | some a => simpa [chartDenominator] using pow_ne_zero (Fintype.card I - 1) ha

/-- The determinant of `t • Q(u) + Q(N)`, for quotient-rule numerators `Q` at the generic point,
as a polynomial in the parameters `some i` and the deformation variable `none`. -/
noncomputable def clearedDeformationJacobian (δ : MvPolynomial I k)
    (N u : I → MvPolynomial I k) : MvPolynomial (Option I) k :=
  ((X none : MvPolynomial (Option I) k) • quotientJacobianNumerator (fun i => X (some i)) δ u +
    quotientJacobianNumerator (fun i => X (some i)) δ N).det

/-- Evaluating the cleared determinant at `(t, x)` gives the determinant of `t • Q(u) + Q(N)` at
`x`. -/
theorem aeval_clearedDeformationJacobian (δ : MvPolynomial I k)
    (N u : I → MvPolynomial I k) (t : L) (x : I → L) :
    aeval (fun o => o.elim t x) (clearedDeformationJacobian δ N u) =
      (t • quotientJacobianNumerator x δ u + quotientJacobianNumerator x δ N).det := by
  rw [clearedDeformationJacobian, AlgHom.map_det]
  congr 1
  ext i j
  simp [quotientJacobianNumerator_apply, comp_aeval_apply]

/-- A degree bound for the cleared determinant in terms of degree bounds for `δ`, `N` and `u`. -/
theorem totalDegree_clearedDeformationJacobian_le (δ : MvPolynomial I k)
    (N u : I → MvPolynomial I k) (dδ dN du : ℕ) (hδ : δ.totalDegree ≤ dδ)
    (hN : ∀ i, (N i).totalDegree ≤ dN) (hu : ∀ i, (u i).totalDegree ≤ du) :
    (clearedDeformationJacobian δ N u).totalDegree ≤
      Fintype.card I * (dδ + max dN (du + 1)) := by
  have hd (p : MvPolynomial I k) (j : I) : (pderiv j p).totalDegree ≤ p.totalDegree :=
    (Cslib.ForMathlib.MvPolynomial.totalDegree_pderiv_le p j).trans (Nat.sub_le _ _)
  refine Cslib.ForMathlib.MvPolynomial.totalDegree_det_le _ _ fun i j => ?_
  total_degree [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, quotientJacobianNumerator_apply,
    hN i, hu i]

end Cslib.ForMathlib.MvPolynomial

namespace Cslib.ForMathlib.MvPolynomial

section NormalJacobian

open Finset

variable {k A σ ι : Type*} [CommSemiring k] [CommRing A] [Algebra k A]

/-- **First-order normal coordinates.** If the polynomials `g i` vanish at `x` and their
partial Jacobian `(∂ g i / ∂ (e j))(x)` is invertible, there is a `k`-algebra map `φ` into
polynomials in `T` over `MvPolynomial ι A` whose constant coefficient is evaluation at `x`,
and which sends each `g i` to `T * u i` with `u i` having constant coefficient the variable
`X i`. -/
theorem exists_jacobian_normal_deformation [Fintype ι] [DecidableEq ι] {e : ι → σ}
    (x : σ → A) (g : ι → MvPolynomial σ k) (hg : ∀ i, aeval x (g i) = 0)
    (hJ : IsUnit (Matrix.of fun i j => aeval x (pderiv (e j) (g i))).det) :
    ∃ (φ : MvPolynomial σ k →ₐ[k] Polynomial (MvPolynomial ι A))
      (u : ι → Polynomial (MvPolynomial ι A)),
      (∀ P, (φ P).coeff 0 = C (aeval x P)) ∧
      (∀ i, φ (g i) = Polynomial.X * u i) ∧ ∀ i, (u i).coeff 0 = X i := by
  classical
  let J := Matrix.of fun i j => aeval x (pderiv (e j) (g i))
  have hM : IsUnit (J.map (C : A →+* MvPolynomial ι A)) :=
    ((Matrix.isUnit_iff_isUnit_det J).mpr hJ).map (C : A →+* MvPolynomial ι A).mapMatrix
  obtain ⟨v, hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hM (X : ι → MvPolynomial ι A)
  -- The line through `x` whose direction is `v j` in the variable `e j`.
  let φ : MvPolynomial σ k →ₐ[k] Polynomial (MvPolynomial ι A) :=
    affineLineHom (C ∘ x) fun s => ∑ j with e j = s, v j
  have h0 (P : MvPolynomial σ k) : (φ P).coeff 0 = C (aeval x P) :=
    (coeff_zero_affineLineHom _ _ P).trans (aeval_C_comp_left x P)
  have hw (s : σ) (hs : s ∉ univ.image e) : ∑ j with e j = s, v j = 0 :=
    sum_eq_zero fun j hj => absurd ((mem_filter.mp hj).2 ▸ mem_image_of_mem e (mem_univ j)) hs
  have h1 (P : MvPolynomial σ k) : (φ P).coeff 1 = ∑ j, C (aeval x (pderiv (e j) P)) * v j := by
    rw [coeff_one_affineLineHom _ _ hw]
    refine sum_image' _ fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j hj => by simp [(mem_filter.mp hj).2]
  refine ⟨φ, fun i => (φ (g i)).divX, h0, fun i => ?_, fun i => ?_⟩
  · simpa [h0, hg] using (Polynomial.X_mul_divX_add (φ (g i))).symm
  · rw [Polynomial.coeff_divX, h1]
    simpa [J, Matrix.mulVec, dotProduct] using congrFun hv i

end NormalJacobian

section NormalPowers

open Finset

variable {k A σ ι : Type*} [CommSemiring k] [CommRing A] [Algebra k A]

/-- Under a normal deformation `φ`, the coefficient of `T ^ |d| X ^ d` in the image of
`P * g ^ a` vanishes when `|d| ≤ |a|` unless `a = d`, when it is the value of `P`. -/
private theorem coeff_normal_power [DecidableEq ι] (x : σ → A) (g : ι → MvPolynomial σ k)
    (φ : MvPolynomial σ k →ₐ[k] Polynomial (MvPolynomial ι A))
    (u : ι → Polynomial (MvPolynomial ι A)) (hφ : ∀ P, (φ P).coeff 0 = C (aeval x P))
    (hg : ∀ i, φ (g i) = Polynomial.X * u i) (hu : ∀ i, (u i).coeff 0 = X i)
    (a d : ι →₀ ℕ) (hd : d.degree ≤ a.degree) (P : MvPolynomial σ k) :
    ((φ (P * a.prod fun i n => g i ^ n)).coeff d.degree).coeff d =
      if a = d then aeval x P else 0 := by
  let U := a.prod fun i n => u i ^ n
  have hpow : φ (P * a.prod fun i n => g i ^ n) = φ P * U * Polynomial.X ^ a.degree := by
    simp only [map_mul, U, Finsupp.prod, map_prod, map_pow, hg, mul_pow, prod_mul_distrib,
      prod_pow_eq_pow_sum, Finsupp.degree_apply]
    ring
  rw [hpow, Polynomial.coeff_mul_X_pow']
  rcases eq_or_lt_of_le hd with he | hlt
  · rw [he, ite_eq_left le_rfl, Nat.sub_self, Polynomial.mul_coeff_zero, hφ]
    have hu0 : U.coeff 0 = monomial a (1 : A) := by
      change Polynomial.constantCoeff U = _
      simp only [U, Finsupp.prod, map_prod, map_pow, Polynomial.constantCoeff_apply, hu,
        prod_X_pow_eq_monomial]
    rw [hu0, C_mul_monomial, mul_one, coeff_monomial]
    exact if_congr eq_comm rfl rfl
  · rw [ite_eq_right (not_le.mpr hlt),
      ite_eq_right fun h => hlt.ne (congrArg Finsupp.degree h.symm)]
    simp

/-- **Products with powers of transverse equations are independent.** Let the polynomials `g i`
vanish at `x` with invertible Jacobian `(∂ g i / ∂ (e j))(x)`. If the values `P b` at `x` are
linearly independent, then so are the products `P b * ∏ i, g i ^ a i` over all indices `b` and
exponent vectors `a`. -/
theorem linearIndependent_mul_normal_powers [Fintype ι] [DecidableEq ι] {e : ι → σ}
    (x : σ → A) (g : ι → MvPolynomial σ k) (hg : ∀ i, aeval x (g i) = 0)
    (hJ : IsUnit (Matrix.of fun i j => aeval x (pderiv (e j) (g i))).det)
    {β : Type*} {P : β → MvPolynomial σ k} (hP : LinearIndependent k fun b => aeval x (P b)) :
    LinearIndependent k fun q : β × (ι →₀ ℕ) => P q.1 * q.2.prod fun i n => g i ^ n := by
  classical
  obtain ⟨φ, u, hφ, hf, hu⟩ := exists_jacobian_normal_deformation x g hg hJ
  refine linearIndependent_iff'ₛ.mpr fun t c d hc j hjt => by_contra fun hj => ?_
  -- A term with differing coefficients and exponent of least degree.
  obtain ⟨z, hz, hmin⟩ := (t.filter fun q => c q ≠ d q).exists_min_image (fun q => q.2.degree)
    ⟨j, mem_filter.mpr ⟨hjt, hj⟩⟩
  let F (W : MvPolynomial σ k) : A := ((φ W).coeff z.2.degree).coeff z.2
  have hterm (q) (hq : q ∈ t) :
      F (c q • (P q.1 * q.2.prod fun i n => g i ^ n)) -
          F (d q • (P q.1 * q.2.prod fun i n => g i ^ n)) =
        if q.2 = z.2 then c q • aeval x (P q.1) - d q • aeval x (P q.1) else 0 := by
    by_cases hq0 : c q = d q
    · simp [hq0]
    · simp only [F, map_smul, AddMonoidAlgebra.coeff_smul_apply, smul_ite, smul_zero,
        coeff_normal_power x g φ u hφ hf hu _ _ (hmin q (mem_filter.mpr ⟨hq, hq0⟩))]
      rw [ite_sub_ite, sub_zero]
  have he := congrArg F hc
  simp only [F, map_sum, AddMonoidAlgebra.coeff_sum, sum_apply] at he
  rw [← sub_eq_zero, ← sum_sub_distrib] at he
  rw [sum_congr rfl hterm, ← sum_filter] at he
  have hs : ∑ b ∈ (t.filter (·.2 = z.2)).image Prod.fst,
      (c (b, z.2) • aeval x (P b) - d (b, z.2) • aeval x (P b)) = 0 := by
    rw [sum_image fun p hp q hq h =>
      Prod.ext h ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)]
    exact (sum_congr rfl fun q hq => by rw [← (mem_filter.mp hq).2]).trans he
  rw [sum_sub_distrib, sub_eq_zero] at hs
  have hz' := mem_filter.mp hz
  exact hz'.2 (linearIndependent_iff'ₛ.mp hP _ _ _ hs z.1
    (mem_image_of_mem _ (mem_filter.mpr ⟨hz'.1, rfl⟩)))

end NormalPowers

section ZeroLocusExtension

variable {k K σ : Type*} [Field k] [Field K] [Algebra k K]

/-- Applying `f : K →ₗ[k] k` to the value of a polynomial over `K` at a `k`-point is the
evaluation of a polynomial over `k`. -/
private theorem exists_polynomial_dual_eval (f : K →ₗ[k] k) (P : MvPolynomial σ K) :
    ∃ Q : MvPolynomial σ k, ∀ x : σ → k,
      aeval x Q = f (aeval (algebraMap k K ∘ x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨C (f a), fun x => by simp⟩
  | add P Q hP hQ =>
    obtain ⟨P', hP'⟩ := hP
    obtain ⟨Q', hQ'⟩ := hQ
    exact ⟨P' + Q', fun x => by simp only [map_add, hP', hQ']⟩
  | mul_X P i hP =>
    obtain ⟨Q, hQ⟩ := hP
    refine ⟨Q * X i, fun x => ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, hQ, Function.comp_apply, ← Algebra.commutes,
      ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- A point of the affine closure of `S` over `k` maps into the affine closure over `K` of any
set `T` of `K`-points containing the image of `S`. -/
theorem algebraMap_comp_mem_zeroLocus_vanishingIdeal {S : Set (σ → k)} {T : Set (σ → K)}
    (hST : Set.MapsTo (algebraMap k K ∘ ·) S T) {c : σ → k}
    (hc : c ∈ zeroLocus k (vanishingIdeal k S)) :
    algebraMap k K ∘ c ∈ zeroLocus K (vanishingIdeal K T) := by
  intro P hP
  by_contra hn
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k hn
  obtain ⟨Q, hQ⟩ := exists_polynomial_dual_eval f P
  have hz := hc Q fun x hx => by rw [hQ, hP _ (hST hx), map_zero]
  exact zero_ne_one (hz.symm.trans ((hQ c).trans hf))

end ZeroLocusExtension

end Cslib.ForMathlib.MvPolynomial
