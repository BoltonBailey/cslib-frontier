/-
Copyright (c) 2026 Samuel Schlesinger, lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, lean-canny contributors, Erik Demaine
-/

module
-- upstream: candidate (Mathlib, additions to `Mathlib/Algebra/MvPolynomial/Degrees`)

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Total-degree bounds without nontriviality assumptions, and the degree vector

A formal variable has total degree at most one, even over the trivial coefficient semiring, and its
`n`-th power has total degree at most `n` (`totalDegree_X_le`, `totalDegree_X_pow_le`), with the
same bound and exact value for `1 - X i` (`totalDegree_one_sub_X_le`, `totalDegree_one_sub_X`).
Mapping coefficients or multiplying by a constant cannot increase total degree
(`totalDegree_map_le`, `totalDegree_C_mul_le`). Structural combinators propagate explicit bounds
through sums, differences, products, powers, and finite products (`totalDegree_add_le`,
`totalDegree_sub_le`, `totalDegree_mul_le`, `totalDegree_pow_le`, `totalDegree_finsetProd_le`,
`totalDegree_finsetProd_le_card_mul`). These bounds support divided differences and residue
specialization without importing an application of the degree calculus.

The **degree vector** `degreeVec F : σ →₀ ℕ` collects the degrees `degreeOf i F` of `F` in each
variable (`degreeVec_apply`). Every monomial of `F` lies below it (`le_degreeVec`), so the
monomials of `F` lie in the degree box `Iic (degreeVec F)`. The individual-degree substitution
bound `degreeOf_aeval_le_of_support` controls `degreeOf` through multivariate `aeval`.
-/

public section

namespace MvPolynomial

/-- Substituting `f : σ → MvPolynomial τ R` into `P : MvPolynomial σ R` has degree in `w` at most
`d` whenever every monomial `s ∈ P.support` satisfies
`s.sum (fun i e => e * (f i).degreeOf w) ≤ d`. -/
theorem degreeOf_aeval_le_of_support {σ τ R : Type*} [CommSemiring R]
    {P : MvPolynomial σ R} {f : σ → MvPolynomial τ R} {w : τ} {d : ℕ}
    (hbound : ∀ s ∈ P.support, s.sum (fun i e => e * (f i).degreeOf w) ≤ d) :
    (aeval f P).degreeOf w ≤ d := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (degreeOf_sum_le w _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [aeval_monomial, algebraMap_eq]
  refine (degreeOf_C_mul_le _ w _).trans ?_
  rw [Finsupp.prod]
  refine (degreeOf_prod_le w _ _).trans ?_
  exact (Finset.sum_le_sum fun i _ => degreeOf_pow_le w (f i) (s i)).trans (hbound s hs)

/-- Every formal variable `X i` has total degree at most `1`, without requiring `Nontrivial R`. -/
theorem totalDegree_X_le {ι R : Type*} [CommSemiring R] (i : ι) :
    (X i : MvPolynomial ι R).totalDegree ≤ 1 := by
  change (monomial (Finsupp.single i 1) (1 : R)).totalDegree ≤ 1
  exact (totalDegree_monomial_le _ _).trans (by simp)

/-- `1 - X i` has total degree at most `1`, without requiring `Nontrivial R`. -/
theorem totalDegree_one_sub_X_le {ι R : Type*} [CommRing R] (i : ι) :
    (1 - X i : MvPolynomial ι R).totalDegree ≤ 1 :=
  (totalDegree_sub _ _).trans (max_le (by simp) (totalDegree_X_le i))

/-- Over a nontrivial commutative ring, `1 - X i` has total degree `1`. -/
theorem totalDegree_one_sub_X {ι R : Type*} [CommRing R] [Nontrivial R] (i : ι) :
    (1 - X i : MvPolynomial ι R).totalDegree = 1 := by
  rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt] <;>
    simp [totalDegree_neg, totalDegree_X]

/-- Every power `X i ^ n` of a variable has total degree at most `n`, without requiring
`Nontrivial R`. -/
theorem totalDegree_X_pow_le {ι R : Type*} [CommSemiring R] (i : ι) (n : ℕ) :
    (X i ^ n : MvPolynomial ι R).totalDegree ≤ n :=
  (totalDegree_pow _ _).trans <|
    (Nat.mul_le_mul_left n (totalDegree_X_le i)).trans_eq (mul_one n)

/-- The product of two variables has total degree at most two. -/
theorem totalDegree_X_mul_X_le {ι R : Type*} [CommSemiring R] (i j : ι) :
    (X i * X j : MvPolynomial ι R).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X_le i) (totalDegree_X_le j))

/-- Left multiplication by a constant polynomial does not increase total degree. -/
theorem totalDegree_C_mul_le {ι R : Type*} [CommSemiring R] (a : R) (p : MvPolynomial ι R) :
    (C a * p).totalDegree ≤ p.totalDegree :=
  smul_eq_C_mul p a ▸ totalDegree_smul_le a p

/-- The sum of two polynomials of total degree at most `d` has total degree at most `d`. -/
theorem totalDegree_add_le {ι R : Type*} [CommSemiring R] {a b : MvPolynomial ι R} {d : ℕ}
    (ha : a.totalDegree ≤ d) (hb : b.totalDegree ≤ d) : (a + b).totalDegree ≤ d :=
  (totalDegree_add a b).trans (max_le ha hb)

/-- The difference of two polynomials of total degree at most `d` has total degree at most `d`. -/
theorem totalDegree_sub_le {ι R : Type*} [CommRing R] {a b : MvPolynomial ι R} {d : ℕ}
    (ha : a.totalDegree ≤ d) (hb : b.totalDegree ≤ d) : (a - b).totalDegree ≤ d :=
  (totalDegree_sub a b).trans (max_le ha hb)

/-- The product of polynomials of total degrees at most `da` and `db` has total degree at most
`da + db`. -/
theorem totalDegree_mul_le {ι R : Type*} [CommSemiring R] {a b : MvPolynomial ι R} {da db : ℕ}
    (ha : a.totalDegree ≤ da) (hb : b.totalDegree ≤ db) : (a * b).totalDegree ≤ da + db :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

/-- The `n`-th power of a polynomial of total degree at most `d` has total degree at most
`n * d`. -/
theorem totalDegree_pow_le {ι R : Type*} [CommSemiring R] {a : MvPolynomial ι R} {n d : ℕ}
    (ha : a.totalDegree ≤ d) : (a ^ n).totalDegree ≤ n * d :=
  (totalDegree_pow a n).trans (Nat.mul_le_mul_left n ha)

/-- A finite product of polynomials bounded termwise by `g` has total degree at most
`∑ i ∈ s, g i`. -/
theorem totalDegree_finsetProd_le {ι σ R : Type*} [CommSemiring R] {s : Finset ι}
    {f : ι → MvPolynomial σ R} {g : ι → ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ g i) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, g i :=
  (totalDegree_finsetProd s f).trans (Finset.sum_le_sum hf)

/-- A finite product of polynomials of total degree at most `d` has total degree at most
`s.card * d`. -/
theorem totalDegree_finsetProd_le_card_mul {ι σ R : Type*} [CommSemiring R] {s : Finset ι}
    {f : ι → MvPolynomial σ R} {d : ℕ} (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∏ i ∈ s, f i).totalDegree ≤ s.card * d :=
  (totalDegree_finsetProd_le hf).trans_eq <| by rw [Finset.sum_const, smul_eq_mul]

/-- Mapping coefficients cannot increase total degree, even when coefficients vanish. -/
theorem totalDegree_map_le {S T σ : Type*} [CommSemiring S] [CommSemiring T]
    (φ : S →+* T) (v : MvPolynomial σ S) :
    (v.map φ).totalDegree ≤ v.totalDegree :=
  Finset.sup_mono (MvPolynomial.support_map_subset φ v)

/-- The degree vector of `F`: its degree `degreeOf i F` in each variable `i`. -/
noncomputable def degreeVec {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (F : MvPolynomial σ R) : σ →₀ ℕ :=
  Multiset.toFinsupp F.degrees

@[simp] theorem degreeVec_apply {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (F : MvPolynomial σ R) (i : σ) : degreeVec F i = degreeOf i F := by
  rw [degreeOf_def]
  rfl

/-- Every monomial of `F` lies coordinatewise below the degree vector of `F`. -/
theorem le_degreeVec {σ R : Type*} [CommSemiring R] [DecidableEq σ] {F : MvPolynomial σ R}
    {s : σ →₀ ℕ} (hs : s ∈ F.support) : s ≤ degreeVec F := fun i => by
  simpa using monomial_le_degreeOf i hs

end MvPolynomial
