/-
Copyright (c) 2026 Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.MvPolynomial.LowDegreeRoot
import CslibFrontier.Foundations.Data.MvPolynomial.RestrictedHessianRank
import CslibFrontier.Foundations.Data.MvPolynomial.SetMultilinearProjection
import CslibFrontier.Foundations.Data.MvPolynomial.WeightSubstitution
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

set_option linter.privateModule false

/-!
# The low-degree part of a root: concrete checks

The polynomial `x₀ x₁` is the root of `y - x₀ x₁` and a double root of `(y - x₀ x₁)²`. In both
cases the formula for roots applies, in the second after one derivative in `y`.
-/

namespace CslibFrontierTests.LowDegreeRoot

open MvPolynomial

/-- The root `x₀ x₁`. -/
noncomputable def root : MvPolynomial (Fin 2) ℚ := X 0 * X 1

/-- The equation `y - x₀ x₁ = 0`. -/
noncomputable def eqn : Polynomial (MvPolynomial (Fin 2) ℚ) :=
  Polynomial.X - Polynomial.C root

theorem eval_eqn : eqn.eval root = 0 := by
  simp [eqn]

theorem eqn_ne_zero : eqn ≠ 0 :=
  Polynomial.X_sub_C_ne_zero _

theorem totalDegree_root : root.totalDegree ≤ 1 + 1 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

theorem constantCoeff_root : constantCoeff root = 0 := by
  simp [root]

/-- The root `x₀ x₁` of `y - x₀ x₁` is given, to degree two, by Lagrange inversion: here
`y - P / a` is the constant polynomial `x₀ x₁`. -/
example : truncateTotalDegree 2 root = truncateTotalDegree 2 (∑ m ∈ Finset.range (2 * (2 + 1)),
    ((m : ℚ) + 1)⁻¹ • ((Polynomial.X -
      Polynomial.C (C (constantCoeff (eqn.coeff 1))⁻¹) * eqn) ^ (m + 1)).coeff m) :=
  truncateTotalDegree_root_eq constantCoeff_root eval_eqn (by simp [eqn]) 2

/-- Any root of a nonzero polynomial has the form of the general theorem. -/
example : ∃ (j : ℕ) (x₀ : Fin 2 → ℚ),
    constantCoeff ((Polynomial.taylor (C (eval x₀ root)) ((Polynomial.derivative^[j] eqn).map
      (shift x₀ : _ →ₐ[ℚ] _).toRingHom)).coeff 1) ≠ 0 :=
  let ⟨j, x₀, h, _⟩ := exists_shift_eq_truncate_sum_of_root eqn_ne_zero eval_eqn
  ⟨j, x₀, h⟩

/-- The double root `x₀ x₁` of `(y - x₀ x₁)²` is a root of the first derivative whose second
derivative does not vanish. -/
example : ∃ j : ℕ, (Polynomial.derivative^[j] (eqn ^ 2)).eval root = 0 ∧
    (Polynomial.derivative^[j + 1] (eqn ^ 2)).eval root ≠ 0 :=
  exists_iterate_derivative_eval_ne_zero (pow_ne_zero 2 eqn_ne_zero)
    (by rw [Polynomial.eval_pow, eval_eqn, zero_pow two_ne_zero])

end CslibFrontierTests.LowDegreeRoot

/-! ## Consolidated tests from `Data/MvPolynomial/RestrictedHessianRank.lean` -/

/-!
# Restricted Hessian rank: concrete checks

Exercises `Cslib.ForMathlib.MvPolynomial.hessianBilin`,
`Cslib.ForMathlib.MvPolynomial.hessianRestrict`, `Cslib.ForMathlib.MvPolynomial.hessianRankOn`,
`Cslib.ForMathlib.MvPolynomial.coordSubspace`, and the rank-drop and algebraic
bounds on `X 0 * X 1 : MvPolynomial (Fin 2) K` over `ℚ` and `ZMod 2`.
-/

namespace CslibFrontierTests.RestrictedHessianRank

open MvPolynomial Cslib.ForMathlib.MvPolynomial

/-- Evaluating `hessianBilin (X 0 * X 1)` on standard basis vectors over `ZMod 2`. -/
example :
    hessianBilin (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)) ![1, 0] ![0, 1] = 1 := by
  simp [hessianBilin, hessian_mul, Matrix.vecMulVec_apply, gradient, pderiv_X]

/-- Restricting `X 0 * X 1` to `coordSubspace ℚ {0}` drops the Hessian rank to `0`,
showing equality in `hessianRankOn_subspace_drop` (factor `2` is sharp). -/
example :
    hessianRankOn (coordSubspace ℚ ({0} : Set (Fin 2))) (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) =
      0 := by
  have hZero :
      hessianRestrict (coordSubspace ℚ ({0} : Set (Fin 2)))
        (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
    ext u v
    have hu1 : u.val 1 = 0 := u.property 1 (by simp)
    have hv1 : v.val 1 = 0 := v.property 1 (by simp)
    change hessianBilin (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) u.val v.val = 0
    simp only [hessianBilin, hessian_mul, hessian_X, eval_X, smul_zero, zero_add,
      Matrix.add_apply, Matrix.vecMulVec_apply, gradient, pderiv_X, Pi.single_apply,
      Fin.sum_univ_two, hu1, hv1]
    simp
  dsimp only [hessianRankOn]
  rw [hZero, LinearMap.range_zero, finrank_bot]

/-- Over `ZMod 2`, `hessianRankOn ⊤ (X 0 * X 1) = 2`, matching `hessianRankOn_mul_le_two`. -/
example :
    hessianRankOn (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2))
      (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)) = 2 := by
  have hLe : hessianRankOn (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2))
      (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)) ≤ 2 :=
    hessianRankOn_mul_le_two _ (by simp) (by simp)
  have hSurj : LinearMap.range
      (hessianRestrict (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2))
        (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2))) = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    refine ⟨⟨![φ ⟨![0, 1], trivial⟩, φ ⟨![1, 0], trivial⟩], trivial⟩, ?_⟩
    ext ⟨v, _⟩
    change hessianBilin (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2))
      ![φ ⟨![0, 1], trivial⟩, φ ⟨![1, 0], trivial⟩] v = φ ⟨v, trivial⟩
    have hV : (⟨v, trivial⟩ : (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2))) =
        v 0 • ⟨![1, 0], trivial⟩ + v 1 • ⟨![0, 1], trivial⟩ := by
      ext i; fin_cases i <;> simp
    rw [hV, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [hessianBilin, hessian_mul, hessian_X, eval_X, smul_zero, zero_add,
      Matrix.add_apply, Matrix.vecMulVec_apply, gradient, pderiv_X, Pi.single_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    simp [mul_comm, add_comm]
  refine le_antisymm hLe ?_
  dsimp only [hessianRankOn]
  rw [hSurj, finrank_top, Subspace.dual_finrank_eq, finrank_top, Module.finrank_fin_fun]

/-- Negation and cancellation check via `hessianRankOn_neg` and `hessianRankOn_zero`. -/
example :
    hessianRankOn (⊤ : Submodule ℚ (Fin 2 → ℚ))
      (-(X 0 * X 1) + X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = 0 ∧
    hessianRankOn (⊤ : Submodule ℚ (Fin 2 → ℚ)) (-(X 0 * X 1) : MvPolynomial (Fin 2) ℚ) =
      hessianRankOn (⊤ : Submodule ℚ (Fin 2 → ℚ)) (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) := by
  refine ⟨?_, hessianRankOn_neg _ _⟩
  rw [neg_add_cancel]
  exact hessianRankOn_zero _

end CslibFrontierTests.RestrictedHessianRank

/-! ## Consolidated tests from `Data/MvPolynomial/SetMultilinearProjection.lean` -/

/-!
# The set-multilinear projection on small polynomials

The variables `x₀, x₁, x₂` are split into the blocks `{x₀, x₁}` and `{x₂}`. The projection of
`(1 + x₀)(2 + x₂)` onto both blocks is `x₀ x₂`, computed term by term; its projection onto the
first block is `2 x₀`, computed through both product formulas; its projection onto no blocks is the
constant coefficient `2`. Ordered splits are checked on both sides. The monomial `x₀ x₁`, two
variables of one block, is set-multilinear on no set of blocks, and `x₀ x₂` is weighted homogeneous
for the block weight. Merging `x₀` and `x₁` into one variable is a renaming along the blocks, and
commutes with the projection on `x₀ x₂ + x₁ x₂`.
-/

namespace CslibFrontierTests.SetMultilinearProjection

open MvPolynomial

/-- The blocks `{x₀, x₁}` and `{x₂}`. -/
private def blk : Fin 3 → Fin 2 := ![0, 0, 1]

/-- The polynomial `(1 + x₀)(2 + x₂)`. -/
private noncomputable def f : MvPolynomial (Fin 3) ℚ := (1 + X 0) * (C 2 + X 2)

/-- Term by term: only `x₀ x₂` takes one variable from each block. -/
example : smProj blk Finset.univ f = X 0 * X 2 := by
  have hf : f = C 2 + C 2 * X 0 + X 2 + X 0 * X 2 := by
    rw [f]
    ring
  have h02 : IsSetMultilinear blk Finset.univ (X 0 * X 2 : MvPolynomial (Fin 3) ℚ) := by
    have h := (isSetMultilinear_X (K := ℚ) blk 0).mul (isSetMultilinear_X blk 2)
      (by decide)
    exact (by decide : ({blk 0} ∪ {blk 2} : Finset (Fin 2)) = Finset.univ) ▸ h
  rw [hf, map_add, map_add, map_add, smProj_C_mul, smProj_C, smProj_X, smProj_X,
    h02.smProj_eq_self, ite_eq_right (by decide), ite_eq_right (by decide),
    ite_eq_right (by decide)]
  ring

/-- Through the product formula `smProj_mul`, summing over the two subsets of the first block:
the projection of `f` onto the first block is `2 x₀`. -/
example : smProj blk {0} f = C 2 * X 0 := by
  have hP : ({0} : Finset (Fin 2)).powerset = {∅, {0}} := by decide
  rw [f, smProj_mul, hP, Finset.sum_pair (by decide), Finset.sdiff_empty, Finset.sdiff_self,
    smProj_empty, smProj_empty]
  simp [smProj_one, smProj_C, smProj_X, blk, mul_comm]

/-- Through the finite product formula `smProj_prod`, summing over the two ordered splits of the
first block into two parts. -/
example : smProj blk {0} (∏ j, ![1 + X 0, C 2 + X 2] j : MvPolynomial (Fin 3) ℚ) = C 2 * X 0 := by
  have hB : blockSplits (Fin 2) ({0} : Finset (Fin 2)) = {![{0}, ∅], ![∅, {0}]} := by decide
  rw [smProj_prod, hB, Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two, smProj_one, smProj_C, smProj_X, smProj_empty, blk, mul_comm]

/-- On no blocks the projection is the constant coefficient. -/
example : smProj blk ∅ f = C 2 := by
  simp [smProj_empty, f]

/-- The monomial `x₀ x₁` takes two variables from the first block, so it is set-multilinear on
no set of blocks. -/
example (S : Finset (Fin 2)) :
    Finsupp.single 0 1 + Finsupp.single 1 1 ∉ Set.range (blockMonomial blk S) := by
  intro h
  have h0 := DFunLike.congr_fun (mem_range_blockMonomial_iff.1 h) 0
  have h2 : (Finsupp.mapDomain blk (Finsupp.single 0 1 + Finsupp.single 1 1)) 0 = 2 := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    simp [blk]
  have h1 : (∑ i ∈ S, Finsupp.single i 1 : Fin 2 →₀ ℕ) 0 ≤ 1 := by
    rw [sum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq]
    split_ifs <;> omega
  omega

/-- A split of the two blocks into two parts, and a family that is not a split. -/
example : (![{0}, {1}] : Fin 2 → Finset (Fin 2)) ∈ blockSplits (Fin 2) Finset.univ := by
  refine mem_blockSplits.2 ⟨fun i j hij => ?_, by decide⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

example : (![{0}, {0}] : Fin 2 → Finset (Fin 2)) ∉ blockSplits (Fin 2) Finset.univ := by
  rw [mem_blockSplits]
  rintro ⟨-, h⟩
  exact absurd h (by decide)

/-- `x₀ x₂` and `x₁ x₂` take one variable from each block. -/
private theorem isSetMultilinear_X_mul_X_two (v : Fin 3) (hv : blk v = 0) :
    IsSetMultilinear blk Finset.univ (X v * X 2 : MvPolynomial (Fin 3) ℚ) := by
  have h := (isSetMultilinear_X (K := ℚ) blk v).mul (isSetMultilinear_X blk 2)
    (by rw [hv]; decide)
  rw [hv] at h
  exact (by decide : ({0} ∪ {blk 2} : Finset (Fin 2)) = Finset.univ) ▸ h

/-- For the block weight, sending `x₀, x₁` to `(1, 0)` and `x₂` to `(0, 1)`, the set-multilinear
polynomial `x₀ x₂` is weighted homogeneous of weighted degree `(1, 1)`. -/
example : IsWeightedHomogeneous (fun v => Finsupp.single (blk v) (1 : ℕ))
    (X 0 * X 2 : MvPolynomial (Fin 3) ℚ) (∑ i, Finsupp.single i 1) :=
  isSetMultilinear_iff_isWeightedHomogeneous.1 (isSetMultilinear_X_mul_X_two 0 rfl)

/-- Renaming each variable to its block merges `x₀` and `x₁`; it is a renaming along the blocks,
although it is not injective. Through `rename_smProj`, the projection onto both blocks of the
renamed `x₀ x₂ + x₁ x₂` is the renamed projection of `x₀ x₂ + x₁ x₂`, which is the polynomial
itself, so it is `2 • x₀ x₁`. -/
example : smProj id Finset.univ (rename blk (X 0 * X 2 + X 1 * X 2 : MvPolynomial (Fin 3) ℚ)) =
    2 • (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) := by
  have hg := (isSetMultilinear_X_mul_X_two 0 rfl).add (isSetMultilinear_X_mul_X_two 1 rfl)
  rw [← rename_smProj (blk := blk) (blk' := id) blk (fun _ => rfl), hg.smProj_eq_self]
  simp only [map_add, map_mul, rename_X]
  rw [two_smul]
  rfl

end CslibFrontierTests.SetMultilinearProjection

/-! ## Consolidated tests from `Data/MvPolynomial/WeightSubstitution.lean` -/

/-!
# Substituting powers of one variable: concrete checks

For `f = X 0 + X 1` over the rational numbers and the weight `(1, 2)`, the substitution gives
`t + t ^ 2`. The weight `(1, 2)` is injective on the two exponent
vectors of `f`, so it isolates a set of them for the coefficient family of `f`, and the
substitution is nonzero. The weight `(1, 1)` sends `X 0 - X 1` to zero.
-/

namespace CslibFrontierTests.WeightSubstitution

open MvPolynomial Cslib.ForMathlib.MvPolynomial

/-- Substituting `(t, t ^ 2)` into `X 0 + X 1` gives `t + t ^ 2`. -/
theorem aeval_X_add_X :
    aeval (fun i => (Polynomial.X : Polynomial ℚ) ^ (![1, 2] : Fin 2 → ℕ) i)
      (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) = Polynomial.X + Polynomial.X ^ 2 := by
  simp

/-- The weight `(1, 2)` isolates a set of exponent vectors of `X 0 + X 1`, so the substitution
is nonzero. -/
theorem aeval_X_add_X_ne_zero :
    aeval (fun i => (Polynomial.X : Polynomial ℚ) ^ (![1, 2] : Fin 2 → ℕ) i)
      (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
  classical
  have hinj : Set.InjOn (Finsupp.weight (![1, 2] : Fin 2 → ℕ))
      (({Finsupp.single 0 1, Finsupp.single 1 1} : Finset (Fin 2 →₀ ℕ)) : Set (Fin 2 →₀ ℕ)) := by
    simp [Set.InjOn, Finsupp.weight_apply]
  obtain ⟨S, -, hS⟩ := Cslib.exists_isolates_of_injOn (F := ℚ)
    (D := fun m => (X 0 + X 1 : MvPolynomial (Fin 2) ℚ).coeff m) hinj
  refine aeval_X_pow_ne_zero_of_isolates hS LinearMap.id ?_ (fun _ _ => rfl) ?_
  · refine support_add.trans (Finset.union_subset ?_ ?_) <;> simp [support_X]
  · exact ne_zero_iff.2 ⟨Finsupp.single 0 1, by simp [coeff_X, Finsupp.single_left_inj]⟩

/-- A weight that is not injective on the exponent vectors can kill a polynomial: `(1, 1)` sends
`X 0 - X 1` to zero. -/
theorem aeval_X_sub_X :
    aeval (fun i => (Polynomial.X : Polynomial ℚ) ^ (![1, 1] : Fin 2 → ℕ) i)
      (X 0 - X 1 : MvPolynomial (Fin 2) ℚ) = 0 := by
  simp

end CslibFrontierTests.WeightSubstitution
