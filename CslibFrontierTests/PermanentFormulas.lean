/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (regression tests)

import CslibFrontier.Computability.Circuit.Arithmetic.Permanent
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.BooleanSum
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Formula
import CslibFrontier.Computability.Circuit.Arithmetic.Permanent.Projection
import CslibFrontier.Foundations.Data.Matrix.Permanent
import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
import CslibFrontier.Foundations.Data.Matrix.Permanent.TwoEntrySelector
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Permanent projections of concrete arithmetic formulas and specialization matrices

Ordinary `module` clients of `Formula.isProjection_permanent` and the specialization-matrix
characterization (`IsSubstEntry`, `IsSubstMatrix`,
`isProjection_permanent_iff_exists_isSubstMatrix`):

* `(X₀ + 1) * (X₁ + 2)` has five operation nodes, giving a `6 × 6` permanent projection via
  `Formula.isProjection_permanent`, and also arises directly from an explicit `3 × 3`
  specialization matrix via `isProjection_permanent_iff_exists_isSubstMatrix`.
* `X₀ * X₁` is not a substitution entry and hence not a projection of the `1 × 1` generic
  permanent, exercising the forward direction of `isProjection_permanent_iff_exists_isSubstMatrix`.
* `(X₀ + 2) * (X₀ + X₁)` evaluates to `50` on `(3, 7)` and gives a `5 × 5` projection, padded and
  multiplied to `8 × 8`. Squaring in characteristic two and zero-dimensional boundary cases are
  checked alongside.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PermanentFormulas

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

private def factored : Formula (arithSignature ℕ) 2 :=
  .gate₂ .mul rfl
    (.gate₂ .add rfl (.input 0) (.gate (.const 1) Fin.elim0))
    (.gate₂ .add rfl (.input 1) (.gate (.const 2) Fin.elim0))

private theorem factored_size : factored.size = 5 := by
  simp [factored]

example : factored.eval (arithInterpretation ℕ) ![3, 4] = 24 := by
  norm_num [factored, Formula.eval, Formula.gate₂, arithInterpretation, arithInterpretationWith]

-- Formula simulation represents `(X₀ + 1) * (X₁ + 2)` as a projection of the `6 × 6` permanent.
example : IsProjection
    ((X 0 + 1) * (X 1 + 2) : MvPolynomial (Fin 2) ℕ)
    (genericMatrix ℕ 6).permanent := by
  have h := factored.isProjection_permanent
  rw [factored_size] at h
  simpa [factored, Formula.eval, Formula.gate₂, arithInterpretationWith, map_ofNat] using h

-- The public specialization-matrix characterization gives a sharper `3 × 3` projection directly.
private noncomputable def factoredMatrix : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) ℕ) :=
  !![X 0, 0, 1; 2, X 1, 2; 1, 1, 1]

private theorem isSubstMatrix_factoredMatrix : IsSubstMatrix factoredMatrix := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [factoredMatrix]

example : IsProjection
    ((X 0 + 1) * (X 1 + 2) : MvPolynomial (Fin 2) ℕ)
    (genericMatrix ℕ 3).permanent := by
  refine isProjection_permanent_iff_exists_isSubstMatrix.mpr ⟨factoredMatrix,
    isSubstMatrix_factoredMatrix, ?_⟩
  simp [factoredMatrix, Matrix.permanent_succ_row_zero, Fin.sum_univ_three, Fin.sum_univ_two,
    Fin.succAbove]
  ring

-- Block-diagonal combination on `Fin 2 ⊕ Fin 2` exercises `IsSubstMatrix.fromBlocks` and
-- `IsSubstMatrix.isProjection_permanent` without manual index equivalences.
example : IsProjection
    ((X 0 + 1) * (X 1 + 2) : MvPolynomial (Fin 2) ℕ)
    (genericMatrix ℕ 4).permanent := by
  let M₁ : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℕ) := !![X 0, 1; 1, 1]
  let M₂ : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2) ℕ) := !![X 1, 2; 1, 1]
  have hM₁ : IsSubstMatrix M₁ := fun i j => by fin_cases i <;> fin_cases j <;> simp [M₁]
  have hM₂ : IsSubstMatrix M₂ := fun i j => by fin_cases i <;> fin_cases j <;> simp [M₂]
  have hperm : (Matrix.fromBlocks M₁ 0 0 M₂).permanent = (X 0 + 1) * (X 1 + 2) := by
    rw [Matrix.permanent_fromBlocks_zero]
    simp [M₁, M₂, Matrix.permanent_succ_row_zero, Fin.sum_univ_two]
  have h := (hM₁.fromBlocks .zero .zero hM₂).isProjection_permanent
  rwa [hperm] at h

-- Nonvacuity / forward characterization: `X 0 * X 1` is not a single substitution entry, hence
-- not a projection of the `1 × 1` generic permanent.
private theorem not_isSubstEntry_mul : ¬ IsSubstEntry (X 0 * X 1 : MvPolynomial (Fin 2) ℕ) := by
  rintro ⟨s, hs⟩
  rcases s with i | c
  · fin_cases i
    · have h := congrArg (MvPolynomial.eval ![1, 0]) hs
      norm_num at h
    · have h := congrArg (MvPolynomial.eval ![0, 1]) hs
      norm_num at h
  · have h0 := congrArg (MvPolynomial.eval ![0, 0]) hs
    have h1 := congrArg (MvPolynomial.eval ![1, 1]) hs
    norm_num at h0 h1
    omega

example : ¬ IsProjection (X 0 * X 1 : MvPolynomial (Fin 2) ℕ) (genericMatrix ℕ 1).permanent := by
  intro h
  obtain ⟨M, hM, hperm⟩ := isProjection_permanent_iff_exists_isSubstMatrix.mp h
  rw [Matrix.permanent_unique] at hperm
  exact not_isSubstEntry_mul (hperm ▸ hM 0 0)

private def mixed : Formula (arithSignature ℕ) 2 :=
  .gate₂ .mul rfl
    (.gate₂ .add rfl (.input 0) (.gate (.const 2) Fin.elim0))
    (.gate₂ .add rfl (.input 0) (.input 1))

private theorem mixed_size : mixed.size = 4 := by
  simp [mixed]

example : mixed.eval (arithInterpretation ℕ) ![3, 7] = 50 := by
  norm_num [mixed, Formula.eval, Formula.gate₂, arithInterpretation, arithInterpretationWith]

private theorem mixed_projection : IsProjection
    ((X 0 + 2) * (X 0 + X 1) : MvPolynomial (Fin 2) ℕ)
    (genericMatrix ℕ 5).permanent := by
  have h := mixed.isProjection_permanent
  rw [mixed_size] at h
  simpa [mixed, Formula.eval, Formula.gate₂, arithInterpretationWith] using h

-- Multiplicative closure and padding use the same projection API.
example : IsProjection
    (((X 0 + 2) * (X 0 + X 1)) * X 0 : MvPolynomial (Fin 2) ℕ)
    (genericMatrix ℕ 8).permanent := by
  have hx : IsProjection (X (0 : Fin 2) : MvPolynomial (Fin 2) ℕ)
      (genericMatrix ℕ 1).permanent :=
    (Formula.input (σ := arithSignature ℕ) (n := 2) 0).isProjection_permanent
  exact isProjection_permanent_mono (by decide : 5 + 1 ≤ 8) (mixed_projection.permanent_mul hx)

example : IsProjection (mixed.toCircuit.polynomial 0) (genericMatrix ℕ 5).permanent := by
  have h := mixed.isProjection_permanent_toCircuit
  rw [mixed_size] at h
  exact h

private def square : Formula (arithSignature (ZMod 2)) 1 :=
  .gate₂ .mul rfl (.input 0) (.input 0)

example : IsProjection (X 0 ^ 2 : MvPolynomial (Fin 1) (ZMod 2))
    (genericMatrix (ZMod 2) 2).permanent := by
  have h := square.isProjection_permanent
  rw [show square.size = 1 by decide] at h
  simpa [square, Formula.eval, Formula.gate₂, arithInterpretationWith, sq] using h

private def constantOnly : Formula (arithSignature ℕ) 0 := .gate (.const 7) Fin.elim0

example : IsProjection (C 7 : MvPolynomial (Fin 0) ℕ) (genericMatrix ℕ 2).permanent := by
  have h := constantOnly.isProjection_permanent
  rw [show constantOnly.size = 1 by decide] at h
  simpa [constantOnly, Formula.eval, arithInterpretationWith] using h

-- The upper-right block can be nonzero: square diagonal blocks still factor.
example : (Matrix.fromBlocks (!![2] : Matrix (Fin 1) (Fin 1) ℕ)
    (!![3, 11] : Matrix (Fin 1) (Fin 2) ℕ) 0 !![2, 3; 5, 7]).permanent = 58 := by
  rw [Matrix.permanent_fromBlocks_zero₂₁, Matrix.permanent_unique,
    Matrix.permanent_succ_row_zero, Fin.sum_univ_two]
  decide

example (A : Matrix (Fin 2) (Fin 2) ℕ) :
    (Matrix.fromBlocks A (0 : Matrix (Fin 2) (Fin 0) ℕ) 0 1).permanent = A.permanent := by
  rw [Matrix.permanent_fromBlocks_zero, Matrix.permanent_one, mul_one]

example : ((!![2, 3; 5, 7] : Matrix (Fin 2) (Fin 2) ℕ).submatrix
    (Equiv.swap 0 1) (Equiv.refl _)).permanent = 29 := by
  rw [Matrix.permanent_submatrix_equiv_equiv, Matrix.permanent_succ_row_zero, Fin.sum_univ_two]
  decide

end CslibFrontierTests.PermanentFormulas

namespace CslibFrontierTests.PermanentBooleanSum

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

private noncomputable def selectorPolynomial (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin (4 + 1)) K :=
  projection ![Sum.inl 4, .inl 1, .inl 2, .inl 3] (genericMatrix K 2).permanent

private theorem selector_map (K : Type*) :
    (fun k : Fin 4 => (Sum.inl
      (if k = finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) then Fin.natAdd 4 (0 : Fin 1)
        else Fin.castAdd 1 k) : Fin 5 ⊕ K)) =
      ![Sum.inl 4, .inl 1, .inl 2, .inl 3] := by
  funext k
  fin_cases k <;> rfl

example : IsProjection (booleanSum 1 (selectorPolynomial ℚ)) (genericMatrix ℚ 3).permanent := by
  have h := isProjection_booleanSum_entry_permanent (K := ℚ) (d := 2) 0 0 (1 / 2)
    (by norm_num)
  rw [selector_map] at h
  exact h

example : IsProjection (booleanSum 1 (selectorPolynomial (ZMod 3)))
    (genericMatrix (ZMod 3) 3).permanent := by
  have h := isProjection_booleanSum_entry_permanent (K := ZMod 3) (d := 2) 0 0 2 (by decide)
  rw [selector_map] at h
  exact h

private theorem selectorPolynomial_eq (K : Type*) [CommSemiring K] :
    selectorPolynomial K = X 4 * X 3 + X 1 * X 2 := by
  unfold selectorPolynomial
  rw [Matrix.permanent_succ_row_zero, Fin.sum_univ_two, Matrix.permanent_succ_row_zero,
    Matrix.permanent_succ_row_zero, Fin.sum_univ_one, Fin.sum_univ_one]
  simp [Matrix.permanent, genericMatrix, finProdFinEquiv]

private theorem booleanSum_selectorPolynomial : booleanSum 1 (selectorPolynomial ℚ) =
    2 * X 1 * X 2 + X 3 := by
  rw [selectorPolynomial_eq, booleanSum,
    ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  have h2 (h : (2 : Fin 5) ≠ Fin.last 4) : Fin.castPred (2 : Fin 5) h = (2 : Fin 4) := rfl
  have h3 (h : (3 : Fin 5) ≠ Fin.last 4) : Fin.castPred (3 : Fin 5) h = (3 : Fin 4) := rfl
  norm_num [booleanAssignment, Fin.append, Fin.addCases, h2, h3]
  ring

example : aeval (![99, 3, 5, 7] : Fin 4 → ℚ)
    (booleanSum 1 (selectorPolynomial ℚ)) = 37 := by
  rw [booleanSum_selectorPolynomial]
  norm_num

example : booleanSum 1 (projection (fun _ : Fin 1 => (Sum.inl (1 : Fin 2) : Fin 2 ⊕ ℚ))
    (genericMatrix ℚ 1).permanent) = 1 := by
  rw [Matrix.permanent_unique, booleanSum,
    ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  norm_num [genericMatrix, booleanAssignment, Fin.append, Fin.addCases]

example : ¬ ∃ half : ZMod 2, 2 * half = 1 := by
  rintro ⟨half, hhalf⟩
  have htwo : (2 : ZMod 2) = 0 := by decide
  rw [htwo, zero_mul] at hhalf
  exact zero_ne_one hhalf

-- Simultaneous substitution on the diagonal sends b² + xy to 1 + 2xy.
example : IsProjection (booleanSum 1 (projection
    (![.inl 4, .inl 1, .inl 2, .inl 4] : Fin 4 → Fin 5 ⊕ ZMod 3)
    (genericMatrix (ZMod 3) 2).permanent)) (genericMatrix (ZMod 3) 5).permanent := by
  have h := isProjection_booleanSum_twoEntries_permanent (S := ZMod 3) (d := 2)
    (0, 0) (1, 1) (by decide) 2 (by decide)
  convert h using 4
  funext k
  fin_cases k <;> rfl

-- Independent zero/one choices would double this answer for two entries in the same row.
example : (Cslib.ForMathlib.Matrix.twoEntrySelector (!![0, 0; 3, 5] : Matrix (Fin 2) (Fin 2) ℚ)
    (0, 0) (0, 1) (1 / 2)).permanent = 8 := by
  rw [Cslib.ForMathlib.Matrix.permanent_twoEntrySelector]
  have per (M : Matrix (Fin 2) (Fin 2) ℚ) : M.permanent = M 0 0 * M 1 1 + M 0 1 * M 1 0 := by
    rw [Matrix.permanent_succ_row_zero, Fin.sum_univ_two, Matrix.permanent_unique,
      Matrix.permanent_unique]
    rfl
  rw [per, per]
  norm_num [Matrix.single_apply]

end CslibFrontierTests.PermanentBooleanSum

namespace CslibFrontierTests.PermanentVNP

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

example : booleanSum 0 (ryserPoly ℤ 0) = 1 := by
  simp [ryserPoly]

example : aeval (![2, 3, 5, 7, 0, 0] : Fin 6 → ℤ) (ryserPoly ℤ 2) = 0 := by
  norm_num [ryserPoly, Fin.prod_univ_two, Fin.sum_univ_two, finProdFinEquiv,
    Fin.natAdd, Fin.castAdd]

example : aeval (![2, 3, 5, 7, 1, 0] : Fin 6 → ℤ) (ryserPoly ℤ 2) = -10 := by
  norm_num [ryserPoly, Fin.prod_univ_two, Fin.sum_univ_two, finProdFinEquiv,
    Fin.natAdd, Fin.castAdd]

example : aeval (![2, 3, 5, 7, 0, 1] : Fin 6 → ℤ) (ryserPoly ℤ 2) = -21 := by
  norm_num [ryserPoly, Fin.prod_univ_two, Fin.sum_univ_two, finProdFinEquiv,
    Fin.natAdd, Fin.castAdd]

example : aeval (![2, 3, 5, 7, 1, 1] : Fin 6 → ℤ) (ryserPoly ℤ 2) = 60 := by
  norm_num [ryserPoly, Fin.prod_univ_two, Fin.sum_univ_two, finProdFinEquiv,
    Fin.natAdd, Fin.castAdd]

example : aeval (![2, 3, 5, 7] : Fin 4 → ℤ) (booleanSum 2 (ryserPoly ℤ 2)) = 29 := by
  rw [booleanSum_ryserPoly, Matrix.permanent_succ_row_zero,
    Fin.sum_univ_two, Matrix.permanent_succ_row_zero, Matrix.permanent_succ_row_zero,
    Fin.sum_univ_one, Fin.sum_univ_one]
  norm_num [Matrix.permanent, genericMatrix, finProdFinEquiv]

example : ∃ c : Circuit (arithSignature ℤ) 6 1, c.size ≤ 21 ∧
    c.polynomial 0 = ryserPoly ℤ 2 ∧
    c.eval (arithInterpretation ℤ) ![2, 3, 5, 7, 1, 0] 0 = -10 := by
  obtain ⟨c, hc, hs⟩ := exists_circuit_ryserPoly (R := ℤ) 2
  refine ⟨c, hs, hc, ?_⟩
  rw [← c.eval_polynomial, hc]
  norm_num [ryserPoly, Fin.prod_univ_two, Fin.sum_univ_two, finProdFinEquiv,
    Fin.natAdd, Fin.castAdd]

-- In characteristic two the sign factor becomes `1`; membership still concerns formal
-- polynomials, and the Boolean sum has the expected two distinct permutation monomials.
example : booleanSum 2 (ryserPoly (ZMod 2) 2) =
    X (0 : Fin 4) * X 3 + X 1 * X 2 := by
  rw [booleanSum_ryserPoly, Matrix.permanent_succ_row_zero,
    Fin.sum_univ_two, Matrix.permanent_succ_row_zero, Matrix.permanent_succ_row_zero,
    Fin.sum_univ_one, Fin.sum_univ_one]
  simp [Matrix.permanent, genericMatrix, finProdFinEquiv]

example : aeval (![1, 1, 1, 1] : Fin 4 → ZMod 2)
    (booleanSum 2 (ryserPoly (ZMod 2) 2)) = 0 := by
  rw [booleanSum_ryserPoly, Matrix.permanent_succ_row_zero,
    Fin.sum_univ_two, Matrix.permanent_succ_row_zero, Matrix.permanent_succ_row_zero,
    Fin.sum_univ_one, Fin.sum_univ_one]
  norm_num [Matrix.permanent, genericMatrix, finProdFinEquiv]
  decide

end CslibFrontierTests.PermanentVNP
