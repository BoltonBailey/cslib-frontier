/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Copyright (c) 2026 Swarat Chaudhuri, Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger, Swarat Chaudhuri, Aviv Bar Natan
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Arithmetic.BorderDeterminantal
import CslibFrontier.Computability.Circuit.Arithmetic.BorderROABP
import CslibFrontier.Computability.Circuit.Arithmetic.SeparatingModule
import CslibFrontier.Foundations.Data.Matrix.Permanent
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Rat.Init
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for Border Determinantal Complexity, Border ROABP Debordering, and GCT Separating Modules
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.BorderDeterminantal

open Cslib.Circuits.Arithmetic MvPolynomial
open scoped LaurentSeries LaurentPolynomial

/-! ### 1. Landsberg–Manivel–Ressayre bounds over `ℚ` and `ZMod 5` -/

private theorem hasDetRep_perm2 :
    HasDeterminantalRepresentation (genericMatrix ℚ 2).permanent 2 := by
  refine ⟨!![X 0, -X 1; X 2, X 3], fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [totalDegree_neg]
  · rw [Matrix.det_fin_two_of, Matrix.permanent_succ_row_zero, Fin.sum_univ_two,
      Matrix.permanent_succ_row_zero, Matrix.permanent_succ_row_zero, Fin.sum_univ_one,
      Fin.sum_univ_one]
    simp [Matrix.permanent, genericMatrix, finProdFinEquiv]

/-- `dc_bar(perm₂) = 2` over `ℚ`: upper bound from the exact `2 × 2` representation and lower
bound from Landsberg–Manivel–Ressayre. -/
example : borderDeterminantalComplexity (genericMatrix ℚ 2).permanent = 2 := by
  refine le_antisymm
    (borderDeterminantalComplexity_le hasDetRep_perm2.hasBorderDeterminantalRepresentation) ?_
  refine le_borderDeterminantalComplexity_iff.2 fun m hm => ?_
  have := sq_le_two_mul_of_hasBorderDeterminantalRepresentation_permanent (K := ℚ) (by norm_num) hm
  exact_mod_cast (show 2 ≤ m by omega)

/-- Over `ℚ`, the `3 × 3` permanent has no border determinantal representation of size `4`, and
satisfies `5 ≤ dc_bar(perm₃) ≤ 7`. -/
example : ¬ HasBorderDeterminantalRepresentation (genericMatrix ℚ 3).permanent 4 := fun h => by
  have := sq_le_two_mul_of_hasBorderDeterminantalRepresentation_permanent (K := ℚ) (by norm_num) h
  omega

example : (5 : ℕ∞) ≤ borderDeterminantalComplexity (genericMatrix ℚ 3).permanent ∧
    borderDeterminantalComplexity (genericMatrix ℚ 3).permanent ≤ 7 := by
  refine ⟨le_borderDeterminantalComplexity_iff.2 fun m hm => ?_,
    (borderDeterminantalComplexity_le_determinantalComplexity _).trans
      (by simpa using determinantalComplexity_permanent_le (K := ℚ) 3)⟩
  have := sq_le_two_mul_of_hasBorderDeterminantalRepresentation_permanent (K := ℚ) (by norm_num) hm
  exact_mod_cast (show 5 ≤ m by omega)

private local instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- Over `ZMod 5` (`(3 - 1)! = 2 ≠ 0`), `3² ≤ 2 · dc_bar(perm₃)` still holds. -/
example :
    (3 : ℕ∞) ^ 2 ≤ 2 * borderDeterminantalComplexity (genericMatrix (ZMod 5) 3).permanent :=
  sq_le_two_mul_borderDeterminantalComplexity_permanent (by decide)

/-! ### 2. Sharp characteristic-2 witness -/

/-- Over `ZMod 2`, `(2 : ZMod 2) = 0`, so `dc_bar(perm₃) ≤ 3`, showing that `(n - 1)! ≠ 0`
cannot be dropped from the Landsberg–Manivel–Ressayre lower bound. -/
example : borderDeterminantalComplexity (genericMatrix (ZMod 2) 3).permanent ≤ 3 ∧
    ¬ 3 ^ 2 ≤ 2 * 3 ∧ (((3 - 1).factorial : ℕ) : ZMod 2) = 0 :=
  ⟨borderDeterminantalComplexity_permanent_le_of_two_eq_zero (by decide) 3, by omega, by decide⟩

/-! ### 3. Landsberg–Manivel–Ressayre `3 × 3` boundary witness `P_Λ` -/

/-- `lmrBoundaryMatrix ℚ 0 1` has a genuine `X⁻¹` pole, yet `det B(X) = P_Λ + X² · det S` cancels
every negative power of `X` and yields exact `dc_bar(P_Λ) = 3`. -/
example :
    (((lmrBoundaryMatrix ℚ 0 1).coeff (Finsupp.single 0 1)).coeff (-1)) = 1 ∧
    borderDeterminantalComplexity (lmrBoundaryPoly ℚ) = 3 :=
  ⟨lmrBoundaryMatrix_pole, borderDeterminantalComplexity_lmrBoundaryPoly⟩

/-- Laurent-polynomial truncation produces a matrix over `ℚ[T;T⁻¹]` for `lmrBoundaryPoly ℚ`. -/
example :
    ∃ A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 9) ℚ[T;T⁻¹]),
      (∀ i j, (A i j).totalDegree ≤ 1) ∧
        Approximates (MvPolynomial.map Cslib.RingTheory.LaurentSeries.ofLaurentPolynomial A.det)
          (lmrBoundaryPoly ℚ) :=
  hasBorderDeterminantalRepresentation_iff_exists_laurentPolynomial.1
    hasBorderDeterminantalRepresentation_lmrBoundaryPoly

/-! ### 4. Smooth-zero Hessian bound and border-formula universality -/

/-- Concrete smooth-zero Hessian bound on `q = X 0 * X 1 - X 2 * X 3` at `x₀ = ![1, 0, 0, 0]`:
any size-`m` border determinantal representation of `q` satisfies `(hessian x₀ q).rank ≤ 2 * m`. -/
example (m : ℕ) (h : HasBorderDeterminantalRepresentation
    (X 0 * X 1 - X 2 * X 3 : MvPolynomial (Fin 4) ℚ) m) :
    (hessian (![1, 0, 0, 0] : Fin 4 → ℚ) (X 0 * X 1 - X 2 * X 3 : MvPolynomial (Fin 4) ℚ)).rank ≤
      2 * m := by
  have hzero : eval (![1, 0, 0, 0] : Fin 4 → ℚ) (X 0 * X 1 - X 2 * X 3) = 0 := by
    simp
  have hsmooth : eval (![1, 0, 0, 0] : Fin 4 → ℚ)
      (pderiv (1 : Fin 4) (X 0 * X 1 - X 2 * X 3)) ≠ 0 := by
    simp [pderiv_X]
  exact rank_hessian_le_two_mul_of_hasBorderDeterminantalRepresentation h hzero hsmooth

/-- A size-`1` border formula `X 0 + X 1` over `ℚ⸨X⸩` gives `dc_bar(X 0 + X 1) ≤ 2`. -/
example :
    borderDeterminantalComplexity ((X 0 + X 1 : MvPolynomial (Fin 2) ℚ)) ≤ 2 := by
  let F : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature ℚ⸨X⸩) 2 :=
    .gate .add ![.input 0, .input 1]
  have hF : Approximates (F.eval (Cslib.Circuits.arithInterpretationWith ℚ⸨X⸩ C) X)
      (X 0 + X 1 : MvPolynomial (Fin 2) ℚ) := by
    have hmap : F.eval (Cslib.Circuits.arithInterpretationWith ℚ⸨X⸩ C) X =
        MvPolynomial.map (HahnSeries.C : ℚ →+* ℚ⸨X⸩) (X 0 + X 1) := by
      simp [F, Cslib.Circuits.Formula.eval, Cslib.Circuits.arithInterpretationWith]
    rw [hmap]
    exact approximates_map_C _
  simpa [F, Fin.sum_univ_two, one_add_one_eq_two] using
    borderDeterminantalComplexity_le_of_approximates_formula F hF

/-- Mulmuley–Sohoni homogeneous padded characterization yields a homogeneous `2 × 2` linear-form
determinant approximating `perm₂` (padded to degree `2`). -/
example :
    ∃ B : Matrix (Fin 2) (Fin 2) (MvPolynomial (Option (Fin (2 * 2))) ℚ⸨X⸩),
      (∀ i j, (B i j).IsHomogeneous 1) ∧
        Approximates B.det (X none ^ (2 - 2) * rename some (genericMatrix ℚ 2).permanent) :=
  (hasBorderDeterminantalRepresentation_iff_exists_homogeneous_padded
    (isHomogeneous_permanent_genericMatrix 2) le_rfl).1
    hasDetRep_perm2.hasBorderDeterminantalRepresentation

end CslibFrontierTests.Computability.Circuit.Arithmetic.BorderDeterminantal

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.BorderROABP

open MvPolynomial Cslib.Circuits.Arithmetic
open scoped LaurentSeries Polynomial

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### 1. Genuine `X⁻¹`-pole, degree-`4` border `ROABP` approximating `1 + X_0 * X_1` -/

private noncomputable def poleHighDegMatrices (K : Type*) [Field K] :
    Fin 2 → Matrix (Fin 2) (Fin 2) K⸨X⸩[X]
  | 0 => Matrix.of
      ![![1, Polynomial.C (HahnSeries.single (-1 : ℤ) (1 : K)) * Polynomial.X], ![0, 0]]
  | 1 => Matrix.of ![![1, 0],
      ![Polynomial.C (HahnSeries.single (1 : ℤ) (1 : K)) * Polynomial.X +
        Polynomial.C (HahnSeries.single (2 : ℤ) (1 : K)) * Polynomial.X ^ 4, 0]]

private theorem isBorderROABPInOrder_poleHighDeg (K : Type*) [Field K] :
    IsBorderROABPInOrder (K := K) 2 [0, 1] (1 + X 0 * X 1 : MvPolynomial (Fin 2) K) := by
  refine ⟨by decide, poleHighDegMatrices K, 0, 0, ?_⟩
  have hprod : roabpProd (poleHighDegMatrices K) [0, 1] 0 0 =
      1 + X 0 * X 1 + HahnSeries.single (1 : ℤ) (1 : K) • (X 0 * X 1 ^ 4) := by
    simp only [roabpProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, poleHighDegMatrices,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_add, map_mul,
      map_pow, Polynomial.aeval_C, Polynomial.aeval_X, algebraMap_eq]
    have h1 : HahnSeries.single (-1 : ℤ) (1 : K) * HahnSeries.single (1 : ℤ) (1 : K) = 1 := by
      rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one, HahnSeries.single_zero_one]
    have h2 : HahnSeries.single (-1 : ℤ) (1 : K) * HahnSeries.single (2 : ℤ) (1 : K) =
        HahnSeries.single (1 : ℤ) (1 : K) := by
      rw [HahnSeries.single_mul_single, mul_one]
      norm_num
    calc (1 + (C (HahnSeries.single (-1 : ℤ) (1 : K)) * X 0) *
          (C (HahnSeries.single (1 : ℤ) (1 : K)) * X 1 +
            C (HahnSeries.single (2 : ℤ) (1 : K)) * X 1 ^ 4) : MvPolynomial (Fin 2) K⸨X⸩)
        = 1 + (C (HahnSeries.single (-1 : ℤ) 1 * HahnSeries.single 1 1) * (X 0 * X 1) +
            C (HahnSeries.single (-1 : ℤ) 1 * HahnSeries.single 2 1) * (X 0 * X 1 ^ 4)) := by
          simp only [map_mul]
          ring
      _ = 1 + X 0 * X 1 + HahnSeries.single (1 : ℤ) (1 : K) • (X 0 * X 1 ^ 4) := by
          rw [h1, h2, map_one, one_mul, smul_eq_C_mul, add_assoc]
  intro d i hi
  rw [hprod, AddMonoidAlgebra.coeff_add, add_apply, AddMonoidAlgebra.coeff_smul_apply,
      smul_eq_mul,
    HahnSeries.coeff_add,
    show ((HahnSeries.single (1 : ℤ) (1 : K) *
        (X 0 * X 1 ^ 4 : MvPolynomial (Fin 2) K⸨X⸩).coeff d).coeff i) = 0 by
      have hsupp : (X 0 * X 1 ^ 4 : MvPolynomial (Fin 2) K⸨X⸩).coeff d =
          if Finsupp.single 0 1 + 4 • Finsupp.single 1 1 = d then 1 else 0 := by
        rw [X, X, monomial_pow, monomial_mul_monomial, one_pow, one_mul, coeff_monomial]
        exact if_congr eq_comm rfl rfl
      rw [hsupp]
      split_ifs
      · simp only [mul_one, HahnSeries.coeff_single, ite_eq_right_iff]
        intro h; omega
      · simp,
    add_zero]
  have heq : (1 + X 0 * X 1 : MvPolynomial (Fin 2) K⸨X⸩) =
      MvPolynomial.map (HahnSeries.C : K →+* K⸨X⸩) (1 + X 0 * X 1) := by
    simp [map_add, map_mul]
  rw [heq]
  exact approximates_map_C _ d i hi

private theorem concrete_debordering_and_hittingSet :
    (∃ (M₀ : Fin 2 → Matrix (Fin 2) (Fin 2) (ZMod 2)[X]) (s₀ t₀ : Fin 2),
      (∀ i s t, (M₀ i s t).natDegree ≤ 1) ∧
      (1 + X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)) = roabpProd M₀ [0, 1] s₀ t₀) ∧
    (IsROABP 2 1 (1 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ)) ∧
    (∃ x ∈ roabpHittingSet ℚ 2 2 1, eval x (1 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0) ∧
    (∃ x ∈ anyOrderHittingSet ℚ 2 2, eval x (1 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0) := by
  have hdeg2 : ∀ i : Fin 2, (1 + X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)).degreeOf i ≤ 1 :=
    fun i => by fin_cases i <;>
      refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (by simp) ?_) <;>
      refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_ <;>
      simp [MvPolynomial.degreeOf_X]
  have hdegQ : ∀ i : Fin 2, (1 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ).degreeOf i ≤ 1 :=
    fun i => by fin_cases i <;>
      refine (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (by simp) ?_) <;>
      refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_ <;>
      simp [MvPolynomial.degreeOf_X]
  have hneQ : (1 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ℚ))) h0
    simp at this
  have hanyQ : IsAnyOrderBorderROABP 2 (1 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ) := by
    rw [isAnyOrderBorderROABP_iff_isAnyOrderROABP]
    intro l hl hfull
    let Mex : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ[X]
      | 0 => Matrix.of ![![1, Polynomial.X], ![0, 0]]
      | 1 => Matrix.of ![![1, 0], ![Polynomial.X, 0]]
    have h01 : (1 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = roabpProd Mex [0, 1] 0 0 := by
      simp [roabpProd, Mex, Matrix.mul_apply, Fin.sum_univ_two]
    have h10 : (1 + X 0 * X 1 : MvPolynomial (Fin 2) ℚ) =
        roabpProd (fun i => Mex (1 - i)) [1, 0] 0 0 := by
      simp [roabpProd, Mex, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l'⟩⟩⟩
    · exact absurd (hfull 0) (by simp)
    · have ha0 := hfull 0
      have ha1 := hfull 1
      fin_cases a <;> simp at ha0 ha1
    · fin_cases a <;> fin_cases b
      · simp at hl
      · exact ⟨Mex, 0, 0, h01⟩
      · exact ⟨fun i => Mex (1 - i), 0, 0, h10⟩
      · simp at hl
    · fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨M₀, s₀, t₀, hM₀, hfeq⟩ :=
      exists_exact_roabp_of_isBorderROABPInOrder hdeg2 (isBorderROABPInOrder_poleHighDeg (ZMod 2))
    exact ⟨M₀, s₀, t₀, hM₀, hfeq⟩
  · exact (isBorderROABP_iff_isROABP hdegQ).1 ⟨[0, 1], isBorderROABPInOrder_poleHighDeg ℚ⟩
  · exact isHittingSet_roabpHittingSet_border ℚ 2 2 1 _
      ⟨hdegQ, ⟨[0, 1], isBorderROABPInOrder_poleHighDeg ℚ⟩⟩ hneQ
  · exact isHittingSet_anyOrderHittingSet_border_roabp ℚ 2 2 _ ⟨hdegQ, hanyQ⟩ hneQ

end CslibFrontierTests.Computability.Circuit.Arithmetic.BorderROABP

namespace CslibFrontierTests.SeparatingModule

open MvPolynomial Cslib.Circuits.Arithmetic
open scoped LaurentSeries

/-! ### 1. `GL_2` binary quadratic discriminant separating module (char `0`, char `2`, `ℤ`) -/

example : ¬ ∃ L : MvPolynomial (Fin 2) ℚ⸨X⸩,
    L.IsHomogeneous 1 ∧ Approximates (L ^ 2) (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) :=
  not_exists_approximates_sq_X_mul_X

example : ¬ ∃ L : MvPolynomial (Fin 2) (ZMod 2)⸨X⸩,
    L.IsHomogeneous 1 ∧ Approximates (L ^ 2) (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod 2)) :=
  not_exists_approximates_sq_X_mul_X

example (A : Matrix (Fin 2) (Fin 2) ℤ) :
    testLinearAct A (discTestPoly ℤ) = C (A.det ^ 2) * discTestPoly ℤ :=
  testLinearAct_discTestPoly A

/-! ### 2. Border determinantal obstruction via a degree-2 test polynomial -/

example : (1 : ℕ∞) < borderDeterminantalComplexity (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) := by
  let e11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  refine lt_borderDeterminantalComplexity_of_testPoly (T := X e11) (fun A hA => ?_) ?_
  · rw [evalTestAlg, aeval_X, Matrix.det_fin_one]
    by_contra hne
    have hle := MvPolynomial.le_totalDegree (mem_support_iff.2 hne)
    have hdeg : e11.sum (fun _ k => k) = 2 := by simp [e11, Finsupp.sum_add_index']
    have hA0 := hA 0 0
    omega
  · have hm11 : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = monomial e11 1 := by
      dsimp only [e11]
      rw [X, X, monomial_mul_monomial, one_mul]
    rw [evalTest, eval_X, hm11, coeff_monomial, ite_eq_left rfl]
    norm_num

/-! ### 3. Finite-group test module correspondence and pullback functoriality -/

private noncomputable def permTestAct :
    Equiv.Perm (Fin 2) →* (MvPolynomial (Fin 2 →₀ ℕ) ℚ →ₐ[ℚ] MvPolynomial (Fin 2 →₀ ℕ) ℚ) where
  toFun g := MvPolynomial.rename (Finsupp.mapDomain g)
  map_one' := MvPolynomial.algHom_ext fun e => by simp
  map_mul' g h := MvPolynomial.algHom_ext fun e => by
    simp only [AlgHom.mul_apply, rename_X, Equiv.Perm.coe_mul, Finsupp.mapDomain_comp]

private theorem permTestAct_dual (g : Equiv.Perm (Fin 2)) (T : MvPolynomial (Fin 2 →₀ ℕ) ℚ)
    (f : MvPolynomial (Fin 2) ℚ) :
    evalTest (permTestAct g T) f = evalTest T (MvPolynomial.rename g.symm f) := by
  rw [← evalTestAlg_self, ← evalTestAlg_self, evalTestAlg, evalTestAlg]
  change MvPolynomial.aeval f.coeff (MvPolynomial.rename (Finsupp.mapDomain g) T) = _
  rw [MvPolynomial.aeval_rename]
  have hfn : (⇑f.coeff ∘ Finsupp.mapDomain ⇑g) = ⇑(MvPolynomial.rename ⇑g.symm f).coeff := by
    funext e
    change f.coeff (e.mapDomain g) = (MvPolynomial.rename g.symm f).coeff e
    have h := MvPolynomial.coeff_rename_mapDomain g.symm g.symm.injective f (e.mapDomain g)
    have hcomp : (e.mapDomain g).mapDomain g.symm = e := by
      rw [← Finsupp.mapDomain_comp]
      simp
    rw [hcomp] at h
    exact h.symm
  rw [hfn]

private theorem permTestAct_discTestPoly (g : Equiv.Perm (Fin 2)) :
    permTestAct g (discTestPoly ℚ) = discTestPoly ℚ := by
  have hg : g = 1 ∨ g = Equiv.swap 0 1 := by
    rcases eq_or_ne (g 0) 0 with h0 | h0
    · left
      ext i
      fin_cases i
      · exact congrArg Fin.val h0
      · have h1 : g 1 ≠ 0 := h0 ▸ g.injective.ne (by decide : (1 : Fin 2) ≠ 0)
        change (g 1).val = 1
        omega
    · right
      have hg0 : g 0 = 1 := Fin.ext (by omega)
      have hg1 : g 1 = 0 := by
        have h1 : g 1 ≠ g 0 := g.injective.ne (by decide : (1 : Fin 2) ≠ 0)
        rw [hg0] at h1
        exact Fin.ext (by omega)
      ext i
      fin_cases i <;> simp [hg0, hg1]
  rcases hg with rfl | rfl
  · simp
  · simp only [permTestAct, MonoidHom.coe_mk, OneHom.coe_mk, discTestPoly, map_sub, map_pow,
      map_mul, rename_X, rename_C, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
    ring

example :
    ∃ M : Submodule ℚ (MvPolynomial (Fin 2 →₀ ℕ) ℚ),
      IsTestModule permTestAct M ∧ Module.Finite ℚ M ∧
      vanishingSet (M : Set (MvPolynomial (Fin 2 →₀ ℕ) ℚ)) =
        vanishingSet ({discTestPoly ℚ} : Set (MvPolynomial (Fin 2 →₀ ℕ) ℚ)) := by
  have hinv : ∀ (g : Equiv.Perm (Fin 2)),
      ∀ f ∈ vanishingSet (({discTestPoly ℚ} : Finset _) : Set (MvPolynomial (Fin 2 →₀ ℕ) ℚ)),
        MvPolynomial.rename g.symm f ∈
          vanishingSet (({discTestPoly ℚ} : Finset _) : Set (MvPolynomial (Fin 2 →₀ ℕ) ℚ)) := by
    intro g f hf T hT
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hT
    subst hT
    rw [← permTestAct_dual g, permTestAct_discTestPoly g]
    exact hf _ (by simp)
  simpa using exists_finite_testModule_of_isInvariant_vanishingSet permTestAct permTestAct_dual
    {discTestPoly ℚ} hinv

example :
    IsSeparatingModule (glTestAct ℚ (Fin 2))
      ((Submodule.span ℚ {discTestPoly ℚ}).map (AlgHom.id ℚ _).toLinearMap)
      (borderClosure {Q : MvPolynomial (Fin 2) ℚ⸨X⸩ | ∃ L, L.IsHomogeneous 1 ∧ Q = L ^ 2})
      {X 0 * X 1} := by
  have hsep :
      IsSeparatingModule (glTestAct ℚ (Fin 2)) (Submodule.span ℚ {discTestPoly ℚ})
        (id '' borderClosure {Q : MvPolynomial (Fin 2) ℚ⸨X⸩ | ∃ L, L.IsHomogeneous 1 ∧ Q = L ^ 2})
        (id '' {X 0 * X 1}) := by
    simpa only [Set.image_id] using isSeparatingModule_discTestPoly (K := ℚ)
  exact hsep.pullback (φ := id) (AlgHom.id ℚ _) (fun _ _ => rfl) (fun _ _ => rfl)

/-! ### 4. Catalecticant `2 × 2` minor test-polynomial rank obstruction under `Approximates` -/

example {Q : MvPolynomial (Fin 2) ℚ⸨X⸩}
    (hQ : Approximates Q (X 0 * X 1 : MvPolynomial (Fin 2) ℚ)) :
    let e20 : Fin 2 →₀ ℕ := Finsupp.single 0 2
    let e11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let e02 : Fin 2 →₀ ℕ := Finsupp.single 1 2
    let M : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 →₀ ℕ) ℚ) :=
      ![![X e20, X e11], ![X e11, X e02]]
    ¬ (M.map fun T => evalTestAlg T Q).rank ≤ 1 := by
  intro e20 e11 e02 M hr
  have hf := rank_map_evalTest_le_of_approximates M hQ hr
  have hdet0 := (rank_map_evalTest_le_iff_forall_minor_eq_zero M _ 1).1 hf id id
  have hval : evalTest (matrixMinorTestPoly M id id) (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = -1 := by
    have hm11 : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = monomial e11 1 := by
      dsimp only [e11]
      rw [X, X, monomial_mul_monomial, one_mul]
    have h11_20 : e11 ≠ e20 := fun h => by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simp [e20, e11] at this
    have h11_02 : e11 ≠ e02 := fun h => by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simp [e02, e11] at this
    rw [matrixMinorTestPoly, Matrix.submatrix_id_id, Matrix.det_fin_two]
    simp [M, evalTest, hm11, coeff_monomial, h11_20.symm, h11_02.symm]
  rw [hval] at hdet0
  norm_num at hdet0

end CslibFrontierTests.SeparatingModule
