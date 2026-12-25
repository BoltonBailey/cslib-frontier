/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.RingTheory.AlgebraicIndependent.PositiveCharJacobianAndBMS
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tests for `PositiveCharJacobianAndBMS`

Concrete, binder-free positive- and zero-characteristic witnesses across `ZMod 2`, `ZMod 5`, and
`ℚ` exercising the universal separable Jacobi soundness theorem, the Perron–BMS large-characteristic
Jacobian criterion, coordinate-freezing and BMS Vandermonde faithful variable reductions, and the
multivariate Mason–Stothers radical-degree bound.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.RingTheory.AlgebraicIndependent.PositiveCharJacobianAndBMS

open MvPolynomial
open Cslib.ForMathlib.MvPolynomial (algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP
  algebraicIndependent_of_exists_jacobian_minor_ne_zero bmsVandermondeHom
  exists_bmsVandermondeHom_aeval_eq_zero_iff exists_coordFreezeHom_aeval_eq_zero_iff jacobianMatrix
  max_totalDegree_lt_sum_prime_totalDegree_of_three_term)

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### 1. Concrete, binder-free non-vacuity witnesses across all headlines -/

-- Universal Jacobi soundness over `ZMod 2`.
example :
    AlgebraicIndependent (ZMod 2) ![(X 0 + X 1 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)), X 1] := by
  refine algebraicIndependent_of_exists_jacobian_minor_ne_zero ⟨Function.Embedding.refl _, ?_⟩
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, id_eq, Function.Embedding.refl_apply, jacobianMatrix,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  intro h0
  have hev := congrArg (eval (0 : Fin 2 → ZMod 2)) h0
  simp [pderiv_X] at hev

-- Concrete Perron–BMS criterion over `ZMod 5` on two quadratics (`2 * 2 = 4 < 5`).
example :
    let f : Fin 2 → MvPolynomial (Fin 2) (ZMod 5) := ![X 0 ^ 2 + X 1, X 1 ^ 2 + X 0]
    AlgebraicIndependent (ZMod 5) f ↔
      ∃ ι : Fin 2 ↪ Fin 2, ((jacobianMatrix f).submatrix id ι).det ≠ 0 := by
  intro f
  refine algebraicIndependent_iff_exists_jacobian_minor_ne_zero_of_charP 5 f (Or.inr ?_)
  have hdeg0 : (f 0).totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_X_le (1 : Fin 2)).trans (by omega)))
    exact (totalDegree_pow _ 2).trans
      ((Nat.mul_le_mul_left 2 (totalDegree_X_le (0 : Fin 2))).trans (by omega))
  have hdeg1 : (f 1).totalDegree ≤ 2 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_X_le (0 : Fin 2)).trans (by omega)))
    exact (totalDegree_pow _ 2).trans
      ((Nat.mul_le_mul_left 2 (totalDegree_X_le (1 : Fin 2))).trans (by omega))
  rw [Fin.prod_univ_two]
  exact (Nat.mul_le_mul (max_le (by decide) hdeg0) (max_le (by decide) hdeg1)).trans_lt (by decide)

-- Concrete shifted BMS Vandermonde evaluation check (`v j ^ (l + 1)`).
example :
    bmsVandermondeHom (F := ℚ) (n := 2) (r := 1) ![0, 0] ![2, 3] (X 0 - X 1) = -X 0 := by
  simp only [bmsVandermondeHom, map_sub, aeval_X, Fin.sum_univ_one, Fin.val_zero, zero_add,
    pow_one, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero]
  rw [show C (2 : ℚ) * X (0 : Fin 1) = (2 : MvPolynomial (Fin 1) ℚ) * X 0 from by
        rw [map_ofNat],
      show C (3 : ℚ) * X (0 : Fin 1) = (3 : MvPolynomial (Fin 1) ℚ) * X 0 from by
        rw [map_ofNat]]
  ring

-- Shared `3 → 2` faithful reduction family over `ZMod 5`:
-- `f = ![X 0, X 1 + X 2, X 0 * (X 1 + X 2)]` has maximal independent basis `B = {0, 1}` and
-- nontrivial relation `X 2 - X 0 * X 1`.
private noncomputable def sampleReductionFamily : Fin 3 → MvPolynomial (Fin 3) (ZMod 5) :=
  ![X 0, X 1 + X 2, X 0 * (X 1 + X 2)]

private def sampleBasis : Finset (Fin 3) := {0, 1}

private theorem sampleBasis_indep :
    AlgebraicIndependent (ZMod 5) (fun b : sampleBasis => sampleReductionFamily b.val) := by
  let e : Fin 2 ≃ sampleBasis :=
    { toFun := ![⟨0, by decide⟩, ⟨1, by decide⟩]
      invFun := fun b => if b.val = 0 then 0 else 1
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨x, hx⟩ => by
        fin_cases x
        · rfl
        · rfl
        · simp [sampleBasis] at hx }
  have hind : AlgebraicIndependent (ZMod 5)
      (fun i : Fin 2 => sampleReductionFamily (e i).val) := by
    refine algebraicIndependent_of_exists_jacobian_minor_ne_zero
      ⟨Fin.castLEEmb (by decide), ?_⟩
    rw [Matrix.det_fin_two]
    intro h0
    have hev := congrArg (eval (0 : Fin 3 → ZMod 5)) h0
    simp only [Matrix.submatrix_apply, id_eq, Fin.castLEEmb_apply, jacobianMatrix,
      Matrix.of_apply, e, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      sampleReductionFamily, map_add, map_sub, map_mul, map_zero, pderiv_X] at hev
    simp at hev
  have hcomp : (fun b : sampleBasis => sampleReductionFamily b.val) =
      (fun i : Fin 2 => sampleReductionFamily (e i).val) ∘ e.symm := by
    funext b; simp
  rw [hcomp]
  exact hind.comp e.symm e.symm.injective

private theorem sampleBasis_max :
    ∀ S : Finset (Fin 3),
      AlgebraicIndependent (ZMod 5) (fun b : S => sampleReductionFamily b.val) →
      S.card ≤ sampleBasis.card := by
  intro S hS
  have hcard_le : S.card ≤ 3 := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 3)
  have hne3 : S.card ≠ 3 := by
    intro h3
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (h3.trans (Fintype.card_fin 3).symm)
    have hfull : AlgebraicIndependent (ZMod 5) sampleReductionFamily := by
      have hcomp : sampleReductionFamily =
          (fun b : S => sampleReductionFamily b.val) ∘
            (fun i : Fin 3 => ⟨i, hSuniv ▸ Finset.mem_univ i⟩) := rfl
      rw [hcomp]
      exact hS.comp _ fun i j hij => congrArg Subtype.val hij
    let P : MvPolynomial (Fin 3) (ZMod 5) := X 2 - X 0 * X 1
    have hP0 : aeval sampleReductionFamily P = 0 := by
      simp [P, sampleReductionFamily]
    have hPeq := algebraicIndependent_iff.mp hfull P hP0
    have hev := congrArg (eval (![0, 0, 1] : Fin 3 → ZMod 5)) hPeq
    simp [P] at hev
  have hBcard : sampleBasis.card = 2 := by decide
  omega

private theorem sampleBasis_deg_bounds :
    (∏ i ∈ sampleBasis, max 1 (sampleReductionFamily i).totalDegree) < 5 ∧
    (∑ i ∈ sampleBasis, ((sampleReductionFamily i).totalDegree - 1)) <
      ({0, 1} : Finset (ZMod 5)).card := by
  have hd0 : (sampleReductionFamily 0).totalDegree ≤ 1 := totalDegree_X_le 0
  have hd1 : (sampleReductionFamily 1).totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (totalDegree_X_le 1) (totalDegree_X_le 2))
  have h01 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  constructor
  · change (∏ i ∈ insert (0 : Fin 3) {1}, max 1 (sampleReductionFamily i).totalDegree) < 5
    rw [Finset.prod_insert h01, Finset.prod_singleton]
    have hm0 : max 1 (sampleReductionFamily 0).totalDegree ≤ 1 := max_le le_rfl hd0
    have hm1 : max 1 (sampleReductionFamily 1).totalDegree ≤ 1 := max_le le_rfl hd1
    exact (Nat.mul_le_mul hm0 hm1).trans_lt (by decide)
  · change (∑ i ∈ insert (0 : Fin 3) {1}, ((sampleReductionFamily i).totalDegree - 1)) <
      ({0, 1} : Finset (ZMod 5)).card
    rw [Finset.sum_insert h01, Finset.sum_singleton]
    have hcard : ({0, 1} : Finset (ZMod 5)).card = 2 := by decide
    omega

-- Concrete, binder-free witness for `exists_coordFreezeHom_aeval_eq_zero_iff` (`3 → 2` over
-- `ZMod 5`, exporting the embedding, grid point `c ∈ {0, 1} ^ 3`, freezing equations, and
-- preservation of both a zero relation `X 2 - X 0 * X 1` and a nonzero polynomial `X 0 - X 1`).
example :
    ∃ (ι : Fin sampleBasis.card ↪ Fin 3) (c : Fin 3 → ZMod 5)
      (Φ : MvPolynomial (Fin 3) (ZMod 5) →ₐ[ZMod 5] MvPolynomial (Fin sampleBasis.card) (ZMod 5)),
      (∀ j, c j ∈ ({0, 1} : Finset (ZMod 5))) ∧
      (∀ l : Fin sampleBasis.card, Φ (X (ι l)) = X l) ∧
      (∀ j : Fin 3, (∀ l : Fin sampleBasis.card, ι l ≠ j) → Φ (X j) = C (c j)) ∧
      aeval (fun i => Φ (sampleReductionFamily i))
        (X 2 - X 0 * X 1 : MvPolynomial (Fin 3) (ZMod 5)) = 0 ∧
      aeval (fun i => Φ (sampleReductionFamily i))
        (X 0 - X 1 : MvPolynomial (Fin 3) (ZMod 5)) ≠ 0 := by
  obtain ⟨ι, c, Φ, hc, hι, hfr, _, _, hiff⟩ :=
    exists_coordFreezeHom_aeval_eq_zero_iff 5 sampleReductionFamily sampleBasis_indep
      sampleBasis_max (Or.inr sampleBasis_deg_bounds.1) sampleBasis_deg_bounds.2
  refine ⟨ι, c, Φ, hc, hι, hfr, ?_, ?_⟩
  · exact (hiff _).mpr (by simp [sampleReductionFamily])
  · intro h0
    have hrel := (hiff _).mp h0
    have hev := congrArg (eval (![1, 0, 0] : Fin 3 → ZMod 5)) hrel
    simp [sampleReductionFamily] at hev

-- Concrete, binder-free witness for `exists_bmsVandermondeHom_aeval_eq_zero_iff` (`3 → 2` over
-- `ZMod 5` with grids `Sc = {0, 1}`, `Sv = {0, 1, 2, 3}` satisfying `2 * 3 / 2 = 3 < 4`).
example :
    ∃ c v : Fin 3 → ZMod 5,
      (∀ j, c j ∈ ({0, 1} : Finset (ZMod 5))) ∧
      (∀ j, v j ∈ ({0, 1, 2, 3} : Finset (ZMod 5))) ∧
      aeval (fun i => bmsVandermondeHom (r := sampleBasis.card) c v (sampleReductionFamily i))
        (X 2 - X 0 * X 1 : MvPolynomial (Fin 3) (ZMod 5)) = 0 ∧
      aeval (fun i => bmsVandermondeHom (r := sampleBasis.card) c v (sampleReductionFamily i))
        (X 0 - X 1 : MvPolynomial (Fin 3) (ZMod 5)) ≠ 0 := by
  have hSv : sampleBasis.card * (sampleBasis.card + 1) / 2 <
      ({0, 1, 2, 3} : Finset (ZMod 5)).card := by decide
  obtain ⟨c, v, hc, hv, _, hiff⟩ :=
    exists_bmsVandermondeHom_aeval_eq_zero_iff 5 sampleReductionFamily sampleBasis_indep
      sampleBasis_max (Or.inr sampleBasis_deg_bounds.1) sampleBasis_deg_bounds.2 hSv
  refine ⟨c, v, hc, hv, ?_, ?_⟩
  · exact (hiff _).mpr (by simp [sampleReductionFamily])
  · intro h0
    have hrel := (hiff _).mp h0
    have hev := congrArg (eval (![1, 0, 0] : Fin 3 → ZMod 5)) hrel
    simp [sampleReductionFamily] at hev

-- Concrete, binder-free multivariate witness for
-- `max_totalDegree_lt_sum_prime_totalDegree_of_three_term` over `ZMod 5`:
-- `X 0 ^ 2 + (-X 1 ^ 2) + (X 1 - X 0) * (X 1 + X 0) = 0`, yielding `2 + 1 ≤ 4`.
private theorem prime_of_totalDegree_eq_one_zmod5 {L : MvPolynomial (Fin 2) (ZMod 5)}
    (hL : L.totalDegree = 1) : Prime L := by
  have hL_ne : L ≠ 0 := fun h0 => by rw [h0, totalDegree_zero] at hL; exact zero_ne_one hL
  have hisUnit_iff : ∀ {p : MvPolynomial (Fin 2) (ZMod 5)},
      p ≠ 0 → (IsUnit p ↔ p.totalDegree = 0) := fun {p} hp => by
    rw [isUnit_iff_totalDegree_of_isReduced]
    exact ⟨And.right, fun hdeg =>
      ⟨isUnit_iff_ne_zero.mpr fun h0 =>
        hp (by rw [totalDegree_eq_zero_iff_eq_C.mp hdeg, h0, map_zero]), hdeg⟩⟩
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨fun hu => by rw [hisUnit_iff hL_ne] at hu; omega, fun a b hab => ?_⟩
  have ha : a ≠ 0 := fun hz => hL_ne (by rw [hab, hz, zero_mul])
  have hb : b ≠ 0 := fun hz => hL_ne (by rw [hab, hz, mul_zero])
  have hsum := totalDegree_mul_of_isDomain ha hb
  rw [← hab, hL] at hsum
  by_cases ha0 : a.totalDegree = 0
  · exact Or.inl ((hisUnit_iff ha).mpr ha0)
  · exact Or.inr ((hisUnit_iff hb).mpr (by omega))

private theorem totalDegree_eq_one_of_le_one_of_eval_ne {p : MvPolynomial (Fin 2) (ZMod 5)}
    (hle : p.totalDegree ≤ 1) (hne : eval ![0, 1] p ≠ eval ![0, 0] p) :
    p.totalDegree = 1 := by
  have hne0 : p.totalDegree ≠ 0 := fun h0 => by
    have hC := totalDegree_eq_zero_iff_eq_C.mp h0
    have h1 := congrArg (eval (![0, 1] : Fin 2 → ZMod 5)) hC
    have h2 := congrArg (eval (![0, 0] : Fin 2 → ZMod 5)) hC
    simp only [eval_C] at h1 h2
    exact hne (h1.trans h2.symm)
  omega

example :
    let T₁ : MvPolynomial (Fin 2) (ZMod 5) := X 0 ^ 2
    let T₂ : MvPolynomial (Fin 2) (ZMod 5) := -(X 1 ^ 2)
    let T₃ : MvPolynomial (Fin 2) (ZMod 5) := (X 1 - X 0) * (X 1 + X 0)
    let S : Finset (MvPolynomial (Fin 2) (ZMod 5)) := {X 0, X 1, X 1 - X 0, X 1 + X 0}
    max T₁.totalDegree (max T₂.totalDegree T₃.totalDegree) + 1 ≤ ∑ Q ∈ S, Q.totalDegree := by
  classical
  intro T₁ T₂ T₃ S
  have hdX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 5)).totalDegree = 1 := totalDegree_X 0
  have hdX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 5)).totalDegree = 1 := totalDegree_X 1
  have hdSub : (X (1 : Fin 2) - X 0 : MvPolynomial (Fin 2) (ZMod 5)).totalDegree = 1 :=
    totalDegree_eq_one_of_le_one_of_eval_ne
      ((totalDegree_sub _ _).trans (max_le (totalDegree_X_le 1) (totalDegree_X_le 0))) (by simp)
  have hdAdd : (X (1 : Fin 2) + X 0 : MvPolynomial (Fin 2) (ZMod 5)).totalDegree = 1 :=
    totalDegree_eq_one_of_le_one_of_eval_ne
      ((totalDegree_add _ _).trans (max_le (totalDegree_X_le 1) (totalDegree_X_le 0))) (by simp)
  have hpX0 : Prime (X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 5)) :=
    prime_of_totalDegree_eq_one_zmod5 hdX0
  have hpX1 : Prime (X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 5)) :=
    prime_of_totalDegree_eq_one_zmod5 hdX1
  have hpSub : Prime (X (1 : Fin 2) - X 0 : MvPolynomial (Fin 2) (ZMod 5)) :=
    prime_of_totalDegree_eq_one_zmod5 hdSub
  have hpAdd : Prime (X (1 : Fin 2) + X 0 : MvPolynomial (Fin 2) (ZMod 5)) :=
    prime_of_totalDegree_eq_one_zmod5 hdAdd
  have hT1_deg : T₁.totalDegree = 2 := by
    dsimp only [T₁]
    rw [sq, totalDegree_mul_of_isDomain hpX0.ne_zero hpX0.ne_zero, hdX0]
  have hT2_deg : T₂.totalDegree = 2 := by
    dsimp only [T₂]
    rw [totalDegree_neg, sq, totalDegree_mul_of_isDomain hpX1.ne_zero hpX1.ne_zero, hdX1]
  have hT3_deg : T₃.totalDegree = 2 := by
    dsimp only [T₃]
    rw [totalDegree_mul_of_isDomain hpSub.ne_zero hpAdd.ne_zero, hdSub, hdAdd]
  have hcop01 : IsRelPrime (X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 5)) (X 1) := by
    intro d hd0 hd1
    obtain ⟨k, hk⟩ := hd0
    rcases hpX0.irreducible.isUnit_or_isUnit hk with hu | ⟨u, rfl⟩
    · exact hu
    · have hx0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) (ZMod 5)) ∣ d :=
        ⟨↑u⁻¹, by rw [hk, mul_assoc, Units.mul_inv, mul_one]⟩
      obtain ⟨q, hq⟩ := hx0.trans hd1
      have hev := congrArg (eval (![0, 1] : Fin 2 → ZMod 5)) hq
      simp at hev
  refine max_totalDegree_lt_sum_prime_totalDegree_of_three_term 5
    (pow_ne_zero 2 hpX0.ne_zero) (neg_ne_zero.mpr (pow_ne_zero 2 hpX1.ne_zero))
    (mul_ne_zero hpSub.ne_zero hpAdd.ne_zero) (by ring)
    (hcop01.pow_left.pow_right.neg_right) (by rw [hT1_deg, hT2_deg, hT3_deg]; decide)
    (Or.inr (by rw [hT1_deg, hT2_deg, hT3_deg]; decide)) fun P hP hdvd => ?_
  have hdvd' : P ∣ T₁ * (X 1 ^ 2) * T₃ :=
    dvd_neg.mp (by
      rwa [show -(T₁ * (X 1 ^ 2) * T₃) = T₁ * T₂ * T₃ by dsimp only [T₁, T₂, T₃]; ring])
  rcases hP.dvd_or_dvd hdvd' with h12 | h3
  · rcases hP.dvd_or_dvd h12 with h1 | h2
    · exact ⟨X 0, by simp [S], hP.associated_of_dvd hpX0 (hP.dvd_of_dvd_pow h1)⟩
    · exact ⟨X 1, by simp [S], hP.associated_of_dvd hpX1 (hP.dvd_of_dvd_pow h2)⟩
  · rcases hP.dvd_or_dvd h3 with hs | ha
    · exact ⟨X 1 - X 0, by simp [S], hP.associated_of_dvd hpSub hs⟩
    · exact ⟨X 1 + X 0, by simp [S], hP.associated_of_dvd hpAdd ha⟩

/-! ### 2. Characteristic-2 boundary for `exists_coordFreezeHom_aeval_eq_zero_iff` -/

/-- Characteristic-2 boundary (`f = ![X 0 ^ 2 + X 1 ^ 2]` over `ZMod 2`, `B = {0}`):
`f` is algebraically independent over `ZMod 2` and `Φ(X 0) = X 0`, `Φ(X 1) = 0` is faithful
(sending `f 0` to `X 0 ^ 2`), yet `jacobianMatrix f = 0` and the large-characteristic hypothesis
`hp : 2 = 0 ∨ (∏ i ∈ {0}, max 1 (f i).totalDegree) < 2` fails. -/
example :
    let f : Fin 1 → MvPolynomial (Fin 2) (ZMod 2) := ![X 0 ^ 2 + X 1 ^ 2]
    let Φ : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] MvPolynomial (Fin 1) (ZMod 2) :=
      aeval ![X 0, 0]
    AlgebraicIndependent (ZMod 2) f ∧
      jacobianMatrix f = 0 ∧
      ¬ (2 = 0 ∨ (∏ i ∈ ({0} : Finset (Fin 1)), max 1 (f i).totalDegree) < 2) ∧
      ∀ P : MvPolynomial (Fin 1) (ZMod 2), aeval (fun i => Φ (f i)) P = 0 ↔ aeval f P = 0 := by
  intro f Φ
  have hΦf : Φ (f 0) = X 0 ^ 2 := by
    simp [Φ, f]
  have hΦ_ind : AlgebraicIndependent (ZMod 2) (fun i : Fin 1 => Φ (f i)) := by
    rw [algebraicIndependent_iff]
    intro P hP
    ext d
    have hcoeff := congrArg (fun Q : MvPolynomial (Fin 1) (ZMod 2) => Q.coeff (2 • d)) hP
    rw [AddMonoidAlgebra.coeff_zero, aeval_def, eval₂_eq', coeff_sum] at hcoeff
    have hterm (m : Fin 1 →₀ ℕ) :
        (algebraMap (ZMod 2) (MvPolynomial (Fin 1) (ZMod 2)) (P.coeff m) *
          ∏ i : Fin 1, Φ (f i) ^ m i).coeff (2 • d) =
          if m = d then P.coeff m else 0 := by
      rw [algebraMap_eq, Fin.prod_univ_one, hΦf, ← pow_mul, X_pow_eq_monomial, C_mul_monomial,
        mul_one,
        show Finsupp.single (0 : Fin 1) (2 * m 0) = 2 • m by ext; simp,
        coeff_monomial]
      have hinj : (2 • d = 2 • m) ↔ m = d := by
        constructor
        · intro h
          ext
          have hj := congrArg (fun g : Fin 1 →₀ ℕ => g default) h
          simp only [smul_apply, smul_eq_mul] at hj
          omega
        · rintro rfl
          rfl
      simp only [hinj]
    simp_rw [hterm] at hcoeff
    by_cases hd : d ∈ P.support
    · rw [Finset.sum_ite_eq' P.support d, ite_eq_left_iff.mpr fun h => absurd hd h] at hcoeff
      simpa using hcoeff
    · exact notMem_support_iff.mp hd
  have hf_ind : AlgebraicIndependent (ZMod 2) f := hΦ_ind.of_comp Φ
  have htwo : (2 : MvPolynomial (Fin 2) (ZMod 2)) = 0 := by
    rw [show (2 : MvPolynomial (Fin 2) (ZMod 2)) = C (2 : ZMod 2) from (map_ofNat C 2).symm]
    simp [show (2 : ZMod 2) = 0 by decide]
  have hJ0 : jacobianMatrix f = 0 := by
    ext i j
    fin_cases i
    fin_cases j <;>
      simp [jacobianMatrix, f, map_add, pderiv_X, htwo]
  have hdeg2 : (f 0).totalDegree = 2 := by
    have hle : (f 0).totalDegree ≤ 2 := by
      refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (totalDegree_pow _ 2).trans
          ((Nat.mul_le_mul_left 2 (totalDegree_X_le (0 : Fin 2))).trans le_rfl)
      · exact (totalDegree_pow _ 2).trans
          ((Nat.mul_le_mul_left 2 (totalDegree_X_le (1 : Fin 2))).trans le_rfl)
    have hge : 2 ≤ (f 0).totalDegree := by
      have hmem : Finsupp.single (0 : Fin 2) 2 ∈ (f 0).support := by
        rw [mem_support_iff]
        have h1 : (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) (ZMod 2)).coeff
            (Finsupp.single (0 : Fin 2) 2) = 1 := by
          simp [X_pow_eq_monomial]
        have h2 : (X (1 : Fin 2) ^ 2 : MvPolynomial (Fin 2) (ZMod 2)).coeff
            (Finsupp.single (0 : Fin 2) 2) = 0 := by
          rw [X_pow_eq_monomial, coeff_monomial]
          refine ite_eq_right_iff.mpr fun h => ?_
          have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h
          simp at h0
        simp [f, h1, h2]
      have hsum : (Finsupp.single (0 : Fin 2) 2).sum (fun _ e => e) ≤ (f 0).totalDegree :=
        le_totalDegree hmem
      simpa using hsum
    omega
  refine ⟨hf_ind, hJ0, ?_, fun P => ?_⟩
  · simp [hdeg2]
  · constructor
    · intro h0
      rw [algebraicIndependent_iff.mp hΦ_ind P h0, map_zero]
    · intro h0
      rw [algebraicIndependent_iff.mp hf_ind P h0, map_zero]

end CslibFrontierTests.Foundations.RingTheory.AlgebraicIndependent.PositiveCharJacobianAndBMS
