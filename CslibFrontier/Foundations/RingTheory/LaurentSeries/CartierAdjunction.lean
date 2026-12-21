/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.LaurentSeries.BranchEvaluation
public import CslibFrontier.Foundations.RingTheory.LaurentSeries.Cartier
public import Mathlib.Algebra.MvPolynomial.PDeriv
import CslibFrontier.Foundations.RingTheory.LaurentSeries.BoundaryMatrix
import CslibFrontier.Foundations.RingTheory.LaurentSeries.CartierParameter
import CslibFrontier.Foundations.Data.MvPolynomial.ShiftJacobian
import CslibFrontier.Foundations.Data.MvPolynomial.TranslatedMonomial

/-!
# Cartier adjunction on a parametrized complete intersection

Shift the ordinary coordinates to the branch and extract the coefficient with
exponent `p - 1` in each of them. The Jacobian formula computes that coefficient.
The one-dimensional Cartier identity then handles the distinguished Laurent parameter.
This proves the adjunction identity of [OpenAI2026HamiltonianPermanent, Lemma 18.2]
for the differential `dt / J` on a branch where the Jacobian determinant is nonzero.

## Main results

* `Cslib.CartierRow.BranchEvaluation.cartier_adjunction` identifies local Cartier
  extraction with ambient extraction for every Frobenius power.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 18.2, cartier.tex, lines 91–97][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.CartierRow.BranchEvaluation

open AddMonoidAlgebra Finset MvPolynomial
open Cslib.ForMathlib.LaurentSeries (cartier cartier_pow_mul cartier_parameter_zpow)
open Cslib.ForMathlib.MvPolynomial (coeff_shift_mul_prod_pow_sub_one coeff_prod_X_add_C_pow_char)
open scoped LaurentSeries

section Evaluation

variable {k ι : Type*} [Semiring k] [Fintype ι]

/-- Substitute the branch parameter while leaving the ordinary coordinates as
indeterminates. This polynomial can be differentiated before branch evaluation. -/
@[expose] noncomputable def parameterPolynomial {R : Type*} [CommSemiring R]
    (e : BranchEvaluation k R ι) :
    BranchEvaluation k (MvPolynomial ι R) ι where
  constants := C.comp e.constants
  coordinates := X
  parameter := Units.map C.toMonoidHom e.parameter

/-- Evaluating first at the time coordinate and then at the ordinary coordinates
agrees with the full branch substitution. -/
theorem eval_parameterPolynomial {R : Type*} [CommSemiring R] (e : BranchEvaluation k R ι)
    (F : AddMonoidAlgebra k (Option ι → ℤ)) :
    eval e.coordinates (e.parameterPolynomial.evaluate F) = e.evaluate F := by
  classical
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | single m b =>
    simp [evaluate_single, monomial, parameterPolynomial, ← map_zpow]

variable {R : Type*} [CommRing R]

/-- The Jacobian determinant of the ordinary equations along the branch, with
the distinguished parameter fixed when taking partial derivatives. -/
@[expose] noncomputable def jacobian (φ : BranchEvaluation k R ι)
    (g : ι → AddMonoidAlgebra k (Option ι → ℤ)) [DecidableEq ι] : R :=
  (Matrix.of fun i j => eval φ.coordinates (pderiv j (φ.parameterPolynomial.evaluate (g i)))).det

end Evaluation

variable {k κ ι : Type*} [Field k] [Field κ] [Fintype ι]

variable (e : BranchEvaluation k κ⸨X⸩ ι) (p : ℕ) [Fact p.Prime] [CharP k p] [CharP κ p]
  [PerfectRing k p] [PerfectRing κ p]

private noncomputable def topJet (F : AddMonoidAlgebra k (Option ι → ℤ)) : κ⸨X⸩ :=
  (MvPolynomial.shift e.coordinates (e.parameterPolynomial.evaluate F)).coeff
    (Finsupp.indicator univ (fun (_ : ι) _ => p - 1))

omit [CharP κ p] [PerfectRing k p] [PerfectRing κ p] in
private theorem topJet_single (m : Option ι → ℤ) (b : k) :
    topJet e p (single m b) =
      e.constants b * (e.parameter : κ⸨X⸩) ^ m none *
        (if ∀ i, (m (some i)).toNat % p = p - 1 then
          ∏ i, e.coordinates i ^ ((m (some i)).toNat - (p - 1)) else 0) := by
  classical
  have : CharP κ⸨X⸩ p := charP_of_injective_ringHom e.constants.injective p
  rw [topJet, MvPolynomial.shift, evaluate_single, monomial]
  simp only [parameterPolynomial, RingHom.coe_comp, Function.comp_apply, ← map_zpow,
    Units.coe_map, map_mul, map_prod, map_pow, aeval_X, aeval_C, algebraMap_eq]
  simp only [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, aeval_C, algebraMap_eq,
    Units.val_zpow_eq_zpow_val]
  rw [← mul_assoc, ← map_mul, coeff_C_mul, coeff_prod_X_add_C_pow_char]

omit [Fintype ι] in
private theorem read_single (n : Option ι → ℤ) (b : k) :
    extract p 1 (single (readExponent p n) b) =
      single n ((iterateFrobeniusEquiv k p 1).symm b) := by
  classical
  ext m
  have hinj := readExponent_injective (ι := Option ι) (Fact.out : Nat.Prime p).pos
  by_cases h : n = m <;> simp [coeff_single, hinj.eq_iff, h]

omit [Fintype ι] in
private theorem unread_single (m : Option ι → ℤ) (b : k)
    (h : m ∉ Set.range (readExponent p)) : extract p 1 (single m b) = 0 := by
  classical
  ext n
  have hn : m ≠ readExponent p n := fun he => h ⟨_, he.symm⟩
  simp [coeff_single, hn, eq_comm]

private theorem cartier_topJet_single (m : Option ι → ℤ) (b : k) (hm : ∀ i, 0 ≤ m (some i)) :
    cartier p 1 (topJet e p (single m b) * LaurentSeries.derivative κ e.parameter) =
      e.evaluate (extract p 1 (single m b)) * LaurentSeries.derivative κ e.parameter := by
  classical
  let n (i : ι) := (m (some i)).toNat
  let r (i : ι) := n i / p
  let v (j : Option ι) : ℤ := Option.elim j ((m none + 1) / p - 1) (fun i => (r i : ℤ))
  let b' := (iterateFrobeniusEquiv k p 1).symm b
  let t : κ⸨X⸩ := e.parameter
  let dt := LaurentSeries.derivative κ t
  have hp := (Fact.out : Nat.Prime p).pos
  change cartier p 1 (topJet e p (single m b) * dt) = _ * dt
  rw [topJet_single]
  change cartier p 1 ((e.constants b * t ^ m none *
    (if ∀ i, n i % p = p - 1 then ∏ i, e.coordinates i ^ (n i - (p - 1)) else 0)) * dt) = _
  by_cases h : ∀ i, n i % p = p - 1
  · rw [ite_eq_left h]
    have hn (i : ι) : n i = p * r i + (p - 1) := by
      rw [← h i, Nat.add_comm, Nat.mod_add_div]
    let D := e.constants b' * ∏ i, e.coordinates i ^ r i
    have hD : D ^ p = e.constants b * ∏ i, e.coordinates i ^ (n i - (p - 1)) := by
      have hb : b' ^ p = b := by simp [b']
      simp only [D, mul_pow, ← map_pow, hb, ← prod_pow, ← pow_mul]
      exact congrArg (e.constants b * ·) (prod_congr rfl fun i _ => by
        rw [mul_comm, hn i, Nat.add_sub_cancel])
    rw [show e.constants b * t ^ m none * (∏ i, e.coordinates i ^ (n i - (p - 1))) * dt =
        D ^ p * (t ^ m none * dt) by rw [hD]; ring]
    rw [show D ^ p = D ^ (p ^ 1) by rw [pow_one], cartier_pow_mul,
      show cartier p 1 (t ^ m none * dt) = _ from
        cartier_parameter_zpow p t e.parameter.ne_zero (m none)]
    by_cases htdiv : (p : ℤ) ∣ m none + 1
    · rw [ite_eq_left htdiv]
      have hv : readExponent p v = m := by
        funext j
        cases j with
        | none =>
          change (p : ℤ) * (((m none + 1) / p - 1) + 1) - 1 = m none
          rw [sub_add_cancel, Int.mul_ediv_cancel' htdiv]; omega
        | some i =>
          have hi := congrArg (Nat.cast : ℕ → ℤ) (hn i)
          simp only [n, Int.toNat_of_nonneg (hm i), Nat.cast_add, Nat.cast_mul,
            Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one] at hi
          change (p : ℤ) * ((r i : ℤ) + 1) - 1 = m (some i)
          linarith
      rw [show extract p 1 (single m b) = single v b' by rw [← hv, read_single],
        evaluate_single, monomial]
      simp [D, v, Units.val_zpow_eq_zpow_val, t, dt, mul_comm, mul_left_comm, mul_assoc]
    · rw [ite_eq_right htdiv, mul_zero, unread_single]
      · simp
      · rintro ⟨y, rfl⟩
        exact htdiv ⟨y none + 1, sub_add_cancel ..⟩
  · rw [ite_eq_right h, mul_zero, zero_mul, map_zero, unread_single]
    · simp
    · rintro ⟨y, hy⟩
      apply h
      intro i
      apply Nat.cast_injective (R := ℤ)
      rw [Int.natCast_emod, Int.toNat_of_nonneg (hm i), ← hy, readExponent,
        Int.mul_sub_emod_self_left, Int.neg_emod_eq_sub_emod, Int.emod_eq_of_lt (by omega)
          (by omega), Nat.cast_sub hp, Nat.cast_one]

private theorem cartier_topJet (F : AddMonoidAlgebra k (Option ι → ℤ)) (hF : Ordinary F) :
    cartier p 1 (topJet e p F * LaurentSeries.derivative κ e.parameter) =
      e.evaluate (extract p 1 F) * LaurentSeries.derivative κ e.parameter := by
  classical
  let s := F.coeff.support
  let f (m : Option ι → ℤ) := single m (F.coeff m)
  have hsum : F = ∑ m ∈ s, f m := (sum_coeff_single F).symm
  have he : extract p 1 (∑ m ∈ s, f m) = ∑ m ∈ s, extract p 1 (f m) := by ext n; simp
  rw [hsum, he, topJet]
  simp only [map_sum, MvPolynomial.coeff_sum, sum_mul]
  apply sum_congr rfl
  intro m hm
  exact cartier_topJet_single e p m _ (hF m hm)

variable {R : Type*} [CommRing R]

private theorem ordinary_prod_eval (φ : BranchEvaluation k R ι)
    (g : ι → AddMonoidAlgebra k (Option ι → ℤ))
    (hg : ∀ i, Ordinary (g i)) (s : Finset ι) :
    Ordinary (∏ i ∈ s, g i) ∧ φ.evaluate (∏ i ∈ s, g i) = ∏ i ∈ s, φ.evaluate (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ordinary_one, evaluate_one]
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact ⟨(hg i).mul ih.1, by rw [φ.evaluate_mul _ _ (hg i) ih.1, ih.2]⟩

/-- Cartier adjunction for an ordinary complete intersection on a parametrized
branch with nonvanishing Jacobian. The branch differential is `dt / J`. -/
theorem cartier_adjunction [DecidableEq ι] (u : ℕ)
    (g : ι → AddMonoidAlgebra k (Option ι → ℤ)) (hg : ∀ i, Ordinary (g i))
    (hz : ∀ i, e.evaluate (g i) = 0) (hJ : e.jacobian g ≠ 0)
    (F : AddMonoidAlgebra k (Option ι → ℤ)) (hF : Ordinary F) :
    e.evaluate (extract p u (F * (∏ i, g i) ^ (p ^ u - 1))) *
        (LaurentSeries.derivative κ e.parameter / e.jacobian g) =
      cartier p u
        (e.evaluate F * (LaurentSeries.derivative κ e.parameter / e.jacobian g)) := by
  have : ExpChar κ⸨X⸩ p := expChar_of_injective_ringHom e.constants.injective p
  let φ := e.parameterPolynomial
  obtain ⟨hG, hprod⟩ := ordinary_prod_eval φ g hg univ
  apply e.adjunction_iterate (p := p) (u := u) _ hG _ _ F hF
  intro V hV
  let G := ∏ i, g i
  let J := e.jacobian g
  let dt := LaurentSeries.derivative κ (e.parameter : κ⸨X⸩)
  have hjet : topJet e p (V * G ^ (p - 1)) = e.evaluate V * J ^ (p - 1) := by
    have h := coeff_shift_mul_prod_pow_sub_one p e.coordinates (φ.evaluate V)
      (fun i => φ.evaluate (g i)) (fun i => (eval_parameterPolynomial e _).trans (hz i))
    change (MvPolynomial.shift e.coordinates (φ.evaluate (V * G ^ (p - 1)))).coeff _ = _
    rw [φ.evaluate_mul _ _ hV (hG.pow _), evaluate_pow φ _ hG, hprod, ← prod_pow]
    exact h.trans (by rw [eval_parameterPolynomial]; rfl)
  have he := cartier_topJet e p (V * G ^ (p - 1)) (hV.mul (hG.pow _))
  rw [hjet] at he
  change e.evaluate _ * (dt / J) = cartier p 1 (e.evaluate V * (dt / J))
  have hJ' : J ≠ 0 := hJ
  have hpow : J ^ (p - 1) * J = J ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : Nat.Prime p).pos]
  have hr : e.evaluate V * J ^ (p - 1) * dt = J ^ p * (e.evaluate V * (dt / J)) := by
    rw [← hpow]; field_simp
  change cartier p 1 (e.evaluate V * J ^ (p - 1) * dt) =
    e.evaluate (extract p 1 (V * G ^ (p - 1))) * dt at he
  rw [hr, show cartier p 1 (J ^ p * (e.evaluate V * (dt / J))) =
    J * cartier p 1 (e.evaluate V * (dt / J)) by
      simpa only [pow_one] using
        cartier_pow_mul p 1 J (e.evaluate V * (dt / J))] at he
  rw [mul_div_assoc', div_eq_iff hJ']
  exact he.symm.trans (mul_comm ..)

end Cslib.CartierRow.BranchEvaluation
