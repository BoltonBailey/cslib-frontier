/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# Real-Root Bounds for Sparse Polynomials and Sums of Products

This module derives quantitative upper bounds on the number of real roots of univariate real
polynomials from Descartes' rule of signs (`Polynomial.roots_countP_pos_le_signVariations`):

## Main definitions

* `Polynomial.InRealSPS`: representation of a univariate real polynomial as a sum of
  `k` products of `m` real polynomials, each with support cardinality at most `t`.

## Main results

* `Polynomial.signVariations_le_card_support_sub_one`: the number of sign variations
  of a real polynomial is at most `P.support.card - 1`.
* `Polynomial.roots_countP_ne_zero_le`: every real polynomial `P` has at most
  `2 * (P.support.card - 1)` nonzero real roots counted with multiplicity.
* `Polynomial.card_roots_toFinset_le_of_support_card`: every nonzero real polynomial
  `P` has at most `2 * P.support.card - 1` distinct real roots.
* `Polynomial.real_roots_bound_k_eq_one`: a nonzero product of `m` real polynomials
  each with at most `t` monomials has at most `2 * m * (t - 1) + 1` distinct real roots.
* `Polynomial.real_roots_bound_general`: a nonzero sum of `k` products of `m` real
  polynomials each with at most `t` monomials has at most `2 * k * t ^ m - 1`
  distinct real roots.
-/

public section

namespace Polynomial

open Finset

/-- A univariate real polynomial admits a `(k, m, t)` sum-of-products-of-sparse representation
when it equals `∑ i : Fin k, ∏ j : Fin m, g i j` with each factor `g i j` having at most `t`
nonzero monomials. -/
def InRealSPS (k m t : ℕ) (f : Polynomial ℝ) : Prop :=
  ∃ g : Fin k → Fin m → Polynomial ℝ,
    f = ∑ i, ∏ j, g i j ∧ ∀ i j, (g i j).support.card ≤ t

/-- Characterization of `InRealSPS`. -/
theorem inRealSPS_iff {k m t : ℕ} {f : Polynomial ℝ} :
    InRealSPS k m t f ↔
      ∃ g : Fin k → Fin m → Polynomial ℝ,
        f = ∑ i, ∏ j, g i j ∧ ∀ i j, (g i j).support.card ≤ t :=
  Iff.rfl

end Polynomial

namespace Cslib.ForMathlib.Polynomial

open _root_.Polynomial

/-- The support cardinality of a finite sum of polynomials is at most the sum of their support
cardinalities. -/
theorem card_support_sum_le {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) : (∑ i ∈ s, f i).support.card ≤ ∑ i ∈ s, (f i).support.card :=
  Finset.le_sum_of_subadditive (fun p : R[X] => p.support.card) (by simp)
    (fun _ _ => (Finset.card_le_card Polynomial.support_add).trans (Finset.card_union_le _ _)) s f

/-- The support cardinality of a finite product of polynomials is at most the product of their
support cardinalities. -/
theorem card_support_prod_le {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) : (∏ i ∈ s, f i).support.card ≤ ∏ i ∈ s, (f i).support.card :=
  Finset.le_prod_of_submultiplicative (fun p : R[X] => p.support.card)
    (by
      rcases subsingleton_or_nontrivial R with _ | _
      · simp [Subsingleton.elim (1 : R[X]) 0]
      · rw [← Polynomial.C_1, Polynomial.support_C one_ne_zero]
        simp)
    (fun _ _ => Polynomial.card_support_mul_le) s f

end Cslib.ForMathlib.Polynomial

namespace Polynomial

open Cslib.ForMathlib.Polynomial (card_support_sum_le card_support_prod_le)

/-- The number of sign variations of a real polynomial is at most `P.support.card - 1`. -/
theorem signVariations_le_card_support_sub_one (P : Polynomial ℝ) :
    Polynomial.signVariations P ≤ P.support.card - 1 := by
  by_cases hP : P = 0
  · simp [hP]
  · rw [Polynomial.signVariations_eq_eraseLead_add_ite hP]
    have hcard := Polynomial.card_support_eraseLead_add_one hP
    by_cases hE : P.eraseLead = 0
    · simp [hP, hE]
    · have ih := signVariations_le_card_support_sub_one P.eraseLead
      have hpos : 1 ≤ P.eraseLead.support.card :=
        Finset.card_pos.mpr (Polynomial.support_nonempty.mpr hE)
      split_ifs <;> omega
termination_by P.support.card
decreasing_by omega

/-- Composing a real polynomial with `-X` multiplies the `d`-th coefficient by `(-1)^d`. -/
private theorem coeff_comp_neg_X (P : Polynomial ℝ) (d : ℕ) :
    (P.comp (-Polynomial.X)).coeff d = (-1 : ℝ) ^ d * P.coeff d := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => simp [Polynomial.add_comp, ihp, ihq, mul_add]
  | monomial k a =>
    rw [Polynomial.monomial_comp, neg_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
      show (-1 : Polynomial ℝ) ^ k = Polynomial.C ((-1 : ℝ) ^ k) by simp,
      ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    by_cases hkd : d = k <;> simp [hkd, mul_comm]

/-- Composing a real polynomial with `-X` preserves the support cardinality. -/
theorem card_support_comp_neg_X (P : Polynomial ℝ) :
    (P.comp (-Polynomial.X)).support.card = P.support.card :=
  congrArg Finset.card <| Finset.ext fun d => by simp [coeff_comp_neg_X]

private theorem roots_countP_pos_le (P : Polynomial ℝ) :
    P.roots.countP (fun x : ℝ ↦ decide (0 < x)) ≤ P.support.card - 1 :=
  (Polynomial.roots_countP_pos_le_signVariations (P := P)).trans
    (signVariations_le_card_support_sub_one P)

/-- Every real polynomial `P` has at most `2 * (P.support.card - 1)` nonzero real roots counted
with multiplicity. -/
theorem roots_countP_ne_zero_le (P : Polynomial ℝ) :
    P.roots.countP (fun x : ℝ ↦ decide (x ≠ 0)) ≤ 2 * (P.support.card - 1) := by
  have hpos := roots_countP_pos_le P
  have hneg : P.roots.countP (fun x : ℝ ↦ decide (x < 0)) ≤ P.support.card - 1 := by
    have h := roots_countP_pos_le (P.comp (-Polynomial.X))
    rw [card_support_comp_neg_X, Polynomial.roots_comp_neg_X, Multiset.countP_map] at h
    simpa [Function.comp_def, Multiset.countP_eq_card_filter] using h
  have hsplit : P.roots.countP (fun x : ℝ ↦ decide (x ≠ 0)) =
      P.roots.countP (fun x : ℝ ↦ decide (0 < x)) +
      P.roots.countP (fun x : ℝ ↦ decide (x < 0)) := by
    simp only [decide_eq_true_eq]
    induction P.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rcases lt_trichotomy a 0 with h | rfl | h
      · simp [h, h.ne, h.not_gt, ih]
        omega
      · simp [ih]
      · simp [h, h.ne', h.not_gt, ih]
        omega
  omega

/-- Every real polynomial `P` has at most `2 * (P.support.card - 1)` distinct nonzero real
roots. -/
theorem card_nonzero_roots_toFinset_le (P : Polynomial ℝ) :
    (P.roots.toFinset.filter fun x : ℝ ↦ x ≠ 0).card ≤ 2 * (P.support.card - 1) := by
  have hsub : P.roots.toFinset.filter (fun x : ℝ ↦ x ≠ 0) =
      (P.roots.filter (fun x : ℝ ↦ decide (x ≠ 0))).toFinset :=
    Finset.ext fun x => by simp
  rw [hsub]
  exact (Multiset.toFinset_card_le _).trans <|
    (Multiset.countP_eq_card_filter (fun x : ℝ ↦ decide (x ≠ 0)) P.roots).symm.trans_le
      (roots_countP_ne_zero_le P)

private theorem card_roots_toFinset_le_nonzero_add_one (P : Polynomial ℝ) :
    P.roots.toFinset.card ≤ (P.roots.toFinset.filter fun x : ℝ ↦ x ≠ 0).card + 1 := by
  have h := Finset.pred_card_le_card_erase (s := P.roots.toFinset) (a := 0)
  rw [← Finset.filter_ne'] at h
  omega

/-- Every nonzero real polynomial `P` has at most `2 * P.support.card - 1` distinct real roots. -/
theorem card_roots_toFinset_le_of_support_card {P : Polynomial ℝ} (hP : P ≠ 0) :
    P.roots.toFinset.card ≤ 2 * P.support.card - 1 := by
  have := Finset.card_pos.mpr (Polynomial.support_nonempty.mpr hP)
  have := card_roots_toFinset_le_nonzero_add_one P
  have := card_nonzero_roots_toFinset_le P
  omega

/-- Every nonzero product of `m` real polynomials, each with at most `t` monomials, has at most
`2 * m * (t - 1) + 1` distinct real roots. -/
theorem real_roots_bound_k_eq_one {m t : ℕ} {f : Polynomial ℝ} (hf : InRealSPS 1 m t f)
    (hf0 : f ≠ 0) :
    f.roots.toFinset.card ≤ 2 * m * (t - 1) + 1 := by
  obtain ⟨g, hfeq, hsupp⟩ := inRealSPS_iff.mp hf
  have hprod : f = ∏ j : Fin m, g 0 j := by simpa [Fin.sum_univ_one] using hfeq
  have hgnz : ∀ j : Fin m, g 0 j ≠ 0 := fun j h0 ↦
    hf0 (hprod ▸ Finset.prod_eq_zero (Finset.mem_univ j) h0)
  have hsub : f.roots.toFinset.filter (fun x : ℝ ↦ x ≠ 0) ⊆
      Finset.univ.biUnion fun j : Fin m ↦ (g 0 j).roots.toFinset.filter (fun x : ℝ ↦ x ≠ 0) := by
    intro x hx
    obtain ⟨hxR, hx0⟩ := Finset.mem_filter.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0, Polynomial.IsRoot.def, hprod,
      Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hxR
    obtain ⟨j, -, hj⟩ := hxR
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hgnz j)).mpr hj),
        hx0⟩⟩
  have hnz : (f.roots.toFinset.filter fun x : ℝ ↦ x ≠ 0).card ≤ 2 * m * (t - 1) :=
    ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans <|
      (Finset.sum_le_sum fun j _ ↦ (card_nonzero_roots_toFinset_le (g 0 j)).trans
        (Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right (hsupp 0 j) 1))).trans_eq (by
          simp [mul_left_comm, mul_assoc])
  exact (card_roots_toFinset_le_nonzero_add_one f).trans (Nat.add_le_add_right hnz 1)

/-- Every nonzero sum of `k` products of `m` real polynomials, each with at most `t` monomials,
has at most `2 * k * t ^ m - 1` distinct real roots. -/
theorem real_roots_bound_general {k m t : ℕ} {f : Polynomial ℝ} (hf : InRealSPS k m t f)
    (hf0 : f ≠ 0) :
    f.roots.toFinset.card ≤ 2 * k * t ^ m - 1 := by
  obtain ⟨g, hfeq, hsupp⟩ := inRealSPS_iff.mp hf
  have hfSupp : f.support.card ≤ k * t ^ m := by
    rw [hfeq]
    refine (card_support_sum_le Finset.univ _).trans ?_
    exact (Finset.sum_le_sum (g := fun _ => t ^ m) fun i _ ↦
      (card_support_prod_le Finset.univ (g i)).trans <|
        (Finset.prod_le_prod fun j _ ↦ hsupp i j).trans_eq (by simp)).trans_eq (by simp)
  have h1 := card_roots_toFinset_le_of_support_card hf0
  have hmul : 2 * f.support.card ≤ 2 * k * t ^ m := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 2 hfSupp
  omega

end Polynomial
