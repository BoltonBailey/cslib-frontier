/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.AlgebraicGeometry.HilbertSamuel.HilbertSerre
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.RingTheory.Regular.RegularSequence

import CslibFrontier.Foundations.Algebra.Polynomial.HilbertPoly
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.QuotSMulTop
import Mathlib.Tactic.Ring

/-!
# Reduced Pole Order, Graded Hilbert Polynomial, Multiplicity, and Regular-Element Degree Scaling

Unregistered foundational algebraic step infrastructure (`assert_not_exists Real`,
`assert_not_exists Complex`) for canonical reduced `(1 - X)^d` factorizations of Poincaré series,
graded Hilbert polynomials and multiplicities, exact-sequence additivity, and algebraic
regular-element / regular-sequence multiplicity scaling (after `[AtiyahMacdonald1969]`,
`[Matsumura1986]`, `[Eisenbud1995]`, and `[Hartshorne1977]`; bibliographic metadata only—primary
books were not inspected locally, so no chapter, theorem, or page locators are attributed here and
no `CslibFrontierResults/` entries are claimed).

## Main definitions

* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertPoleOrder`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertNumerator`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertMultiplicity`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.gradedHilbertPoly`: canonical pole order
  `d(M)` at `t = 1`, reduced numerator `g ∈ ℤ[X]`, graded multiplicity `e(M)`, and the `ℚ[X]`
  Hilbert polynomial for standard-graded modules.

## Main results

* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.existsUnique_reduced_oneSub_factor`:
  existence and uniqueness of the reduced denominator order and numerator `(1 - X)^d * P = g`.
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.gradedHilbertPoly_natDegree_and_leadingCoeff`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertPoly_graded_existsUnique`: unregistered
  foundational uniqueness, degree `d - 1`, and leading-coefficient `e(M) / (d - 1)!` steps for
  `H_M = gradedHilbertPoly (poincareSeries R ℳ) ∈ ℚ[X]` when `1 ≤ d` (with `Module.length R`
  generalizing `dim_k`).
* `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.poincareSeries_eq_add_of_gradedExact`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.gradedHilbertPoly_add_of_exact`,
  `Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel.hilbertMultiplicity_add_of_exact`:
  additivity of Poincaré series, Hilbert polynomials, pole order, and multiplicity on homogeneous
  short exact sequences.
* `HilbertSamuel.hilbertPoleOrder_and_multiplicity_quot_smul_of_isSMulRegular`,
  `HilbertSamuel.hilbertPoleOrder_and_multiplicity_quot_of_isRegular`,
  `HilbertSamuel.poincareSeries_mvPolynomial`: algebraic
  regular-element multiplicity scaling steps `e(M / fM) = δ · e(M)` and regular-sequence degree
  product `∏ δ_j` (after `[Hartshorne1977]` and `[AtiyahMacdonald1969]`, not the geometric
  intersection-multiplicity Bézout theorem).
* `HilbertSamuel.length_eq_hilbertMultiplicity_of_poleOrder_zero`,
  `HilbertSamuel.hilbertPoleOrder_and_multiplicity_mvPolynomial_quot_of_isRegular`,
  `HilbertSamuel.length_and_finrank_mvPolynomial_quot_of_isRegular`:
  total length at pole order `0` and algebraic regular-sequence quotient length/dimension `∏ δ_j`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra* [AtiyahMacdonald1969]
  (bibliographic metadata only).
* H. Matsumura, *Commutative Ring Theory* [Matsumura1986] (bibliographic metadata only).
* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry* [Eisenbud1995]
  (bibliographic metadata only).
* R. Hartshorne, *Algebraic Geometry* [Hartshorne1977] (bibliographic metadata only).
-/

assert_not_exists Real
assert_not_exists Complex

public section

noncomputable section

namespace Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel

open scoped BigOperators DirectSum Pointwise

/-! ### 1. Canonical pole order, graded Hilbert polynomial, and multiplicity -/

section ReducedPoleOrderAndHilbertPoly

private lemma one_sub_X_dvd_of_eval_one_eq_zero {R : Type*} [CommRing R] {f : Polynomial R}
    (hf : f.eval 1 = 0) : (1 - Polynomial.X : Polynomial R) ∣ f := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hf
  refine ⟨-q, ?_⟩
  rw [hq]
  simp only [map_one]
  ring

private lemma isUnit_one_sub_X_pow (R : Type*) [Ring R] {δ : ℕ} (hδ : 0 < δ) :
    IsUnit (1 - PowerSeries.X ^ δ : PowerSeries R) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hδ.ne'])

private lemma exists_reduced_oneSub_aux {P : PowerSeries ℤ} :
    ∀ (s : ℕ) (f : Polynomial ℤ),
      (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ) →
      ∃ d : ℕ, ∃ g : Polynomial ℤ,
        d ≤ s ∧ (1 - PowerSeries.X) ^ d * P = (g : PowerSeries ℤ) ∧ (d = 0 ∨ g.eval 1 ≠ 0) := by
  intro s
  induction s with
  | zero =>
    intro f hf
    exact ⟨0, f, le_rfl, hf, Or.inl rfl⟩
  | succ s ih =>
    intro f hf
    by_cases h1 : f.eval 1 = 0
    · obtain ⟨f', hf'⟩ := one_sub_X_dvd_of_eval_one_eq_zero h1
      have hcast : (1 - PowerSeries.X) * ((1 - PowerSeries.X) ^ s * P) =
          (1 - PowerSeries.X) * (f' : PowerSeries ℤ) := by
        rw [← mul_assoc, ← pow_succ', hf, hf']
        simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
      have hred : (1 - PowerSeries.X) ^ s * P = (f' : PowerSeries ℤ) :=
        (pow_one (PowerSeries.X : PowerSeries ℤ) ▸
          isUnit_one_sub_X_pow ℤ Nat.zero_lt_one).mul_left_cancel hcast
      obtain ⟨d, g, hds, hdg, hcond⟩ := ih f' hred
      exact ⟨d, g, Nat.le_succ_of_le hds, hdg, hcond⟩
    · exact ⟨s + 1, f, le_rfl, hf, Or.inr h1⟩

/-- Existence and uniqueness of the reduced denominator order `d` and numerator `g ∈ ℤ[X]`
satisfying `(1 - X)^d * P = g` with `d = 0 ∨ g(1) ≠ 0`. -/
theorem existsUnique_reduced_oneSub_factor {P : PowerSeries ℤ}
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ)) :
    ∃! dg : ℕ × Polynomial ℤ,
      (1 - PowerSeries.X) ^ dg.1 * P = (dg.2 : PowerSeries ℤ) ∧ (dg.1 = 0 ∨ dg.2.eval 1 ≠ 0) := by
  obtain ⟨s, f, hf⟩ := hrat
  obtain ⟨d, g, _, hdg, hcond⟩ := exists_reduced_oneSub_aux s f hf
  refine ⟨(d, g), ⟨hdg, hcond⟩, ?_⟩
  rintro ⟨d', g'⟩ ⟨hdg', hcond'⟩
  have hlt_absurd : ∀ {a b : ℕ} {pa pb : Polynomial ℤ},
      a < b → (1 - PowerSeries.X) ^ a * P = (pa : PowerSeries ℤ) →
      (1 - PowerSeries.X) ^ b * P = (pb : PowerSeries ℤ) → (b = 0 ∨ pb.eval 1 ≠ 0) → False := by
    intro a b pa pb hab ha hb hcb
    have hpos : b ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le a) hab)
    have hne1 : pb.eval 1 ≠ 0 := hcb.resolve_left hpos
    have hpow : pb = (1 - Polynomial.X) ^ (b - a) * pa := by
      apply Polynomial.coe_injective
      rw [← hb, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_X, ← ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hab.le]
    have hsub : 0 < b - a := Nat.sub_pos_of_lt hab
    rw [hpow, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, sub_self, zero_pow hsub.ne', zero_mul] at hne1
    exact hne1 rfl
  rcases lt_trichotomy d' d with hlt | rfl | hgt
  · exact absurd hlt (fun h => hlt_absurd h hdg' hdg hcond)
  · have hcast : (g' : PowerSeries ℤ) = (g : PowerSeries ℤ) := hdg'.symm.trans hdg
    exact Prod.ext rfl (Polynomial.coe_injective ℤ hcast)
  · exact absurd hgt (fun h => hlt_absurd h hdg hdg' hcond')

open Classical in
/-- Canonical pole order `d` at `t = 1` of a Poincaré series `P` that is rational with poles
only at `t = 1` (i.e., `(1 - X) ^ s * P ∈ ℤ[X]` for some `s`; returns `0` if no such `s`
exists). -/
def hilbertPoleOrder (P : PowerSeries ℤ) : ℕ :=
  if h : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ) then
    (existsUnique_reduced_oneSub_factor h).choose.1
  else 0

open Classical in
/-- Canonical reduced numerator `g ∈ ℤ[X]` with `(1 - X) ^ hilbertPoleOrder P * P = g` when `P`
is rational with poles only at `t = 1` (returns `0` otherwise). -/
def hilbertNumerator (P : PowerSeries ℤ) : Polynomial ℤ :=
  if h : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ) then
    (existsUnique_reduced_oneSub_factor h).choose.2
  else 0

/-- Graded multiplicity `e(M) = |(hilbertNumerator P).eval 1|` (defined via `.natAbs`; agrees with
`(hilbertNumerator P).eval 1` when `P` has nonnegative coefficients, and equals total `R`-length
when `d = 0` or `(d - 1)! * lc(H)` when `d ≥ 1` if `P` has poles only at `t = 1`). -/
def hilbertMultiplicity (P : PowerSeries ℤ) : ℕ :=
  (hilbertNumerator P).eval 1 |>.natAbs

/-- The rational Hilbert polynomial `H_M ∈ ℚ[X]` of a standard-graded series `P`. -/
def gradedHilbertPoly (P : PowerSeries ℤ) : Polynomial ℚ :=
  Polynomial.hilbertPoly ((hilbertNumerator P).map (Int.castRingHom ℚ)) (hilbertPoleOrder P)

/-- When `hilbertPoleOrder P = 0`, `gradedHilbertPoly P = 0`. -/
theorem gradedHilbertPoly_eq_zero_of_poleOrder_zero {P : PowerSeries ℤ}
    (h : hilbertPoleOrder P = 0) : gradedHilbertPoly P = 0 := by
  dsimp only [gradedHilbertPoly]
  rw [h, Polynomial.hilbertPoly_zero_right]

/-- Specification of `hilbertPoleOrder` and `hilbertNumerator` for a rational power series `P`. -/
theorem hilbertPoleOrder_spec {P : PowerSeries ℤ}
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ)) :
    (1 - PowerSeries.X) ^ hilbertPoleOrder P * P = (hilbertNumerator P : PowerSeries ℤ) ∧
      (hilbertPoleOrder P = 0 ∨ (hilbertNumerator P).eval 1 ≠ 0) := by
  dsimp only [hilbertPoleOrder, hilbertNumerator]
  split_ifs
  exact (existsUnique_reduced_oneSub_factor hrat).choose_spec.1

/-- Uniqueness characterization of `hilbertPoleOrder` and `hilbertNumerator` from a reduced
representation `(1 - X) ^ d * P = g` with `d = 0 ∨ g(1) ≠ 0`. -/
theorem eq_hilbertPoleOrder_and_numerator {P : PowerSeries ℤ} {d : ℕ} {g : Polynomial ℤ}
    (hdg : (1 - PowerSeries.X) ^ d * P = (g : PowerSeries ℤ)) (hcond : d = 0 ∨ g.eval 1 ≠ 0) :
    hilbertPoleOrder P = d ∧ hilbertNumerator P = g := by
  have hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ) :=
    ⟨d, g, hdg⟩
  have huniq := (existsUnique_reduced_oneSub_factor hrat).choose_spec.2 (d, g) ⟨hdg, hcond⟩
  dsimp only [hilbertPoleOrder, hilbertNumerator]
  split_ifs
  exact ⟨congrArg Prod.fst huniq.symm, congrArg Prod.snd huniq.symm⟩

/-- A representation `(1 - X) ^ s * P = f` bounds the canonical pole order
`hilbertPoleOrder P ≤ s`. -/
theorem hilbertPoleOrder_le_of_mul_eq_poly {P : PowerSeries ℤ} {s : ℕ} {f : Polynomial ℤ}
    (hf : (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ)) :
    hilbertPoleOrder P ≤ s := by
  obtain ⟨d, g, hds, hdg, hcond⟩ := exists_reduced_oneSub_aux s f hf
  rw [(eq_hilbertPoleOrder_and_numerator hdg hcond).1]
  exact hds

/-- For `n > (hilbertNumerator P).natDegree`, `(gradedHilbertPoly P).eval n = P.coeff n`. -/
theorem gradedHilbertPoly_eval_eq {P : PowerSeries ℤ}
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ))
    {n : ℕ} (hn : (hilbertNumerator P).natDegree < n) :
    (gradedHilbertPoly P).eval (n : ℚ) = (P.coeff n : ℚ) := by
  obtain ⟨hdg, _⟩ := hilbertPoleOrder_spec hrat
  set d : ℕ := hilbertPoleOrder P
  set g : Polynomial ℤ := hilbertNumerator P
  set q : Polynomial ℚ := g.map (Int.castRingHom ℚ)
  have hmap : PowerSeries.map (Int.castRingHom ℚ) P =
      (q : PowerSeries ℚ) * (PowerSeries.invOneSubPow ℚ d).val := by
    have hm := congrArg (PowerSeries.map (Int.castRingHom ℚ)) hdg
    simp only [map_mul, map_pow, map_sub, map_one, PowerSeries.map_X,
      ← Polynomial.polynomial_map_coe] at hm
    have hmul := congrArg ((PowerSeries.invOneSubPow ℚ d).val * ·) hm
    rw [← mul_assoc, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, Units.val_inv, one_mul,
      mul_comm (PowerSeries.invOneSubPow ℚ d).val] at hmul
    exact hmul
  have hdeg : q.natDegree < n := lt_of_le_of_lt Polynomial.natDegree_map_le hn
  have hcoeff := Polynomial.coeff_mul_invOneSubPow_eq_hilbertPoly_eval d hdeg
  rw [← hmap, PowerSeries.coeff_map] at hcoeff
  dsimp only [gradedHilbertPoly]
  simpa only [eq_intCast] using hcoeff.symm

private lemma eval_map_int_cast_one (g : Polynomial ℤ) :
    (g.map (Int.castRingHom ℚ)).eval (1 : ℚ) = ((g.eval (1 : ℤ) : ℤ) : ℚ) := by
  rw [Polynomial.eval_map, ← map_one (Int.castRingHom ℚ), Polynomial.eval₂_at_apply]
  rfl

private lemma gradedHilbertPoly_natDegree_eq {P : PowerSeries ℤ}
    (hd : 1 ≤ hilbertPoleOrder P) (hne1 : (hilbertNumerator P).eval 1 ≠ 0) :
    (gradedHilbertPoly P).natDegree = hilbertPoleOrder P - 1 := by
  set q : Polynomial ℚ := (hilbertNumerator P).map (Int.castRingHom ℚ)
  have hqne1 : q.eval 1 ≠ 0 := by rw [eval_map_int_cast_one]; exact_mod_cast hne1
  have hq_ne : q ≠ 0 := fun h0 => hqne1 (by rw [h0, Polynomial.eval_zero])
  have hrm : q.rootMultiplicity 1 = 0 :=
    Polynomial.rootMultiplicity_eq_zero (show ¬q.IsRoot 1 from hqne1)
  dsimp only [gradedHilbertPoly]
  rw [Polynomial.natDegree_hilbertPoly_of_ne_zero_of_rootMultiplicity_lt hq_ne (hrm ▸ hd),
    hrm, Nat.sub_zero]

private lemma rational_of_poleOrder_pos {P : PowerSeries ℤ} (hd : 1 ≤ hilbertPoleOrder P) :
    ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ) := by
  by_contra h
  have hd0 : hilbertPoleOrder P = 0 := by simp [hilbertPoleOrder, h]
  omega

private lemma poly_eq_zero_of_coeff_nonneg_of_eval_one {f : Polynomial ℤ}
    (hnonneg : ∀ i, 0 ≤ f.coeff i) (hev : f.eval 1 = 0) : f = 0 := by
  have hsum0 : ∑ i ∈ f.support, f.coeff i = 0 := by
    simpa only [Polynomial.eval_eq_sum, Polynomial.sum_def, one_pow, mul_one] using hev
  ext i
  rw [Polynomial.coeff_zero]
  have hle : f.coeff i ≤ ∑ j ∈ f.support, f.coeff j := by
    by_cases hi : i ∈ f.support
    · exact Finset.single_le_sum (fun j _ => hnonneg j) hi
    · rw [Polynomial.notMem_support_iff.mp hi]
      exact Finset.sum_nonneg fun j _ => hnonneg j
  exact le_antisymm (hle.trans_eq hsum0) (hnonneg i)

/-- A nonnegative Poincaré series of pole order at least `1` has positive numerator value at `1`. -/
theorem hilbertNumerator_eval_one_pos_of_poleOrder_pos {P : PowerSeries ℤ}
    (hnonneg : ∀ n, 0 ≤ P.coeff n) (hd : 1 ≤ hilbertPoleOrder P) :
    0 < (hilbertNumerator P).eval 1 := by
  have hrat := rational_of_poleOrder_pos hd
  set d : ℕ := hilbertPoleOrder P
  set g : Polynomial ℤ := hilbertNumerator P
  set H : Polynomial ℚ := gradedHilbertPoly P
  set q : Polynomial ℚ := g.map (Int.castRingHom ℚ)
  have hne1 : g.eval 1 ≠ 0 := (hilbertPoleOrder_spec hrat).2.resolve_left (Nat.ne_of_gt hd)
  have hq_ev1 : q.eval (1 : ℚ) = ((g.eval (1 : ℤ) : ℤ) : ℚ) := eval_map_int_cast_one g
  have hqne1 : q.eval 1 ≠ 0 := by rw [hq_ev1]; exact_mod_cast hne1
  have hH_coeff : H.coeff (d - 1) = q.eval 1 * (((d - 1).factorial : ℚ)⁻¹) := by
    dsimp only [H, gradedHilbertPoly]
    rw [show hilbertPoleOrder P = (d - 1) + 1 from (Nat.sub_add_cancel hd).symm]
    exact Cslib.ForMathlib.Polynomial.coeff_hilbertPoly_sub_one q (d - 1)
  have hfac_ne : (((d - 1).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hH_coeff_ne : H.coeff (d - 1) ≠ 0 := by
    rw [hH_coeff]
    exact mul_ne_zero hqne1 (inv_ne_zero hfac_ne)
  have hH_ne : H ≠ 0 := fun h0 => hH_coeff_ne (by rw [h0, Polynomial.coeff_zero])
  have hH_nonneg : ∃ N : ℕ, ∀ n ≥ N, 0 ≤ H.eval (n : ℚ) := by
    refine ⟨g.natDegree + 1, fun n hn => ?_⟩
    rw [gradedHilbertPoly_eval_eq hrat (Nat.lt_of_succ_le hn)]
    exact_mod_cast hnonneg n
  have hH_lc : 0 < H.leadingCoeff :=
    Cslib.ForMathlib.Polynomial.poly_eval_nonneg_leadingCoeff_pos hH_ne hH_nonneg
  have hH_deg : H.natDegree = d - 1 := gradedHilbertPoly_natDegree_eq hd hne1
  rw [Polynomial.leadingCoeff, hH_deg, hH_coeff] at hH_lc
  have hfac_pos : (0 : ℚ) < (((d - 1).factorial : ℕ) : ℚ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hq_pos : 0 < q.eval 1 := pos_of_mul_pos_left hH_lc hfac_pos.le
  rw [hq_ev1] at hq_pos
  exact_mod_cast hq_pos

private lemma hilbertNumerator_eval_one_nonneg {P : PowerSeries ℤ}
    (hnonneg : ∀ n, 0 ≤ P.coeff n) :
    0 ≤ (hilbertNumerator P).eval 1 := by
  by_cases hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ)
  · rcases Nat.eq_zero_or_pos (hilbertPoleOrder P) with hd0 | hdpos
    · obtain ⟨hdg, _⟩ := hilbertPoleOrder_spec hrat
      rw [hd0, pow_zero, one_mul] at hdg
      rw [Polynomial.eval_eq_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      simp only [one_pow, mul_one, ← Polynomial.coeff_coe, ← hdg]
      exact hnonneg i
    · exact (hilbertNumerator_eval_one_pos_of_poleOrder_pos hnonneg hdpos).le
  · simp [hilbertNumerator, hrat]

/-- Integer-cast identity `(hilbertMultiplicity P : ℤ) = (hilbertNumerator P).eval 1` for
power series `P` with nonnegative coefficients (both sides are `0` unless `P` has poles only at
`t = 1`). -/
theorem hilbertMultiplicity_cast_eq {P : PowerSeries ℤ}
    (hnonneg : ∀ n, 0 ≤ P.coeff n) :
    (hilbertMultiplicity P : ℤ) = (hilbertNumerator P).eval 1 := by
  unfold hilbertMultiplicity
  exact Int.natAbs_of_nonneg (hilbertNumerator_eval_one_nonneg hnonneg)

/-- A rational nonnegative power series `P` has `hilbertMultiplicity P = 0` if and only if
`P = 0`. -/
theorem hilbertMultiplicity_eq_zero_iff {P : PowerSeries ℤ}
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ))
    (hnonneg : ∀ n, 0 ≤ P.coeff n) :
    hilbertMultiplicity P = 0 ↔ P = 0 := by
  constructor
  · intro he0
    have hez : (hilbertNumerator P).eval 1 = 0 := by
      rw [← hilbertMultiplicity_cast_eq hnonneg, he0, Nat.cast_zero]
    rcases Nat.eq_zero_or_pos (hilbertPoleOrder P) with hd0 | hdpos
    · obtain ⟨hdg, _⟩ := hilbertPoleOrder_spec hrat
      rw [hd0, pow_zero, one_mul] at hdg
      have hf0 := poly_eq_zero_of_coeff_nonneg_of_eval_one (fun i => by
        have := hnonneg i; rwa [hdg, Polynomial.coeff_coe] at this) hez
      rw [hf0, Polynomial.coe_zero] at hdg
      exact hdg
    · exact absurd hez (hilbertNumerator_eval_one_pos_of_poleOrder_pos hnonneg hdpos).ne'
  · rintro rfl
    have h0 : hilbertPoleOrder 0 = 0 ∧ hilbertNumerator 0 = 0 :=
      eq_hilbertPoleOrder_and_numerator (by simp only [mul_zero, Polynomial.coe_zero]) (Or.inl rfl)
    dsimp only [hilbertMultiplicity]
    simp only [h0.2, Polynomial.eval_zero, Int.natAbs_zero]

/-- Degree and leading coefficient of `gradedHilbertPoly P` for a nonnegative series `P` with
`1 ≤ hilbertPoleOrder P`. -/
theorem gradedHilbertPoly_natDegree_and_leadingCoeff {P : PowerSeries ℤ}
    (hnonneg : ∀ n, 0 ≤ P.coeff n) (hd : 1 ≤ hilbertPoleOrder P) :
    gradedHilbertPoly P ≠ 0 ∧
      (gradedHilbertPoly P).natDegree = hilbertPoleOrder P - 1 ∧
      (gradedHilbertPoly P).leadingCoeff =
        (hilbertMultiplicity P : ℚ) / (((hilbertPoleOrder P - 1).factorial : ℕ) : ℚ) := by
  set d : ℕ := hilbertPoleOrder P
  set g : Polynomial ℤ := hilbertNumerator P
  set H : Polynomial ℚ := gradedHilbertPoly P
  set q : Polynomial ℚ := g.map (Int.castRingHom ℚ)
  have hpos := hilbertNumerator_eval_one_pos_of_poleOrder_pos hnonneg hd
  have hdeg : H.natDegree = d - 1 := gradedHilbertPoly_natDegree_eq hd hpos.ne'
  have hH_coeff :
      H.coeff (d - 1) = (hilbertMultiplicity P : ℚ) / (((d - 1).factorial : ℕ) : ℚ) := by
    dsimp only [H, gradedHilbertPoly]
    rw [show hilbertPoleOrder P = (d - 1) + 1 from (Nat.sub_add_cancel hd).symm,
      Cslib.ForMathlib.Polynomial.coeff_hilbertPoly_sub_one q (d - 1), div_eq_mul_inv,
      eval_map_int_cast_one]
    congr 1
    rw [← hilbertMultiplicity_cast_eq hnonneg]
    rfl
  have hfac_ne : (((d - 1).factorial : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmul_ne : (hilbertMultiplicity P : ℚ) ≠ 0 := by
    rw [show (hilbertMultiplicity P : ℚ) = ((hilbertMultiplicity P : ℤ) : ℚ) from rfl,
      hilbertMultiplicity_cast_eq hnonneg]
    exact_mod_cast hpos.ne'
  have hne : H ≠ 0 := fun h0 => by
    have hcoeff0 : H.coeff (d - 1) = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [hH_coeff, div_eq_zero_iff] at hcoeff0
    exact hcoeff0.elim hmul_ne hfac_ne
  refine ⟨hne, hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, hH_coeff]

/-- Unregistered foundational algebraic step (after `[AtiyahMacdonald1969]` and
`[Matsumura1986]`; primary books not inspected locally, so this declaration is presented as a
step rather than a source-verified cited endpoint): if `A` is generated over an Artinian ring `R`
by `s` homogeneous degree-`1` elements and `M` is finitely generated, then `d(M) ≤ s` and
`H_M = gradedHilbertPoly (poincareSeries R ℳ)` is the unique polynomial in `ℚ[X]` matching
`gradedLength R ℳ n = ℓ_R(ℳ n)` for all sufficiently large `n` (where `Module.length R`
generalizes `dim_k` over a field); whenever `1 ≤ d(M)`, `H_M ≠ 0` has degree `d(M) - 1` and
leading coefficient `e(M) / (d(M) - 1)!`. -/
theorem hilbertPoly_graded_existsUnique {R A M : Type*} [CommRing R] [IsArtinianRing R]
    [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    [Module.Finite A M] {s : ℕ} (x : Fin s → A) (hx_hom : ∀ i, x i ∈ 𝒜 1)
    (hx_gen : Algebra.adjoin R (Set.range x) = ⊤) :
    hilbertPoleOrder (poincareSeries R ℳ) ≤ s ∧
      (∃ N : ℕ, ∀ n ≥ N, (gradedLength R ℳ n : ℚ) =
        (gradedHilbertPoly (poincareSeries R ℳ)).eval (n : ℚ)) ∧
      (∀ H : Polynomial ℚ,
        (∃ N : ℕ, ∀ n ≥ N, (gradedLength R ℳ n : ℚ) = H.eval (n : ℚ)) →
        H = gradedHilbertPoly (poincareSeries R ℳ)) ∧
      (1 ≤ hilbertPoleOrder (poincareSeries R ℳ) →
        gradedHilbertPoly (poincareSeries R ℳ) ≠ 0 ∧
        (gradedHilbertPoly (poincareSeries R ℳ)).natDegree =
          hilbertPoleOrder (poincareSeries R ℳ) - 1 ∧
        (gradedHilbertPoly (poincareSeries R ℳ)).leadingCoeff =
          (hilbertMultiplicity (poincareSeries R ℳ) : ℚ) /
            (((hilbertPoleOrder (poincareSeries R ℳ) - 1).factorial : ℕ) : ℚ)) := by
  obtain ⟨f, hf⟩ := hilbert_serre_poincareSeries 𝒜 ℳ x (fun _ => 1)
    (fun _ => Nat.zero_lt_one) hx_hom hx_gen
  simp only [pow_one, Finset.prod_const, Finset.card_fin] at hf
  have hrat : ∃ (k : ℕ) (g : Polynomial ℤ),
      (1 - PowerSeries.X) ^ k * poincareSeries R ℳ = (g : PowerSeries ℤ) :=
    ⟨s, f, hf.symm⟩
  refine ⟨hilbertPoleOrder_le_of_mul_eq_poly hf.symm, ?_, ?_,
    fun hd => gradedHilbertPoly_natDegree_and_leadingCoeff (poincareSeries_coeff_nonneg R ℳ) hd⟩
  · refine ⟨(hilbertNumerator (poincareSeries R ℳ)).natDegree + 1, fun n hn => ?_⟩
    rw [gradedHilbertPoly_eval_eq hrat (Nat.lt_of_succ_le hn), poincareSeries_coeff]
    rfl
  · rintro H ⟨N, hN⟩
    apply Polynomial.eq_of_infinite_eval_eq
    apply ((Set.Ici_infinite (max N ((hilbertNumerator (poincareSeries R ℳ)).natDegree + 1))).image
      Nat.cast_injective.injOn).mono
    rintro _ ⟨n, hn, rfl⟩
    simp only [Set.mem_ofPred_eq]
    have hn1 : N ≤ n := (le_max_left _ _).trans hn
    have hn2 : (hilbertNumerator (poincareSeries R ℳ)).natDegree < n :=
      Nat.lt_of_succ_le ((le_max_right _ _).trans hn)
    rw [← hN n hn1, gradedHilbertPoly_eval_eq hrat hn2, poincareSeries_coeff]
    rfl

end ReducedPoleOrderAndHilbertPoly

/-! ### 2. Exact-sequence additivity and algebraic regular-element degree scaling -/

section GradedSESAdditivity

private lemma gradedMap_preimage_piece {R M M' : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (ℳ' : ℕ → Submodule R M') [DirectSum.Decomposition ℳ']
    (f : M →ₗ[R] M') (hf_hom : ∀ n (x : M), x ∈ ℳ n → f x ∈ ℳ' n)
    (n : ℕ) {m : M} {y : M'} (hy : y ∈ ℳ' n) (hfy : f m = y) :
    ∃ z : ℳ n, f z.val = y := by
  classical
  have hsum : y = ∑ i ∈ (DirectSum.decompose ℳ m).support, f (DirectSum.decompose ℳ m i : M) := by
    rw [← hfy, ← map_sum, DirectSum.sum_support_decompose ℳ m]
  have hproj := congrArg (fun u => (DirectSum.decompose ℳ' u n : M')) hsum
  rw [DirectSum.decompose_of_mem_same ℳ' hy,
    decompose_sum_of_mem ℳ' _ (fun i => f (DirectSum.decompose ℳ m i : M)) (fun i => i)
      (fun i _ => hf_hom i _ (DirectSum.decompose ℳ m i).property) n,
    Finset.sum_ite_eq'] at hproj
  refine ⟨DirectSum.decompose ℳ m n, ?_⟩
  by_cases hn : n ∈ (DirectSum.decompose ℳ m).support
  · simp only [hn, ↓reduceIte] at hproj
    exact hproj.symm
  · have hn0 := DFinsupp.notMem_support_iff.mp hn
    simp only [hn, ↓reduceIte] at hproj
    rw [hn0, ZeroMemClass.coe_zero, map_zero, hproj]

private lemma gradedMap_surjective_piece {R M M'' : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup M''] [Module R M'']
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (ℳ'' : ℕ → Submodule R M'') [DirectSum.Decomposition ℳ'']
    (g : M →ₗ[R] M'') (hg : Function.Surjective g)
    (hg_hom : ∀ n (x : M), x ∈ ℳ n → g x ∈ ℳ'' n) (n : ℕ) :
    Function.Surjective ((g.comp (ℳ n).subtype).codRestrict (ℳ'' n)
      fun x => hg_hom n x.val x.property) := by
  rintro ⟨y, hy⟩
  obtain ⟨m, hm⟩ := hg y
  obtain ⟨z, hz⟩ := gradedMap_preimage_piece ℳ ℳ'' g hg_hom n hy hm
  exact ⟨z, Subtype.ext hz⟩

private lemma gradedMap_exact_piece {R M' M M'' : Type*} [Ring R]
    [AddCommGroup M'] [Module R M'] [AddCommGroup M] [Module R M]
    [AddCommGroup M''] [Module R M'']
    (ℳ' : ℕ → Submodule R M') [DirectSum.Decomposition ℳ']
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (ℳ'' : ℕ → Submodule R M'')
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'') (hfg : Function.Exact f g)
    (hf_hom : ∀ n (x : M'), x ∈ ℳ' n → f x ∈ ℳ n)
    (hg_hom : ∀ n (x : M), x ∈ ℳ n → g x ∈ ℳ'' n) (n : ℕ) :
    Function.Exact
      ((f.comp (ℳ' n).subtype).codRestrict (ℳ n)
        fun x => hf_hom n x.val x.property)
      ((g.comp (ℳ n).subtype).codRestrict (ℳ'' n)
        fun x => hg_hom n x.val x.property) := by
  rw [LinearMap.exact_iff]
  ext ⟨x, hx⟩
  simp only [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff, ZeroMemClass.coe_zero]
  change g x = 0 ↔ ∃ a : ℳ' n, f a.val = x
  refine ⟨fun hxg => ?_, fun ⟨a, ha⟩ => (hfg x).mpr ⟨a.val, ha⟩⟩
  obtain ⟨m', hm'⟩ := (hfg x).mp hxg
  exact gradedMap_preimage_piece ℳ' ℳ f hf_hom n hx hm'

private lemma gradedLength_eq_add_of_gradedExact {R M' M M'' : Type*} [Ring R]
    [AddCommGroup M'] [Module R M'] [AddCommGroup M] [Module R M]
    [AddCommGroup M''] [Module R M'']
    (ℳ' : ℕ → Submodule R M') [DirectSum.Decomposition ℳ']
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (ℳ'' : ℕ → Submodule R M'') [DirectSum.Decomposition ℳ'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'')
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hf_hom : ∀ n (x : M'), x ∈ ℳ' n → f x ∈ ℳ n)
    (hg_hom : ∀ n (x : M), x ∈ ℳ n → g x ∈ ℳ'' n)
    (hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤) (n : ℕ) :
    gradedLength R ℳ n = gradedLength R ℳ' n + gradedLength R ℳ'' n := by
  let fR : ℳ' n →ₗ[R] ℳ n :=
    (f.comp (ℳ' n).subtype).codRestrict (ℳ n) fun x => hf_hom n x.val x.property
  let gR : ℳ n →ₗ[R] ℳ'' n :=
    (g.comp (ℳ n).subtype).codRestrict (ℳ'' n) fun x => hg_hom n x.val x.property
  have hfR : Function.Injective fR := fun a b h => Subtype.ext (hf (congrArg Subtype.val h))
  have hgR : Function.Surjective gR := gradedMap_surjective_piece ℳ ℳ'' g hg hg_hom n
  have hfgR : Function.Exact fR gR := gradedMap_exact_piece ℳ' ℳ ℳ'' f g hfg hf_hom hg_hom n
  have hfin' : Module.length R (ℳ' n) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin n) (Module.length_le_of_injective fR hfR)
  have hfin'' : Module.length R (ℳ'' n) ≠ ⊤ :=
    ne_top_of_le_ne_top (hfin n) (Module.length_le_of_surjective gR hgR)
  exact gradedLength_eq_add_of_exact fR gR hfR hgR hfgR hfin' hfin''

/-- Additivity of Poincaré series along a degree-preserving short exact sequence of graded
modules. -/
theorem poincareSeries_eq_add_of_gradedExact {R M' M M'' : Type*} [Ring R]
    [AddCommGroup M'] [Module R M'] [AddCommGroup M] [Module R M]
    [AddCommGroup M''] [Module R M'']
    (ℳ' : ℕ → Submodule R M') [DirectSum.Decomposition ℳ']
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (ℳ'' : ℕ → Submodule R M'') [DirectSum.Decomposition ℳ'']
    (f : M' →ₗ[R] M) (g : M →ₗ[R] M'')
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hf_hom : ∀ n (x : M'), x ∈ ℳ' n → f x ∈ ℳ n)
    (hg_hom : ∀ n (x : M), x ∈ ℳ n → g x ∈ ℳ'' n)
    (hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤) :
    poincareSeries R ℳ = poincareSeries R ℳ' + poincareSeries R ℳ'' := by
  ext n
  simp only [poincareSeries_coeff, map_add,
    gradedLength_eq_add_of_gradedExact ℳ' ℳ ℳ'' f g hf hg hfg hf_hom hg_hom hfin n, Nat.cast_add]

/-- Additivity of the graded Hilbert polynomial under addition of rational power series. -/
theorem gradedHilbertPoly_add_of_exact {P P' P'' : PowerSeries ℤ}
    (hP : P = P' + P'')
    (hrat' : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P' = (f : PowerSeries ℤ))
    (hrat'' : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P'' = (f : PowerSeries ℤ)) :
    gradedHilbertPoly P = gradedHilbertPoly P' + gradedHilbertPoly P'' := by
  obtain ⟨s₁, f₁, hf₁⟩ := hrat'
  obtain ⟨s₂, f₂, hf₂⟩ := hrat''
  have hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ) := by
    refine ⟨s₁ + s₂, (1 - Polynomial.X) ^ s₂ * f₁ + (1 - Polynomial.X) ^ s₁ * f₂, ?_⟩
    calc (1 - (PowerSeries.X : PowerSeries ℤ)) ^ (s₁ + s₂) * P
        = (1 - (PowerSeries.X : PowerSeries ℤ)) ^ s₂ *
            ((1 - (PowerSeries.X : PowerSeries ℤ)) ^ s₁ * P') +
          (1 - (PowerSeries.X : PowerSeries ℤ)) ^ s₁ *
            ((1 - (PowerSeries.X : PowerSeries ℤ)) ^ s₂ * P'') := by
          rw [hP]; ring
      _ = (((1 - Polynomial.X) ^ s₂ * f₁ + (1 - Polynomial.X) ^ s₁ * f₂ : Polynomial ℤ) :
          PowerSeries ℤ) := by
          rw [hf₁, hf₂]
          simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow,
            Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
  apply Polynomial.eq_of_infinite_eval_eq
  apply ((Set.Ici_infinite (max ((hilbertNumerator P).natDegree + 1)
    (max ((hilbertNumerator P').natDegree + 1) ((hilbertNumerator P'').natDegree + 1)))).image
    Nat.cast_injective.injOn).mono
  rintro _ ⟨n, hn, rfl⟩
  simp only [Set.mem_ofPred_eq]
  have hn0 : (hilbertNumerator P).natDegree < n := Nat.lt_of_succ_le ((le_max_left _ _).trans hn)
  have hn1 : (hilbertNumerator P').natDegree < n :=
    Nat.lt_of_succ_le ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have hn2 : (hilbertNumerator P'').natDegree < n :=
    Nat.lt_of_succ_le ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  rw [Polynomial.eval_add, gradedHilbertPoly_eval_eq hrat hn0,
    gradedHilbertPoly_eval_eq ⟨s₁, f₁, hf₁⟩ hn1, gradedHilbertPoly_eval_eq ⟨s₂, f₂, hf₂⟩ hn2,
    hP, map_add, Int.cast_add]

private lemma eval_one_add_shifted_poly (d₁ d₂ : ℕ) (g₁ g₂ : Polynomial ℤ) :
    ((1 - Polynomial.X) ^ (max d₁ d₂ - d₁) * g₁ +
      (1 - Polynomial.X) ^ (max d₁ d₂ - d₂) * g₂).eval 1 =
      (if d₁ = d₂ then g₁.eval 1 + g₂.eval 1 else if d₂ < d₁ then g₁.eval 1 else g₂.eval 1) := by
  rcases lt_trichotomy d₁ d₂ with hlt | heq | hgt
  · have hm : max d₁ d₂ = d₂ := max_eq_right hlt.le
    have hnz : d₂ - d₁ ≠ 0 := by omega
    simp only [hm, Nat.sub_self, pow_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self,
      zero_pow hnz, zero_mul, zero_add, hlt.ne, ↓reduceIte, not_lt_of_gt hlt]
  · simp only [heq, max_self, Nat.sub_self, pow_zero, one_mul, Polynomial.eval_add, ↓reduceIte]
  · have hm : max d₁ d₂ = d₁ := max_eq_left hgt.le
    have hnz : d₁ - d₂ ≠ 0 := by omega
    simp only [hm, Nat.sub_self, pow_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, sub_self,
      zero_pow hnz, zero_mul, add_zero, hgt.ne', ↓reduceIte, hgt]

private lemma mul_oneSub_pow_of_le {P : PowerSeries ℤ} {d₀ : ℕ}
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ))
    (hle : hilbertPoleOrder P ≤ d₀) :
    (1 - PowerSeries.X) ^ d₀ * P =
      (((1 - Polynomial.X) ^ (d₀ - hilbertPoleOrder P) * hilbertNumerator P : Polynomial ℤ) :
        PowerSeries ℤ) := by
  conv_lhs =>
    rw [show d₀ = (d₀ - hilbertPoleOrder P) + hilbertPoleOrder P from
        (Nat.sub_add_cancel hle).symm, pow_add, mul_assoc, (hilbertPoleOrder_spec hrat).1]
  simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X]

/-- Pole order and multiplicity behavior under addition of rational nonnegative power series. -/
theorem hilbertPoleOrder_eq_max_and_multiplicity_of_add {P P' P'' : PowerSeries ℤ}
    (hP : P = P' + P'')
    (hrat' : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P' = (f : PowerSeries ℤ))
    (hrat'' : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P'' = (f : PowerSeries ℤ))
    (hnonneg' : ∀ n, 0 ≤ P'.coeff n) (hnonneg'' : ∀ n, 0 ≤ P''.coeff n) :
    hilbertPoleOrder P = max (hilbertPoleOrder P') (hilbertPoleOrder P'') ∧
      (hilbertPoleOrder P' = hilbertPoleOrder P'' →
        hilbertMultiplicity P = hilbertMultiplicity P' + hilbertMultiplicity P'') ∧
      (hilbertPoleOrder P'' < hilbertPoleOrder P' →
        hilbertMultiplicity P = hilbertMultiplicity P') ∧
      (hilbertPoleOrder P' < hilbertPoleOrder P'' →
        hilbertMultiplicity P = hilbertMultiplicity P'') := by
  set d₁ := hilbertPoleOrder P'
  set d₂ := hilbertPoleOrder P''
  set g₁ := hilbertNumerator P'
  set g₂ := hilbertNumerator P''
  set d₀ := max d₁ d₂
  let g₀ : Polynomial ℤ :=
    (1 - Polynomial.X) ^ (d₀ - d₁) * g₁ + (1 - Polynomial.X) ^ (d₀ - d₂) * g₂
  have hdg₀ : (1 - PowerSeries.X) ^ d₀ * P = (g₀ : PowerSeries ℤ) := by
    rw [hP, mul_add, mul_oneSub_pow_of_le hrat' (le_max_left d₁ d₂),
      mul_oneSub_pow_of_le hrat'' (le_max_right d₁ d₂), Polynomial.coe_add]
  have hnonneg : ∀ n, 0 ≤ P.coeff n := fun n => by
    rw [hP, map_add]; exact add_nonneg (hnonneg' n) (hnonneg'' n)
  have hev := eval_one_add_shifted_poly d₁ d₂ g₁ g₂
  have hcond : d₀ = 0 ∨ g₀.eval 1 ≠ 0 := by
    rcases Nat.eq_zero_or_pos d₀ with hd0 | hd0_pos
    · exact Or.inl hd0
    · right
      dsimp only [g₀]
      rw [hev]
      split_ifs with heq hgt
      · have hd1 : 1 ≤ d₁ := by omega
        have hd2 : 1 ≤ d₂ := by omega
        exact (add_pos (hilbertNumerator_eval_one_pos_of_poleOrder_pos hnonneg' hd1)
          (hilbertNumerator_eval_one_pos_of_poleOrder_pos hnonneg'' hd2)).ne'
      · have hd1 : 1 ≤ d₁ := by omega
        exact (hilbertNumerator_eval_one_pos_of_poleOrder_pos hnonneg' hd1).ne'
      · have hd2 : 1 ≤ d₂ := by omega
        exact (hilbertNumerator_eval_one_pos_of_poleOrder_pos hnonneg'' hd2).ne'
  obtain ⟨hd_eq, hg_eq⟩ := eq_hilbertPoleOrder_and_numerator hdg₀ hcond
  have he_eq : (hilbertMultiplicity P : ℤ) = g₀.eval 1 := by
    rw [hilbertMultiplicity_cast_eq hnonneg, hg_eq]
  have he_eq₁ : (hilbertMultiplicity P' : ℤ) = g₁.eval 1 :=
    hilbertMultiplicity_cast_eq hnonneg'
  have he_eq₂ : (hilbertMultiplicity P'' : ℤ) = g₂.eval 1 :=
    hilbertMultiplicity_cast_eq hnonneg''
  refine ⟨hd_eq, fun heq => ?_, fun hgt => ?_, fun hlt => ?_⟩
  · have hg : g₀.eval 1 = g₁.eval 1 + g₂.eval 1 := by
      dsimp only [g₀]; rw [hev]; simp only [heq, ↓reduceIte]
    omega
  · have hg : g₀.eval 1 = g₁.eval 1 := by
      dsimp only [g₀]; rw [hev]; simp only [hgt.ne', hgt, ↓reduceIte]
    omega
  · have hg : g₀.eval 1 = g₂.eval 1 := by
      dsimp only [g₀]; rw [hev]; simp only [hlt.ne, not_lt_of_gt hlt, ↓reduceIte]
    omega

/-- Additivity of pole order and multiplicity on a degree-preserving short exact sequence of
finitely generated graded modules over a standard-graded Artinian-base algebra. -/
theorem hilbertMultiplicity_add_of_exact {R A M' M M'' : Type*} [CommRing R] [IsArtinianRing R]
    [CommRing A] [Algebra R A] [AddCommGroup M'] [Module R M'] [Module A M']
    [IsScalarTower R A M'] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    [AddCommGroup M''] [Module R M''] [Module A M''] [IsScalarTower R A M'']
    (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]
    (ℳ' : ℕ → Submodule R M') [DirectSum.Decomposition ℳ'] [SetLike.GradedSMul 𝒜 ℳ']
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (ℳ'' : ℕ → Submodule R M'') [DirectSum.Decomposition ℳ''] [SetLike.GradedSMul 𝒜 ℳ'']
    [Module.Finite A M] {s : ℕ} (x : Fin s → A) (hx_hom : ∀ i, x i ∈ 𝒜 1)
    (hx_gen : Algebra.adjoin R (Set.range x) = ⊤)
    (f : M' →ₗ[A] M) (g : M →ₗ[A] M'')
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hf_hom : ∀ n (m' : M'), m' ∈ ℳ' n → f m' ∈ ℳ n)
    (hg_hom : ∀ n (m : M), m ∈ ℳ n → g m ∈ ℳ'' n) :
    hilbertPoleOrder (poincareSeries R ℳ) =
        max (hilbertPoleOrder (poincareSeries R ℳ')) (hilbertPoleOrder (poincareSeries R ℳ'')) ∧
      (hilbertPoleOrder (poincareSeries R ℳ') = hilbertPoleOrder (poincareSeries R ℳ'') →
        hilbertMultiplicity (poincareSeries R ℳ) =
          hilbertMultiplicity (poincareSeries R ℳ') +
            hilbertMultiplicity (poincareSeries R ℳ'')) := by
  classical
  have : Algebra.FiniteType R A := ⟨⟨Finset.univ.image x, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hx_gen⟩⟩
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  have : IsNoetherian A M := inferInstance
  have : Module.Finite A (LinearMap.range f) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have : Module.Finite A M' := Module.Finite.equiv (LinearEquiv.ofInjective f hf).symm
  have : Module.Finite A M'' := Module.Finite.of_surjective g hg
  have hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤ :=
    length_gradedPiece_ne_top 𝒜 ℳ x (fun _ => 1) (fun _ => Nat.zero_lt_one) hx_hom hx_gen
  have hP := poincareSeries_eq_add_of_gradedExact ℳ' ℳ ℳ'' (f.restrictScalars R)
    (g.restrictScalars R) hf hg hfg hf_hom hg_hom hfin
  obtain ⟨f', hf'⟩ := hilbert_serre_poincareSeries 𝒜 ℳ' x (fun _ => 1)
    (fun _ => Nat.zero_lt_one) hx_hom hx_gen
  obtain ⟨f'', hf''⟩ := hilbert_serre_poincareSeries 𝒜 ℳ'' x (fun _ => 1)
    (fun _ => Nat.zero_lt_one) hx_hom hx_gen
  simp only [pow_one, Finset.prod_const, Finset.card_fin] at hf' hf''
  have hres := hilbertPoleOrder_eq_max_and_multiplicity_of_add hP ⟨s, f', hf'.symm⟩
    ⟨s, f'', hf''.symm⟩ (poincareSeries_coeff_nonneg R ℳ') (poincareSeries_coeff_nonneg R ℳ'')
  exact ⟨hres.1, hres.2.1⟩

end GradedSESAdditivity

section RegularSequenceDegree

private lemma poincareSeries_ne_zero_of_nontrivial {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M] (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    [Nontrivial M] (hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤) :
    poincareSeries R ℳ ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hdec : DirectSum.decompose ℳ m ≠ 0 := fun h =>
    hm ((DirectSum.decompose ℳ).injective (h.trans (DirectSum.decompose_zero (ℳ := ℳ)).symm))
  obtain ⟨n, hn⟩ := DFinsupp.ne_iff.mp hdec
  have : Nontrivial (ℳ n) := ⟨⟨_, 0, hn⟩⟩
  have hlen_ne0 : Module.length R (ℳ n) ≠ 0 :=
    mt Module.length_eq_zero_iff.mp (not_subsingleton (ℳ n))
  exact fun h0 => by
    have hc := congrArg (PowerSeries.coeff n) h0
    rw [poincareSeries_coeff, map_zero, Nat.cast_eq_zero, gradedLength_eq, ENat.toNat_eq_zero] at hc
    exact hc.elim hlen_ne0 (hfin n)

private lemma poleOrder_pos_of_one_sub_pow_mul_ne_zero {P P' : PowerSeries ℤ}
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ))
    (hnonneg' : ∀ n, 0 ≤ P'.coeff n) (hP_ne : P ≠ 0) {δ : ℕ} (hδ : 0 < δ)
    (hrel : (1 - PowerSeries.X ^ δ) * P = P') :
    1 ≤ hilbertPoleOrder P := by
  by_contra hd0
  obtain ⟨hdg, _⟩ := hilbertPoleOrder_spec hrat
  rw [Nat.eq_zero_of_not_pos hd0, pow_zero, one_mul] at hdg
  let f' : Polynomial ℤ := (1 - Polynomial.X ^ δ) * hilbertNumerator P
  have hf' : (f' : PowerSeries ℤ) = P' := by
    simp only [f', Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X, ← hdg, hrel]
  have hf'0 := poly_eq_zero_of_coeff_nonneg_of_eval_one
    (fun i => by rw [← Polynomial.coeff_coe, hf']; exact hnonneg' i) (by simp [f'])
  rw [← hf', hf'0, Polynomial.coe_zero] at hrel
  exact hP_ne ((isUnit_one_sub_X_pow ℤ hδ).mul_left_cancel (hrel.trans (mul_zero _).symm))

private lemma hilbertPoleOrder_and_mult_mul_one_sub_pow {P P' : PowerSeries ℤ}
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ), (1 - PowerSeries.X) ^ s * P = (f : PowerSeries ℤ))
    (hnonneg : ∀ n, 0 ≤ P.coeff n) (hnonneg' : ∀ n, 0 ≤ P'.coeff n)
    (hP_ne : P ≠ 0) {δ : ℕ} (hδ : 0 < δ)
    (hrel : (1 - PowerSeries.X ^ δ) * P = P') :
    1 ≤ hilbertPoleOrder P ∧
      hilbertPoleOrder P' = hilbertPoleOrder P - 1 ∧
      hilbertMultiplicity P' = δ * hilbertMultiplicity P := by
  set d := hilbertPoleOrder P
  set g := hilbertNumerator P
  obtain ⟨hdg, _⟩ := hilbertPoleOrder_spec hrat
  let Q : Polynomial ℤ := ∑ j ∈ Finset.range δ, Polynomial.X ^ j
  have hQ_mul : (1 - Polynomial.X) * Q = 1 - Polynomial.X ^ δ := by
    rw [mul_comm]; exact geom_sum_mul_neg Polynomial.X δ
  have hQ_eval : Q.eval 1 = (δ : ℤ) := by simp [Q]
  have hd_pos : 1 ≤ d := poleOrder_pos_of_one_sub_pow_mul_ne_zero hrat hnonneg' hP_ne hδ hrel
  have hrel' : (1 - PowerSeries.X) ^ (d - 1) * P' = ((Q * g : Polynomial ℤ) : PowerSeries ℤ) := by
    have hfac : (1 - PowerSeries.X ^ δ) = (1 - PowerSeries.X) * (Q : PowerSeries ℤ) := by
      simpa only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
        Polynomial.coe_X] using congrArg ((↑) : Polynomial ℤ → PowerSeries ℤ) hQ_mul.symm
    calc (1 - PowerSeries.X) ^ (d - 1) * P'
        = (Q : PowerSeries ℤ) * (((1 - PowerSeries.X) ^ (d - 1) * (1 - PowerSeries.X)) * P) := by
          rw [← hrel, hfac]; ring
      _ = ((Q * g : Polynomial ℤ) : PowerSeries ℤ) := by
          rw [← pow_succ, Nat.sub_add_cancel hd_pos, hdg, Polynomial.coe_mul]
  have hQg_ne : (Q * g).eval 1 ≠ 0 := by
    rw [Polynomial.eval_mul, hQ_eval]
    exact mul_ne_zero (Int.natCast_ne_zero.mpr hδ.ne')
      (hilbertNumerator_eval_one_pos_of_poleOrder_pos hnonneg hd_pos).ne'
  obtain ⟨hd'_eq, hg'_eq⟩ := eq_hilbertPoleOrder_and_numerator hrel' (Or.inr hQg_ne)
  have hmult' : (hilbertMultiplicity P' : ℤ) = (Q * g).eval 1 := by
    rw [hilbertMultiplicity_cast_eq hnonneg', hg'_eq]
  rw [Polynomial.eval_mul, hQ_eval, ← hilbertMultiplicity_cast_eq hnonneg] at hmult'
  exact ⟨hd_pos, hd'_eq, by exact_mod_cast hmult'⟩

private lemma range_lsmul_eq_smul_top {A M : Type*} [CommSemiring A] [AddCommMonoid M] [Module A M]
    (r : A) :
    LinearMap.range (LinearMap.lsmul A M r) = r • (⊤ : Submodule A M) := by
  ext m
  simp only [LinearMap.mem_range, LinearMap.lsmul_apply, Submodule.mem_smul_pointwise_iff_exists,
    Submodule.mem_top, true_and]

/-- Algebraic regular-element step after `[Hartshorne1977]` and `[AtiyahMacdonald1969]` (primary
books not inspected locally), not the geometric intersection-multiplicity Bézout theorem: if
`f ∈ 𝒜 δ` (`δ ≥ 1`) is homogeneous and `M`-regular on a nontrivial finitely generated module `M`
over a standard-graded Artinian-base `R`-algebra (`x_i ∈ 𝒜 1`), then `1 ≤ d(M)`,
`d(M / fM) = d(M) - 1`, and `e(M / fM) = δ · e(M)`.

Scope and relation to geometric Bézout: this proves the algebraic hyperplane-section /
nonzerodivisor multiplicity scaling step (from `(1 - X^δ) * P(M, X) = P(M / fM, X)` and
`1 - X^δ = (1 - X)(1 + X + ... + X^{δ-1})`, supporting projective degree calculations), rather than
the geometric Bézout theorem summing intersection multiplicities over irreducible components of
`Y ∩ H` (not formalized here). -/
theorem hilbertPoleOrder_and_multiplicity_quot_smul_of_isSMulRegular {R A M : Type*}
    [CommRing R] [IsArtinianRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
    [GradedAlgebra 𝒜] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    [Module.Finite A M] [Nontrivial M] {s : ℕ} (x : Fin s → A) (hx_hom : ∀ i, x i ∈ 𝒜 1)
    (hx_gen : Algebra.adjoin R (Set.range x) = ⊤)
    {δ : ℕ} (hδ : 0 < δ) {f : A} (hf_hom : f ∈ 𝒜 δ) (hreg : IsSMulRegular M f) :
    1 ≤ hilbertPoleOrder (poincareSeries R ℳ) ∧
      hilbertPoleOrder (poincareSeries R (homogQuotPiece ℳ (f • (⊤ : Submodule A M)))) =
        hilbertPoleOrder (poincareSeries R ℳ) - 1 ∧
      hilbertMultiplicity (poincareSeries R (homogQuotPiece ℳ (f • (⊤ : Submodule A M)))) =
        δ * hilbertMultiplicity (poincareSeries R ℳ) := by
  have hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤ :=
    length_gradedPiece_ne_top 𝒜 ℳ x (fun _ => 1) (fun _ => Nat.zero_lt_one) hx_hom hx_gen
  obtain ⟨fp, hfp⟩ := hilbert_serre_poincareSeries 𝒜 ℳ x (fun _ => 1)
    (fun _ => Nat.zero_lt_one) hx_hom hx_gen
  simp only [pow_one, Finset.prod_const, Finset.card_fin] at hfp
  have : Subsingleton (LinearMap.ker (LinearMap.lsmul A M f)) := by
    rw [(isSMulRegular_iff_ker_lsmul_eq_bot M f).mp hreg]; exact inferInstance
  have hstep := poincareSeries_smul_exact_eq 𝒜 ℳ hf_hom hfin
  rw [poincareSeries_eq_zero_of_subsingleton R
      (homogSubmodulePiece ℳ (LinearMap.ker (LinearMap.lsmul A M f))),
    mul_zero, sub_zero, range_lsmul_eq_smul_top f] at hstep
  exact hilbertPoleOrder_and_mult_mul_one_sub_pow ⟨s, fp, hfp.symm⟩
    (poincareSeries_coeff_nonneg R ℳ) (poincareSeries_coeff_nonneg R _)
    (poincareSeries_ne_zero_of_nontrivial ℳ hfin) hδ hstep

private lemma poincareSeries_eq_of_linearEquiv_map {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {ℳ : ℕ → Submodule R M} {𝒩 : ℕ → Submodule R N}
    (e : M ≃ₗ[R] N) (he : ∀ n, (ℳ n).map e.toLinearMap = 𝒩 n) :
    poincareSeries R ℳ = poincareSeries R 𝒩 := by
  ext n
  simp only [poincareSeries_coeff]
  rw [gradedLength_eq_of_linearEquiv ((e.submoduleMap (ℳ n)).trans (LinearEquiv.ofEq _ _ (he n)))]

private lemma poincareSeries_quotOfListCons {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) (r : A) (rs : List A) :
    poincareSeries R (homogQuotPiece ℳ (Ideal.ofList (r :: rs) • (⊤ : Submodule A M))) =
      poincareSeries R (homogQuotPiece
        (homogQuotPiece ℳ (r • (⊤ : Submodule A M)))
        (Ideal.ofList rs • (⊤ : Submodule A (QuotSMulTop r M)))) := by
  refine poincareSeries_eq_of_linearEquiv_map
    ((Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r rs).restrictScalars R) fun n => ?_
  ext y
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_homogQuotPiece_iff]
  constructor
  · rintro ⟨q, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨Submodule.Quotient.mk m, ⟨m, hm, rfl⟩, rfl⟩
  · rintro ⟨u, ⟨m, hm, rfl⟩, rfl⟩
    exact ⟨Submodule.Quotient.mk m, ⟨m, hm, rfl⟩, rfl⟩

private lemma pos_degree_of_isRegular_cons {R A M : Type*} [CommRing R]
    [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤)
    {r : A} {rs : List A} {δ : ℕ} (hr : r ∈ 𝒜 δ)
    (hreg : RingTheory.Sequence.IsRegular M (r :: rs)) : 0 < δ := by
  by_contra h0
  rw [Nat.eq_zero_of_not_pos h0] at hr
  obtain ⟨hreg_r, _⟩ := (RingTheory.Sequence.isRegular_cons_iff M r rs).mp hreg
  have hr_mem : r ∈ Ideal.ofList (r :: rs) := Ideal.subset_span (by simp)
  have hpiece : ∀ n (m : M), m ∈ ℳ n → m ∈ Ideal.ofList (r :: rs) • (⊤ : Submodule A M) := by
    intro n m hm
    let φ : ℳ n →ₗ[R] ℳ n :=
      { toFun := fun x =>
          ⟨r • x.val, by simpa only [zero_vadd] using SetLike.GradedSMul.smul_mem hr x.property⟩
        map_add' := fun x y => Subtype.ext (smul_add r x.val y.val)
        map_smul' := fun c x =>
          Subtype.ext (((LinearMap.lsmul A M r).restrictScalars R).map_smul c x.val) }
    have hφ_inj : Function.Injective φ := fun a b hab =>
      Subtype.ext (hreg_r (congrArg Subtype.val hab))
    have : IsArtinian R (ℳ n) :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp (hfin n))).2
    obtain ⟨w, hw⟩ := IsArtinian.surjective_of_injective_endomorphism φ hφ_inj ⟨m, hm⟩
    have hwm : r • w.val = m := congrArg Subtype.val hw
    rw [← hwm]
    exact Submodule.smul_mem_smul hr_mem Submodule.mem_top
  refine hreg.top_ne_smul (eq_top_iff.mpr fun m _ => ?_).symm
  classical
  rw [← DirectSum.sum_support_decompose ℳ m]
  exact Submodule.sum_mem _ fun i _ => hpiece i _ (SetLike.coe_mem _)

private lemma hilbertPoleOrder_and_multiplicity_quot_list_of_isRegular {R A M : Type*}
    [CommRing R] [IsArtinianRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
    [GradedAlgebra 𝒜] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    [Module.Finite A M] {s : ℕ} (x : Fin s → A) (hx_hom : ∀ i, x i ∈ 𝒜 1)
    (hx_gen : Algebra.adjoin R (Set.range x) = ⊤) :
    ∀ (rs : List A) (δs : List ℕ),
      List.Forall₂ (fun r δ => r ∈ 𝒜 δ) rs δs →
      RingTheory.Sequence.IsRegular M rs →
      rs.length ≤ hilbertPoleOrder (poincareSeries R ℳ) ∧
        hilbertPoleOrder
            (poincareSeries R (homogQuotPiece ℳ (Ideal.ofList rs • (⊤ : Submodule A M)))) +
          rs.length = hilbertPoleOrder (poincareSeries R ℳ) ∧
        hilbertMultiplicity
            (poincareSeries R (homogQuotPiece ℳ (Ideal.ofList rs • (⊤ : Submodule A M)))) =
          δs.prod * hilbertMultiplicity (poincareSeries R ℳ) := by
  intro rs
  induction rs generalizing M with
  | nil =>
    intro δs hfor _
    cases hfor
    have hP :
        poincareSeries R (homogQuotPiece ℳ (Ideal.ofList ([] : List A) • (⊤ : Submodule A M))) =
          poincareSeries R ℳ := by
      rw [Ideal.ofList_nil, Submodule.bot_smul]
      refine poincareSeries_eq_of_linearEquiv_map
        ((Submodule.quotEquivOfEqBot (⊥ : Submodule A M) rfl).restrictScalars R) fun n => ?_
      ext y
      simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply,
        mem_homogQuotPiece_iff]
      exact ⟨fun ⟨_, ⟨m, hm, hqm⟩, hy⟩ => (hy ▸ hqm ▸ hm), fun hy => ⟨_, ⟨y, hy, rfl⟩, rfl⟩⟩
    simp only [List.length_nil, Nat.zero_le, add_zero, hP, List.prod_nil, one_mul, and_self]
  | cons r rs ih =>
    intro δs hfor hreg
    cases hfor with
    | cons hr_hom hfor' =>
      have hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤ :=
        length_gradedPiece_ne_top 𝒜 ℳ x (fun _ => 1) (fun _ => Nat.zero_lt_one) hx_hom hx_gen
      have hδ_pos : 0 < _ := pos_degree_of_isRegular_cons 𝒜 ℳ hfin hr_hom hreg
      obtain ⟨hreg_r, hreg_rs⟩ := (RingTheory.Sequence.isRegular_cons_iff M r rs).mp hreg
      have : Nontrivial (M ⧸ (Ideal.ofList (r :: rs) • (⊤ : Submodule A M))) :=
        Submodule.Quotient.nontrivial_iff.mpr hreg.top_ne_smul.symm
      have : Nontrivial M := Function.Surjective.nontrivial
        ((Ideal.ofList (r :: rs) • (⊤ : Submodule A M)).mkQ_surjective)
      have h1 := hilbertPoleOrder_and_multiplicity_quot_smul_of_isSMulRegular
        𝒜 ℳ x hx_hom hx_gen hδ_pos hr_hom hreg_r
      have hhom_r : (r • (⊤ : Submodule A M)).IsHomogeneous ℳ := by
        rw [← range_lsmul_eq_smul_top r]
        exact isHomogeneous_range_lsmul 𝒜 ℳ hr_hom
      let : DirectSum.Decomposition (homogQuotPiece ℳ (r • (⊤ : Submodule A M))) :=
        decompositionHomogQuot ℳ (r • (⊤ : Submodule A M)) hhom_r
      have : Module.Finite A (QuotSMulTop r M) := Module.Finite.quotient A (r • (⊤ : Submodule A M))
      have ih_res := ih (homogQuotPiece ℳ (r • (⊤ : Submodule A M))) _ hfor' hreg_rs
      rw [poincareSeries_quotOfListCons ℳ r rs, List.length_cons, ih_res.2.2, h1.2.2,
        List.prod_cons]
      exact ⟨by omega, by omega, by ring⟩

/-- Algebraic regular-sequence step after `[Hartshorne1977]` and `[AtiyahMacdonald1969]` (primary
books not inspected locally), not the geometric intersection-multiplicity Bézout theorem:
iterating `hilbertPoleOrder_and_multiplicity_quot_smul_of_isSMulRegular` along a homogeneous
`M`-regular sequence `f_0, ..., f_{r-1}` of degrees `δ_j` on a finitely generated module `M` over a
standard-graded Artinian-base `R`-algebra (`x_i ∈ 𝒜 1`; positivity `0 < δ_j` follows
automatically from `M`-regularity) gives `r ≤ d(M)`, `d(M / (f)M) + r = d(M)`, and
`e(M / (f)M) = (∏ j, δ_j) · e(M)` (algebraic degree/multiplicity scaling for regular-sequence
quotients, not geometric intersection multiplicities over irreducible components). -/
theorem hilbertPoleOrder_and_multiplicity_quot_of_isRegular {R A M : Type*}
    [CommRing R] [IsArtinianRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
    [GradedAlgebra 𝒜] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    [Module.Finite A M] {s : ℕ} (x : Fin s → A) (hx_hom : ∀ i, x i ∈ 𝒜 1)
    (hx_gen : Algebra.adjoin R (Set.range x) = ⊤)
    {r : ℕ} (f : Fin r → A) (δ : Fin r → ℕ)
    (hf_hom : ∀ j, f j ∈ 𝒜 (δ j))
    (hreg : RingTheory.Sequence.IsRegular M (List.ofFn f)) :
    r ≤ hilbertPoleOrder (poincareSeries R ℳ) ∧
      hilbertPoleOrder
            (poincareSeries R
              (homogQuotPiece ℳ (Ideal.ofList (List.ofFn f) • (⊤ : Submodule A M)))) +
          r = hilbertPoleOrder (poincareSeries R ℳ) ∧
        hilbertMultiplicity
            (poincareSeries R
              (homogQuotPiece ℳ (Ideal.ofList (List.ofFn f) • (⊤ : Submodule A M)))) =
          (∏ j : Fin r, δ j) * hilbertMultiplicity (poincareSeries R ℳ) := by
  have hfor : List.Forall₂ (fun a d => a ∈ 𝒜 d) (List.ofFn f) (List.ofFn δ) :=
    List.forall₂_iff_get.mpr ⟨by simp only [List.length_ofFn], fun i _ _ => by
      simp only [List.get_eq_getElem, List.getElem_ofFn]; exact hf_hom _⟩
  simpa only [List.length_ofFn, List.prod_ofFn] using
    hilbertPoleOrder_and_multiplicity_quot_list_of_isRegular 𝒜 ℳ x hx_hom hx_gen
      (List.ofFn f) (List.ofFn δ) hfor hreg

private lemma length_homogeneousSubmodule (R : Type*) [CommRing R] (p q : ℕ) :
    Module.length R (MvPolynomial.homogeneousSubmodule (Fin p) R q) =
      ENat.card {f : Fin p →₀ ℕ | f.degree = q} * Module.length R R := by
  rw [(LinearEquiv.ofEq _ _ (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported (Fin p) R q)
    ≪≫ₗ AddMonoidAlgebra.supportedEquivFinsupp _).length_eq, Module.length_finsupp]

private lemma poincareSeries_mvPolynomial_succ (R : Type*) [CommRing R] [IsArtinianRing R] (m : ℕ) :
    (1 - PowerSeries.X) * poincareSeries R (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) =
      poincareSeries R (MvPolynomial.homogeneousSubmodule (Fin m) R) := by
  have hcons (y : ℕ) (s : Fin m →₀ ℕ) : (Finsupp.cons y s).degree = y + s.degree := by
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  have hdec (f : Fin (m + 1) →₀ ℕ) : f 0 + f.tail.degree = f.degree :=
    (hcons (f 0) f.tail).symm.trans (congrArg Finsupp.degree (Finsupp.cons_tail f))
  ext n
  cases n with
  | zero =>
    let (p : ℕ) : Unique {f : Fin p →₀ ℕ | f.degree = 0} := ⟨⟨0, by simp⟩, fun ⟨f, hf⟩ =>
      Subtype.ext (Finsupp.ext fun i => Finset.sum_eq_zero_iff.mp
        (by rw [← Finsupp.degree_eq_sum]; exact hf) i (Finset.mem_univ i))⟩
    simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      PowerSeries.constantCoeff_X, zero_mul, sub_zero, poincareSeries_coeff, gradedLength_eq,
      length_homogeneousSubmodule, ENat.card_eq_coe_fintype_card, Fintype.card_unique, Nat.cast_one]
  | succ k =>
    let e : {f : Fin (m + 1) →₀ ℕ | f.degree = k + 1} ≃
        {f : Fin (m + 1) →₀ ℕ | f.degree = k} ⊕ {s : Fin m →₀ ℕ | s.degree = k + 1} :=
      { toFun := fun ⟨f, hf⟩ => if h0 : f 0 = 0 then
            Sum.inr ⟨f.tail, ((zero_add _).symm.trans (h0 ▸ hdec f)).trans hf⟩
          else Sum.inl ⟨Finsupp.cons (f 0 - 1) f.tail, (hcons _ _).trans
            ((Nat.sub_add_comm (Nat.one_le_iff_ne_zero.mpr h0)).symm.trans
              (congrArg (· - 1) ((hdec f).trans hf)))⟩
        invFun := Sum.elim
          (fun ⟨f, hf⟩ => ⟨Finsupp.cons (f 0 + 1) f.tail, (hcons _ _).trans
            ((add_right_comm _ 1 _).trans (congrArg (· + 1) ((hdec f).trans hf)))⟩)
          (fun ⟨s, hs⟩ => ⟨Finsupp.cons 0 s, (hcons 0 s).trans ((zero_add _).trans hs)⟩)
        left_inv := fun ⟨f, _⟩ => Subtype.ext (by
          dsimp only
          split_ifs with h0
          · dsimp only [Sum.elim_inr]
            rw [← h0, Finsupp.cons_tail]
          · simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)])
        right_inv := Sum.rec (fun ⟨f, _⟩ => congrArg Sum.inl (Subtype.ext (by simp)))
          (fun ⟨s, _⟩ => congrArg Sum.inr (Subtype.ext (by simp))) }
    have hfin (p q : ℕ) : Module.length R (MvPolynomial.homogeneousSubmodule (Fin p) R q) ≠ ⊤ :=
      have : Module.Finite R (MvPolynomial.homogeneousSubmodule (Fin p) R q) :=
        Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg _ R q)
      Module.length_ne_top
    have hto : gradedLength R (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) (k + 1) =
        gradedLength R (MvPolynomial.homogeneousSubmodule (Fin (m + 1)) R) k +
          gradedLength R (MvPolynomial.homogeneousSubmodule (Fin m) R) (k + 1) := by
      rw [gradedLength_eq, gradedLength_eq, gradedLength_eq, ← ENat.toNat_add (hfin (m + 1) k)
        (hfin m (k + 1)), length_homogeneousSubmodule, ENat.card_congr e, ENat.card_sum, add_mul,
        ← length_homogeneousSubmodule, ← length_homogeneousSubmodule]
    rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, poincareSeries_coeff,
      poincareSeries_coeff, poincareSeries_coeff, hto, Nat.cast_add]
    omega

/-- The Poincaré series of `R[X_0, ..., X_{m-1}]` satisfies
`(1 - X)^m * P(R[X_0, ..., X_{m-1}], X) = ℓ_R(R)`. -/
theorem poincareSeries_mvPolynomial (R : Type*) [CommRing R] [IsArtinianRing R] (m : ℕ) :
    (1 - PowerSeries.X) ^ m *
        poincareSeries R (MvPolynomial.homogeneousSubmodule (Fin m) R) =
      (Polynomial.C ((Module.length R R).toNat : ℤ) : PowerSeries ℤ) := by
  induction m with
  | zero =>
    rw [pow_zero, one_mul]
    ext n
    simp only [poincareSeries_coeff, Polynomial.coeff_coe, Polynomial.coeff_C, gradedLength_eq,
      length_homogeneousSubmodule]
    split_ifs with hn
    · have : Unique {f : Fin 0 →₀ ℕ | f.degree = n} :=
        ⟨⟨0, by simp [hn]⟩, fun ⟨f, _⟩ => Subtype.ext (Subsingleton.elim f 0)⟩
      simp
    · have : IsEmpty {f : Fin 0 →₀ ℕ | f.degree = n} :=
        ⟨fun ⟨f, hf⟩ => hn (by simpa [Subsingleton.elim f 0] using Eq.symm hf)⟩
      simp
  | succ m ih => rw [pow_succ, mul_assoc, poincareSeries_mvPolynomial_succ, ih]

/-- For a rational graded module whose Poincaré series has pole order `0`, the total `R`-module
length equals `hilbertMultiplicity (poincareSeries R ℳ)`. -/
theorem length_eq_hilbertMultiplicity_of_poleOrder_zero {R M : Type*} [Ring R]
    [AddCommGroup M] [Module R M]
    (ℳ : ℕ → Submodule R M) [DirectSum.Decomposition ℳ]
    (hfin : ∀ n, Module.length R (ℳ n) ≠ ⊤)
    (hzero : hilbertPoleOrder (poincareSeries R ℳ) = 0)
    (hrat : ∃ (s : ℕ) (f : Polynomial ℤ),
      (1 - PowerSeries.X) ^ s * poincareSeries R ℳ = (f : PowerSeries ℤ)) :
    Module.length R M = (hilbertMultiplicity (poincareSeries R ℳ) : ℕ∞) := by
  classical
  let P := poincareSeries R ℳ
  let g := hilbertNumerator P
  obtain ⟨hdg, _⟩ := hilbertPoleOrder_spec hrat
  rw [show hilbertPoleOrder P = 0 from hzero, pow_zero, one_mul] at hdg
  set N : ℕ := g.natDegree + 1
  have hsub : ∀ n ≥ N, Subsingleton (ℳ n) := fun n hn => by
    have hcoeff : (gradedLength R ℳ n : ℤ) = 0 := by
      rw [← poincareSeries_coeff R ℳ n, hdg, Polynomial.coeff_coe]
      exact_mod_cast Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hn)
    have hlen0 : Module.length R (ℳ n) = 0 := by
      rw [← ENat.natCast_toNat (hfin n), show (Module.length R (ℳ n)).toNat = 0 from by
        rw [gradedLength_eq] at hcoeff; exact_mod_cast hcoeff, Nat.cast_zero]
    exact Module.length_eq_zero_iff.mp hlen0
  let eqv₁ : M ≃ₗ[R] ⨁ n : ℕ, ℳ n := DirectSum.decomposeLinearEquiv ℳ
  let eqv₂ : (⨁ n : ℕ, ℳ n) ≃ₗ[R] ((i : Fin N) → ℳ i.val) :=
    { toFun := fun x i => x i.val
      invFun := fun f => ∑ i : Fin N, DirectSum.lof R ℕ (fun n => ℳ n) i.val (f i)
      map_add' := fun x y => funext fun i => rfl
      map_smul' := fun r x => funext fun i => rfl
      left_inv := fun x => DirectSum.ext fun k => by
        rw [DirectSum.sum_apply]
        by_cases hk : k < N
        · rw [Finset.sum_eq_single ⟨k, hk⟩
            (fun i _ hik => by
              rw [DirectSum.lof_eq_of]
              exact DirectSum.of_eq_of_ne _ _ _ (fun h => hik (Fin.ext h.symm)))
            (fun h => absurd (Finset.mem_univ _) h)]
          simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same]
        · have := hsub k (Nat.le_of_not_lt hk)
          exact Subsingleton.elim _ _
      right_inv := fun f => funext fun j => by
        dsimp only
        rw [DirectSum.sum_apply, Finset.sum_eq_single j
          (fun i _ hij => by
            rw [DirectSum.lof_eq_of]
            exact DirectSum.of_eq_of_ne _ _ _ (fun h => hij (Fin.ext h.symm)))
          (fun h => absurd (Finset.mem_univ _) h)]
        simp only [DirectSum.lof_eq_of, DirectSum.of_eq_same] }
  have hlenM : Module.length R M = ((∑ i : Fin N, gradedLength R ℳ i.val : ℕ) : ℕ∞) := by
    rw [(eqv₁.trans eqv₂).length_eq, Module.length_pi_of_fintype, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gradedLength_eq, ENat.natCast_toNat (hfin i.val)]
  have hev : (hilbertMultiplicity P : ℤ) = ∑ i : Fin N, (gradedLength R ℳ i.val : ℤ) := by
    rw [hilbertMultiplicity_cast_eq (poincareSeries_coeff_nonneg R ℳ),
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_self g.natDegree), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [one_pow, mul_one, ← Polynomial.coeff_coe]
    rw [← hdg, poincareSeries_coeff]
  have hnat : hilbertMultiplicity P = ∑ i : Fin N, gradedLength R ℳ i.val := by
    exact_mod_cast hev
  rw [hlenM, hnat]

/-- Algebraic polynomial regular-sequence multiplicity scaling step after `[Hartshorne1977]` and
`[AtiyahMacdonald1969]` (not the geometric intersection-multiplicity Bézout theorem): over a field
`K`, for any homogeneous regular sequence `f_0, ..., f_{r-1}` in `K[X_0, ..., X_{m-1}]` of degrees
`δ_j` (positivity `0 < δ_j` follows automatically from regularity), `r ≤ m`, the quotient has pole
order `m - r` and multiplicity `∏ j, δ_j` (see `length_and_finrank_mvPolynomial_quot_of_isRegular`
for the zero-dimensional `r = m` length and dimension identity). -/
theorem hilbertPoleOrder_and_multiplicity_mvPolynomial_quot_of_isRegular
    (K : Type*) [Field K] {m r : ℕ}
    (f : Fin r → MvPolynomial (Fin m) K) (δ : Fin r → ℕ)
    (hf_hom : ∀ j, f j ∈ MvPolynomial.homogeneousSubmodule (Fin m) K (δ j))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin m) K) (List.ofFn f)) :
    r ≤ m ∧
      hilbertPoleOrder (poincareSeries K (homogQuotPiece
        (MvPolynomial.homogeneousSubmodule (Fin m) K)
        (Ideal.ofList (List.ofFn f) • (⊤ : Submodule (MvPolynomial (Fin m) K)
          (MvPolynomial (Fin m) K))))) = m - r ∧
      hilbertMultiplicity (poincareSeries K (homogQuotPiece
        (MvPolynomial.homogeneousSubmodule (Fin m) K)
        (Ideal.ofList (List.ofFn f) • (⊤ : Submodule (MvPolynomial (Fin m) K)
          (MvPolynomial (Fin m) K))))) = ∏ j : Fin r, δ j := by
  let A := MvPolynomial (Fin m) K
  let : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin m) K) := MvPolynomial.gradedAlgebra
  let x : Fin m → A := MvPolynomial.X
  have hx_hom : ∀ i : Fin m, x i ∈ MvPolynomial.homogeneousSubmodule (Fin m) K 1 :=
    fun i => MvPolynomial.isHomogeneous_X K i
  have hx_gen : Algebra.adjoin K (Set.range x) = ⊤ := MvPolynomial.adjoin_range_X
  have : Module.Finite A A := inferInstance
  have hbase := poincareSeries_mvPolynomial K m
  have hlenK : (Module.length K K).toNat = 1 := by
    rw [Module.length_eq_one, ENat.toNat_one]
  rw [hlenK, Nat.cast_one, map_one] at hbase
  obtain ⟨hd_base, hg_base⟩ := eq_hilbertPoleOrder_and_numerator hbase
    (Or.inr (by rw [Polynomial.eval_one]; exact one_ne_zero))
  have hm_eq :
      hilbertMultiplicity (poincareSeries K (MvPolynomial.homogeneousSubmodule (Fin m) K)) = 1 := by
    dsimp only [hilbertMultiplicity]
    simp only [hg_base, Polynomial.eval_one, Int.natAbs_one]
  have hci := hilbertPoleOrder_and_multiplicity_quot_of_isRegular
    (MvPolynomial.homogeneousSubmodule (Fin m) K)
    (MvPolynomial.homogeneousSubmodule (Fin m) K) x hx_hom hx_gen f δ hf_hom hreg
  rw [hd_base, hm_eq, mul_one] at hci
  exact ⟨hci.1, by omega, hci.2.2⟩

/-- Zero-dimensional algebraic regular-sequence quotient corollary (`r = m`) of
`hilbertPoleOrder_and_multiplicity_mvPolynomial_quot_of_isRegular` (algebraic degree-product step,
not the geometric intersection-multiplicity Bézout theorem): for a homogeneous regular sequence of
length `m` in `K[X_0, ..., X_{m-1}]` of degrees `δ_j`, the quotient has `K`-length and
`K`-vector-space dimension `∏ j, δ_j`. -/
theorem length_and_finrank_mvPolynomial_quot_of_isRegular (K : Type*) [Field K] {m : ℕ}
    (f : Fin m → MvPolynomial (Fin m) K) (δ : Fin m → ℕ)
    (hf_hom : ∀ j, f j ∈ MvPolynomial.homogeneousSubmodule (Fin m) K (δ j))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin m) K) (List.ofFn f)) :
    Module.length K (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range f)) =
        (∏ j : Fin m, δ j : ℕ∞) ∧
      Module.finrank K (MvPolynomial (Fin m) K ⧸ Ideal.span (Set.range f)) = ∏ j : Fin m, δ j := by
  let A := MvPolynomial (Fin m) K
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin m) K
  let : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  let I : Ideal A := Ideal.ofList (List.ofFn f)
  let N : Submodule A A := I • (⊤ : Submodule A A)
  have hNI : N = I := by dsimp only [N]; rw [smul_eq_mul, Ideal.mul_top]
  have hspan : I = Ideal.span (Set.range f) := by
    simp only [I, Ideal.ofList, List.mem_ofFn]; congr 1
  have hI_hom : I.IsHomogeneous 𝒜 :=
    hspan ▸ Ideal.homogeneous_span 𝒜 (Set.range f) (fun _ ⟨j, hj⟩ => hj ▸ ⟨δ j, hf_hom j⟩)
  have hN_hom : N.IsHomogeneous 𝒜 := hNI ▸ hI_hom
  let : DirectSum.Decomposition (homogQuotPiece 𝒜 N) := decompositionHomogQuot 𝒜 N hN_hom
  have : Module.Finite A (A ⧸ N) := Module.Finite.quotient A N
  have hfin : ∀ n, Module.length K (homogQuotPiece 𝒜 N n) ≠ ⊤ :=
    length_gradedPiece_ne_top 𝒜 (homogQuotPiece 𝒜 N) MvPolynomial.X (fun _ => 1)
      (fun _ => Nat.zero_lt_one) (fun i => MvPolynomial.isHomogeneous_X K i)
      MvPolynomial.adjoin_range_X
  obtain ⟨f_serre, hf_serre⟩ := hilbert_serre_poincareSeries 𝒜 (homogQuotPiece 𝒜 N)
    MvPolynomial.X (fun _ => 1) (fun _ => Nat.zero_lt_one)
    (fun i => MvPolynomial.isHomogeneous_X K i) MvPolynomial.adjoin_range_X
  simp only [pow_one, Finset.prod_const, Finset.card_fin] at hf_serre
  obtain ⟨_, hpole, hmult⟩ :=
    hilbertPoleOrder_and_multiplicity_mvPolynomial_quot_of_isRegular K f δ hf_hom hreg
  rw [Nat.sub_self] at hpole
  have hlen : Module.length K (A ⧸ N) = ((∏ j : Fin m, δ j : ℕ) : ℕ∞) := by
    rw [length_eq_hilbertMultiplicity_of_poleOrder_zero (homogQuotPiece 𝒜 N) hfin hpole
      ⟨m, f_serre, hf_serre.symm⟩, hmult]
  have hlen_ne : Module.length K (A ⧸ N) ≠ ⊤ := by rw [hlen]; exact ENat.natCast_ne_top _
  have : IsNoetherian K (A ⧸ N) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hlen_ne)).1
  have : Module.Finite K (A ⧸ N) := Module.IsNoetherian.finite K (A ⧸ N)
  have hfinrank : Module.finrank K (A ⧸ N) = ∏ j : Fin m, δ j := by
    exact_mod_cast (Module.length_eq_finrank K (A ⧸ N)).symm.trans hlen
  let eqv : (A ⧸ N) ≃ₗ[K] (A ⧸ Ideal.span (Set.range f)) :=
    (Submodule.quotEquivOfEq N (Ideal.span (Set.range f)) (hNI.trans hspan)).restrictScalars K
  rw [← eqv.length_eq, ← eqv.finrank_eq]
  exact ⟨hlen.trans (Nat.cast_prod δ Finset.univ), hfinrank⟩

end RegularSequenceDegree

section Witnesses

private example :
    hilbertPoleOrder (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 0) ℚ)) = 0 ∧
      hilbertMultiplicity (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 0) ℚ)) = 1 ∧
      gradedHilbertPoly (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 0) ℚ)) = 0 := by
  have h : poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 0) ℚ) =
      (Polynomial.C (1 : ℤ) : PowerSeries ℤ) := by
    have h0 := poincareSeries_mvPolynomial ℚ 0
    rw [pow_zero, one_mul, Module.length_eq_finrank, Module.finrank_self, Nat.cast_one,
      ENat.toNat_one, Int.ofNat_one] at h0
    exact h0
  obtain ⟨hd, hg⟩ := eq_hilbertPoleOrder_and_numerator (d := 0) (g := Polynomial.C 1)
    (by simpa only [pow_zero, one_mul] using h) (Or.inl rfl)
  have hmult : (hilbertMultiplicity
      (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 0) ℚ)) : ℤ) = 1 := by
    rw [hilbertMultiplicity_cast_eq (poincareSeries_coeff_nonneg ℚ _), hg, Polynomial.eval_C]
  exact ⟨hd, by exact_mod_cast hmult, gradedHilbertPoly_eq_zero_of_poleOrder_zero hd⟩

private example :
    hilbertPoleOrder (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)) = 2 ∧
      hilbertMultiplicity (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)) = 1 := by
  have h : (1 - PowerSeries.X) ^ 2 *
      poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ) =
      (Polynomial.C (1 : ℤ) : PowerSeries ℤ) := by
    have h0 := poincareSeries_mvPolynomial ℚ 2
    rw [Module.length_eq_finrank, Module.finrank_self, Nat.cast_one,
      ENat.toNat_one, Int.ofNat_one] at h0
    exact h0
  obtain ⟨hd, hg⟩ := eq_hilbertPoleOrder_and_numerator h (by simp)
  have hmult : (hilbertMultiplicity
      (poincareSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 2) ℚ)) : ℤ) = 1 := by
    rw [hilbertMultiplicity_cast_eq (poincareSeries_coeff_nonneg ℚ _), hg, Polynomial.eval_C]
  exact ⟨hd, by exact_mod_cast hmult⟩

private example :
    hilbertPoleOrder (poincareSeries ℚ (homogQuotPiece
        (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ)
        (((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ 3) •
          (⊤ : Submodule (MvPolynomial (Fin 1) ℚ) (MvPolynomial (Fin 1) ℚ))))) = 0 ∧
      hilbertMultiplicity (poincareSeries ℚ (homogQuotPiece
        (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ)
        (((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ 3) •
          (⊤ : Submodule (MvPolynomial (Fin 1) ℚ) (MvPolynomial (Fin 1) ℚ))))) = 3 := by
  let A := MvPolynomial (Fin 1) ℚ
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 1) ℚ
  let f : A := MvPolynomial.X 0 ^ 3
  let : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  have hf_hom : f ∈ 𝒜 3 := by
    dsimp only [𝒜]
    rw [MvPolynomial.mem_homogeneousSubmodule]
    simpa only [f, one_mul] using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 1)).pow 3
  have hreg : IsSMulRegular A f := fun a b hab =>
    mul_left_cancel₀ (pow_ne_zero 3 (MvPolynomial.X_ne_zero (0 : Fin 1))) hab
  obtain ⟨_, hquot_d, hquot_e⟩ :=
    hilbertPoleOrder_and_multiplicity_quot_smul_of_isSMulRegular 𝒜 𝒜
      (fun i => MvPolynomial.X i) (fun i => MvPolynomial.isHomogeneous_X ℚ i)
      MvPolynomial.adjoin_range_X (by omega) hf_hom hreg
  have hp : (1 - PowerSeries.X) * poincareSeries ℚ 𝒜 = (Polynomial.C (1 : ℤ) : PowerSeries ℤ) := by
    have hp0 := poincareSeries_mvPolynomial ℚ 1
    rw [pow_one, Module.length_eq_finrank, Module.finrank_self, Nat.cast_one,
      ENat.toNat_one, Int.ofNat_one] at hp0
    exact hp0
  obtain ⟨hd, hg⟩ := eq_hilbertPoleOrder_and_numerator (d := 1) (g := Polynomial.C 1)
    (by simpa only [pow_one] using hp) (by simp)
  have he : hilbertMultiplicity (poincareSeries ℚ 𝒜) = 1 := by
    have hcast : (hilbertMultiplicity (poincareSeries ℚ 𝒜) : ℤ) = 1 := by
      rw [hilbertMultiplicity_cast_eq (poincareSeries_coeff_nonneg ℚ 𝒜), hg, Polynomial.eval_C]
    exact_mod_cast hcast
  exact ⟨hquot_d.trans (by rw [hd]), hquot_e.trans (by rw [he, mul_one])⟩

end Witnesses

end Cslib.ForMathlib.AlgebraicGeometry.HilbertSamuel
