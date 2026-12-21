/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Kakeya.MultiplicityMethod.KakeyaAndMergers
public import CslibFrontier.Init
public import Mathlib.Algebra.CharP.Basic

import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Finite-Field Kakeya Constructions, Two-Sided Bounds, Curve Mergers, and Nikodym Sets

Building directly atop `CslibFrontier/Foundations/Combinatorics/Kakeya/MultiplicityMethod.lean`
(`VanishesToOrder`, `IsKakeyaSet`, `lagrangeCurveMerger`, `card_kakeya_ge_dkss`, and
`card_curveKakeya_ge_dkss`), this module establishes:

1. **Characteristic-free polynomial-curve Bézout lemma and monic degree-`s` curve Kakeya**
   (`aeval_curve_eq_zero_of_vanishesToOrder`, `IsMonicCurveKakeya`, `monicCurveKakeya_card_bound`),
   extending Dvir–Kopparty–Saraf–Sudan (2013).
2. **Explicit finite-field Kakeya upper-bound constructions in all characteristics**
   (`oddKakeyaSet`, `isKakeyaSet_and_card_oddKakeyaSet` following Saraf–Sudan (2008);
   `charTwoKakeyaSet`, `isKakeyaSet_and_card_charTwoKakeyaSet`, and exact planar
   `exists_isKakeyaSet_dim_two_charTwo` following Blokhuis–Mazzocca (2008) and
   Kopparty–Lev–Saraf–Sudan (2011)), combined with `card_kakeya_ge_dkss` into the unified
   all-finite-field two-sided Kakeya pincer `exists_isKakeyaSet_all_fields_card_le`.
3. **Unrestricted-`|A|` Lagrange curve merger, multiplicity-method Nikodym, and `d`-erasure line
   condenser** (`dkss_lagrangeCurveMerger_all_card_bound` following Dvir–Wigderson (2011) and
   Dvir–Kopparty–Saraf–Sudan (2013), `IsNikodym`, `nikodym_card_bound`, and
   `corrupted_line_condenser_card_bound` following Dvir–Kopparty–Saraf–Sudan (2013)).

## Main definitions

* `Cslib.FiniteFieldKakeya.IsMonicCurveKakeya`: monic degree-`s` curve Kakeya set predicate.
* `Cslib.FiniteFieldKakeya.oddKakeyaSet`: Saraf–Sudan odd-characteristic Kakeya construction.
* `Cslib.FiniteFieldKakeya.charTwoKakeyaSet`: staggered Artin–Schreier char-`2` Kakeya set.
* `Cslib.FiniteFieldKakeya.IsNikodym`: finite-field Nikodym set predicate.

## Main results

* `Cslib.FiniteFieldKakeya.aeval_curve_eq_zero_of_vanishesToOrder`: curve multiplicity Bézout.
* `Cslib.FiniteFieldKakeya.monicCurveKakeya_card_bound`: degree-`s` curve Kakeya lower bound.
* `Cslib.FiniteFieldKakeya.isKakeyaSet_and_card_oddKakeyaSet`: odd-char Kakeya upper bound.
* `Cslib.FiniteFieldKakeya.isKakeyaSet_and_card_charTwoKakeyaSet`,
  `Cslib.FiniteFieldKakeya.exists_isKakeyaSet_dim_two_charTwo`: char-`2` Kakeya upper bounds.
* `Cslib.FiniteFieldKakeya.exists_isKakeyaSet_all_fields_card_le`: unified two-sided pincer.
* `Cslib.FiniteFieldKakeya.dkss_lagrangeCurveMerger_all_card_bound`: unrestricted curve merger.
* `Cslib.FiniteFieldKakeya.nikodym_card_bound`: multiplicity-method `(q / 2) ^ n` Nikodym bound.
* `Cslib.FiniteFieldKakeya.corrupted_line_condenser_card_bound`: `d`-erasure line condenser.
-/

public section

namespace Cslib.FiniteFieldKakeya

open Cslib.Combinatorics.Kakeya Finset MvPolynomial
open scoped BigOperators

/-! ### 1. Curve multiplicity Bézout lemma and monic degree-`s` curve Kakeya -/

private theorem sum_multiset_count_le_card {α : Type*} [DecidableEq α]
    (s : Finset α) (M : Multiset α) :
    ∑ a ∈ s, M.count a ≤ M.card := by
  calc ∑ a ∈ s, M.count a
      = ∑ a ∈ s ∩ M.toFinset, M.count a :=
        (Finset.sum_subset Finset.inter_subset_left fun _ h hs =>
          Multiset.count_eq_zero.mpr
            (by simpa [Finset.mem_inter, h, Multiset.mem_toFinset] using hs)).symm
    _ ≤ ∑ a ∈ M.toFinset, M.count a := Finset.sum_le_sum_of_subset Finset.inter_subset_right
    _ = M.card := Multiset.toFinset_sum_count_eq M

/-- Characteristic-free multiplicity Bézout lemma along a degree-`≤ s` polynomial curve: if `P`
vanishes to order `m` at `γ(t)` for every `t ∈ T` and `s * P.totalDegree < T.card * m`, then
`MvPolynomial.aeval γ P = 0`. -/
theorem aeval_curve_eq_zero_of_vanishesToOrder {σ R : Type*} [CommRing R] [IsDomain R]
    (P : MvPolynomial σ R) (γ : σ → Polynomial R) {s m : ℕ}
    (hγ : ∀ i, (γ i).natDegree ≤ s) (T : Finset R)
    (hvan : ∀ t ∈ T, VanishesToOrder P (fun i => (γ i).eval t) m)
    (hlt : s * P.totalDegree < T.card * m) :
    MvPolynomial.aeval γ P = 0 := by
  classical
  by_contra hg
  have hcard : T.card * m ≤ (MvPolynomial.aeval γ P).natDegree := by
    calc T.card * m = ∑ _t ∈ T, m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ t ∈ T, (MvPolynomial.aeval γ P).roots.count t := Finset.sum_le_sum fun t ht => by
          rw [Polynomial.count_roots, Polynomial.le_rootMultiplicity_iff hg]
          exact pow_X_sub_C_dvd_aeval_of_vanishesToOrder P γ t (hvan t ht)
      _ ≤ (MvPolynomial.aeval γ P).roots.card := sum_multiset_count_le_card T _
      _ ≤ (MvPolynomial.aeval γ P).natDegree := Polynomial.card_roots' _
  have hdeg := MvPolynomial.natDegree_aeval_le_mul hγ P
  nlinarith

/-- Monic degree-`s` curve Kakeya set: contains a curve `t ^ s • v + ∑_{j < s} t ^ j • c j` for
every nonzero direction `v`. -/
@[expose] def IsMonicCurveKakeya {F : Type*} [Field F] {n : ℕ} (s : ℕ)
    (K : Finset (Fin n → F)) : Prop :=
  ∀ v : Fin n → F, v ≠ 0 → ∃ c : Fin s → Fin n → F,
    ∀ t : F, t ^ s • v + (∑ j : Fin s, t ^ j.val • c j) ∈ K

private theorem coeff_mul_of_natDegree_le {R : Type*} [CommSemiring R]
    {p q : Polynomial R} {a b : ℕ} (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    rcases lt_or_ge a i with hi | hi
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by grind)), mul_zero]
  · exact fun h => absurd (Finset.mem_antidiagonal.mpr rfl : (a, b) ∈ Finset.antidiagonal (a + b)) h

private theorem coeff_pow_of_natDegree_le {R : Type*} [CommSemiring R]
    (p : Polynomial R) {s : ℕ} (hp : p.natDegree ≤ s) (k : ℕ) :
    (p ^ k).coeff (s * k) = p.coeff s ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ,
      coeff_mul_of_natDegree_le (Polynomial.natDegree_pow_le.trans
        (mul_comm s k ▸ Nat.mul_le_mul_left k hp)) hp, ih]

private theorem natDegree_monicCurve_le {F : Type*} [Field F] {n s : ℕ}
    (v : Fin n → F) (c : Fin s → Fin n → F) (i : Fin n) :
    (Polynomial.C (v i) * Polynomial.X ^ s +
      ∑ j : Fin s, Polynomial.C (c j i) * Polynomial.X ^ j.val).natDegree ≤ s :=
  (Polynomial.natDegree_add_le _ _).trans <| max_le (Polynomial.natDegree_C_mul_X_pow_le _ _) <|
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ =>
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans j.isLt.le

private theorem coeff_aeval_monicCurve_eq_eval_homogeneousComponent {F : Type*} [Field F]
    {n s : ℕ} (hs : 1 ≤ s) (Q : MvPolynomial (Fin n) F) {E : ℕ} (hQ : Q.totalDegree ≤ E)
    (v : Fin n → F) (c : Fin s → Fin n → F) :
    let γ : Fin n → Polynomial F := fun i =>
      Polynomial.C (v i) * Polynomial.X ^ s +
        ∑ j : Fin s, Polynomial.C (c j i) * Polynomial.X ^ j.val
    (MvPolynomial.aeval γ Q).coeff (s * E) =
      MvPolynomial.eval v (MvPolynomial.homogeneousComponent E Q) := by
  intro γ
  have hγ_deg : ∀ i : Fin n, (γ i).natDegree ≤ s := natDegree_monicCurve_le v c
  have hγ_coeff : ∀ i : Fin n, (γ i).coeff s = v i := fun i => by
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl,
      ← Polynomial.lcoeff_apply,
      map_sum, Finset.sum_eq_zero fun j _ => by
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ite_eq_right j.isLt.ne'],
      add_zero]
  have hmon_coeff : ∀ (β : Fin n →₀ ℕ) (r : F),
      (MvPolynomial.aeval γ (MvPolynomial.monomial β r)).coeff (s * β.degree) =
        r * ∏ i ∈ β.support, (v i) ^ β i := fun β r => by
    simp only [MvPolynomial.monomial_eq, Finsupp.prod, map_mul, map_prod, map_pow,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
    congr 1
    have hpow_deg : ∀ i : Fin n, (γ i ^ β i).natDegree ≤ s * β i := fun i =>
      Polynomial.natDegree_pow_le.trans (mul_comm s (β i) ▸ Nat.mul_le_mul_left _ (hγ_deg i))
    change (∏ i ∈ β.support, γ i ^ β i).coeff (s * ∑ i ∈ β.support, β i) = _
    generalize β.support = t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, mul_add,
        coeff_mul_of_natDegree_le (hpow_deg a)
          ((Polynomial.natDegree_prod_le _ _).trans
            ((Finset.sum_le_sum fun i _ => hpow_deg i).trans_eq (Finset.mul_sum t _ s).symm)),
        ih, coeff_pow_of_natDegree_le (γ a) (hγ_deg a) (β a), hγ_coeff a]
  conv_lhs => rw [Q.as_sum]
  rw [map_sum, ← Polynomial.lcoeff_apply, map_sum, MvPolynomial.homogeneousComponent_apply, map_sum,
    ← Finset.sum_filter_add_sum_filter_not Q.support (fun β => β.degree = E)]
  simp only [Polynomial.lcoeff_apply]
  have hzero_low : ∑ β ∈ Q.support.filter (fun β => ¬ β.degree = E),
      (MvPolynomial.aeval γ (MvPolynomial.monomial β (Q.coeff β))).coeff (s * E) = 0 := by
    refine Finset.sum_eq_zero fun β hβ => Polynomial.coeff_eq_zero_of_natDegree_lt ?_
    obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hβ
    have h1 := MvPolynomial.natDegree_aeval_le_mul hγ_deg (MvPolynomial.monomial β (Q.coeff β))
    have h2 : (MvPolynomial.monomial β (Q.coeff β)).totalDegree ≤ β.degree :=
      MvPolynomial.totalDegree_monomial_le β (Q.coeff β)
    have hlt : β.degree < E := lt_of_le_of_ne ((MvPolynomial.le_totalDegree hmem).trans hQ) hne
    nlinarith
  rw [hzero_low, add_zero]
  refine Finset.sum_congr rfl fun β hβ => ?_
  rw [← (Finset.mem_filter.mp hβ).right, hmon_coeff, MvPolynomial.eval_monomial, Finsupp.prod]

private theorem pow_le_mul_pow_of_scaled {A B C n : ℕ}
    (hstep : ∀ k : ℕ, 1 ≤ k → (k * A) ^ n ≤ C * (k * B + n) ^ n) :
    A ^ n ≤ C * B ^ n := by
  have hreal : ∀ k : ℕ, 1 ≤ k → ((A : ℝ) ^ n) ≤ (C : ℝ) * ((B : ℝ) + (n : ℝ) / k) ^ n := by
    intro k hk
    have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h : ((k : ℝ) * A) ^ n ≤ (C : ℝ) * ((k : ℝ) * B + n) ^ n := by exact_mod_cast hstep k hk
    rw [mul_pow, show (k : ℝ) * B + n = k * (B + n / k) by field_simp, mul_pow,
      mul_left_comm] at h
    exact le_of_mul_le_mul_left h (pow_pos hk0 n)
  have htend : Filter.Tendsto (fun k : ℕ => (C : ℝ) * ((B : ℝ) + (n : ℝ) / k) ^ n)
      Filter.atTop (nhds ((C : ℝ) * (B : ℝ) ^ n)) := by
    simpa using ((tendsto_const_nhds.add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).pow n).const_mul (C : ℝ)
  exact_mod_cast ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hreal⟩)

/-- **Monic degree-`s` curve Kakeya lower bound** (extending Dvir–Kopparty–Saraf–Sudan 2013):
for `1 ≤ n` and `1 ≤ s ≤ |F|`, every monic degree-`s` curve Kakeya set `K ⊆ F ^ n` satisfies
`|F| ^ (2 * n) ≤ K.card * ((s + 1) * |F| - s) ^ n`. -/
theorem monicCurveKakeya_card_bound {F : Type*} [Field F] [Fintype F]
    {n s : ℕ} (hn : 1 ≤ n) (hs1 : 1 ≤ s) (hsq : s ≤ Fintype.card F)
    {K : Finset (Fin n → F)} (hK : IsMonicCurveKakeya s K) :
    Fintype.card F ^ (2 * n) ≤ K.card * ((s + 1) * Fintype.card F - s) ^ n := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  rw [pow_mul]
  refine pow_le_mul_pow_of_scaled fun ℓ hℓ => ?_
  set m : ℕ := ((s + 1) * q - s) * ℓ
  set r : ℕ := q * ℓ
  set d : ℕ := q ^ 2 * ℓ - 1
  have hd_add : d + 1 = q ^ 2 * ℓ := Nat.sub_add_cancel (by nlinarith)
  have hrm : r ≤ m := Nat.mul_le_mul_right ℓ (by
    have : q + s ≤ (s + 1) * q := by nlinarith
    omega)
  have hchoose_le : Nat.choose (d + n) n ≤ K.card * Nat.choose (m + n - 1) n := by
    by_contra hlt
    push Not at hlt
    obtain ⟨P, hP_ne, hP_deg, hP_van⟩ := exists_ne_zero_forall_vanishesToOrder hn K hlt
    refine false_of_eval_mvHasseDeriv_homogeneousComponent_eq_zero (r := r) hn hP_ne
      (hP_deg.trans_lt (show d < r * q by dsimp only [r]; nlinarith)) fun α hα hαD v hv => ?_
    obtain ⟨c, hc⟩ := hK v hv
    let γ : Fin n → Polynomial F := fun i =>
      Polynomial.C (v i) * Polynomial.X ^ s +
        ∑ j : Fin s, Polynomial.C (c j i) * Polynomial.X ^ j.val
    have hzero : MvPolynomial.aeval γ (mvHasseDeriv α P) = 0 := by
      refine aeval_curve_eq_zero_of_vanishesToOrder (m := m - α.sum (fun _ k => k))
        (mvHasseDeriv α P) γ (natDegree_monicCurve_le v c) Finset.univ (fun t _ => ?_) ?_
      · convert vanishesToOrder_mvHasseDeriv (hP_van _ (hc t)) α using 1
        ext i
        simp only [γ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum, Pi.add_apply,
          Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_comm _ (t ^ _)]
      · rw [Finset.card_univ]
        refine (Nat.mul_le_mul_left s ((totalDegree_mvHasseDeriv_le α P).trans
          (Nat.sub_le_sub_right hP_deg _))).trans_lt ?_
        set j := α.sum (fun _ k => k)
        change s * (d - j) < q * (m - j)
        rcases lt_or_ge d j with hdj | hjd
        · rw [Nat.sub_eq_zero_of_le hdj.le, mul_zero]
          exact Nat.mul_pos (by omega) (by omega)
        · have hsle : s ≤ (s + 1) * q := by nlinarith
          have hjm : j ≤ m := by omega
          have h1 : 1 ≤ q ^ 2 * ℓ := by nlinarith
          have hjr : j < q * ℓ := hα
          dsimp only [m, d] at hjm hjd ⊢
          zify [hjd, hjm, hsle, h1]
          nlinarith [mul_nonneg (show (0 : ℤ) ≤ q - s by omega)
            (show (0 : ℤ) ≤ q * ℓ - j by omega)]
    have hcoeff := coeff_aeval_monicCurve_eq_eval_homogeneousComponent hs1 (mvHasseDeriv α P)
      (totalDegree_mvHasseDeriv_le α P) v c
    dsimp only at hcoeff
    rw [hzero, Polynomial.coeff_zero, homogeneousComponent_mvHasseDeriv α P hαD] at hcoeff
    exact hcoeff.symm
  have hlhs_le : (ℓ * q ^ 2) ^ n ≤ n.factorial * Nat.choose (d + n) n := by
    rw [show ℓ * q ^ 2 = d + 1 by linarith, ← Nat.ascFactorial_eq_factorial_mul_choose]
    exact Nat.pow_succ_le_ascFactorial (d + 1) n
  have hrhs_le : n.factorial * Nat.choose (m + n - 1) n ≤ (ℓ * ((s + 1) * q - s) + n) ^ n := by
    have hm1 : 1 ≤ m := le_trans (by dsimp only [r]; nlinarith) hrm
    rw [← Nat.ascFactorial_eq_factorial_mul_choose']
    have h1 : m.ascFactorial n ≤ (m + n - 1) ^ n := by
      simpa only [Nat.sub_add_cancel hm1, Nat.sub_add_comm hm1] using
        Nat.ascFactorial_le_pow_add (m - 1) n
    exact h1.trans (Nat.pow_le_pow_left (by simp only [m, mul_comm ℓ]; omega) n)
  calc (ℓ * q ^ 2) ^ n
      ≤ n.factorial * Nat.choose (d + n) n := hlhs_le
    _ ≤ K.card * (n.factorial * Nat.choose (m + n - 1) n) :=
        (Nat.mul_le_mul_left n.factorial hchoose_le).trans_eq (mul_left_comm _ _ _)
    _ ≤ K.card * (ℓ * ((s + 1) * q - s) + n) ^ n := Nat.mul_le_mul_left _ hrhs_le

/-! ### 2. Explicit Kakeya constructions in odd and even characteristic & unified pincer -/

/-- Saraf–Sudan quadratic-residue odd-characteristic Kakeya set (Saraf–Sudan 2008). -/
@[expose] def oddKakeyaSet (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :
    Finset (Fin n → F) :=
  let S : Finset F := univ.image fun a : F => a ^ 2
  let base : Finset (Fin n → F) :=
    (Fintype.piFinset fun _ : Fin (n - 1) => S).image fun y i =>
      if h : i.val < n - 1 then y ⟨i.val, h⟩ else 0
  base ∪ univ.biUnion fun j : Fin n =>
    (univ.erase (0 : F)).biUnion fun t : F =>
      (Fintype.piFinset fun _ : Fin j.val => S).image fun y i =>
        if hlt : i.val < j.val then y ⟨i.val, hlt⟩ - t ^ 2
        else if i.val = j.val then t else 0

private theorem two_ne_zero_of_ringChar_ne_two {F : Type*} [Field F] [Finite F]
    (hchar : ringChar F ≠ 2) : (2 : F) ≠ 0 := fun h2 =>
  (CharP.char_is_prime_or_zero F (ringChar F)).elim
    (fun hp => hchar ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp
      ((ringChar.spec F 2).mp (by simpa using h2))).symm)
    (fun h0 => by
      have : CharP F 0 := h0 ▸ ringChar.charP F
      have := CharP.charP_to_charZero F
      have := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
      exact not_finite F)

private theorem two_mul_card_sq_image {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) :
    2 * (univ.image fun a : F => a ^ 2).card = Fintype.card F + 1 := by
  set S : Finset F := univ.image fun a : F => a ^ 2
  have h0S : (0 : F) ∈ S := mem_image.mpr ⟨0, mem_univ _, by ring⟩
  have hfib : (univ : Finset F).card = ∑ s ∈ S, (univ.filter fun a : F => a ^ 2 = s).card :=
    card_eq_sum_card_fiberwise fun a _ => mem_image.mpr ⟨a, mem_univ _, rfl⟩
  have hfib0 : (univ.filter fun a : F => a ^ 2 = 0).card = 1 :=
    (show univ.filter (fun a : F => a ^ 2 = 0) = {0} by
      ext a
      simp) ▸ card_singleton (0 : F)
  have hfib_nz : ∀ s ∈ S.erase 0, (univ.filter fun a : F => a ^ 2 = s).card = 2 := by
    intro s hs
    obtain ⟨hs0, hsS⟩ := mem_erase.mp hs
    obtain ⟨r, _, rfl⟩ := mem_image.mp hsS
    have hr0 : r ≠ 0 := fun h => hs0 (by simp [h])
    have hr_neg : r ≠ -r := fun h =>
      (mul_eq_zero.mp (by linear_combination h : (2 : F) * r = 0)).elim h2 hr0
    convert card_pair hr_neg
    ext a
    simp [sq_eq_sq_iff_eq_or_eq_neg]
  rw [card_univ, ← add_sum_erase S _ h0S, hfib0, sum_congr rfl hfib_nz, sum_const,
    smul_eq_mul, card_erase_of_mem h0S] at hfib
  have hSpos : 1 ≤ S.card := one_le_card.mpr ⟨0, h0S⟩
  omega

private theorem exists_last_nonzero {F : Type*} [Field F] {n : ℕ}
    {v : Fin n → F} (hv : v ≠ 0) :
    ∃ j : Fin n, v j ≠ 0 ∧ ∀ i : Fin n, j.val < i.val → v i = 0 := by
  classical
  have hne : (univ.filter fun i : Fin n => v i ≠ 0).Nonempty := by
    by_contra h
    exact hv (funext fun i => not_not.mp fun hi => h ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
  refine ⟨_, (mem_filter.mp (max'_mem _ hne)).2, fun i hi => not_not.mp fun hvi => ?_⟩
  exact absurd hi (not_lt.mpr (le_max' _ i (mem_filter.mpr ⟨mem_univ _, hvi⟩)))

private theorem add_smul_apply_normalize {F : Type*} [Field F] {n : ℕ}
    (a v : Fin n → F) {j : Fin n} (hvj : v j ≠ 0) (t : F) (i : Fin n) :
    (a + t • v) i = a i + (t * v j) * ((v j)⁻¹ * v i) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_inv_cancel_left₀ hvj]

/-- **Saraf–Sudan (2008) odd-characteristic Kakeya construction**: `oddKakeyaSet F n` is a Kakeya
set of size at most `2 * ((q + 1) / 2) ^ n + ((q + 1) / 2) ^ (n - 1) - 2`. -/
theorem isKakeyaSet_and_card_oddKakeyaSet (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {n : ℕ} (hn : 1 ≤ n) :
    IsKakeyaSet (oddKakeyaSet F n) ∧
    (oddKakeyaSet F n).card ≤
      2 * ((Fintype.card F + 1) / 2) ^ n + ((Fintype.card F + 1) / 2) ^ (n - 1) - 2 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  set q := Fintype.card F
  set S : Finset F := univ.image fun a : F => a ^ 2
  have h2S : 2 * S.card = q + 1 := two_mul_card_sq_image h2
  have hq : 2 ≤ q := Fintype.one_lt_card
  constructor
  · intro v hv
    obtain ⟨j, hvj, hjmax⟩ := exists_last_nonzero hv
    let w : Fin n → F := fun i => (v j)⁻¹ * v i
    let a : Fin n → F := fun i => if i.val < j.val then ((2 : F)⁻¹ * w i) ^ 2 else 0
    refine ⟨a, fun t => ?_⟩
    set u : F := t * v j
    by_cases hu : u = 0
    · refine mem_union_left _ (mem_image.mpr ⟨fun k : Fin (n - 1) => a ⟨k.val, by omega⟩, ?_, ?_⟩)
      · rw [Fintype.mem_piFinset]
        intro k
        dsimp only [a]
        split_ifs
        · exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
        · exact mem_image.mpr ⟨0, mem_univ _, by ring⟩
      · ext i
        rw [add_smul_apply_normalize a v hvj t i, show t * v j = u from rfl, hu, zero_mul, add_zero]
        split_ifs with hi
        · rfl
        · exact (ite_eq_right (by omega : ¬ i.val < j.val)).symm
    · refine mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ _,
        mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hu, mem_univ _⟩,
          mem_image.mpr ⟨fun k : Fin j.val => (u + (2 : F)⁻¹ * w ⟨k.val, by omega⟩) ^ 2, ?_, ?_⟩⟩⟩)
      · exact Fintype.mem_piFinset.mpr fun k => mem_image.mpr ⟨_, mem_univ _, rfl⟩
      · ext i
        rw [add_smul_apply_normalize a v hvj t i]
        split_ifs with hlt heq
        · simp only [a, hlt, ↓reduceIte, w]
          field_simp [h2]
          ring
        · obtain rfl : i = j := Fin.ext heq
          simp [a, u, inv_mul_cancel₀ hvj]
        · simp [a, show ¬ i < j from hlt, hjmax i (by omega)]
  · set s := S.card
    have hbase : ((Fintype.piFinset fun _ : Fin (n - 1) => S).image fun y (i : Fin n) =>
        if h : i.val < n - 1 then y ⟨i.val, h⟩ else 0).card ≤ s ^ (n - 1) :=
      card_image_le.trans (by rw [Fintype.card_piFinset_const])
    have hbi : (univ.biUnion fun j : Fin n =>
        (univ.erase (0 : F)).biUnion fun t : F =>
          (Fintype.piFinset fun _ : Fin j.val => S).image fun y (i : Fin n) =>
            if hlt : i.val < j.val then y ⟨i.val, hlt⟩ - t ^ 2
            else if i.val = j.val then t else 0).card ≤ 2 * s ^ n - 2 := by
      refine (card_biUnion_le.trans <| Finset.sum_le_sum fun j _ => card_biUnion_le.trans <|
        (Finset.sum_le_sum fun _ _ => card_image_le.trans
          (by rw [Fintype.card_piFinset_const])).trans_eq <| by
          rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]).trans_eq ?_
      rw [Fin.sum_univ_eq_sum_range (fun k => (q - 1) * s ^ k), ← mul_sum]
      have hgeom : (∑ k ∈ range n, (s : ℤ) ^ k) * ((s : ℤ) - 1) = (s : ℤ) ^ n - 1 :=
        geom_sum_mul (s : ℤ) n
      have h1sn : 1 ≤ s ^ n := Nat.one_le_pow n s (by omega)
      zify [show 1 ≤ q by omega, show 2 ≤ 2 * s ^ n by omega]
      have hq1 : (q : ℤ) - 1 = 2 * ((s : ℤ) - 1) := by omega
      rw [hq1]
      linarith
    have h1sn : 1 ≤ s ^ n := Nat.one_le_pow n s (by omega)
    have hScard : s = (q + 1) / 2 := by omega
    calc (oddKakeyaSet F n).card
        ≤ s ^ (n - 1) + (2 * s ^ n - 2) := (card_union_le _ _).trans (Nat.add_le_add hbase hbi)
      _ = 2 * ((q + 1) / 2) ^ n + ((q + 1) / 2) ^ (n - 1) - 2 := by
          rw [← hScard]
          omega

/-- Staggered Artin–Schreier characteristic-`2` Kakeya set (Blokhuis–Mazzocca 2008;
Kopparty–Lev–Saraf–Sudan 2011). -/
@[expose] def charTwoKakeyaSet {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (γ : Fin (Fintype.card F) ≃ F) (n : ℕ) : Finset (Fin n → F) :=
  let q := Fintype.card F
  let H : Finset F := univ.image fun x : F => x ^ 2 + x
  univ.biUnion fun j : Fin n =>
    univ.biUnion fun t : F =>
      (Fintype.piFinset fun i : Fin j.val =>
        let g := γ ⟨i.val % q, Nat.mod_lt _ Fintype.card_pos⟩
        if t = g then univ else H.image fun a => (t + g) ^ 2 * a).image fun y i =>
          if hlt : i.val < j.val then y ⟨i.val, hlt⟩
          else if i.val = j.val then t else 0

private theorem two_eq_zero_of_ringChar_eq_two {F : Type*} [Field F]
    (hchar : ringChar F = 2) : (2 : F) = 0 := by
  simpa using (ringChar.spec F 2).mpr (by rw [hchar])

private theorem two_mul_card_artinSchreier {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) = 0) :
    2 * (univ.image fun x : F => x ^ 2 + x).card = Fintype.card F := by
  set H : Finset F := univ.image fun x : F => x ^ 2 + x
  have hfib : (univ : Finset F).card = ∑ a ∈ H, (univ.filter fun x : F => x ^ 2 + x = a).card :=
    card_eq_sum_card_fiberwise fun x _ => mem_image.mpr ⟨x, mem_univ _, rfl⟩
  have hfib_two : ∀ a ∈ H, (univ.filter fun x : F => x ^ 2 + x = a).card = 2 := by
    intro a ha
    obtain ⟨r, _, rfl⟩ := mem_image.mp ha
    convert card_pair (fun h : r = r + 1 => one_ne_zero (by linear_combination -h))
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun hx => ?_, ?_⟩
    · have hfac : (x - r) * (x - (r + 1)) = 0 := by
        linear_combination hx - (x * r + x - r ^ 2 - r) * h2
      exact (mul_eq_zero.mp hfac).imp sub_eq_zero.mp sub_eq_zero.mp
    · rintro (rfl | rfl)
      · rfl
      · linear_combination (r + 1) * h2
  rw [card_univ, sum_congr rfl hfib_two, sum_const, smul_eq_mul, mul_comm] at hfib
  exact hfib.symm

private theorem isKakeyaSet_charTwoKakeyaSet {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F = 2) (γ : Fin (Fintype.card F) ≃ F) (n : ℕ) :
    IsKakeyaSet (charTwoKakeyaSet γ n) := by
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two hchar
  let q := Fintype.card F
  intro v hv
  obtain ⟨j, hvj, hjmax⟩ := exists_last_nonzero hv
  let w : Fin n → F := fun i => (v j)⁻¹ * v i
  let a : Fin n → F := fun i =>
    if i.val < j.val then w i ^ 2 + γ ⟨i.val % q, Nat.mod_lt _ Fintype.card_pos⟩ * w i else 0
  refine ⟨a, fun t => ?_⟩
  set u : F := t * v j
  refine mem_biUnion.mpr ⟨j, mem_univ _, mem_biUnion.mpr ⟨u, mem_univ _,
    mem_image.mpr ⟨fun k : Fin j.val => (a + t • v) ⟨k.val, by omega⟩, ?_, ?_⟩⟩⟩
  · rw [Fintype.mem_piFinset]
    intro k
    dsimp only
    set g : F := γ ⟨k.val % q, Nat.mod_lt _ Fintype.card_pos⟩
    split_ifs with hug
    · exact mem_univ _
    · have hne : u + g ≠ 0 := fun h0 => hug (by linear_combination h0 - g * h2)
      let x : F := w ⟨k.val, by omega⟩ * (u + g)⁻¹
      refine mem_image.mpr ⟨x ^ 2 + x, mem_image.mpr ⟨x, mem_univ _, rfl⟩, ?_⟩
      rw [add_smul_apply_normalize a v hvj t ⟨k.val, by omega⟩]
      simp only [a, k.isLt, ↓reduceIte, w, x]
      field_simp [hne]
      ring
  · ext i
    split_ifs with hlt heq
    · rfl
    · obtain rfl : i = j := Fin.ext heq
      rw [add_smul_apply_normalize a v hvj t i]
      simp [a, u, inv_mul_cancel₀ hvj]
    · rw [add_smul_apply_normalize a v hvj t i]
      simp [a, show ¬ i < j from hlt, hjmax i (by omega)]

private theorem card_filter_mod_eq {q j r : ℕ} (hq : 0 < q) (hr : r < q) :
    (univ.filter fun i : Fin j => i.val % q = r).card =
      if r < j % q then j / q + 1 else j / q := by
  set cnt := if r < j % q then j / q + 1 else j / q
  have hj_eq : j = j / q * q + j % q := (Nat.div_add_mod' j q).symm
  have hm_lt : j % q < q := Nat.mod_lt j hq
  rw [← card_range cnt]
  refine Finset.card_bij (fun i _ => i.val / q) ?_ ?_ ?_
  · intro i hi
    have hmod : i.val % q = r := (mem_filter.mp hi).2
    have hdiv := Nat.div_add_mod' i.val q
    rw [mem_range]
    dsimp only [cnt]
    split_ifs <;> nlinarith [i.isLt]
  · intro i₁ hi₁ i₂ hi₂ hdiv
    apply Fin.ext
    have h1 := Nat.div_add_mod' i₁.val q
    have h2 := Nat.div_add_mod' i₂.val q
    rw [← h1, ← h2, hdiv, (mem_filter.mp hi₁).2, (mem_filter.mp hi₂).2]
  · intro k hk
    rw [mem_range] at hk
    have hlt : k * q + r < j := by
      dsimp only [cnt] at hk
      split_ifs at hk
      · nlinarith
      · have hle := Nat.mul_le_mul_right q (Nat.succ_le_of_lt hk)
        rw [Nat.succ_mul] at hle
        omega
    refine ⟨⟨k * q + r, hlt⟩, mem_filter.mpr ⟨mem_univ _, by
      simp [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt hr]⟩, ?_⟩
    dsimp only
    rw [mul_comm k q, Nat.mul_add_div hq, Nat.div_eq_of_lt hr, add_zero]

/-- **All-dimension characteristic-`2` Kakeya upper bound** (Kopparty–Lev–Saraf–Sudan 2011;
extending Blokhuis–Mazzocca 2008 to all `n`, including `n > q`): for any enumeration
`γ : Fin (Fintype.card F) ≃ F`, `charTwoKakeyaSet γ n` is a Kakeya set satisfying the staggered
Artin–Schreier cardinality bound. -/
theorem isKakeyaSet_and_card_charTwoKakeyaSet {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F = 2) (γ : Fin (Fintype.card F) ≃ F) (n : ℕ) :
    IsKakeyaSet (charTwoKakeyaSet γ n) ∧
      (charTwoKakeyaSet γ n).card ≤ ∑ j ∈ range n,
        (Fintype.card F + j % Fintype.card F) *
          2 ^ (j / Fintype.card F) * (Fintype.card F / 2) ^ j := by
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two hchar
  let q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have h2H : 2 * (univ.image fun x : F => x ^ 2 + x).card = q := two_mul_card_artinSchreier h2
  refine ⟨isKakeyaSet_charTwoKakeyaSet hchar γ n, ?_⟩
  set H : Finset F := univ.image fun x : F => x ^ 2 + x
  have hbi : (charTwoKakeyaSet γ n).card ≤ ∑ j ∈ range n, ∑ t : F, ∏ i : Fin j,
      (if t = γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ then (univ : Finset F)
       else H.image fun a => (t + γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩) ^ 2 * a).card := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact card_biUnion_le.trans <| Finset.sum_le_sum fun _ _ => card_biUnion_le.trans <|
      Finset.sum_le_sum fun _ _ => card_image_le.trans (by rw [Fintype.card_piFinset])
  refine hbi.trans (Finset.sum_le_sum fun j _ => ?_)
  have hterm : ∀ t : F,
      (∏ i : Fin j,
        (if t = γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ then (univ : Finset F)
         else H.image fun a => (t + γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩) ^ 2 * a).card) =
      2 ^ (if (γ.symm t).val < j % q then j / q + 1 else j / q) * (q / 2) ^ j := fun t => by
    have hfac : ∀ i : Fin j,
        (if t = γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ then (univ : Finset F)
         else H.image fun a => (t + γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩) ^ 2 * a).card =
        (if i.val % q = (γ.symm t).val then 2 else 1) * (q / 2) := fun i => by
      have hiff : t = γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ ↔ i.val % q = (γ.symm t).val :=
        ⟨fun h => by simpa using (congrArg (Fin.val ∘ γ.symm) h).symm,
         fun h => γ.symm_apply_eq.mp (Fin.ext h.symm)⟩
      by_cases ht : t = γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩
      · rw [ite_eq_left ht, ite_eq_left (hiff.mp ht), card_univ]
        omega
      · rw [ite_eq_right ht, ite_eq_right (mt hiff.mpr ht), one_mul]
        have hne : t + γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ ≠ 0 :=
          fun h0 => ht (by linear_combination h0 - γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ * h2)
        rw [card_image_of_injective H fun _ _ hab => mul_left_cancel₀ (pow_ne_zero 2 hne) hab]
        omega
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one,
      card_filter_mod_eq hq_pos (γ.symm t).isLt]
  simp_rw [hterm]
  rw [← Equiv.sum_comp γ]
  simp only [Equiv.symm_apply_apply, apply_ite (fun k => 2 ^ k * (q / 2) ^ j), Finset.sum_ite,
    Finset.sum_const, smul_eq_mul]
  have hlt_card : (univ.filter fun r : Fin q => r.val < j % q).card = j % q := by
    have hm : j % q < q := Nat.mod_lt j hq_pos
    conv_rhs => rw [← card_range (j % q)]
    refine Finset.card_bij (fun r _ => r.val) (fun _ hr => mem_range.mpr (mem_filter.mp hr).2)
      (fun _ _ _ _ h => Fin.ext h) fun k hk =>
      ⟨⟨k, (mem_range.mp hk).trans hm⟩, mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩
  have hge_card : (univ.filter fun r : Fin q => ¬ r.val < j % q).card = q - j % q := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin q))) (·.val < j % q)
    rw [card_univ, Fintype.card_fin, hlt_card] at this
    omega
  rw [hlt_card, hge_card, pow_succ]
  apply le_of_eq
  zify [(Nat.mod_lt j hq_pos).le]
  ring

/-- **Exact planar characteristic-`2` Kakeya set** (Blokhuis–Mazzocca 2008): over any finite field
of characteristic `2`, there exists a Kakeya set `K ⊆ F ^ 2` of exact cardinality
`q * (q + 1) / 2`. -/
theorem exists_isKakeyaSet_dim_two_charTwo (F : Type*) [Field F] [Fintype F]
    (hchar : ringChar F = 2) :
    ∃ K : Finset (Fin 2 → F), IsKakeyaSet K ∧
      K.card = Fintype.card F * (Fintype.card F + 1) / 2 := by
  classical
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two hchar
  set q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have h2H : 2 * (univ.image fun x : F => x ^ 2 + x).card = q := two_mul_card_artinSchreier h2
  set H : Finset F := univ.image fun x : F => x ^ 2 + x
  let e0 : Fin q ≃ F := (Fintype.equivFin F).symm
  let i0 : Fin q := ⟨0, hq_pos⟩
  let γ : Fin q ≃ F := (Equiv.swap i0 (e0.symm 0)).trans e0
  have hγ0 : γ i0 = 0 := by simp [γ]
  refine ⟨charTwoKakeyaSet γ 2, isKakeyaSet_charTwoKakeyaSet hchar γ 2, ?_⟩
  let L0 : Finset (Fin 2 → F) := univ.image fun y : F => ![y, 0]
  let Lnz : Finset (Fin 2 → F) := (univ.erase (0 : F)).biUnion fun t : F =>
    H.image fun a : F => ![t ^ 2 * a, t]
  have hmod0 : (⟨0 % q, Nat.mod_lt _ hq_pos⟩ : Fin q) = i0 := Fin.ext rfl
  have hset_eq : charTwoKakeyaSet γ 2 = L0 ∪ Lnz := by
    ext x
    simp only [charTwoKakeyaSet, mem_biUnion, mem_univ, true_and, mem_image, Fintype.mem_piFinset,
      mem_union, L0, Lnz, mem_erase]
    constructor
    · rintro ⟨j, t, y, hy, rfl⟩
      fin_cases j
      · exact Or.inl ⟨t, funext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)⟩
      · by_cases ht : t = 0
        · subst ht
          exact Or.inl ⟨y 0, funext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)⟩
        · have h0 := hy 0
          rw [show (⟨(0 : Fin 1).val % q, Nat.mod_lt _ hq_pos⟩ : Fin q) = i0 from hmod0,
            hγ0, ite_eq_right ht, add_zero] at h0
          obtain ⟨a, haH, hay⟩ := mem_image.mp h0
          exact Or.inr ⟨t, ⟨ht, trivial⟩, a, haH,
            funext (Fin.forall_fin_two.mpr ⟨by simp [hay], by simp⟩)⟩
    · rintro (⟨y, rfl⟩ | ⟨t, ⟨ht, _⟩, a, haH, rfl⟩)
      · exact ⟨0, y, Fin.elim0, fun i => i.elim0,
          funext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)⟩
      · refine ⟨1, t, fun _ => t ^ 2 * a, fun k => ?_,
          funext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)⟩
        fin_cases k
        dsimp only
        rw [hmod0, hγ0, ite_eq_right ht, add_zero]
        exact mem_image.mpr ⟨a, haH, rfl⟩
  have hdisj : Disjoint L0 Lnz := disjoint_left.mpr fun x hx0 hxnz => by
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx0
    obtain ⟨t, ht, a, _, hEq⟩ := by simpa only [Lnz, mem_biUnion, mem_image] using hxnz
    exact (mem_erase.mp ht).1 (by simpa using congrFun hEq 1)
  have hL0_card : L0.card = q := by
    rw [card_image_of_injective _ fun _ _ h => by simpa using congrFun h 0, card_univ]
  have hLnz_card : Lnz.card = (q - 1) * (q / 2) := by
    rw [card_biUnion fun t₁ _ t₂ _ hne => disjoint_left.mpr fun _ h1 h2 => by
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1
      obtain ⟨_, _, hEq⟩ := mem_image.mp h2
      exact hne (by simpa using (congrFun hEq 1).symm)]
    rw [sum_congr rfl fun t ht => card_image_of_injective H fun _ _ hab =>
      mul_left_cancel₀ (pow_ne_zero 2 (mem_erase.mp ht).1) (by simpa using congrFun hab 0),
      sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul,
      show H.card = q / 2 by omega]
  rw [hset_eq, card_union_of_disjoint hdisj, hL0_card, hLnz_card]
  set h := q / 2
  have hq_2h : q = 2 * h := by omega
  rw [hq_2h, show 2 * h * (2 * h + 1) = 2 * (h * (2 * h + 1)) by ring,
    Nat.mul_div_right _ (by decide : 0 < 2)]
  zify [show 1 ≤ 2 * h by omega]
  ring

private theorem linear_mul_pow_le_succ_pow (q m : ℕ) :
    (q + m + 1) * q ^ m ≤ (q + 1) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc (q + (m + 1) + 1) * q ^ (m + 1)
        = (q + m + 2) * q * q ^ m := by
          rw [pow_succ]
          ring
      _ ≤ (q + 1) * ((q + m + 1) * q ^ m) :=
          mul_assoc (q + 1) _ _ ▸ Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ (q + 1) ^ (m + 2) := (pow_succ' (q + 1) _).symm ▸ Nat.mul_le_mul_left _ ih

/-- **Unified all-finite-field two-sided Kakeya pincer**: over every finite field `F` (odd or even
characteristic) and every `n ≥ 1`, there exists a Kakeya set `K ⊆ F ^ n` simultaneously satisfying
the DKSS lower bound `q ^ (2 * n) ≤ K.card * (2 * q - 1) ^ n` and the uniform upper bound
`(q - 1) * 2 ^ n * K.card ≤ 2 * (q + 1) ^ (n + 1)`. -/
theorem exists_isKakeyaSet_all_fields_card_le (F : Type*) [Field F] [Fintype F]
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ K : Finset (Fin n → F), IsKakeyaSet K ∧
      Fintype.card F ^ (2 * n) ≤ K.card * (2 * Fintype.card F - 1) ^ n ∧
      (Fintype.card F - 1) * 2 ^ n * K.card ≤ 2 * (Fintype.card F + 1) ^ (n + 1) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hlb : ∀ K : Finset (Fin n → F), IsKakeyaSet K → q ^ (2 * n) ≤ K.card * (2 * q - 1) ^ n :=
    fun K hK => by
      have hdkss := card_kakeya_ge_dkss hn hK
      have hden_pos : (0 : ℝ) < (2 * q - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
      rw [show (2 * (q : ℝ) - 1) = ((2 * q - 1 : ℕ) : ℝ) by
          simp [Nat.cast_sub (by omega : 1 ≤ 2 * q)],
        div_pow, div_le_iff₀ (pow_pos hden_pos n), ← pow_mul] at hdkss
      exact_mod_cast (by simpa only [Nat.cast_mul, Nat.cast_pow] using hdkss :
        ((q ^ (2 * n) : ℕ) : ℝ) ≤ ((K.card * (2 * q - 1) ^ n : ℕ) : ℝ))
  by_cases hchar : ringChar F = 2
  · obtain ⟨hK, hKcard⟩ := isKakeyaSet_and_card_charTwoKakeyaSet hchar (Fintype.equivFin F).symm n
    refine ⟨_, hK, hlb _ hK, ?_⟩
    have hq_even : 2 * (q / 2) = q := by
      have := two_mul_card_artinSchreier (two_eq_zero_of_ringChar_eq_two hchar)
      omega
    have h2qq : 2 * q ^ q ≤ (q + 1) ^ q := by
      have h := linear_mul_pow_le_succ_pow q (q - 1)
      rw [show q + (q - 1) + 1 = 2 * q by omega, show q - 1 + 1 = q by omega] at h
      rwa [show 2 * q ^ q = 2 * q * q ^ (q - 1) by
        rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega)]]
    have hterm_le : ∀ j ∈ range n,
        2 ^ n * ((q + j % q) * 2 ^ (j / q) * (q / 2) ^ j) ≤ (q + 1) ^ (j + 1) * 2 ^ (n - j) := by
      intro j hj
      have hj' : j ≤ n := (mem_range.mp hj).le
      have hpart1 : 2 ^ (j / q) * q ^ (j / q * q) ≤ (q + 1) ^ (j / q * q) := by
        rw [mul_comm (j / q) q, pow_mul, pow_mul, ← mul_pow]
        exact Nat.pow_le_pow_left h2qq _
      have hpart2 : (q + j % q) * q ^ (j % q) ≤ (q + 1) ^ (j % q + 1) :=
        (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (linear_mul_pow_le_succ_pow q (j % q))
      have heq : 2 ^ n * ((q + j % q) * 2 ^ (j / q) * (q / 2) ^ j) =
          (2 ^ (j / q) * q ^ (j / q * q)) * ((q + j % q) * q ^ (j % q)) * 2 ^ (n - j) := by
        have h1 : 2 ^ n = 2 ^ (n - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hj']
        have h2 : 2 ^ j * (q / 2) ^ j = q ^ j := by rw [← mul_pow, hq_even]
        have h3 : q ^ j = q ^ (j / q * q) * q ^ (j % q) := by
          rw [← pow_add, Nat.div_add_mod']
        rw [h1]
        linear_combination (q + j % q) * 2 ^ (j / q) * 2 ^ (n - j) * (h2.trans h3)
      rw [heq]
      refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul hpart1 hpart2).trans_eq ?_)
      rw [← pow_add, ← add_assoc, Nat.div_add_mod']
    have htele : (q - 1) * ∑ j ∈ range n, (q + 1) ^ j * 2 ^ (n - 1 - j) ≤ (q + 1) ^ n := by
      have hg := geom_sum₂_mul (q + 1 : ℤ) 2 n
      zify [show 1 ≤ q by omega]
      have h2pos : (0 : ℤ) ≤ 2 ^ n := by positivity
      linarith
    have hfactor : ∑ j ∈ range n, (q + 1) ^ (j + 1) * 2 ^ (n - j) =
        2 * (q + 1) * ∑ j ∈ range n, (q + 1) ^ j * 2 ^ (n - 1 - j) := by
      rw [mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hsub : n - j = (n - 1 - j) + 1 := by
        have := mem_range.mp hj
        omega
      rw [hsub, pow_succ, pow_succ]
      ring
    calc (q - 1) * 2 ^ n * (charTwoKakeyaSet (Fintype.equivFin F).symm n).card
        ≤ (q - 1) * ∑ j ∈ range n, 2 ^ n * ((q + j % q) * 2 ^ (j / q) * (q / 2) ^ j) := by
          rw [mul_assoc, ← mul_sum]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hKcard)
      _ ≤ (q - 1) * ∑ j ∈ range n, (q + 1) ^ (j + 1) * 2 ^ (n - j) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum hterm_le)
      _ = 2 * (q + 1) * ((q - 1) * ∑ j ∈ range n, (q + 1) ^ j * 2 ^ (n - 1 - j)) := by
          rw [hfactor]
          ring
      _ ≤ 2 * (q + 1) ^ (n + 1) := by
          conv_rhs => rw [pow_succ', ← mul_assoc]
          exact Nat.mul_le_mul_left _ htele
  · obtain ⟨hK, hKcard⟩ := isKakeyaSet_and_card_oddKakeyaSet F hchar hn
    refine ⟨oddKakeyaSet F n, hK, hlb _ hK, ?_⟩
    set s := (q + 1) / 2
    have h2s : 2 * s = q + 1 := by
      have := two_mul_card_sq_image (two_ne_zero_of_ringChar_ne_two hchar)
      omega
    have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    have hq1_n : (q + 1) ^ n = (q + 1) * (q + 1) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    calc (q - 1) * 2 ^ n * (oddKakeyaSet F n).card
        ≤ (q - 1) * (2 ^ n * (2 * s ^ n + s ^ (n - 1))) :=
          (Nat.mul_le_mul_left ((q - 1) * 2 ^ n)
            (hKcard.trans (Nat.sub_le _ _))).trans_eq (mul_assoc _ _ _)
      _ = 2 * ((q - 1) * (q + 2)) * (q + 1) ^ (n - 1) := by
          have hpn : 2 ^ n * s ^ n = (q + 1) ^ n := by rw [← mul_pow, h2s]
          have hpnm1 : 2 ^ n * s ^ (n - 1) = 2 * (q + 1) ^ (n - 1) := by
            rw [h2n, mul_assoc, ← mul_pow, h2s]
          linear_combination (q - 1) * (2 * hpn + hpnm1 + 2 * hq1_n)
      _ ≤ 2 * (q + 1) ^ (n + 1) := by
          have hq2 : (q - 1) * (q + 2) ≤ (q + 1) ^ 2 := by
            zify [show 1 ≤ q by omega]
            nlinarith
          have hpow : (q + 1) ^ (n + 1) = (q + 1) ^ 2 * (q + 1) ^ (n - 1) := by
            rw [pow_succ', hq1_n]
            ring
          conv_rhs => rw [hpow, ← mul_assoc]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hq2)

/-! ### 3. Unrestricted Lagrange curve merger, Nikodym, and `d`-erasure condenser -/

/-- **Unrestricted-`|A|` Lagrange curve merger bound** (Dvir–Wigderson 2011;
Dvir–Kopparty–Saraf–Sudan 2013): removes the `q ^ (n - 1) ≤ |A|` and `k - 1 < h` guards from
`card_curveKakeya_ge_dkss` in pure `ℕ` form. -/
theorem dkss_lagrangeCurveMerger_all_card_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k n h : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hhk : k - 1 ≤ h)
    (α : Fin k ↪ F) (E : Finset (Fin k → Fin n → F)) (j₀ : Fin k) (B : Finset (Fin n → F))
    (hhit : ∀ x ∈ E, h ≤ (univ.filter fun t : F => lagrangeCurveMerger α x t ∈ B).card) :
    let A := E.image fun x => x j₀
    (h * A.card) ^ n ≤
      B.card * ((k - 1) * A.card + (h - (k - 1)) * Fintype.card F ^ (n - 1)) ^ n := by
  intro A
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  by_cases hA0 : A.card = 0
  · simp [hA0, zero_pow (by omega : n ≠ 0)]
  · have hB_pos : 1 ≤ B.card := by
      obtain ⟨x, hxE, _⟩ := mem_image.mp (card_pos.mp (Nat.pos_of_ne_zero hA0)).choose_spec
      obtain ⟨t, ht⟩ := card_pos.mp (Nat.lt_of_lt_of_le (by omega) (hhit x hxE))
      exact card_pos.mpr ⟨_, (mem_filter.mp ht).2⟩
    by_cases hsmall : A.card ≤ q ^ (n - 1) ∨ h = k - 1
    · have hbase : h * A.card ≤ (k - 1) * A.card + (h - (k - 1)) * q ^ (n - 1) := by
        rcases hsmall with hAq | rfl
        · rw [show h * A.card = (k - 1) * A.card + (h - (k - 1)) * A.card by
            rw [← add_mul, Nat.add_sub_of_le hhk]]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hAq) _
        · simp
      simpa only [one_mul] using Nat.mul_le_mul hB_pos (Nat.pow_le_pow_left hbase n)
    · push Not at hsmall
      obtain ⟨hAq, hh_ne⟩ := hsmall
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
      have hqnm1_pos : (0 : ℝ) < (q : ℝ) ^ (n - 1) := pow_pos hq_pos (n - 1)
      have hqn : (q : ℝ) ^ n = q * (q : ℝ) ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
      set δ : ℝ := (h : ℝ) / q
      have hδq_eq : δ * q = h := div_mul_cancel₀ _ hq_pos.ne'
      have hdkss := card_curveKakeya_ge_dkss hn hk α j₀
        (div_pos (Nat.cast_pos.mpr (show 0 < h by omega)) hq_pos)
        (by
          rw [hδq_eq]
          have h' : ((k - 1 : ℕ) : ℝ) < h := by exact_mod_cast (show k - 1 < h by omega)
          rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h')
        (by exact_mod_cast hAq.le) fun u hu => by
          obtain ⟨x, hxE, rfl⟩ := mem_image.mp hu
          refine ⟨x, rfl, ?_⟩
          rw [hδq_eq]
          exact_mod_cast hhit x hxE
      dsimp only at hdkss
      set γ : ℝ := (A.card : ℝ) / (q : ℝ) ^ n
      have hnum : γ * δ * (q : ℝ) ^ 2 * (q : ℝ) ^ (n - 1) = ((h * A.card : ℕ) : ℝ) := by
        dsimp only [γ, δ]
        rw [hqn, Nat.cast_mul]
        field_simp [hq_pos.ne', hqnm1_pos.ne']
      have hden_eq : (δ * q + (γ * q - 1) * ((k : ℝ) - 1)) * (q : ℝ) ^ (n - 1) =
          (((k - 1) * A.card + (h - (k - 1)) * q ^ (n - 1) : ℕ) : ℝ) := by
        have hγq : γ * q * (q : ℝ) ^ (n - 1) = A.card := by
          dsimp only [γ]
          rw [hqn]
          field_simp [hq_pos.ne', hqnm1_pos.ne']
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_sub hhk, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        linear_combination (q : ℝ) ^ (n - 1) * hδq_eq + ((k : ℝ) - 1) * hγq
      have hD_pos : 0 < (((k - 1) * A.card + (h - (k - 1)) * q ^ (n - 1) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.add_pos_left (Nat.mul_pos (by omega) (by omega)) _)
      rw [← mul_div_mul_right _ _ hqnm1_pos.ne', hnum, hden_eq,
        div_pow, div_le_iff₀ (pow_pos hD_pos n)] at hdkss
      exact_mod_cast (by simpa only [Nat.cast_mul, Nat.cast_pow] using hdkss :
        (((h * A.card) ^ n : ℕ) : ℝ) ≤
          ((B.card * ((k - 1) * A.card + (h - (k - 1)) * q ^ (n - 1)) ^ n : ℕ) : ℝ))

/-- Finite-field Nikodym predicate: every `x ∈ F ^ n` lies on a punctured affine line contained in
`N`. -/
@[expose] def IsNikodym {F : Type*} [Field F] {n : ℕ} (N : Finset (Fin n → F)) : Prop :=
  ∀ x : Fin n → F, ∃ v : Fin n → F, v ≠ 0 ∧ ∀ t : F, t ≠ 0 → x + t • v ∈ N

/-- **`d`-erasure line condenser lower bound** (following Dvir–Kopparty–Saraf–Sudan 2013,
specializing Curve-Kakeya to lines): if every point `x ∈ F ^ n` lies on a line meeting `B` in at
least `q - d` points (note `v = 0` is permitted, so the condition holds automatically for `x ∈ B`
and constrains `x ∉ B`), then `((q - d) * q) ^ n ≤ B.card * (2 * q - d - 1) ^ n` together with its
`d`-free weakening `(q - d) ^ n ≤ B.card * 2 ^ n`. -/
theorem corrupted_line_condenser_card_bound {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} (hn : 1 ≤ n) (hd : d < Fintype.card F) (B : Finset (Fin n → F))
    (hlines : ∀ x : Fin n → F, ∃ v : Fin n → F,
      Fintype.card F - d ≤ (univ.filter fun t : F => x + t • v ∈ B).card) :
    ((Fintype.card F - d) * Fintype.card F) ^ n ≤
      B.card * (2 * Fintype.card F - d - 1) ^ n ∧
    (Fintype.card F - d) ^ n ≤ B.card * 2 ^ n := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  choose v hv using hlines
  let α : Fin 2 ↪ F := ⟨![(0 : F), 1], fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all⟩
  have hmerger_line : ∀ (x u : Fin n → F) (t : F),
      lagrangeCurveMerger α ![x, x + u] t = x + t • u := fun x u t => by
    have h0 : (univ.erase (0 : Fin 2)) = {1} := by decide
    have h1 : (univ.erase (1 : Fin 2)) = {0} := by decide
    have hα0 : α 0 = 0 := rfl
    have hα1 : α 1 = 1 := rfl
    ext j
    simp only [lagrangeCurveMerger, lagrangeCurvePoly, Lagrange.interpolate_apply, Lagrange.basis,
      Lagrange.basisDivisor, Fin.sum_univ_two, h0, h1, Finset.prod_singleton,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, hα0, hα1, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_sub, sub_zero, inv_neg, inv_one]
    ring
  let E : Finset (Fin 2 → Fin n → F) := univ.image fun x => ![x, x + v x]
  have hbound := dkss_lagrangeCurveMerger_all_card_bound hn (le_refl 2)
    (by omega : 2 - 1 ≤ q - d) α E 0 B fun p hp => by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hp
      simpa only [hmerger_line] using hv x
  have hA_card : (E.image fun p => p 0).card = q ^ n := by
    rw [show (E.image fun p => p 0) = univ from Finset.eq_univ_iff_forall.mpr fun x =>
        mem_image.mpr ⟨_, mem_image.mpr ⟨x, mem_univ _, rfl⟩, rfl⟩,
      card_univ, Fintype.card_fun, Fintype.card_fin]
  dsimp only at hbound
  rw [hA_card] at hbound
  have hqn : q ^ n = q * q ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have h1 : ((q - d) * q) ^ n ≤ B.card * (2 * q - d - 1) ^ n := by
    rw [show ((q - d) * q ^ n) ^ n = ((q - d) * q) ^ n * (q ^ (n - 1)) ^ n by
        rw [hqn, ← mul_assoc, mul_pow],
      show (2 - 1) * q ^ n + (q - d - (2 - 1)) * q ^ (n - 1) = (2 * q - d - 1) * q ^ (n - 1) by
        rw [hqn, show 2 - 1 = 1 by decide, one_mul, ← add_mul,
          show q + (q - d - 1) = 2 * q - d - 1 by omega]] at hbound
    conv_rhs at hbound => rw [mul_pow, ← mul_assoc]
    exact Nat.le_of_mul_le_mul_right hbound (pow_pos (pow_pos (by omega) _) n)
  have h2 : (q - d) ^ n ≤ B.card * 2 ^ n := by
    have hmul := h1.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2 * q - d - 1 ≤ 2 * q) n))
    rw [mul_pow, mul_pow, ← mul_assoc] at hmul
    exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by omega) n)
  exact ⟨h1, h2⟩

/-- **Multiplicity-method finite-field Nikodym lower bound** (following
Dvir–Kopparty–Saraf–Sudan 2013): every Nikodym set `N ⊆ F ^ n` in arbitrary characteristic
satisfies `|F| ^ n ≤ N.card * 2 ^ n`. -/
theorem nikodym_card_bound {F : Type*} [Field F] [Fintype F]
    {n : ℕ} {N : Finset (Fin n → F)} (hN : IsNikodym N) :
    Fintype.card F ^ n ≤ N.card * 2 ^ n := by
  classical
  cases n with
  | zero =>
    obtain ⟨v, hv, _⟩ := hN 0
    exact absurd (Subsingleton.elim v 0) hv
  | succ m =>
    set q := Fintype.card F
    have hq : 2 ≤ q := Fintype.one_lt_card
    have hcond := (corrupted_line_condenser_card_bound (Nat.succ_pos m) (by omega : 1 < q) N
      fun x => by
        obtain ⟨v, _, hv⟩ := hN x
        refine ⟨v, ?_⟩
        simpa only [card_erase_of_mem (mem_univ _), card_univ] using
          card_le_card (s := univ.erase (0 : F)) fun t ht =>
            mem_filter.mpr ⟨mem_univ _, hv t (mem_erase.mp ht).1⟩).1
    rw [show 2 * q - 1 - 1 = 2 * (q - 1) by omega, mul_pow, mul_pow,
      mul_comm (2 ^ (m + 1)), ← mul_assoc, mul_comm N.card, mul_assoc] at hcond
    exact Nat.le_of_mul_le_mul_left hcond (pow_pos (by omega : 0 < q - 1) (m + 1))

end Cslib.FiniteFieldKakeya
