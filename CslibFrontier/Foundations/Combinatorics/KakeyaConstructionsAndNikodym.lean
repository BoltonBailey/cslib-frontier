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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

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
  have hfilt : ∑ a ∈ s, M.count a = (M.filter (· ∈ s)).card := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      have hpart : (M.filter (· ∈ insert a s)) =
          (M.filter (a = ·)) + (M.filter (· ∈ s)) := by
        rw [Multiset.ext]
        intro x
        simp only [Multiset.count_add, Multiset.count_filter, Finset.mem_insert]
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · by_cases hxs : x ∈ s <;> simp [hxa, Ne.symm hxa, hxs]
      rw [hpart, Multiset.card_add, ← Multiset.count_eq_card_filter_eq]
  rw [hfilt]
  exact Multiset.card_le_card (Multiset.filter_le _ _)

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
  set g : Polynomial R := MvPolynomial.aeval γ P
  by_contra hg
  have hroot : ∀ t ∈ T, m ≤ g.roots.count t := by
    intro t ht
    rw [Polynomial.count_roots g, Polynomial.le_rootMultiplicity_iff hg]
    exact pow_X_sub_C_dvd_aeval_of_vanishesToOrder P γ t (hvan t ht)
  have hcard : T.card * m ≤ g.natDegree := by
    calc T.card * m = ∑ _t ∈ T, m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ t ∈ T, g.roots.count t := Finset.sum_le_sum hroot
      _ ≤ g.roots.card := sum_multiset_count_le_card T g.roots
      _ ≤ g.natDegree := Polynomial.card_roots' g
  have hdeg : g.natDegree ≤ s * P.totalDegree := by
    rw [mul_comm]
    exact MvPolynomial.natDegree_aeval_le_mul hγ P
  omega

/-- Monic degree-`s` curve Kakeya set: contains a curve `t ^ s • v + ∑_{j < s} t ^ j • c j` for
every nonzero direction `v`. -/
@[expose] def IsMonicCurveKakeya {F : Type*} [Field F] {n : ℕ} (s : ℕ)
    (K : Finset (Fin n → F)) : Prop :=
  ∀ v : Fin n → F, v ≠ 0 → ∃ c : Fin s → Fin n → F,
    ∀ t : F, t ^ s • v + (∑ j : Fin s, t ^ j.val • c j) ∈ K

private theorem coeff_mul_of_natDegree_le {R : Type*} [CommSemiring R]
    {p q : Polynomial R} {a b : ℕ} (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (a, b)]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases hi : a < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi), zero_mul]
    · have hj : b < j := by
        have hne' : i ≠ a ∨ j ≠ b := by
          by_contra hall; push Not at hall; exact hne (Prod.ext hall.left hall.right)
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hj), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr rfl : (a, b) ∈ Finset.antidiagonal (a + b)) hnot

private theorem coeff_pow_of_natDegree_le {R : Type*} [CommSemiring R]
    (p : Polynomial R) {s : ℕ} (hp : p.natDegree ≤ s) (k : ℕ) :
    (p ^ k).coeff (s * k) = p.coeff s ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ,
      coeff_mul_of_natDegree_le (Polynomial.natDegree_pow_le.trans
        (by rw [mul_comm s k]; exact Nat.mul_le_mul_left k hp)) hp, ih]

private theorem natDegree_monicCurve_le {F : Type*} [Field F] {n s : ℕ}
    (v : Fin n → F) (c : Fin s → Fin n → F) (i : Fin n) :
    (Polynomial.C (v i) * Polynomial.X ^ s +
      ∑ j : Fin s, Polynomial.C (c j i) * Polynomial.X ^ j.val).natDegree ≤ s := by
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact Polynomial.natDegree_C_mul_X_pow_le (v i) s
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le s, fun j _ => ?_⟩
    exact (Polynomial.natDegree_C_mul_X_pow_le (c j i) j.val).trans j.isLt.le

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
  have hγ_coeff : ∀ i : Fin n, (γ i).coeff s = v i := by
    intro i
    simp only [γ, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ite_true]
    have hlow : (∑ j : Fin s, Polynomial.C (c j i) * Polynomial.X ^ j.val).coeff s = 0 := by
      change Polynomial.lcoeff F s (∑ j : Fin s, Polynomial.C (c j i) * Polynomial.X ^ j.val) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      change (Polynomial.C (c j i) * Polynomial.X ^ j.val).coeff s = 0
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right j.isLt.ne']
    rw [hlow, add_zero]
  have hmon_coeff : ∀ (β : Fin n →₀ ℕ) (r : F),
      (MvPolynomial.aeval γ (MvPolynomial.monomial β r)).coeff (s * β.degree) =
        r * ∏ i ∈ β.support, (v i) ^ β i := by
    intro β r
    rw [MvPolynomial.monomial_eq, Finsupp.prod, map_mul (MvPolynomial.aeval γ),
      MvPolynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul, map_prod]
    congr 1
    have hprod_deg : ∀ t : Finset (Fin n),
        (∏ i ∈ t, MvPolynomial.aeval γ (MvPolynomial.X (R := F) i ^ β i)).natDegree ≤
          s * ∑ i ∈ t, β i := by
      intro t
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_pow, MvPolynomial.aeval_X]
      exact Polynomial.natDegree_pow_le.trans
        (by rw [mul_comm s (β i)]; exact Nat.mul_le_mul_left _ (hγ_deg i))
    have hprod_c : ∀ t : Finset (Fin n),
        (∏ i ∈ t, MvPolynomial.aeval γ (MvPolynomial.X (R := F) i ^ β i)).coeff
          (s * ∑ i ∈ t, β i) = ∏ i ∈ t, (v i) ^ β i := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, mul_add]
        have ha_deg : (MvPolynomial.aeval γ (MvPolynomial.X (R := F) a ^ β a)).natDegree ≤
            s * β a := by
          rw [map_pow, MvPolynomial.aeval_X]
          exact Polynomial.natDegree_pow_le.trans
            (by rw [mul_comm s (β a)]; exact Nat.mul_le_mul_left _ (hγ_deg a))
        rw [coeff_mul_of_natDegree_le ha_deg (hprod_deg t), ih]
        congr 1
        rw [map_pow, MvPolynomial.aeval_X, coeff_pow_of_natDegree_le (γ a) (hγ_deg a) (β a),
          hγ_coeff a]
    exact hprod_c β.support
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  change Polynomial.lcoeff F (s * E)
      (∑ β ∈ Q.support, MvPolynomial.aeval γ (MvPolynomial.monomial β (Q.coeff β))) = _
  rw [map_sum, MvPolynomial.homogeneousComponent_apply, map_sum]
  change ∑ β ∈ Q.support,
      (MvPolynomial.aeval γ (MvPolynomial.monomial β (Q.coeff β))).coeff (s * E) = _
  rw [← Finset.sum_filter_add_sum_filter_not Q.support (fun β => β.degree = E)]
  have hzero_low : ∑ β ∈ Q.support.filter (fun β => ¬ β.degree = E),
      (MvPolynomial.aeval γ (MvPolynomial.monomial β (Q.coeff β))).coeff (s * E) = 0 := by
    refine Finset.sum_eq_zero fun β hβ => ?_
    have hmem : β ∈ Q.support := (Finset.mem_filter.mp hβ).left
    have hne : β.degree ≠ E := (Finset.mem_filter.mp hβ).right
    have hle : β.degree ≤ E := (MvPolynomial.le_totalDegree hmem).trans hQ
    have hlt : β.degree < E := lt_of_le_of_ne hle hne
    have hnat : (MvPolynomial.aeval γ (MvPolynomial.monomial β (Q.coeff β))).natDegree <
        s * E := by
      have h1 := MvPolynomial.natDegree_aeval_le_mul hγ_deg (MvPolynomial.monomial β (Q.coeff β))
      have h2 := MvPolynomial.totalDegree_monomial_le β (Q.coeff β)
      have h3 : β.sum (fun _ k => k) = β.degree := rfl
      have h4 : s * β.degree < s * E := Nat.mul_lt_mul_of_pos_left hlt (by omega)
      calc (MvPolynomial.aeval γ (MvPolynomial.monomial β (Q.coeff β))).natDegree
          ≤ (MvPolynomial.monomial β (Q.coeff β)).totalDegree * s := h1
        _ ≤ β.degree * s := Nat.mul_le_mul_right s (h3 ▸ h2)
        _ = s * β.degree := mul_comm _ _
        _ < s * E := h4
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hnat
  rw [hzero_low, add_zero]
  refine Finset.sum_congr rfl fun β hβ => ?_
  have hdeg : β.degree = E := (Finset.mem_filter.mp hβ).right
  rw [← hdeg, hmon_coeff β (Q.coeff β), MvPolynomial.eval_monomial, Finsupp.prod]

private theorem pow_le_mul_pow_of_scaled {A B C n : ℕ}
    (hstep : ∀ k : ℕ, 1 ≤ k → (k * A) ^ n ≤ C * (k * B + n) ^ n) :
    A ^ n ≤ C * B ^ n := by
  have hreal : ∀ k : ℕ, 1 ≤ k →
      ((A : ℝ) ^ n) ≤ (C : ℝ) * ((B : ℝ) + (n : ℝ) / (k : ℝ)) ^ n := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hnat : ((k * A : ℕ) : ℝ) ^ n ≤ (C : ℝ) * ((k * B + n : ℕ) : ℝ) ^ n := by
      exact_mod_cast hstep k hk
    have hlhs : ((k * A : ℕ) : ℝ) ^ n = (k : ℝ) ^ n * (A : ℝ) ^ n := by
      push_cast; rw [mul_pow]
    have hrhs : ((k * B + n : ℕ) : ℝ) ^ n =
        (k : ℝ) ^ n * ((B : ℝ) + (n : ℝ) / (k : ℝ)) ^ n := by
      rw [← mul_pow]
      congr 1
      push_cast
      field_simp [hk_pos.ne']
    rw [hlhs, hrhs, mul_left_comm] at hnat
    exact le_of_mul_le_mul_left hnat (pow_pos hk_pos n)
  have htend : Filter.Tendsto
      (fun k : ℕ => (C : ℝ) * ((B : ℝ) + (n : ℝ) / (k : ℝ)) ^ n)
      Filter.atTop (nhds ((C : ℝ) * (B : ℝ) ^ n)) := by
    have hdiv : Filter.Tendsto (fun k : ℕ => (n : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hadd : Filter.Tendsto (fun k : ℕ => (B : ℝ) + (n : ℝ) / (k : ℝ))
        Filter.atTop (nhds ((B : ℝ) + 0)) := tendsto_const_nhds.add hdiv
    rw [add_zero] at hadd
    exact tendsto_const_nhds.mul (hadd.pow n)
  have hle_real : ((A : ℝ) ^ n) ≤ (C : ℝ) * (B : ℝ) ^ n :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hreal⟩)
  exact_mod_cast hle_real

/-- **Monic degree-`s` curve Kakeya lower bound** (extending Dvir–Kopparty–Saraf–Sudan 2013):
for `1 ≤ n` and `1 ≤ s ≤ |F|`, every monic degree-`s` curve Kakeya set `K ⊆ F ^ n` satisfies
`|F| ^ (2 * n) ≤ K.card * ((s + 1) * |F| - s) ^ n`. -/
theorem monicCurveKakeya_card_bound {F : Type*} [Field F] [Fintype F]
    {n s : ℕ} (hn : 1 ≤ n) (hs1 : 1 ≤ s) (hsq : s ≤ Fintype.card F)
    {K : Finset (Fin n → F)} (hK : IsMonicCurveKakeya s K) :
    Fintype.card F ^ (2 * n) ≤ K.card * ((s + 1) * Fintype.card F - s) ^ n := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hpow2 : q ^ (2 * n) = (q ^ 2) ^ n := by rw [pow_mul]
  rw [hpow2]
  refine pow_le_mul_pow_of_scaled fun ℓ hℓ => ?_
  set m : ℕ := ((s + 1) * q - s) * ℓ
  set r : ℕ := q * ℓ
  set d : ℕ := q ^ 2 * ℓ - 1
  have hr_pos : 1 ≤ r := by dsimp only [r]; nlinarith
  have hd_add : d + 1 = q ^ 2 * ℓ := Nat.sub_add_cancel (by nlinarith)
  have hrm : r ≤ m := by
    have h1 : q ≤ (s + 1) * q - s := by
      have : s ≤ s * q := Nat.le_mul_of_pos_right s (by omega)
      have : s + q ≤ (s + 1) * q := by rw [Nat.add_mul, one_mul]; omega
      omega
    exact Nat.mul_le_mul_right ℓ h1
  have hchoose_le : Nat.choose (d + n) n ≤ K.card * Nat.choose (m + n - 1) n := by
    by_contra hlt
    push Not at hlt
    obtain ⟨P, hP_ne, hP_deg, hP_van⟩ := exists_ne_zero_forall_vanishesToOrder hn K hlt
    have hline_ineq : ∀ j : ℕ, j < r → s * (d - j) < q * (m - j) := by
      intro j hj
      have hj_le_r : j ≤ q * ℓ - 1 := by omega
      have hqm : q * m + s * q * ℓ = (s + 1) * q ^ 2 * ℓ := by
        have hsle : s ≤ (s + 1) * q := by nlinarith
        dsimp only [m]
        zify [hsle]
        ring
      have hsub_s : s * (d - j) ≤ s * d - s * j := by
        by_cases hjd : j ≤ d
        · rw [Nat.mul_sub_left_distrib]
        · rw [Nat.sub_eq_zero_of_le (by omega), mul_zero]; exact Nat.zero_le _
      have hqm_sub : q * (m - j) = q * m - q * j := Nat.mul_sub_left_distrib q m j
      have hqj_le : q * j ≤ q * m := Nat.mul_le_mul_left q (by omega)
      have hsd_eq : s * d + s = s * q ^ 2 * ℓ := by
        have : s * (d + 1) = s * (q ^ 2 * ℓ) := congrArg (s * ·) hd_add
        linarith
      have hqs_j : (q - s) * j ≤ (q - s) * (q * ℓ - 1) := Nat.mul_le_mul_left (q - s) hj_le_r
      have hkey : s * d + q * j < q * m + s * j := by
        zify [hsq, show 1 ≤ q * ℓ by omega] at hqs_j ⊢
        have hsd_z : (s : ℤ) * (d : ℤ) = (s : ℤ) * (q : ℤ) ^ 2 * (ℓ : ℤ) - (s : ℤ) := by
          zify at hsd_eq; linarith
        have hqm_z : (q : ℤ) * (m : ℤ) =
            ((s : ℤ) + 1) * (q : ℤ) ^ 2 * (ℓ : ℤ) - (s : ℤ) * (q : ℤ) * (ℓ : ℤ) := by
          zify at hqm; linarith
        nlinarith
      by_cases hjd : j ≤ d
      · rw [Nat.mul_sub_left_distrib, hqm_sub]
        have hsj_le : s * j ≤ s * d := Nat.mul_le_mul_left s hjd
        omega
      · rw [Nat.sub_eq_zero_of_le (by omega), mul_zero]
        exact Nat.mul_pos (by omega) (by omega)
    have hcurve_zero : ∀ (α : Fin n →₀ ℕ), α.sum (fun _ k => k) < r →
        ∀ (v : Fin n → F), v ≠ 0 →
          ∃ c : Fin s → Fin n → F,
            MvPolynomial.aeval (fun i => Polynomial.C (v i) * Polynomial.X ^ s +
              ∑ j : Fin s, Polynomial.C (c j i) * Polynomial.X ^ j.val)
              (mvHasseDeriv α P) = 0 := by
      intro α hα v hv
      obtain ⟨c, hc⟩ := hK v hv
      refine ⟨c, ?_⟩
      let γ : Fin n → Polynomial F := fun i =>
        Polynomial.C (v i) * Polynomial.X ^ s +
          ∑ j : Fin s, Polynomial.C (c j i) * Polynomial.X ^ j.val
      have hγ_deg : ∀ i : Fin n, (γ i).natDegree ≤ s := natDegree_monicCurve_le v c
      have hγ_eval : ∀ t : F, (fun i => (γ i).eval t) =
          t ^ s • v + ∑ j : Fin s, t ^ j.val • c j := by
        intro t; ext i
        simp only [γ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum, Pi.add_apply,
          Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_comm _ (t ^ _)]
      refine aeval_curve_eq_zero_of_vanishesToOrder (m := m - α.sum (fun _ k => k))
        (mvHasseDeriv α P) γ hγ_deg Finset.univ ?_ ?_
      · intro t _
        rw [hγ_eval t]
        exact vanishesToOrder_mvHasseDeriv (hP_van _ (hc t)) α
      · rw [Finset.card_univ]
        have hdeg_le : (mvHasseDeriv α P).totalDegree ≤ d - α.sum (fun _ k => k) :=
          (totalDegree_mvHasseDeriv_le α P).trans (Nat.sub_le_sub_right hP_deg _)
        calc s * (mvHasseDeriv α P).totalDegree
            ≤ s * (d - α.sum (fun _ k => k)) := Nat.mul_le_mul_left s hdeg_le
          _ < q * (m - α.sum (fun _ k => k)) := hline_ineq _ hα
    refine false_of_eval_mvHasseDeriv_homogeneousComponent_eq_zero (r := r) hn hP_ne
      (hP_deg.trans_lt (show d < r * q by
        have : r * q = q ^ 2 * ℓ := by dsimp only [r]; ring
        omega))
      fun α hα hαD v hv => ?_
    obtain ⟨c, hc0⟩ := hcurve_zero α hα v hv
    have hcoeff := coeff_aeval_monicCurve_eq_eval_homogeneousComponent hs1 (mvHasseDeriv α P)
      (totalDegree_mvHasseDeriv_le α P) v c
    dsimp only at hcoeff
    rw [hc0, Polynomial.coeff_zero, homogeneousComponent_mvHasseDeriv α P hαD] at hcoeff
    exact hcoeff.symm
  -- Convert the binomial inequality to scaled powers of `ℓ`.
  have hlhs_le : (ℓ * q ^ 2) ^ n ≤ n.factorial * Nat.choose (d + n) n := by
    rw [show ℓ * q ^ 2 = d + 1 by rw [hd_add, mul_comm], ← Nat.ascFactorial_eq_factorial_mul_choose]
    exact Nat.pow_succ_le_ascFactorial (d + 1) n
  have hrhs_le : n.factorial * Nat.choose (m + n - 1) n ≤
      (ℓ * ((s + 1) * q - s) + n) ^ n := by
    have hm1 : 1 ≤ m := by omega
    rw [← Nat.ascFactorial_eq_factorial_mul_choose']
    have h1 : m.ascFactorial n ≤ (m + n - 1) ^ n := by
      simpa only [Nat.sub_add_cancel hm1, Nat.sub_add_comm hm1] using
        Nat.ascFactorial_le_pow_add (m - 1) n
    exact h1.trans (Nat.pow_le_pow_left
      (by have : m = ℓ * ((s + 1) * q - s) := mul_comm _ _; omega) n)
  calc (ℓ * q ^ 2) ^ n
      ≤ n.factorial * Nat.choose (d + n) n := hlhs_le
    _ ≤ n.factorial * (K.card * Nat.choose (m + n - 1) n) :=
        Nat.mul_le_mul_left n.factorial hchoose_le
    _ = K.card * (n.factorial * Nat.choose (m + n - 1) n) := mul_left_comm _ _ _
    _ ≤ K.card * (ℓ * ((s + 1) * q - s) + n) ^ n := Nat.mul_le_mul_left K.card hrhs_le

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
    (hchar : ringChar F ≠ 2) : (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp (by simpa using h2)
  have hne0 : ringChar F ≠ 0 := by
    intro h0
    have : CharP F 0 := h0 ▸ ringChar.charP F
    have : CharZero F := CharP.charP_to_charZero F
    have : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
    exact not_finite F
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hprime | h0
  · exact hchar ((Nat.prime_two.dvd_iff_eq hprime.ne_one).mp hdvd).symm
  · exact hne0 h0

private theorem two_mul_card_sq_image {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) :
    2 * (univ.image fun a : F => a ^ 2).card = Fintype.card F + 1 := by
  set S : Finset F := univ.image fun a : F => a ^ 2
  have h0S : (0 : F) ∈ S := mem_image.mpr ⟨0, mem_univ _, by ring⟩
  have hfib : (univ : Finset F).card =
      ∑ s ∈ S, (univ.filter fun a : F => a ^ 2 = s).card :=
    card_eq_sum_card_fiberwise fun a _ => mem_image.mpr ⟨a, mem_univ _, rfl⟩
  have hfib0 : (univ.filter fun a : F => a ^ 2 = 0).card = 1 := by
    have heq : (univ.filter fun a : F => a ^ 2 = 0) = {0} := by ext a; simp
    rw [heq, card_singleton]
  have hfib_nz : ∀ s ∈ S.erase 0, (univ.filter fun a : F => a ^ 2 = s).card = 2 := by
    intro s hs
    have hs0 : s ≠ 0 := (mem_erase.mp hs).left
    obtain ⟨r, _, rfl⟩ := mem_image.mp (mem_erase.mp hs).right
    have hr0 : r ≠ 0 := fun h => hs0 (by simp [h])
    have hr_neg : r ≠ -r := fun h => by
      have : (2 : F) * r = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).elim h2 hr0
    have heq : (univ.filter fun a : F => a ^ 2 = r ^ 2) = {r, -r} := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro h
        have hfac : (a - r) * (a + r) = 0 := by linear_combination h
        rcases mul_eq_zero.mp hfac with h1 | h1
        · left; exact sub_eq_zero.mp h1
        · right; exact eq_neg_of_add_eq_zero_left h1
      · rintro (rfl | rfl) <;> ring
    rw [heq, card_pair hr_neg]
  rw [card_univ, ← add_sum_erase S _ h0S, hfib0, sum_congr rfl hfib_nz, sum_const,
    smul_eq_mul, card_erase_of_mem h0S] at hfib
  have hSpos : 1 ≤ S.card := one_le_card.mpr ⟨0, h0S⟩
  omega

private theorem exists_last_nonzero {F : Type*} [Field F] {n : ℕ}
    {v : Fin n → F} (hv : v ≠ 0) :
    ∃ j : Fin n, v j ≠ 0 ∧ ∀ i : Fin n, j.val < i.val → v i = 0 := by
  classical
  have hne : (univ.filter fun i : Fin n => v i ≠ 0).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hv; ext i
    by_contra hvi
    have : i ∈ univ.filter fun i : Fin n => v i ≠ 0 := mem_filter.mpr ⟨mem_univ _, hvi⟩
    rw [hempty] at this; exact notMem_empty _ this
  let j := (univ.filter fun i : Fin n => v i ≠ 0).max' hne
  have hj_mem : j ∈ univ.filter fun i : Fin n => v i ≠ 0 := max'_mem _ hne
  refine ⟨j, (mem_filter.mp hj_mem).right, fun i hi => ?_⟩
  by_contra hvi
  have hle := le_max' (univ.filter fun i : Fin n => v i ≠ 0) i (mem_filter.mpr ⟨mem_univ _, hvi⟩)
  exact absurd hi (not_lt.mpr hle)

/-- **Saraf–Sudan (2008) odd-characteristic Kakeya construction**: `oddKakeyaSet F n` is a Kakeya
set of size at most `2 * ((q + 1) / 2) ^ n + ((q + 1) / 2) ^ (n - 1) - 2`. -/
theorem isKakeyaSet_and_card_oddKakeyaSet (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F ≠ 2) {n : ℕ} (hn : 1 ≤ n) :
    IsKakeyaSet (oddKakeyaSet F n) ∧
    (oddKakeyaSet F n).card ≤
      2 * ((Fintype.card F + 1) / 2) ^ n + ((Fintype.card F + 1) / 2) ^ (n - 1) - 2 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  set S : Finset F := univ.image fun a : F => a ^ 2
  have h2S : 2 * S.card = Fintype.card F + 1 := two_mul_card_sq_image h2
  have hScard : S.card = (Fintype.card F + 1) / 2 := by omega
  constructor
  · intro v hv
    obtain ⟨j, hvj, hjmax⟩ := exists_last_nonzero hv
    let w : Fin n → F := fun i => (v j)⁻¹ * v i
    have hwj : w j = 1 := inv_mul_cancel₀ hvj
    let a : Fin n → F := fun i => if i.val < j.val then ((2 : F)⁻¹ * w i) ^ 2 else 0
    refine ⟨a, fun t => ?_⟩
    set u : F := t * v j
    have hpt : ∀ i : Fin n, (a + t • v) i = a i + u * w i := by
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, w]
      congr 1; field_simp [hvj]
    by_cases hu : u = 0
    · apply mem_union_left
      refine mem_image.mpr ⟨fun k : Fin (n - 1) => a ⟨k.val, by omega⟩, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro k
        dsimp only [a]
        by_cases hk : k.val < j.val
        · rw [ite_eq_left hk]
          exact mem_image.mpr ⟨(2 : F)⁻¹ * w ⟨k.val, by omega⟩, mem_univ _, rfl⟩
        · rw [ite_eq_right hk]; exact mem_image.mpr ⟨0, mem_univ _, by ring⟩
      · ext i
        rw [hpt i, hu, zero_mul, add_zero]
        by_cases hi : i.val < n - 1
        · rw [dite_eq_left hi]
        · rw [dite_eq_right hi]
          have hnot : ¬ i.val < j.val := by omega
          dsimp only [a]
          rw [ite_eq_right hnot]
    · apply mem_union_right
      refine mem_biUnion.mpr
        ⟨j, mem_univ _, mem_biUnion.mpr ⟨u, mem_erase.mpr ⟨hu, mem_univ _⟩, ?_⟩⟩
      refine mem_image.mpr ⟨fun k : Fin j.val => (u + (2 : F)⁻¹ * w ⟨k.val, by omega⟩) ^ 2, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro k
        exact mem_image.mpr ⟨u + (2 : F)⁻¹ * w ⟨k.val, by omega⟩, mem_univ _, rfl⟩
      · ext i
        rw [hpt i]
        by_cases hlt : i.val < j.val
        · rw [dite_eq_left hlt]
          simp only [a, hlt, ↓reduceIte]
          field_simp [h2]; ring
        · rw [dite_eq_right hlt]
          by_cases heq : i.val = j.val
          · have hij : i = j := Fin.ext heq
            subst hij
            simp [a, hwj]
          · have hgt : j.val < i.val := by omega
            simp [a, heq, w, hjmax i hgt]
  · -- Cardinality bound.
    set q := Fintype.card F
    set s := S.card
    have hs_ge2 : 2 ≤ s := by
      have h01 : (0 : F) ≠ 1 := zero_ne_one
      have h0m : (0 : F) ≠ -1 := (neg_ne_zero.mpr one_ne_zero).symm
      have h1m : (1 : F) ≠ -1 := fun h => h2 (by linear_combination h)
      have h3 : 3 ≤ q := by
        have hle := card_le_card (subset_univ ({(0 : F), 1, -1} : Finset F))
        rw [card_univ, card_insert_of_notMem (by simp [h01, h0m]), card_pair h1m] at hle
        exact hle
      omega
    have hq1 : q - 1 = 2 * (s - 1) := by omega
    have hbase : ((Fintype.piFinset fun _ : Fin (n - 1) => S).image fun y (i : Fin n) =>
        if h : i.val < n - 1 then y ⟨i.val, h⟩ else 0).card ≤ s ^ (n - 1) := by
      refine card_image_le.trans ?_
      rw [Fintype.card_piFinset_const]
    have hbi : (univ.biUnion fun j : Fin n =>
        (univ.erase (0 : F)).biUnion fun t : F =>
          (Fintype.piFinset fun _ : Fin j.val => S).image fun y (i : Fin n) =>
            if hlt : i.val < j.val then y ⟨i.val, hlt⟩ - t ^ 2
            else if i.val = j.val then t else 0).card ≤ 2 * s ^ n - 2 := by
      have h1 : (univ.biUnion fun j : Fin n =>
          (univ.erase (0 : F)).biUnion fun t : F =>
            (Fintype.piFinset fun _ : Fin j.val => S).image fun y (i : Fin n) =>
              if hlt : i.val < j.val then y ⟨i.val, hlt⟩ - t ^ 2
              else if i.val = j.val then t else 0).card ≤
          ∑ j : Fin n, (q - 1) * s ^ j.val := by
        refine card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
        refine card_biUnion_le.trans ?_
        calc ∑ _t ∈ univ.erase (0 : F),
              ((Fintype.piFinset fun _ : Fin j.val => S).image fun y (i : Fin n) =>
                if hlt : i.val < j.val then y ⟨i.val, hlt⟩ - _t ^ 2
                else if i.val = j.val then _t else 0).card
            ≤ ∑ _t ∈ univ.erase (0 : F), s ^ j.val :=
              Finset.sum_le_sum fun _ _ => card_image_le.trans (by
                rw [Fintype.card_piFinset_const])
          _ = (q - 1) * s ^ j.val := by
              rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]
      have hgeom : ∀ m : ℕ, (s - 1) * ∑ j ∈ range m, s ^ j = s ^ m - 1 := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rw [sum_range_succ, mul_add, ih]
          have h1k : 1 ≤ s ^ k := Nat.one_le_pow k s (by omega)
          have h1k1 : 1 ≤ s ^ (k + 1) := Nat.one_le_pow (k + 1) s (by omega)
          zify [show 1 ≤ s by omega, h1k, h1k1]
          rw [pow_succ]; ring
      have hsum_eq : ∑ j : Fin n, (q - 1) * s ^ j.val = 2 * s ^ n - 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => (q - 1) * s ^ k), ← mul_sum, hq1, mul_assoc,
          hgeom n]
        have : 1 ≤ s ^ n := Nat.one_le_pow n s (by omega)
        omega
      exact h1.trans hsum_eq.le
    calc (oddKakeyaSet F n).card
        ≤ s ^ (n - 1) + (2 * s ^ n - 2) := card_union_le _ _ |>.trans (Nat.add_le_add hbase hbi)
      _ = 2 * ((q + 1) / 2) ^ n + ((q + 1) / 2) ^ (n - 1) - 2 := by
          have : 2 ≤ 2 * s ^ n := by
            have := Nat.one_le_pow n s (by omega); omega
          rw [← hScard]; omega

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
  have h := (ringChar.spec F 2).mpr (by rw [hchar])
  simpa using h

private theorem two_mul_card_artinSchreier {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) = 0) :
    2 * (univ.image fun x : F => x ^ 2 + x).card = Fintype.card F := by
  set H : Finset F := univ.image fun x : F => x ^ 2 + x
  have hfib : (univ : Finset F).card =
      ∑ a ∈ H, (univ.filter fun x : F => x ^ 2 + x = a).card :=
    card_eq_sum_card_fiberwise fun x _ => mem_image.mpr ⟨x, mem_univ _, rfl⟩
  have hfib_two : ∀ a ∈ H, (univ.filter fun x : F => x ^ 2 + x = a).card = 2 := by
    intro a ha
    obtain ⟨r, _, rfl⟩ := mem_image.mp ha
    have hr_ne : r ≠ r + 1 := fun h => one_ne_zero (by linear_combination -h)
    have heq : (univ.filter fun x : F => x ^ 2 + x = r ^ 2 + r) = {r, r + 1} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · intro hx
        have hfac : (x - r) * (x - (r + 1)) = 0 := by
          have : (x - r) * (x - (r + 1)) =
              (x ^ 2 + x - (r ^ 2 + r)) - (2 : F) * (x * r + x - r ^ 2 - r) := by ring
          rw [this, h2, zero_mul, sub_zero, sub_eq_zero]
          exact hx
        rcases mul_eq_zero.mp hfac with h1 | h1
        · left; exact sub_eq_zero.mp h1
        · right; exact sub_eq_zero.mp h1
      · rintro (rfl | rfl)
        · rfl
        · have : (r + 1) ^ 2 + (r + 1) - (r ^ 2 + r) = (2 : F) * (r + 1) := by ring
          rw [← sub_eq_zero, this, h2, zero_mul]
    rw [heq, card_pair hr_ne]
  rw [card_univ, sum_congr rfl hfib_two, sum_const, smul_eq_mul, mul_comm] at hfib
  exact hfib.symm

private theorem isKakeyaSet_charTwoKakeyaSet {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hchar : ringChar F = 2) (γ : Fin (Fintype.card F) ≃ F) (n : ℕ) :
    IsKakeyaSet (charTwoKakeyaSet γ n) := by
  have h2 : (2 : F) = 0 := two_eq_zero_of_ringChar_eq_two hchar
  let q := Fintype.card F
  let H : Finset F := univ.image fun x : F => x ^ 2 + x
  intro v hv
  obtain ⟨j, hvj, hjmax⟩ := exists_last_nonzero hv
  let w : Fin n → F := fun i => (v j)⁻¹ * v i
  have hwj : w j = 1 := inv_mul_cancel₀ hvj
  let a : Fin n → F := fun i =>
    if i.val < j.val then w i ^ 2 + γ ⟨i.val % q, Nat.mod_lt _ Fintype.card_pos⟩ * w i else 0
  refine ⟨a, fun t => ?_⟩
  set u : F := t * v j
  have hpt : ∀ i : Fin n, (a + t • v) i = a i + u * w i := by
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, w]
    congr 1; field_simp [hvj]
  refine mem_biUnion.mpr ⟨j, mem_univ _, mem_biUnion.mpr ⟨u, mem_univ _, ?_⟩⟩
  refine mem_image.mpr ⟨fun k : Fin j.val => (a + t • v) ⟨k.val, by omega⟩, ?_, ?_⟩
  · rw [Fintype.mem_piFinset]
    intro k
    let g : F := γ ⟨k.val % q, Nat.mod_lt _ Fintype.card_pos⟩
    change (a + t • v) ⟨k.val, by omega⟩ ∈
      if u = g then univ else H.image fun b => (u + g) ^ 2 * b
    by_cases hug : u = g
    · rw [ite_eq_left hug]; exact mem_univ _
    · rw [ite_eq_right hug]
      have hne : u + g ≠ 0 := by
        intro h0
        apply hug
        have : u - g = u + g - (2 : F) * g := by ring
        have hsub : u - g = 0 := by rw [this, h0, h2, zero_mul, sub_zero]
        exact sub_eq_zero.mp hsub
      let x : F := w ⟨k.val, by omega⟩ * (u + g)⁻¹
      refine mem_image.mpr ⟨x ^ 2 + x, mem_image.mpr ⟨x, mem_univ _, rfl⟩, ?_⟩
      rw [hpt ⟨k.val, by omega⟩]
      simp only [a, k.isLt, ↓reduceIte, x]
      field_simp [hne]; ring
  · ext i
    by_cases hlt : i.val < j.val
    · rw [dite_eq_left hlt]
    · rw [dite_eq_right hlt, hpt i]
      by_cases heq : i.val = j.val
      · have hij : i = j := Fin.ext heq
        subst hij
        simp [a, hwj]
      · have hgt : j.val < i.val := by omega
        simp [a, heq, w, hjmax i hgt]

private theorem card_filter_mod_eq {q j r : ℕ} (hq : 0 < q) (hr : r < q) :
    (univ.filter fun i : Fin j => i.val % q = r).card =
      if r < j % q then j / q + 1 else j / q := by
  let d := j / q
  let m := j % q
  let cnt := if r < m then d + 1 else d
  have hj_eq : j = d * q + m := (Nat.div_add_mod' j q).symm
  have hm_lt : m < q := Nat.mod_lt j hq
  have hcard : (Finset.range cnt).card = cnt := card_range cnt
  change _ = cnt
  rw [← hcard]
  refine Finset.card_bij (fun i _ => i.val / q) ?_ ?_ ?_
  · intro i hi
    rw [mem_range]
    have hmod : i.val % q = r := (mem_filter.mp hi).right
    have hlt : i.val < d * q + m := hj_eq ▸ i.isLt
    have hdiv : i.val / q * q + r = i.val := by rw [← hmod, Nat.div_add_mod']
    dsimp only [cnt]
    by_cases hrm : r < m
    · rw [ite_eq_left hrm]; nlinarith
    · rw [ite_eq_right hrm]; nlinarith
  · intro i₁ hi₁ i₂ hi₂ hdiv
    have hm1 : i₁.val % q = r := (mem_filter.mp hi₁).right
    have hm2 : i₂.val % q = r := (mem_filter.mp hi₂).right
    apply Fin.ext
    have h1 := Nat.div_add_mod' i₁.val q
    have h2 := Nat.div_add_mod' i₂.val q
    rw [← h1, ← h2, hdiv, hm1, hm2]
  · intro k hk
    rw [mem_range] at hk
    have hlt : k * q + r < j := by
      dsimp only [cnt] at hk
      by_cases hrm : r < m
      · rw [ite_eq_left hrm] at hk; nlinarith
      · rw [ite_eq_right hrm] at hk; nlinarith
    refine ⟨⟨k * q + r, hlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simp [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt hr]
    · dsimp only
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
  have hHcard : (univ.image fun x : F => x ^ 2 + x).card = q / 2 := by omega
  have hq_eq : 2 * (q / 2) = q := by omega
  refine ⟨isKakeyaSet_charTwoKakeyaSet hchar γ n, ?_⟩
  set H : Finset F := univ.image fun x : F => x ^ 2 + x
  have hbi : (charTwoKakeyaSet γ n).card ≤
      ∑ j : Fin n, ∑ t : F,
        ∏ i : Fin j.val,
          (if t = γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ then (univ : Finset F)
           else H.image fun a => (t + γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩) ^ 2 * a).card := by
    refine card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
    refine card_biUnion_le.trans (Finset.sum_le_sum fun t _ => ?_)
    exact card_image_le.trans (by rw [Fintype.card_piFinset])
  refine hbi.trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    ∑ t : F, ∏ i : Fin j,
      (if t = γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ then (univ : Finset F)
       else H.image fun a => (t + γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩) ^ 2 * a).card)]
  refine Finset.sum_le_sum fun j _ => ?_
  have hterm : ∀ t : F,
      (∏ i : Fin j,
        (if t = γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ then (univ : Finset F)
         else H.image fun a => (t + γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩) ^ 2 * a).card) =
      2 ^ (if (γ.symm t).val < j % q then j / q + 1 else j / q) * (q / 2) ^ j := by
    intro t
    have hfac : ∀ i : Fin j,
        (if t = γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ then (univ : Finset F)
         else H.image fun a => (t + γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩) ^ 2 * a).card =
        (if i.val % q = (γ.symm t).val then 2 else 1) * (q / 2) := by
      intro i
      have hiff : t = γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ ↔ i.val % q = (γ.symm t).val := by
        constructor
        · intro h
          have := congrArg γ.symm h
          rw [Equiv.symm_apply_apply] at this
          exact (congrArg Fin.val this).symm
        · intro h
          have : (⟨i.val % q, Nat.mod_lt _ hq_pos⟩ : Fin q) = γ.symm t := Fin.ext h
          rw [this, Equiv.apply_symm_apply]
      by_cases ht : t = γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩
      · rw [ite_eq_left ht, ite_eq_left (hiff.mp ht), card_univ, hq_eq]
      · rw [ite_eq_right ht, ite_eq_right (mt hiff.mpr ht), one_mul]
        have hne : t + γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ ≠ 0 := by
          intro h0; apply ht
          have : t - γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ =
              t + γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ -
                (2 : F) * γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ := by ring
          have hsub : t - γ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩ = 0 := by
            rw [this, h0, h2, zero_mul, sub_zero]
          exact sub_eq_zero.mp hsub
        rw [card_image_of_injective H fun a b hab =>
          mul_left_cancel₀ (pow_ne_zero 2 hne) hab, hHcard]
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i : Fin j => i.val % q = (γ.symm t).val)]
    have h1 : ∏ i ∈ univ.filter (fun i : Fin j => i.val % q = (γ.symm t).val),
        (if i.val % q = (γ.symm t).val then 2 else 1) =
        2 ^ (univ.filter fun i : Fin j => i.val % q = (γ.symm t).val).card := by
      rw [Finset.prod_congr rfl fun i hi => ite_eq_left (mem_filter.mp hi).right, Finset.prod_const]
    have h2' : ∏ i ∈ univ.filter (fun i : Fin j => ¬ i.val % q = (γ.symm t).val),
        (if i.val % q = (γ.symm t).val then 2 else 1) = 1 := by
      rw [Finset.prod_congr rfl fun i hi => ite_eq_right (mem_filter.mp hi).right,
        Finset.prod_const_one]
    rw [h1, h2', mul_one, card_filter_mod_eq hq_pos (γ.symm t).isLt]
  simp_rw [hterm]
  rw [← Equiv.sum_comp γ]
  simp only [Equiv.symm_apply_apply]
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun r : Fin q => r.val < j % q)]
  have hlt_card : (univ.filter fun r : Fin q => r.val < j % q).card = j % q := by
    have hm : j % q < q := Nat.mod_lt j hq_pos
    conv_rhs => rw [← card_range (j % q)]
    refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
    · intro r hr; exact mem_range.mpr (mem_filter.mp hr).right
    · intro r₁ _ r₂ _ h; exact Fin.ext h
    · intro k hk; exact ⟨⟨k, (mem_range.mp hk).trans hm⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩
  have hge_card : (univ.filter fun r : Fin q => ¬ r.val < j % q).card = q - j % q := by
    have htot := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin q)))
      (p := fun r : Fin q => r.val < j % q)
    rw [card_univ, Fintype.card_fin, hlt_card] at htot
    omega
  have hsum1 : ∑ r ∈ univ.filter (fun r : Fin q => r.val < j % q),
      2 ^ (if r.val < j % q then j / q + 1 else j / q) * (q / 2) ^ j =
      (j % q) * (2 ^ (j / q + 1) * (q / 2) ^ j) := by
    rw [Finset.sum_congr rfl fun r hr => by rw [ite_eq_left (mem_filter.mp hr).right],
      sum_const, hlt_card, smul_eq_mul]
  have hsum2 : ∑ r ∈ univ.filter (fun r : Fin q => ¬ r.val < j % q),
      2 ^ (if r.val < j % q then j / q + 1 else j / q) * (q / 2) ^ j =
      (q - j % q) * (2 ^ (j / q) * (q / 2) ^ j) := by
    rw [Finset.sum_congr rfl fun r hr => by rw [ite_eq_right (mem_filter.mp hr).right],
      sum_const, hge_card, smul_eq_mul]
  rw [hsum1, hsum2, pow_succ]
  have hmod_le : j % q ≤ q := (Nat.mod_lt j hq_pos).le
  apply le_of_eq
  zify [hmod_le]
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
  have hHcard : H.card = q / 2 := by omega
  let e0 : Fin q ≃ F := (Fintype.equivFin F).symm
  let i0 : Fin q := ⟨0, hq_pos⟩
  let γ : Fin q ≃ F := (Equiv.swap i0 (e0.symm 0)).trans e0
  have hγ0 : γ i0 = 0 := by simp [γ]
  refine ⟨charTwoKakeyaSet γ 2, isKakeyaSet_charTwoKakeyaSet hchar γ 2, ?_⟩
  -- Decompose `charTwoKakeyaSet γ 2` into the horizontal line `x 1 = 0` (`q` points)
  -- and disjoint slices `x 1 = t` for `t ≠ 0` (each of size `H.card = q / 2`).
  let L0 : Finset (Fin 2 → F) := univ.image fun y : F => ![y, 0]
  let Lnz : Finset (Fin 2 → F) := (univ.erase (0 : F)).biUnion fun t : F =>
    H.image fun a : F => ![t ^ 2 * a, t]
  have hset_eq : charTwoKakeyaSet γ 2 = L0 ∪ Lnz := by
    ext x
    simp only [charTwoKakeyaSet, mem_biUnion, mem_univ, true_and, mem_image, Fintype.mem_piFinset,
      mem_union, L0, Lnz, mem_erase]
    constructor
    · rintro ⟨j, t, y, hy, rfl⟩
      fin_cases j
      · left
        refine ⟨t, ?_⟩
        ext i; fin_cases i <;> simp
      · by_cases ht : t = 0
        · subst ht
          left
          refine ⟨y 0, ?_⟩
          ext i; fin_cases i <;> simp
        · right
          have h0 := hy 0
          have hmod0 : (⟨(0 : Fin 1).val % q, Nat.mod_lt _ hq_pos⟩ : Fin q) = i0 := Fin.ext rfl
          rw [hmod0, hγ0, ite_eq_right ht, add_zero] at h0
          obtain ⟨a, haH, hay⟩ := mem_image.mp h0
          refine ⟨t, ⟨ht, trivial⟩, a, haH, ?_⟩
          ext i; fin_cases i <;> simp [hay]
    · rintro (⟨y, rfl⟩ | ⟨t, ⟨ht, _⟩, a, haH, rfl⟩)
      · refine ⟨0, y, Fin.elim0, fun i => i.elim0, ?_⟩
        ext i; fin_cases i <;> simp
      · refine ⟨1, t, fun _ => t ^ 2 * a, ?_, ?_⟩
        · intro k
          fin_cases k
          dsimp only
          have hmod0 : (⟨(0 : ℕ) % q, Nat.mod_lt _ hq_pos⟩ : Fin q) = i0 := Fin.ext rfl
          rw [hmod0, hγ0, ite_eq_right ht, add_zero]
          exact mem_image.mpr ⟨a, haH, rfl⟩
        · ext i; fin_cases i <;> simp
  have hdisj : Disjoint L0 Lnz := by
    rw [disjoint_left]
    intro x hx0 hxnz
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx0
    obtain ⟨t, ht, hx_in⟩ := mem_biUnion.mp hxnz
    obtain ⟨a, _, ha_eq⟩ := mem_image.mp hx_in
    have h1 := congrFun ha_eq 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
    exact (mem_erase.mp ht).left h1
  have hL0_card : L0.card = q := by
    rw [card_image_of_injective _ fun y₁ y₂ h => by simpa using congrFun h 0, card_univ]
  have hLnz_card : Lnz.card = (q - 1) * (q / 2) := by
    rw [card_biUnion]
    · have hslice : ∀ t ∈ univ.erase (0 : F),
          (H.image fun a : F => ![(t ^ 2 * a : F), t]).card = q / 2 := by
        intro t ht
        have ht0 : t ≠ 0 := (mem_erase.mp ht).left
        rw [card_image_of_injective H fun a b hab =>
          mul_left_cancel₀ (pow_ne_zero 2 ht0) (by simpa using congrFun hab 0), hHcard]
      rw [sum_congr rfl hslice, sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul]
    · intro t₁ _ t₂ _ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro x hx1 hx2
      obtain ⟨a₁, _, rfl⟩ := mem_image.mp hx1
      obtain ⟨a₂, _, hEq⟩ := mem_image.mp hx2
      have h1 := congrFun hEq 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      exact hne h1.symm
  rw [hset_eq, card_union_of_disjoint hdisj, hL0_card, hLnz_card]
  have hq_even : 2 * (q / 2) = q := by omega
  set h := q / 2
  have hq_2h : q = 2 * h := hq_even.symm
  rw [hq_2h]
  have hmul : 2 * h * (2 * h + 1) = 2 * (h * (2 * h + 1)) := by ring
  rw [hmul, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hh1 : 1 ≤ 2 * h := by omega
  zify [hh1]; ring

private theorem linear_mul_pow_le_succ_pow (q m : ℕ) :
    (q + m + 1) * q ^ m ≤ (q + 1) ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc (q + (m + 1) + 1) * q ^ (m + 1)
        = ((q + m + 2) * q) * q ^ m := by rw [pow_succ]; ring
      _ ≤ ((q + 1) * (q + m + 1)) * q ^ m := by
          refine Nat.mul_le_mul_right _ ?_
          nlinarith
      _ = (q + 1) * ((q + m + 1) * q ^ m) := mul_assoc _ _ _
      _ ≤ (q + 1) * (q + 1) ^ (m + 1) := Nat.mul_le_mul_left _ ih
      _ = (q + 1) ^ (m + 2) := by rw [← pow_succ']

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
  have hlb : ∀ K : Finset (Fin n → F), IsKakeyaSet K →
      q ^ (2 * n) ≤ K.card * (2 * q - 1) ^ n := by
    intro K hK
    have hdkss := card_kakeya_ge_dkss hn hK
    have hden_pos : (0 : ℝ) < (2 * q - 1 : ℕ) := by exact_mod_cast (by omega : 0 < 2 * q - 1)
    have hcast : (2 * (q : ℝ) - 1) = ((2 * q - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * q), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcast, div_pow, div_le_iff₀ (pow_pos hden_pos n), ← pow_mul] at hdkss
    have : ((q ^ (2 * n) : ℕ) : ℝ) ≤ ((K.card * (2 * q - 1) ^ n : ℕ) : ℝ) := by
      simpa [Nat.cast_mul, Nat.cast_pow] using hdkss
    exact_mod_cast this
  by_cases hchar : ringChar F = 2
  · let γ : Fin q ≃ F := (Fintype.equivFin F).symm
    obtain ⟨hK, hKcard⟩ := isKakeyaSet_and_card_charTwoKakeyaSet hchar γ n
    let K := charTwoKakeyaSet γ n
    refine ⟨K, hK, hlb K hK, ?_⟩
    have hq_even : 2 * (q / 2) = q := by
      have := two_mul_card_artinSchreier (two_eq_zero_of_ringChar_eq_two hchar)
      omega
    have h2qq : 2 * q ^ q ≤ (q + 1) ^ q := by
      have h := linear_mul_pow_le_succ_pow q (q - 1)
      have h1 : q + (q - 1) + 1 = 2 * q := by omega
      have h2' : q - 1 + 1 = q := by omega
      rw [h1, h2'] at h
      calc 2 * q ^ q = 2 * (q * q ^ (q - 1)) := by rw [← pow_succ', h2']
        _ = 2 * q * q ^ (q - 1) := by ring
        _ ≤ (q + 1) ^ q := h
    have hterm_le : ∀ j < n,
        2 ^ n * ((q + j % q) * 2 ^ (j / q) * (q / 2) ^ j) ≤
          (q + 1) ^ (j + 1) * 2 ^ (n - j) := by
      intro j hj
      have h2split : 2 ^ n = 2 ^ (n - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hj.le]
      have hqj : 2 ^ j * (q / 2) ^ j = q ^ j := by rw [← mul_pow, hq_even]
      have hterm_eq : 2 ^ n * ((q + j % q) * 2 ^ (j / q) * (q / 2) ^ j) =
          (2 ^ (j / q) * q ^ (j / q * q)) * ((q + j % q) * q ^ (j % q)) * 2 ^ (n - j) := by
        have hdiv : j = j / q * q + j % q := by rw [mul_comm, Nat.div_add_mod]
        have hq_split : q ^ j = q ^ (j / q * q) * q ^ (j % q) := by
          conv_lhs => rw [hdiv]
          rw [pow_add]
        calc 2 ^ n * ((q + j % q) * 2 ^ (j / q) * (q / 2) ^ j)
            = (q + j % q) * 2 ^ (j / q) * (2 ^ j * (q / 2) ^ j) * 2 ^ (n - j) := by
                rw [h2split]; ring
          _ = (q + j % q) * 2 ^ (j / q) * q ^ j * 2 ^ (n - j) := by rw [hqj]
          _ = (q + j % q) * 2 ^ (j / q) * (q ^ (j / q * q) * q ^ (j % q)) * 2 ^ (n - j) := by
                rw [hq_split]
          _ = _ := by ring
      rw [hterm_eq]
      have hpart1 : 2 ^ (j / q) * q ^ (j / q * q) ≤ (q + 1) ^ (j / q * q) := by
        rw [mul_comm (j / q) q, pow_mul, pow_mul, ← mul_pow]
        exact Nat.pow_le_pow_left h2qq (j / q)
      have hpart2 : (q + j % q) * q ^ (j % q) ≤ (q + 1) ^ (j % q + 1) :=
        (Nat.mul_le_mul_right _ (by omega : q + j % q ≤ q + j % q + 1)).trans
          (linear_mul_pow_le_succ_pow q (j % q))
      have hprod : (2 ^ (j / q) * q ^ (j / q * q)) * ((q + j % q) * q ^ (j % q)) ≤
          (q + 1) ^ (j + 1) := by
        calc (2 ^ (j / q) * q ^ (j / q * q)) * ((q + j % q) * q ^ (j % q))
            ≤ (q + 1) ^ (j / q * q) * (q + 1) ^ (j % q + 1) := Nat.mul_le_mul hpart1 hpart2
          _ = (q + 1) ^ (j / q * q + j % q + 1) := by rw [← pow_add, add_assoc]
          _ = (q + 1) ^ (j + 1) := by rw [Nat.div_add_mod']
      exact Nat.mul_le_mul_right _ hprod
    have htele : ∀ m : ℕ,
        (q - 1) * ∑ j ∈ range m, (q + 1) ^ j * 2 ^ (m - 1 - j) + 2 ^ m = (q + 1) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ]
        have hshift : ∑ j ∈ range k, (q + 1) ^ j * 2 ^ (k - j) =
            2 * ∑ j ∈ range k, (q + 1) ^ j * 2 ^ (k - 1 - j) := by
          rw [mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := mem_range.mp hj
          have hsub : k - j = (k - 1 - j) + 1 := by omega
          rw [hsub, pow_succ]; ring
        have hstep : ∑ j ∈ range k, (q + 1) ^ j * 2 ^ (k + 1 - 1 - j) =
            2 * ∑ j ∈ range k, (q + 1) ^ j * 2 ^ (k - 1 - j) := by
          simpa using hshift
        rw [hstep, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
        zify [show 1 ≤ q by omega] at ih ⊢
        rw [pow_succ, pow_succ]
        nlinarith
    have hsum_le : (q - 1) * ∑ j ∈ range n, (q + 1) ^ (j + 1) * 2 ^ (n - j) ≤
        2 * (q + 1) ^ (n + 1) := by
      have hfactor : ∑ j ∈ range n, (q + 1) ^ (j + 1) * 2 ^ (n - j) =
          2 * (q + 1) * ∑ j ∈ range n, (q + 1) ^ j * 2 ^ (n - 1 - j) := by
        rw [mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := mem_range.mp hj
        have hsub : n - j = (n - 1 - j) + 1 := by omega
        rw [hsub, pow_succ, pow_succ]; ring
      rw [hfactor]
      have ht := htele n
      have ht_le : (q - 1) * ∑ j ∈ range n, (q + 1) ^ j * 2 ^ (n - 1 - j) ≤ (q + 1) ^ n :=
        ht ▸ Nat.le_add_right _ _
      calc (q - 1) * (2 * (q + 1) * ∑ j ∈ range n, (q + 1) ^ j * 2 ^ (n - 1 - j))
          = 2 * (q + 1) * ((q - 1) * ∑ j ∈ range n, (q + 1) ^ j * 2 ^ (n - 1 - j)) := by ring
        _ ≤ 2 * (q + 1) * (q + 1) ^ n := Nat.mul_le_mul_left _ ht_le
        _ = 2 * (q + 1) ^ (n + 1) := by rw [pow_succ']; ring
    calc (q - 1) * 2 ^ n * K.card
        = (q - 1) * (2 ^ n * K.card) := mul_assoc _ _ _
      _ ≤ (q - 1) * (2 ^ n * ∑ j ∈ range n, (q + j % q) * 2 ^ (j / q) * (q / 2) ^ j) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hKcard)
      _ = (q - 1) * ∑ j ∈ range n, 2 ^ n * ((q + j % q) * 2 ^ (j / q) * (q / 2) ^ j) := by
          rw [mul_sum]
      _ ≤ (q - 1) * ∑ j ∈ range n, (q + 1) ^ (j + 1) * 2 ^ (n - j) :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum fun j hj => hterm_le j (mem_range.mp hj))
      _ ≤ 2 * (q + 1) ^ (n + 1) := hsum_le
  · obtain ⟨hK, hKcard⟩ := isKakeyaSet_and_card_oddKakeyaSet F hchar hn
    refine ⟨oddKakeyaSet F n, hK, hlb _ hK, ?_⟩
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
    have h2S := two_mul_card_sq_image h2
    set s := (q + 1) / 2
    have h2s : 2 * s = q + 1 := by omega
    have hK_le : (oddKakeyaSet F n).card ≤ 2 * s ^ n + s ^ (n - 1) :=
      hKcard.trans (Nat.sub_le _ _)
    have hpow_n : 2 ^ n * s ^ n = (q + 1) ^ n := by rw [← mul_pow, h2s]
    have hpow_nm1 : 2 ^ n * s ^ (n - 1) = 2 * (q + 1) ^ (n - 1) := by
      have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
      rw [h2n, mul_assoc, ← mul_pow, h2s]
    have hq1_n : (q + 1) ^ n = (q + 1) * (q + 1) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn]
    have hq1_n1 : (q + 1) ^ (n + 1) = (q + 1) ^ 2 * (q + 1) ^ (n - 1) := by
      rw [pow_succ', hq1_n]; ring
    calc (q - 1) * 2 ^ n * (oddKakeyaSet F n).card
        ≤ (q - 1) * (2 ^ n * (2 * s ^ n + s ^ (n - 1))) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hK_le)
      _ = (q - 1) * (2 * (2 ^ n * s ^ n) + 2 ^ n * s ^ (n - 1)) := by ring
      _ = (q - 1) * (2 * (q + 1) ^ n + 2 * (q + 1) ^ (n - 1)) := by rw [hpow_n, hpow_nm1]
      _ = 2 * ((q - 1) * (q + 2)) * (q + 1) ^ (n - 1) := by rw [hq1_n]; ring
      _ ≤ 2 * (q + 1) ^ 2 * (q + 1) ^ (n - 1) := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 ?_)
          zify [show 1 ≤ q by omega]; nlinarith
      _ = 2 * (q + 1) ^ (n + 1) := by rw [hq1_n1]; ring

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
  · rw [hA0, mul_zero, zero_pow (by omega)]; exact Nat.zero_le _
  · have hA_ne : A.Nonempty := card_pos.mp (Nat.pos_of_ne_zero hA0)
    have hB_pos : 1 ≤ B.card := by
      obtain ⟨u, hu⟩ := hA_ne
      obtain ⟨x, hxE, _⟩ := mem_image.mp hu
      have hpos : 0 < (univ.filter fun t : F => lagrangeCurveMerger α x t ∈ B).card := by
        have := hhit x hxE; omega
      obtain ⟨t, ht⟩ := card_pos.mp hpos
      exact card_pos.mpr ⟨lagrangeCurveMerger α x t, (mem_filter.mp ht).right⟩
    by_cases hsmall : A.card ≤ q ^ (n - 1) ∨ h = k - 1
    · have hbase : h * A.card ≤ (k - 1) * A.card + (h - (k - 1)) * q ^ (n - 1) := by
        rcases hsmall with hAq | rfl
        · calc h * A.card
              = (k - 1) * A.card + (h - (k - 1)) * A.card := by
                  rw [← add_mul, Nat.add_sub_of_le hhk]
            _ ≤ (k - 1) * A.card + (h - (k - 1)) * q ^ (n - 1) :=
                Nat.add_le_add_left (Nat.mul_le_mul_left _ hAq) _
        · rw [Nat.sub_self, zero_mul, add_zero]
      calc (h * A.card) ^ n
          = 1 * (h * A.card) ^ n := (one_mul _).symm
        _ ≤ B.card * ((k - 1) * A.card + (h - (k - 1)) * q ^ (n - 1)) ^ n :=
            Nat.mul_le_mul hB_pos (Nat.pow_le_pow_left hbase n)
    · push Not at hsmall
      obtain ⟨hAq, hh_ne⟩ := hsmall
      have hhk_lt : k - 1 < h := lt_of_le_of_ne hhk hh_ne.symm
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      have hqnm1_pos : (0 : ℝ) < (q : ℝ) ^ (n - 1) := pow_pos hq_pos (n - 1)
      have hqn : (q : ℝ) ^ n = (q : ℝ) * (q : ℝ) ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      set δ : ℝ := (h : ℝ) / (q : ℝ)
      have hδ0 : 0 < δ := div_pos (by exact_mod_cast (by omega : 0 < h)) hq_pos
      have hδq : (k - 1 : ℝ) < δ * (q : ℝ) := by
        have h1 : δ * (q : ℝ) = (h : ℝ) := div_mul_cancel₀ _ hq_pos.ne'
        rw [h1]
        have : ((k - 1 : ℕ) : ℝ) < (h : ℝ) := by exact_mod_cast hhk_lt
        rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
      have hU : (q : ℝ) ^ (n - 1) ≤ (A.card : ℝ) := by exact_mod_cast hAq.le
      have hcov : ∀ u ∈ A, ∃ x : Fin k → Fin n → F, x j₀ = u ∧
          δ * (q : ℝ) ≤ ((univ.filter fun y : F => lagrangeCurveMerger α x y ∈ B).card : ℝ) := by
        intro u hu
        obtain ⟨x, hxE, rfl⟩ := mem_image.mp hu
        refine ⟨x, rfl, ?_⟩
        rw [div_mul_cancel₀ _ hq_pos.ne']
        exact_mod_cast hhit x hxE
      have hdkss := card_curveKakeya_ge_dkss hn hk α j₀ hδ0 hδq hU hcov
      dsimp only at hdkss
      set γ : ℝ := (A.card : ℝ) / (q : ℝ) ^ n
      have hnum : γ * δ * (q : ℝ) ^ 2 * (q : ℝ) ^ (n - 1) = ((h * A.card : ℕ) : ℝ) := by
        dsimp only [γ, δ]
        rw [hqn, Nat.cast_mul]
        field_simp [hq_pos.ne', hqnm1_pos.ne']
      have hden_eq : (δ * (q : ℝ) + (γ * (q : ℝ) - 1) * ((k : ℝ) - 1)) * (q : ℝ) ^ (n - 1) =
          (((k - 1) * A.card + (h - (k - 1)) * q ^ (n - 1) : ℕ) : ℝ) := by
        have hγq : γ * (q : ℝ) * (q : ℝ) ^ (n - 1) = (A.card : ℝ) := by
          dsimp only [γ]; rw [hqn]; field_simp [hq_pos.ne', hqnm1_pos.ne']
        have hδq_eq : δ * (q : ℝ) = (h : ℝ) := div_mul_cancel₀ _ hq_pos.ne'
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_sub hhk, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        calc (δ * (q : ℝ) + (γ * (q : ℝ) - 1) * ((k : ℝ) - 1)) * (q : ℝ) ^ (n - 1)
            = (h : ℝ) * (q : ℝ) ^ (n - 1) +
                (γ * (q : ℝ) * (q : ℝ) ^ (n - 1) - (q : ℝ) ^ (n - 1)) * ((k : ℝ) - 1) := by
                  rw [hδq_eq]; ring
          _ = (h : ℝ) * (q : ℝ) ^ (n - 1) + ((A.card : ℝ) - (q : ℝ) ^ (n - 1)) * ((k : ℝ) - 1) := by
                rw [hγq]
          _ = ((k : ℝ) - 1) * (A.card : ℝ) + ((h : ℝ) - ((k : ℝ) - 1)) * (q : ℝ) ^ (n - 1) := by
                ring
      have hD_pos : 0 < (((k - 1) * A.card + (h - (k - 1)) * q ^ (n - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by
          have : 1 ≤ (k - 1) * A.card := Nat.mul_pos (by omega) (by omega)
          omega : 0 < (k - 1) * A.card + (h - (k - 1)) * q ^ (n - 1))
      have hfrac : γ * δ * (q : ℝ) ^ 2 / (δ * (q : ℝ) + (γ * (q : ℝ) - 1) * ((k : ℝ) - 1)) =
          ((h * A.card : ℕ) : ℝ) /
            (((k - 1) * A.card + (h - (k - 1)) * q ^ (n - 1) : ℕ) : ℝ) := by
        rw [← hnum, ← hden_eq, mul_div_mul_right _ _ hqnm1_pos.ne']
      rw [hfrac, div_pow, div_le_iff₀ (pow_pos hD_pos n)] at hdkss
      have hcast : (((h * A.card) ^ n : ℕ) : ℝ) ≤
          ((B.card * ((k - 1) * A.card + (h - (k - 1)) * q ^ (n - 1)) ^ n : ℕ) : ℝ) := by
        simpa [Nat.cast_mul, Nat.cast_pow] using hdkss
      exact_mod_cast hcast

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
  let α : Fin 2 ↪ F :=
    ⟨![(0 : F), 1], fun i j hij => by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij zero_ne_one
      · exact absurd hij.symm zero_ne_one
      · rfl⟩
  have hmerger_line : ∀ (x u : Fin n → F) (t : F),
      lagrangeCurveMerger α ![x, x + u] t = x + t • u := by
    intro x u t
    ext j
    simp only [lagrangeCurveMerger, lagrangeCurvePoly, Lagrange.interpolate_apply,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have hα0 : α 0 = 0 := rfl
    have hα1 : α 1 = 1 := rfl
    have hb0 : (Lagrange.basis (univ : Finset (Fin 2)) α 0).eval t = 1 - t := by
      have her : (univ.erase (0 : Fin 2)) = {1} := by decide
      simp only [Lagrange.basis, Lagrange.basisDivisor, her, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Finset.prod_singleton,
        hα0, hα1, zero_sub, inv_neg, inv_one]
      ring
    have hb1 : (Lagrange.basis (univ : Finset (Fin 2)) α 1).eval t = t := by
      have her : (univ.erase (1 : Fin 2)) = {0} := by decide
      simp only [Lagrange.basis, Lagrange.basisDivisor, her, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Finset.prod_singleton,
        hα0, hα1, sub_zero, inv_one]
      ring
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_C, hb0, hb1]
    ring
  let E : Finset (Fin 2 → Fin n → F) := univ.image fun x => ![x, x + v x]
  have hhit : ∀ p ∈ E, q - d ≤ (univ.filter fun t : F => lagrangeCurveMerger α p t ∈ B).card := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := mem_image.mp hp
    simp_rw [hmerger_line x (v x)]
    exact hv x
  have hbound := dkss_lagrangeCurveMerger_all_card_bound hn (le_refl 2)
    (by omega : 2 - 1 ≤ q - d) α E 0 B hhit
  have hA_eq : (E.image fun p => p 0) = univ := by
    ext x
    simp only [mem_image, E, mem_univ, true_and, iff_true]
    exact ⟨![x, x + v x], ⟨x, rfl⟩, rfl⟩
  have hA_card : (E.image fun p => p 0).card = q ^ n := by
    rw [hA_eq, card_univ, Fintype.card_fun, Fintype.card_fin]
  dsimp only at hbound
  rw [hA_card] at hbound
  have hqn : q ^ n = q * q ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have h1 : ((q - d) * q) ^ n ≤ B.card * (2 * q - d - 1) ^ n := by
    have hlhs : ((q - d) * q ^ n) ^ n = ((q - d) * q) ^ n * (q ^ (n - 1)) ^ n := by
      rw [hqn, ← mul_assoc, mul_pow]
    have hrhs : (2 - 1) * q ^ n + (q - d - (2 - 1)) * q ^ (n - 1) =
        (2 * q - d - 1) * q ^ (n - 1) := by
      rw [hqn]
      have : q + (q - d - 1) = 2 * q - d - 1 := by omega
      calc (2 - 1) * (q * q ^ (n - 1)) + (q - d - (2 - 1)) * q ^ (n - 1)
          = (q + (q - d - 1)) * q ^ (n - 1) := by ring
        _ = (2 * q - d - 1) * q ^ (n - 1) := by rw [this]
    rw [hlhs, hrhs] at hbound
    conv_rhs at hbound => rw [mul_pow, ← mul_assoc]
    exact Nat.le_of_mul_le_mul_right hbound (pow_pos (pow_pos (by omega) _) n)
  have h2 : (q - d) ^ n ≤ B.card * 2 ^ n := by
    have hle : 2 * q - d - 1 ≤ 2 * q := by omega
    have hmul : ((q - d) * q) ^ n ≤ B.card * (2 * q) ^ n :=
      h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle n))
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
    have hlines : ∀ x : Fin (m + 1) → F, ∃ v : Fin (m + 1) → F,
        q - 1 ≤ (univ.filter fun t : F => x + t • v ∈ N).card := by
      intro x
      obtain ⟨v, _, hv⟩ := hN x
      refine ⟨v, ?_⟩
      have hsub : univ.erase (0 : F) ⊆ univ.filter fun t : F => x + t • v ∈ N := by
        intro t ht
        exact mem_filter.mpr ⟨mem_univ _, hv t (mem_erase.mp ht).left⟩
      have hle := card_le_card hsub
      rwa [card_erase_of_mem (mem_univ _), card_univ] at hle
    have hcond := (corrupted_line_condenser_card_bound (Nat.succ_pos m) (by omega : 1 < q)
      N hlines).left
    have h2q : 2 * q - 1 - 1 = 2 * (q - 1) := by omega
    rw [h2q, mul_pow, mul_pow, mul_comm (2 ^ (m + 1)), ← mul_assoc, mul_comm N.card,
      mul_assoc] at hcond
    exact Nat.le_of_mul_le_mul_left hcond (pow_pos (by omega : 0 < q - 1) (m + 1))

end Cslib.FiniteFieldKakeya
