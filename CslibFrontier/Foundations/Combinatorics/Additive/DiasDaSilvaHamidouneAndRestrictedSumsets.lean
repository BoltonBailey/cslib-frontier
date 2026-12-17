/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Foundations.Data.Nat.Choose.Two
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Ring

/-!
# Restricted sumsets: Alon–Nathanson–Ruzsa, Dias da Silva–Hamidoune, Snevily, and Olson

Pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`) formalization of the polynomial
method for restricted sumsets via `Mathlib.Combinatorics.Nullstellensatz`, paired with matching
unit-exact extremals and complete three-tier composite classifications on `ZMod n`:

1. **Alon–Nathanson–Ruzsa (1996) polynomial-restricted sumset theorem & exact
   Vandermonde–multinomial determinant laws** (`card_weightedPolyRestrictedSumset_ge`,
   `card_polyRestrictedSumset_ge`, `factorial_mul_coeff_sum_pow_mul_vandermonde`,
   `factorial_mul_coeff_weighted_sum_pow_mul_vandermonde`).
2. **Erdős–Heilbronn (1964) & all-`k` Dias da Silva–Hamidoune (1994)** across every field of
   prime characteristic `p` (including `ZMod p` and all extensions `𝔽_{p^e}`, even for `|A|, k > p`)
   and characteristic `0`, plus `k`-fold and binary linear forms with distinct nonzero weights
   (`card_restrictedKSumset_ge_charP`, `card_restrictedKSumset_ge_charZero`,
   `card_restrictedSumset_self_ge_charP`, `card_restrictedSumset_self_ge_charZero`,
   `card_restrictedSumset_ge_of_card_ne_charP`, `card_restrictedSumset_ge_of_card_ne_charZero`,
   `card_weightedRestrictedKSumset_ge_charZero`, `card_weightedRestrictedKSumset_ge_charP`,
   `card_binaryWeightedRestrictedSumset_ge_charP`).
3. **Alon's (2000) list-Snevily & odd-prime cyclic Snevily pincer** (`dyson_vandermonde_sq_coeff`,
   `alon_list_snevily`, `snevily_zmod_odd_prime`, `not_snevily_zmod_even`).
4. **Unit-exact Erdős–Heilbronn subset-sum pincer `min(p, ⌊(|A| + 1)² / 4⌋ + 1)` & the
   Olson (1968) / Dias da Silva–Hamidoune (1994) `4 p ≤ |A|² + 6` all-residue nonempty
   subset-sum theorem** (`card_finsetSubsetSums_ge_charP`, `exists_finsetSubsetSums_card_eq_zmod`,
   `olson_forall_exists_nonempty_subset_sum_eq`, `exists_zero_sum_free_subset_zmod`).
5. **Unit-exact AP attainment & three-tier exact `ZMod n` (`n ≥ 2`) modular dichotomies**
   (`card_restrictedKSumset_ap_zmod`, `card_restrictedSumset_ap_zmod_of_lt`,
   `asymErdosHeilbronn_zmod_iff_prime` [`↔ n.Prime`], `diasDaSilvaHamidoune_zmod_iff`
   [`↔ n.Prime ∨ n = 4`], `erdosHeilbronn_self_zmod_iff` [`↔ n.Prime ∨ n = 4 ∨ n = 9`]).

## Main definitions

* `Cslib.Combinatorics.Additive.weightedPolyRestrictedSumset`,
  `Cslib.Combinatorics.Additive.polyRestrictedSumset`: polynomial-restricted linear combinations.
* `Cslib.Combinatorics.Additive.restrictedSumset`, `Cslib.Combinatorics.Additive.restrictedKSumset`,
  `Cslib.Combinatorics.Additive.weightedRestrictedKSumset`: binary, `k`-fold, and weighted `k`-fold
  restricted sumsets.
* `Cslib.Combinatorics.Additive.finsetSubsetSums`: full subset-sum set `Σ(A)`.
* `Cslib.Combinatorics.Additive.vandermondeMvPoly`: multivariate Vandermonde polynomial
  `∏_{i < j} (X_j - X_i)`.

## Main results

* `Cslib.Combinatorics.Additive.card_weightedPolyRestrictedSumset_ge`,
  `Cslib.Combinatorics.Additive.card_polyRestrictedSumset_ge`: weighted and unweighted
  Alon–Nathanson–Ruzsa theorems.
* `Cslib.Combinatorics.Additive.factorial_mul_coeff_sum_pow_mul_vandermonde`,
  `Cslib.Combinatorics.Additive.factorial_mul_coeff_weighted_sum_pow_mul_vandermonde`:
  exact Vandermonde–multinomial determinant identities.
* `Cslib.Combinatorics.Additive.card_restrictedKSumset_ge_charP`,
  `Cslib.Combinatorics.Additive.card_restrictedKSumset_ge_charZero`: all-field Dias da
  Silva–Hamidoune bounds.
* `Cslib.Combinatorics.Additive.card_restrictedSumset_self_ge_charP`,
  `Cslib.Combinatorics.Additive.card_restrictedSumset_ge_of_card_ne_charP`,
  `Cslib.Combinatorics.Additive.card_weightedRestrictedKSumset_ge_charP`,
  `Cslib.Combinatorics.Additive.card_binaryWeightedRestrictedSumset_ge_charP`: symmetric,
  asymmetric, and weighted Erdős–Heilbronn laws.
* `Cslib.Combinatorics.Additive.dyson_vandermonde_sq_coeff`,
  `Cslib.Combinatorics.Additive.alon_list_snevily`,
  `Cslib.Combinatorics.Additive.snevily_zmod_odd_prime`,
  `Cslib.Combinatorics.Additive.not_snevily_zmod_even`: Dyson–Vandermonde identity, list-Snevily,
  odd-prime cyclic Snevily, and even-order Hall–Paige obstruction.
* `Cslib.Combinatorics.Additive.card_finsetSubsetSums_ge_charP`,
  `Cslib.Combinatorics.Additive.exists_finsetSubsetSums_card_eq_zmod`,
  `Cslib.Combinatorics.Additive.olson_forall_exists_nonempty_subset_sum_eq`,
  `Cslib.Combinatorics.Additive.exists_zero_sum_free_subset_zmod`: subset-sum pincer and the
  Olson (1968) / Dias da Silva–Hamidoune (1994) all-residue subset-sum bound.
* `Cslib.Combinatorics.Additive.card_restrictedKSumset_ap_zmod`,
  `Cslib.Combinatorics.Additive.card_restrictedSumset_ap_zmod_of_lt`,
  `Cslib.Combinatorics.Additive.asymErdosHeilbronn_zmod_iff_prime`,
  `Cslib.Combinatorics.Additive.diasDaSilvaHamidoune_zmod_iff`,
  `Cslib.Combinatorics.Additive.erdosHeilbronn_self_zmod_iff`: AP extremals and three-tier `ZMod n`
  classifications.

## References

* [P. Erdős and H. Heilbronn, *On the addition of residue classes mod `p`*, Acta Arith.
  9(2):149–159, 1964][ErdosHeilbronn1964]
* [J. E. Olson, *An addition theorem mod `p`*, J. Combin. Theory 5(1):45–52, 1968][Olson1968]
* [J. A. Dias da Silva and Y. O. Hamidoune, *Cyclic spaces for Grassmann derivatives and additive
  theory*, Bull. London Math. Soc. 26(2):140–146, 1994][DiasDaSilvaHamidoune1994]
* [N. Alon, M. B. Nathanson, and I. Z. Ruzsa, *Adding distinct congruence classes modulo a prime*,
  Amer. Math. Monthly 102(3):250–255, 1995][AlonNathansonRuzsa1995]
* [N. Alon, M. B. Nathanson, and I. Z. Ruzsa, *The polynomial method and restricted sums of
  congruence classes*, J. Number Theory 56(2):404–417, 1996][AlonNathansonRuzsa1996]
* [N. Alon, *Additive Latin transversals*, Israel J. Math. 117:125–130, 2000][Alon2000]
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.Additive

open scoped BigOperators

/-! ### 1. Core restricted-sumset definitions & Vandermonde multivariate polynomial -/

/-- Weighted polynomial-restricted sumset `{ ∑ i, α i * a i | a ∈ ∏ i, A i, eval a Q ≠ 0 }`. -/
@[expose] def weightedPolyRestrictedSumset {K : Type*} [CommRing K] [DecidableEq K] {k : ℕ}
    (α : Fin k → K) (A : Fin k → Finset K) (Q : MvPolynomial (Fin k) K) : Finset K :=
  ((Fintype.piFinset A).filter fun a => MvPolynomial.eval a Q ≠ 0).image
    fun a => ∑ i : Fin k, α i * a i

/-- Unweighted polynomial-restricted sumset `{ ∑ i, a i | a ∈ ∏ i, A i, eval a Q ≠ 0 }`. -/
@[expose] def polyRestrictedSumset {K : Type*} [CommRing K] [DecidableEq K] {k : ℕ}
    (A : Fin k → Finset K) (Q : MvPolynomial (Fin k) K) : Finset K :=
  ((Fintype.piFinset A).filter fun a => MvPolynomial.eval a Q ≠ 0).image
    fun a => ∑ i : Fin k, a i

/-- Binary restricted sumset `A ˆ+ B = { a + b | a ∈ A, b ∈ B, a ≠ b }`. -/
@[expose] def restrictedSumset {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A B : Finset G) : Finset G :=
  ((A ×ˢ B).filter fun p => p.fst ≠ p.snd).image fun p => p.fst + p.snd

/-- `k`-fold restricted sumset `k^∧ A = { ∑ x ∈ T, x | T ⊆ A, T.card = k }`. -/
@[expose] def restrictedKSumset {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (k : ℕ) (A : Finset G) : Finset G :=
  (A.powersetCard k).image fun T => ∑ x ∈ T, x

/-- Weighted `k`-fold restricted sumset `{ ∑ i, α i * a i | a : Fin k → A injective }`. -/
@[expose] def weightedRestrictedKSumset {R : Type*} [CommSemiring R] [DecidableEq R] {k : ℕ}
    (α : Fin k → R) (A : Finset R) : Finset R :=
  ((Fintype.piFinset fun _ : Fin k => A).filter fun a =>
    ∀ i j : Fin k, i ≠ j → a i ≠ a j).image fun a => ∑ i : Fin k, α i * a i

/-- Full subset-sum set `Σ(A) = { ∑ x ∈ T, x | T ⊆ A }`. -/
@[expose] def finsetSubsetSums {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A : Finset G) : Finset G :=
  A.powerset.image fun T => ∑ x ∈ T, x

/-- Multivariate Vandermonde polynomial `∏_{i < j} (X_j - X_i)` in `k` variables. -/
@[expose] noncomputable def vandermondeMvPoly (R : Type*) [CommRing R] (k : ℕ) :
    MvPolynomial (Fin k) R :=
  ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X j - MvPolynomial.X i)

/-! ### 2. Alon–Nathanson–Ruzsa (1996) theorem & exact Vandermonde–multinomial identities -/

private theorem prod_add_C_eq_prod_add_rem {K : Type*} [CommRing K] {ι σ : Type*}
    (s : Finset ι) (f : ι → MvPolynomial σ K) (hf : ∀ x ∈ s, (f x).totalDegree ≤ 1)
    (c : ι → K) :
    ∃ R : MvPolynomial σ K,
      (∏ x ∈ s, (f x + MvPolynomial.C (c x))) = (∏ x ∈ s, f x) + R ∧
      (R = 0 ∨ R.totalDegree < s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, Or.inl rfl⟩
  | @insert a s ha ih =>
    have hfs : ∀ x ∈ s, (f x).totalDegree ≤ 1 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    obtain ⟨R, hprod, hR⟩ := ih hfs
    have hfa : (f a).totalDegree ≤ 1 := hf a (Finset.mem_insert_self a s)
    have hprod_deg : (∏ x ∈ s, f x).totalDegree ≤ s.card := by total_degree
    refine ⟨f a * R + MvPolynomial.C (c a) * (∏ x ∈ s, f x) + MvPolynomial.C (c a) * R, ?_, ?_⟩
    · rw [Finset.prod_insert ha, Finset.prod_insert ha, hprod]
      ring
    · right
      rw [Finset.card_insert_of_notMem ha]
      refine Nat.lt_succ_of_le ?_
      rcases hR with rfl | hdeg
      · simp only [mul_zero, add_zero]
        total_degree
      · total_degree

private theorem coeff_eq_zero_of_totalDegree_lt_sum {K : Type*} [CommSemiring K] {k : ℕ}
    {P : MvPolynomial (Fin k) K} {d : Fin k → ℕ}
    (hlt : P.totalDegree < ∑ i : Fin k, d i) :
    P.coeff (Finsupp.equivFunOnFinite.symm d) = 0 := by
  by_contra hne
  have hmem : Finsupp.equivFunOnFinite.symm d ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr hne
  have hle : (Finsupp.equivFunOnFinite.symm d).sum (fun _ e => e) ≤ P.totalDegree :=
    MvPolynomial.le_totalDegree hmem
  have hsum : (Finsupp.equivFunOnFinite.symm d).sum (fun _ e => e) = ∑ i : Fin k, d i := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rfl
  omega

/-- **Alon–Nathanson–Ruzsa (1996) weighted polynomial-restricted sumset theorem** over any field. -/
theorem card_weightedPolyRestrictedSumset_ge {K : Type*} [Field K] [DecidableEq K] {k N : ℕ}
    (α : Fin k → K) (A : Fin k → Finset K) (hA : ∀ i : Fin k, (A i).Nonempty)
    (Q : MvPolynomial (Fin k) K) (hdeg : N + Q.totalDegree = ∑ i : Fin k, ((A i).card - 1))
    (hcoeff : ((∑ i : Fin k, MvPolynomial.C (α i) * MvPolynomial.X i) ^ N * Q).coeff
      (Finsupp.equivFunOnFinite.symm fun i => (A i).card - 1) ≠ 0) :
    N + 1 ≤ (weightedPolyRestrictedSumset α A Q).card := by
  by_contra hlt
  let E : Finset K := weightedPolyRestrictedSumset α A Q
  have hE_le : E.card ≤ N := by dsimp only [E]; omega
  let L : MvPolynomial (Fin k) K := ∑ i : Fin k, MvPolynomial.C (α i) * MvPolynomial.X i
  have hL : L.totalDegree ≤ 1 := by total_degree
  obtain ⟨R, hprod_add, hR⟩ := prod_add_C_eq_prod_add_rem E (fun _ => L) (fun _ _ => hL) (- ·)
  have hprod : (∏ e ∈ E, (L - MvPolynomial.C e)) = L ^ E.card + R := by
    have hcongr : (∏ e ∈ E, (L - MvPolynomial.C e)) = ∏ e ∈ E, (L + MvPolynomial.C (-e)) :=
      Finset.prod_congr rfl fun e _ => by rw [map_neg, sub_eq_add_neg]
    rw [hcongr, hprod_add, Finset.prod_const]
  let H : MvPolynomial (Fin k) K := (∏ e ∈ E, (L - MvPolynomial.C e)) * L ^ (N - E.card)
  let P : MvPolynomial (Fin k) K := H * Q
  let t : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (A i).card - 1
  have hP_split : P = L ^ N * Q + R * L ^ (N - E.card) * Q := by
    have hpow : E.card + (N - E.card) = N := Nat.add_sub_of_le hE_le
    calc P = (L ^ E.card + R) * L ^ (N - E.card) * Q := by simp only [P, H, hprod]
      _ = L ^ E.card * L ^ (N - E.card) * Q + R * L ^ (N - E.card) * Q := by ring
      _ = L ^ (E.card + (N - E.card)) * Q + R * L ^ (N - E.card) * Q := by rw [pow_add]
      _ = L ^ N * Q + R * L ^ (N - E.card) * Q := by rw [hpow]
  have hrem_deg : R = 0 ∨
      (R * L ^ (N - E.card) * Q).totalDegree < ∑ i : Fin k, ((A i).card - 1) := by
    rcases hR with rfl | hRdeg
    · exact Or.inl rfl
    · right
      have h2 : (R * L ^ (N - E.card) * Q).totalDegree ≤
          R.totalDegree + (N - E.card) + Q.totalDegree := by total_degree
      omega
  have hrem_coeff : (R * L ^ (N - E.card) * Q).coeff t = 0 := by
    rcases hrem_deg with rfl | hlt
    · simp
    · exact coeff_eq_zero_of_totalDegree_lt_sum hlt
  have hP_coeff : P.coeff t ≠ 0 := by
    rw [hP_split, AddMonoidAlgebra.coeff_add, add_apply, hrem_coeff, add_zero]
    exact hcoeff
  have ht_deg : t.degree = ∑ i : Fin k, ((A i).card - 1) := by
    change t.sum (fun _ e => e) = _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    rfl
  have hP_deg_le : P.totalDegree ≤ t.degree := by
    rcases hrem_deg with rfl | hlt
    · total_degree [hP_split, ht_deg, zero_mul, add_zero]
    · total_degree [hP_split, ht_deg]
  have hP_deg_ge : t.degree ≤ P.totalDegree :=
    MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hP_coeff)
  have hP_deg : P.totalDegree = t.degree := le_antisymm hP_deg_le hP_deg_ge
  have htA : ∀ i : Fin k, t i < (A i).card := fun i => by
    change (A i).card - 1 < (A i).card
    have hpos : 0 < (A i).card := Finset.Nonempty.card_pos (hA i)
    omega
  obtain ⟨a, haA, haP⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
    P t hP_coeff hP_deg A htA
  have hQ_ne : MvPolynomial.eval a Q ≠ 0 := fun hQ0 => haP (by simp [P, map_mul, hQ0])
  have hs_mem : (∑ i : Fin k, α i * a i) ∈ E :=
    Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr haA, hQ_ne⟩, rfl⟩
  have hL_eval : MvPolynomial.eval a L = ∑ i : Fin k, α i * a i := by
    simp [L, map_sum, map_mul]
  have hprod_zero : MvPolynomial.eval a (∏ e ∈ E, (L - MvPolynomial.C e)) = 0 := by
    rw [map_prod]
    refine Finset.prod_eq_zero hs_mem ?_
    simp [map_sub, hL_eval]
  apply haP
  simp [P, H, map_mul, hprod_zero]

/-- **Alon–Nathanson–Ruzsa (1996) unweighted polynomial-restricted sumset theorem**. -/
theorem card_polyRestrictedSumset_ge {K : Type*} [Field K] [DecidableEq K] {k N : ℕ}
    (A : Fin k → Finset K) (hA : ∀ i : Fin k, (A i).Nonempty)
    (Q : MvPolynomial (Fin k) K) (hdeg : N + Q.totalDegree = ∑ i : Fin k, ((A i).card - 1))
    (hcoeff : ((∑ i : Fin k, MvPolynomial.X i) ^ N * Q).coeff
      (Finsupp.equivFunOnFinite.symm fun i => (A i).card - 1) ≠ 0) :
    N + 1 ≤ (polyRestrictedSumset A Q).card := by
  have heq : weightedPolyRestrictedSumset (fun _ : Fin k => (1 : K)) A Q =
      polyRestrictedSumset A Q := by
    simp only [weightedPolyRestrictedSumset, polyRestrictedSumset, one_mul]
  rw [← heq]
  refine card_weightedPolyRestrictedSumset_ge (fun _ : Fin k => (1 : K)) A hA Q hdeg ?_
  simpa only [map_one, one_mul] using hcoeff

private theorem vandermondeMvPoly_eq_det_vandermonde (R : Type*) [CommRing R] (k : ℕ) :
    vandermondeMvPoly R k =
      (Matrix.vandermonde (fun i : Fin k => (MvPolynomial.X i : MvPolynomial (Fin k) R))).det :=
  (Matrix.det_vandermonde _).symm

private theorem vandermondeMvPoly_eq_sum_perm (R : Type*) [CommRing R] (k : ℕ) :
    vandermondeMvPoly R k =
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) •
        ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ (σ i).val := by
  rw [vandermondeMvPoly_eq_det_vandermonde, ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => rfl

private theorem sum_fin_val_eq_choose_two (k : ℕ) :
    (∑ i : Fin k, i.val) = k.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun n => n), Finset.sum_range_id, Nat.choose_two_right]

private theorem sum_perm_val_eq_choose_two {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (∑ i : Fin k, (σ i).val) = k.choose 2 := by
  rw [Equiv.sum_comp σ (fun i : Fin k => i.val), sum_fin_val_eq_choose_two]

private theorem coeff_weighted_sum_pow_mul_prod_X_pow {R : Type*} [CommRing R] {k N : ℕ}
    (α : Fin k → R) (d s : Fin k → ℕ) (hN : N + ∑ i : Fin k, s i = ∑ i : Fin k, d i) :
    ((∑ i : Fin k, MvPolynomial.C (α i) * MvPolynomial.X i) ^ N *
        ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ s i).coeff
      (Finsupp.equivFunOnFinite.symm d) =
      if ∀ i : Fin k, s i ≤ d i then
        (Nat.multinomial Finset.univ (fun i => d i - s i) : R) *
          ∏ i : Fin k, α i ^ (d i - s i)
      else 0 := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.sum_mul, MvPolynomial.coeff_sum]
  have hterm : ∀ e : Fin k → ℕ,
      (((Nat.multinomial Finset.univ e : MvPolynomial (Fin k) R) *
          ∏ i : Fin k, (MvPolynomial.C (α i) * MvPolynomial.X i) ^ e i) *
        ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ s i).coeff
          (Finsupp.equivFunOnFinite.symm d) =
        if ∀ i : Fin k, e i + s i = d i then
          (Nat.multinomial Finset.univ e : R) * ∏ i : Fin k, α i ^ e i
        else 0 := by
    intro e
    have hmul :
        ((Nat.multinomial Finset.univ e : MvPolynomial (Fin k) R) *
            ∏ i : Fin k, (MvPolynomial.C (α i) * MvPolynomial.X i) ^ e i) *
          ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ s i =
          MvPolynomial.C ((Nat.multinomial Finset.univ e : R) * ∏ i : Fin k, α i ^ e i) *
            ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ (e i + s i) := by
      have h1 :
          (∏ i : Fin k, (MvPolynomial.C (α i) * MvPolynomial.X i) ^ e i) =
            MvPolynomial.C (∏ i : Fin k, α i ^ e i) *
              ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ e i := by
        simp only [mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
      have h2 :
          (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ e i) *
            (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ s i) =
            ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ (e i + s i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => (pow_add _ _ _).symm
      rw [h1, map_mul, map_natCast, mul_assoc, mul_assoc, h2, ← mul_assoc]
    rw [hmul, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_prod_X_pow]
    have hiff : Finsupp.equivFunOnFinite.symm d =
        Finsupp.indicator Finset.univ (fun i _ => e i + s i) ↔
        ∀ i : Fin k, e i + s i = d i := by
      constructor
      · intro h i
        have hi := DFunLike.congr_fun h i
        simpa using hi.symm
      · intro h
        ext i
        simpa using (h i).symm
    split_ifs with h1 h2 h2
    · rw [mul_one]
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rw [mul_zero]
  simp_rw [hterm]
  split_ifs with hle
  · let e₀ : Fin k → ℕ := fun i => d i - s i
    have he₀_sum : ∑ i : Fin k, e₀ i = N := by
      have hadd : ∑ i : Fin k, (e₀ i + s i) = ∑ i : Fin k, d i :=
        Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
      rw [Finset.sum_add_distrib] at hadd
      omega
    have he₀_mem : e₀ ∈ Finset.piAntidiag Finset.univ N :=
      Finset.mem_piAntidiag.mpr ⟨he₀_sum, fun i _ => Finset.mem_univ i⟩
    rw [Finset.sum_eq_single e₀]
    · have hmatch : ∀ i : Fin k, e₀ i + s i = d i := fun i => Nat.sub_add_cancel (hle i)
      exact ite_eq_left hmatch
    · intro e _ hne
      have hnot : ¬ ∀ i : Fin k, e i + s i = d i := by
        intro hall
        apply hne
        funext i
        have := hall i
        dsimp only [e₀]
        omega
      simp [hnot]
    · exact fun h => absurd he₀_mem h
  · refine Finset.sum_eq_zero fun e _ => ?_
    have hnot : ¬ ∀ i : Fin k, e i + s i = d i := fun hall =>
      hle fun i => by have := hall i; omega
    simp [hnot]

private theorem factorial_mul_coeff_weighted_sum_pow_mul_vandermonde_general
    {R : Type*} [CommRing R] {k N : ℕ} (α : Fin k → R) (d : Fin k → ℕ)
    (hN : N + k.choose 2 = ∑ i : Fin k, d i) :
    (∏ i : Fin k, ((d i).factorial : R)) *
      (((∑ i : Fin k, MvPolynomial.C (α i) * MvPolynomial.X i) ^ N *
        vandermondeMvPoly R k).coeff (Finsupp.equivFunOnFinite.symm d)) =
      (N.factorial : R) *
        (Matrix.of fun i j : Fin k =>
          ((d i).descFactorial j.val : R) * α i ^ (d i - j.val)).det := by
  rw [vandermondeMvPoly_eq_sum_perm, Finset.mul_sum, MvPolynomial.coeff_sum, Finset.mul_sum,
    ← Matrix.det_transpose, Matrix.det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul, smul_apply, zsmul_eq_mul,
    Units.smul_def, zsmul_eq_mul]
  have hswap : (∏ i : Fin k, ((d i).factorial : R)) *
      ((Equiv.Perm.sign σ : R) *
        (((∑ i : Fin k, MvPolynomial.C (α i) * MvPolynomial.X i) ^ N *
          ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ (σ i).val).coeff
          (Finsupp.equivFunOnFinite.symm d))) =
      (Equiv.Perm.sign σ : R) *
        ((∏ i : Fin k, ((d i).factorial : R)) *
          (((∑ i : Fin k, MvPolynomial.C (α i) * MvPolynomial.X i) ^ N *
            ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) R) ^ (σ i).val).coeff
            (Finsupp.equivFunOnFinite.symm d))) := by
    ring
  rw [hswap]
  let M : Matrix (Fin k) (Fin k) R :=
    Matrix.of fun a b : Fin k => ((d a).descFactorial b.val : R) * α a ^ (d a - b.val)
  change _ = (N.factorial : R) * ((Equiv.Perm.sign σ : R) * ∏ i : Fin k, M.transpose (σ i) i)
  have hswapR : (N.factorial : R) * ((Equiv.Perm.sign σ : R) * ∏ i : Fin k, M.transpose (σ i) i) =
      (Equiv.Perm.sign σ : R) *
        ((N.factorial : R) *
          ∏ i : Fin k, ((d i).descFactorial (σ i).val : R) * α i ^ (d i - (σ i).val)) := by
    simp only [M, Matrix.transpose_apply, Matrix.of_apply]
    ring
  rw [hswapR]
  congr 1
  rw [coeff_weighted_sum_pow_mul_prod_X_pow α d (fun i => (σ i).val)
    (by rw [sum_perm_val_eq_choose_two]; exact hN)]
  split_ifs with hle
  · have hfac : (∏ i : Fin k, ((d i).factorial : R)) =
        (∏ i : Fin k, ((d i - (σ i).val).factorial : R)) *
          ∏ i : Fin k, ((d i).descFactorial (σ i).val : R) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Nat.cast_mul, Nat.factorial_mul_descFactorial (hle i)]
    have hsum_e : ∑ i : Fin k, (d i - (σ i).val) = N := by
      have hadd : ∑ i : Fin k, ((d i - (σ i).val) + (σ i).val) = ∑ i : Fin k, d i :=
        Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hle i)
      rw [Finset.sum_add_distrib, sum_perm_val_eq_choose_two] at hadd
      omega
    have hmult :
        (∏ i : Fin k, ((d i - (σ i).val).factorial : R)) *
          (Nat.multinomial Finset.univ (fun i => d i - (σ i).val) : R) =
          (N.factorial : R) := by
      have hnat := Nat.multinomial_spec Finset.univ (fun i => d i - (σ i).val)
      rw [hsum_e] at hnat
      rw [← Nat.cast_prod, ← Nat.cast_mul, hnat]
    rw [hfac, Finset.prod_mul_distrib]
    calc ((∏ i : Fin k, ((d i - (σ i).val).factorial : R)) *
            ∏ i : Fin k, ((d i).descFactorial (σ i).val : R)) *
          ((Nat.multinomial Finset.univ (fun i => d i - (σ i).val) : R) *
            ∏ i : Fin k, α i ^ (d i - (σ i).val))
        = ((∏ i : Fin k, ((d i - (σ i).val).factorial : R)) *
            (Nat.multinomial Finset.univ (fun i => d i - (σ i).val) : R)) *
          ((∏ i : Fin k, ((d i).descFactorial (σ i).val : R)) *
            ∏ i : Fin k, α i ^ (d i - (σ i).val)) := by ring
      _ = (N.factorial : R) *
          ((∏ i : Fin k, ((d i).descFactorial (σ i).val : R)) *
            ∏ i : Fin k, α i ^ (d i - (σ i).val)) := by rw [hmult]
  · rw [mul_zero]
    push Not at hle
    obtain ⟨i₀, hi₀⟩ := hle
    have hzero : ∏ i : Fin k, ((d i).descFactorial (σ i).val : R) * α i ^ (d i - (σ i).val) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by rw [Nat.descFactorial_of_lt hi₀]; simp)
    rw [hzero, mul_zero]

private noncomputable def descPoly : ℕ → Polynomial ℤ
  | 0 => 1
  | j + 1 => descPoly j * (Polynomial.X - Polynomial.C (j : ℤ))

private theorem descPoly_monic (j : ℕ) : (descPoly j).Monic := by
  induction j with
  | zero => exact Polynomial.monic_one
  | succ j ih => exact ih.mul (Polynomial.monic_X_sub_C _)

private theorem descPoly_natDegree (j : ℕ) : (descPoly j).natDegree = j := by
  induction j with
  | zero => simp [descPoly]
  | succ j ih =>
    rw [descPoly, (descPoly_monic j).natDegree_mul (Polynomial.monic_X_sub_C _), ih,
      Polynomial.natDegree_X_sub_C]

private theorem descPoly_eval_nat (j n : ℕ) :
    (descPoly j).eval (n : ℤ) = (n.descFactorial j : ℤ) := by
  induction j with
  | zero => simp [descPoly]
  | succ j ih =>
    rw [descPoly, Polynomial.eval_mul, ih, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Nat.descFactorial_succ]
    by_cases hjn : j ≤ n
    · push_cast
      rw [Nat.cast_sub hjn]
      ring
    · have hlt : n < j := Nat.lt_of_not_ge hjn
      rw [Nat.descFactorial_of_lt hlt]
      simp

private theorem det_descFactorial_eq_det_vandermonde {k : ℕ} (d : Fin k → ℕ) :
    (Matrix.of fun i j : Fin k => ((d i).descFactorial j.val : ℤ)).det =
      (Matrix.vandermonde fun i : Fin k => (d i : ℤ)).det := by
  let U : Matrix (Fin k) (Fin k) ℤ := Matrix.of fun s j => (descPoly j.val).coeff s.val
  have hmul : Matrix.of (fun i j : Fin k => ((d i).descFactorial j.val : ℤ)) =
      Matrix.vandermonde (fun i : Fin k => (d i : ℤ)) * U := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.vandermonde_apply, U]
    rw [← descPoly_eval_nat, Polynomial.eval_eq_sum_range' (n := k) (by
      rw [descPoly_natDegree]; exact j.isLt), ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun s _ => mul_comm _ _
  have hU_tri : U.BlockTriangular id := by
    intro s j hlt
    change (descPoly j.val).coeff s.val = 0
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [descPoly_natDegree]; exact hlt)
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    refine Finset.prod_eq_one fun j _ => ?_
    have hlead : (descPoly j.val).leadingCoeff = 1 := (descPoly_monic j.val).leadingCoeff
    rwa [Polynomial.leadingCoeff, descPoly_natDegree] at hlead
  rw [hmul, Matrix.det_mul, hU_det, mul_one]

/-- Exact integer Vandermonde–multinomial identity
`(∏ d_i!) [X^d]((∑ X_i)^N Vand(X)) = N! Vand(d)`. -/
theorem factorial_mul_coeff_sum_pow_mul_vandermonde {k N : ℕ} (d : Fin k → ℕ)
    (hN : N + k.choose 2 = ∑ i : Fin k, d i) :
    (∏ i : Fin k, ((d i).factorial : ℤ)) *
      (((∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ)) ^ N *
        vandermondeMvPoly ℤ k).coeff (Finsupp.equivFunOnFinite.symm d)) =
      (N.factorial : ℤ) * ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((d j : ℤ) - (d i : ℤ)) := by
  have hgen := factorial_mul_coeff_weighted_sum_pow_mul_vandermonde_general
    (fun _ : Fin k => (1 : ℤ)) d hN
  simp only [map_one, one_mul, one_pow, mul_one] at hgen
  rw [hgen, det_descFactorial_eq_det_vandermonde, Matrix.det_vandermonde]

private theorem choose_two_le_mul_pred {k c : ℕ} (hkc : k ≤ c) :
    k.choose 2 ≤ k * (c - 1) := by
  have h2 : 2 * k.choose 2 = k * (k - 1) := Nat.two_mul_choose_two k
  have hle : k * (k - 1) ≤ k * (c - 1) := Nat.mul_le_mul_left k (Nat.sub_le_sub_right hkc 1)
  omega

private theorem sum_card_Ioi_fin (k : ℕ) :
    ∑ i : Fin k, (Finset.Ioi i).card = k.choose 2 := by
  have hbij : ∑ i : Fin k, (Finset.Ioi i).card = ∑ i : Fin k, (Fin.revPerm i).val :=
    Finset.sum_congr rfl fun i _ => by rw [Fin.card_Ioi, Fin.revPerm_apply, Fin.val_rev]; omega
  rw [hbij, Equiv.sum_comp Fin.revPerm (fun i : Fin k => i.val), sum_fin_val_eq_choose_two]

private theorem image_sigma_Ioi_eq_filter_lt (k : ℕ) :
    (Finset.univ.sigma fun i : Fin k => Finset.Ioi i).image (fun p => (p.fst, p.snd)) =
      Finset.univ.filter fun p : Fin k × Fin k => p.fst < p.snd := by
  ext ⟨i, j⟩
  simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and,
    Finset.mem_filter, Prod.mk.injEq]
  exact ⟨fun ⟨⟨a, b⟩, hab, ha, hb⟩ => ha ▸ hb ▸ hab, fun hij => ⟨⟨i, j⟩, hij, rfl, rfl⟩⟩

private theorem prod_Ioi_eq_prod_lt_pairs {M : Type*} [CommMonoid M] {k : ℕ}
    (f : Fin k → Fin k → M) :
    (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, f i j) =
      ∏ p ∈ Finset.univ.filter (fun p : Fin k × Fin k => p.fst < p.snd), f p.fst p.snd := by
  rw [← image_sigma_Ioi_eq_filter_lt, Finset.prod_image, Finset.prod_sigma]
  intro p₁ _ p₂ _ heq
  exact Sigma.ext (Prod.mk.inj heq).left (heq_of_eq (Prod.mk.inj heq).right)

private theorem prod_Ioi_sub_swap {R : Type*} [CommRing R] {k : ℕ} (α : Fin k → R) :
    (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (α j - α i)) =
      (-1 : R) ^ k.choose 2 * ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (α i - α j) := by
  have hflip : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (α j - α i)) =
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((-1 : R) * (α i - α j)) :=
    Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring
  rw [hflip]
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  rw [Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]

private theorem sign_revPerm_int (k : ℕ) :
    (Equiv.Perm.sign (Fin.revPerm (n := k)) : ℤ) = (-1 : ℤ) ^ k.choose 2 := by
  let v : Fin k → ℤ := fun i => (i.val : ℤ)
  have hdet_ne : (Matrix.vandermonde v).det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    intro i j h
    exact Fin.ext (Int.ofNat.inj h)
  have hperm : (Matrix.vandermonde (v ∘ Fin.revPerm)).det =
      (Equiv.Perm.sign (Fin.revPerm (n := k)) : ℤ) * (Matrix.vandermonde v).det := by
    have hsub : Matrix.vandermonde (v ∘ Fin.revPerm) =
        (Matrix.vandermonde v).submatrix Fin.revPerm id := by
      ext i j; rfl
    rw [hsub, Matrix.det_permute]
    rfl
  have hdirect : (Matrix.vandermonde (v ∘ Fin.revPerm)).det =
      (-1 : ℤ) ^ k.choose 2 * (Matrix.vandermonde v).det := by
    rw [Matrix.det_vandermonde, Matrix.det_vandermonde, prod_Ioi_sub_swap v]
    have hsign_sq : ((-1 : ℤ) ^ k.choose 2) * ((-1 : ℤ) ^ k.choose 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [← mul_assoc, hsign_sq, one_mul]
    simp only [Function.comp_apply]
    rw [prod_Ioi_eq_prod_lt_pairs (fun i j => v (Fin.revPerm j) - v (Fin.revPerm i)),
      prod_Ioi_eq_prod_lt_pairs (fun i j => v i - v j)]
    refine Finset.prod_bij (fun p _ => (Fin.revPerm p.snd, Fin.revPerm p.fst)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact Fin.rev_lt_rev.mpr hp
    · intro p₁ _ p₂ _ heq
      have h1 := Fin.revPerm.injective (Prod.mk.inj heq).right
      have h2 := Fin.revPerm.injective (Prod.mk.inj heq).left
      exact Prod.ext h1 h2
    · intro p hp
      refine ⟨(Fin.revPerm p.snd, Fin.revPerm p.fst), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact Fin.rev_lt_rev.mpr hp
      · simp [Fin.rev_rev]
    · intro _ _; rfl
  exact mul_right_cancel₀ hdet_ne (hperm.symm.trans hdirect)

/-- Exact weighted Vandermonde–multinomial identity at equal exponents `d_i = c - 1` (`k ≤ c`). -/
theorem factorial_mul_coeff_weighted_sum_pow_mul_vandermonde {R : Type*} [CommRing R] {k c : ℕ}
    (hkc : k ≤ c) (α : Fin k → R) :
    let N := k * (c - 1) - k.choose 2
    (((c - 1).factorial : R) ^ k) *
      (((∑ i : Fin k, MvPolynomial.C (α i) * MvPolynomial.X i) ^ N *
        vandermondeMvPoly R k).coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k => c - 1)) =
      (N.factorial : R) * (∏ i : Fin k, α i ^ (c - k)) *
        (∏ j : Fin k, ((c - 1).descFactorial j.val : R)) *
        ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (α i - α j) := by
  intro N
  have hchoose_le : k.choose 2 ≤ k * (c - 1) := choose_two_le_mul_pred hkc
  have hN : N + k.choose 2 = ∑ _i : Fin k, (c - 1) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.sub_add_cancel hchoose_le
  have hgen := factorial_mul_coeff_weighted_sum_pow_mul_vandermonde_general α
    (fun _ : Fin k => c - 1) hN
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hgen
  rw [hgen]
  let Vrev : Matrix (Fin k) (Fin k) R := (Matrix.vandermonde α).submatrix id Fin.revPerm
  let Mcol : Matrix (Fin k) (Fin k) R :=
    Matrix.of fun i j => ((c - 1).descFactorial j.val : R) * Vrev i j
  have hmat :
      Matrix.of (fun i j : Fin k => ((c - 1).descFactorial j.val : R) * α i ^ (c - 1 - j.val)) =
        Matrix.of fun i j : Fin k => (α i ^ (c - k)) * Mcol i j := by
    ext i j
    simp only [Matrix.of_apply, Mcol, Vrev, Matrix.submatrix_apply, id_eq, Matrix.vandermonde_apply]
    have hexp : c - 1 - j.val = (c - k) + (Fin.revPerm j).val := by
      rw [Fin.revPerm_apply, Fin.val_rev]
      have hj := j.isLt
      omega
    rw [hexp, pow_add]
    ring
  have hdet_col : Mcol.det =
      (∏ j : Fin k, ((c - 1).descFactorial j.val : R)) * Vrev.det :=
    Matrix.det_mul_row (fun j : Fin k => ((c - 1).descFactorial j.val : R)) Vrev
  have hdet_vrev : Vrev.det =
      ((Equiv.Perm.sign (Fin.revPerm (n := k)) : ℤ) : R) * (Matrix.vandermonde α).det := by
    change ((Matrix.vandermonde α).submatrix id Fin.revPerm).det = _
    rw [Matrix.det_permute']
  rw [hmat, Matrix.det_mul_column, hdet_col, hdet_vrev, sign_revPerm_int, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Matrix.det_vandermonde, prod_Ioi_sub_swap α]
  have hsign_sq : ((-1 : R) ^ k.choose 2) * ((-1 : R) ^ k.choose 2) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (N.factorial : R) *
        ((∏ i : Fin k, α i ^ (c - k)) *
          ((∏ j : Fin k, ((c - 1).descFactorial j.val : R)) *
            ((-1 : R) ^ k.choose 2 *
              ((-1 : R) ^ k.choose 2 * ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (α i - α j)))))
      = (N.factorial : R) * (∏ i : Fin k, α i ^ (c - k)) *
          (∏ j : Fin k, ((c - 1).descFactorial j.val : R)) *
          (((-1 : R) ^ k.choose 2 * (-1 : R) ^ k.choose 2) *
            ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (α i - α j)) := by ring
    _ = (N.factorial : R) * (∏ i : Fin k, α i ^ (c - k)) *
          (∏ j : Fin k, ((c - 1).descFactorial j.val : R)) *
          ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (α i - α j) := by rw [hsign_sq, one_mul]

/-! ### 3. Dias da Silva–Hamidoune (1994), Erdős–Heilbronn (1964), & weighted `k`-fold laws -/

private theorem totalDegree_vandermondeMvPoly_le (R : Type*) [CommRing R] (k : ℕ) :
    (vandermondeMvPoly R k).totalDegree ≤ k.choose 2 := by
  total_degree [vandermondeMvPoly_eq_sum_perm, sum_perm_val_eq_choose_two]

private theorem coeff_id_vandermondeMvPoly (R : Type*) [CommRing R] (k : ℕ) :
    (vandermondeMvPoly R k).coeff (Finsupp.equivFunOnFinite.symm fun i : Fin k => i.val) = 1 := by
  rw [vandermondeMvPoly_eq_sum_perm, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
  · rw [AddMonoidAlgebra.coeff_smul, smul_apply, map_one, Units.val_one, one_zsmul,
      MvPolynomial.coeff_prod_X_pow]
    have heq : Finsupp.equivFunOnFinite.symm (fun i : Fin k => i.val) =
        Finsupp.indicator Finset.univ (fun i _ => ((1 : Equiv.Perm (Fin k)) i).val) := by
      ext i; simp
    exact ite_eq_left heq
  · intro σ _ hne
    rw [AddMonoidAlgebra.coeff_smul, smul_apply, MvPolynomial.coeff_prod_X_pow]
    have hneq : Finsupp.equivFunOnFinite.symm (fun i : Fin k => i.val) ≠
        Finsupp.indicator Finset.univ (fun i _ => (σ i).val) := by
      intro heq
      apply hne
      ext i
      have hi := DFunLike.congr_fun heq i
      simpa using hi.symm
    rw [ite_eq_right hneq, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem totalDegree_vandermondeMvPoly (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) :
    (vandermondeMvPoly R k).totalDegree = k.choose 2 := by
  refine le_antisymm (totalDegree_vandermondeMvPoly_le R k) ?_
  have hne : (vandermondeMvPoly R k).coeff
      (Finsupp.equivFunOnFinite.symm fun i : Fin k => i.val) ≠ 0 := by
    rw [coeff_id_vandermondeMvPoly]; exact one_ne_zero
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hle
  simpa [sum_fin_val_eq_choose_two] using hle

private theorem eval_vandermondeMvPoly_ne_zero_iff {K : Type*} [Field K] {k : ℕ} (a : Fin k → K) :
    MvPolynomial.eval a (vandermondeMvPoly K k) ≠ 0 ↔ Function.Injective a := by
  have heval : MvPolynomial.eval a (vandermondeMvPoly K k) = (Matrix.vandermonde a).det := by
    rw [vandermondeMvPoly, Matrix.det_vandermonde, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp
  rw [heval, Matrix.det_vandermonde_ne_zero_iff]

private theorem map_vandermondeMvPoly (R : Type*) [CommRing R] (k : ℕ) :
    MvPolynomial.map (Int.castRingHom R) (vandermondeMvPoly ℤ k) = vandermondeMvPoly R k := by
  simp [vandermondeMvPoly, map_prod, map_sub]

private theorem polyRestrictedSumset_vandermonde_subset_restrictedKSumset {K : Type*} [Field K]
    [DecidableEq K] {k : ℕ} {A : Fin k → Finset K} {B : Finset K} (hAB : ∀ i : Fin k, A i ⊆ B) :
    polyRestrictedSumset A (vandermondeMvPoly K k) ⊆ restrictedKSumset k B := by
  intro s hs
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨haPi, hne⟩ := Finset.mem_filter.mp ha
  have haA : ∀ i, a i ∈ A i := Fintype.mem_piFinset.mp haPi
  have hinj : Function.Injective a := (eval_vandermondeMvPoly_ne_zero_iff a).mp hne
  refine Finset.mem_image.mpr ⟨Finset.univ.image a, ?_, ?_⟩
  · refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hAB i (haA i)
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.sum_image fun i _ j _ h => hinj h]

private theorem weightedPolyRestrictedSumset_vandermonde_subset_weightedRestrictedKSumset
    {K : Type*} [Field K] [DecidableEq K] {k : ℕ} (α : Fin k → K)
    {A : Fin k → Finset K} {B : Finset K} (hAB : ∀ i : Fin k, A i ⊆ B) :
    weightedPolyRestrictedSumset α A (vandermondeMvPoly K k) ⊆ weightedRestrictedKSumset α B := by
  intro s hs
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨haPi, hne⟩ := Finset.mem_filter.mp ha
  have haA : ∀ i, a i ∈ A i := Fintype.mem_piFinset.mp haPi
  have hinj : Function.Injective a := (eval_vandermondeMvPoly_ne_zero_iff a).mp hne
  refine Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
  · exact Fintype.mem_piFinset.mpr fun i => hAB i (haA i)
  · intro i j hij hEq
    exact hij (hinj hEq)

private theorem restrictedKSumset_mono {G : Type*} [AddCommMonoid G] [DecidableEq G] {k : ℕ}
    {A B : Finset G} (h : A ⊆ B) :
    restrictedKSumset k A ⊆ restrictedKSumset k B :=
  Finset.image_subset_image (Finset.powersetCard_mono h)

private theorem restrictedSumset_mono {G : Type*} [AddCommMonoid G] [DecidableEq G]
    {A' A B' B : Finset G} (hA : A' ⊆ A) (hB : B' ⊆ B) :
    restrictedSumset A' B' ⊆ restrictedSumset A B := by
  refine Finset.image_subset_image ?_
  intro p hp
  obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.product_subset_product hA hB hmem, hne⟩

private theorem weightedRestrictedKSumset_mono {R : Type*} [CommSemiring R] [DecidableEq R]
    {k : ℕ} (α : Fin k → R) {A' A : Finset R} (h : A' ⊆ A) :
    weightedRestrictedKSumset α A' ⊆ weightedRestrictedKSumset α A := by
  refine Finset.image_subset_image ?_
  intro a ha
  obtain ⟨hpi, hinj⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr
    ⟨Fintype.mem_piFinset.mpr fun i => h (Fintype.mem_piFinset.mp hpi i), hinj⟩

private theorem restrictedSumset_comm {G : Type*} [AddCommMonoid G] [DecidableEq G]
    (A B : Finset G) :
    restrictedSumset A B = restrictedSumset B A := by
  ext s
  simp only [restrictedSumset, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hne⟩, rfl⟩
    exact ⟨(b, a), ⟨⟨hb, ha⟩, hne.symm⟩, add_comm b a⟩
  · rintro ⟨⟨b, a⟩, ⟨⟨hb, ha⟩, hne⟩, rfl⟩
    exact ⟨(a, b), ⟨⟨ha, hb⟩, hne.symm⟩, add_comm a b⟩

private theorem restrictedSumset_self_eq_restrictedKSumset_two {G : Type*} [AddCommMonoid G]
    [DecidableEq G] (A : Finset G) :
    restrictedSumset A A = restrictedKSumset 2 A := by
  ext s
  simp only [restrictedSumset, restrictedKSumset, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hne⟩, rfl⟩
    refine ⟨{a, b}, ⟨?_, Finset.card_pair hne⟩, Finset.sum_pair hne⟩
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · rintro ⟨T, ⟨hTA, hT2⟩, rfl⟩
    obtain ⟨a, b, hne, rfl⟩ := Finset.card_eq_two.mp hT2
    refine ⟨(a, b), ⟨⟨hTA (by simp), hTA (by simp)⟩, hne⟩, (Finset.sum_pair (f := id) hne).symm⟩

private theorem factorial_ne_zero_of_lt_charP {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {n : ℕ} (hn : n < p) :
    (n.factorial : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p, (Fact.out : p.Prime).dvd_factorial]
  omega

private theorem natCast_ne_zero_of_pos_of_lt_charP {K : Type*} [Field K] {p : ℕ}
    [CharP K p] {n : ℕ} (hpos : 0 < n) (hlt : n < p) :
    (n : K) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff K p]
  intro hdvd
  have hle := Nat.le_of_dvd hpos hdvd
  omega

private theorem coeff_sum_pow_mul_vandermonde_ne_zero_of_ne_zero {K : Type*} [Field K]
    {k N : ℕ} (d : Fin k → ℕ) (hN : N + k.choose 2 = ∑ i : Fin k, d i)
    (hN_ne : (N.factorial : K) ≠ 0)
    (hdiff : ∀ i : Fin k, ∀ j ∈ Finset.Ioi i, ((d j : K) - (d i : K)) ≠ 0) :
    ((∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) K)) ^ N *
      vandermondeMvPoly K k).coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0 := by
  have hZ := factorial_mul_coeff_sum_pow_mul_vandermonde d hN
  have hmap := congrArg (Int.castRingHom K) hZ
  have hcoeff_map :
      Int.castRingHom K
        (((∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ)) ^ N *
          vandermondeMvPoly ℤ k).coeff (Finsupp.equivFunOnFinite.symm d)) =
      ((∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) K)) ^ N *
        vandermondeMvPoly K k).coeff (Finsupp.equivFunOnFinite.symm d) := by
    rw [← MvPolynomial.coeff_map, map_mul, map_pow, map_sum, map_vandermondeMvPoly]
    simp
  simp only [map_mul, map_prod, map_sub, map_natCast, hcoeff_map] at hmap
  intro hzero
  rw [hzero, mul_zero] at hmap
  have hV_ne : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((d j : K) - (d i : K))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => hdiff i j hj
  exact mul_ne_zero hN_ne hV_ne hmap.symm

private theorem coeff_sum_pow_mul_vandermonde_ne_zero_charP {K : Type*} [Field K] {p k N : ℕ}
    [Fact p.Prime] [CharP K p] (d : Fin k → ℕ)
    (hN : N + k.choose 2 = ∑ i : Fin k, d i) (hNp : N < p)
    (hdiff : ∀ i : Fin k, ∀ j ∈ Finset.Ioi i, d i < d j ∧ d j - d i < p) :
    ((∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) K)) ^ N *
      vandermondeMvPoly K k).coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0 := by
  refine coeff_sum_pow_mul_vandermonde_ne_zero_of_ne_zero d hN
    (factorial_ne_zero_of_lt_charP hNp) fun i j hj => ?_
  have h := hdiff i j hj
  rw [← Nat.cast_sub h.left.le]
  exact natCast_ne_zero_of_pos_of_lt_charP (by omega) h.right

private theorem coeff_sum_pow_mul_vandermonde_ne_zero_charZero {K : Type*} [Field K] [CharZero K]
    {k N : ℕ} (d : Fin k → ℕ) (hN : N + k.choose 2 = ∑ i : Fin k, d i)
    (hstrict : ∀ i : Fin k, ∀ j ∈ Finset.Ioi i, d i < d j) :
    ((∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) K)) ^ N *
      vandermondeMvPoly K k).coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0 := by
  refine coeff_sum_pow_mul_vandermonde_ne_zero_of_ne_zero d hN
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)) fun i j hj => ?_
  have hij : d i < d j := hstrict i j hj
  rw [← Nat.cast_sub hij.le]
  exact Nat.cast_ne_zero.mpr (by omega)

private theorem card_restrictedKSumset_ge_of_coeff_ne_zero {K : Type*} [Field K] [DecidableEq K]
    {k N : ℕ} {A : Finset K} (d : Fin k → ℕ) (hd_le : ∀ i : Fin k, d i + 1 ≤ A.card)
    (hsum_d : ∑ i : Fin k, d i = N + k.choose 2)
    (hcoeff : ((∑ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) K)) ^ N *
      vandermondeMvPoly K k).coeff (Finsupp.equivFunOnFinite.symm d) ≠ 0) :
    N + 1 ≤ (restrictedKSumset k A).card := by
  choose S hSA hScard using fun i : Fin k => Finset.exists_subset_card_eq (hd_le i)
  have hS_ne : ∀ i : Fin k, (S i).Nonempty := fun i =>
    Finset.card_pos.mp (by rw [hScard i]; omega)
  have hfun : (fun i : Fin k => (S i).card - 1) = d := by
    funext i; rw [hScard i]; omega
  have hdeg : N + (vandermondeMvPoly K k).totalDegree = ∑ i : Fin k, ((S i).card - 1) := by
    rw [totalDegree_vandermondeMvPoly K k, hfun, hsum_d]
  have hANR := card_polyRestrictedSumset_ge S hS_ne (vandermondeMvPoly K k) hdeg
    (by rwa [hfun])
  exact hANR.trans
    (Finset.card_le_card (polyRestrictedSumset_vandermonde_subset_restrictedKSumset hSA))

private theorem card_restrictedKSumset_ge_charP_core {K : Type*} [Field K] [DecidableEq K]
    {p : ℕ} [Fact p.Prime] [CharP K p] {k : ℕ} {A : Finset K}
    (hk1 : 1 ≤ k) (hkA : k ≤ A.card) (hAp : A.card ≤ p) :
    min p (k * A.card - k ^ 2 + 1) ≤ (restrictedKSumset k A).card := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let c := A.card
  let N := min (p - 1) (k * (c - k))
  let q := N / k
  let r := N % k
  let d : Fin k → ℕ := fun i => q + i.val + if k - r ≤ i.val then 1 else 0
  have hN1 : min p (k * c - k ^ 2 + 1) = N + 1 := by
    have hmul : k * (c - k) = k * c - k ^ 2 := by rw [Nat.mul_sub_left_distrib, sq]
    dsimp only [N]
    rw [hmul]
    omega
  have hN_lt_p : N < p := by
    dsimp only [N]
    omega
  have hN_le_mul : N ≤ k * (c - k) := min_le_right _ _
  have hr_lt : r < k := Nat.mod_lt N (by omega)
  have hdiv_mod : k * q + r = N := Nat.div_add_mod N k
  have hd_lt_c : ∀ i : Fin k, d i + 1 ≤ c := by
    intro i
    dsimp only [d]
    have hi := i.isLt
    have hq_le : q ≤ c - k := Nat.le_of_mul_le_mul_left (by omega : k * q ≤ k * (c - k)) (by omega)
    split_ifs with hcond
    · have hq_lt : q < c - k := by
        by_contra hge
        have hqeq : q = c - k := by omega
        rw [hqeq] at hdiv_mod
        omega
      omega
    · omega
  have hsum_d : ∑ i : Fin k, d i = N + k.choose 2 := by
    dsimp only [d]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, sum_fin_val_eq_choose_two]
    have hsum_ite : (∑ i : Fin k, if k - r ≤ i.val then 1 else 0) = r := by
      rw [Finset.sum_boole, Nat.cast_id]
      have hfilt : (Finset.univ.filter fun i : Fin k => k - r ≤ i.val) =
          (Finset.Ico (k - r) k).attach.image
            fun x => ⟨x.val, (Finset.mem_Ico.mp x.property).right⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
        exact ⟨fun hi => ⟨i.val, ⟨hi, i.isLt⟩, rfl⟩, fun ⟨_, ⟨hm1, _⟩, h⟩ => h ▸ hm1⟩
      rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => Subtype.ext (congrArg Fin.val h)),
        Finset.card_attach, Nat.card_Ico]
      omega
    rw [hsum_ite]
    omega
  have hdiff : ∀ i : Fin k, ∀ j ∈ Finset.Ioi i, d i < d j ∧ d j - d i < p := by
    intro i j hj
    have hij_val : i.val < j.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
    have hjlt := j.isLt
    dsimp only [d]
    refine ⟨by split_ifs <;> omega, ?_⟩
    by_cases hr0 : r = 0
    · have h1 : ¬ k - r ≤ i.val := by omega
      have h2 : ¬ k - r ≤ j.val := by omega
      simp only [h1, h2, ↓reduceIte]
      omega
    · have hk_le : k ≤ p - 2 := by
        by_contra hgt
        have hN_dvd : k ∣ N := by
          have hcases : (c = k) ∨ (k = p - 1 ∧ c = p) := by omega
          rcases hcases with hck | ⟨hkp1, hcp⟩
          · have hN0 : N = 0 := by
              dsimp only [N]
              rw [hck, Nat.sub_self, mul_zero, min_eq_right (Nat.zero_le _)]
            rw [hN0]
            exact dvd_zero k
          · have hNk : N = k := by
              dsimp only [N]
              rw [hcp, hkp1, show p - (p - 1) = 1 by omega, mul_one, min_self]
            rw [hNk]
        exact hr0 (Nat.mod_eq_zero_of_dvd hN_dvd)
      split_ifs <;> omega
  rw [hN1]
  exact card_restrictedKSumset_ge_of_coeff_ne_zero d hd_lt_c hsum_d
    (coeff_sum_pow_mul_vandermonde_ne_zero_charP d hsum_d.symm hN_lt_p hdiff)

/-- **Dias da Silva–Hamidoune theorem (1994)** over every field of prime characteristic `p`
(including `ZMod p` and all extensions `𝔽_{p^e}`, for all `k ≤ A.card`). -/
theorem card_restrictedKSumset_ge_charP {K : Type*} [Field K] [DecidableEq K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {k : ℕ} {A : Finset K} (hkA : k ≤ A.card) :
    min p (k * A.card - k ^ 2 + 1) ≤ (restrictedKSumset k A).card := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hmem : (0 : K) ∈ restrictedKSumset 0 A :=
      Finset.mem_image.mpr ⟨∅, Finset.mem_powersetCard.mpr ⟨Finset.empty_subset _, rfl⟩, rfl⟩
    exact (min_le_right _ _).trans (by simpa using Finset.card_pos.mpr ⟨0, hmem⟩)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hAp : A.card ≤ p
  · exact card_restrictedKSumset_ge_charP_core hk1 hkA hAp
  · push Not at hAp
    by_cases hkeq : k = A.card
    · subst hkeq
      have hmin : min p (A.card * A.card - A.card ^ 2 + 1) = 1 := by
        rw [sq]; omega
      rw [hmin]
      refine Finset.card_pos.mpr ⟨∑ x ∈ A, x, Finset.mem_image.mpr ⟨A, ?_, rfl⟩⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl A, rfl⟩
    · by_cases hkp : k ≤ p - 1
      · obtain ⟨A', hA'sub, hA'card⟩ := Finset.exists_subset_card_eq (le_of_lt hAp)
        have hcore := card_restrictedKSumset_ge_charP_core (A := A') hk1
          (by rw [hA'card]; omega) (by rw [hA'card])
        have hmin_ge : p ≤ k * A'.card - k ^ 2 + 1 := by
          rw [hA'card]
          have h1 : k * (p - k) ≥ p - 1 := by
            have hk_eq : k = (k - 1) + 1 := by omega
            have hpk_eq : p - k = (p - k - 1) + 1 := by omega
            have hprod : ((k - 1) + 1) * ((p - k - 1) + 1) =
                (k - 1) * (p - k - 1) + (k - 1) + (p - k - 1) + 1 := by ring
            rw [← hk_eq, ← hpk_eq] at hprod
            omega
          have hmul : k * (p - k) = k * p - k ^ 2 := by rw [Nat.mul_sub_left_distrib, sq]
          omega
        have hle : min p (k * A.card - k ^ 2 + 1) ≤ min p (k * A'.card - k ^ 2 + 1) := by
          rw [min_eq_left hmin_ge]
          exact min_le_left _ _
        exact (hle.trans hcore).trans (Finset.card_le_card (restrictedKSumset_mono hA'sub))
      · let m := k - (p - 1)
        have hm_pos : 1 ≤ m := by omega
        have hm_le : m ≤ A.card := by omega
        obtain ⟨S₀, hS₀A, hS₀card⟩ := Finset.exists_subset_card_eq hm_le
        have hdiff_card : p ≤ (A \ S₀).card := by
          rw [Finset.card_sdiff_of_subset hS₀A, hS₀card]
          omega
        obtain ⟨A', hA'diff, hA'card⟩ := Finset.exists_subset_card_eq hdiff_card
        have hdisj : Disjoint S₀ A' :=
          Finset.disjoint_sdiff.mono_right hA'diff
        have hA'A : A' ⊆ A := hA'diff.trans Finset.sdiff_subset
        have hcore := card_restrictedKSumset_ge_charP_core (k := p - 1) (A := A')
          (by omega) (by rw [hA'card]; omega) (by rw [hA'card])
        have hcore_p : p ≤ (restrictedKSumset (p - 1) A').card := by
          have hcalc : (p - 1) * A'.card - (p - 1) ^ 2 + 1 = p := by
            rw [hA'card, sq, ← Nat.mul_sub_left_distrib, show p - (p - 1) = 1 by omega, mul_one]
            omega
          rwa [hcalc, min_self] at hcore
        let c₀ : K := ∑ x ∈ S₀, x
        have himg_sub : (restrictedKSumset (p - 1) A').image (fun s => c₀ + s) ⊆
            restrictedKSumset k A := by
          intro y hy
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hs
          obtain ⟨hT'A', hT'card⟩ := Finset.mem_powersetCard.mp hT'
          have hdisjT : Disjoint S₀ T' := hdisj.mono_right hT'A'
          refine Finset.mem_image.mpr ⟨S₀ ∪ T', Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
          · exact Finset.union_subset hS₀A (hT'A'.trans hA'A)
          · rw [Finset.card_union_of_disjoint hdisjT, hS₀card, hT'card]; omega
          · rw [Finset.sum_union hdisjT]
        have hcard_img : ((restrictedKSumset (p - 1) A').image (fun s => c₀ + s)).card =
            (restrictedKSumset (p - 1) A').card :=
          Finset.card_image_of_injective _ (add_right_injective c₀)
        calc min p (k * A.card - k ^ 2 + 1) ≤ p := min_le_left _ _
          _ ≤ (restrictedKSumset (p - 1) A').card := hcore_p
          _ = ((restrictedKSumset (p - 1) A').image (fun s => c₀ + s)).card := hcard_img.symm
          _ ≤ (restrictedKSumset k A).card := Finset.card_le_card himg_sub

/-- **Dias da Silva–Hamidoune theorem** over every field of characteristic zero. -/
theorem card_restrictedKSumset_ge_charZero {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    {k : ℕ} {A : Finset K} (hkA : k ≤ A.card) :
    k * A.card - k ^ 2 + 1 ≤ (restrictedKSumset k A).card := by
  let c := A.card
  let N := k * (c - k)
  let d : Fin k → ℕ := fun i => (c - k) + i.val
  have hmul : k * c - k ^ 2 + 1 = N + 1 := by dsimp only [N]; rw [Nat.mul_sub_left_distrib, sq]
  have hd_le : ∀ i : Fin k, d i + 1 ≤ c := fun i => by
    dsimp only [d]; have := i.isLt; omega
  have hsum_d : ∑ i : Fin k, d i = N + k.choose 2 := by
    dsimp only [d, N]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, sum_fin_val_eq_choose_two]
  have hstrict : ∀ i : Fin k, ∀ j ∈ Finset.Ioi i, d i < d j := fun i j hj => by
    dsimp only [d]
    have hij : i.val < j.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
    omega
  rw [hmul]
  exact card_restrictedKSumset_ge_of_coeff_ne_zero d hd_le hsum_d
    (coeff_sum_pow_mul_vandermonde_ne_zero_charZero d hsum_d.symm hstrict)

/-- **Erdős–Heilbronn symmetric theorem** (`|A ˆ+ A| ≥ min(p, 2 |A| - 3)`) in char `p`. -/
theorem card_restrictedSumset_self_ge_charP {K : Type*} [Field K] [DecidableEq K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {A : Finset K} (hA : 2 ≤ A.card) :
    min p (2 * A.card - 3) ≤ (restrictedSumset A A).card := by
  rw [restrictedSumset_self_eq_restrictedKSumset_two]
  have h := card_restrictedKSumset_ge_charP (K := K) (p := p) (k := 2) (A := A) hA
  have hcalc : 2 * A.card - 2 ^ 2 + 1 = 2 * A.card - 3 := by omega
  rwa [hcalc] at h

/-- **Erdős–Heilbronn symmetric theorem** (`|A ˆ+ A| ≥ 2 |A| - 3`) in characteristic `0`. -/
theorem card_restrictedSumset_self_ge_charZero {K : Type*} [Field K] [DecidableEq K] [CharZero K]
    {A : Finset K} (hA : 2 ≤ A.card) :
    2 * A.card - 3 ≤ (restrictedSumset A A).card := by
  rw [restrictedSumset_self_eq_restrictedKSumset_two]
  have h := card_restrictedKSumset_ge_charZero (K := K) (k := 2) (A := A) hA
  have hcalc : 2 * A.card - 2 ^ 2 + 1 = 2 * A.card - 3 := by omega
  rwa [hcalc] at h

private theorem polyRestrictedSumset_two_vandermonde_subset_restrictedSumset
    {K : Type*} [Field K] [DecidableEq K] {A₀ B₀ A B : Finset K}
    (hA : A₀ ⊆ A) (hB : B₀ ⊆ B) :
    polyRestrictedSumset ![A₀, B₀] (vandermondeMvPoly K 2) ⊆ restrictedSumset A B := by
  intro s hs
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨haPi, hne⟩ := Finset.mem_filter.mp ha
  have ha0 : a 0 ∈ A := hA (by simpa using Fintype.mem_piFinset.mp haPi 0)
  have ha1 : a 1 ∈ B := hB (by simpa using Fintype.mem_piFinset.mp haPi 1)
  have hinj : Function.Injective a := (eval_vandermondeMvPoly_ne_zero_iff a).mp hne
  have hne01 : a 0 ≠ a 1 := fun h => absurd (hinj h) (by decide)
  refine Finset.mem_image.mpr ⟨(a 0, a 1), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨ha0, ha1⟩, hne01⟩, ?_⟩
  simp [Fin.sum_univ_two]

private theorem card_restrictedSumset_ge_of_card_one {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.card = 1) :
    B.card - 1 ≤ (restrictedSumset A B).card := by
  obtain ⟨a₀, rfl⟩ := Finset.card_eq_one.mp hA
  have hsub : (B.erase a₀).image (fun b => a₀ + b) ⊆ restrictedSumset {a₀} B := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hne, hbB⟩ := Finset.mem_erase.mp hb
    exact Finset.mem_image.mpr ⟨(a₀, b), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_singleton_self a₀, hbB⟩, hne.symm⟩, rfl⟩
  calc B.card - 1 ≤ (B.erase a₀).card := Finset.pred_card_le_card_erase
    _ = ((B.erase a₀).image (fun b => a₀ + b)).card :=
        (Finset.card_image_of_injective _ (add_right_injective a₀)).symm
    _ ≤ (restrictedSumset {a₀} B).card := Finset.card_le_card hsub

private theorem forall_fin2_Ioi {P : Fin 2 → Fin 2 → Prop} (h : P 0 1) :
    ∀ i : Fin 2, ∀ j ∈ Finset.Ioi i, P i j := by
  intro i j hj
  have hij : i < j := Finset.mem_Ioi.mp hj
  fin_cases i <;> fin_cases j
  · exact absurd hij (lt_irrefl _)
  · exact h
  · exact absurd hij (by decide)
  · exact absurd hij (lt_irrefl _)

private theorem exists_fin2_weightedPolyRestrictedSumset_card_ge {K : Type*} [Field K]
    [DecidableEq K] {N d₀ d₁ : ℕ} (α : Fin 2 → K) {A B : Finset K}
    (hd0 : d₀ + 1 ≤ A.card) (hd1 : d₁ + 1 ≤ B.card) (hsum : N + 1 = d₀ + d₁)
    (hcoeff : ((∑ i : Fin 2, MvPolynomial.C (α i) * MvPolynomial.X i) ^ N *
      vandermondeMvPoly K 2).coeff (Finsupp.equivFunOnFinite.symm ![d₀, d₁]) ≠ 0) :
    ∃ A₀ B₀ : Finset K, A₀ ⊆ A ∧ B₀ ⊆ B ∧
      N + 1 ≤ (weightedPolyRestrictedSumset α ![A₀, B₀] (vandermondeMvPoly K 2)).card := by
  obtain ⟨A₀, hA₀A, hA₀card⟩ := Finset.exists_subset_card_eq hd0
  obtain ⟨B₀, hB₀B, hB₀card⟩ := Finset.exists_subset_card_eq hd1
  let sets : Fin 2 → Finset K := ![A₀, B₀]
  have hne_sets : ∀ i : Fin 2, (sets i).Nonempty := fun i => by
    fin_cases i
    · exact Finset.card_pos.mp (by change 0 < A₀.card; rw [hA₀card]; omega)
    · exact Finset.card_pos.mp (by change 0 < B₀.card; rw [hB₀card]; omega)
  have hfun : (fun i : Fin 2 => (sets i).card - 1) = ![d₀, d₁] := by
    funext i; fin_cases i <;> simp [sets, hA₀card, hB₀card]
  have hdeg : N + (vandermondeMvPoly K 2).totalDegree = ∑ i : Fin 2, ((sets i).card - 1) := by
    rw [totalDegree_vandermondeMvPoly K 2, hfun]
    simpa [Fin.sum_univ_two] using hsum
  exact ⟨A₀, B₀, hA₀A, hB₀B,
    card_weightedPolyRestrictedSumset_ge α sets hne_sets (vandermondeMvPoly K 2) hdeg
      (by rwa [hfun])⟩

private theorem card_restrictedSumset_ge_of_coeff_ne_zero {K : Type*} [Field K] [DecidableEq K]
    {N d₀ d₁ : ℕ} {A B : Finset K}
    (hd0 : d₀ + 1 ≤ A.card) (hd1 : d₁ + 1 ≤ B.card) (hsum : N + 1 = d₀ + d₁)
    (hcoeff : ((∑ i : Fin 2, (MvPolynomial.X i : MvPolynomial (Fin 2) K)) ^ N *
      vandermondeMvPoly K 2).coeff (Finsupp.equivFunOnFinite.symm ![d₀, d₁]) ≠ 0) :
    N + 1 ≤ (restrictedSumset A B).card := by
  obtain ⟨A₀, B₀, hA₀A, hB₀B, hANR⟩ :=
    exists_fin2_weightedPolyRestrictedSumset_card_ge (fun _ : Fin 2 => (1 : K)) hd0 hd1 hsum
      (by simpa only [map_one, one_mul] using hcoeff)
  have heq : weightedPolyRestrictedSumset (fun _ : Fin 2 => (1 : K)) ![A₀, B₀]
      (vandermondeMvPoly K 2) = polyRestrictedSumset ![A₀, B₀] (vandermondeMvPoly K 2) := by
    simp only [weightedPolyRestrictedSumset, polyRestrictedSumset, one_mul]
  rw [heq] at hANR
  exact hANR.trans (Finset.card_le_card
    (polyRestrictedSumset_two_vandermonde_subset_restrictedSumset hA₀A hB₀B))

private theorem card_restrictedSumset_ge_of_lt_charP_core {K : Type*} [Field K] [DecidableEq K]
    {p : ℕ} [Fact p.Prime] [CharP K p] {A B : Finset K}
    (hA2 : 2 ≤ A.card) (hlt : A.card < B.card) (hBp : B.card ≤ p) :
    min p (A.card + B.card - 2) ≤ (restrictedSumset A B).card := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let N := min (p - 1) (A.card + B.card - 3)
  let d₀ := min (A.card - 1) (N / 2)
  let d₁ := N + 1 - d₀
  have hN1 : min p (A.card + B.card - 2) = N + 1 := by dsimp only [N]; omega
  have hN_lt_p : N < p := by dsimp only [N]; omega
  have hd0_le : d₀ + 1 ≤ A.card := by dsimp only [d₀]; omega
  have hd1_le : d₁ + 1 ≤ B.card := by dsimp only [d₀, d₁, N]; omega
  have hd_lt : d₀ < d₁ := by dsimp only [d₀, d₁, N]; omega
  have hd_diff_lt : d₁ - d₀ < p := by dsimp only [d₀, d₁, N]; omega
  have hsum : N + 1 = d₀ + d₁ := by dsimp only [d₁]; omega
  rw [hN1]
  refine card_restrictedSumset_ge_of_coeff_ne_zero hd0_le hd1_le hsum ?_
  exact coeff_sum_pow_mul_vandermonde_ne_zero_charP ![d₀, d₁]
    (by simpa [Fin.sum_univ_two] using hsum) hN_lt_p (forall_fin2_Ioi ⟨hd_lt, hd_diff_lt⟩)

/-- **Erdős–Heilbronn asymmetric theorem** in characteristic `p`: when `A.card ≠ B.card`,
`|A ˆ+ B| ≥ min(p, |A| + |B| - 2)`. -/
theorem card_restrictedSumset_ge_of_card_ne_charP {K : Type*} [Field K] [DecidableEq K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {A B : Finset K} (hA : A.Nonempty) (hB : B.Nonempty)
    (hne : A.card ≠ B.card) :
    min p (A.card + B.card - 2) ≤ (restrictedSumset A B).card := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hwlog : ∀ X Y : Finset K, X.Nonempty → Y.Nonempty → X.card < Y.card →
      min p (X.card + Y.card - 2) ≤ (restrictedSumset X Y).card := by
    intro X Y hX hY hlt
    have hX1 : 1 ≤ X.card := Finset.Nonempty.card_pos hX
    by_cases hXeq1 : X.card = 1
    · have h1 := card_restrictedSumset_ge_of_card_one (A := X) (B := Y) hXeq1
      have hmin : min p (X.card + Y.card - 2) ≤ Y.card - 1 := by
        rw [hXeq1]; exact (min_le_right _ _).trans (by omega)
      exact hmin.trans h1
    · have hX2 : 2 ≤ X.card := by omega
      by_cases hYp : Y.card ≤ p
      · exact card_restrictedSumset_ge_of_lt_charP_core hX2 hlt hYp
      · push Not at hYp
        by_cases hp2eq : p = 2
        · obtain ⟨x₀, hx₀⟩ := hX
          have h1 := card_restrictedSumset_ge_of_card_one (A := {x₀}) (B := Y)
            (Finset.card_singleton x₀)
          have hsub := Finset.card_le_card
            (restrictedSumset_mono (Finset.singleton_subset_iff.mpr hx₀) (Finset.Subset.refl Y))
          exact ((min_le_left _ _).trans (by omega : p ≤ Y.card - 1)).trans (h1.trans hsub)
        · have hp3 : 3 ≤ p := by omega
          obtain ⟨X', hX'X, hX'card⟩ := Finset.exists_subset_card_eq (s := X)
            (min_le_left X.card (p - 1))
          obtain ⟨Y', hY'Y, hY'card⟩ := Finset.exists_subset_card_eq (s := Y) (le_of_lt hYp)
          have hX'2 : 2 ≤ X'.card := by rw [hX'card]; omega
          have hX'lt : X'.card < Y'.card := by rw [hX'card, hY'card]; omega
          have hcore := card_restrictedSumset_ge_of_lt_charP_core hX'2 hX'lt (by rw [hY'card])
          have hge : p ≤ X'.card + Y'.card - 2 := by rw [hX'card, hY'card]; omega
          calc min p (X.card + Y.card - 2) ≤ p := min_le_left _ _
            _ = min p (X'.card + Y'.card - 2) := (min_eq_left hge).symm
            _ ≤ (restrictedSumset X' Y').card := hcore
            _ ≤ (restrictedSumset X Y).card :=
                Finset.card_le_card (restrictedSumset_mono hX'X hY'Y)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hwlog A B hA hB hlt
  · rw [restrictedSumset_comm A B, add_comm A.card B.card]
    exact hwlog B A hB hA hgt

/-- **Erdős–Heilbronn asymmetric theorem** in characteristic `0`: when `A.card ≠ B.card`,
`|A ˆ+ B| ≥ |A| + |B| - 2`. -/
theorem card_restrictedSumset_ge_of_card_ne_charZero {K : Type*} [Field K] [DecidableEq K]
    [CharZero K] {A B : Finset K} (hA : A.Nonempty) (hB : B.Nonempty) (hne : A.card ≠ B.card) :
    A.card + B.card - 2 ≤ (restrictedSumset A B).card := by
  have hwlog : ∀ X Y : Finset K, X.Nonempty → Y.Nonempty → X.card < Y.card →
      X.card + Y.card - 2 ≤ (restrictedSumset X Y).card := by
    intro X Y hX hY hlt
    have hX1 : 1 ≤ X.card := Finset.Nonempty.card_pos hX
    by_cases hXeq1 : X.card = 1
    · have h1 := card_restrictedSumset_ge_of_card_one (A := X) (B := Y) hXeq1
      have : X.card + Y.card - 2 = Y.card - 1 := by omega
      rwa [this]
    · let N := X.card + Y.card - 3
      have hN1 : X.card + Y.card - 2 = N + 1 := by dsimp only [N]; omega
      have hsum : N + 1 = (X.card - 1) + (Y.card - 1) := by dsimp only [N]; omega
      rw [hN1]
      refine card_restrictedSumset_ge_of_coeff_ne_zero (by omega) (by omega) hsum ?_
      exact coeff_sum_pow_mul_vandermonde_ne_zero_charZero ![X.card - 1, Y.card - 1]
        (by simpa [Fin.sum_univ_two] using hsum) (forall_fin2_Ioi (by simp; omega))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hwlog A B hA hB hlt
  · rw [restrictedSumset_comm A B, add_comm A.card B.card]
    exact hwlog B A hB hA hgt

private theorem card_weightedRestrictedKSumset_ge_of_ne_zero {K : Type*} [Field K] [DecidableEq K]
    {k : ℕ} {α : Fin k → K} (hα_nz : ∀ i, α i ≠ 0) (hα_inj : Function.Injective α)
    {A : Finset K} (hk1 : 1 ≤ k) (hkA : k ≤ A.card)
    (hN_fac : ((k * (A.card - 1) - k.choose 2).factorial : K) ≠ 0)
    (hdesc : ∀ j : Fin k, ((A.card - 1).descFactorial j.val : K) ≠ 0) :
    k * A.card - (k + 1).choose 2 + 1 ≤ (weightedRestrictedKSumset α A).card := by
  let c := A.card
  let N := k * (c - 1) - k.choose 2
  have hchoose_le : k.choose 2 ≤ k * (c - 1) := choose_two_le_mul_pred hkA
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hdeg : N + (vandermondeMvPoly K k).totalDegree = ∑ _i : Fin k, (c - 1) := by
    rw [totalDegree_vandermondeMvPoly K k, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    exact Nat.sub_add_cancel hchoose_le
  have hcoeff : ((∑ i : Fin k, MvPolynomial.C (α i) * MvPolynomial.X i) ^ N *
      vandermondeMvPoly K k).coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k => c - 1) ≠ 0 := by
    have hid := factorial_mul_coeff_weighted_sum_pow_mul_vandermonde (R := K) hkA α
    dsimp only at hid
    intro hzero
    rw [hzero, mul_zero] at hid
    have h2 : (∏ i : Fin k, α i ^ (c - k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hα_nz i)
    have h3 : (∏ j : Fin k, ((c - 1).descFactorial j.val : K)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => hdesc j
    have h4 : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (α i - α j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr fun h => (Finset.mem_Ioi.mp hj).ne (hα_inj h)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hN_fac h2) h3) h4 hid.symm
  have hANR := card_weightedPolyRestrictedSumset_ge α (fun _ : Fin k => A) (fun _ => hAne)
    (vandermondeMvPoly K k) hdeg hcoeff
  have hsub := Finset.card_le_card
    (weightedPolyRestrictedSumset_vandermonde_subset_weightedRestrictedKSumset α
      (fun _ : Fin k => Finset.Subset.refl A))
  have hN1 : k * c - (k + 1).choose 2 + 1 = N + 1 := by
    dsimp only [N]
    rw [Nat.choose_two_succ, Nat.mul_sub_left_distrib, mul_one]
    omega
  rw [hN1]
  exact hANR.trans hsub

/-- **Weighted `k`-fold Erdős–Heilbronn theorem** in characteristic `0` for pairwise distinct
nonzero weights `α`. -/
theorem card_weightedRestrictedKSumset_ge_charZero {K : Type*} [Field K] [DecidableEq K]
    [CharZero K] {k : ℕ} {α : Fin k → K} (hα_nz : ∀ i, α i ≠ 0) (hα_inj : Function.Injective α)
    {A : Finset K} (hkA : k ≤ A.card) :
    k * A.card - (k + 1).choose 2 + 1 ≤ (weightedRestrictedKSumset α A).card := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hmem : (0 : K) ∈ weightedRestrictedKSumset α A :=
      Finset.mem_image.mpr ⟨Fin.elim0, Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i => i.elim0, fun i => i.elim0⟩, by simp⟩
    simpa using Finset.card_pos.mpr ⟨0, hmem⟩
  refine card_weightedRestrictedKSumset_ge_of_ne_zero hα_nz hα_inj hk1 hkA
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) fun j => ?_
  have hjle : j.val ≤ A.card - 1 := by have := j.isLt; omega
  exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hjle).ne'

private theorem card_weightedRestrictedKSumset_ge_charP_core {K : Type*} [Field K] [DecidableEq K]
    {p : ℕ} [Fact p.Prime] [CharP K p] {k : ℕ} {α : Fin k → K}
    (hα_nz : ∀ i, α i ≠ 0) (hα_inj : Function.Injective α)
    {A : Finset K} (hk1 : 1 ≤ k) (hkA : k ≤ A.card)
    (hNp : k * (A.card - 1) - k.choose 2 < p) :
    k * A.card - (k + 1).choose 2 + 1 ≤ (weightedRestrictedKSumset α A).card := by
  let c := A.card
  let N := k * (c - 1) - k.choose 2
  have hc_lt_p : c - 1 < p := by
    have h2 : 2 * k.choose 2 = k * (k - 1) := Nat.two_mul_choose_two k
    by_cases hk1eq : k = 1
    · rw [hk1eq] at hNp
      have hch : Nat.choose 1 2 = 0 := rfl
      rw [hch] at hNp
      dsimp only [c]
      omega
    · have hk2 : 2 ≤ k := by omega
      have hstep : c - 1 ≤ N := by
        dsimp only [N]
        have hlin : k.choose 2 ≤ (k - 1) * (c - 1) := by
          have h1 : (k - 1) * (k - 1) ≤ (k - 1) * (c - 1) :=
            Nat.mul_le_mul_left (k - 1) (by omega)
          have h2k : k ≤ 2 * (k - 1) := by omega
          have h3 : k * (k - 1) ≤ 2 * ((k - 1) * (k - 1)) := by
            rw [← mul_assoc]
            exact Nat.mul_le_mul_right _ h2k
          omega
        have hmul : k * (c - 1) = (c - 1) + (k - 1) * (c - 1) := by
          calc k * (c - 1) = (1 + (k - 1)) * (c - 1) := by congr 1; omega
            _ = (c - 1) + (k - 1) * (c - 1) := by rw [add_mul, one_mul]
        omega
      have hNlt : N < p := hNp
      omega
  refine card_weightedRestrictedKSumset_ge_of_ne_zero hα_nz hα_inj hk1 hkA
    (factorial_ne_zero_of_lt_charP hNp) fun j => ?_
  have hjle : j.val ≤ c - 1 := by have := j.isLt; omega
  have hmul := Nat.factorial_mul_descFactorial hjle
  have hfac_ne : ((c - 1).factorial : K) ≠ 0 := factorial_ne_zero_of_lt_charP hc_lt_p
  intro hdesc0
  apply hfac_ne
  rw [← hmul, Nat.cast_mul, hdesc0, mul_zero]

/-- **Weighted `k`-fold Erdős–Heilbronn theorem** in characteristic `p` for pairwise distinct
nonzero weights `α` with `k.choose 2 < p`. -/
theorem card_weightedRestrictedKSumset_ge_charP {K : Type*} [Field K] [DecidableEq K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {k : ℕ} {α : Fin k → K} (hα_nz : ∀ i, α i ≠ 0)
    (hα_inj : Function.Injective α) {A : Finset K} (hkA : k ≤ A.card)
    (hkp : k.choose 2 < p) :
    min (p + 1 - k) (k * A.card - (k + 1).choose 2 + 1) ≤ (weightedRestrictedKSumset α A).card := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have hmem : (0 : K) ∈ weightedRestrictedKSumset α A :=
      Finset.mem_image.mpr ⟨Fin.elim0, Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun i => i.elim0, fun i => i.elim0⟩, by simp⟩
    exact (min_le_right _ _).trans (by simpa using Finset.card_pos.mpr ⟨0, hmem⟩)
  by_cases hNp : k * (A.card - 1) - k.choose 2 < p
  · exact (min_le_right _ _).trans
      (card_weightedRestrictedKSumset_ge_charP_core hα_nz hα_inj hk1 hkA hNp)
  · push Not at hNp
    have h2 : 2 * k.choose 2 = k * (k - 1) := Nat.two_mul_choose_two k
    let c' := k + (p - 1 - k.choose 2) / k
    have hc'_ge : k ≤ c' := Nat.le_add_right _ _
    have hdiv_mod := Nat.div_add_mod (p - 1 - k.choose 2) k
    have hmod_lt : (p - 1 - k.choose 2) % k < k := Nat.mod_lt _ (by omega)
    have hN_c' : k * (c' - 1) - k.choose 2 = k.choose 2 + k * ((p - 1 - k.choose 2) / k) := by
      have h1 : k * (c' - 1) = k * (k - 1) + k * ((p - 1 - k.choose 2) / k) := by
        have hc1 : c' - 1 = (k - 1) + (p - 1 - k.choose 2) / k := by dsimp only [c']; omega
        rw [hc1, Nat.mul_add]
      omega
    have hN_c'_lt : k * (c' - 1) - k.choose 2 < p := by omega
    have hN_c'_ge : p - k ≤ k * (c' - 1) - k.choose 2 := by omega
    have hc'_le_A : c' ≤ A.card := by
      by_contra hgt
      have : k * (A.card - 1) ≤ k * (c' - 1) := Nat.mul_le_mul_left k (by omega)
      omega
    obtain ⟨A', hA'A, hA'card⟩ := Finset.exists_subset_card_eq hc'_le_A
    have hcore := card_weightedRestrictedKSumset_ge_charP_core (A := A') hα_nz hα_inj hk1
      (by rw [hA'card]; exact hc'_ge) (by rw [hA'card]; exact hN_c'_lt)
    have hbound : p + 1 - k ≤ k * A'.card - (k + 1).choose 2 + 1 := by
      rw [hA'card, Nat.choose_two_succ]
      have : k * (c' - 1) = k * c' - k := by rw [Nat.mul_sub_left_distrib, mul_one]
      omega
    exact ((min_le_left _ _).trans hbound).trans
      (hcore.trans (Finset.card_le_card (weightedRestrictedKSumset_mono α hA'A)))

private theorem choose_pred_prime_charP {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] : ∀ {m : ℕ}, m < p → ((p - 1).choose m : K) = (-1 : K) ^ m
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := choose_pred_prime_charP (K := K) (p := p) (m := m) (by omega)
    have hpas : (p - 1).choose m + (p - 1).choose (m + 1) = p.choose (m + 1) := by
      have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel (Fact.out : p.Prime).one_le).symm
      conv_rhs => rw [hp1]
      exact (Nat.choose_succ_succ (p - 1) m).symm
    have hdvd : p ∣ p.choose (m + 1) :=
      (Fact.out : p.Prime).dvd_choose_self (by omega) (by omega)
    have hzero : (p.choose (m + 1) : K) = 0 :=
      (CharP.cast_eq_zero_iff K p _).mpr hdvd
    have hcast : ((p - 1).choose m : K) + ((p - 1).choose (m + 1) : K) = 0 := by
      rw [← Nat.cast_add, hpas, hzero]
    rw [ih] at hcast
    rw [pow_succ', neg_one_mul]
    exact eq_neg_of_add_eq_zero_right hcast

private theorem coeff_two_var_linear_pow {K : Type*} [CommRing K] (α β : K) (N a b : ℕ)
    (hab : a + b = N) :
    ((MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C β * MvPolynomial.X (1 : Fin 2)) ^ N).coeff
      (Finsupp.equivFunOnFinite.symm ![a, b]) = (N.choose a : K) * α ^ a * β ^ b := by
  have hsum : (MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) +
      MvPolynomial.C β * MvPolynomial.X (1 : Fin 2)) =
      ∑ i : Fin 2, MvPolynomial.C (![α, β] i) * MvPolynomial.X i := by
    simp [Fin.sum_univ_two]
  rw [hsum]
  have h := coeff_weighted_sum_pow_mul_prod_X_pow (R := K) (k := 2) (N := N) ![α, β] ![a, b]
    (fun _ => 0) (by simp [Fin.sum_univ_two, hab])
  simp only [pow_zero, Finset.prod_const_one, mul_one, zero_le, forall_const, ↓reduceIte,
    Nat.sub_zero] at h
  rw [h]
  have hmult : Nat.multinomial Finset.univ ![a, b] = N.choose a := by
    have hpair : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [hpair, Nat.multinomial_insert (by decide), Nat.multinomial_singleton, mul_one]
    simp [hab]
  rw [hmult]
  simp [Fin.prod_univ_two, mul_assoc]

private theorem coeff_two_var_linear_pow_mul_vandermonde_ne_zero {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (hp_odd : p % 2 = 1) {α β : K}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hsum0 : α + β ≠ 0) :
    ((∑ i : Fin 2, MvPolynomial.C (![α, β] i) * MvPolynomial.X i) ^ (p - 1) *
        vandermondeMvPoly K 2).coeff (Finsupp.equivFunOnFinite.symm ![(p - 1) / 2, (p + 1) / 2]) ≠
      0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set d₀ := (p - 1) / 2
  set d₁ := (p + 1) / 2
  have hd0_pos : 1 ≤ d₀ := by dsimp only [d₀]; omega
  have hd1_eq : d₁ = d₀ + 1 := by dsimp only [d₀, d₁]; omega
  have hvand2 : vandermondeMvPoly K 2 =
      MvPolynomial.X (1 : Fin 2) - MvPolynomial.X (0 : Fin 2) := by
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
    simp [vandermondeMvPoly, Fin.prod_univ_two, h1]
  rw [hvand2, mul_sub, AddMonoidAlgebra.coeff_sub, sub_apply]
  have hL : (∑ i : Fin 2, MvPolynomial.C (![α, β] i) * MvPolynomial.X i) =
      MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C β * MvPolynomial.X (1 : Fin 2) := by
    simp [Fin.sum_univ_two]
  rw [hL]
  let Lpow := (MvPolynomial.C α * MvPolynomial.X (0 : Fin 2) +
    MvPolynomial.C β * MvPolynomial.X (1 : Fin 2)) ^ (p - 1)
  have hX1 : (Lpow * MvPolynomial.X (1 : Fin 2)).coeff
      (Finsupp.equivFunOnFinite.symm ![d₀, d₁]) =
      Lpow.coeff (Finsupp.equivFunOnFinite.symm ![d₀, d₀]) := by
    have hadd : Finsupp.equivFunOnFinite.symm ![d₀, d₁] =
        Finsupp.equivFunOnFinite.symm ![d₀, d₀] + Finsupp.single (1 : Fin 2) 1 := by
      ext i; fin_cases i <;> simp [hd1_eq]
    rw [hadd, MvPolynomial.coeff_mul_X]
  have hX0 : (Lpow * MvPolynomial.X (0 : Fin 2)).coeff
      (Finsupp.equivFunOnFinite.symm ![d₀, d₁]) =
      Lpow.coeff (Finsupp.equivFunOnFinite.symm ![d₀ - 1, d₁]) := by
    have hadd : Finsupp.equivFunOnFinite.symm ![d₀, d₁] =
        Finsupp.equivFunOnFinite.symm ![d₀ - 1, d₁] + Finsupp.single (0 : Fin 2) 1 := by
      ext i
      fin_cases i
      · simp; omega
      · simp
    rw [hadd, MvPolynomial.coeff_mul_X]
  rw [hX1, hX0,
    coeff_two_var_linear_pow α β (p - 1) d₀ d₀ (by dsimp only [d₀]; omega),
    coeff_two_var_linear_pow α β (p - 1) (d₀ - 1) d₁ (by dsimp only [d₀, d₁]; omega),
    choose_pred_prime_charP (K := K) (p := p) (m := d₀) (by dsimp only [d₀]; omega),
    choose_pred_prime_charP (K := K) (p := p) (m := d₀ - 1) (by dsimp only [d₀]; omega)]
  have hd0_eq : d₀ = (d₀ - 1) + 1 := (Nat.sub_add_cancel hd0_pos).symm
  have hfactor :
      (-1 : K) ^ d₀ * α ^ d₀ * β ^ d₀ - (-1 : K) ^ (d₀ - 1) * α ^ (d₀ - 1) * β ^ d₁ =
        (-1 : K) ^ d₀ * α ^ (d₀ - 1) * β ^ d₀ * (α + β) := by
    have h1 : (-1 : K) ^ d₀ = -((-1 : K) ^ (d₀ - 1)) := by
      conv_lhs => rw [hd0_eq, pow_succ]
      ring
    have h2 : α ^ d₀ = α ^ (d₀ - 1) * α := by conv_lhs => rw [hd0_eq, pow_succ]
    rw [hd1_eq, pow_succ β, h1, h2]
    ring
  rw [hfactor]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (pow_ne_zero _ hα)) (pow_ne_zero _ hβ)) hsum0

/-- Sharp binary law for distinct nonzero weights `α`, `β` and `2 ≤ |A|`: `min(p, 2 |A| - 2)` when
`α + β ≠ 0`, and `min(p - 1, 2 |A| - 2)` when `α + β = 0` (unit-exact for restricted difference
sets `A ˆ- A`). The law fails if one weight is zero, because the sums then form a dilate of `A`. -/
theorem card_binaryWeightedRestrictedSumset_ge_charP {K : Type*} [Field K] [DecidableEq K] {p : ℕ}
    [Fact p.Prime] [CharP K p] {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (hne : α ≠ β)
    {A : Finset K} (hA : 2 ≤ A.card) :
    min (if α + β = 0 then p - 1 else p) (2 * A.card - 2) ≤
      (weightedRestrictedKSumset ![α, β] A).card := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcalc2 : 2 * A.card - (2 + 1).choose 2 + 1 = 2 * A.card - 2 := by
    have : (2 + 1).choose 2 = 3 := by decide
    omega
  have hα_nz : ∀ i : Fin 2, ![α, β] i ≠ 0 := fun i => by fin_cases i <;> assumption
  have hα_inj : Function.Injective (![α, β] : Fin 2 → K) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · rfl
  by_cases hsum0 : α + β = 0
  · rw [ite_eq_left hsum0]
    have h := card_weightedRestrictedKSumset_ge_charP (K := K) (p := p) (k := 2)
      hα_nz hα_inj hA (by rw [Nat.choose_self]; omega)
    have h1 : p + 1 - 2 = p - 1 := by omega
    rwa [h1, hcalc2] at h
  · rw [ite_eq_right hsum0]
    by_cases hlt : 2 * A.card - 2 < p
    · have h := card_weightedRestrictedKSumset_ge_charP_core (K := K) (p := p) (k := 2)
        hα_nz hα_inj (by omega) hA (by omega)
      rw [hcalc2] at h
      exact (min_le_right _ _).trans h
    · push Not at hlt
      by_cases hp2eq : p = 2
      · obtain ⟨a₀, ha₀, a₁, ha₁, ha01⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
        let s₁ : K := α * a₀ + β * a₁
        let s₂ : K := α * a₁ + β * a₀
        have hs_ne : s₁ ≠ s₂ := by
          intro heq
          have hsub : (α - β) * (a₀ - a₁) = 0 := by
            have hdiff : (α - β) * (a₀ - a₁) = s₁ - s₂ := by dsimp only [s₁, s₂]; ring
            rw [hdiff, heq, sub_self]
          rcases mul_eq_zero.mp hsub with h1 | h2
          · exact hne (sub_eq_zero.mp h1)
          · exact ha01 (sub_eq_zero.mp h2)
        have hmem : ∀ x y : K, x ∈ A → y ∈ A → x ≠ y →
            α * x + β * y ∈ weightedRestrictedKSumset ![α, β] A := by
          intro x y hx hy hxy
          refine Finset.mem_image.mpr ⟨![x, y], Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
          · exact Fintype.mem_piFinset.mpr fun i => by fin_cases i <;> assumption
          · intro i j hij
            fin_cases i <;> fin_cases j
            · exact absurd rfl hij
            · exact hxy
            · exact hxy.symm
            · exact absurd rfl hij
          · simp [Fin.sum_univ_two]
        have hm1 : s₁ ∈ weightedRestrictedKSumset ![α, β] A := hmem a₀ a₁ ha₀ ha₁ ha01
        have hm2 : s₂ ∈ weightedRestrictedKSumset ![α, β] A := hmem a₁ a₀ ha₁ ha₀ ha01.symm
        have hpair : ({s₁, s₂} : Finset K) ⊆ weightedRestrictedKSumset ![α, β] A := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        calc min p (2 * A.card - 2) ≤ p := min_le_left _ _
          _ = 2 := hp2eq
          _ = ({s₁, s₂} : Finset K).card := (Finset.card_pair hs_ne).symm
          _ ≤ (weightedRestrictedKSumset ![α, β] A).card := Finset.card_le_card hpair
      · have hp_odd : p % 2 = 1 :=
          (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2eq
        have hcoeff := coeff_two_var_linear_pow_mul_vandermonde_ne_zero hp_odd hα hβ hsum0
        obtain ⟨A₀, A₁, hA₀A, hA₁A, hANR⟩ :=
          exists_fin2_weightedPolyRestrictedSumset_card_ge ![α, β]
            (by omega : (p - 1) / 2 + 1 ≤ A.card) (by omega : (p + 1) / 2 + 1 ≤ A.card)
            (by omega : (p - 1) + 1 = (p - 1) / 2 + (p + 1) / 2) hcoeff
        have hsub := Finset.card_le_card
          (weightedPolyRestrictedSumset_vandermonde_subset_weightedRestrictedKSumset ![α, β]
            (A := ![A₀, A₁]) (B := A) (fun i : Fin 2 => by fin_cases i <;> assumption))
        rw [show min p (2 * A.card - 2) = (p - 1) + 1 by omega]
        exact hANR.trans hsub

/-! ### 4. Alon's (2000) list-Snevily & odd-prime cyclic Snevily pincer -/

/-- Dyson–Vandermonde square diagonal coefficient
`[∏ X_i^{k-1}] Vand(X)^2 = (-1)^{C(k,2)} k!`. -/
theorem dyson_vandermonde_sq_coeff (k : ℕ) :
    (vandermondeMvPoly ℤ k ^ 2).coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin k => k - 1) =
      (-1 : ℤ) ^ k.choose 2 * (k.factorial : ℤ) := by
  rw [sq, vandermondeMvPoly_eq_sum_perm, Finset.sum_mul, MvPolynomial.coeff_sum]
  have hinner : ∀ σ : Equiv.Perm (Fin k),
      (((Equiv.Perm.sign σ : ℤ) •
          ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (σ i).val) *
        ∑ τ : Equiv.Perm (Fin k), (Equiv.Perm.sign τ : ℤ) •
          ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (τ i).val).coeff
          (Finsupp.equivFunOnFinite.symm fun _ : Fin k => k - 1) =
        (-1 : ℤ) ^ k.choose 2 := by
    intro σ
    rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    have hterm : ∀ τ : Equiv.Perm (Fin k),
        (((Equiv.Perm.sign σ : ℤ) •
            ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (σ i).val) *
          ((Equiv.Perm.sign τ : ℤ) •
            ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (τ i).val)).coeff
            (Finsupp.equivFunOnFinite.symm fun _ : Fin k => k - 1) =
          (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) *
            if Finsupp.equivFunOnFinite.symm (fun _ : Fin k => k - 1) =
                Finsupp.indicator Finset.univ (fun i _ => (σ i).val + (τ i).val) then 1 else 0 := by
      intro τ
      rw [smul_mul_smul_comm, AddMonoidAlgebra.coeff_smul, smul_apply, zsmul_eq_mul]
      have hprod :
          (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (σ i).val) *
            (∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ (τ i).val) =
            ∏ i : Fin k, (MvPolynomial.X i : MvPolynomial (Fin k) ℤ) ^ ((σ i).val + (τ i).val) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => (pow_add _ _ _).symm
      rw [hprod, MvPolynomial.coeff_prod_X_pow, Int.cast_id]
    simp_rw [hterm]
    let τ₀ : Equiv.Perm (Fin k) := σ.trans Fin.revPerm
    rw [Finset.sum_eq_single τ₀]
    · have heq : Finsupp.equivFunOnFinite.symm (fun _ : Fin k => k - 1) =
          Finsupp.indicator Finset.univ (fun i _ => (σ i).val + (τ₀ i).val) := by
        ext i
        simp only [Finsupp.indicator_apply, Finset.mem_univ, ↓reduceDIte]
        change k - 1 = (σ i).val + (τ₀ i).val
        dsimp only [τ₀]
        rw [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
        have hlt := (σ i).isLt
        omega
      rw [ite_eq_left heq, mul_one]
      have htr : Equiv.Perm.sign τ₀ =
          Equiv.Perm.sign σ * Equiv.Perm.sign (Fin.revPerm (n := k)) := by
        have hmul : τ₀ = Fin.revPerm (n := k) * σ := rfl
        rw [hmul, map_mul, mul_comm]
      rw [htr, Units.val_mul, ← mul_assoc]
      have hsq : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsq, one_mul, sign_revPerm_int]
    · intro τ _ hne
      have hneq : Finsupp.equivFunOnFinite.symm (fun _ : Fin k => k - 1) ≠
          Finsupp.indicator Finset.univ (fun i _ => (σ i).val + (τ i).val) := by
        intro heq
        apply hne
        ext i
        have hi : k - 1 = (σ i).val + (τ i).val := by simpa using DFunLike.congr_fun heq i
        dsimp only [τ₀]
        rw [Equiv.trans_apply, Fin.revPerm_apply, Fin.val_rev]
        have hlt := (σ i).isLt
        omega
      rw [ite_eq_right hneq, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_comm]

/-- **Alon's list-Snevily theorem** (Alon 2000): over any field `K` with `k! ≠ 0`, for any
`a : Fin k → K` and lists `B i` of size `k`, there is an injective selection `b i ∈ B i` such that
`i ↦ a i + b i` is also injective. -/
theorem alon_list_snevily {K : Type*} [Field K] {k : ℕ} (hk : (k.factorial : K) ≠ 0)
    (a : Fin k → K) (B : Fin k → Finset K) (hB : ∀ i : Fin k, (B i).card = k) :
    ∃ b : Fin k → K, (∀ i : Fin k, b i ∈ B i) ∧ Function.Injective b ∧
      Function.Injective fun i : Fin k => a i + b i := by
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  · let S : Finset (Fin k × Fin k) := Finset.univ.filter fun p => p.fst < p.snd
    have hScard : S.card = k.choose 2 := by
      dsimp only [S]
      rw [← image_sigma_Ioi_eq_filter_lt, Finset.card_image_of_injective, Finset.card_sigma,
        sum_card_Ioi_fin]
      intro p₁ p₂ heq
      exact Sigma.ext (Prod.mk.inj heq).left (heq_of_eq (Prod.mk.inj heq).right)
    let P₁ : MvPolynomial (Fin k) K := vandermondeMvPoly K k
    let P₂ : MvPolynomial (Fin k) K :=
      ∏ i : Fin k, ∏ j ∈ Finset.Ioi i,
        ((MvPolynomial.X j + MvPolynomial.C (a j)) - (MvPolynomial.X i + MvPolynomial.C (a i)))
    let P : MvPolynomial (Fin k) K := P₁ * P₂
    have hP₂_eq : P₂ =
        ∏ p ∈ S, ((MvPolynomial.X p.snd - MvPolynomial.X p.fst) +
          MvPolynomial.C (a p.snd - a p.fst)) := by
      dsimp only [P₂, S]
      rw [prod_Ioi_eq_prod_lt_pairs]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [map_sub]
      ring
    have hlin : ∀ p ∈ S,
        ((MvPolynomial.X p.snd : MvPolynomial (Fin k) K) -
          MvPolynomial.X p.fst).totalDegree ≤ 1 := fun _ _ => by total_degree
    obtain ⟨R, hR_eq, hR_deg⟩ := prod_add_C_eq_prod_add_rem S
      (fun p => MvPolynomial.X p.snd - MvPolynomial.X p.fst) hlin (fun p => a p.snd - a p.fst)
    have hP₁_S : P₁ = ∏ p ∈ S, (MvPolynomial.X p.snd - MvPolynomial.X p.fst) :=
      prod_Ioi_eq_prod_lt_pairs fun i j => MvPolynomial.X j - MvPolynomial.X i
    have hP_split : P = P₁ ^ 2 + P₁ * R := by
      dsimp only [P]
      rw [hP₂_eq, hR_eq, ← hP₁_S, sq, mul_add]
    have hP₁_deg : P₁.totalDegree ≤ k.choose 2 := totalDegree_vandermondeMvPoly_le K k
    let t : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ : Fin k => k - 1
    have hsum_k : (∑ _i : Fin k, (k - 1)) = 2 * k.choose 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.two_mul_choose_two]
    have ht_deg : t.degree = 2 * k.choose 2 := by
      change t.sum (fun _ e => e) = _
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      exact hsum_k
    have hrem_deg : ∀ hRne : R ≠ 0, (P₁ * R).totalDegree < 2 * k.choose 2 := by
      intro hRne
      have hRlt : R.totalDegree < k.choose 2 := by
        rcases hR_deg with h0 | hlt
        · exact absurd h0 hRne
        · rwa [hScard] at hlt
      exact (MvPolynomial.totalDegree_mul _ _).trans_lt (by omega)
    have hrem_coeff : (P₁ * R).coeff t = 0 := by
      by_cases hR0 : R = 0
      · simp [hR0]
      · exact coeff_eq_zero_of_totalDegree_lt_sum (hsum_k.symm ▸ hrem_deg hR0)
    have hP₁_sq_coeff : (P₁ ^ 2).coeff t = (-1 : K) ^ k.choose 2 * (k.factorial : K) := by
      have hZ := dyson_vandermonde_sq_coeff k
      have hmap := congrArg (Int.castRingHom K) hZ
      have hcm : Int.castRingHom K ((vandermondeMvPoly ℤ k ^ 2).coeff t) = (P₁ ^ 2).coeff t := by
        rw [← MvPolynomial.coeff_map, map_pow, map_vandermondeMvPoly]
      rw [hcm] at hmap
      simpa using hmap
    have hP_coeff : P.coeff t ≠ 0 := by
      rw [hP_split, AddMonoidAlgebra.coeff_add, add_apply, hrem_coeff, add_zero,
        hP₁_sq_coeff]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hk
    have hP_deg_le : P.totalDegree ≤ t.degree := by
      by_cases hR0 : R = 0
      · total_degree [hP_split, ht_deg, hR0, mul_zero, add_zero]
      · total_degree [hP_split, ht_deg, (hrem_deg hR0).le]
    have hP_deg : P.totalDegree = t.degree :=
      le_antisymm hP_deg_le
        (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hP_coeff))
    have htB : ∀ i : Fin k, t i < (B i).card := fun i => by
      change k - 1 < (B i).card
      rw [hB i]
      omega
    obtain ⟨b, hbB, hbP⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
      P t hP_coeff hP_deg B htB
    have hP₁_ne : MvPolynomial.eval b P₁ ≠ 0 := fun h0 => hbP (by simp [P, map_mul, h0])
    have hP₂_ne : MvPolynomial.eval b P₂ ≠ 0 := fun h0 => hbP (by simp [P, map_mul, h0])
    have hP₂_eval : MvPolynomial.eval b P₂ =
        MvPolynomial.eval (fun i => a i + b i) (vandermondeMvPoly K k) := by
      dsimp only [P₂, vandermondeMvPoly]
      simp only [map_prod, map_sub, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring
    rw [hP₂_eval] at hP₂_ne
    exact ⟨b, hbB, (eval_vandermondeMvPoly_ne_zero_iff b).mp hP₁_ne,
      (eval_vandermondeMvPoly_ne_zero_iff (fun i => a i + b i)).mp hP₂_ne⟩

/-- **Snevily's theorem for prime-order cyclic groups** (Alon 2000): for every odd prime `p` and
any `A, B : Finset (ZMod p)` with `A.card = B.card`, there exists a bijection `e : A ≃ B` such that
`a ↦ a.val + (e a).val` is injective. -/
theorem snevily_zmod_odd_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (A B : Finset (ZMod p))
    (hcard : A.card = B.card) :
    ∃ e : A ≃ B, Function.Injective fun a : A => a.val + (e a).val := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hAle : A.card ≤ p := (Finset.card_le_univ A).trans_eq (ZMod.card p)
  by_cases hlt : A.card < p
  · let k := A.card
    have hk_ne : (k.factorial : ZMod p) ≠ 0 := factorial_ne_zero_of_lt_charP hlt
    let eA : Fin k ≃ A := (Fintype.equivFinOfCardEq (by simp [k])).symm
    obtain ⟨b, hbB, hb_inj, hsum_inj⟩ := alon_list_snevily hk_ne (fun i => (eA i).val)
      (fun _ => B) (fun _ => hcard.symm)
    let fB : Fin k → B := fun i => ⟨b i, hbB i⟩
    have hfB_inj : Function.Injective fB := fun i j h =>
      hb_inj (congrArg Subtype.val h)
    have hfB_bij : Function.Bijective fB :=
      (Fintype.bijective_iff_injective_and_card fB).mpr
        ⟨hfB_inj, by simp [k, hcard]⟩
    let eB : Fin k ≃ B := Equiv.ofBijective fB hfB_bij
    refine ⟨eA.symm.trans eB, ?_⟩
    intro x y hxy
    have h1 : (eA (eA.symm x)).val + b (eA.symm x) = (eA (eA.symm y)).val + b (eA.symm y) := by
      simpa [eB, fB] using hxy
    exact eA.symm.injective (hsum_inj h1)
  · have hAp : A.card = p := by omega
    have hBp : B.card = p := by omega
    have hA_univ : A = Finset.univ := Finset.eq_univ_of_card A (by rw [hAp, ZMod.card])
    have hB_univ : B = Finset.univ := Finset.eq_univ_of_card B (by rw [hBp, ZMod.card])
    let e : A ≃ B :=
      { toFun := fun x => ⟨x.val, hB_univ ▸ Finset.mem_univ _⟩
        invFun := fun y => ⟨y.val, hA_univ ▸ Finset.mem_univ _⟩
        left_inv := fun x => Subtype.ext rfl
        right_inv := fun y => Subtype.ext rfl }
    refine ⟨e, ?_⟩
    intro x y hxy
    have h2 : ((2 : ℕ) : ZMod p) ≠ 0 :=
      natCast_ne_zero_of_pos_of_lt_charP (n := 2) (by omega) (by omega)
    have hmul : ((2 : ℕ) : ZMod p) * x.val = ((2 : ℕ) : ZMod p) * y.val := by
      have hxy' : x.val + x.val = y.val + y.val := hxy
      rw [Nat.cast_ofNat, two_mul, two_mul]
      exact hxy'
    exact Subtype.ext (mul_left_cancel₀ h2 hmul)

/-- **Even-order Hall–Paige obstruction:** on `ZMod (2 * m)` (`m ≥ 1`), no bijection `e` has
`x ↦ x + e x` injective. -/
theorem not_snevily_zmod_even {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∃ e : ZMod (2 * m) ≃ ZMod (2 * m), Function.Injective fun x : ZMod (2 * m) => x + e x := by
  have : NeZero (2 * m) := ⟨by omega⟩
  rintro ⟨e, hinj⟩
  have hbij : Function.Bijective (fun x : ZMod (2 * m) => x + e x) :=
    Finite.injective_iff_bijective.mp hinj
  have hsum1 : ∑ x : ZMod (2 * m), (x + e x) = ∑ x : ZMod (2 * m), x :=
    Fintype.sum_bijective _ hbij _ _ (fun _ => rfl)
  have hsum2 : ∑ x : ZMod (2 * m), (x + e x) =
      (∑ x : ZMod (2 * m), x) + ∑ x : ZMod (2 * m), x := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp e (fun x => x)]
  have hsum_zero : ∑ x : ZMod (2 * m), x = 0 := by
    have h := hsum2.symm.trans hsum1
    have h' : (∑ x : ZMod (2 * m), x) + (∑ x : ZMod (2 * m), x) =
        (∑ x : ZMod (2 * m), x) + 0 := by simpa using h
    exact add_left_cancel h'
  have hval : ∑ x : ZMod (2 * m), x = ((m * (2 * m - 1) : ℕ) : ZMod (2 * m)) := by
    have heq : ∑ x : ZMod (2 * m), x = ∑ i : Fin (2 * m), (i.val : ZMod (2 * m)) := by
      refine (Finset.sum_bij (fun (i : Fin (2 * m)) _ => (i.val : ZMod (2 * m)))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)).symm
      · intro i _ j _ h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hv
        exact Fin.ext hv
      · intro x _
        exact ⟨⟨x.val, x.val_lt⟩, Finset.mem_univ _, ZMod.natCast_zmod_val x⟩
    rw [heq, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun n => n), Finset.sum_range_id]
    congr 1
    have hdiv : 2 * m * (2 * m - 1) / 2 = m * (2 * m - 1) := by
      rw [mul_assoc, Nat.mul_div_right _ (by omega)]
    exact hdiv
  rw [hval, ZMod.natCast_eq_zero_iff] at hsum_zero
  obtain ⟨q, hq⟩ := hsum_zero
  have h2dvd : 2 ∣ 2 * m - 1 := ⟨q, by
    have hmul : m * (2 * m - 1) = m * (2 * q) := by rw [hq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hmul⟩
  omega

/-! ### 5. Unit-exact subset-sum pincer & Olson (1968) / Dias da Silva–Hamidoune (1994)
`4 p ≤ |A|² + 6` zero-sum theorem -/

private theorem subset_sum_quad_ident (c : ℕ) :
    let k := (c + 1) / 2
    k * (c + 1) - k ^ 2 = (c + 1) ^ 2 / 4 := by
  intro k
  have hsq : k * (c + 1) - k ^ 2 = k * (c + 1 - k) := by
    rw [Nat.mul_sub_left_distrib, sq]
  rw [hsq]
  rcases Nat.even_or_odd (c + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hk : k = m := by dsimp only [k]; omega
    have hsub : c + 1 - k = m := by omega
    rw [hsub, hk, hm]
    have h1 : (m + m) ^ 2 = 4 * (m * m) := by ring
    rw [h1, Nat.mul_div_right _ (by omega)]
  · have hk : k = m := by dsimp only [k]; omega
    have hsub : c + 1 - k = m + 1 := by omega
    rw [hsub, hk, hm]
    have h1 : (2 * m + 1) ^ 2 = 4 * (m * (m + 1)) + 1 := by ring
    rw [h1]
    omega

/-- **Erdős–Heilbronn subset-sum lower bound:** for `0 ∉ A`,
`|Σ(A)| ≥ min(p, ⌊(|A| + 1)² / 4⌋ + 1)`. -/
theorem card_finsetSubsetSums_ge_charP {K : Type*} [Field K] [DecidableEq K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {A : Finset K} (h0 : (0 : K) ∉ A) :
    min p ((A.card + 1) ^ 2 / 4 + 1) ≤ (finsetSubsetSums A).card := by
  let A₀ : Finset K := insert 0 A
  have hA₀card : A₀.card = A.card + 1 := Finset.card_insert_of_notMem h0
  let k := (A.card + 1) / 2
  have hkA₀ : k ≤ A₀.card := by rw [hA₀card]; dsimp only [k]; omega
  have hsub : restrictedKSumset k A₀ ⊆ finsetSubsetSums A := by
    intro s hs
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hTA₀, _⟩ := Finset.mem_powersetCard.mp hT
    refine Finset.mem_image.mpr ⟨T.erase 0, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro x hx
      obtain ⟨hx0, hxT⟩ := Finset.mem_erase.mp hx
      have hxA₀ := hTA₀ hxT
      rcases Finset.mem_insert.mp hxA₀ with rfl | hxA
      · exact absurd rfl hx0
      · exact hxA
    · by_cases h0T : (0 : K) ∈ T
      · have h := Finset.add_sum_erase T (fun x => x) h0T
        simpa using h
      · rw [Finset.erase_eq_of_notMem h0T]
  have hDSH := card_restrictedKSumset_ge_charP (K := K) (p := p) (k := k) (A := A₀) hkA₀
  rw [hA₀card, subset_sum_quad_ident A.card] at hDSH
  exact hDSH.trans (Finset.card_le_card hsub)

private theorem sum_range_succ_eq_tri (n : ℕ) :
    ∑ r ∈ Finset.range n, (r + 1) = n * (n + 1) / 2 := by
  rw [Finset.sum_add_distrib, Finset.sum_range_id, Finset.sum_const, Finset.card_range,
    smul_eq_mul, mul_one]
  have he1 := (Nat.even_mul_pred_self n).two_dvd
  have he2 := Nat.two_dvd_mul_add_one n
  have hmul2 : 2 * (n * (n - 1) / 2 + n) = 2 * (n * (n + 1) / 2) := by
    rw [Nat.mul_add, Nat.mul_div_cancel' he1, Nat.mul_div_cancel' he2]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.add_sub_cancel]; ring
  omega

private theorem sum_Icc_sub_eq_tri (a s : ℕ) :
    ∑ j ∈ Finset.Icc (a + 1) (a + s), (j - a) = s * (s + 1) / 2 := by
  have hbij : ∑ j ∈ Finset.Icc (a + 1) (a + s), (j - a) = ∑ r ∈ Finset.range s, (r + 1) := by
    refine Finset.sum_bij (fun j _ => j - a - 1) ?_ ?_ ?_ ?_
    · intro j hj
      have h := Finset.mem_Icc.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := Finset.mem_Icc.mp hj₁
      have h2 := Finset.mem_Icc.mp hj₂
      omega
    · intro r hr
      have hr' := Finset.mem_range.mp hr
      exact ⟨a + 1 + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      have h := Finset.mem_Icc.mp hj; omega
  rw [hbij]
  exact sum_range_succ_eq_tri s

private theorem centered_subset_sum_mem_Icc (c : ℕ) {U : Finset ℕ}
    (hU : U ⊆ (Finset.range (c + 1)).erase (c / 2)) :
    (∑ j ∈ U, ((j : ℤ) - ((c / 2 : ℕ) : ℤ))) ∈
      Finset.Icc (-(((c / 2) * ((c / 2) + 1) / 2 : ℕ) : ℤ))
        ((((c - c / 2) * ((c - c / 2) + 1) / 2 : ℕ) : ℤ)) := by
  set m := c / 2
  set s := c - m
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · have hlow_sum : -(∑ j ∈ Finset.range m, ((m : ℤ) - (j : ℤ))) ≤
        ∑ j ∈ U, ((j : ℤ) - (m : ℤ)) := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not U (fun j => j < m)
        (fun j => ((j : ℤ) - (m : ℤ)))).symm
      have hpos_ge : 0 ≤ ∑ j ∈ U.filter (fun j => ¬ j < m), ((j : ℤ) - (m : ℤ)) :=
        Finset.sum_nonneg fun j hj => by
          have := (Finset.mem_filter.mp hj).right
          omega
      have hneg_le : ∑ j ∈ U.filter (fun j => j < m), ((m : ℤ) - (j : ℤ)) ≤
          ∑ j ∈ Finset.range m, ((m : ℤ) - (j : ℤ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg
          (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).right)
          (fun j hj _ => by have := Finset.mem_range.mp hj; omega)
      have hneg_eq : ∑ j ∈ U.filter (fun j => j < m), ((j : ℤ) - (m : ℤ)) =
          -(∑ j ∈ U.filter (fun j => j < m), ((m : ℤ) - (j : ℤ))) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      omega
    have htri_m : ∑ j ∈ Finset.range m, ((m : ℤ) - (j : ℤ)) = ((m * (m + 1) / 2 : ℕ) : ℤ) := by
      have hnat : ∑ j ∈ Finset.range m, (m - j) = m * (m + 1) / 2 := by
        have hrev : ∑ j ∈ Finset.range m, (m - j) = ∑ j ∈ Finset.range m, (j + 1) := by
          rw [← Finset.sum_range_reflect (fun j => j + 1) m]
          refine Finset.sum_congr rfl fun j hj => ?_
          have := Finset.mem_range.mp hj
          omega
        rw [hrev]
        exact sum_range_succ_eq_tri m
      rw [← hnat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [Nat.cast_sub (by omega)]
    omega
  · have hhi_sum : ∑ j ∈ U, ((j : ℤ) - (m : ℤ)) ≤
        ∑ j ∈ Finset.Icc (m + 1) c, ((j : ℤ) - (m : ℤ)) := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not U (fun j => m < j)
        (fun j => ((j : ℤ) - (m : ℤ)))).symm
      have hneg_le0 : ∑ j ∈ U.filter (fun j => ¬ m < j), ((j : ℤ) - (m : ℤ)) ≤ 0 :=
        Finset.sum_nonpos fun j hj => by
          have := (Finset.mem_filter.mp hj).right
          omega
      have hpos_le : ∑ j ∈ U.filter (fun j => m < j), ((j : ℤ) - (m : ℤ)) ≤
          ∑ j ∈ Finset.Icc (m + 1) c, ((j : ℤ) - (m : ℤ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
          (fun j hj _ => by have := (Finset.mem_Icc.mp hj).left; omega)
        obtain ⟨hjU, hmj⟩ := Finset.mem_filter.mp hj
        have hjr := Finset.mem_range.mp (Finset.mem_erase.mp (hU hjU)).right
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      omega
    have htri_s : ∑ j ∈ Finset.Icc (m + 1) c, ((j : ℤ) - (m : ℤ)) =
        ((s * (s + 1) / 2 : ℕ) : ℤ) := by
      have hnat : ∑ j ∈ Finset.Icc (m + 1) c, (j - m) = s * (s + 1) / 2 := by
        have hc_eq : c = m + s := by dsimp only [m, s]; omega
        rw [hc_eq]
        exact sum_Icc_sub_eq_tri m s
      rw [← hnat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := (Finset.mem_Icc.mp hj).left
      rw [Nat.cast_sub (by omega)]
    omega

/-- Matching unit-exact centered-interval attainment of `|Σ(A)| = min(p, ⌊(c + 1)² / 4⌋ + 1)`
for all `c < p` on `ZMod p`. -/
theorem exists_finsetSubsetSums_card_eq_zmod {p c : ℕ} [Fact p.Prime] (hc : c < p) :
    ∃ A : Finset (ZMod p), (0 : ZMod p) ∉ A ∧ A.card = c ∧
      (finsetSubsetSums A).card = min p ((c + 1) ^ 2 / 4 + 1) := by
  let m := c / 2
  let s := c - m
  let idxSet : Finset ℕ := (Finset.range (c + 1)).erase m
  let f : ℕ → ZMod p := fun j => ((j : ℤ) - (m : ℤ) : ZMod p)
  have hf_inj : Set.InjOn f (Finset.range (c + 1)) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 : j₁ < c + 1 := Finset.mem_range.mp hj₁
    have h2 : j₂ < c + 1 := Finset.mem_range.mp hj₂
    have heq' : (j₁ : ZMod p) = (j₂ : ZMod p) := by
      dsimp only [f] at heq
      have hadd := congrArg (· + (m : ZMod p)) heq
      simpa using hadd
    have hval := congrArg ZMod.val heq'
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
  let A : Finset (ZMod p) := idxSet.image f
  have hm_mem : m ∈ Finset.range (c + 1) := Finset.mem_range.mpr (by dsimp only [m]; omega)
  have h0_notMem : (0 : ZMod p) ∉ A := by
    intro h0
    obtain ⟨j, hj, hfj⟩ := Finset.mem_image.mp h0
    obtain ⟨hjm, hjr⟩ := Finset.mem_erase.mp hj
    have hfm : f m = 0 := by simp [f]
    exact hjm (hf_inj hjr hm_mem (hfj.trans hfm.symm))
  have hAcard : A.card = c := by
    rw [Finset.card_image_of_injOn (hf_inj.mono (Finset.erase_subset m _)),
      Finset.card_erase_of_mem hm_mem, Finset.card_range]
    omega
  refine ⟨A, h0_notMem, hAcard, le_antisymm ?_ ?_⟩
  · refine le_min ((Finset.card_le_univ _).trans_eq (ZMod.card p)) ?_
    let lo : ℤ := -((m * (m + 1) / 2 : ℕ) : ℤ)
    let hi : ℤ := ((s * (s + 1) / 2 : ℕ) : ℤ)
    have hsub_icc : finsetSubsetSums A ⊆ (Finset.Icc lo hi).image (Int.cast : ℤ → ZMod p) := by
      intro x hx
      obtain ⟨T, hTA, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨U, hUidx, rfl⟩ := Finset.subset_image_iff.mp (Finset.mem_powerset.mp hTA)
      have hfU : Set.InjOn f U := hf_inj.mono (hUidx.trans (Finset.erase_subset m _))
      rw [Finset.sum_image (fun a ha b hb h => hfU ha hb h)]
      have hcast : (∑ j ∈ U, f j) = ((∑ j ∈ U, ((j : ℤ) - (m : ℤ)) : ℤ) : ZMod p) := by simp [f]
      rw [hcast]
      exact Finset.mem_image.mpr ⟨_, centered_subset_sum_mem_Icc c hUidx, rfl⟩
    have hcard_icc : (Finset.Icc lo hi).card = (c + 1) ^ 2 / 4 + 1 := by
      rw [Int.card_Icc]
      have hdiff : hi + 1 - lo = (((m * (m + 1) / 2 + s * (s + 1) / 2 + 1 : ℕ) : ℤ)) := by
        dsimp only [lo, hi]; push_cast; ring
      rw [hdiff, Int.toNat_natCast]
      have hcomb : m * (m + 1) / 2 + s * (s + 1) / 2 = (c + 1) ^ 2 / 4 := by
        rcases Nat.even_or_odd c with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hm_eq : m = t := by dsimp only [m]; omega
          have hs_eq : s = t := by dsimp only [s, m]; omega
          rw [hm_eq, hs_eq, ht, show (t + t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 by ring,
            ← two_mul, Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one t)]
          omega
        · have hm_eq : m = t := by dsimp only [m]; omega
          have hs_eq : s = t + 1 := by dsimp only [s, m]; omega
          rw [hm_eq, hs_eq, ht]
          have hmul2 : 2 * (t * (t + 1) / 2 + (t + 1) * (t + 1 + 1) / 2) =
              2 * ((t + 1) * (t + 1)) := by
            rw [Nat.mul_add, Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one t),
              Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one (t + 1))]
            ring
          rw [show (2 * t + 1 + 1) ^ 2 = 4 * ((t + 1) * (t + 1)) by ring,
            Nat.mul_div_right _ (by omega)]
          omega
      omega
    exact (Finset.card_le_card hsub_icc).trans (Finset.card_image_le.trans_eq hcard_icc)
  · have h := card_finsetSubsetSums_ge_charP (K := ZMod p) (p := p) h0_notMem
    rwa [hAcard] at h

/-- **All-residue & zero-sum nonempty subset-sum theorem** [Olson1968; DiasDaSilvaHamidoune1994]:
for every prime `p` and `A : Finset (ZMod p)` with `4 * p ≤ A.card ^ 2 + 6` (equivalently
`|A| > √(4 p - 7)`), every residue `g : ZMod p` is the sum of a nonempty subset `T ⊆ A`.
Olson (1968) [Olson1968] proved the `O(√p)` completeness theorem for `|A| ≥ √(4 p - 3) + 1`, and
Dias da Silva–Hamidoune (1994) [DiasDaSilvaHamidoune1994] sharpened the threshold to
`4 * p ≤ A.card ^ 2 + 6` via `card_finsetSubsetSums_ge_charP`. -/
theorem olson_forall_exists_nonempty_subset_sum_eq {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hA : 4 * p ≤ A.card ^ 2 + 6) (g : ZMod p) :
    ∃ T : Finset (ZMod p), T ⊆ A ∧ T.Nonempty ∧ ∑ x ∈ T, x = g := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hdiv : p ≤ A.card ^ 2 / 4 + 1 := by
    rcases Nat.even_or_odd A.card with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht] at hA ⊢
      have h1 : (t + t) ^ 2 = 4 * (t * t) := by ring
      rw [h1] at hA ⊢
      omega
    · rw [ht] at hA ⊢
      have h1 : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
      rw [h1] at hA ⊢
      omega
  have hA2 : 2 ≤ A.card := by
    by_contra hlt
    have hcases : A.card = 0 ∨ A.card = 1 := by omega
    rcases hcases with h | h <;> rw [h] at hA <;> omega
  have hsurj : ∀ B : Finset (ZMod p), (0 : ZMod p) ∉ B → A.card - 1 ≤ B.card →
      ∀ y : ZMod p, ∃ S : Finset (ZMod p), S ⊆ B ∧ ∑ x ∈ S, x = y := by
    intro B h0B hBcard y
    have hge := card_finsetSubsetSums_ge_charP (K := ZMod p) (p := p) h0B
    have hquad : p ≤ (B.card + 1) ^ 2 / 4 + 1 := by
      have hle : A.card ^ 2 ≤ (B.card + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hdiv_le : A.card ^ 2 / 4 ≤ (B.card + 1) ^ 2 / 4 := Nat.div_le_div_right hle
      omega
    rw [min_eq_left hquad] at hge
    have huniv : finsetSubsetSums B = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by rw [ZMod.card]; exact hge))
    have hy : y ∈ finsetSubsetSums B := huniv ▸ Finset.mem_univ y
    obtain ⟨S, hSB, hSsum⟩ := Finset.mem_image.mp hy
    exact ⟨S, Finset.mem_powerset.mp hSB, hSsum⟩
  by_cases hg0 : g = 0
  · subst hg0
    by_cases h0A : (0 : ZMod p) ∈ A
    · exact ⟨{0}, Finset.singleton_subset_iff.mpr h0A, Finset.singleton_nonempty 0, by simp⟩
    · obtain ⟨a₀, ha₀A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      let B := A.erase a₀
      have h0B : (0 : ZMod p) ∉ B := fun h => h0A (Finset.mem_of_mem_erase h)
      obtain ⟨S, hSB, hSsum⟩ := hsurj B h0B Finset.pred_card_le_card_erase (-a₀)
      have ha₀_notS : a₀ ∉ S := fun h => (Finset.notMem_erase a₀ A) (hSB h)
      refine ⟨insert a₀ S, Finset.insert_subset ha₀A (hSB.trans (Finset.erase_subset a₀ A)),
        Finset.insert_nonempty a₀ S, ?_⟩
      rw [Finset.sum_insert ha₀_notS, hSsum, add_neg_cancel]
  · obtain ⟨T, hTB, hTsum⟩ :=
      hsurj (A.erase 0) (Finset.notMem_erase 0 A) Finset.pred_card_le_card_erase g
    have hTne : T.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp, Finset.sum_empty] at hTsum
      exact hg0 hTsum.symm
    exact ⟨T, hTB.trans (Finset.erase_subset 0 A), hTne, hTsum⟩

/-- Matching zero-sum-free subset `{1, …, m} ⊆ ZMod p` whenever `m * (m + 1) < 2 * p`. -/
theorem exists_zero_sum_free_subset_zmod {p m : ℕ} [Fact p.Prime] (hm : m * (m + 1) < 2 * p) :
    ∃ A : Finset (ZMod p), A.card = m ∧ ∀ T : Finset (ZMod p), T ⊆ A → T.Nonempty →
      ∑ x ∈ T, x ≠ 0 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmp : m < p := by
    by_contra hge
    have hpm : p ≤ m := by omega
    have h1 : p * (p + 1) ≤ m * (m + 1) := Nat.mul_le_mul hpm (by omega)
    have h2 : 2 * p ≤ p * (p + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left p (by omega)
    omega
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.Icc 1 m) := by
    intro a ha b hb heq
    have ha' := (Finset.mem_Icc.mp ha).right
    have hb' := (Finset.mem_Icc.mp hb).right
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
  let A : Finset (ZMod p) := (Finset.Icc 1 m).image (Nat.cast : ℕ → ZMod p)
  refine ⟨A, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  · intro T hTA hTne
    obtain ⟨S, hSIcc, rfl⟩ := Finset.subset_image_iff.mp hTA
    have hSne : S.Nonempty := by
      rcases hTne with ⟨x, hx⟩
      obtain ⟨j, hjS, _⟩ := Finset.mem_image.mp hx
      exact ⟨j, hjS⟩
    rw [Finset.sum_image (fun a ha b hb h => hinj (hSIcc ha) (hSIcc hb) h), ← Nat.cast_sum]
    have hsum_pos : 1 ≤ ∑ j ∈ S, j := by
      obtain ⟨j₀, hj₀⟩ := hSne
      have hj₀_ge : 1 ≤ j₀ := (Finset.mem_Icc.mp (hSIcc hj₀)).left
      exact hj₀_ge.trans (Finset.single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hj₀)
    have hsum_le : ∑ j ∈ S, j ≤ ∑ j ∈ Finset.Icc 1 m, j :=
      Finset.sum_le_sum_of_subset_of_nonneg hSIcc (fun _ _ _ => Nat.zero_le _)
    have htri : ∑ j ∈ Finset.Icc 1 m, j = m * (m + 1) / 2 := by
      simpa using sum_Icc_sub_eq_tri 0 m
    have hsum_lt_p : ∑ j ∈ S, j < p := by omega
    exact natCast_ne_zero_of_pos_of_lt_charP (by omega) hsum_lt_p

/-! ### 6. Unit-exact AP extremals & complete three-tier `ZMod n` (`n ≥ 2`) modular dichotomies -/

private theorem injOn_ap_zmod {p c : ℕ} [Fact p.Prime] (hcp : c ≤ p) (a d : ZMod p) (hd : d ≠ 0) :
    Set.InjOn (fun j : ℕ => a + j • d) (Finset.range c) := by
  intro j₁ hj₁ j₂ hj₂ heq
  have h1 : j₁ < c := Finset.mem_range.mp hj₁
  have h2 : j₂ < c := Finset.mem_range.mp hj₂
  have hsmul : (j₁ : ZMod p) * d = (j₂ : ZMod p) * d := by
    have hadd := add_left_cancel heq
    simpa [nsmul_eq_mul] using hadd
  have hcast : (j₁ : ZMod p) = (j₂ : ZMod p) := mul_right_cancel₀ hd hsmul
  have hv := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv

private theorem choose_two_le_sum_finset_nat {S : Finset ℕ} {k : ℕ} (hcard : S.card = k) :
    k.choose 2 ≤ ∑ j ∈ S, j := by
  let e : Fin k ↪o ℕ := S.orderEmbOfFin hcard
  have hsum_e : ∑ j ∈ S, j = ∑ i : Fin k, e i := by
    have hrange : Finset.univ.image e = S := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact S.orderEmbOfFin_mem hcard i
      · intro hx
        have hmem : x ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]; exact hx
        exact hmem
    rw [← hrange, Finset.sum_image (fun _ _ _ _ h => e.injective h)]
  rw [hsum_e, ← sum_fin_val_eq_choose_two]
  refine Finset.sum_le_sum fun i _ => ?_
  have hmono : ∀ n : ℕ, ∀ hn : n < k, n ≤ e ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have hlt : e ⟨n, by omega⟩ < e ⟨n + 1, hn⟩ := e.strictMono (by change n < n + 1; omega)
      have hprev := ih (by omega)
      omega
  exact hmono i.val i.isLt

/-- Nondegenerate APs achieve unit-exact equality `|k^∧ A| = min(p, k c - k² + 1)` for all
`k ≤ c ≤ p`. -/
theorem card_restrictedKSumset_ap_zmod {p k c : ℕ} [Fact p.Prime] (hkc : k ≤ c)
    (hcp : c ≤ p) (a d : ZMod p) (hd : d ≠ 0) :
    let A : Finset (ZMod p) := (Finset.range c).image fun j => a + j • d
    A.card = c ∧ (restrictedKSumset k A).card = min p (k * c - k ^ 2 + 1) := by
  intro A
  have hinj : Set.InjOn (fun j : ℕ => a + j • d) (Finset.range c) := injOn_ap_zmod hcp a d hd
  have hAcard : A.card = c := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · refine ⟨hAcard, ?_⟩
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    simp only [restrictedKSumset, Finset.powersetCard_zero, Finset.image_singleton,
      Finset.sum_empty, Finset.card_singleton, zero_mul, zero_pow two_ne_zero, tsub_zero, zero_add]
    omega
  refine ⟨hAcard, le_antisymm ?_ ?_⟩
  · refine le_min ((Finset.card_le_univ _).trans_eq (ZMod.card p)) ?_
    let lo := k.choose 2
    let hi := k * (c - k) + k.choose 2
    have hsub : restrictedKSumset k A ⊆
        (Finset.Icc lo hi).image fun s : ℕ => k • a + s • d := by
      intro y hy
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hTA, hTcard⟩ := Finset.mem_powersetCard.mp hT
      obtain ⟨S, hSr, rfl⟩ := Finset.subset_image_iff.mp hTA
      have hScard : S.card = k := by
        rwa [Finset.card_image_of_injOn (hinj.mono hSr)] at hTcard
      rw [Finset.sum_image (fun u hu v hv h => hinj (hSr hu) (hSr hv) h), Finset.sum_add_distrib,
        Finset.sum_const, hScard, ← Finset.sum_smul]
      refine Finset.mem_image.mpr ⟨∑ j ∈ S, j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · exact choose_two_le_sum_finset_nat hScard
      · let S' : Finset ℕ := S.image fun j => c - 1 - j
        have hS'_inj : Set.InjOn (fun j => c - 1 - j) S := by
          intro j₁ hj₁ j₂ hj₂ heq
          have h1 := Finset.mem_range.mp (hSr hj₁)
          have h2 := Finset.mem_range.mp (hSr hj₂)
          dsimp only at heq
          omega
        have hS'_card : S'.card = k := by
          rw [Finset.card_image_of_injOn hS'_inj, hScard]
        have hlo' : k.choose 2 ≤ ∑ j ∈ S', j := choose_two_le_sum_finset_nat hS'_card
        have hsum_add : (∑ j ∈ S, j) + (∑ j ∈ S', j) = k * (c - 1) := by
          rw [Finset.sum_image (fun u hu v hv h => hS'_inj hu hv h), ← Finset.sum_add_distrib]
          have hconst : ∑ j ∈ S, (j + (c - 1 - j)) = ∑ _j ∈ S, (c - 1) :=
            Finset.sum_congr rfl fun j hj => by
              have hlt := Finset.mem_range.mp (hSr hj); omega
          rw [hconst, Finset.sum_const, hScard, smul_eq_mul]
        have h2 : 2 * k.choose 2 = k * (k - 1) := Nat.two_mul_choose_two k
        have hmul_sub : k * (c - k) + k * (k - 1) = k * (c - 1) := by
          rw [← Nat.mul_add]; congr 1; omega
        dsimp only [hi]
        omega
    have hcard_icc : (Finset.Icc lo hi).card = k * c - k ^ 2 + 1 := by
      rw [Nat.card_Icc]
      have hmul : k * (c - k) = k * c - k ^ 2 := by rw [Nat.mul_sub_left_distrib, sq]
      dsimp only [lo, hi]
      omega
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq hcard_icc)
  · have h := card_restrictedKSumset_ge_charP (K := ZMod p) (p := p) (k := k) (A := A)
      (by rw [hAcard]; exact hkc)
    rwa [hAcard] at h

/-- Nondegenerate nested APs achieve unit-exact equality `|A₁ ˆ+ A₂| = min(p, c₁ + c₂ - 2)` for all
`1 ≤ c₁ < c₂ ≤ p`. -/
theorem card_restrictedSumset_ap_zmod_of_lt {p c₁ c₂ : ℕ} [Fact p.Prime] (hc₁ : 1 ≤ c₁)
    (hlt : c₁ < c₂) (hc₂ : c₂ ≤ p) (a d : ZMod p) (hd : d ≠ 0) :
    let A₁ : Finset (ZMod p) := (Finset.range c₁).image fun j => a + j • d
    let A₂ : Finset (ZMod p) := (Finset.range c₂).image fun j => a + j • d
    A₁.card = c₁ ∧ A₂.card = c₂ ∧ (restrictedSumset A₁ A₂).card = min p (c₁ + c₂ - 2) := by
  intro A₁ A₂
  have hinj₂ : Set.InjOn (fun j : ℕ => a + j • d) (Finset.range c₂) := injOn_ap_zmod hc₂ a d hd
  have hinj₁ : Set.InjOn (fun j : ℕ => a + j • d) (Finset.range c₁) :=
    hinj₂.mono (Finset.range_mono hlt.le)
  have h1 : A₁.card = c₁ := by rw [Finset.card_image_of_injOn hinj₁, Finset.card_range]
  have h2 : A₂.card = c₂ := by rw [Finset.card_image_of_injOn hinj₂, Finset.card_range]
  refine ⟨h1, h2, le_antisymm ?_ ?_⟩
  · refine le_min ((Finset.card_le_univ _).trans_eq (ZMod.card p)) ?_
    have hsub : restrictedSumset A₁ A₂ ⊆
        (Finset.Icc 1 (c₁ + c₂ - 2)).image fun s : ℕ => (2 : ℕ) • a + s • d := by
      intro y hy
      obtain ⟨⟨x₁, x₂⟩, hp, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hprod, hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_product.mp hprod
      obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp hx₁
      obtain ⟨j₂, hj₂, rfl⟩ := Finset.mem_image.mp hx₂
      have hj₁' := Finset.mem_range.mp hj₁
      have hj₂' := Finset.mem_range.mp hj₂
      have hjne : j₁ ≠ j₂ := fun h => hne (by rw [h])
      refine Finset.mem_image.mpr ⟨j₁ + j₂, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat]
      ring
    have hcard_icc : (Finset.Icc 1 (c₁ + c₂ - 2)).card = c₁ + c₂ - 2 := by
      rw [Nat.card_Icc]; omega
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq hcard_icc)
  · have h := card_restrictedSumset_ge_of_card_ne_charP (K := ZMod p) (p := p) (A := A₁) (B := A₂)
      (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) (by omega)
    rwa [h1, h2] at h

private theorem subgroup_finset_zmod {n a b : ℕ} (hab : a * b = n) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    let B : Finset (ZMod n) := (Finset.range b).image fun t => ((t * a : ℕ) : ZMod n)
    B.card = b ∧ (0 : ZMod n) ∈ B := by
  intro B
  have hinj : Set.InjOn (fun t : ℕ => ((t * a : ℕ) : ZMod n)) (Finset.range b) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : t₁ < b := Finset.mem_range.mp ht₁
    have h2 : t₂ < b := Finset.mem_range.mp ht₂
    have hlt1 : t₁ * a < n := by rw [← hab, mul_comm a b]; exact Nat.mul_lt_mul_of_pos_right h1 ha
    have hlt2 : t₂ * a < n := by rw [← hab, mul_comm a b]; exact Nat.mul_lt_mul_of_pos_right h2 ha
    have hv := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
    exact Nat.eq_of_mul_eq_mul_right ha hv
  refine ⟨by rw [Finset.card_image_of_injOn hinj, Finset.card_range], ?_⟩
  exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩

private theorem subgroup_finset_add_mem {n a b : ℕ} (hab : a * b = n) (hb : 1 ≤ b)
    {x y : ZMod n}
    (hx : x ∈ (Finset.range b).image fun t => ((t * a : ℕ) : ZMod n))
    (hy : y ∈ (Finset.range b).image fun t => ((t * a : ℕ) : ZMod n)) :
    x + y ∈ (Finset.range b).image fun t => ((t * a : ℕ) : ZMod n) := by
  obtain ⟨t₁, _, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨t₂, _, rfl⟩ := Finset.mem_image.mp hy
  refine Finset.mem_image.mpr ⟨(t₁ + t₂) % b, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
  have hdiv : t₁ + t₂ = b * ((t₁ + t₂) / b) + (t₁ + t₂) % b := (Nat.div_add_mod (t₁ + t₂) b).symm
  have hmul : (t₁ + t₂) * a = n * ((t₁ + t₂) / b) + ((t₁ + t₂) % b) * a := by
    calc (t₁ + t₂) * a = (b * ((t₁ + t₂) / b) + (t₁ + t₂) % b) * a := by rw [← hdiv]
      _ = (a * b) * ((t₁ + t₂) / b) + ((t₁ + t₂) % b) * a := by ring
      _ = n * ((t₁ + t₂) / b) + ((t₁ + t₂) % b) * a := by rw [hab]
  rw [← Nat.cast_add, ← Nat.add_mul, hmul, Nat.cast_add, Nat.cast_mul n, ZMod.natCast_self,
    zero_mul, zero_add]

private theorem natCast_ne_zmod_of_lt {n u v : ℕ} (hu : u < n) (hv : v < n) (huv : u ≠ v) :
    (u : ZMod n) ≠ (v : ZMod n) := by
  intro heq
  have h := congrArg ZMod.val heq
  rw [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at h
  exact huv h

private theorem card_four_pair_zmod {n a : ℕ} (ha2 : 2 ≤ a) (ha : n = 2 * a) :
    ({0, 1, (a : ZMod n), ((a + 1 : ℕ) : ZMod n)} : Finset (ZMod n)).card = 4 := by
  have h01 : (0 : ZMod n) ≠ 1 := by
    simpa using natCast_ne_zmod_of_lt (n := n) (u := 0) (v := 1) (by omega) (by omega) (by omega)
  have h0a : (0 : ZMod n) ≠ (a : ZMod n) := by
    simpa using natCast_ne_zmod_of_lt (n := n) (u := 0) (v := a) (by omega) (by omega) (by omega)
  have h0a1 : (0 : ZMod n) ≠ ((a + 1 : ℕ) : ZMod n) := by
    simpa using natCast_ne_zmod_of_lt (n := n) (u := 0) (v := a + 1)
      (by omega) (by omega) (by omega)
  have h1a : (1 : ZMod n) ≠ (a : ZMod n) := by
    simpa using natCast_ne_zmod_of_lt (n := n) (u := 1) (v := a) (by omega) (by omega) (by omega)
  have h1a1 : (1 : ZMod n) ≠ ((a + 1 : ℕ) : ZMod n) := by
    simpa using natCast_ne_zmod_of_lt (n := n) (u := 1) (v := a + 1)
      (by omega) (by omega) (by omega)
  have haa1 : (a : ZMod n) ≠ ((a + 1 : ℕ) : ZMod n) :=
    natCast_ne_zmod_of_lt (by omega) (by omega) (by omega)
  rw [Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h01, h0a, h0a1⟩),
    Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h1a, h1a1⟩), Finset.card_pair haa1]

private theorem add_half_zmod_eq {n a : ℕ} (ha : n = 2 * a) :
    (a : ZMod n) + (a : ZMod n) = 0 ∧
    (a : ZMod n) + ((a + 1 : ℕ) : ZMod n) = 1 ∧
    (a : ZMod n) + 1 = ((a + 1 : ℕ) : ZMod n) := by
  have h2a : (a : ZMod n) + (a : ZMod n) = 0 := by
    rw [← Nat.cast_add, ← two_mul, ← ha, ZMod.natCast_self]
  refine ⟨h2a, ?_, by rw [Nat.cast_add, Nat.cast_one]⟩
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc, h2a, zero_add]

private theorem exists_odd_composite_factor_ge_five {n : ℕ} (hn2 : 2 ≤ n) (hnp : ¬ n.Prime)
    (hodd : ¬ 2 ∣ n) (hne9 : n ≠ 9) :
    ∃ a b : ℕ, a * b = n ∧ 3 ≤ a ∧ 5 ≤ b := by
  let q := n.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ n := Nat.minFac_dvd n
  have hq_ge3 : 3 ≤ q := by
    have hq2 := hq_prime.two_le
    by_cases hqeq : q = 2
    · exact absurd (hqeq ▸ hq_dvd) hodd
    · omega
  have hq_sq : q * q ≤ n := by
    rw [← sq]; exact Nat.minFac_sq_le_self (by omega) hnp
  let m := n / q
  have hqm : q * m = n := Nat.mul_div_cancel' hq_dvd
  have hm_ge_q : q ≤ m := by
    by_contra hlt
    have : q * m < q * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    omega
  have hm_odd : m % 2 = 1 := by
    by_contra hev
    have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    exact hodd (hqm ▸ dvd_mul_of_dvd_right h2m q)
  have hm_ge5 : 5 ≤ m := by
    by_contra hlt
    have hmeq3 : m = 3 := by omega
    have hqeq3 : q = 3 := by omega
    rw [hqeq3, hmeq3] at hqm
    omega
  exact ⟨q, m, hqm, hq_ge3, hm_ge5⟩

private theorem exists_odd_composite_subgroup_zmod {n : ℕ} (hn2 : 2 ≤ n) (hnp : ¬ n.Prime)
    (hodd : ¬ 2 ∣ n) (hne9 : n ≠ 9) :
    ∃ B : Finset (ZMod n), 5 ≤ B.card ∧ 3 * B.card ≤ n ∧ (0 : ZMod n) ∈ B ∧
      ∀ X : Finset (ZMod n), X ⊆ B → restrictedSumset X B ⊆ B := by
  obtain ⟨a, b, hab, ha3, hb5⟩ := exists_odd_composite_factor_ge_five hn2 hnp hodd hne9
  let B : Finset (ZMod n) := (Finset.range b).image fun t => ((t * a : ℕ) : ZMod n)
  have hBinfo : B.card = b ∧ (0 : ZMod n) ∈ B := subgroup_finset_zmod hab (by omega) (by omega)
  refine ⟨B, by omega, by rw [hBinfo.left, ← hab]; exact Nat.mul_le_mul_right b ha3,
    hBinfo.right, fun X hX y hy => ?_⟩
  obtain ⟨⟨x, z⟩, hp, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hp
  obtain ⟨hx, hz⟩ := Finset.mem_product.mp hprod
  exact subgroup_finset_add_mem hab (by omega) (hX hx) hz

/-- **Tier 1 exact modular dichotomy:** asymmetric Erdős–Heilbronn holds on `ZMod n` (`n ≥ 2`)
if and only if `n` is prime. -/
theorem asymErdosHeilbronn_zmod_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    (∀ A B : Finset (ZMod n), A.Nonempty → B.Nonempty → A.card ≠ B.card →
      min n (A.card + B.card - 2) ≤ (restrictedSumset A B).card) ↔ n.Prime := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro hall
    by_contra hnp
    by_cases heven : 2 ∣ n
    · obtain ⟨a, ha⟩ := heven
      have ha2 : 2 ≤ a := by
        by_contra hlt
        have ha1 : a = 1 := by omega
        have hn2 : n = 2 := by omega
        exact hnp (hn2 ▸ Nat.prime_two)
      let A : Finset (ZMod n) := {0, (a : ZMod n)}
      let B : Finset (ZMod n) := {0, 1, (a : ZMod n), ((a + 1 : ℕ) : ZMod n)}
      have h0a : (0 : ZMod n) ≠ (a : ZMod n) := by
        simpa using natCast_ne_zmod_of_lt (n := n) (u := 0) (v := a)
          (by omega) (by omega) (by omega)
      have hAcard : A.card = 2 := Finset.card_pair h0a
      have hBcard : B.card = 4 := card_four_pair_zmod ha2 ha
      have hsub : restrictedSumset A B ⊆ {1, (a : ZMod n), ((a + 1 : ℕ) : ZMod n)} := by
        intro y hy
        obtain ⟨⟨x, z⟩, hp, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hprod, hne⟩ := Finset.mem_filter.mp hp
        obtain ⟨hx, hz⟩ := Finset.mem_product.mp hprod
        obtain ⟨_, ha_a1, ha_1⟩ := add_half_zmod_eq ha
        simp only [A, B, Finset.mem_insert, Finset.mem_singleton] at hx hz
        rcases hx with rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl
        · exact absurd rfl hne
        · simp only [zero_add, Finset.mem_insert, Finset.mem_singleton, true_or]
        · simp only [zero_add, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · simp only [zero_add, Finset.mem_insert, Finset.mem_singleton, or_true]
        · simp only [add_zero, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
        · rw [ha_1]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
        · exact absurd rfl hne
        · rw [ha_a1]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or]
      have hcard_le : (restrictedSumset A B).card ≤ 3 := by finset_card
      have hbound := hall A B (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega))
        (by omega)
      rw [hAcard, hBcard] at hbound
      omega
    · by_cases h9 : n = 9
      · subst h9
        let A : Finset (ZMod 9) := {0, 3}
        let B : Finset (ZMod 9) := {0, 1, 3, 4, 7}
        have hbound := hall A B (by decide) (by decide) (by decide)
        have hcard : (restrictedSumset A B).card = 4 := by decide
        have hA : A.card = 2 := by decide
        have hB : B.card = 5 := by decide
        rw [hA, hB, hcard] at hbound
        omega
      · obtain ⟨B, hB5, h3B, h0B, hclosed⟩ := exists_odd_composite_subgroup_zmod hn hnp heven h9
        have hsub := hclosed _ (Finset.erase_subset 0 B)
        have hbound := hall (B.erase 0) B (by finset_card) (by finset_card) (by finset_card)
        finset_card
  · intro hp A B hA hB hne
    have : Fact n.Prime := ⟨hp⟩
    exact card_restrictedSumset_ge_of_card_ne_charP hA hB hne

private theorem not_sym_eh_of_composite_ne_four_nine {n : ℕ} (hn : 2 ≤ n)
    (hnp : ¬ n.Prime) (hne4 : n ≠ 4) (hne9 : n ≠ 9) :
    ∃ A : Finset (ZMod n), 2 ≤ A.card ∧
      (restrictedSumset A A).card < min n (2 * A.card - 3) := by
  by_cases heven : 2 ∣ n
  · obtain ⟨a, ha⟩ := heven
    have ha3 : 3 ≤ a := by
      by_contra hlt
      have : a = 1 ∨ a = 2 := by omega
      rcases this with rfl | rfl
      · exact hnp (by rw [ha]; exact Nat.prime_two)
      · exact hne4 (by omega)
    let A : Finset (ZMod n) := {0, 1, (a : ZMod n), ((a + 1 : ℕ) : ZMod n)}
    have hAcard : A.card = 4 := card_four_pair_zmod (by omega) ha
    have hsub : restrictedSumset A A ⊆
        {1, (a : ZMod n), ((a + 1 : ℕ) : ZMod n), ((a + 2 : ℕ) : ZMod n)} := by
      intro y hy
      obtain ⟨⟨x, z⟩, hp, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hprod, hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx, hz⟩ := Finset.mem_product.mp hprod
      obtain ⟨_, ha_a1, ha_1⟩ := add_half_zmod_eq ha
      have h1_a : (1 : ZMod n) + (a : ZMod n) = ((a + 1 : ℕ) : ZMod n) := by
        rw [add_comm, ha_1]
      have h1_a1 : (1 : ZMod n) + ((a + 1 : ℕ) : ZMod n) = ((a + 2 : ℕ) : ZMod n) := by
        push_cast; ring
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx hz
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      · simp only [zero_add, Finset.mem_insert, Finset.mem_singleton, true_or]
      · simp only [zero_add, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      · simp only [zero_add, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      · simp only [add_zero, Finset.mem_insert, Finset.mem_singleton, true_or]
      · exact absurd rfl hne
      · rw [h1_a]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      · rw [h1_a1]; simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
      · simp only [add_zero, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      · rw [ha_1]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      · exact absurd rfl hne
      · rw [ha_a1]; simp only [Finset.mem_insert, Finset.mem_singleton, true_or]
      · simp only [add_zero, Finset.mem_insert, Finset.mem_singleton, true_or, or_true]
      · rw [add_comm (((a + 1 : ℕ) : ZMod n)) 1, h1_a1]
        simp only [Finset.mem_insert, Finset.mem_singleton, or_true]
      · rw [add_comm (((a + 1 : ℕ) : ZMod n)) (a : ZMod n), ha_a1]
        simp only [Finset.mem_insert, Finset.mem_singleton, true_or]
      · exact absurd rfl hne
    have hcard_le : (restrictedSumset A A).card ≤ 4 := by finset_card
    refine ⟨A, by omega, ?_⟩
    rw [hAcard]
    omega
  · obtain ⟨A, hA5, h3A, _, hclosed⟩ := exists_odd_composite_subgroup_zmod hn hnp heven hne9
    have hle : (restrictedSumset A A).card ≤ A.card :=
      Finset.card_le_card (hclosed A (Finset.Subset.refl A))
    exact ⟨A, by omega, by omega⟩

private theorem dsh_zmod_four (k : ℕ) (A : Finset (ZMod 4)) (hk1 : 1 ≤ k) (hkA : k ≤ A.card) :
    min 4 (k * A.card - k ^ 2 + 1) ≤ (restrictedKSumset k A).card := by
  have hAle4 : A.card ≤ 4 := (Finset.card_le_univ A).trans_eq (ZMod.card 4)
  by_cases hk1eq : k = 1
  · subst hk1eq
    have heq : restrictedKSumset 1 A = A := by
      ext x
      simp only [restrictedKSumset, Finset.mem_image, Finset.mem_powersetCard]
      constructor
      · rintro ⟨T, ⟨hTA, hT1⟩, rfl⟩
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hT1
        simpa using hTA (Finset.mem_singleton_self a)
      · intro hx
        exact ⟨{x}, ⟨Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x⟩, by simp⟩
    rw [heq]
    have : 1 * A.card - 1 ^ 2 + 1 = A.card := by omega
    rw [this]
    exact min_le_right _ _
  · by_cases hkeqA : k = A.card
    · subst hkeqA
      have hmin : min 4 (A.card * A.card - A.card ^ 2 + 1) = 1 := by rw [sq]; omega
      rw [hmin]
      exact Finset.card_pos.mpr ⟨∑ x ∈ A, x, Finset.mem_image.mpr
        ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl A, rfl⟩, rfl⟩⟩
    · have hcases : (k = 2 ∧ A.card = 3) ∨ ((k = 2 ∨ k = 3) ∧ A.card = 4) := by omega
      rcases hcases with ⟨rfl, hA3⟩ | ⟨hk23, hA4⟩
      · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hA3
        have h1 : x + y ≠ x + z := fun h => hyz (add_left_cancel h)
        have h2 : x + y ≠ y + z := fun h => hxz (add_left_cancel (by rwa [add_comm x y] at h))
        have h3 : x + z ≠ y + z := fun h => hxy (add_right_cancel h)
        have hsub : ({x + y, x + z, y + z} : Finset (ZMod 4)) ⊆ restrictedKSumset 2 {x, y, z} := by
          rw [← restrictedSumset_self_eq_restrictedKSumset_two]
          intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨by simp, by simp⟩, hxy⟩, rfl⟩
          · exact Finset.mem_image.mpr ⟨(x, z), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨by simp, by simp⟩, hxz⟩, rfl⟩
          · exact Finset.mem_image.mpr ⟨(y, z), Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨by simp, by simp⟩, hyz⟩, rfl⟩
        have hcardA : ({x, y, z} : Finset (ZMod 4)).card = 3 := by finset_card
        have hle : 3 ≤ (restrictedKSumset 2 {x, y, z}).card := by finset_card
        rw [hcardA]
        omega
      · have hAuniv : A = Finset.univ := Finset.eq_univ_of_card A (by rw [hA4, ZMod.card])
        subst hAuniv
        have hcard4 : (restrictedKSumset k (Finset.univ : Finset (ZMod 4))).card = 4 := by
          rcases hk23 with rfl | rfl <;> decide
        rw [hcard4]
        exact min_le_left _ _

private theorem zmod9_coset_card (r : ℕ) (hr : r < 3) :
    (Finset.univ.filter fun x : ZMod 9 => x.val % 3 = r).card = 3 := by
  have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

private theorem eq_zmod9_coset_of_card_three {C : Finset (ZMod 9)} {r : ℕ} (hr : r < 3)
    (hC : ∀ x ∈ C, x.val % 3 = r) (hC3 : C.card = 3) :
    C = Finset.univ.filter fun x : ZMod 9 => x.val % 3 = r :=
  Finset.eq_of_subset_of_card_le
    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ x, hC x hx⟩)
    (by rw [zmod9_coset_card r hr, hC3])

private theorem notMem_restrictedKSumset_three_zmod9 :
    (6 : ZMod 9) ∉ restrictedKSumset 3 ({0, 1, 3, 4, 6, 7} : Finset (ZMod 9)) := by
  let A : Finset (ZMod 9) := {0, 1, 3, 4, 6, 7}
  intro hmem
  obtain ⟨T, hT, hsum⟩ := Finset.mem_image.mp hmem
  obtain ⟨hTA, hTcard⟩ := Finset.mem_powersetCard.mp hT
  let T₀ := T.filter fun x : ZMod 9 => x.val % 3 = 0
  let T₁ := T.filter fun x : ZMod 9 => x.val % 3 = 1
  have hdisj : Disjoint T₀ T₁ := Finset.disjoint_filter.mpr fun _ _ h0 h1 => by omega
  have hunion : T₀ ∪ T₁ = T := by
    ext x
    simp only [T₀, T₁, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have hxA := hTA hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨hx, by decide⟩
      · exact Or.inr ⟨hx, by decide⟩
      · exact Or.inl ⟨hx, by decide⟩
      · exact Or.inr ⟨hx, by decide⟩
      · exact Or.inl ⟨hx, by decide⟩
      · exact Or.inr ⟨hx, by decide⟩
  have hcards : T₀.card + T₁.card = 3 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hTcard]
  have hmod3 : (∑ x ∈ T, x.val) % 3 = T₁.card % 3 := by
    rw [← hunion, Finset.sum_union hdisj]
    have h0 : 3 ∣ ∑ x ∈ T₀, x.val :=
      Finset.dvd_sum fun x hx => Nat.dvd_of_mod_eq_zero (Finset.mem_filter.mp hx).right
    have h1 : (∑ x ∈ T₁, x.val) % 3 = T₁.card % 3 := by
      have hstep : ∀ s : Finset (ZMod 9), (∀ x ∈ s, x.val % 3 = 1) →
          (∑ x ∈ s, x.val) % 3 = s.card % 3 := by
        intro s
        induction s using Finset.cons_induction with
        | empty => intro _; simp
        | @cons a s ha ih =>
          intro hs
          rw [Finset.sum_cons, Finset.card_cons]
          have ha1 := hs a (Finset.mem_cons_self a s)
          have hs1 := ih fun x hx => hs x (Finset.mem_cons_of_mem hx)
          omega
      exact hstep T₁ fun x hx => (Finset.mem_filter.mp hx).right
    obtain ⟨q, hq⟩ := h0
    omega
  have hsum_mod : (∑ x ∈ T, x.val) % 3 = 0 := by
    have hcast : ((∑ x ∈ T, x.val : ℕ) : ZMod 9) = (6 : ZMod 9) := by
      rw [Nat.cast_sum]
      simpa only [ZMod.natCast_zmod_val] using hsum
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast] at hv
    change (∑ x ∈ T, x.val) % 9 = 6 at hv
    omega
  have hT₁_cases : T₁.card = 0 ∨ T₁.card = 3 := by omega
  have hT_coset : (T = Finset.univ.filter fun x : ZMod 9 => x.val % 3 = 0) ∨
      (T = Finset.univ.filter fun x : ZMod 9 => x.val % 3 = 1) := by
    rcases hT₁_cases with h0 | h3
    · left
      rw [← hunion, Finset.card_eq_zero.mp h0, Finset.union_empty]
      exact eq_zmod9_coset_of_card_three (by omega)
        (fun x hx => (Finset.mem_filter.mp hx).right) (by omega)
    · right
      rw [← hunion, Finset.card_eq_zero.mp (by omega : T₀.card = 0), Finset.empty_union]
      exact eq_zmod9_coset_of_card_three (by omega)
        (fun x hx => (Finset.mem_filter.mp hx).right) h3
  rcases hT_coset with rfl | rfl <;> exact absurd hsum (by decide)

/-- **Tier 2 exact modular dichotomy:** all-`k` Dias da Silva–Hamidoune holds on `ZMod n` (`n ≥ 2`)
if and only if `n.Prime ∨ n = 4`. -/
theorem diasDaSilvaHamidoune_zmod_iff {n : ℕ} (hn : 2 ≤ n) :
    (∀ (k : ℕ) (A : Finset (ZMod n)), 1 ≤ k → k ≤ A.card →
      min n (k * A.card - k ^ 2 + 1) ≤ (restrictedKSumset k A).card) ↔ n.Prime ∨ n = 4 := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    obtain ⟨hnp, hne4⟩ := hnot
    by_cases h9 : n = 9
    · subst h9
      let A : Finset (ZMod 9) := {0, 1, 3, 4, 6, 7}
      have hAcard : A.card = 6 := by decide
      have hnot6 : (6 : ZMod 9) ∉ restrictedKSumset 3 A := notMem_restrictedKSumset_three_zmod9
      have hcard9 : Fintype.card (ZMod 9) = 9 := ZMod.card 9
      have hcard_le : (restrictedKSumset 3 A).card ≤ 8 := by finset_card [hcard9]
      have hbound := hall 3 A (by omega) (by rw [hAcard]; omega)
      rw [hAcard] at hbound
      omega
    · obtain ⟨A, hA2, hlt⟩ := not_sym_eh_of_composite_ne_four_nine hn hnp hne4 h9
      have hbound := hall 2 A (by omega) hA2
      rw [← restrictedSumset_self_eq_restrictedKSumset_two] at hbound
      have hcalc : 2 * A.card - 2 ^ 2 + 1 = 2 * A.card - 3 := by omega
      rw [hcalc] at hbound
      omega
  · rintro (hp | rfl) k A hk1 hkA
    · have : Fact n.Prime := ⟨hp⟩
      exact card_restrictedKSumset_ge_charP hkA
    · exact dsh_zmod_four k A hk1 hkA

private theorem zmod9_coset_self_card {C : Finset (ZMod 9)} {r : ℕ} (hr : r < 3)
    (hC : ∀ x ∈ C, x.val % 3 = r) :
    (∀ y ∈ restrictedSumset C C, y.val % 3 = (2 * r) % 3) ∧
    (C.card = 2 → 1 ≤ (restrictedSumset C C).card) ∧
    (C.card = 3 → 3 ≤ (restrictedSumset C C).card) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨⟨x, z⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hz⟩ := Finset.mem_product.mp hprod
    have hxv := hC x hx
    have hzv := hC z hz
    dsimp only
    rw [ZMod.val_add]
    omega
  · intro hC2
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hC2
    refine Finset.card_pos.mpr ⟨x + y, Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨by simp, by simp⟩, hxy⟩, rfl⟩⟩
  · intro hC3
    rw [eq_zmod9_coset_of_card_three hr hC hC3]
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide

private theorem zmod9_coset_cross_card {C D : Finset (ZMod 9)} {r₁ r₂ : ℕ}
    (hr₁ : r₁ < 3) (_hr₂ : r₂ < 3) (hne : r₁ ≠ r₂)
    (hC : ∀ x ∈ C, x.val % 3 = r₁) (hD : ∀ x ∈ D, x.val % 3 = r₂)
    (hCne : C.Nonempty) (hDne : D.Nonempty) :
    (∀ y ∈ restrictedSumset C D, y.val % 3 = (r₁ + r₂) % 3) ∧
    min 3 (C.card + D.card - 1) ≤ (restrictedSumset C D).card := by
  have hmem_add : ∀ x ∈ C, ∀ z ∈ D, x + z ∈ restrictedSumset C D := by
    intro x hx z hz
    have hxz : x ≠ z := fun h => hne ((hC x hx).symm.trans (h ▸ hD z hz))
    exact Finset.mem_image.mpr ⟨(x, z), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx, hz⟩, hxz⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨⟨x, z⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨hx, hz⟩ := Finset.mem_product.mp hprod
    have hxv := hC x hx
    have hzv := hD z hz
    dsimp only
    rw [ZMod.val_add]
    omega
  · by_cases hboth : 2 ≤ C.card ∧ 2 ≤ D.card
    · let O : Finset (ZMod 9) := Finset.univ.filter fun y : ZMod 9 => y.val % 3 = (r₁ + r₂) % 3
      let U₁ : Finset (ZMod 9) := Finset.univ.filter fun x : ZMod 9 => x.val % 3 = r₁
      have hO_sub : O ⊆ restrictedSumset C D := by
        intro y hy
        have hym : y.val % 3 = (r₁ + r₂) % 3 := (Finset.mem_filter.mp hy).right
        let D' : Finset (ZMod 9) := D.image fun z => y - z
        have hD'_card : D'.card = D.card :=
          Finset.card_image_of_injective _ (fun a b h => sub_right_inj.mp h)
        have hD'_sub : D' ⊆ U₁ := by
          intro w hw
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hzm := hD z hz
          have hadd : ((y - z) + z).val = y.val := by rw [sub_add_cancel]
          rw [ZMod.val_add] at hadd
          omega
        have hC_sub : C ⊆ U₁ := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC x hx⟩
        have hU₁_card : U₁.card = 3 := zmod9_coset_card r₁ hr₁
        have hnot_disj : ¬ Disjoint C D' := by finset_card
        obtain ⟨x, hxC, hxD'⟩ := Finset.not_disjoint_iff.mp hnot_disj
        obtain ⟨z, hzD, hxz⟩ := Finset.mem_image.mp hxD'
        have hy_eq : x + z = y := by rw [← hxz, sub_add_cancel]
        rw [← hy_eq]
        exact hmem_add x hxC z hzD
      have hO_card : O.card = 3 := zmod9_coset_card ((r₁ + r₂) % 3) (Nat.mod_lt _ (by omega))
      exact (min_le_left _ _).trans (hO_card.symm.le.trans (Finset.card_le_card hO_sub))
    · have hshift : ∀ X Y : Finset (ZMod 9),
          (∀ x ∈ X, ∀ y ∈ Y, x + y ∈ restrictedSumset C D) → Y.Nonempty →
          X.card ≤ (restrictedSumset C D).card := by
        rintro X Y hXY ⟨y₀, hy₀⟩
        exact (Finset.card_image_of_injective _ (add_left_injective y₀)).symm.le.trans
          (Finset.card_le_card fun z hz => by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
            exact hXY x hx y₀ hy₀)
      have hC_le : C.card ≤ (restrictedSumset C D).card := hshift C D hmem_add hDne
      have hD_le : D.card ≤ (restrictedSumset C D).card :=
        hshift D C (fun z hz x hx => by rw [add_comm]; exact hmem_add x hx z hz) hCne
      have h1 : 1 ≤ C.card := Finset.Nonempty.card_pos hCne
      have h2 : 1 ≤ D.card := Finset.Nonempty.card_pos hDne
      omega

private theorem card_eq_sum_zmod9_cosets (S : Finset (ZMod 9)) :
    S.card = (S.filter fun x => x.val % 3 = 0).card +
      (S.filter fun x => x.val % 3 = 1).card +
      (S.filter fun x => x.val % 3 = 2).card := by
  let P : ℕ → Finset (ZMod 9) := fun r => S.filter fun x => x.val % 3 = r
  have h01 : Disjoint (P 0) (P 1) := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have h012 : Disjoint (P 0 ∪ P 1) (P 2) := Finset.disjoint_left.mpr fun x hx01 hx2 => by
    have h2 := (Finset.mem_filter.mp hx2).right
    rcases Finset.mem_union.mp hx01 with h0 | h1
    · have := (Finset.mem_filter.mp h0).right; omega
    · have := (Finset.mem_filter.mp h1).right; omega
  have hunion : (P 0 ∪ P 1) ∪ P 2 = S := by
    ext x
    simp only [P, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have hlt : x.val % 3 < 3 := Nat.mod_lt _ (by omega)
      have : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
      rcases this with h | h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
  conv_lhs => rw [← hunion]
  rw [Finset.card_union_of_disjoint h012, Finset.card_union_of_disjoint h01]

private theorem erdosHeilbronn_self_zmod_nine (A : Finset (ZMod 9)) (hA : 2 ≤ A.card) :
    min 9 (2 * A.card - 3) ≤ (restrictedSumset A A).card := by
  let C : Fin 3 → Finset (ZMod 9) := fun r => A.filter fun x => x.val % 3 = r.val
  let O : Fin 3 → Finset (ZMod 9) := fun t =>
    (restrictedSumset A A).filter fun y => y.val % 3 = t.val
  have hA_card : A.card = (C 0).card + (C 1).card + (C 2).card := card_eq_sum_zmod9_cosets A
  have hO_card : (restrictedSumset A A).card = (O 0).card + (O 1).card + (O 2).card :=
    card_eq_sum_zmod9_cosets (restrictedSumset A A)
  have hCle3 : ∀ r : Fin 3, (C r).card ≤ 3 := fun r => by
    have hsub : C r ⊆ Finset.univ.filter fun x : ZMod 9 => x.val % 3 = r.val :=
      fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).right⟩
    exact (Finset.card_le_card hsub).trans_eq (zmod9_coset_card r.val r.isLt)
  have hself : ∀ (r t : Fin 3), (2 * r.val) % 3 = t.val →
      ((C r).card = 2 → 1 ≤ (O t).card) ∧ ((C r).card = 3 → 3 ≤ (O t).card) := by
    intro r t hrt
    have h := zmod9_coset_self_card (C := C r) r.isLt fun x hx => (Finset.mem_filter.mp hx).right
    have hsub : restrictedSumset (C r) (C r) ⊆ O t := fun y hy =>
      Finset.mem_filter.mpr ⟨restrictedSumset_mono (Finset.filter_subset _ A)
        (Finset.filter_subset _ A) hy, (h.left y hy).trans hrt⟩
    exact ⟨fun hc => (h.right.left hc).trans (Finset.card_le_card hsub),
      fun hc => (h.right.right hc).trans (Finset.card_le_card hsub)⟩
  have hcross : ∀ (r₁ r₂ t : Fin 3), r₁.val ≠ r₂.val → (r₁.val + r₂.val) % 3 = t.val →
      1 ≤ (C r₁).card → 1 ≤ (C r₂).card →
      min 3 ((C r₁).card + (C r₂).card - 1) ≤ (O t).card := by
    intro r₁ r₂ t hne hrt h1 h2
    have h := zmod9_coset_cross_card (C := C r₁) (D := C r₂) r₁.isLt r₂.isLt hne
      (fun x hx => (Finset.mem_filter.mp hx).right) (fun x hx => (Finset.mem_filter.mp hx).right)
      (Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h1))
      (Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one h2))
    have hsub : restrictedSumset (C r₁) (C r₂) ⊆ O t := fun y hy =>
      Finset.mem_filter.mpr ⟨restrictedSumset_mono (Finset.filter_subset _ A)
        (Finset.filter_subset _ A) hy, (h.left y hy).trans hrt⟩
    exact h.right.trans (Finset.card_le_card hsub)
  let selfLb (c : ℕ) : ℕ := if c = 3 then 3 else if c = 2 then 1 else 0
  let crossLb (a b : ℕ) : ℕ := if 1 ≤ a ∧ 1 ≤ b then min 3 (a + b - 1) else 0
  have hlb : ∀ (r r₁ r₂ t : Fin 3), (2 * r.val) % 3 = t.val →
      r₁.val ≠ r₂.val → (r₁.val + r₂.val) % 3 = t.val →
      max (selfLb (C r).card) (crossLb (C r₁).card (C r₂).card) ≤ (O t).card := by
    intro r r₁ r₂ t hs hne hc
    refine max_le ?_ ?_
    · dsimp only [selfLb]
      split_ifs with h3 h2
      · exact (hself r t hs).right h3
      · exact (hself r t hs).left h2
      · exact Nat.zero_le _
    · dsimp only [crossLb]
      split_ifs with h12
      · exact hcross r₁ r₂ t hne hc h12.left h12.right
      · exact Nat.zero_le _
  have hO0 := hlb 0 1 2 0 (by decide) (by decide) (by decide)
  have hO1 := hlb 2 0 1 1 (by decide) (by decide) (by decide)
  have hO2 := hlb 1 0 2 2 (by decide) (by decide) (by decide)
  have harith : ∀ c₀ c₁ c₂ : Fin 4, 2 ≤ c₀.val + c₁.val + c₂.val →
      min 9 (2 * (c₀.val + c₁.val + c₂.val) - 3) ≤
        max (selfLb c₀.val) (crossLb c₁.val c₂.val) +
        max (selfLb c₂.val) (crossLb c₀.val c₁.val) +
        max (selfLb c₁.val) (crossLb c₀.val c₂.val) := by
    decide
  have hstep := harith ⟨(C 0).card, Nat.lt_succ_of_le (hCle3 0)⟩
    ⟨(C 1).card, Nat.lt_succ_of_le (hCle3 1)⟩ ⟨(C 2).card, Nat.lt_succ_of_le (hCle3 2)⟩
    (by rw [← hA_card]; exact hA)
  rw [hA_card, hO_card]
  exact hstep.trans (Nat.add_le_add (Nat.add_le_add hO0 hO1) hO2)

/-- **Tier 3 exact modular dichotomy:** symmetric `k = 2` Erdős–Heilbronn holds on `ZMod n`
(`n ≥ 2`) if and only if `n.Prime ∨ n = 4 ∨ n = 9`. -/
theorem erdosHeilbronn_self_zmod_iff {n : ℕ} (hn : 2 ≤ n) :
    (∀ A : Finset (ZMod n), 2 ≤ A.card →
      min n (2 * A.card - 3) ≤ (restrictedSumset A A).card) ↔ n.Prime ∨ n = 4 ∨ n = 9 := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro hall
    by_contra hnot
    push Not at hnot
    obtain ⟨hnp, hne4, hne9⟩ := hnot
    obtain ⟨A, hA2, hlt⟩ := not_sym_eh_of_composite_ne_four_nine hn hnp hne4 hne9
    exact not_le_of_gt hlt (hall A hA2)
  · rintro (hp | rfl | rfl) A hA
    · have : Fact n.Prime := ⟨hp⟩
      exact card_restrictedSumset_self_ge_charP hA
    · rw [restrictedSumset_self_eq_restrictedKSumset_two]
      have h := dsh_zmod_four 2 A (by omega) hA
      have hcalc : 2 * A.card - 2 ^ 2 + 1 = 2 * A.card - 3 := by omega
      rwa [hcalc] at h
    · exact erdosHeilbronn_self_zmod_nine A hA

end Cslib.Combinatorics.Additive
