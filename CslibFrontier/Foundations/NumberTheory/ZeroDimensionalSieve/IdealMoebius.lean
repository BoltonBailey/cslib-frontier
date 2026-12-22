/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.UniqueFactorizationDomain.Moebius

import CslibFrontier.Foundations.NumberTheory.DedekindZeta.PrimeIdealFactorization
import Mathlib.Data.Nat.Prime.Int

/-!
# Ideal Möbius Function and Divisor Sums on Dedekind Domains

Builds the Dedekind-domain ideal divisor-sum API on top of Mathlib's
`UniqueFactorizationMonoid.moebius` and
`Cslib.ForMathlib.NumberTheory.DedekindZeta.idealPrimeFactors`, proving Zaman (2015) Section 2.1
equations `(2.1)` and `(2.2)` ([Zaman2015], p. 7).

## Main definitions

* `Cslib.NumberTheory.ZeroDimensionalSieve.idealDivisors`: the finite set of ideal divisors of a
  nonzero ideal `I : Ideal R` (`∅` at `⊥`).

## Main results

* `Cslib.NumberTheory.ZeroDimensionalSieve.moebius_mul_of_isCoprime`: multiplicativity of
  `UniqueFactorizationMonoid.moebius` on coprime ideals (`I ⊔ J = ⊤`).
* `Cslib.NumberTheory.ZeroDimensionalSieve.moebius_prod_prime`: `(2.1)` — for any finite set `S`
  of height-one prime ideals, `moebius (∏ p ∈ S, p.asIdeal) = (-1 : ℤ) ^ S.card`.
* `Cslib.NumberTheory.ZeroDimensionalSieve.moebius_eq_zero_of_prime_sq_dvd`: `(2.1)` — `moebius I`
  vanishes whenever the square of a height-one prime ideal divides `I`.
* `Cslib.NumberTheory.ZeroDimensionalSieve.sum_idealDivisors_moebius`: `(2.2)` — for any nonzero
  ideal `n : Ideal R`, `∑ d ∈ idealDivisors n, moebius d = if n = ⊤ then 1 else 0`.
* `Cslib.NumberTheory.ZeroDimensionalSieve.map_prod_prime_of_isCoprime`: factorization of a
  coprime-multiplicative function over products of distinct height-one prime ideals.
* `Cslib.NumberTheory.ZeroDimensionalSieve.prod_one_sub_eq_sum_idealDivisors_moebius_mul`: expansion
  of `∏ p ∈ S, (1 - f p.asIdeal)` over `idealDivisors (∏ p ∈ S, p.asIdeal)` for any coprime-
  multiplicative `f : Ideal R → M` with `f ⊤ = 1`.

## References

* [A. Zaman, *On the least prime ideal and Siegel zeros*, arXiv:1506.01635v1][Zaman2015]
-/

public section

namespace Cslib.NumberTheory.ZeroDimensionalSieve

open Cslib.ForMathlib.NumberTheory.DedekindZeta Ideal IsDedekindDomain
  UniqueFactorizationMonoid

section

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- Two ideals of a Dedekind domain are relatively prime in the monoid sense (`IsRelPrime`) if
and only if they are coprime (`IsCoprime`, equivalently `I ⊔ J = ⊤`). -/
theorem isRelPrime_iff_isCoprime {I J : Ideal R} :
    IsRelPrime I J ↔ IsCoprime I J := by
  rw [Ideal.isCoprime_iff_sup_eq]
  refine ⟨fun h ↦ ?_, fun h d hdI hdJ ↦ ?_⟩
  · exact Ideal.isUnit_iff.mp <| h (Ideal.dvd_iff_le.mpr le_sup_left)
      (Ideal.dvd_iff_le.mpr le_sup_right)
  · rw [Ideal.isUnit_iff, ← top_le_iff, ← h]
    exact sup_le (Ideal.dvd_iff_le.mp hdI) (Ideal.dvd_iff_le.mp hdJ)

/-- Multiplicativity of `UniqueFactorizationMonoid.moebius` on coprime ideals. -/
theorem moebius_mul_of_isCoprime {I J : Ideal R} (h : IsCoprime I J) :
    moebius (I * J) = moebius I * moebius J :=
  (isRelPrime_iff_isCoprime.mpr h).moebius_mul

/-- Absolute value of `moebius I` is at most `1`. -/
theorem abs_moebius_le_one (I : Ideal R) : |moebius I| ≤ 1 := by
  by_cases hI : Squarefree I
  · simp [hI.moebius_eq]
  · simp [moebius_of_not_squarefree hI]

/-- A product of height-one prime ideals over a finite set `S` is nonzero. -/
theorem prod_prime_ne_bot (S : Finset (HeightOneSpectrum R)) :
    (∏ p ∈ S, p.asIdeal) ≠ ⊥ := by
  have hcoe : (∏ p ∈ S, p.asIdeal) = (idealOfPrimeFactors S.val : Ideal R) := by
    rw [idealOfPrimeFactors_coe, Finset.prod_eq_multiset_prod]
  rw [hcoe]
  exact (idealOfPrimeFactors S.val).property

private lemma idealPrimeFactors_prod (S : Finset (HeightOneSpectrum R)) :
    idealPrimeFactors ⟨∏ p ∈ S, p.asIdeal, prod_prime_ne_bot S⟩ = S.val := by
  have hsub : (⟨∏ p ∈ S, p.asIdeal, prod_prime_ne_bot S⟩ : {I : Ideal R // I ≠ ⊥}) =
      idealOfPrimeFactors S.val :=
    Subtype.ext <| (Finset.prod_eq_multiset_prod (f := HeightOneSpectrum.asIdeal) S).trans
      (idealOfPrimeFactors_coe S.val).symm
  exact (congrArg idealPrimeFactors hsub).trans (idealPrimeFactors_idealOfPrimeFactors S.val)

/-- A product of distinct height-one prime ideals over a finite set `S` is squarefree. -/
theorem squarefree_prod_prime (S : Finset (HeightOneSpectrum R)) :
    Squarefree (∏ p ∈ S, p.asIdeal) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
      rw [Finset.prod_insert hps, squarefree_mul_iff]
      refine ⟨isRelPrime_iff_isCoprime.mpr ?_, ?_, ih⟩
      · exact IsCoprime.prod_right fun q hqs ↦
          HeightOneSpectrum.isCoprime_of_ne p q (fun h ↦ hps (h ▸ hqs))
      · exact (UniqueFactorizationMonoid.irreducible_iff_prime.mpr p.prime).squarefree

/-- A height-one prime ideal `p` divides `∏ q ∈ S, q.asIdeal` if and only if `p ∈ S`. -/
theorem prime_dvd_prod_iff {p : HeightOneSpectrum R} {S : Finset (HeightOneSpectrum R)} :
    p.asIdeal ∣ ∏ q ∈ S, q.asIdeal ↔ p ∈ S := by
  constructor
  · intro hp
    obtain ⟨q, hq, hqdvd⟩ := (p.isPrime.prod_le).mp (Ideal.le_of_dvd hp)
    have heq : p = q := by
      apply HeightOneSpectrum.ext
      exact (q.isMaximal.eq_of_le p.isPrime.ne_top hqdvd).symm
    exact heq ▸ hq
  · intro hp
    exact Finset.dvd_prod_of_mem _ hp

/-- An ideal `n` is coprime to `∏ p ∈ S, p.asIdeal` if and only if no `p ∈ S` divides `n`. -/
theorem isCoprime_prod_prime_iff {n : Ideal R} {S : Finset (HeightOneSpectrum R)} :
    IsCoprime n (∏ p ∈ S, p.asIdeal) ↔ ∀ p ∈ S, ¬ p.asIdeal ∣ n := by
  rw [IsCoprime.prod_right_iff]
  refine forall₂_congr fun p _ ↦ ?_
  rw [Ideal.isCoprime_iff_sup_eq]
  constructor
  · intro hsup hdvd
    exact p.isPrime.ne_top (top_le_iff.mp (hsup ▸ sup_le (Ideal.le_of_dvd hdvd) le_rfl))
  · intro hndvd
    by_contra htop
    exact hndvd (Ideal.dvd_iff_le.mpr
      ((p.isMaximal.eq_of_le htop le_sup_right).symm ▸ le_sup_left))

private lemma card_idealPrimeFactors {I : Ideal R} (hI : I ≠ ⊥) :
    (idealPrimeFactors ⟨I, hI⟩).card = (factors I).card := by
  have hprod : ((idealPrimeFactors ⟨I, hI⟩).map HeightOneSpectrum.asIdeal).prod = I := by
    rw [← idealOfPrimeFactors_coe]
    exact congrArg Subtype.val (idealOfPrimeFactors_idealPrimeFactors ⟨I, hI⟩)
  have hprime : ∀ P ∈ (idealPrimeFactors ⟨I, hI⟩).map HeightOneSpectrum.asIdeal, Prime P := by
    intro P hP
    obtain ⟨Q, -, rfl⟩ := Multiset.mem_map.mp hP
    exact Q.prime
  have hnorm : normalizedFactors I =
      (idealPrimeFactors ⟨I, hI⟩).map HeightOneSpectrum.asIdeal := by
    conv_lhs => rw [← hprod]
    exact normalizedFactors_prod_of_prime hprime
  rw [factors_eq_normalizedFactors, hnorm, Multiset.card_map]

/-- `(2.1)` ([Zaman2015], p. 7): on a product of distinct height-one prime ideals `S`,
`moebius (∏ p ∈ S, p.asIdeal) = (-1 : ℤ) ^ S.card`. -/
theorem moebius_prod_prime (S : Finset (HeightOneSpectrum R)) :
    moebius (∏ p ∈ S, p.asIdeal) = (-1 : ℤ) ^ S.card := by
  rw [(squarefree_prod_prime S).moebius_eq, ← card_idealPrimeFactors (prod_prime_ne_bot S),
    idealPrimeFactors_prod, Finset.card_def]

/-- `(2.1)` ([Zaman2015], p. 7): `moebius I` vanishes whenever `p.asIdeal ^ 2 ∣ I` for some
height-one prime ideal `p`. -/
theorem moebius_eq_zero_of_prime_sq_dvd {I : Ideal R} {p : HeightOneSpectrum R}
    (hp : p.asIdeal ^ 2 ∣ I) : moebius I = 0 := by
  refine moebius_of_not_squarefree fun hsq ↦ ?_
  have hunit : IsUnit p.asIdeal := hsq p.asIdeal (by simpa [sq] using hp)
  exact p.isPrime.ne_top (Ideal.isUnit_iff.mp hunit)

private lemma idealPrimeFactors_mul {I J : Ideal R} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (hIJ : I * J ≠ ⊥) :
    idealPrimeFactors ⟨I * J, hIJ⟩ =
      idealPrimeFactors ⟨I, hI⟩ + idealPrimeFactors ⟨J, hJ⟩ := by
  apply (nonzeroIdealEquivPrimeFactors R).symm.injective
  rw [nonzeroIdealEquivPrimeFactors_symm_apply, idealOfPrimeFactors_idealPrimeFactors]
  apply Subtype.ext
  rw [nonzeroIdealEquivPrimeFactors_symm_apply, idealOfPrimeFactors_coe, Multiset.map_add,
    Multiset.prod_add, ← idealOfPrimeFactors_coe, ← idealOfPrimeFactors_coe,
    idealOfPrimeFactors_idealPrimeFactors, idealOfPrimeFactors_idealPrimeFactors]

private lemma squarefree_iff_nodup_idealPrimeFactors {I : Ideal R} (hI : I ≠ ⊥) :
    Squarefree I ↔ (idealPrimeFactors ⟨I, hI⟩).Nodup := by
  classical
  constructor
  · intro hsq
    rw [Multiset.nodup_iff_count_le_one]
    intro p
    by_contra! hgt
    have hle : p.asIdeal ^ 2 ∣ I := by
      have hm : (p ::ₘ p ::ₘ 0) ≤ idealPrimeFactors ⟨I, hI⟩ := by
        rw [Multiset.le_iff_count]
        intro q
        by_cases hqp : q = p
        · subst hqp
          simpa [Nat.succ_le_iff] using hgt
        · rw [Multiset.count_cons_of_ne hqp, Multiset.count_cons_of_ne hqp, Multiset.count_zero]
          exact Nat.zero_le _
      have hdvd := Multiset.prod_dvd_prod_of_le
        (Multiset.map_le_map (f := HeightOneSpectrum.asIdeal) hm)
      have hprod : ((idealPrimeFactors ⟨I, hI⟩).map HeightOneSpectrum.asIdeal).prod = I := by
        rw [← idealOfPrimeFactors_coe]
        exact congrArg Subtype.val (idealOfPrimeFactors_idealPrimeFactors ⟨I, hI⟩)
      rw [hprod] at hdvd
      simpa [sq] using hdvd
    exact p.isPrime.ne_top (Ideal.isUnit_iff.mp (hsq p.asIdeal (by simpa [sq] using hle)))
  · intro hnodup
    have htop : I = ∏ p ∈ (idealPrimeFactors ⟨I, hI⟩).toFinset, p.asIdeal := by
      have heq := congrArg Subtype.val (idealOfPrimeFactors_idealPrimeFactors ⟨I, hI⟩)
      rw [idealOfPrimeFactors_coe] at heq
      dsimp only at heq
      nth_rw 1 [← heq]
      rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
        Multiset.dedup_eq_self.mpr hnodup]
    rw [htop]
    exact squarefree_prod_prime _

/-- Every nonzero squarefree ideal is a finite product of distinct height-one prime ideals. -/
theorem exists_finset_prime_eq_of_squarefree {I : Ideal R} (hsq : Squarefree I) :
    ∃ S : Finset (HeightOneSpectrum R), I = ∏ p ∈ S, p.asIdeal := by
  classical
  have hI : I ≠ ⊥ := hsq.ne_zero
  refine ⟨(idealPrimeFactors ⟨I, hI⟩).toFinset, ?_⟩
  have hnodup := (squarefree_iff_nodup_idealPrimeFactors hI).mp hsq
  have heq := congrArg Subtype.val (idealOfPrimeFactors_idealPrimeFactors ⟨I, hI⟩)
  rw [idealOfPrimeFactors_coe] at heq
  dsimp only at heq
  nth_rw 1 [← heq]
  rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]

open Classical in
/-- The finite set of divisors of a nonzero ideal `I : Ideal R` (`∅` when `I = ⊥`). -/
noncomputable def idealDivisors (I : Ideal R) : Finset (Ideal R) :=
  if hI : I = ⊥ then ∅ else
    (idealPrimeFactors ⟨I, hI⟩).powerset.toFinset.image
      (fun m ↦ (idealOfPrimeFactors m : Ideal R))

/-- `idealDivisors ⊥ = ∅`. -/
@[simp]
theorem idealDivisors_bot : idealDivisors (⊥ : Ideal R) = ∅ := by
  simp [idealDivisors]

private lemma dvd_iff_idealPrimeFactors_le {d I : Ideal R} (hd : d ≠ ⊥) (hI : I ≠ ⊥) :
    d ∣ I ↔ idealPrimeFactors ⟨d, hd⟩ ≤ idealPrimeFactors ⟨I, hI⟩ := by
  constructor
  · rintro ⟨k, hk⟩
    have hk_ne : k ≠ ⊥ := fun h ↦ hI (by simpa [h] using hk)
    have hIJ : d * k ≠ ⊥ := hk ▸ hI
    have hsub : (⟨d * k, hIJ⟩ : {J : Ideal R // J ≠ ⊥}) = ⟨I, hI⟩ := Subtype.ext hk.symm
    rw [← hsub, idealPrimeFactors_mul hd hk_ne hIJ]
    exact Multiset.le_add_right _ _
  · intro hle
    have hdvd := Multiset.prod_dvd_prod_of_le
      (Multiset.map_le_map (f := HeightOneSpectrum.asIdeal) hle)
    have hd_prod : ((idealPrimeFactors ⟨d, hd⟩).map HeightOneSpectrum.asIdeal).prod = d := by
      rw [← idealOfPrimeFactors_coe]
      exact congrArg Subtype.val (idealOfPrimeFactors_idealPrimeFactors ⟨d, hd⟩)
    have hI_prod : ((idealPrimeFactors ⟨I, hI⟩).map HeightOneSpectrum.asIdeal).prod = I := by
      rw [← idealOfPrimeFactors_coe]
      exact congrArg Subtype.val (idealOfPrimeFactors_idealPrimeFactors ⟨I, hI⟩)
    rwa [hd_prod, hI_prod] at hdvd

/-- Membership in `idealDivisors I` for a nonzero ideal `I` characterizes `d ∣ I`. -/
@[simp]
theorem mem_idealDivisors {I d : Ideal R} (hI : I ≠ ⊥) : d ∈ idealDivisors I ↔ d ∣ I := by
  classical
  rw [idealDivisors, dite_eq_right hI, Finset.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rw [Multiset.mem_toFinset, Multiset.mem_powerset] at hm
    have hsub : idealPrimeFactors (idealOfPrimeFactors m) ≤ idealPrimeFactors ⟨I, hI⟩ := by
      simpa [idealPrimeFactors_idealOfPrimeFactors] using hm
    exact (dvd_iff_idealPrimeFactors_le (idealOfPrimeFactors m).property hI).mpr hsub
  · intro hdI
    have hd : d ≠ ⊥ := fun h ↦ hI (bot_unique (Ideal.le_of_dvd (h ▸ hdI)))
    refine ⟨idealPrimeFactors ⟨d, hd⟩, ?_, ?_⟩
    · rw [Multiset.mem_toFinset, Multiset.mem_powerset]
      exact (dvd_iff_idealPrimeFactors_le hd hI).mp hdI
    · exact congrArg Subtype.val (idealOfPrimeFactors_idealPrimeFactors ⟨d, hd⟩)

/-- Every element of `idealDivisors I` is nonzero. -/
theorem ne_bot_of_mem_idealDivisors {I d : Ideal R} (hd : d ∈ idealDivisors I) : d ≠ ⊥ := by
  by_cases hI : I = ⊥
  · simp [hI] at hd
  · rw [mem_idealDivisors hI] at hd
    exact fun h ↦ hI (bot_unique (Ideal.le_of_dvd (h ▸ hd)))

/-- `idealDivisors ⊤ = {⊤}`. -/
@[simp]
theorem idealDivisors_top : idealDivisors (⊤ : Ideal R) = {⊤} := by
  ext d
  rw [mem_idealDivisors top_ne_bot, Finset.mem_singleton]
  exact ⟨fun hd ↦ top_le_iff.mp (Ideal.le_of_dvd hd), fun h ↦ h ▸ dvd_rfl⟩

/-- Divisors of a divisor form a subset of `idealDivisors I`. -/
theorem idealDivisors_subset_of_dvd {I J : Ideal R} (hI : I ≠ ⊥) (hJI : J ∣ I) :
    idealDivisors J ⊆ idealDivisors I := by
  have hJ : J ≠ ⊥ := fun h ↦ hI (bot_unique (Ideal.le_of_dvd (h ▸ hJI)))
  intro d hd
  rw [mem_idealDivisors hJ] at hd
  rw [mem_idealDivisors hI]
  exact hd.trans hJI

private lemma prod_prime_injOn (S : Finset (HeightOneSpectrum R)) :
    Set.InjOn (fun T : Finset (HeightOneSpectrum R) ↦ ∏ p ∈ T, p.asIdeal) S.powerset := by
  intro T₁ _ T₂ _ h
  apply Finset.val_injective
  have hsub : (nonzeroIdealEquivPrimeFactors R).symm T₁.val =
      (nonzeroIdealEquivPrimeFactors R).symm T₂.val := by
    apply Subtype.ext
    simp only [nonzeroIdealEquivPrimeFactors_symm_apply, idealOfPrimeFactors_coe,
      ← Finset.prod_eq_multiset_prod]
    exact h
  exact (nonzeroIdealEquivPrimeFactors R).symm.injective hsub

/-- Bijection between `idealDivisors (∏ p ∈ S, p.asIdeal)` and `S.powerset` as a sum identity. -/
theorem sum_idealDivisors_prod_prime {M : Type*} [AddCommMonoid M]
    (S : Finset (HeightOneSpectrum R)) (f : Ideal R → M) :
    ∑ d ∈ idealDivisors (∏ p ∈ S, p.asIdeal), f d =
      ∑ T ∈ S.powerset, f (∏ p ∈ T, p.asIdeal) := by
  classical
  have himage : idealDivisors (∏ p ∈ S, p.asIdeal) =
      S.powerset.image (fun T : Finset (HeightOneSpectrum R) ↦ ∏ p ∈ T, p.asIdeal) := by
    ext d
    rw [mem_idealDivisors (prod_prime_ne_bot S), Finset.mem_image]
    constructor
    · intro hd
      have hd_ne : d ≠ ⊥ :=
        fun h ↦ prod_prime_ne_bot S (bot_unique (Ideal.le_of_dvd (h ▸ hd)))
      have hle := (dvd_iff_idealPrimeFactors_le hd_ne (prod_prime_ne_bot S)).mp hd
      rw [idealPrimeFactors_prod] at hle
      have hnodup : (idealPrimeFactors ⟨d, hd_ne⟩).Nodup := Multiset.nodup_of_le hle S.nodup
      refine ⟨(idealPrimeFactors ⟨d, hd_ne⟩).toFinset, Finset.mem_powerset.mpr ?_, ?_⟩
      · intro p hp
        rw [Multiset.mem_toFinset] at hp
        exact Multiset.mem_of_le hle hp
      · have heq := congrArg Subtype.val (idealOfPrimeFactors_idealPrimeFactors ⟨d, hd_ne⟩)
        rw [idealOfPrimeFactors_coe] at heq
        dsimp only at heq
        rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
          Multiset.dedup_eq_self.mpr hnodup, heq]
    · rintro ⟨T, hT, rfl⟩
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hT)
  rw [himage, Finset.sum_image (prod_prime_injOn S)]

/-- A coprime-multiplicative function `f : Ideal R → M` with `f ⊤ = 1` maps a product of
distinct height-one prime ideals to the product of its values. -/
theorem map_prod_prime_of_isCoprime {M : Type*} [CommMonoid M]
    (S : Finset (HeightOneSpectrum R)) (f : Ideal R → M) (hf_top : f ⊤ = 1)
    (hf_mul : ∀ {I J : Ideal R}, IsCoprime I J → f (I * J) = f I * f J) :
    f (∏ p ∈ S, p.asIdeal) = ∏ p ∈ S, f p.asIdeal := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hf_top
  | insert p t hpt ih =>
      rw [Finset.prod_insert hpt, Finset.prod_insert hpt, hf_mul, ih]
      exact IsCoprime.prod_right fun q hqt ↦
        HeightOneSpectrum.isCoprime_of_ne p q (fun h ↦ hpt (h ▸ hqt))

/-- Expansion of `∏ p ∈ S, (1 - f p.asIdeal)` over `idealDivisors (∏ p ∈ S, p.asIdeal)` for any
coprime-multiplicative function `f : Ideal R → M` with `f ⊤ = 1`. -/
theorem prod_one_sub_eq_sum_idealDivisors_moebius_mul {M : Type*} [CommRing M]
    (S : Finset (HeightOneSpectrum R)) (f : Ideal R → M) (hf_top : f ⊤ = 1)
    (hf_mul : ∀ {I J : Ideal R}, IsCoprime I J → f (I * J) = f I * f J) :
    ∏ p ∈ S, (1 - f p.asIdeal) =
      ∑ d ∈ idealDivisors (∏ p ∈ S, p.asIdeal), (moebius d : M) * f d := by
  classical
  rw [sum_idealDivisors_prod_prime, Finset.prod_sub]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [moebius_prod_prime, map_prod_prime_of_isCoprime T f hf_top hf_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Finset.prod_const_one, mul_one]

/-- `(2.2)` ([Zaman2015], p. 7): for every nonzero ideal `n : Ideal R`,
`∑ d ∈ idealDivisors n, moebius d = if n = ⊤ then 1 else 0`. -/
theorem sum_idealDivisors_moebius {n : Ideal R} (hn : n ≠ ⊥) :
    ∑ d ∈ idealDivisors n, moebius d = if n = ⊤ then 1 else 0 := by
  classical
  set S := (idealPrimeFactors ⟨n, hn⟩).toFinset
  set P := ∏ p ∈ S, p.asIdeal
  have hP_dvd : P ∣ n := by
    refine (dvd_iff_idealPrimeFactors_le (prod_prime_ne_bot S) hn).mpr ?_
    rw [idealPrimeFactors_prod]
    exact Multiset.dedup_le _
  have hsum_eq : ∑ d ∈ idealDivisors n, moebius d = ∑ d ∈ idealDivisors P, moebius d := by
    refine (Finset.sum_subset (idealDivisors_subset_of_dvd hn hP_dvd) fun d hd hdP ↦ ?_).symm
    have hd_ne : d ≠ ⊥ := ne_bot_of_mem_idealDivisors hd
    by_cases hsq : Squarefree d
    · exfalso
      apply hdP
      rw [mem_idealDivisors (prod_prime_ne_bot S),
        dvd_iff_idealPrimeFactors_le hd_ne (prod_prime_ne_bot S), idealPrimeFactors_prod]
      have hle := (dvd_iff_idealPrimeFactors_le hd_ne hn).mp ((mem_idealDivisors hn).mp hd)
      have hnodup := (squarefree_iff_nodup_idealPrimeFactors hd_ne).mp hsq
      refine Multiset.le_iff_count.mpr fun q ↦ ?_
      by_cases hq : q ∈ idealPrimeFactors ⟨d, hd_ne⟩
      · have hq1 := Multiset.nodup_iff_count_le_one.mp hnodup q
        have hqS : q ∈ S.val := Multiset.mem_toFinset.mpr (Multiset.mem_of_le hle hq)
        have hq2 := Multiset.count_pos.mpr hqS
        omega
      · simp [Multiset.count_eq_zero.mpr hq]
    · exact moebius_of_not_squarefree hsq
  have hprod := prod_one_sub_eq_sum_idealDivisors_moebius_mul (M := ℤ) S (fun _ ↦ (1 : ℤ))
    rfl (fun _ ↦ by ring)
  simp only [sub_self, Finset.prod_const, zero_pow_eq, Int.cast_id, mul_one] at hprod
  rw [hsum_eq, ← hprod]
  by_cases hntop : n = ⊤
  · subst hntop
    have h0 : idealPrimeFactors ⟨⊤, hn⟩ = 0 := by
      have hsub : (⟨⊤, hn⟩ : {I : Ideal R // I ≠ ⊥}) = idealOfPrimeFactors 0 := by
        apply Subtype.ext
        simp [idealOfPrimeFactors_coe]
      rw [hsub, idealPrimeFactors_idealOfPrimeFactors]
    simp [S, h0]
  · have hSne : S.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hS
      apply hntop
      have h0 : idealPrimeFactors ⟨n, hn⟩ = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro p hp
        have hmem := Finset.ext_iff.mp hS p
        simp [S, hp] at hmem
      have heq := congrArg Subtype.val (idealOfPrimeFactors_idealPrimeFactors ⟨n, hn⟩)
      rw [h0, idealOfPrimeFactors_coe, Multiset.map_zero, Multiset.prod_zero, Ideal.one_eq_top]
        at heq
      exact heq.symm
    simp [hntop, hSne.card_ne_zero]

private example :
    let p2 : HeightOneSpectrum ℤ := HeightOneSpectrum.ofPrime
      (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_two))
    let p3 : HeightOneSpectrum ℤ := HeightOneSpectrum.ofPrime
      (Ideal.prime_span_singleton_iff.mpr (Nat.prime_iff_prime_int.mp Nat.prime_three))
    let I : Ideal ℤ := p2.asIdeal * p3.asIdeal
    moebius I = 1 ∧ ∑ d ∈ idealDivisors I, moebius d = 0 := by
  intro p2 p3 I
  have hp23 : IsCoprime p2.asIdeal p3.asIdeal := by
    apply HeightOneSpectrum.isCoprime_of_ne
    intro h
    have h2 : (2 : ℤ) ∈ p3.asIdeal := h ▸ Ideal.subset_span (Set.mem_singleton (2 : ℤ))
    have h32 : (3 : ℤ) ∣ (2 : ℤ) := Ideal.mem_span_singleton.mp h2
    omega
  have hI_ne : I ≠ ⊥ := mt Ideal.mul_eq_bot.mp (not_or.mpr ⟨p2.ne_bot, p3.ne_bot⟩)
  refine ⟨?_, ?_⟩
  · have hp2 : moebius p2.asIdeal = -1 :=
      (UniqueFactorizationMonoid.irreducible_iff_prime.mpr p2.prime).moebius_eq
    have hp3 : moebius p3.asIdeal = -1 :=
      (UniqueFactorizationMonoid.irreducible_iff_prime.mpr p3.prime).moebius_eq
    rw [moebius_mul_of_isCoprime hp23, hp2, hp3]
    norm_num
  · rw [sum_idealDivisors_moebius hI_ne, ite_eq_right]
    intro htop
    have h1 : (1 : ℤ) ∈ p2.asIdeal := by
      have hm : (1 : ℤ) ∈ I := htop ▸ Submodule.mem_top
      exact (Ideal.mul_le_left : I ≤ p2.asIdeal) hm
    exact p2.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

end

end Cslib.NumberTheory.ZeroDimensionalSieve
