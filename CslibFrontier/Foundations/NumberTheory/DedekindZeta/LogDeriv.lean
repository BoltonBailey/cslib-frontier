/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic

import CslibFrontier.Foundations.NumberTheory.DedekindZeta.IdealNormSeries
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.PrimeIdealFactorization
import CslibFrontier.Foundations.NumberTheory.DedekindZeta.WeightedIdealEulerProducts
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.Ideal.Int

/-!
# Logarithmic Derivative and `[K : ℚ]` Domination for `dedekindZeta`

Defines the ideal von Mangoldt function `vonMangoldtIdeal` (`Λ_K`) on integral ideals of a number
field `K`, establishes the logarithmic Euler product and half-plane non-vanishing on `1 < s.re`,
derives the logarithmic derivative `-ζ_K'(s) / ζ_K(s)` as an ideal Dirichlet series and a double
series over height-one prime ideals and prime powers for `1 < s.re`, and proves real-axis
majorization and `[K : ℚ]` comparison bounds against `riemannZeta` and `-ζ'/ζ`.

## Main definitions

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.vonMangoldtIdeal`: ideal von Mangoldt function
  `Λ_K(I)`, equal to `Real.log (Ideal.absNorm P)` when `I = P ^ k` for a prime ideal `P` and
  `0 < k`, and `0` otherwise.

## Main results

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.tsum_vonMangoldtIdeal_dvd`: divisor sum identity
  `∑' I : {I : Ideal (𝓞 K) // I ∣ J}, vonMangoldtIdeal K I = Real.log (Ideal.absNorm J)` for
  nonzero `J`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.dedekindZeta_eq_exp_tsum_neg_log` and
  `Cslib.ForMathlib.NumberTheory.DedekindZeta.dedekindZeta_ne_zero_of_one_lt_re`: logarithmic Euler
  product and non-vanishing of `NumberField.dedekindZeta K s` on `1 < s.re`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.logDeriv_dedekindZeta_eq_neg_tsum_vonMangoldtIdeal`
  and `Cslib.ForMathlib.NumberTheory.DedekindZeta.logDeriv_dedekindZeta_eq_neg_tsum_primePow`:
  complex ideal von Mangoldt and prime-power Dirichlet series for `ζ_K'(s) / ζ_K(s)` on
  `1 < s.re` (`[Landau1903]`, Part II, § 1 eq. (53) and § 2, pp. 667–668).
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.norm_logDeriv_dedekindZeta_le_re`,
  `Cslib.ForMathlib.NumberTheory.DedekindZeta.norm_dedekindZeta_le_riemannZeta_pow`, and
  `norm_logDeriv_dedekindZeta_le_neg_logDeriv_riemannZeta_mul`: real-axis majorization
  (`[Landau1903]`, Part II, § 1, eq. (53), p. 667) and domination in
  `Cslib.ForMathlib.NumberTheory.DedekindZeta` by rational `ζ(s.re) ^ [K : ℚ]` and
  `(-ζ'/ζ(s.re)) * [K : ℚ]` for `1 < s.re`.

## References

* E. Landau, *Neuer Beweis des Primzahlsatzes und Beweis des Primidealsatzes*, Math. Ann. 56
  (1903), 645–670 (`[Landau1903]`, Part II, § 1 eq. (53) and § 2, pp. 667–668).
-/

public section

namespace Cslib.ForMathlib.NumberTheory.DedekindZeta

open Filter Ideal IsDedekindDomain NumberField Topology
open scoped BigOperators

section VonMangoldtIdeal

private lemma prime_and_exp_eq_of_pow_eq_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P₁ P₂ : HeightOneSpectrum R} {k₁ k₂ : ℕ} (hk₁ : 0 < k₁)
    (heq : P₁.asIdeal ^ k₁ = P₂.asIdeal ^ k₂) : P₁ = P₂ ∧ k₁ = k₂ := by
  have hP : P₁ = P₂ := HeightOneSpectrum.ext (eq_of_prime_pow_eq P₁.prime P₂.prime hk₁ heq)
  subst hP
  exact ⟨rfl, (pow_inj_of_not_isUnit P₁.prime.not_isUnit P₁.ne_bot).mp heq⟩

open Classical in
/-- The ideal von Mangoldt function `Λ_K(I)` on integral ideals `I : Ideal (𝓞 K)` of a number
field `K`: equals `Real.log (Ideal.absNorm P)` when `I = P ^ k` for a prime ideal `P` and `0 < k`,
and `0` otherwise. -/
noncomputable def vonMangoldtIdeal (K : Type*) [Field K] [NumberField K] (I : Ideal (𝓞 K)) :
    ℝ :=
  if h : IsPrimePow I then Real.log (Ideal.absNorm h.choose) else 0

@[simp]
theorem vonMangoldtIdeal_bot (K : Type*) [Field K] [NumberField K] :
    vonMangoldtIdeal K ⊥ = 0 := by
  classical
  rw [vonMangoldtIdeal]
  split_ifs with h
  · exact False.elim (not_isPrimePow_zero (R := Ideal (𝓞 K)) h)
  · rfl

@[simp]
theorem vonMangoldtIdeal_top (K : Type*) [Field K] [NumberField K] :
    vonMangoldtIdeal K ⊤ = 0 := by
  classical
  have h1 : ¬ IsPrimePow (1 : Ideal (𝓞 K)) := not_isPrimePow_one
  rw [Ideal.one_eq_top] at h1
  simp [vonMangoldtIdeal, h1]

theorem vonMangoldtIdeal_pow_of_prime (K : Type*) [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP : Prime P) {k : ℕ} (hk : 0 < k) :
    vonMangoldtIdeal K (P ^ k) = Real.log (Ideal.absNorm P) := by
  classical
  rw [vonMangoldtIdeal]
  split_ifs with h
  · obtain ⟨k', hP', hk', heq⟩ := h.choose_spec
    rw [eq_of_prime_pow_eq hP' hP hk' heq]
  · exact False.elim (h ⟨P, k, hP, hk, rfl⟩)

@[simp]
theorem vonMangoldtIdeal_nonneg (K : Type*) [Field K] [NumberField K] (I : Ideal (𝓞 K)) :
    0 ≤ vonMangoldtIdeal K I := by
  classical
  rw [vonMangoldtIdeal]
  split_ifs with h
  · obtain ⟨_, hP', _, _⟩ := h.choose_spec
    have hpos : 0 < Ideal.absNorm h.choose := Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨h.choose, mem_nonZeroDivisors_of_ne_zero hP'.ne_zero⟩
    exact Real.log_nonneg (Nat.one_le_cast.mpr hpos)
  · rfl

theorem vonMangoldtIdeal_eq_zero_iff (K : Type*) [Field K] [NumberField K] {I : Ideal (𝓞 K)} :
    vonMangoldtIdeal K I = 0 ↔ ¬ IsPrimePow I := by
  constructor
  · intro h hpp
    obtain ⟨P, k, hP, hk, rfl⟩ := hpp
    rw [vonMangoldtIdeal_pow_of_prime K hP hk] at h
    have hgt1 : 1 < Ideal.absNorm P :=
      NumberField.HeightOneSpectrum.one_lt_absNorm (HeightOneSpectrum.ofPrime hP)
    have hlog : 0 < Real.log (Ideal.absNorm P) := Real.log_pos (Nat.one_lt_cast.mpr hgt1)
    linarith
  · intro h
    classical
    simp [vonMangoldtIdeal, h]

theorem vonMangoldtIdeal_le_log_absNorm (K : Type*) [Field K] [NumberField K]
    (I : Ideal (𝓞 K)) :
    vonMangoldtIdeal K I ≤ Real.log (Ideal.absNorm I) := by
  by_cases h : IsPrimePow I
  · obtain ⟨P, k, hP, hk, rfl⟩ := h
    rw [vonMangoldtIdeal_pow_of_prime K hP hk, map_pow]
    have hpos : 0 < Ideal.absNorm P := Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨P, mem_nonZeroDivisors_of_ne_zero hP.ne_zero⟩
    refine Real.log_le_log (Nat.cast_pos.mpr hpos) ?_
    exact_mod_cast Nat.le_self_pow hk.ne' (Ideal.absNorm P)
  · rw [(vonMangoldtIdeal_eq_zero_iff K).mpr h]
    by_cases hI : I = ⊥
    · simp [hI]
    · have hpos : 0 < Ideal.absNorm I := Ideal.absNorm_pos_of_nonZeroDivisors
        ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
      exact Real.log_nonneg (Nat.one_le_cast.mpr hpos)

open Classical in
private lemma idealPrimeFactors_pow_le_iff {R : Type*} [CommRing R] [IsDedekindDomain R]
    {J : {I : Ideal R // I ≠ ⊥}} (P : HeightOneSpectrum R) {k : ℕ} :
    P.asIdeal ^ k ∣ (J : Ideal R) ↔ k ≤ Multiset.count P (idealPrimeFactors J) := by
  rw [pow_dvd_iff_le_emultiplicity,
    UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors
      P.prime.irreducible J.property,
    Nat.cast_le, normalize_eq]
  have hJ_eq : (J : Ideal R) = ((idealPrimeFactors J).map HeightOneSpectrum.asIdeal).prod := by
    rw [← idealOfPrimeFactors_coe]
    exact (congrArg Subtype.val (idealOfPrimeFactors_idealPrimeFactors J)).symm
  have hprime : ∀ Q ∈ (idealPrimeFactors J).map HeightOneSpectrum.asIdeal, Prime Q := by
    rintro Q hQ
    obtain ⟨P', -, rfl⟩ := Multiset.mem_map.mp hQ
    exact P'.prime
  have hmap : UniqueFactorizationMonoid.normalizedFactors (J : Ideal R) =
      (idealPrimeFactors J).map HeightOneSpectrum.asIdeal := by
    conv_lhs => rw [hJ_eq]
    exact UniqueFactorizationMonoid.normalizedFactors_prod_of_prime hprime
  rw [hmap, Multiset.count_map_eq_count' _ _ HeightOneSpectrum.asIdeal_injective]

open Classical in
private lemma absNorm_eq_prod_idealPrimeFactors {R : Type*} [CommRing R] [IsDedekindDomain R]
    (J : {I : Ideal R // I ≠ ⊥}) :
    Ideal.absNorm (J : Ideal R) =
      ∏ P ∈ (idealPrimeFactors J).toFinset,
        (Ideal.absNorm P.asIdeal) ^ (Multiset.count P (idealPrimeFactors J)) := by
  have hJ : (J : Ideal R) = ((idealPrimeFactors J).map HeightOneSpectrum.asIdeal).prod := by
    rw [← idealOfPrimeFactors_coe]
    exact (congrArg Subtype.val (idealOfPrimeFactors_idealPrimeFactors J)).symm
  conv_lhs => rw [hJ]
  rw [map_multiset_prod, Multiset.map_map, Finset.prod_multiset_map_count]
  rfl

/-- Divisor sum identity for the ideal von Mangoldt function: for every nonzero integral ideal
`J : Ideal (𝓞 K)`, `∑_{I ∣ J} Λ_K(I) = Real.log (Ideal.absNorm J)`. -/
theorem tsum_vonMangoldtIdeal_dvd (K : Type*) [Field K] [NumberField K]
    {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) :
    ∑' I : {I : Ideal (𝓞 K) // I ∣ J}, vonMangoldtIdeal K I = Real.log (Ideal.absNorm J) := by
  classical
  let : Fintype {I : Ideal (𝓞 K) // I ∣ J} := UniqueFactorizationMonoid.fintypeSubtypeDvd J hJ
  rw [tsum_fintype]
  let J' : {I : Ideal (𝓞 K) // I ≠ ⊥} := ⟨J, hJ⟩
  let dom := Sigma fun P : (idealPrimeFactors J').toFinset ↦
    Fin (Multiset.count P.val (idealPrimeFactors J'))
  let φ : dom → {I : Ideal (𝓞 K) // I ∣ J} := fun x ↦
    ⟨x.fst.val.asIdeal ^ (x.snd.val + 1),
      (idealPrimeFactors_pow_le_iff (J := J') x.fst.val).mpr (Nat.succ_le_of_lt x.snd.isLt)⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨P₁, _⟩, ⟨k₁, _⟩⟩ ⟨⟨P₂, _⟩, ⟨k₂, _⟩⟩ hxy
    obtain ⟨hP, hk⟩ := prime_and_exp_eq_of_pow_eq_pow
      (Nat.succ_pos _) (congrArg Subtype.val hxy)
    cases hP
    cases Nat.succ.inj hk
    rfl
  have hsupp : ∀ I : {I : Ideal (𝓞 K) // I ∣ J},
      I ∉ Finset.image φ Finset.univ → vonMangoldtIdeal K I = 0 := by
    intro I hI
    rw [vonMangoldtIdeal_eq_zero_iff]
    rintro ⟨P, k, hP, hk, hPk⟩
    apply hI
    have hk_le : k ≤ Multiset.count (HeightOneSpectrum.ofPrime hP) (idealPrimeFactors J') :=
      (idealPrimeFactors_pow_le_iff (J := J') _).mp (by simpa [hPk] using I.property)
    have hQ_mem := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (lt_of_lt_of_le hk hk_le))
    refine Finset.mem_image.mpr
      ⟨⟨⟨_, hQ_mem⟩, ⟨k - 1, lt_of_lt_of_le (Nat.sub_lt hk zero_lt_one) hk_le⟩⟩,
        Finset.mem_univ _, Subtype.ext ?_⟩
    dsimp only [φ]
    have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
    rw [hk_eq]
    exact hPk
  have hsum_img : ∑ I : {I : Ideal (𝓞 K) // I ∣ J}, vonMangoldtIdeal K I =
      ∑ x : dom, vonMangoldtIdeal K (φ x) := by
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun I _ hI ↦ hsupp I hI)]
    exact Finset.sum_image (fun x _ y _ h ↦ hφ_inj h)
  rw [hsum_img]
  have hval : ∀ x : dom, vonMangoldtIdeal K (φ x) = Real.log (Ideal.absNorm x.fst.val.asIdeal) :=
    fun x ↦ vonMangoldtIdeal_pow_of_prime K x.fst.val.prime (Nat.succ_pos _)
  simp_rw [hval]
  dsimp only [dom]
  rw [Fintype.sum_sigma]
  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_coe_sort (idealPrimeFactors J').toFinset
      (fun P ↦ (Multiset.count P (idealPrimeFactors J') : ℝ) * Real.log (Ideal.absNorm P.asIdeal)),
    absNorm_eq_prod_idealPrimeFactors J', Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Nat.cast_pow, Real.log_pow]
  · exact fun P _ ↦ Nat.cast_ne_zero.mpr
      (pow_ne_zero _ (NumberField.HeightOneSpectrum.one_lt_absNorm P).bot_lt.ne')

private noncomputable def heightOneUnderPrime (K : Type*) [Field K]
    (P : HeightOneSpectrum (𝓞 K)) : Nat.Primes :=
  ⟨Ideal.absNorm (P.asIdeal.under ℤ),
    haveI := P.isPrime
    haveI : NeZero P.asIdeal := ⟨P.ne_bot⟩
    Nat.absNorm_under_prime P.asIdeal⟩

private lemma span_primeNat_ne_bot (p : Nat.Primes) :
    (Ideal.span {((p : ℕ) : ℤ)}) ≠ ⊥ := by
  simpa [Ideal.span_singleton_eq_bot] using p.prop.ne_zero

open Classical in
private noncomputable def fiberHeightOneEquivPrimesOver (K : Type*) [Field K] [NumberField K]
    (p : Nat.Primes) :
    {P : HeightOneSpectrum (𝓞 K) // heightOneUnderPrime K P = p} ≃
      {Q : Ideal (𝓞 K) //
        Q ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K)} :=
  have : Fact (p : ℕ).Prime := ⟨p.prop⟩
  letI := Int.ideal_span_isMaximal_of_prime (p : ℕ)
  let hp_bot := span_primeNat_ne_bot p
  { toFun := fun P ↦ ⟨P.val.asIdeal,
      (IsDedekindDomain.mem_primesOverFinset_iff (B := 𝓞 K) hp_bot).mpr ⟨P.val.isPrime, by
        have hL : P.val.asIdeal.LiesOver
            (Ideal.span {((heightOneUnderPrime K P.val : ℕ) : ℤ)}) :=
          Int.liesOver_span_absNorm P.val.asIdeal
        rw [P.property] at hL
        exact hL⟩⟩
    invFun := fun Q ↦
      have hQ := (IsDedekindDomain.mem_primesOverFinset_iff (B := 𝓞 K) hp_bot).mp Q.property
      have hQ_bot : Q.val ≠ ⊥ := fun h0 ↦ hp_bot (by simp [hQ.2.over, h0])
      ⟨⟨Q.val, hQ.1, hQ_bot⟩,
        Subtype.ext (by simp [heightOneUnderPrime, ← hQ.2.over, Ideal.absNorm_span_singleton])⟩
    left_inv := fun _ ↦ Subtype.ext (HeightOneSpectrum.ext rfl)
    right_inv := fun _ ↦ Subtype.ext rfl }

private lemma sum_inertiaDeg_primesOver_le_finrank (K : Type*) [Field K] [NumberField K]
    (p : Nat.Primes) :
    ∑ P ∈ IsDedekindDomain.primesOverFinset (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K),
      P.inertiaDeg ℤ ≤ Module.finrank ℚ K := by
  classical
  let pℤ : Ideal ℤ := Ideal.span {((p : ℕ) : ℤ)}
  have hp_bot : pℤ ≠ ⊥ := span_primeNat_ne_bot p
  have : Fact (p : ℕ).Prime := ⟨p.prop⟩
  let : pℤ.IsMaximal := Int.ideal_span_isMaximal_of_prime (p : ℕ)
  have heq : (∑ P : IsDedekindDomain.primesOverFinset pℤ (𝓞 K), P.val.inertiaDeg ℤ) =
      ∑ P : pℤ.primesOver (𝓞 K), P.val.inertiaDeg ℤ :=
    Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦
      IsDedekindDomain.mem_primesOverFinset_iff (B := 𝓞 K) hp_bot)
      _ (fun P : pℤ.primesOver (𝓞 K) ↦ P.val.inertiaDeg ℤ) fun _ ↦ rfl
  rw [← Finset.sum_coe_sort (IsDedekindDomain.primesOverFinset pℤ (𝓞 K)) (fun P ↦ P.inertiaDeg ℤ),
    heq, ← NumberField.RingOfIntegers.rank K,
    ← Ideal.sum_ramification_inertia_eq_finrank pℤ (𝓞 K)]
  refine Finset.sum_le_sum fun P _ ↦ ?_
  have : P.val.IsPrime := P.prop.left
  exact Nat.le_mul_of_pos_left _ (Nat.succ_le_of_lt (Ideal.ramificationIdx_pos ℤ (q := P.val)))

private lemma exists_underPrime_absNorm_pow {K : Type*} [Field K] [NumberField K]
    {P : Ideal (𝓞 K)} (hP : Prime P) {k : ℕ} :
    ∃ q : ℕ, q.Prime ∧ Ideal.absNorm P = q ^ (P.inertiaDeg ℤ) ∧
      Ideal.absNorm (P ^ k) = q ^ (P.inertiaDeg ℤ * k) ∧
      P.LiesOver (Ideal.span {(q : ℤ)}) ∧ 0 < P.inertiaDeg ℤ := by
  have := Ideal.isPrime_of_prime hP
  have : NeZero P := ⟨hP.ne_zero⟩
  let q := Ideal.absNorm (P.under ℤ)
  have hq : q.Prime := Nat.absNorm_under_prime P
  have : Fact q.Prime := ⟨hq⟩
  have hnormP : Ideal.absNorm P = q ^ (P.inertiaDeg ℤ) := (P.pow_inertiaDeg q).symm
  have := Int.liesOver_span_absNorm P
  exact ⟨q, hq, hnormP, by rw [map_pow, hnormP, pow_mul], inferInstance, Ideal.inertiaDeg_pos P ℤ⟩

private lemma sum_vonMangoldtIdeal_fiber_le (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ∑' I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, vonMangoldtIdeal K I ≤
      (Module.finrank ℚ K : ℝ) * ArithmeticFunction.vonMangoldt n := by
  classical
  let : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  rw [tsum_fintype]
  by_cases hpp : IsPrimePow n
  · obtain ⟨p, m, hp, hm, rfl⟩ := hpp
    have hp' : p.Prime := Nat.prime_iff.mpr hp
    rw [ArithmeticFunction.vonMangoldt_apply_pow hm.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp']
    let pℤ : Ideal ℤ := Ideal.span {(p : ℤ)}
    have hp_bot : pℤ ≠ ⊥ := span_primeNat_ne_bot ⟨p, hp'⟩
    have : Fact p.Prime := ⟨hp'⟩
    let : pℤ.IsMaximal := Int.ideal_span_isMaximal_of_prime p
    let A := Finset.univ.filter (fun I : {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ m} ↦
      IsPrimePow I.val)
    let f : {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ m} → Ideal (𝓞 K) :=
      fun I ↦ if h : IsPrimePow I.val then h.choose else ⊥
    have hf_prop : ∀ I ∈ A,
        f I ∈ IsDedekindDomain.primesOverFinset pℤ (𝓞 K) ∧
          vonMangoldtIdeal K I = ((f I).inertiaDeg ℤ : ℝ) * Real.log p := by
      intro I hI
      have hppI : IsPrimePow I.val := (Finset.mem_filter.mp hI).2
      obtain ⟨k, hP, hk, hPk⟩ := hppI.choose_spec
      have hfI : f I = hppI.choose := by simp [f, hppI]
      obtain ⟨q, hq, hnormP, hnorm_pow, hLies, hpos⟩ :=
        exists_underPrime_absNorm_pow (K := K) (k := k) hP
      have hdvd : q ∣ p ^ m := by
        rw [← I.property, ← hPk, hnorm_pow]
        exact dvd_pow_self q (mul_pos hpos hk).ne'
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp').mp (hq.dvd_of_dvd_pow hdvd)
      have hLies' : (f I).LiesOver pℤ := by simpa [hfI, pℤ, hqp] using hLies
      have : (f I).IsPrime := hfI ▸ Ideal.isPrime_of_prime hP
      refine ⟨(IsDedekindDomain.mem_primesOverFinset_iff (B := 𝓞 K) hp_bot).mpr
        ⟨inferInstance, hLies'⟩, ?_⟩
      rw [← hPk, vonMangoldtIdeal_pow_of_prime K hP hk, hnormP, hqp, ← hfI,
        Nat.cast_pow, Real.log_pow]
    have hf_inj : Set.InjOn f A := by
      intro I₁ hI₁ I₂ hI₂ heq
      have hpp₁ : IsPrimePow I₁.val := (Finset.mem_filter.mp hI₁).2
      have hpp₂ : IsPrimePow I₂.val := (Finset.mem_filter.mp hI₂).2
      obtain ⟨k₁, hP₁, _, hPk₁⟩ := hpp₁.choose_spec
      obtain ⟨k₂, hP₂, _, hPk₂⟩ := hpp₂.choose_spec
      have hPeq : hpp₁.choose = hpp₂.choose := by simpa [f, hpp₁, hpp₂] using heq
      have hpow : (Ideal.absNorm hpp₁.choose) ^ k₁ = (Ideal.absNorm hpp₁.choose) ^ k₂ := by
        rw [← map_pow, hPk₁, ← map_pow, hPeq, hPk₂, I₁.property, I₂.property]
      exact Subtype.ext (by
        rw [← hPk₁, ← hPk₂, hPeq, Nat.pow_right_injective
          (NumberField.HeightOneSpectrum.one_lt_absNorm (HeightOneSpectrum.ofPrime hP₁)) hpow])
    calc
      ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = p ^ m}, vonMangoldtIdeal K I
        = ∑ I ∈ A, vonMangoldtIdeal K I := by
          rw [← Finset.sum_subset (Finset.subset_univ A)]
          exact fun I _ hI ↦ (vonMangoldtIdeal_eq_zero_iff K).mpr (by simpa [A] using hI)
      _ = ∑ P ∈ A.image f, (P.inertiaDeg ℤ : ℝ) * Real.log p := by
          rw [Finset.sum_congr rfl fun I hI ↦ (hf_prop I hI).2, Finset.sum_image hf_inj]
      _ ≤ ∑ P ∈ IsDedekindDomain.primesOverFinset pℤ (𝓞 K), (P.inertiaDeg ℤ : ℝ) * Real.log p :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr fun I hI ↦ (hf_prop I hI).1)
            (fun _ _ _ ↦ by positivity)
      _ = (∑ P ∈ IsDedekindDomain.primesOverFinset pℤ (𝓞 K), P.inertiaDeg ℤ : ℕ) * Real.log p := by
          rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ (Module.finrank ℚ K : ℝ) * Real.log p :=
          mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (sum_inertiaDeg_primesOver_le_finrank K ⟨p, hp'⟩)) (by positivity)
  · have hzero : ∀ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, vonMangoldtIdeal K I = 0 := by
      intro I
      rw [vonMangoldtIdeal_eq_zero_iff]
      rintro ⟨P, k, hP, hk, hPk⟩
      obtain ⟨q, hq, _, hnorm_pow, _, hpos⟩ := exists_underPrime_absNorm_pow (K := K) (k := k) hP
      have hnorm : n = q ^ (P.inertiaDeg ℤ * k) := by rw [← I.property, ← hPk, hnorm_pow]
      exact hpp (hnorm ▸ hq.prime.isPrimePow.pow (mul_pos hpos hk).ne')
    simp only [hzero, Finset.sum_const_zero]
    exact mul_nonneg (Nat.cast_nonneg _) ArithmeticFunction.vonMangoldt_nonneg

/-- Absolute summability of `Λ_K(I) * (Ideal.absNorm I : ℂ) ^ (-s)` over all integral ideals
`I : Ideal (𝓞 K)` for `1 < s.re`. -/
theorem summable_norm_vonMangoldtIdeal_mul_cpow (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : Ideal (𝓞 K) ↦
      ‖(vonMangoldtIdeal K I : ℂ) * (Ideal.absNorm I : ℂ) ^ (-s)‖) := by
  let (n : ℕ) : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  let e := Equiv.sigmaFiberEquiv (Ideal.absNorm : Ideal (𝓞 K) → ℕ)
  rw [← e.summable_iff]
  refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
  have hvm := (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (s.re : ℂ))
    (by simpa using hs)).norm.mul_left (Module.finrank ℚ K : ℝ)
  refine hvm.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [tsum_fintype]
  by_cases hn : n = 0
  · subst hn
    simp only [LSeries.term_zero, norm_zero, mul_zero]
    refine Finset.sum_nonpos fun I _ ↦ le_of_eq ?_
    have hbot : (I : Ideal (𝓞 K)) = ⊥ := Ideal.absNorm_eq_zero_iff.mp I.property
    dsimp only [e]
    rw [Equiv.sigmaFiberEquiv_apply, hbot]
    simp
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hterm : ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
          ‖(vonMangoldtIdeal K (e ⟨n, I⟩) : ℂ) * (Ideal.absNorm (e ⟨n, I⟩) : ℂ) ^ (-s)‖ =
        (∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, vonMangoldtIdeal K I) *
          (n : ℝ) ^ (-s.re) := by
      dsimp only [e]
      simp_rw [Equiv.sigmaFiberEquiv_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [I.property, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (vonMangoldtIdeal_nonneg K I), ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
    rw [hterm, LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re,
      Real.rpow_neg hpos.le, div_eq_mul_inv, ← mul_assoc]
    have hle := sum_vonMangoldtIdeal_fiber_le K n
    rw [tsum_fintype] at hle
    exact mul_le_mul_of_nonneg_right hle (by positivity)

end VonMangoldtIdeal

section LogDeriv

private lemma norm_idealPrime_cpow_lt_one {K : Type*} [Field K] [NumberField K]
    (P : HeightOneSpectrum (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ < 1 := by
  have hgt : 1 < Ideal.absNorm P.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm P
  have hpos : (0 : ℝ) < Ideal.absNorm P.asIdeal := by positivity
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr hgt) (by linarith)

/-- Summability over height-one prime ideals `P` of `-Complex.log (1 - (Ideal.absNorm P) ^ (-s))`
for `1 < s.re`. -/
theorem summable_neg_log_one_sub_idealAbsNorm_cpow (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
      -Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))) := by
  have hnorm : Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
      ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖) :=
    (summable_norm_idealAbsNorm_cpow K hs).comp_injective HeightOneSpectrum.asIdeal_injective
  exact hnorm.of_norm.clog_one_sub.neg

/-- **Logarithmic Euler Product for Dedekind Zeta**: for `1 < s.re`,
`NumberField.dedekindZeta K s = Complex.exp (∑' P, -Complex.log (1 - (Ideal.absNorm P) ^ (-s)))`. -/
theorem dedekindZeta_eq_exp_tsum_neg_log (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s = Complex.exp
      (∑' P : HeightOneSpectrum (𝓞 K),
        -Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))) := by
  have hsum := summable_neg_log_one_sub_idealAbsNorm_cpow K hs
  have hexp : HasProd
      (fun P : HeightOneSpectrum (𝓞 K) ↦
        (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))⁻¹)
      (Complex.exp (∑' P : HeightOneSpectrum (𝓞 K),
        -Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s)))) := by
    refine hsum.hasSum.cexp.congr_fun fun P ↦ ?_
    have hlt : ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ < 1 := norm_idealPrime_cpow_lt_one P hs
    have hne : 1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s) ≠ 0 := by
      intro h0
      have h1 : (Ideal.absNorm P.asIdeal : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
      rw [h1, norm_one] at hlt
      exact lt_irrefl _ hlt
    simp only [Function.comp_apply, Complex.exp_neg, Complex.exp_log hne]
  exact (dedekindZeta_idealEulerProduct_hasProd K s hs).unique hexp

/-- Non-vanishing of `NumberField.dedekindZeta K s` on the half-plane `1 < s.re`. -/
theorem dedekindZeta_ne_zero_of_one_lt_re (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s ≠ 0 := by
  rw [dedekindZeta_eq_exp_tsum_neg_log K hs]
  exact Complex.exp_ne_zero _

private lemma abscissaOfAbsConv_idealNormCount_le_one (K : Type*) [Field K] [NumberField K] :
    LSeries.abscissaOfAbsConv (fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) ≤
      1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun σ hσ ↦ ?_
  have hσ1 : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
  exact lSeriesSummable_dedekindZeta K hσ1

/-- **Ideal von Mangoldt Logarithmic Derivative Identity**: for `1 < s.re`,
`deriv (NumberField.dedekindZeta K) s / NumberField.dedekindZeta K s` equals
`- ∑' I, Λ_K(I) * (Ideal.absNorm I) ^ (-s)` (`[Landau1903]`, Part II, § 2, p. 668,
written over integral ideals). -/
theorem logDeriv_dedekindZeta_eq_neg_tsum_vonMangoldtIdeal
    (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    deriv (dedekindZeta K) s / dedekindZeta K s =
      - ∑' I : Ideal (𝓞 K), (vonMangoldtIdeal K I : ℂ) * (Ideal.absNorm I : ℂ) ^ (-s) := by
  let F : ℕ → ℂ := fun n ↦ (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)
  have hF_abs : LSeries.abscissaOfAbsConv F < s.re :=
    lt_of_le_of_lt (abscissaOfAbsConv_idealNormCount_le_one K) (mod_cast hs)
  have hs_ne : -s ≠ 0 := neg_ne_zero.mpr <| Complex.ne_zero_of_re_pos (zero_lt_one.trans hs)
  let a : Ideal (𝓞 K) → ℂ := fun I ↦ (vonMangoldtIdeal K I : ℂ) * (Ideal.absNorm I : ℂ) ^ (-s)
  let b : Ideal (𝓞 K) → ℂ := fun M ↦ (Ideal.absNorm M : ℂ) ^ (-s)
  have hsum_ab : Summable (fun p : Ideal (𝓞 K) × Ideal (𝓞 K) ↦ a p.1 * b p.2) :=
    summable_mul_of_summable_norm (summable_norm_vonMangoldtIdeal_mul_cpow K hs)
      (summable_norm_idealAbsNorm_cpow K hs)
  have hfib_mul := ((summable_norm_vonMangoldtIdeal_mul_cpow K hs).of_norm.hasSum.mul
    (dedekindZeta_hasSum_ideals K hs) hsum_ab).tsum_fiberwise
      (fun p : Ideal (𝓞 K) × Ideal (𝓞 K) ↦ p.1 * p.2)
  have hfib_eq : ∀ J : Ideal (𝓞 K),
      (∑' p : (fun p : Ideal (𝓞 K) × Ideal (𝓞 K) ↦ p.1 * p.2) ⁻¹' {J}, a p.val.1 * b p.val.2) =
        (Real.log (Ideal.absNorm J) : ℂ) * (Ideal.absNorm J : ℂ) ^ (-s) := by
    intro J
    by_cases hJ : J = ⊥
    · subst hJ
      have h0 : ∀ p : (fun p : Ideal (𝓞 K) × Ideal (𝓞 K) ↦ p.1 * p.2) ⁻¹' {⊥},
          a p.val.1 * b p.val.2 = 0 := by
        rintro ⟨⟨I, M⟩, hIM⟩
        rcases Ideal.mul_eq_bot.mp hIM with rfl | rfl <;> simp [a, b, Complex.zero_cpow hs_ne]
      simp [h0]
    · let e : (fun p : Ideal (𝓞 K) × Ideal (𝓞 K) ↦ p.1 * p.2) ⁻¹' {J} ≃
          {I : Ideal (𝓞 K) // I ∣ J} :=
        { toFun := fun p ↦ ⟨p.val.1, ⟨p.val.2, p.property.symm⟩⟩
          invFun := fun I ↦ ⟨⟨I.val, I.property.choose⟩, I.property.choose_spec.symm⟩
          left_inv := fun p ↦ by
            have hp : p.val.1 * p.val.2 = J := Set.mem_preimage.mp p.property
            have hI0 : p.val.1 ≠ ⊥ := fun h ↦ hJ (by simp [← hp, h])
            have hdiv : p.val.1 ∣ J := ⟨p.val.2, hp.symm⟩
            exact Subtype.ext
              (Prod.ext rfl (mul_left_cancel₀ hI0 (hdiv.choose_spec.symm.trans hp.symm)))
          right_inv := fun _ ↦ rfl }
      have hterm :
          (fun p : (fun p : Ideal (𝓞 K) × Ideal (𝓞 K) ↦ p.1 * p.2) ⁻¹' {J} ↦
            a p.val.1 * b p.val.2) =
          fun p ↦ (vonMangoldtIdeal K (e p) : ℂ) * (Ideal.absNorm J : ℂ) ^ (-s) := by
        ext ⟨⟨I, M⟩, hIM⟩
        have hIM' : I * M = J := hIM
        have he : (e ⟨⟨I, M⟩, hIM⟩ : Ideal (𝓞 K)) = I := rfl
        dsimp only [a, b]
        rw [he, mul_assoc, ← Complex.natCast_mul_cpow, ← Nat.cast_mul, ← map_mul, hIM']
      rw [hterm, e.tsum_eq (fun I : {I : Ideal (𝓞 K) // I ∣ J} ↦
        (vonMangoldtIdeal K I.val : ℂ) * (Ideal.absNorm J : ℂ) ^ (-s)),
        tsum_mul_right, ← Complex.ofReal_tsum, tsum_vonMangoldtIdeal_dvd K hJ]
  have hhasSum_L : HasSum (fun n : ℕ ↦ LSeries.term (LSeries.logMul F) s n)
      ((∑' I, a I) * dedekindZeta K s) := by
    refine ((hfib_mul.congr_fun fun J ↦ (hfib_eq J).symm).tsum_fiberwise Ideal.absNorm).congr_fun
      fun n ↦ ?_
    let : Fintype ((Ideal.absNorm : Ideal (𝓞 K) → ℕ) ⁻¹' {n}) :=
      (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
    rw [tsum_fintype]
    by_cases hn : n = 0
    · subst hn
      simp only [LSeries.term_zero]
      exact (Finset.sum_eq_zero fun J _ ↦ by
        simp [show Ideal.absNorm J.val = 0 from J.property]).symm
    · rw [LSeries.term_of_ne_zero hn, LSeries.logMul]
      have hconst : ∀ J : (Ideal.absNorm : Ideal (𝓞 K) → ℕ) ⁻¹' {n},
          (Real.log (Ideal.absNorm J.val) : ℂ) * (Ideal.absNorm J.val : ℂ) ^ (-s) =
            Complex.log (n : ℂ) * (n : ℂ) ^ (-s) := fun J ↦ by
        rw [show Ideal.absNorm J.val = n from J.property, Complex.natCast_log]
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      rw [show Nat.card ((Ideal.absNorm : Ideal (𝓞 K) → ℕ) ⁻¹' {n}) =
        Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} from rfl,
        Complex.cpow_neg, div_eq_mul_inv]
      dsimp only [F]
      ring
  have hderiv : deriv (dedekindZeta K) s = -((∑' I, a I) * dedekindZeta K s) := by
    rw [show dedekindZeta K = LSeries F from rfl, LSeries_deriv hF_abs, neg_inj]
    exact (LSeriesSummable_logMul_of_lt_re hF_abs).LSeriesHasSum.unique hhasSum_L
  rw [hderiv, ← neg_mul, mul_div_cancel_right₀ _ (dedekindZeta_ne_zero_of_one_lt_re K hs)]

private theorem tsum_vonMangoldtIdeal_mul_cpow_eq_primePow
    (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    (∑' I : Ideal (𝓞 K), (vonMangoldtIdeal K I : ℂ) * (Ideal.absNorm I : ℂ) ^ (-s)) =
      ∑' P : HeightOneSpectrum (𝓞 K), ∑' k : ℕ,
        (Real.log (Ideal.absNorm P.asIdeal) : ℂ) *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * s) := by
  let f : Ideal (𝓞 K) → ℂ :=
    fun I ↦ (vonMangoldtIdeal K I : ℂ) * (Ideal.absNorm I : ℂ) ^ (-s)
  let φ : HeightOneSpectrum (𝓞 K) × ℕ → Ideal (𝓞 K) := fun x ↦ x.1.asIdeal ^ (x.2 + 1)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    obtain ⟨hP, hk⟩ := prime_and_exp_eq_of_pow_eq_pow (Nat.succ_pos _) hxy
    exact Prod.ext hP (Nat.succ.inj hk)
  have hsupp : Function.support f ⊆ Set.range φ := by
    intro I hI
    have hv : vonMangoldtIdeal K I ≠ 0 := by
      intro hv0
      exact hI (by simp [f, hv0])
    obtain ⟨P, k, hP, hk, rfl⟩ := (vonMangoldtIdeal_eq_zero_iff K).not_left.mp hv
    exact ⟨⟨HeightOneSpectrum.ofPrime hP, k - 1⟩, by simp [φ, Nat.sub_add_cancel hk]⟩
  have hf_sum : Summable f := (summable_norm_vonMangoldtIdeal_mul_cpow K hs).of_norm
  have hφ_sum : Summable (f ∘ φ) := hf_sum.comp_injective hφ_inj
  have hrange : ∑' I : Ideal (𝓞 K), f I = ∑' x : HeightOneSpectrum (𝓞 K) × ℕ, f (φ x) := by
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    exact ((Equiv.ofInjective φ hφ_inj).tsum_eq (fun y : Set.range φ ↦ f y.val)).symm
  refine hrange.trans (hφ_sum.tsum_prod.trans ?_)
  refine tsum_congr fun P ↦ tsum_congr fun k ↦ ?_
  dsimp only [Function.comp_apply, f, φ]
  rw [vonMangoldtIdeal_pow_of_prime K P.prime (Nat.succ_pos _), map_pow, Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul]
  congr 2
  ring

/-- **Prime-Power Logarithmic Derivative Identity**: for `1 < s.re`,
`deriv (NumberField.dedekindZeta K) s / NumberField.dedekindZeta K s` equals
`- ∑' P, ∑' k, log (N P) * (N P) ^ (-(k + 1) * s)`
(`[Landau1903]`, Part II, § 1 eq. (53) and § 2, pp. 667–668). -/
theorem logDeriv_dedekindZeta_eq_neg_tsum_primePow
    (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    deriv (dedekindZeta K) s / dedekindZeta K s =
      - ∑' P : HeightOneSpectrum (𝓞 K), ∑' k : ℕ,
        (Real.log (Ideal.absNorm P.asIdeal) : ℂ) *
          (Ideal.absNorm P.asIdeal : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * s) := by
  rw [logDeriv_dedekindZeta_eq_neg_tsum_vonMangoldtIdeal K hs,
    tsum_vonMangoldtIdeal_mul_cpow_eq_primePow K hs]

end LogDeriv

section Domination

private lemma card_primesOver_le_finrank (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) :
    (IsDedekindDomain.primesOverFinset (Ideal.span {((p : ℕ) : ℤ)}) (𝓞 K)).card ≤
      Module.finrank ℚ K := by
  let pℤ : Ideal ℤ := Ideal.span {((p : ℕ) : ℤ)}
  have : Fact (p : ℕ).Prime := ⟨p.prop⟩
  let : pℤ.IsMaximal := Int.ideal_span_isMaximal_of_prime (p : ℕ)
  calc
    (IsDedekindDomain.primesOverFinset pℤ (𝓞 K)).card =
        ∑ _P ∈ IsDedekindDomain.primesOverFinset pℤ (𝓞 K), 1 := by simp
    _ ≤ ∑ P ∈ IsDedekindDomain.primesOverFinset pℤ (𝓞 K), P.inertiaDeg ℤ := by
      refine Finset.sum_le_sum fun P hP ↦ ?_
      have hPm := (IsDedekindDomain.mem_primesOverFinset_iff (B := 𝓞 K)
        (span_primeNat_ne_bot p)).mp hP
      have : P.IsPrime := hPm.left
      have : P.LiesOver pℤ := hPm.right
      exact Nat.succ_le_of_lt (Ideal.inertiaDeg_pos P ℤ)
    _ ≤ Module.finrank ℚ K := sum_inertiaDeg_primesOver_le_finrank K p

private lemma summable_and_tsum_heightOne_le (K : Type*) [Field K] [NumberField K]
    {f : Nat.Primes → ℝ} (hf_nn : ∀ p, 0 ≤ f p) (hf_sum : Summable f) :
    Summable (fun P : HeightOneSpectrum (𝓞 K) ↦ f (heightOneUnderPrime K P)) ∧
      ∑' P : HeightOneSpectrum (𝓞 K), f (heightOneUnderPrime K P) ≤
        (Module.finrank ℚ K : ℝ) * ∑' p : Nat.Primes, f p := by
  let g : HeightOneSpectrum (𝓞 K) → ℝ := fun P ↦ f (heightOneUnderPrime K P)
  let e := Equiv.sigmaFiberEquiv (heightOneUnderPrime K)
  have hfin : ∀ p : Nat.Primes,
      Finite {P : HeightOneSpectrum (𝓞 K) // heightOneUnderPrime K P = p} :=
    fun p ↦ Finite.of_equiv _ (fiberHeightOneEquivPrimesOver K p).symm
  have hfib (p : Nat.Primes) :
      ∑' P : {P : HeightOneSpectrum (𝓞 K) // heightOneUnderPrime K P = p}, g P.val ≤
        (Module.finrank ℚ K : ℝ) * f p := by
    let : Fintype {P : HeightOneSpectrum (𝓞 K) // heightOneUnderPrime K P = p} :=
      Fintype.ofEquiv _ (fiberHeightOneEquivPrimesOver K p).symm
    rw [tsum_fintype]
    have hrew : ∀ P : {P : HeightOneSpectrum (𝓞 K) // heightOneUnderPrime K P = p},
        g P.val = f p := fun P ↦ congrArg f P.property
    simp_rw [hrew, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_congr (fiberHeightOneEquivPrimesOver K p), Fintype.card_coe]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_primesOver_le_finrank K p)) (hf_nn p)
  have hsig : Summable (g ∘ e) := (summable_sigma_of_nonneg fun _ ↦ hf_nn _).mpr
    ⟨fun _ ↦ Summable.of_finite,
      (hf_sum.mul_left _).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ hf_nn _) hfib⟩
  refine ⟨e.summable_iff.mp hsig, ?_⟩
  have hsig_eq := hsig.tsum_sigma' fun _ ↦ Summable.of_finite
  dsimp only [Function.comp_apply] at hsig_eq
  rw [← e.tsum_eq g, hsig_eq, ← tsum_mul_left]
  exact ((summable_sigma_of_nonneg fun _ ↦ hf_nn _).mp hsig).2.tsum_le_tsum hfib
    (hf_sum.mul_left _)

private lemma re_neg_log_one_sub_le_real_neg_log {z : ℂ} (hz : ‖z‖ < 1) :
    (-Complex.log (1 - z)).re ≤ -Real.log (1 - ‖z‖) := by
  rw [Complex.neg_re, Complex.log_re]
  exact neg_le_neg (Real.log_le_log (sub_pos.mpr hz) (by simpa using norm_sub_norm_le (1 : ℂ) z))

private lemma hasSum_neg_log_one_sub_prime_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun p : Nat.Primes ↦ -Real.log (1 - (p : ℝ) ^ (-σ))) ∧
      (riemannZeta (σ : ℂ)).re =
        Real.exp (∑' p : Nat.Primes, -Real.log (1 - (p : ℝ) ^ (-σ))) := by
  have hC := riemannZeta_eulerProduct_exp_log (s := (σ : ℂ)) (by simpa using hσ)
  have hr : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-σ)) :=
    Nat.Primes.summable_rpow.mpr (by linarith)
  have hsumC : Summable (fun p : Nat.Primes ↦ -Complex.log (1 - (p : ℂ) ^ (-(σ : ℂ)))) := by
    refine ((Complex.summable_ofReal.mpr hr).clog_one_sub.neg).congr fun p ↦ ?_
    have hpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hpos.le]
  have hterm (p : Nat.Primes) : -Complex.log (1 - (p : ℂ) ^ (-(σ : ℂ))) =
      ((-Real.log (1 - (p : ℝ) ^ (-σ)) : ℝ) : ℂ) := by
    have hpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hlt : (p : ℝ) ^ (-σ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr p.prop.one_lt) (by linarith)
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hpos.le,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_log (sub_pos.mpr hlt).le,
      Complex.ofReal_neg]
  refine ⟨(Complex.hasSum_re hsumC.hasSum).summable.congr fun p ↦ by simp [hterm p], ?_⟩
  rw [← hC]
  simp_rw [hterm, ← Complex.ofReal_tsum, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- **Rational-Zeta Convexity Domination**: for every number field `K` and `s : ℂ` with `1 < s.re`,
`‖NumberField.dedekindZeta K s‖ ≤ (riemannZeta s.re).re ^ Module.finrank ℚ K`. -/
theorem norm_dedekindZeta_le_riemannZeta_pow (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    ‖dedekindZeta K s‖ ≤ (riemannZeta (s.re : ℂ)).re ^ Module.finrank ℚ K := by
  have hsumC := summable_neg_log_one_sub_idealAbsNorm_cpow K hs
  have hsumRe : Summable (fun P : HeightOneSpectrum (𝓞 K) ↦
      (-Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))).re) :=
    (Complex.hasSum_re hsumC.hasSum).summable
  let f : Nat.Primes → ℝ := fun p ↦ -Real.log (1 - (p : ℝ) ^ (-s.re))
  have hf_nn : ∀ p, 0 ≤ f p := fun p ↦ neg_nonneg.mpr <| Real.log_nonpos
    (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr p.prop.one_lt)
      (by linarith))).le (sub_le_self _ (by positivity))
  have hbound_P : ∀ P : HeightOneSpectrum (𝓞 K),
      (-Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))).re ≤
        f (heightOneUnderPrime K P) := by
    intro P
    refine (re_neg_log_one_sub_le_real_neg_log (norm_idealPrime_cpow_lt_one P hs)).trans ?_
    have hP_pos : (0 : ℝ) < Ideal.absNorm P.asIdeal := by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm P).bot_lt
    let p := heightOneUnderPrime K P
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hnorm_P : ‖(Ideal.absNorm P.asIdeal : ℂ) ^ (-s)‖ =
        (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hP_pos, Complex.neg_re]
    have hle_norm : (p : ℕ) ≤ Ideal.absNorm P.asIdeal :=
      Nat.le_of_dvd (NumberField.HeightOneSpectrum.one_lt_absNorm P).bot_lt
        (Int.absNorm_under_dvd_absNorm P.asIdeal)
    have hrpow_le : (Ideal.absNorm P.asIdeal : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-s.re) := by
      rw [Real.rpow_neg hP_pos.le, Real.rpow_neg hp_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hp_pos _)
        (Real.rpow_le_rpow hp_pos.le (Nat.cast_le.mpr hle_norm) (by linarith))
    have hp_lt1 : (p : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr p.prop.one_lt) (by linarith)
    rw [hnorm_P, neg_le_neg_iff]
    exact Real.log_le_log (sub_pos.mpr hp_lt1) (sub_le_sub_left hrpow_le 1)
  obtain ⟨hsum_p, hrz⟩ := hasSum_neg_log_one_sub_prime_rpow hs
  obtain ⟨hsum_maj, hmaj⟩ := summable_and_tsum_heightOne_le K hf_nn hsum_p
  calc
    ‖dedekindZeta K s‖ = Real.exp (∑' P : HeightOneSpectrum (𝓞 K),
        (-Complex.log (1 - (Ideal.absNorm P.asIdeal : ℂ) ^ (-s))).re) := by
      rw [dedekindZeta_eq_exp_tsum_neg_log K hs, Complex.norm_exp, Complex.re_tsum hsumC]
    _ ≤ Real.exp ((Module.finrank ℚ K : ℝ) * ∑' p : Nat.Primes, f p) :=
      Real.exp_le_exp.mpr ((hsumRe.tsum_le_tsum hbound_P hsum_maj).trans hmaj)
    _ = (riemannZeta (s.re : ℂ)).re ^ Module.finrank ℚ K := by
      rw [Real.exp_natCast_mul, hrz]

private lemma hasSum_vonMangoldtIdeal_real (K : Type*) [Field K] [NumberField K]
    {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun I : Ideal (𝓞 K) ↦ vonMangoldtIdeal K I * (Ideal.absNorm I : ℝ) ^ (-σ))
      (-(deriv (dedekindZeta K) (σ : ℂ) / dedekindZeta K (σ : ℂ)).re) := by
  have hσC : 1 < (σ : ℂ).re := by simpa using hσ
  have hre := Complex.hasSum_re (summable_norm_vonMangoldtIdeal_mul_cpow K hσC).of_norm.hasSum
  rw [← neg_neg (∑' I, _), ← logDeriv_dedekindZeta_eq_neg_tsum_vonMangoldtIdeal K hσC,
    Complex.neg_re] at hre
  simpa using hre.congr_fun fun I ↦ by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
      ← Complex.ofReal_cpow (Nat.cast_nonneg _) (-σ), ← Complex.ofReal_mul, Complex.ofReal_re]

/-- **Real-Axis Majorization for `-ζ_K'/ζ_K`**: for `1 < s.re`,
`‖ζ_K'(s) / ζ_K(s)‖ ≤ -(ζ_K'(s.re) / ζ_K(s.re)).re` (`[Landau1903]`, Part II, § 1, eq. (53),
p. 667; extends the half-plane range beyond Landau's printed `(53)` range
`s = 1 + ε + it`, `t ≥ 10`, `γ/(2ρ log^9 t) ≤ ε ≤ 1` to all `Re(s) > 1`). -/
theorem norm_logDeriv_dedekindZeta_le_re (K : Type*) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    ‖deriv (dedekindZeta K) s / dedekindZeta K s‖ ≤
      -(deriv (dedekindZeta K) (s.re : ℂ) / dedekindZeta K (s.re : ℂ)).re := by
  rw [logDeriv_dedekindZeta_eq_neg_tsum_vonMangoldtIdeal K hs, norm_neg,
    ← (hasSum_vonMangoldtIdeal_real K hs).tsum_eq]
  refine (norm_tsum_le_tsum_norm (summable_norm_vonMangoldtIdeal_mul_cpow K hs)).trans_eq
    (tsum_congr fun I ↦ ?_)
  have hs_ne : (-s).re ≠ 0 := by
    rw [Complex.neg_re]
    linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vonMangoldtIdeal_nonneg K I),
    Complex.norm_natCast_cpow_of_re_ne_zero (Ideal.absNorm I) hs_ne, Complex.neg_re]

private lemma hasSum_vonMangoldt_rpow {σ : ℝ} (hσ : 1 < σ) :
    HasSum (fun n : ℕ ↦ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-σ))
      (-(deriv riemannZeta (σ : ℂ) / riemannZeta (σ : ℂ)).re) := by
  have hσC : 1 < (σ : ℂ).re := by simpa using hσ
  have hre := Complex.hasSum_re (ArithmeticFunction.LSeriesSummable_vonMangoldt hσC).LSeriesHasSum
  rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσC, neg_div] at hre
  simpa using hre.congr_fun fun n ↦ by
    by_cases hn : n = 0
    · subst hn; simp
    · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hpos.le,
        ← Complex.ofReal_div, Complex.ofReal_re, Real.rpow_neg hpos.le, div_eq_mul_inv]

/-- **Rational Logarithmic-Derivative Domination**: for every number field `K` and `s : ℂ` with
`1 < s.re`, `‖ζ_K'(s) / ζ_K(s)‖ ≤ -(ζ'(s.re) / ζ(s.re)).re * Module.finrank ℚ K`. -/
theorem norm_logDeriv_dedekindZeta_le_neg_logDeriv_riemannZeta_mul
    (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 1 < s.re) :
    ‖deriv (dedekindZeta K) s / dedekindZeta K s‖ ≤
      -(deriv riemannZeta (s.re : ℂ) / riemannZeta (s.re : ℂ)).re * Module.finrank ℚ K := by
  refine (norm_logDeriv_dedekindZeta_le_re K hs).trans ?_
  have hK := (hasSum_vonMangoldtIdeal_real K hs).tsum_fiberwise Ideal.absNorm
  have hQ := hasSum_vonMangoldt_rpow hs
  rw [← hK.tsum_eq, ← hQ.tsum_eq, mul_comm, ← tsum_mul_left]
  refine hK.summable.tsum_le_tsum (fun n ↦ ?_) (hQ.summable.mul_left _)
  let : Fintype {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  let : Fintype ((Ideal.absNorm : Ideal (𝓞 K) → ℕ) ⁻¹' {n}) :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  have heq :
      (∑ b : (Ideal.absNorm : Ideal (𝓞 K) → ℕ) ⁻¹' {n},
        vonMangoldtIdeal K b * (Ideal.absNorm (b : Ideal (𝓞 K)) : ℝ) ^ (-s.re)) =
      ∑ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
        vonMangoldtIdeal K I * (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s.re) :=
    Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl
  rw [tsum_fintype, heq]
  have hrew : ∀ I : {I : Ideal (𝓞 K) // Ideal.absNorm I = n},
      vonMangoldtIdeal K I * (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ^ (-s.re) =
        vonMangoldtIdeal K I * (n : ℝ) ^ (-s.re) := fun I ↦ by rw [I.property]
  simp_rw [hrew, ← Finset.sum_mul, ← mul_assoc]
  have hle := sum_vonMangoldtIdeal_fiber_le K n
  rw [tsum_fintype] at hle
  exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end Domination

section Examples

-- Non-vacuity check on prime-power vs composite ideals of `𝓞 ℚ`.
private example :
    let P2 : Ideal (𝓞 ℚ) := Ideal.span {(2 : 𝓞 ℚ)}
    let P6 : Ideal (𝓞 ℚ) := Ideal.span {(6 : 𝓞 ℚ)}
    Prime P2 ∧ vonMangoldtIdeal ℚ (P2 ^ 2) = Real.log 2 ∧ vonMangoldtIdeal ℚ P6 = 0 := by
  intro P2 P6
  have : (Ideal.span {(2 : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num : (2 : ℤ) ≠ 0)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by simpa using Nat.prime_two))
  have hP2_map : Ideal.map (Rat.ringOfIntegersEquiv.symm : ℤ →+* 𝓞 ℚ) (Ideal.span {(2 : ℤ)}) =
      P2 := by rw [Ideal.map_span]; simp [P2]
  have hP2_prime : P2.IsPrime :=
    hP2_map ▸ Ideal.map_isPrime_of_equiv Rat.ringOfIntegersEquiv.symm
  have hP2_bot : P2 ≠ ⊥ := fun h0 ↦ by
    have : (2 : 𝓞 ℚ) = 0 := Ideal.span_singleton_eq_bot.mp h0
    norm_num at this
  have hP2 : Prime P2 := Ideal.prime_of_isPrime hP2_bot hP2_prime
  refine ⟨hP2, ?_, ?_⟩
  · have hnorm : Ideal.absNorm P2 = 2 := by
      rw [Ideal.absNorm_span_singleton, show (2 : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) 2 from rfl,
        Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank ℚ, Module.finrank_self]
      norm_num
    rw [vonMangoldtIdeal_pow_of_prime ℚ hP2 (by norm_num), hnorm]
    norm_num
  · rw [vonMangoldtIdeal_eq_zero_iff]
    rintro ⟨Q, k, hQ, hk, hQk⟩
    have hnorm6 : Ideal.absNorm P6 = 6 := by
      rw [Ideal.absNorm_span_singleton, show (6 : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) 6 from rfl,
        Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank ℚ, Module.finrank_self]
      norm_num
    obtain ⟨q, hq, _, hnorm_pow, _, _⟩ := exists_underPrime_absNorm_pow (K := ℚ) (k := k) hQ
    have hq6 : q ^ (Q.inertiaDeg ℤ * k) = 6 := by rw [← hnorm_pow, hQk, hnorm6]
    have h2 : 2 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
      (Nat.prime_two.dvd_of_dvd_pow (by rw [hq6]; norm_num))
    have h3 : 3 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
      (Nat.prime_three.dvd_of_dvd_pow (by rw [hq6]; norm_num))
    omega

end Examples

end Cslib.ForMathlib.NumberTheory.DedekindZeta
