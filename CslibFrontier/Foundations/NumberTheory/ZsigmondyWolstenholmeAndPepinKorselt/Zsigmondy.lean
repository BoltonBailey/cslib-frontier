/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.NatLog
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lifting the Exponent, Zsigmondy–Bang, and Infinitude of Primes `p ≡ 1 [MOD n]`

Strictly computable (`0` `noncomputable` public declarations), zero-`Real`, and zero-`Complex`
formalization of Lifting the Exponent (LTE) and Zsigmondy–Bang's primitive prime divisor theorems:

* `lte_odd_prime_sub`, `lte_odd_prime_add`, `lte_two_odd`, `lte_two_even`: complete finite
  `padicValInt` LTE corollaries derived from `Mathlib.NumberTheory.Multiplicity`.
* `IsPrimitivePrimeDivisor`, `IsAddPrimitivePrimeDivisor`, `zsigmondy_sub_iff`, and
  `zsigmondy_add_iff`: complete subtractive and additive Zsigmondy–Bang `iff` theorems proved via
  a pure-`ℕ` squarefree Möbius cyclotomic engine without `Real` or `Complex`.
* `exists_prime_ge_and_modEq_one`: elementary infinitude of primes `p ≡ 1 [MOD n]` for every
  `n ≥ 1`.

## Main definitions

* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.IsPrimitivePrimeDivisor`: primitive prime divisor
  of `a ^ n - b ^ n`.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.IsAddPrimitivePrimeDivisor`: primitive prime
  divisor of `a ^ n + b ^ n`.

## Main results

* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.lte_odd_prime_sub`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.lte_odd_prime_add`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.lte_two_odd`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.lte_two_even`: finite Lifting-the-Exponent
  corollaries for odd primes and `p = 2`.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.zsigmondy_sub_iff`,
  `Cslib.NumberTheory.ZsigmondyAndWolstenholme.zsigmondy_add_iff`: complete Zsigmondy–Bang `iff`
  characterizations.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.exists_prime_ge_and_modEq_one`: infinitude of
  primes congruent to `1` modulo `n`.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.NumberTheory.ZsigmondyAndWolstenholme

open scoped BigOperators

/-! ### Lifting the Exponent (LTE) -/

private theorem emultiplicity_eq_padicValInt {p : ℕ} (hp : p.Prime) {z : ℤ} (hz : z ≠ 0) :
    emultiplicity (p : ℤ) z = (padicValInt p z : ℕ∞) := by
  have hfin : FiniteMultiplicity (p : ℤ) z :=
    Int.finiteMultiplicity_iff.mpr ⟨by exact_mod_cast hp.ne_one, hz⟩
  rw [padicValInt.of_ne_one_ne_zero]
  exact hfin.emultiplicity_eq_multiplicity

private theorem emultiplicity_two_eq_padicValInt {z : ℤ} (hz : z ≠ 0) :
    emultiplicity (2 : ℤ) z = (padicValInt 2 z : ℕ∞) :=
  emultiplicity_eq_padicValInt Nat.prime_two hz

private theorem emultiplicity_eq_padicValNat {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    emultiplicity p n = (padicValNat p n : ℕ∞) := by
  rw [Nat.padicValNat_def, multiplicity_eq_emultiplicity_of_ne_one hp.ne_one hn]

private theorem padicValInt_eq_of_emultiplicity {p k : ℕ} {z : ℤ} (hp : p.Prime)
    (h : emultiplicity (p : ℤ) z = (k : ℕ∞)) : padicValInt p z = k := by
  have hne : z ≠ 0 := fun h0 => by
    rw [h0, emultiplicity_zero_right] at h
    exact ENat.top_ne_natCast _ h
  rw [emultiplicity_eq_padicValInt hp hne] at h
  exact Nat.cast_inj.mp h

/-- **Lifting the Exponent (LTE) for odd primes (`a^n - b^n`)**, finite `padicValInt` form
derived from `Int.emultiplicity_pow_sub_pow` (`Mathlib.NumberTheory.Multiplicity`). -/
theorem lte_odd_prime_sub {p n : ℕ} {a b : ℤ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 1 ≤ n) (hab : a ≠ b) (hdvd : (p : ℤ) ∣ a - b) (ha : ¬ (p : ℤ) ∣ a) :
    padicValInt p (a ^ n - b ^ n) = padicValInt p (a - b) + padicValNat p n := by
  have h := Int.emultiplicity_pow_sub_pow hp (hp.odd_of_ne_two hp2) hdvd ha n
  rw [emultiplicity_eq_padicValInt hp (sub_ne_zero.mpr hab),
    emultiplicity_eq_padicValNat hp (by omega), ← Nat.cast_add] at h
  exact padicValInt_eq_of_emultiplicity hp h

/-- **Lifting the Exponent (LTE) for odd primes and odd-exponent `a^n + b^n`**, derived from
`Int.emultiplicity_pow_add_pow` (`Mathlib.NumberTheory.Multiplicity`). -/
theorem lte_odd_prime_add {p n : ℕ} {a b : ℤ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : Odd n) (hab : a ≠ -b) (hdvd : (p : ℤ) ∣ a + b) (ha : ¬ (p : ℤ) ∣ a) :
    padicValInt p (a ^ n + b ^ n) = padicValInt p (a + b) + padicValNat p n := by
  have h := Int.emultiplicity_pow_add_pow hp (hp.odd_of_ne_two hp2) hdvd ha hn
  rw [emultiplicity_eq_padicValInt hp (show a + b ≠ 0 by omega),
    emultiplicity_eq_padicValNat hp (Odd.pos hn).ne', ← Nat.cast_add] at h
  exact padicValInt_eq_of_emultiplicity hp h

/-- **Lifting the Exponent (LTE) for `p = 2` and odd exponent `n`**, derived from
`emultiplicity_pow_sub_pow_of_prime` (`Mathlib.NumberTheory.Multiplicity`). -/
theorem lte_two_odd {n : ℕ} {a b : ℤ} (hn : Odd n) (hab : a ≠ b)
    (ha : ¬ (2 : ℤ) ∣ a) (hb : ¬ (2 : ℤ) ∣ b) :
    padicValInt 2 (a ^ n - b ^ n) = padicValInt 2 (a - b) := by
  have h2_not_dvd : ¬ (2 : ℤ) ∣ (n : ℤ) := by
    obtain ⟨k, rfl⟩ := hn
    omega
  have h := emultiplicity_pow_sub_pow_of_prime Int.prime_two (by omega : (2 : ℤ) ∣ a - b) ha
    h2_not_dvd
  rw [emultiplicity_two_eq_padicValInt (sub_ne_zero.mpr hab)] at h
  exact padicValInt_eq_of_emultiplicity Nat.prime_two h

/-- **Lifting the Exponent (LTE) for `p = 2` and even exponent `n ≥ 1`**, derived from
`Int.two_pow_sub_pow` (`Mathlib.NumberTheory.Multiplicity`). -/
theorem lte_two_even {n : ℕ} {a b : ℤ} (hn1 : 1 ≤ n) (hne : Even n)
    (hab : a ≠ b) (hanb : a ≠ -b) (ha : ¬ (2 : ℤ) ∣ a) (hb : ¬ (2 : ℤ) ∣ b) :
    padicValInt 2 (a ^ n - b ^ n) =
      padicValInt 2 (a - b) + padicValInt 2 (a + b) + padicValNat 2 n - 1 := by
  have h := Int.two_pow_sub_pow (by omega : (2 : ℤ) ∣ a - b) ha hne
  have hn_em : emultiplicity (2 : ℤ) (n : ℤ) = (padicValNat 2 n : ℕ∞) := by
    change emultiplicity ((2 : ℕ) : ℤ) (n : ℤ) = _
    rw [Int.natCast_emultiplicity, emultiplicity_eq_padicValNat Nat.prime_two (by omega)]
  rw [emultiplicity_two_eq_padicValInt (show a + b ≠ 0 by omega),
    emultiplicity_two_eq_padicValInt (sub_ne_zero.mpr hab),
    hn_em, ← Nat.cast_add, ← Nat.cast_add] at h
  have hne_lhs : a ^ n - b ^ n ≠ 0 := fun h0 => by
    rw [h0, emultiplicity_zero_right, top_add] at h
    exact ENat.top_ne_natCast _ h
  rw [emultiplicity_two_eq_padicValInt hne_lhs, ← Nat.cast_one, ← Nat.cast_add] at h
  have hnat := Nat.cast_inj.mp h
  omega

/-- `p` is a primitive prime divisor of `a ^ n - b ^ n` (intended for `b < a`, since `a ≤ b`
gives `a ^ k - b ^ k = 0` in `ℕ`). -/
@[expose] def IsPrimitivePrimeDivisor (a b n p : ℕ) : Prop :=
  p.Prime ∧ p ∣ a ^ n - b ^ n ∧ ∀ k : ℕ, 1 ≤ k → k < n → ¬ p ∣ a ^ k - b ^ k

/-- `p` is a primitive prime divisor of `a ^ n + b ^ n`. -/
@[expose] def IsAddPrimitivePrimeDivisor (a b n p : ℕ) : Prop :=
  p.Prime ∧ p ∣ a ^ n + b ^ n ∧ ∀ k : ℕ, 1 ≤ k → k < n → ¬ p ∣ a ^ k + b ^ k

/-! ### Pure-`ℕ` Squarefree Möbius Cyclotomic Engine -/

private def phiNum (n a b : ℕ) : ℕ :=
  ∏ T ∈ n.primeFactors.powerset.filter (fun T => Even T.card),
    (a ^ (n / ∏ q ∈ T, q) - b ^ (n / ∏ q ∈ T, q))

private def phiDen (n a b : ℕ) : ℕ :=
  ∏ T ∈ n.primeFactors.powerset.filter (fun T => Odd T.card),
    (a ^ (n / ∏ q ∈ T, q) - b ^ (n / ∏ q ∈ T, q))

private theorem minFac_mem_primeFactors {m : ℕ} (hm : 2 ≤ m) : m.minFac ∈ m.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m, by omega⟩

private theorem prod_subset_primeFactors_dvd {m : ℕ} {T : Finset ℕ} (hT : T ⊆ m.primeFactors) :
    (∏ q ∈ T, q) ∣ m :=
  dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hT) (Nat.prod_primeFactors_dvd m)

private theorem primeFactors_prod_div_pos {m : ℕ} (hm : 0 < m) {T : Finset ℕ}
    (hT : T ⊆ m.primeFactors) : 0 < m / ∏ q ∈ T, q :=
  Nat.div_pos (Nat.le_of_dvd hm (prod_subset_primeFactors_dvd hT))
    (Finset.prod_pos fun _ hq => (Nat.prime_of_mem_primeFactors (hT hq)).pos)

private theorem primeFactors_eq_singleton_of_forall {m p : ℕ} (hm : 2 ≤ m)
    (h : ∀ q ∈ m.primeFactors, q = p) : m.primeFactors = {p} := by
  ext q
  simp only [Finset.mem_singleton]
  refine ⟨h q, ?_⟩
  rintro rfl
  have hmin := minFac_mem_primeFactors hm
  rwa [h m.minFac hmin] at hmin

private theorem eq_prime_pow_of_primeFactors_eq_singleton {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (hpf : m.primeFactors = {p}) : m = p ^ multiplicity p m ∧ 1 ≤ multiplicity p m := by
  have hm_eq : m = p ^ multiplicity p m := by
    have h1 := Nat.prod_factorization_pow_eq_self (by omega : m ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton] at h1
    simpa [Nat.factorization_def m hp] using h1.symm
  refine ⟨hm_eq, ?_⟩
  by_contra h0
  rw [show multiplicity p m = 0 by omega, pow_zero] at hm_eq
  omega

private theorem powerset_singleton_filter_parity (p : ℕ) :
    ({p} : Finset ℕ).powerset.filter (fun T => Even T.card) = {∅} ∧
    ({p} : Finset ℕ).powerset.filter (fun T => Odd T.card) = {{p}} := by
  constructor <;> ext T <;>
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_singleton_iff,
      Finset.mem_singleton]
  · exact ⟨fun ⟨h, hev⟩ => h.elim id fun hT => by simp [hT] at hev,
      fun hT => ⟨Or.inl hT, by simp [hT]⟩⟩
  · exact ⟨fun ⟨h, hodd⟩ => h.elim (fun hT => by simp [hT] at hodd) id,
      fun hT => ⟨Or.inr hT, by simp [hT]⟩⟩

private theorem powerset_insert_filter {s : Finset ℕ} {P : ℕ} (hP : P ∉ s)
    (Pred Qred : Finset ℕ → Prop) [DecidablePred Pred] [DecidablePred Qred]
    (hflip : ∀ U ∈ s.powerset, Pred (insert P U) ↔ Qred U) :
    (insert P s).powerset.filter Pred =
      s.powerset.filter Pred ∪ (s.powerset.filter Qred).image (insert P) ∧
    Disjoint (s.powerset.filter Pred) ((s.powerset.filter Qred).image (insert P)) ∧
    Set.InjOn (insert P) (s.powerset.filter Qred : Set (Finset ℕ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.powerset_insert]
    ext T
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hT | ⟨U, hU, rfl⟩, hPr⟩
      · exact Or.inl ⟨hT, hPr⟩
      · exact Or.inr ⟨U, ⟨hU, (hflip U hU).mp hPr⟩, rfl⟩
    · rintro (⟨hT, hPr⟩ | ⟨U, ⟨hU, hQ⟩, rfl⟩)
      · exact ⟨Or.inl hT, hPr⟩
      · exact ⟨Or.inr ⟨U, hU, rfl⟩, (hflip U hU).mpr hQ⟩
  · rw [Finset.disjoint_left]
    intro T hT1 hT2
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
    exact hP (Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).1 (Finset.mem_insert_self P U))
  · intro U₁ hU₁ U₂ hU₂ heq
    have h1 : P ∉ U₁ := fun h => hP (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₁).1 h)
    have h2 : P ∉ U₂ := fun h => hP (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₂).1 h)
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (·.erase P) heq

private theorem sum_powerset_even_eq_odd_of_mem {s : Finset ℕ} {q₀ : ℕ} (hq₀ : q₀ ∈ s)
    (f : Finset ℕ → ℕ) (hf : ∀ U ∈ (s.erase q₀).powerset, f (insert q₀ U) = f U) :
    ∑ T ∈ s.powerset.filter (fun T => Even T.card), f T =
      ∑ T ∈ s.powerset.filter (fun T => Odd T.card), f T := by
  let s' := s.erase q₀
  have hnot : q₀ ∉ s' := Finset.notMem_erase q₀ s
  have hflipE : ∀ U ∈ s'.powerset, Even (insert q₀ U).card ↔ Odd U.card := fun U hU => by
    rw [Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_powerset.mp hU h)),
      Nat.even_iff, Nat.odd_iff]
    omega
  have hflipO : ∀ U ∈ s'.powerset, Odd (insert q₀ U).card ↔ Even U.card := fun U hU => by
    rw [Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_powerset.mp hU h)),
      Nat.odd_iff, Nat.even_iff]
    omega
  obtain ⟨hE_eq, hE_disj, hE_inj⟩ :=
    powerset_insert_filter hnot (fun T => Even T.card) (fun T => Odd T.card) hflipE
  obtain ⟨hO_eq, hO_disj, hO_inj⟩ :=
    powerset_insert_filter hnot (fun T => Odd T.card) (fun T => Even T.card) hflipO
  rw [← Finset.insert_erase hq₀, hE_eq, hO_eq, Finset.sum_union hE_disj, Finset.sum_union hO_disj,
    Finset.sum_image hE_inj, Finset.sum_image hO_inj,
    Finset.sum_congr rfl fun U hU => hf U (Finset.mem_filter.mp hU).1,
    Finset.sum_congr rfl fun U hU => hf U (Finset.mem_filter.mp hU).1, add_comm]

private theorem card_powerset_filter_odd {s : Finset ℕ} (hs : s.Nonempty) :
    (s.powerset.filter fun T => Odd T.card).card = 2 ^ (s.card - 1) := by
  obtain ⟨q₀, hq₀⟩ := hs
  have hbij : (s.powerset.filter fun T => Even T.card).card =
      (s.powerset.filter fun T => Odd T.card).card := by
    simpa using sum_powerset_even_eq_odd_of_mem hq₀ (fun _ => 1) (fun _ _ => rfl)
  have htot := Finset.card_filter_add_card_filter_not (s := s.powerset) (p := fun T => Even T.card)
  simp only [Nat.not_even_iff_odd, Finset.card_powerset] at htot
  have hpow : 2 ^ s.card = 2 * 2 ^ (s.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (Finset.card_pos.mpr ⟨q₀, hq₀⟩), pow_succ, mul_comm]
  omega

private theorem multiplicity_finset_prod {ι : Type*} (p : ℕ) (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    multiplicity p (∏ i ∈ s, f i) = ∑ i ∈ s, multiplicity p (f i) := by
  simp only [← Nat.factorization_def _ hp]
  exact Nat.factorization_prod_apply hf

private theorem two_pow_le_totient {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (m.primeFactors.card - 1) ≤ m.totient := by
  rw [Nat.totient_eq_prod_factorization (by omega : m ≠ 0), Finsupp.prod, Nat.support_factorization]
  refine le_trans ?_ (Finset.prod_le_prod fun p hp => ?_ :
    ∏ p ∈ m.primeFactors, (if p = 2 then 1 else 2) ≤ _)
  · by_cases h2 : 2 ∈ m.primeFactors
    · rw [← Finset.mul_prod_erase _ _ h2, ite_eq_left rfl, one_mul,
        Finset.prod_congr rfl fun p hp => ite_eq_right (Finset.mem_erase.mp hp).1,
        Finset.prod_const, Finset.card_erase_of_mem h2]
    · rw [Finset.prod_congr rfl fun p hp => ite_eq_right (fun h : p = 2 => h2 (h ▸ hp)),
        Finset.prod_const]
      exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpow1 : 1 ≤ p ^ (m.factorization p - 1) := Nat.one_le_pow _ _ hpp.pos
    split_ifs with hp2
    · subst hp2
      simp [hpow1]
    · have : 2 ≤ p - 1 := by
        have := hpp.two_le
        omega
      simpa using Nat.mul_le_mul hpow1 this

private theorem mobius_sum_totient (m : ℕ) :
    (∑ T ∈ m.primeFactors.powerset.filter (fun T => Even T.card), m / ∏ q ∈ T, q) =
      m.totient + ∑ T ∈ m.primeFactors.powerset.filter (fun T => Odd T.card), m / ∏ q ∈ T, q := by
  let s := m.primeFactors
  have hZ : ∑ T ∈ s.powerset, (-1 : ℤ) ^ T.card * ((m / ∏ q ∈ T, q : ℕ) : ℤ) =
      (m.totient : ℤ) := by
    have htotZ : (m.totient : ℤ) =
        ((m / ∏ q ∈ s, q : ℕ) : ℤ) * ∏ q ∈ s, ((-1 : ℤ) + (q : ℤ)) := by
      rw [Nat.totient_eq_div_primeFactors_mul m, Nat.cast_mul, Nat.cast_prod]
      congr 1
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hq).pos, Nat.cast_one]
      ring
    rw [htotZ, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hsub : T ⊆ s := Finset.mem_powerset.mp hT
    have hdiv_eq : (m / ∏ q ∈ s, q) * ∏ q ∈ s \ T, q = m / ∏ q ∈ T, q := by
      apply Nat.eq_of_mul_eq_mul_left
        (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (hsub hq)).pos)
      calc (∏ q ∈ T, q) * ((m / ∏ q ∈ s, q) * ∏ q ∈ s \ T, q)
          = (∏ q ∈ s, q) * (m / ∏ q ∈ s, q) := by
              rw [← Finset.prod_sdiff hsub]
              ring
        _ = m := Nat.mul_div_cancel' (Nat.prod_primeFactors_dvd m)
        _ = (∏ q ∈ T, q) * (m / ∏ q ∈ T, q) :=
            (Nat.mul_div_cancel' (prod_subset_primeFactors_dvd hsub)).symm
    rw [Finset.prod_const, mul_left_comm, ← Nat.cast_prod, ← Nat.cast_mul, hdiv_eq]
  rw [← Finset.sum_filter_add_sum_filter_not s.powerset (fun T => Even T.card)] at hZ
  simp only [Nat.not_even_iff_odd] at hZ
  have hEvenZ : ∑ T ∈ s.powerset.filter (fun T => Even T.card),
        (-1 : ℤ) ^ T.card * ((m / ∏ q ∈ T, q : ℕ) : ℤ) =
      ((∑ T ∈ s.powerset.filter (fun T => Even T.card), m / ∏ q ∈ T, q : ℕ) : ℤ) :=
    (Finset.sum_congr rfl fun _ hT => by
      rw [Even.neg_one_pow (Finset.mem_filter.mp hT).2, one_mul]).trans (Nat.cast_sum _ _).symm
  have hOddZ : ∑ T ∈ s.powerset.filter (fun T => Odd T.card),
        (-1 : ℤ) ^ T.card * ((m / ∏ q ∈ T, q : ℕ) : ℤ) =
      -((∑ T ∈ s.powerset.filter (fun T => Odd T.card), m / ∏ q ∈ T, q : ℕ) : ℤ) :=
    (Finset.sum_congr rfl fun _ hT => by
      rw [Odd.neg_one_pow (Finset.mem_filter.mp hT).2, neg_one_mul]).trans
        (by rw [Finset.sum_neg_distrib, Nat.cast_sum])
  rw [hEvenZ, hOddZ] at hZ
  dsimp only [s] at hZ
  omega

private theorem phiNum_phiDen_reduce_prime_pow {a b n P r m : ℕ}
    (hP : P.Prime) (hr1 : 1 ≤ r) (hm1 : 1 ≤ m) (hnm : n = P ^ r * m) :
    phiNum n a b = phiNum (P * m) (a ^ (P ^ (r - 1))) (b ^ (P ^ (r - 1))) ∧
    phiDen n a b = phiDen (P * m) (a ^ (P ^ (r - 1))) (b ^ (P ^ (r - 1))) := by
  have hpf_eq : n.primeFactors = (P * m).primeFactors := by
    rw [hnm, Nat.primeFactors_mul (pow_ne_zero r hP.ne_zero) (by omega),
      Nat.primeFactors_mul hP.ne_zero (by omega), Nat.primeFactors_pow P (by omega)]
  have hnr : n = P ^ (r - 1) * (P * m) := by
    rw [hnm]
    conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ]
    ring
  have hred : ∀ (Pred : Finset ℕ → Prop) [DecidablePred Pred],
      ∏ T ∈ n.primeFactors.powerset.filter Pred, (a ^ (n / ∏ q ∈ T, q) - b ^ (n / ∏ q ∈ T, q)) =
      ∏ T ∈ (P * m).primeFactors.powerset.filter Pred,
        ((a ^ (P ^ (r - 1))) ^ (P * m / ∏ q ∈ T, q) -
          (b ^ (P ^ (r - 1))) ^ (P * m / ∏ q ∈ T, q)) := fun Pred _ => by
    rw [hpf_eq]
    refine Finset.prod_congr rfl fun T hT => ?_
    rw [hnr, Nat.mul_div_assoc _
      (prod_subset_primeFactors_dvd (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)),
      pow_mul, pow_mul]
  exact ⟨hred _, hred _⟩

private theorem prime_mul_sub_lt_pow_sub_pow {A B P : ℕ} (hB : 1 ≤ B) (hBA : B < A)
    (hP : P.Prime) (hcase : P = 2 → 4 ≤ A) :
    P * (A - B) < A ^ P - B ^ P := by
  have hsumZ : ((A ^ P - B ^ P : ℕ) : ℤ) =
      ((A - B : ℕ) : ℤ) * ∑ i ∈ Finset.range P, (A : ℤ) ^ i * (B : ℤ) ^ (P - 1 - i) := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left hBA.le P), Nat.cast_pow, Nat.cast_pow,
      Nat.cast_sub hBA.le, mul_comm]
    exact (geom_sum₂_mul (A : ℤ) (B : ℤ) P).symm
  suffices hsum_gt : (P : ℤ) < ∑ i ∈ Finset.range P, (A : ℤ) ^ i * (B : ℤ) ^ (P - 1 - i) by
    have hmulZ : (P : ℤ) * ((A - B : ℕ) : ℤ) < ((A ^ P - B ^ P : ℕ) : ℤ) := by
      rw [hsumZ, mul_comm ((A - B : ℕ) : ℤ)]
      exact mul_lt_mul_of_pos_right hsum_gt (by omega)
    exact_mod_cast hmulZ
  by_cases hP2 : P = 2
  · have hA4 : 4 ≤ A := hcase hP2
    subst hP2
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one, one_mul, mul_one, Nat.reduceSub, Nat.sub_self]
    omega
  · have hP3 : 3 ≤ P := by
      have := hP.two_le
      omega
    have hsum_ge : (∑ i ∈ Finset.range P, (2 : ℤ) ^ i) ≤
        ∑ i ∈ Finset.range P, (A : ℤ) ^ i * (B : ℤ) ^ (P - 1 - i) :=
      Finset.sum_le_sum fun i _ => by
        have h1 : (2 : ℤ) ^ i ≤ (A : ℤ) ^ i := by
          exact_mod_cast Nat.pow_le_pow_left (show 2 ≤ A by omega) i
        have h2 : (1 : ℤ) ≤ (B : ℤ) ^ (P - 1 - i) := by
          exact_mod_cast Nat.one_le_pow (P - 1 - i) B (by omega)
        nlinarith [pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) i]
    have hgeom : (∑ i ∈ Finset.range P, (2 : ℤ) ^ i) = (2 : ℤ) ^ P - 1 := by
      linarith [geom_sum_mul (2 : ℤ) P]
    have h2P : P + 1 < 2 ^ P := by
      have := Nat.two_mul_lt_two_pow hP3
      omega
    have h2PZ : (P : ℤ) + 1 < (2 : ℤ) ^ P := by exact_mod_cast h2P
    linarith

private theorem pow_mul_sub_lt_pow_mul_sub {A B P d : ℕ} (hB : 1 ≤ B) (hBA : B < A)
    (hP : 2 ≤ P) (hd : 1 ≤ d) :
    A ^ ((P - 1) * d) * (A ^ d - B ^ d) < A ^ (P * d) - B ^ (P * d) := by
  have hexp : (P - 1) * d + d = P * d := by
    calc (P - 1) * d + d = ((P - 1) + 1) * d := by ring
      _ = P * d := by rw [Nat.sub_add_cancel (by omega)]
  have h1 : A ^ ((P - 1) * d) * (A ^ d - B ^ d) + A ^ ((P - 1) * d) * B ^ d = A ^ (P * d) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.pow_le_pow_left hBA.le d), ← pow_add, hexp]
  have h3 : B ^ (P * d) < A ^ ((P - 1) * d) * B ^ d := by
    rw [← hexp, pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hBA (mul_pos (by omega) hd).ne')
      (Nat.pow_pos hB)
  omega

private theorem pow_le_mul_pow_sub_pow {A B d : ℕ} (hBA : B < A) (hd : 1 ≤ d) :
    A ^ d ≤ A * (A ^ d - B ^ d) := by
  have hAk : A ^ d = A * A ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ, mul_comm]
  have hBd : B ^ d ≤ (A - 1) * A ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ, mul_comm]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hBA.le (d - 1))
  have hA_mul : A * B ^ d ≤ (A - 1) * A ^ d := by
    calc A * B ^ d ≤ A * ((A - 1) * A ^ (d - 1)) := Nat.mul_le_mul_left A hBd
      _ = (A - 1) * (A * A ^ (d - 1)) := by ring
      _ = (A - 1) * A ^ d := by rw [← hAk]
  have hsub_id : (A - 1) * A ^ d + A ^ d = A * A ^ d := by
    calc (A - 1) * A ^ d + A ^ d = ((A - 1) + 1) * A ^ d := by ring
      _ = A * A ^ d := by rw [Nat.sub_add_cancel (by omega)]
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem maxPrimeFac_three_le_pow_excess {a b n r m : ℕ} (hb : 1 ≤ b) (hba : b < a)
    (hnot6 : (a, b, n) ≠ (2, 1, 6)) (hP_max : ∀ q ∈ n.primeFactors, q ≤ 3)
    (hr1 : 1 ≤ r) (hm2 : 2 ≤ m) (hm_eq : n = 3 ^ r * m) (hndvd : ¬ 3 ∣ m) :
    3 ≤ (a ^ (3 ^ (r - 1))) ^ (2 * m.totient - 2 ^ (m.primeFactors.card - 1)) := by
  let A := a ^ (3 ^ (r - 1))
  have hA2 : 2 ≤ A := le_trans (by omega) (Nat.le_self_pow (pow_ne_zero _ (by decide)) a)
  have hm_primes : m.primeFactors = {2} :=
    primeFactors_eq_singleton_of_forall hm2 fun q hq => by
      have hqp := Nat.prime_of_mem_primeFactors hq
      have := hP_max q (Nat.primeFactors_mono ⟨3 ^ r, by rw [hm_eq, mul_comm]⟩
        (hm_eq ▸ mul_ne_zero (pow_ne_zero _ (by decide)) (by omega)) hq)
      have hne3 : q ≠ 3 := fun h => hndvd (h ▸ Nat.dvd_of_mem_primeFactors hq)
      have := hqp.two_le
      omega
  obtain ⟨hm_pow, hs1⟩ := eq_prime_pow_of_primeFactors_eq_singleton hm2 Nat.prime_two hm_primes
  set s := multiplicity 2 m
  have htot_m : m.totient = 2 ^ (s - 1) := by
    rw [hm_pow, Nat.totient_prime_pow Nat.prime_two hs1]
    simp
  rw [htot_m, hm_primes, Finset.card_singleton]
  by_cases hs2 : 2 ≤ s
  · have : 2 ≤ 2 ^ (s - 1) := by nat_log
    have : 2 ^ 1 ≤ A := hA2
    have : 3 ≤ 2 * 2 ^ (s - 1) - 2 ^ (1 - 1) := by omega
    change 3 ≤ A ^ (2 * 2 ^ (s - 1) - 2 ^ (1 - 1))
    nat_log
  · have hs1' : s = 1 := by omega
    have hm_eq2 : m = 2 := by rw [hm_pow, hs1', pow_one]
    rw [hs1']
    change 3 ≤ A ^ (2 * 2 ^ (1 - 1) - 2 ^ (1 - 1))
    rw [show 2 * 2 ^ (1 - 1) - 2 ^ (1 - 1) = 1 by decide, pow_one]
    by_contra hlt3
    have hr_eq1 : r = 1 := by
      by_contra hrne
      have h3le : 3 ≤ 3 ^ (r - 1) := by nat_log
      have h8 : 8 ≤ A := le_trans (show 2 ^ 3 ≤ 2 ^ (3 ^ (r - 1)) from
        Nat.pow_le_pow_right (by decide) h3le) (Nat.pow_le_pow_left (by omega) _)
      omega
    have ha2 : a = 2 := by
      dsimp only [A] at hlt3
      rw [hr_eq1, Nat.sub_self, pow_zero, pow_one] at hlt3
      omega
    have hb1 : b = 1 := by omega
    have hn6 : n = 6 := by simp [hm_eq, hr_eq1, hm_eq2]
    exact hnot6 (by simp [ha2, hb1, hn6])

private theorem maxPrimeFac_le_pow_excess {a b n P r m : ℕ} (hb : 1 ≤ b) (hba : b < a)
    (hnot6 : (a, b, n) ≠ (2, 1, 6)) (hP_prime : P.Prime) (hP3 : 3 ≤ P)
    (hP_max : ∀ q ∈ n.primeFactors, q ≤ P) (hr1 : 1 ≤ r) (hm2 : 2 ≤ m)
    (hm_eq : n = P ^ r * m) (hndvd : ¬ P ∣ m) :
    P ≤ (a ^ (P ^ (r - 1))) ^ ((P - 1) * m.totient - 2 ^ (m.primeFactors.card - 1)) := by
  by_cases hP5 : 5 ≤ P
  · have hA2 : 2 ≤ a ^ (P ^ (r - 1)) :=
      le_trans (by omega) (Nat.le_self_pow (pow_ne_zero _ hP_prime.ne_zero) a)
    have hE_ge : P - 2 ≤ (P - 1) * m.totient - 2 ^ (m.primeFactors.card - 1) := by
      have h1 := two_pow_le_totient hm2
      have h2 : 1 ≤ m.totient := Nat.totient_pos.mpr (by omega)
      have h3 : (P - 2) * m.totient + m.totient = (P - 1) * m.totient := by
        calc (P - 2) * m.totient + m.totient = ((P - 2) + 1) * m.totient := by ring
          _ = (P - 1) * m.totient := by rw [show P - 2 + 1 = P - 1 by omega]
      have h4 : P - 2 ≤ (P - 2) * m.totient := Nat.le_mul_of_pos_right _ h2
      omega
    have hP_le : P ≤ 2 ^ (P - 2) :=
      (Nat.sub_add_cancel (by omega : 2 ≤ P)) ▸ Nat.add_two_le_two_pow (by omega : 2 ≤ P - 2)
    exact le_trans hP_le
      (le_trans (Nat.pow_le_pow_right (by decide) hE_ge) (Nat.pow_le_pow_left hA2 _))
  · have hP_eq3 : P = 3 := by
      have := hP_prime.eq_two_or_odd
      omega
    subst hP_eq3
    exact maxPrimeFac_three_le_pow_excess hb hba hnot6 hP_max hr1 hm2 hm_eq hndvd

private theorem phiNum_phiDen_split_mul {A B P m : ℕ} (hP : P.Prime) (hm : 2 ≤ m)
    (hndvd : ¬ P ∣ m) :
    let dT (T : Finset ℕ) : ℕ := m / (∏ q ∈ T, q)
    phiNum (P * m) A B =
      (∏ T ∈ m.primeFactors.powerset.filter (fun T => Even T.card),
        (A ^ (P * dT T) - B ^ (P * dT T))) *
      (∏ T ∈ m.primeFactors.powerset.filter (fun T => Odd T.card), (A ^ dT T - B ^ dT T)) ∧
    phiDen (P * m) A B =
      (∏ T ∈ m.primeFactors.powerset.filter (fun T => Odd T.card),
        (A ^ (P * dT T) - B ^ (P * dT T))) *
      (∏ T ∈ m.primeFactors.powerset.filter (fun T => Even T.card), (A ^ dT T - B ^ dT T)) := by
  intro dT
  have hP_not_m : P ∉ m.primeFactors := fun h => hndvd (Nat.dvd_of_mem_primeFactors h)
  have hpf_Pm : (P * m).primeFactors = insert P m.primeFactors := by
    rw [Nat.primeFactors_mul hP.ne_zero (by omega), hP.primeFactors, Finset.singleton_union]
  have hsplit : ∀ (Pred Qred : Finset ℕ → Prop) [DecidablePred Pred] [DecidablePred Qred],
      (∀ U ∈ m.primeFactors.powerset, Pred (insert P U) ↔ Qred U) →
      ∏ T ∈ (P * m).primeFactors.powerset.filter Pred,
        (A ^ (P * m / ∏ q ∈ T, q) - B ^ (P * m / ∏ q ∈ T, q)) =
      (∏ T ∈ m.primeFactors.powerset.filter Pred, (A ^ (P * dT T) - B ^ (P * dT T))) *
      (∏ T ∈ m.primeFactors.powerset.filter Qred, (A ^ dT T - B ^ dT T)) := by
    intro Pred Qred _ _ hflip
    obtain ⟨h_eq, h_disj, h_inj⟩ := powerset_insert_filter hP_not_m Pred Qred hflip
    rw [hpf_Pm, h_eq, Finset.prod_union h_disj, Finset.prod_image h_inj]
    congr 1
    · refine Finset.prod_congr rfl fun T hT => ?_
      rw [Nat.mul_div_assoc P
        (prod_subset_primeFactors_dvd (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1))]
    · refine Finset.prod_congr rfl fun T hT => ?_
      rw [Finset.prod_insert (fun h => hP_not_m (Finset.mem_powerset.mp
        (Finset.mem_filter.mp hT).1 h)), Nat.mul_div_mul_left _ _ hP.pos]
  refine ⟨hsplit _ _ fun U hU => ?_, hsplit _ _ fun U hU => ?_⟩
  · rw [Finset.card_insert_of_notMem (fun h => hP_not_m (Finset.mem_powerset.mp hU h)),
      Nat.even_iff, Nat.odd_iff]
    omega
  · rw [Finset.card_insert_of_notMem (fun h => hP_not_m (Finset.mem_powerset.mp hU h)),
      Nat.odd_iff, Nat.even_iff]
    omega

private theorem pow_mul_prod_lt_prod_pow_mul {A B P m : ℕ} (hB1 : 1 ≤ B) (hBA : B < A)
    (hP : 2 ≤ P) (hm : 1 ≤ m) :
    let S_even := m.primeFactors.powerset.filter fun T => Even T.card
    let dT (T : Finset ℕ) : ℕ := m / (∏ q ∈ T, q)
    A ^ ((P - 1) * ∑ T ∈ S_even, dT T) * (∏ T ∈ S_even, (A ^ dT T - B ^ dT T)) <
      ∏ T ∈ S_even, (A ^ (P * dT T) - B ^ (P * dT T)) := by
  intro S_even dT
  have hdT_pos : ∀ T ∈ m.primeFactors.powerset, 1 ≤ dT T := fun T hT =>
    primeFactors_prod_div_pos (by omega) (Finset.mem_powerset.mp hT)
  rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  have h0_mem : ∅ ∈ S_even :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
  rw [← Finset.mul_prod_erase _ _ h0_mem, ← Finset.mul_prod_erase _ _ h0_mem]
  refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Finset.prod_le_prod fun T hT =>
      (pow_mul_sub_lt_pow_mul_sub hB1 hBA hP
        (hdT_pos T (Finset.mem_filter.mp (Finset.mem_erase.mp hT).2).1)).le))
    (Nat.mul_lt_mul_of_pos_right
      (pow_mul_sub_lt_pow_mul_sub hB1 hBA hP (hdT_pos ∅ (Finset.mem_filter.mp h0_mem).1))
      (Finset.prod_pos fun T hT => Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hBA
        (mul_pos (by omega)
          (hdT_pos T (Finset.mem_filter.mp (Finset.mem_erase.mp hT).2).1)).ne')))

private theorem phiNum_gt_maxPrimeFac_mul_phiDen_composite {A B P m : ℕ}
    (hB1 : 1 ≤ B) (hBA : B < A) (hP_prime : P.Prime) (hP3 : 3 ≤ P) (hm2 : 2 ≤ m)
    (hndvd : ¬ P ∣ m)
    (hP_le_AE : P ≤ A ^ ((P - 1) * m.totient - 2 ^ (m.primeFactors.card - 1))) :
    P * phiDen (P * m) A B < phiNum (P * m) A B := by
  let S_even := m.primeFactors.powerset.filter fun T => Even T.card
  let S_odd := m.primeFactors.powerset.filter fun T => Odd T.card
  let dT (T : Finset ℕ) : ℕ := m / (∏ q ∈ T, q)
  obtain ⟨hnum_split, hden_split⟩ := phiNum_phiDen_split_mul (A := A) (B := B) hP_prime hm2 hndvd
  rw [hnum_split, hden_split]
  have hS_even_gt := pow_mul_prod_lt_prod_pow_mul hB1 hBA (by omega : 2 ≤ P) (by omega : 1 ≤ m)
  have hS_odd_card : S_odd.card = 2 ^ (m.primeFactors.card - 1) :=
    card_powerset_filter_odd ⟨m.minFac, minFac_mem_primeFactors hm2⟩
  have hS_odd_lo : A ^ (∑ T ∈ S_odd, dT T) ≤
      A ^ S_odd.card * ∏ T ∈ S_odd, (A ^ dT T - B ^ dT T) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod fun T hT => pow_le_mul_pow_sub_pow hBA
      (primeFactors_prod_div_pos (by omega) (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1))
  have hS_odd_hi : ∏ T ∈ S_odd, (A ^ (P * dT T) - B ^ (P * dT T)) ≤
      A ^ (∑ T ∈ S_odd, P * dT T) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod fun _ _ => Nat.sub_le _ _
  let E := (P - 1) * m.totient - 2 ^ (m.primeFactors.card - 1)
  have hexp_bal : E + S_odd.card + ∑ T ∈ S_odd, P * dT T =
      (P - 1) * (∑ T ∈ S_even, dT T) + ∑ T ∈ S_odd, dT T := by
    have h1 : ∑ T ∈ S_odd, P * dT T = (P - 1) * ∑ T ∈ S_odd, dT T + ∑ T ∈ S_odd, dT T := by
      rw [← Finset.mul_sum]
      calc P * ∑ T ∈ S_odd, dT T = ((P - 1) + 1) * ∑ T ∈ S_odd, dT T := by
            rw [Nat.sub_add_cancel (by omega)]
        _ = (P - 1) * ∑ T ∈ S_odd, dT T + ∑ T ∈ S_odd, dT T := by ring
    have h2 : (P - 1) * ∑ T ∈ S_even, dT T = (P - 1) * m.totient + (P - 1) * ∑ T ∈ S_odd, dT T := by
      rw [mobius_sum_totient m, mul_add]
    have hpow_le : 2 ^ (m.primeFactors.card - 1) ≤ (P - 1) * m.totient :=
      le_trans (two_pow_le_totient hm2) (Nat.le_mul_of_pos_left _ (by omega))
    dsimp only [E]
    rw [hS_odd_card]
    omega
  apply Nat.lt_of_mul_lt_mul_left (a := A ^ S_odd.card)
  calc A ^ S_odd.card * (P * ((∏ T ∈ S_odd, (A ^ (P * dT T) - B ^ (P * dT T))) *
          ∏ T ∈ S_even, (A ^ dT T - B ^ dT T)))
      ≤ A ^ S_odd.card * (A ^ E * (A ^ (∑ T ∈ S_odd, P * dT T) *
          ∏ T ∈ S_even, (A ^ dT T - B ^ dT T))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hP_le_AE (Nat.mul_le_mul_right _ hS_odd_hi))
    _ = A ^ ((P - 1) * ∑ T ∈ S_even, dT T) *
          (∏ T ∈ S_even, (A ^ dT T - B ^ dT T)) * A ^ (∑ T ∈ S_odd, dT T) := by
        have hp1 : A ^ S_odd.card * (A ^ E * A ^ (∑ T ∈ S_odd, P * dT T)) =
            A ^ ((P - 1) * ∑ T ∈ S_even, dT T) * A ^ (∑ T ∈ S_odd, dT T) := by
          rw [← pow_add, ← pow_add,
            show S_odd.card + (E + ∑ T ∈ S_odd, P * dT T) =
              (P - 1) * ∑ T ∈ S_even, dT T + ∑ T ∈ S_odd, dT T by omega, pow_add]
        linear_combination (∏ T ∈ S_even, (A ^ dT T - B ^ dT T)) * hp1
    _ < (∏ T ∈ S_even, (A ^ (P * dT T) - B ^ (P * dT T))) * A ^ (∑ T ∈ S_odd, dT T) :=
        Nat.mul_lt_mul_of_pos_right hS_even_gt (Nat.pow_pos (by omega))
    _ ≤ (∏ T ∈ S_even, (A ^ (P * dT T) - B ^ (P * dT T))) *
          (A ^ S_odd.card * ∏ T ∈ S_odd, (A ^ dT T - B ^ dT T)) :=
        Nat.mul_le_mul_left _ hS_odd_lo
    _ = A ^ S_odd.card * ((∏ T ∈ S_even, (A ^ (P * dT T) - B ^ (P * dT T))) *
          ∏ T ∈ S_odd, (A ^ dT T - B ^ dT T)) := by ring

private theorem phiNum_gt_maxPrimeFac_mul_phiDen {a b n : ℕ} (hb : 1 ≤ b) (hba : b < a)
    (hn : 3 ≤ n) (hnot6 : (a, b, n) ≠ (2, 1, 6)) :
    let P := n.primeFactors.max' ⟨n.minFac, minFac_mem_primeFactors (by omega)⟩
    P * phiDen n a b < phiNum n a b := by
  intro P
  have hP_mem : P ∈ n.primeFactors := Finset.max'_mem _ _
  have hP_prime : P.Prime := Nat.prime_of_mem_primeFactors hP_mem
  have hP_max : ∀ q ∈ n.primeFactors, q ≤ P := fun q hq => Finset.le_max' _ q hq
  let r := n.factorization P
  let m := ordCompl[P] n
  have hr1 : 1 ≤ r :=
    (hP_prime.dvd_iff_one_le_factorization (by omega)).mp (Nat.dvd_of_mem_primeFactors hP_mem)
  have hm_eq : n = P ^ r * m := (Nat.ordProj_mul_ordCompl_eq_self n P).symm
  have hm1 : 1 ≤ m := Nat.ordCompl_pos P (by omega)
  have hndvd : ¬ P ∣ m := Nat.not_dvd_ordCompl hP_prime (by omega)
  let A := a ^ (P ^ (r - 1))
  let B := b ^ (P ^ (r - 1))
  have hB1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have hBA : B < A := Nat.pow_lt_pow_left hba (pow_ne_zero _ hP_prime.ne_zero)
  obtain ⟨hnum_red, hden_red⟩ := phiNum_phiDen_reduce_prime_pow hP_prime hr1 hm1 hm_eq
  rw [hnum_red, hden_red]
  by_cases hm_one : m = 1
  · rw [hm_one, mul_one]
    have hnumP : phiNum P A B = A ^ P - B ^ P := by
      unfold phiNum
      rw [hP_prime.primeFactors, (powerset_singleton_filter_parity P).1, Finset.prod_singleton]
      simp
    have hdenP : phiDen P A B = A - B := by
      unfold phiDen
      rw [hP_prime.primeFactors, (powerset_singleton_filter_parity P).2, Finset.prod_singleton]
      simp [Nat.div_self hP_prime.pos]
    rw [hnumP, hdenP]
    refine prime_mul_sub_lt_pow_sub_pow hB1 hBA hP_prime fun hP2 => ?_
    have hr2 : 2 ≤ r := by
      by_contra hlt
      rw [hP2, show r = 1 by omega, pow_one, hm_one, mul_one] at hm_eq
      omega
    have h2a : 2 ^ 1 ≤ a := by omega
    have hexp : 2 ≤ 2 ^ (r - 1) := by nat_log
    dsimp only [A]
    rw [hP2]
    nat_log
  · have hm2 : 2 ≤ m := by omega
    have hP3 : 3 ≤ P := by
      have := hP_max m.minFac (Nat.primeFactors_mono ⟨P ^ r, by rw [hm_eq, mul_comm]⟩ (by omega)
        (minFac_mem_primeFactors hm2))
      have hne : m.minFac ≠ P := fun h => hndvd (h ▸ Nat.minFac_dvd m)
      have := (Nat.minFac_prime (by omega : m ≠ 1)).two_le
      omega
    exact phiNum_gt_maxPrimeFac_mul_phiDen_composite hB1 hBA hP_prime hP3 hm2 hndvd
      (maxPrimeFac_le_pow_excess hb hba hnot6 hP_prime hP3 hP_max hr1 hm2 hm_eq hndvd)

private theorem exists_orderOf_pow_sub_pow {a b p : ℕ} (hba : b < a)
    (hp : p.Prime) (hpa : ¬ p ∣ a) (hpb : ¬ p ∣ b) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ m₀ ∣ p - 1 ∧ ∀ k : ℕ, p ∣ a ^ k - b ^ k ↔ m₀ ∣ k := by
  have : Fact p.Prime := ⟨hp⟩
  let u : ZMod p := (a : ZMod p) * (b : ZMod p)⁻¹
  have haZ : (a : ZMod p) ≠ 0 := fun h0 => hpa ((ZMod.natCast_eq_zero_iff a p).mp h0)
  have hbZ : (b : ZMod p) ≠ 0 := fun h0 => hpb ((ZMod.natCast_eq_zero_iff b p).mp h0)
  have hu_ne : u ≠ 0 := mul_ne_zero haZ (inv_ne_zero hbZ)
  refine ⟨orderOf u, orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨p - 1, Nat.sub_pos_of_lt hp.one_lt, ZMod.pow_card_sub_one_eq_one hu_ne⟩),
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hu_ne), fun k => ?_⟩
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_sub (Nat.pow_le_pow_left hba.le k), Nat.cast_pow, Nat.cast_pow, sub_eq_zero,
    mul_pow, inv_pow, mul_inv_eq_one₀ (pow_ne_zero k hbZ)]

private theorem multiplicity_pow_sub_pow_mul_of_not_dvd {a b p q d : ℕ} (hba : b < a)
    (hp : p.Prime) (hpa : ¬ p ∣ a) (hd : 1 ≤ d) (hp_dvd : p ∣ a ^ d - b ^ d) (hnpq : ¬ p ∣ q) :
    multiplicity p (a ^ (q * d) - b ^ (q * d)) = multiplicity p (a ^ d - b ^ d) := by
  have hcast : ∀ k : ℕ, ((a ^ k - b ^ k : ℕ) : ℤ) = (a : ℤ) ^ k - (b : ℤ) ^ k := fun k => by
    rw [Nat.cast_sub (Nat.pow_le_pow_left hba.le k), Nat.cast_pow, Nat.cast_pow]
  have hval_int : ∀ k : ℕ,
      multiplicity p (a ^ k - b ^ k) = padicValInt p ((a : ℤ) ^ k - (b : ℤ) ^ k) := fun k => by
    rw [← hcast k, padicValInt.of_nat]
  have hna_d : ¬ (p : ℤ) ∣ (a : ℤ) ^ d := fun h =>
    hpa (Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow h))
  have hab_d : (a : ℤ) ^ d - (b : ℤ) ^ d ≠ 0 := by
    have : (b : ℤ) ^ d < (a : ℤ) ^ d := by exact_mod_cast Nat.pow_lt_pow_left hba (by omega)
    omega
  rw [hval_int, hval_int, mul_comm q d, pow_mul, pow_mul]
  have hem := emultiplicity_pow_sub_pow_of_prime (Nat.prime_iff_prime_int.mp hp)
    (hcast d ▸ Int.natCast_dvd_natCast.mpr hp_dvd) hna_d (n := q) (by exact_mod_cast hnpq)
  rw [emultiplicity_eq_padicValInt hp hab_d] at hem
  exact padicValInt_eq_of_emultiplicity hp hem

private theorem multiplicity_phiNum_le_of_prime_pow_quot {a b n p m₀ w : ℕ}
    (hba : b < a) (hn : 3 ≤ n) (hp : p.Prime) (hpa : ¬ p ∣ a) (hw2 : 2 ≤ w)
    (hw_eq : n = m₀ * w) (hm₀_dvd_p1 : m₀ ∣ p - 1) (hm₀_pos : 1 ≤ m₀)
    (hdiv_iff_m₀ : ∀ k : ℕ, p ∣ a ^ k - b ^ k ↔ m₀ ∣ k) (hw_pf : w.primeFactors = {p}) :
    ∑ T ∈ w.primeFactors.powerset.filter (fun T => Even T.card),
        multiplicity p (a ^ (n / ∏ q ∈ T, q) - b ^ (n / ∏ q ∈ T, q)) ≤
      ∑ T ∈ w.primeFactors.powerset.filter (fun T => Odd T.card),
        multiplicity p (a ^ (n / ∏ q ∈ T, q) - b ^ (n / ∏ q ∈ T, q)) + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨hw_pow, hr1⟩ := eq_prime_pow_of_primeFactors_eq_singleton hw2 hp hw_pf
  set r := multiplicity p w
  rw [hw_pf, (powerset_singleton_filter_parity p).1, (powerset_singleton_filter_parity p).2,
    Finset.sum_singleton, Finset.sum_singleton, Finset.prod_empty, Nat.div_one,
    Finset.prod_singleton, hw_eq, hw_pow]
  have hd_p : m₀ * p ^ r / p = m₀ * p ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr1, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hp.pos]
  rw [hd_p]
  by_cases hp2 : p = 2
  · subst hp2
    have hm₀_1 : m₀ = 1 := by
      have := Nat.le_of_dvd (by decide) hm₀_dvd_p1
      omega
    rw [hm₀_1, one_mul, one_mul]
    have hr2 : 2 ≤ r := by
      by_contra hlt
      rw [hm₀_1, hw_pow, show r = 1 by omega, one_mul, pow_one] at hw_eq
      omega
    have h2sub : 2 ∣ a - b := by simpa using (hdiv_iff_m₀ 1).mpr (hm₀_1 ▸ dvd_rfl)
    have h1 := Nat.multiplicity_pow_two_sub_pow hba h2sub hpa (pow_ne_zero _ (by decide))
      (even_iff_two_dvd.mpr (dvd_pow_self 2 (show r ≠ 0 by omega)))
    have h2 := Nat.multiplicity_pow_two_sub_pow hba h2sub hpa (pow_ne_zero _ (by decide))
      (even_iff_two_dvd.mpr (dvd_pow_self 2 (show r - 1 ≠ 0 by omega)))
    rw [Nat.multiplicity_prime_pow] at h1 h2
    omega
  · have hba_m : b ^ m₀ < a ^ m₀ := Nat.pow_lt_pow_left hba (by omega)
    have hna_m : ¬ p ∣ a ^ m₀ := fun h => hpa (hp.dvd_of_dvd_pow h)
    have hp_dvd_m : p ∣ a ^ m₀ - b ^ m₀ := (hdiv_iff_m₀ m₀).mpr dvd_rfl
    have h1 := Nat.multiplicity_pow_sub_pow (p := p) (hp.odd_of_ne_two hp2) hba_m hp_dvd_m
      hna_m (n := p ^ r) (pow_ne_zero _ hp.ne_zero)
    have h2 := Nat.multiplicity_pow_sub_pow (p := p) (hp.odd_of_ne_two hp2) hba_m hp_dvd_m
      hna_m (n := p ^ (r - 1)) (pow_ne_zero _ hp.ne_zero)
    rw [← pow_mul, ← pow_mul, Nat.multiplicity_prime_pow] at h1 h2
    rw [h1, h2]
    omega

private theorem multiplicity_phiNum_eq_phiDen_of_other_prime {a b n p m₀ w q₀ : ℕ}
    (hba : b < a) (hn : 3 ≤ n) (hp : p.Prime) (hpa : ¬ p ∣ a) (hw_eq : n = m₀ * w)
    (hq₀_w : q₀ ∈ w.primeFactors) (hq₀_ne : q₀ ≠ p)
    (hdiv_iff_m₀ : ∀ k : ℕ, p ∣ a ^ k - b ^ k ↔ m₀ ∣ k) :
    ∑ T ∈ w.primeFactors.powerset.filter (fun T => Even T.card),
        multiplicity p (a ^ (n / ∏ q ∈ T, q) - b ^ (n / ∏ q ∈ T, q)) =
      ∑ T ∈ w.primeFactors.powerset.filter (fun T => Odd T.card),
        multiplicity p (a ^ (n / ∏ q ∈ T, q) - b ^ (n / ∏ q ∈ T, q)) := by
  have hw_sub : w.primeFactors ⊆ n.primeFactors :=
    Nat.primeFactors_mono ⟨m₀, by rw [hw_eq, mul_comm]⟩ (by omega)
  refine sum_powerset_even_eq_odd_of_mem hq₀_w
    (fun T => multiplicity p (a ^ (n / ∏ q ∈ T, q) - b ^ (n / ∏ q ∈ T, q))) fun U hU => ?_
  have hnotq : q₀ ∉ U := fun h =>
    (Finset.notMem_erase q₀ w.primeFactors) (Finset.mem_powerset.mp hU h)
  have hU_w : U ⊆ w.primeFactors :=
    Finset.Subset.trans (Finset.mem_powerset.mp hU) (Finset.erase_subset _ _)
  have hqU_w : insert q₀ U ⊆ w.primeFactors := Finset.insert_subset hq₀_w hU_w
  have hqU_n : insert q₀ U ⊆ n.primeFactors := Finset.Subset.trans hqU_w hw_sub
  have hd2 : 1 ≤ n / ∏ q ∈ insert q₀ U, q := primeFactors_prod_div_pos (by omega) hqU_n
  have hprod_dvd : (q₀ * ∏ q ∈ U, q) ∣ n := by
    have hd := prod_subset_primeFactors_dvd hqU_n
    rwa [Finset.prod_insert hnotq] at hd
  have hrel : n / ∏ q ∈ U, q = q₀ * (n / ∏ q ∈ insert q₀ U, q) := by
    apply Nat.eq_of_mul_eq_mul_left
      (Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (hw_sub (hU_w hq))).pos)
    rw [Finset.prod_insert hnotq]
    calc (∏ q ∈ U, q) * (n / ∏ q ∈ U, q) = n :=
          Nat.mul_div_cancel' (dvd_trans (dvd_mul_left _ q₀) hprod_dvd)
      _ = (q₀ * ∏ q ∈ U, q) * (n / (q₀ * ∏ q ∈ U, q)) := (Nat.mul_div_cancel' hprod_dvd).symm
      _ = (∏ q ∈ U, q) * (q₀ * (n / (q₀ * ∏ q ∈ U, q))) := by ring
  have hm₀_d2 : m₀ ∣ n / ∏ q ∈ insert q₀ U, q := by
    obtain ⟨t, ht⟩ := prod_subset_primeFactors_dvd hqU_w
    have hpos := Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors (hqU_n hq)).pos
    exact ⟨t, by rw [hw_eq, ht, mul_left_comm, Nat.mul_div_cancel_left _ hpos]⟩
  have hnpq : ¬ p ∣ q₀ := fun h =>
    hq₀_ne ((Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq₀_w)).mp h).symm
  rw [hrel]
  exact (multiplicity_pow_sub_pow_mul_of_not_dvd hba hp hpa hd2
    ((hdiv_iff_m₀ _).mpr hm₀_d2) hnpq).symm

private theorem sum_powerset_filter_restrict_quot {a b n p m₀ w : ℕ}
    (hn : 3 ≤ n) (hw_eq : n = m₀ * w) (hm₀_pos : 1 ≤ m₀) (hw2 : 2 ≤ w)
    (hdiv_iff_m₀ : ∀ k : ℕ, p ∣ a ^ k - b ^ k ↔ m₀ ∣ k)
    (Pred : Finset ℕ → Prop) [DecidablePred Pred] :
    ∑ T ∈ n.primeFactors.powerset.filter Pred,
        multiplicity p (a ^ (n / ∏ q ∈ T, q) - b ^ (n / ∏ q ∈ T, q)) =
      ∑ T ∈ w.primeFactors.powerset.filter Pred,
        multiplicity p (a ^ (n / ∏ q ∈ T, q) - b ^ (n / ∏ q ∈ T, q)) := by
  have hw_sub : w.primeFactors ⊆ n.primeFactors :=
    Nat.primeFactors_mono ⟨m₀, by rw [hw_eq, mul_comm]⟩ (by omega)
  symm
  refine Finset.sum_subset (fun T hT => Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.mem_powerset.mp
      (Finset.mem_filter.mp hT).1) hw_sub), (Finset.mem_filter.mp hT).2⟩) fun T hT hTnot => ?_
  have hsub : T ⊆ n.primeFactors := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hnot_sub : ¬ T ⊆ w.primeFactors := fun hs =>
    hTnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs, (Finset.mem_filter.mp hT).2⟩)
  refine multiplicity_eq_zero_of_not_dvd fun h => hnot_sub fun q hq => ?_
  have hm₀_d : m₀ ∣ n / ∏ q ∈ T, q := (hdiv_iff_m₀ _).mp h
  have hdvd_w : (∏ q ∈ T, q) ∣ w := (Nat.mul_dvd_mul_iff_left hm₀_pos).mp
    (by rwa [mul_comm, ← hw_eq, ← Nat.dvd_div_iff_mul_dvd (prod_subset_primeFactors_dvd hsub)])
  exact Nat.mem_primeFactors.mpr
    ⟨Nat.prime_of_mem_primeFactors (hsub hq), dvd_trans (Finset.dvd_prod_of_mem _ hq) hdvd_w,
      by omega⟩

private theorem multiplicity_pow_sub_pow_eq_zero_of_dvd {a b p k : ℕ} (hba : b < a)
    (hcop : Nat.Coprime a b) (hp : p.Prime) (hk : 1 ≤ k) (hpab : p ∣ a ∨ p ∣ b) :
    multiplicity p (a ^ k - b ^ k) = 0 := by
  refine multiplicity_eq_zero_of_not_dvd fun hdvd => ?_
  have hle : b ^ k ≤ a ^ k := Nat.pow_le_pow_left hba.le k
  rcases hpab with hpa | hpb
  · have hpb_pow : p ∣ b ^ k := by
      rw [show b ^ k = a ^ k - (a ^ k - b ^ k) by omega]
      exact Nat.dvd_sub (dvd_pow hpa (by omega)) hdvd
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa (hp.dvd_of_dvd_pow hpb_pow))
  · have hpa_pow : p ∣ a ^ k := by
      rw [show a ^ k = (a ^ k - b ^ k) + b ^ k by omega]
      exact dvd_add hdvd (dvd_pow hpb (by omega))
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpa_pow) hpb)

private theorem multiplicity_phiNum_le_of_no_primitive {a b n p : ℕ} (hba : b < a)
    (hcop : Nat.Coprime a b) (hn : 3 ≤ n) (hp : p.Prime)
    (hnoprim : ∀ q : ℕ, ¬ IsPrimitivePrimeDivisor a b n q) :
    let P := n.primeFactors.max' ⟨n.minFac, minFac_mem_primeFactors (by omega)⟩
    multiplicity p (phiNum n a b) ≤
      multiplicity p (phiDen n a b) + if p = P then 1 else 0 := by
  intro P
  have hdiff_ne : ∀ T ∈ n.primeFactors.powerset,
      a ^ (n / ∏ q ∈ T, q) - b ^ (n / ∏ q ∈ T, q) ≠ 0 := fun T hT =>
    (Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hba
      (primeFactors_prod_div_pos (by omega) (Finset.mem_powerset.mp hT)).ne')).ne'
  rw [phiNum, phiDen,
    multiplicity_finset_prod p hp _ _ (fun T hT => hdiff_ne T (Finset.mem_filter.mp hT).1),
    multiplicity_finset_prod p hp _ _ (fun T hT => hdiff_ne T (Finset.mem_filter.mp hT).1)]
  by_cases hpab : p ∣ a ∨ p ∣ b
  · rw [Finset.sum_eq_zero fun T hT => multiplicity_pow_sub_pow_eq_zero_of_dvd hba hcop hp
      (primeFactors_prod_div_pos (by omega) (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1))
      hpab]
    exact Nat.zero_le _
  · push Not at hpab
    obtain ⟨m₀, hm₀_pos, hm₀_dvd_p1, hdiv_iff_m₀⟩ :=
      exists_orderOf_pow_sub_pow hba hp hpab.1 hpab.2
    by_cases hm₀_dvd_n : m₀ ∣ n
    · have hm₀_lt_n : m₀ < n := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hm₀_dvd_n) fun heq =>
        hnoprim p ⟨hp, (hdiv_iff_m₀ n).mpr hm₀_dvd_n, fun k hk1 hkn hpk => by
          have := Nat.le_of_dvd (by omega) ((hdiv_iff_m₀ k).mp hpk)
          omega⟩
      obtain ⟨w, hw_eq⟩ := hm₀_dvd_n
      have hw2 : 2 ≤ w := by
        by_contra hlt
        rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl <;> simp at hw_eq <;> omega
      rw [sum_powerset_filter_restrict_quot hn hw_eq hm₀_pos hw2 hdiv_iff_m₀ (fun T => Even T.card),
        sum_powerset_filter_restrict_quot hn hw_eq hm₀_pos hw2 hdiv_iff_m₀ (fun T => Odd T.card)]
      by_cases hother : ∃ q ∈ w.primeFactors, q ≠ p
      · obtain ⟨q₀, hq₀_w, hq₀_ne⟩ := hother
        have heq := multiplicity_phiNum_eq_phiDen_of_other_prime hba hn hp hpab.1 hw_eq hq₀_w
          hq₀_ne hdiv_iff_m₀
        omega
      · push Not at hother
        have hw_pf : w.primeFactors = {p} := primeFactors_eq_singleton_of_forall hw2 hother
        have hp_eq_P : p = P := by
          have hp_n : p ∈ n.primeFactors :=
            Nat.primeFactors_mono ⟨m₀, by rw [hw_eq, mul_comm]⟩ (by omega)
              (hw_pf ▸ Finset.mem_singleton_self p)
          refine le_antisymm (Finset.le_max' _ p hp_n) (Finset.max'_le _ _ _ fun q hq => ?_)
          have hq_p := Nat.prime_of_mem_primeFactors hq
          rcases hq_p.dvd_mul.mp (hw_eq ▸ Nat.dvd_of_mem_primeFactors hq) with hqm | hqw
          · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (dvd_trans hqm hm₀_dvd_p1)
            omega
          · have hq_in : q ∈ w.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_p, hqw, by omega⟩
            rw [hw_pf, Finset.mem_singleton] at hq_in
            omega
        rw [ite_eq_left hp_eq_P]
        exact multiplicity_phiNum_le_of_prime_pow_quot hba hn hp hpab.1 hw2 hw_eq hm₀_dvd_p1
          hm₀_pos hdiv_iff_m₀ hw_pf
    · rw [Finset.sum_eq_zero fun T hT => multiplicity_eq_zero_of_not_dvd fun h => hm₀_dvd_n
        (dvd_trans ((hdiv_iff_m₀ _).mp h) (Nat.div_dvd_of_dvd
          (prod_subset_primeFactors_dvd (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1))))]
      exact Nat.zero_le _

private theorem exists_primitivePrimeDivisor_two {a b : ℕ} (hb : 1 ≤ b) (hba : b < a)
    (hcop : Nat.Coprime a b) (hnot_pow : ¬ ∃ k : ℕ, a + b = 2 ^ k) :
    ∃ p : ℕ, IsPrimitivePrimeDivisor a b 2 p := by
  let e := (a + b).factorization 2
  let m := ordCompl[2] (a + b)
  have hmul : 2 ^ e * m = a + b := Nat.ordProj_mul_ordCompl_eq_self (a + b) 2
  have h2m : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hm_gt1 : 1 < m := by
    have hm_pos : 0 < m := Nat.ordCompl_pos 2 (by omega)
    by_contra hle1
    exact hnot_pow ⟨e, by rw [← hmul, show m = 1 by omega, mul_one]⟩
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd_add : p ∣ a + b := dvd_trans (Nat.minFac_dvd m) ⟨2 ^ e, by rw [← hmul, mul_comm]⟩
  have hp_ne2 : p ≠ 2 := fun h2 => h2m (h2 ▸ Nat.minFac_dvd m)
  refine ⟨p, hp, Nat.sq_sub_sq a b ▸ dvd_mul_of_dvd_left hp_dvd_add _, fun k hk1 hk2 hpk => ?_⟩
  have hk1' : k = 1 := by omega
  subst hk1'
  simp only [pow_one] at hpk
  have h2a : p ∣ 2 * a := (show 2 * a = (a - b) + (a + b) by omega) ▸ dvd_add hpk hp_dvd_add
  have hpa : p ∣ a := (hp.dvd_mul.mp h2a).resolve_left fun h2 =>
    hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
  have hpb : p ∣ b := (show b = (a + b) - a by omega) ▸ Nat.dvd_sub hp_dvd_add hpa
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)

private theorem zsigmondy_sub_only_if {a b n : ℕ} (hb : 1 ≤ b) (hba : b < a)
    (h : ∃ p : ℕ, IsPrimitivePrimeDivisor a b n p) :
    (a, b, n) ≠ (2, 1, 6) ∧ ¬ (n = 2 ∧ ∃ k : ℕ, a + b = 2 ^ k) := by
  obtain ⟨p, hp, hpn, hmin⟩ := h
  refine ⟨fun h216 => ?_, ?_⟩
  · simp only [Prod.mk.injEq] at h216
    obtain ⟨rfl, rfl, rfl⟩ := h216
    have h63 : p ∣ 3 * 3 * 7 := by simpa using hpn
    rcases hp.dvd_mul.mp h63 with h9 | h7
    · have hp3 : p = 3 := by
        rcases hp.dvd_mul.mp h9 with h3 | h3 <;>
          exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
      exact hmin 2 (by decide) (by decide) (hp3 ▸ by decide)
    · have hp7 : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h7
      exact hmin 3 (by decide) (by decide) (hp7 ▸ by decide)
  · rintro ⟨rfl, k, hk⟩
    rw [Nat.sq_sub_sq] at hpn
    rcases hp.dvd_mul.mp hpn with hadd | hsub
    · have hp2 : p = 2 :=
        (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow (hk ▸ hadd))
      subst hp2
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 => by
        rw [hk0, pow_zero] at hk
        omega
      have h2_sum : 2 ∣ a + b := hk ▸ dvd_pow_self 2 (by omega)
      exact hmin 1 le_rfl (by decide) (by simpa using (by omega : 2 ∣ a - b))
    · exact hmin 1 le_rfl (by decide) (by simpa using hsub)

/-- **Zsigmondy–Bang Complete Primitive Prime Divisor Theorem (`iff`)** (A. S. Bang, 1886;
K. Zsigmondy, 1892; G. D. Birkhoff & H. S. Vandiver, 1904): for all `1 ≤ b < a` with
`Nat.Coprime a b` and `2 ≤ n`, `a ^ n - b ^ n` has a primitive prime divisor iff
`(a, b, n) ≠ (2, 1, 6)` and `¬ (n = 2 ∧ ∃ k, a + b = 2 ^ k)`. -/
theorem zsigmondy_sub_iff {a b n : ℕ} (hb : 1 ≤ b) (hba : b < a)
    (hcop : Nat.Coprime a b) (hn : 2 ≤ n) :
    (∃ p : ℕ, IsPrimitivePrimeDivisor a b n p) ↔
      (a, b, n) ≠ (2, 1, 6) ∧ ¬ (n = 2 ∧ ∃ k : ℕ, a + b = 2 ^ k) := by
  refine ⟨zsigmondy_sub_only_if hb hba, ?_⟩
  rintro ⟨hnot6, hnot2⟩
  by_cases hn2 : n = 2
  · subst hn2
    exact exists_primitivePrimeDivisor_two hb hba hcop fun h => hnot2 ⟨rfl, h⟩
  · have hn3 : 3 ≤ n := by omega
    by_contra hnoprim
    push Not at hnoprim
    set P := n.primeFactors.max' ⟨n.minFac, minFac_mem_primeFactors (by omega)⟩
    have hP_prime : P.Prime := Nat.prime_of_mem_primeFactors (Finset.max'_mem _ _)
    have hgt : P * phiDen n a b < phiNum n a b :=
      phiNum_gt_maxPrimeFac_mul_phiDen hb hba hn3 hnot6
    have hdiff_pos : ∀ T ∈ n.primeFactors.powerset,
        0 < a ^ (n / ∏ q ∈ T, q) - b ^ (n / ∏ q ∈ T, q) := fun T hT =>
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_left hba
        (primeFactors_prod_div_pos (by omega) (Finset.mem_powerset.mp hT)).ne')
    have hnum_pos : 0 < phiNum n a b :=
      Finset.prod_pos fun T hT => hdiff_pos T (Finset.mem_filter.mp hT).1
    have hden_pos : 0 < phiDen n a b :=
      Finset.prod_pos fun T hT => hdiff_pos T (Finset.mem_filter.mp hT).1
    have hdvd : phiNum n a b ∣ P * phiDen n a b := by
      rw [← Nat.factorization_le_iff_dvd hnum_pos.ne' (mul_pos hP_prime.pos hden_pos).ne']
      intro p
      by_cases hp : p.Prime
      · have : Fact p.Prime := ⟨hp⟩
        rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp,
          Nat.multiplicity_mul hP_prime.ne_zero hden_pos.ne']
        have hbound : multiplicity p (phiNum n a b) ≤
            multiplicity p (phiDen n a b) + if p = P then 1 else 0 :=
          multiplicity_phiNum_le_of_no_primitive hba hcop hn3 hp hnoprim
        by_cases hpP : p = P
        · subst hpP
          rw [ite_eq_left rfl] at hbound
          simpa [Nat.multiplicity_self, add_comm] using hbound
        · have h0 : multiplicity p P = 0 := multiplicity_eq_zero_of_not_dvd fun h =>
            hpP ((Nat.prime_dvd_prime_iff_eq hp hP_prime).mp h)
          rw [ite_eq_right hpP] at hbound
          omega
      · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    have hle := Nat.le_of_dvd (mul_pos hP_prime.pos hden_pos) hdvd
    omega

/-- **Additive Zsigmondy Complete `iff`:** for all `1 ≤ b < a` with `Nat.Coprime a b` and `2 ≤ n`,
`a ^ n + b ^ n` has a primitive prime divisor iff `(a, b, n) ≠ (2, 1, 3)`. -/
theorem zsigmondy_add_iff {a b n : ℕ} (hb : 1 ≤ b) (hba : b < a)
    (hcop : Nat.Coprime a b) (hn : 2 ≤ n) :
    (∃ p : ℕ, IsAddPrimitivePrimeDivisor a b n p) ↔ (a, b, n) ≠ (2, 1, 3) := by
  constructor
  · rintro ⟨p, hp, hpn, hmin⟩ h213
    simp only [Prod.mk.injEq] at h213
    obtain ⟨rfl, rfl, rfl⟩ := h213
    have h9 : p ∣ 3 ^ 2 := by simpa using hpn
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h9)
    exact hmin 1 le_rfl (by decide) (hp3 ▸ by decide)
  · intro hnot3
    have hnot6 : (a, b, 2 * n) ≠ (2, 1, 6) := fun h => hnot3 (by
      simp only [Prod.mk.injEq] at h ⊢
      omega)
    obtain ⟨p, hp, hpdvd, hmin⟩ :=
      (zsigmondy_sub_iff hb hba hcop (by omega : 2 ≤ 2 * n)).mpr ⟨hnot6, fun h => by omega⟩
    have hfac : a ^ (2 * n) - b ^ (2 * n) = (a ^ n + b ^ n) * (a ^ n - b ^ n) := by
      rw [mul_comm, pow_mul, pow_mul, Nat.sq_sub_sq]
    have hp_add : p ∣ a ^ n + b ^ n :=
      (hp.dvd_mul.mp (hfac ▸ hpdvd)).resolve_right (hmin n (by omega) (by omega))
    refine ⟨p, hp, hp_add, fun k hk1 hkn hpk => hmin (2 * k) (by omega) (by omega) ?_⟩
    rw [show a ^ (2 * k) - b ^ (2 * k) = (a ^ k + b ^ k) * (a ^ k - b ^ k) by
      rw [mul_comm, pow_mul, pow_mul, Nat.sq_sub_sq]]
    exact dvd_mul_of_dvd_left hpk _

/-- **Infinitude of primes `p ≡ 1 [MOD n]`** for every `n ≥ 1` (via Zsigmondy on
`2 ^ (n * q) - 1`). -/
theorem exists_prime_ge_and_modEq_one {n : ℕ} (hn : 1 ≤ n) (B : ℕ) :
    ∃ p : ℕ, B ≤ p ∧ p.Prime ∧ p ≡ 1 [MOD n] := by
  obtain ⟨q, hq_ge, _⟩ := Nat.exists_infinite_primes (max (max B 7) (n + 1))
  have hq7 : 7 ≤ q := le_trans (le_trans (le_max_right B 7) (le_max_left _ _)) hq_ge
  have hqB : B ≤ q := le_trans (le_trans (le_max_left B 7) (le_max_left _ _)) hq_ge
  let m := n * q
  have hm7 : 7 ≤ m := le_trans hq7 (Nat.le_mul_of_pos_left q hn)
  have hnot6 : (2, 1, m) ≠ (2, 1, 6) := fun h => by
    simp only [Prod.mk.injEq] at h
    omega
  obtain ⟨p, hp, hpdvd, hmin⟩ :=
    (zsigmondy_sub_iff (a := 2) (b := 1) (n := m) le_rfl (by decide) (by decide)
      (by omega)).mpr ⟨hnot6, fun h => by omega⟩
  have hp_ne2 : p ≠ 2 := fun h2 => by
    subst h2
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have h1 : 2 ∣ 1 := (show 1 = 2 ^ m - (2 ^ m - 1) by omega) ▸
      Nat.dvd_sub (dvd_pow_self 2 (by omega)) (by simpa using hpdvd)
    omega
  have hp_not2 : ¬ p ∣ 2 := fun h => hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  obtain ⟨d, hord_pos, hord_dvd_p1, hdiv_iff⟩ :=
    exists_orderOf_pow_sub_pow (by decide : 1 < 2) hp hp_not2 hp.not_dvd_one
  have hd_eq : d = m := le_antisymm (Nat.le_of_dvd (by omega) ((hdiv_iff m).mp hpdvd)) (by
    by_contra hlt
    exact hmin d hord_pos (by omega) ((hdiv_iff d).mpr dvd_rfl))
  have hm_dvd_p1 : m ∣ p - 1 := hd_eq ▸ hord_dvd_p1
  have hle_p : m ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hm_dvd_p1
  have hBp : B ≤ p := le_trans hqB (le_trans (Nat.le_mul_of_pos_left q hn) (by omega))
  have hmod1 : p ≡ 1 [MOD n] := by
    obtain ⟨t, ht⟩ := dvd_trans (dvd_mul_right n q) hm_dvd_p1
    have hp1 : 1 ≤ p := hp.one_lt.le
    rw [show p = 1 + n * t by omega]
    simp [Nat.ModEq]
  exact ⟨p, hBp, hp, hmod1⟩

end Cslib.NumberTheory.ZsigmondyAndWolstenholme
