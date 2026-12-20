/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Squarefree

import CslibFrontier.Foundations.NumberTheory.Primality.Witness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.FrobeniusNumber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Korselt's Carmichael Criterion and Sylvester–Frobenius Coin Theorem

Strictly computable (`0` `noncomputable` public declarations), zero-`Real`, and zero-`Complex`
formalization of Carmichael numbers and the two-coin Sylvester–Frobenius problem:

* `IsCarmichael` and `korselt_carmichael_iff`: Korselt's complete `iff` criterion for Carmichael
  numbers, reusing `Cslib.ForMathlib.ZMod.exists_unit_castHom_eq` and
  `Cslib.ForMathlib.one_add_pow_of_sq_eq_zero` from
  `CslibFrontier/Foundations/NumberTheory/Primality/Witness.lean`.
* `carmichael_structure_and_witnesses`: every Carmichael number is odd with at least `3` prime
  factors; `561`, `1105`, and `1729` are Carmichael numbers, and `561` is strictly least.
* `instDecidableMemClosurePair` and `sylvester_frobenius_coin_theorem`: computable bounded-search
  decidability, Sylvester's mirror duality, and exact gap count `(a - 1) * (b - 1) / 2` over
  `AddSubmonoid.closure ({a, b} : Set ℕ)`.

## Main definitions

* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.IsCarmichael`: composite Fermat pseudoprime to
  every coprime base.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.instDecidableMemClosurePair`: scoped computable
  `DecidablePred` for membership in `AddSubmonoid.closure ({a, b} : Set ℕ)`.

## Main results

* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.korselt_carmichael_iff`: Korselt's Carmichael `iff`.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.carmichael_structure_and_witnesses`: oddness,
  `≥ 3` prime factors, witnesses `561, 1105, 1729`, and strict minimality of `561`.
* `Cslib.NumberTheory.ZsigmondyAndWolstenholme.sylvester_frobenius_coin_theorem`: Sylvester's
  mirror duality and exact gap count.
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.NumberTheory.ZsigmondyAndWolstenholme

open scoped BigOperators

/-- A composite `n ≥ 2` satisfying `a ^ (n - 1) ≡ 1 [MOD n]` for every `a` coprime to `n`
(kept local rather than importing `Mathlib.NumberTheory.CarmichaelNumber` to preserve
`assert_not_exists Real`). -/
@[expose] def IsCarmichael (n : ℕ) : Prop :=
  2 ≤ n ∧ ¬ n.Prime ∧ ∀ a : ℕ, Nat.Coprime a n → a ^ (n - 1) ≡ 1 [MOD n]

private theorem pow_pred_eq_one_of_isCarmichael_dvd {n q m : ℕ} (hc : IsCarmichael n)
    (hnm : n = q * m) (hcop : q.Coprime m) (u : (ZMod q)ˣ) :
    (u : ZMod q) ^ (n - 1) = 1 := by
  subst hnm
  obtain ⟨hn2, _, hferm⟩ := hc
  obtain ⟨c, hc_q, _⟩ := Cslib.ForMathlib.ZMod.exists_unit_castHom_eq hcop u 1
  have : NeZero (q * m) := ⟨by omega⟩
  have hcop_val : Nat.Coprime (c : ZMod (q * m)).val (q * m) :=
    (ZMod.isUnit_iff_coprime _ _).mp ((ZMod.natCast_zmod_val (c : ZMod (q * m))).symm ▸ c.isUnit)
  have hc_pow : (c : ZMod (q * m)) ^ (q * m - 1) = 1 := by
    rw [← ZMod.natCast_zmod_val (c : ZMod (q * m)), ← Nat.cast_pow]
    simpa using (ZMod.natCast_eq_natCast_iff _ 1 (q * m)).mpr (hferm _ hcop_val)
  simpa only [map_pow, map_one, hc_q] using
    congrArg (ZMod.castHom (dvd_mul_right q m) (ZMod q)) hc_pow

private theorem squarefree_of_isCarmichael {n : ℕ} (hc : IsCarmichael n) : Squarefree n := by
  have hn2 : 2 ≤ n := hc.1
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hp2
  have : Fact p.Prime := ⟨hp⟩
  let k := n.factorization p
  have hk2 : 2 ≤ k := by
    have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hp.ne_zero)
      (by omega : n ≠ 0)).mpr (by simpa [sq] using hp2) p
    simpa [k, hp.factorization_pow] using hle
  have hm_eq : n = p ^ k * ordCompl[p] n := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hcop_pm : (p ^ k).Coprime (ordCompl[p] n) := (Nat.coprime_ordCompl hp (by omega)).pow_left k
  have hu_cop : Nat.Coprime (1 + p) (p ^ k) :=
    ((hp.coprime_iff_not_dvd.mpr fun h => hp.not_dvd_one
      ((Nat.dvd_add_iff_left dvd_rfl).mpr h)).symm).pow_right k
  let u : (ZMod (p ^ k))ˣ := ZMod.unitOfCoprime (1 + p) hu_cop
  have hproj := congrArg (ZMod.castHom (pow_dvd_pow p hk2) (ZMod (p ^ 2)))
    (pow_pred_eq_one_of_isCarmichael_dvd hc hm_eq hcop_pm u)
  have hp_sq0 : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  simp only [u, ZMod.coe_unitOfCoprime, map_pow, map_one, Nat.cast_add, Nat.cast_one,
    map_add, map_natCast] at hproj
  rw [Cslib.ForMathlib.one_add_pow_of_sq_eq_zero hp_sq0] at hproj
  have hzero : (((n - 1) * p : ℕ) : ZMod (p ^ 2)) = 0 := by
    push_cast
    linear_combination hproj
  have hp_n1 : p ∣ n - 1 := Nat.dvd_of_mul_dvd_mul_right hp.pos
    (by simpa [sq] using (ZMod.natCast_eq_zero_iff _ _).mp hzero)
  exact hp.not_dvd_one (by
    rw [show 1 = n - (n - 1) by omega]
    exact Nat.dvd_sub (dvd_trans (dvd_mul_left p p) hp2) hp_n1)

/-- **Korselt's Complete Carmichael Criterion (`iff`)** (1899). -/
theorem korselt_carmichael_iff {n : ℕ} :
    IsCarmichael n ↔
      3 ≤ n ∧ ¬ n.Prime ∧ Squarefree n ∧ ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ n - 1 := by
  constructor
  · intro hc
    have hn3 : 3 ≤ n := lt_of_le_of_ne hc.1 fun h => hc.2.1 (h ▸ Nat.prime_two)
    have hsq : Squarefree n := squarefree_of_isCarmichael hc
    refine ⟨hn3, hc.2.1, hsq, fun p hp ⟨m, hm_eq⟩ => ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have hpm : ¬ p ∣ m := fun ⟨m', hm'⟩ =>
      hp.not_isUnit (hsq p ⟨m', by linear_combination hm_eq + p * hm'⟩)
    obtain ⟨g, hg_gen⟩ := (inferInstance : IsCyclic (ZMod p)ˣ).exists_generator
    have hord_g : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg_gen, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have hg_pow : g ^ (n - 1) = 1 := Units.ext <| by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        pow_pred_eq_one_of_isCarmichael_dvd hc hm_eq (hp.coprime_iff_not_dvd.mpr hpm) g
    exact hord_g ▸ orderOf_dvd_of_pow_eq_one hg_pow
  · rintro ⟨hn3, hnp, hsq, hkors⟩
    refine ⟨by omega, hnp, fun a hcop => ?_⟩
    have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero fun h0 =>
      absurd ((Nat.coprime_zero_left n).mp (h0 ▸ hcop)) (by omega)
    rcases eq_or_ne a 1 with rfl | ha1
    · simp [Nat.ModEq]
    · have hpow_gt1 : 1 < a ^ (n - 1) := one_lt_pow₀ (by omega) (by omega)
      rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hpow_gt1.le,
        ← Nat.factorization_le_iff_dvd (by omega) (by omega)]
      intro p
      by_cases hpn : p ∣ n
      · by_cases hpp : p.Prime
        · have : Fact p.Prime := ⟨hpp⟩
          have hfac_le1 : n.factorization p ≤ 1 := by
            by_contra h2
            exact hpp.not_isUnit (hsq p (dvd_trans
              (by simpa [sq] using pow_dvd_pow p (show 2 ≤ n.factorization p by omega))
              (Nat.ordProj_dvd n p)))
          have haZ_ne : (a : ZMod p) ≠ 0 := fun h0 =>
            hpp.not_dvd_one
              (hcop.gcd_eq_one ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff a p).mp h0) hpn)
          obtain ⟨t, ht⟩ := hkors p hpp hpn
          have hp_dvd : p ∣ a ^ (n - 1) - 1 := by
            rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hpow_gt1.le, Nat.cast_pow, Nat.cast_one,
              ht, pow_mul, ZMod.pow_card_sub_one_eq_one haZ_ne, one_pow, sub_self]
          exact le_trans hfac_le1 ((hpp.dvd_iff_one_le_factorization (by omega)).mp hp_dvd)
        · rw [Nat.factorization_eq_zero_of_not_prime _ hpp]
          exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
        exact Nat.zero_le _

private theorem dvd_pred_of_dvd_mul_pred {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : b - 1 ∣ a * b - 1) : b - 1 ∣ a - 1 := by
  have hmul : a * b = a * (b - 1) + a := by
    calc a * b = a * (b - 1 + 1) := congrArg (a * ·) (Nat.sub_add_cancel hb).symm
      _ = a * (b - 1) + a := by ring
  rw [show a - 1 = (a * b - 1) - a * (b - 1) by omega]
  exact Nat.dvd_sub h (dvd_mul_left (b - 1) a)

private theorem isCarmichael_mul_three_primes {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h1 : p - 1 ∣ p * q * r - 1) (h2 : q - 1 ∣ p * q * r - 1) (h3 : r - 1 ∣ p * q * r - 1) :
    IsCarmichael (p * q * r) := by
  rw [korselt_carmichael_iff]
  have hpq4 : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
  have hpqr8 : 8 ≤ p * q * r := Nat.mul_le_mul hpq4 hr.two_le
  refine ⟨by omega, Nat.not_prime_mul (by omega) hr.ne_one, ?_, fun s hs hsn => ?_⟩
  · rw [mul_assoc, Nat.squarefree_mul_iff]
    refine ⟨((Nat.coprime_primes hp hq).mpr hpq).mul_right ((Nat.coprime_primes hp hr).mpr hpr),
      hp.squarefree, Nat.squarefree_mul_iff.mpr
        ⟨(Nat.coprime_primes hq hr).mpr hqr, hq.squarefree, hr.squarefree⟩⟩
  · rcases hs.dvd_mul.mp hsn with hspq | hsr
    · rcases hs.dvd_mul.mp hspq with hsp | hsq
      · exact (Nat.prime_dvd_prime_iff_eq hs hp).mp hsp ▸ h1
      · exact (Nat.prime_dvd_prime_iff_eq hs hq).mp hsq ▸ h2
    · exact (Nat.prime_dvd_prime_iff_eq hs hr).mp hsr ▸ h3

private theorem isCarmichael_odd_and_three_primeFactors {n : ℕ} (hc : IsCarmichael n) :
    Odd n ∧ 3 ≤ n.primeFactors.card := by
  obtain ⟨hn3, hnp, hsq, hkors⟩ := korselt_carmichael_iff.mp hc
  have hpf_prod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsq
  have hcard_ge2 : 2 ≤ n.primeFactors.card := by
    by_contra hlt2
    rcases (by omega : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1) with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hpf_prod
      omega
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
      have hp_mem : p ∈ n.primeFactors := hp_eq ▸ Finset.mem_singleton_self p
      rw [hp_eq, Finset.prod_singleton] at hpf_prod
      exact hnp (hpf_prod ▸ Nat.prime_of_mem_primeFactors hp_mem)
  have hodd : Odd n := by
    rw [Nat.odd_iff]
    by_contra hne1
    have h2_mem : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by omega, by omega⟩
    have her_ne : (n.primeFactors.erase 2).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem h2_mem]
      omega
    obtain ⟨p, hp_er⟩ := her_ne
    have hp_mem := (Finset.mem_erase.mp hp_er).right
    have hpp := Nat.prime_of_mem_primeFactors hp_mem
    have h2_p1 : 2 ∣ p - 1 := by
      obtain ⟨t, rfl⟩ := hpp.odd_of_ne_two (Finset.mem_erase.mp hp_er).left
      exact ⟨t, by omega⟩
    have h2_n1 : 2 ∣ n - 1 := dvd_trans h2_p1 (hkors p hpp (Nat.dvd_of_mem_primeFactors hp_mem))
    omega
  refine ⟨hodd, ?_⟩
  by_contra hlt3
  obtain ⟨p, q, hne, hpair⟩ := Finset.card_eq_two.mp (by omega : n.primeFactors.card = 2)
  wlog hlt_pq : p < q generalizing p q
  · exact this q p hne.symm (Finset.pair_comm p q ▸ hpair)
      (lt_of_le_of_ne (not_lt.mp hlt_pq) hne.symm)
  have hp_mem : p ∈ n.primeFactors := hpair ▸ Finset.mem_insert_self p {q}
  have hq_mem : q ∈ n.primeFactors := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
  have hpp := Nat.prime_of_mem_primeFactors hp_mem
  have hqp := Nat.prime_of_mem_primeFactors hq_mem
  have hnq : n = p * q := by rw [← hpf_prod, hpair, Finset.prod_pair hne]
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hpp.one_lt)
    (dvd_pred_of_dvd_mul_pred hpp.pos hqp.pos
      (hnq ▸ hkors q hqp (Nat.dvd_of_mem_primeFactors hq_mem)))
  have := hpp.two_le
  have := hqp.two_le
  omega

private theorem not_korselt_triple_lt_561 {p q r : ℕ}
    (hpp : p.Prime) (hqp : q.Prime) (hrp : r.Prime)
    (hp3 : 3 ≤ p) (hp_odd : Odd p) (hq_odd : Odd q) (hr_odd : Odd r)
    (hpq : p < q) (hqr : q < r) (hlt : p * q * r < 561)
    (hr_kors : r - 1 ∣ p * q * r - 1) (hq_kors : q - 1 ∣ p * q * r - 1) : False := by
  have hp2 := Nat.odd_iff.mp hp_odd
  have hq2 := Nat.odd_iff.mp hq_odd
  have hr2 := Nat.odd_iff.mp hr_odd
  have hq9 : q ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ hqp)
  have hr15 : r ≠ 15 := fun h => (by decide : ¬ Nat.Prime 15) (h ▸ hrp)
  have hp_mem : p ∈ ([3, 5] : List ℕ) := by
    have : p < 7 := by
      by_contra h
      have : 7 * 11 * 13 ≤ p * q * r :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hq_mem : q ∈ ([5, 7, 11] : List ℕ) := by
    have : q < 13 := by
      by_contra h
      have : 3 * 13 * 17 ≤ p * q * r := Nat.mul_le_mul (Nat.mul_le_mul hp3 (by omega)) (by omega)
      omega
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hr_lt : r < 38 := by
    by_contra h
    have : 3 * 5 * 38 ≤ p * q * r := Nat.mul_le_mul (Nat.mul_le_mul hp3 (by omega)) (by omega)
    omega
  have hr_mod3 : r % 3 ≠ 0 := fun h3 => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hrp).mp (Nat.dvd_of_mod_eq_zero h3)
    omega
  have hno : ∀ p ∈ ([3, 5] : List ℕ), ∀ q ∈ ([5, 7, 11] : List ℕ), ∀ r ∈ List.range 38,
      p < q → q < r → p * q * r < 561 → r % 2 ≠ 0 → r % 3 ≠ 0 →
      r - 1 ∣ p * q - 1 → ¬ (q - 1 ∣ p * q * r - 1) := by decide
  exact hno p hp_mem q hq_mem r (List.mem_range.mpr hr_lt) hpq hqr hlt (by omega) hr_mod3
    (dvd_pred_of_dvd_mul_pred (mul_pos hpp.pos hqp.pos) hrp.pos hr_kors) hq_kors

private theorem not_isCarmichael_of_lt_561 {n : ℕ} (hnlt : n < 561) (hc : IsCarmichael n) :
    False := by
  obtain ⟨hodd, hcard3⟩ := isCarmichael_odd_and_three_primeFactors hc
  obtain ⟨_, _, hsq, hkors⟩ := korselt_carmichael_iff.mp hc
  let l := n.primeFactors.sort (· ≤ ·)
  have hlen : 3 ≤ l.length := by simpa [l] using hcard3
  have hsorted : l.Pairwise (· < ·) :=
    ((n.primeFactors.pairwise_sort (· ≤ ·)).and (n.primeFactors.sort_nodup (· ≤ ·))).imp
      fun h => lt_of_le_of_ne h.1 h.2
  have hprod : l.prod = n := by
    calc l.prod = (↑l : Multiset ℕ).prod := (Multiset.prod_coe l).symm
      _ = ∏ x ∈ n.primeFactors, x := (n.primeFactors.sort_eq (· ≤ ·)) ▸ Finset.prod_val _
      _ = n := Nat.prod_primeFactors_of_squarefree hsq
  have hmem_l : ∀ x ∈ l, x.Prime ∧ 3 ≤ x ∧ Odd x ∧ x ∣ n := fun x hx => by
    have hpf : x ∈ n.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hx
    have hxp := Nat.prime_of_mem_primeFactors hpf
    have hxn := Nat.dvd_of_mem_primeFactors hpf
    have hx2 : x ≠ 2 := fun h2 => by
      have := Nat.odd_iff.mp hodd
      have := h2 ▸ hxn
      omega
    have hx3 : 3 ≤ x := Nat.lt_of_le_of_ne hxp.two_le hx2.symm
    exact ⟨hxp, hx3, hxp.odd_of_ne_two hx2, hxn⟩
  match hl : l with
  | [] | [_] | [_, _] => simp at hlen
  | p :: q :: r :: rest =>
    rw [List.pairwise_cons, List.pairwise_cons] at hsorted
    obtain ⟨hpp, hp3, hp_odd, _⟩ := hmem_l p (by simp)
    obtain ⟨hqp, _, hq_odd, hqn⟩ := hmem_l q (by simp)
    obtain ⟨hrp, _, hr_odd, hrn⟩ := hmem_l r (by simp)
    have hrest : rest = [] := by
      cases rest with
      | nil => rfl
      | cons s tail =>
        rw [List.pairwise_cons] at hsorted
        have hpq := hsorted.1 q (by simp)
        have hqr := hsorted.2.1 r (by simp)
        have hrs := hsorted.2.2.1 s (by simp)
        have hq2 := Nat.odd_iff.mp hq_odd
        have hr2 := Nat.odd_iff.mp hr_odd
        have ht1 : 1 ≤ tail.prod := Nat.pos_of_ne_zero <| List.prod_ne_zero fun h0 =>
          (hmem_l 0 (by simp [h0])).1.ne_zero rfl
        simp only [List.prod_cons] at hprod
        have : 3 * (5 * (7 * (8 * 1))) ≤ p * (q * (r * (s * tail.prod))) :=
          Nat.mul_le_mul hp3 (Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) ht1)))
        omega
    subst hrest
    have hn_eq : n = p * q * r := by
      simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
      linarith
    exact not_korselt_triple_lt_561 hpp hqp hrp hp3 hp_odd hq_odd hr_odd
      (hsorted.1 q (by simp)) (hsorted.2.1 r (by simp))
      (hn_eq ▸ hnlt) (hn_eq ▸ hkors r hrp hrn) (hn_eq ▸ hkors q hqp hqn)

/-- Every Carmichael number is odd with at least `3` prime factors; `561, 1105, 1729` are
Carmichael numbers and `561` is strictly the smallest. -/
theorem carmichael_structure_and_witnesses :
    (∀ n : ℕ, IsCarmichael n → Odd n ∧ 3 ≤ n.primeFactors.card) ∧
      IsCarmichael 561 ∧ IsCarmichael 1105 ∧ IsCarmichael 1729 ∧
      (∀ n : ℕ, n < 561 → ¬ IsCarmichael n) := by
  refine ⟨fun _ => isCarmichael_odd_and_three_primeFactors, ?_, ?_, ?_,
    fun _ => not_isCarmichael_of_lt_561⟩
  · simpa using isCarmichael_mul_three_primes (p := 3) (q := 11) (r := 17)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · simpa using isCarmichael_mul_three_primes (p := 5) (q := 13) (r := 17)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  · simpa using isCarmichael_mul_three_primes (p := 7) (q := 13) (r := 19)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

/-- Computable bounded-search decidability of membership in `AddSubmonoid.closure ({a, b} : Set ℕ)`.
Scoped so global `AddSubmonoid.closure` typeclass synthesis is unaffected. -/
scoped instance instDecidableMemClosurePair (a b : ℕ) :
    DecidablePred (· ∈ AddSubmonoid.closure ({a, b} : Set ℕ)) := fun m =>
  decidable_of_iff
    ((List.range (m + 1)).any fun x => (List.range (m + 1)).any fun y =>
      decide (x * a + y * b = m))
    (by
      dsimp only
      rw [AddSubmonoid.mem_closure_pair]
      simp only [smul_eq_mul, List.any_eq_true, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨x, _, y, _, h⟩
        exact ⟨x, y, h⟩
      · rintro ⟨x, y, h⟩
        refine ⟨if a = 0 then 0 else x, ?_, if b = 0 then 0 else y, ?_, ?_⟩
        · split_ifs with ha
          · exact Nat.succ_pos m
          · have : x * 1 ≤ x * a := Nat.mul_le_mul_left x (Nat.pos_of_ne_zero ha)
            omega
        · split_ifs with hb
          · exact Nat.succ_pos m
          · have : y * 1 ≤ y * b := Nat.mul_le_mul_left y (Nat.pos_of_ne_zero hb)
            omega
        · rcases eq_or_ne a 0 with rfl | ha <;> rcases eq_or_ne b 0 with rfl | hb
          · simpa using h
          · simpa [hb] using h
          · simpa [ha] using h
          · simpa [ha, hb] using h)

private theorem exists_canon_pair_rep {a b : ℕ} (ha : 2 ≤ a) (hcop : Nat.Coprime a b) (m : ℕ) :
    ∃ (z : ℤ) (y : ℕ), y < a ∧ (m : ℤ) = z * (a : ℤ) + (y : ℤ) * (b : ℤ) := by
  have hbez : (a : ℤ) * Int.gcdA (a : ℤ) (b : ℤ) + (b : ℤ) * Int.gcdB (a : ℤ) (b : ℤ) = 1 := by
    have h1 := (Int.gcd_eq_gcd_ab (a : ℤ) (b : ℤ)).symm
    rw [show Int.gcd (a : ℤ) (b : ℤ) = 1 from hcop.gcd_eq_one] at h1
    simpa using h1
  let yZ : ℤ := ((m : ℤ) * Int.gcdB (a : ℤ) (b : ℤ)) % (a : ℤ)
  have hyZ_nonneg : 0 ≤ yZ := Int.emod_nonneg _ (by omega)
  have hyZ_lt : yZ < (a : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hdiv := Int.mul_ediv_add_emod ((m : ℤ) * Int.gcdB (a : ℤ) (b : ℤ)) (a : ℤ)
  refine ⟨(m : ℤ) * Int.gcdA (a : ℤ) (b : ℤ) +
      (b : ℤ) * (((m : ℤ) * Int.gcdB (a : ℤ) (b : ℤ)) / (a : ℤ)), yZ.toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hyZ_nonneg]
  linear_combination -(m : ℤ) * hbez - (b : ℤ) * hdiv

private theorem mem_closure_pair_iff_nonneg {a b m : ℕ} (ha : 2 ≤ a) (hcop : Nat.Coprime a b)
    {z : ℤ} {y : ℕ} (hy : y < a) (hm_eq : (m : ℤ) = z * (a : ℤ) + (y : ℤ) * (b : ℤ)) :
    m ∈ AddSubmonoid.closure ({a, b} : Set ℕ) ↔ 0 ≤ z := by
  rw [AddSubmonoid.mem_closure_pair]
  simp only [smul_eq_mul]
  constructor
  · rintro ⟨x, y', hxy⟩
    have hxyZ : (x : ℤ) * (a : ℤ) + (y' : ℤ) * (b : ℤ) = z * (a : ℤ) + (y : ℤ) * (b : ℤ) := by
      rw [← hm_eq]
      exact_mod_cast hxy
    have hcopZ : IsCoprime (a : ℤ) (b : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
    have ha_dvd : (a : ℤ) ∣ ((y' : ℤ) - (y : ℤ)) * (b : ℤ) := ⟨z - (x : ℤ), by linarith⟩
    obtain ⟨k, hk⟩ := hcopZ.dvd_of_dvd_mul_right ha_dvd
    have hk0 : 0 ≤ k := by
      by_contra hneg
      nlinarith
    have hy_le : (y : ℤ) ≤ (y' : ℤ) := by nlinarith
    nlinarith
  · intro hz0
    refine ⟨z.toNat, y, ?_⟩
    have h1 := Int.toNat_of_nonneg hz0
    zify
    rw [h1]
    linarith

private theorem sylvester_mirror_duality {a b : ℕ} (ha : 2 ≤ a)
    (hcop : Nat.Coprime a b) (hg_add : (a * b - a - b) + a + b = a * b)
    {m : ℕ} (hm : m ≤ a * b - a - b) :
    m ∈ AddSubmonoid.closure ({a, b} : Set ℕ) ↔
      a * b - a - b - m ∉ AddSubmonoid.closure ({a, b} : Set ℕ) := by
  obtain ⟨z, y, hy, hm_eq⟩ := exists_canon_pair_rep ha hcop m
  have hgm_eq : ((a * b - a - b - m : ℕ) : ℤ) =
      (-1 - z) * (a : ℤ) + ((a - 1 - y : ℕ) : ℤ) * (b : ℤ) := by
    have hgZ : ((a * b - a - b : ℕ) : ℤ) + (a : ℤ) + (b : ℤ) = (a : ℤ) * (b : ℤ) := by
      exact_mod_cast hg_add
    rw [Nat.cast_sub hm, Nat.cast_sub (by omega : y ≤ a - 1), Nat.cast_sub (by omega : 1 ≤ a),
      Nat.cast_one]
    linarith
  rw [mem_closure_pair_iff_nonneg ha hcop hy hm_eq,
    mem_closure_pair_iff_nonneg ha hcop (by omega) hgm_eq]
  omega

/-- **Sylvester's Mirror Duality & Exact Gap Count** (1884) over
`AddSubmonoid.closure ({a, b} : Set ℕ)`, extending Mathlib's
`frobeniusNumber_pair` (`Mathlib.NumberTheory.FrobeniusNumber`). -/
theorem sylvester_frobenius_coin_theorem {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcop : Nat.Coprime a b)
    [DecidablePred (· ∈ AddSubmonoid.closure ({a, b} : Set ℕ))] :
    (∀ m : ℕ, m ≤ a * b - a - b →
      (m ∈ AddSubmonoid.closure ({a, b} : Set ℕ) ↔
        a * b - a - b - m ∉ AddSubmonoid.closure ({a, b} : Set ℕ))) ∧
    ((Finset.range (a * b)).filter
      (fun m => m ∉ AddSubmonoid.closure ({a, b} : Set ℕ))).card =
      (a - 1) * (b - 1) / 2 := by
  let g := a * b - a - b
  have hab_ge : a + b < a * b := by
    have hne : a ≠ b := fun h => by
      subst h
      rw [Nat.coprime_self] at hcop
      omega
    rcases (by omega : 3 ≤ a ∨ 3 ≤ b) with ha3 | hb3 <;> nlinarith
  have hg_add : g + a + b = a * b := by
    dsimp only [g]
    omega
  have hall_gt : ∀ m : ℕ, g < m → m ∈ AddSubmonoid.closure ({a, b} : Set ℕ) :=
    (frobeniusNumber_iff.mp (frobeniusNumber_pair hcop (by omega) (by omega))).right
  have hmirror : ∀ m : ℕ, m ≤ g →
      (m ∈ AddSubmonoid.closure ({a, b} : Set ℕ) ↔
        g - m ∉ AddSubmonoid.closure ({a, b} : Set ℕ)) :=
    fun _ hm => sylvester_mirror_duality ha hcop hg_add hm
  refine ⟨hmirror, ?_⟩
  have hfilt_eq :
      (Finset.range (a * b)).filter (fun m => m ∉ AddSubmonoid.closure ({a, b} : Set ℕ)) =
      (Finset.range (g + 1)).filter (fun m => m ∉ AddSubmonoid.closure ({a, b} : Set ℕ)) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨_, hnot⟩ => ⟨?_, hnot⟩, fun ⟨_, hnot⟩ => ⟨by omega, hnot⟩⟩
    by_contra hge
    exact hnot (hall_gt m (by omega))
  rw [hfilt_eq]
  have hbij : ((Finset.range (g + 1)).filter (· ∈ AddSubmonoid.closure ({a, b} : Set ℕ))).card =
      ((Finset.range (g + 1)).filter (· ∉ AddSubmonoid.closure ({a, b} : Set ℕ))).card := by
    refine Finset.card_bij (fun m _ => g - m) ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      exact ⟨by omega, (hmirror m (by omega)).mp hm.right⟩
    · intro m₁ hm₁ m₂ hm₂ h
      have := Finset.mem_range.mp (Finset.mem_filter.mp hm₁).left
      have := Finset.mem_range.mp (Finset.mem_filter.mp hm₂).left
      omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      refine ⟨g - m, ⟨by omega, ?_⟩, by omega⟩
      have hmir := hmirror (g - m) (by omega)
      rw [show g - (g - m) = m by omega] at hmir
      exact hmir.mpr hm.right
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range (g + 1))
    (p := (· ∈ AddSubmonoid.closure ({a, b} : Set ℕ)))
  rw [Finset.card_range] at hsum
  have hg1 : g + 1 = (a - 1) * (b - 1) := by
    zify [show 1 ≤ a by omega, show 1 ≤ b by omega]
    have hgZ : (g : ℤ) + (a : ℤ) + (b : ℤ) = (a : ℤ) * (b : ℤ) := by exact_mod_cast hg_add
    linarith
  omega

end Cslib.NumberTheory.ZsigmondyAndWolstenholme
