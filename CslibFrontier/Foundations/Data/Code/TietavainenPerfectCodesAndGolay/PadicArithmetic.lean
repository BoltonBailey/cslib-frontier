/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic

import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.HammingAndRepetition
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Lloyd
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Elementary `p`-adic Valuation and Prime-Power Lloyd Length Lower Bounds

This module provides a self-contained, `Real`-free `p`-adic arithmetic layer for natural numbers
and applies it to the Lloyd polynomial factorization of a prime-power `e`-perfect code:

1. **Elementary `p`-adic valuation and prime-to-`p` part:** `padicValAux` and `primeToPartAux`
   with uniqueness, multiplicativity, Legendre's factorial bound, and a valuation-spacing bound on
   `e` consecutive integers.
2. **Prime-power Lloyd root product and length lower bound:** evaluating the split Lloyd polynomial
   at `0` and `1` yields `(∏ i, primeToPartAux p (x i)) = primeToPartAux p e!`
   (`primePow_lloyd_prod_primeToPart`) and `p ^ (e * f - (e - 2) / (p - 1)) + 1 ≤ n`
   (`primePow_lloyd_length_lb`).

## Main results

* `Cslib.Code.TietavainenGolay.primeToPart_mul_pow_padicVal`: exact factorization
  `primeToPartAux p m * p ^ padicValAux p m = m`.
* `Cslib.Code.TietavainenGolay.primePow_lloyd_prod_primeToPart`: prime-to-`p` root product
  identity `(∏ i, primeToPartAux p (x i)) = primeToPartAux p e!`.
* `Cslib.Code.TietavainenGolay.primePow_lloyd_length_lb`: exponential block-length lower bound
  `p ^ (e * f - (e - 2) / (p - 1)) + 1 ≤ n` over prime-power alphabets `|α| = p^f`.

## Implementation notes

* `padicValAux` and `primeToPartAux` are kept as lightweight `WellFounded.fix` definitions on `ℕ`
  to keep this structural split minimal and avoid pulling in `Nat.factorization` / `padicValNat`
  imports; they can be migrated to Mathlib's `padicValNat` and `Nat.factorization` in a follow-up.
* `primePow_lloyd_length_lb` concentrates `v_p(∏_{j < e} (m - j)) ≥ e * f` onto the maximizing
  factor `m - j₀`, bounding the other `e - 1` factors against `v_p((e - 1)!) ≤ (e - 2)/(p - 1)`.
-/

assert_not_exists Real

public section

namespace Cslib.Code.TietavainenGolay

open Finset

universe u

section PadicArithmetic

/-- Elementary `p`-adic valuation `v_p(m)` defined by well-founded division by `p`. -/
@[expose] def padicValAux (p : ℕ) : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf fun m ih =>
    if h : 2 ≤ p ∧ m ≠ 0 ∧ p ∣ m then
      ih (m / p) (Nat.div_lt_self (Nat.pos_of_ne_zero h.right.left) (by omega)) + 1
    else 0

/-- Elementary prime-to-`p` part of `m`, satisfying
`primeToPartAux p m * p ^ padicValAux p m = m`. -/
@[expose] def primeToPartAux (p : ℕ) : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf fun m ih =>
    if h : 2 ≤ p ∧ m ≠ 0 ∧ p ∣ m then
      ih (m / p) (Nat.div_lt_self (Nat.pos_of_ne_zero h.right.left) (by omega))
    else m

private lemma padicValAux_eq (p m : ℕ) :
    padicValAux p m =
      if 2 ≤ p ∧ m ≠ 0 ∧ p ∣ m then padicValAux p (m / p) + 1 else 0 := by
  unfold padicValAux
  rw [WellFounded.fix_eq]
  split_ifs <;> rfl

private lemma primeToPartAux_eq (p m : ℕ) :
    primeToPartAux p m =
      if 2 ≤ p ∧ m ≠ 0 ∧ p ∣ m then primeToPartAux p (m / p) else m := by
  unfold primeToPartAux
  rw [WellFounded.fix_eq]
  split_ifs <;> rfl

/-- Fundamental factorization `primeToPartAux p m * p ^ padicValAux p m = m`. -/
lemma primeToPart_mul_pow_padicVal (p m : ℕ) :
    primeToPartAux p m * p ^ padicValAux p m = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [primeToPartAux_eq, padicValAux_eq]
    split_ifs with h
    · rcases h with ⟨hp2, hm0, hdvd⟩
      have hlt : m / p < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by omega)
      rw [pow_succ, ← mul_assoc, ih (m / p) hlt, Nat.div_mul_cancel hdvd]
    · simp

/-- For `p ≥ 2` and `m ≠ 0`, `p` does not divide `primeToPartAux p m`. -/
lemma not_dvd_primeToPart {p m : ℕ} (hp2 : 2 ≤ p) (hm0 : m ≠ 0) :
    ¬ p ∣ primeToPartAux p m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [primeToPartAux_eq]
    split_ifs with h
    · rcases h with ⟨_, _, hdvd⟩
      have hlt : m / p < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by omega)
      have hne0 : m / p ≠ 0 := by
        intro h0
        have hc := Nat.div_mul_cancel hdvd
        rw [h0, zero_mul] at hc
        exact hm0 hc.symm
      exact ih (m / p) hlt hne0
    · intro hdvd
      exact h ⟨hp2, hm0, hdvd⟩

/-- The prime-to-`p` part of a nonzero natural number is at least `1`. -/
lemma primeToPart_pos {p m : ℕ} (hm0 : m ≠ 0) : 1 ≤ primeToPartAux p m := by
  have h := primeToPart_mul_pow_padicVal p m
  by_contra hlt
  have h0 : primeToPartAux p m = 0 := by omega
  rw [h0, zero_mul] at h
  exact hm0 h.symm

/-- The prime-to-`p` part of `m` never exceeds `m`. -/
lemma primeToPart_le (p m : ℕ) : primeToPartAux p m ≤ m := by
  cases hm : m with
  | zero =>
    rw [primeToPartAux_eq]
    simp
  | succ k =>
    by_cases hp : p = 0
    · subst hp
      rw [primeToPartAux_eq]
      simp
    · have h := primeToPart_mul_pow_padicVal p (k + 1)
      have hpow : 1 ≤ p ^ padicValAux p (k + 1) := Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hp)
      calc primeToPartAux p (k + 1) = primeToPartAux p (k + 1) * 1 := (mul_one _).symm
        _ ≤ primeToPartAux p (k + 1) * p ^ padicValAux p (k + 1) := Nat.mul_le_mul_left _ hpow
        _ = k + 1 := h

/-- Uniqueness of the decomposition `m = a * p ^ v` with `¬ p ∣ a` for any `p ≥ 2`. -/
lemma primeToPart_and_padicVal_unique {p m a v : ℕ} (hp2 : 2 ≤ p)
    (hndvd : ¬ p ∣ a) (heq : a * p ^ v = m) :
    primeToPartAux p m = a ∧ padicValAux p m = v := by
  have ha0 : a ≠ 0 := fun h0 => hndvd (h0 ▸ dvd_zero p)
  have hm0 : m ≠ 0 := heq ▸ mul_ne_zero ha0 (pow_ne_zero v (by omega))
  have hfac := primeToPart_mul_pow_padicVal p m
  have hnd2 := not_dvd_primeToPart hp2 hm0
  have hv_eq : padicValAux p m = v := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcancel : primeToPartAux p m = a * p ^ (v - padicValAux p m) := by
        have hpos : 0 < p ^ padicValAux p m := Nat.pow_pos (by omega)
        apply Nat.eq_of_mul_eq_mul_right hpos
        rw [hfac, mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le, heq]
      apply hnd2
      rw [hcancel]
      exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) a
    · have hcancel : a = primeToPartAux p m * p ^ (padicValAux p m - v) := by
        have hpos : 0 < p ^ v := Nat.pow_pos (by omega)
        apply Nat.eq_of_mul_eq_mul_right hpos
        rw [heq, mul_assoc, ← pow_add, Nat.sub_add_cancel hgt.le, hfac]
      apply hndvd
      rw [hcancel]
      exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
  refine ⟨?_, hv_eq⟩
  rw [hv_eq] at hfac
  exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) (hfac.trans heq.symm)

/-- Multiplicativity of `primeToPartAux` and additivity of `padicValAux` for prime `p`. -/
lemma padicVal_mul {p a b : ℕ} (hp : Nat.Prime p) (ha : a ≠ 0) (hb : b ≠ 0) :
    primeToPartAux p (a * b) = primeToPartAux p a * primeToPartAux p b ∧
    padicValAux p (a * b) = padicValAux p a + padicValAux p b := by
  apply primeToPart_and_padicVal_unique hp.two_le
  · intro hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact not_dvd_primeToPart hp.two_le ha h
    · exact not_dvd_primeToPart hp.two_le hb h
  · calc primeToPartAux p a * primeToPartAux p b * p ^ (padicValAux p a + padicValAux p b)
        = (primeToPartAux p a * p ^ padicValAux p a) *
            (primeToPartAux p b * p ^ padicValAux p b) := by
          rw [pow_add]
          ring
      _ = a * b := by rw [primeToPart_mul_pow_padicVal, primeToPart_mul_pow_padicVal]

private lemma primeToPart_prod {ι : Type*} (s : Finset ι) {p : ℕ} (hp : Nat.Prime p)
    (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    primeToPartAux p (∏ i ∈ s, f i) = ∏ i ∈ s, primeToPartAux p (f i) ∧
    padicValAux p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValAux p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact primeToPart_and_padicVal_unique hp.two_le hp.not_dvd_one (by simp)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : (∏ i ∈ s, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hmul := padicVal_mul hp ha0 hs0
    have hih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact ⟨hmul.left.trans (by rw [hih.left]), hmul.right.trans (by rw [hih.right])⟩

/-- Prime-to-`p` part and `p`-adic valuation of `p ^ k` for any `p ≥ 2`. -/
lemma padicVal_pow_self {p k : ℕ} (hp2 : 2 ≤ p) :
    primeToPartAux p (p ^ k) = 1 ∧ padicValAux p (p ^ k) = k :=
  primeToPart_and_padicVal_unique hp2
    (Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one (by omega)) (one_mul _)

/-- Witness that `m = a * p ^ v` with `a ≥ 2` and `¬ p ∣ a` cannot have `primeToPartAux p m = 1`. -/
lemma primeToPart_ne_one_of_factor {p m a v : ℕ} (hp2 : 2 ≤ p)
    (hfac : m = a * p ^ v) (hpnd : ¬ p ∣ a) (ha2 : 2 ≤ a)
    (hp1 : primeToPartAux p m = 1) : False := by
  have huniq := (primeToPart_and_padicVal_unique hp2 hpnd hfac.symm).left
  omega

/-- Divisibility `p ^ k ∣ m` is equivalent to `k ≤ padicValAux p m`. -/
private lemma pow_dvd_iff_le_padicVal {p m k : ℕ} (hp : Nat.Prime p) (hm0 : m ≠ 0) :
    p ^ k ∣ m ↔ k ≤ padicValAux p m := by
  constructor
  · rintro ⟨c, rfl⟩
    have hc0 : c ≠ 0 := fun h0 => hm0 (by rw [h0, mul_zero])
    have hmul := padicVal_mul hp (pow_ne_zero k hp.ne_zero) hc0
    rw [hmul.right, (padicVal_pow_self hp.two_le).right]
    omega
  · intro hle
    refine ⟨primeToPartAux p m * p ^ (padicValAux p m - k), ?_⟩
    symm
    calc p ^ k * (primeToPartAux p m * p ^ (padicValAux p m - k))
        = primeToPartAux p m * (p ^ (padicValAux p m - k) * p ^ k) := by ring
      _ = primeToPartAux p m * p ^ padicValAux p m := by
            rw [← pow_add, Nat.sub_add_cancel hle]
      _ = m := primeToPart_mul_pow_padicVal p m

private lemma padicVal_factorial_rec {p : ℕ} (hp : Nat.Prime p) (m : ℕ) :
    padicValAux p m.factorial = m / p + padicValAux p (m / p).factorial := by
  induction m with
  | zero =>
    rw [Nat.factorial_zero, Nat.zero_div, Nat.factorial_zero, zero_add]
  | succ m ih =>
    rw [Nat.factorial_succ, (padicVal_mul hp (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m)).right,
      ih]
    by_cases hd : p ∣ m + 1
    · obtain ⟨k, hk⟩ := hd
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        omega
      have hdiv1 : (m + 1) / p = k := by rw [hk, Nat.mul_div_right k hp.pos]
      have hdiv2 : m / p = k - 1 := by
        have hlt : m = p * (k - 1) + (p - 1) := by
          have hpk : p * (k - 1) + p = p * k := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel hk_pos]
          have hp_pos := hp.pos
          omega
        have hp_lt : p - 1 < p := by
          have hp2 := hp.two_le
          omega
        rw [hlt, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hp_lt, add_zero]
      have hp_val : padicValAux p p = 1 := by
        simpa using (padicVal_pow_self (k := 1) hp.two_le).right
      have hvp : padicValAux p (m + 1) = padicValAux p k + 1 := by
        rw [hk, (padicVal_mul hp hp.ne_zero (by omega)).right, hp_val]
        omega
      have hk_succ : k = (k - 1) + 1 := by omega
      have hfac_k : padicValAux p k.factorial =
          padicValAux p k + padicValAux p (k - 1).factorial := by
        conv_lhs => rw [hk_succ, Nat.factorial_succ, ← hk_succ]
        exact (padicVal_mul hp (by omega) (Nat.factorial_ne_zero _)).right
      rw [hdiv1, hdiv2, hvp, hfac_k]
      omega
    · have hvp0 : padicValAux p (m + 1) = 0 := by
        rw [padicValAux_eq]
        simp [hd]
      have hdiv_eq : (m + 1) / p = m / p := by
        have hmod : (m + 1) % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
        have hm := Nat.div_add_mod m p
        have hm1 := Nat.div_add_mod (m + 1) p
        have hlt1 := Nat.mod_lt m hp.pos
        have hlt2 := Nat.mod_lt (m + 1) hp.pos
        have hle : m / p ≤ (m + 1) / p := Nat.div_le_div_right (Nat.le_succ m)
        by_contra hne
        have hlt : m / p < (m + 1) / p := by omega
        have hstep : p * (m / p) + p ≤ p * ((m + 1) / p) := by
          rw [← Nat.mul_add_one]
          exact Nat.mul_le_mul_left p hlt
        omega
      rw [hvp0, hdiv_eq, zero_add]

private lemma legendre_padicVal_factorial_le {p m : ℕ} (hp : Nat.Prime p) :
    (p - 1) * padicValAux p m.factorial ≤ m - 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [padicVal_factorial_rec hp m]
    by_cases hmp : m < p
    · have h0 : m / p = 0 := Nat.div_eq_of_lt hmp
      have h1_val : padicValAux p 1 = 0 := by
        simpa using (padicVal_pow_self (k := 0) hp.two_le).right
      rw [h0, Nat.factorial_zero, h1_val]
      omega
    · have hp1 : 1 ≤ p := hp.pos
      have hdiv_pos : 1 ≤ m / p := Nat.div_pos (by omega) hp.pos
      have hdiv_lt : m / p < m := Nat.div_lt_self (by omega) hp.one_lt
      have hih := ih (m / p) hdiv_lt
      have hdm : p * (m / p) ≤ m := Nat.mul_div_le m p
      calc
        (p - 1) * (m / p + padicValAux p (m / p).factorial)
            = (p - 1) * (m / p) + (p - 1) * padicValAux p (m / p).factorial := Nat.mul_add _ _ _
        _ ≤ (p - 1) * (m / p) + (m / p - 1) := Nat.add_le_add_left hih _
        _ = p * (m / p) - 1 := by
              have hmul : (p - 1) * (m / p) + m / p = p * (m / p) := by
                rw [← Nat.add_one_mul, Nat.sub_add_cancel hp1]
              omega
        _ ≤ m - 1 := Nat.sub_le_sub_right hdm 1

/-- Distance product around an index `j₀ ∈ range e`:
`∏_{j ∈ (range e).erase j₀} |j - j₀| = j₀! * (e - 1 - j₀)!`. -/
private lemma prod_erase_abs_sub_eq_factorial {e j₀ : ℕ} (hj₀ : j₀ ∈ range e) :
    ∏ j ∈ (range e).erase j₀, (if j < j₀ then j₀ - j else j - j₀) =
      j₀.factorial * (e - 1 - j₀).factorial := by
  have hj₀e : j₀ < e := Finset.mem_range.mp hj₀
  set L := ((range e).erase j₀).filter fun j => j < j₀
  set R := ((range e).erase j₀).filter fun j => ¬ j < j₀
  have hpart : (range e).erase j₀ = L ∪ R := by
    ext j
    simp only [L, R, mem_union, mem_filter]
    tauto
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro j hL hR
    exact (Finset.mem_filter.mp hR).right (Finset.mem_filter.mp hL).right
  rw [hpart, Finset.prod_union hdisj]
  congr 1
  · have hL : L = range j₀ := by
      ext j
      simp only [L, mem_filter, mem_erase, mem_range]
      omega
    rw [hL]
    have hL_prod : ∏ j ∈ range j₀, (if j < j₀ then j₀ - j else j - j₀) =
        ∏ j ∈ range j₀, (j + 1) := by
      refine Finset.prod_bij (fun j _ => j₀ - 1 - j) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb h
        have ha' := Finset.mem_range.mp ha
        have hb' := Finset.mem_range.mp hb
        omega
      · intro a ha
        have ha' := Finset.mem_range.mp ha
        exact ⟨j₀ - 1 - a, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        simp only [hj', ite_true]
        omega
    rw [hL_prod, Finset.prod_range_add_one_eq_factorial]
  · have hR : ∏ j ∈ R, (if j < j₀ then j₀ - j else j - j₀) =
        ∏ t ∈ range (e - 1 - j₀), (t + 1) := by
      refine Finset.prod_bij (fun j _ => j - j₀ - 1) ?_ ?_ ?_ ?_
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjer, hnot⟩
        rcases Finset.mem_erase.mp hjer with ⟨hjne, hje⟩
        have hje' := Finset.mem_range.mp hje
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb h
        have ha1 := Finset.mem_filter.mp ha
        have hb1 := Finset.mem_filter.mp hb
        have ha2 := Finset.mem_erase.mp ha1.left
        have hb2 := Finset.mem_erase.mp hb1.left
        omega
      · intro t ht
        have ht' := Finset.mem_range.mp ht
        refine ⟨j₀ + 1 + t, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨by omega, Finset.mem_range.mpr (by omega)⟩, by omega⟩, by omega⟩
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjer, hnot⟩
        rcases Finset.mem_erase.mp hjer with ⟨hjne, _⟩
        simp only [hnot, ite_false]
        omega
    rw [hR, Finset.prod_range_add_one_eq_factorial]

/-- Valuation-spacing lemma: if `j₀ ∈ range e` maximizes `v_p(m - j)` among `e` consecutive
positive integers `m, m - 1, …, m - e + 1`, then the sum of `v_p(m - j)` over all remaining
indices `j ≠ j₀` is bounded above by `v_p((e - 1)!)`. -/
private lemma padicVal_descendingProd_sub_max_le {p m e j₀ : ℕ} (hp : Nat.Prime p)
    (hem : e ≤ m) (hj₀ : j₀ ∈ range e)
    (hmax : ∀ j ∈ range e, padicValAux p (m - j) ≤ padicValAux p (m - j₀)) :
    ∑ j ∈ (range e).erase j₀, padicValAux p (m - j) ≤ padicValAux p (e - 1).factorial := by
  have hj₀e : j₀ < e := Finset.mem_range.mp hj₀
  have hother_le : ∀ j ∈ (range e).erase j₀,
      padicValAux p (m - j) ≤ padicValAux p (if j < j₀ then j₀ - j else j - j₀) := by
    intro j hj
    rcases Finset.mem_erase.mp hj with ⟨hjne, hje⟩
    have hje' : j < e := Finset.mem_range.mp hje
    have hle_j0 : padicValAux p (m - j) ≤ padicValAux p (m - j₀) := hmax j hje
    have hd1 : p ^ padicValAux p (m - j) ∣ m - j :=
      (pow_dvd_iff_le_padicVal hp (by omega)).mpr le_rfl
    have hd2 : p ^ padicValAux p (m - j) ∣ m - j₀ :=
      (pow_dvd_iff_le_padicVal hp (by omega)).mpr hle_j0
    by_cases hlt : j < j₀
    · simp only [hlt, ite_true]
      have hsub : (m - j) - (m - j₀) = j₀ - j := by omega
      have hd_diff : p ^ padicValAux p (m - j) ∣ j₀ - j := by
        rw [← hsub]
        exact Nat.dvd_sub hd1 hd2
      exact (pow_dvd_iff_le_padicVal hp (by omega)).mp hd_diff
    · simp only [hlt, ite_false]
      have hsub : (m - j₀) - (m - j) = j - j₀ := by omega
      have hd_diff : p ^ padicValAux p (m - j) ∣ j - j₀ := by
        rw [← hsub]
        exact Nat.dvd_sub hd2 hd1
      exact (pow_dvd_iff_le_padicVal hp (by omega)).mp hd_diff
  have h1 : ∑ j ∈ (range e).erase j₀, padicValAux p (m - j) ≤
      ∑ j ∈ (range e).erase j₀, padicValAux p (if j < j₀ then j₀ - j else j - j₀) :=
    Finset.sum_le_sum hother_le
  have hne_d : ∀ j ∈ (range e).erase j₀, (if j < j₀ then j₀ - j else j - j₀) ≠ 0 := by
    intro j hj
    have hjne := (Finset.mem_erase.mp hj).left
    split_ifs <;> omega
  have h2 : ∑ j ∈ (range e).erase j₀, padicValAux p (if j < j₀ then j₀ - j else j - j₀) =
      padicValAux p (j₀.factorial * (e - 1 - j₀).factorial) := by
    rw [← (primeToPart_prod _ hp _ hne_d).right, prod_erase_abs_sub_eq_factorial hj₀]
  have hdvd_fac : j₀.factorial * (e - 1 - j₀).factorial ∣ (e - 1).factorial := by
    refine ⟨(e - 1).choose j₀, ?_⟩
    have hch := Nat.choose_mul_factorial_mul_factorial (show j₀ ≤ e - 1 by omega)
    linarith
  have h3 : padicValAux p (j₀.factorial * (e - 1 - j₀).factorial) ≤
      padicValAux p (e - 1).factorial := by
    obtain ⟨c, hc⟩ := hdvd_fac
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hc
      exact Nat.factorial_ne_zero _ hc
    have hmul := padicVal_mul hp
      (mul_ne_zero (Nat.factorial_ne_zero j₀) (Nat.factorial_ne_zero (e - 1 - j₀))) hc0
    rw [← hc] at hmul
    omega
  exact h1.trans (h2.le.trans h3)

/-- Evaluating the split Lloyd polynomial at `0` shows that the prime-to-`p` product of the `e`
Lloyd roots equals `primeToPartAux p e!`. -/
lemma primePow_lloyd_prod_primeToPart {α : Type u} [Fintype α] [DecidableEq α]
    {p f n e : ℕ} (hp : Nat.Prime p) (hq : Fintype.card α = p ^ f)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C)
    {x : Fin e → ℕ}
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly (p ^ f) n e =
      Polynomial.C (((p ^ f : ℕ) : ℚ) ^ e) *
        ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    (∏ i : Fin e, primeToPartAux p (x i)) = primeToPartAux p e.factorial := by
  have hq1 : 1 ≤ p ^ f := Nat.one_le_pow f p hp.pos
  obtain ⟨s, _, hvol, _⟩ := sphereVol_eq_prime_pow_of_isPerfectCode hp hq hC
  -- Evaluate the Lloyd factorization at `0` to obtain `(p^f)^e * ∏ x_i = e! * p^s`.
  have hprod0 : (p ^ f) ^ e * ∏ i : Fin e, x i = e.factorial * p ^ s := by
    have hev0 := congr_arg (Polynomial.eval 0) hsplit
    rw [Polynomial.eval_mul, Polynomial.eval_C, lloydPoly_eval_zero,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hev0
    have hrhs : ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ)).eval 0 =
        (-1 : ℚ) ^ e * ∏ i : Fin e, (x i : ℚ) := by
      have h1 : ∀ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ)).eval 0 =
          (-1 : ℚ) * (x i : ℚ) := fun i => by simp
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hlhs_vol : ∑ j ∈ range (e + 1), (n.choose j : ℚ) * (((p ^ f : ℕ) : ℚ) - 1) ^ j =
        (p ^ s : ℚ) := by
      have hcast : ((sphereVol (p ^ f) n e : ℕ) : ℚ) = ((p ^ s : ℕ) : ℚ) :=
        congr_arg Nat.cast hvol
      unfold sphereVol at hcast
      push_cast [Nat.cast_sub hq1] at hcast
      simpa using hcast
    rw [hrhs, hlhs_vol] at hev0
    have hcancel : (e.factorial : ℚ) * (p ^ s : ℚ) =
        ((p ^ f : ℕ) : ℚ) ^ e * ∏ i : Fin e, (x i : ℚ) := by
      have hne : (-1 : ℚ) ^ e ≠ 0 := pow_ne_zero e (by norm_num)
      apply mul_left_cancel₀ hne
      linarith [hev0]
    exact_mod_cast hcancel.symm
  have h1 := congr_arg (primeToPartAux p) hprod0
  have hprod_ne : (∏ i : Fin e, x i) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hprod0
    exact mul_ne_zero (Nat.factorial_ne_zero e) (pow_ne_zero s hp.ne_zero) hprod0.symm
  have hx_ne : ∀ i ∈ (univ : Finset (Fin e)), x i ≠ 0 := Finset.prod_ne_zero_iff.mp hprod_ne
  have hl := (padicVal_mul hp (pow_ne_zero e (pow_ne_zero f hp.ne_zero)) hprod_ne).left
  have hr := (padicVal_mul hp (Nat.factorial_ne_zero e) (pow_ne_zero s hp.ne_zero)).left
  rw [← pow_mul] at hl h1
  rw [hl, hr, (padicVal_pow_self hp.two_le).left, (padicVal_pow_self hp.two_le).left,
    one_mul, mul_one, (primeToPart_prod univ hp x hx_ne).left] at h1
  exact h1

/-- Evaluating the split Lloyd polynomial at `1` and concentrating the `p`-adic valuation onto the
maximizing factor of `∏_{j < e} (n - 1 - j)` yields `p ^ (e * f - (e - 2) / (p - 1)) + 1 ≤ n`. -/
lemma primePow_lloyd_length_lb {p f n e : ℕ} (hp : Nat.Prime p)
    (he : 1 ≤ e) (hn : e + 1 ≤ n)
    {x : Fin e → ℕ}
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly (p ^ f) n e =
      Polynomial.C (((p ^ f : ℕ) : ℚ) ^ e) *
        ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    p ^ (e * f - (e - 2) / (p - 1)) + 1 ≤ n := by
  have hq1 : 1 ≤ p ^ f := Nat.one_le_pow f p hp.pos
  have hx_pos : ∀ i : Fin e, 1 ≤ x i := by
    intro i
    by_contra hlt
    have hxi0 : x i = 0 := by omega
    have hev0 := congr_arg (Polynomial.eval 0) hsplit
    rw [Polynomial.eval_mul, Polynomial.eval_C, lloydPoly_eval_zero,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hev0
    have hrhs0 : ∏ j : Fin e, (Polynomial.X - Polynomial.C (x j : ℚ)).eval 0 = 0 :=
      Finset.prod_eq_zero (mem_univ i) (by simp [hxi0])
    rw [hrhs0, mul_zero] at hev0
    have hcoef_ne : (-1 : ℚ) ^ e * (e.factorial : ℚ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero e (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero e))
    have hsum0 : ∑ j ∈ range (e + 1), (n.choose j : ℚ) * (((p ^ f : ℕ) : ℚ) - 1) ^ j = 0 :=
      (mul_eq_zero.mp hev0).resolve_left hcoef_ne
    have hsum_ge1 : (1 : ℚ) ≤
        ∑ j ∈ range (e + 1), (n.choose j : ℚ) * (((p ^ f : ℕ) : ℚ) - 1) ^ j := by
      rw [Finset.sum_range_succ']
      have hnn : (0 : ℚ) ≤ ∑ j ∈ range e,
          (n.choose (j + 1) : ℚ) * (((p ^ f : ℕ) : ℚ) - 1) ^ (j + 1) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (sub_nonneg.mpr (by exact_mod_cast hq1)) _)
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      linarith
    linarith
  -- Evaluate the Lloyd factorization at `1` to force `p^(e*f) ∣ ∏_{j<e} (m - j)`.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hprod1 : (p ^ f) ^ e * ∏ i : Fin e, (x i - 1) =
      (∏ j ∈ range e, (m - j)) * (p ^ f - 1) ^ e := by
    have hev1 := congr_arg (Polynomial.eval 1) hsplit
    rw [Polynomial.eval_mul, Polynomial.eval_C, lloydPoly_eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hev1
    have hrhs : ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ)).eval 1 =
        (-1 : ℚ) ^ e * ∏ i : Fin e, (((x i - 1 : ℕ) : ℚ)) := by
      have h1 : ∀ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ)).eval 1 =
          (-1 : ℚ) * ((x i - 1 : ℕ) : ℚ) := fun i => by
        rw [Nat.cast_sub (hx_pos i)]
        simp
      simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdesc : (e.factorial : ℚ) * (m.choose e : ℚ) = ∏ j ∈ range e, ((m - j : ℕ) : ℚ) := by
      exact_mod_cast
      (Nat.descFactorial_eq_factorial_mul_choose m e).symm.trans
        (Nat.descFactorial_eq_prod_range m e)
    rw [hrhs] at hev1
    have hcancel : (∏ j ∈ range e, ((m - j : ℕ) : ℚ)) * (((p ^ f - 1 : ℕ) : ℚ)) ^ e =
        ((p ^ f : ℕ) : ℚ) ^ e * ∏ i : Fin e, ((x i - 1 : ℕ) : ℚ) := by
      have hne : (-1 : ℚ) ^ e ≠ 0 := pow_ne_zero e (by norm_num)
      rw [Nat.cast_sub hq1, Nat.cast_one]
      apply mul_left_cancel₀ hne
      calc
        (-1 : ℚ) ^ e * ((∏ j ∈ range e, ((m - j : ℕ) : ℚ)) * (((p ^ f : ℕ) : ℚ) - 1) ^ e)
            = (-1 : ℚ) ^ e * (e.factorial : ℚ) *
                ((m.choose e : ℚ) * (((p ^ f : ℕ) : ℚ) - 1) ^ e) := by
              rw [← hdesc]
              ring
        _ = ((p ^ f : ℕ) : ℚ) ^ e * ((-1 : ℚ) ^ e * ∏ i : Fin e, ((x i - 1 : ℕ) : ℚ)) := hev1
        _ = (-1 : ℚ) ^ e * (((p ^ f : ℕ) : ℚ) ^ e * ∏ i : Fin e, ((x i - 1 : ℕ) : ℚ)) := by ring
    exact_mod_cast hcancel.symm
  have hcop : Nat.Coprime (p ^ (f * e)) ((p ^ f - 1) ^ e) := by
    have hpf : p ^ f = (p ^ f - 1) + 1 := by omega
    have h1 : Nat.Coprime (p ^ f) (p ^ f - 1) := by
      rw [hpf]
      exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
    rw [pow_mul]
    exact h1.pow e e
  have hdvd_prod : p ^ (e * f) ∣ ∏ j ∈ range e, (m - j) := by
    rw [mul_comm e f]
    have hdv : p ^ (f * e) ∣ (∏ j ∈ range e, (m - j)) * (p ^ f - 1) ^ e :=
      ⟨∏ i : Fin e, (x i - 1), by rw [← hprod1, ← pow_mul]⟩
    exact hcop.dvd_of_dvd_mul_right hdv
  -- Concentrate the `p`-adic valuation on the maximizing factor `m - j₀`.
  have hne_term : ∀ j ∈ range e, m - j ≠ 0 := fun j hj => by
    have hj' := Finset.mem_range.mp hj
    omega
  have hsum_val : e * f ≤ ∑ j ∈ range e, padicValAux p (m - j) := by
    have hle := (pow_dvd_iff_le_padicVal hp (Finset.prod_ne_zero_iff.mpr hne_term)).mp hdvd_prod
    rwa [(primeToPart_prod (range e) hp (fun j => m - j) hne_term).right] at hle
  obtain ⟨j₀, hj₀, hmax⟩ := Finset.exists_max_image (range e) (fun j => padicValAux p (m - j))
    (Finset.nonempty_range_iff.mpr (by omega))
  have hj₀e : j₀ < e := Finset.mem_range.mp hj₀
  have hother_sum_le := padicVal_descendingProd_sub_max_le hp (by omega) hj₀ hmax
  have hsplit_sum : ∑ j ∈ range e, padicValAux p (m - j) =
      padicValAux p (m - j₀) + ∑ j ∈ (range e).erase j₀, padicValAux p (m - j) :=
    (Finset.add_sum_erase _ _ hj₀).symm
  have hleg := legendre_padicVal_factorial_le hp (m := e - 1)
  have hleg_div : padicValAux p (e - 1).factorial ≤ (e - 2) / (p - 1) := by
    have hp1 : 0 < p - 1 := by
      have hp2 := hp.two_le
      omega
    have hle' : (p - 1) * padicValAux p (e - 1).factorial ≤ e - 2 := by omega
    rw [Nat.le_div_iff_mul_le hp1, mul_comm]
    exact hle'
  have hv_lb : e * f - (e - 2) / (p - 1) ≤ padicValAux p (m - j₀) := by omega
  have hpow_le : p ^ (e * f - (e - 2) / (p - 1)) ≤ m - j₀ := by
    have hd := (pow_dvd_iff_le_padicVal hp (by omega)).mpr hv_lb
    exact Nat.le_of_dvd (by omega) hd
  omega

end PadicArithmetic

end Cslib.Code.TietavainenGolay
