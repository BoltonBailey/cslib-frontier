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
    · rw [pow_succ, ← mul_assoc, ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero h.2.1) (by omega)),
        Nat.div_mul_cancel h.2.2]
    · simp

/-- For `p ≥ 2` and `m ≠ 0`, `p` does not divide `primeToPartAux p m`. -/
lemma not_dvd_primeToPart {p m : ℕ} (hp2 : 2 ≤ p) (hm0 : m ≠ 0) :
    ¬ p ∣ primeToPartAux p m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [primeToPartAux_eq]
    split_ifs with h
    · exact ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hm0) (by omega))
        (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h.2.2) (by omega)))
    · exact fun hdvd => h ⟨hp2, hm0, hdvd⟩

/-- The prime-to-`p` part of a nonzero natural number is at least `1`. -/
lemma primeToPart_pos {p m : ℕ} (hm0 : m ≠ 0) : 1 ≤ primeToPartAux p m :=
  Nat.pos_of_ne_zero fun h0 => hm0 <| by
    simpa [h0] using (primeToPart_mul_pow_padicVal p m).symm

/-- The prime-to-`p` part of `m` never exceeds `m`. -/
lemma primeToPart_le (p m : ℕ) : primeToPartAux p m ≤ m := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [primeToPartAux_eq]
  · exact (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp)).trans_eq (primeToPart_mul_pow_padicVal p m)

/-- Uniqueness of the decomposition `m = a * p ^ v` with `¬ p ∣ a` for any `p ≥ 2`. -/
lemma primeToPart_and_padicVal_unique {p m a v : ℕ} (hp2 : 2 ≤ p)
    (hndvd : ¬ p ∣ a) (heq : a * p ^ v = m) :
    primeToPartAux p m = a ∧ padicValAux p m = v := by
  have hm0 : m ≠ 0 :=
    heq ▸ mul_ne_zero (fun h0 => hndvd (h0 ▸ dvd_zero p)) (pow_ne_zero v (by omega))
  have hfac := primeToPart_mul_pow_padicVal p m
  have hle : ∀ {a₁ v₁ a₂ v₂}, ¬ p ∣ a₁ → a₁ * p ^ v₁ = a₂ * p ^ v₂ → v₂ ≤ v₁ := by
    intro a₁ v₁ a₂ v₂ hnd h
    by_contra hlt
    have h1 : a₁ = a₂ * p ^ (v₂ - v₁) :=
      Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (a := p) (n := v₁) (by omega)) <| by
        rw [h, mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
    exact hnd (h1 ▸ dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _)
  have hv : padicValAux p m = v := le_antisymm
    (hle hndvd (heq.trans hfac.symm))
    (hle (not_dvd_primeToPart hp2 hm0) (hfac.trans heq.symm))
  exact ⟨Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by omega)) (hv ▸ hfac.trans heq.symm), hv⟩

/-- Multiplicativity of `primeToPartAux` and additivity of `padicValAux` for prime `p`. -/
lemma padicVal_mul {p a b : ℕ} (hp : Nat.Prime p) (ha : a ≠ 0) (hb : b ≠ 0) :
    primeToPartAux p (a * b) = primeToPartAux p a * primeToPartAux p b ∧
    padicValAux p (a * b) = padicValAux p a + padicValAux p b := by
  refine primeToPart_and_padicVal_unique hp.two_le (fun hdvd => ?_) ?_
  · exact (hp.dvd_mul.mp hdvd).elim (not_dvd_primeToPart hp.two_le ha)
      (not_dvd_primeToPart hp.two_le hb)
  · rw [pow_add, mul_mul_mul_comm, primeToPart_mul_pow_padicVal, primeToPart_mul_pow_padicVal]

private lemma primeToPart_prod {ι : Type*} (s : Finset ι) {p : ℕ} (hp : Nat.Prime p)
    (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    primeToPartAux p (∏ i ∈ s, f i) = ∏ i ∈ s, primeToPartAux p (f i) ∧
    padicValAux p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValAux p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using primeToPart_and_padicVal_unique hp.two_le hp.not_dvd_one (by simp)
  | @insert a s ha ih =>
    have ⟨h1, h2⟩ := padicVal_mul hp (hf a (mem_insert_self a s))
      (prod_ne_zero_iff.mpr fun i hi => hf i (mem_insert_of_mem hi))
    have ⟨ih1, ih2⟩ := ih fun i hi => hf i (mem_insert_of_mem hi)
    simp only [prod_insert ha, sum_insert ha, h1, h2, ih1, ih2, and_self]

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
  refine ⟨fun ⟨c, hc⟩ => ?_, fun hle => ⟨primeToPartAux p m * p ^ (padicValAux p m - k), ?_⟩⟩
  · subst hc
    have hmul := (padicVal_mul hp (pow_ne_zero k hp.ne_zero) (right_ne_zero_of_mul hm0)).2
    rw [(padicVal_pow_self hp.two_le).2] at hmul
    omega
  · rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hle, primeToPart_mul_pow_padicVal]

private lemma padicVal_factorial_rec {p : ℕ} (hp : Nat.Prime p) (m : ℕ) :
    padicValAux p m.factorial = m / p + padicValAux p (m / p).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, (padicVal_mul hp (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m)).2, ih]
    by_cases hd : p ∣ m + 1
    · have hdiv : (m + 1) / p = m / p + 1 := by simp [Nat.succ_div, hd]
      have hvp : padicValAux p (m + 1) = padicValAux p (m / p + 1) + 1 := by
        rw [padicValAux_eq, ite_eq_left ⟨hp.two_le, Nat.succ_ne_zero m, hd⟩, hdiv]
      rw [hdiv, hvp, Nat.factorial_succ,
        (padicVal_mul hp (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)).2, Nat.succ_eq_add_one]
      omega
    · have hdiv : (m + 1) / p = m / p := by simp [Nat.succ_div, hd]
      have hvp : padicValAux p (m + 1) = 0 := by simp [padicValAux_eq, hd]
      rw [hdiv, hvp, zero_add]

private lemma legendre_padicVal_factorial_le {p m : ℕ} (hp : Nat.Prime p) :
    (p - 1) * padicValAux p m.factorial ≤ m - 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [padicVal_factorial_rec hp m]
    by_cases hmp : m < p
    · simp [Nat.div_eq_of_lt hmp, padicValAux_eq, hp.not_dvd_one]
    · have hp_pos := hp.pos
      have hih := ih (m / p) (Nat.div_lt_self (by omega) hp.one_lt)
      have hdm : p * (m / p) ≤ m := Nat.mul_div_le m p
      have hmul : (p - 1) * (m / p) + m / p = p * (m / p) := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hp.pos]
      have hdiv_pos : 1 ≤ m / p := Nat.div_pos (by omega) hp.pos
      rw [Nat.mul_add]
      omega

/-- Distance product around an index `j₀ ∈ range e`:
`∏_{j ∈ (range e).erase j₀} |j - j₀| = j₀! * (e - 1 - j₀)!`. -/
private lemma prod_erase_abs_sub_eq_factorial {e j₀ : ℕ} (hj₀ : j₀ ∈ range e) :
    ∏ j ∈ (range e).erase j₀, (if j < j₀ then j₀ - j else j - j₀) =
      j₀.factorial * (e - 1 - j₀).factorial := by
  have hj₀e : j₀ < e := mem_range.mp hj₀
  have hpart : (range e).erase j₀ = range j₀ ∪ Ico (j₀ + 1) e := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hdisj : Disjoint (range j₀) (Ico (j₀ + 1) e) := by
    rw [disjoint_left]
    intro j h1 h2
    simp only [mem_range, mem_Ico] at h1 h2
    omega
  rw [hpart, prod_union hdisj]
  congr 1
  · rw [← prod_range_add_one_eq_factorial, ← prod_range_reflect]
    refine prod_congr rfl fun j hj => ?_
    have hj' := mem_range.mp hj
    split_ifs <;> omega
  · rw [prod_Ico_eq_prod_range, show e - (j₀ + 1) = e - 1 - j₀ by omega,
      ← prod_range_add_one_eq_factorial]
    refine prod_congr rfl fun k _ => ?_
    split_ifs <;> omega

/-- Valuation-spacing lemma: if `j₀ ∈ range e` maximizes `v_p(m - j)` among `e` consecutive
positive integers `m, m - 1, …, m - e + 1`, then the sum of `v_p(m - j)` over all remaining
indices `j ≠ j₀` is bounded above by `v_p((e - 1)!)`. -/
private lemma padicVal_descendingProd_sub_max_le {p m e j₀ : ℕ} (hp : Nat.Prime p)
    (hem : e ≤ m) (hj₀ : j₀ ∈ range e)
    (hmax : ∀ j ∈ range e, padicValAux p (m - j) ≤ padicValAux p (m - j₀)) :
    ∑ j ∈ (range e).erase j₀, padicValAux p (m - j) ≤ padicValAux p (e - 1).factorial := by
  have hj₀e : j₀ < e := mem_range.mp hj₀
  have h1 : ∑ j ∈ (range e).erase j₀, padicValAux p (m - j) ≤
      ∑ j ∈ (range e).erase j₀, padicValAux p (if j < j₀ then j₀ - j else j - j₀) := by
    refine sum_le_sum fun j hj => ?_
    rcases mem_erase.mp hj with ⟨hjne, hje⟩
    have hje' : j < e := mem_range.mp hje
    have hd1 : p ^ padicValAux p (m - j) ∣ m - j :=
      (pow_dvd_iff_le_padicVal hp (by omega)).mpr le_rfl
    have hd2 : p ^ padicValAux p (m - j) ∣ m - j₀ :=
      (pow_dvd_iff_le_padicVal hp (by omega)).mpr (hmax j hje)
    split_ifs with hlt
    · exact (pow_dvd_iff_le_padicVal hp (by omega)).mp
        ((show (m - j) - (m - j₀) = j₀ - j by omega) ▸ Nat.dvd_sub hd1 hd2)
    · exact (pow_dvd_iff_le_padicVal hp (by omega)).mp
        ((show (m - j₀) - (m - j) = j - j₀ by omega) ▸ Nat.dvd_sub hd2 hd1)
  have hne_d : ∀ j ∈ (range e).erase j₀, (if j < j₀ then j₀ - j else j - j₀) ≠ 0 := fun j hj => by
    have hjne := (mem_erase.mp hj).1
    split_ifs <;> omega
  rw [← (primeToPart_prod _ hp _ hne_d).2, prod_erase_abs_sub_eq_factorial hj₀] at h1
  have hdvd_fac : j₀.factorial * (e - 1 - j₀).factorial ∣ (e - 1).factorial :=
    ⟨(e - 1).choose j₀, by
      linarith [Nat.choose_mul_factorial_mul_factorial (show j₀ ≤ e - 1 by omega)]⟩
  have hfac_ne := mul_ne_zero (Nat.factorial_ne_zero j₀) (Nat.factorial_ne_zero (e - 1 - j₀))
  exact h1.trans <| (pow_dvd_iff_le_padicVal hp (Nat.factorial_ne_zero _)).mp
    (((pow_dvd_iff_le_padicVal hp hfac_ne).mpr le_rfl).trans hdvd_fac)

private lemma eval_lloyd_split {q n e : ℕ} {x : Fin e → ℕ}
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly q n e =
      Polynomial.C ((q : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ)))
    (a : ℚ) :
    (e.factorial : ℚ) * (lloydPoly q n e).eval a =
      (q : ℚ) ^ e * ∏ i : Fin e, ((x i : ℚ) - a) := by
  have hev := congr_arg (Polynomial.eval a) hsplit
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X] at hev
  have hrhs : ∏ i : Fin e, (a - (x i : ℚ)) = (-1 : ℚ) ^ e * ∏ i : Fin e, ((x i : ℚ) - a) := by
    simp_rw [show ∀ i : Fin e, a - (x i : ℚ) = (-1 : ℚ) * ((x i : ℚ) - a) from fun _ => by ring,
      prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  rw [hrhs] at hev
  exact mul_left_cancel₀ (pow_ne_zero e (by norm_num : (-1 : ℚ) ≠ 0)) (by linarith)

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
  have hprod0 : (p ^ f) ^ e * ∏ i : Fin e, x i = e.factorial * p ^ s := by
    have hev0 := eval_lloyd_split hsplit 0
    have hcast : ((sphereVol (p ^ f) n e : ℕ) : ℚ) = ((p ^ s : ℕ) : ℚ) := congr_arg Nat.cast hvol
    unfold sphereVol at hcast
    rw [lloydPoly_eval_zero] at hev0
    push_cast [Nat.cast_sub hq1] at hcast hev0
    rw [hcast] at hev0
    simp only [sub_zero] at hev0
    exact_mod_cast hev0.symm
  have hprod_ne : (∏ i : Fin e, x i) ≠ 0 := right_ne_zero_of_mul <|
    hprod0.symm ▸ mul_ne_zero (Nat.factorial_ne_zero e) (pow_ne_zero s hp.ne_zero)
  have h1 := congr_arg (primeToPartAux p) hprod0
  rw [← pow_mul, (padicVal_mul hp (pow_ne_zero _ hp.ne_zero) hprod_ne).1,
    (padicVal_mul hp (Nat.factorial_ne_zero e) (pow_ne_zero s hp.ne_zero)).1,
    (padicVal_pow_self hp.two_le).1, (padicVal_pow_self hp.two_le).1, one_mul, mul_one,
    (primeToPart_prod univ hp x (prod_ne_zero_iff.mp hprod_ne)).1] at h1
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
    have hev0 := eval_lloyd_split hsplit 0
    have hsum_ge1 : (1 : ℚ) ≤ (lloydPoly (p ^ f) n e).eval 0 := by
      rw [lloydPoly_eval_zero]
      have h0 := single_le_sum (f := fun j => (n.choose j : ℚ) * (((p ^ f : ℕ) : ℚ) - 1) ^ j)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (sub_nonneg.mpr (by exact_mod_cast hq1)) _))
        (mem_range.mpr (Nat.succ_pos e))
      simpa using h0
    have hprod_ne : (∏ i : Fin e, (x i : ℚ)) ≠ 0 := by
      simp only [sub_zero] at hev0
      have hlhs_pos : (0 : ℚ) < (e.factorial : ℚ) * (lloydPoly (p ^ f) n e).eval 0 :=
        mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos e)) (by linarith)
      intro h0
      rw [h0, mul_zero] at hev0
      linarith
    intro i
    exact Nat.pos_of_ne_zero fun h0 =>
      hprod_ne (prod_eq_zero (mem_univ i) (by simp [h0]))
  -- Evaluate the Lloyd factorization at `1` to force `p^(e*f) ∣ ∏_{j<e} (m - j)`.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hprod1 : (p ^ f) ^ e * ∏ i : Fin e, (x i - 1) =
      (∏ j ∈ range e, (m - j)) * (p ^ f - 1) ^ e := by
    have hev1 := eval_lloyd_split hsplit 1
    rw [lloydPoly_eval_one, ← mul_assoc] at hev1
    have hdesc : (e.factorial : ℚ) * (m.choose e : ℚ) = ∏ j ∈ range e, ((m - j : ℕ) : ℚ) := by
      exact_mod_cast
        (Nat.descFactorial_eq_factorial_mul_choose m e).symm.trans
          (Nat.descFactorial_eq_prod_range m e)
    rw [hdesc, ← Nat.cast_one, ← Nat.cast_sub hq1] at hev1
    simp_rw [← Nat.cast_sub (hx_pos _)] at hev1
    exact_mod_cast hev1.symm
  have hcop : Nat.Coprime (p ^ (f * e)) ((p ^ f - 1) ^ e) := by
    rw [pow_mul]
    exact ((show p ^ f = (p ^ f - 1) + 1 by omega) ▸
      Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)).pow e e
  have hdvd_prod : p ^ (e * f) ∣ ∏ j ∈ range e, (m - j) := by
    rw [mul_comm e f]
    exact hcop.dvd_of_dvd_mul_right ⟨∏ i : Fin e, (x i - 1), by rw [← hprod1, ← pow_mul]⟩
  -- Concentrate the `p`-adic valuation on the maximizing factor `m - j₀`.
  have hne_term : ∀ j ∈ range e, m - j ≠ 0 := fun j hj => by
    have := mem_range.mp hj
    omega
  have hsum_val : e * f ≤ ∑ j ∈ range e, padicValAux p (m - j) := by
    rw [← (primeToPart_prod (range e) hp (fun j => m - j) hne_term).2]
    exact (pow_dvd_iff_le_padicVal hp (prod_ne_zero_iff.mpr hne_term)).mp hdvd_prod
  obtain ⟨j₀, hj₀, hmax⟩ := exists_max_image (range e) (fun j => padicValAux p (m - j))
    (nonempty_range_iff.mpr (by omega))
  have hj₀e : j₀ < e := mem_range.mp hj₀
  have hother_sum_le := padicVal_descendingProd_sub_max_le hp (by omega) hj₀ hmax
  have hsplit_sum := add_sum_erase (range e) (fun j => padicValAux p (m - j)) hj₀
  have hleg_div : padicValAux p (e - 1).factorial ≤ (e - 2) / (p - 1) := by
    have hp2 := hp.two_le
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    have hleg := legendre_padicVal_factorial_le hp (m := e - 1)
    omega
  have hpow_le : p ^ (e * f - (e - 2) / (p - 1)) ≤ m - j₀ :=
    Nat.le_of_dvd (by omega) <| (pow_dvd_iff_le_padicVal hp (by omega)).mpr (by omega)
  omega

end PadicArithmetic

end Cslib.Code.TietavainenGolay
