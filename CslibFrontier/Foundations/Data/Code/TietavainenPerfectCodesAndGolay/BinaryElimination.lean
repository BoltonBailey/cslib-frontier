/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Card

import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.BinaryRootGaps
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.HammingAndRepetition
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Lloyd
import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.LloydRoots
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Perfect-Code Elimination (`q = 2, e ≥ 2, n ≥ 2e + 2`)

This module completes the binary half of the Tietäväinen–van Lint–Zinoviev–Leontiev theorem:
over any binary alphabet `|α| = 2`, the only `e`-perfect code with `e ≥ 2` and `n ≥ 2e + 2` has
binary Golay parameters `(n, e) = (23, 3)` and cardinality `2^12`
(`binary_perfectCode_classification`).

## Main results

* `Cslib.Code.TietavainenGolay.binary_perfectCode_classification`: complete elimination of all
  nontrivial non-repetition binary perfect codes except `(23, 2, 3)`.

## Implementation notes

* `binary_oddPart_pigeonhole` forces an extreme-root ratio `2^k * x₀ ≤ x_{e-1}` whenever the odd
  part of `e!` is strictly smaller than `∏_{i < e} (2(i / k) + 1)`.
* Combined with `binary_root_centered_bound` and `binary_roots_gaps_and_n_ge` (`6e + 5 ≤ n` for
  `e ≥ 4`), `k = 2` reduces `4 ≤ e ≤ 7` to four candidate pairs checked by odd-part factorization,
  while `k = 3` (`primeToPart2_fac_lt_div3`) directly eliminates all `e ≥ 8`.
-/

assert_not_exists Real

public section

namespace Cslib.Code.TietavainenGolay

open Finset

universe u

/-! ### Odd-Part Pigeonhole Ratio Bound -/

section OddPartPigeonhole

private lemma binary_oddPart_pigeonhole {e k : ℕ} (he : 2 ≤ e) (hk : 1 ≤ k)
    {x : Fin e → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ i : Fin e, 1 ≤ x i)
    (hprod : (∏ i : Fin e, primeToPartAux 2 (x i)) = primeToPartAux 2 e.factorial)
    (hlt : primeToPartAux 2 e.factorial < ∏ i ∈ range e, (2 * (i / k) + 1)) :
    2 ^ k * x ⟨0, by omega⟩ ≤ x ⟨e - 1, by omega⟩ := by
  let a : Fin e → ℕ := fun i => primeToPartAux 2 (x i)
  have ha_odd : ∀ i : Fin e, ¬ 2 ∣ a i := fun i =>
    not_dvd_primeToPart (by omega) (Nat.ne_of_gt (hx_pos i))
  -- Peeling off the maximum odd part shows some fiber has cardinality at least `k + 1`.
  have hex_fiber : ∃ v : ℕ, k + 1 ≤ (univ.filter fun i : Fin e => a i = v).card := by
    by_contra hall
    push Not at hall
    suffices ∀ (m : ℕ) (s : Finset (Fin e)), s.card = m →
        ∏ j ∈ range m, (2 * (j / k) + 1) ≤ ∏ i ∈ s, a i by
      have := this e univ (by simp)
      rw [hprod] at this
      omega
    intro m
    induction m with
    | zero => exact fun s hs => by simp [Finset.card_eq_zero.mp hs]
    | succ m ih =>
      intro s hs
      obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image s a (Finset.card_pos.mp (by omega))
      have hsum_le : s.card ≤ (a i₀ / 2 + 1) * k := calc
        s.card = ∑ t ∈ range (a i₀ / 2 + 1), (s.filter fun i => a i / 2 = t).card :=
          Finset.card_eq_sum_card_fiberwise (f := fun i => a i / 2) fun i hi =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hmax i hi)))
        _ ≤ ∑ _t ∈ range (a i₀ / 2 + 1), k := Finset.sum_le_sum fun t _ =>
          Nat.le_of_lt_succ <| (Finset.card_le_card fun i hi => by
            have := ha_odd i
            simp only [mem_filter, mem_univ, true_and] at hi ⊢
            omega).trans_lt (hall (2 * t + 1))
        _ = (a i₀ / 2 + 1) * k := by simp
      have hM : 2 * (m / k) + 1 ≤ a i₀ := by
        have := (Nat.div_lt_iff_lt_mul hk).mpr (show m < (a i₀ / 2 + 1) * k by omega)
        have := ha_odd i₀
        omega
      rw [Finset.prod_range_succ, ← Finset.mul_prod_erase s a hi₀, mul_comm (a i₀)]
      exact Nat.mul_le_mul
        (ih (s.erase i₀) (by rw [Finset.card_erase_of_mem hi₀, hs, Nat.add_sub_cancel])) hM
  -- Within a fiber of size `≥ k + 1`, the `2`-adic valuations span at least `k`.
  obtain ⟨v, hv⟩ := hex_fiber
  set F : Finset (Fin e) := univ.filter fun i => a i = v
  let vals : Finset ℕ := F.image fun i => padicValAux 2 (x i)
  have hfac (i : Fin e) : a i * 2 ^ padicValAux 2 (x i) = x i :=
    primeToPart_mul_pow_padicVal 2 (x i)
  have hvals_card : vals.card = F.card :=
    Finset.card_image_of_injOn fun i hi j hj heq => hx_mono.injective <| by
      rw [← hfac i, ← hfac j, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2, heq]
  have hne : vals.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨imin, himinF, himin⟩ := Finset.mem_image.mp (Finset.min'_mem vals hne)
  obtain ⟨imax, himaxF, himax⟩ := Finset.mem_image.mp (Finset.max'_mem vals hne)
  have hle_Icc : F.card ≤ vals.max' hne + 1 - vals.min' hne := by
    rw [← hvals_card, ← Nat.card_Icc]
    exact Finset.card_le_card fun t ht =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ ht, Finset.le_max' _ _ ht⟩
  have hmul : 2 ^ k * x imin ≤ x imax := by
    rw [← hfac imin, ← hfac imax, (Finset.mem_filter.mp himinF).2,
      (Finset.mem_filter.mp himaxF).2, ← mul_left_comm, ← pow_add]
    exact Nat.mul_le_mul_left v (Nat.pow_le_pow_right (by decide) (by
      have := Finset.min'_le vals _ (Finset.max'_mem vals hne)
      omega))
  exact (Nat.mul_le_mul_left _ (fin_strictMono_ends hx_mono imin).1).trans
    (hmul.trans (fin_strictMono_ends hx_mono imax).2)

/-! ### Odd-Part Factorial Bounds for `k = 3` -/

private lemma primeToPart2_double_fac (m : ℕ) :
    primeToPartAux 2 (2 * m).factorial =
      (∏ j ∈ range m, (2 * j + 1)) * primeToPartAux 2 m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hodd : primeToPartAux 2 (2 * m + 1) = 2 * m + 1 :=
      (primeToPart_and_padicVal_unique (v := 0) le_rfl (by omega) (by ring)).1
    have heven : primeToPartAux 2 (2 * m + 2) = primeToPartAux 2 (m + 1) := by
      have h1 : primeToPartAux 2 2 = 1 := by
        simpa using (padicVal_pow_self (p := 2) (k := 1) le_rfl).1
      rw [show 2 * m + 2 = 2 * (m + 1) by omega,
        (padicVal_mul Nat.prime_two (by decide) (by omega)).1, h1, one_mul]
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      (padicVal_mul Nat.prime_two (by omega)
        (mul_ne_zero (by omega) (Nat.factorial_ne_zero _))).1,
      (padicVal_mul Nat.prime_two (by omega) (Nat.factorial_ne_zero _)).1, ih, hodd, heven,
      Finset.prod_range_succ, Nat.factorial_succ,
      (padicVal_mul Nat.prime_two (by omega) (Nat.factorial_ne_zero m)).1]
    ring

private lemma prod_shift_step (f : ℕ → ℕ) (m r : ℕ) :
    (∏ j ∈ range (r + 1), f (m + 1 + j)) * f m =
    (∏ j ∈ range r, f (m + j)) * (f (m + r) * f (m + r + 1)) := by
  have h := Finset.prod_range_succ' (fun j => f (m + j)) (r + 1)
  have hcongr : ∏ j ∈ range (r + 1), f (m + (j + 1)) = ∏ j ∈ range (r + 1), f (m + 1 + j) :=
    Finset.prod_congr rfl fun j _ => congrArg f (by omega)
  rw [add_zero, hcongr] at h
  rw [← h, Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc,
    show m + (r + 1) = m + r + 1 by omega]

private lemma oddProd_le_div3_even (m : ℕ) :
    ∏ j ∈ range m, (2 * j + 1) ≤ ∏ j ∈ range m, (2 * ((m + j) / 3) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hq : (2 * m + 1) * (2 * (m / 3) + 1) ≤
        (2 * ((2 * m) / 3) + 1) * (2 * ((2 * m + 1) / 3) + 1) := by
      by_cases hm7 : m < 7
      · interval_cases m <;> decide
      · have h1 : 3 * (m / 3) ≤ m := by omega
        have h2 : 2 * m ≤ 3 * ((2 * m) / 3) + 2 := by omega
        have h3 : 2 * m + 1 ≤ 3 * ((2 * m + 1) / 3) + 2 := by omega
        zify at h1 h2 h3 ⊢
        nlinarith [show (7 : ℤ) ≤ m by omega]
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2 * (m / 3) + 1 by omega)
    have hR := prod_shift_step (fun t => 2 * (t / 3) + 1) m m
    rw [show m + m = 2 * m by omega] at hR
    rw [Finset.prod_range_succ, mul_assoc, hR]
    exact Nat.mul_le_mul ih hq

private lemma oddProd_le_div3_odd {m : ℕ} (hm : 6 ≤ m) :
    (2 * m + 1) * ∏ j ∈ range m, (2 * j + 1) ≤
      ∏ j ∈ range (m + 1), (2 * ((m + j) / 3) + 1) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hq : (2 * m + 3) * (2 * (m / 3) + 1) ≤
        (2 * ((2 * m + 1) / 3) + 1) * (2 * ((2 * m + 2) / 3) + 1) := by
      have h1 : 3 * (m / 3) ≤ m := by omega
      have h2 : 2 * m + 1 ≤ 3 * ((2 * m + 1) / 3) + 2 := by omega
      have h3 : 2 * m + 2 ≤ 3 * ((2 * m + 2) / 3) + 2 := by omega
      zify at h1 h2 h3 ⊢
      nlinarith
    refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2 * (m / 3) + 1 by omega)
    have hR := prod_shift_step (fun t => 2 * (t / 3) + 1) m (m + 1)
    rw [show m + (m + 1) = 2 * m + 1 by omega] at hR
    rw [Finset.prod_range_succ, hR]
    calc (2 * (m + 1) + 1) * ((∏ j ∈ range m, (2 * j + 1)) * (2 * m + 1)) * (2 * (m / 3) + 1)
        = ((2 * m + 1) * ∏ j ∈ range m, (2 * j + 1)) * ((2 * m + 3) * (2 * (m / 3) + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul ih hq

private lemma primeToPart2_fac_lt_of_factor {k a v B : ℕ}
    (hfac : k.factorial = a * 2 ^ v) (hodd : ¬ 2 ∣ a) (hlt : a < B) :
    primeToPartAux 2 k.factorial < B := by
  have huniq := (primeToPart_and_padicVal_unique le_rfl hodd hfac.symm).1
  omega

private lemma primeToPart2_fac_lt_div3 {e : ℕ} (he : 8 ≤ e) :
    primeToPartAux 2 e.factorial < ∏ i ∈ range e, (2 * (i / 3) + 1) := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    by_cases hlt16 : e < 16
    · have hok : ∀ i : Fin 8,
          let p : ℕ × ℕ := match i with
            | 0 => (315, 7) | 1 => (2835, 7) | 2 => (14175, 8) | 3 => (155925, 8)
            | 4 => (467775, 10) | 5 => (6081075, 10) | 6 => (42567525, 11)
            | 7 => (638512875, 11)
          (i.val + 8).factorial = p.1 * 2 ^ p.2 ∧ ¬ 2 ∣ p.1 ∧
            p.1 < ∏ j ∈ range (i.val + 8), (2 * (j / 3) + 1) := by decide
      obtain ⟨h1, h2, h3⟩ := hok ⟨e - 8, by omega⟩
      rw [show e - 8 + 8 = e by omega] at h1 h3
      exact primeToPart2_fac_lt_of_factor h1 h2 h3
    · let m := e / 2
      have hih := ih m (by omega) (by omega)
      have hpos : 0 < ∏ j ∈ range m, (2 * j + 1) :=
        Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => by omega)
      rcases (by omega : e = 2 * m ∨ e = 2 * m + 1) with heq | heq
      · rw [heq, primeToPart2_double_fac, show 2 * m = m + m by omega, Finset.prod_range_add,
          mul_comm (∏ j ∈ range m, (2 * j + 1))]
        exact Nat.mul_lt_mul_of_lt_of_le' hih (oddProd_le_div3_even m) hpos
      · have hodd : primeToPartAux 2 (2 * m + 1) = 2 * m + 1 :=
          (primeToPart_and_padicVal_unique (v := 0) le_rfl (by omega) (by ring)).1
        rw [heq, Nat.factorial_succ,
          (padicVal_mul Nat.prime_two (by omega) (Nat.factorial_ne_zero _)).1,
          primeToPart2_double_fac, hodd]
        conv_rhs => rw [show 2 * m + 1 = m + (m + 1) by omega, Finset.prod_range_add]
        calc (2 * m + 1) * ((∏ j ∈ range m, (2 * j + 1)) * primeToPartAux 2 m.factorial)
            = primeToPartAux 2 m.factorial * ((2 * m + 1) * ∏ j ∈ range m, (2 * j + 1)) := by ring
          _ < _ := Nat.mul_lt_mul_of_lt_of_le' hih (oddProd_le_div3_odd (by omega))
              (Nat.mul_pos (by omega) hpos)

end OddPartPigeonhole

/-! ### Finite-Case Checks and Complete Binary Elimination -/

section BinaryClassification

private lemma binary_e3_eq_23 {n : ℕ} (hn8 : 8 ≤ n) (hn23 : n ≤ 23) (hdvd : 4 ∣ n + 1)
    (hpt1 : primeToPartAux 2 (sphereVol 2 n 3) = 1) : n = 23 := by
  interval_cases n
  all_goals try omega
  · exact absurd hpt1 (primeToPart_ne_one_of_factor le_rfl (a := 29) (v := 3)
      (by decide) (by decide) (by decide))
  · exact absurd hpt1 (primeToPart_ne_one_of_factor le_rfl (a := 9) (v := 6)
      (by decide) (by decide) (by decide))
  · exact absurd hpt1 (primeToPart_ne_one_of_factor le_rfl (a := 145) (v := 3)
      (by decide) (by decide) (by decide))

private lemma binary_e4_to_7_impossible {n e : ℕ} (he4 : 4 ≤ e) (he7 : e ≤ 7)
    (hn_ge : 6 * e + 5 ≤ n) (hdvd : e + 1 ∣ n + 1)
    (hquad : 9 * (n + 1) ^ 2 < 100 * (e - 1) * (n + 1 - e))
    (hpt1 : primeToPartAux 2 (sphereVol 2 n e) = 1) : False := by
  have hkill {n₀ e₀ a v : ℕ} (hn : n = n₀) (he : e = e₀) (hfac : sphereVol 2 n₀ e₀ = a * 2 ^ v)
      (hodd : ¬ 2 ∣ a) (ha2 : 2 ≤ a) : False :=
    primeToPart_ne_one_of_factor le_rfl (hn ▸ he ▸ hfac) hodd ha2 hpt1
  zify [show 1 ≤ e by omega, show e ≤ n + 1 by omega] at hquad hn_ge
  interval_cases e <;> norm_num at hquad hn_ge
  · nlinarith
  · have : (n : ℤ) ≤ 39 := by nlinarith
    exact hkill (by omega : n = 35) rfl (a := 48021) (v := 3) (by decide) (by decide) (by decide)
  · have : (n : ℤ) ≤ 47 := by nlinarith
    exact hkill (by omega : n = 41) rfl (a := 2679289) (v := 1) (by decide) (by decide) (by decide)
  · have : (n : ℤ) ≤ 58 := by nlinarith
    rcases (by omega : n = 47 ∨ n = 55) with h | h
    · exact hkill h rfl (a := 147185) (v := 9) (by decide) (by decide) (by decide)
    · exact hkill h rfl (a := 920957) (v := 8) (by decide) (by decide) (by decide)

private lemma binary_n_quad_of_var {n e : ℕ} (he : 2 ≤ e) (hen : e ≤ n)
    {x : Fin e → ℕ} (hx_mono : StrictMono x)
    (hprod : (∏ i : Fin e, primeToPartAux 2 (x i)) = primeToPartAux 2 e.factorial)
    (hsym : x ⟨0, by omega⟩ + x ⟨e - 1, by omega⟩ = n + 1)
    (hsplit : Polynomial.C ((-1 : ℚ) ^ e * (e.factorial : ℚ)) * lloydPoly 2 n e =
      Polynomial.C ((2 : ℚ) ^ e) * ∏ i : Fin e, (Polynomial.X - Polynomial.C (x i : ℚ))) :
    2 * ((n : ℚ) + 1) ^ 2 ≤
      3 * (e : ℚ) * ((e : ℚ) - 1) * (3 * ((n : ℚ) - (e : ℚ)) + ((e : ℚ) + 1)) := by
  have hrat : (2 : ℚ) * (x ⟨0, by omega⟩ : ℚ) ≤ (x ⟨e - 1, by omega⟩ : ℚ) := by
    exact_mod_cast (root_ratio_primePow Nat.prime_two he hx_mono hprod).ratio_p2 rfl
  have hsym_q : (x ⟨0, by omega⟩ : ℚ) + (x ⟨e - 1, by omega⟩ : ℚ) = (n : ℚ) + 1 := by
    exact_mod_cast hsym
  have hv := (lloyd_roots_vieta_and_var (by omega : 1 ≤ 2) (by omega) (by omega) hsplit).2
  set μ : ℚ := (∑ i : Fin e, (x i : ℚ)) / (e : ℚ)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (subset_univ ({⟨0, by omega⟩, ⟨e - 1, by omega⟩} : Finset (Fin e)))
    fun i _ _ => sq_nonneg ((x i : ℚ) - μ)
  rw [Finset.sum_pair (Fin.ne_of_val_ne (show (0 : ℕ) ≠ e - 1 by omega))] at hle
  have hvar48 : 48 * ∑ i : Fin e, ((x i : ℚ) - μ) ^ 2 =
      4 * (e : ℚ) * ((e : ℚ) - 1) * (3 * ((n : ℚ) - (e : ℚ)) + ((e : ℚ) + 1)) := by
    cast_linarith [hv]
  nlinarith [sq_nonneg (((x ⟨e - 1, by omega⟩ : ℚ) - μ) + ((x ⟨0, by omega⟩ : ℚ) - μ)),
    show (0 : ℚ) ≤ (n : ℚ) + 1 by positivity]

private lemma binary_quad_of_oddPart_lt {n e k : ℕ} (he : 2 ≤ e) (hk : 1 ≤ k)
    {x : Fin e → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ i : Fin e, 1 ≤ x i)
    (hprod : (∏ i : Fin e, primeToPartAux 2 (x i)) = primeToPartAux 2 e.factorial)
    (hsym : x ⟨0, by omega⟩ + x ⟨e - 1, by omega⟩ = n + 1)
    (hcent : ((x ⟨e - 1, by omega⟩ : ℚ) - ((n + 1 : ℕ) : ℚ) / 2) ^ 2 <
      ((e - 1 : ℕ) : ℚ) * ((n + 1 - e : ℕ) : ℚ))
    (hodd_lt : primeToPartAux 2 e.factorial < ∏ i ∈ range e, (2 * (i / k) + 1)) :
    (2 ^ k - 1) ^ 2 * (n + 1) ^ 2 < 4 * (2 ^ k + 1) ^ 2 * (e - 1) * (n + 1 - e) := by
  have hrat_q : ((2 ^ k : ℕ) : ℚ) * (x ⟨0, by omega⟩ : ℚ) ≤ (x ⟨e - 1, by omega⟩ : ℚ) := by
    exact_mod_cast binary_oddPart_pigeonhole he hk hx_mono hx_pos hprod hodd_lt
  have hsym_q : (x ⟨0, by omega⟩ : ℚ) + (x ⟨e - 1, by omega⟩ : ℚ) = ((n + 1 : ℕ) : ℚ) := by
    exact_mod_cast hsym
  have h1r : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
  set r : ℚ := ((2 ^ k : ℕ) : ℚ)
  set s : ℚ := (x ⟨e - 1, by omega⟩ : ℚ) - ((n + 1 : ℕ) : ℚ) / 2
  have hr1 : (1 : ℚ) ≤ r := Nat.one_le_cast.mpr h1r
  have hs_ge : (r - 1) * ((n + 1 : ℕ) : ℚ) ≤ 2 * (r + 1) * s := by
    dsimp only [s]
    nlinarith
  have hq_lt : (r - 1) ^ 2 * ((n + 1 : ℕ) : ℚ) ^ 2 <
      4 * (r + 1) ^ 2 * ((e - 1 : ℕ) : ℚ) * ((n + 1 - e : ℕ) : ℚ) := by
    have hmul := mul_lt_mul_of_pos_left hcent (show (0 : ℚ) < 4 * (r + 1) ^ 2 by positivity)
    nlinarith [show (0 : ℚ) ≤ (r - 1) * ((n + 1 : ℕ) : ℚ) by positivity]
  have hcast : (((2 ^ k - 1) ^ 2 * (n + 1) ^ 2 : ℕ) : ℚ) <
      (((4 * (2 ^ k + 1) ^ 2 * (e - 1) * (n + 1 - e) : ℕ) : ℚ)) := by
    push_cast [Nat.cast_sub h1r]
    simpa only [r, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using hq_lt
  exact_mod_cast hcast

/-- Complete binary elimination for `e ≥ 2` and `n ≥ 2e + 2`: the only survivor is the binary
Golay code with `(n, e) = (23, 3)` and `|C| = 2^12`. -/
lemma binary_perfectCode_classification {α : Type u} [Fintype α] [DecidableEq α]
    {n e : ℕ} (hq : Fintype.card α = 2) (he : 2 ≤ e) (hn : 2 * e + 2 ≤ n)
    {C : Finset (Fin n → α)} (hC : IsPerfectCode e C) :
    n = 23 ∧ e = 3 ∧ C.card = 2 ^ 12 := by
  have hq2 : 2 ≤ Fintype.card α := by omega
  obtain ⟨x, hx_mono, hx_rng, _, hsplit⟩ := lloyd_theorem hq2 (by omega) (by omega) hC
  rw [hq] at hsplit
  have hx_pos : ∀ i : Fin e, 1 ≤ x i := fun i => (hx_rng i).1
  have hprod := primePow_lloyd_prod_primeToPart Nat.prime_two (f := 1) (by simpa using hq)
    hC (by simpa using hsplit)
  have hsym := binary_lloyd_roots_symm (by omega) (by omega) hx_mono hsplit
  have hdvd := binary_perfectCode_succ_dvd_succ hq (by omega) hC
  obtain ⟨s, _, hvol, _⟩ := sphereVol_eq_prime_pow_of_isPerfectCode Nat.prime_two (f := 1)
    (by simpa using hq) hC
  have hpt1 : primeToPartAux 2 (sphereVol 2 n e) = 1 := by
    rw [pow_one] at hvol
    simpa [hvol] using (padicVal_pow_self (p := 2) (k := s) le_rfl).1
  -- Dispatch by radius `e = 2`, `e = 3`, `4 ≤ e ≤ 7`, and `e ≥ 8`.
  by_cases he2 : e = 2
  · exfalso
    subst he2
    have hq := binary_n_quad_of_var (by omega) (by omega) hx_mono hprod hsym hsplit
    norm_num at hq
    cast_nlinarith [hn, hq]
  · by_cases he3 : e = 3
    · subst he3
      have hq_var := binary_n_quad_of_var (by omega) (by omega) hx_mono hprod hsym hsplit
      have hn_le23 : n ≤ 23 := by
        norm_num at hq_var
        exact_mod_cast (by nlinarith : (n : ℚ) ≤ 23)
      have hn23 : n = 23 := binary_e3_eq_23 (by omega) hn_le23 hdvd hpt1
      subst hn23
      exact ⟨rfl, rfl, card_of_perfectCode_sphereVol_pow (q := 2) (s := 11) (k := 12)
        hq hC (by decide) rfl⟩
    · exfalso
      have he4 : 4 ≤ e := by omega
      have hn_ge : 6 * e + 5 ≤ n := binary_roots_gaps_and_n_ge he4 hn hx_mono hsplit
      have hcent := binary_root_centered_bound (by omega) (by omega) hx_mono hsplit
      by_cases he_le7 : e ≤ 7
      · have hodd_lt : primeToPartAux 2 e.factorial < ∏ i ∈ range e, (2 * (i / 2) + 1) := by
          have hok : ∀ i : Fin 4,
              let p : ℕ × ℕ := match i with
                | 0 => (3, 3) | 1 => (15, 3) | 2 => (45, 4) | 3 => (315, 4)
              (i.val + 4).factorial = p.1 * 2 ^ p.2 ∧ ¬ 2 ∣ p.1 ∧
                p.1 < ∏ j ∈ range (i.val + 4), (2 * (j / 2) + 1) := by decide
          obtain ⟨h1, h2, h3⟩ := hok ⟨e - 4, by omega⟩
          rw [show e - 4 + 4 = e by omega] at h1 h3
          exact primeToPart2_fac_lt_of_factor h1 h2 h3
        have hquad := binary_quad_of_oddPart_lt (k := 2) (by omega) (by omega) hx_mono
          hx_pos hprod hsym hcent hodd_lt
        norm_num at hquad
        exact binary_e4_to_7_impossible he4 he_le7 hn_ge hdvd hquad hpt1
      · have hquad := binary_quad_of_oddPart_lt (k := 3) (by omega) (by omega) hx_mono
          hx_pos hprod hsym hcent (primeToPart2_fac_lt_div3 (by omega))
        norm_num at hquad
        obtain ⟨d, rfl⟩ : ∃ d, n = 6 * e + 5 + d := ⟨n - (6 * e + 5), by omega⟩
        zify [show 1 ≤ e by omega, show e ≤ 6 * e + 5 + d + 1 by omega] at hquad
        nlinarith

end BinaryClassification

end Cslib.Code.TietavainenGolay
