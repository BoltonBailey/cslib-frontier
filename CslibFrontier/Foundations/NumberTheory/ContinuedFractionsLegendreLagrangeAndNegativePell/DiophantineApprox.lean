/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.Defs

import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.Internal
import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.RationalCF
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diophantine Approximation over `ℚ`: Lagrange, Legendre, Borel, and Hurwitz

Strictly zero-`Real`, zero-`Complex` formalization of Lagrange's best-approximation laws,
Legendre's `1 / (2 q²)` convergent criterion, Borel's sharp two-convergent theorem, and Hurwitz's
sharp three-convergent `5 (r - p / q)² q⁴ < 1` theorem over `ℚ`.

## Main results

* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.lagrange_best_approximation_rat`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.legendre_convergent_of_lt_inv_two_sq_and_sharp`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.borel_two_convergent_and_sharp`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.hurwitz_three_convergent_five_and_sharp`

## References

* J.-L. Lagrange, *Traité de la résolution des équations numériques de tous les degrés* (1798).
* A.-M. Legendre, *Essai sur la théorie des nombres* (Paris: Duprat, 1798).
* A. Hurwitz, Math. Ann. 39 (1891), 279–284; É. Borel, J. Math. Pures Appl. (5) 9 (1903),
  329–375.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.ContinuedFractionsAndNegPell

open Internal

private theorem isCanonicalCFTail_drop {as : List ℕ} (h : IsCanonicalCFTail as) :
    ∀ k : ℕ, IsCanonicalCFTail (as.drop k)
  | 0 => h
  | k + 1 => by
      cases as with
      | nil => exact ⟨fun _ hx => False.elim (List.not_mem_nil hx), fun hne => False.elim (hne rfl)⟩
      | cons _ _ => exact isCanonicalCFTail_drop (isCanonicalCFTail_of_cons h) k

private theorem abs_sub_div_eq {r : ℚ} {p : ℤ} {q : ℕ} (hq : 1 ≤ q) :
    |r - (p : ℚ) / (q : ℚ)| = |(q : ℚ) * r - (p : ℚ)| / (q : ℚ) := by
  have hq_pos : (0 : ℚ) < (q : ℚ) := by cast_linarith
  have hid : r - (p : ℚ) / (q : ℚ) = ((q : ℚ) * r - (p : ℚ)) / (q : ℚ) := by
    field_simp [hq_pos.ne']
  rw [hid, abs_div, abs_of_pos hq_pos]

private theorem cfConv_step_decomp (r : ℚ) {k : ℕ} (hk1 : k + 1 ≤ (ratCF r).snd.length) :
    let a₀ := (ratCF r).fst
    let as := (ratCF r).snd
    let t := evalCFTail (as.drop (k + 1))
    let D_val : ℚ := (cfConvDen a₀ as (k + 1) : ℚ) + (cfConvDen a₀ as k : ℚ) * t
    0 ≤ t ∧ t < 1 ∧ 0 < D_val ∧
    (k + 1 < as.length → 0 < t) ∧
    |(cfConvDen a₀ as k : ℚ) * r - (cfConvNum a₀ as k : ℚ)| = 1 / D_val ∧
    |(cfConvDen a₀ as (k + 1) : ℚ) * r - (cfConvNum a₀ as (k + 1) : ℚ)| = t / D_val ∧
    (|r - (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ)| * (cfConvDen a₀ as k : ℚ) ^ 2) *
        ((cfConvDen a₀ as (k + 1) : ℚ) / (cfConvDen a₀ as k : ℚ)) ^ 2 +
      |r - (cfConvNum a₀ as (k + 1) : ℚ) / (cfConvDen a₀ as (k + 1) : ℚ)| *
        (cfConvDen a₀ as (k + 1) : ℚ) ^ 2 =
      (cfConvDen a₀ as (k + 1) : ℚ) / (cfConvDen a₀ as k : ℚ) ∧
    ∀ (p : ℤ) (q : ℕ),
      ∃ u v : ℤ,
        (q : ℤ) = u * (cfConvDen a₀ as k : ℤ) + v * (cfConvDen a₀ as (k + 1) : ℤ) ∧
        p = u * cfConvNum a₀ as k + v * cfConvNum a₀ as (k + 1) ∧
        |(q : ℚ) * r - (p : ℚ)| = |(u : ℚ) - (v : ℚ) * t| / D_val := by
  obtain ⟨hcan, heval_cf, _⟩ := existsUnique_canonical_ratCF r
  obtain ⟨_, _, hmain, hdet_all, _⟩ := cfConv_det_coprime_sandwich_and_fib r
  set a₀ := (ratCF r).fst
  set as := (ratCF r).snd
  set t := evalCFTail (as.drop (k + 1))
  set pk := cfConvNum a₀ as k
  set qk := cfConvDen a₀ as k
  set pk1 := cfConvNum a₀ as (k + 1)
  set qk1 := cfConvDen a₀ as (k + 1)
  set D_val : ℚ := (qk1 : ℚ) + (qk : ℚ) * t
  have ht0 : 0 ≤ t := evalCFTail_nonneg _
  have ht1 : t < 1 := evalCFTail_lt_one (isCanonicalCFTail_drop hcan (k + 1))
  have hqk_ge1 : 1 ≤ qk := (hmain k (by omega)).left
  have hqk1_ge1 : 1 ≤ qk1 := (hmain (k + 1) hk1).left
  have hqk_pos : (0 : ℚ) < (qk : ℚ) := by cast_linarith
  have hqk1_pos : (0 : ℚ) < (qk1 : ℚ) := by cast_linarith
  have hD_pos : 0 < D_val := by positivity
  rcases hst_k : cfConvState a₀ as k with ⟨⟨pPrev, qPrev⟩, ⟨pk', qk'⟩⟩
  have hst1 : cfConvState a₀ as (k + 1) =
      ((pk', qk'), ((as[k] : ℤ) * pk' + pPrev, as[k] * qk' + qPrev)) := by
    simp only [cfConvState, hst_k, List.drop_eq_getElem_cons (show k < as.length by omega)]
  obtain ⟨_, _, _, hmob1⟩ := hst1 ▸ cfConvState_invariants a₀ hcan.left (k + 1) hk1
  have hr_eq : r = ((pk1 : ℚ) + (pk : ℚ) * t) / D_val := by
    simpa only [pk, qk, pk1, qk1, cfConvNum, cfConvDen, hst_k, hst1, D_val] using
      heval_cf.symm.trans hmob1
  have hdet_z : pk1 * (qk : ℤ) - pk * (qk1 : ℤ) = (-1 : ℤ) ^ k := hdet_all k hk1
  have hdet_q : (pk1 : ℚ) * (qk : ℚ) - (pk : ℚ) * (qk1 : ℚ) = (-1 : ℚ) ^ k := by
    exact_mod_cast hdet_z
  have hlin_k : (qk : ℚ) * r - (pk : ℚ) = ((-1 : ℚ) ^ k) / D_val := by
    rw [hr_eq]
    field_simp [hD_pos.ne']
    dsimp only [D_val]
    linarith
  have hlin_k1 : (qk1 : ℚ) * r - (pk1 : ℚ) = -((-1 : ℚ) ^ k) * t / D_val := by
    rw [hr_eq]
    field_simp [hD_pos.ne']
    dsimp only [D_val]
    linear_combination -t * hdet_q
  have herr_k : |(qk : ℚ) * r - (pk : ℚ)| = 1 / D_val := by
    rw [hlin_k, abs_div, abs_neg_one_pow, abs_of_pos hD_pos]
  have herr_k1 : |(qk1 : ℚ) * r - (pk1 : ℚ)| = t / D_val := by
    rw [hlin_k1, abs_div, abs_mul, abs_neg, abs_neg_one_pow, one_mul, abs_of_nonneg ht0,
      abs_of_pos hD_pos]
  refine ⟨ht0, ht1, hD_pos, fun hlt => ?_, herr_k, herr_k1, ?_, fun p q => ?_⟩
  · exact (evalCFTail_pos_and_lt_one (isCanonicalCFTail_drop hcan (k + 1))
      (mt List.drop_eq_nil_iff.mp (by omega))).left
  · rw [abs_sub_div_eq hqk_ge1, abs_sub_div_eq hqk1_ge1, herr_k, herr_k1]
    dsimp only [D_val]
    change (1 / ((qk1 : ℚ) + (qk : ℚ) * t) / (qk : ℚ) * (qk : ℚ) ^ 2) *
        ((qk1 : ℚ) / (qk : ℚ)) ^ 2 +
      t / ((qk1 : ℚ) + (qk : ℚ) * t) / (qk1 : ℚ) * (qk1 : ℚ) ^ 2 = (qk1 : ℚ) / (qk : ℚ)
    field_simp
  · let sgn : ℤ := (-1 : ℤ) ^ k
    let u : ℤ := sgn * (pk1 * (q : ℤ) - p * (qk1 : ℤ))
    let v : ℤ := sgn * (p * (qk : ℤ) - pk * (q : ℤ))
    have hsgn2 : sgn * sgn = 1 := by
      rw [← mul_pow]
      norm_num
    have hq_uv : (q : ℤ) = u * (qk : ℤ) + v * (qk1 : ℤ) := by
      dsimp only [u, v]
      linear_combination -(q : ℤ) * sgn * hdet_z - (q : ℤ) * hsgn2
    have hp_uv : p = u * pk + v * pk1 := by
      dsimp only [u, v]
      linear_combination -p * sgn * hdet_z - p * hsgn2
    refine ⟨u, v, hq_uv, hp_uv, ?_⟩
    have hqr_p : (q : ℚ) * r - (p : ℚ) = ((u : ℚ) - (v : ℚ) * t) * (-1 : ℚ) ^ k / D_val := by
      have hq_q : (q : ℚ) = (u : ℚ) * (qk : ℚ) + (v : ℚ) * (qk1 : ℚ) := by exact_mod_cast hq_uv
      have hp_q : (p : ℚ) = (u : ℚ) * (pk : ℚ) + (v : ℚ) * (pk1 : ℚ) := by exact_mod_cast hp_uv
      rw [hq_q, hp_q]
      linear_combination (u : ℚ) * hlin_k + (v : ℚ) * hlin_k1
    rw [hqr_p, abs_div, abs_mul, abs_neg_one_pow, mul_one, abs_of_pos hD_pos]

private theorem one_le_abs_q_of_ne_zero {u : ℤ} (hu : u ≠ 0) : (1 : ℚ) ≤ |(u : ℚ)| := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · exact (show (1 : ℚ) ≤ -(u : ℚ) by cast_linarith).trans (neg_le_abs _)
  · exact False.elim (hu rfl)
  · exact (show (1 : ℚ) ≤ (u : ℚ) by cast_linarith).trans (le_abs_self _)

private theorem one_le_abs_sub_mul_of_opp_sign {u v : ℤ} {t : ℚ}
    (ht0 : 0 ≤ t) (hu : u ≠ 0) (hv_neg : v < 0 → 1 ≤ u) (hv_pos : 0 < v → u ≤ -1) :
    (1 : ℚ) ≤ |(u : ℚ) - (v : ℚ) * t| := by
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have := hv_neg hv
    exact (show (1 : ℚ) ≤ (u : ℚ) - (v : ℚ) * t by cast_nlinarith).trans (le_abs_self _)
  · simp only [Int.cast_zero, zero_mul, sub_zero]
    exact one_le_abs_q_of_ne_zero hu
  · have := hv_pos hv
    exact (show (1 : ℚ) ≤ -((u : ℚ) - (v : ℚ) * t) by cast_nlinarith).trans (neg_le_abs _)

/-- J.-L. Lagrange's (1798) first and second laws of best rational approximation over `ℚ`:
(1) for every `k` with `k + 1 ≤ as.length` and every `(p, q)` with `1 ≤ q < q_{k + 1}`,
`|q_k r - p_k| ≤ |q r - p|`;
(2) for every `k` with `1 ≤ k ≤ as.length` and every `(p, q)` with `1 ≤ q`, if
`|r - p / q| < |r - p_k / q_k|` then `q_k < q` (and strictly `|q_k r - p_k| < |q r - p|` whenever
`q ≤ q_k` and `p / q ≠ p_k / q_k`). -/
theorem lagrange_best_approximation_rat (r : ℚ) :
    let a₀ := (ratCF r).fst
    let as := (ratCF r).snd
    (∀ (k : ℕ) (p : ℤ) (q : ℕ),
      k + 1 ≤ as.length → 1 ≤ q → q < cfConvDen a₀ as (k + 1) →
        |(cfConvDen a₀ as k : ℚ) * r - (cfConvNum a₀ as k : ℚ)| ≤ |(q : ℚ) * r - (p : ℚ)|) ∧
    ∀ (k : ℕ) (p : ℤ) (q : ℕ),
      1 ≤ k → k ≤ as.length → 1 ≤ q →
        (|r - (p : ℚ) / (q : ℚ)| <
            |r - (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ)| →
          cfConvDen a₀ as k < q) ∧
        (q ≤ cfConvDen a₀ as k →
          (p : ℚ) / (q : ℚ) ≠ (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ) →
            |(cfConvDen a₀ as k : ℚ) * r - (cfConvNum a₀ as k : ℚ)| <
              |(q : ℚ) * r - (p : ℚ)|) := by
  obtain ⟨_, _, hmain, _, _⟩ := cfConv_det_coprime_sandwich_and_fib r
  set a₀ := (ratCF r).fst
  set as := (ratCF r).snd
  refine ⟨?_, ?_⟩
  · intro k p q hk1 hq1 hq_lt
    obtain ⟨ht0, _, hD_pos, _, herr_k, _, _, hcoord⟩ := cfConv_step_decomp r hk1
    obtain ⟨u, v, hq_uv, _, herr_pq⟩ := hcoord p q
    rw [herr_k, herr_pq]
    refine div_le_div_of_nonneg_right ?_ hD_pos.le
    have hqk_ge1 : 1 ≤ cfConvDen a₀ as k := (hmain k (by omega)).left
    have hu_ne : u ≠ 0 := by
      intro hu0
      rw [hu0, zero_mul, zero_add] at hq_uv
      rcases lt_trichotomy v 0 with hv | rfl | hv <;> nlinarith
    exact one_le_abs_sub_mul_of_opp_sign ht0 hu_ne (fun hv => by nlinarith)
      (fun hv => by nlinarith)
  · intro k p q hk_ge1 hk_le hq1
    have hstrict : q ≤ cfConvDen a₀ as k →
        (p : ℚ) / (q : ℚ) ≠ (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ) →
          |(cfConvDen a₀ as k : ℚ) * r - (cfConvNum a₀ as k : ℚ)| <
            |(q : ℚ) * r - (p : ℚ)| := by
      intro hq_le hne
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
      obtain ⟨ht0, ht1, hD_pos, _, _, herr_m1, _, hcoord⟩ := cfConv_step_decomp r hk_le
      obtain ⟨u, v, hq_uv, hp_uv, herr_pq⟩ := hcoord p q
      rw [herr_m1, herr_pq]
      refine div_lt_div_of_pos_right (ht1.trans_le ?_) hD_pos
      have hqm_ge1 : 1 ≤ cfConvDen a₀ as m := (hmain m (by omega)).left
      have hqk_ge1 : 1 ≤ cfConvDen a₀ as (m + 1) := (hmain (m + 1) hk_le).left
      have hu_ne : u ≠ 0 := by
        intro hu0
        rw [hu0, zero_mul, zero_add] at hq_uv hp_uv
        have hv_ne : (v : ℚ) ≠ 0 := fun hv0 => by
          rw [Int.cast_eq_zero.mp hv0, zero_mul] at hq_uv
          omega
        apply hne
        have hq_q : (q : ℚ) = (v : ℚ) * (cfConvDen a₀ as (m + 1) : ℚ) := by exact_mod_cast hq_uv
        have hp_q : (p : ℚ) = (v : ℚ) * (cfConvNum a₀ as (m + 1) : ℚ) := by exact_mod_cast hp_uv
        rw [hq_q, hp_q, mul_div_mul_left _ _ hv_ne]
      refine one_le_abs_sub_mul_of_opp_sign ht0 hu_ne (fun hv => by nlinarith) (fun hv => ?_)
      rcases lt_or_gt_of_ne hu_ne with h | h <;> nlinarith
    refine ⟨fun hlt_rat => ?_, hstrict⟩
    by_contra hnot_lt
    have hq_le : q ≤ cfConvDen a₀ as k := by omega
    have hne : (p : ℚ) / (q : ℚ) ≠ (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ) :=
      fun heq => lt_irrefl _ (heq ▸ hlt_rat)
    have hlin_lt := hstrict hq_le hne
    have hqk_ge1 : 1 ≤ cfConvDen a₀ as k := (hmain k hk_le).left
    have hq_pos : (0 : ℚ) < (q : ℚ) := by cast_linarith
    have hqk_pos : (0 : ℚ) < (cfConvDen a₀ as k : ℚ) := by cast_linarith
    rw [abs_sub_div_eq hq1, abs_sub_div_eq hqk_ge1, div_lt_div_iff₀ hq_pos hqk_pos] at hlt_rat
    cast_nlinarith [abs_nonneg ((q : ℚ) * r - (p : ℚ))]

private theorem exists_conv_interval {a₀ : ℤ} {as : List ℕ} {q : ℕ}
    (hq0 : cfConvDen a₀ as 0 ≤ q) :
    ∀ m : ℕ, q < cfConvDen a₀ as m →
      ∃ k : ℕ, k + 1 ≤ m ∧ cfConvDen a₀ as k ≤ q ∧ q < cfConvDen a₀ as (k + 1)
  | 0, hlt => by omega
  | m + 1, hlt => by
      by_cases hqm : q < cfConvDen a₀ as m
      · obtain ⟨k, hk1, hle, hlt'⟩ := exists_conv_interval hq0 m hqm
        exact ⟨k, by omega, hle, hlt'⟩
      · exact ⟨m, le_rfl, by omega, hlt⟩

private theorem inv_mul_le_abs_sub_of_div_ne {p₁ p₂ : ℤ} {q₁ q₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hne : (p₁ : ℚ) / (q₁ : ℚ) ≠ (p₂ : ℚ) / (q₂ : ℚ)) :
    ((q₁ : ℚ) * (q₂ : ℚ))⁻¹ ≤ |(p₁ : ℚ) / (q₁ : ℚ) - (p₂ : ℚ) / (q₂ : ℚ)| := by
  have hq₁_pos : (0 : ℚ) < (q₁ : ℚ) := by cast_linarith
  have hq₂_pos : (0 : ℚ) < (q₂ : ℚ) := by cast_linarith
  have hdiff : (p₁ : ℚ) / (q₁ : ℚ) - (p₂ : ℚ) / (q₂ : ℚ) =
      ((p₁ * (q₂ : ℤ) - p₂ * (q₁ : ℤ) : ℤ) : ℚ) / ((q₁ : ℚ) * (q₂ : ℚ)) := by
    push_cast
    field_simp [hq₁_pos.ne', hq₂_pos.ne']
  have hnum_ne : p₁ * (q₂ : ℤ) - p₂ * (q₁ : ℤ) ≠ 0 := fun hz => hne <| by
    rw [div_eq_div_iff hq₁_pos.ne' hq₂_pos.ne']
    exact_mod_cast sub_eq_zero.mp hz
  rw [hdiff, abs_div, abs_of_pos (mul_pos hq₁_pos hq₂_pos), ← one_div]
  exact div_le_div_of_nonneg_right (one_le_abs_q_of_ne_zero hnum_ne) (mul_pos hq₁_pos hq₂_pos).le

private theorem eq_of_div_eq_of_coprime {p₁ p₂ : ℤ} {q₁ q₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hc₁ : Int.gcd p₁ q₁ = 1) (hc₂ : Int.gcd p₂ q₂ = 1)
    (heq : (p₁ : ℚ) / (q₁ : ℚ) = (p₂ : ℚ) / (q₂ : ℚ)) : p₁ = p₂ ∧ q₁ = q₂ := by
  obtain ⟨hp₁, hq₁_eq⟩ := eq_num_den_of_div_eq hq₁ hc₁ rfl
  obtain ⟨hp₂, hq₂_eq⟩ := eq_num_den_of_div_eq hq₂ hc₂ heq
  exact ⟨hp₁.trans hp₂.symm, hq₁_eq.trans hq₂_eq.symm⟩

/-- A.-M. Legendre's (1798) `1 / (2 q²)` convergent criterion (foundation of Shor's factoring
post-processing and Wiener's RSA attack) paired with exact equality sharpness at `r = 1 / 2`:
if `Int.gcd p q = 1`, `1 ≤ q`, and `|r - p / q| < (2 * q²)⁻¹`, then `(p, q)` is literally one of
the canonical convergents `(p_k, q_k)` of `ratCF r`. -/
theorem legendre_convergent_of_lt_inv_two_sq_and_sharp :
    (∀ (r : ℚ) (p : ℤ) (q : ℕ),
      1 ≤ q → Int.gcd p q = 1 → |r - (p : ℚ) / (q : ℚ)| < (2 * (q : ℚ) ^ 2)⁻¹ →
        ∃ k : ℕ, k ≤ (ratCF r).snd.length ∧
          cfConvNum (ratCF r).fst (ratCF r).snd k = p ∧
          cfConvDen (ratCF r).fst (ratCF r).snd k = q) ∧
    |(1 / 2 : ℚ) - (1 : ℚ) / (1 : ℚ)| = (2 * (1 : ℚ) ^ 2)⁻¹ ∧
    ¬ ∃ k : ℕ, k ≤ (ratCF (1 / 2)).snd.length ∧
      cfConvNum (ratCF (1 / 2)).fst (ratCF (1 / 2)).snd k = 1 ∧
      cfConvDen (ratCF (1 / 2)).fst (ratCF (1 / 2)).snd k = 1 := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro r p q hq1 hcop hlt
    obtain ⟨hnumL, hdenL, hmain, _, _⟩ := cfConv_det_coprime_sandwich_and_fib r
    obtain ⟨hlag1, _⟩ := lagrange_best_approximation_rat r
    set a₀ := (ratCF r).fst
    set as := (ratCF r).snd
    have hq_pos : (0 : ℚ) < (q : ℚ) := by cast_linarith
    by_cases hq_vs_L : cfConvDen a₀ as as.length ≤ q
    · have hr_L : r = (cfConvNum a₀ as as.length : ℚ) / (cfConvDen a₀ as as.length : ℚ) := by
        rw [hnumL, hdenL, Rat.num_div_den]
      obtain ⟨hqL_ge1, _, hcopL, _, _⟩ := hmain as.length le_rfl
      by_cases heq : (p : ℚ) / (q : ℚ) = r
      · obtain ⟨hp_eq, hq_eq⟩ := eq_of_div_eq_of_coprime hq1 hqL_ge1 hcop hcopL (heq.trans hr_L)
        exact ⟨as.length, le_rfl, hp_eq.symm, hq_eq.symm⟩
      · exfalso
        have hlow := inv_mul_le_abs_sub_of_div_ne hqL_ge1 hq1 (hr_L ▸ Ne.symm heq)
        rw [← hr_L] at hlow
        have hqL_pos : (0 : ℚ) < (cfConvDen a₀ as as.length : ℚ) := by cast_linarith
        have hmul_lt : 2 * (q : ℚ) ^ 2 < (cfConvDen a₀ as as.length : ℚ) * (q : ℚ) :=
          (inv_lt_inv₀ (mul_pos hqL_pos hq_pos) (by positivity)).mp (hlow.trans_lt hlt)
        cast_nlinarith
    · have hq0 : cfConvDen a₀ as 0 ≤ q := by simpa only [cfConvDen, cfConvState] using hq1
      obtain ⟨k, hk1, hqk_le, hq_lt_k1⟩ := exists_conv_interval hq0 as.length (by omega)
      obtain ⟨hqk_ge1, _, hcop_k, _, _⟩ := hmain k (by omega)
      by_cases heq : (p : ℚ) / (q : ℚ) = (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ)
      · obtain ⟨hp_eq, hq_eq⟩ := eq_of_div_eq_of_coprime hq1 hqk_ge1 hcop hcop_k heq
        exact ⟨k, by omega, hp_eq.symm, hq_eq.symm⟩
      · exfalso
        have hqk_pos : (0 : ℚ) < (cfConvDen a₀ as k : ℚ) := by cast_linarith
        have hlin := hlag1 k p q hk1 hq1 hq_lt_k1
        have hqr_lt : |(q : ℚ) * r - (p : ℚ)| < (2 * (q : ℚ))⁻¹ := by
          have hm := mul_lt_mul_of_pos_left hlt hq_pos
          rw [abs_sub_div_eq hq1, mul_div_cancel₀ _ hq_pos.ne'] at hm
          exact hm.trans_eq (by field_simp [hq_pos.ne'])
        have hr_pk_lt : |r - (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ)| <
            (2 * (q : ℚ) * (cfConvDen a₀ as k : ℚ))⁻¹ := by
          rw [abs_sub_div_eq hqk_ge1]
          exact (div_lt_div_of_pos_right (hlin.trans_lt hqr_lt) hqk_pos).trans_eq
            (by field_simp [hq_pos.ne', hqk_pos.ne'])
        have hsep := inv_mul_le_abs_sub_of_div_ne hq1 hqk_ge1 heq
        have htri : |(p : ℚ) / (q : ℚ) - (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ)| ≤
            |r - (p : ℚ) / (q : ℚ)| +
              |r - (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ)| := by
          rw [abs_sub_comm r]
          exact abs_sub_le _ r _
        have hsum_lt := (hsep.trans htri).trans_lt (add_lt_add hlt hr_pk_lt)
        have hmul := mul_lt_mul_of_pos_right hsum_lt
          (by positivity : (0 : ℚ) < 2 * (q : ℚ) ^ 2 * (cfConvDen a₀ as k : ℚ))
        field_simp at hmul
        cast_linarith
  · rintro ⟨k, hk, hnum_k, hden_k⟩
    have hcan2 : IsCanonicalCFTail [2] :=
      ⟨fun a ha => (List.mem_singleton.mp ha).symm ▸ (by decide),
       fun _ => by simp only [List.getLast_singleton, le_rfl]⟩
    have hcf_half : ratCF (1 / 2) = (0, [2]) :=
      ((existsUnique_canonical_ratCF (1 / 2)).right.right.unique
        ⟨hcan2, by
          simp only [evalCF, evalCFTail]
          norm_num⟩
        ⟨(existsUnique_canonical_ratCF _).left, (existsUnique_canonical_ratCF _).right.left⟩).symm
    rw [hcf_half] at hk hnum_k hden_k
    simp only [List.length_singleton] at hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;>
      simp_all [cfConvNum, cfConvDen, cfConvState]

private theorem gt_floor_natAbs_add_two (x : ℚ) : x < ((⌊x⌋.natAbs + 2 : ℕ) : ℚ) := by
  have hle : (⌊x⌋ : ℚ) ≤ (⌊x⌋.natAbs : ℚ) := by
    rw [← Int.cast_natCast]
    exact Int.cast_le.mpr Int.le_natAbs
  cast_linarith [Int.lt_floor_add_one x]

/-- É. Borel's (1903) sharp two-convergent `1 / (2 q²)` theorem: for every consecutive pair
`{k, k + 1}` with `k + 1 ≤ as.length`, at least one satisfies `|r - p_j / q_j| < (2 * q_j²)⁻¹`,
and the constant `2` cannot be increased to any rational `C > 2`
(witnessed by `evalCF 0 [M, 1, 1, M] = (2 * M + 1) / (2 * M ^ 2 + 2 * M + 1)` at `k = 1`). -/
theorem borel_two_convergent_and_sharp :
    (∀ (r : ℚ) (k : ℕ),
      let a₀ := (ratCF r).fst
      let as := (ratCF r).snd
      k + 1 ≤ as.length →
        ∃ j ∈ ({k, k + 1} : Finset ℕ),
          |r - (cfConvNum a₀ as j : ℚ) / (cfConvDen a₀ as j : ℚ)| <
            (2 * (cfConvDen a₀ as j : ℚ) ^ 2)⁻¹) ∧
    ∀ C : ℚ, 2 < C →
      ∃ (r : ℚ) (k : ℕ),
        let a₀ := (ratCF r).fst
        let as := (ratCF r).snd
        k + 1 < as.length ∧
        ∀ j ∈ ({k, k + 1} : Finset ℕ),
          (C * (cfConvDen a₀ as j : ℚ) ^ 2)⁻¹ <
            |r - (cfConvNum a₀ as j : ℚ) / (cfConvDen a₀ as j : ℚ)| := by
  refine ⟨?_, ?_⟩
  · dsimp only
    intro r k hk1
    obtain ⟨_, _, hmain, _, _⟩ := cfConv_det_coprime_sandwich_and_fib r
    obtain ⟨_, ht1, hD_pos, _, _, herr_k1, hbal, _⟩ := cfConv_step_decomp r hk1
    set a₀ := (ratCF r).fst
    set as := (ratCF r).snd
    have hqk_ge1 : 1 ≤ cfConvDen a₀ as k := (hmain k (by omega)).left
    have hqk1_ge1 : 1 ≤ cfConvDen a₀ as (k + 1) := (hmain (k + 1) hk1).left
    set qk : ℚ := (cfConvDen a₀ as k : ℚ)
    set qk1 : ℚ := (cfConvDen a₀ as (k + 1) : ℚ)
    have hqk_pos : 0 < qk := Nat.cast_pos.mpr (by omega)
    have hqk1_pos : 0 < qk1 := Nat.cast_pos.mpr (by omega)
    by_contra hnone
    push Not at hnone
    have hge_of : ∀ j ∈ ({k, k + 1} : Finset ℕ), 0 < (cfConvDen a₀ as j : ℚ) →
        (1 / 2 : ℚ) ≤ |r - (cfConvNum a₀ as j : ℚ) / (cfConvDen a₀ as j : ℚ)| *
          (cfConvDen a₀ as j : ℚ) ^ 2 := fun j hj hqj =>
      (mul_le_mul_of_nonneg_right (hnone j hj) (sq_nonneg _)).trans_eq' (by field_simp [hqj.ne'])
    have hge_k := hge_of k (Finset.mem_insert_self _ _) hqk_pos
    have hge_k1 :=
      hge_of (k + 1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hqk1_pos
    have hx_eq1 : qk1 / qk = 1 := by
      nlinarith [sq_nonneg (qk1 / qk), sq_nonneg (qk1 / qk - 1), hbal]
    have hqk_eq : qk1 = qk := (div_eq_one_iff_eq hqk_pos.ne').mp hx_eq1
    rw [abs_sub_div_eq hqk1_ge1, herr_k1] at hge_k1
    have hsimp : evalCFTail (as.drop (k + 1)) / (qk1 + qk * evalCFTail (as.drop (k + 1))) / qk1 *
        qk1 ^ 2 = evalCFTail (as.drop (k + 1)) / (1 + evalCFTail (as.drop (k + 1))) := by
      rw [hqk_eq]
      field_simp [hqk_pos.ne', hD_pos.ne']
    rw [hsimp, le_div_iff₀ (by linarith [evalCFTail_nonneg (as.drop (k + 1))])] at hge_k1
    linarith
  · intro C hC
    obtain ⟨M, hM_ge2, hM_gt⟩ : ∃ M : ℕ, 2 ≤ M ∧ 1 / (C - 2) < (M : ℚ) :=
      ⟨(⌊1 / (C - 2)⌋).natAbs + 2, by omega, gt_floor_natAbs_add_two (1 / (C - 2))⟩
    let as : List ℕ := [M, 1, 1, M]
    have hcan : IsCanonicalCFTail as :=
      ⟨fun a ha => by
        simp only [as, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> omega,
       fun _ => by
        simpa only [as, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton]
          using hM_ge2⟩
    let r : ℚ := evalCF 0 as
    have hcf : ratCF r = (0, as) :=
      ((existsUnique_canonical_ratCF r).right.right.unique ⟨hcan, rfl⟩
        ⟨(existsUnique_canonical_ratCF r).left, (existsUnique_canonical_ratCF r).right.left⟩).symm
    have hM_pos : (0 : ℚ) < (M : ℚ) := by cast_linarith
    have hM1_pos : (0 : ℚ) < (M : ℚ) + 1 := by positivity
    have hden_pos : (0 : ℚ) < 2 * (M : ℚ) ^ 2 + 2 * (M : ℚ) + 1 := by positivity
    have hr_val : r = (2 * (M : ℚ) + 1) / (2 * (M : ℚ) ^ 2 + 2 * (M : ℚ) + 1) := by
      dsimp only [r, as, evalCF, evalCFTail]
      field_simp
      ring
    have hCM : 1 < (M : ℚ) * (C - 2) := (div_lt_iff₀ (by linarith)).mp hM_gt
    have hkey : 2 * (M : ℚ) ^ 2 + 2 * (M : ℚ) + 1 < C * (M : ℚ) * ((M : ℚ) + 1) := by
      cast_nlinarith
    refine ⟨r, 1, ?_, fun j hj => ?_⟩
    · rw [hcf]
      exact show 1 + 1 < 4 by decide
    simp only [hcf]
    rcases Finset.mem_insert.mp hj with rfl | hj2
    · simp only [as, cfConvNum, cfConvDen, cfConvState, List.drop_zero, mul_zero, zero_add,
        mul_one, add_zero, Int.cast_one, hr_val]
      have hdiff : (2 * (M : ℚ) + 1) / (2 * (M : ℚ) ^ 2 + 2 * (M : ℚ) + 1) - 1 / (M : ℚ) =
          -(((M : ℚ) + 1) / ((M : ℚ) * (2 * (M : ℚ) ^ 2 + 2 * (M : ℚ) + 1))) := by
        field_simp
        ring
      rw [hdiff, abs_neg, abs_of_pos (by positivity), ← one_div,
        div_lt_div_iff₀ (by positivity) (mul_pos hM_pos hden_pos)]
      nlinarith
    · rw [Finset.mem_singleton.mp hj2]
      simp only [as, cfConvNum, cfConvDen, cfConvState, List.drop_succ_cons, List.drop_zero,
        mul_zero, zero_add, mul_one, add_zero, one_mul, Int.cast_one, Nat.cast_add, Nat.cast_one,
        hr_val]
      have hdiff : (2 * (M : ℚ) + 1) / (2 * (M : ℚ) ^ 2 + 2 * (M : ℚ) + 1) -
          1 / ((M : ℚ) + 1) =
          (M : ℚ) / (((M : ℚ) + 1) * (2 * (M : ℚ) ^ 2 + 2 * (M : ℚ) + 1)) := by
        field_simp
        ring
      rw [hdiff, abs_of_pos (by positivity), ← one_div,
        div_lt_div_iff₀ (by positivity) (mul_pos hM1_pos hden_pos)]
      nlinarith

private theorem sq_eq_five_mul_sq_impossible {a b : ℕ} (hcop : Nat.Coprime b a) :
    (2 * (a : ℤ) - (b : ℤ)) ^ 2 ≠ 5 * (b : ℤ) ^ 2 := by
  intro heq
  have hmod3 : ∀ x y : ZMod 3, (2 * x - y) ^ 2 = 5 * y ^ 2 → x = 0 ∧ y = 0 := by decide
  have hz : (2 * (a : ZMod 3) - (b : ZMod 3)) ^ 2 = 5 * (b : ZMod 3) ^ 2 := by
    have h := congrArg (Int.cast : ℤ → ZMod 3) heq
    simpa only [Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using h
  obtain ⟨ha0, hb0⟩ := hmod3 (a : ZMod 3) (b : ZMod 3) hz
  have h1 : 3 ∣ 1 := hcop ▸ Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff b 3).mp hb0)
    ((ZMod.natCast_eq_zero_iff a 3).mp ha0)
  omega

private theorem ratio_sq_lt_add_one_of_hurwitz_viol {e₁ e₂ : ℚ} {q₁ q₂ : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₁_le : q₁ ≤ q₂) (hcop : Nat.Coprime q₁ q₂)
    (he₁_pos : 0 < e₁) (he₂_pos : 0 < e₂)
    (he₁_ge : 1 ≤ 5 * e₁ ^ 2) (he₂_ge : 1 ≤ 5 * e₂ ^ 2)
    (hrel : e₁ * ((q₂ : ℚ) / (q₁ : ℚ)) ^ 2 + e₂ = (q₂ : ℚ) / (q₁ : ℚ)) :
    ((q₂ : ℚ) / (q₁ : ℚ)) ^ 2 < (q₂ : ℚ) / (q₁ : ℚ) + 1 := by
  set x : ℚ := (q₂ : ℚ) / (q₁ : ℚ)
  have hq₁_pos : (0 : ℚ) < (q₁ : ℚ) := by cast_linarith
  have hx_ge1 : 1 ≤ x := (one_le_div hq₁_pos).mpr (by cast_linarith)
  have hprod_ge1 : 1 ≤ 5 * e₁ * e₂ := by
    have hsq : 1 ≤ (5 * e₁ * e₂) ^ 2 := by nlinarith
    nlinarith
  have hquartic_le : (x ^ 2 + 1) ^ 2 ≤ 5 * x ^ 2 := by
    have hdiff : 5 * x ^ 2 - (x ^ 2 + 1) ^ 2 =
        (5 * e₁ ^ 2 - 1) * x ^ 4 + 2 * (5 * e₁ * e₂ - 1) * x ^ 2 + (5 * e₂ ^ 2 - 1) := by
      rw [show 5 * x ^ 2 = 5 * (e₁ * x ^ 2 + e₂) ^ 2 by rw [hrel]]
      ring
    nlinarith [sq_nonneg (x ^ 2), sq_nonneg x]
  have hle0 : x ^ 2 - x - 1 ≤ 0 := by
    have hfac : (x ^ 2 - x - 1) * (x ^ 2 + x - 1) ≤ 0 := by
      linarith [show (x ^ 2 - x - 1) * (x ^ 2 + x - 1) = (x ^ 2 + 1) ^ 2 - 5 * x ^ 2 by ring]
    nlinarith
  have hne0 : x ^ 2 - x - 1 ≠ 0 := fun heq0 => by
    have h5 : (2 * x - 1) ^ 2 = 5 := by linear_combination 4 * heq0
    have h5_z_q : (2 * (q₂ : ℚ) - (q₁ : ℚ)) ^ 2 = 5 * (q₁ : ℚ) ^ 2 := by
      have hm : (q₁ : ℚ) ^ 2 * (2 * x - 1) ^ 2 = 5 * (q₁ : ℚ) ^ 2 := by
        rw [h5]
        ring
      have hlhs : (q₁ : ℚ) ^ 2 * (2 * x - 1) ^ 2 = (2 * (q₂ : ℚ) - (q₁ : ℚ)) ^ 2 := by
        dsimp only [x]
        field_simp [hq₁_pos.ne']
      linarith
    exact sq_eq_five_mul_sq_impossible hcop (by exact_mod_cast h5_z_q)
  linarith [lt_of_le_of_ne hle0 hne0]

private theorem cfConvState_replicate_one (N : ℕ) :
    ∀ j : ℕ, j ≤ N →
      cfConvState 0 (List.replicate N 1 ++ [2]) j =
        (if j = 0 then (1, 0) else ((Nat.fib (j - 1) : ℤ), Nat.fib j),
         ((Nat.fib j : ℤ), Nat.fib (j + 1)))
  | 0, _ => by
      simp only [cfConvState, ↓reduceIte, Nat.fib_zero, zero_add, Nat.fib_one, Nat.cast_zero]
  | j + 1, hj1 => by
      have ih := cfConvState_replicate_one N j (by omega)
      have hdrop : (List.replicate N 1 ++ [2]).drop j =
          1 :: (List.replicate (N - j - 1) 1 ++ [2]) := by
        rw [List.drop_append_of_le_length (by simp only [List.length_replicate]; omega),
          List.drop_replicate]
        conv_lhs => rw [show N - j = (N - j - 1) + 1 by omega]
        rw [List.replicate_succ, List.cons_append]
      simp only [cfConvState, ih, hdrop, Nat.cast_one, one_mul, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, add_tsub_cancel_right]
      cases j with
      | zero => simp only [↓reduceIte, Nat.fib_zero, zero_add, Nat.fib_one]; norm_num
      | succ j' =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right]
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · dsimp only
            exact_mod_cast (show Nat.fib (j' + 1) + Nat.fib j' = Nat.fib (j' + 2) by
              rw [Nat.fib_add_two, add_comm])
          · dsimp only
            rw [show j' + 1 + 1 + 1 = (j' + 1) + 2 from rfl, Nat.fib_add_two (n := j' + 1),
              add_comm]

private theorem fib_docagne_shift (M : ℕ) :
    ∀ j : ℕ,
      (Nat.fib (M + j + 1) : ℤ) * (Nat.fib (j + 1) : ℤ) -
        (Nat.fib (M + j + 2) : ℤ) * (Nat.fib j : ℤ) =
        (-1 : ℤ) ^ j * (Nat.fib (M + 1) : ℤ)
  | 0 => by
      rw [add_zero, zero_add, Nat.fib_one, Nat.fib_zero, pow_zero]
      ring
  | j + 1 => by
      have ih := fib_docagne_shift M j
      have hf1 : (Nat.fib (M + (j + 1) + 2) : ℤ) =
          (Nat.fib (M + j + 1) : ℤ) + (Nat.fib (M + j + 2) : ℤ) := by
        rw [show M + (j + 1) + 2 = (M + j + 1) + 2 by omega]
        exact_mod_cast (Nat.fib_add_two (n := M + j + 1))
      have hf2 : (Nat.fib (j + 1 + 1) : ℤ) = (Nat.fib j : ℤ) + (Nat.fib (j + 1) : ℤ) := by
        exact_mod_cast (Nat.fib_add_two (n := j))
      rw [show M + (j + 1) + 1 = M + j + 2 by omega, hf1, hf2, pow_succ]
      linear_combination -ih

private theorem fib_even_cassini {t : ℕ} (ht : 1 ≤ t) :
    Nat.fib (2 * t - 1) * Nat.fib (2 * t + 1) = (Nat.fib (2 * t)) ^ 2 + 1 := by
  have hc := fib_docagne_shift 0 (2 * t - 1)
  have hodd : Odd (2 * t - 1) := ⟨t - 1, by omega⟩
  rw [show 0 + (2 * t - 1) + 1 = 2 * t by omega, show 0 + (2 * t - 1) + 2 = 2 * t + 1 by omega,
    show 2 * t - 1 + 1 = 2 * t by omega, zero_add, Nat.fib_one, Nat.cast_one, mul_one,
    hodd.neg_one_pow] at hc
  exact_mod_cast (show (Nat.fib (2 * t - 1) : ℤ) * (Nat.fib (2 * t + 1) : ℤ) =
    (Nat.fib (2 * t) : ℤ) ^ 2 + 1 by linear_combination -hc)

/-- The A. Hurwitz (1891) / É. Borel (1903) sharp three-convergent `1 / (√5 q²)` theorem in pure
`ℚ` (zero `Real`): for every consecutive triple `{k, k + 1, k + 2}` with `k + 2 ≤ as.length`, at
least one satisfies `5 * (r - p_j / q_j)² * q_j⁴ < 1`, and `5` cannot be replaced by any rational
`C > 5` (witnessed by Fibonacci ratios `Nat.fib (N + 2) / Nat.fib (N + 3)`). -/
theorem hurwitz_three_convergent_five_and_sharp :
    (∀ (r : ℚ) (k : ℕ),
      let a₀ := (ratCF r).fst
      let as := (ratCF r).snd
      k + 2 ≤ as.length →
        ∃ j ∈ ({k, k + 1, k + 2} : Finset ℕ),
          5 * (r - (cfConvNum a₀ as j : ℚ) / (cfConvDen a₀ as j : ℚ)) ^ 2 *
            (cfConvDen a₀ as j : ℚ) ^ 4 < 1) ∧
    ∀ C : ℚ, 5 < C →
      ∃ (r : ℚ) (k : ℕ),
        let a₀ := (ratCF r).fst
        let as := (ratCF r).snd
        k + 2 < as.length ∧
        ∀ j ∈ ({k, k + 1, k + 2} : Finset ℕ),
          1 < C * (r - (cfConvNum a₀ as j : ℚ) / (cfConvDen a₀ as j : ℚ)) ^ 2 *
            (cfConvDen a₀ as j : ℚ) ^ 4 := by
  refine ⟨?_, ?_⟩
  · dsimp only
    intro r k hk2
    obtain ⟨hcan, _, _⟩ := existsUnique_canonical_ratCF r
    obtain ⟨hnumL, hdenL, hmain, hdet_all, _⟩ := cfConv_det_coprime_sandwich_and_fib r
    set a₀ := (ratCF r).fst
    set as := (ratCF r).snd
    by_cases heq_end : k + 2 = as.length
    · refine ⟨k + 2, by simp only [Finset.mem_insert, Finset.mem_singleton, or_true], ?_⟩
      rw [show r = (cfConvNum a₀ as (k + 2) : ℚ) / (cfConvDen a₀ as (k + 2) : ℚ) by
        rw [heq_end, hnumL, hdenL, Rat.num_div_den], sub_self]
      norm_num
    · by_contra hnone
      push Not at hnone
      have hsq_of_mem : ∀ j ∈ ({k, k + 1, k + 2} : Finset ℕ),
          1 ≤ 5 * (|r - (cfConvNum a₀ as j : ℚ) / (cfConvDen a₀ as j : ℚ)| *
            (cfConvDen a₀ as j : ℚ) ^ 2) ^ 2 := fun j hj => by
        have h := hnone j hj
        rw [mul_pow, sq_abs]
        linarith
      set q0 := cfConvDen a₀ as k
      set q1 := cfConvDen a₀ as (k + 1)
      set q2 := cfConvDen a₀ as (k + 2)
      have hq0_ge1 : 1 ≤ q0 := (hmain k (by omega)).left
      have hq1_ge1 : 1 ≤ q1 := (hmain (k + 1) (by omega)).left
      have hq2_ge1 : 1 ≤ q2 := (hmain (k + 2) hk2).left
      have hq0_pos : (0 : ℚ) < (q0 : ℚ) := by cast_linarith
      have hq1_pos : (0 : ℚ) < (q1 : ℚ) := by cast_linarith
      obtain ⟨_, _, hD0_pos, ht1_fn, herr_0, herr_1, hrel0, _⟩ :=
        cfConv_step_decomp r (show k + 1 ≤ as.length by omega)
      obtain ⟨_, _, hD1_pos, ht2_fn, _, herr_2, hrel1, _⟩ := cfConv_step_decomp r hk2
      have ht1_pos := ht1_fn (by change k + 1 < as.length; omega)
      have ht2_pos := ht2_fn (by change k + 2 < as.length; omega)
      have he0_pos : 0 < |r - (cfConvNum a₀ as k : ℚ) / (q0 : ℚ)| * (q0 : ℚ) ^ 2 := by
        rw [abs_sub_div_eq hq0_ge1, herr_0]
        positivity
      have he1_pos : 0 < |r - (cfConvNum a₀ as (k + 1) : ℚ) / (q1 : ℚ)| * (q1 : ℚ) ^ 2 := by
        rw [abs_sub_div_eq hq1_ge1, herr_1]
        positivity
      have he2_pos : 0 < |r - (cfConvNum a₀ as (k + 2) : ℚ) / (q2 : ℚ)| * (q2 : ℚ) ^ 2 := by
        rw [abs_sub_div_eq hq2_ge1, herr_2]
        positivity
      have hak1_ge1 : 1 ≤ as[k] := hcan.left as[k] (List.getElem_mem (by omega))
      have hak2_ge1 : 1 ≤ as[k + 1] := hcan.left as[k + 1] (List.getElem_mem (by omega))
      rcases hst_k : cfConvState a₀ as k with ⟨⟨_, qPrev⟩, ⟨_, qk'⟩⟩
      have hq1_step : q1 = as[k] * q0 + qPrev := by
        simp only [q1, q0, cfConvDen, cfConvState, hst_k,
          List.drop_eq_getElem_cons (show k < as.length by omega)]
      have hq2_step : q2 = as[k + 1] * q1 + q0 := by
        simp only [q2, q1, q0, cfConvDen, cfConvState, hst_k,
          List.drop_eq_getElem_cons (show k < as.length by omega),
          List.drop_eq_getElem_cons (show k + 1 < as.length by omega)]
      have hcop_consec : ∀ j, j + 1 ≤ as.length →
          Nat.Coprime (cfConvDen a₀ as j) (cfConvDen a₀ as (j + 1)) := fun j hj1 => by
        have h : Int.gcd (cfConvDen a₀ as j : ℤ) (cfConvDen a₀ as (j + 1) : ℤ) = 1 :=
          gcd_eq_one_of_bezout_unit (by
            rw [show (cfConvDen a₀ as j : ℤ) * cfConvNum a₀ as (j + 1) -
                cfConvNum a₀ as j * (cfConvDen a₀ as (j + 1) : ℤ) = (-1 : ℤ) ^ j by
              linarith [hdet_all j hj1], Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow])
        rwa [Int.gcd_natCast_natCast] at h
      have hx_lt := ratio_sq_lt_add_one_of_hurwitz_viol hq0_ge1 (by nlinarith)
        (hcop_consec k (by omega)) he0_pos he1_pos
        (hsq_of_mem k (Finset.mem_insert_self _ _))
        (hsq_of_mem (k + 1) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) hrel0
      have hy_lt := ratio_sq_lt_add_one_of_hurwitz_viol hq1_ge1 (by nlinarith)
        (hcop_consec (k + 1) hk2) he1_pos he2_pos
        (hsq_of_mem (k + 1) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
        (hsq_of_mem (k + 2)
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))) hrel1
      set x : ℚ := (q1 : ℚ) / (q0 : ℚ)
      set y : ℚ := (q2 : ℚ) / (q1 : ℚ)
      have hx_pos : 0 < x := div_pos hq1_pos hq0_pos
      have hy_eq : y = (as[k + 1] : ℚ) + x⁻¹ := by
        dsimp only [y, x]
        rw [hq2_step]
        push_cast
        field_simp
      have hak2_eq1 : as[k + 1] = 1 := by
        by_contra hne1
        have h2 : 2 ≤ as[k + 1] := by omega
        have : 2 < y := by cast_linarith [inv_pos.mpr hx_pos]
        nlinarith
      rw [hak2_eq1, Nat.cast_one] at hy_eq
      rw [hy_eq] at hy_lt
      have hm := mul_lt_mul_of_pos_left hy_lt (sq_pos_of_pos hx_pos)
      rw [show x ^ 2 * (1 + x⁻¹) ^ 2 = (x + 1) ^ 2 by field_simp,
        show x ^ 2 * (1 + x⁻¹ + 1) = 2 * x ^ 2 + x by
          field_simp
          ring] at hm
      linarith
  · intro C hC
    obtain ⟨t, ht_ge2, ht_gt⟩ : ∃ t : ℕ, 2 ≤ t ∧ 4 / (C - 5) < (t : ℚ) :=
      ⟨(⌊4 / (C - 5)⌋).natAbs + 2, by omega, gt_floor_natAbs_add_two (4 / (C - 5))⟩
    let m : ℕ := 2 * t
    let N : ℕ := 2 * m - 3
    let k : ℕ := m - 2
    let r : ℚ := (Nat.fib (N + 2) : ℚ) / (Nat.fib (N + 3) : ℚ)
    obtain ⟨_, hcf_r, _⟩ := ratCF_fib_ratio N
    have hN3_eq : N + 3 = 2 * m := by omega
    have hcassini : Nat.fib (m - 1) * Nat.fib (m + 1) = (Nat.fib m) ^ 2 + 1 :=
      fib_even_cassini (by omega)
    have hfib_2m_sq : (Nat.fib (2 * m)) ^ 2 = (Nat.fib m) ^ 2 * (5 * (Nat.fib m) ^ 2 + 4) := by
      have hf_m1 : Nat.fib (m + 1) = Nat.fib (m - 1) + Nat.fib m := by
        rw [show m + 1 = (m - 1) + 2 by omega, Nat.fib_add_two, show m - 1 + 1 = m by omega]
      have h2m : Nat.fib (2 * m) = Nat.fib m * (2 * Nat.fib (m - 1) + Nat.fib m) := by
        rw [Nat.fib_two_mul, hf_m1]
        congr 1
        omega
      rw [h2m, mul_pow]
      congr 1
      calc (2 * Nat.fib (m - 1) + Nat.fib m) ^ 2
          = 4 * (Nat.fib (m - 1) * (Nat.fib (m - 1) + Nat.fib m)) + (Nat.fib m) ^ 2 := by ring
        _ = 5 * (Nat.fib m) ^ 2 + 4 := by
            rw [← hf_m1, hcassini]
            ring
    have hC_fm : 4 < (C - 5) * (Nat.fib m : ℚ) ^ 2 := by
      have h4_lt : 4 < (t : ℚ) * (C - 5) := (div_lt_iff₀ (by linarith)).mp ht_gt
      have hfm_ge : t ≤ (Nat.fib m) ^ 2 := by
        have h1 : m - 1 ≤ Nat.fib m := by
          simpa only [show m - 1 + 1 = m by omega] using fib_succ_ge_self (m - 1)
        have h2 : t ≤ Nat.fib m := by omega
        nlinarith
      cast_nlinarith
    refine ⟨r, k, by
      dsimp only [r]
      simp only [hcf_r, List.length_append, List.length_replicate, List.length_singleton]
      omega, fun j hj => ?_⟩
    have hj_cases : j = k ∨ j = k + 1 ∨ j = k + 2 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hj
    have hj_le_N : j ≤ N := by rcases hj_cases with rfl | rfl | rfl <;> omega
    simp only [r, hcf_r, cfConvNum, cfConvDen, cfConvState_replicate_one N j hj_le_N]
    have hdoc := fib_docagne_shift (N + 1 - j) j
    rw [show N + 1 - j + j + 1 = N + 2 by omega, show N + 1 - j + j + 2 = N + 3 by omega,
      show N + 1 - j + 1 = N + 2 - j by omega] at hdoc
    have hdoc_sq : ((Nat.fib (N + 2) : ℚ) * (Nat.fib (j + 1) : ℚ) -
        (Nat.fib (N + 3) : ℚ) * (Nat.fib j : ℚ)) ^ 2 = (Nat.fib (N + 2 - j) : ℚ) ^ 2 := by
      have hdoc_q : (Nat.fib (N + 2) : ℚ) * (Nat.fib (j + 1) : ℚ) -
          (Nat.fib (N + 3) : ℚ) * (Nat.fib j : ℚ) = (-1 : ℚ) ^ j * (Nat.fib (N + 2 - j) : ℚ) := by
        exact_mod_cast hdoc
      rw [hdoc_q, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
      norm_num
    have hqj_pos : (0 : ℚ) < (Nat.fib (j + 1) : ℚ) :=
      Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos j))
    have hfN3_pos : (0 : ℚ) < (Nat.fib (N + 3) : ℚ) :=
      Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos _))
    have herr_formula : ((Nat.fib (N + 2) : ℚ) / (Nat.fib (N + 3) : ℚ) -
        ((Nat.fib j : ℤ) : ℚ) / (Nat.fib (j + 1) : ℚ)) ^ 2 * (Nat.fib (j + 1) : ℚ) ^ 4 =
        ((Nat.fib (j + 1) : ℚ) * (Nat.fib (N + 2 - j) : ℚ)) ^ 2 / (Nat.fib (2 * m) : ℚ) ^ 2 := by
      rw [Int.cast_natCast, ← hN3_eq]
      field_simp
      linear_combination hdoc_sq
    have hprod_ge : (Nat.fib m) ^ 2 ≤ Nat.fib (j + 1) * Nat.fib (N + 2 - j) := by
      rcases hj_cases with rfl | rfl | rfl
      · rw [show k + 1 = m - 1 by omega, show N + 2 - k = m + 1 by omega, hcassini]
        omega
      · rw [show k + 1 + 1 = m by omega, show N + 2 - (k + 1) = m by omega, ← sq]
      · rw [show k + 2 + 1 = m + 1 by omega, show N + 2 - (k + 2) = m - 1 by omega, mul_comm,
          hcassini]
        omega
    have hprod_sq_q : (Nat.fib m : ℚ) ^ 4 ≤
        ((Nat.fib (j + 1) : ℚ) * (Nat.fib (N + 2 - j) : ℚ)) ^ 2 := by
      cast_nlinarith [sq_nonneg (Nat.fib m : ℚ)]
    have hf2m_q : (Nat.fib (2 * m) : ℚ) ^ 2 =
        (Nat.fib m : ℚ) ^ 2 * (5 * (Nat.fib m : ℚ) ^ 2 + 4) := by exact_mod_cast hfib_2m_sq
    have hfm_pos : (0 : ℚ) < (Nat.fib m : ℚ) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega))
    have hf2m_pos : (0 : ℚ) < (Nat.fib (2 * m) : ℚ) ^ 2 :=
      sq_pos_of_pos (Nat.cast_pos.mpr (Nat.fib_pos.mpr (by omega)))
    rw [mul_assoc, herr_formula, ← mul_div_assoc, lt_div_iff₀ hf2m_pos, one_mul, hf2m_q]
    nlinarith [sq_pos_of_pos hfm_pos]

end Cslib.NumberTheory.ContinuedFractionsAndNegPell
