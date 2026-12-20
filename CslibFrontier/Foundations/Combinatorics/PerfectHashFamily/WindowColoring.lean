/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/
module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.PerfectHashFamily.Basic
public import Mathlib.Data.Fintype.Powerset
import CslibFrontier.Foundations.Analysis.SpecialFunctions.DescFactorialExp
import CslibFrontier.Foundations.Combinatorics.ColoringCount
import CslibFrontier.Foundations.Combinatorics.FiniteCover
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Trading the number of colors against the size of a perfect hash family

For injectivity on sets of size `b`, choose about `b (b / d + 1)` colors when `b > 0`.
This bounds both the hash family size and the number of color subsets of size at most `d`.
The bounds are original applications of the birthday estimate and finite covering.

## Main results

* `exists_windowColorings` bounds the number of colorings and the state count per coloring.
-/

namespace Cslib
open Finset

private theorem exp_bound (d : ℕ) : Real.exp d ≤ (3 : ℝ) ^ d := by
  rw [← mul_one (d : ℝ), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _

open Classical in
private theorem colorDensity (n b d c : ℕ) (hc : 2 * b ≤ c) (pos : 0 < c)
    (div : b * b ≤ d * c) (S : Finset (Fin n)) (sz : #S = b) :
    Fintype.card (Fin n → Fin c) ≤ 3 ^ d * Fintype.card {h : Fin n → Fin c // Set.InjOn h S} := by
  have cp : (0 : ℝ) < c := by exact_mod_cast pos
  have h : (b : ℝ) * (b - 1 : ℝ) / c ≤ d := by
    apply (div_le_iff₀ cp).mpr
    exact le_trans (by nlinarith : (b : ℝ) * (b - 1 : ℝ) ≤ b * (b : ℝ))
      (by exact_mod_cast div)
  have : NeZero c := ⟨pos.ne'⟩
  have cnt : 0 < (Fintype.card (Fin n → Fin c) : ℝ) := by positivity
  have e : (3 ^ d : ℝ)⁻¹ ≤
      (#(univ.filter fun h : Fin n → Fin c => Set.InjOn h S) : ℝ) /
        Fintype.card (Fin n → Fin c) := by
    rw [colorful_prob_eq S pos, sz]
    refine le_trans (inv_anti₀ (Real.exp_pos _) (exp_bound d)) ?_
    rw [← Real.exp_neg]
    exact (Real.exp_le_exp.mpr (neg_le_neg h)).trans
      (Nat.exp_le_descFactorial_div_pow pos (by omega))
  rw [le_div_iff₀ cnt, inv_mul_le_iff₀ (by positivity)] at e
  rw [Fintype.card_subtype]
  exact_mod_cast e

/-- A perfect hash family for sets of size `b`, with a bound on the number of
maps and on the number of color subsets of size at most `d`. -/
public theorem exists_windowColorings (n b d : ℕ) (hd : 0 < d) :
    ∃ (c : ℕ) (P : Finset (Fin n → Fin c)), IsPerfectHashFamily P b ∧
      #P ≤ (n + 1) * 3 ^ d ∧
      #{T : Finset (Fin c) | #T ≤ d} ≤ (6 * (b / d + 1) ^ 2) ^ d := by
  classical
  by_cases hb : b = 0
  · subst b
    let f : Fin n → Fin 1 := fun _ => 0
    refine ⟨1, {f}, ?_, ?_, ?_⟩
    · intro S h
      rw [card_eq_zero.mp h]
      exact ⟨f, mem_singleton_self _, by simp⟩
    · rw [card_singleton]
      have : 0 < (n + 1) * 3 ^ d := by positivity
      omega
    · have h := card_filter_le (s := (univ : Finset (Finset (Fin 1)))) (fun T => #T ≤ d)
      rw [card_univ, show Fintype.card (Finset (Fin 1)) = 2 by decide] at h
      simp only [Nat.zero_div, zero_add, one_pow, mul_one]
      exact h.trans ((by decide : 2 ≤ 6).trans (Nat.le_pow hd))
  let u := b / d + 1
  let c := 2 * b * u
  have bu : b ≤ d * u := (Nat.div_lt_iff_lt_mul hd |>.mp
    (Nat.lt_succ_self (b / d))).le.trans_eq (Nat.mul_comm _ _)
  have cp : 0 < c := by
    have : 0 < b := by omega
    unfold c u
    positivity
  have bc : 2 * b ≤ c := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have div : b * b ≤ d * c := by unfold c; nlinarith [Nat.mul_le_mul_right b bu]
  let W := {S : Finset (Fin n) // #S = b}
  have : NeZero c := ⟨cp.ne'⟩
  have small : Fintype.card W ≤ 2 ^ n := by
    have := Fintype.card_le_of_injective (fun v : W => v.val) Subtype.val_injective
    simpa using this
  obtain ⟨H, hit⟩ := exists_cover_of_density
    (fun f : Fin n → Fin c => fun S : W => Set.InjOn f S.val)
    (3 ^ d) n (by positivity) small
    (fun S => colorDensity n b d c bc cp div S.val S.property)
  refine ⟨c, univ.image H, ?_, card_image_le.trans (by simp [Nat.mul_comm]), ?_⟩
  · intro S eq
    obtain ⟨i, hi⟩ := hit ⟨S, eq⟩
    exact ⟨_, mem_image_of_mem H (mem_univ i), hi⟩
  · rw [card_filter_card_le_eq_sum_choose, Fintype.card_fin]
    let t := 2 * u ^ 2
    have ht : 0 < t := by unfold t u; positivity
    have tc : c ≤ d * t := by unfold c t; nlinarith [Nat.mul_le_mul_right u bu]
    have tp : (0 : ℝ) < t := by exact_mod_cast ht
    have e := sum_choose_le_exp_mul_pow c d t (by exact_mod_cast (show 1 ≤ t from ht))
    have ub : Real.exp ((c : ℝ) / t) ≤ (3 : ℝ) ^ d := by
      have h : (c : ℝ) / t ≤ d := (div_le_iff₀ tp).mpr (by exact_mod_cast tc)
      exact (Real.exp_le_exp.mpr h).trans (exp_bound d)
    have h := e.trans (mul_le_mul_of_nonneg_right ub (by positivity : 0 ≤ (t : ℝ) ^ d))
    rw [← mul_pow] at h
    have size : (∑ j ∈ range (d + 1), c.choose j) ≤ (3 * t) ^ d := by exact_mod_cast h
    rw [show 3 * t = 6 * (b / d + 1) ^ 2 by unfold t u; ring] at size
    exact size

end Cslib
