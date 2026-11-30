/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card

import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Combinatorics.Hypergeometric.Hoeffding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Lower-Tail Inequality for Hypergeometric Sampling

Proves a strict exponential lower-tail inequality for uniform sampling without replacement on a
finite universe.

If a subset `A` of a finite type `α` of size `q > 0` has density at least `p ∈ [0, 1]`, then for
every admissible sample size `r ≤ q` and `t > 0`, the fraction of `r`-element subsets intersecting
`A` in strictly fewer than `(p - t) * r` elements is strictly less than `exp (-2 * t^2 * r)`
(including the edge cases `r = 0` or `p ≤ t`, where the strict lower-tail event is empty).
Passing to the complement `B = univ \ A` of density at most `1 - p` reverses the tail,
`Cslib.Hypergeometric.hypergeometric_mgf_le_binomial_sample` and `Cslib.one_sub_add_mul_exp_le`
bound the exponential moment, and the strict `<` threshold on `#(A ∩ S₁)` gives the strict
inequality in the final Markov step.

## Main results

- `Cslib.Hypergeometric.hypergeometric_lower_tail_lt`:
  strict exponential lower-tail bound for sampling without replacement.
-/

public section

namespace Cslib.Hypergeometric

open scoped BigOperators

/-- Strict exponential lower-tail bound for sampling without replacement: for a finite universe `α`
of size `q > 0`, subset `A` of density at least `p ∈ [0, 1]`, sample size `r ≤ q`, and `t > 0`, the
fraction of `r`-subsets `S₁` satisfying `|S₁ ∩ A| < (p - t) * r` is strictly less than
`exp (-2 * t^2 * r)`. -/
theorem hypergeometric_lower_tail_lt {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) {p t : ℝ} {r : ℕ} (hq : 0 < Fintype.card α) (hr : r ≤ Fintype.card α)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t)
    (hA : p * (Fintype.card α : ℝ) ≤ (A.card : ℝ)) :
    (((Finset.powersetCard r (Finset.univ : Finset α)).filter fun S₁ =>
      ((S₁ ∩ A).card : ℝ) < (p - t) * (r : ℝ)).card : ℝ) /
      ((Fintype.card α).choose r : ℝ) <
      Real.exp (-2 * t ^ 2 * (r : ℝ)) := by
  set q := Fintype.card α
  set Ω := Finset.powersetCard r (Finset.univ : Finset α)
  set bad := Ω.filter fun S₁ => ((S₁ ∩ A).card : ℝ) < (p - t) * (r : ℝ)
  have hqr_pos : (0 : ℝ) < (q.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
  by_cases hbad : bad.card = 0
  · rw [hbad, Nat.cast_zero, zero_div]
    exact Real.exp_pos _
  have hbad_ne : bad.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hbad)
  set B : Finset α := Finset.univ \ A
  set M := B.card
  have hM_le : (M : ℝ) / (q : ℝ) ≤ 1 - p := by
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hsum : (M : ℝ) + (A.card : ℝ) = (q : ℝ) := by
      have hnat : M + A.card = q := by
        simp [M, B, q, Finset.card_sdiff_of_subset (Finset.subset_univ A),
          Nat.sub_add_cancel (Finset.card_le_univ A)]
      exact_mod_cast hnat
    rw [div_le_iff₀ hq_pos]
    linarith
  set s : ℝ := 4 * t
  have hs_pos : 0 < s := by positivity
  set u : ℝ := 1 - p
  have hmarkov : (bad.card : ℝ) * Real.exp (s * ((u + t) * (r : ℝ))) <
      ∑ S₁ ∈ Ω, Real.exp (s * ((S₁ ∩ B).card : ℝ)) := by
    have hbad_lt : (bad.card : ℝ) * Real.exp (s * ((u + t) * (r : ℝ))) <
        ∑ S₁ ∈ bad, Real.exp (s * ((S₁ ∩ B).card : ℝ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_lt_sum_of_nonempty hbad_ne fun S₁ hS₁ => ?_
      rw [Finset.mem_filter] at hS₁
      have hcardS₁ : S₁.card = r := (Finset.mem_powersetCard.mp hS₁.1).2
      have hpart : (S₁ ∩ A).card + (S₁ ∩ B).card = r := by
        have hdisj : Disjoint (S₁ ∩ A) (S₁ ∩ B) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Finset.mem_inter, B, Finset.mem_sdiff] at hx1 hx2
          exact hx2.2.2 hx1.2
        have hunion : (S₁ ∩ A) ∪ (S₁ ∩ B) = S₁ := by
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, B, Finset.mem_sdiff, Finset.mem_univ,
            true_and]
          by_cases hxA : x ∈ A <;> simp [hxA]
        rw [← Finset.card_union_of_disjoint hdisj, hunion, hcardS₁]
      have hY_gt : (u + t) * (r : ℝ) < ((S₁ ∩ B).card : ℝ) := by
        have hpartR : ((S₁ ∩ A).card : ℝ) + ((S₁ ∩ B).card : ℝ) = (r : ℝ) := by exact_mod_cast hpart
        have hlt := hS₁.2
        dsimp only [u]
        linarith
      exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hY_gt hs_pos)
    refine hbad_lt.trans_le (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
    intro S₁ _ _
    exact (Real.exp_pos _).le
  have hmgf : (∑ S₁ ∈ Ω, Real.exp (s * ((S₁ ∩ B).card : ℝ))) / (q.choose r : ℝ) ≤
      (1 - u + u * Real.exp s) ^ r := by
    have hdom := hypergeometric_mgf_le_binomial_sample hr hq B hs_pos.le
    rw [Finset.card_powersetCard, Finset.card_univ] at hdom
    have hcomm : ∑ S₁ ∈ Ω, Real.exp (s * ((S₁ ∩ B).card : ℝ)) =
        ∑ S₁ ∈ Ω, Real.exp (s * ((B ∩ S₁).card : ℝ)) :=
      Finset.sum_congr rfl fun S₁ _ => by rw [Finset.inter_comm]
    rw [hcomm, div_le_iff₀' hqr_pos]
    refine hdom.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have hexp_ge : 1 ≤ Real.exp s := Real.one_le_exp hs_pos.le
    have hbase_nonneg : 0 ≤ 1 - (M : ℝ) / q + (M : ℝ) / q * Real.exp s := by
      have : 0 ≤ (M : ℝ) / q := by positivity
      nlinarith
    have hbase_le : 1 - (M : ℝ) / q + (M : ℝ) / q * Real.exp s ≤ 1 - u + u * Real.exp s := by
      nlinarith
    exact pow_le_pow_left₀ hbase_nonneg hbase_le r
  have hbern : (1 - u + u * Real.exp s) ^ r ≤ Real.exp ((u * s + s ^ 2 / 8) * (r : ℝ)) := by
    have h1 := Cslib.one_sub_add_mul_exp_le (p := u) (by dsimp only [u]; linarith)
      (by dsimp only [u]; linarith) s
    have hbase : 0 ≤ 1 - u + u * Real.exp s := by
      have := Real.exp_pos s
      dsimp only [u]
      nlinarith
    calc (1 - u + u * Real.exp s) ^ r
        ≤ (Real.exp (u * s + s ^ 2 / 8)) ^ r := pow_le_pow_left₀ hbase h1 r
      _ = Real.exp ((u * s + s ^ 2 / 8) * (r : ℝ)) := by rw [← Real.exp_natCast_mul, mul_comm]
  have hstep : ((bad.card : ℝ) / (q.choose r : ℝ)) * Real.exp (s * ((u + t) * (r : ℝ))) <
      Real.exp ((u * s + s ^ 2 / 8) * (r : ℝ)) := by
    calc ((bad.card : ℝ) / (q.choose r : ℝ)) * Real.exp (s * ((u + t) * (r : ℝ)))
        = ((bad.card : ℝ) * Real.exp (s * ((u + t) * (r : ℝ)))) / (q.choose r : ℝ) := by ring
      _ < (∑ S₁ ∈ Ω, Real.exp (s * ((S₁ ∩ B).card : ℝ))) / (q.choose r : ℝ) :=
          div_lt_div_of_pos_right hmarkov hqr_pos
      _ ≤ (1 - u + u * Real.exp s) ^ r := hmgf
      _ ≤ Real.exp ((u * s + s ^ 2 / 8) * (r : ℝ)) := hbern
  have hexp_eq : Real.exp ((u * s + s ^ 2 / 8) * (r : ℝ)) /
      Real.exp (s * ((u + t) * (r : ℝ))) = Real.exp (-2 * t ^ 2 * (r : ℝ)) := by
    rw [← Real.exp_sub]; congr 1; dsimp only [s]; ring
  rw [← hexp_eq, lt_div_iff₀ (Real.exp_pos _)]
  exact hstep

end Cslib.Hypergeometric
