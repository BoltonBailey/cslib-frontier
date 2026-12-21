/-
Copyright (c) 2026 Edward Lockhart, Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Karn Seth, Davide Paglieri, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Interval.Set.Defs

import CslibFrontier.Foundations.Data.Fin.CardFilter
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Real-root sign-change and nodal-product sign lemmas

Shared sign lemmas for real polynomials and ordered finite products of differences:

* `Cslib.ForMathlib.Polynomial.exists_root_Ioo_of_mul_neg`: a real polynomial with strictly
  opposite signs at `a < b` has a root in `(a, b)`.
* `Cslib.ForMathlib.Polynomial.neg_one_pow_mul_prod_sub`: flips the sign of the trailing `r - m`
  factors in `(-1) ^ (r - m) * ∏ i : Fin r, (t - x i)`.
* `Cslib.ForMathlib.Polynomial.prod_erase_sub_sign_pos`: sign of the nodal-derivative factor
  `∏ j ∈ univ.erase i, (a i - a j)` for a strictly increasing sequence `a`.
-/

public section

open Finset
open scoped Polynomial

namespace Cslib.ForMathlib.Polynomial

/-- A real polynomial with strictly opposite signs at `a < b` has a root in `(a, b)`. -/
theorem exists_root_Ioo_of_mul_neg {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hprod : p.eval a * p.eval b < 0) : ∃ x ∈ Set.Ioo a b, p.eval x = 0 := by
  have hcont : ContinuousOn (fun x => p.eval x) (Set.Icc a b) := p.continuous.continuousOn
  have hne_a : p.eval a ≠ 0 := left_ne_zero_of_mul hprod.ne
  have hne_b : p.eval b ≠ 0 := right_ne_zero_of_mul hprod.ne
  have hmem : ∃ x ∈ Set.Icc a b, p.eval x = 0 := by
    rcases lt_or_gt_of_ne hne_a with hneg | hpos
    · exact intermediate_value_Icc hab.le hcont ⟨hneg.le, by nlinarith⟩
    · exact intermediate_value_Icc' hab.le hcont ⟨by nlinarith, hpos.le⟩
  obtain ⟨x, hxIcc, hxeq⟩ := hmem
  exact ⟨x, ⟨lt_of_le_of_ne hxIcc.1 fun h => hne_a (h ▸ hxeq),
    lt_of_le_of_ne hxIcc.2 fun h => hne_b (h.symm ▸ hxeq)⟩, hxeq⟩

/-- Rewrites `(-1)^(r - m) * ∏ i, (t - x i)` by flipping the sign of the last `r - m` factors. -/
theorem neg_one_pow_mul_prod_sub {R : Type*} [CommRing R] {r : ℕ} (x : Fin r → R) (t : R)
    (m : ℕ) :
    (-1 : R) ^ (r - m) * ∏ i : Fin r, (t - x i) =
      (∏ i ∈ univ.filter (fun i : Fin r => i.val < m), (t - x i)) *
        (∏ i ∈ univ.filter (fun i : Fin r => m ≤ i.val), (x i - t)) := by
  let s1 : Finset (Fin r) := univ.filter fun i => i.val < m
  let s2 : Finset (Fin r) := univ.filter fun i => m ≤ i.val
  have hdisj : Disjoint s1 s2 := disjoint_left.mpr fun i h1 h2 => by
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  have hunion : s1 ∪ s2 = univ := by
    ext i
    simp only [s1, s2, mem_union, mem_filter, mem_univ, true_and, iff_true]
    omega
  have hcard2 : #s2 = r - m := Cslib.ForMathlib.Fin.card_filter_le_val m
  have h2 : (-1 : R) ^ (r - m) * ∏ i ∈ s2, (t - x i) = ∏ i ∈ s2, (x i - t) := by
    rw [← hcard2, ← Finset.prod_neg]
    exact Finset.prod_congr rfl fun _ _ => by ring
  calc (-1 : R) ^ (r - m) * ∏ i : Fin r, (t - x i)
      = (-1 : R) ^ (r - m) * ∏ i ∈ s1 ∪ s2, (t - x i) := by rw [hunion]
    _ = (∏ i ∈ s1, (t - x i)) * ((-1 : R) ^ (r - m) * ∏ i ∈ s2, (t - x i)) := by
        rw [Finset.prod_union hdisj]
        ring
    _ = (∏ i ∈ s1, (t - x i)) * (∏ i ∈ s2, (x i - t)) := by rw [h2]

/-- Sign of `∏ j ∈ univ.erase i, (a i - a j)` for a strictly increasing sequence `a`. -/
theorem prod_erase_sub_sign_pos {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {r : ℕ} {a : Fin (r + 1) → R} (ha : StrictMono a) (i : Fin (r + 1)) :
    0 < (-1 : R) ^ (r - i.val) *
      ∏ j ∈ (univ : Finset (Fin (r + 1))).erase i, (a i - a j) := by
  have herase : (univ : Finset (Fin (r + 1))).erase i = univ.image i.succAbove := by
    ext j
    simp only [mem_erase, mem_univ, and_true, mem_image, true_and]
    exact ⟨fun h => Fin.exists_succAbove_eq h, fun ⟨k, hk⟩ => hk ▸ i.succAbove_ne k⟩
  rw [herase, Finset.prod_image fun _ _ _ _ h => i.succAbove_right_injective h]
  have hcomp : (∏ j : Fin r, (a i - a (i.succAbove j))) =
      ∏ j : Fin r, (a i - (a ∘ i.succAbove) j) := rfl
  rw [hcomp, neg_one_pow_mul_prod_sub (a ∘ i.succAbove) (a i) i.val]
  refine mul_pos (Finset.prod_pos fun j hj => ?_) (Finset.prod_pos fun j hj => ?_)
  · have hji : j.castSucc < i := Fin.lt_def.mpr (mem_filter.mp hj).2
    rw [Function.comp_apply, Fin.succAbove_of_castSucc_lt i j hji]
    exact sub_pos.mpr (ha hji)
  · have hij : i ≤ j.castSucc := Fin.le_def.mpr (mem_filter.mp hj).2
    rw [Function.comp_apply, Fin.succAbove_of_le_castSucc i j hij]
    exact sub_pos.mpr (ha (hij.trans_lt Fin.castSucc_lt_succ))

end Cslib.ForMathlib.Polynomial
