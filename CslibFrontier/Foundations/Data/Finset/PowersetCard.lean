/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Order/BigOperators/Group/Finset.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary symmetric polynomial bound over `powersetCard`

Proves the elementary symmetric inequality `(r! : R) * ∑ T ∈ S.powersetCard r, ∏ x ∈ T, v x ≤
(∑ x ∈ S, v x) ^ r` for nonnegative weights `v` in any ordered commutative semiring.

## Main results

* `Cslib.ForMathlib.Finset.factorial_mul_sum_powersetCard_prod_le`:
  `r! * ∑ T ∈ S.powersetCard r, ∏ x ∈ T, v x ≤ (∑ x ∈ S, v x) ^ r` for nonnegative `v`.
-/

public section

namespace Cslib.ForMathlib.Finset

open _root_.Finset
open scoped BigOperators

section OrderedSemiring

variable {X R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]

/-- Elementary symmetric polynomial bound: for nonnegative weights `v` on a finite set `S`,
`r! * ∑ T ∈ S.powersetCard r, ∏ x ∈ T, v x ≤ (∑ x ∈ S, v x) ^ r`. -/
theorem factorial_mul_sum_powersetCard_prod_le (S : Finset X) (v : X → R)
    (hv : ∀ x ∈ S, 0 ≤ v x) (r : ℕ) :
    (r.factorial : R) * ∑ T ∈ S.powersetCard r, ∏ x ∈ T, v x ≤ (∑ x ∈ S, v x) ^ r := by
  classical
  induction S using Finset.induction_on generalizing r with
  | empty =>
    cases r with
    | zero => simp
    | succ r => simp [powersetCard_eq_filter, filter_singleton]
  | insert a s has ih =>
    cases r with
    | zero => simp
    | succ r =>
      have hva : 0 ≤ v a := hv a (mem_insert_self a s)
      have hvs : ∀ x ∈ s, 0 ≤ v x := fun x hx => hv x (mem_insert_of_mem hx)
      have hna : ∀ {T}, T ∈ s.powersetCard r → a ∉ T := fun hT h =>
        has ((mem_powersetCard.1 hT).1 h)
      have hdisj : Disjoint (s.powersetCard (r + 1)) ((s.powersetCard r).image (insert a)) :=
        disjoint_left.2 fun T hT₁ hT₂ => by
          obtain ⟨U, -, rfl⟩ := mem_image.1 hT₂
          exact has ((mem_powersetCard.1 hT₁).1 (mem_insert_self a U))
      have hinj : Set.InjOn (insert a) (s.powersetCard r : Set (Finset X)) :=
        fun T₁ hT₁ T₂ hT₂ heq => by
          rw [← erase_insert (hna hT₁), heq, erase_insert (hna hT₂)]
      rw [powersetCard_succ_insert has, sum_union hdisj, sum_image hinj,
        sum_congr rfl (fun T hT => prod_insert (hna hT)), ← mul_sum, sum_insert has,
        add_comm (v a), mul_add]
      have hrew : ((r + 1).factorial : R) * (v a * ∑ T ∈ s.powersetCard r, ∏ x ∈ T, v x) =
          (r + 1 : ℕ) * v a * ((r.factorial : R) * ∑ T ∈ s.powersetCard r, ∏ x ∈ T, v x) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
        ring
      rw [hrew]
      have hsum : 0 ≤ ∑ x ∈ s, v x := sum_nonneg hvs
      have hbern := pow_add_mul_le_add_pow_of_sq_nonneg (a := ∑ x ∈ s, v x) (b := v a)
        hsum (by positivity) (by positivity) (add_nonneg (mul_nonneg zero_le_two hsum) hva) (r + 1)
      rw [Nat.add_sub_cancel, mul_right_comm] at hbern
      exact (add_le_add (ih hvs (r + 1))
        (mul_le_mul_of_nonneg_left (ih hvs r) (by positivity))).trans hbern

end OrderedSemiring

end Cslib.ForMathlib.Finset
