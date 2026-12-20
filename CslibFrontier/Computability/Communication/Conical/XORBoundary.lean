/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Parity.Boundary
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Boundaries of XOR constraints

The boundary of a set of constraints records the variables that survive when the
equations are added modulo two. Double counting incidences converts expansion of
the union of the scopes into a lower bound on the size of the boundary.

## Main results

* `two_mul_card_biUnion_le` bounds the union by the incidence count and the boundary size.
* `lt_five_mul_card_boundary` bounds the boundary of an expanding set of triples.
-/

public section

open Finset

namespace Cslib.Communication.Conical

variable {N M : ℕ} (T : Fin M → Finset (Fin N)) (S : Finset (Fin M))

/-- A covered variable outside the parity boundary occurs at least twice. On the
boundary it occurs at least once, and the boundary term supplies the second count. -/
theorem two_mul_card_biUnion_le :
    2 * (S.biUnion T).card ≤ (∑ i ∈ S, (T i).card) + (parityBoundary T S).card := by
  have h (v : Fin N) :
      2 * (if v ∈ S.biUnion T then 1 else 0) ≤
        (S.filter fun i => v ∈ T i).card + (if v ∈ parityBoundary T S then 1 else 0) := by
    by_cases hv : v ∈ S.biUnion T
    · obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
      have hpos : 0 < (S.filter fun i => v ∈ T i).card :=
        card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hvi⟩⟩
      simp only [ite_eq_left hv, mem_parityBoundary]
      split <;> omega
    · simp [hv]
  have htot : (∑ v, (S.filter fun i => v ∈ T i).card) = ∑ i ∈ S, (T i).card := by
    simp only [card_filter]
    rw [sum_comm]
    simp only [← card_filter, filter_mem_eq_inter, univ_inter]
  have hsum := sum_le_sum (s := univ) fun v _ => h v
  simpa only [← mul_sum, sum_add_distrib, htot, ← card_filter, filter_mem_eq_inter,
    univ_inter] using hsum

/-- An expanding collection of triples has boundary larger than a fifth of its size. -/
theorem lt_five_mul_card_boundary (hT : ∀ i, (T i).card = 3)
    (h : 8 * S.card / 5 < (S.biUnion T).card) :
    S.card < 5 * (parityBoundary T S).card := by
  have hinc := two_mul_card_biUnion_le T S
  simp only [hT, sum_const, nsmul_eq_mul, Nat.cast_id] at hinc
  omega

end Cslib.Communication.Conical
