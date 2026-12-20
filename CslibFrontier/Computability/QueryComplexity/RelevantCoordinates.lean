/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import Cslib.Computability.QueryComplexity.Measures
public import CslibFrontier.Foundations.Data.BitString.LocalBoundary -- shake: keep
public import Mathlib.Data.Nat.Log
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.BigOperators

/-!
# Maximum sensitivity bounds the number of relevant coordinates

The set of inputs sensitive to a relevant coordinate has local boundary at most twice the
maximum sensitivity. The cube-cardinality bound and double-counting sensitive incidences give
at most `s(f) * 4 ^ s(f)` relevant coordinates. Consequently, dependence on all `n` coordinates
implies `Nat.clog 2 n ≤ 3 * sensitivity f`, an explicit uniform logarithmic lower bound.
The measures are CSLib's native maximum sensitivity, not average sensitivity or Fourier degree.

## Main results

* `Cslib.BitString.card_relevant_le_sensitivity_mul_four_pow`: relevant-coordinate cardinality.
* `Cslib.BitString.clog_le_three_mul_sensitivity_of_depends_on_all`: the logarithmic corollary.

## References

* [AroraBarak07], Chapter 11 Exercise 1, printed page 218 / PDF page 234.
-/

public section

namespace Cslib.BitString
open Finset

private theorem sensitiveInputs_boundary {n : ℕ} (f : BooleanFunction n) (i : Fin n)
    (x : BitString n) (hx : IsSensitiveCoord f x i) :
    #{j : Fin n | ¬IsSensitiveCoord f (Function.update x j (!x j)) i} ≤ 2 * sensitivity f := by
  have hsub : ({j : Fin n | ¬IsSensitiveCoord f (Function.update x j (!x j)) i} :
      Finset (Fin n)) ⊆
      sensitiveCoords f x ∪ sensitiveCoords f (Function.update x i (!x i)) := fun j hj => by
    by_contra hn
    simp only [mem_union, mem_sensitiveCoords, IsSensitiveCoord, not_or, not_ne_iff] at hn
    have h2 := not_ne_iff.mp (mem_filter.mp hj).2
    rcases eq_or_ne i j with rfl | hij
    · exact hx hn.1
    · simp only [Function.update_of_ne hij, Function.update_of_ne hij.symm,
        Function.update_comm hij.symm] at h2 hn
      exact hx (hn.2.symm.trans (h2.trans hn.1))
  exact ((card_le_card hsub).trans (card_union_le _ _)).trans <|
    (Nat.add_le_add (sensitivityAt_le_sensitivity f x)
      (sensitivityAt_le_sensitivity f (Function.update x i (!x i)))).trans_eq (Nat.two_mul _).symm

/-- A Boolean function has at most `s(f) * 4 ^ s(f)` relevant coordinates. -/
theorem card_relevant_le_sensitivity_mul_four_pow {n : ℕ} (f : BooleanFunction n) :
    #{i : Fin n | ∃ x, IsSensitiveCoord f x i} ≤ sensitivity f * 4 ^ sensitivity f := by
  classical
  let A (i : Fin n) : Finset (BitString n) := univ.filter (IsSensitiveCoord f · i)
  let R : Finset (Fin n) := univ.filter fun i => ∃ x, IsSensitiveCoord f x i
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (by decide) : 0 < 2 ^ n)
  calc R.card * 2 ^ n = ∑ _i ∈ R, 2 ^ n := by simp
    _ ≤ ∑ i ∈ R, 2 ^ (2 * sensitivity f) * (A i).card := sum_le_sum fun i hi =>
        let ⟨x, hx⟩ := (mem_filter.mp hi).2
        two_pow_le_two_pow_mul_card_of_boundary_bound (A i) (2 * sensitivity f)
          ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩⟩ fun x hx => by
            simpa only [A, mem_filter, mem_univ, true_and] using
              sensitiveInputs_boundary f i x (mem_filter.mp hx).2
    _ = 2 ^ (2 * sensitivity f) * ∑ i ∈ R, (A i).card := (mul_sum ..).symm
    _ ≤ 2 ^ (2 * sensitivity f) * ∑ _x : BitString n, sensitivity f :=
        Nat.mul_le_mul_left _ <| (sum_le_sum_of_subset (subset_univ _)).trans <|
          (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
            (fun i x => IsSensitiveCoord f x i)).trans_le <|
            sum_le_sum fun x _ => sensitivityAt_le_sensitivity f x
    _ = sensitivity f * 4 ^ sensitivity f * 2 ^ n := by
        simp [BitString, show 4 = 2 ^ 2 from rfl, pow_mul, Nat.mul_comm, Nat.mul_assoc]

/-- Depending on every coordinate forces logarithmic maximum sensitivity: the ceiling of
`log₂ n` is at most three times the sensitivity, including the empty-coordinate case. -/
theorem clog_le_three_mul_sensitivity_of_depends_on_all {n : ℕ} (f : BooleanFunction n)
    (hdep : ∀ i : Fin n, ∃ x, IsSensitiveCoord f x i) :
    Nat.clog 2 n ≤ 3 * sensitivity f :=
  Nat.clog_le_of_le_pow <|
    ((by simpa [hdep] using card_relevant_le_sensitivity_mul_four_pow f :
      n ≤ sensitivity f * 4 ^ sensitivity f).trans
      (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)).trans_eq <| by
    rw [show 4 = 2 ^ 2 from rfl, ← pow_mul, ← pow_add,
      show sensitivity f + 2 * sensitivity f = 3 * sensitivity f by omega]

end Cslib.BitString
