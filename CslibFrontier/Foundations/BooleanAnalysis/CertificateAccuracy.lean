/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Foundations.Data.BitString.Flip
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Uniform prediction accuracy from certificates

For a predictor of every bit in a word, suppose that fixing at most `q` coordinates of
each input fixes its entire prediction vector. The coordinates can depend on the input.
The original bound `two_mul_correctCount_le` limits the prediction advantage for a uniform
word and a uniform coordinate, without needing a common set of queried coordinates.

## Main definitions

* `Cslib.BitString.correctCount`: number of `(word, coordinate)` pairs predicted accurately.

## Main results

* `Cslib.BitString.correctCount_id`: exact prediction achieves the full count.
* `Cslib.BitString.two_mul_correctCount_le`: bounds prediction accuracy from per-word
  certificates of size at most `q`.
-/

public section

namespace Cslib.BitString

open Finset

variable {ι : Type*} [Fintype ι]

open scoped Classical in
/-- Number of pairs of a word and a coordinate for which `r` predicts the correct bit. -/
@[expose] noncomputable def correctCount (r : (ι → Bool) → ι → Bool) : ℕ :=
  ∑ x : ι → Bool, ∑ i : ι, if r x i = x i then 1 else 0

/-- Predicting every bit exactly attains the full number of pairs. -/
theorem correctCount_id (ι : Type*) [Fintype ι] :
    correctCount (id : (ι → Bool) → ι → Bool) = 2 ^ Fintype.card ι * Fintype.card ι := by
  classical
  simp [correctCount]

/-- If at most `q` bits certify the full prediction vector at every word, the success
probability for a uniform word and a uniform coordinate is at most `1/2 + q/(2|ι|)` for
nonempty `ι`. The counting form also holds when `ι` is empty. -/
theorem two_mul_correctCount_le {r : (ι → Bool) → ι → Bool} {q : ℕ}
    (h : ∀ x, ∃ S : Finset ι, S.card ≤ q ∧
      ∀ y, (∀ i ∈ S, y i = x i) → ∀ a, r y a = r x a) :
    2 * correctCount r ≤ 2 ^ Fintype.card ι * (Fintype.card ι + q) := by
  classical
  let hit (x : ι → Bool) (i : ι) : ℕ := if r x i = x i then 1 else 0
  have hflip : (∑ x, ∑ i, hit (Function.update x i (!x i)) i) = correctCount r := by
    unfold correctCount
    conv_rhs => rw [sum_comm]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_update_not i (fun x => hit x i)
  have hpair (x : ι → Bool) :
      ∑ i, (hit x i + hit (Function.update x i (!x i)) i) ≤ Fintype.card ι + q := by
    obtain ⟨S, hS, hx⟩ := h x
    calc
      _ ≤ ∑ i, (1 + if i ∈ S then 1 else 0) := by
        refine sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ S
        · simp only [hit, ite_eq_left hi]
          split_ifs <;> decide
        have he := hx (Function.update x i (!x i)) (fun j hj =>
          Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _) i
        simp only [hit, ite_eq_right hi, he, Function.update_self]
        cases r x i <;> cases x i <;> decide
      _ ≤ _ := by simpa [sum_add_distrib, ← card_filter] using hS
  have ht := sum_le_sum (s := univ) (fun x _ => hpair x)
  simp only [sum_add_distrib, hflip] at ht
  simpa [Nat.two_mul, Nat.mul_add, correctCount, hit] using ht

end Cslib.BitString
