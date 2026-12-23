/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
import CslibFrontier.Foundations.BooleanAnalysis.Monotone
import CslibFrontier.Foundations.BooleanAnalysis.Variance
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith

/-!
# The maximum influence of an unbiased Boolean function

Let `f : {-1, 1}ⁿ → {-1, 1}` be unbiased, `E[f] = 0`, and write `MaxInf[f] = maxᵢ Inf_i[f]`
[O'Donnell, Exercise 2.29][ODonnell2014]. This file proves:

* (a) `MaxInf[f] ≥ 1/n`, from the Poincaré inequality `1 = Var[f] ≤ I[f] ≤ n MaxInf[f]`
  (`BitString.exists_one_div_card_le_influence_of_expect_eq_zero`);
* (b) `I[f] ≥ 2 - n MaxInf[f]²`
  (`BitString.two_sub_card_mul_sq_le_totalInfluence_of_expect_eq_zero`), along the hint
  `I[f] ≥ W¹[f] + 2 (1 - W¹[f])`, which holds for every real function in the form
  `I[f] ≥ 2 Var[f] - W¹[f]`
  (`BitString.two_mul_expect_sub_expect_sq_sub_levelWeight_one_le_totalInfluence`), together
  with `|f̂(i)| ≤ Inf_i[f]` from Exercise 2.5;
* the deduction `MaxInf[f] ≥ 2/n - 4/n²`
  (`BitString.exists_two_div_card_sub_four_div_card_sq_le_influence_of_expect_eq_zero`).

The maximum is expressed, as elsewhere in the library, by the existence of a coordinate whose
influence is at least the bound, or by a hypothesis bounding every influence. None of the
statements assumes a coordinate: an unbiased Boolean function has at least one.

## Main results

* `Cslib.BitString.totalInfluence_le_card_mul_of_forall_influence_le`: `I[f] ≤ n M` when every
  influence is at most `M`.
* `Cslib.BitString.two_mul_expect_sub_expect_sq_sub_levelWeight_one_le_totalInfluence`:
  `2 Var[f] - W¹[f] ≤ I[f]` for every real function.
* `Cslib.BitString.exists_one_div_card_le_influence_of_expect_eq_zero`: Exercise 2.29(a).
* `Cslib.BitString.two_sub_card_mul_sq_le_totalInfluence_of_expect_eq_zero`: Exercise 2.29(b).
* `Cslib.BitString.exists_two_div_card_sub_four_div_card_sq_le_influence_of_expect_eq_zero`:
  the deduction in Exercise 2.29(b).

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Twice the variance minus the degree-one weight is at most the total influence,
`2 Var[f] - W¹[f] ≤ I[f]`: the weight at level one counts once in `I[f]` and the weight above it
at least twice. For an unbiased Boolean function this is the hint `I[f] ≥ W¹[f] + 2 (1 - W¹[f])`
of [O'Donnell, Exercise 2.29(b)][ODonnell2014]. -/
theorem two_mul_expect_sub_expect_sq_sub_levelWeight_one_le_totalInfluence
    (f : (ι → Bool) → ℝ) :
    2 * 𝔼 x, (f x - 𝔼 y, f y) ^ 2 - levelWeight 1 f ≤ totalInfluence f := by
  rw [expect_sub_expect_sq_eq_sum_fourierCoeff_sq, totalInfluence_eq_sum_card_mul_fourierCoeff_sq,
    levelWeight, sum_filter, sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun S _ => ?_
  have hc := sq_nonneg (fourierCoeff f S)
  obtain h0 | h1 | h2 : #S = 0 ∨ #S = 1 ∨ 2 ≤ #S := by omega
  · simp [card_eq_zero.1 h0]
  · have hS : S ≠ ∅ := by rintro rfl; simp at h1
    simp only [hS, h1, ne_eq, not_false_eq_true, ite_true, Nat.cast_one]
    linarith
  · have hS : S ≠ ∅ := by rintro rfl; simp at h2
    have h1 : #S ≠ 1 := by omega
    simp only [hS, h1, ne_eq, not_false_eq_true, ite_true, ite_false, sub_zero]
    cast_nlinarith [h2]

/-- An unbiased Boolean function, read as signs, has total influence at least one: its variance
is one, so this is the Poincaré inequality. -/
private theorem one_le_totalInfluence_of_expect_eq_zero (f : (ι → Bool) → Bool)
    (hf : 𝔼 x, signVal (f x) = 0) : 1 ≤ totalInfluence (fun x => signVal (f x)) := by
  have h := expect_sub_expect_sq_le_totalInfluence (fun x => signVal (f x))
  rwa [expect_sub_expect_sq_signVal, hf, zero_pow two_ne_zero, sub_zero] at h

/-- An unbiased Boolean function has a coordinate: with none, its total influence would be `0`. -/
private theorem nonempty_of_expect_signVal_eq_zero (f : (ι → Bool) → Bool)
    (hf : 𝔼 x, signVal (f x) = 0) : Nonempty ι := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hI := one_le_totalInfluence_of_expect_eq_zero f hf
    norm_num [totalInfluence] at hI
  · exact hι

/-- If every influence is at most `M`, the total influence is at most `n M`. -/
theorem totalInfluence_le_card_mul_of_forall_influence_le {f : (ι → Bool) → ℝ} {M : ℝ}
    (h : ∀ i, influence i f ≤ M) : totalInfluence f ≤ Fintype.card ι * M :=
  (sum_le_sum fun i _ => h i).trans_eq (by rw [sum_const, card_univ, nsmul_eq_mul])

/-- **Exercise 2.29(a)**: an unbiased Boolean function, read as signs, has a coordinate of
influence at least `1 / n`, that is `MaxInf[f] ≥ 1 / n` [O'Donnell, Exercise 2.29(a)][ODonnell2014].
By the Poincaré inequality `1 = Var[f] ≤ I[f] ≤ n MaxInf[f]`. -/
theorem exists_one_div_card_le_influence_of_expect_eq_zero (f : (ι → Bool) → Bool)
    (hf : 𝔼 x, signVal (f x) = 0) :
    ∃ i, 1 / (Fintype.card ι : ℝ) ≤ influence i (fun x => signVal (f x)) := by
  have := nonempty_of_expect_signVal_eq_zero f hf
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => influence i (fun x => signVal (f x)))
  refine ⟨i, ?_⟩
  have hI := one_le_totalInfluence_of_expect_eq_zero f hf
  have hup := totalInfluence_le_card_mul_of_forall_influence_le hi
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [div_le_iff₀ hn]
  linarith

/-- **Exercise 2.29(b)**: if every influence of an unbiased Boolean function, read as signs, is
at most `M`, then `I[f] ≥ 2 - n M²`; with `M = MaxInf[f]` this is `I[f] ≥ 2 - n MaxInf[f]²`
[O'Donnell, Exercise 2.29(b)][ODonnell2014]. The proof follows the hint: `I[f] ≥ 2 - W¹[f]`, and
`W¹[f] = ∑ᵢ f̂(i)² ≤ ∑ᵢ Inf_i[f]² ≤ n M²` by Exercise 2.5. -/
theorem two_sub_card_mul_sq_le_totalInfluence_of_expect_eq_zero (f : (ι → Bool) → Bool)
    (hf : 𝔼 x, signVal (f x) = 0) {M : ℝ}
    (hM : ∀ i, influence i (fun x => signVal (f x)) ≤ M) :
    2 - Fintype.card ι * M ^ 2 ≤ totalInfluence (fun x => signVal (f x)) := by
  have h := two_mul_expect_sub_expect_sq_sub_levelWeight_one_le_totalInfluence
    (fun x => signVal (f x))
  rw [expect_sub_expect_sq_signVal, hf] at h
  have hW : levelWeight 1 (fun x => signVal (f x)) ≤ Fintype.card ι * M ^ 2 := by
    rw [levelWeight_one]
    calc ∑ i, fourierCoeff (fun x => signVal (f x)) {i} ^ 2
        _ ≤ ∑ _i : ι, M ^ 2 := sum_le_sum fun i _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_fourierCoeff_singleton_le_influence f i).trans (hM i)) 2
        _ = Fintype.card ι * M ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
  linarith

/-- The deduction in **Exercise 2.29(b)**: an unbiased Boolean function, read as signs, has a
coordinate of influence at least `2 / n - 4 / n²`, that is `MaxInf[f] ≥ 2 / n - 4 / n²`
[O'Donnell, Exercise 2.29(b)][ODonnell2014]. With `M = MaxInf[f]`, part (b) and
`I[f] ≤ n M` give `n M + n M² ≥ 2`, which forces `n² M ≥ 2 n - 4`. -/
theorem exists_two_div_card_sub_four_div_card_sq_le_influence_of_expect_eq_zero
    (f : (ι → Bool) → Bool) (hf : 𝔼 x, signVal (f x) = 0) :
    ∃ i, 2 / (Fintype.card ι : ℝ) - 4 / (Fintype.card ι : ℝ) ^ 2 ≤
      influence i (fun x => signVal (f x)) := by
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  have := nonempty_of_expect_signVal_eq_zero f hf
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => influence i F)
  refine ⟨i, ?_⟩
  set M := influence i F
  set n : ℝ := (Fintype.card ι : ℝ)
  have hn : 1 ≤ n := Nat.one_le_cast.2 Fintype.card_pos
  have hM0 : 0 ≤ M := influence_nonneg i F
  have hlow := two_sub_card_mul_sq_le_totalInfluence_of_expect_eq_zero f hf hi
  have hup : totalInfluence F ≤ n * M := totalInfluence_le_card_mul_of_forall_influence_le hi
  -- `2 ≤ n M + n M²`; with `u = n² M`, multiplying by `n³` gives `2 n³ ≤ n² u + u²`.
  have h2 : 2 * n ^ 3 ≤ n ^ 2 * (n ^ 2 * M) + (n ^ 2 * M) ^ 2 := by
    have hn3 : 0 ≤ n ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ n * M + n * M ^ 2 by linarith) hn3]
  have hkey : 2 * n - 4 ≤ n ^ 2 * M := by
    by_contra hlt
    push Not at hlt
    have hu : 0 ≤ n ^ 2 * M := by positivity
    have hn2 : 0 < n ^ 2 := by positivity
    nlinarith [mul_lt_mul_of_pos_left hlt hn2, mul_self_lt_mul_self hu hlt]
  have hn0 : 0 < n := by linarith
  rw [div_sub_div _ _ hn0.ne' (by positivity), div_le_iff₀ (by positivity)]
  nlinarith

end Cslib.BitString
