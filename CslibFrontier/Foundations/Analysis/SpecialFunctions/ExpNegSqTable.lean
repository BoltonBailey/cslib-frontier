/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.RationalExpLog
import Mathlib.Data.List.GetD

/-!
# Kernel-checked tables of `exp (-y j²)`

Bounds on a Gaussian density at the points of a grid of step `h` and mean on the grid are values
`exp (-y j²)` with `y = h² / (2 v)` and integer `j`. All of them are powers `x ^ (j²)` of the
single number `x = exp (-y)`. This file certifies a whole table of them in fixed point, as natural
numbers `E j ≈ 2 ^ p exp (-y j²)`, from one enclosure of `x`.

* `Cslib.ForMathlib.Real.expNegSqLowerOk p N r y E` checks that `r` bounds `2 ^ p exp (-y)` from
  below (through `Real.expTaylorUpper N 1 y`), that `E 0 ≤ 2 ^ p`, and that consecutive entries
  satisfy `E (j + 1) · 2 ^ {p (2 j + 1)} ≤ E j · r ^ {2 j + 1}`
  (`Cslib.ForMathlib.Real.sqPowLowerOk`). Then every entry is a lower bound:
  `E j ≤ 2 ^ p exp (-y j²)` (`Cslib.ForMathlib.Real.getD_le_of_expNegSqLowerOk`).
* `Cslib.ForMathlib.Real.expNegSqUpperOk p N r y E` is the same with the inequalities reversed
  (through `Real.expLower N y`), and gives `2 ^ p exp (-y j²) ≤ E j` for every index `j` of the
  table (`Cslib.ForMathlib.Real.le_getD_of_expNegSqUpperOk`).

The step uses `(j + 1)² = j² + (2 j + 1)`, so each check is one product of natural numbers, which
the kernel evaluates with GMP. The entries themselves are certificate data: an untrusted program
rounds them down (or up), and the kernel only checks the inequalities.

The client is the certified Fisher information of a dither on a Gaussian floor (issue #10769),
whose cell bounds read a lower and an upper table at the distances between grid points and dither
levels.

## Main definitions

* `Cslib.ForMathlib.Real.sqPowLowerOk`, `Cslib.ForMathlib.Real.sqPowUpperOk`: the step checks.
* `Cslib.ForMathlib.Real.expNegSqLowerOk`, `Cslib.ForMathlib.Real.expNegSqUpperOk`: the table
  checks.

## Main results

* `Cslib.ForMathlib.Real.getD_le_of_expNegSqLowerOk`,
  `Cslib.ForMathlib.Real.le_getD_of_expNegSqUpperOk`.
-/

public section

open Real

namespace Cslib.ForMathlib.Real

/-- The step check of a lower table starting at index `j`: each entry `b` after `a` satisfies
`b · 2 ^ {p (2 j + 1)} ≤ a · r ^ {2 j + 1}`, where `j` is the index of `a`. -/
@[expose] def sqPowLowerOk (p r : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | _, [_] => true
  | j, a :: b :: t =>
    decide (b * 2 ^ (p * (2 * j + 1)) ≤ a * r ^ (2 * j + 1)) && sqPowLowerOk p r (j + 1) (b :: t)

/-- The step check of an upper table starting at index `j`: each entry `b` after `a` satisfies
`a · r ^ {2 j + 1} ≤ b · 2 ^ {p (2 j + 1)}`, where `j` is the index of `a`. -/
@[expose] def sqPowUpperOk (p r : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | _, [_] => true
  | j, a :: b :: t =>
    decide (a * r ^ (2 * j + 1) ≤ b * 2 ^ (p * (2 * j + 1))) && sqPowUpperOk p r (j + 1) (b :: t)

/-- The algebra of one step: `(2 ^ p x ^ (j²)) (2 ^ p x) ^ (2 j + 1) = 2 ^ {p (2 j + 1)} ·
2 ^ p x ^ ((j + 1)²)`. -/
private theorem step_eq (p j : ℕ) (x : ℝ) :
    (2 ^ p * x ^ (j ^ 2)) * (2 ^ p * x) ^ (2 * j + 1) =
      2 ^ (p * (2 * j + 1)) * (2 ^ p * x ^ ((j + 1) ^ 2)) := by
  rw [mul_pow, pow_mul, show (j + 1) ^ 2 = j ^ 2 + (2 * j + 1) by ring, pow_add]
  ring

/-- **Soundness of the lower step check**, from any starting index `j`. -/
private theorem getD_le_of_sqPowLowerOk {p r : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hr : (r : ℝ) ≤ 2 ^ p * x) :
    ∀ (E : List ℕ) (j : ℕ), sqPowLowerOk p r j E = true →
      (E.headD 0 : ℝ) ≤ 2 ^ p * x ^ (j ^ 2) →
      ∀ i, (E.getD i 0 : ℝ) ≤ 2 ^ p * x ^ ((j + i) ^ 2)
  | [], _, _, _, i => by rw [List.getD_nil, Nat.cast_zero]; positivity
  | [a], j, _, ha, i => by
    cases i with
    | zero => simpa using ha
    | succ i => rw [List.getD_cons_succ, List.getD_nil, Nat.cast_zero]; positivity
  | a :: b :: t, j, h, ha, i => by
    simp only [sqPowLowerOk, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using ha
    | succ i =>
      have hb : (b : ℝ) ≤ 2 ^ p * x ^ ((j + 1) ^ 2) := by
        have hc : (b : ℝ) * 2 ^ (p * (2 * j + 1)) ≤ a * r ^ (2 * j + 1) := by exact_mod_cast h.1
        have hm : (a : ℝ) * r ^ (2 * j + 1) ≤ (2 ^ p * x ^ (j ^ 2)) * (2 ^ p * x) ^ (2 * j + 1) :=
          mul_le_mul (by simpa using ha) (pow_le_pow_left₀ (Nat.cast_nonneg _) hr _)
            (by positivity) (by positivity)
        rw [step_eq] at hm
        rw [mul_comm (b : ℝ)] at hc
        exact le_of_mul_le_mul_left (hc.trans hm) (by positivity)
      have := getD_le_of_sqPowLowerOk hx hr (b :: t) (j + 1) h.2 (by simpa using hb) i
      simpa [show j + 1 + i = j + (i + 1) by ring] using this

/-- **Soundness of the upper step check**, from any starting index `j`. -/
private theorem le_getD_of_sqPowUpperOk {p r : ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hr : 2 ^ p * x ≤ (r : ℝ)) :
    ∀ (E : List ℕ) (j : ℕ), sqPowUpperOk p r j E = true →
      2 ^ p * x ^ (j ^ 2) ≤ (E.headD 0 : ℝ) →
      ∀ i < E.length, 2 ^ p * x ^ ((j + i) ^ 2) ≤ (E.getD i 0 : ℝ)
  | [], _, _, _, _, hi => absurd hi (by simp)
  | [a], j, _, ha, i, hi => by
    obtain rfl : i = 0 := by simpa using hi
    simpa using ha
  | a :: b :: t, j, h, ha, i, hi => by
    simp only [sqPowUpperOk, Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => simpa using ha
    | succ i =>
      have hb : 2 ^ p * x ^ ((j + 1) ^ 2) ≤ (b : ℝ) := by
        have hc : (a : ℝ) * r ^ (2 * j + 1) ≤ b * 2 ^ (p * (2 * j + 1)) := by exact_mod_cast h.1
        have hm : (2 ^ p * x ^ (j ^ 2)) * (2 ^ p * x) ^ (2 * j + 1) ≤ (a : ℝ) * r ^ (2 * j + 1) :=
          mul_le_mul (by simpa using ha) (pow_le_pow_left₀ (by positivity) hr _)
            (by positivity) (Nat.cast_nonneg _)
        rw [step_eq] at hm
        rw [mul_comm (b : ℝ)] at hc
        exact le_of_mul_le_mul_left (hm.trans hc) (by positivity)
      have := le_getD_of_sqPowUpperOk hx hr (b :: t) (j + 1) h.2 (by simpa using hb) i
        (by simpa using hi)
      simpa [show j + 1 + i = j + (i + 1) by ring] using this

/-- `x ^ (j²) = exp (-y j²)` for `x = exp (-y)`. -/
private theorem exp_neg_pow_sq (y : ℝ) (j : ℕ) : exp (-y) ^ (j ^ 2) = exp (-(y * j ^ 2)) := by
  rw [← exp_natCast_mul]
  push_cast
  ring_nf

/-- The check of a lower table for `exp (-y j²)` at scale `2 ^ p`: `r` bounds `2 ^ p exp (-y)` from
below through `exp y ≤ expTaylorUpper N 1 y` (needs `0 < N` and `0 ≤ y ≤ 1`), the first entry is at
most `2 ^ p`, and the steps pass `Cslib.ForMathlib.Real.sqPowLowerOk`. -/
@[expose] def expNegSqLowerOk (p N r : ℕ) (y : ℚ) (E : List ℕ) : Bool :=
  decide (0 < N) && decide (0 ≤ y) && decide (y ≤ 1) &&
    decide ((r : ℚ) * expTaylorUpper N 1 y ≤ 2 ^ p) && decide (E.headD 0 ≤ 2 ^ p) &&
    sqPowLowerOk p r 0 E

/-- **A checked lower table:** every entry `E j` (and `0` past the end) is at most
`2 ^ p exp (-y j²)`. -/
theorem getD_le_of_expNegSqLowerOk {p N r : ℕ} {y : ℚ} {E : List ℕ}
    (h : expNegSqLowerOk p N r y E = true) (j : ℕ) :
    (E.getD j 0 : ℝ) ≤ 2 ^ p * exp (-(y * j ^ 2)) := by
  simp only [expNegSqLowerOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hN, hy0⟩, hy1⟩, hr⟩, h0⟩, hs⟩ := h
  have he := exp_le_expTaylorUpper hN 1 hy0 hy1
  rw [Nat.cast_one, one_mul] at he
  have hr' : (r : ℝ) ≤ 2 ^ p * exp (-y) := by
    have hr'' : (r : ℝ) * expTaylorUpper N 1 y ≤ 2 ^ p := by exact_mod_cast hr
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg r)).trans hr''
  have := getD_le_of_sqPowLowerOk (exp_pos _).le hr' E 0 hs
    (by simpa using (by exact_mod_cast h0 : ((E.headD 0 : ℕ) : ℝ) ≤ 2 ^ p)) j
  simpa [exp_neg_pow_sq] using this

/-- The check of an upper table for `exp (-y j²)` at scale `2 ^ p`: `r` bounds `2 ^ p exp (-y)` from
above through `expLower N y ≤ exp y` (needs `0 ≤ y`), the first entry is at least `2 ^ p`, and the
steps pass `Cslib.ForMathlib.Real.sqPowUpperOk`. -/
@[expose] def expNegSqUpperOk (p N r : ℕ) (y : ℚ) (E : List ℕ) : Bool :=
  decide (0 ≤ y) && decide (2 ^ p ≤ (r : ℚ) * expLower N y) && decide (2 ^ p ≤ E.headD 0) &&
    sqPowUpperOk p r 0 E

/-- **A checked upper table:** every entry `E j` of the table is at least `2 ^ p exp (-y j²)`. -/
theorem le_getD_of_expNegSqUpperOk {p N r : ℕ} {y : ℚ} {E : List ℕ}
    (h : expNegSqUpperOk p N r y E = true) {j : ℕ} (hj : j < E.length) :
    2 ^ p * exp (-(y * j ^ 2)) ≤ (E.getD j 0 : ℝ) := by
  simp only [expNegSqUpperOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hy0, hr⟩, h0⟩, hs⟩ := h
  have hr' : 2 ^ p * exp (-y) ≤ (r : ℝ) := by
    have hr'' : (2 : ℝ) ^ p ≤ r * expLower N y := by exact_mod_cast hr
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    exact hr''.trans (mul_le_mul_of_nonneg_left (expLower_le_exp N hy0) (Nat.cast_nonneg r))
  have := le_getD_of_sqPowUpperOk (exp_pos _).le hr' E 0 hs
    (by simpa using (by exact_mod_cast h0 : (2 : ℝ) ^ p ≤ ((E.headD 0 : ℕ) : ℝ))) j hj
  simpa [exp_neg_pow_sq] using this

end Cslib.ForMathlib.Real
