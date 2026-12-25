/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Normalized expressions

Real arithmetic expressions all of whose values are in `[-1, 1]`, and the arguments of whose
reciprocals are in `[1 / 4, 1]`. Values in `[-1, 1]` are turned into signed-digit streams by
`Cslib.SignedDigitStream.diffDigit` (`Cslib.SignedDigitStream.streamVal_diffDigit`), and
`Cslib.SignedDigitStream.recip64Stream` computes reciprocals of values in `[1 / 4, 1]`, so every
part of such an expression can be evaluated by streams. This file provides the expressions and
their values only.

## Main definitions

* `Cslib.SignedDigitStream.NumExpr`: expressions, with their values `NumExpr.eval` and the condition
  `NumExpr.Valid` that they are normalized.
* `Cslib.SignedDigitStream.NumExpr.Plain`: expressions without reciprocals whose scaled sums
  never halve the average of their summands, with a property of the leaves.

## Main results

* `Cslib.SignedDigitStream.NumExpr.abs_eval_le_one`: the values are in `[-1, 1]`.
-/

public section

namespace Cslib.SignedDigitStream

universe u

/-- **Normalized expressions** over leaves `ι`. -/
inductive NumExpr (ι : Type u) : Type u
  /-- A leaf. -/
  | leaf (i : ι)
  /-- The rational constant `p / q`. -/
  | const (p q : ℕ)
  /-- The negation. -/
  | neg (x : NumExpr ι)
  /-- The scaled sum `2 ^ v / 2 ^ r * (x + y)`. -/
  | add (v r : ℕ) (x y : NumExpr ι)
  /-- The product. -/
  | mul (x y : NumExpr ι)
  /-- The maximum. -/
  | maximum (x y : NumExpr ι)
  /-- The minimum. -/
  | minimum (x y : NumExpr ι)
  /-- The normalized reciprocal `1 / (64 * x)`. -/
  | recip (x : NumExpr ι)

namespace NumExpr

variable {ι : Type u}

/-- The value of an expression, from those of the leaves. -/
@[expose] noncomputable def eval (a : ι → ℝ) : NumExpr ι → ℝ
  | leaf i => a i
  | const p q => p / q
  | neg x => -eval a x
  | add v r x y => 2 ^ v / 2 ^ r * (eval a x + eval a y)
  | mul x y => eval a x * eval a y
  | maximum x y => max (eval a x) (eval a y)
  | minimum x y => min (eval a x) (eval a y)
  | recip x => 1 / (64 * eval a x)

/-- **An expression is normalized** for the values `a` of the leaves: the values of all parts are in
`[-1, 1]`, and those of the arguments of reciprocals are in `[1 / 4, 1]`. A scaled sum also halves
at least once (`1 ≤ r`): the digits of a sum are those of the average of the two summands,
shifted, so the average must be a step of the evaluation. -/
@[expose] def Valid (a : ι → ℝ) : NumExpr ι → Prop
  | leaf i => |a i| ≤ 1
  | const p q => p ≤ q ∧ 0 < q
  | neg x => Valid a x
  | add v r x y => Valid a x ∧ Valid a y ∧ 1 ≤ r ∧
      |2 ^ v / 2 ^ r * (eval a x + eval a y)| ≤ 1
  | mul x y => Valid a x ∧ Valid a y
  | maximum x y => Valid a x ∧ Valid a y
  | minimum x y => Valid a x ∧ Valid a y
  | recip x => Valid a x ∧ eval a x ∈ Set.Icc (1 / 4 : ℝ) 1

/-- **A plain expression** with leaves in `p`: it has no reciprocal, every leaf `i` has `p i`,
and every scaled sum `add v r` doubles the average of its summands `v + 1 - r` times
(`r ≤ v + 1`), never halves it. -/
@[expose] def Plain (p : ι → Prop) : NumExpr ι → Prop
  | leaf i => p i
  | const _ _ => True
  | neg x => Plain p x
  | add v r x y => r ≤ v + 1 ∧ Plain p x ∧ Plain p y
  | mul x y => Plain p x ∧ Plain p y
  | maximum x y => Plain p x ∧ Plain p y
  | minimum x y => Plain p x ∧ Plain p y
  | recip _ => False

/-- A plain expression is plain for a weaker property of the leaves. -/
theorem Plain.mono {p q : ι → Prop} (h : ∀ i, p i → q i) {e : NumExpr ι} (he : e.Plain p) :
    e.Plain q := by
  induction e with
  | leaf i => exact h i he
  | const => trivial
  | neg _ ih => exact ih he
  | add _ _ _ _ ihx ihy => exact ⟨he.1, ihx he.2.1, ihy he.2.2⟩
  | mul _ _ ihx ihy => exact ⟨ihx he.1, ihy he.2⟩
  | maximum _ _ ihx ihy => exact ⟨ihx he.1, ihy he.2⟩
  | minimum _ _ ihx ihy => exact ⟨ihx he.1, ihy he.2⟩
  | recip => exact he.elim

theorem abs_eval_le_one {a : ι → ℝ} : ∀ {e : NumExpr ι}, e.Valid a → |e.eval a| ≤ 1
  | leaf _, h => h
  | const p q, ⟨hp, hq⟩ => by
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    rw [eval, abs_of_nonneg (by positivity), div_le_one hq']
    exact_mod_cast hp
  | neg x, h => by
    rw [eval, abs_neg]
    exact abs_eval_le_one (e := x) h
  | add _ _ _ _, ⟨_, _, _, h⟩ => h
  | mul x y, ⟨hx, hy⟩ => by
    rw [eval, abs_mul]
    exact (mul_le_mul (abs_eval_le_one hx) (abs_eval_le_one hy) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  | maximum x y, ⟨hx, hy⟩ =>
    abs_max_le_max_abs_abs.trans (max_le (abs_eval_le_one hx) (abs_eval_le_one hy))
  | minimum x y, ⟨hx, hy⟩ =>
    abs_min_le_max_abs_abs.trans (max_le (abs_eval_le_one hx) (abs_eval_le_one hy))
  | recip x, ⟨_, hlo, _⟩ => by
    rw [eval, abs_of_nonneg (by positivity), div_le_one (by linarith)]
    linarith

/-- The average of two normalized expressions is normalized. -/
theorem valid_halfAdd {a : ι → ℝ} {x y : NumExpr ι}
    (hx : x.Valid a) (hy : y.Valid a) : (.add 0 1 x y : NumExpr ι).Valid a := by
  refine ⟨hx, hy, le_rfl, ?_⟩
  rw [pow_zero, pow_one, abs_mul, abs_of_nonneg (by positivity)]
  linarith [abs_add_le (x.eval a) (y.eval a), abs_eval_le_one hx, abs_eval_le_one hy]

end NumExpr

end Cslib.SignedDigitStream
