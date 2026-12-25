/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.DescriptorDigits
public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.PortDigits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits.Line

/-!
# The contribution of a descriptor in the shape of a gated term

The digits of the contribution of a descriptor (`Desc.contributionDigits`) are those of a gated
term (`Turing.CounterProgram.WithCalls.Digits.gateBody`,
`Turing.CounterProgram.WithCalls.Digits.termBody`): the test is whether the descriptor ends at
the requested endpoint with the requested signal, the coefficient is
`Desc.scaleNum / Desc.scaleDen` with the sign `Desc.negativeTerm`, and the operand is the value
operand `Desc.portDigits`. This is the leaf of the increment sum of a group
(`DescriptorRead.incrementDigits`, `Turing.CounterProgram.WithCalls.Digits.SumHyp`).

## Main results

* `exactBinDigit_val`: the digits of an exact line in the shape of
  `Turing.CounterProgram.WithCalls.Digits.unitVarBody`. The digits of a product line are those
  of `Turing.CounterProgram.WithCalls.Digits.scaleBody` by
  `Turing.CounterProgram.WithCalls.Digits.digits_scale_val`.
* `termExpr_digits_val`: the digits of a term as the product digits of its coefficient and its
  operand, negated for a negative term.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Cslib.SignedDigitStream Turing.CounterProgram.WithCalls.Digits

/-- **The digits of a term.** The digits of `termExpr negative num den` on a normalized operand
`z` are the product digits of `num / den` and `z`, negated if `negative`. -/
theorem termExpr_digits_val {negative : Bool} {num den : ℕ} (hnd : num ≤ den) (z : ℕ → Dig)
    (hz : |streamVal fun j => (z j).val| ≤ 1) (t : ℕ) :
    ((termExpr negative num den).digits (fun _ => z) t).val =
      (if negative then -1 else 1) *
        diffDigit (mulApprox (ratStream ((num : ℚ) / (den : ℕ))) fun j => (z j).val) t := by
  cases negative
  · simp only [termExpr, Bool.false_eq_true, ↓reduceIte, one_mul]
    exact NumExpr.digits_mul_const_val (fun _ => z) hnd (.leaf ()) hz t
  · simp only [termExpr, ↓reduceIte, neg_one_mul]
    rw [NumExpr.digits_neg_val, NumExpr.digits_mul_const_val (fun _ => z) hnd (.leaf ()) hz]
    rfl

/-- **The digits of an exact line** are those of `unitVarBody` with the flag set exactly for the
base entries `k = 0, n = 2` and `k = 1, n = 1`, and the place `c` or `c - 3`. -/
theorem exactBinDigit_val (c k n t : ℕ) :
    (exactBinDigit c k n t).val =
      unitVarX 0 1 [if k = 0 ∧ n = 2 ∨ k = 1 ∧ n = 1 then 1 else 0, if k = 0 then c else c - 3]
        t := by
  have h1 : (toDig 1).val = 1 := toDig_val (isSignedDigit_iff_le.2 (by norm_num))
  by_cases h₀ : k = 0 ∧ n = 2
  · obtain ⟨rfl, rfl⟩ := h₀
    by_cases ht : t = c <;> simp [exactBinDigit, unitBitDigit, unitVarX, ht, zeroDig, h1]
  by_cases h₁ : k = 1 ∧ n = 1
  · obtain ⟨rfl, rfl⟩ := h₁
    by_cases ht : t = c - 3 <;> simp [exactBinDigit, unitBitDigit, unitVarX, ht, zeroDig, h1]
  · simp [exactBinDigit, unitVarX, h₀, h₁, zeroDig]

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
