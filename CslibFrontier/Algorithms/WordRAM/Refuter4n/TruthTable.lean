/-
Copyright (c) 2026 Christian Reitwiessner, Ryan Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Ryan Anderson
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.Refuter4n.PackedState

/-!
# Absorbing operand negations into a four-bit truth table

A gate row of the packed state of the `4n - 9d` refuter (issue `#4322`, Milestone 4) stores the
operation of a gate as its four-bit truth table `ttOf`. When an operand of the gate is replaced by
a negated literal, the negation moves into the table: negating the second input swaps the bits
`0 ↔ 1` and `2 ↔ 3` (`swapLo`), negating the first input swaps `0 ↔ 2` and `1 ↔ 3` (`swapHi`).
`absorbNeg t x₀ x₁` does both, reading the two negations from the low bits of the words `x₀` and
`x₁`, so it applies to literal codes (`litCode`, whose low bit is the negation) and to negation
bits alike.

This is the one word operation for that step. The input decoder of `InputLayout` certifies its
machine block against it, and the packed substitution `substRow` of `PackedOps` is defined with
it; another instruction sequence can be certified against the same operation.

## Main definitions

* `Cslib.Algorithms.WordRAM.Refuter4n.swapLo`, `swapHi`: negate the second and the first input of
  a truth table.
* `Cslib.Algorithms.WordRAM.Refuter4n.absorbNeg`: absorb the negations of two operand words.

## Main results

* `Cslib.Algorithms.WordRAM.Refuter4n.absorbNeg_ttOf`: on the table of `op`, `absorbNeg` is the
  table of `op` with the inputs negated as the low bits of the operand words say.
* `Cslib.Algorithms.WordRAM.Refuter4n.absorbNeg_zero`: the zero table is fixed.
* `Cslib.Algorithms.WordRAM.Refuter4n.swapLo_lt`, `swapHi_lt`, `absorbNeg_lt`: four-bit tables
  stay four-bit tables.
-/

public section

namespace Cslib.Algorithms.WordRAM.Refuter4n

/-- Swap the truth-table bits `0 ↔ 1` and `2 ↔ 3` (negate the second input). -/
@[expose] def swapLo (t : ℕ) : ℕ := ((t &&& 5) <<< 1) ||| ((t >>> 1) &&& 5)

/-- Swap the truth-table bits `0 ↔ 2` and `1 ↔ 3` (negate the first input). -/
@[expose] def swapHi (t : ℕ) : ℕ := ((t &&& 3) <<< 2) ||| ((t >>> 2) &&& 3)

/-- Absorb the negations of the operand words `x₀, x₁` (their low bits) into the truth table
`t`. -/
@[expose] def absorbNeg (t x₀ x₁ : ℕ) : ℕ :=
  let t := if x₁ &&& 1 = 1 then swapLo t else t
  if x₀ &&& 1 = 1 then swapHi t else t

private theorem and_one_eq_one (x : ℕ) : (x &&& 1 = 1) = (x.testBit 0 = true) := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero, decide_eq_true_eq]

/-- Absorbing into the table of `op` gives the table of `op` with the first input negated when
the low bit of `x₀` is set and the second input negated when the low bit of `x₁` is set. -/
theorem absorbNeg_ttOf (op : Bool → Bool → Bool) (x₀ x₁ : ℕ) :
    absorbNeg (ttOf op) x₀ x₁ = ttOf fun a b => op (a ^^ x₀.testBit 0) (b ^^ x₁.testBit 0) := by
  simp only [absorbNeg, and_one_eq_one, ttOf]
  generalize x₀.testBit 0 = n₀
  generalize x₁.testBit 0 = n₁
  obtain ⟨b₀₀, h₀₀⟩ : ∃ b, op false false = b := ⟨_, rfl⟩
  obtain ⟨b₀₁, h₀₁⟩ : ∃ b, op false true = b := ⟨_, rfl⟩
  obtain ⟨b₁₀, h₁₀⟩ : ∃ b, op true false = b := ⟨_, rfl⟩
  obtain ⟨b₁₁, h₁₁⟩ : ∃ b, op true true = b := ⟨_, rfl⟩
  cases n₀ <;> cases n₁ <;>
    simp only [Bool.xor_true, Bool.xor_false, Bool.not_false, Bool.not_true, h₀₀, h₀₁, h₁₀,
      h₁₁] <;>
    cases b₀₀ <;> cases b₀₁ <;> cases b₁₀ <;> cases b₁₁ <;> decide

/-- Absorbing negations fixes the zero table. -/
theorem absorbNeg_zero (x₀ x₁ : ℕ) : absorbNeg 0 x₀ x₁ = 0 := by
  simp [absorbNeg, swapLo, swapHi]

/-- Negating the second input keeps a table within four bits. -/
theorem swapLo_lt : ∀ t < 16, swapLo t < 16 := by decide

/-- Negating the first input keeps a table within four bits. -/
theorem swapHi_lt : ∀ t < 16, swapHi t < 16 := by decide

/-- Absorbing negations keeps a table within four bits. -/
theorem absorbNeg_lt {t : ℕ} (ht : t < 16) (x₀ x₁ : ℕ) : absorbNeg t x₀ x₁ < 16 := by
  have step {c : Prop} [Decidable c] {f : ℕ → ℕ} (hf : ∀ s < 16, f s < 16) {s : ℕ}
      (hs : s < 16) : (if c then f s else s) < 16 := by
    split_ifs
    exacts [hf s hs, hs]
  simp only [absorbNeg]
  exact step swapHi_lt (step swapLo_lt ht)

end Cslib.Algorithms.WordRAM.Refuter4n
