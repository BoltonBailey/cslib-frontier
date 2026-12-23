/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Estimates
public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyRankEnvironmentNumbers
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Descriptors of the terms of an increment

A term of the increment of a group of slack `d` in a row of the estimator is named by a
*descriptor*: a sign, the preparation or a kind of lines, the exponent of the line relative to the
exponent of the task, the number of a difference of budgets, two ports, and the number of a word of
steps with wraps. The descriptors in range are numbered in mixed radix. The word is the highest
digit, so that the decoding of a number does not depend on the length of the words.

The offset is stored with the bias `d`: the exponent of the line is `a + offset - d` for a task of
exponent `a`.

## Main definitions

* `DescKind`: the preparation and the kinds of lines that have terms.
* `Desc`: descriptors.
* `Desc.ofNat`, `Desc.toNat`: the descriptor of a number and the number of a descriptor.
* `Desc.InRange`, `descCount`: the descriptors of a group of slack `d` and their number.

## Main results

* `Desc.equivFin`: the numbers below `descCount` are the descriptors in range.
* `descCount_le`: the number of descriptors is `2 ^ O(d)`.
* `Desc.InRange.word_lt_two_pow`: the numbers of words have length `O(d)`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

/-! ### Kinds -/

/-- The kinds of the terms of an increment, at the symbols `S`: the preparation, and the kinds of
lines other than the tail. -/
inductive DescKind (S : Type)
  /-- The preparation, which is the second signal. -/
  | prep
  /-- A bin of the stage. -/
  | direct
  /-- A correction times a bin. -/
  | product
  /-- The negative term of the residual. -/
  | neg
  /-- A bin of the matrix of the first stage. -/
  | exact
  /-- A bin of the copies of the preceding stage. -/
  | copy (i j : S)
  deriving DecidableEq

namespace DescKind

variable {S : Type}

/-- The kinds without symbols, and the kinds with two symbols. -/
@[expose] def equivSum : DescKind S ≃ Fin 5 ⊕ S × S where
  toFun
    | .prep => .inl 0
    | .direct => .inl 1
    | .product => .inl 2
    | .neg => .inl 3
    | .exact => .inl 4
    | .copy i j => .inr (i, j)
  invFun
    | .inl 0 => .prep
    | .inl 1 => .direct
    | .inl 2 => .product
    | .inl 3 => .neg
    | .inl 4 => .exact
    | .inr (i, j) => .copy i j
  left_inv κ := by cases κ <;> rfl
  right_inv
    | .inl t => by fin_cases t <;> rfl
    | .inr _ => rfl

instance [Fintype S] : Fintype (DescKind S) := Fintype.ofEquiv _ equivSum.symm

/-- The line of a kind at an exponent. The preparation is none. -/
@[expose] def line : DescKind S → ℕ → Option (LineIx S)
  | .prep, _ => none
  | .direct, k => some (.direct k)
  | .product, k => some (.product k)
  | .neg, _ => some .neg
  | .exact, k => some (.exact k)
  | .copy i j, k => some (.copy k i j)

/-- The signal that a term of a kind belongs to. -/
@[expose] def signal : DescKind S → Fin 2
  | .prep => 1
  | _ => 0

end DescKind

/-- The number of kinds, with the symbols `0, …, m`. -/
@[expose] def kindCount (m : ℕ) : ℕ := 5 + (m + 1) * (m + 1)

theorem kindCount_pos (m : ℕ) : 0 < kindCount m := by unfold kindCount; omega

/-- The kinds are numbered. -/
@[expose] def kindEquiv (m : ℕ) : DescKind (Fin (m + 1)) ≃ Fin (kindCount m) :=
  DescKind.equivSum.trans
    (((Equiv.refl (Fin 5)).sumCongr finProdFinEquiv).trans finSumFinEquiv)

/-! ### Descriptors -/

/-- A descriptor of a term of an increment, with the symbols `0, …, m`. -/
structure Desc (m : ℕ) where
  /-- The larger one of the two budgets of a difference. -/
  sign : Bool
  /-- The preparation, or the kind of the line. -/
  kind : DescKind (Fin (m + 1))
  /-- The exponent of the line relative to the one of the task, plus the slack of the group. -/
  offset : ℕ
  /-- The number of the difference, counted from the last budget. -/
  diff : ℕ
  /-- The first port. -/
  left : ℕ
  /-- The second port. -/
  right : ℕ
  /-- The number of the word of steps with wraps. -/
  word : ℕ

/-- The number of descriptors of a group of slack `d`, with `l` steps of the walks per unit of
slack and `N` ports. -/
@[expose] def descCount (m l N d : ℕ) : ℕ :=
  2 * (kindCount m * (2 * d * (d * (N * (N * letterCount 3 ^ (4 * l * d))))))

/-- The words of a group have at most `80 * l * d` bits. -/
private theorem wordCount_le (l d : ℕ) : letterCount 3 ^ (4 * l * d) ≤ 2 ^ (80 * l * d) :=
  calc letterCount 3 ^ (4 * l * d) ≤ (2 ^ 20) ^ (4 * l * d) :=
        Nat.pow_le_pow_left (by norm_num [letterCount]) _
    _ = 2 ^ (80 * l * d) := by rw [← pow_mul, show 20 * (4 * l * d) = 80 * l * d by ring]

namespace Desc

variable {m : ℕ}

/-- The descriptors of a group of slack `d`. -/
structure InRange (D : Desc m) (l N d : ℕ) : Prop where
  offset_lt : D.offset < 2 * d
  diff_lt : D.diff < d
  left_lt : D.left < N
  right_lt : D.right < N
  word_lt : D.word < letterCount 3 ^ (4 * l * d)

/-- The descriptor of a number: the mixed radix digits, the word being the highest one. -/
@[expose] def ofNat (m N d c : ℕ) : Desc m :=
  let c₁ := c / 2
  let c₂ := c₁ / kindCount m
  let c₃ := c₂ / (2 * d)
  let c₄ := c₃ / d
  let c₅ := c₄ / N
  { sign := decide (c % 2 = 1)
    kind := (kindEquiv m).symm ⟨c₁ % kindCount m, Nat.mod_lt _ (kindCount_pos m)⟩
    offset := c₂ % (2 * d)
    diff := c₃ % d
    left := c₄ % N
    right := c₅ % N
    word := c₅ / N }

/-- The number of a descriptor. -/
@[expose] def toNat (N d : ℕ) (D : Desc m) : ℕ :=
  D.sign.toNat + 2 * ((kindEquiv m D.kind).val + kindCount m *
    (D.offset + 2 * d * (D.diff + d * (D.left + N * (D.right + N * D.word)))))

theorem toNat_ofNat (N d c : ℕ) : (ofNat m N d c).toNat N d = c := by
  have hs : (decide (c % 2 = 1)).toNat = c % 2 := by
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;> simp [h]
  simp only [toNat, ofNat, Equiv.apply_symm_apply, hs, Nat.mod_add_div]

private theorem digit_mod {r a b : ℕ} (h : a < r) : (a + r * b) % r = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

private theorem digit_div {r a b : ℕ} (h : a < r) : (a + r * b) / r = b := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, zero_add]

private theorem digit_lt {r a b n : ℕ} (h : a < r) (hb : b < n) : a + r * b < r * n := by
  calc a + r * b < r + r * b := Nat.add_lt_add_right h _
    _ = r * (b + 1) := by ring
    _ ≤ r * n := Nat.mul_le_mul_left _ hb

/-- **The decoding is onto**: a descriptor in range is the one of its number. -/
theorem InRange.ofNat_toNat {D : Desc m} {l N d : ℕ} (h : D.InRange l N d) :
    ofNat m N d (D.toNat N d) = D := by
  obtain ⟨sign, kind, offset, diff, left, right, word⟩ := D
  have hs : sign.toNat < 2 := by cases sign <;> decide
  simp only [ofNat, toNat, digit_mod hs, digit_div hs, digit_mod (kindEquiv m kind).isLt,
    digit_div (kindEquiv m kind).isLt, digit_mod h.offset_lt, digit_div h.offset_lt,
    digit_mod h.diff_lt, digit_div h.diff_lt, digit_mod h.left_lt, digit_div h.left_lt,
    digit_mod h.right_lt, digit_div h.right_lt, Fin.eta, Equiv.symm_apply_apply]
  cases sign <;> rfl

theorem InRange.toNat_lt {D : Desc m} {l N d : ℕ} (h : D.InRange l N d) :
    D.toNat N d < descCount m l N d :=
  digit_lt (by cases D.sign <;> decide) (digit_lt (Fin.isLt _) (digit_lt h.offset_lt
    (digit_lt h.diff_lt (digit_lt h.left_lt (digit_lt h.right_lt h.word_lt)))))

/-- **The bounds of the fields** of the descriptor of a number. -/
theorem inRange_ofNat {l N d c : ℕ} (h : c < descCount m l N d) :
    (ofNat m N d c).InRange l N d := by
  have hpos : 0 < descCount m l N d := by omega
  have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => by simp [descCount, h0] at hpos
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 => by simp [descCount, h0] at hpos
  refine ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ hd, Nat.mod_lt _ hN, Nat.mod_lt _ hN, ?_⟩
  simp only [ofNat]
  refine Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul
    (Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul h)))))

/-- **The numbers below `descCount` are the descriptors in range.** -/
@[expose] def equivFin (m l N d : ℕ) :
    Fin (descCount m l N d) ≃ {D : Desc m // D.InRange l N d} where
  toFun c := ⟨ofNat m N d c, inRange_ofNat c.isLt⟩
  invFun D := ⟨D.val.toNat N d, D.property.toNat_lt⟩
  left_inv c := Fin.ext (toNat_ofNat N d c)
  right_inv D := Subtype.ext D.property.ofNat_toNat

/-- The number of a word has length `O(d)`. -/
theorem InRange.word_lt_two_pow {D : Desc m} {l N d : ℕ} (h : D.InRange l N d) :
    D.word < 2 ^ (80 * l * d) :=
  h.word_lt.trans_le (wordCount_le l d)

end Desc

/-- **The number of descriptors** of a group of slack `d` is `2 ^ O(d)`. -/
theorem descCount_le (m l N d : ℕ) :
    descCount m l N d ≤ 2 ^ ((80 * l + 2) * d + (2 * N + kindCount m + 2)) := by
  have hword := wordCount_le l d
  have hself (n : ℕ) : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
  calc descCount m l N d
      ≤ 2 * (2 ^ kindCount m * (2 * 2 ^ d * (2 ^ d * (2 ^ N * (2 ^ N * 2 ^ (80 * l * d)))))) := by
        unfold descCount
        gcongr <;> exact hself _
    _ = _ := by ring

/-- The number of descriptors grows with the slack. -/
theorem descCount_mono {m l N d d' : ℕ} (h : d ≤ d') : descCount m l N d ≤ descCount m l N d' := by
  unfold descCount
  have : 1 ≤ letterCount 3 := by norm_num [letterCount]
  gcongr

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
