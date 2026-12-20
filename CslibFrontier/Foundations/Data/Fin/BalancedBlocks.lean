/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced block sizes

Splitting `n` items into `k` contiguous blocks as evenly as possible gives the first `n % k`
blocks size `n / k + 1` and the others size `n / k`. Together with Mathlib's
`finSigmaFinEquiv`, these sizes lay out `Fin n` as consecutive blocks for every `n` and every
positive `k`, not only when `k` divides `n`.

## Main definitions

* `Cslib.ForMathlib.Fin.balancedBlockSize`: the size of block `i` in the balanced split of `n` into
  `k` blocks.

## Main results

* `Cslib.ForMathlib.Fin.sum_balancedBlockSize`: the block sizes add up to `n` when `0 < k`.
* `Cslib.ForMathlib.Fin.div_le_balancedBlockSize`,
  `Cslib.ForMathlib.Fin.balancedBlockSize_le_div_add_one`: every block has size `n / k` or
  `n / k + 1`.
* `Cslib.ForMathlib.Fin.balancedBlockSize_le_of_le_mul` bounds every block by a common capacity.
* `Cslib.ForMathlib.Fin.sum_sq_balancedBlockSize` bounds the excess in the sum of squares by
  `k / 4`.
-/

public section

namespace Cslib.ForMathlib.Fin

/-- The size of block `i` when `n` items are split into `k` contiguous blocks as evenly as
possible: the first `n % k` blocks receive one extra item. -/
@[expose] def balancedBlockSize (n k : ℕ) (i : Fin k) : ℕ :=
  n / k + if i.val < n % k then 1 else 0

/-- Every balanced block has at least `n / k` items. -/
theorem div_le_balancedBlockSize (n k : ℕ) (i : Fin k) : n / k ≤ balancedBlockSize n k i :=
  Nat.le_add_right _ _

/-- Every balanced block has at most `n / k + 1` items. -/
theorem balancedBlockSize_le_div_add_one (n k : ℕ) (i : Fin k) :
    balancedBlockSize n k i ≤ n / k + 1 := by
  unfold balancedBlockSize
  split_ifs <;> omega

/-- The balanced block sizes cover all `n` items when there is at least one block. -/
theorem sum_balancedBlockSize (n : ℕ) {k : ℕ} (hk : 0 < k) :
    ∑ i, balancedBlockSize n k i = n := by
  have hr : n % k ≤ k := (Nat.mod_lt n hk).le
  have hcount : (∑ i : Fin k, if i.val < n % k then 1 else 0) = n % k := by
    rw [Finset.sum_boole, Nat.cast_id, _root_.Fin.card_filter_val_lt, min_eq_right hr]
  simp only [balancedBlockSize, Finset.sum_add_distrib, hcount, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact Nat.div_add_mod n k

/-- Splitting a string as evenly as possible adds at most a quarter of the number of slots
to the sum of squared widths, compared with equal fractional widths. -/
theorem sum_sq_balancedBlockSize {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (b : ℕ) {m : ℕ} (hm : 0 < m) :
    ∑ i : Fin m, (balancedBlockSize b m i : K) ^ 2 ≤ (b : K) ^ 2 / m + (m : K) / 4 := by
  let q : K := (b / m : ℕ)
  have he (i : Fin m) : (balancedBlockSize b m i : K) ^ 2 =
      (2 * q + 1) * balancedBlockSize b m i - q * (q + 1) := by
    unfold balancedBlockSize
    split_ifs <;> simp [q] <;> ring
  have hsum : ∑ i : Fin m, (balancedBlockSize b m i : K) = b := by
    exact_mod_cast sum_balancedBlockSize b hm
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm' : 0 < (m : K) := by exact_mod_cast hm
  apply (mul_le_mul_iff_of_pos_right hm').mp
  rw [add_mul ((b : K) ^ 2 / m), div_mul_cancel₀ _ hm'.ne']
  nlinarith [sq_nonneg ((b : K) - m * (q + 1 / 2))]

/-- A total of at most `k * W` items gives at most `W` items in each balanced block. -/
theorem balancedBlockSize_le_of_le_mul
    {n k W : ℕ} (i : Fin k) (hn : n ≤ k * W) :
    balancedBlockSize n k i ≤ W := by
  have hk : 0 < k := i.pos
  have div_le : n / k ≤ W := (Nat.div_le_div_right hn).trans_eq (Nat.mul_div_cancel_left W hk)
  unfold balancedBlockSize
  split
  next h =>
    have hm := Nat.mod_add_div n k
    by_contra! bad
    have he : n / k = W := by omega
    rw [he] at hm
    omega
  next => omega

end Cslib.ForMathlib.Fin
