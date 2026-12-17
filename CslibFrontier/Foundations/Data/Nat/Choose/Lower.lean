/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate (Mathlib, Mathlib/Data/Nat/Choose/Bounds.lean)

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Lower bound on the interior of a row of Pascal's triangle

`Cslib.ForMathlib.Nat.le_choose_of_pos_of_lt` compares each interior entry with the
first one by counting subsets with a distinguished element.
-/

public section

namespace Cslib.ForMathlib.Nat

/-- There are at least `n` subsets of size `k` when `0 < k < n`. -/
theorem le_choose_of_pos_of_lt {n k : ℕ} (hk : 0 < k) (hkn : k < n) : n ≤ n.choose k := by
  obtain _ | n := n
  · omega
  obtain _ | k := k
  · omega
  apply Nat.le_of_mul_le_mul_right _ hk
  rw [← Nat.add_one_mul_choose_eq]
  exact Nat.mul_le_mul_left _ ((Nat.choose_succ_self_right k).symm.le.trans
    (Nat.choose_le_choose k (by omega)))

end Cslib.ForMathlib.Nat
