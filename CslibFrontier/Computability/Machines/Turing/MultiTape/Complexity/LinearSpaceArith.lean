/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
public import Mathlib.Data.Nat.Size

/-!
# Arithmetic in binary within linear work space

Binary length bounds for natural-number arithmetic and successor iteration, for clients working
within fixed workspace budgets. The certificate for binary addition,
`Turing.MultiTapeTM.ComputableInOWithOutput.natAdd`, lives in
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition` (publicly imported
here): it weakens the linear zip-transducer certificate to quadratic time and linear charged
workspace. Monotonicity (`Turing.MultiTapeTM.length_encNat_mono`) and the self-bound
(`Turing.MultiTapeTM.length_encNat_le_self`) are publicly imported from
`CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts`.

## Main results

* `Turing.MultiTapeTM.length_encNat_eq_size`: equality between `(encNat n).length` and `n.size`.
* `Turing.MultiTapeTM.length_encNat_add_le_add`, `Turing.MultiTapeTM.length_encNat_mul_le`:
  binary encoding length bounds for sums and products.
-/

public section

namespace Turing.MultiTapeTM

/-- The binary encoding length of `n` under `encNat` equals its bit-length `Nat.size n`. -/
theorem length_encNat_eq_size (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]

/-- The binary length of a sum is bounded by the sum of the input lengths plus one. -/
theorem length_encNat_add_le_add (a b : ℕ) :
    (encNat (a + b)).length ≤ (encNat a).length + (encNat b).length + 1 := by
  simp only [length_encNat_eq_size]
  refine Nat.size_le.mpr ?_
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h₁ : 2 ^ a.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h₂ : 2 ^ b.size ≤ 2 ^ (a.size + b.size) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_succ]
  omega

/-- A product is at most as long as its factors together. -/
theorem length_encNat_mul_le (a b : ℕ) :
    (encNat (a * b)).length ≤ (encNat a).length + (encNat b).length := by
  simp only [length_encNat_eq_size]
  refine Nat.size_le.mpr ?_
  rw [pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

namespace ComputableInOWithOutput

/-- Iterating successor `k` times from `n` produces `n + k`. -/
theorem iterate_succ_eq (k n : ℕ) : (· + 1)^[k] n = n + k := by simp

end ComputableInOWithOutput


end Turing.MultiTapeTM
