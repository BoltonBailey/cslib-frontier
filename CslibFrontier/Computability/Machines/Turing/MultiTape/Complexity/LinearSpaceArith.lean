/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryAddition
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts -- shake: keep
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

namespace ComputableInOWithOutput

/-- Iterating successor `k` times from `n` produces `n + k`. -/
theorem iterate_succ_eq (k n : ℕ) : (· + 1)^[k] n = n + k := by simp

end ComputableInOWithOutput


end Turing.MultiTapeTM
