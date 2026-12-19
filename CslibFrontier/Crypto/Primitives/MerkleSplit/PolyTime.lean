/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Crypto.Primitives.MerkleSplit
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Polynomial-Time Certificate for Left-Complete Tree Split Size

This lightweight module certifies uniform polynomial-time computability on unary natural numbers
for `Cslib.Crypto.largestPowerOfTwoLt`, shared by RFC 6962 / tiled transparency-log and BLAKE3
tree-mode reduction certificates, via the exact identity
`largestPowerOfTwoLt n = (2 ^ Nat.clog 2 n) / 2` and
`Turing.MultiTapeTM.ComputableInPolyTime.unary_pow_clog_const`.

## Main results

* `Cslib.Crypto.computableInPolyTime_largestPowerOfTwoLt`: `largestPowerOfTwoLt` is computable in
  polynomial time on unary counters (`encUnary → encUnary`).
-/

public section

namespace Cslib.Crypto

open Turing.MultiTapeTM

/-- `largestPowerOfTwoLt` is computable in polynomial time on unary natural numbers. -/
@[fun_prop, program_certificate]
theorem computableInPolyTime_largestPowerOfTwoLt :
    ComputableInPolyTime largestPowerOfTwoLt encUnary encUnary := by
  have heq : largestPowerOfTwoLt = fun n => (2 ^ Nat.clog 2 n) / 2 := by
    funext n
    by_cases h1 : n ≤ 1
    · simp only [largestPowerOfTwoLt, h1, ↓reduceIte, Nat.clog_of_right_le_one h1, pow_zero]
      rfl
    · have hclog : Nat.clog 2 n = Nat.log 2 (n - 1) + 1 := by
        apply le_antisymm
        · exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
            (Nat.sub_add_cancel (by omega : 1 ≤ n) ▸
              Nat.lt_pow_succ_log_self Nat.one_lt_two (n - 1))
        · exact Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr
            ((Nat.pow_log_le_self 2 (by omega)).trans_lt (by omega)))
      rw [largestPowerOfTwoLt_eq_two_pow_log (by omega), hclog, Nat.pow_succ,
        Nat.mul_div_cancel _ Nat.two_pos]
  rw [heq]
  have hpow : ComputableInPolyTime (fun n => 2 ^ Nat.clog 2 n) encUnary encUnary :=
    ComputableInPolyTime.unary_pow_clog_const .id' 2 2
  fun_prop

end Cslib.Crypto
