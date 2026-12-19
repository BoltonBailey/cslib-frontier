/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.BitString.List

/-!
# Uniformity under `listXor` continuation binds

Lifts `Cslib.BitString.uniformList_map_listXor` to `PMF.bind` continuations on either operand of
two-word fixed-width XOR `BitString.listXor n [r, c]`, avoiding repeated `PMF.bind_map` and
`BitString.listXor_pair_comm` boilerplate in one-time-pad and key-combiner game hops.

## Main results

* `Cslib.BitString.uniformList_bind_listXor_left`: XORing a uniform `n`-bit draw on the left with
  any fixed word leaves a `PMF.bind` continuation invariant.
* `Cslib.BitString.uniformList_bind_listXor_right`: XORing a uniform `n`-bit draw on the right
  with any fixed word leaves a `PMF.bind` continuation invariant.
-/

public section

namespace Cslib.BitString

open Probability

/-- XORing a uniform `n`-bit draw on the left with any word `c` preserves the law of any
`PMF.bind` continuation. -/
theorem uniformList_bind_listXor_left {β : Type*} (n : ℕ) (c : List Bool)
    (f : List Bool → PMF β) :
    (uniformList n).bind (fun r => f (listXor n [r, c])) = (uniformList n).bind f := by
  nth_rw 2 [← uniformList_map_listXor n c]
  rw [PMF.bind_map]
  rfl

/-- XORing a uniform `n`-bit draw on the right with any word `r` preserves the law of any
`PMF.bind` continuation. -/
theorem uniformList_bind_listXor_right {β : Type*} (n : ℕ) (r : List Bool)
    (f : List Bool → PMF β) :
    (uniformList n).bind (fun k => f (listXor n [r, k])) = (uniformList n).bind f := by
  simpa only [listXor_pair_comm n r] using uniformList_bind_listXor_left n r f

end Cslib.BitString
