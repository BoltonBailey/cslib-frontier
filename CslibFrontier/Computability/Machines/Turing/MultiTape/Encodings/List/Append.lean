/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Encoding.Basic

/-!
# Encoding length of framed list appends

Exact bit-length formulas for appending to a framed list encoding (`Cslib.Encoding.encList`).

## Main results

* `Turing.MultiTapeTM.length_encList_append_singleton`: appending a single element `x` adds
  `2 * (enc x).length + 1` bits to `(encList enc l).length`.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Encoding

/-- Appending one element to a framed list adds `2 * (enc x).length + 1` bits to its encoding
length. -/
theorem length_encList_append_singleton {α : Type*} (enc : α ↪ List Bool) (l : List α)
    (x : α) :
    (encList enc (l ++ [x])).length = (encList enc l).length + (2 * (enc x).length + 1) := by
  simp only [encList_append, encList_cons, encList_nil, List.append_nil, List.length_append,
    length_delimit]

end Turing.MultiTapeTM
