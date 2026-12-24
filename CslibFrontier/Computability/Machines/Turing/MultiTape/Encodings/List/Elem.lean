/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Encoding.Basic

/-!
# Encoding length lower bounds from list membership

Each element `a ∈ l` contributes a `2 * (enc a).length + 1`-bit framed block to `encList enc l`
(`Turing.MultiTapeTM.length_two_encElem_le_encList`).

## Main results

* `Turing.MultiTapeTM.length_two_encElem_le_encList`: membership `a ∈ l` implies
  `2 * (enc a).length + 1 ≤ (encList enc l).length`.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Encoding

/-- Membership `a ∈ l` gives `2 * (enc a).length + 1 ≤ (encList enc l).length` in a framed
list encoding. -/
theorem length_two_encElem_le_encList {α : Type*} (enc : α ↪ List Bool) {l : List α} {a : α}
    (ha : a ∈ l) : 2 * (enc a).length + 1 ≤ (encList enc l).length := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | hxs
    · simp only [encList_cons, List.length_append, length_delimit]
      omega
    · have ih' := ih hxs
      simp only [encList_cons, List.length_append, length_delimit]
      omega

end Turing.MultiTapeTM
