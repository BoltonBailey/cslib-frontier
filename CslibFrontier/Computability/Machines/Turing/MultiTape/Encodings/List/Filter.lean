/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Encoding.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size

/-!
# Encoding length of filtered framed lists

Filtering a framed list encoding (`Cslib.Encoding.encList`) never lengthens it
(`Turing.MultiTapeTM.length_encList_sublist` along `List.filter_sublist`). This module records the
strict form: each element the filter rejects frees its whole frame. An association-list update that
drops a stale entry before writing a new one uses this to pay for the entry it adds.

## Main results

* `Turing.MultiTapeTM.length_encList_filter_add_le`: filtering out an element `x ∈ l` shortens
  `(encList enc l).length` by at least `2 * (enc x).length + 1`.
-/

public section

namespace Turing.MultiTapeTM

open Cslib.Encoding

/-- Filtering out an element `x ∈ l` rejected by `p` frees its whole frame: the encoding of
`l.filter p` is shorter than that of `l` by at least `2 * (enc x).length + 1`. -/
theorem length_encList_filter_add_le {α : Type*} (enc : α ↪ List Bool) (p : α → Bool)
    {l : List α} {x : α} (hx : x ∈ l) (hp : p x = false) :
    (encList enc (l.filter p)).length + (2 * (enc x).length + 1) ≤ (encList enc l).length := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hys
    · have hf := length_encList_sublist enc (List.filter_sublist (l := ys) (p := p))
      simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, encList_cons,
        List.length_append, length_delimit]
      omega
    · have ih' := ih hys
      cases hy : p y <;>
        simp only [List.filter_cons, hy, Bool.false_eq_true, ↓reduceIte, encList_cons,
          List.length_append, length_delimit] <;>
        omega

end Turing.MultiTapeTM
