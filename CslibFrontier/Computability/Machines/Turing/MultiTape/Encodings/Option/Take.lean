/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option

/-!
# Truncation invariance for `encSilentOption`

If every `some a` value of an `Option α` has encoded bit length at most `n`, then
`List.take (n + 1)` leaves `encSilentOption enc o` unchanged (since `none` encodes to `[]` and
`some a` encodes to `true :: enc a`).

## Main results

* `Turing.MultiTapeTM.take_encSilentOption_of_le`: capping `encSilentOption enc o` at `n + 1` bits
  is the identity whenever every `some a` payload has encoded length at most `n`.
-/

public section

namespace Turing.MultiTapeTM

universe u

/-- If every `some a` value of `o` has encoded length at most `n`, then capping
`encSilentOption enc o` at `n + 1` bits is the identity. -/
theorem take_encSilentOption_of_le {α : Type u} (enc : α ↪ List Bool)
    {o : Option α} {n : ℕ} (h : ∀ a, o = some a → (enc a).length ≤ n) :
    List.take (n + 1) (encSilentOption enc o) = encSilentOption enc o := by
  apply List.take_of_length_le
  cases o with
  | none => simp
  | some a =>
    have ha := h a rfl
    simp only [encSilentOption_some, List.length_cons]
    omega

end Turing.MultiTapeTM
