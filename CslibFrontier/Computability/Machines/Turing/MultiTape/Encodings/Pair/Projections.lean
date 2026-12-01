/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (additions to crei/tidy-universal `Encodings/Pair.lean`)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

/-!
# Projections of the framed pair encoding

`undelimit` and `dropDelimited` recover the two components of an `encPair` word. `simp` already
proves these through `encPair_apply`, `undelimit_delimit_append` and `dropDelimited_delimit_append`.
The named lemmas are for `rw` and for proofs that must not unfold `encPair`.

## Main results

* `Turing.MultiTapeTM.undelimit_encPair`: `undelimit` reads the first component of an `encPair`
  word.
* `Turing.MultiTapeTM.dropDelimited_encPair`: `dropDelimited` reads the second component.
* `Turing.MultiTapeTM.undelimit_encPair_encBits`,
  `Turing.MultiTapeTM.dropDelimited_encPair_encBits`: the same facts for a raw bit-string component,
  with `encBits` already removed.
-/

public section

namespace Turing.MultiTapeTM

universe u v

variable {α : Type u} {β : Type v}

/-- `undelimit` recovers the first component of an `encPair` word. -/
theorem undelimit_encPair (enc₁ : α ↪ List Bool) (enc₂ : β ↪ List Bool) (a : α) (b : β) :
    undelimit (encPair enc₁ enc₂ (a, b)) = enc₁ a :=
  undelimit_delimit_append (enc₁ a) (enc₂ b)

/-- `dropDelimited` recovers the second component of an `encPair` word. -/
theorem dropDelimited_encPair (enc₁ : α ↪ List Bool) (enc₂ : β ↪ List Bool) (a : α) (b : β) :
    dropDelimited (encPair enc₁ enc₂ (a, b)) = enc₂ b :=
  dropDelimited_delimit_append (enc₁ a) (enc₂ b)

/-- `undelimit_encPair` for a raw bit-string first component. -/
theorem undelimit_encPair_encBits {γ : Type*} (enc : γ ↪ List Bool) (a : List Bool) (b : γ) :
    undelimit (encPair encBits enc (a, b)) = a :=
  undelimit_encPair encBits enc a b

/-- `dropDelimited_encPair` for a raw bit-string second component. -/
theorem dropDelimited_encPair_encBits {γ : Type*} (enc : γ ↪ List Bool) (a : γ) (b : List Bool) :
    dropDelimited (encPair enc encBits (a, b)) = b :=
  dropDelimited_encPair enc encBits a b

end Turing.MultiTapeTM
