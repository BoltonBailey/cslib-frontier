/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
public import Cslib.Computability.Encoding.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearCodecPrimitives

/-!
# Encodings of lists

`encList enc` encodes a list as the concatenation of its framed elements
(`Cslib.Encoding.delimit`), for any encoding `enc` of the elements. Lists of Booleans also have
the plain encoding `encBits`, the list itself, which is the concatenation of the elements encoded by
`Cslib.Encoding.encBool`. Both have the capabilities of `Turing.MultiTapeTM.ListEncoding`.

## Main definitions

* `Cslib.Encoding.encList`: the concatenation of the framed elements.
* `Cslib.Encoding.encBits`: lists of Booleans encoded as themselves.
-/

attribute [simp low] Cslib.Encoding.length_encList Cslib.Encoding.encBits_apply

namespace Turing.MultiTapeTM

universe u

variable {α : Type u}

export Cslib.Encoding (encList encList_nil encList_cons encList_append length_le_length_encList)

variable {enc : α ↪ List Bool}

/-- The framed list encoding `encList` supports linear head, tail and emptiness operations. -/
public instance : ListEncoding enc (encList enc) where
  headD d := .of_isEmpty_ite d (fun l hl => by cases l <;> simp_all)
    (.of_undelimit fun ⟨l, hl⟩ => by cases l <;> simp at hl ⊢)
  tail := .of_dropDelimited fun l => by cases l <;> simp
  isEmpty := .of_isEmpty fun l => by cases l <;> simp

export Cslib.Encoding (encBits)

-- Upstream's `Cslib.Encoding.encBits_apply` ends in `id l`; this restatement ends in `l`.
/-- Unfolding equation for `encBits`: a list of Booleans encodes as itself. -/
@[simp, nolint simpNF]
public lemma encBits_apply (l : List Bool) : encBits l = l := rfl

/-- The underlying function of `encBits` is the identity on `List Bool`. -/
@[simp, nolint simpNF]
public lemma coe_encBits : ⇑encBits = id := rfl

/-- Raw bitstrings (`encBits`) support linear head, tail and emptiness operations. -/
public instance : ListEncoding encBool encBits where
  headD d := .of_isEmpty_ite d (fun l hl => by simp_all)
    (.of_take_one fun ⟨l, hl⟩ => by cases l; exacts [by simp at hl, rfl])
  tail := .of_tail fun _ => rfl
  isEmpty := .of_isEmpty fun _ => rfl

end Turing.MultiTapeTM
