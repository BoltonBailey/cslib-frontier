/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
public import Cslib.Computability.Encoding.Basic

/-!
# Encodings of lists

`encList enc` encodes a list as the concatenation of its framed elements
(`Turing.MultiTapeTM.frame`), for any encoding `enc` of the elements. Lists of Booleans also have
the plain encoding `encBits`, the list itself, which is the concatenation of the elements encoded by
`Cslib.Encoding.encBool`. Both have the capabilities of `Turing.MultiTapeTM.ListEncoding`.

## Main definitions

* `Cslib.Encoding.encList`: the concatenation of the framed elements.
* `Turing.MultiTapeTM.encBits`: lists of Booleans encoded as themselves.
-/

attribute [simp low] Cslib.Encoding.encList_nil Cslib.Encoding.encList_cons
  Cslib.Encoding.length_encList

namespace Turing.MultiTapeTM

universe u

variable {α : Type u}

export Cslib.Encoding (encList encList_append length_le_length_encList)

variable {enc : α ↪ List Bool}

@[simp, nolint simpNF]
public lemma encList_nil : encList enc [] = [] := rfl

@[simp, nolint simpNF]
public lemma encList_cons (a : α) (l : List α) :
    encList enc (a :: l) = frame (enc a) ++ encList enc l := rfl

public instance : ListEncoding enc (encList enc) where
  headD d := .of_isEmpty_ite d (fun l hl => by cases l <;> simp_all)
    (.of_undelimit fun ⟨l, hl⟩ => by cases l <;> simp at hl ⊢)
  tail := .of_dropDelimited fun l => by cases l <;> simp
  isEmpty := .of_isEmpty fun l => by cases l <;> simp

/-- Lists of Booleans encoded as themselves. This is `Cslib.Encoding.encBits`, kept as a definition
until #7738 renames its clients, some of which unfold it. -/
@[expose] public def encBits : List Bool ↪ List Bool := Function.Embedding.refl _

@[simp]
public lemma encBits_apply (l : List Bool) : encBits l = l := rfl

public instance : ListEncoding encBool encBits where
  headD d := .of_isEmpty_ite d (fun l hl => by simp_all)
    (.of_take_one fun ⟨l, hl⟩ => by cases l; exacts [by simp at hl, rfl])
  tail := .of_tail fun _ => rfl
  isEmpty := .of_isEmpty fun _ => rfl

end Turing.MultiTapeTM
