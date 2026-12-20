/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.LinearCodecPrimitives
meta import Lean.Elab.Command

/-!
# The silent encoding of options

`encSilentOption enc` encodes `none` as the empty word and `some a` as `true` followed by `enc a`.
It has the capabilities of `Turing.MultiTapeTM.OptionEncoding`.

cslib's `Cslib.Encoding.encOption` encodes `none` as `[false]` instead. #7738 makes that the
canonical encoding of options and keeps this one, under this name, where an absent value has to
write nothing, as for halting signals and silent protocol replies. Until the clients are renamed,
`encOption` is a second name of `encSilentOption`.

## Main definitions

* `Turing.MultiTapeTM.encSilentOption`: options with `none` encoded by the empty word.
-/

namespace Turing.MultiTapeTM

universe u

variable {α : Type u}

/-- Options encoded silently: `none` as the empty word and `some a` as `true` followed by
`enc a`. -/
@[expose] public def encSilentOption (enc : α ↪ List Bool) : Option α ↪ List Bool :=
  ⟨fun o => o.elim [] (true :: enc ·), by rintro (_ | a) (_ | b) h <;> simp_all⟩

variable {enc : α ↪ List Bool}

/-- Unfolding equation for `encSilentOption`: `none` encodes as the empty word `[]`. -/
@[simp]
public lemma encSilentOption_none : encSilentOption enc none = [] := rfl

/-- Unfolding equation for `encSilentOption`: `some a` encodes as `true :: enc a`. -/
@[simp]
public lemma encSilentOption_some (a : α) : encSilentOption enc (some a) = true :: enc a := rfl

/-- The silent option encoding `encSilentOption` supports linear `isNone`, `some` and `getD`. -/
public instance : OptionEncoding enc (encSilentOption enc) where
  isNone := ⟨(ComputableInDegree.of_isEmpty fun o => by cases o <;> rfl).1,
    ⟨1, fun _ => by simp⟩⟩
  some := .of_cons_true fun _ => rfl
  getD d := .of_isEmpty_ite d (fun o ho => by cases o <;> simp_all)
    (.of_tail fun ⟨o, ho⟩ => by cases o <;> simp at ho ⊢)

/-! ### Former names

`encOption`, `encOption_none` and `encOption_some` are the former names of `encSilentOption` and
its lemmas. As with `export`, they are second names of the same constants and not declarations:
statements in the two names are identical, also to tactics such as `omega` that compare terms
syntactically. -/

run_cmd Lean.modifyEnv (Lean.addAlias · `Turing.MultiTapeTM.encOption
  `Turing.MultiTapeTM.encSilentOption)
run_cmd Lean.modifyEnv (Lean.addAlias · `Turing.MultiTapeTM.encOption_none
  `Turing.MultiTapeTM.encSilentOption_none)
run_cmd Lean.modifyEnv (Lean.addAlias · `Turing.MultiTapeTM.encOption_some
  `Turing.MultiTapeTM.encSilentOption_some)

end Turing.MultiTapeTM
