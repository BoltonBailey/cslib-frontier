/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: vendored crei:crei/tidy-universal @7f7c0696 (unsubmitted)

public import CslibFrontier.Init
public import Cslib.Computability.Encoding.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.List.Basic
public import Mathlib.Logic.Embedding.Basic

/-!
# Encodings of Booleans, signs and the unit type

Definitions and `simp` unfolding interface for primitive one-symbol and zero-symbol encodings on
the binary alphabet:

* `Cslib.Encoding.encBool` (re-exported into `Turing.MultiTapeTM`) encodes a Boolean as a single
  bit.
* `Turing.MultiTapeTM.encSign` encodes a `SignType` (such as a tape head move) by at most one bit.
* `Turing.MultiTapeTM.encUnit` encodes `Unit` by the empty word via
  `Cslib.Encoding.encSubsingleton`.

The definitional unfolding lemmas `encBool_apply` and `encUnit_apply` are restated by `rfl` so
that `simp` rewrites them inside types before upstream's lower-priority `@[simps]` lemmas.

## Main definitions

* `Turing.MultiTapeTM.encSign`: encoding of `SignType` (`0 ↦ []`, `-1 ↦ [false]`, `1 ↦ [true]`).
* `Turing.MultiTapeTM.encUnit`: encoding of `Unit` as the empty word.
-/

attribute [simp low] Cslib.Encoding.encBool_apply Cslib.Encoding.encSubsingleton_apply

namespace Turing.MultiTapeTM

export Cslib.Encoding (encBool)

/-- Unfolding equation for `encBool`: a Boolean `b` encodes as the singleton bitstring `[b]`. -/
@[simp, nolint simpNF]
public lemma encBool_apply (b : Bool) : encBool b = [b] := rfl

/-- Signs: `0 ↦ []`, `-1 ↦ [false]` and `1 ↦ [true]`. -/
@[expose] public def encSign : SignType ↪ List Bool :=
  ⟨fun m => match m with | .zero => [] | .neg => [false] | .pos => [true], by
    intro a b h
    cases a <;> cases b <;> simp_all⟩

/-- The unit type, encoded by the empty word. -/
public abbrev encUnit : Unit ↪ List Bool := Cslib.Encoding.encSubsingleton Unit

/-- Unfolding equation for `encUnit`: the unique value of `Unit` encodes as the empty word. -/
@[simp, nolint simpNF]
public lemma encUnit_apply (u : Unit) : encUnit u = [] := rfl

end Turing.MultiTapeTM
