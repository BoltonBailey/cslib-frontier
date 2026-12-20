/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.Conditional
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.Codec

/-!
# Named native option destructors

The standard option encoding begins with a constructor bit. These total destructors retain the tag
test, payload-tail transducer and conditional default substitution. The `none` default is explicit,
so clients can extract a typed payload without a decoder callback or an invalid cast.

## Main definitions

* `Turing.MultiTapeTM.Internal.NativeCompiler.optionPayload`: untagged payload word of an option.
* `Turing.MultiTapeTM.Internal.NativeCompiler.optionGetD`: optional payload or an explicit default.
-/

public section

namespace Turing.MultiTapeTM.Internal.NativeCompiler

/-- Emit the untagged payload word of a standard option encoding. -/
@[expose] def optionPayload {Alpha : Type*} (enc : Alpha ↪ List Bool) :
    NativeCompiler (fun value : Option Alpha => (encSilentOption enc value).tail)
      (encSilentOption enc) encBits :=
  tailDecoder.ofInputEq (fun value => encSilentOption enc value) fun _ => rfl

/-- Extract an optional payload, using the explicit default on `none`. -/
@[expose] def optionGetD {Alpha : Type*} (default : Alpha)
    (enc : Alpha ↪ List Bool) :
    NativeCompiler (fun value : Option Alpha => value.getD default) (encSilentOption enc) enc :=
  let fallback := const (encSilentOption enc) encBits (enc default)
  (ite (optionIsSomeTest enc) (optionPayload enc) fallback).ofOutputEq
    fun value => by cases value <;> rfl

end Turing.MultiTapeTM.Internal.NativeCompiler
