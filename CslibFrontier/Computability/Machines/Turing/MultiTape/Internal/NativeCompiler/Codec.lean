/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.CodecWordMachines
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.DecoderWordMachines
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelIte
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelNormalForm
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelTakeDropUnary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler

/-!
# Named native streaming codecs

This module retains the actual finite-state transducers used by the first layer of an encoded
universal interpreter. `NativeCompiler.ofTransducer` packages the transducer followed by the
existing input rewind, with its constructive state encoding, exact description, linear clock and
zero workspace. It does not select a machine from an existential computability certificate.

The named codecs are total on malformed words. In particular, the Boolean decoder uses `false` on
empty input and frame decoders follow the existing incomplete-frame convention. Pair projections
reuse those same machines directly rather than treating encoded tuple access as a semantic
callback.

## Main definitions

* `Turing.MultiTapeTM.Internal.NativeCompiler.ofTransducer`: retain a finite transducer as a named
  tidy compiler.
* `Turing.MultiTapeTM.Internal.NativeCompiler.optionSome`: retain the direct one-bit prefix
  transducer for standard option encodings.
* `Turing.MultiTapeTM.Internal.NativeCompiler.optionIsSomeBool`, `.optionIsSomeTest`: retain the
  standard option-constructor test in Boolean and branch-test encodings.
* `Turing.MultiTapeTM.Internal.NativeCompiler.first`,
  `Turing.MultiTapeTM.Internal.NativeCompiler.second`: direct standard-pair projections.
* `Turing.MultiTapeTM.Internal.NativeCompiler.unaryDecoder`,
  `Turing.MultiTapeTM.Internal.NativeCompiler.boolDecoder`: total unary and Boolean decoders.
* `Turing.MultiTapeTM.Internal.NativeCompiler.boolToTest`: explicit Boolean-to-branch tag
  conversion.
* `Turing.MultiTapeTM.Internal.NativeCompiler.undelimitDecoder`,
  `Turing.MultiTapeTM.Internal.NativeCompiler.undelimitValue`: named total frame parsers.
* `Turing.MultiTapeTM.Internal.NativeCompiler.takeDropUnary`, `.takeUnary`: retain the direct
  linear encoded-list prefix machine through the existing tidy normal form.

-/

public section

namespace Turing.MultiTapeTM.Internal.NativeCompiler

open Encodings Internal.DecoderWords Internal.FrameMachines

universe u v

/-- Retain a finite transducer followed by input rewind as a named tidy compiler. Every input bit
is read by the transducer and by the rewind; emitted bits are included in the transducer clock. -/
@[expose] def ofTransducer {Alpha Beta : Type*} {State : Type} [Fintype State]
    {f : Alpha → Beta} {encIn : Alpha ↪ List Bool} {encOut : Beta ↪ List Bool}
    (transducer : Transducer Bool State) (stateEncoding : State ↪ ℕ)
    (run_eq : ∀ input, transducer.run transducer.q₀ (encIn input) = encOut (f input)) :
    NativeCompiler f encIn encOut :=
  {
    tapeCount := 0
    State := (State × Option Bool × Bool) ⊕ RewindState
    table := transducer.toMachine.seq (MultiTapeMachine.rewindInput Bool)
    stateEncoding := sumStateEncoding (transducerMachineStateEncoding stateEncoding)
      rewindStateEncoding
    time := fun input => 4 * (encIn input).length + 8
    workspace := fun _ => 0
    computes := fun input => by
      rw [MultiTapeMachine.toTM_seq]
      have h := (transducer.computesInTimeAndSpace_toTM (encIn input))
        |>.computesTidily_seq_explicitRewind
      simpa only [Transducer.toTM, run_eq input] using h.mono (by omega) le_rfl
  }

/-- Prefix a fixed tag bit, streaming the input unchanged after the first transition. -/
def prefixBitT (tag : Bool) : Transducer Bool Bool where
  q₀ := false
  step
    | false, bit => (true, [tag, bit])
    | true, bit => (true, [bit])
  final
    | false => [tag]
    | true => []
  length_step_le state bit := by cases state <;> cases bit <;> simp
  length_final_le state := by cases state <;> simp

/-- The prefix transducer emits exactly the fixed tag followed by the input. -/
theorem prefixBitT_run (tag : Bool) (input : List Bool) :
    (prefixBitT tag).run (prefixBitT tag).q₀ input = tag :: input := by
  have copy : ∀ word : List Bool, (prefixBitT tag).run true word = word := by
    intro word
    induction word with
    | nil => rfl
    | cons bit word ih => exact congrArg (bit :: ·) ih
  cases input with
  | nil => rfl
  | cons bit input => exact congrArg (tag :: bit :: ·) (copy input)

/-- Retained constructor for the standard `some` tag. -/
@[expose] def optionSome {Alpha : Type*} (enc : Alpha ↪ List Bool) :
    NativeCompiler some enc (encSilentOption enc) :=
  ofTransducer (prefixBitT true) Universal.eBit fun input => by
    simp only [encSilentOption_some, prefixBitT_run]

/-- Drop the first bit of a raw word. -/
@[expose] def tailDecoder : NativeCompiler List.tail encBits encBits :=
  ofTransducer (headT (some false)) Universal.eBit headT_some_false_run

/-- Total Boolean decoder, returning `false` on empty input and the first symbol otherwise. -/
@[expose] def boolDecoder :
    NativeCompiler (fun input : List Bool => input.headD false) encBits encBool :=
  ofTransducer (headDefaultT false) Universal.eBit fun input =>
    headDefaultT_run false input

/-- Explicit encoding of the three frame-parser states. -/
@[expose] def frameStateEncoding : FrameState ↪ ℕ :=
  ⟨fun state => match state with | .marker => 0 | .bit => 1 | .done => 2,
    by intro a b h; cases a <;> cases b <;> simp_all⟩

/-- Explicit encoding of the direct unary take/drop kernel's eight control states. -/
@[expose] def takeDropUnaryStateEncoding : TakeDropUnary.State ↪ ℕ :=
  ⟨fun state => match state with
    | .skip => 0
    | .skipBit => 1
    | .copy => 2
    | .rewind => 3
    | .marker false => 4
    | .marker true => 5
    | .symbol false => 6
    | .symbol true => 7,
    by intro a b h; grind⟩

/-- Explicit encoding of the four control states used to clear a work tape and its shadow. -/
@[expose] def clearShadowedStateEncoding : ClearShadowedState ↪ ℕ :=
  ⟨fun state => match state with | .start => 0 | .left => 1 | .sweep => 2 | .home => 3,
    by intro a b h; cases a <;> cases b <;> simp_all⟩

/-- Constructive encoding of the recursively nested control used to clear a list of work tapes. -/
@[expose] def clearListStateEncoding : (count : ℕ) → ClearListState count ↪ ℕ
  | 0 => unitStateEncoding
  | count + 1 =>
      sumStateEncoding clearShadowedStateEncoding (clearListStateEncoding count)

/-- The first projection of the standard framed pair encoding, using the frame parser directly. -/
@[expose] def first {Alpha : Type u} {Beta : Type v}
    (encFirst : Alpha ↪ List Bool)
    (encSecond : Beta ↪ List Bool) :
    NativeCompiler Prod.fst (encProd encFirst encSecond) encFirst :=
  ofTransducer (readFrameT true) frameStateEncoding fun input => by
    change (readFrameT true).run .marker (encProd encFirst encSecond input) = encFirst input.1
    rw [readFrameT_run_true]
    exact undelimit_encProd encFirst encSecond input.1 input.2

/-- The second projection of the standard framed pair encoding, using the frame parser directly. -/
@[expose] def second {Alpha : Type u} {Beta : Type v}
    (encFirst : Alpha ↪ List Bool)
    (encSecond : Beta ↪ List Bool) :
    NativeCompiler Prod.snd (encProd encFirst encSecond) encSecond :=
  ofTransducer (readFrameT false) frameStateEncoding fun input => by
    change (readFrameT false).run .marker (encProd encFirst encSecond input) = encSecond input.2
    rw [readFrameT_run_false]
    exact dropDelimited_encProd encFirst encSecond input.1 input.2

/-- Total unary decoder: every input symbol contributes one unary output symbol. -/
@[expose] def unaryDecoder :
    NativeCompiler List.length encBits encUnary :=
  ofTransducer unaryLengthT unitStateEncoding fun input => by
    change unaryLengthT.run () input = List.replicate input.length true
    exact unaryLengthT_run input

/-- Read the standard option constructor tag with one-bit Boolean output. -/
@[expose] def optionIsSomeBool {Alpha : Type*} (enc : Alpha ↪ List Bool) :
    NativeCompiler Option.isSome (encSilentOption enc) encBool :=
  (boolDecoder.ofInputEq (fun value => encSilentOption enc value) fun _ => rfl).ofOutputEq
    fun value => by cases value <;> rfl

/-- Convert the one-bit Boolean encoding to the branch-test encoding: false becomes the empty
word and true becomes `[true]`. Branching consumers must charge this retained conversion rather
than interpreting `encBool` as `encTest`. -/
def boolToTestT : Transducer Bool Unit where
  q₀ := ()
  step _ bit := ((), if bit then [true] else [])
  final _ := []
  length_step_le _ bit := by cases bit <;> simp
  length_final_le _ := by simp

/-- The true-filter transducer realizes the empty/nonempty test encoding on one-bit Booleans. -/
theorem boolToTestT_run (input : Bool) :
    boolToTestT.run boolToTestT.q₀ (encBool input) = encTest input := by
  cases input <;> rfl

/-- Retained conversion from one-bit Booleans to empty/nonempty branch tests. -/
@[expose] def boolToTest : NativeCompiler id encBool encTest :=
  ofTransducer boolToTestT unitStateEncoding boolToTestT_run

/-- Read the standard option constructor tag in the empty/nonempty branch encoding. -/
@[expose] def optionIsSomeTest {Alpha : Type*} (enc : Alpha ↪ List Bool) :
    NativeCompiler Option.isSome (encSilentOption enc) encTest :=
  boolToTest.comp (optionIsSomeBool enc)

/-- Total first-frame decoder, including the existing incomplete-frame behavior. -/
@[expose] def undelimitDecoder : NativeCompiler undelimit encBits encBits :=
  ofTransducer (readFrameT true) frameStateEncoding readFrameT_run_true

/-- Remove the frame around a typed encoded value. This retains the same parser as
`undelimitDecoder`, with no semantic decoding step. -/
@[expose] def undelimitValue {Alpha : Type*} (enc : Alpha ↪ List Bool) :
    NativeCompiler id (encDelimited enc) enc :=
  ofTransducer (readFrameT true) frameStateEncoding fun input => by
    change (readFrameT true).run .marker (encDelimited enc input) = enc input
    rw [readFrameT_run_true]
    exact undelimit_delimit (enc input)

/-- Retain the direct encoded-list take/drop kernel through its existing tidy normal form. The
clock and workspace expose both the kernel bound and the exact normal-form overhead. -/
@[expose] def takeDropUnary {Alpha : Type*} (keep : Bool)
    (enc : Alpha ↪ List Bool) :
    NativeCompiler
      (fun input : List Alpha × ℕ => if keep then input.1.take input.2 else input.1.drop input.2)
      (encProd (encList enc) encUnary) (encList enc) :=
  let clearCount := (List.finRange 1).length
  let CompilerState :=
    ((Option TakeDropUnary.State ⊕ ClearListState clearCount) ⊕ RewindState)
  { tapeCount := 1 + 1
    State := CompilerState
    table := (TakeDropUnary.toMachine keep).tidy false true
    stateEncoding := sumStateEncoding
      (sumStateEncoding (optionStateEncoding takeDropUnaryStateEncoding)
        (clearListStateEncoding clearCount))
      rewindStateEncoding
    time := fun input =>
      2 * (3 * (encProd (encList enc) encUnary input).length + 2) +
        3 * (input.2 + 2) + 2 * 1 + 4
    workspace := fun input =>
      2 * (input.2 + 2) + 2 * 1 * (3 * (input.2 + 2) + 2 * 1 + 3)
    computes := fun input => by
      have h := TakeDropUnary.computesInTimeAndSpace_toTM keep
        (encList enc input.1) input.2
      have htidy :=
        MultiTapeMachine.ComputesInTimeAndSpace.computesTidily_tidy
          (machine := TakeDropUnary.toMachine keep) (m₀ := false) (m₁ := true)
          (by decide) h
      simpa only [TakeDropUnary.toTM, encProd_apply, encUnary_apply,
        TakeDropUnary.stream_encList] using htidy }

/-- Retained linear-time prefix of an encoded list at a unary count. -/
@[expose] def takeUnary {Alpha : Type*} (enc : Alpha ↪ List Bool) :
    NativeCompiler (fun input : List Alpha × ℕ => input.1.take input.2)
      (encProd (encList enc) encUnary) (encList enc) :=
  takeDropUnary true enc

end Turing.MultiTapeTM.Internal.NativeCompiler
