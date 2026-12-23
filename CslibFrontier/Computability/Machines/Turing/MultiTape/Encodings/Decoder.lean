/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelTransducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts

/-!
# Total decoders

A decoder for an encoding `enc : α ↪ List Bool` (`Turing.MultiTapeTM.Decoder`) is a function on
all words that inverts `enc` on its image and is computable within independent fixed degrees.
On a malformed word it still returns a value, whose encoding has polynomial length.

Decoders are built along the structure of an encoding: unary numbers by their length, binary
numbers by reading their digits up to the last `true` (`Turing.MultiTapeTM.ofBits`), Booleans by
their first symbol, options by testing for the empty word, pairs by reading the framed first
component (`Cslib.Encoding.undelimit`) and what follows it (`Cslib.Encoding.dropDelimited`),
and lists by splitting a word into framed words (`Turing.MultiTapeTM.frames`) and decoding each. The
splitting is done by a finite-state transducer that closes a final incomplete frame, so that every
word yields a valid encoded list, and the framed words of an encoded list are its encoded elements.

## Main definitions

* `Turing.MultiTapeTM.frames`: the framed words one after another in a word.
* `Turing.MultiTapeTM.ofBits`: binary digits, least significant first, read as a number.
* `Turing.MultiTapeTM.Decoder`: total decoders with plain certificates of independent fixed degrees.
* `Turing.MultiTapeTM.Decoder.bits`, `.unary`, `.nat`, `.bool`, `.option`, `.pair`, `.sum`, `.list`,
  `.map`: decoders of bit strings, unary and binary numbers, Booleans, options, pairs, sums and
  lists, and transport along an equivalence of encodings.

## Main results

* `Turing.MultiTapeTM.frames_encList`, `Turing.MultiTapeTM.encList_eq_encList_bits_map`: the framed
  words of an encoded list are its encoded elements, and `encList enc l` is `encList encBits` of
  `l.map enc`.
* `Turing.MultiTapeTM.computableInDegree_frames`,
  `Turing.MultiTapeTM.computableInPolyTime_frames`: splitting into framed words is linear and
  computable in polynomial time.
* `Turing.MultiTapeTM.bits_ofBits`: the binary digits of a word read as a number are the word up
  to its last `true`.
-/

@[expose] public section

namespace Turing.MultiTapeTM

/-! ### Framed words one after another -/

/-- Dropping a frame does not lengthen a word. -/
theorem length_dropDelimited_le : ∀ w : List Bool, (dropDelimited w).length ≤ w.length
  | [] | [true] => by simp
  | false :: w => by simp
  | true :: b :: w => by
    have := length_dropDelimited_le w
    simp; omega

/-- Dropping a frame shortens a nonempty word. -/
theorem length_dropDelimited_lt : ∀ {w : List Bool}, w ≠ [] → (dropDelimited w).length < w.length
  | [true], _ => by simp
  | false :: w, _ => by simp
  | true :: b :: w, _ => by
    have := length_dropDelimited_le w
    simp; omega

/-- The words framed one after another in `w`. A final incomplete frame is closed. -/
def frames (w : List Bool) : List (List Bool) :=
  if _h : w = [] then [] else undelimit w :: frames (dropDelimited w)
termination_by w.length
decreasing_by exact length_dropDelimited_lt (by assumption)

@[simp] theorem frames_nil : frames [] = [] := by
  rw [frames]
  simp

theorem frames_of_ne_nil {w : List Bool} (h : w ≠ []) :
    frames w = undelimit w :: frames (dropDelimited w) := by
  rw [frames]
  simp [h]

/-- A framed word followed by another word. -/
theorem frames_delimit_append (u v : List Bool) : frames (delimit u ++ v) = u :: frames v := by
  rw [frames_of_ne_nil (by simp [delimit]), undelimit_delimit_append, dropDelimited_delimit_append]

/-- **The framed words of an encoded list are its encoded elements.** -/
theorem frames_encList {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    frames (encList enc l) = l.map enc := by
  induction l with
  | nil => exact frames_nil
  | cons a l ih =>
    rw [encList_cons, frames_delimit_append, ih, List.map_cons]

/-- `encList enc l` is `encList encBits (l.map enc)`. -/
theorem encList_eq_encList_bits_map {α : Type*} (enc : α ↪ List Bool) (l : List α) :
    encList enc l = encList encBits (l.map enc) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- The states of the transducer splitting a word into framed words: between frames, inside a
frame after a marker, and inside a frame after a symbol. -/
inductive FramesState
  | between | marker | symbol
  deriving DecidableEq

instance : Finite FramesState :=
  Finite.of_surjective (fun i : Fin 3 => [FramesState.between, .marker, .symbol][i]) fun q => by
    cases q
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- Constructive enumeration of the three list-frame parser states. -/
instance : Fintype FramesState :=
  ⟨{FramesState.between, .marker, .symbol}, fun state => by cases state <;> simp⟩

/-- Splits a word into framed words, closing a final incomplete frame. -/
@[simps q₀ step final]
def framesT : Transducer Bool FramesState where
  q₀ := .between
  step
    | .between, true => (.marker, [])
    | .between, false => (.between, [false])
    | .marker, b => (.symbol, [true, b])
    | .symbol, true => (.marker, [])
    | .symbol, false => (.between, [false])
  final
    | .between => []
    | _ => [false]
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le q := by cases q <;> simp

/-- Inside a frame, the transducer completes the frame at the start of its input and continues
with what follows. -/
theorem framesT_run_symbol : ∀ v : List Bool, framesT.run .symbol v =
    delimit (undelimit v) ++ framesT.run .between (dropDelimited v)
  | [] => rfl
  | [true] => rfl
  | false :: v => by simp
  | true :: b :: v => by
    simp only [Transducer.run_cons, framesT_step, List.nil_append,
      undelimit_true_cons_cons, dropDelimited_true_cons_cons, delimit_cons, List.cons_append,
      framesT_run_symbol v]

/-- **The transducer emits the encoded list of framed words.** -/
theorem framesT_run (w : List Bool) :
    framesT.run .between w = encList encBits (frames w) := by
  induction w using frames.induct with
  | case1 => rw [frames_nil]; rfl
  | case2 w h ih =>
    rw [frames_of_ne_nil h, encList_cons, ← ih]
    rcases w with _ | ⟨_ | _, v⟩
    · exact absurd rfl h
    · simp
    · rcases v with _ | ⟨b, v⟩
      · rfl
      · simp only [Transducer.run_cons, framesT_step, List.nil_append, framesT_run_symbol v,
          undelimit_true_cons_cons, dropDelimited_true_cons_cons, delimit_cons, List.cons_append,
          encBits_apply]

/-- **Splitting a word into framed words is linear.** -/
theorem computableInDegree_frames :
    ComputableInDegree frames encBits (encList encBits) 1 1 := by
  have htm (w : List Bool) := framesT.computesInTimeAndSpace_toTM w
  refine ⟨⟨fun w => 2 * w.length + 3, fun _ => 0,
    ⟨3, fun _ => by simp only [pow_one, encBits_apply]; omega⟩,
    DegreeBounded.const 0, 0, _, inferInstance, framesT.toTM, fun w => ?_⟩,
    ⟨3, fun w => ?_⟩⟩
  · simpa only [show framesT.q₀ = .between from rfl, framesT_run, encBits_apply] using htm w
  · have hlen := (htm w).length_output_le
    simpa only [show framesT.q₀ = .between from rfl, framesT_run, encBits_apply,
        pow_one] using hlen.trans
        (by omega : 2 * w.length + 3 ≤ 3 * (w.length + 1))

/-- Splitting a word into its framed words is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_frames :
    ComputableInPolyTime frames encBits (encList encBits) :=
  computableInDegree_frames.computableInPolyTime

/-! ### Decoders -/

namespace Decoder

variable {α β : Type} {enc : α ↪ List Bool} {enc' : β ↪ List Bool}

/-- Lists are decoded element by element from the framed words of a word. -/
def list (D : Decoder enc) : Decoder (encList enc) where
  decode w := (frames w).map D.decode
  decode_enc l := by
    rw [frames_encList, List.map_map]
    conv_rhs => rw [← List.map_id l]
    exact List.map_congr_left fun a _ => D.decode_enc a
  computable := by
    obtain ⟨d, e, h⟩ := D.computable
    exact ((ComputableInPolyTime.map h.computableInPolyTime).comp
      computableInDegree_frames.computableInPolyTime).exists_degree


end Decoder

end Turing.MultiTapeTM
