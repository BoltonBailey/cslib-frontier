/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.StreamFold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NativeCompiler.Sum

/-!
# Named native binary-indexed list access

This module retains a single-pass scan of a standard framed list with a binary countdown. The
scan keeps the remaining binary index and an optional selected value, processes every encoded
occurrence, and returns an explicit default when the index is out of range.

## Main definitions

* `Turing.MultiTapeTM.Internal.NativeCompiler.listGetDNatCompiler`: total binary-indexed lookup.
* `Turing.MultiTapeTM.Internal.NativeCompiler.listGet?NatCompiler`: optional binary-indexed lookup.
* `Turing.MultiTapeTM.Internal.NativeCompiler.listGetNatStreamCompiler`: the retained scan before
  input marshalling.

## Main results

* `Turing.MultiTapeTM.Internal.NativeCompiler.time_listGetDNatCompiler`: separates marshalling,
  scan, intermediate-copy and composition costs.
* `Turing.MultiTapeTM.Internal.NativeCompiler.listBits_le_time_listGetDNatCompiler`: every framed
  list occurrence is charged by the complete lookup clock.
-/

public section

namespace Turing.MultiTapeTM.Internal.NativeCompiler

universe u

variable {Value : Type u}

/-- State for binary-indexed access: the remaining index and an optional prior selection. -/
abbrev ListGetNatState (Value : Type u) := ℕ × Option Value

/-- Advance the binary countdown, retaining the first value selected at remaining index zero. -/
@[expose] def listGetNatNext : ListGetNatState Value × Value → ListGetNatState Value
  | ((remaining, selected), value) =>
      if selected.isSome then (remaining, selected)
      else if remaining = 0 then (0, some value) else (remaining - 1, none)

/-- Return a selected value, or the explicit default if the index was out of range. -/
@[expose] def listGetNatFinish (default : Value) (state : ListGetNatState Value) : Value :=
  state.2.getD default

private theorem foldl_listGetNatNext_found (remaining : ℕ) (value : Value)
    (list : List Value) :
    list.foldl (fun state element => listGetNatNext (state, element))
      (remaining, some value) = (remaining, some value) := by
  induction list with
  | nil => rfl
  | cons element list ih => exact ih

private theorem listGetNatFinish_foldl (default : Value) (index : ℕ) : ∀ list : List Value,
    listGetNatFinish default
      (list.foldl (fun state element => listGetNatNext (state, element)) (index, none)) =
      list.getD index default
  | [] => by simp [listGetNatFinish]
  | element :: list => by
      cases index with
      | zero =>
          rw [List.foldl_cons]
          exact congrArg (listGetNatFinish default) (foldl_listGetNatNext_found 0 element list)
      | succ index =>
          simpa [listGetNatNext, listGetNatFinish] using
            listGetNatFinish_foldl default index list

/-- The completed countdown scan implements total list access. -/
theorem listGetNatFinish_streamState (default : Value) (list : List Value) (index : ℕ) :
    listGetNatFinish default
        (streamState (index, none) listGetNatNext list list.length) =
      list.getD index default := by
  simpa [streamState] using listGetNatFinish_foldl default index list

private theorem listGetNatOption_foldl (index : ℕ) : ∀ list : List Value,
    (list.foldl (fun state element => listGetNatNext (state, element)) (index, none)).2 =
      list[index]?
  | [] => rfl
  | element :: list => by
      cases index with
      | zero =>
          rw [List.foldl_cons]
          exact congrArg Prod.snd (foldl_listGetNatNext_found 0 element list)
      | succ index => simpa [listGetNatNext] using listGetNatOption_foldl index list

/-- The completed countdown scan also implements optional list access without a sentinel. -/
theorem listGetNatOption_streamState (list : List Value) (index : ℕ) :
    (streamState (index, none) listGetNatNext list list.length).2 = list[index]? := by
  simpa [streamState] using listGetNatOption_foldl index list

/-- Retained per-occurrence state callback for binary-indexed list access. -/
@[expose] def listGetNatNextCompiler (encValue : Value ↪ List Bool) :
    NativeCompiler listGetNatNext
      (encProd (encProd encNat (encSilentOption encValue)) encValue)
      (encProd encNat (encSilentOption encValue)) :=
  let encState := encProd encNat (encSilentOption encValue)
  let encInput := encProd encState encValue
  let state := first encState encValue
  let element := second encState encValue
  let remaining := (first encNat (encSilentOption encValue)).comp state
  let selected := (second encNat (encSilentOption encValue)).comp state
  let alreadySelected := (optionIsSomeTest encValue).comp selected
  let atIndex := natIsZeroTest.comp remaining
  let select := (const encInput encNat 0).pair ((optionSome encValue).comp element)
  let decrement := (natPred.comp remaining).pair
    (const encInput (encSilentOption encValue) none)
  (ite alreadySelected state (ite atIndex select decrement)).ofOutputEq
    fun input => by
      rcases input with ⟨⟨remaining, selected⟩, element⟩
      cases selected <;> cases remaining <;> simp [listGetNatNext, encState]

/-- A list scan emits no per-occurrence output; selection remains in the stream state. -/
@[expose] def listGetNatEmitCompiler (encValue : Value ↪ List Bool) :
    NativeCompiler (Function.const (ListGetNatState Value × Value) ())
      (encProd (encProd encNat (encSilentOption encValue)) encValue) encUnit :=
  const (encProd (encProd encNat (encSilentOption encValue)) encValue) encUnit ()

/-- Retained final selection/default callback. -/
@[expose] def listGetNatFinishCompiler (default : Value)
    (encValue : Value ↪ List Bool) :
    NativeCompiler (listGetNatFinish default) (encProd encNat (encSilentOption encValue))
      encValue :=
  (optionGetD default encValue).comp (second encNat (encSilentOption encValue))

/-- Retained final optional selection callback, with `none` marking an out-of-range index. -/
@[expose] def listGetNatOptionFinishCompiler
    (encValue : Value ↪ List Bool) :
    NativeCompiler Prod.snd (encProd encNat (encSilentOption encValue))
      (encSilentOption encValue) :=
  second encNat (encSilentOption encValue)

/-- Explicit peak lifted-callback workspace over the actual list scan. -/
@[expose] def listGetNatSMax (default : Value)
    (encValue : Value ↪ List Bool) (input : ListGetNatState Value × List Value) : ℕ :=
  let nextCompiler := listGetNatNextCompiler encValue
  let emitCompiler := listGetNatEmitCompiler encValue
  let finishCompiler := listGetNatFinishCompiler default encValue
  let K := streamFoldPairTapeCount nextCompiler emitCompiler finishCompiler
  (Finset.range input.2.length).sup fun j =>
    if hj : j < input.2.length then
      let pair := (streamState input.1 listGetNatNext input.2 j, input.2[j])
      inputFromWordWorkspace K emitCompiler pair +
        onWordsWorkspace K (streamFramedNext nextCompiler) pair
    else 0

/-- Explicit peak lifted-callback workspace for optional binary-indexed access. -/
@[expose] def listGetNatOptionSMax
    (encValue : Value ↪ List Bool) (input : ListGetNatState Value × List Value) : ℕ :=
  let nextCompiler := listGetNatNextCompiler encValue
  let emitCompiler := listGetNatEmitCompiler encValue
  let finishCompiler := listGetNatOptionFinishCompiler encValue
  let K := streamFoldPairTapeCount nextCompiler emitCompiler finishCompiler
  (Finset.range input.2.length).sup fun j =>
    if hj : j < input.2.length then
      let pair := (streamState input.1 listGetNatNext input.2 j, input.2[j])
      inputFromWordWorkspace K emitCompiler pair +
        onWordsWorkspace K (streamFramedNext nextCompiler) pair
    else 0

/-- Explicit peak encoded state/element length over the actual list scan. -/
@[expose] def listGetNatLMax (encValue : Value ↪ List Bool)
    (input : ListGetNatState Value × List Value) : ℕ :=
  max
    ((Finset.range (input.2.length + 1)).sup fun j =>
      if hj : j ≤ input.2.length then
        ((encProd encNat (encSilentOption encValue))
          (streamState input.1 listGetNatNext input.2 j)).length
      else 0)
    ((Finset.range input.2.length).sup fun j =>
      if hj : j < input.2.length then (encValue input.2[j]).length else 0)

/-- Retained binary-countdown scan before list/index input marshalling. -/
@[expose] def listGetNatStreamCompiler (default : Value)
    (encValue : Value ↪ List Bool) :
    NativeCompiler
      (fun input : ListGetNatState Value × List Value =>
        listGetNatFinish default
          (streamState input.1 listGetNatNext input.2 input.2.length))
      (encProd (encProd encNat (encSilentOption encValue)) (encList encValue)) encValue :=
  let nextCompiler := listGetNatNextCompiler encValue
  let emitCompiler := listGetNatEmitCompiler encValue
  let finishCompiler := listGetNatFinishCompiler default encValue
  streamFoldPair nextCompiler emitCompiler finishCompiler
    (fun _ => by simp only [encUnit_apply, streamEmit_const_nil, List.nil_append])
    (listGetNatSMax default encValue) (listGetNatLMax encValue)
    (fun _ j hj =>
      Finset.le_sup_of_le (Finset.mem_range.mpr hj) (by simp only [hj, dite_true]; rfl))
    (fun _ j hj => le_max_of_le_left <|
      Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) (by simp [hj]))
    (fun _ j hj =>
      le_max_of_le_right (Finset.le_sup_of_le (Finset.mem_range.mpr hj) (by simp [hj])))

/-- Retained binary-countdown scan returning `none` exactly for an out-of-range index. -/
@[expose] def listGetNatOptionStreamCompiler
    (encValue : Value ↪ List Bool) :
    NativeCompiler
      (fun input : ListGetNatState Value × List Value =>
        (streamState input.1 listGetNatNext input.2 input.2.length).2)
      (encProd (encProd encNat (encSilentOption encValue)) (encList encValue))
      (encSilentOption encValue) :=
  let nextCompiler := listGetNatNextCompiler encValue
  let emitCompiler := listGetNatEmitCompiler encValue
  let finishCompiler := listGetNatOptionFinishCompiler encValue
  streamFoldPair nextCompiler emitCompiler finishCompiler
    (fun _ => by simp only [encUnit_apply, streamEmit_const_nil, List.nil_append])
    (listGetNatOptionSMax encValue) (listGetNatLMax encValue)
    (fun _ j hj =>
      Finset.le_sup_of_le (Finset.mem_range.mpr hj) (by simp only [hj, dite_true]; rfl))
    (fun _ j hj => le_max_of_le_left <|
      Finset.le_sup_of_le (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) (by simp [hj]))
    (fun _ j hj =>
      le_max_of_le_right (Finset.le_sup_of_le (Finset.mem_range.mpr hj) (by simp [hj])))

/-- Retained marshalling from `(list, binary index)` to countdown stream state. -/
@[expose] def listGetNatMarshalCompiler (encValue : Value ↪ List Bool) :
    NativeCompiler (fun input : List Value × ℕ => ((input.2, none), input.1))
      (encProd (encList encValue) encNat)
      (encProd (encProd encNat (encSilentOption encValue)) (encList encValue)) :=
  let encInput := encProd (encList encValue) encNat
  let list := first (encList encValue) encNat
  let index := second (encList encValue) encNat
  (index.pair (const encInput (encSilentOption encValue) none)).pair list

/-- Optional binary-indexed standard-list access, including marshalling and every scanned entry. -/
@[expose] def listGet?NatCompiler (encValue : Value ↪ List Bool) :
    NativeCompiler (fun input : List Value × ℕ => input.1[input.2]?)
      (encProd (encList encValue) encNat) (encSilentOption encValue) :=
  ((listGetNatOptionStreamCompiler encValue).comp
    (listGetNatMarshalCompiler encValue)).ofOutputEq fun input =>
      congrArg (encSilentOption encValue) (listGetNatOption_streamState input.1 input.2).symm

/-- Total binary-indexed standard-list access, including marshalling and every scanned entry. -/
@[expose] def listGetDNatCompiler (default : Value)
    (encValue : Value ↪ List Bool) :
    NativeCompiler (fun input : List Value × ℕ => input.1.getD input.2 default)
      (encProd (encList encValue) encNat) encValue :=
  ((listGetNatStreamCompiler default encValue).comp
    (listGetNatMarshalCompiler encValue)).ofOutputEq fun input =>
      congrArg encValue (listGetNatFinish_streamState default input.1 input.2).symm

/-- The complete lookup clock separates marshalling, scan, intermediate-copy and composition
costs. -/
theorem time_listGetDNatCompiler (default : Value) (encValue : Value ↪ List Bool)
    (input : List Value × ℕ) :
    (listGetDNatCompiler default encValue).time input =
      (listGetNatMarshalCompiler encValue).time input +
        (listGetNatStreamCompiler default encValue).time ((input.2, none), input.1) +
        4 * ((encProd (encProd encNat (encSilentOption encValue)) (encList encValue))
          ((input.2, none), input.1)).length + 9 :=
  rfl

/-- Every encoded list occurrence is charged by the binary-indexed scan. -/
theorem listBits_le_time_listGetNatStreamCompiler (default : Value)
    (encValue : Value ↪ List Bool) (input : ListGetNatState Value × List Value) :
    (encList encValue input.2).length ≤
      (listGetNatStreamCompiler default encValue).time input := by
  change (encList encValue input.2).length ≤
    streamFoldPairTime (listGetNatNextCompiler encValue) (listGetNatEmitCompiler encValue)
      (listGetNatFinishCompiler default encValue) input
  simp only [streamFoldPairTime]
  omega

/-- Every encoded list occurrence is also charged by the complete marshalled lookup. -/
theorem listBits_le_time_listGetDNatCompiler (default : Value)
    (encValue : Value ↪ List Bool) (input : List Value × ℕ) :
    (encList encValue input.1).length ≤ (listGetDNatCompiler default encValue).time input := by
  rw [time_listGetDNatCompiler]
  have h : (encList encValue input.1).length ≤
      (listGetNatStreamCompiler default encValue).time ((input.2, none), input.1) := by
    simpa only using listBits_le_time_listGetNatStreamCompiler default encValue
      ((input.2, none), input.1)
  omega

end Turing.MultiTapeTM.Internal.NativeCompiler
