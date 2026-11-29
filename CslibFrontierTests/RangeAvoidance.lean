/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

import CslibFrontier.Computability.Complexity.Classes.RangeAvoidance

/-! Concrete clients for `TFSigma2P`, `RangeAvoidance`, and `APEPP`. -/

namespace CslibFrontierTests.RangeAvoidance

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-! ### `TFΣ₂^P` basics and witness-length convention -/

/-- A trivial relation accepting *any* bit string (of unbounded length) still belongs to
`TFSigma2P`: the empty word witnesses the short-solution guarantee, illustrating that `TFSigma2P`
follows Korten's Definition 1 without bounding all accepted witnesses. -/
private def anyWordRel (_ : List Bool) (_ : List Bool) : Prop := True

private theorem anyWordRel_mem_TFSigma2P : anyWordRel ∈ TFSigma2P encBits :=
  ⟨0, fun _ => ⟨[], by simp, trivial⟩, fun _ => true, ComputableInPolyTime.const true,
    fun _ _ => by simp [anyWordRel]⟩

example : IsTotalSearch anyWordRel :=
  TFSigma2P.isTotalSearch anyWordRel_mem_TFSigma2P

/-- Every `TFNP` relation embeds into `TFΣ₂^P`. -/
private def emptyRel (_ : List Bool) (w : List Bool) : Prop := w = []

private theorem emptyRel_mem_TFNP : emptyRel ∈ TFNP encBits :=
  ⟨⟨⟨0, fun _ w h => by simp [emptyRel] at h; simp [h]⟩, fun x => x.2.isEmpty, by fun_prop,
    fun _ w => by simp [emptyRel]⟩, fun _ => ⟨[], rfl⟩⟩

example : emptyRel ∈ TFSigma2P encBits :=
  TFNP_subset_TFSigma2P emptyRel_mem_TFNP

/-! ### Circuit-contract negative regressions on mismatched codes -/

/-- An empty output list with declared `outputLen = 2` violates the circuit contract and is
rejected as an invalid `RangeAvoidanceData` record. -/
example : ¬(RangeAvoidanceData.mk 1 2 ([], [])).IsValid := by
  intro ⟨_, hcode⟩
  rw [Circuit.isSome_ofCode_iff] at hcode
  simp at hcode

/-- A circuit code with only one output wire for declared `outputLen = 2` is rejected. -/
example : ¬(RangeAvoidanceData.mk 1 2 ([], [0])).IsValid := by
  intro ⟨_, hcode⟩
  rw [Circuit.isSome_ofCode_iff] at hcode
  simp at hcode

/-- A circuit code referencing an out-of-range output wire is rejected. -/
example : ¬(RangeAvoidanceData.mk 1 2 ([], [0, 2])).IsValid := by
  intro ⟨_, hcode⟩
  rw [Circuit.isSome_ofCode_iff] at hcode
  have hlt := hcode.2.2 2 (by simp)
  simp at hlt

/-- A non-stretching circuit (`inputLen = outputLen = 2`) is rejected. -/
example : ¬(RangeAvoidanceData.mk 2 2 ([], [0, 1])).IsValid := by
  intro ⟨hstretch, _⟩
  simp at hstretch

/-! ### Concrete stretching De Morgan circuit (`1` input, `2` outputs) -/

/-- The stretching circuit `x ↦ (x, ¬x)` from `{0, 1} ^ 1` to `{0, 1} ^ 2`. Its range is
`{[false, true], [true, false]}`, so `[false, false]` and `[true, true]` are valid range-avoidance
solutions while `[false, true]` and `[true, false]` are rejected. -/
private def idNotCircuit : Circuit signature 1 2 :=
  ⟨Program.empty.gate ⟨Op.not, ![Wire.input 0]⟩, ![Wire.input 0, Wire.gate 0]⟩

private def idNotInstance : RangeAvoidanceInstance :=
  RangeAvoidanceInstance.ofCircuit (by decide : 1 < 2) idNotCircuit

private theorem idNotCircuit_eval (x : Fin 1 → Bool) :
    List.ofFn (idNotCircuit.eval interpretation x) = [x 0, !x 0] := by
  cases hx : x 0 <;>
    have hxeq : x = ![x 0] := funext fun i => by fin_cases i; rfl
  · rw [hxeq, hx]; decide
  · rw [hxeq, hx]; decide

/-- `[false, false]` is outside the range of `x ↦ (x, ¬x)` and is accepted. -/
example : RangeAvoidance idNotInstance [false, false] := by
  rw [idNotInstance, RangeAvoidance_ofCircuit_iff]
  refine ⟨rfl, fun x h => ?_⟩
  rw [idNotCircuit_eval] at h
  cases hx : x 0 <;> simp [hx] at h

/-- `[true, true]` is also outside the range of `x ↦ (x, ¬x)` and is accepted. -/
example : RangeAvoidance idNotInstance [true, true] := by
  rw [idNotInstance, RangeAvoidance_ofCircuit_iff]
  refine ⟨rfl, fun x h => ?_⟩
  rw [idNotCircuit_eval] at h
  cases hx : x 0 <;> simp [hx] at h

/-- `[false, true]` lies in the range of `x ↦ (x, ¬x)` (at `x = ![false]`) and is rejected. -/
example : ¬RangeAvoidance idNotInstance [false, true] := by
  rw [idNotInstance, RangeAvoidance_ofCircuit_iff]
  rintro ⟨-, h⟩
  exact h ![false] (by rw [idNotCircuit_eval]; rfl)

/-- `[true, false]` lies in the range of `x ↦ (x, ¬x)` (at `x = ![true]`) and is rejected. -/
example : ¬RangeAvoidance idNotInstance [true, false] := by
  rw [idNotInstance, RangeAvoidance_ofCircuit_iff]
  rintro ⟨-, h⟩
  exact h ![true] (by rw [idNotCircuit_eval]; rfl)

/-- Wrong-length words are rejected. -/
example : ¬RangeAvoidance idNotInstance [false] := by
  rw [idNotInstance, RangeAvoidance_ofCircuit_iff]
  rintro ⟨hlen, -⟩
  simp at hlen

/-! ### Library-level membership and completeness checks -/

example : IsTotalSearch RangeAvoidance := isTotalSearch_RangeAvoidance
example : RangeAvoidance ∈ TFSigma2P encRangeAvoidance := RangeAvoidance_mem_TFSigma2P
example : RangeAvoidance ∈ APEPP encRangeAvoidance := RangeAvoidance_mem_APEPP
example : SearchComplete @APEPP encRangeAvoidance RangeAvoidance :=
  RangeAvoidance_searchComplete_APEPP

end CslibFrontierTests.RangeAvoidance
