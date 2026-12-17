/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

import CslibFrontier.Computability.Complexity.Classes.RangeAvoidance.Uniform

/-! Concrete clients for `TFSigma2P`, `RangeAvoidance`, `APEPP`, and uniform stretching-family
compilation. -/

namespace CslibFrontierTests.RangeAvoidance

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Turing.MultiTapeTM

/-! ### `TFΣ₂^P` polynomial balance, positive witnesses, and `TFNP` consistency -/

/-- A trivial relation accepting *any* bit string of unbounded length is not polynomially balanced,
and is therefore excluded from `TFSigma2P` and `APEPP`. -/
private def anyWordRel (_ : List Bool) (_ : List Bool) : Prop := True

private theorem anyWordRel_notMem_TFSigma2P : anyWordRel ∉ TFSigma2P encBits := by
  intro h
  obtain ⟨p, hp⟩ := polyBalanced_searchGraph_iff.1 (TFSigma2P.polyBalanced h)
  have hlen := hp [] (List.replicate (p.eval 0 + 1) false) trivial
  simp at hlen

example : anyWordRel ∉ TFSigma2P encBits :=
  anyWordRel_notMem_TFSigma2P

example : anyWordRel ∉ APEPP encBits :=
  fun h => anyWordRel_notMem_TFSigma2P (APEPP_subset_TFSigma2P h)

/-- A polynomially balanced relation accepting every bit string of length at most the input length
belongs to `TFSigma2P` and collapses to `TFNP` because its graph lies in `P`. -/
private def boundedLenRel (x w : List Bool) : Prop := w.length ≤ x.length

private theorem boundedLenRel_mem_TFSigma2P : boundedLenRel ∈ TFSigma2P encBits :=
  mem_TFSigma2P_iff_exists_bounded.2
    ⟨Polynomial.X, fun _ => ⟨[], by simp [boundedLenRel]⟩,
      fun _ => true, ComputableInPolyTime.const true, fun _ _ => by simp [boundedLenRel]⟩

example : boundedLenRel ∈ TFSigma2P encBits :=
  boundedLenRel_mem_TFSigma2P

example : IsTotalSearch boundedLenRel :=
  TFSigma2P.isTotalSearch boundedLenRel_mem_TFSigma2P

example : boundedLenRel ∈ TFNP encBits :=
  TFSigma2P.mem_TFNP_of_searchGraph_mem_P boundedLenRel_mem_TFSigma2P
    ⟨fun p : List Bool × List Bool => decide (p.2.length ≤ p.1.length), by fun_prop,
      fun _ => by simp [boundedLenRel]⟩

/-- Every `TFNP` relation embeds into `TFΣ₂^P`. -/
private def emptyRel (_ : List Bool) (w : List Bool) : Prop := w = []

private theorem emptyRel_mem_TFNP : emptyRel ∈ TFNP encBits :=
  ⟨mem_FNP.2 ⟨⟨0, fun _ w h => by simp [emptyRel] at h; simp [h]⟩, fun x => x.2.isEmpty,
    by fun_prop, fun _ w => by simp [emptyRel]⟩, fun _ => ⟨[], rfl⟩⟩

example : emptyRel ∈ TFSigma2P encBits :=
  TFNP_subset_TFSigma2P emptyRel_mem_TFNP

/-- The admitted instance predicate `RangeAvoidanceData.IsValid` is decidable in `P`. -/
example : {d : RangeAvoidanceData | d.IsValid} ∈ P encRangeAvoidanceData :=
  RangeAvoidanceData.setOf_isValid_mem_P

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

example : RangeAvoidance ∈ TFSigma2P encRangeAvoidance := RangeAvoidance_mem_TFSigma2P
example : RangeAvoidance ∈ APEPP encRangeAvoidance := RangeAvoidance_mem_APEPP
example : SearchComplete @APEPP encRangeAvoidance RangeAvoidance :=
  RangeAvoidance_searchComplete_APEPP

/-- The relation from #11506: it always accepts the empty word, and accepts `[true]` exactly at
the instances satisfying an arbitrary predicate `U`. -/
private def emptyOr (U : ℕ → Prop) (a : ℕ) (w : List Bool) : Prop :=
  w = [] ∨ (w = [true] ∧ U a)

/-- `emptyOr U` search-reduces to `RangeAvoidance` by constant maps, whatever `U` is, so the
reduction alone does not bound its complexity. -/
private theorem emptyOr_searchReducible (U : ℕ → Prop) :
    SearchReducible encUnary encRangeAvoidance (emptyOr U) RangeAvoidance :=
  .of_isTotalSearch isTotalSearch_RangeAvoidance (f := fun _ => idNotInstance)
    (g := fun _ => []) (.const _) (.const _) fun _ _ _ => .inl rfl

/-- Hence `emptyOr U` belongs to `APEPP` exactly when it belongs to `TFΣ₂^P`: the ambient class
in `APEPP` is what excludes it when `U` is undecidable. -/
example (U : ℕ → Prop) : emptyOr U ∈ APEPP encUnary ↔ emptyOr U ∈ TFSigma2P encUnary :=
  ⟨fun h => APEPP_subset_TFSigma2P h, fun h => ⟨h, emptyOr_searchReducible U⟩⟩

/-! ### Uniform stretching-family compilation and `APEPP` characterization -/

/-- The uniform stretching family `u ↦ u ++ [false]` from `{0, 1} ^ n` to `{0, 1} ^ (n + 1)`.
Every `n`-bit input produces a string ending in `false`, so every `(n + 1)`-bit string ending in
`true` lies outside its range (including at `n = 0`). -/
private def appendFalse (p : ℕ × List Bool) : List Bool :=
  p.2 ++ [false]

private theorem appendFalse_polytime :
    ComputableInPolyTime appendFalse (encProd encUnary encBits) encBits :=
  ComputableInPolyTime.bitsAppend (.snd encUnary encBits) (.const [false])

private theorem succ_polytime :
    ComputableInPolyTime (fun n : ℕ => n + 1) encUnary encUnary :=
  ComputableInDegree.unary_succ.computableInPolyTime

private theorem appendFalse_length (n : ℕ) (u : List Bool) (hu : u.length = n) :
    (appendFalse (n, u)).length = n + 1 := by
  simp [appendFalse, hu]

/-- Compiling `appendFalse` yields admitted `RangeAvoidanceInstance` circuits with exact widths
`n` and `n + 1`, an explicit polynomial gate-count bound, and exact evaluation on `{0, 1} ^ n`. -/
example :
    ∃ (f : ℕ → RangeAvoidanceInstance) (p : Polynomial ℕ),
      ComputableInPolyTime f encUnary encRangeAvoidance ∧
      (∀ n, (f n).val.inputLen = n) ∧
      (∀ n, (f n).val.outputLen = n + 1) ∧
      (∀ n, (f n).toCircuit.size ≤ p.eval (encUnary n).length) ∧
      ∀ n u, u.length = n →
        evalCircuitCode (f n).val.outputLen (f n).val.code u = appendFalse (n, u) :=
  exists_uniformRangeAvoidanceInstances .id' succ_polytime appendFalse_polytime
    Nat.lt_succ_self appendFalse_length

example :
    SearchReducible encUnary encRangeAvoidance
      (avoidRel id (· + 1) appendFalse) RangeAvoidance :=
  avoidRel_searchReducible_RangeAvoidance .id' succ_polytime appendFalse_polytime
    Nat.lt_succ_self appendFalse_length

example : avoidRel id (· + 1) appendFalse ∈ APEPP encUnary :=
  avoidRel_mem_APEPP .id' succ_polytime appendFalse_polytime
    Nat.lt_succ_self appendFalse_length

example : avoidRel id (· + 1) appendFalse 0 [true] := by
  refine ⟨rfl, fun u hu h => ?_⟩
  cases u with
  | nil => simp [appendFalse] at h
  | cons _ _ => simp at hu

example : ¬avoidRel id (· + 1) appendFalse 0 [false] := by
  rintro ⟨-, h⟩
  exact h [] rfl rfl

example : avoidRel id (· + 1) appendFalse 1 [false, true] := by
  refine ⟨rfl, fun u hu h => ?_⟩
  rcases List.length_eq_one_iff.mp hu with ⟨b, rfl⟩
  simp [appendFalse] at h

example : ¬avoidRel id (· + 1) appendFalse 1 [false, false] := by
  rintro ⟨-, h⟩
  exact h [false] rfl rfl

example :
    ∃ (n m : RangeAvoidanceInstance → ℕ) (F : RangeAvoidanceInstance × List Bool → List Bool),
      ComputableInPolyTime n encRangeAvoidance encUnary ∧
      ComputableInPolyTime m encRangeAvoidance encUnary ∧
      ComputableInPolyTime F (encProd encRangeAvoidance encBits) encBits ∧
      (∀ a, n a < m a) ∧
      (∀ a u, u.length = n a → (F (a, u)).length = m a) ∧
      SearchReducible encRangeAvoidance encRangeAvoidance RangeAvoidance (avoidRel n m F) :=
  (mem_APEPP_iff_exists_uniformStretchingFamily.mp RangeAvoidance_mem_APEPP).2

end CslibFrontierTests.RangeAvoidance
