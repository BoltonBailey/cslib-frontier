/-
Copyright (c) 2026 Christian Reitwiessner et al. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Nick L. Leppelmeier, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Core
public import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.VectorField
import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.EvalHigh
import CslibFrontier.Computability.Complexity.Classes.ContinuousTime.MaxUniformity.Semantics

/-!
# Uniform Boolean circuit constructions for the `MAX` continuous-time flow

Discharges all five `nc1Discipline` circuit-compilation obligations for both bounded-entry `MAX`
(`BoundedMaxInstance B`, feeding raw `a.entries` directly into the replicator ODE) and
arbitrary-bit-width `MAX` (`MaxInstance`, precomputing the unique-maximum indicator in
`nc1Discipline.paramClass = LogspaceUniformNC 1` into `{2, 3}`):

* `maxField_uniform`: `LogspaceUniformAC 0 ⊆ LogspaceUniformNC 1` generation of `maxVectorField`
  via `mem_LogspaceUniformAC_zero_unaryQuery` and logspace unary-pair tokenization.
* `maxDecode_uniform`: `LogspaceUniformAC 0 ⊆ LogspaceUniformNC 1` decoding of `List.findIdx id`
  via `mem_LogspaceUniformAC_zero_of_dnf_range`.
* `maxShape_uniform`, `boundedMaxShape_uniform`, `maxIndicatorParams_uniform`,
  `boundedMaxParams_uniform`, `maxInit_uniform`, `boundedMaxInit_uniform`:
  `LogspaceUniformTC 0 ⊆ LogspaceUniformNC 1` uniform extraction of shape, parameters, and
  simplex-barycenter initialization `(1/m, ..., 1/m)` from `encIntList`, compiled via the shared
  layered `TC⁰` builder (`LayeredTCSpec`) and
  `Circuit.computableInLogSpace_encCircuit_of_unaryOp_slots`.

## References

* [A. Ben-Hur, H. T. Siegelmann, S. Fishman,
  *A Theory of Complexity for Continuous Time Systems*][BenHurSiegelmannFishman2002]
-/

public section

namespace Cslib.Complexity.ContinuousTime

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM


/-! ### Part 6: Uniformity theorems (`NC¹` shape, params, and init via `TC⁰ ⊆ NC¹`) -/

private theorem mem_TC0_of_maxTC (q : MaxTCQuery) (L : Language Bool)
    (hout : ∀ (N : ℕ) (x : BitString N), evalL q 21 N x 0 0 0 0 = true ↔ List.ofFn x ∈ L) :
    L ∈ LogspaceUniformTC 0 :=
  (maxTC q 21).mem_logspaceUniformTC_zero L (maxVal q) (fun _ x i => by simp [maxVal, i.isLt])
    (maxTC_hval_gate q 21) fun N x => by
      rw [maxTC_outW q le_rfl N, maxVal_wire4 q x (by omega) (by omega) (by omega) (by omega)]
      exact hout N x

private theorem shape_uniform_of_tc {α : Type} (enc : α ↪ List Bool) (q : MaxTCQuery)
    (len : α → ℕ) (hle : ∀ a, len a ≤ (enc a).length)
    (heval : ∀ (N : ℕ) (x : BitString N), evalL q 21 N x 0 0 0 0 = true ↔
      ∃ (a : α) (k : ℕ), List.ofFn x = encBitQuery enc (k, a) ∧ k < len a) :
    BitComputableIn nc1Discipline.paramClass enc encUnary len := by
  refine ⟨⟨fun L => L, by fun_prop, fun a => by simpa [encUnary_apply] using hle a⟩, ?_, ?_⟩
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one (mem_TC0_of_maxTC q _ fun N x => ?_)
    rw [heval N x]
    simp only [outputBitLanguage, encUnary_apply]
    refine exists_congr fun a => exists_congr fun k => and_congr_right fun _ =>
      ⟨fun hk => by simp [hk], fun hk => by by_cases hlt : k < len a <;> simp_all⟩
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one (mem_TC0_of_maxTC q _ fun N x => ?_)
    rw [heval N x]
    simp only [outputLenLanguage, encUnary_apply, List.length_replicate]
    rfl

/-- Uniform `NC¹` extraction of the input dimension `a.entries.length` for arbitrary-bit-width
`MaxInstance`. -/
theorem maxShape_uniform :
    BitComputableIn nc1Discipline.paramClass encMaxInstance encUnary
      (fun a => a.entries.length) :=
  shape_uniform_of_tc encMaxInstance .shape (fun a => a.entries.length)
    (fun a => length_le_length_encList encIntBin a.entries) fun _ x => shape_eval x

/-- Uniform `NC¹` extraction of the input dimension `a.entries.length` for bounded-entry
`BoundedMaxInstance B`. -/
theorem boundedMaxShape_uniform (B : ℕ) :
    BitComputableIn nc1Discipline.paramClass (encBoundedMaxInstance B) encUnary
      (fun a => a.entries.length) :=
  shape_uniform_of_tc (encBoundedMaxInstance B) (.shapeB B) (fun a => a.entries.length)
    (fun a => length_le_length_encList encIntBin a.entries) fun _ x => shapeB_eval B x

/-- Uniform `NC¹` extraction of the unique-maximum `{2, 3}` indicator parameters
`maxIndicatorParams a` for arbitrary-bit-width `MaxInstance`. -/
theorem maxIndicatorParams_uniform :
    BitComputableIn nc1Discipline.paramClass encMaxInstance encRatList
      (fun a => List.ofFn (maxIndicatorParams a)) := by
  refine ⟨⟨fun L => 17 * L, by fun_prop, fun a => ?_⟩, ?_, ?_⟩
  · rw [encRatList_indicator_length]
    exact Nat.mul_le_mul_left 17 (length_le_length_encList encIntBin a.entries)
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC .indicatorBit _ fun N x => ?_)
    rw [indicatorBit_eval]
    simp only [outputBitLanguage]
    rfl
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC .indicatorLen _ fun N x => ?_)
    rw [indicatorLen_eval]
    simp only [outputLenLanguage]
    rfl

/-- Uniform `NC¹` extraction of the rational parameters `maxParams a.toMaxInstance` for
bounded-entry `BoundedMaxInstance B`. -/
theorem boundedMaxParams_uniform (B : ℕ) :
    BitComputableIn nc1Discipline.paramClass (encBoundedMaxInstance B) encRatList
      (fun a => List.ofFn (maxParams a.toMaxInstance)) := by
  refine ⟨⟨fun L => 5 * L, by fun_prop, fun a => ?_⟩, ?_, ?_⟩
  · rw [encRatList_maxParams_length]
    have henc : ((encBoundedMaxInstance B) a).length = (encIntList a.entries).length := rfl
    have hl : a.entries.length ≤ (encIntList a.entries).length :=
      length_le_length_encList encIntBin a.entries
    dsimp only
    omega
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC (.boundedBit B) _ fun N x => ?_)
    rw [boundedBit_eval]
    simp only [outputBitLanguage]
    rfl
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC (.boundedLen B) _ fun N x => ?_)
    rw [boundedLen_eval]
    simp only [outputLenLanguage]
    rfl

private theorem init_uniform_of_tc {α : Type} (enc : α ↪ List Bool) (lenFn : α → ℕ)
    (qBit qLen : MaxTCQuery) (h2 : ∀ a, 2 ≤ lenFn a) (hlen : ∀ a, lenFn a ≤ (enc a).length)
    (hbit : ∀ (N : ℕ) (x : BitString N), evalL qBit 21 N x 0 0 0 0 = true ↔
      ∃ (a : α) (k : ℕ), List.ofFn x = encBitQuery enc (k, a) ∧
        (encRatList (List.ofFn fun _ : Fin (lenFn a) => ((lenFn a : ℚ))⁻¹))[k]? = some true)
    (hlenE : ∀ (N : ℕ) (x : BitString N), evalL qLen 21 N x 0 0 0 0 = true ↔
      ∃ (a : α) (k : ℕ), List.ofFn x = encBitQuery enc (k, a) ∧
        k < (encRatList (List.ofFn fun _ : Fin (lenFn a) => ((lenFn a : ℚ))⁻¹)).length) :
    BitComputableIn nc1Discipline.initClass enc encRatList
      (fun a => List.ofFn fun _ : Fin (lenFn a) => ((lenFn a : ℚ))⁻¹) := by
  refine ⟨⟨fun L => 2 * L ^ 2 + 11 * L, by fun_prop, fun a => ?_⟩, ?_, ?_⟩
  · have hm : 0 < lenFn a := Nat.lt_of_lt_of_le (by omega) (h2 a)
    have hl := hlen a
    rw [encRatList_inv_length (lenFn a) hm]
    calc lenFn a * (2 * (lenFn a).size + 11)
        ≤ lenFn a * (2 * lenFn a + 11) := Nat.mul_le_mul_left _
          (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.size_le.mpr Nat.lt_two_pow_self)) 11)
      _ ≤ (enc a).length * (2 * (enc a).length + 11) :=
          Nat.mul_le_mul hl (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hl) 11)
      _ = 2 * (enc a).length ^ 2 + 11 * (enc a).length := by ring
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC qBit _ fun N x => ?_)
    rw [hbit N x]
    rfl
  · refine LogspaceUniformTC_zero_subset_LogspaceUniformNC_one
      (mem_TC0_of_maxTC qLen _ fun N x => ?_)
    rw [hlenE N x]
    rfl

/-- Uniform `NC¹` (`LogspaceUniformTC 0 ⊆ LogspaceUniformNC 1`) initialization of the simplex
barycenter `(1/m, ..., 1/m)` for arbitrary-bit-width `MaxInstance`. -/
theorem maxInit_uniform :
    BitComputableIn nc1Discipline.initClass encMaxInstance encRatList
      (fun a => List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹) :=
  init_uniform_of_tc encMaxInstance (fun a => a.entries.length) .initBit .initLen
    (fun a => a.two_le_length) (fun a => length_le_length_encList encIntBin a.entries)
    (fun _ x => initBit_eval x) (fun _ x => initLen_eval x)

/-- Uniform `NC¹` (`LogspaceUniformTC 0 ⊆ LogspaceUniformNC 1`) initialization of the simplex
barycenter `(1/m, ..., 1/m)` for bounded-entry `BoundedMaxInstance B`. -/
theorem boundedMaxInit_uniform (B : ℕ) :
    BitComputableIn nc1Discipline.initClass (encBoundedMaxInstance B) encRatList
      (fun a => List.ofFn fun _ : Fin a.entries.length => ((a.entries.length : ℚ))⁻¹) :=
  init_uniform_of_tc (encBoundedMaxInstance B) (fun a => a.entries.length)
    (.boundedInitBit B) (.boundedInitLen B)
    (fun a => a.two_le_length) (fun a => length_le_length_encList encIntBin a.entries)
    (fun _ x => boundedInitBit_eval B x) (fun _ x => boundedInitLen_eval B x)

end Cslib.Complexity.ContinuousTime
