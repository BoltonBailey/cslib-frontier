/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Computability.Catalytic.InPlaceArithmeticCoding
import Mathlib.Tactic.NormNum

/-!
# Ordinary-Import Round-Trip Witness for Functional Arithmetic Coding

Instantiates `fullEncode_decode_correct` on the all-zeros prefix semimeasure (mass `1` on
every all-`false` prefix, `0` elsewhere) with `C = 3` and the 32-bit all-zero word, verifying
the compression premise, payload length `32 - 3 * 5 = 17`, full length `32`, and exact round
trip `fullDecode f (fullEncode f 3 x) = x`.
-/

open Cslib.Catalytic

namespace CslibFrontierTests.Computability.Catalytic.InPlaceArithmeticCoding

/-- Prefix semimeasure assigning mass `1` to all-`false` strings and `0` to all others. -/
private noncomputable def allZerosSemimeasure (u : List Bool) : ℝ :=
  if u.all (· == false) then 1 else 0

private theorem allZerosSemimeasure_isSemimeasure : IsSemimeasure allZerosSemimeasure := by
  refine ⟨fun u => ?_, ?_, fun u => ?_⟩
  · unfold allZerosSemimeasure
    split_ifs <;> norm_num
  · simp [allZerosSemimeasure]
  · unfold allZerosSemimeasure
    simp [List.all_append]

/-- Concrete 32-bit witness exercising all hypotheses and conclusions of
`fullEncode_decode_correct`. -/
example :
    let x := List.replicate 32 false
    let t' := fcrSplitIndex allZerosSemimeasure 3 x
    1 ≤ t' ∧ t' ≤ 32 ∧ HasFCR allZerosSemimeasure (x.take t') ∧
      (fullEncodePayload allZerosSemimeasure 3 x).length = 17 ∧
      (fullEncode allZerosSemimeasure 3 x).length = 32 ∧
      fullDecode allZerosSemimeasure (fullEncode allZerosSemimeasure 3 x) = x := by
  set x := List.replicate 32 false
  have hx_len : x.length = 32 := List.length_replicate
  have hpos : 0 < allZerosSemimeasure x := by
    simp [allZerosSemimeasure, x]
  have hlog32 : Real.logb 2 (x.length : ℝ) = 5 := by
    rw [hx_len]
    have h32 : ((32 : ℕ) : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [h32, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num
  have hcomp : -Real.logb 2 (allZerosSemimeasure x) <
      (x.length : ℝ) - 2 * (3 : ℕ) * Real.logb 2 (x.length : ℝ) := by
    have hfx : allZerosSemimeasure x = 1 := by simp [allZerosSemimeasure, x]
    rw [hfx, Real.logb_one, neg_zero, hlog32, hx_len]
    norm_num
  have h := fullEncode_decode_correct allZerosSemimeasure_isSemimeasure
    (by omega : 3 ≤ 3) (by omega : 2 ≤ x.length) hpos hcomp
  have hfreed : freedBits 3 32 = 15 := by decide
  simpa only [hx_len, hfreed] using h

end CslibFrontierTests.Computability.Catalytic.InPlaceArithmeticCoding
