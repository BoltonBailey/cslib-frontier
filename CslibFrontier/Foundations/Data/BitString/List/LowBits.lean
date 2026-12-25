/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Data.List.OfFn

/-!
# Injectivity and bit-access lemmas for fixed-width low-order bits

Two naturals below `2 ^ w` with the same `w` low-order bits (`lowBits`) are equal, and the `i`-th
element of `lowBits w v` inside the width `w` is `v.testBit i`. Encodings that write a bounded
number into a fixed-width field use these to encode and decode fields uniquely.

## Main results

* `Cslib.BitString.lowBits_injective_of_lt`: `lowBits w` is injective below `2 ^ w`.
* `Cslib.BitString.getD_lowBits`: `(lowBits w v).getD i false = v.testBit i` for `i < w`.
* `Cslib.BitString.lowBits_succ_one`: `lowBits (v + 1) 1 = [true] ++ List.replicate v false`.
-/

public section

namespace Cslib.BitString

/-- `lowBits w` is injective on naturals strictly below `2 ^ w`. -/
theorem lowBits_injective_of_lt {w a b : ℕ} (ha : a < 2 ^ w) (hb : b < 2 ^ w)
    (h : lowBits w a = lowBits w b) : a = b := by
  rw [lowBits_eq_ofFn, lowBits_eq_ofFn] at h
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < w
  · exact congrFun (List.ofFn_injective h) ⟨j, hj⟩
  · have hle : 2 ^ w ≤ 2 ^ j := Nat.pow_le_pow_right Nat.two_pos (by omega)
    rw [Nat.testBit_lt_two_pow (ha.trans_le hle), Nat.testBit_lt_two_pow (hb.trans_le hle)]

/-- A digit of `lowBits` inside its width `w` is the corresponding bit of `v`. -/
theorem getD_lowBits {w v i : ℕ} (hi : i < w) :
    (lowBits w v).getD i false = v.testBit i := by
  simp only [lowBits, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hi, Option.map_some, Option.getD_some]

/-- The `v + 1` low-order bits of `1`: a one followed by `v` zeros. -/
theorem lowBits_succ_one (v : ℕ) : lowBits (v + 1) 1 = [true] ++ List.replicate v false := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rcases i with _ | i <;> simp [lowBits, Nat.testBit_succ]

end Cslib.BitString
