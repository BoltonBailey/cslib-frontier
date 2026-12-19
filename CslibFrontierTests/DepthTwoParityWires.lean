/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.Threshold.DepthTwoParityWires
import Mathlib.Tactic.FinCases

/-!
# Depth-two parity wire tests

A client of `D2` that only sees the public interface: it discharges the flip premise of
`D2.inputWires_ge` for a concrete circuit computing `x₀ xor x₁` and reads off its wire count.
-/

set_option linter.privateModule false

open Cslib.Circuits.Boolean.WeightedThreshold Cslib.BitString Finset Function

/-- `x₀ xor x₁`: one bottom gate `[1 ≤ s₀ + s₁]` and the output `[-1 ≤ s₀ + s₁ - 4 · gate]`,
where `s_k = signVal (x k)`. -/
noncomputable def xor2 : D2 2 1 where
  w _ _ := 1
  θ _ := 1
  β _ := 1
  γ _ := -4
  θ₀ := -1

theorem xor2_out (x : Fin 2 → Bool) : xor2.out x = (x 0 ^^ x 1) := by
  rw [D2.out_eq]
  cases h0 : x 0 <;> cases h1 : x 1 <;> norm_num [xor2, Fin.sum_univ_two, h0, h1]

theorem xor2_flip (x : Fin 2 → Bool) (k : Fin 2) : xor2.out (update x k (!x k)) = !xor2.out x := by
  rw [xor2_out, xor2_out]
  fin_cases k <;> cases h0 : x 0 <;> cases h1 : x 1 <;> simp [h0, h1]

theorem xor2_inputWires : xor2.inputWires = 2 := by
  simp [D2.inputWires_eq, D2.readers_eq, xor2]

example : (1 + 1) * 1 ≤ 2 * (20 * Nat.log 3 1 + 8) * xor2.inputWires :=
  xor2.inputWires_ge xor2_flip
