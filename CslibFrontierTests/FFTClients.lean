/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.BoolConvolution
import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Toeplitz
import Mathlib.Data.ZMod.Basic

/-!
# Ordinary-import tests for FFT clients (`BoolConvolution`, `Toeplitz`)

Checks:
1. Polymorphic `toeplitzMulVec` executed concretely over `ZMod 17` (principal 8th root `ω = 2`,
   `8⁻¹ = 15`) and specialized over `ℂ` (`eval_toeplitzMulVec_complex`) on an asymmetric `2 × 2`
   Toeplitz kernel (`τ(0) = 2, τ(1) = 3, τ(-1) = 5`), distinguishing positive and negative
   diagonals, together with its exact counted `ArithQuery` operations.
2. Polymorphic `arithConvViaFFT` executed concretely over `ZMod 17` (principal 4th root `ω = 4`,
   `4⁻¹ = 13`) and specialized over `ℂ`, plus the algebraic Boolean convolution reduction on
   `a = ![true, true], b = ![true, true]`, where coordinate `1` has two contributing pairs
   (`arithConv = 2`, `boolConv = true`), distinguishing Boolean OR from parity.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.FFTClients

open Cslib Cslib.Query

def asymKernel {α : Type*} [OfNat α 0] [OfNat α 2] [OfNat α 3] [OfNat α 5] : ℤ → α
  | 0 => 2
  | 1 => 3
  | -1 => 5
  | _ => 0

/-- Concrete NTT execution of `toeplitzMulVec` over `ZMod 17` (`fftLog 2 = 2`, so `N = 8`,
`ω = 2` with `2 ^ 4 = -1`, `nInv = 15 = 8⁻¹`): `[[2, 5], [3, 2]] * [1, 10] = [52, 23] = [1, 6]`
modulo `17`, making `127` arithmetic queries. -/
example :
    (toeplitzMulVec 2 (2 : ZMod 17) 15 asymKernel ![1, 10]).eval ArithQuery.honest = ![1, 6] ∧
      (toeplitzMulVec 2 (2 : ZMod 17) 15 asymKernel ![1, 10]).countQueries ArithQuery.honest =
        127 := by
  decide +kernel

/-- Asymmetric `2 × 2` complex Toeplitz product `[[2, 5], [3, 2]] * [1, 10] = [52, 23]` via
`eval_toeplitzMulVec_complex`. -/
example :
    (toeplitzMulVec 2 (complexRootPowTwo (fftLog 2)) ((2 : ℂ) ^ (fftLog 2 + 1))⁻¹
      asymKernel ![1, 10]).eval ArithQuery.honest = ![52, 23] := by
  rw [eval_toeplitzMulVec_complex]
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Matrix.toeplitz_apply, asymKernel] <;>
    norm_num

/-- Concrete NTT execution of `arithConvViaFFT` over `ZMod 17` (`fftConvExp 2 = 1`, `N = 4`,
`ω = 4`, `nInv = 13`): `(1 + X) * (1 + X) = 1 + 2X + X²`, using `45` arithmetic queries. -/
example :
    (arithConvViaFFT 2 (4 : ZMod 17) 13 ![1, 1] ![1, 1]).eval ArithQuery.honest = ![1, 2, 1] ∧
      (arithConvViaFFT 2 (4 : ZMod 17) 13 ![1, 1] ![1, 1]).countQueries ArithQuery.honest = 45 := by
  decide +kernel

/-- Boolean convolution at coordinate `1` has two contributing pairs (`(0, 1)` and `(1, 0)`),
giving integer linear convolution `2` and Boolean OR `true` (not parity `false`). -/
example :
    arithConv (n := 2) (![1, 1] : Fin 2 → ℤ) ![1, 1] ⟨1, by omega⟩ = 2 := by
  decide

example :
    boolConv ![true, true] ![true, true] ⟨1, by omega⟩ = true ∧
      decide (arithConv (fun l => if (![true, true] : Fin 2 → Bool) l then (1 : ℤ) else 0)
        (fun l => if (![true, true] : Fin 2 → Bool) l then (1 : ℤ) else 0)
        ⟨1, by omega⟩ ≠ 0) = true := by
  rw [boolConv_eq_decide_arithConv_ne_zero]
  decide

/-- Complex FFT evaluation of `{0, 1}` indicators characterizes `boolConv` via
`eval_arithConvViaFFT_complex` and `arithConv_bool_ne_zero_iff`. -/
example {n : ℕ} (a b : Fin n → Bool) (k : Fin (2 * n - 1)) :
    (arithConvViaFFT n (complexRootPowTwo (fftConvExp n))
      ((2 : ℂ) ^ (fftConvExp n + 1))⁻¹
      (fun l => if a l then 1 else 0)
      (fun l => if b l then 1 else 0)).eval ArithQuery.honest k ≠ 0 ↔
      boolConv a b k = true := by
  rw [eval_arithConvViaFFT_complex, arithConv_bool_ne_zero_iff]

end CslibFrontierTests.FFTClients
