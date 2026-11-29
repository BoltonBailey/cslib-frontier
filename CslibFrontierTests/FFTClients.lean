/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.BoolConvolution
import CslibFrontier.Algorithms.Lean.Query.Arith.FFT.Toeplitz

/-!
# Ordinary-import tests for FFT clients (`BoolConvolution`, `Toeplitz`)

Checks:
1. An asymmetric `2 × 2` Toeplitz kernel (`τ(0) = 2, τ(1) = 3, τ(-1) = 5`) against
   `Cslib.Matrix.toeplitz *ᵥ v`, distinguishing positive and negative diagonals.
2. Boolean convolution on `a = ![true, true], b = ![true, true]`, where coordinate `1` has two
   contributing pairs (`intArithConv = 2`, `boolConv = true`), distinguishing Boolean OR from
   parity.
-/

namespace CslibFrontierTests.FFTClients

open Cslib Cslib.Query

private def asymKernel : ℤ → ℂ
  | 0 => 2
  | 1 => 3
  | -1 => 5
  | _ => 0

/-- Asymmetric `2 × 2` Toeplitz product `[[2, 5], [3, 2]] * [1, 10] = [52, 23]`. -/
example :
    (toeplitzMulVec 2 asymKernel ![1, 10]).eval ArithQuery.honest = ![52, 23] := by
  rw [eval_toeplitzMulVec_eq_mulVec]
  funext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Matrix.toeplitz_apply, asymKernel] <;>
    norm_num

/-- Boolean convolution at coordinate `1` has two contributing pairs (`(0, 1)` and `(1, 0)`),
giving integer convolution `2` and Boolean OR `true` (not parity `false`). -/
example :
    intArithConv (n := 2) ![1, 1] ![1, 1] ⟨1, by omega⟩ = 2 := by
  decide

example :
    (boolConvViaFFT 2 ![true, true] ![true, true]).eval ArithQuery.honest ⟨1, by omega⟩ = true := by
  rw [eval_boolConvViaFFT]
  decide

end CslibFrontierTests.FFTClients
