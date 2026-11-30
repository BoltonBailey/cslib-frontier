/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Problems.QuadraticGaussSum.Algorithm
import CslibFrontier.Computability.Complexity.Problems.QuadraticGaussSum.PolyTime

/-!
# Ordinary-import client and boundary tests for `QuadraticGaussSum`

Exercises the public module interface of `QuadraticGaussSum.Algorithm` and
`QuadraticGaussSum.PolyTime` under ordinary `import`, including:
* cancellation over a nonempty affine space;
* the strictly upper-triangular `qmat` convention (upper-triangular vs. lower-triangular transpose);
* pivoted linear constraint elimination combined with odd-coefficient `(1 ± i)` collapse;
* ordinary-import access to `solveQuadGauss_correct` and `computableInPolyTime_solveQuadGauss`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.QuadraticGaussSum

open Cslib.Complexity.QuadraticGaussSum
open Turing.MultiTapeTM

private def qCancel : QuadGaussInput :=
  { width := 1
    rows := []
    qmat := [[false]]
    lin := [(false, true)]
    phase := (false, false) }

/-- One unconstrained variable with linear coefficient `2` and zero cross-term and phase:
the affine space is nonempty (two assignments contributing `1` and `-1`), and
`solveQuadGauss` reports `isZero = true` via the unpivoted even-coefficient cancellation
branch. -/
example : (solveQuadGauss qCancel).isZero = true ∧ evalQuadGauss qCancel = 0 := by
  have hwf : qCancel.WellFormed := ⟨by simp [qCancel, Cslib.Complexity.XORSAT.Dense.Width], rfl,
    by simp [qCancel], rfl⟩
  have hzero : (solveQuadGauss qCancel).isZero = true := rfl
  refine ⟨hzero, ?_⟩
  rw [← solveQuadGauss_correct qCancel hwf, GaussOutput.toComplex, hzero]
  rfl

private def qUpper : QuadGaussInput :=
  { width := 2
    rows := []
    qmat := [[false, true], [false, false]]
    lin := [(false, false), (false, false)]
    phase := (false, false) }

private def qLower : QuadGaussInput :=
  { width := 2
    rows := []
    qmat := [[false, false], [true, false]]
    lin := [(false, false), (false, false)]
    phase := (false, false) }

/-- Strictly upper-triangular `qmat` boundary: `[[false, true], [false, false]]` contributes
the cross-term `2 * x₀ * x₁`, yielding `1 + 1 + 1 - 1 = 2`, whereas its lower-triangular
transpose `[[false, false], [true, false]]` is ignored by `evalQuadBit` and yields `4`. -/
example :
    solveQuadGauss qUpper = ⟨false, 1, 1, 0⟩ ∧ evalQuadGauss qUpper = 2 ∧
    solveQuadGauss qLower = ⟨false, 2, 1, 0⟩ ∧ evalQuadGauss qLower = 4 := by
  have hwfU : qUpper.WellFormed := ⟨by simp [qUpper, Cslib.Complexity.XORSAT.Dense.Width], rfl,
    by simp [qUpper], rfl⟩
  have hwfL : qLower.WellFormed := ⟨by simp [qLower, Cslib.Complexity.XORSAT.Dense.Width], rfl,
    by simp [qLower], rfl⟩
  have hU : solveQuadGauss qUpper = ⟨false, 1, 1, 0⟩ := rfl
  have hL : solveQuadGauss qLower = ⟨false, 2, 1, 0⟩ := rfl
  refine ⟨hU, ?_, hL, ?_⟩
  · rw [← solveQuadGauss_correct qUpper hwfU, hU]
    simp [GaussOutput.toComplex]
  · rw [← solveQuadGauss_correct qLower hwfL, hL]
    have h4 : (2 : ℂ) ^ 2 = 4 := by
      rw [← Nat.cast_ofNat (n := 2) (R := ℂ), ← Nat.cast_pow, show (2 : ℕ) ^ 2 = 4 from rfl]
      rfl
    simp [GaussOutput.toComplex, h4]

private def qPivotedOdd : QuadGaussInput :=
  { width := 2
    rows := [⟨[true, true], true⟩]
    qmat := [[false, true], [false, false]]
    lin := [(true, false), (false, false)]
    phase := (false, false) }

/-- Pivoted linear constraint `x₀ ⊕ x₁ = 1` with `c₀ = 1` and cross-term `2 * x₀ * x₁`:
column 0 pivots out `x₀ = 1 ⊕ x₁` (leaving `phase = 1`, `lin = [3]`), and column 1 takes the
odd-coefficient `(1 - i)` branch, collapsing `i * (1 - i) = 1 + i`. -/
example :
    solveQuadGauss qPivotedOdd = ⟨false, 0, 1, 1⟩ ∧
    evalQuadGauss qPivotedOdd = 1 + Complex.I := by
  have hwf : qPivotedOdd.WellFormed :=
    ⟨by simp [qPivotedOdd, Cslib.Complexity.XORSAT.Dense.Width], rfl, by simp [qPivotedOdd], rfl⟩
  have hsol : solveQuadGauss qPivotedOdd = ⟨false, 0, 1, 1⟩ := rfl
  refine ⟨hsol, ?_⟩
  rw [← solveQuadGauss_correct qPivotedOdd hwf, hsol]
  simp [GaussOutput.toComplex]

private def qOddSquare : QuadGaussInput :=
  { width := 2
    rows := []
    qmat := [[false, false], [false, false]]
    lin := [(true, false), (true, false)]
    phase := (false, false) }

/-- Odd-coefficient `(1 + i)` power collapse: two unconstrained variables with `c₀ = c₁ = 1`
accumulate `(1 + i)^2 = 2 * i`. -/
example :
    solveQuadGauss qOddSquare = ⟨false, 1, 0, 1⟩ ∧
    evalQuadGauss qOddSquare = 2 * Complex.I := by
  have hwf : qOddSquare.WellFormed :=
    ⟨by simp [qOddSquare, Cslib.Complexity.XORSAT.Dense.Width], rfl, by simp [qOddSquare], rfl⟩
  have hsol : solveQuadGauss qOddSquare = ⟨false, 1, 0, 1⟩ := rfl
  refine ⟨hsol, ?_⟩
  rw [← solveQuadGauss_correct qOddSquare hwf, hsol]
  simp [GaussOutput.toComplex]

/-- Ordinary-import access to the native polynomial-time certificate. -/
example : ComputableInPolyTime solveQuadGauss encQuadGaussInput encGaussOutput :=
  computableInPolyTime_solveQuadGauss

end CslibFrontierTests.QuadraticGaussSum
