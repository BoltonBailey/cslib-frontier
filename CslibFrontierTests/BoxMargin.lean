/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.LinearAlgebra.BoxMarginCertificate

/-! # Loop margins over a parameter box: a synthetic loop

The loop gain `L (s) = K (1 - a s) / (s (1 + s))` with `K ∈ [1/5, 1/2]` and the right-half-plane
zero `1/a`, `a ∈ [1/10, 3/10]` (box coordinates `0` and `1`), checked by the partitioned box-gain
checks of `CslibFrontier.Algorithms.LinearAlgebra.BoxMarginCertificate` on bounded bands:

* no gain crossover for `0 < ω² ≤ 1/100` (`gainKinds`, every `K` of the interval; the check covers
  `ω² ∈ [0, 1/100]`, where `ω = 0` is a pole of `L` and Lean's totalized division returns `0`);
* phase margin `|arg (-L)| > arccos (7/8) = 2 arcsin (1/4) ≈ 28.96°` at every crossover with
  `1/100 ≤ ω² ≤ 4` (`pmKinds`, circle radius `1/2`);
* gain margin: at every phase crossover with `ω² ≤ 4`, `‖L‖ < 1/2` (`gmKinds`, `g = 2`). The
  phase crossover is real: `L (i ω)` is a negative real number at `ω² = 1/a`.

The certificates (band pieces and AM–GM / Cauchy–Schwarz parameters) came from an untrusted
exact generator; the kernel checks them.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.BoxMargin

open Complex Cslib.LinearAlgebra Cslib.LinearAlgebra.BoxGain

/-- The box: `K ∈ [1/5, 1/2]`, `a ∈ [1/10, 3/10]`. -/
private def box : BoxSpec := ⟨2, [1 / 5, 1 / 10], [1 / 2, 3 / 10], [⟨0, 0⟩, ⟨1, 0⟩]⟩

/-- `N₀ = 1 - a s` (variable `1` is `a`). -/
private def N0 : ParPoly := [⟨[], [1]⟩,
  ⟨[1], [0, (-1)]⟩]

/-- `D′ = 1 + s`. -/
private def Dp : ParPoly := [⟨[], [1, 1]⟩]

private def wA : List Weights :=
    [⟨[(201/2000 : ℚ)], [1, (1/10 : ℚ)]⟩, ⟨[(3317/10000 : ℚ)],
    [1, (1581/5000 : ℚ)]⟩, ⟨[(707/500 : ℚ)], [1, 1]⟩]
private def wB : List Weights :=
    [⟨[1, (1/10 : ℚ)], [(201/2000 : ℚ)]⟩, ⟨[1, (1581/5000 : ℚ)],
    [(3317/10000 : ℚ)]⟩, ⟨[1, 1], [(707/500 : ℚ)]⟩]

private def treeX : BoxTree (List TaggedPiece) :=
  (.leaf [⟨1, ⟨0, some (1/100 : ℚ), 0,
    [(1/1000000 : ℚ), (1/1000000 : ℚ)], [(1/1000000 : ℚ), (1/1000000 : ℚ)], [(1/1000000 : ℚ),
    (1/1000000 : ℚ)], [(1/1000000 : ℚ), (707/50000 : ℚ)], [(1/1000000 : ℚ), (1/1000000 : ℚ)], [0,
    (1/10000 : ℚ)], [.nonpos, .lowerBound]⟩⟩])

private def wPMP : List Weights :=
    [⟨[(201/2000 : ℚ), 1, (1/10 : ℚ)], [1, (1/10 : ℚ)]⟩,
    ⟨[(3317/10000 : ℚ), 1, (1581/5000 : ℚ)], [1, (1581/5000 : ℚ)]⟩, ⟨[(707/500 : ℚ), 1, 1], [1,
    1]⟩]

private def treePM : BoxTree (List TaggedPiece) :=
  (.leaf [⟨2, ⟨(1/100 : ℚ),
    some (36/805 : ℚ), 0, [(4191/100000 : ℚ), (1/1000000 : ℚ)], [(2481/50000 : ℚ),
    (1/1000000 : ℚ)], [(2123/5000 : ℚ), (9357/1000000 : ℚ)], [(1267/1000 : ℚ), (1397/50000 : ℚ)],
    [(3/2 : ℚ), (827/25000 : ℚ)], [0, 0], [.lowerBound, .nonpos]⟩⟩, ⟨2, ⟨(36/805 : ℚ),
    some (2893/41538 : ℚ), 0, [(1307/25000 : ℚ), (1/1000000 : ℚ)], [(1793/25000 : ℚ),
    (1/1000000 : ℚ)], [(4249/10000 : ℚ), (1353/100000 : ℚ)], [(1093/1000 : ℚ), (697/20000 : ℚ)],
    [(3/2 : ℚ), (4781/100000 : ℚ)], [(1/4 : ℚ), 0], [.lowerBound, .nonpos]⟩⟩, ⟨2,
    ⟨(2893/41538 : ℚ), some (61/645 : ℚ), 0, [(1129/20000 : ℚ), (1/1000000 : ℚ)],
    [(8593/100000 : ℚ), (1/1000000 : ℚ)], [(4251/10000 : ℚ), (1621/100000 : ℚ)], [(4927/5000 : ℚ),
    (3763/100000 : ℚ)], [(3/2 : ℚ), (5729/100000 : ℚ)], [0, 0], [.nonpos, .nonpos]⟩⟩, ⟨2,
    ⟨(61/645 : ℚ), some (1/5 : ℚ), 1, [(6063/100000 : ℚ), (1/1000000 : ℚ)], [(23/200 : ℚ),
    (1/1000000 : ℚ)], [(2129/5000 : ℚ), (2171/100000 : ℚ)], [(1581/2000 : ℚ), (2021/50000 : ℚ)],
    [(3/2 : ℚ), (767/10000 : ℚ)], [0, 0], [.nonpos, .nonpos]⟩⟩, ⟨2, ⟨(1/5 : ℚ), some 4, 2,
    [(733/20000 : ℚ), (1/1000000 : ℚ)], [(2151/5000 : ℚ), (1/1000000 : ℚ)], [(223/500 : ℚ),
    (4099/50000 : ℚ)], [(639/5000 : ℚ), (611/25000 : ℚ)], [(3/2 : ℚ), (717/2500 : ℚ)], [0, 0],
    [.nonpos, .nonpos]⟩⟩])

private def wGME : List Weights :=
    [⟨[1, (1/10 : ℚ), (201/200 : ℚ)], [1, (1/10 : ℚ),
    (201/200 : ℚ)]⟩, ⟨[1, (1581/5000 : ℚ), (1049/1000 : ℚ)], [1, (1581/5000 : ℚ),
    (1049/1000 : ℚ)]⟩, ⟨[1, 1, (707/500 : ℚ)], [1, 1, (707/500 : ℚ)]⟩]
private def wGMF : List Weights :=
    [⟨[1, (1/10 : ℚ), (201/2000 : ℚ)], [1, (1/10 : ℚ),
    (201/2000 : ℚ)]⟩, ⟨[1, (1581/5000 : ℚ), (3317/10000 : ℚ)], [1, (1581/5000 : ℚ),
    (3317/10000 : ℚ)]⟩, ⟨[1, 1, (707/500 : ℚ)], [1, 1, (707/500 : ℚ)]⟩]

private def treeGM : BoxTree (List TaggedPiece) :=
  (.leaf [⟨0, ⟨0, some 2, 2,
    [(1/1000000 : ℚ), (1/1000000 : ℚ)], [(1/1000000 : ℚ), (1/1000000 : ℚ)], [(1/1000000 : ℚ),
    (707/2500 : ℚ)], [(1/1000000 : ℚ), (9119/100000 : ℚ)], [(1/1000000 : ℚ), (909/5000 : ℚ)], [0,
    0], [.nonpos, .nonpos]⟩⟩, ⟨3, ⟨2, some 4, 2, [(1/1000000 : ℚ), (1/1000000 : ℚ)],
    [(1/1000000 : ℚ), (1/1000000 : ℚ)], [(1/1000000 : ℚ), (4899/10000 : ℚ)], [(1/1000000 : ℚ),
    (1/1000000 : ℚ)], [(1/1000000 : ℚ), (3413/10000 : ℚ)], [0, 0], [.nonpos, .nonpos]⟩⟩])

/-- `s D′`. -/
private def Ds : ParPoly := ParPoly.sVar.mul Dp

/-- `K N₀` (variable `0` is `K`). -/
private def NK : ParPoly := ParPoly.mul [⟨[0], [1]⟩] N0

/-- No gain crossover for `0 < ω² ≤ 1/100`, for every `K ∈ [1/5, 1/2]` and `a ∈ [1/10, 3/10]`
(at the pole `ω = 0` Lean's totalized division returns `0`). -/
private example {t : ℕ → ℝ} (ht : ∀ i < box.m, 0 ≤ t i ∧ t i ≤ 1) {ω : ℝ} (hω : ω ^ 2 ≤ 1 / 100)
    {K : ℝ} (hK : (1 / 5 : ℝ) ≤ K ∧ K ≤ 1 / 2) :
    ‖(K : ℂ) * N0.eval (box.val t) ((ω : ℂ) * I) / Ds.eval (box.val t) ((ω : ℂ) * I)‖ ≠ 1 :=
  norm_ne_one_of_partCheck (kmin := 1 / 5) (kmax := 1 / 2) (u0 := 0) (u1 := 1 / 100)
    (by decide +kernel : partCheck box (gainKinds N0 Ds (1 / 5) (1 / 2) wA wB) 0 (1 / 100) treeX
      = true) (by norm_num) ht (by simp only [Rat.cast_zero]; positivity) (by push_cast; linarith)
    (by push_cast; exact hK)

/-- Phase margin above `2 arcsin (1/4)` at every crossover with `1/100 ≤ ω² ≤ 4`. -/
private example {t : ℕ → ℝ} (ht : ∀ i < box.m, 0 ≤ t i ∧ t i ≤ 1) {ω : ℝ}
    (h0 : 1 / 100 ≤ ω ^ 2) (h1 : ω ^ 2 ≤ 4)
    (hc : ‖NK.eval (box.val t) ((ω : ℂ) * I) / Ds.eval (box.val t) ((ω : ℂ) * I)‖ = 1) :
    Real.arccos (7 / 8) <
      |arg (-(NK.eval (box.val t) ((ω : ℂ) * I) / Ds.eval (box.val t) ((ω : ℂ) * I)))| := by
  have := arccos_lt_abs_arg_of_partCheck (m := 1 / 2) (u0 := 1 / 100) (u1 := 4)
    (by decide +kernel : partCheck box (pmKinds NK Ds (1 / 2) wA wB wPMP) (1 / 100) 4 treePM
      = true) ht (by push_cast; linarith) (by push_cast; linarith) hc
  norm_num at this ⊢
  exact this

/-- At every phase crossover with `ω² ≤ 4`, `‖L‖ < 1/2`: a gain margin above `2`. -/
private example {t : ℕ → ℝ} (ht : ∀ i < box.m, 0 ≤ t i ∧ t i ≤ 1) {ω : ℝ}
    (h1 : ω ^ 2 ≤ 4) {K : ℝ} (hK : 0 ≤ K ∧ K ≤ 1 / 2)
    (him : ((K : ℂ) * N0.eval (box.val t) ((ω : ℂ) * I) /
      ((ω : ℂ) * I * Dp.eval (box.val t) ((ω : ℂ) * I))).im = 0)
    (hre : ((K : ℂ) * N0.eval (box.val t) ((ω : ℂ) * I) /
      ((ω : ℂ) * I * Dp.eval (box.val t) ((ω : ℂ) * I))).re < 0) :
    ‖(K : ℂ) * N0.eval (box.val t) ((ω : ℂ) * I) /
      ((ω : ℂ) * I * Dp.eval (box.val t) ((ω : ℂ) * I))‖ < 1 / 2 := by
  have := norm_lt_of_partCheck_gmKinds (kmax := 1 / 2) (g := 2) (u0 := 0) (u1 := 4)
    (by decide +kernel : partCheck box (gmKinds N0 Dp (1 / 2) 2 wGME wGME wGMF wA) 0 4 treeGM
      = true) (by norm_num) ht (by simp only [Rat.cast_zero]; positivity)
    (by push_cast; linarith)
    (by push_cast; exact hK) him hre
  norm_num at this ⊢
  exact this

/-- The phase crossover is not vacuous: at `a = 1/4`, `ω = 2`, `L (2 i)` is the negative real
number `-K/4`. -/
private example (K : ℝ) :
    (K : ℂ) * (1 - 1 / 4 * (2 * I)) / (2 * I * (1 + 2 * I)) = -(K / 4 : ℝ) := by
  have hne : (2 * I * (1 + 2 * I) : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  rw [div_eq_iff hne]
  push_cast
  linear_combination (K : ℂ) * I_sq

end CslibFrontierTests.BoxMargin
