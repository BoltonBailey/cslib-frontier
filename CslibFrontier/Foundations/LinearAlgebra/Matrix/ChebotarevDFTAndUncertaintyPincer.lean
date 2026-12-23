/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.Chebotarev
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.MeshulamBound
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.MeshulamUncertainty
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.PositiveChar
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.Rigidity
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.TaoUncertainty

/-!
# Chebotarev's prime-DFT minor dichotomy, DFT rigidity pincer, and Tao–Meshulam uncertainty

Umbrella re-export module for the purely algebraic (zero-`Real`, zero-`Complex`) formalization of
Chebotarev's prime-order discrete Fourier transform minor theorem, positive-characteristic minor
dichotomies, prime/composite DFT matrix rigidity bounds with `{-1, 0, 1}` rational cyclotomic
descent, and the finite-abelian-group Fourier uncertainty principles of Tao and Meshulam.

## Module layout

* `CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.Chebotarev`:
  `Cslib.ForMathlib.Matrix.rootDFTMatrix`, shifted-Taylor generalized Vandermonde valuation,
  Eisenstein
  irreducibility of `Cslib.ForMathlib.Matrix.primeCyclotomicRat`, Chebotarev's theorem over
  characteristic zero,
  and the characteristic-zero total-regularity dichotomy.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.PositiveChar`:
  all-characteristic complementary-minor duality, border minors (`k ≤ 2` or `p - 2 ≤ k`),
  unconditional total regularity for `n ∈ {1, 2, 3, 5}`, and the `p = 7` characteristic-`2`
  dichotomy.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.Rigidity`:
  discrete Reiman rank-`1` lower bound, universal `C_6`-spike rank-`1` upper bound, exact
  rigidities at `n ∈ {2, 3, 4, 5}`, sub-Reiman composite separations at `n ∈ {4, 6}`, Pillai
  periodic row-folding, all-rank Shokrollahi–Spielman–Stemann lower bound, and `{-1, 0, 1}`
  rational cyclotomic descent for `Cslib.ForMathlib.Matrix.cyclotomicPrimeDFTSquare ℚ p`.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.TaoUncertainty`:
  `Cslib.ForMathlib.Matrix.zmodDFT`, `Cslib.ForMathlib.Matrix.abelianDFT`, Tao's `p + 1` prime
  uncertainty inequality, bijective
  support attainment and scalar uniqueness (`Cslib.ForMathlib.Matrix.HasExactZModDFTSupport`), and
  the explicit
  `𝔽_8` characteristic-`2` counterexample at `p = 7`
  (`Cslib.ForMathlib.Matrix.IsCharTwoSevenCounterexample`).
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.MeshulamBound`:
  arithmetic properties of `Cslib.ForMathlib.Matrix.meshulamBound`, Donoho–Stark product bound,
  prime-quotient
  inductive step, prime-step minimizers, and divisor peeling across product orders.
* `CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.MeshulamUncertainty`:
  Meshulam's finite-abelian-group uncertainty lower bound, exact attainment for all `1 ≤ k ≤ n`,
  and the cyclic specialization `Cslib.ForMathlib.Matrix.zmodDFT_meshulam_pincer`
  (`Cslib.ForMathlib.Matrix.ZModDFTMeshulamPincer`).

## Implementation notes

* All submodules preserve `assert_not_exists Real` so downstream clients importing this umbrella
  remain purely algebraic.
* Downstream code may import either this umbrella module or any individual submodule under
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT`.

## References

* N. G. Chebotarev, 1926 (exact locator not verified offline).
* P. E. Frenkel, *Simple proof of Chebotarev's theorem on roots of unity*, 2004
  (arXiv:math/0312398v3, Theorem & Lemma 1 p. 1, Lemma 2 p. 2).
* T. Tao, *An uncertainty principle for cyclic groups of prime order*, Math. Res. Lett.
  12(1):121-127, 2005 (arXiv:math/0308286v6, Theorem 1.1 p. 2, Lemma 1.3 pp. 3-4).
* R. Meshulam, *An uncertainty inequality for finite abelian groups*, European J. Combin.
  27(1):63-67, 2006 (arXiv:math/0312407v1, Theorem 1.2 p. 2, Propositions 1.3-1.4 p. 3;
  consecutive-divisor lower bound `u(n, k)`).
* M. A. Shokrollahi, D. A. Spielman, and V. Stemann, *A remark on matrix rigidity*, Inform.
  Process. Lett. 64(6):283–285, 1997 (exact locator not verified offline).
-/

assert_not_exists Real
