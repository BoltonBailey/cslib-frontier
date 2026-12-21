/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate


public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.PinelisMartingale.Smoothness
public import CslibFrontier.Foundations.Probability.PinelisMartingale.MartingaleBounds
public import CslibFrontier.Foundations.Probability.PinelisMartingale.Yurinskii

/-!
# Pinelis (1994) 2-smooth Banach-space martingale and Yurinskii tail inequalities

This umbrella module re-exports the `(2, D)`-uniform smoothness machinery, martingale tail
inequalities, and separable-Banach-space Yurinskii concentration bounds from [Pinelis1994]
(*Ann. Probab.* 22(4), 1679–1706; cross-checked against `arXiv:1208.2200v2`).

Note on Theorems 3.3 and 8.6 in [Pinelis1994]: the published 1994 print text misprints the
Bernstein denominator as `B² + B √(B² + 2 Γ r)` (omitting the `+ Γ r` term), which is corrected in
[Pinelis1999] (`Ann. Probab.` 27(4), p. 2119). Pinelis's own variational bound
`-λ r + B² λ² / (2 (1 - λ Γ))` (`0 ≤ λ < 1 / Γ`) minimizes to
`-r² / (B² + Γ r + B √(B² + 2 Γ r))`, which we prove here and illustrate with a concrete discrete
martingale counterexample in `MartingaleBounds` showing that the misprinted denominator fails.

## Submodules

* `CslibFrontier.Foundations.Probability.PinelisMartingale.Smoothness`: `(2, D)`-uniform
  smoothness (`IsTwoSmooth`), Hilbert and `L^q` (`q ≥ 2`) instances, Fréchet differentiability of
  `‖x‖² / 2`, Proposition 2.5 (`L²` bound, pp. 1682–1683), and Section 3 one-step `cosh`
  inequalities (Theorem 3.2 proof step, pp. 1684–1685, and Wronskian step used for Theorem 3.5,
  p. 1687).
* `CslibFrontier.Foundations.Probability.PinelisMartingale.MartingaleBounds`: stopping-time
  `cosh` supermartingale, finite-horizon (`k ≤ n`) Theorems `3.1` (p. 1684, the `Ψ = ‖·‖`
  specialization of Theorem `3.2 (3.1)–(3.2)`, pp. 1684–1685), `3.3` (p. 1686; [Pinelis1999],
  p. 2119, with summed conditional moments), `3.4 (3.4)–(3.5)` (pp. 1686–1687, Bennett), and
  `3.5` (p. 1687, Hoeffding), plus the discrete counterexample to the misprinted 1994 Bernstein
  denominator.
* `CslibFrontier.Foundations.Probability.PinelisMartingale.Yurinskii`: two-sided non-maximal
  Yurinskii-type concentration bounds for `|‖∑_i X_i‖ - 𝔼‖∑_i X_i‖|` (the `x = 0` independent-sum
  special case in arbitrary separable Banach spaces without smoothness, combining [Pinelis1994]
  Section 5 pp. 1690–1691 and `arXiv:1208.2200v2` Lemma 5.2 pp. 16–17 with the Section 8
  Theorems 8.5–8.7 pp. 1703–1704 MGF method and [Pinelis1999] p. 2119), plus a McDiarmid/Hoeffding
  corollary.

## Main results

* `Cslib.ForMathlib.Probability.IsTwoSmooth`: `(2, D)`-uniform smoothness `(2.1)` (p. 1680).
* `Cslib.ForMathlib.Probability.isTwoSmooth_of_innerProductSpace`: Hilbert spaces are
  `(2, 1)`-smooth.
* `Cslib.ForMathlib.Probability.isTwoSmooth_lp`: `L^q` spaces (`q ≥ 2`) are `(2, √(q - 1))`-smooth
  (Proposition 2.1, pp. 1680–1681).
* `Cslib.ForMathlib.Probability.IsTwoSmooth.exists_hasFDerivAt_half_sq_norm`: `D²`-Lipschitz
  Fréchet derivative of `x ↦ ‖x‖² / 2` in `(2, D)`-smooth spaces (direct unsmoothed
  convex-analytic substitute for Lemma 2.2 / Remark 2.4, pp. 1682–1683; `arXiv:1208.2200v2`,
  pp. 5, 7).
* `Cslib.ForMathlib.Probability.IsTwoSmooth.integral_norm_sq_le`: Proposition 2.5 (`L²` bound,
  pp. 1682–1683).
* `Cslib.ForMathlib.Probability.IsTwoSmooth.condExp_cosh_norm_add_le`,
  `Cslib.ForMathlib.Probability.IsTwoSmooth.condExp_cosh_norm_add_le_cosh`: one-step `cosh`
  inequalities (Section 3: Theorem 3.2 proof step, pp. 1684–1685, and direct Wronskian step used
  for Theorem 3.5, p. 1687).
* `Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_exp_prod`,
  `Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_exp`: finite-horizon
  Theorem `3.1` (p. 1684; `Ψ = ‖·‖` specialization of Theorem `3.2 (3.1)–(3.2)`, pp. 1684–1685).
* `Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_bernstein`: Theorem `3.3`
  (p. 1686; corrected Bernstein denominator from [Pinelis1999], p. 2119).
* `Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_bennett`,
  `Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_bennett_pow`: Theorem
  `3.4 (3.4)–(3.5)` (pp. 1686–1687).
* `Cslib.ForMathlib.Probability.IsTwoSmooth.measureReal_sup_norm_ge_le_hoeffding`: Theorem `3.5`
  (p. 1687).
* `Cslib.ForMathlib.Probability.yurinskii_integral_exp_sub_mean_le`,
  `Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_exp`,
  `Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_bernstein`,
  `Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_bennett`,
  `Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_bennett_pow`,
  `Cslib.ForMathlib.Probability.yurinskii_measureReal_abs_sub_ge_le_hoeffding`: non-maximal `x = 0`
  independent-sum Yurinskii-type concentration bounds (Section 5 / `arXiv:1208.2200v2` Lemma 5.2
  with Section 8 Theorems 8.5–8.7 one-step MGF method, plus McDiarmid/Hoeffding corollary).

## References

* [I. Pinelis, *Optimum bounds for the distributions of martingales in Banach spaces*][Pinelis1994],
  *The Annals of Probability* 22(4), 1679–1706 (1994), Sections 2–3, 5, and 8
  (with `arXiv:1208.2200v2` Lemma 5.2).
* [I. Pinelis, *Correction: "Optimum bounds for the distributions of martingales in Banach
  spaces"*][Pinelis1999],
  *The Annals of Probability* 27(4), 2119 (1999).
-/
