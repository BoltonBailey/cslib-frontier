/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.TuranPowerSum.PowerSumIdentity
public import CslibFrontier.Foundations.NumberTheory.TuranPowerSum.FirstMainTheorem

/-!
# Turán's Power-Sum Method

Umbrella module re-exporting foundational steps toward Turán's classical First Main Theorem on
generalized power sums, together with supporting polynomial-norm and combinatorial/analytic
constant bounds ([Turan1984]; [Montgomery1994]). Turán's Second Main Theorem and classical
analytic/algebraic applications are split into a stacked follow-up PR; downstream analytic number
theory consumers and `CslibFrontierResults/` registration (pending primary-source verification) are
tracked in #17938:

* `CslibFrontier.Foundations.NumberTheory.TuranPowerSum.PowerSumIdentity`: coefficient `ℓ¹`
  evaluation bound `norm_sum_eval_le_sum_norm_mul_sup`, homogeneous symmetric polynomial bound
  `norm_aeval_hsymm_fin_le`, truncated inverse product `truncInvProd` and
  `prod_one_sub_mul_truncInvProd`, Cayley–Hamilton power-sum annihilation
  `prod_X_sub_annihilates_powerSum`, and the analytic constant bound `turan_firstMain_const_le`.
* `CslibFrontier.Foundations.NumberTheory.TuranPowerSum.FirstMainTheorem`: foundational bounds for
  Turán's First Main Theorem (`firstMainTheorem_comb`, `firstMainTheorem`,
  `firstMainTheorem_m_zero`, and the generalized lower-radius version `firstMainTheorem_of_min_pos`)
  with constant `2 * Real.exp 1`.

## References

* [H. L. Montgomery, *Ten Lectures on the Interface Between Analytic Number Theory and Harmonic
  Analysis*][Montgomery1994]
* [P. Turán, *On a New Method of Analysis and Its Applications*][Turan1984]
-/
