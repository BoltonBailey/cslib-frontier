/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.TuranPowerSum.PowerSumIdentity
public import CslibFrontier.Foundations.NumberTheory.TuranPowerSum.FirstMainTheorem
public import CslibFrontier.Foundations.NumberTheory.TuranPowerSum.SecondMainTheorem
public import CslibFrontier.Foundations.NumberTheory.TuranPowerSum.Applications

/-!
# Turán's Power-Sum Method

Umbrella module re-exporting foundational steps toward Turán's classical First and Second Main
Theorems on generalized power sums, together with supporting polynomial-norm, Chebyshev
minimal-deviation, and analytic number theory bounds ([Turan1984]; [Montgomery1994];
[SosTuran1955]); downstream consumers and `CslibFrontierResults/` registration (pending
primary-source verification) are tracked in #17938:

* `CslibFrontier.Foundations.NumberTheory.TuranPowerSum.PowerSumIdentity`: coefficient `ℓ¹`
  evaluation bound `norm_sum_eval_le_sum_norm_mul_sup`, homogeneous symmetric polynomial bound
  `norm_aeval_hsymm_fin_le`, truncated inverse product `truncInvProd` and
  `prod_one_sub_mul_truncInvProd`, Cayley–Hamilton power-sum annihilation
  `prod_X_sub_annihilates_powerSum`, and the analytic constant bound `turan_firstMain_const_le`.
* `CslibFrontier.Foundations.NumberTheory.TuranPowerSum.FirstMainTheorem`: foundational bounds for
  Turán's First Main Theorem (`firstMainTheorem_comb`, `firstMainTheorem`,
  `firstMainTheorem_m_zero`, and the generalized lower-radius version `firstMainTheorem_of_min_pos`)
  with constant `2 * Real.exp 1`.
* `CslibFrontier.Foundations.NumberTheory.TuranPowerSum.SecondMainTheorem`: Chebyshev
  minimal-deviation bound on `[a, b]` (`exists_mem_Icc_prod_abs_sub_ge`), foundational bounds for
  Turán's Second Main Theorem with constant `8 * Real.exp 1` (`secondMainTheorem_of_antitone_pos`,
  `secondMainTheorem`), and the unordered unweighted variant `secondMainTheorem_one`.
* `CslibFrontier.Foundations.NumberTheory.TuranPowerSum.Applications`: cosine-sum lower bounds
  (`cos_sum_sup_ge`), continuous-time exponential polynomial lower bounds on `[a, a + d]`
  (`expPoly_sup_ge_of_firstMain`, `expPoly_sup_ge_of_secondMain`), complex-power exponential
  polynomial lower bounds `∑ j, b j * (x : ℂ) ^ (s j)` on `[X, X ^ B]` (`dirichletPoly_sup_ge`),
  and uniqueness for shifted vanishing power sums (`powerSum_eq_zero_forall_of_Icc_eq_zero`,
  `eq_zero_of_powerSum_Icc_eq_zero`).

## References

* [H. L. Montgomery, *Ten Lectures on the Interface Between Analytic Number Theory and Harmonic
  Analysis*][Montgomery1994]
* [V. T. Sós and P. Turán, *On some new theorems in the theory of Diophantine
  approximations*][SosTuran1955]
* [P. Turán, *On a New Method of Analysis and Its Applications*][Turan1984]
-/
