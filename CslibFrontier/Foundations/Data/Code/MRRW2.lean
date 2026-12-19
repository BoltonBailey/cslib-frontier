/-
Copyright (c) 2026 Contributors to cslib-frontier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Contributors to cslib-frontier
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.MRRW2.Hahn
public import CslibFrontier.Foundations.Data.Code.MRRW2.Scheme
public import CslibFrontier.Foundations.Data.Code.MRRW2.Finite
public import CslibFrontier.Foundations.Data.Code.MRRW2.Asymptotic

/-!
# The second McEliece–Rodemich–Rumsey–Welch (MRRW2) bound

Barrel module re-exporting the Johnson-scheme Hahn polynomial linear programming machinery for
constant-weight binary codes [Delsarte1973] [McElieceRodemichRumseyWelch1977] and the second
McEliece–Rodemich–Rumsey–Welch (`MRRW2`) asymptotic rate upper bound:

* `CslibFrontier.Foundations.Data.Code.MRRW2.Hahn`: Johnson-scheme Hahn weights, multiplicities,
  normalized Hahn polynomials `Cslib.Code.hahnQNorm`, discrete orthogonality, three-term
  recurrence, and Christoffel–Darboux identity `Cslib.Code.hahn_christoffel_darboux`.
* `CslibFrontier.Foundations.Data.Code.MRRW2.Scheme`: Johnson-scheme Gram matrix positive
  semidefiniteness (`Cslib.Code.sum_sum_hahnQNorm_nonneg`) and Delsarte linear programming bounds
  for constant-weight binary codes (`Cslib.Code.cw_delsarte_lp_bound_prod`,
  `Cslib.Code.cw_bitstring_delsarte_lp_bound_prod`).
* `CslibFrontier.Foundations.Data.Code.MRRW2.Finite`: constant-weight sphere averaging, smallest
  Hahn root interlacing and Rayleigh-quotient window bound
  (`Cslib.Code.hahnSmallestRoot_le_window`), finite MRRW2 code-size bounds
  (`Cslib.Code.mrrw2_cw_card_le`, `Cslib.Code.mrrw2_code_card_le`), and computable rational dual
  certificates (`Cslib.Code.hahnDualValue`, `Cslib.Code.cw_card_le_of_hahnDualValue_nonpos`,
  `Cslib.Code.card_le_of_hahnDualValue_nonpos`).
* `CslibFrontier.Foundations.Data.Code.MRRW2.Asymptotic`: asymptotic MRRW2 rate bound
  `Cslib.Code.mrrw2Rate`, `Cslib.Code.eventually_rate_le_mrrw2`, and strict separation
  `Cslib.Code.mrrw2Rate_lt_mrrw1Rate` below `Cslib.Code.mrrw1Rate` on `(0, 1 / 4]`.

## References

* [R. J. McEliece, E. R. Rodemich, H. Rumsey Jr., L. R. Welch, *New Upper Bounds on the Rate of a
  Code via the Delsarte--MacWilliams Inequalities*][McElieceRodemichRumseyWelch1977]
* [P. Delsarte, *An Algebraic Approach to the Association Schemes of Coding Theory*][Delsarte1973]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
-/
