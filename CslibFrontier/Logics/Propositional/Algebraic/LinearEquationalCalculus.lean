/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.LinearEquationalCalculus.BoundedWeight
public import CslibFrontier.Logics.Propositional.Algebraic.LinearEquationalCalculus.MonotoneRight
public import CslibFrontier.Logics.Propositional.Algebraic.LinearEquationalCalculus.ResLin
public import CslibFrontier.Logics.Propositional.Algebraic.LinearEquationalCalculus.Resolution

/-!
# Linear Equational Calculus (`LEC`), Monotone `ℬ`-Side Semantic Interpolation, and
Resolution Theorem 6.1 via `SemanticDerivation`

Barrel re-exporting the four public submodules under `LinearEquationalCalculus/` (backed by the
privately imported player-swap and CNF interpolation bridge `LinearEquationalCalculus.Internal`):

* `LinearEquationalCalculus.MonotoneRight`: dual `ℬ`-side monotone semantic interpolation
  (`SemanticDerivation.SearchRight`, `SemanticDerivation.monotoneCommComplexityRight`,
  `IsSemanticRefutation.exists_monotone_circuit_right`,
  `IsSemanticRefutation.exists_monotone_circuit_of_monotoneCommComplexityRight_le`) and its
  Cutting Planes `ℬ`-side client (`CuttingPlanes.ecomplexity_memLeft_holds_le`,
  `CuttingPlanes.ecomplexity_searchRight_holds_le`,
  `CuttingPlanes.exists_separates_of_isProof_cliqueColoring_right`)
  [Krajíček, Definition 4.3, Theorem 5.1 & Theorem 6.4][Krajicek1997].
* `LinearEquationalCalculus.Resolution`: Krajíček Theorem 6.1 Resolution feasible interpolation
  via `SemanticDerivation` (`CNF.sharedVars`, clause communication bounds, and
  `CNF.IsProof.exists_*_via_semanticDerivation`) [Krajíček, Theorem 6.1][Krajicek1997].
* `LinearEquationalCalculus.BoundedWeight`: variable relabelling and cleared-integer-weight
  certificates (`ResLin.LinEq.relabel`, `ResLin.LinEq.HasClearedWeight`), `ResLin.IsProof` as a
  semantic refutation, linear-clause communication bounds over finite rings/`ℤ`/`ℚ`, and
  bounded-weight feasible interpolation for canonical `LinearEquationalCalculus` over `ℤ` and `ℚ`
  (`LinearEquationalCalculus.exists_circuit_int`, `LinearEquationalCalculus.exists_circuit_rat`)
  [Krajíček, remark after Theorem 6.3][Krajicek1997].
* `LinearEquationalCalculus.ResLin`: general and monotone feasible interpolation for bounded
  multi-variable width `Res(lin_R)` (`ZMod p`, `ℤ`, `ℚ`), non-vacuous zero-multi-variable
  compilation of Resolution proofs (`ResLin.exists_isProof_multiVar_zero_of_isProof`,
  `ResLin.exists_isProof_multiVar_zero_cliqueColoring`), and unconditional exponential
  `2 ^ Ω(n^{1/4})` `CNF.cliqueColoring` lower bounds over `ZMod p`, `ℤ`, and `ℚ`
  [AlonBoppana1987; Krajicek1997].

## References

* [N. Alon, R. B. Boppana, *The monotone circuit complexity of Boolean functions*][AlonBoppana1987]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
-/
