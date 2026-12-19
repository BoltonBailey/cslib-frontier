/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Basic
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Completeness
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Pigeonhole
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Psatz
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Resolution
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Tseitin

/-!
# Static Sherali–Adams, Positivstellensatz bridge, and unconditional degree lower bounds

Umbrella module re-exporting the six focused submodules formalizing the **static Sherali–Adams**
proof system [Sherali and Adams][SheraliAdams1990]
[Dantchev, Martin and Rhodes][DantchevMartinRhodes2009]
[Fleming, Kothari and Pitassi][FlemingKothariPitassi2019]:

* `SheraliAdams.Basic`: conical juntas (`SheraliAdams.juntaPoly`), terms (`SheraliAdams.Term`),
  degree-`d` refutations (`SheraliAdams.Refutation`, `SheraliAdams.RefutableInDegree`), dual
  pseudo-expectations (`SheraliAdams.PseudoExpectation`), multilinear moment functionals, soundness,
  and locally consistent `0/1` distributions (`SheraliAdams.LocalDistribution`).
* `SheraliAdams.Psatz`: zero-loss `SA ≤ Psatz` simulation
  (`SOS.Psatz.RefutableInDegree.of_sheraliAdams`,
  `SOS.Psatz.RefutableInDegree.of_sheraliAdams_cnf`) and dual pseudo-expectation restriction
  (`SOS.Psatz.PseudoExpectation.sheraliAdams`).
* `SheraliAdams.Completeness`: CNF soundness (`SheraliAdams.not_satisfiable_of_refutableInDegree`)
  and degree-`(n + 1)` completeness (`SheraliAdams.refutableInDegree_of_not_satisfiable`,
  `SheraliAdams.exists_refutableInDegree_iff_not_satisfiable`).
* `SheraliAdams.Resolution`: constructive Resolution width-`w` to Sherali–Adams degree-`(w + 1)`
  simulation (`CNF.RefutableInWidth.sheraliAdams`).
* `SheraliAdams.Pigeonhole`: Dantchev–Martin–Rhodes unconditional `Ω(n)` lower bound on `PHP^m_n`
  (`SheraliAdams.le_of_refutableInDegree_pigeonhole`), matching `n + 1` upper bound
  (`SheraliAdams.refutableInDegree_add_one_pigeonhole`), and degree-`2` Positivstellensatz versus
  degree-`n` Sherali–Adams separation
  (`SheraliAdams.separation_sos_two_vs_sheraliAdams_pigeonhole`).
* `SheraliAdams.Tseitin`: unconditional `Ω(n)` Tseitin expander degree lower bounds
  (`SheraliAdams.minBalancedCut_le_of_tseitinFormula`,
  `SheraliAdams.exists_forall_refutableInDegree_tseitin_le`).

Shared internal decomposition scaffolding lives in `SheraliAdams.Decomp`, which is imported
privately by the submodules and never re-exported here.

## References

* [H. D. Sherali, W. P. Adams, *A Hierarchy of Relaxations between the Continuous and Convex Hull
  Representations for Zero-One Programming Problems*][SheraliAdams1990]
* [S. Dantchev, B. Martin, M. Rhodes, *Tight rank lower bounds for the Sherali–Adams proof
  system*][DantchevMartinRhodes2009]
* [N. Fleming, P. K. Kothari, T. Pitassi, *Semialgebraic Proofs and Efficient Algorithm
  Design*][FlemingKothariPitassi2019]
* [D. Grigoriev, E. A. Hirsch, D. V. Pasechnik, *Complexity of semialgebraic proofs*]
  [GrigorievHirschPasechnik2002]
-/
