/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module  -- shake: keep-all
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Frege.TreeKEval.DMFrege
public import CslibFrontier.Logics.Propositional.Frege.TreeKEval.Engine
public import CslibFrontier.Logics.Propositional.Frege.TreeKEval.Soundness
public import CslibFrontier.Logics.Propositional.Frege.TreeKEval.Simulation

/-!
# Shared unbounded-fan-in De Morgan `AC⁰`-Frege (`DMFrege`) and matching-tree `k`-evaluation engine

Umbrella module re-exporting the bounded-depth Frege (`AC⁰`-Frege) matching-tree `k`-evaluation
framework:

* `CslibFrontier.Logics.Propositional.Frege.TreeKEval.DMFrege`: De Morgan formulas (`DMFormula`),
  normalization (`mkOr`/`mkAnd`/`mkImp`/`IsNormal`), `DMFrege`, Resolution simulation
  (`CNF.IsProof.dmFrege`), and normalized Hilbert `Frege` translation (`Formula.toDM`,
  `Formula.altDepth`, `IsAxiom.exists_schema`).
* `CslibFrontier.Logics.Propositional.Frege.TreeKEval.Engine`: `stageBound`, stretched-exponential
  asymptotics, `TreeSystem`, and `TreeKEval`.
* `CslibFrontier.Logics.Propositional.Frege.TreeKEval.Soundness`: parametric `DMFrege` and
  Hilbert `Frege` size lower bounds (`two_pow_le_dmProofSize_of_treeKEval`,
  `two_pow_le_fregeProofSize_of_treeKEval`).
* `CslibFrontier.Logics.Propositional.Frege.TreeKEval.Simulation`: depth-preserving,
  quadratic-size `Frege → DMFrege` simulations (`IsProof.toDMFrege`, `IsProof.toDMFrege_of_cnf`).

## References

* [T. Pitassi, P. Beame, R. Impagliazzo, *Exponential lower bounds for the pigeonhole
  principle*][PitassiBeameImpagliazzo1993]
* [J. Krajíček, P. Pudlák, A. Woods, *An exponential lower bound to the size of bounded depth Frege
  proofs of the pigeonhole principle*][KrajicekPudlakWoods1995]
* [X. Fu, A. Urquhart, *Simplified lower bounds for propositional proofs*][FuUrquhart1996]
* [P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, P. Pudlák, *Lower Bounds on Hilbert's
  Nullstellensatz and Propositional Proofs*][BeameEtAl1996]
-/
