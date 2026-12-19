/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module  -- shake: keep-all
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Formula
public import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Proof
public import CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.PHP

/-!
# One-sided Tait-style `TC⁰`-Frege: soundness, completeness, and stretched-exponential separation
from `AC⁰`-Frege

Umbrella module re-exporting the one-sided Tait-style bounded-depth threshold Frege proof system
(`Cslib.Logic.PL.TCFormula` and `Cslib.Logic.PL.TC0Frege.IsProof`), its `PHP^{n+1}_n` refutation,
and its stretched-exponential separation from bounded-depth `AC⁰`-Frege (`PHP.DMFrege.IsProof`):

* `CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Formula`: `TCFormula` syntax, Boolean
  semantics, pushed-down De Morgan/threshold negation duality, tree-node size, connective depth,
  and exact embeddings `TCFormula.ofDM` and `TCFormula.ofClause`.
* `CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.Proof`: `TC0Frege.IsRule`,
  `TC0Frege.IsProof` via `LineProof`, soundness, exact embedding `PHP.DMFrege.IsProof.toTC0Frege`,
  depth-`1` linear-line simulation of Resolution, and depth-`1` CNF completeness.
* `CslibFrontier.Logics.Propositional.Frege.ThresholdFrege.PHP`: `TC0Frege.phpHypotheses`,
  `TC0Frege.phpSizeBound`, the explicit depth-`3`, `2000 * (n + 2)^5` tree-node-count `TC0Frege`
  refutation `TC0Frege.pigeonhole_refutableInDepthAndSize`, and the unconditional
  stretched-exponential separation from bounded-depth `PHP.DMFrege`.

## Main definitions

* `Cslib.Logic.PL.TCFormula`: threshold De Morgan formulas with `eval`, `neg`, `subSize`, `depth`,
  `ofDM`, `ofClause`.
* `Cslib.Logic.PL.TC0Frege.IsRule`, `Cslib.Logic.PL.TC0Frege.rules`,
  `Cslib.Logic.PL.TC0Frege.IsProof`, `Cslib.Logic.PL.TC0Frege.proofSize`,
  `Cslib.Logic.PL.TC0Frege.RefutableInDepthAndSize`.
* `Cslib.Logic.PL.TC0Frege.phpHypotheses`, `Cslib.Logic.PL.TC0Frege.phpSizeBound`.

## Main results

* `Cslib.Logic.PL.TC0Frege.rules_sound`, `Cslib.Logic.PL.TC0Frege.IsProof.eval`,
  `Cslib.Logic.PL.CNF.not_satisfiable_of_tc0frege`, `Cslib.Logic.PL.CNF.IsProof.tc0frege`,
  `Cslib.Logic.PL.CNF.exists_tc0frege_refutation_iff_not_satisfiable`: soundness, depth-`1`
  linear-line simulation of Resolution, and depth-`1` completeness on CNFs.
* `Cslib.Logic.PL.PHP.DMFrege.IsProof.toTC0Frege`: exact embedding of `AC⁰`-Frege into
  `TC⁰`-Frege preserving depth and total tree-node size.
* `Cslib.Logic.PL.TC0Frege.pigeonhole_refutableInDepthAndSize`: explicit depth-`3`,
  `2000 * (n + 2)^5` tree-node-count `TC0Frege` refutation of `PHP^{n+1}_n`.
* `Cslib.Logic.PL.TC0Frege.stretchedExponential_separation_from_DMFrege`,
  `Cslib.Logic.PL.TC0Frege.not_exists_polynomiallyBounded_dmFrege_simulates_pigeonhole`:
  unconditional stretched-exponential separation of depth-`3` `TC0Frege` over bounded-depth
  `PHP.DMFrege` on `PHP^{n+1}_n` under tree-node-count size.

## References

* [M. L. Bonet, T. Pitassi, R. Raz, *On interpolation and automatization for Frege systems*]
  [BonetPitassiRaz2000]
* [T. Pitassi, P. Beame, R. Impagliazzo, *Exponential lower bounds for the pigeonhole
  principle*][PitassiBeameImpagliazzo1993]
* [J. Krajíček, P. Pudlák, A. Woods, *An exponential lower bound to the size of bounded depth
  Frege proofs of the pigeonhole principle*][KrajicekPudlakWoods1995]
-/
