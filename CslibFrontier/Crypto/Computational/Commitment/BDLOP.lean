/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Commitment.BDLOP.Basic
public import CslibFrontier.Crypto.Computational.Commitment.BDLOP.Binding
public import CslibFrontier.Crypto.Computational.Commitment.BDLOP.Hiding
public import CslibFrontier.Crypto.Computational.Commitment.BDLOP.SigmaProofs

/-!
# BDLOP Lattice Commitments and Algebraic Sigma Relation Proofs

Umbrella module re-exporting the BDLOP (Baum–Damgård–Lyubashevsky–Oechsner–Peikert) commitment
scheme over the negacyclic ring `R_q = ℤ_q[X] / (X^d + 1)` (`Negacyclic (ZMod q) d`), with
systematic Hermite-normal-form keys used uniformly across both binding and hiding:

* `A₁ = [I_{n_b} | A'₁₁ | A'₁₂] = ModuleSIS.hermiteMatrix A₁_right` (`n_b × (n_b + l + k_s)`),
* `A₂ = [0_{l × n_b} | I_l | A₂_right]` (`l × (n_b + l + k_s)`),
* commitment `com = ⟨A₁ · r, A₂ · r + m⟩` (`BDLOPCommitment`).

The development is organized into four cohesive sub-modules:

1. `BDLOP.Basic`: keys, commitments, relaxed openings (`IsBDLOPRelaxedOpening`), systematic HNF
   keys (`bdlopSystematicKey`, `bdlopSystematicKeyLaw`), deterministic kernel extraction
   (`bdlop_binding_of_moduleSIS`), and canonical key/commitment encodings.
2. `BDLOP.Binding`: uniform strict-PPT binding reduction (`bdlopBindingToHermiteSIS`,
   `isPPT_bdlopBindingToHermiteSIS`) bounding `bdlopBindingExperiment` by
   `ModuleSIS.hermiteExperiment` plus `(l * k_s * d) / 2 ^ prec` from modular sampling.
3. `BDLOP.Hiding`: concrete non-adaptive hiding bound (`bdlop_hiding_advantage_le_moduleLWE`),
   asymptotic non-adaptive fixed-family hiding (`bdlop_hiding_indistinguishable_uniform`,
   `bdlop_hiding_indistinguishable`), and two-stage adaptive chosen-message computational hiding
   (`bdlop_adaptive_hiding`) from `DecisionModuleLWEWith`.
4. `BDLOP.SigmaProofs`: non-ZK completeness, 2- or 3-challenge relaxed soundness extraction, and
   algebraic transcript simulation (`bdlopLinSim`, `bdlopMulSim`) for exact openings,
   hidden-message openings, linear relations `m₃ = α * m₁ + β * m₂ + γ`, and auxiliary-commitment
   masked multiplicative checks `m₃ = m₁ * m₂`.

## Scope

* **No zero-knowledge proof**: this subsystem proves completeness, relaxed soundness extraction,
  and algebraic transcript reconstruction for the sigma verifier equations only. Full statistical
  or computational honest-verifier zero-knowledge (rejection sampling over bounded-norm aborts,
  and hiding of the auxiliary commitment `com₀` in `BDLOPMulCommit`) is outside scope.
* **Binding scope**: `bdlop_binding_succProbability_le_hermiteExperiment` reduces systematic-key
  relaxed binding via an `IsPPT`-certified solver to `ModuleSIS.hermiteExperiment`
  (`CslibFrontier.Crypto.Computational.SIS.Hermite`). `CslibFrontier` currently provides
  asymptotic `ModuleSIS` (`CslibFrontier.Crypto.Computational.SIS.Module`) only for unstructured
  uniform matrices and has no asymptotic Hermite Module-SIS assumption; bridging uniform and
  Hermite `ModuleSIS` requires invertible-subblock probabilities (not proved here).
* **Hiding scope**: `bdlop_adaptive_hiding` proves asymptotic two-stage adaptive chosen-message
  computational hiding against uniform strict-PPT `Encryption.AdversaryOf (List (List ℕ))`
  adversaries via the certified distinguisher `bdlopAdaptiveHidingDistinguisher`;
  `bdlopHidingGame`, `bdlop_hiding_indistinguishable_uniform`, and `bdlop_hiding_indistinguishable`
  are non-adaptive fixed-message formulations. All hiding games and ensembles use exact-uniform
  `bdlopSystematicKeyLaw` and arbitrary randomness laws matching `DecisionModuleLWEWith`, without
  fair-coin PPT KeyGen/Commit samplers; `bdlop_hiding_advantage_le_moduleLWE` exports a `≤` bound
  (from exact game equalities) with an uncertified `ProbComp.uniform` reduction over `ZMod q`.
* **Reference attribution**: `[BaumDLOP2018]` is cited only as background for the commitment and
  masked-product construction; the primary PDF was not locally opened, so no internal theorem,
  section, or lemma locators are attributed here.

## Main definitions

* `Cslib.Crypto.BDLOPKey`, `Cslib.Crypto.BDLOPCommitment`, `Cslib.Crypto.BDLOPRelaxedOpening`,
  `Cslib.Crypto.BDLOPBindingOutput`: BDLOP keys, commitments, relaxed openings, and binding
  adversary outputs.
* `Cslib.Crypto.bdlopCommit`, `Cslib.Crypto.IsBDLOPRelaxedOpening`,
  `Cslib.Crypto.bdlopSystematicKey`, `Cslib.Crypto.bdlopSystematicKeyLaw`: commitment evaluation,
  relaxed opening verification, and shared systematic key distribution.
* `Cslib.Crypto.bdlopBindingExperiment`, `Cslib.Crypto.bdlopBindingToHermiteSIS`,
  `Cslib.Crypto.bdlopHidingGame`, `Cslib.Crypto.bdlopFromLWESample`,
  `Cslib.Crypto.bdlopHidingEnsemble`, `Cslib.Crypto.bdlopUniformEnsemble`,
  `Cslib.Crypto.bdlopMsgOfResidues`, `Cslib.Crypto.bdlopAdaptiveHidingGame`,
  `Cslib.Crypto.bdlopAdaptiveHidingDistinguisher`: binding/hiding games, Module-LWE sample
  embedding, asymptotic ensembles, and adaptive hiding reduction.
* `Cslib.Crypto.BDLOPOpeningVerify`, `Cslib.Crypto.BDLOPHiddenOpeningVerify`,
  `Cslib.Crypto.bdlopExtractedOpening`, `Cslib.Crypto.BDLOPTripleRelaxedExtraction`,
  `Cslib.Crypto.bdlopAugmentedMatrix`, `Cslib.Crypto.BDLOPLinCommit`,
  `Cslib.Crypto.BDLOPLinVerify`, `Cslib.Crypto.BDLOPMulCommit`, `Cslib.Crypto.BDLOPMulResponse`,
  `Cslib.Crypto.BDLOPMulVerify`, `Cslib.Crypto.bdlopLinSim`, `Cslib.Crypto.bdlopMulSim`: algebraic
  sigma protocol messages, verifiers, and transcript simulators.

## Main results

* `Cslib.Crypto.bdlopCommit_isBDLOPRelaxedOpening`, `Cslib.Crypto.bdlop_binding_of_moduleSIS`,
  `Cslib.Crypto.isPPT_bdlopBindingToHermiteSIS`,
  `Cslib.Crypto.bdlop_binding_succProbability_le_hermiteExperiment`.
* `Cslib.Crypto.bdlop_hiding_advantage_le_moduleLWE`,
  `Cslib.Crypto.bdlop_hiding_indistinguishable_uniform`,
  `Cslib.Crypto.bdlop_hiding_indistinguishable`,
  `Cslib.Crypto.isPPT_bdlopAdaptiveHidingDistinguisher`,
  `Cslib.Crypto.bdlop_adaptive_hiding`.
* `Cslib.Crypto.bdlop_openingProof_complete`, `Cslib.Crypto.bdlop_openingProof_specialSound`,
  `Cslib.Crypto.bdlop_hiddenOpeningProof_specialSound`,
  `Cslib.Crypto.bdlop_relaxedOpening_of_augmentedSolution`,
  `Cslib.Crypto.bdlop_linProof_complete`, `Cslib.Crypto.bdlop_linProof_relaxedSound`,
  `Cslib.Crypto.bdlopLinVerify_bdlopLinSim`,
  `Cslib.Crypto.bdlop_mulProof_complete`, `Cslib.Crypto.bdlop_mulProof_relaxedSound`,
  `Cslib.Crypto.bdlopMulVerify_bdlopMulSim`.

## Implementation notes

* Multi-conjunct predicates (`IsBDLOPRelaxedOpening`, `BDLOPOpeningVerify`,
  `BDLOPHiddenOpeningVerify`, `BDLOPLinVerify`, `BDLOPMulVerify`, and
  `BDLOPTripleRelaxedExtraction`) are `Prop`-valued `structure`s with named fields.
* `BDLOP.SigmaProofs` depends only on `BDLOP.Basic` and does not pull in `PolyTime` or
  `ModuleLWE` imports; `BDLOP.Hiding` privately imports `BDLOP.Binding` solely to reuse the
  systematic-key residue builders.

## References

Background construction (primary PDF was not locally opened for internal locators):

* [C. Baum, I. Damgård, V. Lyubashevsky, S. Oechsner, and C. Peikert, *More Efficient
  Commitments from Structured Lattice Assumptions*][BaumDLOP2018], SCN 2018.
-/
