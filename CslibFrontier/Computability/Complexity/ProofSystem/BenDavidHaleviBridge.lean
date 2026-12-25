/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.ProofSystem.BenDavidHaleviBridge.Forms
public import CslibFrontier.Computability.Complexity.ProofSystem.BenDavidHaleviBridge.Growth
public import CslibFrontier.Computability.Complexity.ProofSystem.BenDavidHaleviBridge.LevinCircuits
public import CslibFrontier.Computability.Complexity.ProofSystem.BenDavidHaleviBridge.Deductive
public import CslibFrontier.Computability.Complexity.ProofSystem.BenDavidHaleviBridge.Separations

/-!
# Levin-Search Block-Infinitely-Often Core and Abstract Ben-David–Halevi Deduction Steps

Barrel re-exporting the five submodules under `BenDavidHaleviBridge/`:

* `BenDavidHaleviBridge.Forms`: uniform machine-grounded `Π₁⁰`, `Σ₂⁰`, and `Π₂⁰` sentences
  (`Pi1Form`, `Pi1True`, `ComputesBool`, `Sigma2Form`, `Sigma2Form.fiber`, `hasBoundedRefutation`,
  `noFalseEmit`, `emitsFalseStep1`) and shared `ComputesBool` / `IsComputable` / `IsRE` combinators.
* `BenDavidHaleviBridge.Growth`: self-clocked total growth (`IsTotalGrowthDesc`, `TotalGrowthDesc`,
  `clockedGrowth`, `slowInverse`) and massive-interval `BlockInfinitelyOften` sub-interval transfer.
* `BenDavidHaleviBridge.LevinCircuits`: pointwise-specified `Σ₂⁰`/`Π₁⁰` encodings and unconditional
  massive-interval cores for `SAT` (via `SAT.dovetailStage`, inspired by [Levin1973]) and
  non-uniform Boolean circuits (`MCSP ∈ NP ⊆ EXP`, `SIZE`, and Natural Proofs usefulness
  [RazborovRudich1997]).
* `BenDavidHaleviBridge.Deductive`: minimal `True(Π₁⁰)` detachment (`Pi1TrueDetaches`),
  `ArithDeductiveSystem`, `pi1TrueExtension`, unconditional r.e. incompleteness for `Π₁⁰`, `Σ₂⁰`,
  and `T + True(Π₁⁰)` on `Π₂⁰`, `reArithSystem`, and concrete r.e. bridge axiom schemas.
* `BenDavidHaleviBridge.Separations`: Gödelian padded deciders (`godelPaddedFun`), exponential
  diagonal non-membership in `BlockInfinitelyOften`, `diagEasyForm`, and the unconditional
  sparse-spike `BlockInfinitelyOften(P) \ DTIME(2 ^ (n / 4))` separation (`jekyllHydeLanguage`).

## References

* S. Ben-David and S. Halevi, *On the Independence of P Versus NP*, Technion Computer Science
  Technical Report 714 (1992) (unpublished, unrefereed technical report; locator not verified
  against primary PDF).
* S. Aaronson, *Is P Versus NP Formally Independent?*, Bulletin of the EATCS 81 (2003), 109-136
  (unrefereed survey column; §3.1 Theorem 2 pp. 7-8 and §5 pp. 14-15, Lemma 3 p. 15 of author PDF).
* J. Hartmanis and J. E. Hopcroft, *Independence Results in Computer Science*, ACM SIGACT News
  8(4) (1976), 13–24 (unrefereed newsletter article; locator not verified against primary PDF).
* [L. A. Levin, *Universal Sequential Search Problems*][Levin1973].
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997].
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09].
-/
