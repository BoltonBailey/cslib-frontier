/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Threshold.TC0GapCAPPClosure.Defs
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.TC0GapCAPPClosure.SparseBootstrapping
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.TC0GapCAPPClosure.WinWinDerand
public import CslibFrontier.Computability.Circuit.Boolean.Threshold.TC0GapCAPPClosure.LowerBounds

/-!
# Subexponential `TC⁰`-GapCAPP and Subexponential-Error Sparse `TC⁰`-CAPP Closure

Umbrella re-export of the four public `TC0GapCAPPClosure` submodules formalizing the Williams–IKW
closure from all-lengths subexponential-time `TC⁰` circuit acceptance probability approximation
(`HasForallSubexpTC0GapCAPP`) to subexponential nondeterministic derandomization and
`NEXP` / `NTIME(2^{n^{1/t}})` / `NE` / `E^NP ⊄ TC⁰` ([Williams2014], Section 5;
[ImpagliazzoKabanetsWigderson2002], Theorem 1.1; [ChenTell2019], Section 1), together with an
elementary sparse-circuit subexponential-error-rate bootstrapping step
(`HasSubexpErrorSparseDepthCAPP` / `HasSubexpErrorSparseTC0CAPP`):

* `TC0GapCAPPClosure.Defs`: public definitions `HasForallSubexpDepthGapCAPP`,
  `HasForallSubexpTC0GapCAPP`, `HasSubexpErrorSparseDepthCAPP`, and `HasSubexpErrorSparseTC0CAPP`.
* `TC0GapCAPPClosure.SparseBootstrapping`: elementary majority-repetition bootstrapping
  `hasForallSubexpDepthGapCAPP_of_hasSubexpErrorSparseDepthCAPP` and non-degenerate depth-1
  CAPP witness.
* `TC0GapCAPPClosure.WinWinDerand`: win-win subexponential nondeterministic derandomization
  `winWin_P_not_subset_TC0_or_subexp_nondet_derand_of_hasForallSubexpTC0GapCAPP`.
* `TC0GapCAPPClosure.LowerBounds`: conditional `NEXP`, `NTIME(2^{n^{1/t}})`, `NE`, and `ENP`
  lower bounds against unweighted `TC0`
  (`exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasForallSubexpTC0GapCAPP`,
  `exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasSubexpErrorSparseTC0CAPP`).

## Main definitions

* `HasForallSubexpDepthGapCAPP`
* `HasForallSubexpTC0GapCAPP`
* `HasSubexpErrorSparseDepthCAPP`
* `HasSubexpErrorSparseTC0CAPP`

## Main results

* `hasForallSubexpDepthGapCAPP_of_hasSubexpErrorSparseDepthCAPP`
* `winWin_P_not_subset_TC0_or_subexp_nondet_derand_of_hasForallSubexpTC0GapCAPP`
* `exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasForallSubexpTC0GapCAPP`
* `exists_mem_NEXP_NTIME_NE_ENP_notMem_TC0_of_hasSubexpErrorSparseTC0CAPP`

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, JACM 2014, Section 5][Williams2014]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In Search of an Easy Witness*, JCSS 2002,
  Theorem 1.1][ImpagliazzoKabanetsWigderson2002]
* [L. Chen, R. Tell, *Bootstrapping Results for Threshold Circuits "Just Beyond" Known Lower
  Bounds*, STOC 2019 / ECCC TR18-199, Sections 1 and 5][ChenTell2019]
-/
