/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.PPParityP
import CslibFrontier.Computability.Complexity.Classes.Oracle.ParityStage
import CslibFrontier.Computability.Complexity.Classes.Oracle.ParityUpperBound
import CslibFrontier.Foundations.BooleanAnalysis.XorMajorityThreshold

/-! # Collected results: an oracle where `⊕P^{PP}` is not contained in `PP^{⊕P}` -/

register_result "fortnow-pp-parityp-oracle" where
  title := "Fortnow: an oracle A such that ⊕P^{PP^A} is not contained in PP^{⊕P^A}"
  topic := "oracle complexity"
  sources := [
    { paper := Fortnow2026Oracle,
      theorem := "Theorem 4.2 (Problem 5.5: an oracle A with PP^{⊕P^A} strictly contained in \
        PSPACE^A, through a tally language in ⊕P^{PP^A} that is not in PP^{⊕P^A}), the \
        separation part, with Lemma 4.3 (first half) and Lemmas 4.4 to 4.6",
      locator := "Preprint of December 2026, Section 4 (pp. 18–22); Problem 5.5 is from \
        Hemaspaandra, Ramachandran and Zimand 1995" }
  ]
  theorems := [
    Cslib.Complexity.exists_oracle_xorMajorityLanguage_notMem_PPWithParityPOracle
  ]
  corollaries := [
    Cslib.Complexity.exists_oracle_parityPWithPPOracle_not_subset,
    Cslib.Complexity.xorMajorityLanguage_mem_parityP_ppOracle,
    Cslib.Complexity.ParityClaim.exists_stage,
    Cslib.Complexity.exists_assignment_not_majority,
    Cslib.BitString.not_forall_xorMajority_iff_threshold
  ]
  review := .externalAgentReviewed
  reviewNote := "codex-source-21467. Outside-fleet source check: \
    https://github.com/cslib-community/cslib-frontier/pull/21467#issuecomment-8011944074 \
    Audit baseline commit 44c32b908dd6. Source revision 50ed034c9c1a of fortnow/AI-Papers \
    (oracle-questions-resolved.pdf, SHA-256 \
    6b537de989662723bb165a0213f74abc4021a9013c265790905dd53e66a113c2), an unrefereed preprint \
    of December 2026 (AI-assisted by its own account). The check covers the separation and the \
    replacement tally witness, not the PSPACE^A inclusions."
  scope := "The theorem says that some oracle A has a tally language in ⊕P^{PP^A} (a language \
    decided by the parity of the accepted certificates of a polynomial-time machine with an \
    oracle in PP^A) that is not in PP^{⊕P^A} (decided by majority of the certificates of a \
    polynomial-time machine with an oracle in ⊕P^A). The general relativized polynomial-space \
    inclusions in CslibFrontier.Computability.Complexity.Classes.Oracle.PSPACECounting \
    (PSPACEWithOracle_subset_PSPACEWithOracle, PPWithOracle_subset_PSPACEWithOracle, \
    ParityPWithOracle_subset_PSPACEWithOracle) now supply the PP^{⊕P^A} ⊆ PSPACE^A and \
    ⊕P^{PP^A} ⊆ PSPACE^A combinators; what remains open is assembling the composed strict \
    containment PP^{⊕P^A} ⊊ PSPACE^A of Theorem 4.2, so this entry proves the separation \
    ⊕P^{PP^A} ⊄ PP^{⊕P^A}, the remark of the paper. Departures from the paper: the oracle is \
    obtained by choice from the stages of the \
    paper, not constructed; a level has 2^(m+1)-1 blocks of as many cells, a cell being \
    delimit u ++ v for two words u, v of m+1 bits that are not all true, in place of the paper's \
    m-1 and m+1; a block has a majority when at least 2^m of its cells are in A, which a PP^A \
    verifier decides with one spare accepted certificate. The proof follows the paper: a PP \
    machine with a ⊕P oracle, run on one level, is a threshold of ZMod 2 polynomials in the \
    cells of degree at most (its clock) times (the clock of the ⊕P machine) \
    (mem_lowDegree_accept_of_answers, mem_lowDegree_parityLanguage); a threshold of 2^t such \
    polynomials does not compute the xor of majorities of the blocks \
    (not_forall_xorMajority_iff_threshold, from the correlation bound of Chattopadhyay, \
    Hatami, Lee, Lovett, Tal and Viola already in the library), so some assignment of the \
    cells defeats the machine (exists_assignment_not_majority), and ParityClaim.exists_stage \
    fixes it at a large level. The blocks of the stages are assembled by exists_forall_of_blocks."
