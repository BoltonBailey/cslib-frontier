/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.PromiseProbabilisticPolynomial
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.PromiseProbabilisticTime
import CslibFrontier.Computability.Complexity.Classes.Padding.PromiseBPTIME
import CslibFrontier.Computability.Complexity.Classes.Time.PolyTime

/-!
# Collected results: native total-halting integer-degree `PromiseBPTIME` hierarchy
-/

register_result "promise-bptime-polynomial-hierarchy" where
  title := "Native total-halting integer-degree PromiseBPTIME hierarchy and separation from \
    PromiseBPP"
  topic := "time complexity"
  sources := [
    { paper := He2025,
      theorem := "Related: Corollary 5 and Corollary 4 (January 2025); Corollaries 6 and 5 \
        (Revision 1)",
      locator := "ECCC TR25-004, January 2025 PDF \
        (https://eccc.weizmann.ac.il/report/2025/004/download/) Corollary 4 (p. 4) and \
        Corollary 5 (p. 5); Revision 1 PDF \
        (https://eccc.weizmann.ac.il/report/2025/004/revision/1/download/) Definition 1 (p. 3) \
        and Corollaries 5–6 (p. 5)" }
  ]
  theorems := [
    Cslib.Complexity.PromiseBPTIME_pow_ssubset_PromiseBPTIME_pow,
    Cslib.Complexity.PromiseBPTIME_pow_ssubset_PromiseBPP,
    Cslib.Complexity.PromiseBPTIME_succ_pow_ssubset_PromiseBPTIME_succ_pow
  ]
  corollaries := [
    Cslib.Complexity.PromiseBPTIME_succ_pow_ssubset_PromiseBPTIME_succ_pow_of_le,
    Cslib.Complexity.PromiseBPTIME_pow_mul_subset_of_subset,
    Cslib.Complexity.mem_PromiseBPP_iff_exists_mem_PromiseBPTIME
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent primary-source check (not human review) by \
    source_18452_native on 2026-12-19 at commit 274ddb1ae4359e1a48241cc47646b8165fe069d9 \
    (https://github.com/cslib-community/cslib-frontier/pull/18452#issuecomment-7867456153). \
    Checked both pinned ECCC TR25-004 PDFs firsthand: January 2025 initial posting Corollary 4 \
    (p. 4) and Corollary 5 (p. 5), and Revision 1 Definition 1 (p. 3) and Corollaries 5–6 \
    (p. 5), confirming the positive integer-degree native total-halting framing, open bridge to \
    Revision 1's broader off-promise model, and open advice-free language hierarchy. Background \
    method references (Zak1983, FortnowSanthanam2006) were outside the source check."
  scope := "Native total-halting multi-tape fair-coin probabilistic promise time (PromiseBPTIME \
    encBits, constant factors absorbed) over binary words, restricted to natural-number \
    polynomial degrees 1 ≤ a < b (not arbitrary real exponents or general time-constructible \
    gaps f(n + 1) = o(g(n))). PromiseBPTIME_pow_ssubset_PromiseBPTIME_pow proves \
    PromiseBPTIME encBits (fun n => n ^ a) ⊂ PromiseBPTIME encBits (fun n => n ^ b), and \
    PromiseBPTIME_pow_ssubset_PromiseBPP proves PromiseBPTIME encBits (fun n => n ^ a) ⊂ \
    PromiseBPP encBits. Related result: S. He, ECCC TR25-004 (January 2025 Corollary 5 p. 5 and \
    Corollary 4 p. 4; Revision 1 Corollaries 6 and 5 p. 5). Model boundary (source-model \
    correspondence open): Lean's SolvesPromiseWithBoundedErrorInTime requires every probabilistic \
    branch to halt within the step bound on all encoded inputs (including instances outside the \
    promise), while enforcing the >= 2/3 correctness bound only on promised yes- and \
    no-instances; by contrast, ECCC TR25-004 Revision 1, Definition 1 (p. 3) leaves runtime and \
    behavior outside the promise unrestricted. Thus the upper bound is at least as strong as the \
    source model, while excluding a solver from the narrower native total-halting class does not \
    by itself exclude a solver in He's broader source model; a checked degree-preserving bridge \
    to that model remains open. The advice-free language hierarchy \
    BPTIME (n ^ a) ⊊ BPTIME (n ^ b) remains open and is not claimed. Background proof methods: \
    delayed diagonalization (Zak1983, not verified directly here) and translational padding \
    (FortnowSanthanam2006, Section 3.3, Lemma 5)."
