/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.PH.LowHierarchy

/-!
# Low and high hierarchies in NP
-/

register_result "low-high-hierarchy-np" where
  title := "Schöning's low and high hierarchies in NP: base levels (Turing-complete High₀ \
    variant), monotonicity, and collapse"
  topic := "structural complexity"
  sources := [
    { paper := Schoening1983,
      theorem := "Definition 4.1, Theorems 4.2–4.3 (with k = 0 Turing-complete remark), and \
        Theorem 5.1",
      locator := "JCSS 27(1), §2 p. 15, Definition 4.1 p. 20, Theorem 4.2 pp. 20–21 and remark \
        p. 21, Theorem 4.3 p. 21, Theorem 5.1 p. 24" }
  ]
  theorems := [
    Cslib.Complexity.LowP_mono,
    Cslib.Complexity.HighP_mono,
    Cslib.Complexity.LowP_zero,
    Cslib.Complexity.LowP_one,
    Cslib.Complexity.mem_HighP_zero_iff_SAT_mem_PWithOracle,
    Cslib.Complexity.NPComplete.mem_HighP_zero,
    Cslib.Complexity.PH_eq_SigmaP_of_mem_LowP_inter_HighP,
    Cslib.Complexity.disjoint_LowP_HighP_iff,
    Cslib.Complexity.LowP_eq_NP_iff,
    Cslib.Complexity.HighP_eq_NP_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent primary-source check by codex-low-hierarchy-source-22207 at \
    commit 4e23bc8b7e8742765ef6cf4f4a9fc08f8dd1b5c6 against Schoening1983 (JCSS 27(1), §2 p. 15, \
    Def. 4.1 p. 20, Thm. 4.2 pp. 20–21 and remark p. 21, Thm. 4.3 p. 21, Thm. 5.1 p. 24) in \
    https://github.com/cslib-community/cslib-frontier/pull/22207#pullrequestreview-6504851422; \
    docstring and registry clarifications applied atop 4e23bc8b7e8742765ef6cf4f4a9fc08f8dd1b5c6 \
    without modifying Lean statements or definitions. Agent review, not human review."
  scope := "Defines LowP k = {A ∈ NP encBits | SigmaPWithOracle A k encBits ⊆ SigmaP k encBits} \
    and HighP k = {A ∈ NP encBits | SigmaP (k + 1) encBits ⊆ SigmaPWithOracle A k encBits} over \
    binary words using polynomially clocked oracle multitape TMs with fixed-length, polynomially \
    padded quantifier blocks (§2 p. 15). Unlike Schoening1983 Definition 4.1 (p. 20), which \
    defines L_k and H_k on nontrivial NP languages (excluding the empty and universal languages), \
    LowP k and HighP k include both ∅ and Set.univ (for instance, HighP_eq_NP_iff uses ∅ ∈ \
    LowP k). At k = 0, HighP 0 = {A ∈ NP | SAT ∈ P^A} implements the Turing-complete variant \
    noted in the remark on p. 21 rather than the original polynomial-time many-one-complete H₀ \
    of Definition 4.1 (p. 20), while NPComplete.mem_HighP_zero preserves the Karp-complete \
    implication. Establishes monotonicity (Thm. 4.2 pp. 20–21), LowP 0 = P (Thm. 4.2), \
    LowP 1 = NP ∩ coNP (Thm. 5.1 p. 24), arbitrary-encoding transfer, and the adjacent-level \
    collapse/non-disjointness equivalences (Thm. 4.3 p. 21, extended to include ∅, Set.univ, \
    and the k = 0 variant, without assuming a PH separation)."

register_result "ko-schoening-sparse-ppoly-low" where
  title := "Ko–Schöning lowness: sparse NP sets lie in Low₂ and NP ∩ P/poly lies in Low₃"
  topic := "structural complexity"
  sources := [
    { paper := KoSchoening1985, theorem := unverified, locator := unverified }
  ]
  theorems := [
    Cslib.Complexity.NP_inter_SPARSE_subset_LowP_two,
    Cslib.Complexity.NP_inter_PPolyOn_subset_LowP_three
  ]
  review := .recorded
  reviewNote := "Citation metadata recorded from LowHierarchy.lean; primary KoSchoening1985 SICOMP \
    14(1) theorem numbers and page locators remain unverified pending full-text inspection \
    (unavailable image-only PDF noted in \
    https://github.com/cslib-community/cslib-frontier/pull/22207#pullrequestreview-6504851422)."
  scope := "Proves NP encBits ∩ SPARSE encBits ⊆ LowP 2 (guessing a complete census-bounded \
    certified listing of all short members and checking completeness universally) and NP encBits \
    ∩ PPolyOn encBits ⊆ LowP 3 (guessing per-length polynomial circuit advice certified in Π₂ \
    without assuming uniform advice generation or advice correctness, then replaying the clocked \
    adaptive oracle computation in Σ₃). Exact 1985 theorem/page locators and model comparison \
    remain open pending full-text inspection."

register_result "schoening-coam-graph-isomorphism-low-two" where
  title := "Schöning's lowness theorem: NP ∩ coAM ⊆ Low₂ and Graph Isomorphism lies in Low₂ (via \
    NP^A ⊆ AM simulation)"
  topic := "structural complexity"
  sources := [
    { paper := Schoening1988,
      theorem := "Theorem 4.4 and Corollary 4.5 (supported by simulation Proposition 4.2 / \
        Claim 4.3)",
      locator := "JCSS 37(3), §2 pp. 314–315, Definition 3.1 p. 315, Theorem 3.5 pp. 317–318, \
        Proposition 4.2 and Claim 4.3 pp. 319–320, Theorem 4.4 pp. 320–321, Corollary 4.5 p. 321" }
  ]
  theorems := [
    Cslib.Complexity.NPWithOracle_subset_AM_of_mem_NP_of_mem_coAM,
    Cslib.Complexity.NP_inter_coAM_subset_LowP_two,
    Cslib.Complexity.image_GraphIsomorphism_mem_LowP_two
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-fleet agent primary-source check by codex-low-hierarchy-source-22207 at \
    commit 4e23bc8b7e8742765ef6cf4f4a9fc08f8dd1b5c6 against Schoening1988 (JCSS 37(3), §2 \
    pp. 314–315, Def. 3.1 p. 315, Thm. 3.5 pp. 317–318, Prop. 4.2 and Claim 4.3 pp. 319–320, \
    Thm. 4.4 pp. 320–321, Cor. 4.5 p. 321) in \
    https://github.com/cslib-community/cslib-frontier/pull/22207#pullrequestreview-6504851422; \
    docstring and registry clarifications applied atop 4e23bc8b7e8742765ef6cf4f4a9fc08f8dd1b5c6 \
    without modifying Lean statements or definitions. Agent review, not human review."
  scope := "Formalizes Theorem 4.4 (NP_inter_coAM_subset_LowP_two, pp. 320–321: NP encBits ∩ \
    coAM encBits ⊆ LowP 2) via AM ⊆ Π₂ and the separately stated formal simulation lemma \
    NPWithOracle_subset_AM_of_mem_NP_of_mem_coAM (NP^A ⊆ AM for every instance encoding, \
    supporting Theorem 4.4 rather than stating Theorem 4.4 itself). Uses binary oracle multitape \
    TMs and AM with fixed-length uniform coins and threshold 2/3 (vs §2 pp. 314–315 and Def. 3.1 \
    p. 315 threshold 3/4); instead of Schöning's simultaneous XOR-shift amplification \
    (Prop. 4.2 and Claim 4.3, pp. 319–320), the simulation verifies canonical adaptive oracle \
    transcripts (yes replies in NP, no replies in AM via amplified shared prefix coins). \
    Corollary 4.5 (image_GraphIsomorphism_mem_LowP_two, p. 321) combines GraphIsomorphism.mem_NP \
    and GraphNonIsomorphism.mem_AM (via the Goldwasser–Sipser set lower bound on \
    relabelling–automorphism pairs of size n! vs 2n!, rather than Theorem 3.5's collision tests \
    on pp. 317–318) through decoderGraphIsomorphism on framed vertex/edge lists inducing simple \
    graphs (handling unequal orders and rejecting malformed encodings)."
