/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.ParallelNP
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.PolyTime
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.ProofSystem

/-! # Collected results: gap decoding under the two-queries hypothesis -/

register_result "fortnow-two-queries-gap-decoding" where
  title := "Fortnow: under P^{NP[2]} ⊆ P^{NP[1]}, a sound NP proof system and a gap decoder"
  topic := "oracle complexity"
  sources := [
    { paper := Fortnow2026,
      theorem := "Lemma 6 (gap decoding), with Definition 5 (the proof system R) and Claim 4",
      locator := "Preprint of December 2026, revision 0325a7f45061 of fortnow/AI-Papers, \
        Sections 2 and 3, pp. 3–5 (Claim 4, Definition 5 and Lemma 6 on p. 4, the proof of \
        Lemma 6 continuing on p. 5)" }
  ]
  theorems := [
    Cslib.Complexity.TwoQueries.gap_decoding
  ]
  corollaries := [
    Cslib.Complexity.TwoQueries.Decomp.gap_decoding,
    Cslib.Complexity.TwoQueries.Decomp.ER_mem_NP,
    Cslib.Complexity.TwoQueries.Decomp.s_eq_false_of_mem_ER,
    Cslib.Complexity.TwoQueries.Decomp.s_eq_false_of_agr,
    Cslib.Complexity.TwoQueries.Decomp.s_sub_eq_prd,
    Cslib.Complexity.TwoQueries.Decomp.s_eq_false_of_cert,
    Cslib.Complexity.TwoQueries.Decomp.D_eq_of_gap,
    Cslib.Complexity.TwoQueries.Decomp.V_eq_of_gap,
    Cslib.Complexity.TwoQueries.Decomp.D_polyTime,
    Cslib.Complexity.TwoQueries.Decomp.V_polyTime,
    Cslib.Complexity.TwoQueries.exists_decomp,
    Cslib.Complexity.TwoQueries.exists_xor_form,
    Cslib.Complexity.exists_request_of_mem_PWithOracleQueries_one
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent primary-source check by codex-fortnow-source-21318 \
    at 849f47e8ae against the preprint of December 2026 pinned at revision 0325a7f45061 of \
    fortnow/AI-Papers (Sections 2 and 3, pp. 3–5), opening Claim 4, Definition 5 and Lemma 6 and \
    the headline gap_decoding: \
    https://github.com/cslib-community/cslib-frontier/pull/21318#issuecomment-7991630132. \
    Agent review is not human review. The source is an unrefereed preprint (AI-assisted by its \
    own account)."
  scope := "The satisfiable formulas in conjunctive normal form (encCNF '' SAT) play the role \
    of the satisfiable circuits of the paper; the argument only uses the self-reduction tree of \
    an NP-complete problem, here built from the Cook-Levin reduction of a verifier with \
    exact-length certificates (exists_isPoly); a word that is not the encoding of a formula is \
    not in encCNF '' SAT, and the tree is false throughout on such words, where the paper accepts \
    a description followed by padding and gives a malformed circuit word a single false leaf (both \
    the soundness of the decoder and the gap length promise survive this change). \
    TwoQueryHypothesis is P^{NP[2]} ⊆ P^{NP[1]} for that oracle, a named hypothesis of the \
    theorem, not an assumption of the library. Under it \
    the function M of Section 3 takes the form p ⊕ s ∘ q with p and q in polynomial time \
    (exists_decomp, from the one-request normal form exists_request_of_mem_PWithOracleQueries_one \
    and exists_xor_form, the paper's equation (1)). The proof system R of Definition 5 is \
    Decomp.ER, a set in NP of unsatisfiable strings (ER_mem_NP, s_eq_false_of_mem_ER; the \
    soundness rests on Claim 4, s_eq_false_of_agr and s_sub_eq_prd). gap_decoding states \
    Lemma 6: a polynomial-time V that accepts only satisfiable strings and, for an \
    unsatisfiable string u outside ER, decides satisfiability of every string of length at \
    most |u|. The paper pads the witnesses of R to a fixed polynomial length; here ER t is the \
    set of strings with a certificate of length at most t(|u|), in NP for every polynomial t \
    (ER_mem_NP), and gap_decoding takes t from a polynomial bound on the length of the nodes of \
    the tree (the tree system is polynomial time). The rest of the paper (Sections 4 to 9) is \
    not formalized in this entry."
