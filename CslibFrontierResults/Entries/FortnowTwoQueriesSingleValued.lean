/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Pad
import CslibFrontier.Computability.Complexity.Classes.NP.UniqueRefinement
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Refinement
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Search
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.SingleValued

/-! # Collected results: single-valued refinements under the two-queries hypothesis -/

register_result "fortnow-two-queries-single-valued" where
  title := "Fortnow: under P^NP ⊆ P^{NP[1]}, polynomial-time witness relations have \
    single-valued refinements in NP ∩ coNP, so NPMV ⊆c NPSV and NP = UP^(NP ∩ coNP)"
  topic := "oracle complexity"
  sources := [
    { paper := Fortnow2026,
      theorem := "Theorem 19 (single-valued refinement in NP ∩ coNP), with its consequences \
        NPMV ⊆c NPSV and NP = UP^(NP ∩ coNP)",
      locator := "Preprint of December 2026, revision 0325a7f45061 of fortnow/AI-Papers, \
        Section 7.3, pp. 11–12 (Theorem 19 on p. 11, its proof on pp. 11–12; Theorem 2 on p. 3, \
        Remark 7 on p. 5 and equation (1) on p. 3 are used)" }
  ]
  theorems := [
    Cslib.Complexity.TwoQueries.exists_refinement
  ]
  corollaries := [
    Cslib.Complexity.TwoQueries.NPMV_refinement,
    Cslib.Complexity.TwoQueries.iUnion_UPWithOracle_eq_NP,
    Cslib.Complexity.TwoQueries.PNPCollapse.exists_xor_form,
    Cslib.Complexity.TwoQueries.exists_pad,
    Cslib.Complexity.TwoQueries.exists_reduction,
    Cslib.Complexity.TwoQueries.srch_mem,
    Cslib.Complexity.TwoQueries.srch_polyTime,
    Cslib.Complexity.TwoQueries.cand_mem,
    Cslib.Complexity.mem_coNP_of_unique,
    Cslib.Complexity.exists_refinement_of_selector
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet agent primary-source check by \
    codex-edemaine-single-valued-21354-r2 at 44524d2774 against the preprint of December 2026 \
    pinned at revision 0325a7f45061 of fortnow/AI-Papers (Section 7.3, pp. 11–12, with Theorem 2 \
    and equation (1) on p. 3 and Remark 7 on p. 5), opening Theorem 19 and the proof steps of \
    exists_refinement, NPMV_refinement and iUnion_UPWithOracle_eq_NP: \
    https://github.com/cslib-community/cslib-frontier/pull/21354#issuecomment-7998420483. \
    Agent review is not human review. The source is an unrefereed preprint (AI-assisted by its \
    own account)."
  scope := "These theorems are conditional on a named hypothesis and say nothing about whether it \
    holds. PNPCollapse is P^NP ⊆ P^{NP[1]} for the oracle encCNF '' SAT: the paper obtains it from \
    the two-queries hypothesis P^{NP[1]} = P^{NP[2]} by its Theorem 2 (due to Buhrman and \
    Fortnow), which is cited and not proved here, so the statements are the paper's Theorem 19 \
    with the conclusion of that theorem as a hypothesis, not a proof from P^{NP[1]} = P^{NP[2]} \
    alone. Conversely PNPCollapse gives the two-queries hypothesis \
    (PNPCollapse.twoQueryHypothesis), which the gap decoder needs, so nothing else is assumed. \
    exists_refinement is the first claim: for a polynomial-time relation W with witnesses of the \
    length of a polynomial, a G ⊆ W in NP ∩ coNP with exactly one y for every x that has a witness \
    (and none for the others, since G ⊆ W). The proof follows the paper: a witness is found bit by \
    bit against the satisfiability oracle (srch), its bits are computed with one request each by \
    PNPCollapse in the form p ⊕ s ∘ q (PNPCollapse.exists_xor_form), the requests are padded \
    (exists_pad) beyond the formulas of the search, and the search is run again with the gap \
    decoder of gap_decoding in place of the oracle (cand): where the requests have a gap \
    (unsatisfiable, outside R) the decoder answers correctly (cand_mem) and the search succeeds, \
    and otherwise every request is certified, in NP by the proof system R for the unsatisfiable \
    and by satisfiability for the others (NP is closed under conjunctive truth-table reductions), \
    which fixes the witness. G lists the result of the first successful search, or else the \
    certified witness (exists_refinement_of_selector), and is in coNP because its fibres are \
    single (mem_coNP_of_unique). The \
    paper works with circuits; here the satisfiable CNF formulas (encCNF '' SAT) stand for them, \
    as in the entry for gap decoding, and strings are binary words. NPMV_refinement and \
    iUnion_UPWithOracle_eq_NP are the two consequences the paper states: NPMV and NPSV are the \
    classes relative to the empty oracle, over binary strings, and the oracle of the second is the \
    set of encoded pairs of G. The union over the oracles in NP ∩ coNP of UP relative to the \
    oracle is NP, the inclusion UP^A ⊆ NP^A = NP being unconditional. The rest of the paper \
    (Sections 4 to 6 and the other results of Section 7) is not formalized in this entry."
