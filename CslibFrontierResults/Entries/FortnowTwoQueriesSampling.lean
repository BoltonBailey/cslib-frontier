/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Sampling

/-! # Collected results: sampling gaps from a zero-error computation -/

register_result "fortnow-two-queries-sampling" where
  title := "Fortnow: sampling gaps of a sound NP proof system from a ZPP^NP computation \
    (Lemma 8 and Corollary 9)"
  topic := "oracle complexity"
  sources := [
    { paper := Fortnow2026,
      theorem := "Lemma 8 (sampling) and Corollary 9 (the decoder at a sampled request)",
      locator := "Preprint of December 2026, revision 0325a7f45061 of fortnow/AI-Papers, \
        Section 4, p. 5 (Lemma 8 and Corollary 9, each with its proof); Theorem 2 and \
        equation (1) on p. 3 and Lemma 6 on pp. 4-5 are used" }
  ]
  theorems := [
    Cslib.Complexity.TwoQueries.sampling,
    Cslib.Complexity.TwoQueries.sampling_corollary
  ]
  corollaries := [
    Cslib.Complexity.TwoQueries.sampling_decode,
    Cslib.Complexity.TwoQueries.exists_zpp_three_quarters
  ]
  review := .externalAgentReviewed
  reviewNote := "codex-fortnow-source-21554. Outside-fleet source check: \
    https://github.com/cslib-community/cslib-frontier/pull/21554#issuecomment-8012678628 \
    Audit baseline commit 874b2f031d20. Source revision 0325a7f45061 of fortnow/AI-Papers, an \
    unrefereed preprint of December 2026 (AI-assisted by its own account)."
  scope := "sampling is conditional on the named hypothesis PNPCollapse, P^NP ⊆ P^{NP[1]} \
    for the oracle encCNF '' SAT, which the paper obtains from P^{NP[1]} = P^{NP[2]} by its \
    Theorem 2 (due to Buhrman and Fortnow); that theorem is cited and not proved here, so the \
    statement is the paper's Lemma 8 with it as a hypothesis. The paper fixes a language in \
    Sigma_2 P, which Theorem 2 puts in ZPP^NP, and takes the proof system R of Section 3; here \
    the language is any A in ZPPNP and the proof system any NP set E of unsatisfiable strings, \
    so the statement covers the paper's. It says: for every polynomial m there are a \
    polynomial rl, a polynomial-time q (x, r) whose value has length at least m (|x|), and NP \
    sets T false and T true such that x in T b forces (x in A iff b = true), and if neither \
    holds then q (x, r) is neither satisfiable nor in E (a gap for E) for at least 3/8 of the \
    strings r of length rl (|x|). The proof follows the paper: the predicate that the \
    machine answers b on a random string is in P^NP, so by PNPCollapse it is p xor s o q \
    (exists_xor_form), the requests are padded (exists_pad), and a request is substantiated \
    by a satisfying assignment or a proof in E. The paper takes the success probability 3/4 of \
    the machine as given; here exists_zpp_three_quarters derives it from the library's 1/2 by \
    two runs on independent halves of the random string. Two departures: the request has \
    length at least m (|x|) where the paper has exactly m' (|x|) for a polynomial m' at least \
    m: the lower bound is the guarantee of exists_pad that Corollary 9 uses (it needs |z| at \
    most m (|x|), at most the request length), and the exact length is not formalized; and the \
    satisfiable CNF formulas stand for the satisfiable circuits, as in the entry for gap \
    decoding. sampling_corollary is Corollary 9: under PNPCollapse (which gives the two-queries \
    hypothesis), for A in ZPPNP it takes the polynomial-time decoder V of gap_decoding, and the \
    request function q and the predicates T of sampling, and says that (x, r, z) goes to \
    V (q (x, r), z) in polynomial time and that, where neither T b holds, it rejects every \
    unsatisfiable z of length at most m (|x|) at every r and accepts every satisfiable one for \
    at least 3/8 of the random strings. sampling_decode is the counting step of it, for any \
    decoder V with the two properties of Lemma 6 (it accepts only satisfiable strings and is \
    right on every string no longer than a gap), from the at-least-3/8 fraction of gaps, which \
    is the conclusion of sampling where the paper assumes that neither T holds. The rest of the \
    paper (the win-win lemma, Theorem 1 and Section 7.1) is not formalized in this entry."
