/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.TemporalNetworks.Decoupling
import CslibFrontier.Algorithms.TemporalNetworks.Dispatchability
import CslibFrontier.Algorithms.TemporalNetworks.IncrementalPathConsistency
import CslibFrontier.Algorithms.TemporalNetworks.LessGreedyDecoupling
import CslibFrontier.Algorithms.TemporalNetworks.LocalIncrementalPathConsistency
import CslibFrontier.Algorithms.TemporalNetworks.MinimalDecoupling
import CslibFrontier.Algorithms.TemporalNetworks.MinimalDispatchability
import CslibFrontier.Algorithms.TemporalNetworks.MinimalNetwork
import CslibFrontier.Algorithms.TemporalNetworks.RelativeDecoupling
import CslibFrontier.Algorithms.TemporalNetworks.SimpleTemporalNetwork
import CslibFrontier.Algorithms.TemporalNetworks.SimultaneousTimePoints
import CslibFrontier.Algorithms.TemporalNetworks.StartTimePoint
import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.ConstraintTightening

/-! # Simple temporal networks: consistency, the minimal network, dispatchability and decoupling -/

register_result "dechter-meiri-pearl-stp-consistency" where
  title := "A simple temporal network is consistent iff path consistency closes its matrix \
    (after Dechter, Meiri and Pearl 1991)"
  topic := "graph algorithms"
  sources := [
    { paper := DechterMeiriPearl1991,
      theorem := "Theorem 3.1, with the Floyd-Warshall consistency test",
      locator := "Section 3: Theorem 3.1, p. 69; the test in the paragraph before Fig. 4, p. 72; \
        Section 5: Theorem 5.2, p. 77" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.exists_isFeasiblePotential_iff_close_eq_inr
  ]
  corollaries := [
    Cslib.Algorithms.ShortestPaths.exists_isWalk_walkWeight_neg_of_close_eq_inl,
    Cslib.Algorithms.TemporalNetworks.isFeasiblePotential_schedule
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet source check by an agent, not a human review: \
    frontier-stn-delta-18139 (SamuelSchlesinger's account), 2026-12-19, at commit \
    46cb51bb287c596db499799a407128f1d31f2e50, recorded on #18139 \
    (https://github.com/cslib-community/cslib-frontier/pull/18139#issuecomment-7862749580). It \
    read Theorem 3.1 and Corollary 3.2 (p. 69), the consistency test and Fig. 4 (p. 72) and \
    Theorem 5.2 (p. 77), and did not build the code. An earlier check by a non-author agent of \
    the authoring fleet, Claude (Fable 5.2), on 2026-12-18 at commit a27a9fe625 read the same \
    passages in the R-113-L reprint of Artificial Intelligence 49 (1991) 61-95."
  scope := "Theorem 3.1 is credited in the source to Shostak, to Liao and Wong, and to Leiserson \
    and Saxe. Distance matrices over WithTop G for a linearly ordered cancellative commutative \
    monoid G (the source uses the reals; the certificates need no cancellation), with a schedule \
    as a feasible potential of the distance graph. Path consistency runs Floyd-Warshall rounds \
    through a list of pivots containing every time-point, in any order and possibly repeated, \
    and stops before the round through the first pivot whose current diagonal entry is negative; \
    the diagonal is never reset to 0, so negative self-loops are handled. There is no reference \
    time-point: each time-point is read off at 0 or at the least entry into it, in the role of \
    the source's scenario S1 (Corollary 3.2) for the network extended by a fresh reference \
    point; that correspondence is not proved. Both answers are certified: a stop yields a \
    negative closed walk of the original distance graph, and a closed matrix a schedule. No \
    running-time claim."

register_result "dechter-meiri-pearl-stp-minimal-network" where
  title := "Path consistency makes a simple temporal network decomposable and minimal \
    (after Dechter, Meiri and Pearl 1991)"
  topic := "graph algorithms"
  sources := [
    { paper := DechterMeiriPearl1991,
      theorem := "Theorem 3.3 (Decomposability) and Corollaries 3.4 and 3.5",
      locator := "Section 3: Theorem 3.3, pp. 69-70; Corollaries 3.4 and 3.5, p. 71; Appendix A: \
        proof of Corollary 3.5, pp. 92-93" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.exists_isFeasiblePotential_eqOn_of_close_eq_inr,
    Cslib.Algorithms.TemporalNetworks.exists_isFeasiblePotential_apply_eq_iff_of_close_eq_inr,
    Cslib.Algorithms.TemporalNetworks.le_of_forall_isFeasiblePotential_of_close_eq_inr
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.isFeasiblePotential_iff_of_close_eq_inr,
    Cslib.Algorithms.TemporalNetworks.exists_isFeasiblePotential_eq_add_of_close_eq_inr,
    Cslib.Algorithms.TemporalNetworks.exists_isFeasiblePotential_add_le_of_close_eq_inr
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Fable 5.2), 2026-12-22, at commit 4f2a1fac65c13ce585ba99040e50597c166419e0, \
    recorded on #20960 \
    (https://github.com/cslib-community/cslib-frontier/pull/20960#issuecomment-7969137413). \
    It read the definitions of Section 2, Section 3 (pp. 64-72) and Appendix A (pp. \
    92-93) in the R-113-L copy of Artificial Intelligence 49 (1991) 61-95, with pp. 67, \
    69-71, 92 and 93 as page images, and compared them with the registered theorems and \
    corollaries. It did not build the code or check that closed entries equal shortest \
    path lengths. The sentence in the scope that off-diagonal entries are shortest path \
    lengths was added later and checked by a non-author agent of the authoring fleet at \
    commit c27d32e0a44996dd75a00f46d0f1f82c84d1445e, recorded on #22067 \
    (https://github.com/cslib-community/cslib-frontier/pull/22067#issuecomment-8043727866)."
  scope := "Distance matrices over WithTop G for a linearly ordered commutative group G (the \
    source uses the reals). The closed matrix is what path consistency returns from pivots that \
    include every time-point, in place of the source's shortest path lengths; its off-diagonal \
    entries are those lengths by isShortestDistanceMatrix_zeroDiag_of_close_eq_inr. Entries may \
    be infinite, which leaves a side of an interval unbounded. There is no reference time-point: \
    Corollary 3.4 is the statement about differences with the reference point as the first \
    time-point, at time 0, and the partial assignment of Theorem 3.3 is to any set of \
    time-points, possibly empty. The diagonal is never reset to 0 and may be positive or \
    infinite, so the interval and minimality statements are for distinct time-points; they are \
    false on the diagonal. Minimality compares with every matrix whose schedules include the \
    original's, not only equivalent ones, and needs a nontrivial G for infinite entries; a \
    matrix gives each pair of time-points one interval, where the source's networks may give \
    several. No running-time claim."

register_result "morris-stn-dispatchability" where
  title := "A simple temporal network is dispatchable iff joined time-points have vee-paths \
    (after Morris 2016)"
  topic := "graph algorithms"
  sources := [
    { paper := Morris2016,
      theorem := "Theorem 2, equivalence of (i) and (iv)",
      locator := "Definitions 1-3, p. 246; Definitions 4 and 6, p. 247; Definition 8, p. 248; \
        Definitions 10 and 12, p. 249; Theorem 2, pp. 249-251" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.isDispatchable_iff_hasVeePaths
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 1d906f70b86224cb17d3de29d9a0fc232aaac705, recorded \
    on #21195 \
    (https://github.com/cslib-community/cslib-frontier/pull/21195#issuecomment-7979220895). It \
    read pp. 244-251 and the top of p. 252, with pp. 246-251 as page images, and compared the \
    definitions, the theorem and the example about condition (iii) with the source. It did not \
    build the code."
  scope := "Distance matrices over WithTop G for a linearly ordered commutative group G and \
    finitely many time-points (the source uses the reals). Consistency is not assumed: an \
    inconsistent network has neither property. Conditions (ii) and (iii) of Theorem 2 are not \
    covered. The source's proof goes through (iii), which need not imply the other conditions \
    when there is a cycle of zero-weight arcs; the module has an example, and its proof goes \
    from (i) to (iv) directly. No running-time claim, and nothing about making a network \
    dispatchable."

register_result "muscettola-morris-tsamardinos-minimal-dispatchability" where
  title := "Without fixed distances, removing the dominated edges gives a minimum dispatchable \
    network (after Muscettola, Morris and Tsamardinos 1998)"
  topic := "graph algorithms"
  sources := [
    { paper := MuscettolaMorrisTsamardinos1998,
      theorem := "After Theorems 2 and 4 with the triangle rule of Theorem 3, and the minimality \
        claim of Section 5, without fixed distances",
      locator := "Abstract, p. 444; dispatchability, p. 446; Theorem 2, p. 446; Definition 1 and \
        Theorems 3 and 4, p. 447; Sections 4 and 5, pp. 448-449; proofs, pp. 449-452" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.isDispatchable_removeDominated,
    Cslib.Algorithms.TemporalNetworks.isFeasiblePotential_removeDominated_iff,
    Cslib.Algorithms.TemporalNetworks.eq_removeDominated_of_isDispatchable
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.ncard_removeDominated_le,
    Cslib.Algorithms.TemporalNetworks.isDispatchable_startingAt_iff,
    Cslib.Algorithms.TemporalNetworks.isDispatchable_iff_isDispatchableFrom
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 465f23b4de1a32029f3780cfb7962185f5d4bf92, \
    recorded on #21449 \
    (https://github.com/cslib-community/cslib-frontier/pull/21449#issuecomment-8003059985). \
    It read a scan of all of the source, and Morris (2016), pp. 244-249, and worked the \
    examples by hand. It did not check the proofs. The later changes to the definition \
    of domination and to the assumptions were checked by another such agent at commit \
    bd4dd6022625a478c27748889f311710b67bfef5 \
    (https://github.com/cslib-community/cslib-frontier/pull/21449#issuecomment-8003823727). \
    Results added later, which relate the definitions here to those of the source, were \
    compared with the source by another such agent on 2026-12-24 at commit \
    50112b50956953e5df6fd599e1f4ffced3ea1bcf, recorded on #22087 \
    (https://github.com/cslib-community/cslib-frontier/pull/22087#issuecomment-8044982876)."
  scope := "Distance matrices over WithTop G for a linearly ordered commutative group G and \
    finitely many time-points (the source uses the reals and a connected network). No two \
    time-points may be at a fixed distance from each other, so tasks of fixed duration are not \
    covered. The source has no such condition; Morris (2016), p. 246, notes that its algorithm \
    can then give a network that is not equivalent, and the module has examples. Only the lower \
    bound allows fixed distances. It needs a nontrivial G. That the schedules stay the same also \
    holds in linearly ordered cancellative commutative monoids. Dispatchability is that of \
    Morris (2016), not the controller of the source, which begins with a start time-point. The \
    last two corollaries compare them: a network is dispatchable by that controller exactly when \
    it is dispatchable after adding, for every other time-point, an entry which says that it \
    does not come before the start. So they agree on a network that has these entries. It is not \
    enough that this follows from other entries. The fewest edges can differ in any case: an \
    example has a network where the controller needs fewer. Domination is the triangle rule of \
    Theorem 3, not Definition 1; that these agree is not proved. Theorems 2 and 4 are not stated \
    separately. The proof uses vee-paths. No running-time claim."

register_result "tsamardinos-muscettola-morris-minimal-form" where
  title := "A minimum dispatchable network for plans with fixed distances (after Tsamardinos, \
    Muscettola and Morris 1998)"
  topic := "graph algorithms"
  sources := [
    { paper := TsamardinosMuscettolaMorris1998,
      theorem := "The network that steps 2 and 3 of Figure 3 describe, with Lemma 1 and Theorem 8, \
        and the claim that it has the minimum number of edges",
      locator := "Abstract, p. 254; Theorem 1, pp. 255-256; Figure 3, p. 256; rigid components, \
        pp. 258-259; Lemma 1 and Theorem 8, p. 259" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.isFeasiblePotential_minimalForm_iff,
    Cslib.Algorithms.TemporalNetworks.isDispatchable_minimalForm,
    Cslib.Algorithms.TemporalNetworks.ncard_minimalForm_le
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.minimalForm_eq_removeDominated
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 191507ec5dd8cc0067b2904b7d74423d25dc64e3, \
    recorded on #21477 \
    (https://github.com/cslib-community/cslib-frontier/pull/21477#issuecomment-8005458468). \
    It read all of the source and worked Figure 1 by hand. It did not review the proofs \
    line by line. The later change to the hypotheses of the corollary was checked by the \
    same agent at commit d426ad1b186e7d77968dd730c7aa2ed0f177687d \
    (https://github.com/cslib-community/cslib-frontier/pull/21477#issuecomment-8006147063)."
  scope := "Distance matrices over WithTop G for a linearly ordered commutative group G and \
    finitely many time-points (the source names no number type). No two time-points may \
    be forced to be simultaneous (both distances 0). The source assumes this for Theorem \
    8 and collapses such time-points before; that is a separate result, and examples \
    show that without the hypothesis the schedules can change and the result can have \
    too many entries. The source joins time-points at fixed distances in a doubly-linked \
    chain without stating the order; here it is the order of the times. That no \
    equivalent dispatchable network has fewer entries needs a nontrivial G. The source \
    claims this without a separate proof for fixed distances, and the proof here is not \
    from the source. The result is defined on the closed matrix. The algorithm of the \
    source, which works on the input graph, is not formalized, and there is no claim \
    about its time or space. Its method for the smallest maximum outdegree is not \
    covered. Lemma 1 and Theorem 8 are not stated separately. Domination is defined by \
    the triangle rule of Theorem 1; that this agrees with the source's notion of \
    subsumed propagations is not proved. Dispatchability is that of Morris (2016), not \
    the controller of the source, and the proof uses vee-paths."

register_result "stn-minimum-dispatchable-merged" where
  title := "After merging simultaneous time-points, every consistent simple temporal network has a \
    smallest dispatchable form"
  topic := "graph algorithms"
  original := true
  sources := [
    { paper := TsamardinosMuscettolaMorris1998,
      theorem := "Collapsing of zero-related nodes (background); Theorem 7 with distance 0 \
        (background); Theorem 8 (background)",
      locator := "Rigid Component Edge Rearrangement and Rigid Component Edge Elimination, p. 259" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.exists_minimum_dispatchable
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.ncard_minimalForm_merge_le,
    Cslib.Algorithms.TemporalNetworks.isDispatchable_merge,
    Cslib.Algorithms.TemporalNetworks.isFeasiblePotential_merge_iff
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 8ef1efa3b188aebbe451823bb9088c5316a49e6f, \
    recorded on #21540 \
    (https://github.com/cslib-community/cslib-frontier/pull/21540#issuecomment-8009733999). \
    It read all of the source and compared its collapsing of zero-related nodes, Theorem \
    7 and Theorem 8 with the statements. It did not review the proofs line by line."
  scope := "Consistent networks with finitely many time-points and times in a linearly ordered \
    commutative group. Time-points with the same time in every schedule are merged; the \
    source collapses those at distance 0 in both directions, with the reason that they are \
    executed simultaneously. The merged network has the schedules of the original one, is \
    dispatchable, and has at most as many entries as any dispatchable network with these \
    schedules, on the merged or on the original time-points. Dispatchability is that of Morris \
    (2016), not the controller of the source. The comparison with networks that keep simultaneous \
    time-points apart, and its proof, are not in the source. No algorithm is given for finding \
    the time-points to merge, and there is no claim about running time."

register_result "hunsberger-temporal-decoupling" where
  title := "A simple temporal network can be split between agents exactly when it has a schedule, \
    and a greedy algorithm finds a split (after Hunsberger 2002)"
  topic := "graph algorithms"
  sources := [
    { paper := Hunsberger2002,
      theorem := "Results 8 and 9; Theorems 10 and 11; Theorem 19 and Corollary 23, both for the \
        strategy of Theorem 21",
      locator := "Results 8 and 9 and Theorems 10 and 11, p. 470; Figure 2, p. 472; Theorem 19, \
        p. 473; Theorem 21 and Corollary 23, p. 474" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.exists_isDecoupling_iff,
    Cslib.Algorithms.TemporalNetworks.isDecoupling_iff_of_isShortestDistanceMatrix,
    Cslib.Algorithms.TemporalNetworks.isDecoupling_of_decouple_eq_some,
    Cslib.Algorithms.TemporalNetworks.isSome_decouple_iff
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.isDecoupling_iff_merge,
    Cslib.Algorithms.TemporalNetworks.isDecoupling_iff_of_close_eq_inr,
    Cslib.Algorithms.TemporalNetworks.isDecoupling_close_iff,
    Cslib.Algorithms.TemporalNetworks.IsDecoupling.exists_decouple_eq_some
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit eeb366958192fb47b68ead156fb2b9c96c2c2f7c, \
    recorded on #21652 \
    (https://github.com/cslib-community/cslib-frontier/pull/21652#issuecomment-8016228578). \
    It read the definitions, results and algorithm of the source and compared them with \
    the statements and the program. It did not review the proofs line by line. Results \
    added later, which relate the definitions here to those of the source, were compared \
    with the source by another such agent on 2026-12-24 at commit \
    50112b50956953e5df6fd599e1f4ffced3ea1bcf, recorded on #22087 \
    (https://github.com/cslib-community/cslib-frontier/pull/22087#issuecomment-8044982876)."
  scope := "Any number of agents, where the source treats two, and times in a linearly ordered \
    commutative group, where the source has real times. Theorems 10 and 11 are for a nontrivial \
    group and finitely many time-points. A \
    decoupling is one matrix whose finite entries each belong to one agent; \
    isDecoupling_iff_merge gives the source's definition with one network per agent. \
    Theorems 10 and 11 are stated with the distance matrices of each agent's network and of the \
    whole one, as in the source, and as a corollary with the distances of the combined matrix \
    and the entries of the network. The \
    program is for time-points numbered from 0 to n - 1. It is a variant of the algorithm of \
    Figure 2 with the greedy strategy of Theorem 21 and a free choice of how to divide each \
    reduction. It also processes edges that are not tight, which the source skips by Lemma \
    14, so it can reduce more than the source's algorithm would. It closes the whole matrix \
    after each step and processes a fixed list of pairs, so it stops; there is no claim about \
    running time. The bounds of Theorems 21 and 22 on the number of iterations are in the \
    entry hunsberger-less-greedy-decoupling. The measure of rigidity is not covered. The last \
    corollary, that every decoupling lies within an output of the program, is not in the \
    source."

register_result "hunsberger-less-greedy-decoupling" where
  title := "Splitting a simple temporal network between agents step by step: any run that ends \
    gives a split, and two strategies end after a bounded number of steps"
  topic := "graph algorithms"
  sources := [
    { paper := Hunsberger2002,
      theorem := "Theorems 18, 19, 21 and 22 and Corollary 23",
      locator := "Figure 2, p. 472; Theorems 18 and 19, p. 473; Theorems 21 and 22 and \
        Corollary 23, p. 474" },
    { paper := Hunsberger2002Thesis,
      theorem := "Theorems 5.19, 5.23, 5.26 and 5.28 and Corollary 5.29",
      locator := "Section 5.2.4: Theorem 5.19, p. 94; Theorem 5.23, p. 98; Theorem 5.26, \
        p. 99; Definition 5.27 and Theorem 5.28, p. 100; Corollary 5.29, p. 101" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.exists_isSplitStep,
    Cslib.Algorithms.TemporalNetworks.isDecoupling_of_isSplit,
    Cslib.Algorithms.TemporalNetworks.length_le_of_greedyStep,
    Cslib.Algorithms.TemporalNetworks.length_le_of_lessGreedyStep_real,
    Cslib.Algorithms.TemporalNetworks.exists_isSplit_of_greedyStep,
    Cslib.Algorithms.TemporalNetworks.exists_isSplit_of_lessGreedyStep
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.length_le_of_lessGreedyStep,
    Cslib.Algorithms.TemporalNetworks.ncard_shortfallPairs_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Source check by Codex, a non-author agent outside the authoring fleet, not a \
    human review, 2026-12-23, at commit 0fca980bd53a22952033d921fbaa263fb136fc28, recorded on \
    #21806 (https://github.com/cslib-community/cslib-frontier/pull/21806#issuecomment-8025656241). \
    It read both sources and asked for the descriptions of the bounds to speak of the total number \
    of passes, which they now do. An earlier source check by a non-author agent of the authoring \
    fleet, not a human review: Claude (Opus 5.6), 2026-12-23, at commit \
    0600096a378417d6d0da61baf3df07cfbff1d734, recorded on #21806 \
    (https://github.com/cslib-community/cslib-frontier/pull/21806#issuecomment-8025459788). It \
    compared the definitions, statements and scope with the paper and with Section 5.2.4 of the \
    thesis. It did not review the proofs line by line."
  scope := "Any number of agents, where the source treats two, and finitely many time-points. \
    Times lie in a linearly ordered commutative group, or in an ordered field for the less greedy \
    strategy (Archimedean for its completeness), where the source has real times. The algorithm is \
    a relation between distance matrices, so the choice of the edge and of how to divide each \
    reduction stays free; without a strategy a run need not end. Edges that are not tight may be \
    processed too, which the source does not do; the bounds still hold. The factor of Theorem 22 \
    has a ceiling, as in the thesis but not in the conference paper; the source's proof bounds the \
    passes of each edge, and that step fails without it. The ceiling is that of a natural number, \
    so the factor is at least 1, where the printed one can be 0 or less for a threshold greater \
    than all shortfalls. The results for the less greedy strategy need finite shortfalls of tight \
    edges at the start, as in the source. The bound uses any upper bound for them, and multiplies \
    the factor by the number of edges with a shortfall at the start. ncard_shortfallPairs_le \
    bounds their number for two agents, without the reference time-point, which the source \
    includes. The bounds count all passes of a run; there is no claim about running time. The \
    rules for choosing an edge and the measure of rigidity are not covered."

register_result "minimal-temporal-decoupling" where
  title := "Splitting a simple temporal network between agents: any split can be loosened in one \
    round to one that cannot be loosened further"
  topic := "graph algorithms"
  sources := [
    { paper := Hunsberger2002Thesis,
      theorem := "The definition of minimal decouplings, and Theorem 5.36 for another algorithm",
      locator := "Section 5.2.6: Definition 5.30, p. 104; Figure 5.18, p. 110; Theorem 5.36, \
        pp. 109-113" },
    { paper := BoerkoelDurfee2013,
      theorem := "Theorem 12 for a weaker definition and another order of the steps",
      locator := "Section 5.2: Algorithm 10, p. 137; Theorem 12, p. 138" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.IsDecoupling.isMinimalDecoupling_loosen,
    Cslib.Algorithms.TemporalNetworks.IsDecoupling.isFeasiblePotential_loosen,
    Cslib.Algorithms.TemporalNetworks.IsDecoupling.isMinimalDecoupling_iff
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.IsDecoupling.exists_isMinimalDecoupling
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-24, at commit 697231d972c428d21995b0e88af4782fee01f05c, \
    recorded on #22209 \
    (https://github.com/cslib-community/cslib-frontier/pull/22209#issuecomment-8051503722). \
    It read Section 5.2.6 of the thesis and the cited parts of the article, traced Iterative \
    Weakening on the example, and did not run a full build."
  scope := "Any number of agents and finitely many time-points, with times in a linearly ordered \
    commutative group, nontrivial for the characterization. A decoupling is minimal if every \
    decoupling that allows all its schedules allows no others, as in the thesis. The algorithms \
    of the sources are not formalized. Theorem 5.36 does not hold as stated: the module has a \
    decoupling that is proved not to be minimal and that Iterative Weakening does not change, \
    which is explained in a comment and not formalized. Boerkoel and Durfee call a decoupling \
    minimal if no single constraint can be loosened, which is weaker apart from redundant \
    constraints, and raise the entries one time-point after another. The characterization and the \
    single round for all time-points are not in the cited parts of the sources. A network can \
    have several minimal decouplings; finding the best one by some measure is not covered, and \
    there is no claim about running time."

register_result "hunsberger-relative-decoupling" where
  title := "Agents can choose schedules independently while some time-points of a simple temporal \
    network are left for later, and exact bounds for changes to those"
  topic := "graph algorithms"
  sources := [
    { paper := Hunsberger2003,
      theorem := "Definition 13, Theorem 16 for a variant of the algorithm, and Theorem 18 with an \
        added assumption",
      locator := "Definitions 11 to 14 and Theorem 16, p. 904; Figure 11, Definition 17 and \
        Theorem 18, p. 905; Section 6.4, p. 906" },
    { paper := Hunsberger2002Thesis,
      theorem := "Theorems 5.69 and 5.70",
      locator := "Section 5.5.2, pp. 135-136" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.isRelativeDecoupling_iff_distances,
    Cslib.Algorithms.TemporalNetworks.isRelativeDecoupling_of_relativeDecouple_eq_some,
    Cslib.Algorithms.TemporalNetworks.isSome_relativeDecouple_iff,
    Cslib.Algorithms.TemporalNetworks.IsRelativeDecoupling.tightenArc_iff_lambdaBounds
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.isRelativeDecoupling_iff_merge,
    Cslib.Algorithms.TemporalNetworks.isRelativeDecoupling_iff_of_close_eq_inr,
    Cslib.Algorithms.TemporalNetworks.exists_isRelativeDecoupling_iff,
    Cslib.Algorithms.TemporalNetworks.IsDecoupling.isRelativeDecoupling,
    Cslib.Algorithms.TemporalNetworks.IsRelativeDecoupling.trans,
    Cslib.Algorithms.TemporalNetworks.IsRelativeDecoupling.tightenArc_iff_of_le,
    Cslib.Algorithms.TemporalNetworks.IsRelativeDecoupling.tightenArc_iff,
    Cslib.Algorithms.TemporalNetworks.isRelativeDecoupling_tightenArc,
    Cslib.Algorithms.TemporalNetworks.IsRelativeDecoupling.exists_relativeDecouple_eq_some
  ]
  review := .agentReviewed
  reviewNote := "Source check by Codex, a non-author agent outside the authoring fleet, not a \
    human review, 2026-12-23, at commit 1a6abca7b65c3273084fc31a3614f007271f42ee, \
    recorded on #21742 \
    (https://github.com/cslib-community/cslib-frontier/pull/21742#issuecomment-8021229506). \
    It read the paper and Sections 5.5.1 to 5.5.5 of the thesis. An earlier source \
    check by a non-author agent of the authoring fleet: Claude (Opus 5.6), \
    2026-12-23, at commit 576ee92d0e490649a717c24fb28c20e16f733537, recorded on \
    #21742 \
    (https://github.com/cslib-community/cslib-frontier/pull/21742#issuecomment-8021058617). \
    It read Section 6 of the source and Section 5.5 of the thesis with its proofs, \
    compared them with the statements and the program, and agreed that the necessity \
    half of Theorem 18 needs the added assumption. It did not review the proofs line \
    by line. Results added later, which relate the definitions here to those of the \
    source, were compared with the source by a non-author agent of the authoring \
    fleet, Claude (Opus 5.6), on 2026-12-24 at commit \
    50112b50956953e5df6fd599e1f4ffced3ea1bcf, recorded on #22087 \
    (https://github.com/cslib-community/cslib-frontier/pull/22087#issuecomment-8044982876)."
  scope := "Any number of agents, finitely many time-points for the results about distances, \
    and times in a linearly ordered commutative group (nontrivial for the results about \
    distances), where the source has real times. A relative decoupling is one matrix whose \
    finite entries each belong to one agent and avoid the points left out; \
    isRelativeDecoupling_iff_merge gives the source's definition with one network per agent. The \
    characterization by distances uses the distances of the combined matrix, where the source \
    has one per agent. It corresponds to Theorems 5.69 and 5.70 of the thesis that the source \
    refers to for its proofs. The program is for time-points numbered from 0 to n - 1, and has \
    no output if the reference time-point is left out, which the source does not allow. Like the \
    algorithm of Theorem 16, it runs the one for ordinary decouplings on a network with added \
    constraints, but it adds those between all pairs of time-points and then deletes the points \
    left out, where Figure 11 looks for shortest paths through these. Theorem 18 is proved with \
    the assumption that the network implies the agents' constraints. The source does not state \
    it, and the bounds are not necessary without it; an example shows this. tightenArc_iff gives \
    exact bounds without the assumption, in terms of the agents' distances. The bounds use the \
    distances of Definition 17, along paths whose arcs all end, or all begin, in the points left \
    out, but they are inequalities and not a maximum. tightenArc_iff_of_le has the same bounds \
    with distances in the whole network. The part of the source about the present moment is not \
    covered, and there is no claim about running time."

open Cslib.Algorithms.TemporalNetworks IncrementalPathConsistency in
register_result "incremental-partial-path-consistency" where
  title := "One pass over a chordal graph restores partial path consistency after a constraint is \
    tightened (after Planken, de Weerdt and Yorke-Smith 2010)"
  topic := "graph algorithms"
  sources := [
    { paper := PlankenDeWeerdtYorkeSmith2010,
      theorem := "Theorem 3 (correctness), with Algorithm 1 and Lemma 1",
      locator := "Section 2, pp. 129-130 (partial path consistency); Section 3, pp. 130-131: \
        Algorithm 1 and Procedure Tag, Lemma 1, Lemma 2, Theorem 3" }
  ]
  theorems := [
    tighten_eq_none_iff,
    isPartiallyPathConsistent_of_tighten_eq_some,
    exists_isShortestDistanceMatrix_of_tighten_eq_some
  ]
  corollaries := [
    isFeasiblePotential_iff_of_tighten_eq_some,
    isPartiallyPathConsistent_iff,
    Cslib.Algorithms.Lean.MaximumCardinalitySearch.IsSearchOrder.isPerfectEliminationOrder
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-24, at commit 5798bb3aa55362f45787819e5082612f337adfba, \
    recorded on #22278 \
    (https://github.com/cslib-community/cslib-frontier/pull/22278#issuecomment-8055662905). \
    It compared the statements and definitions with the published paper and tested the algorithm \
    on random networks, but did not run a full build."
  scope := "Correctness only: the time bound of Theorem 3 is in the entry \
    word-ram-incremental-partial-path-consistency, and the space bound is not formalized. The \
    improved variant of Theorem 5 is a separate entry. The graph is finite and chordal, and need \
    not be connected; the tightened pair is an edge; the new bound is finite; weights lie in a \
    linearly ordered commutative monoid instead of the reals, with cancellation for the results \
    on schedules and on the distances of the tightened network. Partial path consistency is \
    defined by the triangle inequality in every triangle, and isPartiallyPathConsistent_iff \
    proves that this is the source's definition by shortest distances on the edges. The output is \
    `none` exactly when the tightened network has no schedule. Otherwise it is partially \
    path-consistent and holds the shortest distances of the tightened network on the edges. Lemma \
    2 is replaced by a weaker invariant: the stored distance from b can exceed the true one when \
    every shortest path from b leads through a, as an example in the module shows, and the output \
    is still right. Lemma 1 is the corollary on maximum cardinality search, for every way to \
    break ties; the algorithm takes the first vertex of the input list. Line 9 of Algorithm 1 is \
    read as a maximum over the unvisited vertices, as its text intends."

open Cslib.Algorithms.TemporalNetworks IncrementalPathConsistency in
register_result "local-incremental-partial-path-consistency" where
  title := "After a constraint is tightened, partial path consistency can be restored by full \
    visits only of the ends of changed entries (after Planken, de Weerdt and Yorke-Smith 2010)"
  topic := "graph algorithms"
  sources := [
    { paper := PlankenDeWeerdtYorkeSmith2010,
      theorem := "Theorem 5 (correctness), with Procedure Tag-improved",
      locator := "Section 3, pp. 131-132: Lemma 4, Procedure Tag-improved, Theorem 5" }
  ]
  theorems := [
    tightenLocal_eq_tighten,
    mem_localRun_iff
  ]
  corollaries := [nodup_localRun]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-24, at commit 5568fc1ef5a79af83cfc40045d3a92f589c812cd, \
    recorded on #22302 \
    (https://github.com/cslib-community/cslib-frontier/pull/22302#issuecomment-8057038292). \
    It compared the statements and definitions with the published paper and tested the algorithm \
    on random networks, but did not run a full build. The statement of tightenLocal_eq_tighten \
    then changed, and was checked again in the same way at commit \
    01e9f9db8ee418faa8296b54fd8844384dc7e8b2 \
    (https://github.com/cslib-community/cslib-frontier/pull/22302#issuecomment-8058170898)."
  scope := "Correctness only: the time bounds of Theorem 5 are in the entry \
    word-ram-incremental-partial-path-consistency. The improved \
    algorithm returns the same as the basic algorithm of the entry \
    incremental-partial-path-consistency, for the same networks, so the results there carry over. \
    The two agree for every list of vertices, also if some are missing, but the correctness \
    results need a list with all vertices. \
    The vertices visited in full are exactly the start of the tightened arc and the ends of the \
    changed entries; this part holds for every network. If the bound does not change, the start \
    is visited in full although no entry changes. Lemma 4 is not stated by itself. It says that \
    any updated shortest path stays within the ends of changed entries, which can fail for ties; \
    the module proves by a perfect elimination order that some shortest paths do. Line 9 of \
    Algorithm 1 is read as a maximum over the unvisited vertices. The stored distances of a \
    visited vertex without changed entries may be lowered later, unlike in the source, but they \
    are not read again."

open Cslib.Algorithms.WordRAM.ConstraintTightening in
register_result "word-ram-incremental-partial-path-consistency" where
  title := "Partial path consistency can be restored after a constraint is tightened in time \
    linear in the degrees of the ends of changed entries (after Planken, de Weerdt and \
    Yorke-Smith 2010)"
  topic := "graph algorithms"
  sources := [
    { paper := PlankenDeWeerdtYorkeSmith2010,
      theorem := "Theorems 3 and 5 (running time)",
      locator := "Section 3, pp. 130-132: Algorithm 1, Theorem 3, Procedure Tag-improved, \
        Theorem 5" }
  ]
  theorems := [exists_tighten_program]
  corollaries := [exists_tighten_program_min]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-25, at commit d65dcaf6198ef94d7dd2573979c0fe50c41a17cb, \
    recorded on #22320 \
    (https://github.com/cslib-community/cslib-frontier/pull/22320#issuecomment-8058389357). \
    It compared the statements and definitions with the published paper and ran the Lean program \
    on random networks, but did not run a full build. Later changes to proofs and to the \
    definition of the arc swap were checked at commit \
    1c9adee16cf460c91110500721bd27c85193bfdd \
    (https://github.com/cslib-community/cslib-frontier/pull/22320#issuecomment-8059183869)."
  scope := "A fixed word-RAM program for one update of a network with integer or infinite \
    entries on n numbered vertices and m edges, at every word width that fits a bound linear in \
    n, m and n times the largest absolute value of an entry or the new bound. It returns the \
    entries of the entry incremental-partial-path-consistency, or finds that the network becomes \
    inconsistent. The number of instructions is at most a constant, which is not given, times \
    the sum of the degrees of the touched vertices: the tail of the tightened arc and the ends \
    of the changed entries. So it is at most a constant times m, and a constant times the number \
    of touched vertices times the greatest degree. The first bound of the source is stated for \
    Algorithm 1 too, which has no program here; the program for the improved algorithm has the \
    same output within this bound. The space bound is not formalized. The source counts the tail \
    among the ends of changed entries, which is not so when no entry changes; here it always \
    counts as touched, and it is the only touched vertex if the network becomes inconsistent. \
    The source does not discuss the time for initial values, which cost nothing here because \
    unused memory is zero. The program does not clear its workspace, so a second update in the \
    same memory is not covered; the source resets its arrays in every call. The input is in \
    memory at the start, and the time to load it is not counted. The source assumes a connected \
    graph; this is not needed here. The graph is given by its arcs, sorted by their tails, with \
    the start of each vertex in this list. Opposite arcs have numbers 2k and 2k + 1, and the new \
    bound comes with the number of its arc. That it is chordal and the network is partially \
    path-consistent is assumed, not tested. The new entries replace the old ones in memory."
