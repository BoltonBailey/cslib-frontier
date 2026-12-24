/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.BackPropagation
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.BaseChange
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Checker
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Controllability
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Dispatchability
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.DispatchableForm
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.EntryRemoval
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.ExtremeDurations
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.InstantaneousReaction
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.MinimalDispatchability
import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.QuickRemoval
import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.Checker
import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval

/-! # Dynamic controllability of simple temporal networks with uncertainty -/

register_result "hunsberger-stnu-fundamental-theorem" where
  title := "A simple temporal network with uncertainty is dynamically controllable iff it has no \
    semi-reducible negative loop (after Hunsberger 2016)"
  topic := "graph algorithms"
  sources := [
    { paper := Hunsberger2016,
      theorem := "Theorem 9, equivalence of (1) and (2)",
      locator := "Section 4, p. 137; Theorem 4, p. 118, and Theorem 8, p. 130; Table 1, p. 105; \
        Definitions 4-12, pp. 95-98, and 24-28, pp. 104-109" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.STNU.isDynamicallyControllable_iff_not_hasSRNLoop
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Fable 5.2), 2026-12-22, at commit a238ee2be2707f14614391eba074add164852449, recorded \
    on #20999 \
    (https://github.com/cslib-community/cslib-frontier/pull/20999#issuecomment-7970700932). It \
    read Hunsberger's Definitions 1, 2, 4-12, 24-28, 34-37 and 41, Table 1 and Theorems 2-4 \
    and 7-9 in the publisher's version, and Sections 2, 4 and 5 of Cairo and Rizzi. It did not \
    build the code or check the Lean proofs."
  scope := "Finitely many time-points, hence finitely many contingent links, with times in any \
    linearly ordered commutative group (the source uses the reals), lower bounds above zero, and \
    lower bounds at most the upper bounds (the source has them strictly below). Activations may \
    be contingent. Requirements are a matrix, with one bound for each ordered pair. \
    There may be no time-points. The rules do not ask that a lower-case edge be its link's own, \
    or that label removal end at the activation; on paths of the network both always hold. \
    The agent reacts strictly after what it observes; instantaneous reaction is not treated. \
    Conditions (3) and (4) of Theorem 9, on shortest semi-reducible paths, are not stated. The \
    direction from loops to uncontrollability follows the source rule by rule, reading an \
    upper-case edge as a bound on the contingent time-point, which implies a wait of \
    the source's form. The converse uses \
    another strategy than Theorem 8: it waits for the earliest deadline instead of halving the \
    time left, so it needs no division, and it reduces paths by an edge at most as long as the \
    one that the proof of Theorem 8 takes from the set of shortest edges. A strategy that acts as \
    late as possible is already in Cairo and Rizzi (2017, Section 5), for networks with a fixed \
    time horizon. No algorithm and no running-time claim."

register_result "stnu-controllability-base-change" where
  title := "Dynamic controllability is the same in an ordered group of times and in any larger one"
  topic := "graph algorithms"
  original := true
  sources := [
    { paper := Hunsberger2016,
      theorem := "Theorem 9 (background)",
      locator := "Section 4, p. 137" },
    { paper := CairoRizzi2017,
      theorem := "Corollary 17 (integer case, one direction); Theorem 12 (background)",
      locator := "Section 5, p. 8:13" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.STNU.isDynamicallyControllable_map_iff
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Fable 5.2), 2026-12-22, at commit a238ee2be2707f14614391eba074add164852449, recorded \
    on #20999 \
    (https://github.com/cslib-community/cslib-frontier/pull/20999#issuecomment-7970700932). It \
    read Hunsberger's Definitions 1, 2, 4-12, 24-28, 34-37 and 41, Table 1 and Theorems 2-4 \
    and 7-9 in the publisher's version, and Sections 2, 4 and 5 of Cairo and Rizzi. It did not \
    build the code or check the Lean proofs."
  scope := "A strictly monotone homomorphism of linearly ordered commutative groups, such as the \
    integers into the reals, preserves and reflects dynamic controllability of a well-formed \
    finite network. Schedules and durations are both read in the same group: it does not say \
    that a strategy with integer times can meet real durations. The integer case is largely \
    known: for networks with a fixed time horizon, Cairo and Rizzi's Corollary 17 gives integer \
    strategies for integer bounds and durations, and the converse, which they do not state, can \
    be derived from their Theorem 12. The statement for \
    ordered groups, without a horizon, is an independent formulation. Hunsberger's paper works \
    over the reals only and does not discuss other times."

register_result "stnu-controllability-checker" where
  title := "A program decides whether a simple temporal network with uncertainty is dynamically \
    controllable"
  topic := "graph algorithms"
  original := true
  sources := [
    { paper := Hunsberger2016,
      theorem := "Theorem 9, equivalence of (1) and (4) (background); Theorem 7 (background)",
      locator := "Section 4, pp. 137 and 123; Definitions 37-39, pp. 124 and 126" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.STNU.isControllable_iff
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.STNU.isDynamicallyControllable_iff_table
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Fable 5.2), 2026-12-22, at commit c3a61b481c8de0c9df91383d35c7d3ef5ecd5fde, recorded \
    on #21048 \
    (https://github.com/cslib-community/cslib-frontier/pull/21048#issuecomment-7972432048). It \
    read Hunsberger's Definitions 4-12 and 35-40, Table 1, Theorems 7 and 9 and p. 127 in the \
    publisher's version, and compared the program with them. It did not build the library or \
    check the Lean proofs, and it did not read Morris and Muscettola (2005)."
  scope := "Well-formed networks with numbered time-points and links, and times in any linearly \
    ordered commutative group whose operations and order can be computed. The program applies the \
    edge-generation rules in rounds, keeping the shortest edge for each label and endpoints, until \
    a round changes nothing, and then tests the shortest edges without their labels for a negative \
    closed walk. It is not a transcription of a published algorithm. Its bound on the number of \
    rounds, one for each entry of the table, is not that of Theorem 7. No running-time claim. \
    Nothing is claimed for networks that are not well-formed. The agent reacts strictly after \
    what it observes; instantaneous reaction is not treated."

register_result "morris-stnu-instantaneous-reaction" where
  title := "With instantaneous reaction, a simple temporal network with uncertainty is dynamically \
    controllable iff it has no semi-reducible negative loop (after Morris 2006)"
  topic := "graph algorithms"
  sources := [
    { paper := Morris2006,
      theorem := "Theorem 1, for positive least durations",
      locator := "Section 3.2, p. 384; Sections 2.2 and 2.3, pp. 379-382, for the graph and the \
        rules; Section 3.1, pp. 382-383, for the bounds and the normal form" },
    { paper := CairoHunsbergerRizzi2018,
      theorem := "Definition of dynamic controllability and rules (background)",
      locator := "Section 2.1 and Table 1" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.STNU.isDynamicallyControllable_instantaneous_iff
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.STNU.isDynamicallyControllable_slacken_iff,
    Cslib.Algorithms.TemporalNetworks.STNU.isControllable_slacken_iff
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-22, at commit 206ade6fe413b909a67cf875ee50e9339a0c350a, recorded \
    on #21091 \
    (https://github.com/cslib-community/cslib-frontier/pull/21091#issuecomment-7974277769). It \
    read Morris (2006), Sections 2 and 3, Cairo, Hunsberger and Rizzi (2018), Section 2, and the \
    definitions in Hunsberger (2009, 2016) and Morris (2014). It did not build the code or check \
    the Lean proofs, and it did not settle the case of a least duration of zero."
  scope := "Finitely many time-points, with times in any linearly ordered commutative group, and \
    least durations above zero and at most the greatest. Activations may be contingent. Morris \
    takes the least duration at least zero and strictly below the greatest, and states Theorem 1 \
    after assuming, without loss of generality, that every least duration is zero. In discrete \
    time and with a least duration of zero, this definition can accept a network that is \
    controllable only by anticipating a duration, as an example shows; see \
    morris-stnu-zero-durations for that case. What an action may depend on is defined by its time, \
    as in Cairo, Hunsberger and Rizzi, and not by the time-point as in Morris (2006). The graph \
    has no ordinary edges for the bounds of a contingent link. The proof reduces to delayed \
    reaction, by relaxing every requirement by an infinitesimal, as Cairo, Comin and Rizzi \
    (arXiv:1608.04132v4, Definition 21 and Theorem 6) do by a small number for conditional \
    networks. It does not follow Morris, who relies on the correctness of an earlier algorithm. By \
    the same reduction the program for delayed reaction decides controllability with instantaneous \
    reaction, for networks with numbered time-points and links. No running-time claim."

register_result "morris-stnu-back-propagation" where
  title := "Morris's back-propagation algorithm decides whether a simple temporal network with \
    uncertainty is dynamically controllable with instantaneous reaction (after Morris 2014)"
  topic := "graph algorithms"
  sources := [
    { paper := Morris2014,
      theorem := "Theorem 3, for positive least durations, and the algorithm of Figure 1",
      locator := "Section 4; Sections 2 and 3 for the definition, the graph and the normal form" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.STNU.backPropagate_iff
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.STNU.backPropagate_iff_not_hasSRNLoop
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-22, at commit a9480b3865769771b09882f6b8b8e25eca0ca67f, recorded on \
    #21130 \
    (https://github.com/cslib-community/cslib-frontier/pull/21130#issuecomment-7975883064). It \
    read Morris (2014), Sections 2-4 with Figure 1, and Morris (2006), Sections 2.3 and 3.1 \
    and the statements of Theorems 1-3, and compared the program with Figure 1. It did not \
    build the code or check the Lean proofs."
  scope := "Correctness only: there is no running-time claim, and the nearest time-point is found \
    by a scan and not with a heap. Networks with numbered time-points and links, and times in any \
    linearly ordered commutative group whose operations and order can be computed. The program is \
    that of Figure 1, with these differences. Morris first brings the network into normal form, \
    where every least duration is zero, and the program takes it as it is. And a time-point has \
    one search for each upper-case edge into it and one for its negative ordinary edges, instead \
    of being split beforehand. A search starts from negative edges only, while Figure 1 as printed \
    queues every edge into the time-point: the ordinary ones left out would not change an answer, \
    but a lower-case one could make the program reject a dynamically controllable network. Every \
    time-point is searched from. The equivalence with the absence of semi-reducible negative loops \
    allows least durations of zero. The equivalence with dynamic controllability is for positive \
    ones only. Morris allows zero, and states Theorem 3 for networks in normal form; see \
    morris-stnu-back-propagation-zero-durations for that case. The graph has no ordinary edges for \
    the bounds of a contingent link. The proof that a network accepted by the program has no such \
    loop is not that of Morris: it reads a certificate off the distances."

register_result "morris-stnu-cubic-time" where
  title := "Dynamic controllability of simple temporal networks with uncertainty is decided in \
    cubic time on the word RAM (after Morris 2014)"
  topic := "graph algorithms"
  sources := [
    { paper := Morris2014,
      theorem := "The O(N^3) running time of the algorithm of Figure 1, for integer bounds",
      locator := "Section 4, the paragraph on complexity after Figure 1, with Theorem 3 for \
        correctness; Section 2 for the definition and the bounds; Section 3 for the normal form" }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.TemporalNetworks.decidesInTime_isDynamicallyControllable_real
  ]
  corollaries := [
    Cslib.Algorithms.WordRAM.TemporalNetworks.decidesInTime_isDynamicallyControllable,
    Cslib.Algorithms.WordRAM.TemporalNetworks.decidesInTime_isCausallyControllable,
    Cslib.Algorithms.WordRAM.TemporalNetworks.inputAdmissible_encode
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet source check by an agent, not a human review: \
    codex-source-21711 (edemaine's account), 2026-12-24, at commit \
    57858bfdba2ff6a2350c8a95fac6f70244e0c883, recorded on #21711 \
    (https://github.com/cslib-community/cslib-frontier/pull/21711#pullrequestreview-6490795830). \
    It read Sections 2 and 4, Figure 1 and Theorem 3 in the author's copy at NASA. An \
    earlier check: source check by a non-author agent of the authoring fleet, not a \
    human review: Claude (Opus 5.6), 2026-12-23, at commit \
    dab296900749de8146dade6c252db17bbe036946, recorded on #21711 \
    (https://github.com/cslib-community/cslib-frontier/pull/21711#issuecomment-8019742379). \
    It read Morris (2014), Sections 2-4 with Figure 1 and the remarks on sparse networks \
    in Section 6, and compared the statements, their definitions and the program with \
    them. It did not build the code or check the Lean proofs."
  scope := "A fixed word-RAM program that halts within 200 (n + 1)^3 instructions for n numbered \
    time-points, at every word width that fits a bound linear in n^2 and in the largest \
    absolute value of a bound of the network. The theorem is for instantaneous reaction, real \
    times and durations, least durations from zero on and positive greatest ones. Morris also \
    requires the least duration to be less than the greatest, while here they may be equal. \
    The bounds of the network are integers of one word each, while Morris has real bounds and \
    no machine model. The corollaries are for integer times: dynamic controllability for \
    positive least durations, and causal strategies, which order the events within an instant \
    and which Morris does not have, from zero on. The program differs from Figure 1 as \
    described in morris-stnu-back-propagation: links are not brought into normal form, a \
    time-point has one search for each upper-case edge into it and one for its negative \
    ordinary edges, searches start from negative edges only, every time-point is searched \
    from, and the graph has no ordinary edges for the bounds of a contingent link. In \
    addition, a search that reaches an unfinished time-point is dropped and later run again, \
    instead of waiting for a recursive call, and the nearest time-point is found by a scan and \
    not with a Fibonacci heap. The remarks of Morris on sparse networks are not covered."

register_result "morris-stnu-zero-durations" where
  title := "The theorem on instantaneous reaction holds for contingent links that can \
    take no time, in dense time or with an order of the events within an instant (after Morris \
    2006)"
  topic := "graph algorithms"
  sources := [
    { paper := Morris2006,
      theorem := "Theorem 1",
      locator := "Section 3.2, p. 384; Section 3.1, pp. 382-383, for the bounds" },
    { paper := Morris2014,
      theorem := "Theorem 2, which restates it",
      locator := "Section 3; Section 2 for the definition" },
    { paper := CairoCominRizzi2016,
      theorem := "Definitions 14-16 and 21 and Theorem 6, for conditional networks (background)",
      locator := "Section 3 of the extended version, arXiv:1608.04132v4" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.STNU.isDynamicallyControllable_instantaneous_iff_of_dense,
    Cslib.Algorithms.TemporalNetworks.STNU.isCausallyControllable_iff_not_hasSRNLoop
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.STNU.isCausallyControllable_iff_isDynamicallyControllable,
    Cslib.Algorithms.TemporalNetworks.STNU.isDynamicallyControllable_slacken_iff_causal,
    Cslib.Algorithms.TemporalNetworks.STNU.isControllable_slacken_iff_causal
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 32fc57609124f3ccff763f0fea847c529ff6cf70, recorded on \
    #21165 \
    (https://github.com/cslib-community/cslib-frontier/pull/21165#issuecomment-7977525439). It \
    read Morris (2006), Sections 2 and 3, Morris (2014), Sections 2-4 with Figure 1, Cairo, \
    Hunsberger and Rizzi (2018), Section 2, and the definitions and the reduction in Cairo, Comin \
    and Rizzi. It did not build the code or check the Lean proofs."
  scope := "Finitely many time-points, least durations at least zero and at most the greatest, and \
    greatest durations above zero. This includes the bounds of Morris, who has the least strictly \
    below the greatest. The first theorem is for times in a densely ordered commutative group, \
    such as the reals, and the definition of morris-stnu-instantaneous-reaction. The second is for \
    any linearly ordered commutative group and causal strategies: a strategy gives every \
    time-point a time and an integer rank, a link of duration zero ends one rank after its \
    activation, and an action depends on what ends before it in this order. Morris has no such \
    order. The first theorem defines what is known by the time, as Morris (2014) does, not by the \
    time-point as in 2006. An example with integer times shows that the first theorem fails in \
    discrete time. For positive least durations the two definitions agree. The order follows \
    Cairo, Comin and Rizzi, who show that the same is needed for conditional networks and order \
    the observations at one time; the definition for contingent links is our own. The reduction to \
    delayed reaction also has a counterpart there. The other differences from Morris are those of \
    morris-stnu-instantaneous-reaction. No running-time claim."

register_result "morris-stnu-back-propagation-zero-durations" where
  title := "Morris's back-propagation algorithm is correct for contingent links that can take no \
    time, in dense time or with an order of the events within an instant (after Morris 2014)"
  topic := "graph algorithms"
  sources := [
    { paper := Morris2014,
      theorem := "Theorem 3",
      locator := "Section 4; Section 2 for the definition and the bounds; Section 3 for the \
        normal form" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.STNU.backPropagate_iff_of_dense,
    Cslib.Algorithms.TemporalNetworks.STNU.backPropagate_iff_isCausallyControllable
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 32fc57609124f3ccff763f0fea847c529ff6cf70, recorded on \
    #21165 \
    (https://github.com/cslib-community/cslib-frontier/pull/21165#issuecomment-7977525439). It \
    read Morris (2006), Sections 2 and 3, Morris (2014), Sections 2-4 with Figure 1, Cairo, \
    Hunsberger and Rizzi (2018), Section 2, and the definitions and the reduction in Cairo, Comin \
    and Rizzi. It did not build the code or check the Lean proofs."
  scope := "The program of morris-stnu-back-propagation, with the same differences from Figure 1, \
    and the strategies, time domains and bounds of morris-stnu-zero-durations. This includes \
    networks in Morris's normal form, where every least duration is zero. Networks with numbered \
    time-points and links, and times whose operations and order can be computed. A link that \
    always takes no time is excluded, as in the source: an example in the module shows that the \
    program can then accept a network that is not causally controllable. No running-time claim."

register_result "hunsberger-posenato-stnu-dispatchability" where
  title := "A simple temporal network with uncertainty is dispatchable iff every run of the \
    execution algorithm succeeds (after Hunsberger and Posenato 2024)"
  topic := "graph algorithms"
  sources := [
    { paper := HunsbergerPosenato2024,
      theorem := "Corollary 1",
      locator := "Definition 1, p. 255; Definitions 3 and 4, p. 257; Algorithms 2-8, \
        pp. 258-260; Theorem 2, p. 261; Corollary 1, p. 263" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.ExtendedSTNU.isDispatchable_iff_runsSucceed
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 06393fbba3587d5df3657e284b8f040dbe9db19e, recorded \
    on #21220 \
    (https://github.com/cslib-community/cslib-frontier/pull/21220#issuecomment-7983334359). It \
    read the proceedings version of Hunsberger and Posenato (2024), pp. 255 and 257-263, and the \
    passages on activations and misleading waits in their ICAPS 2024 paper \
    (HunsbergerPosenato2024Minimal), pp. 291-292. It did not check the proofs."
  scope := "Networks with positive waits, finitely many time-points, positive least durations, \
    distinct contingent time-points for distinct links, and times in any linearly ordered \
    commutative group (the source uses the reals). The bounds of a link may be equal. A run is a \
    sequence of single events, for given durations that the agent does not see, instead of the \
    source's pseudocode with an oracle. Links end no earlier than the current time, which the \
    source's oracle leaves implicit. The source's algorithm fails as soon as no enabled \
    time-point can be executed by the first deadline because of its waits. Read literally, it \
    can therefore fail in a dispatchable network if a wait is longer than the greatest duration \
    of its link; the same authors' ICAPS 2024 paper (HunsbergerPosenato2024Minimal) shortens \
    such waits first. Here a run fails only if it gets stuck or ends with a constraint violated, \
    and waits can have any positive length. The module has an example. Activations may be \
    contingent, and waits on such links count; the source's algorithm, read literally, activates \
    waits only when an executable time-point is executed. Dispatchability for known durations is \
    that of Morris (2016). Success includes waits on contingent time-points. No running-time \
    claim, and nothing about making a network dispatchable."

register_result "morris-stnu-dispatchable-controllable" where
  title := "A dispatchable simple temporal network with uncertainty is dynamically controllable \
    (after Morris 2014)"
  topic := "graph algorithms"
  sources := [
    { paper := Morris2014,
      theorem := "Theorem 4, for positive least durations",
      locator := "Section 5, Definition 3 and Theorem 4; Section 2 for the definition and the \
        bounds; Section 3 for waits and the normal form" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.ExtendedSTNU.IsDispatchable.isDynamicallyControllable
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.ExtendedSTNU.IsDispatchable.exists_isDynamic
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human \
    review: Claude (Opus 5.6), 2026-12-23, at commit 06393fbba3587d5df3657e284b8f040dbe9db19e, \
    recorded on #21220 \
    (https://github.com/cslib-community/cslib-frontier/pull/21220#issuecomment-7983334359). It \
    read a report copy of Morris (2014), Section 2, Section 3 up to Definition 1 and Section 5 \
    up to Theorem 7, not compared with the publisher's version. It did not check the proofs."
  scope := "Instantaneous reaction, networks with positive waits, finitely many time-points, \
    positive least durations, distinct contingent time-points for distinct links, and times in \
    any linearly ordered commutative group. Morris also allows a least duration of zero, which \
    is not covered. He states Theorem 4 after assuming, without loss of generality, that \
    networks are in normal form, where every least duration is zero; here networks are taken as \
    they are. He has the least duration strictly below the greatest; here they may be equal. The \
    strategy respects the waits (via ExtendedSTNU.IsViable), and the additional theorem states \
    this directly in terms of the projections. The proof makes the source's \
    dispatching execution explicit: the agent plans its next action as if every running link \
    took its greatest duration, and plans again when a link ends. No running-time claim."

register_result "morris-stnu-dispatchable-form" where
  title := "Morris's algorithm with its distances saved turns a dynamically controllable simple \
    temporal network with uncertainty into a dispatchable one (after Morris 2014)"
  topic := "graph algorithms"
  sources := [
    { paper := Morris2014,
      theorem := "Dispatchability of the result of determineDC+, for positive least durations",
      locator := "End of Section 4 for determineDC+; end of Section 5, after Theorem 7, for the \
        claim; Definitions 3 and 4 and Theorems 6 and 7 for the terms and the source's argument" },
    { paper := Morris2016,
      theorem := "Dispatchability of all projections by plus-minus reductions, informal",
      locator := "Section on temporal uncertainty, p. 251; Theorem 2 for vee-paths" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.STNU.isSome_dispatchableForm_iff,
    Cslib.Algorithms.TemporalNetworks.STNU.isDispatchable_of_dispatchableForm,
    Cslib.Algorithms.TemporalNetworks.STNU.isViable_iff_of_dispatchableForm
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.STNU.le_projection_of_dispatchableForm,
    Cslib.Algorithms.TemporalNetworks.STNU.links_of_dispatchableForm
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 01fb1578624fc9f5959f405a6f5dcedb2cba9dfd, recorded \
    on #21424 \
    (https://github.com/cslib-community/cslib-frontier/pull/21424#issuecomment-8001426186). It \
    read a report copy of Morris (2014), not compared with the publisher's version, and Morris \
    (2016), pp. 244-252, and worked both examples by hand. It did not check the proofs."
  scope := "Instantaneous reaction, networks with numbered time-points and links, positive least \
    durations, distinct contingent time-points for distinct links, and times in any linearly \
    ordered commutative group whose operations and order can be computed. Positive least \
    durations are needed: the source assumes a normal form in which they are all zero, and an \
    example in the module shows that the result then need not be dispatchable in the sense of its \
    Definition 3. The program is that of morris-stnu-back-propagation, with the same differences \
    from Figure 1, and also returns its distances. The source derives the claim from its Theorem \
    7, that it is enough to look at projections with at most one greatest duration. As stated \
    that theorem needs a further hypothesis: the module has an example in normal form. The proof \
    here follows the sketch in Morris (2016) instead. That the result has the same viable dynamic \
    strategies (including the new waits, via ExtendedSTNU.IsViable) is not stated in the source. \
    The bounds of a link may be equal. Dispatchability \
    for known durations is that of Morris (2016). No running-time claim, and the result need not \
    be minimal."

register_result "cairo-rizzi-stnu-extreme-durations" where
  title := "Dynamic controllability does not change if durations can only be least or greatest, or \
    are revealed early, but not before the least duration (Cairo and Rizzi 2017)"
  topic := "graph algorithms"
  sources := [
    { paper := CairoRizzi2017,
      theorem := "Corollary 14; Definitions 2 and 3; Lemmas 4 and 6 (background)",
      locator := "Section 5, p. 8:13; Section 4, pp. 8:8-8:9; Section 2, p. 8:5" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.STNU.isDynamicallyControllableOn_iff,
    Cslib.Algorithms.TemporalNetworks.STNU.isDynamicallyControllableRevealing_iff
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.STNU.isDynamicallyControllableOn_extremes_iff
  ]
  review := .externalAgentReviewed
  reviewNote := "Source check by Codex, a non-author agent outside the authoring fleet, not a \
    human review, 2026-12-24, at commit 33bfee2cfab2c47606c3dd5c824e57404200cc89, \
    recorded on #22082 \
    (https://github.com/cslib-community/cslib-frontier/pull/22082#issuecomment-8044960228). \
    It compared the definitions and all statements of this entry with the source, \
    and did not review the proofs. Earlier source checks: by a non-author agent of \
    the authoring fleet, not a human review: Claude (Opus 5.6), 2026-12-23, at \
    commit 9b32e4aa391785d74ab684498af8c273cebf4029, recorded on #21539 \
    (https://github.com/cslib-community/cslib-frontier/pull/21539#issuecomment-8009655026). \
    It read all of the source and compared Definition 2, Lemma 6 and Corollary 14 \
    with the statements. It did not check the proofs. A later change, which weakens \
    the hypotheses of a lemma and rewords the documentation, was checked by another \
    such agent at commit e99da38f05a50e198870557b8d250bb1239de398 \
    (https://github.com/cslib-community/cslib-frontier/pull/21539#issuecomment-8010422481). \
    The theorem on durations that are revealed early was added later, with \
    Definition 3 and Lemma 4 of the source, and compared with the source by another \
    such agent on 2026-12-24 at commit b4222c0e952c7898dc4dca75d522768886150522, \
    recorded on #22082 \
    (https://github.com/cslib-community/cslib-frontier/pull/22082#issuecomment-8044616384)."
  scope := "Well-formed networks (in particular, positive least durations) with finitely many \
    time-points, times in any linearly ordered commutative group (the source uses the \
    reals), and delayed or instantaneous reaction (the source has delayed reaction only). \
    The durations are known to form a situation in a set that is extremal-closed in the \
    sense of Definition 2 and not empty, as in Section 2 of the source. No time horizon is \
    needed, where Theorem 12 of the source assumes one. The second half of Corollary 14 is \
    about least and greatest durations only, and that is the corollary here; the theorems are for \
    every such set, as is Lemma 6 of the source, which is the soundness direction. For the \
    first half, the time from the activation of a link until its duration is revealed is any \
    function of the link and the duration, from the least duration up to the duration itself. \
    It may not depend on the rest of the situation. The proof uses the \
    edge-generation rules and semi-reducible negative loops instead of the source's rules \
    and its late strategy."

register_result "stnu-minimum-dispatchable-networks" where
  title := "If only contingent links fix distances, irredundant dispatchable simple temporal \
    networks with uncertainty have the fewest entries among equivalent ones"
  topic := "graph algorithms"
  original := true
  sources := [
    { paper := HunsbergerPosenato2024Minimal,
      theorem := "Definition 9 and Theorem 6 (background)",
      locator := "Definition 3, p. 291; Definition 9, p. 292; Algorithm 1, p. 294; Theorem 5, \
        p. 297; Theorem 6, p. 298" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.ExtendedSTNU.IsIrredundant.size_le
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.ExtendedSTNU.IsDispatchable.isIrredundant_iff,
    Cslib.Algorithms.TemporalNetworks.ExtendedSTNU.IsDispatchable.exists_isPart_isIrredundant
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 052813d52fd83477dde40de7dd5db2a53f0010d8, \
    recorded on #21519 \
    (https://github.com/cslib-community/cslib-frontier/pull/21519#issuecomment-8008692206). \
    It read the definitions, the algorithm, Lemma 3 and Theorems 5 and 6 of the source, \
    and recomputed the examples. It did not check the proofs. The later changes, among \
    them that the size may be infinite, were checked by another such agent at commit \
    33da6c0484adfd2cee2e7a4ab85083baa3558252 \
    (https://github.com/cslib-community/cslib-frontier/pull/21519#issuecomment-8010421937)."
  scope := "Finitely many contingent links, positive least durations, distinct contingent \
    time-points for distinct links, and times in any linearly ordered commutative group. \
    The source leaves the distinctness implicit. Another hypothesis is not in the \
    source: there are no durations for which two time-points that no chain of links \
    joins are at a fixed distance from each other. An example in the module shows that \
    the conclusion can fail without it. Every link has a least duration strictly below \
    its greatest, as in the source's Definition 3; whether this is needed is left open. \
    The source's algorithm and its Theorems 5 and 6 about it are not formalized. The \
    algorithm removes edges with the help of stand-in edges and then removes those; here \
    every removal has to keep the network equivalent and dispatchable. Theorem 6 states \
    that the result has a minimal number of edges, and its proof argues that no single \
    edge of the result can be removed. The theorem here compares an irredundant network \
    with every equivalent dispatchable one. The size counts requirements between \
    different time-points, and waits; it is infinite if there are infinitely many. \
    Equivalent networks have the same links, and their bounds are not counted. No \
    running-time claim."

register_result "stnu-entry-removal" where
  title := "A program reduces a dispatchable simple temporal network with uncertainty to an \
    equivalent irredundant one, by an exact test for each entry"
  topic := "graph algorithms"
  original := true
  sources := [
    { paper := HunsbergerPosenato2024Minimal,
      theorem := "Algorithms 1-3 and Theorems 3-6 (background)",
      locator := "Algorithms 1 and 2, p. 294; Algorithm 3 and Theorem 3, p. 295; Theorem 4, \
        p. 296; Theorem 5, p. 297; Theorem 6, p. 298" }
  ]
  theorems := [
    Cslib.Algorithms.TemporalNetworks.ExtendedSTNU.IsDispatchable.shrink,
    Cslib.Algorithms.TemporalNetworks.ExtendedSTNU.IsDispatchable.canRemove_iff
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.ExtendedSTNU.IsDispatchable.size_shrink_le,
    Cslib.Algorithms.TemporalNetworks.ExtendedSTNU.IsDispatchable.worstDist_le_iff
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 489ece8dc98fa753c15117a81aea7a0bdd3e5320, \
    recorded on #21731 \
    (https://github.com/cslib-community/cslib-frontier/pull/21731#issuecomment-8020537055). \
    It read Definitions 1-11, Algorithms 1-3, Lemmas 1-3, Theorems 1-6 and Corollary 1 \
    of the source, compared the statements and definitions with them, and recomputed the \
    examples. It did not build the code or check the Lean proofs."
  scope := "Finitely many time-points and contingent links, positive least durations, distinct \
    contingent time-points for distinct links, and times in any linearly ordered commutative \
    group, nontrivial except in the corollary on the fewest entries. The list of entries has to \
    contain all requirements and waits. The input has to be dispatchable already. The program is \
    not the source's Algorithm 1, which adds stand-in edges, removes edges with their help and \
    then removes those. Here entries are only removed, one at a time, each after a test on the \
    network that is left. The test compares a requirement with the longest that the shortest path \
    between its ends can get, which the source calls d* and computes in another way. For a wait \
    the test first fixes the duration of its link at one value. The result is irredundant: no \
    equivalent dispatchable network is left when some of its entries are removed. Requirements \
    from a time-point to itself are not counted. It has the fewest entries among all equivalent \
    dispatchable networks if every link has a least duration strictly below its greatest and only \
    links fix distances. An example in the module shows that if more than links fix distances, \
    the size can depend on the order in which entries are tested. The source's Theorem 6 states a \
    minimal number of edges without the condition that only links fix distances. Equivalent \
    networks have the same links here. The source's algorithm and its theorems are not \
    formalized. No running-time claim."

register_result "stnu-entry-removal-cubic-time" where
  title := "If only contingent links fix distances and their durations vary, redundant entries \
    of a dispatchable simple temporal network with uncertainty are removed in cubic time on the \
    word RAM"
  topic := "graph algorithms"
  original := true
  sources := [
    { paper := HunsbergerPosenato2024Minimal,
      theorem := "Algorithms 1-3, Theorems 3-6 and the O(k n^3) running time (background)",
      locator := "Algorithms 1 and 2, p. 294; Algorithm 3 and Theorem 3, p. 295; Theorem 4, \
        p. 296; Theorem 5, p. 297; Theorem 6, p. 298" }
  ]
  theorems := [
    Cslib.Algorithms.WordRAM.EntryRemoval.exists_shrink_program,
    Cslib.Algorithms.WordRAM.EntryRemoval.Instance.output_spec
  ]
  corollaries := [
    Cslib.Algorithms.TemporalNetworks.ExtendedSTNU.IsDispatchable.quickShrink_eq
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent of the authoring fleet, not a human review: \
    Claude (Opus 5.6), 2026-12-23, at commit 84979007c5cac4ac7cb081a7817abfa6972a2f02, \
    recorded on #21786 \
    (https://github.com/cslib-community/cslib-frontier/pull/21786#issuecomment-8024073256). \
    The statements about the source, the locators, the conditions and the examples were \
    checked. No theorem of the source is claimed."
  scope := "A fixed word-RAM program that halts within C (n + 1)^3 instructions for n numbered \
    time-points, for a constant C that is not given, at every word width that fits a bound \
    quadratic in n and linear in n times the largest absolute value of a bound of the network. \
    The bounds of the network are integers of one word each, and all times and durations are \
    integers too, also in the notions of dispatchable and equivalent; the source has real \
    numbers. The network has to be dispatchable already, with positive least durations \
    strictly below the greatest ones, distinct contingent time-points for distinct links, and \
    waits for a positive time (negative entries), and only links may fix distances. The source \
    has no such condition on fixed distances. Examples show that the quicker test can remove \
    too much if more than links fix distances, or if a link has only one duration. The output \
    words are the requirements and the waits that are left, without the sizes and the links, \
    which stay the same. They describe the network of stnu-entry-removal for one \
    order of the entries: it is irredundant and equivalent to the input, and has the fewest \
    entries among all equivalent dispatchable networks. The program is not the source's \
    Algorithm 1, which removes entries with the help of stand-in edges and takes O(k n^3) for \
    k links. The source finds the longest shortest paths with stand-in edges, in up to k \
    rounds (Algorithm 2). Here they are found without such edges, one time-point after the \
    other. They are computed once, and the test of an entry uses only the first steps of the \
    paths from its start. The source's algorithms and theorems are not formalized."
