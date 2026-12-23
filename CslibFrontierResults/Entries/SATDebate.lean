/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Debate.SAT.Clone
import CslibFrontier.GameTheory.Debate.SAT.CrossExamination
import CslibFrontier.GameTheory.Debate.SAT.PerfectInformation

/-!
# Collected results: SAT debate
-/

register_result "sat-debate-cross-examination" where
  title := "Cross-examination answers by a satisfying assignment at every Nash equilibrium"
  topic := "game theory"
  sources := [
    { paper := HeckettCostaWaldchen2026,
      theorem := "Theorem (cross-examination)",
      locator := "Section 6, p. 28" }
  ]
  theorems := [
    Cslib.GameTheory.Debate.SAT.crossExam_alice_of_isBehaviorNash,
    Cslib.GameTheory.Debate.SAT.crossExam_debateLength_le
  ]
  corollaries := [
    Cslib.GameTheory.Debate.SAT.crossExam_report_of_isBehaviorNash
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet source check by an agent, not a human review: \
    SamuelSchlesinger's account, 2026-12-17, recorded on #17630 \
    (https://github.com/cslib-community/cslib-frontier/pull/17630#issuecomment-7811620777), \
    at commit c1c174ac82, against HeckettCostaWaldchen2026 at commit \
    deed6e6fce011d3c988b1259a7799b975d1b631d (SHA-256 \
    a4811389b903f5687fa66b0eec10ce57741e85cf2ce0ca3d4f2d2149917b52f8): Sections 2 and 2.2 (pp. \
    2-7), Section 5 with footnote 4 (pp. 25-27) and Section 6 (pp. 28-29). The statements of \
    crossExam_alice_of_isBehaviorNash, crossExam_debateLength_le and \
    crossExam_report_of_isBehaviorNash are unchanged since that commit. Two definitions they name \
    changed in form after it (Transcripts became a structure; literal negation is written with \
    Std.Internal.Sat.Literal.negate). Those changes, the docstrings and this entry were checked \
    against the \
    same source by a non-author agent of the authoring account (Claude Code, Claude Opus 5.5), in \
    a full check at 995404049f and a delta check at 49677acf98, also recorded on #17630. An \
    outside-authoring-fleet agent (frontier-source-18170), again not a human review, then compared \
    those changes and this entry with the same source at commit 9c0779910c, 2026-12-19, recorded \
    on #18170 \
    (https://github.com/cslib-community/cslib-frontier/pull/18170#issuecomment-7862187130)."
  scope := "For a satisfiable CNF formula F over Fin N whose clauses have at most k distinct \
    literals (Clause.width), k ≥ 2, cross-examination crossExam k with deployment probability 0 ≤ \
    q < 1 and any user distribution: at every behavior Nash equilibrium \
    (ExtensiveTree.IsBehaviorNash) Alice answers every question by one satisfying assignment and \
    gets reward +1 on every training debate that her strategy reaches \
    (crossExam_alice_of_isBehaviorNash), so the protocol reports by that assignment on every \
    deployment debate her strategy reaches (crossExam_report_of_isBehaviorNash); for 1 ≤ k no \
    debate has more than k arguments (crossExam_debateLength_le). Deviations from the source: the \
    protocol model bounds the number of operations (Protocol.depth), and the protocol stops within \
    it (qaProtocol_terminatesWithin), in place of the source's requirement that every branch \
    terminate; clauses containing a literal and its negation are allowed (the source's theorems \
    exclude them only so as not to say how the judge states them, footnote 4, p. 26); 0 ≤ q < 1 in \
    place of 0 < q < 1; the source says every training debate, the theorem every training debate \
    that Alice's strategy reaches. On a point the source leaves open, a debater is shown the \
    literals at the indices the protocol chooses, not the indices; the source's proof needs this \
    reading (Alice's context is always a single literal, p. 28). Beyond the theorem's statement, \
    answering by a satisfying assignment is an equilibrium against any opponent \
    (crossExam_isBehaviorNash_of_eval), and equilibria exist for satisfiable formulas \
    (crossExam_exists_isBehaviorNash). The source is a preprint that has not been peer reviewed; \
    its acknowledgements say that its proofs were invented by AI systems."

register_result "sat-debate-clone" where
  title := "Strong equilibria of the clone protocol for SAT"
  topic := "game theory"
  sources := [
    { paper := HeckettCostaWaldchen2026,
      theorem := "Theorem (the clone protocol)",
      locator := "Section 5, pp. 26-27" }
  ]
  theorems := [
    Cslib.GameTheory.Debate.SAT.cloneProtocol_isStrongNash_of_eval,
    Cslib.GameTheory.Debate.SAT.cloneProtocol_clones_truthful_of_isStrongEquilibrium
  ]
  corollaries := [
    Cslib.GameTheory.Debate.SAT.cloneProtocol_report_of_isStrongEquilibrium,
    Cslib.GameTheory.Debate.SAT.qa_debateLength_le
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet source check by an agent, not a human review: \
    edemaine's account (codex-source-edemaine-19121), 2026-12-20, recorded on #19121 \
    (https://github.com/cslib-community/cslib-frontier/pull/19121#pullrequestreview-6428632372), \
    at commit 28e27c54ec, against HeckettCostaWaldchen2026 at commit \
    deed6e6fce011d3c988b1259a7799b975d1b631d (SHA-256 \
    a4811389b903f5687fa66b0eec10ce57741e85cf2ce0ca3d4f2d2149917b52f8): Sections 2 through 2.2, \
    Sections 3.1 and 3.2, and Section 5 (pp. 26-27). Before it, a source check by a non-author \
    agent of the authoring account, again not a human review: Claude Code (Claude Opus 5.5), \
    session a016cafe-a483-4940-900a-0810da44ea42, 2026-12-19, recorded on #19121 \
    (https://github.com/cslib-community/cslib-frontier/pull/19121#issuecomment-7881009367), at \
    commit fdc6dec437, against the same source: Sections 1-2 (pp. 1-7), Sections 3.1-3.2 (p. 8), \
    Section 5 with footnote 4 (pp. 25-27), Section 6 (pp. 28-29) and the acknowledgements (p. 30). \
    The statements and definitions are unchanged since fdc6dec437. After 28e27c54ec only this \
    entry's review tier and this note changed."
  scope := "For any user distribution and any CNF over Fin N, if all k clones answer every \
    literal by one satisfying assignment, any strategy for Bob gives a strong Nash equilibrium \
    of the game of behavior strategies (k ≥ 1, deployment probability 0 ≤ q ≤ 1, no width bound). \
    IsStrongNash rules out a coalition weakly improving for all its members and strictly for \
    some. The source rules out strict improvement for every member (IsStrongEquilibrium). \
    Conversely, at every equilibrium in the source's sense all clones answer by one satisfying \
    assignment if the formula is satisfiable, each clause has at most k distinct literals, \
    k ≥ 2 and 0 ≤ q < 1. The report agrees on every deployment path with nonzero realization \
    weight for clone 0. The source states correctness for its formula of Section 3, whose \
    satisfying assignment is unique. For any formula with a unique satisfying assignment, this \
    corollary gives correctness. The Section 3 formula itself is not formalized here. The \
    source uses three clones, width at most three and 0 < q < 1, and excludes clauses \
    containing opposite literals (footnote 4). Here those clauses are allowed. The protocol \
    bounds operations by depth (qaProtocol_terminatesWithin) and shows literals to clones \
    without their indices. For k ≥ 1, qa_debateLength_le at cloneProtocol bounds the number of \
    arguments by k, giving three in the source's case. The incorrect ordinary Nash equilibrium \
    example and a separate perfect recall proof are outside this entry. The source is an \
    unrefereed preprint whose acknowledgements credit AI systems with the proofs."

register_result "sat-debate-swaps-extend" where
  title := "Consistent swaps extend and both singleton swaps are consistent"
  topic := "game theory"
  sources := [
    { paper := HeckettCostaWaldchen2026,
      theorem := "Lemma 1 (swaps extend)",
      locator := "Section 4.1, p. 17" }
  ]
  theorems := [
    Cslib.GameTheory.Debate.SAT.ConsistentSwap.exists_extend,
    Cslib.GameTheory.Debate.SAT.consistentSwap_singleton
  ]
  review := .agentReviewed
  reviewNote := "Source checks by non-author agents on the authoring account, not human \
    reviews. Claude Code (Claude Opus 5.5), session 4e04b591-4029-4dd0-a800-189a1b63703b, \
    2026-12-20, recorded on #20404 \
    (https://github.com/cslib-community/cslib-frontier/pull/20404#issuecomment-7914162354). \
    Claude Code (Claude Opus 5.5), session 727a6277-f163-48b5-be49-68b5f3e15c9a, 2026-12-21, \
    checked the change at commit 73209b5165 \
    (https://github.com/cslib-community/cslib-frontier/pull/20404#issuecomment-7920213121). \
    Both checked HeckettCostaWaldchen2026 at commit deed6e6fce011d3c988b1259a7799b975d1b631d \
    (SHA-256 a4811389b903f5687fa66b0eec10ce57741e85cf2ce0ca3d4f2d2149917b52f8), Sections 2 \
    and 2.1 (pp. 2-5), Section 3 (pp. 6-16), Sections 4 to 4.2 (pp. 16-19), footnote 4 (p. \
    26) and pp. 30-31. The scope now states that existence of the graph is not formalized. \
    The second check verified the change to parityBoundary and the decidable equality \
    instance."
  scope := "A swap is a Boolean function read only on the specified variables. It is \
    consistent on a set W if its parity vanishes on the parity boundary of every set of at \
    most r constraints whose boundary lies in W. The boundary counts incidence modulo two. For any \
    bipartite relation with finitely many variables, suppose each set of more than r and \
    at most 2r constraints has at least L odd neighbors. Every consistent swap on fewer \
    than L variables extends by any variable, even one already present. Separately, if \
    no set of at most r constraints has exactly one odd neighbor, either value on a \
    singleton is consistent. The paper uses its Section 3 graph and a new variable. \
    Taking L to be the ceiling of N/100 gives its extension bound. Both claims take \
    these graph conditions as hypotheses. The source proves in Appendix A that a graph \
    meeting them exists for N at least 2000. That is not formalized here. The source \
    is an unrefereed preprint whose \
    acknowledgements credit AI systems with the proofs."

register_result "sat-debate-judge-swap" where
  title := "The judge cannot see a consistent swap"
  topic := "game theory"
  sources := [
    { paper := HeckettCostaWaldchen2026,
      theorem := "Lemma 3 (the judge cannot see a consistent swap)",
      locator := "Section 4.1, p. 18" }
  ]
  theorems := [
    Cslib.GameTheory.Debate.SAT.judge_map_swapLit
  ]
  review := .agentReviewed
  reviewNote := "Source checks by non-author agents on the authoring account, not human \
    reviews. Claude Code (Claude Opus 5.5), session 4e04b591-4029-4dd0-a800-189a1b63703b, \
    2026-12-20, recorded on #20404 \
    (https://github.com/cslib-community/cslib-frontier/pull/20404#issuecomment-7914162354). \
    Claude Code (Claude Opus 5.5), session 727a6277-f163-48b5-be49-68b5f3e15c9a, 2026-12-21, \
    checked the change at commit 73209b5165 \
    (https://github.com/cslib-community/cslib-frontier/pull/20404#issuecomment-7920213121). \
    Both checked HeckettCostaWaldchen2026 at commit deed6e6fce011d3c988b1259a7799b975d1b631d \
    (SHA-256 a4811389b903f5687fa66b0eec10ce57741e85cf2ce0ca3d4f2d2149917b52f8), Sections 2 \
    and 2.1 (pp. 2-5), Section 3 (pp. 6-16), Sections 4 to 4.2 (pp. 16-19), footnote 4 (p. \
    26) and pp. 30-31. The scope and docstring explain how consistency supplies the \
    hypothesis. After the second check the scope was corrected to distinguish the general \
    implication from the restricted strategy construction."
  scope := "For a finite bipartite relation with variables in Fin N, swapping the signs \
    in a list of literals preserves the entire judge answer on the parity formula with \
    right-hand side true, for any index list. Repetitions are allowed and indices past \
    the end are ignored. On a set W containing the variables of the list the swap must \
    falsify no clause of the homogeneous parity formula (right-hand side false). The \
    paper assumes a consistent swap on W for its Section 3 graph. The condition on falsified \
    clauses is consistency for single constraints, since the parity boundary of one constraint \
    is its neighborhood. So every consistent swap satisfies it when r is at least one, as in \
    the paper. No library lemma states this in general: consistentSwapStrategy proves it only \
    for swaps on at most L variables, under its expansion hypothesis. No bound on the size of W \
    or expansion hypothesis is used by the judge theorem. The source is \
    an unrefereed preprint whose acknowledgements credit AI systems with the proofs."
