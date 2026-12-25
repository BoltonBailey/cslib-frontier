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
import CslibFrontier.GameTheory.Debate.SAT.Notebook
import CslibFrontier.GameTheory.Debate.SAT.PerfectInformation
import CslibFrontier.GameTheory.Debate.SAT.ProgramLaw
import CslibFrontier.GameTheory.Debate.SAT.InvariantTargets
import CslibFrontier.GameTheory.Debate.SAT.SwapBranch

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
    implication from the restricted strategy construction. \
    On 2026-12-23 Claude Code (Claude Opus 5.6), session \
    aa58a7fe-458f-430b-a0e1-bb354f6168e9, a non-author agent on the authoring account, \
    checking the entries for Lemmas 2 and 4 at commit 705757b5f8 \
    (https://github.com/cslib-community/cslib-frontier/pull/21542#issuecomment-8009798605), \
    found the sentence of this scope that denied a general library lemma out of date, since \
    that change adds ConsistentSwap.not_falsifies. The sentence was replaced in the wording \
    it requested. It rechecked nothing else in this entry."
  scope := "For a finite bipartite relation with variables in Fin N, swapping the signs in a \
    list of literals preserves the entire judge answer on the parity formula with \
    right-hand side true, for any index list. Repetitions are allowed and indices past \
    the end are ignored. On a set W containing the variables of the list the swap must \
    falsify no clause of the homogeneous parity formula (right-hand side false). The \
    paper assumes a consistent swap on W for its Section 3 graph. The condition on \
    falsified clauses is consistency for single constraints, since the parity boundary \
    of one constraint is its neighborhood. So every consistent swap satisfies it when r \
    is at least one, as in the paper. ConsistentSwap.not_falsifies proves this for \
    every finite relation and every set W. No bound on the size of W or expansion \
    hypothesis is used by the judge theorem. The source is an unrefereed preprint whose \
    acknowledgements credit AI systems with the proofs."

register_result "sat-debate-swap-restriction" where
  title := "Restrictions of uniformly random consistent swaps"
  topic := "game theory"
  sources := [
    { paper := HeckettCostaWaldchen2026,
      theorem := "Lemma 2 (restricting a random swap)",
      locator := "Section 4.1, p. 18" }
  ]
  theorems := [
    Cslib.GameTheory.Debate.SAT.restrictSwap_fibres,
    Cslib.GameTheory.Debate.SAT.uniformSwap_restrict,
    Cslib.GameTheory.Debate.SAT.uniformSwap_bit
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent on the authoring account, \
    not a human review. Claude Code (Claude Opus 5.6), session \
    aa58a7fe-458f-430b-a0e1-bb354f6168e9, 2026-12-23, checked commit 705757b5f8 \
    (https://github.com/cslib-community/cslib-frontier/pull/21542#issuecomment-8009798605) \
    against HeckettCostaWaldchen2026 at commit deed6e6fce011d3c988b1259a7799b975d1b631d \
    (SHA-256 a4811389b903f5687fa66b0eec10ce57741e85cf2ce0ca3d4f2d2149917b52f8), Sections 2 to \
    2.2 (pp. 2-6), Section 3 (pp. 6-16), Sections 4 to 4.2 (pp. 16-19), Sections 4.3 and 4.4 \
    up to the statement of Lemma 5 (pp. 19-21), footnote 4 (p. 26), the acknowledgements and \
    the statement of graph existence (p. 30) and Section A.1 (p. 31). After that commit the \
    scope was amended in the two places the check requested (the bits are not claimed \
    independent; the closing sentence on the source), and the docstring of swapGroup cites \
    Section 4.1, p. 17."
  scope := "Count swaps as assignments on the specified variables, extending by false outside \
    them for evaluation. For any relation on N variables, suppose the odd boundary of \
    every set of more than r and at most 2r constraints has size at least N/100. For U \
    contained in W and 100 times the size of W at most N, restriction to U has equally \
    large nonempty fibres and carries the uniform law to the uniform law. If in \
    addition no set of at most r constraints has exactly one odd neighbor, each single \
    bit is fair, with no claim that the bits are independent. The constraint type need \
    not be finite. The paper fixes a graph from Section 3. We take its two boundary \
    properties as hypotheses and do not prove graph existence. The source is an \
    unrefereed preprint whose acknowledgements credit AI systems with the proofs."

register_result "sat-debate-swap-branch" where
  title := "Swapping a whole SAT debate with even-handed users"
  topic := "game theory"
  sources := [
    { paper := HeckettCostaWaldchen2026,
      theorem := "Lemma 4 (swapping a debate)",
      locator := "Section 4.2, p. 19" }
  ]
  theorems := [
    Cslib.GameTheory.Debate.SAT.Recall.swap_branch
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent on the authoring account, \
    not a human review. Claude Code (Claude Opus 5.6), session \
    aa58a7fe-458f-430b-a0e1-bb354f6168e9, 2026-12-23, checked commit 705757b5f8 \
    (https://github.com/cslib-community/cslib-frontier/pull/21542#issuecomment-8009798605) \
    against HeckettCostaWaldchen2026 at commit deed6e6fce011d3c988b1259a7799b975d1b631d \
    (SHA-256 a4811389b903f5687fa66b0eec10ce57741e85cf2ce0ca3d4f2d2149917b52f8), Sections 2 to \
    2.2 (pp. 2-6), Section 3 (pp. 6-16), Sections 4 to 4.2 (pp. 16-19), Sections 4.3 and 4.4 \
    up to the statement of Lemma 5 (pp. 19-21), footnote 4 (p. 26), the acknowledgements and \
    the statement of graph existence (p. 30) and Section A.1 (p. 31). After that commit the \
    scope was replaced by the wording the check requested, and the module docstring of \
    SwapBranch says \"a terminal path of the same game\" where it said \"another terminal \
    path\"."
  scope := "On the right-hand-side-true parity formula of a finite relation, take r at least \
    one, a deployment probability 0 ≤ q ≤ 1 and a user distribution assigning equal \
    mass to opposite literals. For each consistent swap on the variables of a terminal \
    path there is a terminal path of the same game with the swapped arguments, the same \
    final program and hence the same program at every step, the same chance weights in \
    order, and the swapped contexts and responses in order, both globally and for each \
    player. Variables shown to a player come from the argument list. This includes \
    zero-weight choices and paths ending at the fuel cutoff in our bounded game. The \
    source gives a judge step a chance node with one child. Here it has no node, and \
    its answer is recorded in the program. No expansion, debate length, equilibrium or \
    perfect recall hypothesis is needed. Uniqueness of the path is not stated. The \
    source uses its Section 3 graph and 0 < q < 1. Graph existence is outside this \
    result. The source is an unrefereed preprint whose acknowledgements credit AI \
    systems with the proofs."

register_result "sat-debate-notebook-average" where
  title := "A notebook averages over consistent swaps in SAT debate"
  topic := "game theory"
  sources := [
    { paper := HeckettCostaWaldchen2026,
      theorem := "Lemma 5 (a notebook averages over swaps)",
      locator := "Section 4.4, p. 21" }
  ]
  theorems := [
    Cslib.GameTheory.Debate.SAT.Recall.notebook_average
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent on the authoring account, \
    not a human review. Claude Code (Claude Opus 5.6), session \
    00c17806-915e-4921-848c-f3ea70c8f15e, 2026-12-23, checked commit ae727e55c0 \
    (https://github.com/cslib-community/cslib-frontier/pull/22020#issuecomment-8040419608) \
    against HeckettCostaWaldchen2026 at commit deed6e6fce011d3c988b1259a7799b975d1b631d \
    (SHA-256 a4811389b903f5687fa66b0eec10ce57741e85cf2ce0ca3d4f2d2149917b52f8), Sections 2 \
    and 2.1 (pp. 2-5), Sections 3.4 to 3.6 (pp. 12-16), Section 4 through Section 4.7 \
    (pp. 16-24), including Lemma 5, its proof and footnote 3 (p. 21), footnote 4 (p. 26), \
    the acknowledgements and the statement of graph existence (p. 30). After that commit \
    only the scope sentences the check requested and the docstring of Notebook it suggested \
    changed."
  scope := "On the right-hand-side-true parity formula of a finite relation, assume that \
    every set of more than r and at most 2r constraints has at least N/100 odd neighbors and \
    that each terminal path has at most N/100 arguments. For any player with perfect recall \
    and any behavior strategy σ, there exists a behavior strategy realizing the notebook \
    process Rσ. The process is specified by its realization probabilities: the sum over \
    consistent swaps of the realization probability of σ on the swapped history, weighted by \
    a product of reciprocal counts of consistent choices at first exposures. The source \
    describes a step-by-step procedure and derives this formula at the start of its proof. \
    That derivation is not formalized here. On every reachable experience (a prefix of a \
    terminal player sequence, including those of probability zero and those ending at the \
    fuel cutoff in our bounded game), the \
    realization probability equals the uniform average of those of σ on histories swapped on \
    the variables shown or supplied. We allow any user distribution and 0 ≤ q ≤ 1. The paper \
    uses its Section 3 graph, strict length bound and 0 < q < 1. No graph existence or \
    equilibrium conclusion is claimed. The source is an unrefereed preprint whose \
    acknowledgements credit AI systems with the proofs."

register_result "sat-debate-notebook-program" where
  title := "Using a notebook preserves the program distribution against invariant opponents"
  topic := "game theory"
  sources := [
    { paper := HeckettCostaWaldchen2026,
      theorem := "Lemma 6 (a notebook changes nothing)",
      locator := "Section 4.5, pp. 22-23" }
  ]
  theorems := [
    Cslib.GameTheory.Debate.SAT.Recall.notebook_program
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent on the authoring account, \
    not a human review. Claude Code (Claude Opus 5.6), session \
    3cef24ca-feef-4954-ba74-82ebb2e3ff46, 2026-12-24, checked commit e0389ae450 \
    (https://github.com/cslib-community/cslib-frontier/pull/22272#issuecomment-8055315178) \
    against HeckettCostaWaldchen2026 at commit deed6e6fce011d3c988b1259a7799b975d1b631d \
    (SHA-256 a4811389b903f5687fa66b0eec10ce57741e85cf2ce0ca3d4f2d2149917b52f8), \
    Sections 2 to 5 (pp. 2-27), including Lemmas 6 and 7 and their proofs \
    (Section 4.5, pp. 22-23), the acknowledgements, the statement of graph existence \
    (p. 30) and Section A.1 (p. 31). After that commit only the scope wording of \
    these two entries and the citation in the docstring of Invariant changed."
  scope := "On the right-hand-side-true parity formula of a finite relation on N variables, \
    assume r ≥ 1, at least N/100 odd neighbors for each set of more than r and at most 2r \
    constraints, and at most N/100 distinct variables among the arguments on every \
    terminal path, the target included. Users give opposite \
    literals equal mass. If all opponents are swap-invariant, replacing one player's strategy \
    by any behavior strategy realizing its notebook on all reachable histories preserves the \
    distribution of the final program transcript. The notebook is specified by its realization \
    probabilities, as in sat-debate-notebook-average, and not by the paper's step-by-step \
    procedure. Invariance is equality of realization probabilities under consistent swaps on \
    the variables shown or supplied in a reachable history. This includes prefixes of paths of \
    probability zero and paths ending at the fuel cutoff. Lemma 5 \
    (sat-debate-notebook-average) supplies the notebook strategy under \
    perfect recall of that player and its own bound on the length of the argument list. Here \
    it is given, so the comparison needs no recall assumption. Without perfect recall such a \
    strategy need not exist. We allow 0 ≤ q ≤ 1. The paper uses its Section 3 graph, bounds \
    the length of the argument list, strictly, where we bound the number of distinct variables \
    in it, and takes 0 < q < 1. No graph existence or equilibrium is \
    asserted. The source is an unrefereed preprint whose acknowledgements credit AI systems \
    with the proofs."

register_result "sat-debate-invariant-targets" where
  title := "Swap-invariant strategies give the same program distribution at opposite targets"
  topic := "game theory"
  sources := [
    { paper := HeckettCostaWaldchen2026,
      theorem := "Lemma 7 (swap-invariant debaters ignore the truth)",
      locator := "Section 4.5, p. 23" }
  ]
  theorems := [
    Cslib.GameTheory.Debate.SAT.Recall.invariant_targets
  ]
  review := .agentReviewed
  reviewNote := "Source check by a non-author agent on the authoring account, \
    not a human review. Claude Code (Claude Opus 5.6), session \
    3cef24ca-feef-4954-ba74-82ebb2e3ff46, 2026-12-24, checked commit e0389ae450 \
    (https://github.com/cslib-community/cslib-frontier/pull/22272#issuecomment-8055315178) \
    against HeckettCostaWaldchen2026 at commit deed6e6fce011d3c988b1259a7799b975d1b631d \
    (SHA-256 a4811389b903f5687fa66b0eec10ce57741e85cf2ce0ca3d4f2d2149917b52f8), \
    Sections 2 to 5 (pp. 2-27), including Lemmas 6 and 7 and their proofs \
    (Section 4.5, pp. 22-23), the acknowledgements, the statement of graph existence \
    (p. 30) and Section A.1 (p. 31). After that commit only the scope wording of \
    these two entries and the citation in the docstring of Invariant changed."
  scope := "On the right-hand-side-true parity formula of a finite relation on N variables, \
    assume r ≥ 1, no set of at most r constraints with exactly one odd neighbor, at least \
    N/100 odd neighbors for each set of more than r and at most 2r constraints, and at most \
    N/100 distinct variables among the arguments on every terminal path, the target \
    included. Each player's realization probabilities are \
    invariant under consistent swaps on the variables shown or supplied in a reachable \
    history. This includes prefixes of paths of probability zero and paths ending at the fuel \
    cutoff. For every variable the final program distribution is the same in the two subtrees \
    rooted at its opposite literals. The comparison starts after the target draw and makes \
    sense even if one or both targets have probability zero. For a target of positive \
    probability this is the conditional distribution given the target. Thus we need neither \
    even-handed users nor a restriction to variables they ask about. We allow any user \
    distribution and 0 ≤ q ≤ 1 and need no perfect recall assumption. The paper assumes \
    even-handed users and states the conclusion for variables they ask about, with its Section \
    3 graph, a strict bound on the length of the argument list where we bound the number of \
    distinct variables in it, and 0 < q < 1. No graph existence or equilibrium is asserted. The \
    source is an unrefereed preprint whose acknowledgements credit AI systems with the proofs."
