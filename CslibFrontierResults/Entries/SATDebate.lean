/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.GameTheory.Debate.SAT.CrossExamination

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
    Std.Sat.Literal.negate). Those changes, the docstrings and this entry were checked against the \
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
