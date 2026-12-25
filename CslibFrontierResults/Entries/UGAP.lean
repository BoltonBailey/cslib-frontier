/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Problems.UGAP

/-!
# Collected results: edge-list undirected connectivity (`UGAP`) in logarithmic space
-/

open Cslib.Complexity in
register_result "reingold-ugap-logspace" where
  title := "Edge-list undirected connectivity (UGAP) is in L and SL-complete"
  topic := "space complexity"
  sources := [
    { paper := Reingold2008,
      theorem := "Theorem 4.1",
      locator := "§4, author's May 2008 manuscript, pp. 12–13" },
    { paper := LewisPapadimitriou1982,
      theorem := "Theorem 6",
      locator := "§5, pp. 177–178" }
  ]
  theorems := [
    UGAP_mem_L,
    UGAP_logSpaceComplete_SL
  ]
  corollaries := [
    UGAP_logSpaceReducible_USTCON,
    USTCON_logSpaceReducible_UGAP,
    UGAP_logSpaceHard_SL,
    mem_SL_iff_UGAP,
    UGAP_logSpaceComplete_L
  ]
  review := .externalAgentReviewed
  reviewNote := "Outside-authoring-fleet 6-point primary-source check (not human review) by \
    codex-ugap-primary-22200 (under edemaine) at commit \
    9113303ec400e4aef81ff2b837e66c1b6bf543a5 on \
    https://github.com/cslib-community/cslib-frontier/pull/22200#issuecomment-8052898607 \
    against Reingold2008 (§4, \
    Theorem 4.1, author's May 2008 manuscript, pp. 12–13) and LewisPapadimitriou1982 (§2, \
    pp. 163–165; §5, Theorem 6, pp. 177–178). Checked UGAP_mem_L, UGAP_logSpaceComplete_SL, \
    UGAPInstance, encUGAP, UGAPInstance.graph, UGAP, USTCON_mem_L, USTCON_logSpaceHard_SL, and \
    L_subset_SL; subsequent revision keeps every statement unchanged while delegating \
    UGAPInstance.graph definitionally through Graph.toSimpleGraph ⟨[], I.edges⟩ and placing the \
    two original native structural reductions (UGAP_logSpaceReducible_USTCON, \
    USTCON_logSpaceReducible_UGAP) in corollaries as requested."
  scope := "Binary edge-list undirected s–t connectivity (UGAPInstance, encUGAP: framed \
    encEdgeList, framed binary s, binary t; UGAPInstance.graph delegates to \
    Graph.toSimpleGraph ⟨[], I.edges⟩ = SimpleGraph.fromRel on Nat, omitting a separate vertex \
    list, taking arbitrary explicit binary terminals (s, t), symmetrizing listed edges, dropping \
    self-loops, and omitting unary vertex-count padding). Headlines: UGAP_mem_L (composing with \
    Reingold2008 Theorem 4.1 via USTCON_mem_L, whose proof takes an adjacency matrix and two \
    specified vertices) and UGAP_logSpaceComplete_SL (composing with L_subset_SL and native \
    MultiTapeSTM SL hardness USTCON_logSpaceHard_SL). Accompanying corollaries include the two \
    original native deterministic structural logspace many-one reductions—\
    UGAP_logSpaceReducible_USTCON via 2*|E|+2 endpoint-occurrence compression \
    (UGAPInstance.toUSTCON, original to this formalization and not supplied by Reingold2008 or \
    LewisPapadimitriou1982) and USTCON_logSpaceReducible_UGAP via upper-triangular binary edge \
    streaming (UGAPInstance.ofUSTCON, independent of Reingold)—alongside UGAP_logSpaceHard_SL, \
    mem_SL_iff_UGAP, and UGAP_logSpaceComplete_L. Relative to Lewis–Papadimitriou (1982, §2 \
    pp. 163–165 and §5 Theorem 6 pp. 177–178), which list vertices then edges with binary labels \
    in 1,…,p and fixed terminals 1 and p over one-sided finitely supported symmetric Turing \
    machines measuring maximum occupied work-tape position, UGAP omits the vertex list with \
    arbitrary binary terminals (s, t), uses deterministic transducers and existential symmetric \
    acceptance, and uses native MultiTapeSTM with bi-infinite work tapes and summed visited \
    work-tape cells."
