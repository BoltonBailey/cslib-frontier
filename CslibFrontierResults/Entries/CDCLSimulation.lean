/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Logics.Propositional.Resolution.CDCLSimulation

/-! # CDCL with restarts polynomially simulates resolution -/

register_result "cdcl-simulates-resolution" where
  title := "CDCL with restarts polynomially simulates resolution (Pipatsrisawat–Darwiche)"
  topic := "proof complexity"
  sources := [
    { paper := PipatsrisawatDarwiche2011, theorem := "Theorem 1, Corollary 1",
      locator := "§5, p. 16 of the authors' preprint dated September 26, 2010" },
    { paper := BeameKautzSabharwal2004, theorem := "Lemma 3", locator := "§5, p. 336" }
  ]
  theorems := [Cslib.Algorithms.Lean.CDCL.relatesWithinSteps_fail_of_refutableInSize]
  corollaries := [Cslib.Algorithms.Lean.CDCL.refutableInSize_of_relatesInSteps,
    Cslib.Algorithms.Lean.CDCL.relatesWithinSteps_fail_firstUIP,
    Cslib.Algorithms.Lean.CDCL.isAnalysisScheme_firstUIP,
    Cslib.Algorithms.Lean.CDCL.reflTransGen_eagerStep_fail_iff]
  scope := "CDCL is a transition system on trails and clause lists: unit propagation only while \
    no clause is false, decisions and restarts only when also no unit propagation applies, and \
    no forgetting. Conflicts above level zero trigger learning and backjumping to the \
    assertion level. A conflict at level zero ends the run in failure. If a formula with n \
    variables has a resolution refutation with s lines then, for every learning scheme \
    allowing an asserting clause (any consequence of the database that is false with exactly \
    one literal at the newest level) at every conflict above level zero, some run reaches fail \
    within 4 n² (n + 1) (n + 2) s + 2 n + 3 steps. First-UIP is such a scheme. Conversely, if \
    the scheme learns only clauses obtained from a false clause by resolving with reasons, a \
    k-step run to fail gives a refutation with at most |φ| + n k lines. The proof chooses \
    decisions, restarts and the order of unit propagations. The bounds count steps and proof \
    lines. Clauses may repeat literals. The theorem gives no bound on their total length. The \
    Lean proofs omit the polynomial-time construction of the branching sequence \
    (Pipatsrisawat–Darwiche, Theorem 2) and Cook–Reckhow p-simulation with encodings. \
    Matching Algorithm 1 of Pipatsrisawat–Darwiche (preprint, pp. 6–7, lines 4–14), Lean \
    requires 1-consistency before a restart: for example, on an empty trail with unit clauses \
    x and ¬x (or after backjumping with pending propagation), Lean forbids a \
    restart while unit propagation detects the conflict in Algorithm 1. For the forward \
    simulation, the database only needs to entail each learned clause."
  review := .agentReviewed
  reviewNote := "The non-author review reviewer-jetski-a29a-12834-r1 (an automated agent, not a \
    person) read the authors' preprint of Pipatsrisawat–Darwiche dated September 26, 2010 and \
    Lemma 3 of Beame–Kautz–Sabharwal, and compared them with the statements at a08970b5c2: \
    https://github.com/cslib-community/cslib-frontier/pull/12834#issuecomment-7533430405. The \
    published pagination of Pipatsrisawat–Darwiche was not checked. The authoring session read \
    Lemma 3 but could not open the preprint."
