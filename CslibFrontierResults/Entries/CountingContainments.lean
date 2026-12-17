/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.BPP.Oracle
import CslibFrontier.Computability.Complexity.Classes.BPPpath.ApproximateCounting
import CslibFrontier.Computability.Complexity.Classes.BQP.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.PostBQP
import CslibFrontier.Computability.Complexity.Classes.QMA.Counting
import CslibFrontier.Computability.Complexity.RealAlgebraic.ETRCounting
import CslibFrontier.Computability.Complexity.RealAlgebraic.SharedCircuitCounting
import CslibFrontier.Computability.Complexity.RealAlgebraic.TwoBlockCounting

/-!
# Counting characterizations and containments for encoded decision languages
-/

register_result "qma-subset-a0pp" where
  title := "QMA is contained in A₀PP"
  topic := "quantum complexity"
  sources := [
    { paper := Vyalyi2003, theorem := "Theorem 1",
      locator := "ECCC TR03-021, Definition 3 and the trace argument, pp. 5–7" }
  ]
  theorems := [Cslib.Complexity.QMA_subset_A0PP]
  scope := "For every input encoding, a polynomial-time length-uniform real-gate verifier with \
    a pure quantum witness, completeness at least 2/3 and soundness at most 1/3 yields a GapP \
    function with a signed binary FP threshold. The source uses strict error inequalities."

register_result "a0pp-subset-pp" where
  title := "A₀PP is contained in PP"
  topic := "counting complexity"
  sources := [
    { paper := Vyalyi2003, theorem := "Observation following Definition 2",
      locator := "ECCC TR03-021, p. 3" }
  ]
  theorems := [Cslib.Complexity.A0PP_subset_PP]
  scope := "The GapP value exceeds the polynomial-time threshold on members and lies in \
    [0, T(x)/2) on nonmembers. Subtracting the threshold gives the sign test for PP."

register_result "nqp-eq-coceqp" where
  title := "NQP equals coC₌P"
  topic := "quantum complexity"
  sources := [
    { paper := FennerGreenHomerPruim1999, theorem := "Theorem 1.1",
      locator := "arXiv:quant-ph/9812056v1, p. 2, with Theorem 3.2 and §4 on amplitudes" }
  ]
  theorems := [Cslib.Complexity.NQP_eq_coCeqP]
  scope := "For every input encoding, the positive-acceptance languages of polynomial-time \
    uniform Hadamard, NOT, CNOT and Toffoli circuits are precisely the nonzero sets of GapP \
    functions. The paper states the theorem for quantum Turing machines."

register_result "postbqp-eq-pp" where
  title := "PostBQP equals PP"
  topic := "quantum complexity"
  sources := [
    { paper := Aaronson2005Postselection, theorem := "Theorem 4",
      locator := "arXiv:quant-ph/0412187v1, Definition 1 and Proposition 2" }
  ]
  theorems := [Cslib.Complexity.PostBQP_eq_PP]
  scope := "For every input encoding, polynomial-time uniform elementary quantum circuits \
    postselect on a positive-probability output bit. Conditional acceptance on the other bit \
    is at least 2/3 for members and at most 1/3 for nonmembers. PP uses strict majority."

register_result "bpppath-subset-bpp-with-sat-oracle" where
  title := "BPPpath is contained in bounded-error polynomial time with a SAT oracle"
  topic := "randomized complexity"
  sources := [
    { paper := HanHemaspaandraThierauf1997, theorem := "Theorem 3.11(2)",
      locator := "September 1995 revision, approximate-counting argument before Definition 3.8" }
  ]
  theorems := [
    Cslib.Complexity.BPPpath_subset_BPPWithOracle_SAT,
    Cslib.Complexity.BPPpath_subset_BPOp_PWithOracle_SAT
  ]
  corollaries := [
    Cslib.Complexity.BPOp_PWithOracle,
    Cslib.Complexity.mem_BPPpath_of_machine
  ]
  scope := "The verifier-count model uses two #P counts with positive sum, with accepting \
    fraction at least 3/4 on members and at most 1/4 on nonmembers. Independent Stockmeyer \
    estimates yield a bounded-error decision procedure in BP·P^{SAT}, bridged via \
    BPOp_PWithOracle to the canonical oracle class BPPWithOracle (encCNF '' SAT) enc for \
    every input encoding enc. In the forward direction, mem_BPPpath_of_machine embeds any \
    fixed finite-control variable-path-length MultiTapeCTM with a 3/4 halting-branch gap \
    into BPPpath (and hence into BPPWithOracle (encCNF '' SAT) enc); the converse \
    equivalence with variable-path-length machines is not formalized here."

register_result "etr-and-exists-real-in-counting-level-26" where
  title := "ETR and ∃ℝ are contained in C₂₆P"
  topic := "counting complexity"
  sources := [
    { paper := OpenAI2026CountingHierarchy, theorem := "Theorem A.1",
      locator := "October 4, 2026 revision, p. 30" }
  ]
  theorems := [
    Cslib.Complexity.etr_mem_CountingLevel,
    Cslib.Complexity.existsReal_subset_CountingLevel
  ]
  scope := "The preprint uses an arithmetic-circuit encoding. The Lean result uses flat \
    constructor words for integer terms and Boolean formulas, rejecting malformed bit words. \
    The class result applies to languages polynomial-time many-one reducible to this encoded \
    ETR language under any supplied input encoding."

register_result "exists-forall-real-in-counting-level-60" where
  title := "Encoded existential–universal real truth and ∃∀ℝ are contained in C₆₀P"
  topic := "counting complexity"
  sources := [
    { paper := LeanCannyRealCounting2026,
      theorem := "ExistsForall.mem_CountingLevel and ExistsForall.realClass_subset_CountingLevel",
      locator := "ExistsForallUpperBound.lean, lines 77–95" }
  ]
  theorems := [
    Cslib.Complexity.existsForallTheory_mem_CountingLevel,
    Cslib.Complexity.existsForallReal_subset_CountingLevel
  ]
  scope := "The native sentence word pairs a unary existential-block length with a flat \
    Boolean matrix of integer polynomial comparisons. Malformed frames and matrix words are \
    rejected. The class bound applies under any supplied input encoding via polynomial-time \
    many-one reduction to this language. The explicit level 60 is from the pinned Lean source."

register_result "shared-real-circuit-counting-bounds" where
  title := "Counting bounds for polynomial-time generated shared real circuits"
  topic := "counting complexity"
  sources := [
    { paper := LeanCannyRealCounting2026,
      theorem := "RealCircuit.generated_feasibility_mem_CountingLevel and \
        RealCircuit.generated_mem_CountingLevel",
      locator := "RealCircuit.lean, lines 149–171 and 201–217" }
  ]
  theorems := [
    Cslib.Complexity.RealAlgebraic.realCircuitFeasibility_mem_CountingLevel,
    Cslib.Complexity.RealAlgebraic.realCircuitTwoBlock_mem_CountingLevel
  ]
  scope := "Feasibility is in C₂₆P and two-block truth is in C₆₀P for typed arithmetic program \
    families with polynomial-time writers for the exact gate-equation list and Boolean matrix. \
    The two-block transfer also takes a polynomial-time writer for the unary existential-block \
    length. The native guard conjoins one equation per gate, and gate values join the universal \
    block in the two-block case."
