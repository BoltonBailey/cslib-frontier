/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.RangeAvoidance

/-!
# Collected results: Range Avoidance (`Empty`) in `TFΣ₂^P`
-/

register_result "korten-range-avoidance-tfsigma2p" where
  title := "Range Avoidance (Empty) is a total search problem in TFΣ₂^P"
  topic := "complexity classes"
  sources := [
    { paper := Korten2021,
      theorem := "Section 2, Definition 1 (TFΣ₂^P), Definition 3 (Empty), and Observation 1 \
        (Empty ∈ TFΣ₂^P)",
      locator := "FOCS 2021, pp. 433–444; arXiv:2106.00875v3, Section 2, printed pp. 7–8 \
        (https://arxiv.org/pdf/2106.00875v3#page=7)" }
  ]
  theorems := [
    Cslib.Complexity.RangeAvoidance_mem_TFSigma2P,
    Cslib.Complexity.isTotalSearch_RangeAvoidance,
    Cslib.Complexity.RangeAvoidance_iff_toCircuit
  ]
  scope := "Direct formalization of Korten (arXiv:2106.00875v3, Section 2, printed pp. 7–8): \
    TFSigma2P is defined as total, polynomially balanced (PolyBalanced) search relations whose \
    graph lies in coNP (consistent with FNP/TFNP, with TFNP ⊆ TFSigma2P and quantifier-free \
    collapse back to TFNP when the graph lies in P), equivalently characterized (mem_TFSigma2P, \
    mem_TFSigma2P_iff_exists_bounded) by Korten's Definition 1 single-polynomial form requiring \
    every accepted witness to satisfy w.length ≤ p(|enc a|) alongside a fixed-width universal \
    polynomial-time verifier over strings of length p(|enc a|); RangeAvoidanceInstance implements \
    Definition 3's input domain as the validity subtype of RangeAvoidanceData enforcing \
    inputLen < outputLen and exact Circuit.ofCode well-formedness over cslib's De Morgan basis \
    with Boolean constants (Boolean.signature: false, true, ¬, ∧, ∨) with unary width fields and \
    explicit enc_structure code encoding (encRangeAvoidance), whose validity predicate is proved \
    decidable in P (RangeAvoidanceData.setOf_isValid_mem_P); RangeAvoidance_iff_toCircuit \
    verifies that every admitted instance evaluates strictly as its decoded Boolean.signature \
    circuit with no silent padding; isTotalSearch_RangeAvoidance establishes totality by dual weak \
    pigeonhole counting (2^n < 2^m); and RangeAvoidance_mem_TFSigma2P proves Observation 1 \
    (Empty ∈ TFΣ₂^P) with a verifier ruling out every input of the circuit's declared input width \
    by reading the prefix of the padded universal word of polynomial length, using no randomness \
    or extra premises. APEPP is defined as the TFSigma2P search problems polynomial-time \
    search-reducible to RangeAvoidance (Section 2, printed p. 8); the uniform stretching-family \
    compilation bridge with exact widths and explicit polynomial size bounds lives in \
    RangeAvoidance.Uniform, and Korten Section 3.1's Hard Truth Table reduction lives \
    in RangeAvoidance.HardTruthTable."
