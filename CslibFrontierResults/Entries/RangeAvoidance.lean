/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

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
    TFSigma2P implements Definition 1 (short-solution existence within p(|enc a|) and a \
    fixed-width universal polynomial-time verifier over strings of length p(|enc a|), without \
    imposing an extra global length bound on all accepted witnesses); RangeAvoidanceInstance \
    implements Definition 3's input domain as the validity subtype of RangeAvoidanceData \
    enforcing only inputLen < outputLen and exact Circuit.ofCode well-formedness for De Morgan \
    circuits with unary width fields and explicit enc_structure code encoding (encRangeAvoidance); \
    RangeAvoidance_iff_toCircuit verifies that every admitted instance evaluates strictly as its \
    decoded De Morgan circuit with no silent padding; isTotalSearch_RangeAvoidance establishes \
    totality by dual weak pigeonhole counting (2^n < 2^m); and RangeAvoidance_mem_TFSigma2P \
    proves Observation 1 (Empty ∈ TFΣ₂^P) with a verifier ruling out every input of the circuit's \
    declared input width by reading the prefix of the padded universal word of polynomial length, \
    using no randomness or extra premises. APEPP is defined by polynomial-time search reduction \
    to RangeAvoidance; the uniform stretching-family compilation bridge with exact widths and \
    explicit polynomial size bounds lives in RangeAvoidance.Uniform, and Korten Section 3.1's \
    Hard Truth Table reduction lives in RangeAvoidance.HardTruthTable."
