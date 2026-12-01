/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.RangeAvoidance.HardTruthTable

/-!
# Collected results: Hard Truth Tables in `APEPP`
-/

register_result "korten-hard-truth-table-apepp" where
  title := "Hard Truth Table reduces in polynomial time to Range Avoidance (APEPP)"
  topic := "complexity classes"
  sources := [
    { paper := Korten2021,
      theorem := "Section 3.1, Definitions 4–5 and Theorem 1 (Hard Truth Table ≤_p Empty)",
      locator := "FOCS 2021, pp. 433–444; arXiv:2106.00875v3, Section 3.1, printed pp. 9–10 \
        (https://arxiv.org/pdf/2106.00875v3#page=9)" }
  ]
  theorems := [
    Cslib.Complexity.HardTruthTableSearch_searchReducible_RangeAvoidance,
    Cslib.Complexity.HardTruthTableSearch_mem_APEPP,
    Cslib.Complexity.HardTruthTableSearch_mem_TFSigma2P,
    Cslib.Complexity.HardTruthTable.not_exists_deMorganCircuit_of_le_real_logb,
    Cslib.Complexity.computedByCircuitOfSize_truthTable_iff
  ]
  scope := "Rounded-cutoff, constant-gate variant of Korten (arXiv:2106.00875v3, Section 3.1, \
    printed pp. 9–10, Definitions 4–5 and Theorem 1) together with an explicit witness \
    implication back to Korten's exact source cutoff and basis: ComputedByCircuitOfSize uses \
    cslib's De Morgan basis with Boolean constants (Boolean.signature) on ⌈log₂ N⌉ inputs via \
    BitString.indexBits and coincides identically with Cslib.MCSP on power-of-2 lengths \
    (computedByCircuitOfSize_truthTable_iff); HardTruthTable uses the rounded-denominator integer \
    threshold hardTruthTableThreshold N = N / (2 * Nat.log 2 N), so every natural gate count \
    s ≤ N / (2 * Real.logb 2 N) satisfies s ≤ hardTruthTableThreshold N for 2 ≤ N (agreeing with \
    the integer cutoff ⌊N / (2 * log₂ N)⌋ at powers of 2 and strictly exceeding it at lengths \
    such as N = 272, where hardTruthTableThreshold 272 = 17 > 16 = ⌊272 / (2 * log₂ 272)⌋). \
    Both differences make the witness requirement at least as strong on 2 ≤ N, and \
    HardTruthTable.not_exists_deMorganCircuit_of_le_real_logb proves that every witness avoids \
    all constant-free {∧, ∨, ¬} circuits (Boolean.DeMorgan.signature) of size at most \
    N / (2 * Real.logb 2 N). HardTruthTableSearch restricts to the admitted \
    sufficiently-large-N domain 256 ≤ N encoded in unary 1^N (encHardTruthTable), matching \
    Section 3 (p. 9) since small lengths such as N = 2 fail totality. Compact fixed-width binary \
    circuit coding (3 + 2 * ⌈log₂ (n + s)⌉ bits per gate plus ⌈log₂ (n + s)⌉ output-wire bits) \
    strictly stretches for every N ≥ 256 and yields an exact witness-preserving polynomial-time \
    search reduction to RangeAvoidance via avoidRel_searchReducible_RangeAvoidance, placing \
    HardTruthTableSearch in both TFSigma2P and APEPP with no randomness or extra premises."
