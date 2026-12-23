/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.AdviceSeparation
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.MarkedVerifier

/-!
# Collected results: unitary-oracle quantum advice and proof separations (`AaronsonKuperberg2007`)
-/

register_result "aaronson-kuperberg-query-advice-tradeoff" where
  title := "Aaronson–Kuperberg: unitary-oracle query–witness tradeoff for marked-state \
    verification (two classical registers)"
  topic := "quantum complexity"
  sources := [
    { paper := AaronsonKuperberg2007,
      theorem := "Section 3 Theorem 3.3 (query–witness tradeoff for classical witnesses; here \
        split into a-bit and m-bit registers evaluated identically on both oracles)",
      locator := "Theory of Computing 3(7), 2007 (DOI 10.4086/toc.2007.v003a007), §3 printed \
        pp. 135–136 (PDF pp. 7–8)" }
  ]
  theorems := [
    Cslib.Quantum.aaronson_kuperberg_query_advice_tradeoff
  ]
  review := .recorded
  scope := "Quantitative query–witness tradeoff in the unitary-oracle quantum circuit model \
    (for any well-formed UnitaryOracleCircuit): for any T-query circuit receiving an a-bit string \
    s and an m-bit string y, if for every f : (Fin n → Bool) → Bool some pair (s, y) evaluated \
    identically against both R_{ψ_f} and V (V n = 1) achieves gap ≥ ε > 0, then \
    ε² 2^n ≤ 32 T² (a + m + 1) (aaronson_kuperberg_query_advice_tradeoff). Because the same \
    (s, y) is evaluated against both R_{ψ_f} and V, s may depend on f but not on the choice \
    between V and R_{ψ_f}, so (s, y) is mathematically equivalent to an (a + m)-bit untrusted \
    classical witness (unlike oracle-dependent advice in BQPWithUnitaryOraclePoly / \
    QCMAWithUnitaryOraclePoly). Strengthens the worst-case bound over all unit states to the \
    finite family of Boolean phase states (not an average-case Haar-random bound), with explicit \
    constant 32."

register_result "aaronson-kuperberg-marked-state-qma-upper-bound" where
  title := "Aaronson–Kuperberg: 1-query exact QMA^U upper bound for the unary marked-state \
    language"
  topic := "quantum complexity"
  sources := [
    { paper := AaronsonKuperberg2007,
      theorem := "Section 3 Proof of Theorem 1.1 (1-query QMA^U marked-state upper bound)",
      locator := "Theory of Computing 3(7), 2007 (DOI 10.4086/toc.2007.v003a007), §3 printed \
        pp. 136–137 (PDF pp. 8–9)" }
  ]
  theorems := [
    Cslib.Quantum.markedStateVerifier_queryCount,
    Cslib.Quantum.markedStateVerifier_acceptProb_yes,
    Cslib.Quantum.markedStateVerifier_acceptProb_no_of_one,
    Cslib.Quantum.markedStateVerifier_acceptProb_no_of_not_mem,
    Cslib.Complexity.unitaryMarkedLanguage_mem_QMAWithUnitaryOracle
  ]
  review := .recorded
  scope := "Polynomial-time uniform unitary-oracle QMA^U verifier markedStateVerifier for the \
    unary marked-state language unitaryMarkedLanguage U = {1^n | n ≥ 1 ∧ U n ≠ 1} relative to \
    any reflection oracle U (IsReflectionOracle U): makes 0 oracle queries at input length ℓ = 0 \
    and 1 forward controlled-U_ℓ query for ℓ ≥ 1 (markedStateVerifier_queryCount), achieves exact \
    completeness 1 on 1^n when U n = reflectGate ψ hψ (markedStateVerifier_acceptProb_yes), \
    achieves exact soundness 0 for every witness when U x.length = 1 \
    (markedStateVerifier_acceptProb_no_of_one) or x ∉ unitaryMarkedLanguage U \
    (markedStateVerifier_acceptProb_no_of_not_mem), and places unitaryMarkedLanguage U in \
    QMAWithUnitaryOracle U encBits (unitaryMarkedLanguage_mem_QMAWithUnitaryOracle)."

register_result "aaronson-kuperberg-unitary-oracle-advice-and-proof-separation" where
  title := "Aaronson–Kuperberg: simultaneous unitary-oracle separations BQP^U/qpoly ⊄ \
    QCMA^U/poly, BQP^U/poly ⊂ BQP^U/qpoly, and QCMA^U ⊂ QMA^U"
  topic := "quantum complexity"
  sources := [
    { paper := AaronsonKuperberg2007,
      theorem := "Theorem 1.1 (QMA^U ≠ QCMA^U) and Section 3 Theorem 3.4 \
        (BQP^U/qpoly ≠ BQP^U/poly via block-reflection oracle)",
      locator := "Theory of Computing 3(7), 2007 (DOI 10.4086/toc.2007.v003a007), §1.1 printed \
        p. 130 (PDF p. 2) and §3 printed pp. 136–137 (PDF pp. 8–9)" }
  ]
  theorems := [
    Cslib.Complexity.exists_blockReflectionOracle_advice_and_proof_separation,
    Cslib.Complexity.exists_BQPWithUnitaryOraclePoly_ssubset_QPoly,
    Cslib.Complexity.exists_simultaneous_advice_and_proof_separations
  ]
  corollaries := [
    Cslib.Complexity.unitaryBlockMarkedLanguage_mem_BQPWithUnitaryOracleQPoly,
    Cslib.Complexity.unitaryBlockMarkedLanguage_mem_QMAWithUnitaryOracle
  ]
  review := .agentReviewed
  reviewNote := "Independent non-author audit by reviewer-t1-1c-shard6 on 2026-12-11. Checked \
    opened definitions (IsBlockReflectionOracle, unitaryBlockMarkedLanguage, \
    BQPWithUnitaryOraclePoly/QPoly, QCMAWithUnitaryOracle/Poly, QMAWithUnitaryOracle), all 3 \
    primary theorems, and both corollaries in Oracle/QMA/AdviceSeparation.lean against \
    open-access Theory of Computing 3(7) PDF \
    (https://theoryofcomputing.org/articles/v003a007/v003a007.pdf, SHA-256 d6ef3ed500f19998, \
    pp. 130 & 136–137); agent review is not human review."
  scope := "Unconditional on bit strings (encBits) relative to a unitary oracle U. Constructs \
    a single block-diagonal reflection unitary oracle (IsBlockReflectionOracle U) whose \
    associated language unitaryBlockMarkedLanguage U lies in both BQP^U/qpoly and QMA^U but \
    outside QCMA^U/poly, simultaneously yielding BQP^U/qpoly ⊄ QCMA^U/poly, \
    BQP^U/poly ⊂ BQP^U/qpoly, and QCMA^U ⊂ QMA^U. Uses unitary (quantum) oracles rather than \
    classical oracles."
