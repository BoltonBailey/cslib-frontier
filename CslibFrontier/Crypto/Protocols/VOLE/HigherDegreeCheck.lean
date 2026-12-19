/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck.ACTV1RLC
public import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck.Algebra
public import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck.Check
public import CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck.Grinding

/-!
# Arbitrary-degree QuickSilver VOLE checks and ACT V1 challenge-dependent batching

Umbrella module re-exporting arbitrary-degree (`d ≥ 1`) QuickSilver / VOLE-IT-MAC polynomial
constraint checks, ideal-world full-view simulation via `(d - 1)` VOLE masks, challenge-embedding
and FAEST grinding soundness, and ACT V1 domain-separated random linear combination checks:

* `CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck.Algebra`: homogenized wire evaluation
  (`qsWirePoly`, `qsPolySum`, `qsHomogPoly`, `qsHomogVerifierValue`), telescoping `(d - 1)` VOLE
  masks (`qsMaskCoeff`, `qsMaskValue`), and the `d = 2` multiplication-gate specialization
  (`qsMulGatePoly`).
* `CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck.Check`: the masked degree-`d` QuickSilver
  protocol `qsMaskedCheck`, perfect completeness (`qsMaskedCheck_complete`), exact single-execution
  ideal-world full-view simulation for honest and adaptive receivers
  (`qsMaskedCheckView_eq_simulate`, `qsMaskedCheckReceiverView_eq_simulate`), and unconditional
  unmasked/scalar-power/independent-weight soundness (`toOuterMeasure_qsCheck_le_of_embedding`,
  `toOuterMeasure_qsCheck_le`, `toOuterMeasure_qsHomogScalarBatch_le`,
  `toOuterMeasure_qsHomogLinearBatch_le`, `toOuterMeasure_qsMaskedCheckValue_le`).
* `CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck.Grinding`: `FAEST.Challenge`
  grinding-accepted bijection (`grindingAcceptedEquiv`) and single-shot grinding soundness bounds
  (`toOuterMeasure_qsCheck_grinding_accepted_le`, `toOuterMeasure_qsCheck_grinding_raw_le`).
* `CslibFrontier.Crypto.Protocols.VOLE.HigherDegreeCheck.ACTV1RLC`: ACT V1 trailing-byte domain
  separation (`actRLCDomainByte`, `faestTrailingDomainBytes`, `uniform_split_of_disjoint_range`),
  `foldedConstraint`, and conditional single-shot Round-2+3 ROM QuickSilver steps
  (`toOuterMeasure_actV1_qs_of_zkBinding_le`,
  `toOuterMeasure_actV1_domainSeparated_qs_of_zkBinding_le`, `toOuterMeasure_actV1_foldedQS_le`).

## Source correspondence and gaps

* [YangSarkarWengWang2021] (locator not verified): Sections 3.1, 3.2, 4.2, 5 (Figure 6), and
  Theorem 3 / Appendix C (the Lean results remain finite algebraic and conditional).
* [BaumBMRS2023Eprint], Appendix B.1 (printed p. 46; full version of [BaumBMRS2023]): sketches
  generalization of sVOLE checks to arbitrary degree `d` via `(d - 1)` masks.
* [BaumEtAl2023FAEST], Section 2.3.2: affine masking and scalar-power batched VOLE checks.
* [BaumEtAl2026FAEST], Sections 2.2, 3.3, 5.4, and 5.5 (cf. Lemmas 4.6–4.7 and Lemma 10.40):
  QuickSilver `(d_zk - 1)` telescoping masking, `H_i` domain separation, and `Challenge` grinding
  structure. Concrete FAEST `VOLEHash` / `ZKHash` / BAVC / signature reductions remain tracked in
  #4987.
* [VOLEACT2026], Instantiations / VOLE-ACT-KP800 and Spending (checks V1–V4).
* [VoleMole2026], commit `87af6871f49d29f9613ee893485c50566ca7d620`: segmented Keccak Spend
  parameters, `"rata\x00l0"` RLC, and `H_2^4` (`12`). Full VOLEitH ROM extraction and end-to-end
  ACT protocol security remain tracked in #7068.

## References

* [K. Yang, P. Sarkar, C. Weng, X. Wang, *QuickSilver: Efficient and Affordable Zero-Knowledge
  Proofs for Circuits and Polynomials over Any Field*][YangSarkarWengWang2021] (locator not
  verified)
* [C. Baum et al., *Publicly Verifiable Zero-Knowledge and Post-Quantum Signatures from
  VOLE-in-the-Head* (full version, ePrint 2023/996)][BaumBMRS2023Eprint]
* [C. Baum et al., *FAEST: Algorithm Specifications*, version 1.0][BaumEtAl2023FAEST]
* [C. Baum et al., *FAEST v3: Algorithm Specifications*, version 3.0][BaumEtAl2026FAEST]
* [T. Zhang, C. Patton, S. Schlesinger, *VOLE-ACT*][VOLEACT2026]
* [C. Patton, T. Zhang, *vole-mole* (commit `87af6871f`)][VoleMole2026]
-/
