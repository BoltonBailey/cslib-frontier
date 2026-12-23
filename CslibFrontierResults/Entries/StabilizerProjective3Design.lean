/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Foundations.Quantum.StabilizerProjective3Design

/-!
# Collected results: Qubit stabilizer states form a complex projective 3-design
-/

register_result "qubit-stabilizer-projective-3-design" where
  title := "Kueng–Gross theorem: n-qubit stabilizer states form a complex projective 3-design"
  topic := "quantum information"
  sources := [
    { paper := KuengGross2015,
      theorem := "Corollary 1(2), Theorem 3, and Proposition 2 Eq. (25) (qubit stabilizer states \
        are complex projective 3-designs)",
      locator := "arXiv:1510.02767v1 (SHA-256 c2485a15), §I.B–C Definition 1, Theorem 1, \
        Theorem 2, Corollary 1(2) p. 2, §II.C Theorem 3 pp. 5–6, and §III Proposition 2 Eq. (25) \
        p. 9" }
  ]
  theorems := [
    Cslib.Quantum.stabilizerStates_thirdMoment,
    Cslib.Quantum.stabilizerStates_card,
    Cslib.Quantum.stabilizerProjector_injective,
    Cslib.Quantum.hermPauliOp_mulVec_stabilizerVec
  ]
  corollaries := [
    Cslib.Quantum.pureState_stabilizerVec_injective,
    Cslib.Quantum.stabilizerSubspace_stabilizerVec,
    Cslib.Quantum.stabilizerNullity_stabilizerVec,
    Cslib.Quantum.card_lagrangian_containing,
    Cslib.Quantum.card_lagrangianSubspace
  ]
  review := .recorded
  reviewNote := "Primary source KuengGross2015 arXiv:1510.02767v1 (SHA-256 c2485a15, §I.B–C \
    Definition 1, Theorem 1, Theorem 2, Corollary 1(2) p. 2; §II.C Theorem 3 pp. 5–6; §III \
    Proposition 2 Eq. (25) and Proof of Theorem 2 & Corollary 1 pp. 9–10) inspected for locator \
    recording; awaits independent non-author six-point source check."
  scope := "Proves for every n : ℕ (including the trivial 1-state n = 0 case) that the uniform \
    ensemble over all 2^n ∏_{j=1}^n (2^j + 1) distinct n-qubit stabilizer states \
    (UnitStabilizerLabel n, counted by stabilizerStates_card and shown pairwise distinct up to \
    global phase by stabilizerProjector_injective / pureState_stabilizerVec_injective, with exact \
    Pauli eigen-equations hermPauliOp_mulVec_stabilizerVec and stabilizerSubspace identification) \
    satisfies the exact third-moment symmetric-subspace tensor identity \
    stabilizerStates_thirdMoment and instantiates Projective3Design \
    (stabilizerStatesProjective3Design n). Kueng–Gross (2015) establishes Corollary 1(2) for \
    d = 2 via the Welch bound on the frame potential (Definition 1 Eq. (1), Theorem 1 Eqs. \
    (2)–(3), Theorem 2 Eqs. (4)–(5)), which is equivalent to matching the third tensor moment; \
    prime qudit dimensions d > 2 (non-3-design), non-4-design (Corollary 1(3)–(4)), and the \
    general t-th frame-potential recursion (Theorem 2) are not formalized here."
