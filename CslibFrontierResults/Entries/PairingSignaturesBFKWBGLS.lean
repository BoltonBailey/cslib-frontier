/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Computational.LinearHomomorphicSig.Security
import CslibFrontier.Crypto.Computational.VerifiablyEncryptedSig.Security

/-! # Pairing-based signatures: BFKW09 linearly homomorphic and BGLS03 verifiably encrypted -/

register_result "bfkw-ncs1-linear-homomorphic-sig-security" where
  title := "BFKW09 NCS_1 linearly homomorphic signature adaptive ROM unforgeability from co-CDH"
  topic := "cryptography"
  sources := [
    { paper := BonehFreemanKatzWaters2009,
      theorem := "Theorem 6 (NCS_1 adaptive ROM unforgeability from co-CDH)",
      locator := "Authors' full version netcode.pdf (Oct. 21, 2008), §4, p. 11" }
  ]
  theorems := [
    Cslib.Crypto.LinearHomomorphicSig.isPPT_lhsToCoCDHAdversary,
    Cslib.Crypto.LinearHomomorphicSig.succProbability_lhsUnforgeabilityGame_le,
    Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.lhsSecure,
    Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.lhsSecure_of_description
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit eced5af688 by reviewer-t1-1c-wave2a (agent review, \
    not human review) against BonehFreemanKatzWaters2009 authors' full version netcode.pdf \
    (SHA-256 49074d99, Oct. 21, 2008: §3.1 Def. 2 & Lemma 3 p. 7, Def. 4 p. 8, §3.2 Def. 5 \
    pp. 8–9, §4 NCS_1 pp. 9–11, Theorem 6 p. 11, Lemma 7 p. 13; paywalled PKC 2009 LNCS 5443 \
    PDF not inspected) and Lean declarations lhsSecure / isPPT_lhsToCoCDHAdversary."
  scope := "Adaptive ROM unforgeability (LHSSecure, covering Type 1 forgeries on unsigned \
    identifiers and Type 2 forgeries on signed identifiers with w ≠ ∑ j, α j • basis j, \
    including mismatched-tag forgeries) for the word-level BFKW09 NCS_1 scheme over an \
    asymmetric Type-3 DecodablePairingGroupFamily without requiring a G₂ → G₁ isomorphism ϕ, \
    reducing to PrimeOrderGroupFamily.CoCDH (BonehShoup2023 §15.5.1). Proves uniform strict-PPT \
    reduction lhsToCoCDHAdversary (isPPT_lhsToCoCDHAdversary), concrete bound \
    succProbability_lhsUnforgeabilityGame_le with factor-2 co-CDH loss plus \
    (1 + 5 * dataDim n + 2 * Q * (2 + tagDim n) + 4 * tagDim n) / 2^n finite-precision \
    sampling/simulation loss and 2 * Q.choose 2 / 2^idLen n identifier-collision loss, and \
    asymptotic CoCDH.lhsSecure / CoCDH.lhsSecure_of_description for poly-time parameter \
    schedules dataDim, tagDim, idLen with negligible 1 / 2^idLen n and polynomially bounded \
    descriptor encoding lengths. Differs from netcode.pdf Definition 4 / Theorem 6 by fixing \
    dataDim n, tagDim n, idLen n as schedules of n (rather than adversary-chosen N and per-query \
    subspace dimension m), adding the finite-precision 1 / 2^n sampling loss, and incurring a \
    factor-2 co-CDH loss. Standard-model scheme NCS_2 (Theorem 8) and the signature-length lower \
    bound (Theorem 9) are not formalized."

register_result "bgls-verifiably-encrypted-sig-unforgeability" where
  title := "BGLS03 Type-3 verifiably encrypted signature adaptive EUF-CMA unforgeability from \
    co-CDH"
  topic := "cryptography"
  sources := [
    { paper := BonehGentryLynnShacham2003,
      theorem := "Theorem 4.4 (bilinear VES unforgeability from co-GDH signatures)",
      locator := "Authors' full version aggreg.pdf, §4.4, pp. 13–14" }
  ]
  theorems := [
    Cslib.Crypto.VerifiablyEncryptedSig.isOraclePPT_vesToBlsForger,
    Cslib.Crypto.VerifiablyEncryptedSig.succProbability_vesUnforgeGame_le_bls,
    Cslib.Crypto.VerifiablyEncryptedSig.CoCDH.vesUnforgeable
  ]
  review := .agentReviewed
  reviewNote := "Checked 2026-12-11 at commit eced5af688 by reviewer-t1-1c-wave2a (agent review, \
    not human review) against BonehGentryLynnShacham2003 authors' full version aggreg.pdf \
    (SHA-256 64fec888, 22 pp.: §4.1 Def. 4.1 p. 11, §4.4 bilinear VES scheme & Theorem 4.4 \
    pp. 13–14; paywalled EUROCRYPT 2003 LNCS 2656 PDF not inspected) and Lean declarations \
    isOraclePPT_vesToBlsForger, succProbability_vesUnforgeGame_le_bls, CoCDH.vesUnforgeable."
  scope := "Adaptive ROM EUF-CMA unforgeability (VESUnforgeable, CoCDH.vesUnforgeable) for \
    word-level BGLS verifiably encrypted signatures against uniform strict oracle-PPT forgers \
    with hash, createVES, and adjudicate oracles, proved via a direct zero-loss uniform \
    oracle-PPT reduction (vesToBlsForger, succProbability_vesUnforgeGame_le_bls) to \
    PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme under \
    P.G₀.CoCDH P.G₁ (fun n => PMF.pure (description n)). Explicit deviations from BGLS \
    aggreg.pdf Definition 4.1 / Theorem 4.4: (1) stronger freshness guard (vesUnforgeGame \
    forbids only a prior createVES query at mStar, whereas Definition 4.1 forbids querying \
    either S or A at M); (2) deterministic polynomial-time group-description schedule \
    description : ℕ → P.G₀.Desc; (3) Type-3 asymmetric BiDecodablePairingGroupFamily with matched \
    adjudicator public-key pair (pkA₁, pkA₂) instead of a Type-2 pairing with isomorphism \
    ψ : G₂ → G₁; (4) vesVerifyWord requires nonzero keys (pkS ≠ 0, pkA₂ ≠ 0), whereas \
    schnorrSigKeyGen and vesAdjKeyGenWord sample secret exponents over all of ZMod q via \
    sampleExp (so zero-key draws reject in vesVerifyWord, matching vesVerifyWord_vesCreateWord). \
    Full-adjudication opacity (BGLS Definition 4.2 / Theorem 4.5, pp. 11-12, \
    14-16) is out of scope (only a restricted no-adjudication step CoCDH.vesOpaqueNoAdj is \
    present in the module)."
