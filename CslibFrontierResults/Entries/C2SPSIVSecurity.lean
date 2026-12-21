/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.AEAD.ChaCha20Poly1305
import CslibFrontier.Crypto.Protocols.AEAD.SIV
import CslibFrontier.Crypto.Protocols.AEAD.SIV.Efficiency
import CslibFrontier.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV

/-!
# Collected results: SIV steps, Bellare–Hoang HtE commitment, and C2SP ChaCha20-Poly1305-SIV
-/

open Cslib.Crypto.Protocols.AEAD.SIV in
register_result "siv-mrae-intermediate-steps" where
  title := "Intermediate encryption-only MRAE-CPA and single-forgery MRAE INT-CTXT steps for \
    generic Synthetic-IV (SIV) encryption"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    correct_sivCipher,
    mraeCPAAdvantage_sivCipher_le,
    mraeIntCtxtAdvantage_sivCipher_le
  ]
  corollaries := [
    isQueryBounded_sivCPAToPRF,
    isQueryBounded_sivCPAToIV,
    isQueryBounded_sivIntCtxtToPRF,
    isOraclePPTOn_sivCPAToIV,
    isOraclePPTOn_sivCPAToPRF,
    isOraclePPTOn_sivIntCtxtToPRF
  ]
  review := .agentReviewed
  reviewNote := "Independent cold separate-context agent 6-point check on 2026-12-20 \
    (0 human reviews): verified original := true, sources := [], unfolded SIV/NonceCipher/\
    PolyCodec definitions, and confirmed motivating background locators against \
    Rogaway–Shrimpton 2006 full version (ePrint 2006/221, Aug. 20, 2007, SHA-256 d717a5ab)."
  scope := "Library-original intermediate steps motivated by RogawayShrimpton2006 (Sections 3–4 \
    and 7, Definitions 1 and 5): for every finite key/tag/message SIV construction \
    sivCipher s2v enc dec built from a deterministic S2V function s2v and an invertible IV-based \
    encryption scheme (enc, dec), correct_sivCipher proves decryption correctness, \
    mraeCPAAdvantage_sivCipher_le proves an intermediate encryption-only left-or-right \
    misuse-resistant IND-CPA bound (allowing arbitrary nonce reuse up to duplicate \
    (nonce, ad, msg) triples) as the sum of two PRF advantages against s2v and one IV-CPA \
    advantage against enc, \
    and mraeIntCtxtAdvantage_sivCipher_le proves a concrete single-forgery misuse-allowing \
    INT-CTXT bound over canonical NonceCipher.EncQuery and NonceCipher.Forgery (one final \
    candidate forgery after q adaptive encryption queries, no decryption oracle) as PRF advantage \
    plus (Fintype.card T)⁻¹ over the finite tag space T. All three reductions carry exact \
    query-count preservation and fixed-parameter syntactic word-level strict oracle-PPT \
    certificates (IsOraclePPTOn) in CslibFrontier.Crypto.Protocols.AEAD.SIV.Efficiency. Does not \
    formalize full all-in-one two-channel real-or-random NonceCipher.MRAE (Rogaway–Shrimpton \
    Theorem 2 with pseudorandom ciphertexts and multi-verification decryption queries), Appendix B \
    Propositions 8–9, or Theorem 3 (concrete S2V[f])."

open Cslib.Crypto.Protocols.AEAD.SIV in
register_result "bellare-hoang-hte-commitment" where
  title := "Hash-then-Encrypt (HtE) CMTD-1 to CMTD-4 commitment lifting (s = 2)"
  topic := "cryptography"
  sources := [
    { paper := BellareHoang2022,
      theorem := "Section 3 (Figure 4, Figure 6, Theorem 3.1 at s = 2)",
      locator := "Section 3, pp. 10–13, and Appendix L, p. 48 (July 23, 2024 full version, \
        ePrint 2022/268)" }
  ]
  theorems := [
    hteCipher_cmt4_extract,
    succProbability_cmt4Experiment_hteCipher_le
  ]
  corollaries := [
    correct_hteCipher
  ]
  review := .agentReviewed
  reviewNote := "Independent cold separate-context agent 6-point primary-source check on \
    2026-12-20 (0 human reviews): verified firsthand against Bellare & Hoang 2022 full version \
    (July 23, 2024, https://opencryptology.org/2022/268.pdf, SHA-256 b6dcd84a, Section 3 \
    Figure 4 p. 11, Figure 6 & Theorem 3.1 at s = 2 p. 13, Appendix A p. 33, Appendix L p. 48) \
    and opened NonceCipher/SIV definitions; accepted deviations documented in scope."
  scope := "Built directly on the canonical NonceCipher committing AEAD API \
    (NonceCipher.CMTClaim, NonceCipher.CMTCollision, NonceCipher.IsCMT1Collision, \
    NonceCipher.IsCMT4Collision, NonceCipher.isCMT4Collision_iff_ne_claim, \
    NonceCipher.cmt1Experiment, and NonceCipher.cmt4Experiment, matching Bellare–Hoang's \
    decryption-based CMTD-1 and CMTD-4 games in Figure 4, p. 11). For Bellare–Hoang \
    Hash-then-Encrypt (hteCipher, Figure 6, p. 13), hteCipher_cmt4_extract and \
    succProbability_cmt4Experiment_hteCipher_le formalize the s = 2 decryption-based (CMTD-4 to \
    CMTD-1) case of Theorem 3.1 (p. 13, Appendix L p. 48) in ℝ≥0 via Game.succProbability, \
    generalized over domain predicates validKey/validKey'/validNonce without requiring tidiness. \
    Multi-input s > 2 commitment and HtE MRAE/UNAE preservation (Theorem 3.2) are not formalized \
    here."

open Cslib.Crypto.Protocols.AEAD.SIV.ChaCha20Poly1305SIV in
register_result "c2sp-chacha20-poly1305-siv-commitment" where
  title := "C2SP ChaCha20-Poly1305-SIV correctness, key commitment (CMT-1), unconditional CMT-4 \
    trichotomy, weak-key non-CMT-4 witness, and HtE CMT-4 lifting"
  topic := "cryptography"
  original := true
  sources := [
    { paper := C2SPChaCha20Poly1305SIV,
      theorem := "Algorithm, Security Considerations & Test Vectors",
      locator := "lines 65–239 and 298–401 \
        (C2SP/C2SP@036496465e60816d209d67dbf550e5f3d7c79d81)" }
  ]
  theorems := [
    correct_ccpSivCipher,
    ccpSivCipher_cmt1_extract,
    succProbability_cmt1Experiment_ccpSivCipher_le,
    ccpSivCipher_cmt4_extract,
    exists_cmt4Collision_of_weakPoly1305,
    hteCcpSivCipher_cmt4_extract,
    succProbability_cmt4Experiment_hteCcpSivCipher_le
  ]
  corollaries := [
    Cslib.Crypto.ChaCha20Poly1305.macInput_injective,
    Cslib.Crypto.ChaCha20Poly1305.macInput_injective_of_ciphertext_length_eq,
    Cslib.Crypto.Protocols.AEAD.SIV.singleKeySIVCipher_twoStage_cmt2_extract,
    Cslib.Crypto.Protocols.AEAD.SIV.succProbability_cmt1Experiment_le_twoStage_collision
  ]
  review := .agentReviewed
  reviewNote := "Independent cold separate-context agent 6-point primary-source check on \
    2026-12-20 (0 human reviews): verified firsthand against pinned C2SP ChaCha20-Poly1305-SIV \
    v0.0.1 (C2SP/C2SP@036496465e60816d209d67dbf550e5f3d7c79d81, SHA-256 b93e3c9b, lines 1–415, \
    16/16 byte-for-byte match on Test Vectors 1, 5, and 6) and opened canonical ChaCha20/\
    Poly1305/ChaCha20Poly1305/SIV definitions; split-key stand-in steps excluded."
  scope := "Library-original formalization and commitment theorems for the pinned C2SP \
    ChaCha20-Poly1305-SIV construction (ccpSivCipher; Security Considerations line 238 defers \
    formal security proofs to future work), reusing canonical RFC 8439 ChaCha20.chacha20Block, \
    Poly1305.poly1305Mac, and ChaCha20Poly1305.macInput directly. Deliberately totalizes \
    ccpSivCipher over arbitrary List Byte inputs beyond A_MAX = P_MAX = 2^38 bytes (reducing \
    lengths modulo 2^64 in macInput and block counters modulo 2^32). Proves exact decryption \
    correctness, canonical NonceCipher CMT-1 collision extraction and ℝ≥0 bound via two-stage \
    subkey/tag commitment, unconditional CMT-4 trichotomy (zero length hypotheses via equal \
    ciphertext length cancellation in \
    ChaCha20Poly1305.macInput_injective_of_ciphertext_length_eq), \
    an explicit weak-Poly1305 CMT-4 collision witness (instantiated concretely on canonical \
    Poly1305.poly1305Mac at clampR (keyR k) = 0), and HtE CMT-4 context-commitment lifting \
    (hteCcpSivCipher) without relying on Poly1305 collision resistance. End-to-end kernel \
    decide +kernel checks verify Official C2SP Test Vectors 1, 5 (114B, counters 0 and 1), and 6 \
    plus tampered-parameter rejection across key, nonce, AD, ciphertext, and tag. A single-key \
    multi-nonce MRAE security proof for ccpSivCipher remains open (the modified key-split \
    fixed-length steps mraeCPAAdvantage_ccpSivSplitCipher_le and \
    mraeIntCtxtAdvantage_ccpSivSplitCipher_le are kept separate as intermediate steps and excluded \
    from this entry)."
