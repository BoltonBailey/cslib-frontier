/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.AEAD.Chunked
import CslibFrontier.Crypto.Protocols.AEAD.Chunked.C2SP

/-!
# Collected results: Online chunked streaming AEAD and C2SP instantiations
-/

register_result "chunked-aead-stream-reductions" where
  title := "Online chunked streaming and random-access AEAD correctness, forgery extraction, \
    INT-CTXT, and IND-CPA reductions"
  topic := "cryptography"
  original := true
  sources := [
    { paper := BonehShoup2023,
      theorem := "Attack Games 5.3 and 9.3 (chunked streaming reductions)",
      locator := "Sections 5.5 and 9.5, printed pp. 202, 378–379" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.AEAD.chunkDecryptAt_chunkEncrypt,
    Cslib.Crypto.Protocols.AEAD.chunkDecrypt_chunkEncrypt,
    Cslib.Crypto.Protocols.AEAD.chunkDecrypt_take_eq_none_of_finalityDisjoint,
    Cslib.Crypto.Protocols.AEAD.findForgedChunk_of_framingInjective,
    Cslib.Crypto.Protocols.AEAD.findForgedChunk_of_indexInjective_finalityDisjoint,
    Cslib.Crypto.Protocols.AEAD.eval_chunkCIExperiment_true_le_of_framingInjective,
    Cslib.Crypto.Protocols.AEAD.eval_chunkCIExperiment_true_le_of_indexInjective_finalityDisjoint,
    Cslib.Crypto.Protocols.AEAD.eval_chunkCPAExperiment_eq_cpaExperiment
  ]
  scope := "Library-original Layer-A formalization of STREAM / OAE2-style online chunked \
    authenticated encryption over arbitrary deterministic NonceCipher instances. Covers honest \
    random-access and streaming decryption correctness (chunkDecryptAt_chunkEncrypt, \
    chunkDecrypt_chunkEncrypt), deterministic single-chunk forgery extraction for both \
    framing-separated (FramingInjective) and index-injective finality-disjoint \
    (IndexInjective + FinalityDisjoint + NonceCipher.Correct) schedules, unconditional rejection \
    of unmodified proper prefixes under FinalityDisjoint, 1-to-1 multi-message chunked INT-CTXT \
    reductions to NonceCipher.intCtxtExperiment via chunkCIToSingleCI, and an exact multi-message \
    chunked left-or-right IND-CPA distribution identity against NonceCipher.cpaExperiment via \
    chunkCPAToSingleCPA. Game reductions are proved at the typed ProbOracleComp (ProbComp.eval) \
    level over arbitrary adversaries; uniform bit-string IsOraclePPT streaming wrappers and a \
    separate random-access security game are outside scope."

register_result "c2sp-age-stream-and-header-mac" where
  title := "c2sp.org/age STREAM chunked AEAD reductions and header-MAC integrity binding"
  topic := "cryptography"
  original := true
  sources := [
    { paper := C2SPAge,
      theorem := "STREAM payload framing and v1 header ABNF / MAC binding",
      locator := "Sections Header and Payload \
        (C2SP/C2SP@036496465e60816d209d67dbf550e5f3d7c79d81)" },
    { paper := BonehShoup2023,
      theorem := "Attack Games 5.3, 6.1, and 9.3",
      locator := "Sections 5.5, 6.1, and 9.5, printed pp. 202, 218–219, 379" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.AEAD.ageStreamNonce_injective,
    Cslib.Crypto.Protocols.AEAD.ageStreamConfig_framingInjective,
    Cslib.Crypto.Protocols.AEAD.ageStreamConfig_validChunks_nonempty_last,
    Cslib.Crypto.Protocols.AEAD.eval_chunkCIExperiment_ageStream_true_le,
    Cslib.Crypto.Protocols.AEAD.eval_chunkCPAExperiment_ageStream_eq_cpaExperiment,
    Cslib.Crypto.Protocols.AEAD.encodeAgeHeaderBody_injective,
    Cslib.Crypto.Protocols.AEAD.eval_ageHeaderForgeExperiment_true_le,
    Cslib.Crypto.Protocols.AEAD.ageHeaderWordUnforgeable_of_eufCma
  ]
  scope := "Instantiates the Layer-A streaming AEAD engine for c2sp.org/age's 64 KiB STREAM \
    payload (11-byte big-endian chunk counter i < 2^88 plus 0x00/0x01 finality byte, banning \
    empty final chunks on multi-chunk payloads while allowing [[]] for empty payloads) and wires \
    ageStreamConfig through MultiChunkConfig.single into concrete typed single-key chunked \
    INT-CTXT and IND-CPA reductions over arbitrary 12-byte-nonce NonceCipher instances. Also \
    formalizes canonical v1 header ABNF serialization (RFC 5234 VCHAR arguments and base64char \
    body lines, excluding RFC 4648 Section 3.5 unpadded trailing-bit checks), typed \
    forgeExperiment MAC binding, and certified uniform strict IsOraclePPT fixed-total-length \
    (M.msgLen n) prefix/suffix word-framing unforgeability under MACScheme.EUFCMA (non-vacuous \
    when (hdrPrefix n).length + (hdrSuffix n).length ≤ M.msgLen n; omits variable-length ABNF \
    parsing, HKDF header-key derivation, and primitive ChaCha20-Poly1305/HMAC-SHA-256 \
    instantiations)."

register_result "c2sp-cobblestone-chunked-encryption" where
  title := "c2sp.org/chunked-encryption (Cobblestone) XOR nonce schedule, canonical 16 KiB \
    chunking, HKDF info framing, and chunked AEAD reductions"
  topic := "cryptography"
  original := true
  sources := [
    { paper := C2SPChunkedEncryption,
      theorem := "XOR nonce schedule, 16 KiB chunking, HKDF info framing, and AEAD reductions",
      locator := "Sections Key derivation, Message chunking, AEAD usage, and Security analysis \
        (C2SP/C2SP@036496465e60816d209d67dbf550e5f3d7c79d81)" },
    { paper := BonehShoup2023,
      theorem := "Attack Games 5.3 and 9.3",
      locator := "Sections 5.5 and 9.5, printed pp. 202, 379" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.AEAD.cobblestoneNonce_injective,
    Cslib.Crypto.Protocols.AEAD.cobblestoneNonce_prefix_invariant,
    Cslib.Crypto.Protocols.AEAD.cobblestoneConfig_indexInjective,
    Cslib.Crypto.Protocols.AEAD.cobblestoneConfig_finalityDisjoint,
    Cslib.Crypto.Protocols.AEAD.eval_chunkCIExperiment_cobblestone_true_le,
    Cslib.Crypto.Protocols.AEAD.eval_chunkCPAExperiment_cobblestone_eq_cpaExperiment,
    Cslib.Crypto.Protocols.AEAD.cobblestoneChunk_unique,
    Cslib.Crypto.Protocols.AEAD.cobblestoneHKDFInfo_injective
  ]
  scope := "Instantiates the Layer-A streaming AEAD engine for c2sp.org/chunked-encryption \
    (Cobblestone): proves 96-bit XOR counter nonce injectivity (i < 2^96), 7-byte base-nonce \
    prefix invariance on i < 2^40 (covering all < 2^38 valid Cobblestone chunks), unique \
    canonical 16 KiB chunking with strictly short final chunks, concrete typed single-key chunked \
    INT-CTXT (for any NonceCipher.Correct cipher) and IND-CPA reductions via \
    MultiChunkConfig.single, and injectivity of the HKDF-Expand info framing for null-free IANA \
    AEAD names and equal-length salts. Primitive HKDF-SHA-256 and AES-GCM/ChaCha20-Poly1305 \
    instantiations and uniform bit-string IsOraclePPT wrappers are outside scope."

register_result "c2sp-floe-segment-aad" where
  title := "c2sp.org/FLOE 9-byte segment AAD injectivity and single-epoch framing separation"
  topic := "cryptography"
  original := true
  sources := [
    { paper := C2SPFLOE,
      theorem := "9-byte segment AAD injectivity and single-epoch framing separation",
      locator := "Sections Parameters, FLOE Ciphertext Layout, and Implementation \
        (C2SP/C2SP@036496465e60816d209d67dbf550e5f3d7c79d81)" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.AEAD.floeAAD_injective,
    Cslib.Crypto.Protocols.AEAD.floeConfig_framingInjective
  ]
  scope := "Models FLOE's 9-byte segment AAD (8-byte big-endian position followed by 0x00/0x01 \
    finality byte), segment plaintext-length bounds, and 2^40 segment cap over a single-epoch \
    deterministic NonceCipher, proving exact AAD injectivity on < 2^64 and FramingInjective for \
    every segment nonce schedule. Omits FLOE_HEADER, FLOE_KDF and per-2^20-segment key rotation, \
    4-byte segment length headers, and randomized per-segment aead_iv = RND(12)."
