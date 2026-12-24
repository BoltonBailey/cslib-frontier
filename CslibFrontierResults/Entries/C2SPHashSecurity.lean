/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.Hash.Blake3Security
import CslibFrontier.Crypto.Protocols.Hash.SequenceHashSecurity

/-!
# Collected results: Probabilistic security games for C2SP BLAKE3 and SequenceHash/SequenceMAC
-/

open Cslib.Crypto.Protocols.Hash

register_result "blake3-tree-crhf-security" where
  title := "Collision-resistance game reduction for BLAKE3 binary tree hashing mode"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Blake3.succProbability_blake3CollisionGame_le,
    Blake3.succProbability_blake3FixedModeCollisionGame_le,
    Blake3.collisionResistantForOn_blake3Tree,
    Blake3.collisionResistantForOn_blake3FixedMode
  ]
  corollaries := [
    Blake3.isPPTOn_blake3ToCompressCollisionFinder
  ]
  review := .recorded
  scope := "Library-original standard-model CRHF reductions for the BLAKE3 binary tree hashing \
    mode specified in C2SPBLAKE3 (BLAKE3.md at C2SP/C2SP commit \
    036496465e60816d209d67dbf550e5f3d7c79d81, Sections 1.1-1.3, 2.4, 3.1, and 4.1-4.3, with \
    Section 5.1 deferring the incremental CV-stack merge/finalization algorithm used in \
    Blake3PolyTime.lean to blake3.pdf Section 5.1.2, Listing 1, pp. 15-17), formalized under the \
    asymptotic CollisionResistantForOn / collisionGameFor game of BonehShoup2023 (Attack Game 8.1 \
    and Definitions 8.1-8.2, pp. 290-291). Parameterized by an abstract chaining-value carrier \
    CV, block carrier Block, parameter-indexed CompressDomain Param CV Block (validCV, validBlock, \
    counterBound, blockLenBound with 64 ≤ blockLenBound, and restriction to the 7 defined BLAKE3 \
    flag bits 0x01..0x40), arbitrary setup distribution setup : ℕ → PMF Param (not required to be \
    efficiently samplable), polynomial-time compression family compress preserving validCV with \
    unary-polytime CV encoding-length bound cvBound, and polynomial-time parent pairing pairCV \
    mapping valid CVs to validBlock and injective on pairs of compress outputs (subsuming raw \
    fixed-length concatenation l ++ r from BLAKE3.md Section 4.3.1 as well as globally injective \
    pairings). Wires Blake3Tree.extractTreeCollision into Cslib.Crypto.collisionGameFor over \
    strict canonical PartialDecoder encodings for both multi-mode (key, mode, chunks) and \
    fixed-(key, mode) queries in dom with zero probability loss and strict-PPT certificate \
    isPPTOn_blake3ToCompressCollisionFinder. Model boundaries: (1) for asymptotic \
    CollisionResistantForOn transfers, CV and Block must be unbounded carriers (such as List Bool) \
    whose (n, d)-dependent fixed-length slices are selected by dom.validCV and dom.validBlock (a \
    finite CV carrier cannot satisfy asymptotic hCR by pigeonhole, while the concrete bound \
    succProbability_blake3CollisionGame_le applies directly to fixed-width types such as \
    BitString 256); (2) queries are pre-chunked non-empty TreeQuery lists in dom (byte-stream \
    splitting into 1024-byte chunks of at most 16 zero-padded 64-byte blocks per BLAKE3.md \
    Sections 1.3 and 4.2 and chunk.rest.length ≤ 15 are not enforced, while blockLen ≤ \
    dom.blockLenBound, counter < dom.counterBound, and the 7 defined BLAKE3 flag bits ARE enforced \
    and counter/blockLen are unary-encoded in encCompressInput); (3) Mode models the four \
    single-tree flag values with caller-supplied key : CV rather than two-phase \
    derive_key(context, key_material) composition (BLAKE3.md Section 4.1); and (4) the 7-round \
    ChaCha permutation is abstracted by compress and treeRoot computes only the default 32-byte \
    truncated root digest at outputCounter = 0 (BLAKE3.md Section 4.3.2), not full 64-byte root \
    output or multi-block XOF (BLAKE3.md Section 4.4)."

register_result "sequencehash-crhf-security" where
  title := "Collision-resistance game reductions for SequenceFunction, SequenceHash, and \
    cross-mode SequenceHash/SequenceMAC"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    SequenceHash.succProbability_sequenceCollisionGame_le,
    SequenceHash.succProbability_sequenceHashCollisionGame_le,
    SequenceHash.succProbability_sequenceHashMACCollisionGame_le,
    SequenceHash.collisionResistantForOn_sequenceFunction,
    SequenceHash.collisionResistantForOn_sequenceHash,
    SequenceHash.collisionResistantForOn_sequenceHashMAC
  ]
  corollaries := [
    SequenceHash.isPPTOn_sequenceToUnderlyingCollisionFinder
  ]
  review := .recorded
  scope := "Library-original standard-model CRHF reductions for SequenceFunction, SequenceHash, \
    and cross-mode SequenceHash/SequenceMAC as specified in C2SPSequenceHash (sequencehash.md \
    v1.0.0 at C2SP/C2SP commit 036496465e60816d209d67dbf550e5f3d7c79d81, Sections 'Support \
    functions and general requirements', 'Function indicators', 'Header blocks', and \
    'SequenceHash and SequenceMAC specification'), formalized under the asymptotic \
    CollisionResistantForOn / collisionGameFor game of BonehShoup2023 (Attack Game 8.1 and \
    Definitions 8.1–8.2, pp. 290–291). Parameterized by an arbitrary setup distribution \
    setup : ℕ → PMF Param (not required to be efficiently samplable) and a polynomial-time \
    HashSpec family H with fixed output length (∀ x, ((H d).hash x).length = (H d).digestLen) and \
    (H d).digestLen ≤ (H d).blockSize (allowing degenerate blockSize = 0 in type, which forces \
    digestLen = 0 and is ruled out by hCR), omitting optional SHOULD/MAY short-hash warnings and \
    hash-specific aggregate input-length caps. Wires extractSequenceCollision into \
    Cslib.Crypto.collisionGameFor over strict canonical PartialDecoder encodings for generalized \
    SequenceFunction, SequenceHash, and combined cross-mode SequenceHash/SequenceMAC games with \
    zero probability loss and strict-PPT certificate \
    isPPTOn_sequenceToUnderlyingCollisionFinder."
