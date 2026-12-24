/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.TLog.Security

/-!
# RFC 6962 / `c2sp.org/tlog-tiles` Transparency-Log Probabilistic Security Reductions
-/

register_result "c2sp-tlog-inclusion-forgery-crhf" where
  title := "RFC 6962 / RFC 9162 / c2sp.org/tlog-proof inclusion-proof unforgeability from CRHF"
  topic := "cryptography"
  sources := [
    { paper := RFC6962, theorem := "Merkle Audit Paths (Section 2.1.1)",
      locator := "RFC 6962 (June 2013), Sections 2.1 and 2.1.1" },
    { paper := RFC9162, theorem := "Verifying an Inclusion Proof (Section 2.1.3.2)",
      locator := "RFC 9162 (December 2021), Section 2.1.3.2" },
    { paper := C2SPTLogProof, theorem := "Record inclusion proof verification",
      locator := "c2sp.org/tlog-proof (commit 036496465e60816d209d67dbf550e5f3d7c79d81), \
        \"Format\" and \"Verifying a tlog proof\"" },
    { paper := BonehShoup2023, theorem := "Attack Game 8.1 and Definitions 8.1–8.2",
      locator := "Version 0.6, Sections 8.1–8.1.1, printed pp. 290–291" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.TLog.succProbability_tlogInclusionForgeryGame_le_collisionGameFor,
    Cslib.Crypto.Protocols.TLog.isPPTOn_inclusionForgerToCollisionFinder,
    Cslib.Crypto.Protocols.TLog.inclusionUnforgeable_of_collisionResistantForOn
  ]
  corollaries := [
    Cslib.Crypto.Protocols.TLog.verifyInclusion_inclusionProof,
    Cslib.Crypto.Protocols.TLog.extractInclusionCollision_spec
  ]
  review := .recorded
  reviewNote := "Recorded from TLog.Security and TLog.MerkleLog docstrings; independent \
    statement-to-source review pending."
  scope := "Zero-loss probabilistic reduction from RFC 6962 / RFC 9162 / c2sp.org/tlog-proof \
    inclusion-proof forgery (tlogInclusionForgeryGame, TLogInclusionUnforgeable) to \
    setup-parameterized collision resistance (CollisionResistantForOn). (1) Adversary class: \
    uniform classical strict-PPT Turing machines (IsPPTOn over encProd encUnary encParam and \
    encInclusionForgeryOutput, with byte strings serialized via 8-bit big-endian encUInt8List and \
    leaf indices encoded in unary). (2) Reduction: explicit inclusionForgerToCollisionFinder \
    running extractInclusionCollision, certified uniform strict PPT \
    (isPPTOn_inclusionForgerToCollisionFinder) whenever H and toBytes are ComputableInPolyTime \
    and H's encoded digests are polynomially bounded in (encParam d).length. (3) Assumption: \
    standard CollisionResistantForOn on a domain valid eventually containing all byte-aligned \
    words encUInt8List xs, plus per-parameter DigestPairInjective (byteHash H d) toBytes (with \
    verifyInclusion checking that every proof digest matches (toBytes root).length, mirroring \
    RFC 6962 / RFC 9162 fixed-width hash nodes and merkleVerify). \
    (4) Digest-type scope and limitations: DigestPairInjective.of_fixed_length holds whenever \
    toBytes is injective and H d has parameter-dependent fixed serialized byte length \
    (∀ d, ∃ ℓ, ∀ x, (toBytes (H d x)).length = ℓ), so \
    inclusionUnforgeable_of_collisionResistantForOn directly instantiates exact RFC 6962 \
    0x01 || l || r node hashing (D = List UInt8, toBytes = id) over standard keyed CRHFs while \
    also subsuming globally injective serializers \
    (DigestPairInjective.of_injective_append). Omits textual/HTTP wire formats, signed \
    checkpoints, and witness cosignatures; uses unary indices (covering polynomially bounded \
    logs) rather than binary-indexed super-polynomial logs."

register_result "c2sp-tlog-consistency-equivocation-crhf" where
  title := "RFC 6962 / RFC 9162 append-only consistency soundness from CRHF"
  topic := "cryptography"
  sources := [
    { paper := RFC6962, theorem := "Merkle Consistency Proofs (Section 2.1.2)",
      locator := "RFC 6962 (June 2013), Sections 2.1 and 2.1.2" },
    { paper := RFC9162, theorem := "Verifying Consistency between Two Tree Heads (Section 2.1.4.2)",
      locator := "RFC 9162 (December 2021), Section 2.1.4.2" },
    { paper := BonehShoup2023, theorem := "Attack Game 8.1 and Definitions 8.1–8.2",
      locator := "Version 0.6, Sections 8.1–8.1.1, printed pp. 290–291" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.TLog.succProbability_tlogConsistencyEquivocationGame_le_collisionGameFor,
    Cslib.Crypto.Protocols.TLog.isPPTOn_consistencyEquivocatorToCollisionFinder,
    Cslib.Crypto.Protocols.TLog.consistencySound_of_collisionResistantForOn
  ]
  corollaries := [
    Cslib.Crypto.Protocols.TLog.verifyConsistency_consistencyProof,
    Cslib.Crypto.Protocols.TLog.extractConsistencyCollision_spec
  ]
  review := .recorded
  reviewNote := "Recorded from TLog.Security and TLog.MerkleLog docstrings; independent \
    statement-to-source review pending."
  scope := "Zero-loss probabilistic reduction from RFC 6962 / RFC 9162 append-only consistency \
    equivocation (tlogConsistencyEquivocationGame, TLogConsistencySound) to \
    CollisionResistantForOn. (1) Adversary class: uniform strict-PPT ConsistencyEquivocator \
    (IsPPTOn over encProd encUnary encParam and encConsistencyEquivocationOutput). \
    (2) Reduction: explicit consistencyEquivocatorToCollisionFinder running \
    extractConsistencyCollision, certified uniform strict PPT \
    (isPPTOn_consistencyEquivocatorToCollisionFinder) whenever H and toBytes are \
    ComputableInPolyTime and H's encoded digests are polynomially bounded in (encParam d).length. \
    (3) Assumption: standard CollisionResistantForOn on a domain valid eventually containing all \
    byte-aligned words encUInt8List xs, plus per-parameter DigestPairInjective (byteHash H d) \
    toBytes (with verifyConsistency checking that firstRoot and every proof digest match \
    (toBytes secondRoot).length, mirroring RFC 6962 / RFC 9162 fixed-width hash nodes and \
    merkleVerify). (4) Digest-type scope \
    and limitations: DigestPairInjective.of_fixed_length enables \
    consistencySound_of_collisionResistantForOn to directly instantiate exact RFC 6962 \
    0x01 || l || r node hashing (D = List UInt8, toBytes = id) over standard keyed CRHFs with \
    parameter-dependent fixed digest length while also subsuming globally injective serializers \
    (DigestPairInjective.of_injective_append). Models explicit leaf sequences L₁, L₂ in the \
    split-view game (omitting checkpoint signatures and witness gossip protocols)."

register_result "c2sp-tlog-tiles-root-collision-crhf" where
  title := "c2sp.org/tlog-tiles multi-level tiled-log equivalence and root collision resistance"
  topic := "cryptography"
  sources := [
    { paper := C2SPTLogTiles, theorem := "Multi-level tiled Merkle tree equivalence",
      locator := "c2sp.org/tlog-tiles (commit 036496465e60816d209d67dbf550e5f3d7c79d81), \
        \"Merkle Tree\" and \"Partial Tiles\"" },
    { paper := RFC6962, theorem := "Merkle Tree Hash (Section 2.1)",
      locator := "RFC 6962 (June 2013), Section 2.1" },
    { paper := BonehShoup2023, theorem := "Attack Game 8.1 and Definitions 8.1–8.2",
      locator := "Version 0.6, Sections 8.1–8.1.1, printed pp. 290–291" }
  ]
  theorems := [
    Cslib.Crypto.Protocols.TLog.succProbability_tlogTiledCollisionGame_le_collisionGameFor,
    Cslib.Crypto.Protocols.TLog.isPPTOn_tiledCollisionFinderToHashCollision,
    Cslib.Crypto.Protocols.TLog.tiledRootCollisionResistant_of_collisionResistantForOn
  ]
  corollaries := [
    Cslib.Crypto.Protocols.TLog.tiledMth_eq_mth,
    Cslib.Crypto.Protocols.TLog.extractMthCollision_spec
  ]
  review := .recorded
  reviewNote := "Recorded from TLog.Security and TLog.MerkleLog.Tree docstrings; independent \
    statement-to-source review pending."
  scope := "Zero-loss probabilistic reduction from c2sp.org/tlog-tiles multi-level \
    height-tileHeight tiled-log root collisions (tlogTiledCollisionGame, \
    TLogTiledRootCollisionResistant, for any 1 ≤ tileHeight, including partial rightmost tiles \
    under floor-division tileHashes semantics) to CollisionResistantForOn, combining \
    tiledMth_eq_mth with extractMthCollision. (1) Adversary class: uniform strict-PPT \
    TiledCollisionFinder (IsPPTOn over encProd encUnary encParam and encTiledCollisionOutput). \
    (2) Reduction: explicit tiledCollisionFinderToHashCollision, certified uniform strict PPT \
    (isPPTOn_tiledCollisionFinderToHashCollision) whenever H and toBytes are ComputableInPolyTime \
    and H's encoded digests are polynomially bounded in (encParam d).length. (3) Assumption: \
    standard CollisionResistantForOn on a domain valid eventually containing all byte-aligned \
    words encUInt8List xs, plus per-parameter DigestPairInjective (byteHash H d) toBytes. \
    (4) Digest-type scope and limitations: DigestPairInjective.of_fixed_length enables \
    tiledRootCollisionResistant_of_collisionResistantForOn to directly instantiate exact RFC 6962 \
    0x01 || l || r node hashing (D = List UInt8, toBytes = id) over standard keyed CRHFs with \
    parameter-dependent fixed digest length while also subsuming globally injective serializers \
    (DigestPairInjective.of_injective_append). Omits HTTP tile path encoding and static tile \
    storage/caching."
