/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.FROST
import CslibFrontier.Crypto.Computational.FROST.Scheme

/-!
# Collected results: FROST (RFC 9591) threshold Schnorr aggregation, nonce uniformity,
SHVZK, and nonce-reuse extraction
-/

register_result "frost-threshold-schnorr-core" where
  title := "FROST two-round threshold Schnorr satisfies quorum completeness, aggregate nonce \
    uniformity, single-signer SHVZK, and nonce-reuse share recovery"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.FROST.verify_aggregate_shamir,
    Cslib.Crypto.Protocols.FROST.map_aggEffectiveNonce_uniform,
    Cslib.Crypto.Protocols.FROST.map_realShareTranscript_eq_simShareTranscript,
    Cslib.Crypto.Protocols.FROST.recoverShare_of_effectiveNonce_eq
  ]
  corollaries := [
    Cslib.Crypto.PrimeOrderGroupFamily.frost_honest_completeness
  ]
  scope := "Library-original formalization of the core algebraic and statistical properties of \
    RFC 9591 FROST two-round threshold Schnorr signing over an additive prime-order ZMod q-module \
    G and Shamir secret sharing: verify_aggregate_shamir proves that aggregating partial \
    signatures from any authorized quorum passes standard single-key Schnorr verification against \
    sk • g; map_aggEffectiveNonce_uniform proves uniform aggregate effective nonces when at least \
    one quorum member is honest (non-rushing fixed other nonces); \
    map_realShareTranscript_eq_simShareTranscript proves exact fixed-challenge single-signer \
    SHVZK; recoverShare_of_effectiveNonce_eq formalizes deterministic key-share recovery under \
    effective-nonce reuse; frost_honest_completeness lifts completeness to the word-level \
    PrimeOrderGroupFamily scheme. Full concurrent adaptive TS-UF-CMA unforgeability (one-more \
    discrete log / ROS reduction) and concrete RFC 9591 ciphersuite byte KATs remain open."
