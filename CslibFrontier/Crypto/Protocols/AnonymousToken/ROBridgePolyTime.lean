/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Core
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Token
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Conservation
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Draft

/-!
# Polynomial-time reduction witnesses for straight-line VOLEitH ROM bridges

This module re-exports the word-level strict-PPT realizations, exact `PMF` correspondences,
single-repetition soundness bound (`accept_le_of_soundnessError`), and conditional
single-repetition transfer bounds for the straight-line `leaf_hash::shake` VOLEitH random-oracle
bridges in `CslibFrontier.Crypto.Protocols.AnonymousToken.ROBridge` (not the cited end-to-end
VOLE-ACT security theorems; multi-repetition soundness remains open under #7068):

* `Cslib.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Core`: shared channels, word encodings,
  decoders, `VOLE.ROExtractor` word memoization, verifier/extractor certificates,
  `romVOLEHandlerWord` bounded-growth runner lemmas, and `accept_le_of_soundnessError`
  (showing that at constant `d`, any statement with a non-witness in the image of `decWit` is
  accepted with probability at most `2 ^ d * ε_rel n` for every prover).
* `Cslib.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Token`: strict oracle-PPT extraction
  for `AnonymousToken.Basic` (`extractedForgerWordOfROM`, `isOraclePPT_extractedForgerWordOfROM`,
  `romUnextractedTokenWordGame_succProbability_le_negligible_add_of_soundnessError`).
* `Cslib.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Conservation`: strict oracle-PPT
  extraction for `AnonymousToken.Conservation` (`extractedAdversaryWordOfROM`,
  `isOraclePPT_extractedAdversaryWordOfROM`,
  `romUnextractedConservationWordGame_succProbability_le_negligible_add_of_soundnessError`).
* `Cslib.Crypto.Protocols.AnonymousToken.ROBridgePolyTime.Draft`: strict oracle-PPT extraction
  for `AnonymousToken.DraftROBridge` (`extractedDraftAdversaryWordOfROM`,
  `isOraclePPT_extractedDraftAdversaryWordOfROM`,
  `romUnextractedDraftConservationWordGame_succProbability_le_negligible_add_of_soundnessError`).
-/
