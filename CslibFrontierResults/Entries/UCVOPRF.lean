/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.Security

/-!
# Collected results: statistical corrupted-server UC security for verifiable 2HashDH VOPRF
-/

register_result "uc-voprf-corrupt-server-security" where
  title := "Verifiable 2HashDH VOPRF achieves statistical corrupted-server UC security (≤ q / M)"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Protocols.UC.VOPRF.advantage_voprf_corruptServer_le,
    Cslib.Crypto.Protocols.UC.VOPRF.voprf_corruptServer_ucWithinCalls_dummy_indistinguishableWithin
  ]
  scope := "Library-original unconditional (zero computational hardness assumptions) \
    corrupted-server UC security for verifiable 2HashDH VOPRF (voprfReal vs fvoprf with voprfSim) \
    across static corruption sets C containing the server (0 ∈ C, covering C = {0} and \
    C = {0, 1}) in this library's call-bounded programmable-RO UC model over any \
    DecodablePrimeOrderGroupFamily F whose setup supports groups of order at least M κ > 0: any \
    environment making at most q challenge-bearing queries distinguishes real from ideal with \
    advantage at most q / M κ. Honest-server UC realizations (C = ∅, C = {1}) remain separate."
