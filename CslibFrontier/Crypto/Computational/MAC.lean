/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MAC.Scheme
public import CslibFrontier.Crypto.Computational.MAC.PRF
public import CslibFrontier.Crypto.Computational.MAC.Nonce

/-!
# Uniform message authentication codes, PRF-based MACs, and nonce-based MACs

Barrel module re-exporting:

* `CslibFrontier.Crypto.Computational.MAC.Scheme`: `MACScheme`, guarded tagging oracles,
  `SUFCMA` / `OneTimeSUFCMA` / `EUFCMA` / `OneTimeEUFCMA`, the `forgeExperiment` bridge,
  unique-tag equivalences, and schedule reindexing.
* `CslibFrontier.Crypto.Computational.MAC.PRF`: `prfMACOver`, `prfMAC`, shared channel logging
  handlers, MAC-to-PRF reductions, and Boneh–Shoup Theorem 6.2.
* `CslibFrontier.Crypto.Computational.MAC.Nonce`: `NonceMessage`, `NonceTaggedMessage`,
  `NonceMACScheme`, and nonce-respecting `SUFCMA` / `EUFCMA`.
-/
