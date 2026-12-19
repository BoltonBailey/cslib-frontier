/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.ECVRF.Spec
public import CslibFrontier.Crypto.Protocols.ECVRF.Security

/-!
# RFC 9381 Elliptic-Curve Verifiable Random Functions (ECVRF)

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Protocols.ECVRF.Spec`: RFC 9381 `ECVRF-EDWARDS25519-SHA512-TAI`
  specification (`encodeToCurveTAI`, `ecvrfProve`, `ecvrfVerify`, `ecvrfProofToHash` with explicit
  `[8] • Gamma` cofactor clearing), honest completeness, and the concrete kernel-checked
  missing-cofactor-clearing uniqueness counterexample (`ecvrf_uncofactored_breaks_uniqueness`).
* `CslibFrontier.Crypto.Protocols.ECVRF.Security`: `CofactorGroup` (`ed25519CofactorGroup`),
  full malicious-key cofactor-cleared ROM uniqueness bounds, `Cslib.Crypto.VRF` wiring, and
  certified uniform strict-PPT DDH pseudorandomness reusing `DLEQVRF.Security`.
-/
