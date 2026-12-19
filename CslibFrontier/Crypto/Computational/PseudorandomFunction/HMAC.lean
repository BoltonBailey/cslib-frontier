/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.HMAC.Spec
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.HMAC.Reduction

/-!
# RFC 2104 Single-Key HMAC Specification and `NMAC → HMAC` PRF Security Reduction

Umbrella module re-exporting:

* `CslibFrontier.Crypto.Computational.PseudorandomFunction.HMAC.Spec`: RFC 2104 single-key word
  HMAC (`hmacWord`), canonical `0x36`/`0x5c` bit schedules, exact equality with two-key NMAC
  (`hmacWord_eq_nmac`), and direct bridges from merged `hmacSHA256Bytes` / `hmacSHA512Bytes` to
  iterated two-key Merkle–Damgård NMAC (`hmacSHA256Bytes_eq_iteratedNMAC`,
  `hmacSHA512Bytes_eq_iteratedNMAC`).
* `CslibFrontier.Crypto.Computational.PseudorandomFunction.HMAC.Reduction`: Bellare (2006 / 2015)
  single-key `NMAC → HMAC` 2-query certified uniform reduction (`hmacToDualRK`,
  `advantage_hmac_le`, `PseudorandomFunctionOver.hmac_indistinguishable`) and the equal-pad
  (`ipad = opad`) defensive counterexample (`not_hmacDualRK_indistinguishable_of_eq_pads`).
-/
