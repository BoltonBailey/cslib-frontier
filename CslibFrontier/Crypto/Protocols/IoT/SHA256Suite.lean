/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import CslibFrontier.Crypto.Primitives.KDF.HKDF
public import CslibFrontier.Crypto.Protocols.IoT.EDHOCSpec

/-!
# Concrete SHA-256 / HKDF-SHA-256 Suite for EDHOC and Group OSCORE

Leaf module isolating the concrete SHA-256 / HKDF-SHA-256 instantiation `edhocSuiteSHA256` from
the abstract protocol specifications and security proofs so core IoT modules do not pull in
`HKDF`'s full transitive dependency cone.

## Main definitions

* `Cslib.Crypto.Protocols.IoT.edhocSuiteSHA256`: canonical SHA-256 / HKDF-SHA-256 `EDHOCHashKDF`
  suite for RFC 9528 EDHOC and RFC 8613 / RFC 10021 Group OSCORE byte schedules and kernel test
  vectors.
-/

public section

namespace Cslib.Crypto.Protocols.IoT

open Cslib.Crypto

/-- Canonical RFC 9528 / RFC 8613 SHA-256 and HKDF-SHA-256 suite built directly on
`SHA2.sha256Bytes` and `HKDF.hkdfExtractSHA256` / `HKDF.hkdfExpandSHA256`. -/
@[expose] def edhocSuiteSHA256 : EDHOCHashKDF where
  hashLen := 32
  hash := SHA2.sha256Bytes
  extract := HKDF.hkdfExtractSHA256
  expand := HKDF.hkdfExpandSHA256
  hash_length := SHA2.length_sha256Bytes
  extract_length := HKDF.length_hkdfExtractSHA256
  expand_length := HKDF.length_hkdfExpandSHA256

end Cslib.Crypto.Protocols.IoT
