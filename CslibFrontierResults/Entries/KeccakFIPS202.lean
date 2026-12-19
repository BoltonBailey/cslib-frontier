/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (result registry collection)
import CslibFrontierResults.Registry
import CslibFrontier.Crypto.Primitives.Hash.Keccak.Efficient
import CslibFrontier.Crypto.Primitives.Hash.Keccak.SHAKE128

/-!
# Collected results: uniform polynomial-time FIPS 202 Keccak-p[1600, 24], SHA3-512,
SHAKE128, and SHAKE256
-/

register_result "fips202-keccak-sha3-shake-polytime" where
  title := "FIPS 202 Keccak-p[1600, 24], byte sponges, SHA3-512, SHAKE128, and SHAKE256 are \
    uniformly computable in polynomial time"
  topic := "cryptography"
  original := true
  sources := []
  theorems := [
    Cslib.Crypto.Keccak.computableInPolyTime_keccakP1600Rounds24View,
    Cslib.Crypto.Keccak.computableInPolyTime_byteSponge,
    Cslib.Crypto.Keccak.computableInPolyTime_sha3512,
    Cslib.Crypto.Keccak.computableInPolyTime_shake256
  ]
  corollaries := [
    Cslib.Crypto.Keccak.computableInPolyTime_shake128
  ]
  scope := "Library-original uniform strict polynomial-time (ComputableInPolyTime) certification \
    of the executable NIST FIPS 202 Keccak-p[1600, 24] permutation, general fixed-rate byte \
    sponge byteSponge, SHA3-512 (on framed little-endian input bytes encByteStringLE), and \
    SHAKE128 / SHAKE256 (on framed input bytes with unary output byte length encByteXofInput). \
    Companion tests in CslibFrontierTests/Crypto/Keccak.lean verify NIST official 0-bit and \
    1600-bit SHA3-512 / SHAKE256 examples and a Falcon-512 KAT hash vector. Indifferentiability \
    and sponge collision resistance are not claimed here."
