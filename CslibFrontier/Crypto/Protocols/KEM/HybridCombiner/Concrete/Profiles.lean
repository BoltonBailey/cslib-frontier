/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Hash.Keccak
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.MLKEMAdapter
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.P256Group
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.P384Group
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.X25519Group
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Frameworks
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.Zero

/-!
# Concrete CFRG Hybrid KEM Profiles: `MLKEM768-P256`, `MLKEM768-X25519`, and `MLKEM1024-P384`

This module instantiates the three named `CG` (C2PRI + Nominal Group) hybrid KEM profiles of
`draft-irtf-cfrg-concrete-hybrid-kems` ([ConnollyBarnes2026], commit `e76e1939fb5b`, Sections 3–4
and 6) and `draft-irtf-cfrg-hybrid-kems` ([ConnollyBarnesGrubbs2026], commit `7f5e2c605c22` and
PR `#130` commit `f66e61012992`, Sections 5.1–5.7, 6.1.3, 6.4.1, and 6.5.1) directly over
`Frameworks.cgByteKEM`, `Keccak.shake256`, `Keccak.sha3256`, `mlkem768ComponentKEM` /
`mlkem1024ComponentKEM`, and `p256NominalGroup` / `x25519NominalGroup` / `p384NominalGroup`:

* **`MLKEM768-P256`** ([ConnollyBarnes2026], Section 4.1): `ML-KEM-768` + NIST P-256 +
  `SHAKE256` (`192`-byte seed expansion) + `SHA3-256` + `mlkem768P256Label` (`"MLKEM768-P256"`,
  `13` bytes); exact wire sizes `Nseed = 32`, `Nek = 1249`, `Ndk = 32`, `Nct = 1153`, `Nss = 32`.
* **`MLKEM768-X25519`** ([ConnollyBarnes2026], Section 4.2, concrete `CG` X-Wing): `ML-KEM-768` +
  X25519 + `SHAKE256` (`96`-byte seed expansion) + `SHA3-256` + `xWingLabel` (`"\.//^\"`,
  `6` bytes); exact wire sizes `Nseed = 32`, `Nek = 1216`, `Ndk = 32`, `Nct = 1120`, `Nss = 32`.
* **`MLKEM1024-P384`** ([ConnollyBarnes2026], Section 4.3): `ML-KEM-1024` + NIST P-384 +
  `SHAKE256` (`112`-byte seed expansion) + `SHA3-256` + `mlkem1024P384Label` (`"MLKEM1024-P384"`,
  `14` bytes); exact wire sizes `Nseed = 32`, `Nek = 1665`, `Ndk = 32`, `Nct = 1665`, `Nss = 32`.

## Parameterized Asymptotic Security vs. Concrete Fixed-Parameter Bounds

Fixed concrete parameter sets (`ML-KEM-768` / `ML-KEM-1024`, P-256 / X25519 / P-384, `SHA3-256`,
`SHAKE256`) have constant security-parameter setup (`Desc := Unit`), so asymptotic hardness
premises such as `WordKEM.INDCCA2`, `GapCDH`, or `CollisionResistant` on a constant family would
be vacuous. Accordingly:

* **Parameterized asymptotic security theorems** live in the sibling framework modules over
  security-parameter-indexed families: `INDCCA2.lean` / `CKINDCCA2.lean` (PQ/traditional
  standard-model IND-CCA2), `Binding.lean` (`LEAK-BIND-K-PK`/`CT`, cross-instantiation binding,
  and the `cgExpandedDecKDF` / `Frameworks.cgByteKEM.decaps` wire bridge), and `MLKEMBinding.lean`
  (word-level `MLKEMTransform` `C2PRI` and `LEAK-BIND`).
* **Concrete non-vacuous fixed-parameter theorems** live here: exact wire sizes and unconditional
  `ComponentKEM.ByteWellFormed`, pointwise per-`(seed, m, seedE)` bounded-noise exact
  decapsulation-of-encapsulation correctness (`4 * B + 2 < 3329`, avoiding vacuous universal
  zero-failure claims over real FIPS 203 ML-KEM, which has nonzero decryption failure probability
  `δ > 0`), explicit rejection and zero-KDF-query bounds on every failing step, concrete post-PRG
  shared-seed statistical-distance and distinguishing-advantage bounds (`≤ 2 ^ (-128)` for
  `MLKEM768-P256`, exact `0` for `MLKEM768-X25519`, `≤ 2 ^ (-192)` for `MLKEM1024-P384`), unified
  concrete `k = 2` `EncodedGapDH` advantage and `2 * q + 2` query-overhead bounds across all three
  curves, and exact cross-profile `C2PRICombiner` domain separation across `{mlkem768P256,
  mlkem768X25519, mlkem1024P384}`.

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.concreteCGExpandSeed`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.concreteCGDecapsOracle`: shared `SHAKE256`
  seed splitter (`32` bytes to `(nSeedPQ, nSeedT)`) and `CG` KDF-oracle wire decapsulation.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem768P256Sizes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem768P256ExpandSeed`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem768P256KEM`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem768P256DecapsOracle`: concrete
  `MLKEM768-P256` instantiation ([ConnollyBarnes2026], Section 4.1).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem768X25519Sizes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem768X25519ExpandSeed`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem768X25519KEM`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem768X25519DecapsOracle`: concrete
  `MLKEM768-X25519` (CG X-Wing) instantiation ([ConnollyBarnes2026], Section 4.2).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem1024P384Sizes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem1024P384ExpandSeed`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem1024P384KEM`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem1024P384DecapsOracle`: concrete
  `MLKEM1024-P384` instantiation ([ConnollyBarnes2026], Section 4.3).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.ConcreteHybridProfile`: enumeration of the
  three concrete CFRG profiles with exact size, label, `ValidC2PRIInput`, and `EncodedGapDH`
  projections.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem768P256KEM_byteWellFormed`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem768X25519KEM_byteWellFormed`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem1024P384KEM_byteWellFormed`:
  unconditional wire-size well-formedness (`1249/1153`, `1216/1120`, `1665/1665`, `Nseed = Ndk =
  Nss = 32`).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem768P256KEM_decaps_encaps_of_noise_le`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem768X25519KEM_decaps_encaps_of_noise_le`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.mlkem1024P384KEM_decaps_encaps_of_noise_le`:
  pointwise per-`(seed, m, seedE)` bounded-noise exact decapsulation-of-encapsulation correctness
  (`4 * B + 2 < 3329`).
* `mlkem768P256DecapsOracle_reject_of_invalid_point`,
  `mlkem768X25519DecapsOracle_reject_of_allZero`,
  `mlkem1024P384DecapsOracle_reject_of_invalid_point`:
  explicit rejection and zero KDF oracle calls on invalid curve points and X25519 all-zero shared
  secrets, alongside wrong-length and FIPS 203 Section 7.2 rejection theorems.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.closeTo_mlkem768P256_expandedKeyDist`,
  `mlkem768P256_expandedKeyDist_none_lt`, `abs_distinguish_mlkem768P256_expandedKeyDist_le`,
  `eval_mlkem768X25519_expandedKeyDist_eq`, `mlkem768X25519_expandedKeyDist_none_eq_zero`,
  `closeTo_mlkem1024P384_expandedKeyDist`, `mlkem1024P384_expandedKeyDist_none_lt`,
  `abs_distinguish_mlkem1024P384_expandedKeyDist_le`:
  concrete post-PRG shared-seed key-derivation statistical-distance, failure-probability, and
  distinguishing-advantage bounds (`≤ 2 ^ (-128)` / `< 2 ^ (-128)`, exact `0`, and `≤ 2 ^ (-192)` /
  `< 2 ^ (-192)`).
* `ConcreteHybridProfile.succProbability_encodedGapDH_le`,
  `ConcreteHybridProfile.isQueryBounded_encodedGapDHToGapCDH`:
  unified concrete lossless `k = 2` `EncodedGapDH` advantage and `2 * q + 2` query-overhead bounds
  across all three fixed curves.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.concreteHybridProfile_c2pri_injective`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.concreteHybridProfile_c2pri_ne_of_ne`:
  exact cross-instantiation `C2PRICombiner` domain separation across the three CFRG profiles.

## References

* [D. Connolly, R. Barnes, *Concrete Hybrid PQ/T Key Encapsulation Mechanisms*][ConnollyBarnes2026],
  Sections 3.1–3.4, 4.1–4.3, and 6 (commit `e76e1939fb5b`).
* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 5.1–5.7, 6.1.3, 6.4.1, and 6.5.1 (commits
  `7f5e2c605c22` and PR `#130` `f66e61012992`).
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete

open Cslib Cslib.Crypto Cslib.Crypto.MLKEM Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.KEM.HybridCombiner Probability
open scoped NNReal Probability

/-! ### Shared Concrete `CG` Helpers (`SHAKE256` PRG, `SHA3-256` KDF, Explicit Rejection) -/

/-- Byte-level `SHAKE256` seed expansion for concrete CFRG `CG` profiles ([ConnollyBarnes2026],
Sections 3.3.1 and 4): checks `seed.length = 32` and splits `Keccak.shake256 seed (nSeedPQ +
nSeedT)` into `(nSeedPQ, nSeedT)` bytes. -/
@[expose] def concreteCGExpandSeed (nSeedPQ nSeedT : ℕ) (seed : List Byte) :
    Option (List Byte × List Byte) :=
  prgExpandSeedBytes 32 nSeedPQ nSeedT (fun s => Keccak.shake256 s (nSeedPQ + nSeedT)) seed

/-- `concreteCGExpandSeed` fails if and only if `seed.length ≠ 32`. -/
@[simp, scoped grind =] theorem concreteCGExpandSeed_eq_none_iff {nSeedPQ nSeedT : ℕ}
    {seed : List Byte} :
    concreteCGExpandSeed nSeedPQ nSeedT seed = none ↔ seed.length ≠ 32 := by
  have hlen : (Keccak.shake256 seed (nSeedPQ + nSeedT)).length = nSeedPQ + nSeedT :=
    Keccak.length_shake256 seed (nSeedPQ + nSeedT)
  simp only [concreteCGExpandSeed, prgExpandSeedBytes_eq_none_iff, hlen, ne_eq, not_true_eq_false,
    or_false]

/-- Exact characterization of `concreteCGExpandSeed` on a 32-byte seed: splits
`Keccak.shake256 seed (nSeedPQ + nSeedT)` at offset `nSeedPQ`. -/
theorem concreteCGExpandSeed_of_length {nSeedPQ nSeedT : ℕ} {seed : List Byte}
    (hlen : seed.length = 32) :
    concreteCGExpandSeed nSeedPQ nSeedT seed =
      some ((Keccak.shake256 seed (nSeedPQ + nSeedT)).take nSeedPQ,
        (Keccak.shake256 seed (nSeedPQ + nSeedT)).drop nSeedPQ) := by
  have hout : (Keccak.shake256 seed (nSeedPQ + nSeedT)).length = nSeedPQ + nSeedT :=
    Keccak.length_shake256 seed (nSeedPQ + nSeedT)
  simp only [concreteCGExpandSeed, prgExpandSeedBytes, hlen, ↓reduceIte, splitBytes, hout]

/-- Shared-seed wire-byte KDF-oracle `CG` decapsulation wrapping `Frameworks.decapsByteOracle`
with `concreteCGExpandSeed` ([ConnollyBarnesGrubbs2026], PR `#130` Section 5.7). -/
@[expose] def concreteCGDecapsOracle {Elem Scalar : Type}
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes) (label : List Byte) (dk ctBytes : List Byte) :
    OracleComp (fun _ : List Byte => List Byte) (Option (List Byte)) :=
  decapsByteOracle pqSizes.nCT grpSizes.nElem
    (fun dk ct =>
      (expandDecapsKeyG kemPQ groupT (concreteCGExpandSeed pqSizes.nSeed grpSizes.nSeed) dk).bind
        fun sk => cgDecapsKDFInput kemPQ groupT encodeC2PRIBytes label sk ct)
    dk ctBytes

/-- Pure evaluation of `concreteCGDecapsOracle` under `kdf` coincides identically with
`cgByteKEM.decaps`. -/
theorem evalPure_concreteCGDecapsOracle {Elem Scalar : Type}
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes) (kdf : List Byte → List Byte) (label : List Byte)
    (sampleSeed : ProbComp (List Byte)) (dk ctBytes : List Byte) :
    OracleComp.evalPure kdf
        (concreteCGDecapsOracle kemPQ pqSizes groupT grpSizes label dk ctBytes) =
      (cgByteKEM kemPQ pqSizes groupT grpSizes 32
        (fun s => Keccak.shake256 s (pqSizes.nSeed + grpSizes.nSeed)) kdf label sampleSeed).decaps
          dk ctBytes :=
  evalPure_decapsByteOracle_cg kemPQ pqSizes groupT grpSizes 32
    (fun s => Keccak.shake256 s (pqSizes.nSeed + grpSizes.nSeed)) kdf label sampleSeed dk ctBytes

private theorem concreteCGDecapsOracle_reject_of_kdfInput_none {Elem Scalar : Type}
    {kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    {pqSizes : ComponentKEM.ByteSizes}
    {groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte)}
    {grpSizes : NominalGroup.Sizes} {label dk ctBytes : List Byte}
    (hnone :
      ((decodeHybridCiphertextBytes pqSizes.nCT grpSizes.nElem ctBytes).bind fun ct =>
        (expandDecapsKeyG kemPQ groupT (concreteCGExpandSeed pqSizes.nSeed grpSizes.nSeed) dk).bind
          fun sk => cgDecapsKDFInput kemPQ groupT encodeC2PRIBytes label sk ct) = none) :
    concreteCGDecapsOracle kemPQ pqSizes groupT grpSizes label dk ctBytes = pure none ∧
    (concreteCGDecapsOracle kemPQ pqSizes groupT grpSizes label dk ctBytes).IsQueryBounded 0 ∧
    (∀ kdf : List Byte → List Byte,
      OracleComp.evalPure kdf
        (concreteCGDecapsOracle kemPQ pqSizes groupT grpSizes label dk ctBytes) = none) := by
  refine ⟨by simp only [concreteCGDecapsOracle, decapsByteOracle, hnone, queryKDFOption_none],
    by simp only [concreteCGDecapsOracle, decapsByteOracle, hnone,
      isQueryBounded_zero_queryKDFOption_iff],
    fun kdf => by simp only [concreteCGDecapsOracle, decapsByteOracle, hnone,
      evalPure_queryKDFOption, Option.map_none]⟩

/-- Explicit rejection & zero KDF evaluation for `concreteCGDecapsOracle` on wrong hybrid
ciphertext length (`ctBytes.length ≠ pqSizes.nCT + grpSizes.nElem`). -/
theorem concreteCGDecapsOracle_reject_of_ct_length_ne {Elem Scalar : Type}
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes) (label dk : List Byte) {ctBytes : List Byte}
    (hne : ctBytes.length ≠ pqSizes.nCT + grpSizes.nElem) :
    concreteCGDecapsOracle kemPQ pqSizes groupT grpSizes label dk ctBytes = pure none ∧
    (concreteCGDecapsOracle kemPQ pqSizes groupT grpSizes label dk ctBytes).IsQueryBounded 0 ∧
    (∀ kdf : List Byte → List Byte,
      OracleComp.evalPure kdf
        (concreteCGDecapsOracle kemPQ pqSizes groupT grpSizes label dk ctBytes) = none) :=
  decapsByteOracle_reject_of_length_ne pqSizes.nCT grpSizes.nElem _ dk hne

/-- Explicit rejection & zero KDF evaluation for `concreteCGDecapsOracle` on wrong hybrid
decapsulation-key length (`dk.length ≠ 32`). -/
theorem concreteCGDecapsOracle_reject_of_dk_length_ne {Elem Scalar : Type}
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes) (label : List Byte) {dk : List Byte} (ctBytes : List Byte)
    (hne : dk.length ≠ 32) :
    concreteCGDecapsOracle kemPQ pqSizes groupT grpSizes label dk ctBytes = pure none ∧
    (concreteCGDecapsOracle kemPQ pqSizes groupT grpSizes label dk ctBytes).IsQueryBounded 0 ∧
    (∀ kdf : List Byte → List Byte,
      OracleComp.evalPure kdf
        (concreteCGDecapsOracle kemPQ pqSizes groupT grpSizes label dk ctBytes) = none) :=
  concreteCGDecapsOracle_reject_of_kdfInput_none <| by
    have hExp : expandDecapsKeyG kemPQ groupT
        (concreteCGExpandSeed pqSizes.nSeed grpSizes.nSeed) dk = none := by
      simp only [expandDecapsKeyG, concreteCGExpandSeed_eq_none_iff.mpr hne, Option.bind_none]
    cases decodeHybridCiphertextBytes pqSizes.nCT grpSizes.nElem ctBytes <;>
      simp only [Option.bind_none, Option.bind_some, hExp]

/-- Explicit rejection & zero KDF evaluation for `concreteCGDecapsOracle` whenever the traditional
ciphertext slice fails `groupT.deserializeElement` (for example, an invalid P-256 or P-384 SEC 1
point). -/
theorem concreteCGDecapsOracle_reject_of_deserialize_none {Elem Scalar : Type}
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes) (label dk ctPQ ctTrad : List Byte)
    (hPQ : ctPQ.length = pqSizes.nCT) (hTrad : ctTrad.length = grpSizes.nElem)
    (hdes : groupT.deserializeElement ctTrad = none) :
    concreteCGDecapsOracle kemPQ pqSizes groupT grpSizes label dk (ctPQ ++ ctTrad) = pure none ∧
    (concreteCGDecapsOracle kemPQ pqSizes groupT grpSizes label dk (ctPQ ++ ctTrad)).IsQueryBounded
      0 ∧
    (∀ kdf : List Byte → List Byte,
      OracleComp.evalPure kdf
        (concreteCGDecapsOracle kemPQ pqSizes groupT grpSizes label dk (ctPQ ++ ctTrad)) = none) :=
  concreteCGDecapsOracle_reject_of_kdfInput_none <| by
    have hdec : decodeHybridCiphertextBytes pqSizes.nCT grpSizes.nElem (ctPQ ++ ctTrad) =
        some ⟨ctPQ, ctTrad⟩ := decodeHybridCiphertextBytes_encode (ct := ⟨ctPQ, ctTrad⟩) hPQ hTrad
    rw [hdec, Option.bind_some]
    cases expandDecapsKeyG kemPQ groupT (concreteCGExpandSeed pqSizes.nSeed grpSizes.nSeed) dk with
    | none => rfl
    | some sk =>
      simp only [Option.bind_some, cgDecapsKDFInput, ugDecapsKDFInput, prepareDecapsG,
        NominalGroup.dhSharedSecret_of_deserialize_none groupT hdes]
      cases kemPQ.decaps sk.skPQ ctPQ <;> rfl

/-- Explicit rejection & zero KDF evaluation for `concreteCGDecapsOracle` whenever
`groupT.dhSharedSecret ctTrad sk.skTrad = none` (covering X25519 all-zero shared-secret rejection
per PR `#130` Section 4.2). -/
theorem concreteCGDecapsOracle_reject_of_dh_none {Elem Scalar : Type}
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes) (label dk ctPQ ctTrad : List Byte)
    (hPQ : ctPQ.length = pqSizes.nCT) (hTrad : ctTrad.length = grpSizes.nElem)
    (hdh : ∀ sk,
      expandDecapsKeyG kemPQ groupT (concreteCGExpandSeed pqSizes.nSeed grpSizes.nSeed) dk =
          some sk →
        groupT.dhSharedSecret ctTrad sk.skTrad = none) :
    concreteCGDecapsOracle kemPQ pqSizes groupT grpSizes label dk (ctPQ ++ ctTrad) = pure none ∧
    (concreteCGDecapsOracle kemPQ pqSizes groupT grpSizes label dk (ctPQ ++ ctTrad)).IsQueryBounded
      0 ∧
    (∀ kdf : List Byte → List Byte,
      OracleComp.evalPure kdf
        (concreteCGDecapsOracle kemPQ pqSizes groupT grpSizes label dk (ctPQ ++ ctTrad)) = none) :=
  concreteCGDecapsOracle_reject_of_kdfInput_none <| by
    have hdec : decodeHybridCiphertextBytes pqSizes.nCT grpSizes.nElem (ctPQ ++ ctTrad) =
        some ⟨ctPQ, ctTrad⟩ := decodeHybridCiphertextBytes_encode (ct := ⟨ctPQ, ctTrad⟩) hPQ hTrad
    rw [hdec, Option.bind_some]
    cases hExp : expandDecapsKeyG kemPQ groupT
        (concreteCGExpandSeed pqSizes.nSeed grpSizes.nSeed) dk with
    | none => rfl
    | some sk =>
      simp only [Option.bind_some, cgDecapsKDFInput, ugDecapsKDFInput, prepareDecapsG, hdh sk hExp]
      cases kemPQ.decaps sk.skPQ ctPQ <;> rfl

/-- Explicit encapsulation rejection for `cgByteKEM` on wrong hybrid encapsulation-key length. -/
private theorem cgByteKEM_encaps_eq_pure_none_of_length_ne {Elem Scalar : Type}
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes) (nSeedH : ℕ) (prg kdf : List Byte → List Byte)
    (label : List Byte) (sampleSeed : ProbComp (List Byte)) {ekBytes : List Byte}
    (hne : ekBytes.length ≠ pqSizes.nEK + grpSizes.nElem) :
    (cgByteKEM kemPQ pqSizes groupT grpSizes nSeedH prg kdf label sampleSeed).encaps ekBytes =
      pure none := by
  simp only [cgByteKEM, wrapWireByteKEM, decodeHybridPublicKeyBytes_eq_none_iff.mpr hne]

/-- Explicit encapsulation rejection for `cgByteKEM` when `kemPQ.encaps ekPQ = pure none` (for
example, a malformed ML-KEM encapsulation key failing the FIPS 203 Section 7.2 modulus check). -/
private theorem cgByteKEM_encaps_eval_eq_pure_none_of_pq_none {Elem Scalar : Type}
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes) (nSeedH : ℕ) (prg kdf : List Byte → List Byte)
    (label : List Byte) (sampleSeed : ProbComp (List Byte)) {ekPQ ekTrad : List Byte}
    (hPQ : ekPQ.length = pqSizes.nEK) (hTrad : ekTrad.length = grpSizes.nElem)
    (hpqNone : kemPQ.encaps ekPQ = pure none) :
    ProbComp.eval
      ((cgByteKEM kemPQ pqSizes groupT grpSizes nSeedH prg kdf label sampleSeed).encaps
        (ekPQ ++ ekTrad)) = PMF.pure none := by
  have hdec : decodeHybridPublicKeyBytes pqSizes.nEK grpSizes.nElem (ekPQ ++ ekTrad) =
      some ⟨ekPQ, ekTrad⟩ := decodeHybridPublicKeyBytes_encode (pk := ⟨ekPQ, ekTrad⟩) hPQ hTrad
  simp only [cgByteKEM, wrapWireByteKEM, hdec, cgComponentKEM, ugComponentKEM, ugEncaps,
    prepareEncapsG, hpqNone, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
    PMF.pure_bind, Function.comp_apply, Option.map_none]

/-- Explicit encapsulation rejection for `cgByteKEM` when `groupT.dhSharedSecret ekTrad skE = none`
for every derived ephemeral scalar `skE` (covering both invalid P-256/P-384 points and X25519
low-order/all-zero keys): encapsulation returns `none` with probability `1`. -/
private theorem cgByteKEM_encaps_eval_eq_pure_none_of_dh_none {Elem Scalar : Type}
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes) (nSeedH : ℕ) (prg kdf : List Byte → List Byte)
    (label : List Byte) (sampleSeed : ProbComp (List Byte)) {ekPQ ekTrad : List Byte}
    (hPQ : ekPQ.length = pqSizes.nEK) (hTrad : ekTrad.length = grpSizes.nElem)
    (hdh : ∀ seed skE, groupT.randomScalar seed = some skE →
      groupT.dhSharedSecret ekTrad skE = none) :
    ProbComp.eval
      ((cgByteKEM kemPQ pqSizes groupT grpSizes nSeedH prg kdf label sampleSeed).encaps
        (ekPQ ++ ekTrad)) = PMF.pure none := by
  have hdec : decodeHybridPublicKeyBytes pqSizes.nEK grpSizes.nElem (ekPQ ++ ekTrad) =
      some ⟨ekPQ, ekTrad⟩ := decodeHybridPublicKeyBytes_encode (pk := ⟨ekPQ, ekTrad⟩) hPQ hTrad
  have hprep : ProbComp.eval (prepareEncapsG kemPQ groupT ⟨ekPQ, ekTrad⟩) = PMF.pure none := by
    simp only [prepareEncapsG, ProbComp.eval_bind]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun pqOut _ => ?_).trans
      (PMF.bind_const _ _)
    cases pqOut with
    | none => simp only [ProbComp.eval_pure]
    | some pq =>
      simp only [ProbComp.eval_bind]
      refine (Probability.PMF.bind_congr_on_support _ _ _ fun seed _ => ?_).trans
        (PMF.bind_const _ _)
      cases hrand : groupT.randomScalar seed with
      | none => simp only [ProbComp.eval_pure]
      | some skE => simp only [hdh seed skE hrand, ProbComp.eval_pure]
  simp only [cgByteKEM, wrapWireByteKEM, hdec, cgComponentKEM, ugComponentKEM, ugEncaps,
    ProbComp.eval_map, hprep, PMF.map, PMF.pure_bind, Function.comp_apply, Option.map_none]

/-- Explicit encapsulation rejection for `cgByteKEM` when `groupT.deserializeElement ekTrad = none`
(for example, an invalid P-256 or P-384 SEC 1 public key): encapsulation returns `none` with
probability `1`. -/
private theorem cgByteKEM_encaps_eval_eq_pure_none_of_deserialize_none {Elem Scalar : Type}
    (kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (pqSizes : ComponentKEM.ByteSizes)
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes) (nSeedH : ℕ) (prg kdf : List Byte → List Byte)
    (label : List Byte) (sampleSeed : ProbComp (List Byte)) {ekPQ ekTrad : List Byte}
    (hPQ : ekPQ.length = pqSizes.nEK) (hTrad : ekTrad.length = grpSizes.nElem)
    (hdes : groupT.deserializeElement ekTrad = none) :
    ProbComp.eval
      ((cgByteKEM kemPQ pqSizes groupT grpSizes nSeedH prg kdf label sampleSeed).encaps
        (ekPQ ++ ekTrad)) = PMF.pure none :=
  cgByteKEM_encaps_eval_eq_pure_none_of_dh_none kemPQ pqSizes groupT grpSizes nSeedH prg kdf label
    sampleSeed hPQ hTrad fun _ skE _ =>
      NominalGroup.dhSharedSecret_of_deserialize_none groupT hdes skE

/-- Pointwise exact key derivation, encapsulation support, and decapsulation for any ML-KEM +
nominal-group `cgByteKEM` instantiation given exact post-quantum outputs `(ekPQ, ctPQ, ssPQ)`. -/
theorem cgByteKEM_mlkem_decaps_encaps_of_pq {P : Params} {h : P.IsStandard}
    (O : MLKEMByteOracles P h) {Elem Scalar : Type}
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes) (nSeedH : ℕ) (prg kdf : List Byte → List Byte)
    (label : List Byte) (sampleSeed : ProbComp (List Byte))
    (hL : groupT.Lawful) (hGrpWF : groupT.ByteWellFormed grpSizes)
    {seed : List Byte} {pqSeed : MLKEMSeed} {seedT : List Byte} {dkT : Scalar}
    (hprg : prgExpandSeedBytes nSeedH 64 grpSizes.nSeed prg seed =
      some (encodeMLKEMSeed pqSeed, seedT))
    (hrandT : groupT.randomScalar seedT = some dkT)
    (m : Seed32) {seedE : List Byte} {skE : Scalar}
    (hseedE : seedE ∈ (ProbComp.eval groupT.sampleSeed).support)
    (hrandE : groupT.randomScalar seedE = some skE)
    {ekPQ ctPQ ssPQ : List Byte}
    (hekPQ : (mlkemKeyGenInternal O pqSeed).1 = ekPQ)
    (hencPQ : mlkemEncapsInternal O ekPQ m = some (ctPQ, ssPQ))
    (hdecPQ : mlkemDecaps O (encodeMLKEMSeed pqSeed) ctPQ = some ssPQ)
    {ssT : List Byte} (hdhEnc : groupT.dhSharedSecret (groupT.publicKey dkT) skE = some ssT) :
    let kem := cgByteKEM (mlkemByteComponentKEM O) (mlkemByteSizes P h) groupT grpSizes nSeedH prg
      kdf label sampleSeed
    let ekT := groupT.publicKey dkT
    let ctT := groupT.publicKey skE
    let ssBytes := kdf (encodeC2PRIBytes ⟨ssPQ, ssT, ctT, ekT, label⟩)
    kem.deriveKeyPair seed = some (ekPQ ++ ekT, seed) ∧
      some (ctPQ ++ ctT, ssBytes) ∈ (ProbComp.eval (kem.encaps (ekPQ ++ ekT))).support ∧
      kem.decaps seed (ctPQ ++ ctT) = some ssBytes := by
  dsimp only
  set ekT := groupT.publicKey dkT
  set ctT := groupT.publicKey skE
  have hdkValid : groupT.validScalar dkT := hL.randomScalar_valid seedT dkT hrandT
  have hskEValid : groupT.validScalar skE := hL.randomScalar_valid seedE skE hrandE
  have hExp : expandDecapsKeyG (mlkemByteComponentKEM O) groupT
      (prgExpandSeedBytes nSeedH 64 grpSizes.nSeed prg) seed =
      some ⟨encodeMLKEMSeed pqSeed, dkT, ekPQ, ekT⟩ := by
    simp only [expandDecapsKeyG, hprg, Option.bind_some, mlkemByteComponentKEM, mlkemDeriveKeyPair,
      decodeMLKEMSeed_encode, Option.map_some, NominalGroup.deriveKeyPair, hrandT, hekPQ, ekT]
  have hdhDec : groupT.dhSharedSecret ctT dkT = some ssT :=
    (hL.dhSharedSecret_publicKey_comm hdkValid hskEValid).symm ▸ hdhEnc
  have hekPQLen : ekPQ.length = (mlkemByteSizes P h).nEK := by
    rw [← hekPQ]
    exact length_mlkemKeyGenInternal_fst O pqSeed
  have hctPQLen : ctPQ.length = ciphertextByteLength P h :=
    ((mlkemByteComponentKEM_byteWellFormed O).decaps_lengths _ _ _ hdecPQ).2.1
  have hdecEK : decodeHybridPublicKeyBytes (mlkemByteSizes P h).nEK grpSizes.nElem (ekPQ ++ ekT) =
      some ⟨ekPQ, ekT⟩ :=
    decodeHybridPublicKeyBytes_encode (pk := ⟨ekPQ, ekT⟩) hekPQLen
      (hGrpWF.length_publicKey hL hdkValid)
  have hdecCT : decodeHybridCiphertextBytes (ciphertextByteLength P h) grpSizes.nElem
      (ctPQ ++ ctT) = some ⟨ctPQ, ctT⟩ := by
    simpa only [encodeHybridCiphertextBytes] using
      decodeHybridCiphertextBytes_encode (ct := ⟨ctPQ, ctT⟩) hctPQLen
        (hGrpWF.length_publicKey hL hskEValid)
  have hpqSupp : some (ctPQ, ssPQ) ∈
      (ProbComp.eval ((mlkemByteComponentKEM O).encaps ekPQ)).support := by
    simp only [mlkemEncapsInternal, Option.map_eq_some_iff] at hencPQ
    obtain ⟨ek, hdec, hpair⟩ := hencPQ
    simp only [mlkemByteComponentKEM, mlkemEncaps, hdec, ProbComp.eval_map, ProbComp.eval_uniform,
      PMF.mem_support_map_iff]
    refine ⟨m, ?_, congrArg some hpair⟩
    rw [PMF.mem_support_iff, PMF.uniformOfFintype_apply]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  refine ⟨by simp only [cgByteKEM, wrapWireByteKEM, (length_of_prgExpandSeedBytes_eq_some hprg).1,
      ↓reduceIte, cgComponentKEM, ugComponentKEM, mlkemByteSizes, hExp, Option.map_some,
      HybridSecretKey.publicKey, encodeHybridPublicKeyBytes], ?_, ?_⟩
  · simp only [cgByteKEM, wrapWireByteKEM, hdecEK, cgComponentKEM, ugComponentKEM, ugEncaps,
      ProbComp.eval_map, PMF.mem_support_map_iff]
    refine ⟨some (⟨ctPQ, ctT⟩, kdf (encodeC2PRIBytes ⟨ssPQ, ssT, ctT, ekT, label⟩)),
      ⟨some ⟨ssPQ, ssT, ctPQ, ctT⟩, ?_, rfl⟩, rfl⟩
    simp only [prepareEncapsG, ProbComp.eval_bind, PMF.mem_support_bind_iff]
    refine ⟨some (ctPQ, ssPQ), hpqSupp, ?_⟩
    simp only [ProbComp.eval_bind, PMF.mem_support_bind_iff]
    refine ⟨seedE, hseedE, ?_⟩
    simp only [hrandE]
    rw [show groupT.dhSharedSecret ekT skE = some ssT from hdhEnc, ProbComp.eval_pure,
      PMF.mem_support_pure_iff]
  · dsimp only [cgByteKEM, wrapWireByteKEM, cgComponentKEM, ugComponentKEM, mlkemByteSizes]
    rw [ite_eq_left (length_of_prgExpandSeedBytes_eq_some hprg).1, hdecCT, Option.bind_some, hExp]
    simp only [Option.map_some, Option.bind_some, ugDecapsExpanded, ugDecapsExpandedOracle,
      evalPure_queryKDFOption, ugDecapsKDFInput, prepareDecapsG, mlkemByteComponentKEM, hdecPQ,
      hdhDec, QSFInput.toC2PRIInput]

/-- Pointwise bounded-noise exact decapsulation-of-encapsulation correctness for any ML-KEM +
nominal-group `cgByteKEM` instantiation at a single concrete tuple `(seed, m, seedE)`. -/
private theorem cgByteKEM_mlkem_decaps_encaps_of_noise_le {P : Params} {h : P.IsStandard}
    (O : MLKEMByteOracles P h) {Elem Scalar : Type}
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte))
    (grpSizes : NominalGroup.Sizes) (nSeedH : ℕ) (prg kdf : List Byte → List Byte)
    (label : List Byte) (sampleSeed : ProbComp (List Byte))
    (hL : groupT.Lawful) (hGrpWF : groupT.ByteWellFormed grpSizes)
    {seed : List Byte} {pqSeed : MLKEMSeed} {seedT : List Byte} {dkT : Scalar}
    (hprg : prgExpandSeedBytes nSeedH 64 grpSizes.nSeed prg seed =
      some (encodeMLKEMSeed pqSeed, seedT))
    (hrandT : groupT.randomScalar seedT = some dkT)
    (m : Seed32) {seedE : List Byte} {skE : Scalar}
    (hseedE : seedE ∈ (ProbComp.eval groupT.sampleSeed).support)
    (hrandE : groupT.randomScalar seedE = some skE)
    {B : ℕ} (hB : 4 * B + 2 < P.q)
    (hnoise :
      let (rho, sigma) := O.expandKeySeed pqSeed.d
      let A := O.expandMatrix rho
      let (s, e) := O.expandKeyNoise sigma
      let ekPQ := (mlkemKeyGenInternal O pqSeed).1
      let (_, coins) := O.deriveKeyCoins m (O.hashEK ekPQ)
      let (r, e1, e2) := O.expandEncNoise coins
      ∀ i, (decryptionNoise P A s e r e1 e2 (seed32ToMsgBits h m) i).valMinAbs.natAbs ≤ B) :
    let kem := cgByteKEM (mlkemByteComponentKEM O) (mlkemByteSizes P h) groupT grpSizes nSeedH prg
      kdf label sampleSeed
    let ekPQ := (mlkemKeyGenInternal O pqSeed).1
    let ekBytes := ekPQ ++ groupT.publicKey dkT
    let derived := O.deriveKeyCoins m (O.hashEK ekPQ)
    let ctPQ := encodeCiphertextBytes h
      (encrypt P (mlkemKeyGenInternal O pqSeed).2.pk (seed32ToMsgBits h m)
        (O.expandEncNoise derived.2))
    let ctBytes := ctPQ ++ groupT.publicKey skE
    kem.deriveKeyPair seed = some (ekBytes, seed) ∧
      ∃ ssBytes : List Byte,
        some (ctBytes, ssBytes) ∈ (ProbComp.eval (kem.encaps ekBytes)).support ∧
        kem.decaps seed ctBytes = some ssBytes := by
  have hdkValid : groupT.validScalar dkT := hL.randomScalar_valid seedT dkT hrandT
  have hskEValid : groupT.validScalar skE := hL.randomScalar_valid seedE skE hrandE
  obtain ⟨ssT, hdhEnc⟩ :=
    Option.isSome_iff_exists.mp (hL.dhSharedSecret_publicKey_isSome hdkValid hskEValid)
  obtain ⟨hencPQ, hdecPQ⟩ := mlkemDecaps_encapsInternal_of_noise_le O pqSeed m hB hnoise
  have hres := cgByteKEM_mlkem_decaps_encaps_of_pq O groupT grpSizes nSeedH prg kdf label sampleSeed
    hL hGrpWF hprg hrandT m hseedE hrandE rfl hencPQ hdecPQ hdhEnc
  exact ⟨hres.1, _, hres.2.1, hres.2.2⟩

/-- `sampleUniformBytes n` and `FixedBytes.sampleList n` induce the exact same probability
distribution on `n`-byte lists. -/
private theorem eval_sampleUniformBytes_eq_sampleList (n : ℕ) :
    ProbComp.eval (sampleUniformBytes n) = ProbComp.eval (FixedBytes.sampleList n) := by
  simp only [sampleUniformBytes, FixedBytes.eval_sampleList, ProbComp.eval_map,
    ProbComp.eval_uniform]

/-- `mlkemByteComponentKEM O` satisfies exact `DeriveKeyPairDistEq` on `FixedBytes.sampleList 64`.
-/
private theorem mlkemByteComponentKEM_deriveKeyPairDistEq_sampleList {P : Params} {h : P.IsStandard}
    (O : MLKEMByteOracles P h) :
    DeriveKeyPairDistEq (mlkemByteComponentKEM O) (FixedBytes.sampleList 64) := by
  have heq : ProbComp.eval (mlkemDeriveKeyPair O <$> FixedBytes.sampleList 64) =
      ProbComp.eval (mlkemDeriveKeyPair O <$> sampleUniformBytes 64) := by
    simp only [ProbComp.eval_map, eval_sampleUniformBytes_eq_sampleList]
  exact heq.trans (mlkemByteComponentKEM_deriveKeyPairDistEq O)

/-- When `kemPQ.deriveKeyPair` never fails on `sampleSeed₁`, the post-PRG hybrid expanded-key
failure probability equals `groupT.randomScalar`'s failure probability on `sampleSeed₂`. -/
private theorem eval_expandedKeyDistG_none_eq
    {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
    (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    (hPQ : ∀ s₁ ∈ (ProbComp.eval sampleSeed₁).support, (kemPQ.deriveKeyPair s₁).isSome) :
    ProbComp.eval (expandedKeyDistG kemPQ groupT some
        (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return (s₁, s₂))) none =
      ProbComp.eval (groupT.randomScalar <$> sampleSeed₂) none := by
  have hisNone : ∀ {α : Type} (μ : PMF (Option α)), (μ.map Option.isNone) true = μ none := by
    intro α μ
    rw [PMF.map_apply]
    refine (tsum_eq_single none fun x hx => ?_).trans ?_
    · cases x with
      | none => exact absurd rfl hx
      | some _ => simp only [Option.isNone_some, Bool.true_eq_false, ↓reduceIte]
    · simp only [Option.isNone_none, ↓reduceIte]
  have hmap :
      (ProbComp.eval (expandedKeyDistG kemPQ groupT some
        (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return (s₁, s₂)))).map Option.isNone =
      (ProbComp.eval (groupT.randomScalar <$> sampleSeed₂)).map Option.isNone := by
    simp only [expandedKeyDistG, expandDecapsKeyG, NominalGroup.deriveKeyPair, ProbComp.eval_map,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind,
      Function.comp_apply, Option.bind_some]
    refine (Probability.PMF.bind_congr_on_support _ _ _ fun s₁ hs₁ => ?_).trans
      (PMF.bind_const _ _)
    obtain ⟨pq, hpq⟩ := Option.isSome_iff_exists.mp (hPQ s₁ hs₁)
    refine Probability.PMF.bind_congr_on_support _ _ _ fun s₂ _ => ?_
    rw [hpq, Option.bind_some]
    cases groupT.randomScalar s₂ <;> rfl
  calc ProbComp.eval (expandedKeyDistG kemPQ groupT some
          (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return (s₁, s₂))) none
      = ((ProbComp.eval (expandedKeyDistG kemPQ groupT some
          (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return (s₁, s₂)))).map
            Option.isNone) true := (hisNone _).symm
    _ = ((ProbComp.eval (groupT.randomScalar <$> sampleSeed₂)).map Option.isNone) true :=
          congrArg (fun p => p true) hmap
    _ = ProbComp.eval (groupT.randomScalar <$> sampleSeed₂) none := hisNone _

/-- `mlkemByteComponentKEM.deriveKeyPair` succeeds on every 64-byte seed in
`FixedBytes.sampleList 64`. -/
private theorem mlkemByteComponentKEM_deriveKeyPair_isSome_sampleList {P : Params}
    {h : P.IsStandard} (O : MLKEMByteOracles P h) {s₁ : List Byte}
    (hs₁ : s₁ ∈ (ProbComp.eval (FixedBytes.sampleList 64)).support) :
    ((mlkemByteComponentKEM O).deriveKeyPair s₁).isSome := by
  have hlen : s₁.length = 64 := by
    rw [← eval_sampleUniformBytes_eq_sampleList] at hs₁
    exact length_of_mem_support_sampleUniformBytes hs₁
  exact Option.ne_none_iff_isSome.mp ((mlkemDeriveKeyPair_eq_none_iff O).not.mpr (not_not.mpr hlen))

/-- Concrete post-PRG shared-seed statistical-distance bound for any standard ML-KEM byte adapter
paired with a nominal group whose `randomScalar` is within `εGrp` of uniform nonzero scalars. -/
private theorem closeTo_mlkem_expandedKeyDist {P : Params} {h : P.IsStandard}
    (O : MLKEMByteOracles P h) {Elem Scalar : Type}
    (groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte)) {εGrp : ℝ≥0}
    (hGrp : CloseTo (ProbComp.eval (groupT.randomScalar <$> groupT.sampleSeed))
      (ProbComp.eval (some <$> groupT.sampleScalar)) εGrp) :
    CloseTo
      (ProbComp.eval (expandedKeyDistG (mlkemByteComponentKEM O) groupT some
        (do
          let s₁ ← FixedBytes.sampleList 64
          let s₂ ← groupT.sampleSeed
          return (s₁, s₂))))
      (ProbComp.eval ((fun p? => p?.map Prod.snd) <$>
        generateExpandedKeyPairG (mlkemByteComponentKEM O) groupT))
      εGrp := by
  simpa only [zero_add] using
    closeTo_expandedKeyDistG (mlkemByteComponentKEM O) groupT
      (FixedBytes.sampleList 64) groupT.sampleSeed (εPQ := 0) (εGrp := εGrp)
      (closeTo_zero_iff.mpr (mlkemByteComponentKEM_deriveKeyPairDistEq_sampleList O))
      hGrp

/-! ### Section 1: Concrete `MLKEM768-P256` Instantiation (§4.1) -/

/-- Exact CFRG Section 4.1 wire sizes for `MLKEM768-P256`:
`Nseed = 32`, `Nek = 1249`, `Ndk = 32`, `Nct = 1153`, `Nss = 32`. -/
@[expose] def mlkem768P256Sizes : ComponentKEM.ByteSizes := ⟨32, 1249, 32, 1153, 32⟩

/-- `SHAKE256` seed expansion for `MLKEM768-P256`: `32`-byte hybrid seed to `(64, 128)`-byte
component seeds (`192` bytes total; [ConnollyBarnes2026], Sections 3.1.1, 3.2.1, 3.3.1, 4.1). -/
@[expose] def mlkem768P256ExpandSeed : List Byte → Option (List Byte × List Byte) :=
  concreteCGExpandSeed 64 128

/-- Concrete `MLKEM768-P256` hybrid KEM ([ConnollyBarnes2026], Section 4.1) instantiating
`Frameworks.cgByteKEM` with `mlkem768ComponentKEM` (applying FIPS 203 `NTT`/`NTT⁻¹` at the wire
boundary; pass coefficient-domain `expandMatrix` modeling `NTT⁻¹(SampleNTT(ρ))`, e.g.
`matrixFromSeedPrefix 840 mlkem768 mlkem768_isStandard`), `p256NominalGroup`,
`Keccak.shake256 · 192`, `Keccak.sha3256`, `mlkem768P256Label`, and uniform 32-byte hybrid seeds.
-/
@[expose] noncomputable def mlkem768P256KEM
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) :
    ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) :=
  cgByteKEM (mlkem768ComponentKEM expandMatrix) mlkem768ByteSizes p256NominalGroup p256Sizes 32
    (fun s => Keccak.shake256 s 192) Keccak.sha3256 mlkem768P256Label (FixedBytes.sampleList 32)

/-- KDF-oracle wire decapsulation for `MLKEM768-P256` (tied to `mlkem768P256KEM.decaps` via
`evalPure_mlkem768P256DecapsOracle`). -/
@[expose] noncomputable def mlkem768P256DecapsOracle
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) (dk ctBytes : List Byte) :
    OracleComp (fun _ : List Byte => List Byte) (Option (List Byte)) :=
  concreteCGDecapsOracle (mlkem768ComponentKEM expandMatrix) mlkem768ByteSizes p256NominalGroup
    p256Sizes mlkem768P256Label dk ctBytes

/-- Pure evaluation of `mlkem768P256DecapsOracle` under `Keccak.sha3256` equals
`(mlkem768P256KEM expandMatrix).decaps`. -/
theorem evalPure_mlkem768P256DecapsOracle
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) (dk ctBytes : List Byte) :
    OracleComp.evalPure Keccak.sha3256 (mlkem768P256DecapsOracle expandMatrix dk ctBytes) =
      (mlkem768P256KEM expandMatrix).decaps dk ctBytes :=
  evalPure_concreteCGDecapsOracle _ mlkem768ByteSizes p256NominalGroup p256Sizes Keccak.sha3256
    mlkem768P256Label (FixedBytes.sampleList 32) dk ctBytes

/-- **Unconditional wire-size well-formedness for `MLKEM768-P256`**: `Nseed = 32`, `Nek = 1249`,
`Ndk = 32`, `Nct = 1153`, `Nss = 32` ([ConnollyBarnes2026], Section 4.1). -/
theorem mlkem768P256KEM_byteWellFormed
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) :
    (mlkem768P256KEM expandMatrix).ByteWellFormed mlkem768P256Sizes :=
  cgByteKEM_byteWellFormed 32 32 (fun s => Keccak.shake256 s 192) Keccak.sha3256 mlkem768P256Label
    (FixedBytes.sampleList 32) (mlkem768ComponentKEM_byteWellFormed expandMatrix)
    p256NominalGroup_lawful p256NominalGroup_byteWellFormed Keccak.length_sha3256

/-- **Pointwise bounded-noise exact decapsulation correctness for `MLKEM768-P256`**: for any
concrete 32-byte hybrid seed `seed`, ML-KEM message `m`, and 128-byte ephemeral P-256 seed `seedE`
whose traditional scalars succeed and whose ML-KEM-768 decryption noise obeys `4 * B + 2 < 3329`,
key derivation succeeds and decapsulation recovers the exact encapsulated shared secret. -/
theorem mlkem768P256KEM_decaps_encaps_of_noise_le
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q))
    {seed : List Byte} {pqSeed : MLKEMSeed} {seedT : List Byte} {dkT : ZMod P256.p256N}
    (hprg : mlkem768P256ExpandSeed seed = some (encodeMLKEMSeed pqSeed, seedT))
    (hrandT : p256NominalGroup.randomScalar seedT = some dkT)
    (m : Seed32) {seedE : List Byte} {skE : ZMod P256.p256N}
    (hrandE : p256NominalGroup.randomScalar seedE = some skE)
    {B : ℕ} (hB : 4 * B + 2 < mlkem768.q)
    (hnoise :
      let O := fipsMLKEMByteOracles mlkem768 mlkem768_isStandard expandMatrix
      let (rho, sigma) := O.expandKeySeed pqSeed.d
      let A := O.expandMatrix rho
      let (s, e) := O.expandKeyNoise sigma
      let ekPQ := (mlkemKeyGenInternal O pqSeed).1
      let (_, coins) := O.deriveKeyCoins m (O.hashEK ekPQ)
      let (r, e1, e2) := O.expandEncNoise coins
      ∀ i, (decryptionNoise mlkem768 A s e r e1 e2
        (seed32ToMsgBits mlkem768_isStandard m) i).valMinAbs.natAbs ≤ B) :
    let O := fipsMLKEMByteOracles mlkem768 mlkem768_isStandard expandMatrix
    let ekPQ := (mlkemKeyGenInternal O pqSeed).1
    let ekBytes := ekPQ ++ p256NominalGroup.publicKey dkT
    let derived := O.deriveKeyCoins m (O.hashEK ekPQ)
    let ctPQ := encodeCiphertextBytes mlkem768_isStandard
      (encrypt mlkem768 (mlkemKeyGenInternal O pqSeed).2.pk
        (seed32ToMsgBits mlkem768_isStandard m) (O.expandEncNoise derived.2))
    let ctBytes := ctPQ ++ p256NominalGroup.publicKey skE
    (mlkem768P256KEM expandMatrix).deriveKeyPair seed = some (ekBytes, seed) ∧
      ∃ ssBytes : List Byte,
        some (ctBytes, ssBytes) ∈
          (ProbComp.eval ((mlkem768P256KEM expandMatrix).encaps ekBytes)).support ∧
        (mlkem768P256KEM expandMatrix).decaps seed ctBytes = some ssBytes := by
  dsimp only [mlkem768P256KEM, mlkem768ComponentKEM]
  rw [← mlkemByteSizes_mlkem768 mlkem768_isStandard]
  exact cgByteKEM_mlkem_decaps_encaps_of_noise_le
    (fipsMLKEMByteOracles mlkem768 mlkem768_isStandard expandMatrix) p256NominalGroup p256Sizes 32
    (fun s => Keccak.shake256 s 192) Keccak.sha3256 mlkem768P256Label (FixedBytes.sampleList 32)
    p256NominalGroup_lawful p256NominalGroup_byteWellFormed hprg hrandT m
    (FixedBytes.mem_support_sampleList_iff.mpr
      (p256NominalGroup_byteWellFormed.length_of_randomScalar_eq_some seedE skE hrandE))
    hrandE hB hnoise

/-- Explicit rejection & zero KDF evaluation for `MLKEM768-P256` on wrong ciphertext length
(`≠ 1153`). -/
theorem mlkem768P256DecapsOracle_reject_of_ct_length_ne
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) (dk : List Byte) {ctBytes : List Byte}
    (hne : ctBytes.length ≠ 1153) :
    mlkem768P256DecapsOracle expandMatrix dk ctBytes = pure none ∧
    (mlkem768P256DecapsOracle expandMatrix dk ctBytes).IsQueryBounded 0 ∧
    (∀ kdf : List Byte → List Byte,
      OracleComp.evalPure kdf (mlkem768P256DecapsOracle expandMatrix dk ctBytes) = none) :=
  concreteCGDecapsOracle_reject_of_ct_length_ne _ mlkem768ByteSizes p256NominalGroup p256Sizes
    mlkem768P256Label dk hne

/-- Explicit rejection & zero KDF evaluation for `MLKEM768-P256` on an invalid 65-byte P-256 point
in the ciphertext (`deserializeP256Element ctTrad = none`). -/
theorem mlkem768P256DecapsOracle_reject_of_invalid_point
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) (dk ctPQ ctTrad : List Byte)
    (hPQ : ctPQ.length = 1088) (hTrad : ctTrad.length = 65)
    (hbad : deserializeP256Element ctTrad = none) :
    mlkem768P256DecapsOracle expandMatrix dk (ctPQ ++ ctTrad) = pure none ∧
    (mlkem768P256DecapsOracle expandMatrix dk (ctPQ ++ ctTrad)).IsQueryBounded 0 ∧
    (∀ kdf : List Byte → List Byte,
      OracleComp.evalPure kdf (mlkem768P256DecapsOracle expandMatrix dk (ctPQ ++ ctTrad)) = none) :=
  concreteCGDecapsOracle_reject_of_deserialize_none _ mlkem768ByteSizes p256NominalGroup p256Sizes
    mlkem768P256Label dk ctPQ ctTrad hPQ hTrad hbad

/-- Explicit encapsulation rejection for `MLKEM768-P256` on a malformed ML-KEM-768 encapsulation key
violating FIPS 203 Section 7.2 (`rawCoefficient ≥ 3329`). -/
theorem mlkem768P256KEM_encaps_reject_of_malformed_mlkem_ek
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) {ekPQ ekTrad : List Byte}
    (hPQ : ekPQ.length = 1184) (hTrad : ekTrad.length = 65)
    {i : Fin mlkem768.k} {j : Fin 256}
    (hge : 3329 ≤ rawCoefficient width12
      (ekPolySlice mlkem768_isStandard (FixedBytes.ofListExact ekPQ hPQ) i) j) :
    ProbComp.eval ((mlkem768P256KEM expandMatrix).encaps (ekPQ ++ ekTrad)) = PMF.pure none :=
  cgByteKEM_encaps_eval_eq_pure_none_of_pq_none _ mlkem768ByteSizes p256NominalGroup p256Sizes 32
    (fun s => Keccak.shake256 s 192) Keccak.sha3256 mlkem768P256Label (FixedBytes.sampleList 32)
    hPQ hTrad (mlkemEncaps_eq_pure_none_of_raw_ge _ hPQ hge)

/-- Explicit encapsulation rejection for `MLKEM768-P256` on an invalid 65-byte P-256 public key
(`deserializeP256Element ekTrad = none`). -/
theorem mlkem768P256KEM_encaps_reject_of_invalid_point
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) {ekPQ ekTrad : List Byte}
    (hPQ : ekPQ.length = 1184) (hTrad : ekTrad.length = 65)
    (hbad : deserializeP256Element ekTrad = none) :
    ProbComp.eval ((mlkem768P256KEM expandMatrix).encaps (ekPQ ++ ekTrad)) = PMF.pure none :=
  cgByteKEM_encaps_eval_eq_pure_none_of_deserialize_none _ mlkem768ByteSizes p256NominalGroup
    p256Sizes 32 (fun s => Keccak.shake256 s 192) Keccak.sha3256 mlkem768P256Label
    (FixedBytes.sampleList 32) hPQ hTrad hbad

/-- **Concrete post-PRG shared-seed statistical-distance bound for `MLKEM768-P256`**
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.4.1; [ConnollyBarnes2026], Section 3.1.1):
after the `SHAKE256` PRG hop replaces the 32-byte seed with independent `(64, 128)`-byte seeds,
expanded key derivation is within `2 ^ (-128)` statistical distance of independent expanded key
generation (`εPQ = 0`, `εGrp = 2 ^ (-128)`). -/
theorem closeTo_mlkem768P256_expandedKeyDist
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) :
    CloseTo
      (ProbComp.eval (expandedKeyDistG (mlkem768ComponentKEM expandMatrix) p256NominalGroup some
        (do
          let s₁ ← FixedBytes.sampleList 64
          let s₂ ← p256NominalGroup.sampleSeed
          return (s₁, s₂))))
      (ProbComp.eval ((fun p? => p?.map Prod.snd) <$>
        generateExpandedKeyPairG (mlkem768ComponentKEM expandMatrix) p256NominalGroup))
      (((2 : ℝ≥0) ^ 128)⁻¹ : ℝ≥0) :=
  closeTo_mlkem_expandedKeyDist _ p256NominalGroup closeTo_randomScalarP256

/-- **Strict post-PRG key-derivation failure probability bound for `MLKEM768-P256`**:
`Pr[expandedKeyDistG = none] < 2 ^ (-128)`, inherited directly from
`randomScalarP256_failure_prob_lt` ([ConnollyBarnes2026], Section 3.1.1). -/
theorem mlkem768P256_expandedKeyDist_none_lt
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) :
    ((ProbComp.eval (expandedKeyDistG (mlkem768ComponentKEM expandMatrix) p256NominalGroup some
        (do
          let s₁ ← FixedBytes.sampleList 64
          let s₂ ← p256NominalGroup.sampleSeed
          return (s₁, s₂)))) none).toNNReal <
      (((2 : ℝ≥0) ^ 128)⁻¹ : ℝ≥0) := by
  rw [eval_expandedKeyDistG_none_eq (mlkem768ComponentKEM expandMatrix) p256NominalGroup
    (FixedBytes.sampleList 64) p256NominalGroup.sampleSeed fun _ hs₁ =>
      mlkemByteComponentKEM_deriveKeyPair_isSome_sampleList
        (fipsMLKEMByteOracles mlkem768 mlkem768_isStandard expandMatrix) hs₁]
  dsimp only [p256NominalGroup]
  exact randomScalarP256_failure_prob_lt

/-- Concrete post-PRG distinguishing-advantage bound (`≤ 2 ^ (-128)`) for `MLKEM768-P256` against
every Boolean distinguisher `D` on expanded hybrid secret keys. -/
theorem abs_distinguish_mlkem768P256_expandedKeyDist_le
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q))
    (D : Option (HybridSecretKey (List Byte) (ZMod P256.p256N) (List Byte) (List Byte)) →
      ProbComp Bool) :
    |Pr[(expandedKeyDistG (mlkem768ComponentKEM expandMatrix) p256NominalGroup some
          (do
            let s₁ ← FixedBytes.sampleList 64
            let s₂ ← p256NominalGroup.sampleSeed
            return (s₁, s₂))) >>= D] -
      Pr[(((fun p? => p?.map Prod.snd) <$>
          generateExpandedKeyPairG (mlkem768ComponentKEM expandMatrix) p256NominalGroup)) >>= D]| ≤
        (((2 : ℝ) ^ 128)⁻¹ : ℝ) := by
  rw [← Experiment.coe_advantage]
  simpa only [Experiment.advantage, ProbComp.eval_bind, NNReal.coe_inv, NNReal.coe_pow,
    NNReal.coe_ofNat] using NNReal.coe_le_coe.mpr
      (Game.advantage_bind_le_of_closeTo (closeTo_mlkem768P256_expandedKeyDist expandMatrix)
        (fun k => ProbComp.eval (D k)))

/-! ### Section 2: Concrete `MLKEM768-X25519` (`CG` X-Wing) Instantiation (§4.2) -/

/-- Exact CFRG Section 4.2 wire sizes for `MLKEM768-X25519`:
`Nseed = 32`, `Nek = 1216`, `Ndk = 32`, `Nct = 1120`, `Nss = 32`. -/
@[expose] def mlkem768X25519Sizes : ComponentKEM.ByteSizes := ⟨32, 1216, 32, 1120, 32⟩

/-- `SHAKE256` seed expansion for `MLKEM768-X25519`: `32`-byte hybrid seed to `(64, 32)`-byte
component seeds (`96` bytes total; [ConnollyBarnes2026], Sections 3.1.2, 3.2.1, 3.3.1, 4.2). -/
@[expose] def mlkem768X25519ExpandSeed : List Byte → Option (List Byte × List Byte) :=
  concreteCGExpandSeed 64 32

/-- Concrete `MLKEM768-X25519` (`CG` X-Wing) hybrid KEM ([ConnollyBarnes2026], Section 4.2)
instantiating `Frameworks.cgByteKEM` with `mlkem768ComponentKEM` (applying FIPS 203 `NTT`/`NTT⁻¹`
at the wire boundary; pass coefficient-domain `expandMatrix` modeling `NTT⁻¹(SampleNTT(ρ))`, e.g.
`matrixFromSeedPrefix 840 mlkem768 mlkem768_isStandard`), `x25519NominalGroup`,
`Keccak.shake256 · 96`, `Keccak.sha3256`, `xWingLabel`, and uniform 32-byte hybrid seeds. -/
@[expose] noncomputable def mlkem768X25519KEM
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) :
    ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) :=
  cgByteKEM (mlkem768ComponentKEM expandMatrix) mlkem768ByteSizes x25519NominalGroup x25519Sizes 32
    (fun s => Keccak.shake256 s 96) Keccak.sha3256 xWingLabel (FixedBytes.sampleList 32)

/-- KDF-oracle wire decapsulation for `MLKEM768-X25519` (tied to `mlkem768X25519KEM.decaps` via
`evalPure_mlkem768X25519DecapsOracle`). -/
@[expose] noncomputable def mlkem768X25519DecapsOracle
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) (dk ctBytes : List Byte) :
    OracleComp (fun _ : List Byte => List Byte) (Option (List Byte)) :=
  concreteCGDecapsOracle (mlkem768ComponentKEM expandMatrix) mlkem768ByteSizes x25519NominalGroup
    x25519Sizes xWingLabel dk ctBytes

/-- Pure evaluation of `mlkem768X25519DecapsOracle` under `Keccak.sha3256` equals
`(mlkem768X25519KEM expandMatrix).decaps`. -/
theorem evalPure_mlkem768X25519DecapsOracle
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) (dk ctBytes : List Byte) :
    OracleComp.evalPure Keccak.sha3256 (mlkem768X25519DecapsOracle expandMatrix dk ctBytes) =
      (mlkem768X25519KEM expandMatrix).decaps dk ctBytes :=
  evalPure_concreteCGDecapsOracle _ mlkem768ByteSizes x25519NominalGroup x25519Sizes Keccak.sha3256
    xWingLabel (FixedBytes.sampleList 32) dk ctBytes

/-- **Unconditional wire-size well-formedness for `MLKEM768-X25519`**: `Nseed = 32`, `Nek = 1216`,
`Ndk = 32`, `Nct = 1120`, `Nss = 32` ([ConnollyBarnes2026], Section 4.2). -/
theorem mlkem768X25519KEM_byteWellFormed
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) :
    (mlkem768X25519KEM expandMatrix).ByteWellFormed mlkem768X25519Sizes :=
  cgByteKEM_byteWellFormed 32 32 (fun s => Keccak.shake256 s 96) Keccak.sha3256 xWingLabel
    (FixedBytes.sampleList 32) (mlkem768ComponentKEM_byteWellFormed expandMatrix)
    x25519NominalGroup_lawful x25519NominalGroup_byteWellFormed Keccak.length_sha3256

/-- **Pointwise bounded-noise exact decapsulation correctness for `MLKEM768-X25519`** (`CG`
X-Wing): for any concrete 32-byte hybrid seed `seed`, ML-KEM message `m`, and 32-byte ephemeral
X25519 seed `seedE` whose ML-KEM-768 decryption noise satisfies `4 * B + 2 < 3329`, key derivation
succeeds and decapsulation recovers the exact encapsulated shared secret (relying on
`x25519NominalGroup_lawful`, whose honest DH non-degeneracy rests on
`Ed25519.x25519_dh_ne_allZero`). -/
theorem mlkem768X25519KEM_decaps_encaps_of_noise_le
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q))
    {seed : List Byte} {pqSeed : MLKEMSeed} {seedT : List Byte} {dkT : FixedBytes 32}
    (hprg : mlkem768X25519ExpandSeed seed = some (encodeMLKEMSeed pqSeed, seedT))
    (hrandT : x25519NominalGroup.randomScalar seedT = some dkT)
    (m : Seed32) {seedE : List Byte} {skE : FixedBytes 32}
    (hrandE : x25519NominalGroup.randomScalar seedE = some skE)
    {B : ℕ} (hB : 4 * B + 2 < mlkem768.q)
    (hnoise :
      let O := fipsMLKEMByteOracles mlkem768 mlkem768_isStandard expandMatrix
      let (rho, sigma) := O.expandKeySeed pqSeed.d
      let A := O.expandMatrix rho
      let (s, e) := O.expandKeyNoise sigma
      let ekPQ := (mlkemKeyGenInternal O pqSeed).1
      let (_, coins) := O.deriveKeyCoins m (O.hashEK ekPQ)
      let (r, e1, e2) := O.expandEncNoise coins
      ∀ i, (decryptionNoise mlkem768 A s e r e1 e2
        (seed32ToMsgBits mlkem768_isStandard m) i).valMinAbs.natAbs ≤ B) :
    let O := fipsMLKEMByteOracles mlkem768 mlkem768_isStandard expandMatrix
    let ekPQ := (mlkemKeyGenInternal O pqSeed).1
    let ekBytes := ekPQ ++ x25519NominalGroup.publicKey dkT
    let derived := O.deriveKeyCoins m (O.hashEK ekPQ)
    let ctPQ := encodeCiphertextBytes mlkem768_isStandard
      (encrypt mlkem768 (mlkemKeyGenInternal O pqSeed).2.pk
        (seed32ToMsgBits mlkem768_isStandard m) (O.expandEncNoise derived.2))
    let ctBytes := ctPQ ++ x25519NominalGroup.publicKey skE
    (mlkem768X25519KEM expandMatrix).deriveKeyPair seed = some (ekBytes, seed) ∧
      ∃ ssBytes : List Byte,
        some (ctBytes, ssBytes) ∈
          (ProbComp.eval ((mlkem768X25519KEM expandMatrix).encaps ekBytes)).support ∧
        (mlkem768X25519KEM expandMatrix).decaps seed ctBytes = some ssBytes := by
  dsimp only [mlkem768X25519KEM, mlkem768ComponentKEM]
  rw [← mlkemByteSizes_mlkem768 mlkem768_isStandard]
  exact cgByteKEM_mlkem_decaps_encaps_of_noise_le
    (fipsMLKEMByteOracles mlkem768 mlkem768_isStandard expandMatrix) x25519NominalGroup x25519Sizes
    32 (fun s => Keccak.shake256 s 96) Keccak.sha3256 xWingLabel (FixedBytes.sampleList 32)
    x25519NominalGroup_lawful x25519NominalGroup_byteWellFormed hprg hrandT m
    (FixedBytes.mem_support_sampleList_iff.mpr
      (x25519NominalGroup_byteWellFormed.length_of_randomScalar_eq_some seedE skE hrandE))
    hrandE hB hnoise

/-- Explicit rejection & zero KDF evaluation for `MLKEM768-X25519` on wrong ciphertext length
(`≠ 1120`). -/
theorem mlkem768X25519DecapsOracle_reject_of_ct_length_ne
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) (dk : List Byte) {ctBytes : List Byte}
    (hne : ctBytes.length ≠ 1120) :
    mlkem768X25519DecapsOracle expandMatrix dk ctBytes = pure none ∧
    (mlkem768X25519DecapsOracle expandMatrix dk ctBytes).IsQueryBounded 0 ∧
    (∀ kdf : List Byte → List Byte,
      OracleComp.evalPure kdf (mlkem768X25519DecapsOracle expandMatrix dk ctBytes) = none) :=
  concreteCGDecapsOracle_reject_of_ct_length_ne _ mlkem768ByteSizes x25519NominalGroup x25519Sizes
    xWingLabel dk hne

/-- Explicit rejection & zero KDF evaluation for `MLKEM768-X25519` when the X25519 shared secret is
`Curve25519.allZero32` (for example, low-order ciphertext point `ctTrad`; PR `#130` Sections 4.2
and 5.7). -/
theorem mlkem768X25519DecapsOracle_reject_of_allZero
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) (dk ctPQ ctTrad : List Byte)
    (hPQ : ctPQ.length = 1088) (hTrad : ctTrad.length = 32)
    (hzero : Curve25519.x25519 ((Keccak.shake256 dk 96).drop 64) ctTrad = Curve25519.allZero32) :
    mlkem768X25519DecapsOracle expandMatrix dk (ctPQ ++ ctTrad) = pure none ∧
    (mlkem768X25519DecapsOracle expandMatrix dk (ctPQ ++ ctTrad)).IsQueryBounded 0 ∧
    (∀ kdf : List Byte → List Byte,
      OracleComp.evalPure kdf
        (mlkem768X25519DecapsOracle expandMatrix dk (ctPQ ++ ctTrad)) = none) :=
  concreteCGDecapsOracle_reject_of_dh_none _ mlkem768ByteSizes x25519NominalGroup x25519Sizes
    xWingLabel dk ctPQ ctTrad hPQ hTrad fun sk hExp => by
    obtain ⟨s₁, s₂, ekPQ, dkPQ, dkT, hprg, _, hrand, rfl⟩ := expandDecapsKeyG_eq_some_iff.mp hExp
    have hdkLen : dk.length = 32 := (length_of_prgExpandSeedBytes_eq_some hprg).1
    have hprgEq := concreteCGExpandSeed_of_length (nSeedPQ := 64) (nSeedT := 32) hdkLen
    change concreteCGExpandSeed 64 32 dk = some (s₁, s₂) at hprg
    rw [hprgEq, Option.some.injEq, Prod.mk.injEq] at hprg
    have hs₂ : s₂ = (Keccak.shake256 dk 96).drop 64 := hprg.2.symm
    have hdkTList : dkT.toList = (Keccak.shake256 dk 96).drop 64 := by
      simp only [x25519NominalGroup] at hrand
      split_ifs at hrand with hs₂Len
      cases hrand
      rw [FixedBytes.toList_ofListExact, hs₂]
    have hctEq : (FixedBytes.ofListExact ctTrad hTrad).toList = ctTrad :=
      FixedBytes.toList_ofListExact ctTrad hTrad
    simp only [NominalGroup.dhSharedSecret, NominalGroup.expToElem, x25519NominalGroup, hTrad,
      ↓reduceDIte, Option.map_some, Option.bind_some, FixedBytes.toList_ofListExact, hdkTList,
      hctEq, hzero, beq_self_eq_true, ↓reduceIte]

/-- Explicit encapsulation rejection for `MLKEM768-X25519` on a malformed ML-KEM-768 encapsulation
key violating FIPS 203 Section 7.2 (`rawCoefficient ≥ 3329`). -/
theorem mlkem768X25519KEM_encaps_reject_of_malformed_mlkem_ek
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) {ekPQ ekTrad : List Byte}
    (hPQ : ekPQ.length = 1184) (hTrad : ekTrad.length = 32)
    {i : Fin mlkem768.k} {j : Fin 256}
    (hge : 3329 ≤ rawCoefficient width12
      (ekPolySlice mlkem768_isStandard (FixedBytes.ofListExact ekPQ hPQ) i) j) :
    ProbComp.eval ((mlkem768X25519KEM expandMatrix).encaps (ekPQ ++ ekTrad)) = PMF.pure none :=
  cgByteKEM_encaps_eval_eq_pure_none_of_pq_none _ mlkem768ByteSizes x25519NominalGroup x25519Sizes
    32 (fun s => Keccak.shake256 s 96) Keccak.sha3256 xWingLabel (FixedBytes.sampleList 32)
    hPQ hTrad (mlkemEncaps_eq_pure_none_of_raw_ge _ hPQ hge)

/-- Explicit encapsulation rejection for `MLKEM768-X25519` on an X25519 public key whose shared
secret is `Curve25519.allZero32` for every 32-byte ephemeral scalar (such as `Curve25519.allZero32`
or low-order points; PR `#130` Section 4.2). -/
theorem mlkem768X25519KEM_encaps_reject_of_allZero
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) {ekPQ ekTrad : List Byte}
    (hPQ : ekPQ.length = 1184) (hTrad : ekTrad.length = 32)
    (hzero : ∀ skE : FixedBytes 32,
      Curve25519.x25519 skE.toList ekTrad = Curve25519.allZero32) :
    ProbComp.eval ((mlkem768X25519KEM expandMatrix).encaps (ekPQ ++ ekTrad)) = PMF.pure none :=
  cgByteKEM_encaps_eval_eq_pure_none_of_dh_none _ mlkem768ByteSizes x25519NominalGroup x25519Sizes
    32 (fun s => Keccak.shake256 s 96) Keccak.sha3256 xWingLabel (FixedBytes.sampleList 32) hPQ
    hTrad fun _ skE _ => by
      have hekEq : (FixedBytes.ofListExact ekTrad hTrad).toList = ekTrad :=
        FixedBytes.toList_ofListExact ekTrad hTrad
      simp only [NominalGroup.dhSharedSecret, NominalGroup.expToElem, x25519NominalGroup, hTrad,
        ↓reduceDIte, Option.map_some, Option.bind_some, FixedBytes.toList_ofListExact, hekEq,
        hzero skE, beq_self_eq_true, ↓reduceIte]

/-- **Exact (`ε = 0`) post-PRG shared-seed equality for `MLKEM768-X25519`**
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.4.1; [ConnollyBarnes2026], Section 3.1.2):
because both `ML-KEM-768` and X25519 (`x25519NominalGroup_randomScalarDistEq`) are rejection-free,
post-PRG expanded key derivation has the exact same probability law as independent expanded key
generation. -/
theorem eval_mlkem768X25519_expandedKeyDist_eq
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) :
    ProbComp.eval (expandedKeyDistG (mlkem768ComponentKEM expandMatrix) x25519NominalGroup some
        (do
          let s₁ ← FixedBytes.sampleList 64
          let s₂ ← x25519NominalGroup.sampleSeed
          return (s₁, s₂))) =
      ProbComp.eval ((fun p? => p?.map Prod.snd) <$>
        generateExpandedKeyPairG (mlkem768ComponentKEM expandMatrix) x25519NominalGroup) :=
  eval_expandedKeyDistG_eq_of_exact (mlkem768ComponentKEM expandMatrix) x25519NominalGroup
    (FixedBytes.sampleList 64) x25519NominalGroup.sampleSeed
    (mlkemByteComponentKEM_deriveKeyPairDistEq_sampleList _)
    x25519NominalGroup_randomScalarDistEq

/-- **Zero post-PRG key-derivation failure probability for `MLKEM768-X25519`**: neither
`ML-KEM-768` nor X25519 performs rejection sampling. -/
theorem mlkem768X25519_expandedKeyDist_none_eq_zero
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) :
    ProbComp.eval (expandedKeyDistG (mlkem768ComponentKEM expandMatrix) x25519NominalGroup some
        (do
          let s₁ ← FixedBytes.sampleList 64
          let s₂ ← x25519NominalGroup.sampleSeed
          return (s₁, s₂))) none = 0 := by
  rw [eval_expandedKeyDistG_none_eq (mlkem768ComponentKEM expandMatrix) x25519NominalGroup
    (FixedBytes.sampleList 64) x25519NominalGroup.sampleSeed fun _ hs₁ =>
      mlkemByteComponentKEM_deriveKeyPair_isSome_sampleList
        (fipsMLKEMByteOracles mlkem768 mlkem768_isStandard expandMatrix) hs₁,
    x25519NominalGroup_randomScalarDistEq]
  simp only [ProbComp.eval_map, PMF.map_apply, reduceCtorEq, ↓reduceIte, tsum_zero]

/-! ### Section 3: Concrete `MLKEM1024-P384` Instantiation (§4.3) -/

/-- Exact CFRG Section 4.3 wire sizes for `MLKEM1024-P384`:
`Nseed = 32`, `Nek = 1665`, `Ndk = 32`, `Nct = 1665`, `Nss = 32`. -/
@[expose] def mlkem1024P384Sizes : ComponentKEM.ByteSizes := ⟨32, 1665, 32, 1665, 32⟩

/-- `SHAKE256` seed expansion for `MLKEM1024-P384`: `32`-byte hybrid seed to `(64, 48)`-byte
component seeds (`112` bytes total; [ConnollyBarnes2026], Sections 3.1.1, 3.2.1, 3.3.1, 4.3). -/
@[expose] def mlkem1024P384ExpandSeed : List Byte → Option (List Byte × List Byte) :=
  concreteCGExpandSeed 64 48

/-- Concrete `MLKEM1024-P384` hybrid KEM ([ConnollyBarnes2026], Section 4.3) instantiating
`Frameworks.cgByteKEM` with `mlkem1024ComponentKEM` (applying FIPS 203 `NTT`/`NTT⁻¹` at the wire
boundary; pass coefficient-domain `expandMatrix` modeling `NTT⁻¹(SampleNTT(ρ))`, e.g.
`matrixFromSeedPrefix 840 mlkem1024 mlkem1024_isStandard`), `p384NominalGroup`,
`Keccak.shake256 · 112`, `Keccak.sha3256`, `mlkem1024P384Label`, and uniform 32-byte hybrid seeds.
-/
@[expose] noncomputable def mlkem1024P384KEM
    (expandMatrix : Seed32 → Matrix (Fin mlkem1024.k) (Fin mlkem1024.k)
      (Fin mlkem1024.n → ZMod mlkem1024.q)) :
    ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) :=
  cgByteKEM (mlkem1024ComponentKEM expandMatrix) mlkem1024ByteSizes p384NominalGroup p384Sizes 32
    (fun s => Keccak.shake256 s 112) Keccak.sha3256 mlkem1024P384Label (FixedBytes.sampleList 32)

/-- KDF-oracle wire decapsulation for `MLKEM1024-P384` (tied to `mlkem1024P384KEM.decaps` via
`evalPure_mlkem1024P384DecapsOracle`). -/
@[expose] noncomputable def mlkem1024P384DecapsOracle
    (expandMatrix : Seed32 → Matrix (Fin mlkem1024.k) (Fin mlkem1024.k)
      (Fin mlkem1024.n → ZMod mlkem1024.q)) (dk ctBytes : List Byte) :
    OracleComp (fun _ : List Byte => List Byte) (Option (List Byte)) :=
  concreteCGDecapsOracle (mlkem1024ComponentKEM expandMatrix) mlkem1024ByteSizes p384NominalGroup
    p384Sizes mlkem1024P384Label dk ctBytes

/-- Pure evaluation of `mlkem1024P384DecapsOracle` under `Keccak.sha3256` equals
`(mlkem1024P384KEM expandMatrix).decaps`. -/
theorem evalPure_mlkem1024P384DecapsOracle
    (expandMatrix : Seed32 → Matrix (Fin mlkem1024.k) (Fin mlkem1024.k)
      (Fin mlkem1024.n → ZMod mlkem1024.q)) (dk ctBytes : List Byte) :
    OracleComp.evalPure Keccak.sha3256 (mlkem1024P384DecapsOracle expandMatrix dk ctBytes) =
      (mlkem1024P384KEM expandMatrix).decaps dk ctBytes :=
  evalPure_concreteCGDecapsOracle _ mlkem1024ByteSizes p384NominalGroup p384Sizes Keccak.sha3256
    mlkem1024P384Label (FixedBytes.sampleList 32) dk ctBytes

/-- **Unconditional wire-size well-formedness for `MLKEM1024-P384`**: `Nseed = 32`, `Nek = 1665`,
`Ndk = 32`, `Nct = 1665`, `Nss = 32` ([ConnollyBarnes2026], Section 4.3). -/
theorem mlkem1024P384KEM_byteWellFormed
    (expandMatrix : Seed32 → Matrix (Fin mlkem1024.k) (Fin mlkem1024.k)
      (Fin mlkem1024.n → ZMod mlkem1024.q)) :
    (mlkem1024P384KEM expandMatrix).ByteWellFormed mlkem1024P384Sizes :=
  cgByteKEM_byteWellFormed 32 32 (fun s => Keccak.shake256 s 112) Keccak.sha3256 mlkem1024P384Label
    (FixedBytes.sampleList 32) (mlkem1024ComponentKEM_byteWellFormed expandMatrix)
    p384NominalGroup_lawful p384NominalGroup_byteWellFormed Keccak.length_sha3256

/-- **Pointwise bounded-noise exact decapsulation correctness for `MLKEM1024-P384`**: for any
concrete 32-byte hybrid seed `seed`, ML-KEM message `m`, and 48-byte ephemeral P-384 seed `seedE`
whose traditional scalars succeed and whose ML-KEM-1024 decryption noise satisfies
`4 * B + 2 < 3329`, key derivation succeeds and decapsulation recovers the exact encapsulated
shared secret. -/
theorem mlkem1024P384KEM_decaps_encaps_of_noise_le
    (expandMatrix : Seed32 → Matrix (Fin mlkem1024.k) (Fin mlkem1024.k)
      (Fin mlkem1024.n → ZMod mlkem1024.q))
    {seed : List Byte} {pqSeed : MLKEMSeed} {seedT : List Byte} {dkT : ZMod P384.p384N}
    (hprg : mlkem1024P384ExpandSeed seed = some (encodeMLKEMSeed pqSeed, seedT))
    (hrandT : p384NominalGroup.randomScalar seedT = some dkT)
    (m : Seed32) {seedE : List Byte} {skE : ZMod P384.p384N}
    (hrandE : p384NominalGroup.randomScalar seedE = some skE)
    {B : ℕ} (hB : 4 * B + 2 < mlkem1024.q)
    (hnoise :
      let O := fipsMLKEMByteOracles mlkem1024 mlkem1024_isStandard expandMatrix
      let (rho, sigma) := O.expandKeySeed pqSeed.d
      let A := O.expandMatrix rho
      let (s, e) := O.expandKeyNoise sigma
      let ekPQ := (mlkemKeyGenInternal O pqSeed).1
      let (_, coins) := O.deriveKeyCoins m (O.hashEK ekPQ)
      let (r, e1, e2) := O.expandEncNoise coins
      ∀ i, (decryptionNoise mlkem1024 A s e r e1 e2
        (seed32ToMsgBits mlkem1024_isStandard m) i).valMinAbs.natAbs ≤ B) :
    let O := fipsMLKEMByteOracles mlkem1024 mlkem1024_isStandard expandMatrix
    let ekPQ := (mlkemKeyGenInternal O pqSeed).1
    let ekBytes := ekPQ ++ p384NominalGroup.publicKey dkT
    let derived := O.deriveKeyCoins m (O.hashEK ekPQ)
    let ctPQ := encodeCiphertextBytes mlkem1024_isStandard
      (encrypt mlkem1024 (mlkemKeyGenInternal O pqSeed).2.pk
        (seed32ToMsgBits mlkem1024_isStandard m) (O.expandEncNoise derived.2))
    let ctBytes := ctPQ ++ p384NominalGroup.publicKey skE
    (mlkem1024P384KEM expandMatrix).deriveKeyPair seed = some (ekBytes, seed) ∧
      ∃ ssBytes : List Byte,
        some (ctBytes, ssBytes) ∈
          (ProbComp.eval ((mlkem1024P384KEM expandMatrix).encaps ekBytes)).support ∧
        (mlkem1024P384KEM expandMatrix).decaps seed ctBytes = some ssBytes := by
  dsimp only [mlkem1024P384KEM, mlkem1024ComponentKEM]
  rw [← mlkemByteSizes_mlkem1024 mlkem1024_isStandard]
  exact cgByteKEM_mlkem_decaps_encaps_of_noise_le
    (fipsMLKEMByteOracles mlkem1024 mlkem1024_isStandard expandMatrix) p384NominalGroup p384Sizes
    32 (fun s => Keccak.shake256 s 112) Keccak.sha3256 mlkem1024P384Label (FixedBytes.sampleList 32)
    p384NominalGroup_lawful p384NominalGroup_byteWellFormed hprg hrandT m
    (FixedBytes.mem_support_sampleList_iff.mpr
      (p384NominalGroup_byteWellFormed.length_of_randomScalar_eq_some seedE skE hrandE))
    hrandE hB hnoise

/-- Explicit rejection & zero KDF evaluation for `MLKEM1024-P384` on wrong ciphertext length
(`≠ 1665`). -/
theorem mlkem1024P384DecapsOracle_reject_of_ct_length_ne
    (expandMatrix : Seed32 → Matrix (Fin mlkem1024.k) (Fin mlkem1024.k)
      (Fin mlkem1024.n → ZMod mlkem1024.q)) (dk : List Byte) {ctBytes : List Byte}
    (hne : ctBytes.length ≠ 1665) :
    mlkem1024P384DecapsOracle expandMatrix dk ctBytes = pure none ∧
    (mlkem1024P384DecapsOracle expandMatrix dk ctBytes).IsQueryBounded 0 ∧
    (∀ kdf : List Byte → List Byte,
      OracleComp.evalPure kdf (mlkem1024P384DecapsOracle expandMatrix dk ctBytes) = none) :=
  concreteCGDecapsOracle_reject_of_ct_length_ne _ mlkem1024ByteSizes p384NominalGroup p384Sizes
    mlkem1024P384Label dk hne

/-- Explicit rejection & zero KDF evaluation for `MLKEM1024-P384` on an invalid 97-byte P-384 point
in the ciphertext (`deserializeP384Element ctTrad = none`). -/
theorem mlkem1024P384DecapsOracle_reject_of_invalid_point
    (expandMatrix : Seed32 → Matrix (Fin mlkem1024.k) (Fin mlkem1024.k)
      (Fin mlkem1024.n → ZMod mlkem1024.q)) (dk ctPQ ctTrad : List Byte)
    (hPQ : ctPQ.length = 1568) (hTrad : ctTrad.length = 97)
    (hbad : deserializeP384Element ctTrad = none) :
    mlkem1024P384DecapsOracle expandMatrix dk (ctPQ ++ ctTrad) = pure none ∧
    (mlkem1024P384DecapsOracle expandMatrix dk (ctPQ ++ ctTrad)).IsQueryBounded 0 ∧
    (∀ kdf : List Byte → List Byte,
      OracleComp.evalPure kdf
        (mlkem1024P384DecapsOracle expandMatrix dk (ctPQ ++ ctTrad)) = none) :=
  concreteCGDecapsOracle_reject_of_deserialize_none _ mlkem1024ByteSizes p384NominalGroup p384Sizes
    mlkem1024P384Label dk ctPQ ctTrad hPQ hTrad hbad

/-- Explicit encapsulation rejection for `MLKEM1024-P384` on a malformed ML-KEM-1024 encapsulation
key violating FIPS 203 Section 7.2 (`rawCoefficient ≥ 3329`). -/
theorem mlkem1024P384KEM_encaps_reject_of_malformed_mlkem_ek
    (expandMatrix : Seed32 → Matrix (Fin mlkem1024.k) (Fin mlkem1024.k)
      (Fin mlkem1024.n → ZMod mlkem1024.q)) {ekPQ ekTrad : List Byte}
    (hPQ : ekPQ.length = 1568) (hTrad : ekTrad.length = 97)
    {i : Fin mlkem1024.k} {j : Fin 256}
    (hge : 3329 ≤ rawCoefficient width12
      (ekPolySlice mlkem1024_isStandard (FixedBytes.ofListExact ekPQ hPQ) i) j) :
    ProbComp.eval ((mlkem1024P384KEM expandMatrix).encaps (ekPQ ++ ekTrad)) = PMF.pure none :=
  cgByteKEM_encaps_eval_eq_pure_none_of_pq_none _ mlkem1024ByteSizes p384NominalGroup p384Sizes 32
    (fun s => Keccak.shake256 s 112) Keccak.sha3256 mlkem1024P384Label (FixedBytes.sampleList 32)
    hPQ hTrad (mlkemEncaps_eq_pure_none_of_raw_ge _ hPQ hge)

/-- Explicit encapsulation rejection for `MLKEM1024-P384` on an invalid 97-byte P-384 public key
(`deserializeP384Element ekTrad = none`). -/
theorem mlkem1024P384KEM_encaps_reject_of_invalid_point
    (expandMatrix : Seed32 → Matrix (Fin mlkem1024.k) (Fin mlkem1024.k)
      (Fin mlkem1024.n → ZMod mlkem1024.q)) {ekPQ ekTrad : List Byte}
    (hPQ : ekPQ.length = 1568) (hTrad : ekTrad.length = 97)
    (hbad : deserializeP384Element ekTrad = none) :
    ProbComp.eval ((mlkem1024P384KEM expandMatrix).encaps (ekPQ ++ ekTrad)) = PMF.pure none :=
  cgByteKEM_encaps_eval_eq_pure_none_of_deserialize_none _ mlkem1024ByteSizes p384NominalGroup
    p384Sizes 32 (fun s => Keccak.shake256 s 112) Keccak.sha3256 mlkem1024P384Label
    (FixedBytes.sampleList 32) hPQ hTrad hbad

/-- **Concrete post-PRG shared-seed statistical-distance bound for `MLKEM1024-P384`**
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.4.1; [ConnollyBarnes2026], Section 3.1.1):
after the `SHAKE256` PRG hop replaces the 32-byte seed with independent `(64, 48)`-byte seeds,
expanded key derivation is within `2 ^ (-192)` statistical distance of independent expanded key
generation (`εPQ = 0`, `εGrp = 2 ^ (-192)`). -/
theorem closeTo_mlkem1024P384_expandedKeyDist
    (expandMatrix : Seed32 → Matrix (Fin mlkem1024.k) (Fin mlkem1024.k)
      (Fin mlkem1024.n → ZMod mlkem1024.q)) :
    CloseTo
      (ProbComp.eval (expandedKeyDistG (mlkem1024ComponentKEM expandMatrix) p384NominalGroup some
        (do
          let s₁ ← FixedBytes.sampleList 64
          let s₂ ← p384NominalGroup.sampleSeed
          return (s₁, s₂))))
      (ProbComp.eval ((fun p? => p?.map Prod.snd) <$>
        generateExpandedKeyPairG (mlkem1024ComponentKEM expandMatrix) p384NominalGroup))
      (((2 : ℝ≥0) ^ 192)⁻¹ : ℝ≥0) :=
  closeTo_mlkem_expandedKeyDist _ p384NominalGroup closeTo_randomScalarP384

/-- **Strict post-PRG key-derivation failure probability bound for `MLKEM1024-P384`**:
`Pr[expandedKeyDistG = none] < 2 ^ (-192)`, inherited directly from
`P384.randomScalarP384_failure_prob_lt` ([ConnollyBarnes2026], Section 3.1.1). -/
theorem mlkem1024P384_expandedKeyDist_none_lt
    (expandMatrix : Seed32 → Matrix (Fin mlkem1024.k) (Fin mlkem1024.k)
      (Fin mlkem1024.n → ZMod mlkem1024.q)) :
    ((ProbComp.eval (expandedKeyDistG (mlkem1024ComponentKEM expandMatrix) p384NominalGroup some
        (do
          let s₁ ← FixedBytes.sampleList 64
          let s₂ ← p384NominalGroup.sampleSeed
          return (s₁, s₂)))) none).toNNReal <
      (((2 : ℝ≥0) ^ 192)⁻¹ : ℝ≥0) := by
  rw [eval_expandedKeyDistG_none_eq (mlkem1024ComponentKEM expandMatrix) p384NominalGroup
    (FixedBytes.sampleList 64) p384NominalGroup.sampleSeed fun _ hs₁ =>
      mlkemByteComponentKEM_deriveKeyPair_isSome_sampleList
        (fipsMLKEMByteOracles mlkem1024 mlkem1024_isStandard expandMatrix) hs₁]
  have heq : ProbComp.eval (p384NominalGroup.randomScalar <$> p384NominalGroup.sampleSeed) =
      PMF.map (fun b : FixedBytes 48 => P384.randomScalarP384 b.toList)
        (PMF.uniformOfFintype (FixedBytes 48)) := by
    simp only [p384NominalGroup, FixedBytes.sampleList, ProbComp.eval_map, FixedBytes.eval_sample,
      PMF.map_comp, Function.comp_def]
  rw [heq]
  exact P384.randomScalarP384_failure_prob_lt

/-- Concrete post-PRG distinguishing-advantage bound (`≤ 2 ^ (-192)`) for `MLKEM1024-P384` against
every Boolean distinguisher `D` on expanded hybrid secret keys. -/
theorem abs_distinguish_mlkem1024P384_expandedKeyDist_le
    (expandMatrix : Seed32 → Matrix (Fin mlkem1024.k) (Fin mlkem1024.k)
      (Fin mlkem1024.n → ZMod mlkem1024.q))
    (D : Option (HybridSecretKey (List Byte) (ZMod P384.p384N) (List Byte) (List Byte)) →
      ProbComp Bool) :
    |Pr[(expandedKeyDistG (mlkem1024ComponentKEM expandMatrix) p384NominalGroup some
          (do
            let s₁ ← FixedBytes.sampleList 64
            let s₂ ← p384NominalGroup.sampleSeed
            return (s₁, s₂))) >>= D] -
      Pr[(((fun p? => p?.map Prod.snd) <$>
          generateExpandedKeyPairG (mlkem1024ComponentKEM expandMatrix) p384NominalGroup)) >>= D]| ≤
        (((2 : ℝ) ^ 192)⁻¹ : ℝ) := by
  rw [← Experiment.coe_advantage]
  simpa only [Experiment.advantage, ProbComp.eval_bind, NNReal.coe_inv, NNReal.coe_pow,
    NNReal.coe_ofNat] using NNReal.coe_le_coe.mpr
      (Game.advantage_bind_le_of_closeTo (closeTo_mlkem1024P384_expandedKeyDist expandMatrix)
        (fun k => ProbComp.eval (D k)))

/-! ### Section 4: Unified Profile Registry, `k = 2` `EncodedGapDH`, and Domain Separation -/

/-- The three named concrete `CG` hybrid KEM profiles in [ConnollyBarnes2026], Sections 4.1–4.3. -/
inductive ConcreteHybridProfile
  /-- `MLKEM768-P256` ([ConnollyBarnes2026], Section 4.1). -/
  | mlkem768P256
  /-- `MLKEM768-X25519` (`CG` X-Wing; [ConnollyBarnes2026], Section 4.2). -/
  | mlkem768X25519
  /-- `MLKEM1024-P384` ([ConnollyBarnes2026], Section 4.3). -/
  | mlkem1024P384
  deriving DecidableEq, Repr

namespace ConcreteHybridProfile

/-- Exact registered ASCII wire label for each concrete CFRG profile ([ConnollyBarnes2026],
Section 6). -/
@[expose] def label : ConcreteHybridProfile → List Byte
  | .mlkem768P256 => mlkem768P256Label
  | .mlkem768X25519 => xWingLabel
  | .mlkem1024P384 => mlkem1024P384Label

/-- Component PQ KEM byte sizes for each concrete CFRG profile. -/
@[expose] def pqSizes : ConcreteHybridProfile → ComponentKEM.ByteSizes
  | .mlkem768P256 => mlkem768ByteSizes
  | .mlkem768X25519 => mlkem768ByteSizes
  | .mlkem1024P384 => mlkem1024ByteSizes

/-- Component nominal-group byte sizes for each concrete CFRG profile. -/
@[expose] def groupSizes : ConcreteHybridProfile → NominalGroup.Sizes
  | .mlkem768P256 => p256Sizes
  | .mlkem768X25519 => x25519Sizes
  | .mlkem1024P384 => p384Sizes

/-- Resulting hybrid KEM byte sizes (`⟨32, Nek, 32, Nct, 32⟩`) for each concrete CFRG profile. -/
@[expose] def hybridSizes : ConcreteHybridProfile → ComponentKEM.ByteSizes
  | .mlkem768P256 => mlkem768P256Sizes
  | .mlkem768X25519 => mlkem768X25519Sizes
  | .mlkem1024P384 => mlkem1024P384Sizes

/-- Total `SHAKE256` PRG output byte length (`pqSizes.nSeed + groupSizes.nSeed`) for each profile:
`192`, `96`, and `112`. -/
@[expose] def prgOutputBytes (p : ConcreteHybridProfile) : ℕ :=
  p.pqSizes.nSeed + p.groupSizes.nSeed

/-- Exact total byte length of a well-formed `C2PRICombiner` KDF input for each profile:
`207` (`MLKEM768-P256`), `134` (`MLKEM768-X25519`), and `288` (`MLKEM1024-P384`). -/
@[expose] def c2priInputBytes (p : ConcreteHybridProfile) : ℕ :=
  p.pqSizes.nSS + p.groupSizes.nSS + p.groupSizes.nElem + p.groupSizes.nElem + p.label.length

/-- Every profile's label lies in the registered suffix-free concrete label set. -/
theorem label_mem_concreteHybridLabels (p : ConcreteHybridProfile) :
    p.label ∈ ({mlkem768P256Label, xWingLabel, mlkem1024P384Label} : Set (List Byte)) := by
  cases p <;> simp only [label, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true]

/-- Distinct concrete profiles carry distinct registered wire labels. -/
theorem label_injective : Function.Injective label := by
  intro p₁ p₂ h
  cases p₁ <;> cases p₂ <;> first | rfl | exact absurd h (by decide)

/-- Well-formedness predicate for a `C2PRIInput` belonging to concrete profile `p`. -/
structure ValidC2PRIInput (p : ConcreteHybridProfile)
    (inp : C2PRIInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)) : Prop where
  /-- Post-quantum shared secret length equals `p.pqSizes.nSS` (`32`). -/
  ssPQ_length : inp.ssPQ.length = p.pqSizes.nSS
  /-- Traditional shared secret length equals `p.groupSizes.nSS` (`32` or `48`). -/
  ssTrad_length : inp.ssTrad.length = p.groupSizes.nSS
  /-- Traditional ciphertext element length equals `p.groupSizes.nElem` (`65`, `32`, or `97`). -/
  ctTrad_length : inp.ctTrad.length = p.groupSizes.nElem
  /-- Traditional encapsulation key element length equals `p.groupSizes.nElem`. -/
  pkTrad_length : inp.pkTrad.length = p.groupSizes.nElem
  /-- Trailing domain-separation label equals `p.label`. -/
  label_eq : inp.label = p.label

/-- Byte length of `encodeC2PRIBytes inp` for any valid input of profile `p`. -/
theorem ValidC2PRIInput.length_encode {p : ConcreteHybridProfile}
    {inp : C2PRIInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    (h : p.ValidC2PRIInput inp) :
    (encodeC2PRIBytes inp).length = p.c2priInputBytes := by
  simp only [c2priInputBytes, length_encodeC2PRIBytes, h.ssPQ_length, h.ssTrad_length,
    h.ctTrad_length, h.pkTrad_length, h.label_eq]

/-- Fixed-parameter `DecodablePrimeOrderGroupFamily` backing each concrete CFRG profile. -/
@[expose] def groupFamily : ConcreteHybridProfile → DecodablePrimeOrderGroupFamily
  | .mlkem768P256 => P256.p256DecodableGroupFamily
  | .mlkem768X25519 => ristretto255DecodableGroupFamily
  | .mlkem1024P384 => P384.p384DecodableGroupFamily

/-- Concrete shared-secret encoding (`x`-coordinate for P-256/P-384, Montgomery `u`-coordinate for
X25519) on each profile's `groupFamily`. -/
@[expose] noncomputable def sharedSecretEncoding (p : ConcreteHybridProfile) :
    SharedSecretEncoding p.groupFamily :=
  match p with
  | .mlkem768P256 => p256SharedSecretEncoding
  | .mlkem768X25519 => x25519SubgroupSharedSecretEncoding
  | .mlkem1024P384 => p384SharedSecretEncoding

/-- Genuine polynomial-time `k = 2` `EncodedGapDH` `PreimageSpec` for each concrete CFRG profile. -/
@[expose] noncomputable def preimageSpec (p : ConcreteHybridProfile) :
    p.sharedSecretEncoding.PreimageSpec :=
  match p with
  | .mlkem768P256 => p256PreimageSpec
  | .mlkem768X25519 => x25519SubgroupPreimageSpec
  | .mlkem1024P384 => p384PreimageSpec

/-- All three concrete CFRG profiles have `maxPreimages = 2` (`x`-coordinates on P-256/P-384 and
Montgomery `u`-coordinates on the Curve25519 prime-order subgroup). -/
@[simp, scoped grind =] theorem preimageSpec_maxPreimages (p : ConcreteHybridProfile) :
    p.preimageSpec.maxPreimages = 2 := by
  cases p <;> rfl

/-- Canonical fixed-curve description element (`() : Unit`) for each profile's `groupFamily`. -/
@[expose] def defaultDesc : (p : ConcreteHybridProfile) → p.groupFamily.Desc
  | .mlkem768P256 => ()
  | .mlkem768X25519 => ()
  | .mlkem1024P384 => ()

/-- **Unified concrete lossless `k = 2` `EncodedGapDH` advantage bound across all three fixed CFRG
curves** ([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3): stated concretely rather than
asymptotically because each concrete curve has fixed `Desc := Unit`. -/
theorem succProbability_encodedGapDH_le (p : ConcreteHybridProfile)
    (adversary : p.groupFamily.GapCDHAdversary) (n : ℕ) :
    Game.succProbability
        (encodedGapDHWordGame p.groupFamily p.sharedSecretEncoding
          (fun _ => PMF.pure p.defaultDesc) adversary n) ≤
      Game.succProbability
        (p.groupFamily.gapCDHWordGame (fun _ => PMF.pure p.defaultDesc)
          (encodedGapDHToGapCDH p.groupFamily p.preimageSpec.preimages adversary) n) := by
  cases p with
  | mlkem768P256 => exact succProbability_p256EncodedGapDH_le adversary n
  | mlkem768X25519 => exact succProbability_x25519SubgroupEncodedGapDH_le adversary n
  | mlkem1024P384 => exact succProbability_p384EncodedGapDH_le adversary n

/-- **Unified concrete `2 * q + 2` DDH-oracle query-overhead bound** for the `k = 2` `EncodedGapDH`
reduction across all three fixed CFRG curves ([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3).
-/
theorem isQueryBounded_encodedGapDHToGapCDH (p : ConcreteHybridProfile)
    (adversary : p.groupFamily.GapCDHAdversary)
    (input : GapCDHInput p.groupFamily.toPrimeOrderGroupFamily) {q : ℕ}
    (hq : (adversary input).IsQueryBounded q) :
    (encodedGapDHToGapCDH p.groupFamily p.preimageSpec.preimages adversary input).IsQueryBounded
      (2 * q + 2) := by
  cases p with
  | mlkem768P256 => exact isQueryBounded_p256EncodedGapDHToGapCDH adversary input hq
  | mlkem768X25519 => exact isQueryBounded_x25519SubgroupEncodedGapDHToGapCDH adversary input hq
  | mlkem1024P384 => exact isQueryBounded_p384EncodedGapDHToGapCDH adversary input hq

end ConcreteHybridProfile

/-- **Concrete cross-instantiation `C2PRICombiner` injectivity across all three CFRG profiles**
([ConnollyBarnesGrubbs2026], Section 6.5.1; [ConnollyBarnes2026], Section 6): equal encoded KDF
inputs from valid profile records determine both the profile and every field uniquely. -/
theorem concreteHybridProfile_c2pri_injective {p₁ p₂ : ConcreteHybridProfile}
    {inp₁ inp₂ : C2PRIInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    (h₁ : p₁.ValidC2PRIInput inp₁) (h₂ : p₂.ValidC2PRIInput inp₂)
    (heq : encodeC2PRIBytes inp₁ = encodeC2PRIBytes inp₂) :
    p₁ = p₂ ∧ inp₁ = inp₂ := by
  have hmem₁ :
      inp₁.label ∈ ({mlkem768P256Label, xWingLabel, mlkem1024P384Label} : Set (List Byte)) :=
    h₁.label_eq ▸ p₁.label_mem_concreteHybridLabels
  have hmem₂ :
      inp₂.label ∈ ({mlkem768P256Label, xWingLabel, mlkem1024P384Label} : Set (List Byte)) :=
    h₂.label_eq ▸ p₂.label_mem_concreteHybridLabels
  have hLabel : inp₁.label = inp₂.label :=
    (concreteHybridLabels_isSuffixFree.append_inj hmem₁ hmem₂ heq).2
  have hp : p₁ = p₂ :=
    ConcreteHybridProfile.label_injective (h₁.label_eq.symm.trans (hLabel.trans h₂.label_eq))
  subst hp
  refine ⟨rfl, encodeC2PRIBytes_injective_of_isSuffixFree concreteHybridLabels_isSuffixFree
    hmem₁ hmem₂ ?_ heq⟩
  intro _
  exact ⟨h₁.ssPQ_length.trans h₂.ssPQ_length.symm, h₁.ssTrad_length.trans h₂.ssTrad_length.symm,
    h₁.ctTrad_length.trans h₂.ctTrad_length.symm⟩

/-- **Concrete cross-instantiation domain separation across `{MLKEM768-P256, MLKEM768-X25519,
MLKEM1024-P384}`**: valid `C2PRICombiner` KDF inputs from any two distinct profiles never collide.
-/
theorem concreteHybridProfile_c2pri_ne_of_ne {p₁ p₂ : ConcreteHybridProfile} (hne : p₁ ≠ p₂)
    {inp₁ inp₂ : C2PRIInput (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    (h₁ : p₁.ValidC2PRIInput inp₁) (h₂ : p₂.ValidC2PRIInput inp₂) :
    encodeC2PRIBytes inp₁ ≠ encodeC2PRIBytes inp₂ :=
  fun heq => hne (concreteHybridProfile_c2pri_injective h₁ h₂ heq).1

private theorem cgDecapsKDFInput_valid_of_profile {Elem Scalar : Type}
    {kemPQ : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte)}
    {groupT : NominalGroup Elem Scalar (List Byte) (List Byte) (List Byte)}
    {p : ConcreteHybridProfile}
    (hPQWF : kemPQ.ByteWellFormed p.pqSizes) (hL : groupT.Lawful)
    (hGrpWF : groupT.ByteWellFormed p.groupSizes)
    {dk ctBytes d : List Byte}
    (h : ((decodeHybridCiphertextBytes p.pqSizes.nCT p.groupSizes.nElem ctBytes).bind fun ct =>
      (expandDecapsKeyG kemPQ groupT (concreteCGExpandSeed p.pqSizes.nSeed p.groupSizes.nSeed)
        dk).bind fun sk => cgDecapsKDFInput kemPQ groupT encodeC2PRIBytes p.label sk ct) =
      some d) :
    ∃ inp, p.ValidC2PRIInput inp ∧ d = encodeC2PRIBytes inp := by
  simp only [Option.bind_eq_some_iff, cgDecapsKDFInput, ugDecapsKDFInput, Option.map_eq_some_iff]
    at h
  obtain ⟨ct, hct, sk, hExp, prep, hprep, rfl⟩ := h
  obtain ⟨_, hctT, _⟩ := decodeHybridCiphertextBytes_eq_some_iff.mp hct
  obtain ⟨_, s₂, _, _, dkT, _, _, hdkT, rfl⟩ := expandDecapsKeyG_eq_some_iff.mp hExp
  simp only [prepareDecapsG, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hprep
  obtain ⟨ssPQ, hssPQ, ssT, hssT, rfl⟩ := hprep
  refine ⟨⟨ssPQ, ssT, ct.trad, groupT.publicKey dkT, p.label⟩,
    ⟨(hPQWF.decaps_lengths _ _ _ hssPQ).2.2,
     hGrpWF.length_of_dhSharedSecret_eq_some hssT,
     hctT,
     hGrpWF.length_publicKey hL (hL.randomScalar_valid s₂ dkT hdkT),
     rfl⟩, rfl⟩

/-- Every accepted wire-level `MLKEM768-P256` decapsulation KDF input is a `ValidC2PRIInput` of
profile `.mlkem768P256` (hence has length `207` bytes and ends with `mlkem768P256Label`). -/
theorem mlkem768P256_decapsKDFInput_valid
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) {dk ctBytes d : List Byte}
    (h : ((decodeHybridCiphertextBytes 1088 65 ctBytes).bind fun ct =>
      (expandDecapsKeyG (mlkem768ComponentKEM expandMatrix) p256NominalGroup
        mlkem768P256ExpandSeed dk).bind fun sk =>
          cgDecapsKDFInput (mlkem768ComponentKEM expandMatrix) p256NominalGroup encodeC2PRIBytes
            mlkem768P256Label sk ct) = some d) :
    ∃ inp, ConcreteHybridProfile.mlkem768P256.ValidC2PRIInput inp ∧ d = encodeC2PRIBytes inp :=
  cgDecapsKDFInput_valid_of_profile (p := .mlkem768P256)
    (mlkem768ComponentKEM_byteWellFormed expandMatrix) p256NominalGroup_lawful
    p256NominalGroup_byteWellFormed h

/-- Every accepted wire-level `MLKEM768-X25519` decapsulation KDF input is a `ValidC2PRIInput` of
profile `.mlkem768X25519` (hence has length `134` bytes and ends with `xWingLabel`). -/
theorem mlkem768X25519_decapsKDFInput_valid
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) {dk ctBytes d : List Byte}
    (h : ((decodeHybridCiphertextBytes 1088 32 ctBytes).bind fun ct =>
      (expandDecapsKeyG (mlkem768ComponentKEM expandMatrix) x25519NominalGroup
        mlkem768X25519ExpandSeed dk).bind fun sk =>
          cgDecapsKDFInput (mlkem768ComponentKEM expandMatrix) x25519NominalGroup encodeC2PRIBytes
            xWingLabel sk ct) = some d) :
    ∃ inp, ConcreteHybridProfile.mlkem768X25519.ValidC2PRIInput inp ∧ d = encodeC2PRIBytes inp :=
  cgDecapsKDFInput_valid_of_profile (p := .mlkem768X25519)
    (mlkem768ComponentKEM_byteWellFormed expandMatrix) x25519NominalGroup_lawful
    x25519NominalGroup_byteWellFormed h

/-- Concrete `CG` X-Wing wire identity ([ConnollyBarnes2026], Section 4.2): every accepted
`MLKEM768-X25519` decapsulation KDF input equals `encodeXWingBytes` on its four 32-byte components.
-/
theorem mlkem768X25519_decapsKDFInput_eq_xWing
    (expandMatrix : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
      (Fin mlkem768.n → ZMod mlkem768.q)) {dk ctBytes d : List Byte}
    (h : ((decodeHybridCiphertextBytes 1088 32 ctBytes).bind fun ct =>
      (expandDecapsKeyG (mlkem768ComponentKEM expandMatrix) x25519NominalGroup
        mlkem768X25519ExpandSeed dk).bind fun sk =>
          cgDecapsKDFInput (mlkem768ComponentKEM expandMatrix) x25519NominalGroup encodeC2PRIBytes
            xWingLabel sk ct) = some d) :
    ∃ xw : XWingInput (List Byte) (List Byte) (List Byte) (List Byte),
      xw.ssPQ.length = 32 ∧ xw.ssTrad.length = 32 ∧ xw.ctTrad.length = 32 ∧
        xw.pkTrad.length = 32 ∧ d = encodeXWingBytes xw := by
  obtain ⟨inp, hv, rfl⟩ := mlkem768X25519_decapsKDFInput_valid expandMatrix h
  refine ⟨⟨inp.ssPQ, inp.ssTrad, inp.ctTrad, inp.pkTrad⟩, hv.ssPQ_length, hv.ssTrad_length,
    hv.ctTrad_length, hv.pkTrad_length, ?_⟩
  rw [← encodeC2PRIBytes_xWing]
  cases inp
  have hl : _ = xWingLabel := hv.label_eq
  dsimp only at hl
  subst hl
  rfl

/-- Every accepted wire-level `MLKEM1024-P384` decapsulation KDF input is a `ValidC2PRIInput` of
profile `.mlkem1024P384` (hence has length `288` bytes and ends with `mlkem1024P384Label`). -/
theorem mlkem1024P384_decapsKDFInput_valid
    (expandMatrix : Seed32 → Matrix (Fin mlkem1024.k) (Fin mlkem1024.k)
      (Fin mlkem1024.n → ZMod mlkem1024.q)) {dk ctBytes d : List Byte}
    (h : ((decodeHybridCiphertextBytes 1568 97 ctBytes).bind fun ct =>
      (expandDecapsKeyG (mlkem1024ComponentKEM expandMatrix) p384NominalGroup
        mlkem1024P384ExpandSeed dk).bind fun sk =>
          cgDecapsKDFInput (mlkem1024ComponentKEM expandMatrix) p384NominalGroup encodeC2PRIBytes
            mlkem1024P384Label sk ct) = some d) :
    ∃ inp, ConcreteHybridProfile.mlkem1024P384.ValidC2PRIInput inp ∧ d = encodeC2PRIBytes inp :=
  cgDecapsKDFInput_valid_of_profile (p := .mlkem1024P384)
    (mlkem1024ComponentKEM_byteWellFormed expandMatrix) p384NominalGroup_lawful
    p384NominalGroup_byteWellFormed h

/-! ### Section 5: Concrete Boundary & Non-Vacuity Witnesses -/

section BoundaryWitnesses

open scoped ConcreteHybridProfile

private def zeroMat768 : Seed32 → Matrix (Fin mlkem768.k) (Fin mlkem768.k)
    (Fin mlkem768.n → ZMod mlkem768.q) := fun _ _ _ _ => 0

private def zeroMat1024 : Seed32 → Matrix (Fin mlkem1024.k) (Fin mlkem1024.k)
    (Fin mlkem1024.n → ZMod mlkem1024.q) := fun _ _ _ _ => 0

private example :
    -- 1. Exact CFRG §§4.1–4.3 wire sizes and ByteWellFormed
    (mlkem768P256KEM zeroMat768).ByteWellFormed ⟨32, 1249, 32, 1153, 32⟩ ∧
    (mlkem768X25519KEM zeroMat768).ByteWellFormed ⟨32, 1216, 32, 1120, 32⟩ ∧
    (mlkem1024P384KEM zeroMat1024).ByteWellFormed ⟨32, 1665, 32, 1665, 32⟩ ∧
    -- 2. Exact PRG output lengths (192, 96, 112) and C2PRI KDF input lengths (207, 134, 288)
    ConcreteHybridProfile.mlkem768P256.prgOutputBytes = 192 ∧
    ConcreteHybridProfile.mlkem768X25519.prgOutputBytes = 96 ∧
    ConcreteHybridProfile.mlkem1024P384.prgOutputBytes = 112 ∧
    ConcreteHybridProfile.mlkem768P256.c2priInputBytes = 207 ∧
    ConcreteHybridProfile.mlkem768X25519.c2priInputBytes = 134 ∧
    ConcreteHybridProfile.mlkem1024P384.c2priInputBytes = 288 ∧
    -- 3. Unified k = 2 EncodedGapDH preimage bound across all 3 concrete profiles
    (∀ p : ConcreteHybridProfile, p.preimageSpec.maxPreimages = 2) ∧
    -- 4. Wrong hybrid seed length fails seed expansion (exercising scoped grind)
    mlkem768P256ExpandSeed (List.replicate 31 0x00) = none ∧
    mlkem768X25519ExpandSeed (List.replicate 33 0x00) = none ∧
    mlkem1024P384ExpandSeed [] = none ∧
    -- 5. Wrong hybrid dk/ek/ct lengths explicitly reject with 0 KDF queries
    (mlkem768P256DecapsOracle zeroMat768 (List.replicate 31 0x00)
      (List.replicate 1153 0x00)).IsQueryBounded 0 ∧
    (mlkem768P256KEM zeroMat768).encaps (List.replicate 1248 0x00) = pure none ∧
    (mlkem768P256DecapsOracle zeroMat768 (List.replicate 32 0x00)
      (List.replicate 1152 0x00)).IsQueryBounded 0 ∧
    (mlkem768X25519DecapsOracle zeroMat768 (List.replicate 32 0x00)
      (List.replicate 1121 0x00)).IsQueryBounded 0 ∧
    (mlkem1024P384DecapsOracle zeroMat1024 (List.replicate 32 0x00)
      (List.replicate 1664 0x00)).IsQueryBounded 0 ∧
    -- 6. Invalid P-256 and P-384 65B/97B non-0x04 points reject with 0 KDF queries
    (mlkem768P256DecapsOracle zeroMat768 (List.replicate 32 0x00)
      (List.replicate 1088 0x00 ++ List.replicate 65 0x00)).IsQueryBounded 0 ∧
    (mlkem1024P384DecapsOracle zeroMat1024 (List.replicate 32 0x00)
      (List.replicate 1568 0x00 ++ List.replicate 97 0x00)).IsQueryBounded 0 ∧
    -- 7. X25519 all-zero point rejects on both decaps (0 KDF queries) and encaps
    (mlkem768X25519DecapsOracle zeroMat768 (List.replicate 32 0x00)
      (List.replicate 1088 0x00 ++ Curve25519.allZero32)).IsQueryBounded 0 ∧
    ProbComp.eval ((mlkem768X25519KEM zeroMat768).encaps
      (List.replicate 1184 0x00 ++ Curve25519.allZero32)) = PMF.pure none := by
  have hallZero : ∀ s : List Byte,
      Curve25519.x25519 s Curve25519.allZero32 = Curve25519.allZero32 := fun s => by
    have hzero : Curve25519.decodeUCoordinate Curve25519.allZero32 = 0 := by decide
    simp only [Curve25519.x25519, hzero, Curve25519.montgomeryLadder_zero_right]
    decide
  have hbad256 : deserializeP256Element (List.replicate 65 0x00) = none := by
    simp only [deserializeP256Element, deserializeUncompressedSubgroup, List.length_replicate,
      List.head?_replicate]
    rfl
  have hbad384 : deserializeP384Element (List.replicate 97 0x00) = none := by
    simp only [deserializeP384Element, deserializeUncompressedSubgroup, List.length_replicate,
      List.head?_replicate]
    rfl
  refine ⟨mlkem768P256KEM_byteWellFormed zeroMat768,
    mlkem768X25519KEM_byteWellFormed zeroMat768,
    mlkem1024P384KEM_byteWellFormed zeroMat1024,
    rfl, rfl, rfl, rfl, rfl, rfl,
    fun p => by grind,
    by
      unfold mlkem768P256ExpandSeed
      grind,
    by
      unfold mlkem768X25519ExpandSeed
      grind,
    by
      unfold mlkem1024P384ExpandSeed
      grind,
    (concreteCGDecapsOracle_reject_of_dk_length_ne (mlkem768ComponentKEM zeroMat768)
      mlkem768ByteSizes p256NominalGroup p256Sizes mlkem768P256Label _ (by
        rw [List.length_replicate]
        decide)).2.1,
    by
      unfold mlkem768P256KEM
      exact cgByteKEM_encaps_eq_pure_none_of_length_ne (mlkem768ComponentKEM zeroMat768)
        mlkem768ByteSizes p256NominalGroup p256Sizes 32 (fun s => Keccak.shake256 s 192)
        Keccak.sha3256 mlkem768P256Label (FixedBytes.sampleList 32)
        (ekBytes := List.replicate 1248 0x00) (by
          rw [List.length_replicate]
          decide),
    (mlkem768P256DecapsOracle_reject_of_ct_length_ne zeroMat768 _ (by
      rw [List.length_replicate]
      decide)).2.1,
    (mlkem768X25519DecapsOracle_reject_of_ct_length_ne zeroMat768 _ (by
      rw [List.length_replicate]
      decide)).2.1,
    (mlkem1024P384DecapsOracle_reject_of_ct_length_ne zeroMat1024 _ (by
      rw [List.length_replicate]
      decide)).2.1,
    (mlkem768P256DecapsOracle_reject_of_invalid_point zeroMat768 _ _ _
      (List.length_replicate ..) (List.length_replicate ..) hbad256).2.1,
    (mlkem1024P384DecapsOracle_reject_of_invalid_point zeroMat1024 _ _ _
      (List.length_replicate ..) (List.length_replicate ..) hbad384).2.1,
    (mlkem768X25519DecapsOracle_reject_of_allZero zeroMat768 _ _ _
      (List.length_replicate ..) (by decide) (hallZero _)).2.1,
    mlkem768X25519KEM_encaps_reject_of_allZero zeroMat768 (List.length_replicate ..) (by decide)
      (fun skE => hallZero skE.toList)⟩

/-- Pointwise bounded-noise correctness engine witness on a zero-noise oracle over
`x25519NominalGroup` (real pinned-`fipsMLKEMByteOracles` witnesses for all three profiles are
kernel-checked in `CslibFrontierTests.Crypto.Vectors.CFRGConcreteHybridKEMs`). -/
private example :
    let zeroS32 : Seed32 := fun _ => 0
    let zeroO : MLKEMByteOracles mlkem768 mlkem768_isStandard :=
      { expandKeySeed := fun _ => (zeroS32, zeroS32)
        hashEK := fun _ => zeroS32
        deriveKeyCoins := fun _ _ => (zeroS32, zeroS32)
        rejectKey := fun _ _ => zeroS32
        expandMatrix := zeroMat768
        expandKeyNoise := fun _ => (0, 0)
        expandEncNoise := fun _ => (0, 0, 0) }
    ∃ ekBytes ctBytes ssBytes : List Byte,
      (cgByteKEM (mlkemByteComponentKEM zeroO) (mlkemByteSizes mlkem768 mlkem768_isStandard)
        x25519NominalGroup x25519Sizes 32 (fun _ => List.replicate 96 0x00) Keccak.sha3256
        xWingLabel (FixedBytes.sampleList 32)).deriveKeyPair (List.replicate 32 0x00) =
          some (ekBytes, List.replicate 32 0x00) ∧
      some (ctBytes, ssBytes) ∈ (ProbComp.eval ((cgByteKEM (mlkemByteComponentKEM zeroO)
        (mlkemByteSizes mlkem768 mlkem768_isStandard) x25519NominalGroup x25519Sizes 32
        (fun _ => List.replicate 96 0x00) Keccak.sha3256 xWingLabel
        (FixedBytes.sampleList 32)).encaps ekBytes)).support ∧
      (cgByteKEM (mlkemByteComponentKEM zeroO) (mlkemByteSizes mlkem768 mlkem768_isStandard)
        x25519NominalGroup x25519Sizes 32 (fun _ => List.replicate 96 0x00) Keccak.sha3256
        xWingLabel (FixedBytes.sampleList 32)).decaps (List.replicate 32 0x00) ctBytes =
          some ssBytes := by
  intro zeroS32 zeroO
  let pqSeed : MLKEMSeed := ⟨zeroS32, zeroS32⟩
  have henc : encodeMLKEMSeed pqSeed = List.replicate 64 0x00 := by decide +kernel
  have hprg : prgExpandSeedBytes 32 64 32 (fun _ => List.replicate 96 0x00)
      (List.replicate 32 0x00) = some (encodeMLKEMSeed pqSeed, List.replicate 32 0x00) := by
    rw [henc]
    decide +kernel
  have hrand : x25519NominalGroup.randomScalar (List.replicate 32 0x00) =
      some (FixedBytes.ofListExact (List.replicate 32 0x00) (List.length_replicate ..)) := by
    simp only [x25519NominalGroup, List.length_replicate, ↓reduceDIte]
  have hnoise : ∀ i : Fin mlkem768.n,
      (decryptionNoise mlkem768 (zeroMat768 zeroS32) 0 0 0 0 0
        (seed32ToMsgBits mlkem768_isStandard zeroS32) i).valMinAbs.natAbs ≤ 200 := fun i => by
    simp only [decryptionNoise, encryptRaw, moduleLWEKeyGen, moduleSISMap, innerPoly_zero_right,
      compressCiphertext, decompressCiphertext, Pi.zero_apply, Pi.sub_apply, add_zero, sub_zero,
      zero_add, compressPoly_apply, decompressPoly_apply, messagePoly]
    cases seed32ToMsgBits mlkem768_isStandard zeroS32 i <;> decide
  obtain ⟨hdk, ssBytes, hsupp, hdec⟩ :=
    cgByteKEM_mlkem_decaps_encaps_of_noise_le zeroO x25519NominalGroup x25519Sizes 32
      (fun _ => List.replicate 96 0x00) Keccak.sha3256 xWingLabel (FixedBytes.sampleList 32)
      x25519NominalGroup_lawful x25519NominalGroup_byteWellFormed hprg hrand zeroS32
      (FixedBytes.mem_support_sampleList_iff.mpr (List.length_replicate ..)) hrand (B := 200)
      (by decide) hnoise
  exact ⟨_, _, ssBytes, hdk, hsupp, hdec⟩

/-- Positive NTT wire-format witness and FIPS 203 Section 7.2 rejection boundary directly at the
hybrid `cgByteKEM` / `mlkem768X25519KEM` layer:
1. On a unit-polynomial oracle (`A = 0`, `s = 0`, `e[0] = (1, 0, ..., 0)`), `deriveKeyPair` emits
   a hybrid encapsulation key whose PQ prefix decodes in the NTT domain with coefficient `(0, 2) =
   1` (rather than raw coefficient-domain `0`).
2. `mlkem768X25519KEM.encaps` explicitly rejects a 1216-byte hybrid encapsulation key whose
   1184-byte ML-KEM-768 prefix is all `0xff` (`rawCoefficient = 4095 ≥ 3329`). -/
private example :
    let zeroS32 : Seed32 := fun _ => 0
    let unitPoly : Fin mlkem768.n → ZMod mlkem768.q := fun j => if j.val = 0 then 1 else 0
    let unitO : MLKEMByteOracles mlkem768 mlkem768_isStandard :=
      { expandKeySeed := fun _ => (zeroS32, zeroS32)
        hashEK := fun _ => zeroS32
        deriveKeyCoins := fun _ _ => (zeroS32, zeroS32)
        rejectKey := fun _ _ => zeroS32
        expandMatrix := zeroMat768
        expandKeyNoise := fun _ => (0, fun i => if i.val = 0 then unitPoly else 0)
        expandEncNoise := fun _ => (0, 0, 0) }
    let hybridKEM := cgByteKEM (mlkemByteComponentKEM unitO) mlkem768ByteSizes
      x25519NominalGroup x25519Sizes 32 (fun _ => List.replicate 96 0x00) Keccak.sha3256
      xWingLabel (FixedBytes.sampleList 32)
    (∃ ekBytes ekPQ, hybridKEM.deriveKeyPair (List.replicate 32 0x00) =
        some (ekBytes, List.replicate 32 0x00) ∧
      decodeEncapsKeyBytes mlkem768_isStandard (ekBytes.take 1184) = some ekPQ ∧
      ekPQ.t ⟨0, by decide⟩ ⟨2, by decide⟩ = 1) ∧
    ProbComp.eval ((mlkem768X25519KEM zeroMat768).encaps
      (List.replicate 1184 0xff ++ List.replicate 32 0x00)) = PMF.pure none := by
  intro zeroS32 unitPoly unitO hybridKEM
  have hrej : ProbComp.eval ((mlkem768X25519KEM zeroMat768).encaps
      (List.replicate 1184 0xff ++ List.replicate 32 0x00)) = PMF.pure none := by
    unfold mlkem768X25519KEM
    refine cgByteKEM_encaps_eval_eq_pure_none_of_pq_none (mlkem768ComponentKEM zeroMat768)
      mlkem768ByteSizes x25519NominalGroup x25519Sizes 32 (fun s => Keccak.shake256 s 96)
      Keccak.sha3256 xWingLabel (FixedBytes.sampleList 32)
      (ekPQ := List.replicate 1184 0xff) (ekTrad := List.replicate 32 0x00)
      (List.length_replicate ..) (List.length_replicate ..) ?_
    simp only [mlkem768ComponentKEM, mlkemByteComponentKEM, mlkemEncaps]
    rw [show (1184 : ℕ) = ekByteLength mlkem768 mlkem768_isStandard from rfl,
      decodeEncapsKeyBytes_replicate_allFF mlkem768_isStandard]
  refine ⟨?_, hrej⟩
  let pqSeed : MLKEMSeed := ⟨zeroS32, zeroS32⟩
  have hprg : prgExpandSeedBytes 32 64 32 (fun _ => List.replicate 96 0x00)
      (List.replicate 32 0x00) = some (encodeMLKEMSeed pqSeed, List.replicate 32 0x00) := by
    rw [show encodeMLKEMSeed pqSeed = List.replicate 64 0x00 by decide +kernel]
    decide +kernel
  have hrand : x25519NominalGroup.randomScalar (List.replicate 32 0x00) =
      some (FixedBytes.ofListExact (List.replicate 32 0x00) (List.length_replicate ..)) := by
    simp only [x25519NominalGroup, List.length_replicate, ↓reduceDIte]
  have hder : hybridKEM.deriveKeyPair (List.replicate 32 0x00) =
      some ((mlkemKeyGenInternal unitO pqSeed).1 ++
        x25519NominalGroup.publicKey
          (FixedBytes.ofListExact (List.replicate 32 0x00) (List.length_replicate ..)),
        List.replicate 32 0x00) := by
    simp only [hybridKEM, cgByteKEM, wrapWireByteKEM, List.length_replicate, ↓reduceIte,
      cgComponentKEM, ugComponentKEM, expandDecapsKeyG, mlkem768ByteSizes,
      x25519Sizes, hprg, Option.bind_some, mlkemByteComponentKEM, mlkemDeriveKeyPair,
      decodeMLKEMSeed_encode, Option.map_some, NominalGroup.deriveKeyPair, hrand,
      HybridSecretKey.publicKey, encodeHybridPublicKeyBytes]
  refine ⟨_, ⟨fun i => nttPoly mlkem768_isStandard ((mlkemKeyGenInternal unitO pqSeed).2.pk.2 i),
      (unitO.expandKeySeed pqSeed.d).1⟩, hder, ?_, ?_⟩
  · rw [show (1184 : ℕ) = ekByteLength mlkem768 mlkem768_isStandard from rfl,
      List.take_left' (length_mlkemKeyGenInternal_fst unitO pqSeed)]
    exact decodeEncapsKeyBytes_mlkemKeyGenInternal unitO pqSeed
  · have hpk : (mlkemKeyGenInternal unitO pqSeed).2.pk.2 ⟨0, by decide⟩ = unitPoly := by
      funext j
      simp only [mlkemKeyGenInternal, unitO, moduleLWEKeyGen, moduleSISMap, Pi.add_apply,
        Pi.zero_apply, negacyclicMul_zero, Finset.sum_const_zero, zero_add, ↓reduceIte]
    dsimp only
    rw [hpk]
    exact (congrFun (nttPoly_eq_ntt mlkem768_isStandard _) ⟨2, by decide⟩).trans
      ((ntt_unitPoly ⟨2, by decide⟩).trans rfl)

end BoundaryWitnesses

end Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete
