/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Framing
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.NominalGroup
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.StatisticalDistance.Zero
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Seeded Component KEMs, Shared-Seed Key Generation, and Post-PRG Key-Derivation Closeness

This module formalizes the seeded component KEM interface and the shared-seed vs. expanded
key-generation formats of [ConnollyBarnesGrubbs2026], Sections 4.1, 4.3, 5.1.1, 5.1.2, and 5.2,
together with the `DeriveKeyPair` / `GenerateKeyPair` distribution requirement and post-PRG
statistical-distance hop of PR `#130`, Sections 4.1 and 6.4.1.

In [ConnollyBarnesGrubbs2026], Section 5.2, the default hybrid decapsulation key is a single
shared seed expanded by a `PRG` into component seeds (`expandDecapsKeyG` for `UG`/`CG`,
`expandDecapsKeyK` for `UK`/`CK`), whereas the alternative expanded format stores
`HybridSecretKey` (`(dk_PQ, dk_T, ek_PQ, ek_T)`) generated independently by the components.
PR `#130` Section 6.4.1 bridges the two formats in two steps:
1. a computational `PRG` hop replacing `expandSeed <$> sampleSeedH` by independent component seeds
   `(s₁, s₂)` (certified at the word level in the sibling `SharedSeedCCA2` and `SharedSeedROMCCA2`
   modules), and
2. an information-theoretic post-PRG key-derivation hop replacing `KEM_PQ.DeriveKeyPair` and
   `Group_T.RandomScalar` (for `G`) or `KEM_T.DeriveKeyPair` (for `K`) on independent fresh seeds
   with `generateExpandedKeyPairG` / `generateExpandedKeyPairK` (`closeTo_expandedKeyDistG`,
   `closeTo_expandedKeyDistK`, and exact zero-error corollaries `eval_expandedKeyDistG_eq_of_exact`,
   `eval_expandedKeyDistK_eq_of_exact`).

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ComponentKEM`: component KEM interface with fallible
  `generateKeyPair`, deterministic fallible `deriveKeyPair`, fallible `encaps`, and fallible
  `decaps` ([ConnollyBarnesGrubbs2026], Section 4.1 and PR `#130` Section 5.7), plus
  `KEM.toComponentKEM` bridging from `Cslib.Crypto.KEM`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.ComponentKEM.Correct`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ComponentKEM.ByteSizes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.ComponentKEM.ByteWellFormed`: conditional exact
  correctness (`δ = 0` conditioned on `some`) and fixed-width byte-length invariants.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.SharedSeedKeyPair`: named `(ek, dk)` key pair in the
  shared-seed format.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.expandDecapsKeyG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.expandDecapsKeyK`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.deriveKeyPairG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.deriveKeyPairK`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.decapsToEncapsG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.decapsToEncapsK`: shared-seed key expansion and
  derivation subroutines ([ConnollyBarnesGrubbs2026], Sections 5.1.1, 5.1.2, and 5.2).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.generateExpandedKeyPairG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.generateExpandedKeyPairK`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.expandedKeyDistG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.expandedKeyDistK`: independent expanded-key samplers
  and shared-seed-induced expanded-key distributions.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.prgExpandSeedBytes`: byte-level PRG seed splitter
  checking both input hybrid seed length `nSeedH` and output length `nSeedPQ + nSeedTrad`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.DeriveKeyPairDistEq`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.RandomScalarDistEq`: exact (`ε = 0`)
  distribution-equivalence hypotheses ([ConnollyBarnesGrubbs2026], PR `#130` Section 4.1).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.encOptWordPair`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.splitSeedBits`: canonical optional bit-string pair
  encoding and fixed-width bit-string seed splitter for word-level shared-seed expansion.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.decapsToEncapsG_of_deriveKeyPairG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.decapsToEncapsK_of_deriveKeyPairK`: `DecapsToEncaps`
  recovers the encapsulation key from any derived shared-seed key pair.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.prgExpandSeedBytes_eq_none_iff`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.prgExpandSeedBytes_isSome_of_length`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.length_of_prgExpandSeedBytes_eq_some`: input and
  output byte-length invariants for `prgExpandSeedBytes`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.closeTo_expandedKeyDistG`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.closeTo_expandedKeyDistK`: post-PRG
  statistical-distance (`CloseTo`) bounds transferring per-component derivation closeness (such as
  rejection-sampling error) to expanded hybrid key material.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.eval_expandedKeyDistG_eq_of_exact`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.eval_expandedKeyDistK_eq_of_exact`: exact equality
  of post-PRG expanded key-material distributions when both component derivations are
  distributionally exact.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.computableInPolyTime_splitSeedBits`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.map_splitSeedBits_uniformList`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.deriveKeyPair_indistinguishable_of_exact`:
  polynomial-time, uniform-splitting, and exact-derivation indistinguishability bridges for
  word-level shared-seed transfers.

## References

* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], Sections 4.1, 4.3, 5.1.1, 5.1.2, 5.2, and PR `#130`
  Sections 4.1, 5.7, and 6.4.1.
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner

open Cslib Cslib.Crypto Probability
open scoped ENNReal NNReal

/-! ### Seeded Component KEM Interface -/

/-- A component KEM supporting both fallible randomized `generateKeyPair` and deterministic
fallible `deriveKeyPair`, together with fallible `encaps` and `decaps`
([ConnollyBarnesGrubbs2026], Section 4.1 and PR `#130` Section 5.7). -/
structure ComponentKEM (PK SK CT SS Seed : Type) where
  /-- Fallible randomized key generation `GenerateKeyPair() -> ProbComp (Option (ek, dk))`. -/
  generateKeyPair : ProbComp (Option (PK × SK))
  /-- Deterministic fallible key derivation `DeriveKeyPair(seed) -> Option (ek, dk)`. -/
  deriveKeyPair : Seed → Option (PK × SK)
  /-- Fallible probabilistic encapsulation `Encaps(ek) -> ProbComp (Option (ct, ss))`. -/
  encaps : PK → ProbComp (Option (CT × SS))
  /-- Deterministic fallible decapsulation `Decaps(dk, ct) -> Option ss`. -/
  decaps : SK → CT → Option SS

/-- Lift any `Cslib.Crypto.KEM` into a `ComponentKEM` by supplying its deterministic seed-based
key derivation `derive`. -/
@[expose] def _root_.Cslib.Crypto.KEM.toComponentKEM {PK SK CT SS Seed : Type}
    (E : KEM PK SK CT SS) (derive : Seed → Option (PK × SK)) : ComponentKEM PK SK CT SS Seed where
  generateKeyPair := some <$> E.keyGen
  deriveKeyPair := derive
  encaps pk := some <$> E.encaps pk
  decaps := E.decaps

/-- Exact distribution-equivalence condition for a component KEM ([ConnollyBarnesGrubbs2026],
PR `#130` Section 4.1): `DeriveKeyPair` applied to `sampleSeed` has the exact same law as
`GenerateKeyPair()`. -/
@[expose] def DeriveKeyPairDistEq {PK SK CT SS Seed : Type} (E : ComponentKEM PK SK CT SS Seed)
    (sampleSeed : ProbComp Seed) : Prop :=
  ProbComp.eval (E.deriveKeyPair <$> sampleSeed) = ProbComp.eval E.generateKeyPair

namespace ComponentKEM

variable {PK SK CT SS Seed : Type}

/-- Conditional exact correctness of a `ComponentKEM` (`δ = 0` decryption error conditioned on key
generation/derivation and encapsulation succeeding with `some`): whenever key generation or
derivation returns `some (ek, dk)` and `encaps ek` returns `some (ct, ss)`, deterministic
`decaps dk ct` returns `some ss`. Failure probabilities of fallible key generation or ephemeral
rejection sampling (such as `< 2 ^ (-192)` for P-384) are tracked separately by statistical-distance
or failure bounds rather than forced to `0` here. -/
structure Correct (E : ComponentKEM PK SK CT SS Seed) : Prop where
  /-- Correctness for independently generated key pairs, conditional on non-failing encapsulation.
  -/
  generate_correct :
    ∀ keys, some keys ∈ (ProbComp.eval E.generateKeyPair).support →
      ∀ ct ss, some (ct, ss) ∈ (ProbComp.eval (E.encaps keys.1)).support →
        E.decaps keys.2 ct = some ss
  /-- Correctness for deterministically derived key pairs, conditional on non-failing encapsulation.
  -/
  derive_correct :
    ∀ seed keys, E.deriveKeyPair seed = some keys →
      ∀ ct ss, some (ct, ss) ∈ (ProbComp.eval (E.encaps keys.1)).support →
        E.decaps keys.2 ct = some ss

/-- Construct `ComponentKEM.Correct` when `generateKeyPair` is backed by a `Cslib.Crypto.KEM`
satisfying `KEM.Correct` and `deriveKeyPair` only emits keys whose encapsulations also decapsulate
correctly. -/
theorem Correct.of_kem {E : KEM PK SK CT SS} {derive : Seed → Option (PK × SK)}
    (hCorr : E.Correct)
    (hDerive : ∀ seed keys, derive seed = some keys →
      ∀ ck ∈ (ProbComp.eval (E.encaps keys.1)).support, E.decaps keys.2 ck.1 = some ck.2) :
    (E.toComponentKEM derive).Correct where
  generate_correct keys hkeys ct ss hout := by
    supp_cases hkeys [KEM.toComponentKEM] with ⟨keys', hkeys', hEq⟩
    cases hEq
    supp_cases hout [KEM.toComponentKEM] with ⟨ck, hck, hckEq⟩
    cases hckEq
    exact hCorr keys hkeys' (ct, ss) hck
  derive_correct seed keys hseed ct ss hout := by
    supp_cases hout [KEM.toComponentKEM] with ⟨ck, hck, hckEq⟩
    cases hckEq
    exact hDerive seed keys hseed (ct, ss) hck

/-- Construct `ComponentKEM.Correct` when `generateKeyPair` has the exact same law as
`deriveKeyPair <$> sampleSeed` (`DeriveKeyPairDistEq`) and `deriveKeyPair` satisfies
`derive_correct` (covering both infallible seed derivation like ML-KEM and fallible
rejection-sampling shared-seed key generation). -/
theorem Correct.of_derive_eq {E : ComponentKEM PK SK CT SS Seed}
    {sampleSeed : ProbComp Seed}
    (hGen : DeriveKeyPairDistEq E sampleSeed)
    (hDerive : ∀ seed keys, E.deriveKeyPair seed = some keys →
      ∀ ct ss, some (ct, ss) ∈ (ProbComp.eval (E.encaps keys.1)).support →
        E.decaps keys.2 ct = some ss) :
    E.Correct where
  generate_correct keys hkeys ct ss hout := by
    rw [← hGen] at hkeys
    simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hkeys
    obtain ⟨seed, _, hseed⟩ := hkeys
    exact hDerive seed keys hseed ct ss hout
  derive_correct := hDerive

/-- Fixed byte-length parameters of a byte-serialized component KEM ([ConnollyBarnesGrubbs2026],
Section 4.1). -/
structure ByteSizes where
  /-- Key seed length in bytes (`Nseed`). -/
  nSeed : ℕ
  /-- Encapsulation key length in bytes (`Nek`). -/
  nEK : ℕ
  /-- Decapsulation key length in bytes (`Ndk`). -/
  nDK : ℕ
  /-- Ciphertext length in bytes (`Nct`). -/
  nCT : ℕ
  /-- Shared secret length in bytes (`Nss`). -/
  nSS : ℕ
  deriving DecidableEq, Repr

/-- Fixed-width byte-length contract for a byte-serialized `ComponentKEM`
([ConnollyBarnesGrubbs2026], Sections 4.1 and 6.5.2). -/
structure ByteWellFormed
    (E : ComponentKEM (List Byte) (List Byte) (List Byte) (List Byte) (List Byte))
    (sizes : ByteSizes) : Prop where
  /-- Every generated key pair has lengths `(nEK, nDK)`. -/
  generate_lengths : ∀ keys, some keys ∈ (ProbComp.eval E.generateKeyPair).support →
    keys.1.length = sizes.nEK ∧ keys.2.length = sizes.nDK
  /-- `deriveKeyPair` accepts only `nSeed`-byte seeds and produces `(nEK, nDK)`-byte keys. -/
  derive_lengths : ∀ seed keys, E.deriveKeyPair seed = some keys →
    seed.length = sizes.nSeed ∧ keys.1.length = sizes.nEK ∧ keys.2.length = sizes.nDK
  /-- Every accepted encapsulation output has lengths `(nCT, nSS)` from an `nEK`-byte key. -/
  encaps_lengths : ∀ ek ct ss, some (ct, ss) ∈ (ProbComp.eval (E.encaps ek)).support →
    ek.length = sizes.nEK ∧ ct.length = sizes.nCT ∧ ss.length = sizes.nSS
  /-- Every accepted decapsulation output has length `nSS` and came from an `nDK`-byte decapsulation
  key and `nCT`-byte ciphertext. -/
  decaps_lengths : ∀ dk ct ss, E.decaps dk ct = some ss →
    dk.length = sizes.nDK ∧ ct.length = sizes.nCT ∧ ss.length = sizes.nSS

end ComponentKEM

/-! ### Shared-Seed vs. Expanded Key Formats -/

/-- A hybrid key pair in the default shared-seed format ([ConnollyBarnesGrubbs2026], Section 5.2),
storing the hybrid encapsulation key `ek` alongside the compact seed `dk`. -/
@[ext] structure SharedSeedKeyPair (PK Seed : Type) where
  /-- Hybrid encapsulation key `ek_H`. -/
  ek : PK
  /-- Shared seed used as the hybrid decapsulation key `dk_H = seed`. -/
  dk : Seed
  deriving DecidableEq, Repr

/-- Extract the hybrid public key from an expanded `HybridSecretKey`. -/
@[expose] def HybridSecretKey.publicKey {SK₁ SK₂ PK₁ PK₂ : Type}
    (sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂) : HybridPublicKey PK₁ PK₂ :=
  ⟨sk.pkPQ, sk.pkTrad⟩

/-- `expandDecapsKeyG` ([ConnollyBarnesGrubbs2026], Section 5.1.1 and PR `#130` Section 5.7):
expand a hybrid seed via `expandSeed` into `(seed_PQ, seed_T)`, derive `(ek_PQ, dk_PQ)` and
`(ek_T, dk_T)` via `groupT.deriveKeyPair`. Returns `none` if any derivation step fails. -/
@[expose] def expandDecapsKeyG {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ SeedH : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (seed : SeedH) :
    Option (HybridSecretKey SK₁ Scalar PK₁ WireElem) :=
  (expandSeed seed).bind fun seeds =>
    (kemPQ.deriveKeyPair seeds.1).bind fun pq =>
      (groupT.deriveKeyPair seeds.2).map fun grp =>
        ⟨pq.2, grp.dk, pq.1, grp.ek⟩

/-- Exact characterization of `expandDecapsKeyG kemPQ groupT expandSeed seed = some sk`. -/
theorem expandDecapsKeyG_eq_some_iff
    {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ SeedH : Type}
    {kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁}
    {groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂}
    {expandSeed : SeedH → Option (Seed₁ × Seed₂)} {seed : SeedH}
    {sk : HybridSecretKey SK₁ Scalar PK₁ WireElem} :
    expandDecapsKeyG kemPQ groupT expandSeed seed = some sk ↔
      ∃ s₁ s₂ ekPQ dkPQ dkT,
        expandSeed seed = some (s₁, s₂) ∧
        kemPQ.deriveKeyPair s₁ = some (ekPQ, dkPQ) ∧
        groupT.randomScalar s₂ = some dkT ∧
        sk = ⟨dkPQ, dkT, ekPQ, groupT.publicKey dkT⟩ := by
  simp only [expandDecapsKeyG, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨s₁, s₂⟩, hs, ⟨ekPQ, dkPQ⟩, hpq, grp, hgrp, rfl⟩
    obtain ⟨hdkT, hekT⟩ := groupT.deriveKeyPair_eq_some_iff.mp hgrp
    exact ⟨s₁, s₂, ekPQ, dkPQ, grp.dk, hs, hpq, hdkT, by rw [hekT]⟩
  · rintro ⟨s₁, s₂, ekPQ, dkPQ, dkT, hs, hpq, hdkT, rfl⟩
    exact ⟨(s₁, s₂), hs, (ekPQ, dkPQ), hpq, ⟨groupT.publicKey dkT, dkT⟩,
      groupT.deriveKeyPair_eq_some_iff.mpr ⟨hdkT, rfl⟩, rfl⟩

/-- `expandDecapsKeyK` ([ConnollyBarnesGrubbs2026], Section 5.1.2 and PR `#130` Section 5.7):
expand a hybrid seed via `expandSeed` into `(seed_PQ, seed_T)` and derive both component key pairs.
Returns `none` if any derivation step fails. -/
@[expose] def expandDecapsKeyK {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ SeedH : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (seed : SeedH) :
    Option (HybridSecretKey SK₁ SK₂ PK₁ PK₂) :=
  (expandSeed seed).bind fun seeds =>
    (kemPQ.deriveKeyPair seeds.1).bind fun pq =>
      (kemTrad.deriveKeyPair seeds.2).map fun trad =>
        ⟨pq.2, trad.2, pq.1, trad.1⟩

/-- Exact characterization of `expandDecapsKeyK kemPQ kemTrad expandSeed seed = some sk`. -/
theorem expandDecapsKeyK_eq_some_iff
    {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ SeedH : Type}
    {kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁}
    {kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂}
    {expandSeed : SeedH → Option (Seed₁ × Seed₂)} {seed : SeedH}
    {sk : HybridSecretKey SK₁ SK₂ PK₁ PK₂} :
    expandDecapsKeyK kemPQ kemTrad expandSeed seed = some sk ↔
      ∃ s₁ s₂ ekPQ dkPQ ekT dkT,
        expandSeed seed = some (s₁, s₂) ∧
        kemPQ.deriveKeyPair s₁ = some (ekPQ, dkPQ) ∧
        kemTrad.deriveKeyPair s₂ = some (ekT, dkT) ∧
        sk = ⟨dkPQ, dkT, ekPQ, ekT⟩ := by
  simp only [expandDecapsKeyK, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨s₁, s₂⟩, hs, ⟨ekPQ, dkPQ⟩, hpq, ⟨ekT, dkT⟩, htrad, rfl⟩
    exact ⟨s₁, s₂, ekPQ, dkPQ, ekT, dkT, hs, hpq, htrad, rfl⟩
  · rintro ⟨s₁, s₂, ekPQ, dkPQ, ekT, dkT, hs, hpq, htrad, rfl⟩
    exact ⟨(s₁, s₂), hs, (ekPQ, dkPQ), hpq, (ekT, dkT), htrad, rfl⟩

/-- Nominal-group `DeriveKeyPair(seed)` ([ConnollyBarnesGrubbs2026], Sections 5.3 and 5.5):
returns `⟨⟨ek_PQ, ek_T⟩, seed⟩` when `expandDecapsKeyG` succeeds, and `none` otherwise. -/
@[expose] def deriveKeyPairG {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ SeedH : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (seed : SeedH) :
    Option (SharedSeedKeyPair (HybridPublicKey PK₁ WireElem) SeedH) :=
  (expandDecapsKeyG kemPQ groupT expandSeed seed).map fun sk => ⟨sk.publicKey, seed⟩

/-- Traditional-KEM `DeriveKeyPair(seed)` ([ConnollyBarnesGrubbs2026], Sections 5.4 and 5.6):
returns `⟨⟨ek_PQ, ek_T⟩, seed⟩` when `expandDecapsKeyK` succeeds, and `none` otherwise. -/
@[expose] def deriveKeyPairK {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ SeedH : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (seed : SeedH) :
    Option (SharedSeedKeyPair (HybridPublicKey PK₁ PK₂) SeedH) :=
  (expandDecapsKeyK kemPQ kemTrad expandSeed seed).map fun sk => ⟨sk.publicKey, seed⟩

/-- `DecapsToEncaps(dk)` for nominal-group frameworks ([ConnollyBarnesGrubbs2026], Section 5.2). -/
@[expose] def decapsToEncapsG {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ SeedH : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (dk : SeedH) :
    Option (HybridPublicKey PK₁ WireElem) :=
  (deriveKeyPairG kemPQ groupT expandSeed dk).map SharedSeedKeyPair.ek

/-- `DecapsToEncaps(dk)` for traditional-KEM frameworks ([ConnollyBarnesGrubbs2026], Section 5.2).
-/
@[expose] def decapsToEncapsK {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ SeedH : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (dk : SeedH) :
    Option (HybridPublicKey PK₁ PK₂) :=
  (deriveKeyPairK kemPQ kemTrad expandSeed dk).map SharedSeedKeyPair.ek

/-- `decapsToEncapsG` recovers the encapsulation key from any derived key pair. -/
theorem decapsToEncapsG_of_deriveKeyPairG
    {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ SeedH : Type}
    {kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁}
    {groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂}
    {expandSeed : SeedH → Option (Seed₁ × Seed₂)} {seed : SeedH}
    {kp : SharedSeedKeyPair (HybridPublicKey PK₁ WireElem) SeedH}
    (h : deriveKeyPairG kemPQ groupT expandSeed seed = some kp) :
    decapsToEncapsG kemPQ groupT expandSeed kp.dk = some kp.ek := by
  simp only [deriveKeyPairG, Option.map_eq_some_iff] at h
  obtain ⟨sk, hsk, rfl⟩ := h
  simp only [decapsToEncapsG, deriveKeyPairG, hsk, Option.map_some]

/-- `decapsToEncapsK` recovers the encapsulation key from any derived key pair. -/
theorem decapsToEncapsK_of_deriveKeyPairK
    {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ SeedH : Type}
    {kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁}
    {kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂}
    {expandSeed : SeedH → Option (Seed₁ × Seed₂)} {seed : SeedH}
    {kp : SharedSeedKeyPair (HybridPublicKey PK₁ PK₂) SeedH}
    (h : deriveKeyPairK kemPQ kemTrad expandSeed seed = some kp) :
    decapsToEncapsK kemPQ kemTrad expandSeed kp.dk = some kp.ek := by
  simp only [deriveKeyPairK, Option.map_eq_some_iff] at h
  obtain ⟨sk, hsk, rfl⟩ := h
  simp only [decapsToEncapsK, deriveKeyPairK, hsk, Option.map_some]

/-- Independent key generation in the expanded key format for nominal-group frameworks (`UG`/`CG`,
[ConnollyBarnesGrubbs2026], Section 5.2), delegating traditional key generation to
`groupT.generateKeyPair`. -/
@[expose] def generateExpandedKeyPairG {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂) :
    ProbComp (Option (HybridPublicKey PK₁ WireElem × HybridSecretKey SK₁ Scalar PK₁ WireElem)) := do
  let pq? ← kemPQ.generateKeyPair
  let grp ← groupT.generateKeyPair
  return pq?.map fun pq => (⟨pq.1, grp.ek⟩, ⟨pq.2, grp.dk, pq.1, grp.ek⟩)

/-- Independent key generation in the expanded key format for traditional-KEM frameworks (`UK`/`CK`,
[ConnollyBarnesGrubbs2026], Section 5.2). -/
@[expose] def generateExpandedKeyPairK {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂) :
    ProbComp (Option (HybridPublicKey PK₁ PK₂ × HybridSecretKey SK₁ SK₂ PK₁ PK₂)) := do
  let pq? ← kemPQ.generateKeyPair
  let trad? ← kemTrad.generateKeyPair
  return pq?.bind fun pq => trad?.map fun trad => (⟨pq.1, trad.1⟩, ⟨pq.2, trad.2, pq.1, trad.1⟩)

/-- Expanded component key material induced by shared-seed `GenerateKeyPair()` for nominal-group
frameworks (`UG`/`CG`). -/
@[expose] def expandedKeyDistG {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ SeedH : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (sampleSeed : ProbComp SeedH) :
    ProbComp (Option (HybridSecretKey SK₁ Scalar PK₁ WireElem)) :=
  expandDecapsKeyG kemPQ groupT expandSeed <$> sampleSeed

/-- Expanded component key material induced by shared-seed `GenerateKeyPair()` for traditional-KEM
frameworks (`UK`/`CK`). -/
@[expose] def expandedKeyDistK {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ SeedH : Type}
    (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
    (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)
    (expandSeed : SeedH → Option (Seed₁ × Seed₂)) (sampleSeed : ProbComp SeedH) :
    ProbComp (Option (HybridSecretKey SK₁ SK₂ PK₁ PK₂)) :=
  expandDecapsKeyK kemPQ kemTrad expandSeed <$> sampleSeed

/-- Byte-level PRG seed splitter checking that `seed` has exact hybrid seed length `nSeedH` and
splitting `prg seed` into `(nSeedPQ, nSeedTrad)` bytes ([ConnollyBarnesGrubbs2026], Sections 4.3,
5.1.1, and 5.1.2). Returns `none` whenever `seed.length ≠ nSeedH` or
`(prg seed).length ≠ nSeedPQ + nSeedTrad`. -/
@[expose] def prgExpandSeedBytes (nSeedH nSeedPQ nSeedTrad : ℕ) (prg : List Byte → List Byte)
    (seed : List Byte) : Option (List Byte × List Byte) :=
  if seed.length = nSeedH then splitBytes nSeedPQ nSeedTrad (prg seed) else none

/-- `prgExpandSeedBytes` fails if and only if the hybrid seed has length other than `nSeedH` or
`prg seed` has length other than `nSeedPQ + nSeedTrad`. -/
@[simp, scoped grind =] theorem prgExpandSeedBytes_eq_none_iff {nSeedH nSeedPQ nSeedTrad : ℕ}
    {prg : List Byte → List Byte} {seed : List Byte} :
    prgExpandSeedBytes nSeedH nSeedPQ nSeedTrad prg seed = none ↔
      seed.length ≠ nSeedH ∨ (prg seed).length ≠ nSeedPQ + nSeedTrad := by
  simp only [prgExpandSeedBytes]
  split_ifs with hSeed
  · simp only [splitBytes_eq_none_iff, hSeed, ne_eq, not_true_eq_false, false_or]
  · simp only [ne_eq, hSeed, not_false_eq_true, true_or]

/-- `prgExpandSeedBytes` always succeeds when `seed` has length `nSeedH` and `prg seed` has length
`nSeedPQ + nSeedTrad`. -/
theorem prgExpandSeedBytes_isSome_of_length {nSeedH nSeedPQ nSeedTrad : ℕ}
    {prg : List Byte → List Byte} {seed : List Byte}
    (hSeed : seed.length = nSeedH) (hPRG : (prg seed).length = nSeedPQ + nSeedTrad) :
    (prgExpandSeedBytes nSeedH nSeedPQ nSeedTrad prg seed).isSome := by
  simp only [prgExpandSeedBytes, hSeed, ↓reduceIte, splitBytes, hPRG, Option.isSome_some]

/-- Every accepted output of `prgExpandSeedBytes` came from an `nSeedH`-byte seed and yields
component seeds of exact lengths `(nSeedPQ, nSeedTrad)`. -/
theorem length_of_prgExpandSeedBytes_eq_some {nSeedH nSeedPQ nSeedTrad : ℕ}
    {prg : List Byte → List Byte} {seed s₁ s₂ : List Byte}
    (h : prgExpandSeedBytes nSeedH nSeedPQ nSeedTrad prg seed = some (s₁, s₂)) :
    seed.length = nSeedH ∧ s₁.length = nSeedPQ ∧ s₂.length = nSeedTrad := by
  simp only [prgExpandSeedBytes] at h
  split_ifs at h with hSeed
  obtain ⟨h1, h2, _⟩ := splitBytes_eq_some_iff.mp h
  exact ⟨hSeed, h1, h2⟩

/-! ### `DeriveKeyPair` / `GenerateKeyPair` Distribution Equivalence & Post-PRG Statistical Hop -/

/-- Exact (`ε = 0`) distribution-equivalence condition for a nominal group's `RandomScalar`
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.4.1): `RandomScalar` applied to `sampleSeed` has
the exact same law as `some <$> sampleScalar`. This exact condition holds for rejection-free groups
such as X25519; rejection-sampling groups such as P-256 and P-384 emit `none` with small positive
failure probability and instead satisfy `CloseTo` at positive statistical distance `εGrp > 0`, fed
directly into `closeTo_expandedKeyDistG`. -/
@[expose] def RandomScalarDistEq {Elem Scalar WireElem Seed SS : Type}
    (G : NominalGroup Elem Scalar WireElem Seed SS) (sampleSeed : ProbComp Seed) : Prop :=
  ProbComp.eval (G.randomScalar <$> sampleSeed) = ProbComp.eval (some <$> G.sampleScalar)

private theorem closeTo_pairedOption {Seed₁ Seed₂ A B R : Type}
    (f₁ : Seed₁ → Option A) (f₂ : Seed₂ → Option B)
    (gen₁ : ProbComp (Option A)) (gen₂ : ProbComp (Option B)) (combine : A → B → R)
    (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    {ε₁ ε₂ : ℝ≥0∞}
    (h₁ : CloseTo (ProbComp.eval (f₁ <$> sampleSeed₁)) (ProbComp.eval gen₁) ε₁)
    (h₂ : CloseTo (ProbComp.eval (f₂ <$> sampleSeed₂)) (ProbComp.eval gen₂) ε₂) :
    CloseTo
      (ProbComp.eval (do
        let s₁ ← sampleSeed₁
        let s₂ ← sampleSeed₂
        return (f₁ s₁).bind fun a => (f₂ s₂).map fun b => combine a b))
      (ProbComp.eval (do
        let a? ← gen₁
        let b? ← gen₂
        return a?.bind fun a => b?.map fun b => combine a b))
      (ε₁ + ε₂) := by
  let optComb : Option A → Option B → Option R :=
    fun a? b? => a?.bind fun a => b?.map fun b => combine a b
  have hL :
      ProbComp.eval (do
        let s₁ ← sampleSeed₁
        let s₂ ← sampleSeed₂
        return (f₁ s₁).bind fun a => (f₂ s₂).map fun b => combine a b) =
      (ProbComp.eval (f₁ <$> sampleSeed₁)).bind fun a? =>
        (ProbComp.eval (f₂ <$> sampleSeed₂)).map fun b? => optComb a? b? := by
    simp only [optComb, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map, PMF.map,
      PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
  have hR :
      ProbComp.eval (do
        let a? ← gen₁
        let b? ← gen₂
        return a?.bind fun a => b?.map fun b => combine a b) =
      (ProbComp.eval gen₁).bind fun a? => (ProbComp.eval gen₂).map fun b? => optComb a? b? := by
    simp only [optComb, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map]
    rfl
  rw [hL, hR]
  exact h₁.bind fun a? _ => h₂.map (optComb a?)

section SharedSeedHybridG

variable {PK₁ SK₁ CT₁ SS₁ Seed₁ Elem Scalar WireElem Seed₂ SS₂ : Type}
variable (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
variable (groupT : NominalGroup Elem Scalar WireElem Seed₂ SS₂)

private theorem option_map_deriveKeyPair_eq_randomScalar (pq : PK₁ × SK₁) (s₂ : Seed₂) :
    (groupT.deriveKeyPair s₂).map
        (fun grp => (⟨pq.2, grp.dk, pq.1, grp.ek⟩ : HybridSecretKey SK₁ Scalar PK₁ WireElem)) =
      (groupT.randomScalar s₂).map
        (fun dkT => ⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩) := by
  simp only [NominalGroup.deriveKeyPair]
  cases groupT.randomScalar s₂ <;> rfl

private theorem eval_map_snd_generateExpandedKeyPairG :
    ProbComp.eval ((fun p? => p?.map Prod.snd) <$> generateExpandedKeyPairG kemPQ groupT) =
      ProbComp.eval (do
        let pq? ← kemPQ.generateKeyPair
        let dkT? ← some <$> groupT.sampleScalar
        return pq?.bind fun pq => dkT?.map fun dkT =>
          (⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩ :
            HybridSecretKey SK₁ Scalar PK₁ WireElem)) := by
  simp only [generateExpandedKeyPairG, NominalGroup.generateKeyPair, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, PMF.bind_bind, Function.comp_apply,
    PMF.pure_bind, Option.map_map, Option.map_some]
  congr 1
  funext pq?
  congr 1
  funext dkT
  cases pq? <;> rfl

private theorem eval_expandedKeyDistG_indep (sampleSeed₁ : ProbComp Seed₁)
    (sampleSeed₂ : ProbComp Seed₂) :
    ProbComp.eval (expandedKeyDistG kemPQ groupT some
        (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return (s₁, s₂))) =
      ProbComp.eval (do
        let s₁ ← sampleSeed₁
        let s₂ ← sampleSeed₂
        return (kemPQ.deriveKeyPair s₁).bind fun pq =>
          (groupT.randomScalar s₂).map fun dkT =>
            (⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩ :
              HybridSecretKey SK₁ Scalar PK₁ WireElem)) := by
  simp only [expandedKeyDistG, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
    PMF.bind_bind, PMF.pure_bind, Function.comp_apply, expandDecapsKeyG, Option.bind_some,
    option_map_deriveKeyPair_eq_randomScalar]

/-- **Post-PRG statistical-distance key-derivation bound (`UG`/`CG`)**
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.4.1, Step 2): after the computational `PRG` hop
replaces the shared seed with independent component seeds `(s₁, s₂)` (word-level PPT-certified
reductions are provided in the sibling `SharedSeedROMCCA2` module), `CloseTo` bounds on
`KEM_PQ.DeriveKeyPair` and `Group_T.RandomScalar` (such as rejection-sampling error for P-256 /
P-384) add to bound the statistical distance to `generateExpandedKeyPairG`. -/
theorem closeTo_expandedKeyDistG
    (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    {εPQ εGrp : ℝ≥0}
    (hPQ : CloseTo (ProbComp.eval (kemPQ.deriveKeyPair <$> sampleSeed₁))
      (ProbComp.eval kemPQ.generateKeyPair) εPQ)
    (hGrp : CloseTo (ProbComp.eval (groupT.randomScalar <$> sampleSeed₂))
      (ProbComp.eval (some <$> groupT.sampleScalar)) εGrp) :
    CloseTo
      (ProbComp.eval (expandedKeyDistG kemPQ groupT some
        (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return (s₁, s₂))))
      (ProbComp.eval ((fun p? => p?.map Prod.snd) <$> generateExpandedKeyPairG kemPQ groupT))
      (εPQ + εGrp : ℝ≥0) := by
  rw [eval_expandedKeyDistG_indep, eval_map_snd_generateExpandedKeyPairG, ENNReal.coe_add]
  exact closeTo_pairedOption kemPQ.deriveKeyPair groupT.randomScalar
    kemPQ.generateKeyPair (some <$> groupT.sampleScalar)
    (fun pq dkT => (⟨pq.2, dkT, pq.1, groupT.publicKey dkT⟩ :
      HybridSecretKey SK₁ Scalar PK₁ WireElem))
    sampleSeed₁ sampleSeed₂ hPQ hGrp

/-- When both `KEM_PQ.DeriveKeyPair` and `Group_T.RandomScalar` satisfy exact `DeriveKeyPairDistEq`
/ `RandomScalarDistEq` on independent seeds, post-PRG key derivation produces the exact same
expanded key-material distribution as `generateExpandedKeyPairG` (`UG`/`CG`). -/
theorem eval_expandedKeyDistG_eq_of_exact
    (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    (hPQ : DeriveKeyPairDistEq kemPQ sampleSeed₁)
    (hGrp : RandomScalarDistEq groupT sampleSeed₂) :
    ProbComp.eval (expandedKeyDistG kemPQ groupT some
        (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return (s₁, s₂))) =
      ProbComp.eval ((fun p? => p?.map Prod.snd) <$> generateExpandedKeyPairG kemPQ groupT) :=
  closeTo_zero_iff.mp <| by
    simpa only [add_zero, ENNReal.coe_zero] using
      closeTo_expandedKeyDistG kemPQ groupT sampleSeed₁ sampleSeed₂ (εPQ := 0) (εGrp := 0)
        (closeTo_zero_iff.mpr hPQ) (closeTo_zero_iff.mpr hGrp)

end SharedSeedHybridG

section SharedSeedHybridK

variable {PK₁ SK₁ CT₁ SS₁ Seed₁ PK₂ SK₂ CT₂ SS₂ Seed₂ : Type}
variable (kemPQ : ComponentKEM PK₁ SK₁ CT₁ SS₁ Seed₁)
variable (kemTrad : ComponentKEM PK₂ SK₂ CT₂ SS₂ Seed₂)

private theorem eval_map_snd_generateExpandedKeyPairK :
    ProbComp.eval ((fun p? => p?.map Prod.snd) <$> generateExpandedKeyPairK kemPQ kemTrad) =
      ProbComp.eval (do
        let pq? ← kemPQ.generateKeyPair
        let trad? ← kemTrad.generateKeyPair
        return pq?.bind fun pq => trad?.map fun trad =>
          (⟨pq.2, trad.2, pq.1, trad.1⟩ :
            HybridSecretKey SK₁ SK₂ PK₁ PK₂)) := by
  simp only [generateExpandedKeyPairK, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.map, PMF.bind_bind, Function.comp_apply, PMF.pure_bind]
  congr 1
  funext pq?
  congr 1
  funext trad?
  cases pq? <;> cases trad? <;> rfl

private theorem eval_expandedKeyDistK_indep (sampleSeed₁ : ProbComp Seed₁)
    (sampleSeed₂ : ProbComp Seed₂) :
    ProbComp.eval (expandedKeyDistK kemPQ kemTrad some
        (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return (s₁, s₂))) =
      ProbComp.eval (do
        let s₁ ← sampleSeed₁
        let s₂ ← sampleSeed₂
        return (kemPQ.deriveKeyPair s₁).bind fun pq =>
          (kemTrad.deriveKeyPair s₂).map fun trad =>
            (⟨pq.2, trad.2, pq.1, trad.1⟩ :
              HybridSecretKey SK₁ SK₂ PK₁ PK₂)) := by
  simp only [expandedKeyDistK, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
    PMF.bind_bind, PMF.pure_bind, Function.comp_apply, expandDecapsKeyK, Option.bind_some]

/-- **Post-PRG statistical-distance key-derivation bound (`UK`/`CK`)**
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.4.1, Step 2): after the computational `PRG` hop
replaces the shared seed with independent component seeds `(s₁, s₂)` (word-level PPT-certified
reductions are provided in the sibling `SharedSeedCCA2` module), `CloseTo` bounds on
`KEM_PQ.DeriveKeyPair` and `KEM_T.DeriveKeyPair` add to bound the statistical distance to
`generateExpandedKeyPairK`. -/
theorem closeTo_expandedKeyDistK
    (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    {εPQ εTrad : ℝ≥0}
    (hPQ : CloseTo (ProbComp.eval (kemPQ.deriveKeyPair <$> sampleSeed₁))
      (ProbComp.eval kemPQ.generateKeyPair) εPQ)
    (hTrad : CloseTo (ProbComp.eval (kemTrad.deriveKeyPair <$> sampleSeed₂))
      (ProbComp.eval kemTrad.generateKeyPair) εTrad) :
    CloseTo
      (ProbComp.eval (expandedKeyDistK kemPQ kemTrad some
        (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return (s₁, s₂))))
      (ProbComp.eval ((fun p? => p?.map Prod.snd) <$> generateExpandedKeyPairK kemPQ kemTrad))
      (εPQ + εTrad : ℝ≥0) := by
  rw [eval_expandedKeyDistK_indep, eval_map_snd_generateExpandedKeyPairK, ENNReal.coe_add]
  exact closeTo_pairedOption kemPQ.deriveKeyPair kemTrad.deriveKeyPair
    kemPQ.generateKeyPair kemTrad.generateKeyPair
    (fun pq trad => (⟨pq.2, trad.2, pq.1, trad.1⟩ :
      HybridSecretKey SK₁ SK₂ PK₁ PK₂))
    sampleSeed₁ sampleSeed₂ hPQ hTrad

/-- When both component KEMs satisfy exact `DeriveKeyPairDistEq` on independent seeds, post-PRG key
derivation produces the exact same expanded key-material distribution as `generateExpandedKeyPairK`
(`UK`/`CK`). -/
theorem eval_expandedKeyDistK_eq_of_exact
    (sampleSeed₁ : ProbComp Seed₁) (sampleSeed₂ : ProbComp Seed₂)
    (hPQ : DeriveKeyPairDistEq kemPQ sampleSeed₁)
    (hTrad : DeriveKeyPairDistEq kemTrad sampleSeed₂) :
    ProbComp.eval (expandedKeyDistK kemPQ kemTrad some
        (do let s₁ ← sampleSeed₁; let s₂ ← sampleSeed₂; return (s₁, s₂))) =
      ProbComp.eval ((fun p? => p?.map Prod.snd) <$> generateExpandedKeyPairK kemPQ kemTrad) :=
  closeTo_zero_iff.mp <| by
    simpa only [add_zero, ENNReal.coe_zero] using
      closeTo_expandedKeyDistK kemPQ kemTrad sampleSeed₁ sampleSeed₂ (εPQ := 0) (εTrad := 0)
        (closeTo_zero_iff.mpr hPQ) (closeTo_zero_iff.mpr hTrad)

end SharedSeedHybridK

/-! ### Word-Level Shared-Seed Helpers -/

section WordLevelSharedSeed

open Turing.MultiTapeTM

/-- Framed optional bit-string pair encoding via `encSilentOption (encProd encBits encBits)`
(`none ↦ []`, `some (a, b) ↦ true :: encProd encBits encBits (a, b)`, with first word `a` then
second word `b` both length-framed by `encProd`), used across shared-seed derivation and seed-split
APIs. -/
abbrev encOptWordPair : Option (List Bool × List Bool) ↪ List Bool :=
  encSilentOption (encProd encBits encBits)

/-- Split a bit string `w` of exact length `n₁ + n₂` into `(w.take n₁, w.drop n₁)`, returning
`none` if `w.length ≠ n₁ + n₂`. -/
@[expose] def splitSeedBits (n₁ n₂ : ℕ) (w : List Bool) : Option (List Bool × List Bool) :=
  if w.length == n₁ + n₂ then some (w.take n₁, w.drop n₁) else none

/-- Polynomial-time certificate for `splitSeedBits`. -/
@[fun_prop]
theorem computableInPolyTime_splitSeedBits {α : Type} {enc : α ↪ List Bool}
    {n₁ n₂ : α → ℕ} {w : α → List Bool}
    (h₁ : ComputableInPolyTime n₁ enc encUnary)
    (h₂ : ComputableInPolyTime n₂ enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => splitSeedBits (n₁ a) (n₂ a) (w a)) enc encOptWordPair := by
  unfold splitSeedBits
  realize_ppt

/-- Mapping a uniform `(n₁ + n₂)`-bit word through `splitSeedBits n₁ n₂` yields independent
uniform `n₁`- and `n₂`-bit seeds wrapped in `some`. -/
theorem map_splitSeedBits_uniformList (n₁ n₂ : ℕ) :
    (BitString.uniformList (n₁ + n₂)).map (splitSeedBits n₁ n₂) =
      ProbComp.eval (do
        let s₁ ← BitString.sampleList n₁
        let s₂ ← BitString.sampleList n₂
        return some (s₁, s₂)) := by
  have h1 : (BitString.uniformList (n₁ + n₂)).map (splitSeedBits n₁ n₂) =
      (BitString.uniformList (n₁ + n₂)).bind fun tape =>
        PMF.pure (some (tape.take n₁, tape.drop n₁)) := by
    rw [PMF.map]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun tape htape => ?_
    have hlen := BitString.length_of_mem_support_uniformList htape
    simp only [Function.comp_def, splitSeedBits, hlen, beq_self_eq_true, ↓reduceIte]
  rw [h1, BitString.uniformList_bind_split n₁ n₂ (fun s₁ s₂ => PMF.pure (some (s₁, s₂)))]
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]

/-- Exact `DeriveKeyPairDistEq` implies `ComputationallyIndistinguishable` on the encoded optional
key-pair ensembles for any family of word-keyed `KEM`s. -/
theorem deriveKeyPair_indistinguishable_of_exact {CT SS : Type}
    (E : ℕ → KEM (List Bool) (List Bool) CT SS) (sLen : ℕ → ℕ)
    (der : ℕ → List Bool → Option (List Bool × List Bool))
    (hEx : ∀ n, DeriveKeyPairDistEq ((E n).toComponentKEM (der n))
      (BitString.sampleList (sLen n))) :
    ComputationallyIndistinguishable
      (fun n => (BitString.uniformList (sLen n)).map fun s => encOptWordPair (der n s))
      (fun n => (ProbComp.eval (E n).keyGen).map fun k => encOptWordPair (some k)) := by
  have heq : (fun n => (BitString.uniformList (sLen n)).map fun s => encOptWordPair (der n s)) =
      (fun n => (ProbComp.eval (E n).keyGen).map fun k => encOptWordPair (some k)) := by
    funext n
    have h := congrArg (PMF.map encOptWordPair) (hEx n)
    simpa only [KEM.toComponentKEM, ProbComp.eval_map, BitString.eval_sampleList,
      PMF.map_comp, Function.comp_def] using h
  rw [heq]
  exact ComputationallyIndistinguishable.refl _

end WordLevelSharedSeed

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

private def trivialComponentKEM : ComponentKEM Byte Byte Byte Byte Byte where
  generateKeyPair := pure (some (0x01, 0x01))
  deriveKeyPair s := some (s, s)
  encaps ek := pure (some (ek, ek))
  decaps dk ct := if dk = ct then some ct else none

private def rejectQuarterKEM : ComponentKEM Byte Byte Byte Byte (Fin 4) where
  generateKeyPair := pure (some (0x01, 0x01))
  deriveKeyPair i := if i = 0 then none else some (0x01, 0x01)
  encaps ek := pure (some (ek, ek))
  decaps dk ct := if dk = ct then some ct else none

private def rejectQuarterGroup : NominalGroup Unit Unit Unit (Fin 4) Unit where
  generator := ()
  serializeElement _ := ()
  deserializeElement _ := some ()
  expElem _ _ := ()
  randomScalar i := if i = 0 then none else some ()
  sampleSeed := ProbComp.unifFin 3
  sampleScalar := pure ()
  elementToSharedSecret _ := some ()
  validScalar _ := True

private theorem closeTo_rejectQuarter {α : Type} (a : α) :
    CloseTo
      (ProbComp.eval ((fun i : Fin 4 => if i = 0 then none else some a) <$> ProbComp.unifFin 3))
      (ProbComp.eval (pure (some a)))
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
  rw [ProbComp.eval_map, ProbComp.eval_unifFin, ProbComp.eval_pure, closeTo_pure_iff,
    PMF.toOuterMeasure_map_apply]
  have hpre : (fun i : Fin 4 => if i = 0 then none else some a) ⁻¹' {some a}ᶜ = {0} := by
    ext i
    fin_cases i <;> simp
  rw [hpre, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]
  simp only [Fintype.card_fin, Nat.cast_ofNat, one_div,
    ENNReal.coe_inv (by norm_num : (4 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat, le_refl]

private example :
    -- 1. Exact key-derivation identities and input-length rejection in `prgExpandSeedBytes`
    DeriveKeyPairDistEq trivialComponentKEM (pure 0x01) ∧
    (expandDecapsKeyK trivialComponentKEM trivialComponentKEM
      (fun s : Byte => some (s, s)) 0x01 = some ⟨0x01, 0x01, 0x01, 0x01⟩) ∧
    decapsToEncapsK trivialComponentKEM trivialComponentKEM
      (fun s : Byte => some (s, s)) 0x01 = some ⟨0x01, 0x01⟩ ∧
    prgExpandSeedBytes 2 1 1 (fun s => s) [0x01] = none ∧
    prgExpandSeedBytes 2 1 1 (fun s => s) [0x01, 0x02] = some ([0x01], [0x02]) ∧
    -- 2. Non-trivial `0 < ε < 1` witness for `closeTo_expandedKeyDist{G,K}` with genuine rejection
    --    on both components (`εPQ = 1/4`, `εGrp = εTrad = 1/4`, sum `1/2 < 1`)
    (0 < ((1 / 4 : ℝ≥0) + (1 / 4 : ℝ≥0)) ∧ ((1 / 4 : ℝ≥0) + (1 / 4 : ℝ≥0)) < 1) ∧
    CloseTo
      (ProbComp.eval (expandedKeyDistG rejectQuarterKEM rejectQuarterGroup some
        (do let s₁ ← ProbComp.unifFin 3; let s₂ ← ProbComp.unifFin 3; return (s₁, s₂))))
      (ProbComp.eval ((fun p? => p?.map Prod.snd) <$>
        generateExpandedKeyPairG rejectQuarterKEM rejectQuarterGroup))
      (((1 / 4 : ℝ≥0) + (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ∧
    CloseTo
      (ProbComp.eval (expandedKeyDistK rejectQuarterKEM rejectQuarterKEM some
        (do let s₁ ← ProbComp.unifFin 3; let s₂ ← ProbComp.unifFin 3; return (s₁, s₂))))
      (ProbComp.eval ((fun p? => p?.map Prod.snd) <$>
        generateExpandedKeyPairK rejectQuarterKEM rejectQuarterKEM))
      (((1 / 4 : ℝ≥0) + (1 / 4 : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ∧
    -- 3. Positive separation: `ε = 0` fails because rejected seeds place mass on `none`
    ¬ CloseTo
      (ProbComp.eval (expandedKeyDistG rejectQuarterKEM rejectQuarterGroup some
        (do let s₁ ← ProbComp.unifFin 3; let s₂ ← ProbComp.unifFin 3; return (s₁, s₂))))
      (ProbComp.eval ((fun p? => p?.map Prod.snd) <$>
        generateExpandedKeyPairG rejectQuarterKEM rejectQuarterGroup))
      0 := by
  have hKEM : CloseTo (ProbComp.eval (rejectQuarterKEM.deriveKeyPair <$> ProbComp.unifFin 3))
      (ProbComp.eval rejectQuarterKEM.generateKeyPair) ((1 / 4 : ℝ≥0) : ℝ≥0∞) :=
    closeTo_rejectQuarter (0x01, 0x01)
  have hGrp : CloseTo (ProbComp.eval (rejectQuarterGroup.randomScalar <$> ProbComp.unifFin 3))
      (ProbComp.eval (some <$> rejectQuarterGroup.sampleScalar)) ((1 / 4 : ℝ≥0) : ℝ≥0∞) :=
    closeTo_rejectQuarter ()
  refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨by norm_num, by norm_num⟩,
    closeTo_expandedKeyDistG rejectQuarterKEM rejectQuarterGroup
      (ProbComp.unifFin 3) (ProbComp.unifFin 3) hKEM hGrp,
    closeTo_expandedKeyDistK rejectQuarterKEM rejectQuarterKEM
      (ProbComp.unifFin 3) (ProbComp.unifFin 3) hKEM hKEM,
    ?_⟩
  intro hZero
  have hEq := closeTo_zero_iff.mp hZero
  have hNoneMem : none ∈ (ProbComp.eval (expandedKeyDistG rejectQuarterKEM rejectQuarterGroup some
      (do let s₁ ← ProbComp.unifFin 3; let s₂ ← ProbComp.unifFin 3; return (s₁, s₂)))).support := by
    simp only [expandedKeyDistG, expandDecapsKeyG, rejectQuarterKEM, rejectQuarterGroup,
      ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_unifFin, ProbComp.eval_pure,
      PMF.mem_support_map_iff, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨(0, 0), ⟨0, by simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply],
      0, by simp [PMF.mem_support_iff, PMF.uniformOfFintype_apply], rfl⟩, rfl⟩
  rw [hEq] at hNoneMem
  supp_cases hNoneMem [generateExpandedKeyPairG, NominalGroup.generateKeyPair, rejectQuarterKEM,
    rejectQuarterGroup] with ⟨p?, hp?, hNone⟩
  rcases hp? with ⟨_, _, rfl⟩
  simp only [Option.map_some, reduceCtorEq] at hNone

end NonVacuity

end Cslib.Crypto.Protocols.KEM.HybridCombiner
