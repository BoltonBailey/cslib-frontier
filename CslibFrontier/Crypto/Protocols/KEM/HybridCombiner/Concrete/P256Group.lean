/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Curves.P256
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.ShortWeierstrassGroup
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.EncodedGapDH

/-!
# Concrete NIST P-256 (`secp256r1`) `NominalGroup` Adapter and `EncodedGapDH` Bridge

This module instantiates the CFRG Hybrid KEM nominal-group interface (`NominalGroup`,
`NominalGroup.Lawful`, `NominalGroup.ByteWellFormed`) and the `k = 2` `x`-coordinate
`EncodedGapDH` bridge for NIST P-256 (`secp256r1`), reusing `Cslib.Crypto.P256`
(`P256.p256DecodableGroupFamily`, `P256.encodeXCoord`, `P256.mem_zmultiples_G`) and
`CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.ShortWeierstrassGroup` directly
([ConnollyBarnes2026], Section 3.1.1; [ConnollyBarnesGrubbs2026], PR `#130` Sections 4.2 and
6.1.3; [NISTSP800186], Section 3.2.1.3):

* **Four-chunk 128-byte rejection sampling (`randomScalarP256`)**: specializes
  `rejectSample 4 32 P256.p256N`, proves the single-chunk rejection count `< 2 ^ 224`
  (`p256_chunk_rejection_count_lt`), the four-chunk failure bound `< 2 ^ (-128)`
  (`randomScalarP256_failure_prob_lt`), and `CloseTo` closeness to uniform nonzero
  `ZMod P256.p256N` (`closeTo_randomScalarP256`).
* **Concrete `NominalGroup` (`p256NominalGroup`)**: `Nseed = 128`, `Nelem = 65`, `Nss = 32`
  (`p256Sizes`), acting directly on `P256.P256Subgroup` with `validElem := (· ≠ 0)`,
  `sampleSeed := FixedBytes.sampleList 128`, SEC 1 uncompressed 65-byte serialization
  (`P256.encodeUncompressed`), strict 65-byte non-identity SEC 1 decoding
  (`deserializeP256Element`), and 32-byte big-endian `x`-coordinate shared secrets
  (`P256.encodeXCoord`).
* **`k = 2` `EncodedGapDH` preimage specification and concrete reduction bounds**: lifts
  `p256NominalGroup` via `SharedSecretEncoding.ofNominalGroup` onto
  `P256.p256DecodableGroupFamily` (`p256SharedSecretEncoding`), constructs `p256PreimageSpec` via
  `SharedSecretEncoding.PreimageSpec.ofNegPair` over `p256LiftXCoord` (`maxPreimages = 2`), and
  exposes concrete advantage and query-overhead bounds (`succProbability_p256EncodedGapDH_le`,
  `isQueryBounded_p256EncodedGapDHToGapCDH`) on the fixed-parameter curve (`Desc := Unit`, where
  asymptotic `GapCDH` would be vacuous).

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.randomScalarP256`: four-chunk 128-byte
  big-endian rejection-sampling scalar derivation ([ConnollyBarnes2026], Section 3.1.1).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p256Sizes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.deserializeP256Element`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p256NominalGroup`: concrete NIST P-256
  `NominalGroup` adapter ([ConnollyBarnes2026], Section 3.1.1).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p256SharedSecretEncoding`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p256LiftXCoord`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p256PreimageSpec`: `k = 2` `x`-coordinate
  `SharedSecretEncoding` and `PreimageSpec` over `P256.p256DecodableGroupFamily`.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p256_chunk_rejection_count_lt`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.randomScalarP256_failure_prob_lt`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.closeTo_randomScalarP256`: failure bound
  `< 2 ^ (-128)` and `CloseTo` closeness of four-chunk rejection sampling to uniform nonzero
  scalars.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p256NominalGroup_lawful`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p256NominalGroup_byteWellFormed`:
  algebraic lawfulness and fixed byte-length conformance.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.succProbability_p256EncodedGapDH_le`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.isQueryBounded_p256EncodedGapDHToGapCDH`:
  concrete lossless `k = 2` advantage and `2 * q + 2` query-overhead bounds for
  `encodedGapDHToGapCDH` over `P256.p256DecodableGroupFamily`.

## References

* [D. Connolly, R. Barnes, *Concrete Hybrid PQ/T Key Encapsulation Mechanisms*][ConnollyBarnes2026],
  Section 3.1.1.
* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], PR `#130` Sections 4.2 and 6.1.3.
* [L. Chen, D. Moody, A. Regenscheid, A. Robinson, and K. Randall, *Recommendations for Discrete
  Logarithm-based Cryptography: Elliptic Curve Domain Parameters*, NIST SP 800-186, February
  2023][NISTSP800186], Section 3.2.1.3.
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete

open Cslib Cslib.Crypto Cslib.Crypto.P256 Cslib.Crypto.ShortWeierstrassRaw
open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Four-Chunk 128-Byte Rejection Sampling (`randomScalarP256`) -/

/-- `P256.p256N < 256 ^ 32`. -/
theorem p256N_lt_two_pow_256 : P256.p256N < 256 ^ 32 := by decide

/-- Four-chunk 128-byte rejection-sampling scalar derivation for NIST P-256
([ConnollyBarnes2026], Section 3.1.1): parses up to four consecutive 32-byte big-endian chunks
and returns the first scalar in `1 .. p256N - 1`. -/
@[expose] def randomScalarP256 : List Byte → Option (ZMod P256.p256N) :=
  rejectSample 4 32 P256.p256N

/-- Single 32-byte chunk rejection count for NIST P-256 is strictly below `2 ^ 224` (so each chunk
fails with probability `< 2 ^ (-32)` and four independent chunks fail with probability
`< 2 ^ (-128)`). -/
theorem p256_chunk_rejection_count_lt : 2 ^ 256 - (P256.p256N - 1) < 2 ^ 224 := by decide +kernel

private theorem p256_chunk_failure_prob_lt :
    (((256 ^ 32 - (P256.p256N - 1) : ℕ) : ℝ≥0) / ((256 ^ 32 : ℕ) : ℝ≥0)) <
      ((2 : ℝ≥0) ^ 32)⁻¹ := by
  have hpow : (256 : ℕ) ^ 32 = 2 ^ 256 := by decide
  rw [hpow]
  exact ratio_lt_inv_two_pow (b := 256) (k := 32) (by decide) p256_chunk_rejection_count_lt

/-- Exact failure probability bound for four-chunk NIST P-256 rejection sampling:
`Pr[randomScalarP256 seed = none] < 2 ^ (-128)` ([ConnollyBarnes2026], Section 3.1.1). -/
theorem randomScalarP256_failure_prob_lt :
    ((ProbComp.eval (randomScalarP256 <$> FixedBytes.sampleList 128)) none).toNNReal <
      (((2 : ℝ≥0) ^ 128)⁻¹ : ℝ≥0) := by
  have h128 : (128 : ℕ) = 4 * 32 := rfl
  rw [h128, randomScalarP256, rejectSample_pmf_none p256N_lt_two_pow_256.le]
  calc (((256 ^ 32 - (P256.p256N - 1) : ℕ) : ℝ≥0) / ((256 ^ 32 : ℕ) : ℝ≥0)) ^ 4
      < (((2 : ℝ≥0) ^ 32)⁻¹) ^ 4 :=
        pow_lt_pow_left₀ p256_chunk_failure_prob_lt zero_le (by decide)
    _ = ((2 : ℝ≥0) ^ 128)⁻¹ := by rw [inv_pow, ← pow_mul]

/-! ### Concrete NIST P-256 `NominalGroup` Adapter -/

/-- Fixed byte-length constants of the NIST P-256 nominal group ([ConnollyBarnes2026],
Section 3.1.1): `Nseed = 128`, `Nelem = 65`, `Nss = 32`. -/
@[expose] def p256Sizes : NominalGroup.Sizes := ⟨128, 65, 32⟩

/-- Strict 65-byte uncompressed SEC 1 decoder into `P256Subgroup`: rejects wrong lengths (including
`[0x00]` and 33-byte compressed encodings), non-canonical coordinates, off-curve points, and the
point at infinity `0`. -/
@[expose] def deserializeP256Element (bs : List Byte) : Option P256Subgroup :=
  deserializeUncompressedSubgroup 32 P256.mem_zmultiples_G bs

/-- Concrete NIST P-256 `NominalGroup` adapter ([ConnollyBarnes2026], Section 3.1.1;
[ConnollyBarnesGrubbs2026], Section 4.2): acts directly on `P256Subgroup` with
`validElem := (· ≠ 0)`, SEC 1 uncompressed 65-byte wire format, 32-byte big-endian `x`-coordinate
shared secret, and four-chunk 128-byte rejection-sampling `randomScalar`. -/
@[expose] def p256NominalGroup :
    NominalGroup P256Subgroup (ZMod P256.p256N) (List Byte) (List Byte) (List Byte) where
  generator := P256.subgroupGenerator
  serializeElement e := P256.encodeUncompressed e.val
  deserializeElement := deserializeP256Element
  expElem e x := x • e
  randomScalar := randomScalarP256
  sampleSeed := FixedBytes.sampleList 128
  sampleScalar := sampleNonzeroZMod P256.p256N
  elementToSharedSecret e := P256.encodeXCoord e.val
  validScalar x := x ≠ 0
  validElem e := e ≠ 0

/-- `p256NominalGroup` satisfies `NominalGroup.Lawful`. -/
theorem p256NominalGroup_lawful : p256NominalGroup.Lawful :=
  lawful_primeOrderNominalGroup P256.subgroupGenerator_ne_zero
    (fun e he => by
      have hne : e.val ≠ 0 := fun h => he (Subtype.ext h)
      have hhead : (P256.encodeUncompressed e.val).head? = some 0x04 := by
        cases h : e.val with
        | zero => exact absurd h hne
        | some _ _ _ => rfl
      have hdec : ShortWeierstrassSEC1.decodeSEC1 32 (P256.encodeUncompressed e.val) = some e.val :=
        P256.decodeSEC1_encodeUncompressed e.val
      simp only [p256NominalGroup, deserializeP256Element, deserializeUncompressedSubgroup,
        P256.encodeUncompressed_length, hne, hhead, ↓reduceIte, beq_self_eq_true, Bool.and_self,
        hdec]
      exact ite_eq_right hne)
    (fun _ _ h => deserializeUncompressedSubgroup_ne_zero h) (fun _ _ => rfl) rfl
    (fun _ _ h => rejectSample_ne_zero h)
    (fun _ he h => he (Subtype.ext ((P256.encodeXCoord_eq_none_iff _).mp h)))
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)

/-- `p256NominalGroup` satisfies `NominalGroup.ByteWellFormed p256Sizes`. -/
theorem p256NominalGroup_byteWellFormed : p256NominalGroup.ByteWellFormed p256Sizes where
  length_serializeElement e he := by
    have hne : e.val ≠ 0 := fun h => he (Subtype.ext h)
    simp [p256NominalGroup, p256Sizes, P256.encodeUncompressed_length, hne]
  length_of_deserializeElement_eq_some _ _ h :=
    length_of_deserializeUncompressedSubgroup_eq_some h
  length_of_randomScalar_eq_some _ _ h := length_of_rejectSample_eq_some h
  length_of_elementToSharedSecret_eq_some _ _ h := P256.length_encodeXCoord h

/-- Statistical closeness of `randomScalarP256` on `p256NominalGroup.sampleSeed` to
`some <$> p256NominalGroup.sampleScalar` within `2 ^ (-128)` ([ConnollyBarnes2026],
Section 3.1.1). -/
theorem closeTo_randomScalarP256 :
    CloseTo (ProbComp.eval (p256NominalGroup.randomScalar <$> p256NominalGroup.sampleSeed))
      (ProbComp.eval (some <$> p256NominalGroup.sampleScalar))
      (((2 : ℝ≥0) ^ 128)⁻¹ : ℝ≥0) := by
  refine closeTo_rejectSample (k := 4) (m := 32) P256.p256N_prime.one_lt
    p256N_lt_two_pow_256.le ?_
  have h := randomScalarP256_failure_prob_lt
  rw [show (128 : ℕ) = 4 * 32 from rfl, randomScalarP256,
    rejectSample_pmf_none p256N_lt_two_pow_256.le] at h
  exact le_of_lt h

/-! ### `k = 2` `x`-Coordinate `EncodedGapDH` Bridge over `P256.p256DecodableGroupFamily` -/

/-- NIST P-256 `x`-coordinate shared-secret encoding on `P256.p256DecodableGroupFamily`, lifted
directly from `p256NominalGroup` via `SharedSecretEncoding.ofNominalGroup`. -/
@[expose] def p256SharedSecretEncoding : SharedSecretEncoding P256.p256DecodableGroupFamily :=
  SharedSecretEncoding.ofNominalGroup (fun _ => p256NominalGroup) bytesToBitsBE

/-- Polynomial-time representative lifter for NIST P-256 `x`-coordinates, recovering one affine
point `(x, y) ∈ P256Subgroup` from a 256-bit big-endian `x`-coordinate. -/
@[expose] def p256LiftXCoord : Unit × List Bool → Option (List Bool) :=
  liftXCoordRaw 32 P256.p256P P256.p256ANat P256.p256BNat

/-- `k = 2` `PreimageSpec` for NIST P-256 `x`-coordinate shared-secret encoding over
`P256.p256DecodableGroupFamily` ([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3). -/
@[expose] def p256PreimageSpec : p256SharedSecretEncoding.PreimageSpec :=
  SharedSecretEncoding.PreimageSpec.ofNegPair p256LiftXCoord
    (computableInPolyTime_liftXCoordRaw 32 P256.p256P_prime.pos P256.p256ANat P256.p256BNat)
    (fun _ z w h => by
      have his := P256.isSome_decodeSubgroup_eq_isElemSubgroup ((), w)
      change (P256.decodeSubgroup () w).isSome = true
      rw [his]
      exact liftXCoordRaw_isOnShortWeierstrassRaw h)
    (fun _ P z h =>
      liftXCoordRaw_complete_shortWeierstrass (b := P256.p256B) P256.p256P_mod_four
        P256.p256P_lt_two_pow_256.le P256.natCast_p256ANat.symm rfl P z h)
    (fun _ Q z h => liftXCoordRaw_sound_shortWeierstrass Q z h)

/-- `p256PreimageSpec` enumerates at most `k = 2` preimages per `x`-coordinate. -/
@[simp, scoped grind =] theorem p256PreimageSpec_maxPreimages :
    p256PreimageSpec.maxPreimages = 2 := rfl

/-- Concrete lossless `k = 2` advantage bound on the fixed NIST P-256 curve
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3): for every adversary and parameter `n`,
`EncodedGapDH` success probability under `p256SharedSecretEncoding` is at most the `GapCDH`
success probability of `encodedGapDHToGapCDH`. Stated concretely rather than asymptotically because
`P256.p256DecodableGroupFamily` has fixed `Desc := Unit`. -/
theorem succProbability_p256EncodedGapDH_le
    (adversary : P256.p256DecodableGroupFamily.GapCDHAdversary) (n : ℕ) :
    Game.succProbability
        (encodedGapDHWordGame P256.p256DecodableGroupFamily p256SharedSecretEncoding
          (fun _ => PMF.pure ()) adversary n) ≤
      Game.succProbability
        (P256.p256DecodableGroupFamily.gapCDHWordGame (fun _ => PMF.pure ())
          (encodedGapDHToGapCDH P256.p256DecodableGroupFamily p256PreimageSpec.preimages
            adversary) n) :=
  succProbability_encodedGapDHWordGame_le p256PreimageSpec (fun _ => PMF.pure ()) adversary n

/-- Concrete `2 * q + 2` DDH-oracle query bound for the NIST P-256 `k = 2` `EncodedGapDH`
reduction ([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3). -/
theorem isQueryBounded_p256EncodedGapDHToGapCDH
    (adversary : P256.p256DecodableGroupFamily.GapCDHAdversary)
    (input : GapCDHInput P256.p256DecodableGroupFamily.toPrimeOrderGroupFamily) {q : ℕ}
    (hq : (adversary input).IsQueryBounded q) :
    (encodedGapDHToGapCDH P256.p256DecodableGroupFamily p256PreimageSpec.preimages
      adversary input).IsQueryBounded (2 * q + 2) :=
  isQueryBounded_encodedGapDHToGapCDH adversary input
    (fun z => p256PreimageSpec.length_le () z) hq

/-! ### Concrete Boundary Witnesses -/

private example :
    p256NominalGroup.deserializeElement [0x00] = none ∧
    p256NominalGroup.deserializeElement (P256.encodeCompressed P256.G) = none ∧
    p256NominalGroup.elementToSharedSecret 0 = none ∧
    p256NominalGroup.randomScalar (List.replicate 128 0x00) = none ∧
    p256NominalGroup.randomScalar
      (List.replicate 96 0x00 ++ (natToFixedBytesBE 32 1).toList) = some 1 ∧
    p256NominalGroup.dhSharedSecret (p256NominalGroup.publicKey 2) 3 =
      p256NominalGroup.dhSharedSecret (p256NominalGroup.publicKey 3) 2 ∧
    p256PreimageSpec.maxPreimages = 2 := by
  have hz : tryScalarChunk P256.p256N (List.replicate 32 0x00) = none := by decide
  refine ⟨by decide, ?_, rfl, ?_, ?_, ?_, by grind⟩
  · have hlen : (P256.encodeCompressed P256.G).length ≠ 65 := by
      simp [P256.encodeCompressed_length, P256.G_ne_zero]
    exact p256NominalGroup_byteWellFormed.deserializeElement_of_length_ne hlen
  · simp [p256NominalGroup, randomScalarP256, rejectSample, rejectSampleChunks]
  · have hos1 : os2ip (natToFixedBytesBE 32 1).toList = 1 := by
      rw [os2ip_natToFixedBytesBE, Nat.mod_eq_of_lt (by decide : 1 < 256 ^ 32)]
    have htake : (natToFixedBytesBE 32 1).toList.take 32 = (natToFixedBytesBE 32 1).toList :=
      List.take_of_length_le (by simp)
    simp only [p256NominalGroup, randomScalarP256, rejectSample, rejectSampleChunks,
      List.length_append, List.length_replicate, FixedBytes.length_toList,
      show 96 + 32 = 4 * 32 from rfl, beq_self_eq_true, ↓reduceIte,
      List.take_append_of_le_length (show 32 ≤ (List.replicate 96 (0x00 : Byte)).length by decide),
      List.drop_append_of_le_length (show 32 ≤ (List.replicate 96 (0x00 : Byte)).length by decide),
      List.take_replicate, List.drop_replicate, show min 32 96 = 32 from rfl,
      show 96 - 32 = 64 from rfl,
      List.take_append_of_le_length (show 32 ≤ (List.replicate 64 (0x00 : Byte)).length by decide),
      List.drop_append_of_le_length (show 32 ≤ (List.replicate 64 (0x00 : Byte)).length by decide),
      show min 32 64 = 32 from rfl, show 64 - 32 = 32 from rfl,
      List.take_append_of_le_length (show 32 ≤ (List.replicate 32 (0x00 : Byte)).length by decide),
      List.drop_append_of_le_length (show 32 ≤ (List.replicate 32 (0x00 : Byte)).length by decide),
      show min 32 32 = 32 from rfl, show 32 - 32 = 0 from rfl, List.replicate_zero, List.nil_append,
      htake, hz, Option.orElse_none]
    simp only [tryScalarChunk, hos1, Nat.zero_lt_one, P256.p256N_prime.one_lt, and_self, ↓reduceIte,
      Nat.cast_one, Option.orElse_some]
  · have h2 : p256NominalGroup.validScalar 2 := by
      intro h
      exact absurd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff 2 _).mp h)) (by decide)
    have h3 : p256NominalGroup.validScalar 3 := by
      intro h
      exact absurd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff 3 _).mp h)) (by decide)
    exact p256NominalGroup_lawful.dhSharedSecret_publicKey_comm h2 h3

end Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete
