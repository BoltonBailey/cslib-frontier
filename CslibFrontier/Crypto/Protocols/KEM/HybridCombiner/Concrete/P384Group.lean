/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Curves.P384
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.ShortWeierstrassGroup
public import CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.EncodedGapDH

/-!
# Concrete NIST P-384 (`secp384r1`) `NominalGroup` Adapter and `EncodedGapDH` Bridge

This module instantiates the CFRG Hybrid KEM nominal-group interface (`NominalGroup`,
`NominalGroup.Lawful`, `NominalGroup.ByteWellFormed`) and the `k = 2` `x`-coordinate
`EncodedGapDH` bridge for NIST P-384 (`secp384r1`), reusing `Cslib.Crypto.P384` and
`CslibFrontier.Crypto.Protocols.KEM.HybridCombiner.Concrete.ShortWeierstrassGroup` directly
([ConnollyBarnes2026], Section 3.1.1; [ConnollyBarnesGrubbs2026], PR `#130` Sections 4.2 and
6.1.3; [NISTSP800186], Section 3.2.1.4):

* **Fixed sizes (`p384Sizes`)**: `Nseed = 48`, `Nelem = 97`, `Nss = 48`.
* **Concrete `NominalGroup` (`p384NominalGroup`)**: acts directly on `P384.P384Subgroup` with
  `validElem := (· ≠ 0)`, `sampleSeed := FixedBytes.sampleList 48`, SEC 1 uncompressed 97-byte
  serialization (`P384.encodeUncompressed`), strict 97-byte non-identity SEC 1 decoding
  (`deserializeP384Element`), 48-byte big-endian `x`-coordinate shared secrets
  (`P384.encodeXCoord`), and 48-byte rejection-sampling `P384.randomScalarP384` proved `CloseTo`
  uniform nonzero `ZMod P384.p384N` within `2 ^ (-192)` (`closeTo_randomScalarP384`).
* **`k = 2` `EncodedGapDH` preimage specification and concrete reduction bounds**: lifts
  `p384NominalGroup` via `SharedSecretEncoding.ofNominalGroup` onto
  `P384.p384DecodableGroupFamily` (`p384SharedSecretEncoding`), builds `p384PreimageSpec` via
  `SharedSecretEncoding.PreimageSpec.ofNegPair` over `p384LiftXCoord` (`maxPreimages = 2`), and
  exposes concrete advantage and query-overhead bounds (`succProbability_p384EncodedGapDH_le`,
  `isQueryBounded_p384EncodedGapDHToGapCDH`) on the fixed-parameter curve (`Desc := Unit`, where
  asymptotic `GapCDH` would be vacuous).

## Main definitions

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p384Sizes`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.deserializeP384Element`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p384NominalGroup`: concrete NIST P-384
  `NominalGroup` adapter ([ConnollyBarnes2026], Section 3.1.1).
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p384SharedSecretEncoding`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p384LiftXCoord`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p384PreimageSpec`: `k = 2` `x`-coordinate
  `SharedSecretEncoding` and `PreimageSpec` over `P384.p384DecodableGroupFamily`.

## Main results

* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p384NominalGroup_lawful`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.p384NominalGroup_byteWellFormed`:
  algebraic lawfulness and fixed byte-length conformance.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.closeTo_randomScalarP384`: `CloseTo`
  closeness of `P384.randomScalarP384` to uniform nonzero scalars within `2 ^ (-192)`.
* `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.succProbability_p384EncodedGapDH_le`,
  `Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete.isQueryBounded_p384EncodedGapDHToGapCDH`:
  concrete lossless `k = 2` advantage and `2 * q + 2` query-overhead bounds for
  `encodedGapDHToGapCDH` over `P384.p384DecodableGroupFamily`.

## References

* [D. Connolly, R. Barnes, *Concrete Hybrid PQ/T Key Encapsulation Mechanisms*][ConnollyBarnes2026],
  Section 3.1.1.
* [D. Connolly, R. Barnes, P. Grubbs, *Hybrid PQ/T Key Encapsulation
  Mechanisms*][ConnollyBarnesGrubbs2026], PR `#130` Sections 4.2 and 6.1.3.
* [L. Chen, D. Moody, A. Regenscheid, A. Robinson, and K. Randall, *Recommendations for Discrete
  Logarithm-based Cryptography: Elliptic Curve Domain Parameters*, NIST SP 800-186, February
  2023][NISTSP800186], Section 3.2.1.4.
-/

public section

namespace Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete

open Cslib Cslib.Crypto Cslib.Crypto.P384 Cslib.Crypto.ShortWeierstrassRaw
open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Concrete NIST P-384 `NominalGroup` Adapter -/

/-- Fixed byte-length constants of the NIST P-384 nominal group ([ConnollyBarnes2026],
Section 3.1.1): `Nseed = 48`, `Nelem = 97`, `Nss = 48`. -/
@[expose] def p384Sizes : NominalGroup.Sizes := ⟨48, 97, 48⟩

/-- Strict 97-byte uncompressed SEC 1 decoder into `P384Subgroup`: rejects wrong lengths (including
`[0x00]` and 49-byte compressed encodings), non-canonical coordinates, off-curve points, and the
point at infinity `0`. -/
@[expose] def deserializeP384Element (bs : List Byte) : Option P384Subgroup :=
  deserializeUncompressedSubgroup 48 P384.mem_zmultiples_G bs

/-- Concrete NIST P-384 `NominalGroup` adapter ([ConnollyBarnes2026], Section 3.1.1;
[ConnollyBarnesGrubbs2026], Section 4.2): acts directly on `P384Subgroup` with
`validElem := (· ≠ 0)`, SEC 1 uncompressed 97-byte wire format, 48-byte big-endian `x`-coordinate
shared secret, and 48-byte rejection-sampling `randomScalar`. -/
@[expose] def p384NominalGroup :
    NominalGroup P384Subgroup (ZMod P384.p384N) (List Byte) (List Byte) (List Byte) where
  generator := P384.subgroupGenerator
  serializeElement e := P384.encodeUncompressed e.val
  deserializeElement := deserializeP384Element
  expElem e x := x • e
  randomScalar := P384.randomScalarP384
  sampleSeed := FixedBytes.sampleList 48
  sampleScalar := sampleNonzeroZMod P384.p384N
  elementToSharedSecret e := P384.encodeXCoord e.val
  validScalar x := x ≠ 0
  validElem e := e ≠ 0

/-- `p384NominalGroup` satisfies `NominalGroup.Lawful`. -/
theorem p384NominalGroup_lawful : p384NominalGroup.Lawful :=
  lawful_primeOrderNominalGroup P384.subgroupGenerator_ne_zero
    (fun _ he => deserializeUncompressedSubgroup_encodeUncompressed 48
      P384.p384P_lt_two_pow_384.le P384.mem_zmultiples_G he)
    (fun _ _ h => deserializeUncompressedSubgroup_ne_zero h) (fun _ _ => rfl) rfl
    (fun _ _ h => P384.randomScalarP384_ne_zero h)
    (fun _ he h => he (Subtype.ext ((P384.encodeXCoord_eq_none_iff _).mp h)))
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)

/-- `p384NominalGroup` satisfies `NominalGroup.ByteWellFormed p384Sizes`. -/
theorem p384NominalGroup_byteWellFormed : p384NominalGroup.ByteWellFormed p384Sizes where
  length_serializeElement _ he := encodeUncompressed_length_of_ne_zero 48 he
  length_of_deserializeElement_eq_some _ _ h :=
    length_of_deserializeUncompressedSubgroup_eq_some h
  length_of_randomScalar_eq_some seed _ h := by
    dsimp only [p384NominalGroup, P384.randomScalarP384] at h
    split_ifs at h with hlen
    exact beq_iff_eq.mp hlen
  length_of_elementToSharedSecret_eq_some _ _ h := P384.length_encodeXCoord h

private theorem eval_map_sampleList_congr {α : Type} {m : ℕ} {f g : List Byte → α}
    (h : ∀ b : FixedBytes m, f b.toList = g b.toList) :
    ProbComp.eval (f <$> FixedBytes.sampleList m) =
      ProbComp.eval (g <$> FixedBytes.sampleList m) := by
  simp only [FixedBytes.sampleList, ProbComp.eval_map, PMF.map_comp]
  congr 1
  funext b
  exact h b

/-- Statistical closeness of `P384.randomScalarP384` on `p384NominalGroup.sampleSeed` to
`some <$> p384NominalGroup.sampleScalar` within `2 ^ (-192)` ([ConnollyBarnes2026],
Section 3.1.1). -/
theorem closeTo_randomScalarP384 :
    CloseTo (ProbComp.eval (p384NominalGroup.randomScalar <$> p384NominalGroup.sampleSeed))
      (ProbComp.eval (some <$> p384NominalGroup.sampleScalar))
      (((2 : ℝ≥0) ^ 192)⁻¹ : ℝ≥0) := by
  have heq : ProbComp.eval (p384NominalGroup.randomScalar <$> p384NominalGroup.sampleSeed) =
      ProbComp.eval (rejectSample 1 48 P384.p384N <$> FixedBytes.sampleList (1 * 48)) := by
    rw [one_mul]
    exact eval_map_sampleList_congr fun b => by
      simp only [p384NominalGroup, rejectSample_one_apply (FixedBytes.length_toList b),
        P384.randomScalarP384, FixedBytes.length_toList, beq_self_eq_true, ↓reduceIte,
        tryScalarChunk]
  rw [heq]
  refine closeTo_rejectSample (k := 1) (m := 48) P384.p384N_prime.one_lt
    P384.p384N_lt_two_pow_384.le ?_
  have hpow : (256 : ℕ) ^ 48 = 2 ^ 384 := by
    rw [show (384 : ℕ) = 8 * 48 from rfl, Nat.pow_mul]
  rw [pow_one, hpow]
  have hlt := P384.randomScalarP384_failure_prob_lt
  rw [P384.randomScalarP384_pmf_none] at hlt
  exact le_of_lt hlt

/-! ### `k = 2` `x`-Coordinate `EncodedGapDH` Bridge over `P384.p384DecodableGroupFamily` -/

/-- NIST P-384 `x`-coordinate shared-secret encoding on `P384.p384DecodableGroupFamily`, lifted
directly from `p384NominalGroup` via `SharedSecretEncoding.ofNominalGroup`. -/
@[expose] def p384SharedSecretEncoding : SharedSecretEncoding P384.p384DecodableGroupFamily :=
  SharedSecretEncoding.ofNominalGroup (fun _ => p384NominalGroup) bytesToBitsBE

/-- Polynomial-time representative lifter for NIST P-384 `x`-coordinates, recovering one affine
point `(x, y) ∈ P384Subgroup` from a 384-bit big-endian `x`-coordinate. -/
@[expose] def p384LiftXCoord : Unit × List Bool → Option (List Bool) :=
  liftXCoordRaw 48 P384.p384P P384.p384ANat P384.p384BNat

/-- `k = 2` `PreimageSpec` for NIST P-384 `x`-coordinate shared-secret encoding over
`P384.p384DecodableGroupFamily` ([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3). -/
@[expose] def p384PreimageSpec : p384SharedSecretEncoding.PreimageSpec :=
  SharedSecretEncoding.PreimageSpec.ofNegPair p384LiftXCoord
    (computableInPolyTime_liftXCoordRaw 48 P384.p384P_prime.pos P384.p384ANat P384.p384BNat)
    (fun _ z w h => by
      have his := P384.isSome_decodeSubgroup_eq_isElemSubgroup ((), w)
      change (P384.decodeSubgroup () w).isSome = true
      rw [his]
      exact liftXCoordRaw_isOnShortWeierstrassRaw h)
    (fun _ P z h =>
      liftXCoordRaw_complete_shortWeierstrass (b := P384.p384B) P384.p384P_mod_four
        P384.p384P_lt_two_pow_384.le P384.natCast_p384ANat.symm rfl P z h)
    (fun _ Q z h => liftXCoordRaw_sound_shortWeierstrass Q z h)

/-- `p384PreimageSpec` enumerates at most `k = 2` preimages per `x`-coordinate. -/
@[simp, scoped grind =] theorem p384PreimageSpec_maxPreimages :
    p384PreimageSpec.maxPreimages = 2 := rfl

/-- Concrete lossless `k = 2` advantage bound on the fixed NIST P-384 curve
([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3): for every adversary and parameter `n`,
`EncodedGapDH` success probability under `p384SharedSecretEncoding` is at most the `GapCDH`
success probability of `encodedGapDHToGapCDH`. Stated concretely rather than asymptotically because
`P384.p384DecodableGroupFamily` has fixed `Desc := Unit`. -/
theorem succProbability_p384EncodedGapDH_le
    (adversary : P384.p384DecodableGroupFamily.GapCDHAdversary) (n : ℕ) :
    Game.succProbability
        (encodedGapDHWordGame P384.p384DecodableGroupFamily p384SharedSecretEncoding
          (fun _ => PMF.pure ()) adversary n) ≤
      Game.succProbability
        (P384.p384DecodableGroupFamily.gapCDHWordGame (fun _ => PMF.pure ())
          (encodedGapDHToGapCDH P384.p384DecodableGroupFamily p384PreimageSpec.preimages
            adversary) n) :=
  succProbability_encodedGapDHWordGame_le p384PreimageSpec (fun _ => PMF.pure ()) adversary n

/-- Concrete `2 * q + 2` DDH-oracle query bound for the NIST P-384 `k = 2` `EncodedGapDH`
reduction ([ConnollyBarnesGrubbs2026], PR `#130` Section 6.1.3). -/
theorem isQueryBounded_p384EncodedGapDHToGapCDH
    (adversary : P384.p384DecodableGroupFamily.GapCDHAdversary)
    (input : GapCDHInput P384.p384DecodableGroupFamily.toPrimeOrderGroupFamily) {q : ℕ}
    (hq : (adversary input).IsQueryBounded q) :
    (encodedGapDHToGapCDH P384.p384DecodableGroupFamily p384PreimageSpec.preimages
      adversary input).IsQueryBounded (2 * q + 2) :=
  isQueryBounded_encodedGapDHToGapCDH adversary input
    (fun z => p384PreimageSpec.length_le () z) hq

/-! ### Concrete Boundary Witnesses -/

private example :
    p384NominalGroup.deserializeElement [0x00] = none ∧
    p384NominalGroup.deserializeElement (P384.encodeCompressed P384.G) = none ∧
    p384NominalGroup.elementToSharedSecret 0 = none ∧
    p384NominalGroup.randomScalar (List.replicate 48 0x00) = none ∧
    p384NominalGroup.dhSharedSecret (p384NominalGroup.publicKey 2) 3 =
      p384NominalGroup.dhSharedSecret (p384NominalGroup.publicKey 3) 2 ∧
    p384PreimageSpec.maxPreimages = 2 := by
  refine ⟨by decide, ?_, rfl, by decide, ?_, by grind⟩
  · have hlen : (P384.encodeCompressed P384.G).length ≠ 97 := by
      simp [P384.encodeCompressed_length, P384.G_ne_zero]
    exact p384NominalGroup_byteWellFormed.deserializeElement_of_length_ne hlen
  · have h2 : p384NominalGroup.validScalar 2 := by
      intro h
      exact absurd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff 2 _).mp h)) (by decide)
    have h3 : p384NominalGroup.validScalar 3 := by
      intro h
      exact absurd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff 3 _).mp h)) (by decide)
    exact p384NominalGroup_lawful.dhSharedSecret_publicKey_comm h2 h3

end Cslib.Crypto.Protocols.KEM.HybridCombiner.Concrete
