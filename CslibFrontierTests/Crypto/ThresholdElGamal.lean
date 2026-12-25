/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann, Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup.Decodable
import CslibFrontier.Crypto.Computational.ThresholdElGamal.Concrete
import CslibFrontier.Crypto.Computational.ThresholdRSA.Concrete
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.ThresholdFormula
import CslibFrontier.Crypto.Protocols.Threshold.Beacon
import CslibFrontier.Crypto.Protocols.Threshold.VSS
import CslibFrontier.Crypto.Protocols.ThresholdPRF
import CslibFrontier.Crypto.Protocols.ThresholdPRF.Concrete
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm -- shake: keep
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT
import CslibFrontierTests.Crypto.Pairing
import Mathlib.FieldTheory.Finite.Basic

/-!
# Threshold ElGamal, BLS, beacons/VSS falsification, PRF, RSA, and formula MSP tests
-/

set_option linter.privateModule false

/-!
## Boundary and Integration Tests for Multi-Dealer Shamir Combination and Threshold ElGamal

Concise witnesses and boundary checks for
`CslibFrontier.Crypto.Protocols.SecretSharing.ThresholdElGamal`:

1. Concrete `(2, 3)` dealer-sum evaluation and non-vacuity over `ZMod 11` (`decide`).
2. Ephemeral `β = 0` boundary where a single corrupted partial decryption leaves `thresholdDecrypt`
   unchanged (`= m`), contrasted with `β ≠ 0, g ≠ 0` shifting the output away from `m`.
3. Integration with `Cslib.Crypto.schnorrGroups` on `(23, 11, 2)` verifying
   `thresholdDecrypt_eq_elGamalDecrypt` against `schnorrGroups.elGamalEncrypt`.
-/

-- This regression module checks ordinary imports and exports no test fixtures.
namespace CslibFrontierTests.Crypto.ThresholdElGamal

open Cslib.Crypto
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.SecretSharing.Shamir
open Cslib.Crypto.Protocols.SecretSharing.ThresholdElGamal

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩

private def paramsOfPrime (q : ℕ) [Fact (Nat.Prime q)] (hq : 3 < q) : Params (ZMod q) (Fin 3) where
  threshold := 1
  threshold_lt_card := by decide
  point i := (i.val + 1 : ℕ)
  point_injective i j hij := by
    have hi : i.val + 1 < q := by omega
    have hj : j.val + 1 < q := by omega
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
    exact Fin.ext (by omega)
  point_nonzero i h := by
    have hi : i.val + 1 < q := by omega
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hi, ZMod.val_zero] at hval
    omega

private abbrev params11 : Params (ZMod 11) (Fin 3) := paramsOfPrime 11 (by decide)

private theorem auth02 {F : Type*} [Field F] (p : Params F (Fin 3)) (hp : p.threshold = 1) :
    authorized p ({0, 2} : Finset (Fin 3)) := by
  rw [authorized, hp]
  decide

private theorem share_params11 (c s : ZMod 11) (i : Fin 3) :
    share params11 ![c] s i = s + params11.point i * c := by
  have hdeg : (Polynomial.tailPolynomial params11.threshold ![c]).degree ≤ 0 :=
    Nat.WithBot.lt_one_iff_le_zero.mp (Polynomial.tailPolynomial_degree_lt 1 ![c])
  have hc : (Polynomial.tailPolynomial params11.threshold ![c]).coeff 0 = c :=
    Polynomial.tailPolynomial_coeff 1 ![c] 0
  unfold share
  rw [Polynomial.sharingPolynomial_eval, _root_.Polynomial.eq_C_of_degree_le_zero hdeg, hc,
    _root_.Polynomial.eval_C]

-- Concrete `(2, 3)` multi-dealer share sum and partial decryption values over `ZMod 11`.
example :
    let secrets : Fin 3 → ZMod 11 := fun | 0 => 2 | 1 => 5 | 2 => 6
    let coeffs : Fin 3 → Randomness params11 := fun | 0 => ![3] | 1 => ![4] | 2 => ![7]
    let ct : ZMod 11 × ZMod 11 := ((2 : ZMod 11) • (4 : ZMod 11),
      (2 : ZMod 11) • ((∑ j ∈ Finset.univ, secrets j) • (4 : ZMod 11)) + (3 : ZMod 11))
    (∑ j ∈ (Finset.univ : Finset (Fin 3)), secrets j) = 2 ∧
      (∑ j ∈ (Finset.univ : Finset (Fin 3)), share params11 (coeffs j) (secrets j) 0) = 5 ∧
      (∑ j ∈ (Finset.univ : Finset (Fin 3)), share params11 (coeffs j) (secrets j) 2) = 0 ∧
      partialDecrypt (5 : ZMod 11) ct = (7 : ZMod 11) ∧
      partialDecrypt (0 : ZMod 11) ct = (0 : ZMod 11) ∧
      ct.snd = (8 : ZMod 11) := by
  simp only [Fin.sum_univ_three, share_params11]
  decide

-- Boundary: at `β = 0`, `ct.fst = 0`, so corrupting party `0`'s partial decryption by `δ • ct.fst`
-- leaves `thresholdDecrypt` unchanged (`= m`), showing why `β ≠ 0` is needed in
-- `thresholdDecrypt_corruptShare_ne`; at `β = 5 ≠ 0` (`g = 4 ≠ 0`), output shifts away from `9`.
example :
    let ct0 : ZMod 11 × ZMod 11 := ((0 : ZMod 11) • (4 : ZMod 11),
      (0 : ZMod 11) • ((2 : ZMod 11) • (4 : ZMod 11)) + (9 : ZMod 11))
    let honest0 := fun i : Fin 3 => partialDecrypt (share params11 ![3] 2 i) ct0
    let ct5 : ZMod 11 × ZMod 11 := ((5 : ZMod 11) • (4 : ZMod 11),
      (5 : ZMod 11) • ((2 : ZMod 11) • (4 : ZMod 11)) + (9 : ZMod 11))
    let honest5 := fun i : Fin 3 => partialDecrypt (share params11 ![3] 2 i) ct5
    thresholdDecrypt params11 ({0, 2} : Finset (Fin 3))
        (Function.update honest0 0 (honest0 0 + (3 : ZMod 11) • ct0.fst)) ct0 = 9 ∧
      thresholdDecrypt params11 ({0, 2} : Finset (Fin 3))
        (Function.update honest5 0 (honest5 0 + (3 : ZMod 11) • ct5.fst)) ct5 ≠ 9 := by
  have hauth := auth02 params11 rfl
  refine ⟨?_, ?_⟩
  · simpa using thresholdDecrypt_corruptShare params11 ![3] 2 (4 : ZMod 11) 9 0 3 hauth
      ⟨0, by decide⟩
  · exact thresholdDecrypt_corruptShare_ne params11 ![3] 2 (4 : ZMod 11) 9 5 3
      (by decide) (by decide) (by decide) hauth ⟨0, by decide⟩

-- Prime-order subgroup bridge via existing `schnorrGroups` on `(23, 11, 2)` (`q = 11`, `g = 2`,
-- `m = 4 • g`).
private def d23 : schnorrGroups.Desc :=
  ⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩

example :
    let _ : Fact (Nat.Prime (schnorrGroups.order d23)) := ⟨schnorrGroups.prime_order d23⟩
    let pSchnorr : Params (ZMod (schnorrGroups.order d23)) (Fin 3) :=
      @paramsOfPrime (schnorrGroups.order d23) ⟨schnorrGroups.prime_order d23⟩
        (Nat.lt_of_lt_of_eq (by decide : 3 < 11) (rfl : 11 = schnorrGroups.order d23))
    let pk := (2 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23
    let m := (4 : ZMod (schnorrGroups.order d23)) • schnorrGroups.generator d23
    let ct := schnorrGroups.elGamalEncrypt d23 pk m 5
    thresholdDecrypt pSchnorr ({0, 2} : Finset (Fin 3))
        (fun i => partialDecrypt (share pSchnorr ![3] 2 i) ct) ct = m := by
  intro _ pSchnorr pk m ct
  have hauth := auth02 pSchnorr rfl
  rw [thresholdDecrypt_eq_elGamalDecrypt schnorrGroups d23 pSchnorr ![3] 2 ct hauth]
  exact schnorrGroups.elGamalDecrypt_elGamalEncrypt d23 2 5 m

-- Word-level `(2, 3)` `ThresholdParams.Valid` boundaries, concrete `d23` dealing/partial
-- decryption (`f(x) = 5 + 7x mod 11`, ephemeral `2^4 ≡ 16`, shares `16^1 ≡ 16`, `16^4 ≡ 9`),
-- and deterministic coalition extension (`extendCorruptList`).
example :
    ThresholdElGamal.ThresholdParams.Valid schnorrGroups d23 ⟨2, 3⟩ ∧
      ¬ ThresholdElGamal.ThresholdParams.Valid schnorrGroups d23 ⟨0, 3⟩ ∧
      ¬ ThresholdElGamal.ThresholdParams.Valid schnorrGroups d23 ⟨4, 3⟩ ∧
      ¬ ThresholdElGamal.ThresholdParams.Valid schnorrGroups d23 ⟨2, 11⟩ := by
  have hord : schnorrGroups.order d23 = 11 := by decide
  refine ⟨⟨by decide, by decide, by decide⟩, ?_, ?_, ?_⟩ <;> intro h <;> have := h.1 <;>
    have := h.2.1 <;> have := h.2.2 <;> simp only [hord] at * <;> omega

example :
    let bundle := ThresholdElGamal.dealKeySharesWord schnorrGroups d23 ⟨2, 3⟩ [5, 7]
    let p₂ := schnorrGroups.encodeElGamalEncrypt (d23, bundle.publicKey.jointKey, (2 : ℕ).bits, 4)
    let ct₂ : ThresholdElGamal.Ciphertext := ⟨p₂.1, p₂.2⟩
    let dShares := (ThresholdElGamal.corruptPartyShares bundle.shares [0, 2]).mapM fun sh =>
      ThresholdElGamal.partialDecryptWord schnorrDecodableGroups d23 sh ct₂
    bundle.shares.map (fun s => (s.party, s.secretShare)) = [(1, 1), (2, 8), (3, 4)] ∧
      ct₂.ephemeral = (16 : ℕ).bits ∧
      dShares.map (List.map fun ds => (ds.party, ds.shareElem)) =
        some [(1, (16 : ℕ).bits), (3, (9 : ℕ).bits)] ∧
      ThresholdElGamal.validDecryptionShares schnorrDecodableGroups d23 ⟨2, 3⟩
        [⟨1, (16 : ℕ).bits⟩, ⟨3, (9 : ℕ).bits⟩] = true ∧
      Protocols.Threshold.extendCorruptList 3 1 [] = [0] ∧
      Protocols.Threshold.extendCorruptList 5 2 [2] = [2, 0] := by
  simp only [ThresholdElGamal.partialDecryptWord, ThresholdElGamal.validDecryptionShares,
    schnorrDecodableGroups_isElem]
  decide

-- Positive honest end-to-end word-level threshold decryption on `schnorrDecodableGroups` (`d23`).
example :
    let params : ThresholdElGamal.ThresholdParams := ⟨2, 3⟩
    have hval : params.Valid schnorrDecodableGroups.toPrimeOrderGroupFamily d23 :=
      ⟨by decide, by decide, by decide⟩
    let g := schnorrGroups.generator d23
    let m := (4 : ZMod (schnorrGroups.order d23)) • g
    let ct : ThresholdElGamal.Ciphertext :=
      ⟨schnorrGroups.encode d23 ((5 : ZMod (schnorrGroups.order d23)) • g),
       schnorrGroups.encode d23
         ((5 : ZMod (schnorrGroups.order d23)) •
           ((2 : ZMod (schnorrGroups.order d23)) • g) + m)⟩
    let sList : List (Fin 3) := [0, 2]
    let dMap : Fin 3 → schnorrGroups.Carrier d23 := fun i =>
      partialDecrypt (share (params.shamirParams schnorrGroups d23 hval) ![3] 2 i)
        ((5 : ZMod (schnorrGroups.order d23)) • g,
         (5 : ZMod (schnorrGroups.order d23)) •
           ((2 : ZMod (schnorrGroups.order d23)) • g) + m)
    ThresholdElGamal.thresholdDecryptWord schnorrDecodableGroups d23 params
        (sList.map fun i => ⟨i.val + 1, schnorrGroups.encode d23 (dMap i)⟩) ct =
      some (schnorrGroups.encode d23 m) := by
  intro params hval g m ct sList dMap
  exact ThresholdElGamal.thresholdDecryptWord_smul schnorrDecodableGroups d23 params hval
    ![3] 2 m 5 (sList := sList) (by decide) (by decide)

-- Negative regression (Schnorr twist parity oracle): canonical `< p` order-2 non-subgroup twist
-- `ct.ephemeral = (d.modulus - 1).bits` is rejected (`none`) by `partialDecryptWord` and
-- `thresholdDecryptWord` for every odd-order Schnorr group `d`, independent of `sh.secretShare`.
example (d : schnorrDecodableGroups.Desc) (hq : 2 < d.order) (sh : ThresholdElGamal.PartyShare)
    (body : List Bool) (params : ThresholdElGamal.ThresholdParams)
    (shares : List ThresholdElGamal.DecryptionShare) :
    let uTwist := (d.modulus - 1).bits
    schnorrDecodableGroups.isElem (d, uTwist) = false ∧
      ThresholdElGamal.partialDecryptWord schnorrDecodableGroups d sh ⟨uTwist, body⟩ = none ∧
      ThresholdElGamal.thresholdDecryptWord schnorrDecodableGroups d params shares
        ⟨uTwist, body⟩ = none := by
  have hp2 : 2 < d.modulus := by
    have h1 := d.one_lt_generator
    have h2 := d.generator_lt
    omega
  have : NeZero d.modulus := ⟨by omega⟩
  have hqOdd : d.order % 2 = 1 :=
    (Nat.Prime.eq_two_or_odd d.prime_order).resolve_left (Nat.ne_of_gt hq)
  have hcast : (((d.modulus - 1) ^ d.order % d.modulus : ℕ) : ZMod d.modulus) =
      ((d.modulus - 1 : ℕ) : ZMod d.modulus) := by
    simp only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ d.modulus),
      ZMod.natCast_self, zero_sub, Nat.cast_one]
    have hodd : d.order = 2 * (d.order / 2) + 1 := by omega
    rw [hodd, pow_succ, pow_mul, neg_sq]
    simp
  have hpow : (d.modulus - 1) ^ d.order % d.modulus = d.modulus - 1 := by
    have hval := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
      ZMod.val_natCast_of_lt (by omega)] at hval
  have hnotElem : schnorrDecodableGroups.isElem (d, (d.modulus - 1).bits) = false := by
    have hbits : Turing.MultiTapeTM.ofBits (d.modulus - 1).bits = d.modulus - 1 :=
      Turing.MultiTapeTM.Decoder.nat.decode_enc (d.modulus - 1)
    rw [schnorrDecodableGroups_isElem]
    simp only [SchnorrGroup.isElem, hbits, hpow]
    have hne : d.modulus - 1 ≠ 1 := by omega
    simp [hne]
  exact ⟨hnotElem,
    by simp [ThresholdElGamal.partialDecryptWord, hnotElem],
    by simp [ThresholdElGamal.thresholdDecryptWord, hnotElem]⟩

-- Concrete `d23` twist check for both odd (`1`) and even (`8`) secret shares.
example :
    let ctTwist : ThresholdElGamal.Ciphertext := ⟨(22 : ℕ).bits, (2 : ℕ).bits⟩
    ThresholdElGamal.partialDecryptWord schnorrDecodableGroups d23 ⟨1, 1⟩ ctTwist = none ∧
      ThresholdElGamal.partialDecryptWord schnorrDecodableGroups d23 ⟨2, 8⟩ ctTwist = none := by
  simp only [ThresholdElGamal.partialDecryptWord, schnorrDecodableGroups_isElem]
  decide

-- Negative regression (empty ephemeral / malformed body key bypass): `[]` (`isElem = false`) in
-- either `ct.ephemeral` or `ct.body` is rejected (`none`) by `partialDecryptWord` and
-- `thresholdDecryptWord` across every Schnorr group.
example (d : schnorrDecodableGroups.Desc) (sh : ThresholdElGamal.PartyShare)
    (params : ThresholdElGamal.ThresholdParams) (shares : List ThresholdElGamal.DecryptionShare)
    (v b : schnorrDecodableGroups.Carrier d) :
    ThresholdElGamal.partialDecryptWord schnorrDecodableGroups d sh
        ⟨[], schnorrGroups.encode d b⟩ = none ∧
      ThresholdElGamal.thresholdDecryptWord schnorrDecodableGroups d params shares
        ⟨[], schnorrGroups.encode d b⟩ = none ∧
      ThresholdElGamal.partialDecryptWord schnorrDecodableGroups d sh
        ⟨schnorrGroups.encode d v, []⟩ = none ∧
      ThresholdElGamal.thresholdDecryptWord schnorrDecodableGroups d params shares
        ⟨schnorrGroups.encode d v, []⟩ = none := by
  have hnil : schnorrDecodableGroups.isElem (d, []) = false := by
    rw [schnorrDecodableGroups_isElem]
    have h0 : Turing.MultiTapeTM.ofBits [] = 0 := rfl
    simp [SchnorrGroup.isElem, h0]
  exact ⟨by simp [ThresholdElGamal.partialDecryptWord, hnil],
    by simp [ThresholdElGamal.thresholdDecryptWord, hnil],
    by simp [ThresholdElGamal.partialDecryptWord, hnil],
    by simp [ThresholdElGamal.thresholdDecryptWord, hnil]⟩

-- Negative regression (corrupted share in 2-of-2 decryption): replacing party 2's share with any
-- undecodable word (`F.decode d bad = none`, e.g. `[]` on `schnorrDecodableGroups`) returns `none`
-- instead of silently coercing the malformed share to `0` and outputting a corrupted plaintext.
example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (β sh₁ sk : ZMod (F.order d)) (m : F.Carrier d) (bad : List Bool)
    (hbad : F.decode d bad = none) :
    let g := F.generator d
    let ct : ThresholdElGamal.Ciphertext := ⟨F.encode d (β • g), F.encode d ((β * sk) • g + m)⟩
    let shares : List ThresholdElGamal.DecryptionShare :=
      [⟨1, F.encode d ((β * sh₁) • g)⟩, ⟨2, bad⟩]
    ThresholdElGamal.combineDecryptionsWord F d ⟨2, 2⟩ shares = none ∧
      ThresholdElGamal.thresholdDecryptWord F d ⟨2, 2⟩ shares ct = none := by
  have hnotElem : F.isElem (d, bad) = false := by
    simp [DecodablePrimeOrderGroupFamily.isElem, hbad]
  have hcomb : ThresholdElGamal.combineDecryptionsWord F d ⟨2, 2⟩
      [⟨1, F.encode d ((β * sh₁) • F.generator d)⟩, ⟨2, bad⟩] = none := by
    simp [ThresholdElGamal.combineDecryptionsWord, ThresholdElGamal.validDecryptionShares, hnotElem]
  exact ⟨hcomb, by simp [ThresholdElGamal.thresholdDecryptWord, hcomb]⟩

-- Negative regression (universal coalition & parameter checks): party `0`, duplicate party `1`,
-- out-of-range party `n + 1`, under-threshold quorums, and invalid parameters are rejected (`none`)
-- across every `DecodablePrimeOrderGroupFamily`.
example (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdElGamal.ThresholdParams)
    (x : F.Carrier d) (ct : ThresholdElGamal.Ciphertext) :
    ThresholdElGamal.combineDecryptionsWord F d params [⟨0, F.encode d (F.generator d)⟩] = none ∧
      ThresholdElGamal.combineDecryptionsWord F d params
        [⟨0, F.encode d (F.generator d)⟩, ⟨1, F.encode d x⟩] = none ∧
      ThresholdElGamal.combineDecryptionsWord F d params
        [⟨1, F.encode d x⟩, ⟨1, F.encode d x⟩] = none ∧
      ThresholdElGamal.combineDecryptionsWord F d params
        [⟨params.numParties + 1, F.encode d x⟩] = none ∧
      ThresholdElGamal.combineDecryptionsWord F d ⟨2, 3⟩ [⟨1, F.encode d x⟩] = none ∧
      ThresholdElGamal.combineDecryptionsWord F d ⟨2, 3⟩ [] = none ∧
      ThresholdElGamal.combineDecryptionsWord F d ⟨0, 3⟩ [] = none ∧
      ThresholdElGamal.combineDecryptionsWord F d ⟨1, F.order d⟩ [⟨1, F.encode d x⟩] = none ∧
      ThresholdElGamal.thresholdDecryptWord F d params
        [⟨1, F.encode d x⟩, ⟨1, F.encode d x⟩] ct = none := by
  have hdup : ThresholdElGamal.combineDecryptionsWord F d params
      [⟨1, F.encode d x⟩, ⟨1, F.encode d x⟩] = none := by
    simp [ThresholdElGamal.combineDecryptionsWord, ThresholdElGamal.validDecryptionShares]
  refine ⟨by simp [ThresholdElGamal.combineDecryptionsWord, ThresholdElGamal.validDecryptionShares],
    by simp [ThresholdElGamal.combineDecryptionsWord, ThresholdElGamal.validDecryptionShares],
    hdup,
    by simp [ThresholdElGamal.combineDecryptionsWord, ThresholdElGamal.validDecryptionShares],
    by simp [ThresholdElGamal.combineDecryptionsWord, ThresholdElGamal.validDecryptionShares],
    by simp [ThresholdElGamal.combineDecryptionsWord, ThresholdElGamal.validDecryptionShares],
    by simp [ThresholdElGamal.combineDecryptionsWord, ThresholdElGamal.validDecryptionShares],
    by simp [ThresholdElGamal.combineDecryptionsWord, ThresholdElGamal.validDecryptionShares],
    by simp [ThresholdElGamal.thresholdDecryptWord, hdup]⟩

section Concrete

open Cslib Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

-- Concrete `< 1` regime (`4 * 2 < 2 ^ 4` and `2 * (1 / 8) + 4 * 2 / 2 ^ 4 < 1`) and fixed-group
-- `d23` (`order = 11`) `Game.IndistinguishableWithin` refutation at `n = 6`.
example :
    ThresholdElGamal.thresholdElGamalIdealSlack 2 4 < 1 ∧
      ThresholdElGamal.thresholdElGamalConcreteSlack 2 4 < 1 ∧
      ThresholdElGamal.thresholdElGamalConcreteError ((1 : ℝ≥0) / 8) 2 4 < 1 := by
  refine ⟨ThresholdElGamal.thresholdElGamalIdealSlack_lt_one (by decide),
    ThresholdElGamal.thresholdElGamalConcreteSlack_lt_one (by decide), ?_⟩
  simp only [ThresholdElGamal.thresholdElGamalConcreteError,
    ThresholdElGamal.thresholdElGamalConcreteSlack]
  rw [← NNReal.coe_lt_coe]
  push_cast
  norm_num

example :
    ¬ Game.IndistinguishableWithin
      (fun adversary m => ProbComp.eval (Encryption.game
        (ThresholdElGamal.thresholdElGamalKeyGenProb schnorrGroups (fun _ => d23)
          (fun _ => ⟨2, 3⟩) (fun _ => []))
        (ThresholdElGamal.thresholdElGamalEncryptProb schnorrGroups
          schnorrGroups.encodeBit (fun _ => d23)) adversary false m))
      (fun adversary m => ProbComp.eval (Encryption.game
        (ThresholdElGamal.thresholdElGamalKeyGenProb schnorrGroups (fun _ => d23)
          (fun _ => ⟨2, 3⟩) (fun _ => []))
        (ThresholdElGamal.thresholdElGamalEncryptProb schnorrGroups
          schnorrGroups.encodeBit (fun _ => d23)) adversary true m))
      (Encryption.WithinStageControl encBool) (fun _ _ => (1 / 32 : ℝ≥0)) := by
  have hord : schnorrGroups.order d23 = 11 := by decide
  obtain ⟨B, _, _, adv, hBA, hadv⟩ :=
    ThresholdElGamal.exists_withinStageControl_const_advantage_ge schnorrGroups d23 ⟨2, 3⟩ []
  refine Game.IndistinguishableWithin.not_of_lt 6 B adv (hBA 6) ?_
  have h6 := hadv 6
  rw [hord, ← NNReal.coe_le_coe] at h6
  rw [← NNReal.coe_lt_coe]
  push_cast at h6 ⊢
  linarith

end Concrete

end CslibFrontierTests.Crypto.ThresholdElGamal

namespace Merged_ThresholdBLS

/-!
## Checked instances for threshold BLS signatures

Concrete non-vacuity, partial-signing oracle logging (`i ∈ I` vs. `i ∉ I`), co-CDH bound
instantiation (`succProbability_threshBLSEufCmaGame_le_coCdh`), and negative authorized-coalition
forgery witnesses for `CslibFrontier.Crypto.Protocols.Threshold.BLS` over
`CslibFrontierTests.Crypto.Pairing.primePairing` at `p = 11`, `Party = Fin 5`, threshold `t = 2`,
using plain module imports (no `import all`).
-/
open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold.BLS
open CslibFrontierTests.Crypto.Pairing
open scoped ENNReal NNReal

private abbrev testDesc : primePairing.G₀.Desc := ⟨11, by decide⟩

local instance : Fact (primePairing.G₀.order testDesc).Prime :=
  ⟨primePairing.G₀.prime_order testDesc⟩

private abbrev testParams : Shamir.Params (ZMod (primePairing.G₀.order testDesc)) (Fin 5) :=
  { threshold := 2
    threshold_lt_card := by decide
    point := fun i => (i.val + 1 : ZMod 11)
    point_injective := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | rfl | cases hij
    point_nonzero := show ∀ i : Fin 5, (i.val + 1 : ZMod 11) ≠ 0 by decide }

private noncomputable def coCdhWith (P : PairingGroupFamily) (d : P.G₀.Desc)
    {Party : Type} [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod (P.G₀.order d)) Party) (I J : Finset Party)
    (hIJ : I ⊆ J) (A : ThreshBLSForger P d params I) (Qs Qro : ℕ) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let z ← P.blsBankedReduction d (threshToSingleBLSForger P d params I hIJ A)
    (Qs + (Qs + Qro) + 1)
    ((PMF.uniformOfFintype (Fin (Qs + 1))).map fun i => decide (i.val = 0))
    (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
  return decide (z = (α * β) • P.G₀.generator d)

private theorem coCdhWith_bound (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] {Party : Type} [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params (ZMod (P.G₀.order d)) Party) (I J : Finset Party)
    (hIJ : I ⊆ J) (hJ : J.card = params.threshold) (A : ThreshBLSForger P d params I) {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (threshBLSEufCmaGame P d params I A) : ℝ) ≤
      2.72 * (Qs + 1 : ℝ) * (Game.succProbability (coCdhWith P d params I J hIJ A Qs Qro) : ℝ) :=
  succProbability_threshBLSEufCmaGame_le_coCdh P d params I hIJ hJ A hA

/-- Positive non-vacuity witness on `primePairing` over `ZMod 11` (`Party = Fin 5`, `t = 2`,
authorized coalitions `S₁ = {0, 1, 2}` and `S₂ = {2, 3, 4}`, corrupt coalition `I = {0, 1}`):
exercises `verifySig_honest`, `aggregateSig_eq_of_verifySig`, `aggregateSig_eq_of_verifySig_two`
(directly with `primePairing.pair_right_generator_injective`), `threshBLSEufCmaGame_eq_single`,
and `succProbability_threshBLSEufCmaGame_le_coCdh` on a concrete `CallBounded 2 0` adversary that
issues both a corrupt partial-signing query (`0 ∈ I`, unlogged) and an honest partial-signing query
(`2 ∉ I`, logged). -/
example :
    ∃ (d : primePairing.G₀.Desc),
      letI : Fact (primePairing.G₀.order d).Prime := ⟨primePairing.G₀.prime_order d⟩
      ∃ (params : Shamir.Params (ZMod (primePairing.G₀.order d)) (Fin 5))
        (r : Shamir.Randomness params)
        (s : ZMod (primePairing.G₀.order d))
        (h : primePairing.G₀.Carrier d)
        (S₁ S₂ I : Finset (Fin 5))
        (A : ThreshBLSForger primePairing d params I),
      I.card = params.threshold ∧
      primePairing.G₀.order d = 11 ∧
      (∀ i : Fin 5,
        verifySig (primePairing.pair d) (primePairing.G₁.generator d)
          (Shamir.Feldman.evalCommit
            (Shamir.Feldman.commit params (primePairing.G₁.generator d) r s) (params.point i))
          h (Shamir.share params r s i • h)) ∧
      aggregateSig params S₁ (fun i : S₁ => Shamir.share params r s i.val • h) = s • h ∧
      aggregateSig params S₂ (fun i : S₂ => Shamir.share params r s i.val • h) = s • h ∧
      A.CallBounded 2 0 ∧
      (∀ [Fintype (primePairing.G₀.Carrier d)],
        threshBLSEufCmaGame primePairing d params I A =
          ROMSignature.eufCmaGame (primePairing.blsTypedROMScheme d)
            (threshToSingleBLSForger primePairing d params I Finset.Subset.rfl A)) ∧
      (∀ [Fintype (primePairing.G₀.Carrier d)],
        (Game.succProbability (threshBLSEufCmaGame primePairing d params I A) : ℝ) ≤
          2.72 * ((2 : ℕ) + 1 : ℝ) *
            (Game.succProbability (coCdhWith primePairing d params I I Finset.Subset.rfl A 2 0) :
              ℝ)) := by
  let d := testDesc
  let params := testParams
  let r : Shamir.Randomness params := ![(3 : ZMod 11), (5 : ZMod 11)]
  let s : ZMod (primePairing.G₀.order d) := (7 : ZMod 11)
  let h : primePairing.G₀.Carrier d := (4 : ZMod 11)
  let S₁ : Finset (Fin 5) := {0, 1, 2}
  let S₂ : Finset (Fin 5) := {2, 3, 4}
  let I : Finset (Fin 5) := {0, 1}
  have hS₁ : Shamir.authorized params S₁ := by
    change 2 + 1 ≤ ({0, 1, 2} : Finset (Fin 5)).card; decide
  have hS₂ : Shamir.authorized params S₂ := by
    change 2 + 1 ≤ ({2, 3, 4} : Finset (Fin 5)).card; decide
  have hI : I.card = params.threshold := by
    change ({0, 1} : Finset (Fin 5)).card = 2; decide
  have hhonest : ∀ i : Fin 5,
      verifySig (primePairing.pair d) (primePairing.G₁.generator d)
        (Shamir.Feldman.evalCommit
          (Shamir.Feldman.commit params (primePairing.G₁.generator d) r s) (params.point i))
        h (Shamir.share params r s i • h) :=
    fun i => verifySig_honest (primePairing.pair d) (primePairing.G₁.generator d) params r s i h
  have h1 := aggregateSig_eq_of_verifySig (primePairing.pair_right_generator_injective d) params
    (Shamir.Feldman.commit params (primePairing.G₁.generator d) r s)
    (Shamir.Feldman.commit_zero ..) hS₁ h _ (fun i => hhonest i.val)
  have h12 := aggregateSig_eq_of_verifySig_two (primePairing.pair_right_generator_injective d)
    params (Shamir.Feldman.commit params (primePairing.G₁.generator d) r s)
    hS₁ hS₂ h _ _ (fun i => hhonest i.val) (fun i => hhonest i.val)
  let S := ROMSignature.ForgerSpec (Fin 5 × List Bool) (List Bool)
    (primePairing.G₀.Carrier d) (primePairing.G₀.Carrier d)
  let A : ThreshBLSForger primePairing d params I :=
    { Coins := Unit
      coins := PMF.pure ()
      forge := fun _ _ _ => do
        let σ₀ ← OracleComp.query (spec := S) (.inl ((0 : Fin 5), [false]))
        let σ₂ ← OracleComp.query (spec := S) (.inl ((2 : Fin 5), [true]))
        return ([false], σ₀ + σ₂) }
  have hbd : A.CallBounded 2 0 := fun _ _ _ =>
    ⟨((IsCostBounded.query (spec := S) (.inl (0, [false]))).bind fun _ =>
        (IsCostBounded.query (spec := S) (.inl (2, [true]))).bind fun _ =>
          IsCostBounded.pure _ 0).mono (by simp [ROMSignature.signingCost]),
     ((IsCostBounded.query (spec := S) (.inl (0, [false]))).bind fun _ =>
        (IsCostBounded.query (spec := S) (.inl (2, [true]))).bind fun _ =>
          IsCostBounded.pure _ 0).mono (by simp [ROMSignature.hashCost])⟩
  exact ⟨d, params, r, s, h, S₁, S₂, I, A, hI, rfl, hhonest, h1, h12.symm.trans h1, hbd,
    threshBLSEufCmaGame_eq_single primePairing d params I Finset.Subset.rfl hI A,
    coCdhWith_bound primePairing d params I I Finset.Subset.rfl hI A hbd⟩

/-- Logging boundary check on `threshBLSHandler`: querying corrupt party `0 ∈ {0, 1}` on `[false]`
leaves the signed log unchanged, while querying honest party `2 ∉ {0, 1}` on `[true]` records
`[true]`. -/
example (α : ZMod (primePairing.G₀.order testDesc)) (r : Shamir.Randomness testParams)
    (cache : List (List Bool × primePairing.G₀.Carrier testDesc)) (signed : List (List Bool))
    [Fintype (primePairing.G₀.Carrier testDesc)] :
    ((threshBLSHandler primePairing testDesc testParams ({0, 1} : Finset (Fin 5)) α r
        (.inl (0, [false]))).run (cache, signed)).map (fun res => res.2.2) = PMF.pure signed ∧
      ((threshBLSHandler primePairing testDesc testParams ({0, 1} : Finset (Fin 5)) α r
        (.inl (2, [true]))).run (cache, signed)).map (fun res => res.2.2) =
          PMF.pure ([true] :: signed) := by
  have h0 : (0 : Fin 5) ∈ ({0, 1} : Finset (Fin 5)) := by decide
  have h2 : (2 : Fin 5) ∉ ({0, 1} : Finset (Fin 5)) := by decide
  constructor <;>
    simp [threshBLSHandler, StateT.run, h0, h2, Bind.bind, Pure.pure, pmf_norm]

/-- Negative boundary witness: when `|I| = t + 1` (authorized coalition `{0, 1, 2}` for `t = 2`),
the adversary aggregates its own secret shares on an unqueried message `[]` with `0` partial-
signing queries and achieves `threshBLSEufCmaGame ... = PMF.pure true` (exercising
`aggregateSig_honest`). -/
example :
    ∃ (I : Finset (Fin 5)) (A : ThreshBLSForger primePairing testDesc testParams I),
      I.card = testParams.threshold + 1 ∧
      A.CallBounded 0 1 ∧
      ∀ [Fintype (primePairing.G₀.Carrier testDesc)],
        threshBLSEufCmaGame primePairing testDesc testParams I A = PMF.pure true := by
  let d := testDesc
  let params := testParams
  let I : Finset (Fin 5) := {0, 1, 2}
  have hIcard : I.card = params.threshold + 1 := by
    change ({0, 1, 2} : Finset (Fin 5)).card = 2 + 1; decide
  have hIauth : Shamir.authorized params I := hIcard.ge
  let S := ROMSignature.ForgerSpec (Fin 5 × List Bool) (List Bool)
    (primePairing.G₀.Carrier d) (primePairing.G₀.Carrier d)
  let A : ThreshBLSForger primePairing d params I :=
    { Coins := Unit
      coins := PMF.pure ()
      forge := fun _ corruptShares _ => do
        let h ← OracleComp.query (spec := S) (.inr [])
        return ([], aggregateSig params I fun i : I => corruptShares i • h) }
  have hbd : A.CallBounded 0 1 := fun _ _ _ =>
    ⟨((IsCostBounded.query (spec := S) (.inr [])).bind fun _ =>
        IsCostBounded.pure _ 0).mono (by simp [ROMSignature.signingCost]),
     ((IsCostBounded.query (spec := S) (.inr [])).bind fun _ =>
        IsCostBounded.pure _ 0).mono (by simp [ROMSignature.hashCost])⟩
  refine ⟨I, A, hIcard, hbd, ?_⟩
  intro _
  unfold threshBLSEufCmaGame
  simp only [A, PairingGroupFamily.blsTypedROMScheme, interp_norm, threshBLSHandler]
  dsimp only [StateT.run]
  simp only [Bind.bind, Pure.pure, Functor.map, pmf_norm,
    List.contains_nil, Bool.not_false, Bool.and_true]
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun α _ => ?_).trans
    (PMF.bind_const _ _)
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_).trans
    (PMF.bind_const _ _)
  refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun ⟨hval, cache'⟩ hres => ?_).trans
    (PMF.bind_const _ _)
  have hhit := ROMSignature.run_oracle_of_lookup_eq_some
    ((@RandomOracle.mem_support_memoize_lookup (List Bool) (primePairing.G₀.Carrier d)
      instBEqOfDecidableEq _ _ ([] : List Bool) _ _ _ hres).1)
  change ((ROMSignature.oracle (primePairing.G₀.Carrier d) ([] : List Bool)).run cache').bind _ = _
  rw [hhit, PMF.pure_bind]
  congr 1
  simp only [decide_eq_true_eq]
  rw [aggregateSig_honest params r α hIauth hval, Shamir.Feldman.commit_zero,
    LinearMap.map_smul₂, map_smul]

private def zeroWordThreshBLSForger (P : PairingGroupFamily) : WordThreshBLSForger P :=
  fun _ d _ _ => pure ([], P.G₀.encode d 0)

private theorem zeroWordThreshBLSForger_isOraclePPT (P : PairingGroupFamily) :
    (zeroWordThreshBLSForger P).IsOraclePPT := by
  ppt [WordThreshBLSForger.IsOraclePPT, zeroWordThreshBLSForger, encThreshBLSPublicInput]

/-- Non-vacuity of `ThreshBLSSchedule`, `isOraclePPT_threshToSingleBLSWordForger`, and
`StaticThreshBLSEUFCMA`: over `primeDecodablePairing` with constant descriptor `testDesc`
(`q = 11`), `N = 5`, `t = 2`, and `corrupt = [0]`, the uniform reduction is oracle-PPT on
`zeroWordThreshBLSForger`, and `StaticThreshBLSEUFCMA` fails because outputting `([], encode 0)`
verifies whenever `H([]) = 0` (probability at least `1 / 11`). -/
example :
    let cfg : ThreshBLSSchedule primeDecodablePairing.toPairingGroupFamily :=
      { description := fun _ => testDesc
        numParties := fun _ => 5
        threshold := fun _ => 2
        corrupt := fun _ => [0]
        threshold_lt_numParties := fun _ => by decide
        numParties_lt_order := fun _ => by decide
        corrupt_nodup := fun _ => by decide
        corrupt_lt := fun _ => by decide
        corrupt_length_le := fun _ => by decide
        computableInPolyTime_description := .const _
        computableInPolyTime_numParties := .const _
        computableInPolyTime_threshold := .const _
        computableInPolyTime_corrupt := .const _ }
    IsOraclePPT
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits)
      (threshToSingleBLSWordForger primeDecodablePairing cfg
        (zeroWordThreshBLSForger primeDecodablePairing.toPairingGroupFamily)) ∧
    ¬ StaticThreshBLSEUFCMA primeDecodablePairing cfg := by
  intro cfg
  refine ⟨isOraclePPT_threshToSingleBLSWordForger primeDecodablePairing cfg
    (zeroWordThreshBLSForger_isOraclePPT _), ?_⟩
  intro hsec
  have hneg := hsec (zeroWordThreshBLSForger _) (zeroWordThreshBLSForger_isOraclePPT _)
  have h11 : (11 : ℝ≥0) ≠ 0 := by exact_mod_cast (by decide : (11 : ℕ) ≠ 0)
  refine not_negligible_of_eventually_ge (c := (11 : ℝ≥0)⁻¹) (inv_ne_zero h11)
    (Filter.Eventually.of_forall fun n => ?_) hneg
  have hge : (11 : ℝ≥0∞)⁻¹ ≤
      (wordThreshBLSEufCmaGame primeDecodablePairing cfg
        (zeroWordThreshBLSForger _) n) true := by
    simp only [wordThreshBLSEufCmaGame, cfg, zeroWordThreshBLSForger,
      ProbOracleComp.runWith_pure, PMF.pure_bind]
    refine Cslib.Probability.PMF.le_bind_apply_on_support _ fun αNat _ =>
      Cslib.Probability.PMF.le_bind_apply_on_support _ fun rNats _ => ?_
    simp only [DecodablePairingGroupFamily.blsNativeROMScheme, interp_norm,
      List.contains_nil, Bool.not_false, Bool.and_true]
    rw [ROMSignature.run_oracle_of_lookup_eq_none rfl]
    simp only [pmf_norm, PMF.bind_apply]
    refine le_trans ?_ (le_tsum _ (0 : ZMod 11))
    have h0 : primeDecodablePairing.isElem₀ (testDesc, []) = true := by
      change (primeDecodablePairing.decode₀ testDesc
        (primeDecodablePairing.G₀.encode testDesc 0)).isSome = true
      rw [primeDecodablePairing.decode₀_encode testDesc 0]
      rfl
    have hp : ∀ y, primePairEncoded (testDesc, [], y) = [] := fun y => by
      change (0 * Turing.MultiTapeTM.ofBits y % testDesc.val).bits = []
      simp
    simp [h0, hp]
  rw [Game.succProbability]
  rw [show (11 : ℝ≥0∞)⁻¹ = (((11 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) by
    rw [ENNReal.coe_inv h11, ENNReal.coe_ofNat]] at hge
  exact ENNReal.coe_le_coe.mp (hge.trans (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)).ge)

/-- External `module` boundary check on `wordThreshBLSOracle`: querying corrupt party `0 ∈ [0]`
leaves `signed` unchanged, querying honest party `2 ∉ [0]` prepends `[true]` to `signed`, and
querying out-of-range party `5 ≥ 5` returns `[]` without modifying `(cache, signed)`. -/
example (α : ZMod (primePairing.G₀.order testDesc))
    (r : Shamir.Randomness
      (Shamir.zmodShamirParams (p := 11) (by decide : 2 < 5) (by decide : 5 < 11)))
    (cache : List (List Bool × primePairing.G₀.Carrier testDesc)) (signed : List (List Bool))
    [Fintype (primePairing.G₀.Carrier testDesc)] :
    (wordThreshBLSOracle primePairing testDesc (by decide : 2 < 5) (by decide : 5 < 11) [0] α r
        (.partialSign, Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
          Turing.MultiTapeTM.encBits (0, [false])) (cache, signed)).map (fun ⟨_, _, s⟩ => s) =
      PMF.pure signed ∧
    (wordThreshBLSOracle primePairing testDesc (by decide : 2 < 5) (by decide : 5 < 11) [0] α r
        (.partialSign, Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
          Turing.MultiTapeTM.encBits (2, [true])) (cache, signed)).map (fun ⟨_, _, s⟩ => s) =
      PMF.pure ([true] :: signed) ∧
    wordThreshBLSOracle primePairing testDesc (by decide : 2 < 5) (by decide : 5 < 11) [0] α r
        (.partialSign, Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat
          Turing.MultiTapeTM.encBits (5, [true])) (cache, signed) =
      PMF.pure ([], (cache, signed)) := by
  have hdec0 : (Turing.MultiTapeTM.Decoder.nat.pair Turing.MultiTapeTM.Decoder.bits).decode
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits
        (0, [false])) = (0, [false]) :=
    (Turing.MultiTapeTM.Decoder.nat.pair Turing.MultiTapeTM.Decoder.bits).decode_enc _
  have hdec2 : (Turing.MultiTapeTM.Decoder.nat.pair Turing.MultiTapeTM.Decoder.bits).decode
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits
        (2, [true])) = (2, [true]) :=
    (Turing.MultiTapeTM.Decoder.nat.pair Turing.MultiTapeTM.Decoder.bits).decode_enc _
  have hdec5 : (Turing.MultiTapeTM.Decoder.nat.pair Turing.MultiTapeTM.Decoder.bits).decode
      (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits
        (5, [true])) = (5, [true]) :=
    (Turing.MultiTapeTM.Decoder.nat.pair Turing.MultiTapeTM.Decoder.bits).decode_enc _
  refine ⟨?_, ?_, ?_⟩
  · simp only [wordThreshBLSOracle, hdec0]
    simp [Bind.bind, Pure.pure, pmf_norm]
  · simp only [wordThreshBLSOracle, hdec2]
    simp [Bind.bind, Pure.pure, pmf_norm]
  · simp only [wordThreshBLSOracle, hdec5]
    simp

/-- External `module` usability witness for `WordThreshBLSForger.IsOraclePPT`: a concrete
input-reading adversary that queries `.hash` and `.partialSign` (truncating replies to
`(P.G₀.encDesc d).length + 1`) and outputs `(commitments.headD [], σ)`. -/
example (P : PairingGroupFamily) :
    let A : WordThreshBLSForger P := fun _ d commitments corruptShares => do
      let cap := (P.G₀.encDesc d).length + 1
      let tag := Turing.MultiTapeTM.encNat (corruptShares.headD 0)
      let _h ← List.take cap <$> Cslib.ProbOracleComp.query (ThreshBLSOracleOp.hash, tag)
      let σ ← List.take cap <$> Cslib.ProbOracleComp.query (ThreshBLSOracleOp.partialSign,
        Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits (0, tag))
      return (commitments.headD [], σ)
    A.IsOraclePPT := by
  intro A
  unfold WordThreshBLSForger.IsOraclePPT A
  realize_ppt [encThreshBLSPublicInput]

end Merged_ThresholdBLS

namespace ThresholdVSSBeacon

/-!
## Broken-Group Falsification and `module` Clients for `Threshold.Beacon` and `Threshold.VSS`

Independent broken-group falsification tests (using plain `module` imports, zero `import all`):

1. **Threshold BLS beacon raw-proof unforgeability falsification (`primeDecodablePairing`, `d7`)**:
   `primeDecodableBeaconBreaker` is certified `WordBeaconProofForger.IsOraclePPT`, forges round `0`
   with exact `Game.succProbability = 1`, and refutes `BLSBeaconProofUnforgeable
   primeDecodablePairing cfg7`.
2. **Pedersen VSS word-realized binding falsification (`primeDecodableFields` at `d7`, `t = 1`,
   `Fin 3`)**: instantiates `(A, Aword, hrealize, hAword)` on `primeDecodableFields` with
   `threshold = 1` (`|parties| = 3`) and a computable `IsPPTOn` trapdoor equivocator
   `primeDecodablePedersenWordBreaker` that breaks `pedersenVSSFamilyEquivocationGame` with
   probability `≥ 1 / 7` (`¬ Negligible`), witnessing both non-vacuity of the canonically sorted
   realization interface with a multi-party winning adversary and necessity of
   `PrimeOrderGroupFamily.DiscreteLog` in `pedersenVSS_binding_of_discreteLog`.
-/

open scoped NNReal
open scoped Cslib.Crypto.Protocols.Threshold.BLS
open scoped Cslib.Crypto.Protocols.SecretSharing.Shamir.Pedersen
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.Threshold
open Cslib.Crypto.Protocols.Threshold.VSS
open Cslib.Crypto.Protocols.Threshold.Beacon
open CslibFrontierTests.Crypto.Pairing

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Constant `d7` threshold BLS schedule on `primeDecodablePairing` (`N = 3, t = 1`, `[0]`). -/
private abbrev cfg7 : BLS.ThreshBLSSchedule primeDecodablePairing.toPairingGroupFamily where
  description _ := d7
  numParties _ := 3
  threshold _ := 1
  corrupt _ := [0]
  threshold_lt_numParties _ := by decide
  numParties_lt_order _ := by decide
  corrupt_nodup _ := by decide
  corrupt_lt _ := by decide
  corrupt_length_le _ := by decide
  computableInPolyTime_description := .const _
  computableInPolyTime_numParties := .const _
  computableInPolyTime_threshold := .const _
  computableInPolyTime_corrupt := .const _

/-- Broken-group uniform strict oracle-PPT proof forger on `primeDecodablePairing` at `d7`: decodes
`α` directly from `commits.headD []`, queries `(.hash, encNat 0)` for `h`, and outputs
`(0, ((α * h) % 7).bits)`. -/
private def primeDecodableBeaconBreaker :
    WordBeaconProofForger primeDecodablePairing.toPairingGroupFamily :=
  fun _ _ commits _ => do
    let hWord ← List.take 3 <$> ProbOracleComp.query (BeaconOracleOp.hash, encNat 0)
    return (0, ((ofBits (commits.headD []) * ofBits hWord) % 7).bits)

private theorem isOraclePPT_primeDecodableBeaconBreaker :
    primeDecodableBeaconBreaker.IsOraclePPT := by
  unfold WordBeaconProofForger.IsOraclePPT primeDecodableBeaconBreaker
  have _ := Decoder.nat.computableInPolyTime
  realize_ppt

private theorem take_three_primeEncode_d7 (h : ZMod 7) :
    List.take 3 (primeDecodablePairing.G₀.encode d7 h) = primeDecodablePairing.G₀.encode d7 h := by
  fin_cases h <;> decide

private theorem primeDecodableBeaconBreaker_inner_eq_true (n αNat : ℕ) :
    (Protocols.ROMSignature.oracle (ZMod 7) (encNat 0) []).bind (fun a =>
      PMF.map (fun x => x.1)
        ((OracleComp.interpret (Protocols.ROMSignature.oracle (ZMod 7))
              ((primeDecodablePairing.blsNativeROMScheme n d7).verify
                ((αNat : ZMod 7) • (1 : ZMod 7)).val.bits (encNat 0)
                (ofBits ((αNat : ZMod 7) • (1 : ZMod 7)).val.bits *
                  ofBits (List.take 3 a.1.val.bits) % 7).bits)).run
          a.2)) = PMF.pure true := by
  have horacle : Protocols.ROMSignature.oracle (ZMod 7) (encNat 0) [] =
      (PMF.uniformOfFintype (ZMod 7)).map fun h => (h, [(encNat 0, h)]) :=
    Protocols.ROMSignature.run_oracle_of_lookup_eq_none rfl
  rw [horacle, PMF.bind_map]
  have hstep : ∀ h : ZMod 7,
      PMF.map (fun x => x.1)
        ((OracleComp.interpret (Protocols.ROMSignature.oracle (ZMod 7))
              ((primeDecodablePairing.blsNativeROMScheme n d7).verify
                ((αNat : ZMod 7) • (1 : ZMod 7)).val.bits (encNat 0)
                (ofBits ((αNat : ZMod 7) • (1 : ZMod 7)).val.bits *
                  ofBits (List.take 3 h.val.bits) % 7).bits)).run
          [(encNat 0, h)]) = PMF.pure true := by
    intro h
    simp only [DecodablePairingGroupFamily.blsNativeROMScheme, interp_norm]
    rw [Protocols.ROMSignature.run_oracle_of_lookup_eq_some (c := h) (by simp)]
    simp only [pmf_norm]
    have htake : List.take 3 h.val.bits = h.val.bits := take_three_primeEncode_d7 h
    have hbits : ∀ m : ℕ, ofBits m.bits = m := fun m => Decoder.nat.decode_enc m
    rw [htake, hbits, hbits]
    have hmul : ((((αNat : ZMod 7) • (1 : ZMod 7)).val * h.val) % 7).bits =
        primeDecodablePairing.G₀.encode d7 ((αNat : ZMod 7) • h) := by
      change (((((αNat : ZMod 7) * 1).val * h.val) % 7).bits) = (((αNat : ZMod 7) * h).val).bits
      simp [ZMod.val_mul]
    rw [hmul]
    have his : primeDecodablePairing.isElem₀ (d7,
        primeDecodablePairing.G₀.encode d7 ((αNat : ZMod 7) • h)) = true := by
      change (primeDecodablePairing.decode₀ d7
        (primeDecodablePairing.G₀.encode d7 ((αNat : ZMod 7) • h))).isSome = true
      rw [primeDecodablePairing.decode₀_encode]
      rfl
    have hpair : primeDecodablePairing.pairEncoded
          (d7, primeDecodablePairing.G₀.encode d7 h,
            primeDecodablePairing.G₁.encode d7
              ((αNat : ZMod 7) • primeDecodablePairing.G₁.generator d7)) =
        primeDecodablePairing.pairEncoded
          (d7, primeDecodablePairing.G₀.encode d7 ((αNat : ZMod 7) • h),
            primeDecodablePairing.G₁.encode d7 (primeDecodablePairing.G₁.generator d7)) := by
      rw [primeDecodablePairing.pairEncoded_encode, primeDecodablePairing.pairEncoded_encode]
      congr 1
      change h * ((αNat : ZMod 7) * 1) = ((αNat : ZMod 7) * h) * 1
      ring
    have hpair' : primePairEncoded (d7, h.val.bits, ((αNat : ZMod 7) • (1 : ZMod 7)).val.bits) =
        primePairEncoded (d7, ((αNat : ZMod 7) • h).val.bits, (1 : ZMod 7).val.bits) := hpair
    simp only [his, hpair', decide_true, Bool.and_self]
  simp_rw [Function.comp_def, hstep]
  exact PMF.bind_const _ _

private theorem primeDecodableBeaconBreaker_game_eq_true (n : ℕ) :
    blsBeaconProofUnforgeabilityGame primeDecodablePairing cfg7 primeDecodableBeaconBreaker n =
      PMF.pure true := by
  unfold blsBeaconProofUnforgeabilityGame primeDecodableBeaconBreaker
  simp only [cfg7, runWith_norm, wordBLSBeaconOracle, pmf_norm, List.contains_nil,
    Bool.not_false, Bool.and_true]
  have hhead : ∀ (αNat : ℕ) (rNats : List ℕ),
      (List.ofFn fun k : Fin (1 + 1) =>
        (Shamir.Feldman.commit
          (Shamir.zmodShamirParams (cfg7.threshold_lt_numParties n) (cfg7.numParties_lt_order n))
          (1 : ZMod 7) (fun k => (rNats.getD k.val 0 : ZMod 7)) (αNat : ZMod 7) k).val.bits).headD
        [] = ((αNat : ZMod 7) • (1 : ZMod 7)).val.bits := fun αNat rNats => by
    simp only [List.ofFn_succ, List.headD_cons]
    congr 2
  simp_rw [hhead, primeDecodableBeaconBreaker_inner_eq_true, PMF.bind_const]

/-- Independent falsification of `BLSBeaconProofUnforgeable` on `primeDecodablePairing` at `cfg7`:
`primeDecodableBeaconBreaker` is uniform strict oracle-PPT and wins with exact probability `1`. -/
example (n : ℕ) :
    primeDecodableBeaconBreaker.IsOraclePPT ∧
    Game.succProbability
      (blsBeaconProofUnforgeabilityGame primeDecodablePairing cfg7 primeDecodableBeaconBreaker n) =
      1 ∧
    ¬ BLSBeaconProofUnforgeable primeDecodablePairing cfg7 := by
  have h1 : ∀ k, Game.succProbability
      (blsBeaconProofUnforgeabilityGame primeDecodablePairing cfg7 primeDecodableBeaconBreaker k) =
      1 := fun k => by
    rw [primeDecodableBeaconBreaker_game_eq_true k]
    simp [Game.succProbability]
  have hnot : ¬ BLSBeaconProofUnforgeable primeDecodablePairing cfg7 := fun hsec =>
    not_negligible_of_eventually_ge (c := 1) one_ne_zero
      (Filter.Eventually.of_forall fun k => (h1 k).ge)
      (hsec primeDecodableBeaconBreaker isOraclePPT_primeDecodableBeaconBreaker)
  exact ⟨isOraclePPT_primeDecodableBeaconBreaker, h1 n, hnot⟩

/-- Threshold-`1` three-party Shamir parameters on `primeDecodableFields` at `d7` (falling back to
single-party threshold-`0` for smaller orders). -/
private def pedParams3 (d : primeDecodableFields.Desc) :
    letI : Fact (primeDecodableFields.order d).Prime := ⟨primeDecodableFields.prime_order d⟩
    Shamir.Params (ZMod (primeDecodableFields.order d))
      (Fin (if primeDecodableFields.order d = 7 then 3 else 1)) :=
  letI : Fact (primeDecodableFields.order d).Prime := ⟨primeDecodableFields.prime_order d⟩
  Shamir.zmodShamirParams
    (t := if primeDecodableFields.order d = 7 then 1 else 0)
    (k := if primeDecodableFields.order d = 7 then 3 else 1)
    (by split_ifs <;> decide)
    (by
      have := (primeDecodableFields.prime_order d).two_le
      split_ifs <;> omega)

/-- Typed threshold-`1` trapdoor equivocator attacking `primeDecodableFields` when `d.val = 7` and
`h ≠ 0` (opening to all 3 parties in `Fin 3`, falling back to the zero opening otherwise). -/
private noncomputable def primeDecodablePedersenBreaker :
    ℕ → ∀ (d : primeDecodableFields.Desc), primeDecodableFields.Carrier d →
      PMF (Equivocation (Fin (if primeDecodableFields.order d = 7 then 3 else 1))
        (Fin ((pedParams3 d).threshold + 1) → primeDecodableFields.Carrier d)
        (Shamir.Pedersen.Share (ZMod (primeDecodableFields.order d)))) :=
  fun _ d h =>
    letI : Fact (primeDecodableFields.order d).Prime := ⟨primeDecodableFields.prime_order d⟩
    if d.val = 7 ∧ h ≠ 0 then
      pedersenTrapdoorEquivocator (pedParams3 d) (primeDecodableFields.generator d) h 0 0 1
    else
      PMF.pure
        { commit := fun _ => 0
          first := ⟨Finset.univ, fun _ => ⟨0, 0⟩⟩
          second := ⟨Finset.univ, fun _ => ⟨0, 0⟩⟩ }

private def mkPedersenWordEquiv3 (vb : ℕ × ℕ) : Shamir.Pedersen.WordEquivocation :=
  { commitments := [[], []]
    first := [⟨1, 0, 0⟩, ⟨2, 0, 0⟩, ⟨3, 0, 0⟩]
    second := [⟨1, vb.1, vb.2⟩, ⟨2, vb.1, vb.2⟩, ⟨3, vb.1, vb.2⟩] }

/-- Computable word-level realization of `primeDecodablePedersenBreaker` at `d7` (`threshold = 1`,
3 parties canonically ordered by node `1, 2, 3`): on `d.val = 7` and `h ≠ 0`, computes
`(-h⁻¹ : ZMod 7).val = (7 - (h^5 % 7)) % 7` directly from `hWord`. -/
private def primeDecodablePedersenWordBreaker :
    ℕ → primeDecodableFields.Desc × List Bool → ProbComp Shamir.Pedersen.WordEquivocation :=
  fun _ inp =>
    let k := ofBits inp.2
    let invNeg := (7 - (k * k * k * k * k % 7)) % 7
    let vb : ℕ × ℕ := if inp.1.val == 7 && k != 0 then (1, invNeg) else (0, 0)
    pure (mkPedersenWordEquiv3 vb)

private theorem isPPTOn_primeDecodablePedersenWordBreaker :
    IsPPTOn primeDecodableFields.toPrimeOrderGroupFamily.encDiscreteLogInput
      Shamir.Pedersen.encWordEquivocation
      (fun inp => primeDecodablePedersenWordBreaker inp.1 inp.2) := by
  have hmk : ComputableInPolyTime mkPedersenWordEquiv3 (encProd encNat encNat)
      Shamir.Pedersen.encWordEquivocation := by
    unfold mkPedersenWordEquiv3
    polytime
  have hvb : IsPPTOn primeDecodableFields.toPrimeOrderGroupFamily.encDiscreteLogInput
      (encProd encNat encNat)
      (fun inp =>
        let k := ofBits inp.2.2
        let invNeg := (7 - (k * k * k * k * k % 7)) % 7
        pure (if inp.2.1.val == 7 && k != 0 then (1, invNeg) else (0, 0))) := by
    unfold PrimeOrderGroupFamily.encDiscreteLogInput
    have _ := Decoder.nat.computableInPolyTime
    have _ := CslibFrontierTests.Crypto.PrimeFieldGroups.computableInPolyTime_val
    realize_ppt
  simpa only [primeDecodablePedersenWordBreaker, map_pure] using hvb.map hmk

private theorem zmod7_neg_inv_val (α : ZMod 7) (hα : α ≠ 0) :
    (-α⁻¹ : ZMod 7).val =
      (7 - (α.val * α.val * α.val * α.val * α.val % 7)) % 7 := by
  have hinv : α⁻¹ = α ^ 5 := inv_eq_of_mul_eq_one_right <| by
    fin_cases α
    · exact absurd rfl hα
    all_goals decide
  rw [hinv]
  fin_cases α
  · exact absurd rfl hα
  all_goals decide

private theorem primeDecodablePedersenBreaker_realize (n : ℕ)
    (d : primeDecodableFields.Desc) (hd : d ∈ (PMF.pure d7).support) :
    letI : Fact (primeDecodableFields.order d).Prime := ⟨primeDecodableFields.prime_order d⟩
    ∀ α : ZMod (primeDecodableFields.order d),
      (primeDecodablePedersenBreaker n d (α • primeDecodableFields.generator d)).map
          (fun e => Shamir.Pedersen.encodeEquivocation
            primeDecodableFields.toPrimeOrderGroupFamily d (pedParams3 d)
            (toPedersenEquivocation e)) =
        ProbComp.eval (primeDecodablePedersenWordBreaker n
          (d, primeDecodableFields.encode d (α • primeDecodableFields.generator d))) := by
  have hd7 : d = d7 := by simpa [PMF.support_pure] using hd
  subst hd7
  intro α
  let l3 : List (Fin (if primeDecodableFields.order d7 = 7 then 3 else 1)) :=
    [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]
  have hpw : l3.Pairwise fun i j => ((pedParams3 d7).point i).val < ((pedParams3 d7).point j).val :=
    by decide
  have hmem : ∀ i, i ∈ l3 ↔ i ∈ (Finset.univ :
      Finset (Fin (if primeDecodableFields.order d7 = 7 then 3 else 1))) := by
    intro i; fin_cases i <;> decide
  have hthr : (pedParams3 d7).threshold = 1 := rfl
  have h1val : (1 : ZMod 7).val = 1 := rfl
  have hpts : ((pedParams3 d7).point ⟨0, by decide⟩).val = 1 ∧
      ((pedParams3 d7).point ⟨1, by decide⟩).val = 2 ∧
      ((pedParams3 d7).point ⟨2, by decide⟩).val = 3 := by decide
  by_cases hα : α = 0
  · subst hα
    have h0 : ofBits ([] : List Bool) = 0 := rfl
    simp only [primeDecodablePedersenBreaker, primeDecodablePedersenWordBreaker, PMF.pure_map,
      ProbComp.eval_pure, zero_smul, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
    refine congrArg PMF.pure ?_
    rw [Shamir.Pedersen.encodeEquivocation_eq_of_pairwise
      primeDecodableFields.toPrimeOrderGroupFamily d7 (pedParams3 d7) _ l3 l3 hpw hmem hpw hmem]
    simp only [toPedersenEquivocation, mkPedersenWordEquiv3, l3, List.map_cons, List.map_nil,
      hpts.1, hpts.2.1, hpts.2.2, hthr]
    simp [h0, List.ofFn_succ]
  · have hinv := zmod7_neg_inv_val α hα
    have hα_bits : ofBits α.val.bits = α.val := Decoder.nat.decode_enc α.val
    have hne0 : α • primeDecodableFields.generator d7 ≠ 0 := by
      change α * 1 ≠ 0; simpa using hα
    have hif : primeDecodablePedersenBreaker n d7 (α • primeDecodableFields.generator d7) =
        pedersenTrapdoorEquivocator (pedParams3 d7) (primeDecodableFields.generator d7)
          (α • primeDecodableFields.generator d7) 0 0 1 := by
      dsimp only [primeDecodablePedersenBreaker]
      rw [ite_eq_left_iff]
      intro h
      exact absurd ⟨rfl, hne0⟩ h
    rw [hif]
    simp only [primeDecodablePedersenWordBreaker, pedersenTrapdoorEquivocator, PMF.pure_map,
      ProbComp.eval_pure]
    refine congrArg PMF.pure ?_
    rw [Shamir.Pedersen.encodeEquivocation_eq_of_pairwise
      primeDecodableFields.toPrimeOrderGroupFamily d7 (pedParams3 d7) _ l3 l3 hpw hmem hpw hmem]
    simp only [toPedersenEquivocation, mkPedersenWordEquiv3, l3, List.map_cons, List.map_nil,
      hpts.1, hpts.2.1, hpts.2.2, hthr]
    simp [hα, hα_bits, hinv, h1val, Shamir.Pedersen.commit, Shamir.Feldman.commit,
      primeDecodableFields, CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields, d7,
      List.ofFn_succ]

/-- Independent broken-group falsification of `pedersenVSSFamilyEquivocationGame` on
`primeDecodableFields` at `d7` with `threshold = 1` (`Fin 3`, 3 parties):
`primeDecodablePedersenBreaker` is realized by the `IsPPTOn` word-level adversary
`primeDecodablePedersenWordBreaker` (`hrealize`, `hAword`) and wins with non-negligible probability
(`≥ 1 / 7`), demonstrating both non-vacuity of the canonically sorted realization interface at
`threshold ≥ 1` and necessity of `DiscreteLog` in `pedersenVSS_binding_of_discreteLog`. -/
example :
    (pedParams3 d7).threshold = 1 ∧
    IsPPTOn primeDecodableFields.toPrimeOrderGroupFamily.encDiscreteLogInput
      Shamir.Pedersen.encWordEquivocation
      (fun inp => primeDecodablePedersenWordBreaker inp.1 inp.2) ∧
    (∀ n, Game.succProbability (pedersenVSSFamilyEquivocationGame
        primeDecodableFields.toPrimeOrderGroupFamily (fun _ => PMF.pure d7) pedParams3
        primeDecodablePedersenBreaker n) ≤
      Game.succProbability (Shamir.Pedersen.bindingGame
        primeDecodableFields.toPrimeOrderGroupFamily (fun _ => PMF.pure d7)
        (fun d => (pedParams3 d).threshold) primeDecodablePedersenWordBreaker n)) ∧
    ¬ Negligible fun n => Game.succProbability (pedersenVSSFamilyEquivocationGame
        primeDecodableFields.toPrimeOrderGroupFamily (fun _ => PMF.pure d7) pedParams3
        primeDecodablePedersenBreaker n) := by
  have hge : ∀ n, ((7 : ℝ≥0)⁻¹ : ℝ≥0) ≤ Game.succProbability (pedersenVSSFamilyEquivocationGame
      primeDecodableFields.toPrimeOrderGroupFamily (fun _ => PMF.pure d7) pedParams3
      primeDecodablePedersenBreaker n) := by
    intro n
    have htrap : Game.succProbability ((pedersenVSS (pedParams3 d7) (1 : ZMod 7)
          ((1 : ZMod 7) • (1 : ZMod 7))).equivocationGame
        (primeDecodablePedersenBreaker n d7 ((1 : ZMod 7) • (1 : ZMod 7)))) = 1 := by
      have hdef : primeDecodablePedersenBreaker n d7 ((1 : ZMod 7) • (1 : ZMod 7)) =
          pedersenTrapdoorEquivocator (pedParams3 d7) (1 : ZMod 7) (1 : ZMod 7) 0 0 1 := by
        simp [primeDecodablePedersenBreaker, primeDecodableFields,
          CslibFrontierTests.Crypto.PrimeFieldGroups.primeFields]
      rw [hdef]
      exact (pedersenTrapdoorEquivocator_succProbability_eq_one (pedParams3 d7) (1 : ZMod 7)
        one_ne_zero 0 (zero_ne_one (α := ZMod 7))).1
    have hbind : (PMF.uniformOfFintype (ZMod 7) (1 : ZMod 7)) *
        ((pedersenVSS (pedParams3 d7) (1 : ZMod 7) ((1 : ZMod 7) • (1 : ZMod 7))).equivocationGame
          (primeDecodablePedersenBreaker n d7 ((1 : ZMod 7) • (1 : ZMod 7))) true) ≤
        (pedersenVSSFamilyEquivocationGame primeDecodableFields.toPrimeOrderGroupFamily
          (fun _ => PMF.pure d7) pedParams3 primeDecodablePedersenBreaker n) true := by
      unfold pedersenVSSFamilyEquivocationGame
      simp only [PMF.pure_bind, PMF.bind_apply, tsum_fintype]
      exact Finset.single_le_sum
        (f := fun a : ZMod 7 =>
          (PMF.uniformOfFintype (ZMod 7) a) *
            ((pedersenVSS (pedParams3 d7) (1 : ZMod 7) (a • (1 : ZMod 7))).equivocationGame
              (primeDecodablePedersenBreaker n d7 (a • (1 : ZMod 7))) true))
        (fun _ _ => bot_le) (Finset.mem_univ (1 : ZMod 7))
    have h1 : ((pedersenVSS (pedParams3 d7) (1 : ZMod 7)
          ((1 : ZMod 7) • (1 : ZMod 7))).equivocationGame
        (primeDecodablePedersenBreaker n d7 ((1 : ZMod 7) • (1 : ZMod 7))) true) = 1 := by
      rw [Game.succProbability] at htrap
      exact (ENNReal.toNNReal_eq_one_iff _).mp htrap
    rw [h1, mul_one, PMF.uniformOfFintype_apply, ZMod.card 7] at hbind
    rw [Game.succProbability]
    have h7 : ((7 : ENNReal)⁻¹).toNNReal = (7 : ℝ≥0)⁻¹ := by
      rw [ENNReal.toNNReal_inv]
      rfl
    rw [← h7]
    exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) hbind
  refine ⟨rfl, isPPTOn_primeDecodablePedersenWordBreaker, fun n =>
    succProbability_pedersenVSSFamilyEquivocationGame_le_bindingGame
      primeDecodableFields.toPrimeOrderGroupFamily (fun _ => PMF.pure d7) pedParams3
      primeDecodablePedersenBreaker primeDecodablePedersenWordBreaker n
      (primeDecodablePedersenBreaker_realize n),
    not_negligible_of_eventually_ge (c := (7 : ℝ≥0)⁻¹) (by norm_num)
      (Filter.Eventually.of_forall hge)⟩

end ThresholdVSSBeacon

/-!
## Tests for Naor–Pinkas–Reingold Distributed Threshold DDH-PRF Core

Non-vacuity witnesses for `Cslib.Crypto.Protocols.ThresholdPRF`:

1. **Chaum–Pedersen verified combination and hoisted completing-set simulation:** robust
   reconstruction against an arbitrary deviating share via `combine_eq_eval_of_verified_forks` over
   `(2, 3)` `ZMod 7` Shamir parameters, and a single completing subset `L` applied uniformly across
   `PMF.bind` over uniform `k` and distinct keys `k₁ ≠ k₂` via
   `eval_map_thresholdView_eq_sim_of_le`.
2. **Asymptotic word-level threshold DDH-PRF external `module` usability & non-vacuity:**
   concrete Schnorr-group `(23, 11, 2)` combination correctness `thresholdPRF_combine_honest`,
   `decodePartialQuery` boundary checks (canonical, out-of-party, empty, and malformed inputs),
   concrete input-reading `ThresholdPRFWordAdversary.IsOraclePPT` witness, game unfolding checks
   (`thresholdPRFWordRealGame` / `thresholdPRFWordIdealGame`), and
   `DDH.indistinguishable_thresholdPRFWord` instantiation for `(2, 3)`.
3. **Concrete word-level threshold DDH-PRF bounds and attack witnesses
   (`ThresholdPRF.Concrete`):** `< 1` error regime and monotonicity, finite-control
   `WithinDDHControl` transfers, Schnorr-group `(23, 11, 2)` over-threshold coalition break
   (`≥ 10 / 11`), and fixed-group zero-hash lower-bound and refutation witness (`10 / 121`).
-/

section

namespace CslibFrontierTests.Crypto.Protocols.ThresholdPRF

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ThresholdPRF
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability
open scoped NNReal

/-- Verified threshold combination witness over `(2, 3)` `ZMod 7`:
`combine_eq_eval_of_verified_forks` reconstructs `5 • (3 : ZMod 7)` over `{0, 1}` even when party
`2` submits arbitrary `bad2`. -/
theorem zmod7_verified_forks :
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    let params7 : Shamir.Params (ZMod 7) (Fin 3) :=
      { threshold := 1
        threshold_lt_card := by decide
        point := fun i : Fin 3 => (i.val : ZMod 7) + 1
        point_injective := by
          intro a b hab
          have hinj : ∀ x y : Fin 3,
              ((x.val : ZMod 7) + 1) = ((y.val : ZMod 7) + 1) → x.val = y.val := by
            decide +revert
          exact Fin.ext (hinj a b hab)
        point_nonzero := by decide +revert }
    ∀ (r : Shamir.Randomness params7) (bad2 : ZMod 7),
      Shamir.combine params7 ({0, 1} : Finset (Fin 3))
          (Function.update (fun i => Shamir.share params7 r 5 i • (3 : ZMod 7)) 2 bad2) =
        (5 : ZMod 7) • (3 : ZMod 7) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro params7 r bad2
  have hauth : Shamir.authorized params7 ({0, 1} : Finset (Fin 3)) := by
    rw [Shamir.authorized]
    decide
  refine combine_eq_eval_of_verified_forks (Equiv.refl (ZMod 7)).toEmbedding params7 r 5
    (by decide +revert : (2 : ZMod 7) ≠ 0) (3 : ZMod 7) hauth _ fun i hi => ?_
  have hne : i ≠ 2 := (by decide +revert : ∀ j ∈ ({0, 1} : Finset (Fin 3)), j ≠ 2) i hi
  refine ⟨(0, 0), 1, 2, Shamir.share params7 r 5 i, 2 * Shamir.share params7 r 5 i,
    by decide +revert, ?_, ?_⟩
  · simp only [SigmaProtocol.chaumPedersen_accepts_iff, Equiv.refl_toEmbedding,
      Function.Embedding.refl_apply, one_smul, zero_add, Function.update_of_ne hne, true_and]
  · simp only [SigmaProtocol.chaumPedersen_accepts_iff, Equiv.refl_toEmbedding,
      Function.Embedding.refl_apply, zero_add, Function.update_of_ne hne, mul_smul, true_and]

/-- Positive witness for `eval_map_thresholdView_eq_sim_of_le`: for `(3, 4)` `ZMod 7` Shamir
parameters and strict unauthorized coalition `U = {0}` (`1 < 2`), a single completing `2`-subset
`L ⊇ {0}` works simultaneously across `PMF.bind` over uniform `k : ZMod 7` and across two distinct
keys `1 ≠ 2`. -/
example :
    haveI : Fact (Nat.Prime 7) := ⟨by decide⟩
    let params : Shamir.Params (ZMod 7) (Fin 4) :=
      { threshold := 2
        threshold_lt_card := by decide
        point := fun i : Fin 4 => (i.val : ZMod 7) + 1
        point_injective := by
          intro a b hab
          have hinj : ∀ x y : Fin 4,
              ((x.val : ZMod 7) + 1) = ((y.val : ZMod 7) + 1) → x.val = y.val := by
            decide +revert
          exact Fin.ext (hinj a b hab)
        point_nonzero := by decide +revert }
    let U : Finset (Fin 4) := {0}
    let g : ZMod 7 := 1
    let hs : Fin 1 → ZMod 7 := fun _ => 3
    ∃ (L : Finset (Fin 4)) (hUL : U ⊆ L) (_ : L.card = params.threshold),
      (1 : ZMod 7) ≠ 2 ∧
      (PMF.uniformOfFintype (ZMod 7)).bind (fun k =>
          (PMF.uniformOfFintype (Shamir.Randomness params)).map
            (fun r => thresholdView params U g hs k r)) =
        (PMF.uniformOfFintype (ZMod 7)).bind (fun k =>
          (PMF.uniformOfFintype (L → ZMod 7)).map (fun σ =>
            let v := thresholdSim params L g hs σ (k • g) (fun x => k • hs x)
            ⟨fun u => v.corruptShares ⟨u.val, hUL u.property⟩, v.vk, v.partials⟩)) ∧
      (PMF.uniformOfFintype (Shamir.Randomness params)).map
          (fun r => thresholdView params U g hs 1 r) =
        (PMF.uniformOfFintype (L → ZMod 7)).map (fun σ =>
          let v := thresholdSim params L g hs σ ((1 : ZMod 7) • g) (fun x => (1 : ZMod 7) • hs x)
          ⟨fun u => v.corruptShares ⟨u.val, hUL u.property⟩, v.vk, v.partials⟩) ∧
      (PMF.uniformOfFintype (Shamir.Randomness params)).map
          (fun r => thresholdView params U g hs 2 r) =
        (PMF.uniformOfFintype (L → ZMod 7)).map (fun σ =>
          let v := thresholdSim params L g hs σ ((2 : ZMod 7) • g) (fun x => (2 : ZMod 7) • hs x)
          ⟨fun u => v.corruptShares ⟨u.val, hUL u.property⟩, v.vk, v.partials⟩) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro params U g hs
  obtain ⟨L, hUL, hL, hsim⟩ :=
    eval_map_thresholdView_eq_sim_of_le (M := ZMod 7) (Q := Fin 1) params U (by decide)
  exact ⟨L, hUL, hL, by decide,
    congrArg (PMF.bind (PMF.uniformOfFintype (ZMod 7))) (funext fun k => hsim g hs k),
    hsim g hs 1, hsim g hs 2⟩

/-- Module-client usability and non-vacuity check for `DDH.indistinguishable_thresholdPRFWord`
with a `(2, 3)` static-corruption schedule (`parties = [1, 2, 3]`, `threshold = 1`,
`corrupt = [1]`). -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc) (hDDH : F.DDH setup) :
    Game.Indistinguishable
      (thresholdPRFWordRealGame F setup (fun _ => [1, 2, 3]) (fun _ => 1) (fun _ => [1]))
      (thresholdPRFWordIdealGame F setup (fun _ => [1, 2, 3]) (fun _ => 1) (fun _ => [1]))
      ThresholdPRFWordAdversary.IsOraclePPT := by
  refine DDH.indistinguishable_thresholdPRFWord F hDDH
    (Turing.MultiTapeTM.ComputableInPolyTime.const [1, 2, 3])
    (Turing.MultiTapeTM.ComputableInPolyTime.const [1]) fun _ d _ => ?_
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  refine ⟨rfl, fun x hx => ?_, by simp⟩
  rcases List.mem_singleton.mp hx with rfl
  simp

/-- Concrete Schnorr-group `(23, 11, 2)` witness for `thresholdPRF_combine_honest` on `(2, 3)`
coalition `[1, 2]`. -/
example :
    let d : schnorrGroups.Desc :=
      ⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩
    let k : ZMod (schnorrGroups.order d) := (5 : ZMod (schnorrGroups.order d))
    let r : Fin 1 → ZMod (schnorrGroups.order d) := ![(3 : ZMod (schnorrGroups.order d))]
    let h : schnorrGroups.Carrier d :=
      (4 : ZMod (schnorrGroups.order d)) • schnorrGroups.generator d
    schnorrGroups.lagrangeCombine d 0 ([1, 2].map fun i => (i, shareAt schnorrGroups d k r i • h)) =
      k • h := by
  intro d k r h
  exact thresholdPRF_combine_honest schnorrGroups d k r h (by decide) (by decide)

/-- External `module` boundary check on `decodePartialQuery` and `decodePartialQuery_eq_some_iff`:
accepts canonical `encProd encNat encBits (i, x)` for `i ∈ parties`, rejects `i ∉ parties`, and
rejects malformed payloads (`[]` and non-canonical trailing-zero encodings). -/
example :
    decodePartialQuery [1, 2, 3]
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits
          (2, [true, false])) = some (2, [true, false]) ∧
    decodePartialQuery [1, 2, 3]
        (Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits
          (4, [true, false])) = none ∧
    decodePartialQuery [1, 2, 3] [] = none ∧
    decodePartialQuery [1, 2, 3] (Turing.MultiTapeTM.delimit [false, false] ++ [true]) = none := by
  decide

/-- External `module` usability witness for `ThresholdPRFWordAdversary.IsOraclePPT`: a concrete
input-reading adversary that queries `.hash` and `.partialEval` (truncating replies to
`F.elemLenBound inp.groupParameters`) and compares the two replies. -/
example (F : PrimeOrderGroupFamily) :
    let A : ThresholdPRFWordAdversary F := fun inp => do
      let cap := F.elemLenBound inp.groupParameters
      let tag := Turing.MultiTapeTM.encNat (inp.corruptShares.headD 0)
      let h ← List.take cap <$> Cslib.ProbOracleComp.query (.hash, tag)
      let p ← List.take cap <$> Cslib.ProbOracleComp.query (.partialEval,
        Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits (1, tag))
      return decide (h == p && !inp.verificationKeys.isEmpty)
    A.IsOraclePPT := by
  intro A
  unfold ThresholdPRFWordAdversary.IsOraclePPT A
  have htag : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ThresholdPRFWordInput F => Turing.MultiTapeTM.encNat (inp.corruptShares.headD 0))
      (encThresholdPRFWordInput F) Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.encoding_comp (by realize_ppt)
  have hcap : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ThresholdPRFWordInput F => F.elemLenBound inp.groupParameters)
      (encThresholdPRFWordInput F) Turing.MultiTapeTM.encUnary :=
    PrimeOrderGroupFamily.computableInPolyTime_elemLenBound (F := F) (by fun_prop)
  have hreq2 : Turing.MultiTapeTM.ComputableInPolyTime
      (fun inp : ThresholdPRFWordInput F =>
        Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits
          (1, Turing.MultiTapeTM.encNat (inp.corruptShares.headD 0)))
      (encThresholdPRFWordInput F) Turing.MultiTapeTM.encBits :=
    Turing.MultiTapeTM.ComputableInPolyTime.encoding_comp
      ((Turing.MultiTapeTM.ComputableInPolyTime.const 1).prod htag)
  have hq1 := IsOraclePPTOn.query_take ThresholdPRFOp.hash htag hcap
  have hq2 := IsOraclePPTOn.query_take ThresholdPRFOp.partialEval
    (hreq2.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst
      (encThresholdPRFWordInput F) Turing.MultiTapeTM.encBits))
    (hcap.comp (Turing.MultiTapeTM.ComputableInPolyTime.fst
      (encThresholdPRFWordInput F) Turing.MultiTapeTM.encBits))
  let second (inp : ThresholdPRFWordInput F) (h : List Bool) :
      FunctionOracleComp ThresholdPRFOp Bool :=
    (fun r => decide (h == r && !inp.verificationKeys.isEmpty)) <$>
      (List.take (F.elemLenBound inp.groupParameters) <$>
        Cslib.ProbOracleComp.query (ThresholdPRFOp.partialEval,
          Turing.MultiTapeTM.encProd Turing.MultiTapeTM.encNat Turing.MultiTapeTM.encBits
            (1, Turing.MultiTapeTM.encNat (inp.corruptShares.headD 0))))
  have hstep2 : IsOraclePPTOn
      (Turing.MultiTapeTM.encProd (encThresholdPRFWordInput F) Turing.MultiTapeTM.encBits)
      Turing.MultiTapeTM.encBool (fun pair => second pair.1 pair.2) :=
    (hq2.map_with (f := fun p r => decide (p.2 == r && !p.1.verificationKeys.isEmpty))
      (by realize_ppt)).congr fun ⟨_, _⟩ _ _ _ => rfl
  exact (hq1.bind_with (second := second) hstep2).congr fun inp _ _ _ => by
    simp [second, Cslib.ProbOracleComp.runWith_bind, Cslib.ProbOracleComp.runWith_map]

/-- External `module` unfolding check on `thresholdPRFWordRealGame` and
`thresholdPRFWordIdealGame`: both games evaluate to `PMF.pure true` on the constant-`true`
adversary. -/
example (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (parties corrupt : F.Desc → List ℕ) (threshold : F.Desc → ℕ) (n : ℕ) :
    thresholdPRFWordRealGame F setup parties threshold corrupt (fun _ => pure true) n =
        PMF.pure true ∧
      thresholdPRFWordIdealGame F setup parties threshold corrupt (fun _ => pure true) n =
        PMF.pure true := by
  simp [thresholdPRFWordRealGame, thresholdPRFWordIdealGame, Cslib.ProbOracleComp.runWith_pure]

/-- Concrete `< 1` parameter regime and monotonicity check for `thresholdPRFWordError`:
at `q = 2, mLen = 4, n = 8, invOrder = 1 / 4, εDDH = 1 / 4`, the statistical condition
`4 * 2 ^ 4 + 8 * 2 = 80 < 4096 = 2 ^ 12` keeps `thresholdPRFWordError < 1`, and tightening to
`(q = 1, mLen = 5, n = 9, invOrder = 1 / 8, εDDH = 1 / 8)` respects monotonicity. -/
example :
    thresholdPRFWordError 2 4 8 (1 / 4) (1 / 4) < 1 ∧
      thresholdPRFWordError 1 5 9 (1 / 8) (1 / 8) ≤
        thresholdPRFWordError 2 4 8 (1 / 4) (1 / 4) :=
  ⟨thresholdPRFWordError_lt_one (by norm_num) (by norm_num),
    thresholdPRFWordError_mono (by norm_num) (by norm_num) (by norm_num)
      (by
        rw [← NNReal.coe_le_coe]
        push_cast
        norm_num)
      (by
        rw [← NNReal.coe_le_coe]
        push_cast
        norm_num)⟩

/-- External `module` check on `advantage_thresholdPRFWord_le_of_queryBounded_ddhControlWithin`
and `advantage_thresholdPRFWord_le_of_ddhControlWithin` for a `(2, 3)` static-corruption schedule
under finite-control `WithinDDHControl` (with hoisted `B₀` and `B`). -/
example (F : PrimeOrderGroupFamily) :
    (∃ B₀ : ControlTime.ControlProfile,
      Cslib.PolynomiallyBounded B₀.profile ∧
      (∀ n, F.WithinDDHControl n B₀ (PrimeOrderGroupFamily.ddhZeroDistinguisher F)) ∧
      ∀ (A : ThresholdPRFWordAdversary F), A.IsOraclePPT →
        ∃ B : ControlTime.ControlProfile,
          Cslib.PolynomiallyBounded B.profile ∧
          (∀ n, F.WithinDDHControl n B
            (thresholdPRFToDDHWord F (fun _ => [1, 2, 3]) (fun _ => [1]) A)) ∧
          ∀ (setup : ℕ → PMF F.Desc) (εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0),
            Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
              F.WithinDDHControl εDDH →
            (∀ inp, Cslib.ProbOracleComp.IsQueryBounded (A inp) 2) →
            ∀ n, Game.advantage
              (thresholdPRFWordRealGame F setup
                (fun _ => [1, 2, 3]) (fun _ => 1) (fun _ => [1]) A n)
              (thresholdPRFWordIdealGame F setup
                (fun _ => [1, 2, 3]) (fun _ => 1) (fun _ => [1]) A n) ≤
              thresholdPRFWordError 2 0 n (2 * εDDH n B₀) (εDDH n B)) ∧
    (∃ B₀ : ControlTime.ControlProfile,
      Cslib.PolynomiallyBounded B₀.profile ∧
      (∀ n, F.WithinDDHControl n B₀ (PrimeOrderGroupFamily.ddhZeroDistinguisher F)) ∧
      ∀ (A : ThresholdPRFWordAdversary F), A.IsOraclePPT →
        ∃ C deg : ℕ, ∃ B : ControlTime.ControlProfile,
          Cslib.PolynomiallyBounded B.profile ∧
          (∀ n, F.WithinDDHControl n B
            (thresholdPRFToDDHWord F (fun _ => [1, 2, 3]) (fun _ => [1]) A)) ∧
          ∀ (setup : ℕ → PMF F.Desc) (εDDH : ℕ → ControlTime.ControlProfile → ℝ≥0),
            Game.IndistinguishableWithin (F.ddhRealGame setup) (F.ddhRandomGame setup)
              F.WithinDDHControl εDDH →
            ∀ n, Game.advantage
              (thresholdPRFWordRealGame F setup
                (fun _ => [1, 2, 3]) (fun _ => 1) (fun _ => [1]) A n)
              (thresholdPRFWordIdealGame F setup
                (fun _ => [1, 2, 3]) (fun _ => 1) (fun _ => [1]) A n) ≤
              thresholdPRFWordError (C * (n + 1) ^ deg) 0 n (2 * εDDH n B₀) (εDDH n B)) := by
  have hc1 : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : F.Desc => ([1, 2, 3] : List ℕ))
      F.encDesc (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) :=
    Turing.MultiTapeTM.ComputableInPolyTime.const [1, 2, 3]
  have hc2 : Turing.MultiTapeTM.ComputableInPolyTime (fun _ : F.Desc => ([1] : List ℕ))
      F.encDesc (Turing.MultiTapeTM.encList Turing.MultiTapeTM.encNat) :=
    Turing.MultiTapeTM.ComputableInPolyTime.const [1]
  have hvalid : ∀ (setup : ℕ → PMF F.Desc) n, ∀ d ∈ (setup n).support,
      ([1] : List ℕ).length = 1 ∧
      (∀ x ∈ ([1] : List ℕ), (x : ZMod (F.order d)) ≠ 0) ∧
      (([1] : List ℕ).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup := by
    intro _ _ d _
    have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
    refine ⟨rfl, fun x hx => ?_, by simp⟩
    rcases List.mem_singleton.mp hx with rfl
    simp
  constructor
  · obtain ⟨B₀, hB₀, hwB₀, hmain⟩ :=
      advantage_thresholdPRFWord_le_of_queryBounded_ddhControlWithin (F := F)
    refine ⟨B₀, hB₀, hwB₀, fun A hA => ?_⟩
    obtain ⟨B, hB, hwB, hbound⟩ := hmain hc1 hc2 hA
    exact ⟨B, hB, hwB, fun setup εDDH hDDH hq n =>
      hbound hDDH (hvalid setup) (fun _ _ _ inp _ _ _ _ _ _ => hq inp)
        (fun _ _ _ => Nat.zero_le _) n⟩
  · obtain ⟨B₀, hB₀, hwB₀, hmain⟩ :=
      advantage_thresholdPRFWord_le_of_ddhControlWithin (F := F)
    refine ⟨B₀, hB₀, hwB₀, fun A hA => ?_⟩
    obtain ⟨C, deg, B, hB, hwB, hbound⟩ := hmain hc1 hc2 hA
    exact ⟨C, deg, B, hB, hwB, fun setup εDDH hDDH n => hbound hDDH (hvalid setup) n⟩

/-- Concrete Schnorr-group `(23, 11, 2)` over-threshold coalition break (`threshold = 1`,
`corrupt = [1, 2]`, `iStar = 3`): `thresholdPRFOverThresholdDistinguisher` uses at most `2`
queries, is uniform strict oracle-PPT, attains advantage `≥ 10 / 11`, and refutes asymptotic
indistinguishability. -/
example :
    let d : schnorrGroups.Desc :=
      ⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩
    let setup : ℕ → PMF schnorrGroups.Desc := fun _ => PMF.pure d
    let parties : schnorrGroups.Desc → List ℕ := fun _ => [1, 2, 3]
    let corrupt : schnorrGroups.Desc → List ℕ := fun _ => [1, 2]
    let threshold : schnorrGroups.Desc → ℕ := fun _ => 1
    let iStar : schnorrGroups.Desc → ℕ := fun _ => 3
    (∀ inp : ThresholdPRFWordInput schnorrGroups,
      Cslib.ProbOracleComp.IsQueryBounded
        (thresholdPRFOverThresholdDistinguisher schnorrGroups iStar corrupt inp) 2) ∧
    (thresholdPRFOverThresholdDistinguisher schnorrGroups iStar corrupt).IsOraclePPT ∧
    (∀ n, (10 / 11 : ℝ≥0) ≤ Game.advantage
      (thresholdPRFWordRealGame schnorrGroups setup parties threshold corrupt
        (thresholdPRFOverThresholdDistinguisher schnorrGroups iStar corrupt) n)
      (thresholdPRFWordIdealGame schnorrGroups setup parties threshold corrupt
        (thresholdPRFOverThresholdDistinguisher schnorrGroups iStar corrupt) n)) ∧
    ¬ Game.Indistinguishable
      (thresholdPRFWordRealGame schnorrGroups setup parties threshold corrupt)
      (thresholdPRFWordIdealGame schnorrGroups setup parties threshold corrupt)
      ThresholdPRFWordAdversary.IsOraclePPT := by
  intro d setup parties corrupt threshold iStar
  have hord : schnorrGroups.order d = 11 := by decide
  have hover : ∀ n, ∀ d' ∈ (setup n).support,
      threshold d' < (corrupt d').length ∧ iStar d' ∈ parties d' ∧
      ((corrupt d').map (Nat.cast : ℕ → ZMod (schnorrGroups.order d'))).Nodup ∧
      (iStar d' : ZMod (schnorrGroups.order d')) ∉
        (corrupt d').map (Nat.cast : ℕ → ZMod (schnorrGroups.order d')) := by
    intro n d' hd'
    simp only [setup, PMF.mem_support_iff, PMF.pure_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at hd'
    subst hd'
    refine ⟨by decide, by decide, ?_, ?_⟩
    · simp only [corrupt, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, and_true, ZMod.natCast_eq_natCast_iff, hord]
      decide
    · simp only [corrupt, iStar, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, ZMod.natCast_eq_natCast_iff, hord]
      decide
  refine ⟨isQueryBounded_thresholdPRFOverThresholdDistinguisher schnorrGroups iStar corrupt,
    isOraclePPT_thresholdPRFOverThresholdDistinguisher schnorrGroups
      (Turing.MultiTapeTM.ComputableInPolyTime.const 3)
      (Turing.MultiTapeTM.ComputableInPolyTime.const [1, 2]),
    fun n => ?_,
    not_indistinguishable_thresholdPRFWord_of_overThreshold schnorrGroups setup parties corrupt
      threshold iStar (Turing.MultiTapeTM.ComputableInPolyTime.const 3)
      (Turing.MultiTapeTM.ComputableInPolyTime.const [1, 2]) hover⟩
  have hsub := one_sub_expected_inv_order_le_advantage_thresholdPRFWord_overThreshold
    schnorrGroups setup parties corrupt threshold iStar n (hover n)
  have htsum : (∑' d', setup n d' * (schnorrGroups.order d' : ENNReal)⁻¹).toNNReal =
      (1 / 11 : ℝ≥0) := by
    have hsingle : ∑' d', setup n d' * (schnorrGroups.order d' : ENNReal)⁻¹ =
        ((11 : ℕ) : ENNReal)⁻¹ := by
      rw [tsum_eq_single d]
      · simp [setup, hord]
      · intro d' hd'
        simp [setup, PMF.pure_apply, hd']
    rw [hsingle, ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, one_div]
    norm_num
  have hval : (10 / 11 : ℝ≥0) = 1 - (1 / 11 : ℝ≥0) := by
    rw [← NNReal.coe_inj, NNReal.coe_sub (div_le_one_of_le₀ (by norm_num) (by norm_num))]
    push_cast
    norm_num
  rw [htsum, ← hval] at hsub
  exact hsub

/-- Concrete Schnorr-group `(23, 11, 2)` zero-hash lower-bound and refutation witness under a
valid `(2, 3)` corruption (`threshold = 1`, `corrupt = [1]`, `iStar = 3`):
`thresholdPRFZeroHashDistinguisher` makes at most `2` queries, is uniform strict oracle-PPT,
achieves exact advantage `10 / 121`, and refutes fixed-group asymptotic security. -/
example :
    let d : schnorrGroups.Desc :=
      ⟨23, 11, 2, by decide, by decide, by decide, by decide, by decide⟩
    let setup : ℕ → PMF schnorrGroups.Desc := fun _ => PMF.pure d
    let parties : schnorrGroups.Desc → List ℕ := fun _ => [1, 2, 3]
    let corrupt : schnorrGroups.Desc → List ℕ := fun _ => [1]
    let threshold : schnorrGroups.Desc → ℕ := fun _ => 1
    let iStar : schnorrGroups.Desc → ℕ := fun _ => 3
    (∀ inp : ThresholdPRFWordInput schnorrGroups,
      Cslib.ProbOracleComp.IsQueryBounded
        (thresholdPRFZeroHashDistinguisher schnorrGroups iStar inp) 2) ∧
    (thresholdPRFZeroHashDistinguisher schnorrGroups iStar).IsOraclePPT ∧
    (∀ n, Game.advantage
      (thresholdPRFWordRealGame schnorrGroups setup parties threshold corrupt
        (thresholdPRFZeroHashDistinguisher schnorrGroups iStar) n)
      (thresholdPRFWordIdealGame schnorrGroups setup parties threshold corrupt
        (thresholdPRFZeroHashDistinguisher schnorrGroups iStar) n) = (10 / 121 : ℝ≥0)) ∧
    ¬ Game.Indistinguishable
      (thresholdPRFWordRealGame schnorrGroups setup parties threshold corrupt)
      (thresholdPRFWordIdealGame schnorrGroups setup parties threshold corrupt)
      ThresholdPRFWordAdversary.IsOraclePPT := by
  intro d setup parties corrupt threshold iStar
  have hord : schnorrGroups.order d = 11 := by decide
  have hinot : (iStar d : ZMod (schnorrGroups.order d)) ∉
      (corrupt d).map (Nat.cast : ℕ → ZMod (schnorrGroups.order d)) := by
    simp only [corrupt, iStar, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, ZMod.natCast_eq_natCast_iff, hord]
    decide
  refine ⟨isQueryBounded_thresholdPRFZeroHashDistinguisher schnorrGroups iStar,
    isOraclePPT_thresholdPRFZeroHashDistinguisher schnorrGroups
      (Turing.MultiTapeTM.ComputableInPolyTime.const 3),
    fun n => ?_,
    not_indistinguishable_thresholdPRFWord_of_fixedGroup schnorrGroups d parties corrupt threshold
      3 (by decide) hinot⟩
  rw [advantage_thresholdPRFWord_zeroHash_pure schnorrGroups d parties corrupt threshold iStar n
    (by decide) hinot, hord]
  rw [← NNReal.coe_inj]
  push_cast
  norm_num

end CslibFrontierTests.Crypto.Protocols.ThresholdPRF

end

/-!
## Tests for practical threshold RSA signatures

Executable `decide` and `decide +kernel` tests and boundary/negative witnesses for
`Cslib.Crypto.Protocols.ThresholdRSA` (`k = 2, n = 3, Δ = 6, 4 * Δ² = 144`):

1. Exact integer Lagrange weights `lagrangeInt 3 S i` and integer polynomial interpolation at `0`
   across all three `2`-subsets `{0, 1}`, `{0, 2}`, `{1, 2}`.
2. `(ZMod 77)ˣ` (`φ(77) = 60`, `e = 7`, `d = 43`, `gcd(7, 144) = 1`) end-to-end test showing all
   three `2`-subsets recover `x ^ 43` passing `y ^ 7 = x` for both Shoup `2Δ`-scaled combination and
   single-`Δ` denominator-cleared combination, plus the Shoup safe-prime setting (`m = 15`,
   `φ(77) = 4 * m`, `e = 17`, even `d = 8`, `x = 3 ∉ Q_77`) where `y = 5` satisfies `y ^ 17 = x`
   even though `x ^ (17 * 8) ≠ x` and `y ≠ x ^ 8`.
3. Negative boundaries on `(ZMod 35)ˣ`: `e = 3` sharing factor `3` with `Δ = 6` breaks Bézout root
   extraction, a corrupted partial signature on `{0, 2}` breaks `w ^ 5 = x ^ 144` and extraction,
   and an under-threshold coalition `{0}` (`|S| = 1 < 2`) fails linear polynomial interpolation and
   single-`Δ` signature extraction.
-/

section

namespace CslibFrontierTests.Crypto.ThresholdRSA

open Cslib.Crypto.Protocols.ThresholdRSA

/-- Exact `lagrangeInt 3 S i` values and integer interpolation at `0` for `f(X) = 5 + 7X` across
all three `2`-subsets of `Fin 3` (`3! = 6`). -/
theorem lagrangeInt_and_interp_decide :
    let S01 : Finset (Fin 3) := {0, 1}
    let S02 : Finset (Fin 3) := {0, 2}
    let S12 : Finset (Fin 3) := {1, 2}
    let share : Fin 3 → ℤ := fun i => 5 + 7 * ((i.val : ℤ) + 1)
    lagrangeInt 3 S01 0 = 12 ∧ lagrangeInt 3 S01 1 = -6 ∧
      lagrangeInt 3 S02 0 = 9 ∧ lagrangeInt 3 S02 2 = -3 ∧
      lagrangeInt 3 S12 1 = 18 ∧ lagrangeInt 3 S12 2 = -12 ∧
      ∑ i ∈ S01, lagrangeInt 3 S01 i * share i = 6 * 5 ∧
      ∑ i ∈ S02, lagrangeInt 3 S02 i * share i = 6 * 5 ∧
      ∑ i ∈ S12, lagrangeInt 3 S12 i * share i = 6 * 5 := by
  decide

/-- Concrete `(ZMod 77)ˣ` (`φ = 60, e = 7, d = 43`) Shoup and single-`Δ` threshold signing via
`decide +kernel`: all three `2`-subsets `{0, 1}`, `{0, 2}`, `{1, 2}` recover the exact same valid
RSA signature `x ^ 43` under `f(X) = 43 + 11X`. -/
theorem zmod77_all_subsets_decide :
    let x : (ZMod 77)ˣ := ⟨2, 39, by decide, by decide⟩
    let share : Fin 3 → ℤ := fun i => 43 + 11 * ((i.val : ℤ) + 1)
    let S01 : Finset (Fin 3) := {0, 1}
    let S02 : Finset (Fin 3) := {0, 2}
    let S12 : Finset (Fin 3) := {1, 2}
    let y01 := extractSig 7 144 (combineShoup 3 S01 (fun i => partialSigShoup 3 x (share i))) x
    let y02 := extractSig 7 144 (combineShoup 3 S02 (fun i => partialSigShoup 3 x (share i))) x
    let y12 := extractSig 7 144 (combineShoup 3 S12 (fun i => partialSigShoup 3 x (share i))) x
    let z01 := extractSig 7 6 (combineSingleDelta 3 S01 (fun i => x ^ share i)) x
    let z02 := extractSig 7 6 (combineSingleDelta 3 S02 (fun i => x ^ share i)) x
    let z12 := extractSig 7 6 (combineSingleDelta 3 S12 (fun i => x ^ share i)) x
    y01 ^ 7 = x ∧ y01 = x ^ 43 ∧
      y02 = y01 ∧ y12 = y01 ∧
      z01 ^ 7 = x ∧ z01 = x ^ 43 ∧
      z02 = z01 ∧ z12 = z01 := by
  decide +kernel

/-- Concrete safe-prime RSA `(ZMod 77)ˣ` witness (`N = 7 * 11`, `m = 3 * 5 = 15`, `φ(77) = 4 * 15`,
`e = 17`, even `d = 8`, `17 * 8 ≡ 1 [MOD 15]`, `x = 3 ∉ Q_77`): Shoup combination and extraction
across all three `2`-subsets produce `y = 5` with `y ^ 17 = 3`, even though `x ^ (17 * 8) ≠ x` and
`y ≠ x ^ 8`. -/
theorem zmod77_safe_prime_even_d_decide :
    let x : (ZMod 77)ˣ := ⟨3, 26, by decide, by decide⟩
    let share : Fin 3 → ℤ := fun i => 8 + 7 * ((i.val : ℤ) + 1)
    let S01 : Finset (Fin 3) := {0, 1}
    let S02 : Finset (Fin 3) := {0, 2}
    let S12 : Finset (Fin 3) := {1, 2}
    let y01 := extractSig 17 144 (combineShoup 3 S01 (fun i => partialSigShoup 3 x (share i))) x
    let y02 := extractSig 17 144 (combineShoup 3 S02 (fun i => partialSigShoup 3 x (share i))) x
    let y12 := extractSig 17 144 (combineShoup 3 S12 (fun i => partialSigShoup 3 x (share i))) x
    y01.val = 5 ∧ y01 ^ 17 = x ∧
      y02 = y01 ∧ y12 = y01 ∧
      x ^ (17 * 8) ≠ x ∧ y01 ≠ x ^ 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Negative boundaries: (1) `e = 3` shares factor `3` with `Δ = 6` and breaks `extractSig`;
(2) a corrupted partial signature on `{0, 2}` breaks `w ^ 5 = x ^ 144` and root extraction; and
(3) an under-threshold coalition `{0}` fails `6 * 5` interpolation and `x ^ 5` recovery. -/
theorem negative_boundary_witnesses :
    let x : (ZMod 35)ˣ := ⟨2, 18, by decide, by decide⟩
    let share : Fin 3 → ℤ := fun i => 5 + 7 * ((i.val : ℤ) + 1)
    let S02 : Finset (Fin 3) := {0, 2}
    let S0 : Finset (Fin 3) := {0}
    let sigsBad : Fin 3 → (ZMod 35)ˣ := fun i =>
      if i = 2 then partialSigShoup 3 x (share i) * x else partialSigShoup 3 x (share i)
    let wBad := combineShoup 3 S02 sigsBad
    let wSmall := combineSingleDelta 3 S0 (fun i => x ^ share i)
    (extractSig 3 144 (x ^ (144 : ℕ)) x) ^ 3 ≠ x ∧
      wBad ^ 5 ≠ x ^ 144 ∧
      (extractSig 5 144 wBad x) ^ 5 ≠ x ∧
      ∑ i ∈ S0, lagrangeInt 3 S0 i * share i ≠ 6 * 5 ∧
      extractSig 5 6 wSmall x ≠ x ^ 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

section ComputationalConcrete

open Cslib Cslib.Crypto Cslib.Crypto.ThresholdRSA Cslib.Probability
open scoped NNReal

private def compDesc253 : RSADesc where
  p := 11
  q := 23
  e := 7
  d := 63
  hp := by decide
  hq := by decide
  hpq := by decide
  he := by decide
  hed := by decide

-- Non-vacuous `< 1` regime for `threshConcreteError`: at `parties = 3, threshold = 2,
-- keyBound = 512, qC = 1, qD = 1, n = 32`, `threshQueryMax = 4207` and `εRSA = 1 / 32768` give
-- `< 1` (exercising both `qD = 1` and `keyBound ≥ 100` for safe-prime `encRSAPublicKey` lengths).
example : threshConcreteError 3 2 512 1 1 32 (1 / 32768) < 1 := by
  refine threshConcreteError_lt_one 3 2 512 1 1 32 (1 / 32768) ?_ ?_
  · rw [← NNReal.coe_le_coe]
    push_cast [threshQueryMax, threshForgeInputBound]
    norm_num
  · decide

-- Concrete `1 / φ(N)` guessing break and `WithinRSAInversionControl` refutation on `compDesc253`.
example :
    Game.succProbability (rsaUnitInversionGame (fun _ => PMF.pure compDesc253)
      rsaUnitTrivialOneInverter 0) = (220 : ℝ≥0)⁻¹ ∧
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ¬ Game.SuccWithin (rsaUnitInversionGame (fun _ => PMF.pure compDesc253))
        WithinRSAInversionControl (fun _ _ => (221 : ℝ≥0)⁻¹) := by
  refine ⟨?_, ?_⟩
  · simp only [succProbability_rsaUnitInversionGame_trivialOne, PMF.pure_apply, eq_comm,
      RSADesc.totient, compDesc253]
    rw [← NNReal.coe_inj]
    push_cast
    norm_num
  · obtain ⟨B, hB, _, hnot⟩ := not_rsaUnitControlWithin_of_totient_le
    exact ⟨B, hB, hnot (fun _ => PMF.pure compDesc253) (ε := fun _ _ => (221 : ℝ≥0)⁻¹) 0 220
      (fun d hd => by
        simp only [PMF.support_pure, Set.mem_singleton_iff] at hd
        subst hd
        decide)
      (by
        rw [← NNReal.coe_lt_coe]
        push_cast
        norm_num)⟩

-- Concrete `1`-query trapdoor break on `compDesc253`: exact `succProbability = 1` and
-- `Game.SuccWithin` refutation against `IsPPT ∧ 1`-query-bounded forgers below `1 / 2`.
example :
    Game.succProbability (staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure compDesc253) 3 2
      (rsaTrapdoorForger 253 63 8) 0) = 1 ∧
    ¬ Game.SuccWithin (staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure compDesc253) 3 2)
      (fun n q (A : ThresholdForger) => A.IsPPT ∧ ∀ input, (A.forge n input).IsQueryBounded q)
      (fun _ _ => (1 / 2 : ℝ≥0)) := by
  have hm0 : safePrimeM compDesc253 ≠ 0 := by decide
  refine ⟨succProbability_rsaTrapdoorForger_pure_eq_one 3 2 8 0 compDesc253 (by decide) hm0
    (by decide), ?_⟩
  exact not_threshRSASuccWithin_of_key_mass (fun _ => PMF.pure compDesc253) 3 2 compDesc253
    0 1 (by decide) hm0
    ⟨isPPT_rsaTrapdoorForger _ _ _, fun input => isQueryBounded_rsaTrapdoorForger _ _ _ _ input⟩
    (by simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]; norm_num)

private def compDesc94417 : RSADesc where
  p := 263
  q := 359
  e := 5
  d := 75037
  hp := by decide +kernel
  hq := by decide +kernel
  hpq := by decide
  he := by decide
  hed := by decide +kernel

private def compWitness94417 : SafePrimeRSAWitness 3 2 compDesc94417 where
  p' := 131
  q' := 179
  hp' := by decide +kernel
  hq' := by decide +kernel
  hp_eq := rfl
  hq_eq := rfl
  hparties_lt_p' := by decide
  hparties_lt_q' := by decide
  hthreshold_pos := by decide
  hthreshold_le := by decide

private noncomputable def probeOneQueryForger : ThresholdForger where
  corrupt _ _ := pure ⟨[0]⟩
  forge _ input := do
    let bits ← List.take 1 <$> ProbOracleComp.query (true, input)
    return (bits, (⟨0⟩ : ThresholdRSASig))

-- Positive witness on safe-prime `compDesc94417` (`p' = 131 ≥ 2 ^ 7`, `q' = 179 ≥ 2 ^ 7`,
-- `keyBound = 64`) at `n = 7, qC = 1, qD = 0`: instantiates the explicit pointwise query-indexed
-- bound `succProbability_staticUnverifiedThreshRSAEufCmaGame_le` on the `1`-query input-reading PPT
-- forger `probeOneQueryForger`, certifies `WithinRSAInversionControl` via
-- `exists_withinRSAInversionControl_staticUnverifiedThreshRSA_le`, and verifies the `< 1` regime
-- `threshConcreteError 3 2 64 1 0 7 (1 / 16) < 1`.
example :
    Game.succProbability (staticUnverifiedThreshRSAEufCmaGame (fun _ => PMF.pure compDesc94417) 3 2
      probeOneQueryForger 7) ≤
      threshConcreteError 3 2 64 1 0 7
        (Game.succProbability (rsaUnitInversionGame (fun _ => PMF.pure compDesc94417)
          (staticUnverifiedThreshRSAToUnitRSA 3 2 1 0 probeOneQueryForger) 7)) ∧
    threshConcreteError 3 2 64 1 0 7 (1 / 16) < 1 ∧
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ n, WithinRSAInversionControl n B
        (staticUnverifiedThreshRSAToUnitRSA 3 2 1 0 probeOneQueryForger) := by
  have hq : ∀ n input, (probeOneQueryForger.forge n input).IsQueryBounded
      (1 * (n + input.length + 2) ^ 0) := fun _ input => by
    have hq1 : (List.take 1 <$>
        ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
          (true, input)).IsQueryBounded 1 :=
      (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
    exact (hq1.bind fun _ => OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  have hPPT : probeOneQueryForger.IsPPT :=
    ⟨by realize_ppt [probeOneQueryForger], by realize_ppt [probeOneQueryForger]⟩
  refine ⟨succProbability_staticUnverifiedThreshRSAEufCmaGame_le
      (fun _ => PMF.pure compDesc94417) 3 2 1 0 probeOneQueryForger 7 64
      (fun d hd => by
        rw [PMF.mem_support_pure_iff] at hd; subst hd
        exact ⟨compWitness94417, by decide, by decide⟩)
      (fun d hd => by rw [PMF.mem_support_pure_iff] at hd; subst hd; decide)
      (hq 7),
    threshConcreteError_lt_one 3 2 64 1 0 7 (1 / 16)
      (by rw [← NNReal.coe_le_coe]; push_cast [threshQueryMax]; norm_num) (by decide), ?_⟩
  obtain ⟨B, hB, hwB, _⟩ :=
    exists_withinRSAInversionControl_staticUnverifiedThreshRSA_le 3 2 1 0 hPPT
  exact ⟨B, hB, hwB⟩

-- Negative / boundary witness on `compDesc94417` at `n = 7, qC = 1, qD = 0`: pairing
-- `exists_withinRSAInversionControl_staticUnverifiedThreshRSA_le` (with `∃ B` hoisted ahead of
-- `εRSA` and caller-supplied `(qC, qD) = (1, 0)`) against
-- `succProbability_rsaTrapdoorForger_pure_eq_one` and `threshConcreteError_lt_one` refutes
-- `WithinRSAInversionControl` below `1 / 16` and forces `staticUnverifiedThreshRSAToUnitRSA` to
-- invert `rsaUnitInversionGame` with probability `≥ 65 / 768` (whereas at `n = 5`, even `εRSA = 0`
-- exceeds `1`).
example :
    ¬ Game.SuccWithin (rsaUnitInversionGame (fun _ => PMF.pure compDesc94417))
      WithinRSAInversionControl (fun _ _ => (1 / 16 : ℝ≥0)) ∧
    (65 / 768 : ℝ≥0) ≤ Game.succProbability
      (rsaUnitInversionGame (fun _ => PMF.pure compDesc94417)
        (staticUnverifiedThreshRSAToUnitRSA 3 2 1 0 (rsaTrapdoorForger 94417 75037 17)) 7) ∧
    1 < threshConcreteError 3 2 64 1 0 5 0 := by
  have hw : ∀ d ∈ (PMF.pure compDesc94417).support,
      ∃ w : SafePrimeRSAWitness 3 2 d, 2 ^ 7 ≤ w.p' ∧ 2 ^ 7 ≤ w.q' := fun d hd => by
    rw [PMF.mem_support_pure_iff] at hd; subst hd; exact ⟨compWitness94417, by decide, by decide⟩
  have hkey : ∀ d ∈ (PMF.pure compDesc94417).support,
      (encRSAPublicKey d.publicKey).length ≤ 64 := fun d hd => by
    rw [PMF.mem_support_pure_iff] at hd; subst hd; decide
  have hq : ∀ input, ((rsaTrapdoorForger 94417 75037 17).forge 7 input).IsQueryBounded
      (1 * (7 + input.length + 2) ^ 0) := fun input => by
    simpa using isQueryBounded_rsaTrapdoorForger 94417 75037 17 7 input
  have hwin : Game.succProbability (staticUnverifiedThreshRSAEufCmaGame
      (fun _ => PMF.pure compDesc94417) 3 2 (rsaTrapdoorForger 94417 75037 17) 7) = 1 :=
    succProbability_rsaTrapdoorForger_pure_eq_one 3 2 17 7 compDesc94417
      (by decide) (by decide) (by decide)
  obtain ⟨B, _, _, hle⟩ := exists_withinRSAInversionControl_staticUnverifiedThreshRSA_le 3 2 1 0
    (isPPT_rsaTrapdoorForger 94417 75037 17)
  have hlt1 : threshConcreteError 3 2 64 1 0 7 (1 / 16) < 1 :=
    threshConcreteError_lt_one 3 2 64 1 0 7 (1 / 16)
      (by rw [← NNReal.coe_le_coe]; push_cast [threshQueryMax]; norm_num) (by decide)
  refine ⟨fun hRSA => not_lt_of_ge (hwin.symm.le.trans (hle _ hRSA 7 64 hw hkey hq)) hlt1, ?_, ?_⟩
  · have hred := succProbability_staticUnverifiedThreshRSAEufCmaGame_le
      (fun _ => PMF.pure compDesc94417) 3 2 1 0 (rsaTrapdoorForger 94417 75037 17) 7 64 hw hkey hq
    rw [hwin, ← NNReal.coe_le_coe] at hred
    rw [← NNReal.coe_le_coe]
    push_cast at hred ⊢
    linarith
  · rw [← NNReal.coe_lt_coe]
    push_cast [threshConcreteError, threshQueryMax]
    norm_num

end ComputationalConcrete

end CslibFrontierTests.Crypto.ThresholdRSA

end

/-!
## Tests for Monotone Threshold Formula Span Programs

Executable evaluation checks, concrete Vandermonde row witnesses, coalition null-vector
refutations, explicit share-recovery checks, and boundary counterexamples for
`CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/ThresholdFormula.lean`.
-/

namespace CslibFrontierTests.Crypto.ThresholdFormulaMSP

open scoped Matrix
open Cslib.Circuits
open Cslib.Circuits.MonotoneSpanProgram
open Cslib.Crypto.Protocols.SecretSharing

section

section NestedZMod5

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Nested threshold formula `(2-of-3 {0, 1, 2}) AND (1-of-2 {1, 3})`, with party `1`
appearing in two distinct leaves. -/
def nestedFormula : ThresholdFormula (Fin 4) :=
  .threshold 2
    [ .threshold 2 [.leaf 0, .leaf 1, .leaf 2]
    , .threshold 1 [.leaf 1, .leaf 3] ]

/-- Distinct nonzero evaluation points in `ZMod 5`. -/
def pts5 : Fin 3 → ZMod 5 := ![1, 2, 3]

/-- Compiled monotone span program for `nestedFormula` over `ZMod 5`. -/
def nestedMSP5 : MonotoneSpanProgram (ZMod 5) (Fin 4) :=
  nestedFormula.toMonotoneSpanProgram pts5 (by decide)

example : nestedFormula.IsValid := by decide
example : nestedFormula.leafCount = 5 := rfl
example : nestedFormula.leafCountOf 0 = 1 := rfl
example : nestedFormula.leafCountOf 1 = 2 := rfl
example : nestedFormula.leafCountOf 2 = 1 := rfl
example : nestedFormula.leafCountOf 3 = 1 := rfl
example : nestedFormula.maxFanin = 3 := rfl

example : nestedMSP5.tailDim = 2 := rfl
example : nestedMSP5.rowDim 1 = 2 := rfl
example : ∑ p : Fin 4, nestedMSP5.rowDim p = 5 := rfl

-- Executable matrix row verification for the compiled Vandermonde/block-diagonal MSP.
example : ∀ c, nestedMSP5.matrix 0 ⟨0, by decide⟩ c = (![1, 1, 1] : Fin 3 → ZMod 5) c := by
  intro c; fin_cases c <;> decide
example : ∀ c, nestedMSP5.matrix 1 ⟨0, by decide⟩ c = (![1, 1, 2] : Fin 3 → ZMod 5) c := by
  intro c; fin_cases c <;> decide
example : ∀ c, nestedMSP5.matrix 1 ⟨1, by decide⟩ c = (![1, 2, 0] : Fin 3 → ZMod 5) c := by
  intro c; fin_cases c <;> decide
example : ∀ c, nestedMSP5.matrix 2 ⟨0, by decide⟩ c = (![1, 1, 3] : Fin 3 → ZMod 5) c := by
  intro c; fin_cases c <;> decide
example : ∀ c, nestedMSP5.matrix 3 ⟨0, by decide⟩ c = (![1, 2, 0] : Fin 3 → ZMod 5) c := by
  intro c; fin_cases c <;> decide

-- Executable formula evaluation on minimal authorized and maximal unauthorized coalitions.
example : nestedFormula.eval {0, 1} = true := by decide
example : nestedFormula.eval {0, 2, 3} = true := by decide
example : nestedFormula.eval {0, 2} = false := by decide
example : nestedFormula.eval {1, 3} = false := by decide

/-- Minimal authorized coalition `{0, 1}` for `nestedFormula`. -/
def authSet01 : Finset (Fin 4) := {0, 1}

/-- Explicit row-weight witness combining child `0` (Lagrange `{0, 1}`) and child `1` (`{1}`). -/
def weights01 :
    (p : authSet01) → Fin (nestedMSP5.rowDim p.val) → ZMod 5 := fun p r =>
  if p.val = 0 then 4
  else if r.val = 0 then 3
  else 4

/-- Explicit `vecMul` check witnessing acceptance of `{0, 1}` by `nestedMSP5`. -/
theorem nestedMSP5_explicit_vecMul_01 :
    ∑ p : authSet01, weights01 p ᵥ* nestedMSP5.matrix p.val = nestedMSP5.target := by
  decide

/-- Concrete witness-based proof that `nestedMSP5` accepts `{0, 1}`. -/
theorem nestedMSP5_accepts_01_witness : nestedMSP5.Accepts authSet01 :=
  (nestedMSP5.accepts_iff_exists_vecMul authSet01).mpr
    ⟨weights01, nestedMSP5_explicit_vecMul_01⟩

-- Explicit LSSS share recovery on `{0, 1}` using Construction 22.2 (`linearShare`).
/-- Concrete randomness key in `LinearKey nestedMSP5`. -/
def key5 : LinearKey nestedMSP5 := ![3, 2]

example :
    ∑ p : authSet01,
        dotProduct (weights01 p) (linearShare nestedMSP5 key5 4 p.val) = 4 := by
  decide

/-- Unauthorized coalition `{1, 3}` containing repeated party `1`. -/
def unauthSet13 : Finset (Fin 4) := {1, 3}

/-- Explicit null vector separating party `1`'s two rows across blocks. -/
def nullVec13 : Fin (nestedMSP5.tailDim + 1) → ZMod 5 := ![1, 2, 1]

/-- Null-vector refutation showing `nestedMSP5` rejects `{1, 3}`. -/
theorem nestedMSP5_not_accepts_13 : ¬ nestedMSP5.Accepts unauthSet13 := by
  refine nestedMSP5.not_accepts_of_exists_nullVector nullVec13 rfl ?_
  decide

/-- Unauthorized coalition `{0, 2}` (satisfies `2-of-3` gate, fails `OR` gate). -/
def unauthSet02 : Finset (Fin 4) := {0, 2}

/-- Explicit null vector for `{0, 2}`. -/
def nullVec02 : Fin (nestedMSP5.tailDim + 1) → ZMod 5 := ![1, 4, 0]

/-- Null-vector refutation showing `nestedMSP5` rejects `{0, 2}`. -/
theorem nestedMSP5_not_accepts_02 : ¬ nestedMSP5.Accepts unauthSet02 := by
  refine nestedMSP5.not_accepts_of_exists_nullVector nullVec02 rfl ?_
  decide

end NestedZMod5

section Boundaries

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Invalid threshold-`0` formula accepting `∅`. -/
def zeroThreshold : ThresholdFormula (Fin 1) :=
  .threshold 0 [.leaf 0]

/-- Executable check that `zeroThreshold` fails `IsValid`. -/
theorem zeroThreshold_not_valid : ¬ zeroThreshold.IsValid := by
  decide

/-- Executable check that `zeroThreshold` accepts `∅`. -/
theorem zeroThreshold_eval_empty : zeroThreshold.eval ∅ = true := by
  decide

/-- Necessity of `1 ≤ k` in `IsValid`: no `MonotoneSpanProgram` can recognize `zeroThreshold`. -/
theorem no_msp_realizes_zeroThreshold (F : Type*) [Field F] (P : MonotoneSpanProgram F (Fin 1)) :
    P.accessStructure ≠ zeroThreshold.accessStructure := by
  intro h
  have hemp : zeroThreshold.accessStructure.authorized ∅ := zeroThreshold_eval_empty
  rw [← h] at hemp
  exact P.not_accepts_empty hemp

-- Boundary 2: `k > args.length` (`threshold 3` on `2` leaves) exceeds the `leafCount` column
-- bound when compiled directly (`tailDim + 1 = 3 > 2 = leafCount`).
private def overThreshold : ThresholdFormula (Fin 2) :=
  .threshold 3 [.leaf 0, .leaf 1]

example : overThreshold.IsValid = false := by decide
example : overThreshold.leafCount = 2 := rfl
example : (overThreshold.toMonotoneSpanProgram (![1, 2] : Fin 2 → ZMod 5) (by decide)).tailDim + 1 =
    3 :=
  rfl

/-- `2`-of-`2` AND formula demonstrating sharpness of `maxFanin < Fintype.card F`. -/
def andFormula : ThresholdFormula (Fin 2) :=
  .threshold 2 [.leaf 0, .leaf 1]

/-- Over `ZMod 3`, `andFormula` compiles with `![1, 2]` and accepts `{0, 1}`. -/
theorem andFormula_zmod3_accepts_full :
    (andFormula.toMonotoneSpanProgram (![1, 2] : Fin 2 → ZMod 3) (by decide)).Accepts
      {0, 1} := by
  rw [MonotoneSpanProgram.accepts_iff_exists_vecMul]
  refine ⟨fun _ _ => 2, ?_⟩
  decide

/-- Over `ZMod 3`, `andFormula` rejects `{0}` via explicit null vector `![1, 2]`. -/
theorem andFormula_zmod3_rejects_singleton :
    ¬ (andFormula.toMonotoneSpanProgram (![1, 2] : Fin 2 → ZMod 3) (by decide)).Accepts
      {0} := by
  refine MonotoneSpanProgram.not_accepts_of_exists_nullVector _ ![1, 2] rfl ?_
  decide

end Boundaries

end

end CslibFrontierTests.Crypto.ThresholdFormulaMSP
