/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.KeyRecovery
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.Decrypt
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey.EvalKeys
public import CslibFrontier.Crypto.Computational.RLWE.SlotBatching.Native
public import CslibFrontier.Init

import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Crypto.Computational.Encryption.PolyTime
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Tactic.RealizePPT

/-!
# SIMD-Packed BFV/BGV Public-Key Encryption and Key-Recovery Security

Connects the native `2 × (2 ^ m / 2)` SIMD slot encoding and decoding operations of
`CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Native.lean` to the word-level BFV/BGV
public-key encryption, evaluation-key generation, and decryption layer of
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/Decrypt.lean` and
`CslibFrontier/Crypto/Computational/RLWE/PublicKey/EvalKeys.lean` (background:
[BrakerskiGentryVaikuntanathan2014], [FanVercauteren2012], [LyubashevskyPeikertRegev2010],
[SmartVercauteren2014]):

1. **Packed plaintext encoding and slot decryption words** (`bfvSlotEncodeWord`,
   `bgvSlotEncodeWord`, `bfvSlotDecryptWord`, `bgvSlotDecryptWord`): scales encoded slot
   polynomials by `BFV.delta q t` for BFV or applies centered lifts via `valMinAbsResidue` modulo
   `q` for BGV, and decodes `bfvDecryptWord` / `bgvDecryptWord` outputs into slot rows, with exact
   algebraic bridges (`bfvSlotEncodeWord_eq`, `bgvSlotEncodeWord_eq`, `bfvSlotDecryptWord_eq`,
   `bgvSlotDecryptWord_eq`).
2. **Chosen-message security for SIMD-packed plaintexts**: derives
   `Encryption.INDCPAOf encSlotMatrixResidues` from `Encryption.INDCPAOf.preprocess_msg` for plain
   BFV/BGV (under `DecisionModuleLWEWith` only) and conditionally for BFV with a public
   relinearization key (`RLWE.BFV.CircularSecure`) and BGV with public evaluation keys
   (`RLWE.BGV.CircularSecure`), consuming `computableInPolyTime_slotEncodeResidues`.
3. **Key-recovery hardness from SIMD-packed `IND-CPA`**: instantiates
   `Encryption.INDCPAOf.keyRecovery_negligible` from
   `CslibFrontier/Crypto/Computational/Encryption/KeyRecovery.lean` for both BFV and BGV, directly
   composable with `bfvSlot_indCPAOf_of_decisionModuleLWEWith` and
   `bgvSlot_indCPAOf_of_decisionModuleLWEWith`, consuming `computableInPolyTime_slotDecodeResidues`,
   `computableInPolyTime_bfvDecryptWord`, and `computableInPolyTime_bgvDecryptWord`.

## Scope

* All local `ComputableInPolyTime` helper lemmas are kept `private`; every public theorem is a
  semantic bridge or cryptographic security guarantee.
* The `INDCPAOf` theorems hold for arbitrary `ComputableInPolyTime` parameter sequences `(t, ζ)`
  without requiring `t` to be prime or `ζ` to be a primitive root; semantic faithfulness of the
  packed encode and decode words to `batchEquiv` requires `[Fact t.Prime]`, `1 ≤ m`, and
  `IsPrimitiveRoot ζ (2 * 2 ^ m)`.
* Homomorphic ciphertext Galois rotation words and key-switching back to `s` are deferred until a
  key-switching consumer lands. No new hardness assumption is introduced.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.bfvSlotEncodeWord`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlotEncodeWord`: native packed BFV (`Δ = q / t`) and BGV
  (centered-lift) plaintext words.
* `Cslib.Crypto.RLWE.PublicKey.bfvSlotDecryptWord`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlotDecryptWord`: native word-level BFV and BGV decryption into
  `2 × (d / 2)` slot residue rows.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.bfvSlotEncodeWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlotEncodeWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.bfvSlotDecryptWord_eq`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlotDecryptWord_eq`: exact semantic bridges to `batchEquiv`,
  `BFV.decrypt`, and `BGV.decrypt`.
* `Cslib.Crypto.RLWE.PublicKey.bfvSlot_indCPAOf_of_decisionModuleLWEWith`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlot_indCPAOf_of_decisionModuleLWEWith`: chosen-message security
  for plain SIMD-packed BFV and BGV from `DecisionModuleLWEWith` only.
* `Cslib.Crypto.RLWE.PublicKey.bfvSlot_indCPAOf_withRelin_of_circularSecure`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlot_indCPAOf_withEvalKeys_of_circularSecure`: conditional steps
  deriving chosen-message security for SIMD-packed BFV with a public relinearization key and BGV
  with public evaluation keys from `RLWE.BFV.CircularSecure` / `RLWE.BGV.CircularSecure` and
  `DecisionModuleLWEWith`.
* `Cslib.Crypto.RLWE.PublicKey.bfvSlot_keyRecovery_negligible`,
  `Cslib.Crypto.RLWE.PublicKey.bgvSlot_keyRecovery_negligible`: negligible exact secret-key
  recovery probability from SIMD-packed `IND-CPA` and negligible decryption-error probability.

## References

Background references only.

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Trans. Comput. Theory 6(3), pp. 1--36,
  2014 (ITCS 2012; IACR ePrint 2011/277).
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144, 2012.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [N. P. Smart and F. Vercauteren, *Fully Homomorphic SIMD Operations*][SmartVercauteren2014],
  Designs, Codes and Cryptography 71(1), pp. 57--81, 2014.
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Crypto.RLWE.SlotBatching Cslib.Negacyclic Probability
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Packed Plaintext Words and Slot Decryptors -/

/-- Native SIMD-packed BFV plaintext word: encodes `slots` modulo `t` at root `ζ` via
`slotEncodeResidues`, scales by `BFV.delta q t = q / t` modulo `q`, and frames with
`encList encNat`. -/
@[expose] def bfvSlotEncodeWord (q t ζ : ℕ) (slots : List ℕ × List ℕ) : List Bool :=
  encList encNat (scaleResidues q (BFV.delta q t) (slotEncodeResidues t ζ slots))

/-- Native SIMD-packed BGV plaintext word: encodes `slots` modulo `t` at root `ζ` via
`slotEncodeResidues`, applies centered lifts via `valMinAbsResidue t` modulo `q`, and frames with
`encList encNat`. -/
@[expose] def bgvSlotEncodeWord (q t ζ : ℕ) (slots : List ℕ × List ℕ) : List Bool :=
  encList encNat
    ((slotEncodeResidues t ζ slots).map fun r => (valMinAbsResidue t r % (q : ℤ)).toNat)

/-- Native word-level BFV decryption into `2 × (d / 2)` slot residue rows. -/
@[expose] def bfvSlotDecryptWord (d t q ζ : ℕ) (sk ct : List Bool) : List ℕ × List ℕ :=
  slotDecodeResidues t ζ ((Decoder.list Decoder.nat).decode (bfvDecryptWord d t q sk ct))

/-- Native word-level BGV decryption into `2 × (d / 2)` slot residue rows. -/
@[expose] def bgvSlotDecryptWord (d t q ζ : ℕ) (sk ct : List Bool) : List ℕ × List ℕ :=
  slotDecodeResidues t ζ ((Decoder.list Decoder.nat).decode (bgvDecryptWord d t q sk ct))

/-! ### 2. Semantic Bridges -/

/-- `bfvSlotEncodeWord` encodes `slotMatrixResidues u` as the scaled `BFV.plainLift` of
`(batchEquiv hm ζ hprim).symm u`. -/
theorem bfvSlotEncodeWord_eq {m q t : ℕ} [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    bfvSlotEncodeWord q t ζ.val (slotMatrixResidues u) =
      encList encNat (coeffResidues (castPoly (q := q)
        ((BFV.delta q t : ℤ) • BFV.plainLift ((batchEquiv hm ζ hprim).symm u)))) := by
  rw [bfvSlotEncodeWord, slotEncodeResidues_eq hm ζ hprim, coeffResidues_eq_polyResidues]
  congr 1
  simp only [scaleResidues, polyResidues, List.map_ofFn, Function.comp_def, castPoly,
    coeffs_mapPoly, Int.coe_castRingHom, coeffs_smul, BFV.coeffs_plainLift, Int.cast_mul,
    Int.cast_natCast, Pi.smul_apply, smul_eq_mul]
  refine congrArg List.ofFn (funext fun i => ?_)
  by_cases hq : q = 0
  · subst hq
    simp
  · rw [← Nat.cast_mul (BFV.delta q t), ZMod.val_natCast]

/-- `bgvSlotEncodeWord` encodes `slotMatrixResidues u` as the centered integer lift of
`(batchEquiv hm ζ hprim).symm u` reduced modulo `q`. -/
theorem bgvSlotEncodeWord_eq {m q t : ℕ} [NeZero q] [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (u : Fin 2 → Fin (2 ^ m / 2) → ZMod t) :
    bgvSlotEncodeWord q t ζ.val (slotMatrixResidues u) =
      encList encNat (coeffResidues (castPoly (q := q)
        (centerLiftPoly ((batchEquiv hm ζ hprim).symm u)))) := by
  rw [bgvSlotEncodeWord, slotEncodeResidues_eq hm ζ hprim, coeffResidues_eq_polyResidues]
  congr 1
  simp only [polyResidues, List.map_ofFn, Function.comp_def, castPoly, coeffs_mapPoly,
    Int.coe_castRingHom, coeffs_centerLiftPoly]
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [valMinAbsResidue_val]
  exact (congrArg Int.toNat (ZMod.val_intCast _)).symm

/-- `bfvSlotDecryptWord` agrees with `slotMatrixResidues ∘ batchEquiv ∘ BFV.decrypt`. -/
theorem bfvSlotDecryptWord_eq {m t q : ℕ} [NeZero q] [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (sk : List ℕ) (ct : Ciphertext (2 ^ m) q) :
    bfvSlotDecryptWord (2 ^ m) t q ζ.val (encList encNat sk) (encodeCiphertext ct) =
      slotMatrixResidues
        (batchEquiv hm ζ hprim (BFV.decrypt t (decodePolyResidues (2 ^ m) q sk) ct)) := by
  rw [bfvSlotDecryptWord, bfvDecryptWord_eq, Decoder.decode_enc, coeffResidues_eq_polyResidues,
    slotDecodeResidues_eq hm ζ hprim]

/-- `bgvSlotDecryptWord` agrees with `slotMatrixResidues ∘ batchEquiv ∘ BGV.decrypt`. -/
theorem bgvSlotDecryptWord_eq {m t q : ℕ} [NeZero q] [Fact t.Prime] (hm : 1 ≤ m) (ζ : ZMod t)
    (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m)) (sk : List ℕ) (ct : Ciphertext (2 ^ m) q) :
    bgvSlotDecryptWord (2 ^ m) t q ζ.val (encList encNat sk) (encodeCiphertext ct) =
      slotMatrixResidues
        (batchEquiv hm ζ hprim (BGV.decrypt t (decodePolyResidues (2 ^ m) q sk) ct)) := by
  rw [bgvSlotDecryptWord, bgvDecryptWord_eq, Decoder.decode_enc, coeffResidues_eq_polyResidues,
    slotDecodeResidues_eq hm ζ hprim]

/-! ### 3. Private Polytime Helpers -/

private theorem computableInPolyTime_bfvSlotEncodeWord {q t ζ : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat) :
    ComputableInPolyTime
      (fun p : ℕ × List ℕ × List ℕ => bfvSlotEncodeWord (q p.1) (t p.1) (ζ p.1) p.2)
      (encProd encUnary encSlotMatrixResidues) encBits := by
  realize_ppt [bfvSlotEncodeWord, BFV.delta]

private theorem computableInPolyTime_bgvSlotEncodeWord {q t ζ : ℕ → ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat) :
    ComputableInPolyTime
      (fun p : ℕ × List ℕ × List ℕ => bgvSlotEncodeWord (q p.1) (t p.1) (ζ p.1) p.2)
      (encProd encUnary encSlotMatrixResidues) encBits := by
  realize_ppt [bgvSlotEncodeWord]

private theorem computableInPolyTime_bfvSlotDecryptWord {d t q ζ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => bfvSlotDecryptWord (d p.1) (t p.1) (q p.1) (ζ p.1)
        p.2.1 p.2.2)
      (encKeyedInput encBits) encSlotMatrixResidues := by
  have hdec := computableInPolyTime_bfvDecryptWord hd ht hq
  realize_ppt [bfvSlotDecryptWord]

private theorem computableInPolyTime_bgvSlotDecryptWord {d t q ζ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => bgvSlotDecryptWord (d p.1) (t p.1) (q p.1) (ζ p.1)
        p.2.1 p.2.2)
      (encKeyedInput encBits) encSlotMatrixResidues := by
  have hdec := computableInPolyTime_bgvDecryptWord hd ht hq
  realize_ppt [bgvSlotDecryptWord]

/-! ### 4. SIMD-Packed BFV and BGV `IND-CPA` Security Theorems -/

/-- Chosen-message security for plain SIMD-packed BFV public-key encryption (`F.η κ = 1`) from
standard rank-1 `DecisionModuleLWEWith` only. -/
theorem bfvSlot_indCPAOf_of_decisionModuleLWEWith {F : Family} {t ζ : ℕ → ℕ}
    (hη1 : ∀ κ, F.η κ = 1)
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hpk : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOf encSlotMatrixResidues F.keyGen
      (fun κ pk u => F.encrypt κ pk (bfvSlotEncodeWord (F.q κ) (t κ) (ζ κ) u)) :=
  have hη : ComputableInPolyTime F.η encUnary encNat :=
    (ComputableInPolyTime.const 1).of_enc_eq fun κ => congrArg encNat (hη1 κ)
  (Family.indCPAOf_of_decisionModuleLWEWith hd hq hη hU hE0 hE1
    (fun κ => (hη1 κ).symm ▸ Nat.coprime_one_left _) hpk henc).preprocess_msg
    (fun κ u => bfvSlotEncodeWord (F.q κ) (t κ) (ζ κ) u)
    (computableInPolyTime_bfvSlotEncodeWord hq ht hζ)

/-- Chosen-message security for plain SIMD-packed BGV public-key encryption from standard rank-1
`DecisionModuleLWEWith` only. -/
theorem bgvSlot_indCPAOf_of_decisionModuleLWEWith {F : Family} {t ζ : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hpk : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOf encSlotMatrixResidues F.keyGen
      (fun κ pk u => F.encrypt κ pk (bgvSlotEncodeWord (F.q κ) (t κ) (ζ κ) u)) :=
  (Family.indCPAOf_of_decisionModuleLWEWith hd hq hη hU hE0 hE1 hcop hpk henc).preprocess_msg
    (fun κ u => bgvSlotEncodeWord (F.q κ) (t κ) (ζ κ) u)
    (computableInPolyTime_bgvSlotEncodeWord hq ht hζ)

/-- Conditional step deriving chosen-message security for SIMD-packed BFV encryption with a public
relinearization key: follows from `RLWE.BFV.CircularSecure` and rank-1 two-sample
`DecisionModuleLWEWith`. -/
theorem bfvSlot_indCPAOf_withRelin_of_circularSecure {F : Family} {b ℓ t ζ : ℕ → ℕ}
    (hη1 : ∀ κ, F.η κ = 1)
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcirc : BFV.CircularSecure F.d F.q b ℓ F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOf encSlotMatrixResidues (bfvKeyGenWithRelin F b ℓ)
      (fun κ pk u => encryptWithEvalKey F κ pk (bfvSlotEncodeWord (F.q κ) (t κ) (ζ κ) u)) :=
  (bfv_indCPAOf_withRelin_of_circularSecure hη1 hd hq hℓ hU hE0 hE1 hcirc henc).preprocess_msg
    (fun κ u => bfvSlotEncodeWord (F.q κ) (t κ) (ζ κ) u)
    (computableInPolyTime_bfvSlotEncodeWord hq ht hζ)

/-- Conditional step deriving chosen-message security for SIMD-packed BGV encryption with public
relinearization and substitution keys: follows from `RLWE.BGV.CircularSecure` and rank-1
two-sample `DecisionModuleLWEWith`. -/
theorem bgvSlot_indCPAOf_withEvalKeys_of_circularSecure {F : Family} {b ℓ k t ζ : ℕ → ℕ}
    (hk_odd : ∀ κ, Odd (k κ))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime ζ encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hcirc : BGV.CircularSecure F.d F.q F.η b ℓ k hk_odd F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOf encSlotMatrixResidues (bgvKeyGenWithEvalKeys F b ℓ k)
      (fun κ pk u => encryptWithEvalKey F κ pk (bgvSlotEncodeWord (F.q κ) (t κ) (ζ κ) u)) :=
  (bgv_indCPAOf_withEvalKeys_of_circularSecure hk_odd hd hq hη hℓ hU hE0 hE1 hcop hcirc
    henc).preprocess_msg
    (fun κ u => bgvSlotEncodeWord (F.q κ) (t κ) (ζ κ) u)
    (computableInPolyTime_bgvSlotEncodeWord hq ht hζ)

/-! ### 5. Key-Recovery Hardness from SIMD-Packed `IND-CPA` -/

private def bitsToBoolSlots (n : ℕ) (raw : List Bool) : List ℕ × List ℕ :=
  let ns := raw.map Bool.toNat
  (ns.take (n / 2), ns.drop (n / 2))

private theorem bitsToBoolSlots_inj {n : ℕ} {r₁ r₂ : List Bool}
    (h₁ : r₁.length = n) (h₂ : r₂.length = n)
    (heq : bitsToBoolSlots n r₁ = bitsToBoolSlots n r₂) : r₁ = r₂ := by
  have hmap : r₁.map Bool.toNat = r₂.map Bool.toNat := by
    have ha := congrArg Prod.fst heq
    have hb := congrArg Prod.snd heq
    dsimp only [bitsToBoolSlots] at ha hb
    rw [← List.take_append_drop (n / 2) (r₁.map Bool.toNat), ha, hb, List.take_append_drop]
  refine List.ext_getElem (h₁.trans h₂.symm) fun i hi _ => ?_
  have hb := congrArg (fun l => l.getD i 0) hmap
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (by omega : i < r₂.length),
    Option.map_some, Option.getD_some] at hb
  cases h1 : r₁[i] <;> cases h2 : r₂[i] <;> simp [h1, h2] at hb ⊢

private theorem slot_decErr_of_pkDecryptError {F : Family} {m t ζ : ℕ → ℕ}
    [∀ κ, Fact (t κ).Prime] (hm : ∀ κ, 1 ≤ m κ) (hd_eq : ∀ κ, F.d κ = 2 ^ m κ)
    (hprim : ∀ κ, IsPrimitiveRoot (ζ κ : ZMod (t κ)) (2 * 2 ^ m κ))
    (encPlain : ℕ → List ℕ × List ℕ → List Bool)
    (decPoly : ℕ → List Bool → List Bool → List Bool)
    (decWord : ℕ → List Bool → List Bool → List ℕ × List ℕ)
    (hdec_eq : ∀ κ sk ct,
      decWord κ sk ct =
        slotDecodeResidues (t κ) (ζ κ : ZMod (t κ)).val
          ((Decoder.list Decoder.nat).decode (decPoly κ sk ct)))
    (κ : ℕ) (raw : List Bool) (hlen : raw.length = F.d κ)
    {ε : ℝ≥0}
    (hdec : ∀ u : Fin 2 → Fin (2 ^ m κ / 2) → ZMod (t κ),
      (pkDecryptErrorGame F (decPoly κ) (encPlain κ (slotMatrixResidues u))
        (encList encNat (coeffResidues ((batchEquiv (hm κ) (ζ κ : ZMod (t κ))
          (hprim κ)).symm u))) κ).succProbability ≤ ε) :
    Game.succProbability (ProbComp.eval do
      let (pk, sk) ← F.keyGen κ
      let ct ← F.encrypt κ pk (encPlain κ (bitsToBoolSlots (F.d κ) raw))
      return decide (decWord κ sk ct ≠ bitsToBoolSlots (F.d κ) raw)) ≤ ε := by
  let bits := raw.map Bool.toNat
  let u : Fin 2 → Fin (2 ^ m κ / 2) → ZMod (t κ) := fun row col =>
    ((bits.getD (row.val * (2 ^ m κ / 2) + col.val) 0 : ℕ) : ZMod (t κ))
  have ht2 : 2 ≤ t κ := (Fact.out : (t κ).Prime).two_le
  have hhd : 2 * (2 ^ m κ / 2) = 2 ^ m κ :=
    Nat.mul_div_cancel' (dvd_pow_self 2 (Nat.pos_iff_ne_zero.mp (hm κ)))
  have hblen : bits.length = F.d κ := by simp [bits, hlen]
  have hval (i : ℕ) (hi : i < raw.length) :
      ((bits.getD i 0 : ℕ) : ZMod (t κ)).val = raw[i].toNat := by
    have hlt : raw[i].toNat < 2 := by cases raw[i] <;> decide
    simp only [bits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
      Option.map_some, Option.getD_some, ZMod.val_natCast_of_lt (lt_of_lt_of_le hlt ht2)]
  have hu : slotMatrixResidues u = bitsToBoolSlots (F.d κ) raw := by
    have hlen_half : 2 ^ m κ / 2 = (bits.take (F.d κ / 2)).length := by
      simp [hblen, hd_eq]
      omega
    have hlen_drop : 2 ^ m κ / 2 = (bits.drop (F.d κ / 2)).length := by
      simp [hblen, hd_eq]
      omega
    exact Prod.ext
      (List.ext_getElem (by simpa [slotMatrixResidues, bitsToBoolSlots, bits] using hlen_half)
        fun i hi _ => by
          have hi' : i < 2 ^ m κ / 2 := by simpa [slotMatrixResidues] using hi
          simpa [slotMatrixResidues, bitsToBoolSlots, u] using
            hval i (by
              rw [hlen, hd_eq]
              omega))
      (List.ext_getElem (by simpa [slotMatrixResidues, bitsToBoolSlots, bits] using hlen_drop)
        fun i hi _ => by
          have hi' : i < 2 ^ m κ / 2 := by simpa [slotMatrixResidues] using hi
          simpa [slotMatrixResidues, bitsToBoolSlots, u, hd_eq] using
            hval (2 ^ m κ / 2 + i) (by
              rw [hlen, hd_eq]
              omega))
  rw [← hu]
  refine le_trans ?_ (hdec u)
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal, Game.coe_succProbability_ennreal,
    ← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton]
  simp only [pkDecryptErrorGame, pmf_norm, PMF.toOuterMeasure_apply_singleton]
  refine tsum_le_tsum fun keys => mul_le_mul_of_nonneg_left
    (tsum_le_tsum fun ct => mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  by_cases hok : decPoly κ keys.2 ct =
      encList encNat (coeffResidues ((batchEquiv (hm κ) (ζ κ : ZMod (t κ)) (hprim κ)).symm u))
  · have hsl : decWord κ keys.2 ct = slotMatrixResidues u := by
      rw [hdec_eq, hok, Decoder.decode_enc, coeffResidues_eq_polyResidues,
        slotDecodeResidues_eq (hm κ) _ (hprim κ), RingEquiv.apply_symm_apply]
    simp [hsl]
  · simp only [PMF.pure_apply, hok, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    split_ifs <;> norm_num

private theorem slot_keyRecovery_negligible {F : Family} {m t ζ : ℕ → ℕ}
    [∀ κ, Fact (t κ).Prime] (hm : ∀ κ, 1 ≤ m κ) (hd_eq : ∀ κ, F.d κ = 2 ^ m κ)
    (hprim : ∀ κ, IsPrimitiveRoot (ζ κ : ZMod (t κ)) (2 * 2 ^ m κ))
    (encP : ℕ → List ℕ × List ℕ → List Bool)
    (decP : ℕ → List Bool → List Bool → List Bool)
    (decW : ℕ → List Bool → List Bool → List ℕ × List ℕ)
    (hdec_eq : ∀ κ sk ct, decW κ sk ct =
      slotDecodeResidues (t κ) (ζ κ : ZMod (t κ)).val
        ((Decoder.list Decoder.nat).decode (decP κ sk ct)))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hdecW : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => decW p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encSlotMatrixResidues)
    (hd_ge : ∀ κ, κ ≤ F.d κ)
    (hfail : ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ (u : Fin 2 → Fin (2 ^ m κ / 2) → ZMod (t κ)),
      (pkDecryptErrorGame F (decP κ) (encP κ (slotMatrixResidues u))
        (encList encNat (coeffResidues ((batchEquiv (hm κ) (ζ κ : ZMod (t κ))
          (hprim κ)).symm u))) κ).succProbability ≤ ε κ)
    (hind : Encryption.INDCPAOf encSlotMatrixResidues F.keyGen
      (fun κ pk u => F.encrypt κ pk (encP κ u)))
    (K : ℕ → List Bool → ProbComp (List Bool))
    (hK : IsPPTOn (encProd encUnary encBits) encBits (fun p => K p.1 p.2)) :
    Negligible fun κ => (Encryption.keyRecoveryGame F.keyGen K κ).succProbability := by
  obtain ⟨ε, hε, hdec⟩ := hfail
  exact hind.keyRecovery_negligible F.d
    (fun κ raw => bitsToBoolSlots (F.d κ) raw) decW
    hd (by realize_ppt [bitsToBoolSlots]) hdecW
    hd_ge (fun _ _ _ => bitsToBoolSlots_inj)
    ⟨ε, hε, fun κ raw hlen =>
      slot_decErr_of_pkDecryptError hm hd_eq hprim encP decP decW hdec_eq κ raw hlen (hdec κ)⟩
    K hK

/-- Exact secret-key recovery against a SIMD-packed BFV public-key scheme has negligible
probability under packed `IND-CPA` and a fresh-encryption decryption-error bound uniform over slot
plaintexts. Directly composable with `bfvSlot_indCPAOf_of_decisionModuleLWEWith`. -/
theorem bfvSlot_keyRecovery_negligible {F : Family} {m t ζ : ℕ → ℕ}
    [∀ κ, Fact (t κ).Prime] (hm : ∀ κ, 1 ≤ m κ) (hd_eq : ∀ κ, F.d κ = 2 ^ m κ)
    (hprim : ∀ κ, IsPrimitiveRoot (ζ κ : ZMod (t κ)) (2 * 2 ^ m κ))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hζ : ComputableInPolyTime (fun κ => (ζ κ : ZMod (t κ)).val) encUnary encNat)
    (hd_ge : ∀ κ, κ ≤ F.d κ)
    (hfail : ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ (u : Fin 2 → Fin (2 ^ m κ / 2) → ZMod (t κ)),
      (pkDecryptErrorGame F (bfvDecryptWord (F.d κ) (t κ) (F.q κ))
        (bfvSlotEncodeWord (F.q κ) (t κ) (ζ κ : ZMod (t κ)).val (slotMatrixResidues u))
        (encList encNat (coeffResidues ((batchEquiv (hm κ) (ζ κ : ZMod (t κ))
          (hprim κ)).symm u))) κ).succProbability ≤ ε κ)
    (hind : Encryption.INDCPAOf encSlotMatrixResidues F.keyGen
      (fun κ pk u => F.encrypt κ pk (bfvSlotEncodeWord (F.q κ) (t κ) (ζ κ : ZMod (t κ)).val u)))
    (K : ℕ → List Bool → ProbComp (List Bool))
    (hK : IsPPTOn (encProd encUnary encBits) encBits (fun p => K p.1 p.2)) :
    Negligible fun κ => (Encryption.keyRecoveryGame F.keyGen K κ).succProbability :=
  slot_keyRecovery_negligible hm hd_eq hprim
    (fun κ u => bfvSlotEncodeWord (F.q κ) (t κ) (ζ κ : ZMod (t κ)).val u)
    (fun κ => bfvDecryptWord (F.d κ) (t κ) (F.q κ))
    (fun κ => bfvSlotDecryptWord (F.d κ) (t κ) (F.q κ) (ζ κ : ZMod (t κ)).val)
    (fun _ _ _ => rfl) hd (computableInPolyTime_bfvSlotDecryptWord hd ht hq hζ) hd_ge hfail
    hind K hK

/-- Exact secret-key recovery against a SIMD-packed BGV public-key scheme has negligible
probability under packed `IND-CPA` and a fresh-encryption decryption-error bound uniform over slot
plaintexts. Directly composable with `bgvSlot_indCPAOf_of_decisionModuleLWEWith`. -/
theorem bgvSlot_keyRecovery_negligible {F : Family} {m t ζ : ℕ → ℕ}
    [∀ κ, Fact (t κ).Prime] (hm : ∀ κ, 1 ≤ m κ) (hd_eq : ∀ κ, F.d κ = 2 ^ m κ)
    (hprim : ∀ κ, IsPrimitiveRoot (ζ κ : ZMod (t κ)) (2 * 2 ^ m κ))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hζ : ComputableInPolyTime (fun κ => (ζ κ : ZMod (t κ)).val) encUnary encNat)
    (hd_ge : ∀ κ, κ ≤ F.d κ)
    (hfail : ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ (u : Fin 2 → Fin (2 ^ m κ / 2) → ZMod (t κ)),
      (pkDecryptErrorGame F (bgvDecryptWord (F.d κ) (t κ) (F.q κ))
        (bgvSlotEncodeWord (F.q κ) (t κ) (ζ κ : ZMod (t κ)).val (slotMatrixResidues u))
        (encList encNat (coeffResidues ((batchEquiv (hm κ) (ζ κ : ZMod (t κ))
          (hprim κ)).symm u))) κ).succProbability ≤ ε κ)
    (hind : Encryption.INDCPAOf encSlotMatrixResidues F.keyGen
      (fun κ pk u => F.encrypt κ pk (bgvSlotEncodeWord (F.q κ) (t κ) (ζ κ : ZMod (t κ)).val u)))
    (K : ℕ → List Bool → ProbComp (List Bool))
    (hK : IsPPTOn (encProd encUnary encBits) encBits (fun p => K p.1 p.2)) :
    Negligible fun κ => (Encryption.keyRecoveryGame F.keyGen K κ).succProbability :=
  slot_keyRecovery_negligible hm hd_eq hprim
    (fun κ u => bgvSlotEncodeWord (F.q κ) (t κ) (ζ κ : ZMod (t κ)).val u)
    (fun κ => bgvDecryptWord (F.d κ) (t κ) (F.q κ))
    (fun κ => bgvSlotDecryptWord (F.d κ) (t κ) (F.q κ) (ζ κ : ZMod (t κ)).val)
    (fun _ _ _ => rfl) hd (computableInPolyTime_bgvSlotDecryptWord hd ht hq hζ) hd_ge hfail
    hind K hK

/-! ### 6. Concrete Non-Degenerate Witnesses -/

-- Direct end-to-end composition from `DecisionModuleLWEWith` through
-- `bfvSlot_indCPAOf_of_decisionModuleLWEWith` to `bfvSlot_keyRecovery_negligible`.
private example {F : Family} {m t ζ : ℕ → ℕ} [∀ κ, Fact (t κ).Prime]
    (hη1 : ∀ κ, F.η κ = 1) (hm : ∀ κ, 1 ≤ m κ) (hd_eq : ∀ κ, F.d κ = 2 ^ m κ)
    (hprim : ∀ κ, IsPrimitiveRoot (ζ κ : ZMod (t κ)) (2 * 2 ^ m κ))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hζ : ComputableInPolyTime (fun κ => (ζ κ : ZMod (t κ)).val) encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hd_ge : ∀ κ, κ ≤ F.d κ)
    (hpk : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) F.d F.q F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw)
    (hfail : ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ (u : Fin 2 → Fin (2 ^ m κ / 2) → ZMod (t κ)),
      (pkDecryptErrorGame F (bfvDecryptWord (F.d κ) (t κ) (F.q κ))
        (bfvSlotEncodeWord (F.q κ) (t κ) (ζ κ : ZMod (t κ)).val (slotMatrixResidues u))
        (encList encNat (coeffResidues ((batchEquiv (hm κ) (ζ κ : ZMod (t κ))
          (hprim κ)).symm u))) κ).succProbability ≤ ε κ)
    (K : ℕ → List Bool → ProbComp (List Bool))
    (hK : IsPPTOn (encProd encUnary encBits) encBits (fun p => K p.1 p.2)) :
    Negligible fun κ => (Encryption.keyRecoveryGame F.keyGen K κ).succProbability :=
  bfvSlot_keyRecovery_negligible hm hd_eq hprim hd ht hq hζ hd_ge hfail
    (bfvSlot_indCPAOf_of_decisionModuleLWEWith hη1 hd hq ht hζ hU hE0 hE1 hpk henc) K hK

private example :
    let u : Fin 2 → Fin (2 ^ 2 / 2) → ZMod 17 := ![![15, 11], ![16, 13]]
    let s : Negacyclic ℤ (2 ^ 2) := ofCoeffs ![1, -1, 1, 0]
    let a : Negacyclic (ZMod 2003) (2 ^ 2) := ofCoeffs ![3, 5, 7, 11]
    let e : Negacyclic ℤ (2 ^ 2) := ofCoeffs ![1, 0, -1, 0]
    haveI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let hprim : IsPrimitiveRoot (2 : ZMod 17) (2 * 2 ^ 2) :=
      negacyclicCRT_isPrimitiveRoot_of_pow_eq_neg_one (by decide) (by rfl)
    let m := (batchEquiv (m := 2) (by decide) (2 : ZMod 17) hprim).symm u
    let ctBfv := encryptDet 1 (keyGenDet 1 (castPoly s) a (castPoly e))
      (castPoly e) (castPoly e) (castPoly e)
      (castPoly ((BFV.delta 2003 17 : ℤ) • BFV.plainLift m))
    let ctBgv := encryptDet 17 (keyGenDet 17 (castPoly s) a (castPoly e))
      (castPoly e) (castPoly e) (castPoly e) (castPoly (centerLiftPoly m))
    bfvSlotDecryptWord 4 17 2003 2 (encList encNat (polyResidues (castPoly (q := 2003) s).coeffs))
        (encodeCiphertext ctBfv) = ([15, 11], [16, 13]) ∧
    bgvSlotDecryptWord 4 17 2003 2 (encList encNat (polyResidues (castPoly (q := 2003) s).coeffs))
        (encodeCiphertext ctBgv) = ([15, 11], [16, 13]) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  intro u s a e hprim m ctBfv ctBgv
  have hs : ∀ i, |s.coeffs i| ≤ 1 := fun i => by fin_cases i <;> decide
  have he : ∀ i, |e.coeffs i| ≤ 1 := fun i => by fin_cases i <;> decide
  have hbfv := bfv_decrypt_encryptDet s e e e e a m hs he he he he (by norm_num [pkNoiseBound])
  have hbgv := bgv_decrypt_encryptDet s e e e e a m hs he he he he (by norm_num [pkNoiseBound])
  have hsl : slotMatrixResidues u = ([15, 11], [16, 13]) := by decide
  constructor
  · change bfvSlotDecryptWord (2 ^ 2) 17 2003 (2 : ZMod 17).val
      (encList encNat (polyResidues (castPoly (q := 2003) s).coeffs)) (encodeCiphertext ctBfv) = _
    rw [bfvSlotDecryptWord_eq (m := 2) (by decide) (2 : ZMod 17) hprim,
      decodePolyResidues_polyResidues, show ofCoeffs (castPoly (q := 2003) s).coeffs = castPoly s
        from rfl, hbfv, RingEquiv.apply_symm_apply, hsl]
  · change bgvSlotDecryptWord (2 ^ 2) 17 2003 (2 : ZMod 17).val
      (encList encNat (polyResidues (castPoly (q := 2003) s).coeffs)) (encodeCiphertext ctBgv) = _
    rw [bgvSlotDecryptWord_eq (m := 2) (by decide) (2 : ZMod 17) hprim,
      decodePolyResidues_polyResidues, show ofCoeffs (castPoly (q := 2003) s).coeffs = castPoly s
        from rfl, hbgv, RingEquiv.apply_symm_apply, hsl]

end Cslib.Crypto.RLWE.PublicKey
