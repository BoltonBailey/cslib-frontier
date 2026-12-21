/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.ModuleEncryption
public import CslibFrontier.Computability.PolyTime.Int.DotProduct
public import CslibFrontier.Computability.PolyTime.Int.Negacyclic
import CslibFrontier.Crypto.Computational.SIS.Native
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.DotProduct
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
# Native realization of existing Module-LWE key generation and decryption

One total word implementation realizes `moduleLWEKeyGen` in the existing
`ModuleLWE.encodeSample` codec, and one total word implementation realizes
`moduleLWEDecrypt` over existing ciphertext matrices and secret integer lists.
Both dimensions are unary runtime inputs; the modulus and coefficients are binary.
Runtime charges all input words, including discarded data. Canonical interpretation
requires a positive modulus.

## Main results

* `exists_computableInPolyTime_moduleLWEKeyGen`: a single native implementation for all
  dimensions, positive moduli, structured matrices and signed integer secret/error lifts.
* `exists_computableInPolyTime_moduleLWEDecrypt`: a single native implementation for all
  dimensions, positive moduli, signed integer secrets and structured ciphertexts.

This is original implementation algebra. It supplies neither native matrix sampling nor a
malformed-input rejection policy, encryption implementation or security theorem.
-/

public section

open scoped Matrix

namespace Cslib.Crypto

open Turing.MultiTapeTM Mathlib.Tactic.Matrix

private abbrev LweDims := ℕ × ℕ

private abbrev encLweDims : LweDims ↪ List Bool :=
  encProd encUnary encUnary

private abbrev LweModParams := LweDims × ℕ

private abbrev encLweModParams : LweModParams ↪ List Bool :=
  encProd encLweDims encNat

private abbrev KeyGenPayloads := List Bool × List Bool × List Bool

private abbrev encKeyGenPayloads : KeyGenPayloads ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

private abbrev KeyGenInput := LweModParams × KeyGenPayloads

private abbrev keyGenInputEncoding : KeyGenInput ↪ List Bool :=
  encProd encLweModParams encKeyGenPayloads

private abbrev LenMod := ℕ × ℕ

private abbrev encLenMod : LenMod ↪ List Bool :=
  encProd encUnary encNat

private abbrev KeyGenCoeffIn := LenMod × List (List ℕ) × List ℤ × List ℤ

private abbrev encKeyGenCoeffIn : KeyGenCoeffIn ↪ List Bool :=
  encProd encLenMod
    (encProd (encList (encList encNat)) (encProd (encList encIntBin) (encList encIntBin)))

private def keyGenCoefficients (d q : ℕ) (rows : List (List ℕ)) (s e : List ℤ) : List ℕ :=
  (List.range d).map fun i =>
    ((ListMatrix.dotProduct d ((rows.getD i []).map (fun x : ℕ => (x : ℤ))) s +
      e.getD i 0) % (q : ℤ)).toNat

private theorem keyGenCoefficients_polyTime :
    ComputableInPolyTime
      (fun a : KeyGenCoeffIn =>
        keyGenCoefficients a.1.1 a.1.2 a.2.1 a.2.2.1 a.2.2.2)
      encKeyGenCoeffIn (encList encNat) := by
  open ComputableInPolyTime in
  let encL := encList encNat
  let encZ := encList encIntBin
  let encR := encProd (encList encL) (encProd encZ encZ)
  have hd0 := (fst encUnary encNat).comp (fst encLenMod encR)
  have ha := fst encKeyGenCoeffIn encUnary
  have hi := snd encKeyGenCoeffIn encUnary
  have hse := (snd (encList encL) (encProd encZ encZ)).comp (snd encLenMod encR)
  have hrowZ := (map intBin_natCast).comp
    (listGetDWithInput
      (((fst (encList encL) (encProd encZ encZ)).comp (snd encLenMod encR)).comp ha) hi [])
  have hdot := listDotProduct.comp
    ((hd0.comp ha).prod (hrowZ.prod (((fst encZ encZ).comp hse).comp ha)))
  exact mapWithInput (unary_range' hd0)
    (intBin_emodNat'
      (intBin_add' hdot (listGetDWithInput (((snd encZ encZ).comp hse).comp ha) hi 0))
      (((snd encUnary encNat).comp (fst encLenMod encR)).comp ha))

private def keyGenWords (a : KeyGenInput) : List Bool :=
  encProd encBits (encList encNat) (a.2.1,
    keyGenCoefficients (a.1.1.1 * a.1.1.2) a.1.2
      ((Decoder.list (Decoder.list Decoder.nat)).decode a.2.1)
      ((Decoder.list Decoder.intBin).decode a.2.2.1)
      ((Decoder.list Decoder.intBin).decode a.2.2.2))

private theorem keyGenWords_polyTime :
    ComputableInPolyTime keyGenWords keyGenInputEncoding encBits := by
  open ComputableInPolyTime in
  let encB2 := encProd encBits encBits
  have hdecZ := (Decoder.list Decoder.intBin).computableInPolyTime
  have hp := fst encLweModParams encKeyGenPayloads
  have hdims := (fst encLweDims encNat).comp hp
  have hpay := snd encLweModParams encKeyGenPayloads
  have hm := (fst encBits encB2).comp hpay
  have hse := (snd encBits encB2).comp hpay
  have harg :=
    ((unary_mul' ((fst encUnary encUnary).comp hdims) ((snd encUnary encUnary).comp hdims)).prod
      ((snd encLweDims encNat).comp hp)).prod <|
    ((Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp hm).prod <|
      (hdecZ.comp ((fst encBits encBits).comp hse)).prod
        (hdecZ.comp ((snd encBits encBits).comp hse))
  exact (hm.prod (keyGenCoefficients_polyTime.comp harg)).encoding_comp

private theorem keyGenCoefficients_ofFn {d q : ℕ} (hq : 0 < q)
    (A : _root_.Matrix (Fin d) (Fin d) (ZMod q)) (s e : Fin d → ℤ) :
    keyGenCoefficients d q (List.ofFn fun i => List.ofFn fun j => (A i j).val)
      (List.ofFn s) (List.ofFn e) =
    List.ofFn (fun i => ((A *ᵥ (Int.cast ∘ s)) i + (e i : ZMod q)).val) := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [keyGenCoefficients, List.map_range_eq_ofFn]
  congr 1 with i : 1
  have h := ListMatrix.intCast_dotProduct_matrix_ofFn A s i
  simp only [List.getD_ofFn, ZMod.cast_eq_val, Function.comp_def] at h
  simp only [List.getD_ofFn, List.map_ofFn, Function.comp_def, ← h, ← Int.cast_add]
  simpa only [Int.toNat_natCast] using
    (congrArg Int.toNat (ZMod.val_intCast (n := q)
      (ListMatrix.dotProduct d (List.ofFn fun j => ((A i j).val : ℤ)) (List.ofFn s) + e i))).symm

private theorem keyGenWords_encode {k n q : ℕ} (hq : 0 < q)
    (A : _root_.Matrix (Fin k) (Fin k) (Fin n → ZMod q))
    (s e : Fin k → Fin n → ℤ) :
    keyGenWords (((k, n), q), (ModuleSIS.encodeMatrix A,
      (ModuleSIS.encodeVec s, ModuleSIS.encodeVec e))) =
      ModuleLWE.encodeSample
        (moduleLWEKeyGen A (fun j i => (s j i : ZMod q)) (fun j i => (e j i : ZMod q))) := by
  simp only [keyGenWords, ModuleSIS.encodeMatrix, ModuleSIS.encodeVec,
    SIS.encodeMatrix, SIS.encodeVec, Decoder.decode_enc]
  rw [keyGenCoefficients_ofFn hq]
  simp only [ModuleLWE.encodeSample, moduleLWEKeyGen_eq_sample,
    ModuleLWE.flattenPolyVec_sample, ← intCast_comp_flattenPolyVec]
  rfl

/-- A single total native function realizes existing deterministic Module-LWE key generation
in its existing expanded-matrix/public-sample codec. Dimensions are unary; the modulus and
all coefficient words are binary. The certificate charges the full raw input. No sampling
or canonicality test is included; semantic equality holds for canonical inputs and `q > 0`. -/
theorem exists_computableInPolyTime_moduleLWEKeyGen :
    ∃ run : (((ℕ × ℕ) × ℕ) × List Bool × List Bool × List Bool) → List Bool,
      ComputableInPolyTime run
        (encProd (encProd (encProd encUnary encUnary) encNat)
          (encProd encBits (encProd encBits encBits))) encBits ∧
      ∀ (k n q : ℕ) (_hq : 0 < q)
        (A : _root_.Matrix (Fin k) (Fin k) (Fin n → ZMod q))
        (s e : Fin k → Fin n → ℤ),
        run (((k, n), q), (ModuleSIS.encodeMatrix A,
          (ModuleSIS.encodeVec s, ModuleSIS.encodeVec e))) =
          ModuleLWE.encodeSample
            (moduleLWEKeyGen A (fun j i => (s j i : ZMod q))
              (fun j i => (e j i : ZMod q))) :=
  ⟨keyGenWords, keyGenWords_polyTime, fun _ _ _ hq A s e => keyGenWords_encode hq A s e⟩

private abbrev DecryptPayloads := List Bool × List Bool

private abbrev encDecryptPayloads : DecryptPayloads ↪ List Bool :=
  encProd encBits encBits

private abbrev DecryptInput := LweModParams × DecryptPayloads

private abbrev decryptInputEncoding : DecryptInput ↪ List Bool :=
  encProd encLweModParams encDecryptPayloads

private abbrev DecryptBitsIn := LweModParams × List (List ℕ) × List ℤ

private abbrev encDecryptBitsIn : DecryptBitsIn ↪ List Bool :=
  encProd encLweModParams (encProd (encList (encList encNat)) (encList encIntBin))

private def decryptSecretCoeffs (n q : ℕ) (s_ints : List ℤ) (j : ℕ) : List ℕ :=
  (List.range n).map fun l => ((s_ints.getD (j * n + l) 0) % (q : ℤ)).toNat

private theorem decryptSecretCoeffs_polyTime :
    ComputableInPolyTime
      (fun p : (LenMod × List ℤ) × ℕ =>
        decryptSecretCoeffs p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encProd (encProd encLenMod (encList encIntBin)) encUnary)
      (encList encNat) := by
  open ComputableInPolyTime in
  let encLS := encProd encLenMod (encList encIntBin)
  let encP := encProd encLS encUnary
  have hlm := (fst encLenMod (encList encIntBin)).comp (fst encLS encUnary)
  have hn0 := (fst encUnary encNat).comp hlm
  have hp := fst encP encUnary
  exact mapWithInput (unary_range' hn0)
    (intBin_emodNat' (listGetDWithInput
      (((snd encLenMod (encList encIntBin)).comp (fst encLS encUnary)).comp hp)
      (unary_add' (unary_mul' ((snd encLS encUnary).comp hp) (hn0.comp hp)) (snd encP encUnary)) 0)
      (((snd encUnary encNat).comp hlm).comp hp))

private def decryptProducts (k n q : ℕ) (ct_rows : List (List ℕ)) (s_ints : List ℤ) :
    List (List ℕ) :=
  (List.range k).map fun j =>
    negacyclicMulResidues n q (ct_rows.getD (j + 1) []) (decryptSecretCoeffs n q s_ints j)

private theorem decryptProducts_polyTime :
    ComputableInPolyTime
      (fun a : DecryptBitsIn =>
        decryptProducts a.1.1.1 a.1.1.2 a.1.2 a.2.1 a.2.2)
      encDecryptBitsIn (encList (encList encNat)) := by
  open ComputableInPolyTime in
  let encR := encProd (encList (encList encNat)) (encList encIntBin)
  have ha := fst encDecryptBitsIn encUnary
  have hj := snd encDecryptBitsIn encUnary
  have hp0 := fst encLweModParams encR
  have hdims := (fst encLweDims encNat).comp hp0
  have hn := ((snd encUnary encUnary).comp hdims).comp ha
  have hq := ((snd encLweDims encNat).comp hp0).comp ha
  have hct :=
    ((fst (encList (encList encNat)) (encList encIntBin)).comp (snd encLweModParams encR)).comp ha
  have hs :=
    ((snd (encList (encList encNat)) (encList encIntBin)).comp (snd encLweModParams encR)).comp ha
  exact mapWithInput (unary_range' ((fst encUnary encUnary).comp hdims))
    (computableInPolyTime_negacyclicMulResidues' hn hq
      (listGetDWithInput hct (unary_add' hj (const 1)) [])
      (decryptSecretCoeffs_polyTime.comp (((hn.prod hq).prod hs).prod hj)))

private def columnSum (prods : List (List ℕ)) (i : ℕ) : ℕ :=
  (prods.map fun row => row.getD i 0).sum

private theorem columnSum_polyTime :
    ComputableInPolyTime (fun p : List (List ℕ) × ℕ => columnSum p.1 p.2)
      (encProd (encList (encList encNat)) encUnary) encNat := by
  open ComputableInPolyTime in
  exact binary_sum.comp
    (mapWithInput (fst _ _) (listGetDWithInput (snd _ _) ((snd _ _).comp (fst _ _)) 0))

private def decryptedBit (q v_i sum_i : ℕ) : Bool :=
  let diff := (((v_i : ℤ) - (sum_i : ℤ)) % (q : ℤ)).toNat
  decide (q / 4 < if diff ≤ q / 2 then diff else q - diff)

private theorem decryptedBit_polyTime :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => decryptedBit p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encNat) encNat) encBool := by
  open ComputableInPolyTime in
  have hq := (fst encNat encNat).comp (fst (encProd encNat encNat) encNat)
  have hdiff := intBin_emodNat' (intBin_sub'
    (intBin_natCast.comp ((snd encNat encNat).comp (fst (encProd encNat encNat) encNat)))
    (intBin_natCast.comp (snd (encProd encNat encNat) encNat))) hq
  exact binary_lt' (binary_div' hq (const 4))
    (ite_decide (binary_le' hdiff (binary_div' hq (const 2))) hdiff (binary_sub' hq hdiff))

private abbrev DecryptEnvHdr := LenMod × List ℕ

private abbrev encDecryptEnvHdr : DecryptEnvHdr ↪ List Bool :=
  encProd encLenMod (encList encNat)

private abbrev DecryptEnv := DecryptEnvHdr × List (List ℕ)

private abbrev decryptEnvEncoding : DecryptEnv ↪ List Bool :=
  encProd encDecryptEnvHdr (encList (encList encNat))

private def makeDecryptEnv (a : DecryptBitsIn) : DecryptEnv :=
  (((a.1.1.2, a.1.2), a.2.1.getD 0 []),
    decryptProducts a.1.1.1 a.1.1.2 a.1.2 a.2.1 a.2.2)

private theorem makeDecryptEnv_polyTime :
    ComputableInPolyTime makeDecryptEnv encDecryptBitsIn decryptEnvEncoding := by
  open ComputableInPolyTime in
  let encR := encProd (encList (encList encNat)) (encList encIntBin)
  have hp0 := fst encLweModParams encR
  exact ((((snd encUnary encUnary).comp ((fst encLweDims encNat).comp hp0)).prod
      ((snd encLweDims encNat).comp hp0)).prod
      (listGetDWithInput
        ((fst (encList (encList encNat)) (encList encIntBin)).comp (snd encLweModParams encR))
        (const 0) [])).prod
    decryptProducts_polyTime

private def decryptBitsFromEnv (e : DecryptEnv) : List Bool :=
  (List.range e.1.1.1).map fun i =>
    decryptedBit e.1.1.2 (e.1.2.getD i 0) (columnSum e.2 i)

private theorem decryptBitsFromEnv_polyTime :
    ComputableInPolyTime decryptBitsFromEnv decryptEnvEncoding encBits := by
  open ComputableInPolyTime in
  let encP := encList (encList encNat)
  have hhdr := fst encDecryptEnvHdr encP
  have hlm := (fst encLenMod (encList encNat)).comp hhdr
  have he := fst decryptEnvEncoding encUnary
  have hi := snd decryptEnvEncoding encUnary
  exact mapToBitsWithInput (unary_range' ((fst encUnary encNat).comp hlm)) <|
    decryptedBit_polyTime.comp <|
      ((((snd encUnary encNat).comp hlm).comp he).prod
        (listGetDWithInput (((snd encLenMod (encList encNat)).comp hhdr).comp he) hi 0)).prod
        (columnSum_polyTime.comp (((snd encDecryptEnvHdr encP).comp he).prod hi))

private def decryptBits (k n q : ℕ) (ct_rows : List (List ℕ)) (s_ints : List ℤ) : List Bool :=
  decryptBitsFromEnv (makeDecryptEnv (((k, n), q), (ct_rows, s_ints)))

private theorem decryptBits_def (k n q : ℕ) (ct_rows : List (List ℕ)) (s_ints : List ℤ) :
    decryptBits k n q ct_rows s_ints =
      (List.range n).map fun i =>
        decryptedBit q ((ct_rows.getD 0 []).getD i 0)
          (columnSum (decryptProducts k n q ct_rows s_ints) i) :=
  rfl

private theorem decryptBits_polyTime :
    ComputableInPolyTime
      (fun a : DecryptBitsIn =>
        decryptBits a.1.1.1 a.1.1.2 a.1.2 a.2.1 a.2.2)
      encDecryptBitsIn encBits :=
  decryptBitsFromEnv_polyTime.comp makeDecryptEnv_polyTime

private def decryptWords (a : DecryptInput) : List Bool :=
  decryptBits a.1.1.1 a.1.1.2 a.1.2
    ((Decoder.list (Decoder.list Decoder.nat)).decode a.2.2)
    ((Decoder.list Decoder.intBin).decode a.2.1)

private theorem decryptWords_polyTime :
    ComputableInPolyTime decryptWords decryptInputEncoding encBits := by
  open ComputableInPolyTime in
  exact decryptBits_polyTime.comp <|
    (fst _ _).prod <|
      ((Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp
        ((snd _ _).comp (snd _ _))).prod
        ((Decoder.list Decoder.intBin).computableInPolyTime.comp ((fst _ _).comp (snd _ _)))

private theorem valMinAbs_natAbs {q : ℕ} (hq : 0 < q) (x : ZMod q) :
    x.valMinAbs.natAbs = if x.val ≤ q / 2 then x.val else q - x.val := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [ZMod.valMinAbs_def_pos]
  split_ifs with h
  · exact Int.natAbs_natCast x.val
  · have heq : ((x.val : ℤ) - q) = - ((q - x.val : ℕ) : ℤ) := by
      have hlt := ZMod.val_lt x
      omega
    rw [heq, Int.natAbs_neg, Int.natAbs_natCast]

private theorem zmod_val_intCast {q : ℕ} (hq : 0 < q) (z : ℤ) :
    (z : ZMod q).val = (z % (q : ℤ)).toNat := by
  let : NeZero q := ⟨hq.ne'⟩
  have hv := congrArg Int.toNat (ZMod.val_intCast (n := q) z)
  simpa only [Int.toNat_natCast] using hv

private theorem decryptSecretCoeffs_ofFn {k n q : ℕ} (hq : 0 < q)
    (s : Fin k → Fin n → ℤ) (j : Fin k) :
    decryptSecretCoeffs n q (List.ofFn (flattenPolyVec s)) j.val =
      List.ofFn fun l : Fin n => (s j l : ZMod q).val := by
  unfold decryptSecretCoeffs
  rw [List.map_range_eq_ofFn]
  congr 1 with l : 1
  have hidx : (finProdFinEquiv (j, l)).val = j.val * n + l.val := by
    simp [finProdFinEquiv, mul_comm, add_comm]
  rw [← hidx, List.getD_ofFn, flattenPolyVec_apply, zmod_val_intCast hq]

private theorem decryptProducts_ofFn {k n q : ℕ} (hq : 0 < q)
    (s : Fin k → Fin n → ℤ) (ct : ModuleLWECiphertext k n q) :
    decryptProducts k n q
      (List.ofFn fun i : Fin (k + 1) => List.ofFn fun j : Fin n => (extendCiphertext ct i j).val)
      (List.ofFn (flattenPolyVec s)) =
      List.ofFn fun j : Fin k => List.ofFn fun l : Fin n =>
        (negacyclicMul (ct.1 j) (fun l => (s j l : ZMod q)) l).val := by
  unfold decryptProducts
  rw [List.map_range_eq_ofFn]
  congr 1 with j : 1
  rw [← Fin.val_succ, List.getD_ofFn, decryptSecretCoeffs_ofFn hq s j]
  exact negacyclicMulResidues_ofFn hq (ct.1 j) (fun l => (s j l : ZMod q))

private theorem columnSum_decryptProducts_ofFn {k n q : ℕ} (hq : 0 < q)
    (s : Fin k → Fin n → ℤ) (ct : ModuleLWECiphertext k n q) (i : Fin n) :
    ((columnSum (decryptProducts k n q
      (List.ofFn fun i : Fin (k + 1) => List.ofFn fun j : Fin n => (extendCiphertext ct i j).val)
      (List.ofFn (flattenPolyVec s))) i.val : ZMod q)) =
      (innerPoly ct.1 (fun j l => (s j l : ZMod q))) i := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [decryptProducts_ofFn hq s ct]
  unfold columnSum innerPoly
  simp only [List.map_ofFn, Function.comp_def, List.getD_ofFn, List.sum_ofFn, Nat.cast_sum,
    ZMod.natCast_zmod_val, Finset.sum_apply]

private theorem decryptBits_ofFn {k n q : ℕ} (hq : 0 < q)
    (s : Fin k → Fin n → ℤ) (ct : ModuleLWECiphertext k n q) :
    decryptBits k n q
      (List.ofFn fun i : Fin (k + 1) => List.ofFn fun j : Fin n => (extendCiphertext ct i j).val)
      (List.ofFn (flattenPolyVec s)) =
      List.ofFn (moduleLWEDecrypt (fun j i => (s j i : ZMod q)) ct) := by
  let : NeZero q := ⟨hq.ne'⟩
  rw [decryptBits_def, List.map_range_eq_ofFn]
  congr 1 with i : 1
  have hv : (List.ofFn fun i : Fin (k + 1) => List.ofFn fun j : Fin n =>
      (extendCiphertext ct i j).val).getD (0 : Fin (k + 1)).val [] =
      List.ofFn fun l : Fin n => (ct.2 l).val := List.getD_ofFn _ _ _
  simp only [Fin.val_zero] at hv
  simp only [hv, List.getD_ofFn, decryptedBit]
  have hdiff : ((((ct.2 i).val : ℤ) - (columnSum (decryptProducts k n q
      (List.ofFn fun i : Fin (k + 1) => List.ofFn fun j : Fin n => (extendCiphertext ct i j).val)
      (List.ofFn (flattenPolyVec s))) i.val : ℤ)) % (q : ℤ)).toNat =
      ((ct.2 - innerPoly ct.1 (fun j l => (s j l : ZMod q))) i).val := by
    rw [← zmod_val_intCast hq, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, columnSum_decryptProducts_ofFn hq s ct i]
    rfl
  rw [hdiff, ← valMinAbs_natAbs hq]
  rfl

private theorem decryptWords_encode {k n q : ℕ} (hq : 0 < q)
    (s : Fin k → Fin n → ℤ) (ct : ModuleLWECiphertext k n q) :
    decryptWords (((k, n), q), (ModuleSIS.encodeVec s,
      SIS.encodeMatrix (extendCiphertext ct))) =
      List.ofFn (moduleLWEDecrypt (fun j i => (s j i : ZMod q)) ct) := by
  simp only [decryptWords, ModuleSIS.encodeVec, SIS.encodeMatrix,
    SIS.encodeVec, Decoder.decode_enc]
  exact decryptBits_ofFn hq s ct

/-- A single total native function realizes existing deterministic Module-LWE decryption
over unary rank/degree, binary modulus and complete existing secret/ciphertext words,
agreeing with `moduleLWEDecrypt` on canonical inputs. -/
theorem exists_computableInPolyTime_moduleLWEDecrypt :
    ∃ run : (((ℕ × ℕ) × ℕ) × List Bool × List Bool) → List Bool,
      ComputableInPolyTime run
        (encProd (encProd (encProd encUnary encUnary) encNat)
          (encProd encBits encBits)) encBits ∧
      ∀ (k n q : ℕ) (_hq : 0 < q)
        (s : Fin k → Fin n → ℤ)
        (ct : ModuleLWECiphertext k n q),
        run (((k, n), q), (ModuleSIS.encodeVec s,
          SIS.encodeMatrix (extendCiphertext ct))) =
          List.ofFn (moduleLWEDecrypt (fun j i => (s j i : ZMod q)) ct) :=
  ⟨decryptWords, decryptWords_polyTime, fun _ _ _ hq s ct => decryptWords_encode hq s ct⟩

/-! ### Total execution on off-canonical, zero-modulus and malformed inputs -/

/-- At modulus zero, the total runtime function remains defined, producing `false` for every
output bit without asserting quotient-ring semantics. -/
example : decryptWords ⟨⟨⟨1, 2⟩, 0⟩, ⟨[], []⟩⟩ = [false, false] := by
  simp only [decryptWords, Decoder.list, frames_nil, List.map_nil]
  decide

/-- Empty ciphertext and secret words are total: missing rows and coefficients pad with default
values, yielding a total boolean list of length `n`. -/
example : decryptWords ⟨⟨⟨2, 3⟩, 29⟩, ⟨[], []⟩⟩ = [false, false, false] := by
  simp only [decryptWords, Decoder.list, frames_nil, List.map_nil]
  decide

/-- Excess rows and secret entries are ignored while charging complete input length: a secret
list with 4 entries when only `k * n = 2` are needed, and a ciphertext matrix with 3 rows when
only `k + 1 = 2` are needed. -/
example :
    decryptWords ⟨⟨⟨1, 2⟩, 29⟩,
      ⟨encList encIntBin [1, -1, 5, 10],
        encList (encList encNat) [[7, 8], [3, 4], [99, 100]]⟩⟩ =
      [false, false] := by
  simp only [decryptWords, Decoder.decode_enc]
  decide

/-- Incomplete framing and malformed words do not crash: raw bitstreams with irregular frame
delimiters decode via total fallbacks and produce valid output lists of length `n`. -/
example : (frames [true]).map decodeIntBin = [0] := by
  simp [frames, undelimit, dropDelimited, decodeIntBin, Decoder.nat, ofBits]

example :
    decryptWords ⟨⟨⟨1, 2⟩, 29⟩, ⟨[true], [true]⟩⟩ = [false, false] := by
  have hf : frames [true] = [[]] := by
    rw [frames_of_ne_nil (by decide)]
    simp [undelimit, dropDelimited]
  have hs : (Decoder.list Decoder.intBin).decode [true] = [0] := by
    simp [Decoder.list, Decoder.intBin, hf, decodeIntBin, Decoder.nat, ofBits]
  have hct : (Decoder.list (Decoder.list Decoder.nat)).decode [true] = [[]] := by
    simp [Decoder.list, hf]
  simp only [decryptWords, hs, hct]
  decide

end Cslib.Crypto
