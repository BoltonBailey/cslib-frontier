/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Protocols.AEAD.Committing.AESGCMSIVHybrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict Oracle-PPT Efficiency Witnesses for RFC 8452 AES-GCM-SIV Reductions

This module supplies explicit word-level realizations and fixed-parameter strict `IsOraclePPTOn`
efficiency certificates for all four security reductions introduced in `AESGCMSIV.lean` and
`AESGCMSIVHybrid.lean`:

1. `gcmSivKdf128ToBlockCipherWord` (`isOraclePPTOn_gcmSivKdf128ToBlockCipherWord`): strict
   oracle-PPT realization of the 4-query AES-128-GCM-SIV KDF reduction `gcmSivKdf128ToBlockCipher`
   over `fixedBytesOracleCodec 16 16` and `gcmSivKdf128Codec`.
2. `gcmSivKdf256ToBlockCipherWord` (`isOraclePPTOn_gcmSivKdf256ToBlockCipherWord`): strict
   oracle-PPT realization of the 6-query AES-256-GCM-SIV KDF reduction `gcmSivKdf256ToBlockCipher`
   over `fixedBytesOracleCodec 16 16` and `gcmSivKdf256Codec`.
3. `mraeKdfReductionWord` (`isOraclePPTOn_mraeKdfReductionWord`): strict oracle-PPT realization of
   the generic stateful per-nonce KDF MRAE reduction `mraeKdfReduction` for `List Bool`-carrier
   ciphers over `aeadTwoChannelCodec` and `wordKdfCodec`.
4. `mraeSingleNonceHybridWord` (`isOraclePPTOn_mraeSingleNonceHybridWord`): strict oracle-PPT
   realization of the generic `j`-th single-nonce MRAE hybrid reduction `mraeSingleNonceHybrid`
   for `List Bool`-carrier ciphers over `aeadTwoChannelCodec`.

## Scope boundary

`isOraclePPTOn_mraeKdfReductionWord` and `isOraclePPTOn_mraeSingleNonceHybridWord` certify the
generic MRAE reductions on word-level (`List Bool`) message/AD/ciphertext/nonce carriers over
`aeadTwoChannelCodec` (fixed-parameter `IsOraclePPTOn` overhead). Certifying typed byte-array
codecs directly against `gcmSivSingleKeyCipher` (`FixedBytes 12`, `List Byte`, `GCMSIVCiphertext`)
alongside single-nonce SIV MRAE is tracked under `#18414`.

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.Committing.fixedBytesOracleCodec`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivKdf128Codec`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivKdf256Codec`,
  `Cslib.Crypto.Protocols.AEAD.Committing.wordKdfCodec`,
  `Cslib.Crypto.Protocols.AEAD.Committing.decSilentOptionBits`,
  `Cslib.Crypto.Protocols.AEAD.Committing.encMRAEState`,
  `Cslib.Crypto.Protocols.AEAD.Committing.encFinFun`: canonical word codecs and state encodings.
* `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivKdf128ToBlockCipherWord`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivKdf256ToBlockCipherWord`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeKdfReductionWord`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeSingleNonceHybridWord`: certified word-level
  realizations of all four reductions.

## Main results

* `Cslib.Crypto.Protocols.AEAD.Committing.isOraclePPTOn_gcmSivKdf128ToBlockCipherWord`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isOraclePPTOn_gcmSivKdf256ToBlockCipherWord`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isOraclePPTOn_mraeKdfReductionWord`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isOraclePPTOn_mraeSingleNonceHybridWord`: strict
  `IsOraclePPTOn` certificates for all four reductions.
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.Committing

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Probability Turing.MultiTapeTM

/-! ### 1. Canonical byte-block and word-KDF oracle codecs -/

section Codecs

/-- Single-channel word oracle codec for `FixedBytes n → FixedBytes m` using raw big-endian
`encFixedBytes`. -/
@[expose]
def fixedBytesOracleCodec (n m : ℕ) : OracleCodec Unit (FixedBytes n) fun _ => FixedBytes m where
  encodeQuery x := ((), encFixedBytes n x)
  decodeQuery req := decFixedBytes n req.2
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ x
    simp only [decFixedBytes_eq_some_iff, Prod.mk.injEq, true_and]
    exact eq_comm
  encodeReply _ := encFixedBytes m

/-- Single-channel word oracle codec for AES-128-GCM-SIV per-nonce KDF `FixedBytes 12 →
FixedBytes 16 × FixedBytes 16`. -/
@[expose]
def gcmSivKdf128Codec :
    OracleCodec Unit (FixedBytes 12) fun _ => FixedBytes 16 × FixedBytes 16 where
  encodeQuery nonce := ((), encFixedBytes 12 nonce)
  decodeQuery req := decFixedBytes 12 req.2
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ x
    simp only [decFixedBytes_eq_some_iff, Prod.mk.injEq, true_and]
    exact eq_comm
  encodeReply _ := encProd (encFixedBytes 16) (encFixedBytes 16)

/-- Single-channel word oracle codec for AES-256-GCM-SIV per-nonce KDF `FixedBytes 12 →
FixedBytes 16 × FixedBytes 32`. -/
@[expose]
def gcmSivKdf256Codec :
    OracleCodec Unit (FixedBytes 12) fun _ => FixedBytes 16 × FixedBytes 32 where
  encodeQuery nonce := ((), encFixedBytes 12 nonce)
  decodeQuery req := decFixedBytes 12 req.2
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ x
    simp only [decFixedBytes_eq_some_iff, Prod.mk.injEq, true_and]
    exact eq_comm
  encodeReply _ := encProd (encFixedBytes 16) (encFixedBytes 32)

/-- Single-channel identity word oracle codec for `List Bool → List Bool`. -/
@[expose]
def wordKdfCodec : OracleCodec Unit (List Bool) fun _ => List Bool where
  encodeQuery x := ((), x)
  decodeQuery req := some req.2
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ x
    simp [eq_comm]
  encodeReply _ := encBits

/-- Total decoder for `encSilentOption encBits`: returns `none` on `[]` and `some xs` on `_ :: xs`.
-/
@[expose]
def decSilentOptionBits : List Bool → Option (List Bool)
  | [] => none
  | _ :: xs => some xs

/-- `decSilentOptionBits` left-inverts `encSilentOption encBits`. -/
@[simp, scoped grind =]
theorem decSilentOptionBits_encSilentOption (o : Option (List Bool)) :
    decSilentOptionBits (encSilentOption encBits o) = o := by
  cases o <;> rfl

/-- Any payload decoded by `decSilentOptionBits` from a `cap + 1`-bit prefix has length `≤ cap`. -/
theorem length_le_of_decSilentOptionBits_take {cap : ℕ} {raw x : List Bool}
    (hx : decSilentOptionBits (raw.take (cap + 1)) = some x) : x.length ≤ cap := by
  have htk := List.length_take_le (cap + 1) raw
  cases hw : raw.take (cap + 1) with
  | nil => simp [hw, decSilentOptionBits] at hx
  | cons _ tl =>
    simp only [hw, decSilentOptionBits, Option.some.injEq] at hx
    subst hx
    rw [hw, List.length_cons] at htk
    omega

/-- Canonical word encoding of `MRAEState (List Bool) (List Bool) (List Bool) (List Bool)`. -/
enc_structure encMRAEState :
    MRAEState (List Bool) (List Bool) (List Bool) (List Bool) where
  ok : encBool,
  seenQueries : (encList (encEncQuery encBits encBits encBits)),
  log : (encList (encForgery encBits encBits encBits))

/-- Canonical word encoding of `Fin u → K'` via `encList encK' ∘ List.ofFn`. -/
@[expose]
def encFinFun (u : ℕ) {K' : Type} (encK' : K' ↪ List Bool) : (Fin u → K') ↪ List Bool :=
  (Function.Embedding.mk List.ofFn List.ofFn_injective).trans (encList encK')

/-- `encFinFun` encodes `keys : Fin u → K'` as `encList encK' (List.ofFn keys)`. -/
@[simp, scoped grind =]
theorem encFinFun_apply (u : ℕ) {K' : Type} (encK' : K' ↪ List Bool) (keys : Fin u → K') :
    encFinFun u encK' keys = encList encK' (List.ofFn keys) := rfl

end Codecs

/-! ### 2. Strict oracle-PPT certificates for `gcmSivKdf128ToBlockCipher` & `256` -/

section KdfEfficiency

private theorem computableInPolyTime_encFixedBytes (k : ℕ) :
    ComputableInPolyTime (encFixedBytes k) (encFixedBytes k) encBits :=
  (ComputableInPolyTime.id' (encIn := encFixedBytes k)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_finAppend (m n : ℕ) :
    ComputableInPolyTime (fun p : FixedBytes m × FixedBytes n => Fin.append p.1 p.2)
      (encProd (encFixedBytes m) (encFixedBytes n)) (encFixedBytes (m + n)) := by
  have _ := computableInPolyTime_encFixedBytes m
  have _ := computableInPolyTime_encFixedBytes n
  have hbits : ComputableInPolyTime
      (fun p : FixedBytes m × FixedBytes n => encFixedBytes m p.1 ++ encFixedBytes n p.2)
      (encProd (encFixedBytes m) (encFixedBytes n)) encBits := by
    realize_ppt
  exact hbits.of_enc_eq fun p => by
    simpa only [encBits_apply] using encFixedBytes_append p.1 p.2

private theorem computableInPolyTime_gcmSivDeriveBlock (c : Fin 6) :
    ComputableInPolyTime (fun nonce : FixedBytes 12 => gcmSivDeriveBlock nonce c)
      (encFixedBytes 12) (encFixedBytes 16) := by
  have _ := computableInPolyTime_finAppend 4 12
  unfold gcmSivDeriveBlock
  realize_ppt

private theorem computableInPolyTime_gcmSivHalfBlock :
    ComputableInPolyTime gcmSivHalfBlock (encFixedBytes 16) (encFixedBytes 8) := by
  have _ := computableInPolyTime_encFixedBytes 16
  have hbits : ComputableInPolyTime (fun blk : FixedBytes 16 => (encFixedBytes 16 blk).take 64)
      (encFixedBytes 16) encBits := by
    realize_ppt
  exact hbits.of_enc_eq fun blk => encFixedBytes_take 8 (by decide) blk

/-- Word-level realization of `gcmSivKdf128ToBlockCipher` using `fixedBytesOracleCodec 16 16` and
`gcmSivKdf128Codec`. -/
@[expose]
def gcmSivKdf128ToBlockCipherWord (A : FunctionOracleComp Unit Bool) :
    FunctionOracleComp Unit Bool :=
  (fixedBytesOracleCodec 16 16).toWord (fun _ => 128) (fun _ w => (Decoder.fixedBytes 16).decode w)
    (gcmSivKdf128ToBlockCipher (gcmSivKdf128Codec.adapt A))

/-- Word-level realization of `gcmSivKdf256ToBlockCipher` using `fixedBytesOracleCodec 16 16` and
`gcmSivKdf256Codec`. -/
@[expose]
def gcmSivKdf256ToBlockCipherWord (A : FunctionOracleComp Unit Bool) :
    FunctionOracleComp Unit Bool :=
  (fixedBytesOracleCodec 16 16).toWord (fun _ => 128) (fun _ w => (Decoder.fixedBytes 16).decode w)
    (gcmSivKdf256ToBlockCipher (gcmSivKdf256Codec.adapt A))

private def queryHalfBlock (c : Fin 6) (nonce : FixedBytes 12) :
    FunctionOracleComp Unit (FixedBytes 8) :=
  gcmSivHalfBlock <$>
    (fixedBytesOracleCodec 16 16).queryWord (fun _ => 128)
      (fun _ w => (Decoder.fixedBytes 16).decode w) (gcmSivDeriveBlock nonce c)

private def queryJoin16 (c0 c1 : Fin 6) (nonce : FixedBytes 12) :
    FunctionOracleComp Unit (FixedBytes 16) := do
  let h0 ← queryHalfBlock c0 nonce
  let h1 ← queryHalfBlock c1 nonce
  return joinBytes8 h0 h1

private def gcmSivKdf128WordBody (nonce : FixedBytes 12) : FunctionOracleComp Unit (List Bool) := do
  let kAuth ← queryJoin16 0 1 nonce
  let kEnc ← queryJoin16 2 3 nonce
  return encProd (encFixedBytes 16) (encFixedBytes 16) (kAuth, kEnc)

private def gcmSivKdf256WordBody (nonce : FixedBytes 12) : FunctionOracleComp Unit (List Bool) := do
  let kAuth ← queryJoin16 0 1 nonce
  let kEncLo ← queryJoin16 2 3 nonce
  let kEncHi ← queryJoin16 4 5 nonce
  return encProd (encFixedBytes 16) (encFixedBytes 32) (kAuth, Fin.append kEncLo kEncHi)

private def gcmSivKdf128WordHandler (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  match decFixedBytes 12 req.2 with
  | none => pure []
  | some nonce => gcmSivKdf128WordBody nonce

private def gcmSivKdf256WordHandler (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  match decFixedBytes 12 req.2 with
  | none => pure []
  | some nonce => gcmSivKdf256WordBody nonce

private theorem gcmSivKdf128ToBlockCipherWord_eq_simulate (A : FunctionOracleComp Unit Bool) :
    gcmSivKdf128ToBlockCipherWord A = ProbOracleComp.simulate gcmSivKdf128WordHandler A := by
  unfold gcmSivKdf128ToBlockCipherWord OracleCodec.toWord OracleCodec.adapt
    gcmSivKdf128ToBlockCipher
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  congr 1
  funext req
  simp only [OracleCodec.functionOracle, gcmSivKdf128Codec, gcmSivKdf128WordHandler,
    gcmSivKdf128WordBody, queryJoin16, queryHalfBlock]
  cases decFixedBytes 12 req.2 with
  | none => rfl
  | some nonce =>
    simp [ProbOracleComp.simulate_map, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      bind_assoc, bind_pure_comp, Functor.map_map]

private theorem gcmSivKdf256ToBlockCipherWord_eq_simulate (A : FunctionOracleComp Unit Bool) :
    gcmSivKdf256ToBlockCipherWord A = ProbOracleComp.simulate gcmSivKdf256WordHandler A := by
  unfold gcmSivKdf256ToBlockCipherWord OracleCodec.toWord OracleCodec.adapt
    gcmSivKdf256ToBlockCipher
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  congr 1
  funext req
  simp only [OracleCodec.functionOracle, gcmSivKdf256Codec, gcmSivKdf256WordHandler,
    gcmSivKdf256WordBody, queryJoin16, queryHalfBlock, joinBytes8Four, joinBytes8]
  cases decFixedBytes 12 req.2 with
  | none => rfl
  | some nonce =>
    simp [ProbOracleComp.simulate_map, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      bind_assoc, bind_pure_comp, Functor.map_map]

private theorem isOraclePPTOn_queryHalfBlock (c : Fin 6) :
    IsOraclePPTOn (Operation := Unit) (encFixedBytes 12) (encFixedBytes 8) (queryHalfBlock c) := by
  have _ := computableInPolyTime_gcmSivDeriveBlock c
  have _ := computableInPolyTime_encFixedBytes 16
  have hencQ : ComputableInPolyTime
      (fun n : FixedBytes 12 => (fixedBytesOracleCodec 16 16).encodeQuery (gcmSivDeriveBlock n c))
      (encFixedBytes 12) (encProd (encFinEnum Unit) encBits) := by
    realize_ppt [fixedBytesOracleCodec]
  have _ : ComputableInPolyTime (Decoder.fixedBytes 16).decode encBits (encFixedBytes 16) := by
    have htake : ComputableInPolyTime
        (fun w : List Bool => (w ++ List.replicate 128 false).take 128) encBits encBits := by
      realize_ppt
    exact htake.of_enc_eq fun w => by
      simp [Decoder.fixedBytes, encFixedBytes_apply, bytesToBitsBE_bitsToFixedBytesBE]
  have hdec : ComputableInPolyTime
      (fun p : FixedBytes 12 × List Bool => (Decoder.fixedBytes 16).decode p.2)
      (encProd (encFixedBytes 12) encBits) (encFixedBytes 16) := by
    realize_ppt
  exact (IsOraclePPTOn.queryWord (fixedBytesOracleCodec 16 16) hencQ (.const 128) hdec).map
    computableInPolyTime_gcmSivHalfBlock

private theorem isOraclePPTOn_queryJoin16 (c0 c1 : Fin 6) :
    IsOraclePPTOn (Operation := Unit) (encFixedBytes 12) (encFixedBytes 16)
      (queryJoin16 c0 c1) := by
  have _ := isOraclePPTOn_queryHalfBlock c0
  have _ := isOraclePPTOn_queryHalfBlock c1
  have _ := computableInPolyTime_finAppend 8 8
  exact (isOraclePPTOn_queryHalfBlock c0).bind_with
    (((isOraclePPTOn_queryHalfBlock c1).preprocess (by realize_ppt)).bind_with
      (by realize_ppt [joinBytes8] : ComputableInPolyTime
        (fun p : (FixedBytes 12 × FixedBytes 8) × FixedBytes 8 => joinBytes8 p.1.2 p.2)
        _ (encFixedBytes 16)).isOraclePPTOn)

private theorem isOraclePPTOn_gcmSivKdf128WordBody :
    IsOraclePPTOn (Operation := Unit) (encFixedBytes 12) encBits gcmSivKdf128WordBody := by
  have hpair : ComputableInPolyTime
      (fun p : (FixedBytes 12 × FixedBytes 16) × FixedBytes 16 => (p.1.2, p.2))
      (encProd (encProd (encFixedBytes 12) (encFixedBytes 16)) (encFixedBytes 16))
      (encProd (encFixedBytes 16) (encFixedBytes 16)) := by
    realize_ppt
  have hfin : ComputableInPolyTime
      (fun p : (FixedBytes 12 × FixedBytes 16) × FixedBytes 16 =>
        encProd (encFixedBytes 16) (encFixedBytes 16) (p.1.2, p.2))
      (encProd (encProd (encFixedBytes 12) (encFixedBytes 16)) (encFixedBytes 16)) encBits :=
    hpair.of_enc_eq fun _ => rfl
  exact (isOraclePPTOn_queryJoin16 0 1).bind_with
    (((isOraclePPTOn_queryJoin16 2 3).preprocess (by realize_ppt)).bind_with hfin.isOraclePPTOn)

private theorem isOraclePPTOn_gcmSivKdf256WordBody :
    IsOraclePPTOn (Operation := Unit) (encFixedBytes 12) encBits gcmSivKdf256WordBody := by
  have _ := computableInPolyTime_finAppend 16 16
  have hpair : ComputableInPolyTime
      (fun p : ((FixedBytes 12 × FixedBytes 16) × FixedBytes 16) × FixedBytes 16 =>
        (p.1.1.2, Fin.append p.1.2 p.2))
      (encProd (encProd (encProd (encFixedBytes 12) (encFixedBytes 16)) (encFixedBytes 16))
        (encFixedBytes 16))
      (encProd (encFixedBytes 16) (encFixedBytes 32)) := by
    realize_ppt
  have hfin : ComputableInPolyTime
      (fun p : ((FixedBytes 12 × FixedBytes 16) × FixedBytes 16) × FixedBytes 16 =>
        encProd (encFixedBytes 16) (encFixedBytes 32) (p.1.1.2, Fin.append p.1.2 p.2))
      (encProd (encProd (encProd (encFixedBytes 12) (encFixedBytes 16)) (encFixedBytes 16))
        (encFixedBytes 16)) encBits :=
    hpair.of_enc_eq fun _ => rfl
  exact (isOraclePPTOn_queryJoin16 0 1).bind_with
    (((isOraclePPTOn_queryJoin16 2 3).preprocess (by realize_ppt)).bind_with
      (((isOraclePPTOn_queryJoin16 4 5).preprocess (by realize_ppt)).bind_with hfin.isOraclePPTOn))

private theorem isOraclePPTOn_fixed12WordSimulate {α : Type} {input : α ↪ List Bool}
    {body : FixedBytes 12 → FunctionOracleComp Unit (List Bool)}
    {handler : Unit × List Bool → FunctionOracleComp Unit (List Bool)}
    {A : α → FunctionOracleComp Unit Bool}
    (hbody : IsOraclePPTOn (Operation := Unit) (encFixedBytes 12) encBits body)
    (hhandler : ∀ req, handler req = match decFixedBytes 12 req.2 with
      | some nonce => body nonce
      | none => pure [])
    (hA : IsOraclePPTOn input encBool A) :
    IsOraclePPTOn input encBool (fun a => ProbOracleComp.simulate handler (A a)) := by
  have hh : IsOraclePPTOn (encStatelessHandlerCall input (encFinEnum Unit)) encBits
      (fun p : α × (Unit × List Bool) => handler p.2) := by
    have hite : IsOraclePPTOn (encStatelessHandlerCall input (encFinEnum Unit)) encBits
        (fun p : α × (Unit × List Bool) =>
          if (decFixedBytes 12 p.2.2).isSome then
            body ((decFixedBytes 12 p.2.2).getD 0)
          else pure []) := by
      have _ := hbody
      have _ := ComputableInPolyTime.decFixedBytes 12
      realize_ppt [encStatelessHandlerCall]
    refine hite.congr fun p ExtState oracle ext => ?_
    refine congrArg (fun prog => ProbOracleComp.runWith oracle prog ext) ?_
    rw [hhandler]
    cases decFixedBytes 12 p.2.2 <;> rfl
  exact hA.isOraclePPTOn_simulate (handler := fun _ req => handler req)
    (ComputableInPolyTime.id' (encIn := input)) hh

/-- **Strict oracle-PPT certificate for `gcmSivKdf128ToBlockCipherWord`** (certifying
`gcmSivKdf128ToBlockCipher`): preserves `IsOraclePPTOn` for every input encoding. -/
theorem isOraclePPTOn_gcmSivKdf128ToBlockCipherWord {α : Type} {input : α ↪ List Bool}
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn input encBool A) :
    IsOraclePPTOn input encBool (fun a => gcmSivKdf128ToBlockCipherWord (A a)) := by
  simpa only [← gcmSivKdf128ToBlockCipherWord_eq_simulate] using
    isOraclePPTOn_fixed12WordSimulate (handler := gcmSivKdf128WordHandler)
      isOraclePPTOn_gcmSivKdf128WordBody
      (fun ⟨(), w⟩ => by simp only [gcmSivKdf128WordHandler]; cases decFixedBytes 12 w <;> rfl) hA

/-- **Strict oracle-PPT certificate for `gcmSivKdf256ToBlockCipherWord`** (certifying
`gcmSivKdf256ToBlockCipher`): preserves `IsOraclePPTOn` for every input encoding. -/
theorem isOraclePPTOn_gcmSivKdf256ToBlockCipherWord {α : Type} {input : α ↪ List Bool}
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn input encBool A) :
    IsOraclePPTOn input encBool (fun a => gcmSivKdf256ToBlockCipherWord (A a)) := by
  simpa only [← gcmSivKdf256ToBlockCipherWord_eq_simulate] using
    isOraclePPTOn_fixed12WordSimulate (handler := gcmSivKdf256WordHandler)
      isOraclePPTOn_gcmSivKdf256WordBody
      (fun ⟨(), w⟩ => by simp only [gcmSivKdf256WordHandler]; cases decFixedBytes 12 w <;> rfl) hA

end KdfEfficiency

/-! ### 3. Shared two-channel MRAE word-handler infrastructure -/

section SharedMRAEWordEngine

private abbrev MRAEWordState := MRAEState (List Bool) (List Bool) (List Bool) (List Bool)
private abbrev MRAEWordEnc := EncQuery (List Bool) (List Bool) (List Bool)
private abbrev MRAEWordDec := Forgery (List Bool) (List Bool) (List Bool)

private theorem computableInPolyTime_decodeEncQuery :
    ComputableInPolyTime decodeEncQuery encBits
      (encOption (encEncQuery encBits encBits encBits)) := by
  have h : decodeEncQuery = fun word =>
      let w₀ := undelimit word
      let rest := dropDelimited word
      let ad := undelimit rest
      let nonce := dropDelimited rest
      if delimit w₀ ++ delimit ad ++ nonce == word then some ⟨w₀, ad, nonce⟩ else none :=
    funext decodeEncQuery_eq_ite
  rw [h]
  realize_ppt

private theorem computableInPolyTime_decodeDecQuery :
    ComputableInPolyTime decodeDecQuery encBits
      (encOption (encForgery encBits encBits encBits)) := by
  have h : decodeDecQuery = fun word =>
      let w₀ := undelimit word
      let rest := dropDelimited word
      let ad := undelimit rest
      let nonce := dropDelimited rest
      if delimit w₀ ++ delimit ad ++ nonce == word then some ⟨w₀, ad, nonce⟩ else none :=
    funext decodeDecQuery_eq_ite
  rw [h]
  realize_ppt

private def mraeResourceBound (ctCap decCap : ℕ → ℕ) (word : List Bool) : ℕ :=
  8 * ctCap (undelimit word).length + 4 * decCap (undelimit word).length + 8 * word.length + 32

private theorem mraeEncStep_bounds (ctCap decCap : ℕ → ℕ) (word ct : List Bool)
    (q : MRAEWordEnc) (st : MRAEWordState)
    (hword : delimit q.msg ++ delimit q.ad ++ q.nonce = word)
    (hct : ct.length ≤ ctCap q.msg.length) :
    True ∧ (encSilentOption encBits (some ct)).length ≤ mraeResourceBound ctCap decCap word ∧
      (encMRAEState ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩).length ≤
        (encMRAEState st).length + mraeResourceBound ctCap decCap word := by
  have hmsg : q.msg = undelimit word := by
    rw [← hword, List.append_assoc, undelimit_delimit_append]
  have hqLen : (encEncQuery encBits encBits encBits q).length = word.length := by
    simpa [encEncQuery_apply, encBits_apply] using congrArg List.length hword
  have hadLen : (delimit q.ad).length + q.nonce.length ≤ word.length := by
    rw [← hword]
    simp
  rw [hmsg] at hct
  refine ⟨trivial, by simp only [mraeResourceBound, encSilentOption_some, encBits_apply,
    List.length_cons]; omega, ?_⟩
  have hfl : (encForgery encBits encBits encBits ⟨ct, q.ad, q.nonce⟩).length ≤
      2 * ctCap (undelimit word).length + 2 + word.length := by
    have hfa : (encForgery encBits encBits encBits ⟨ct, q.ad, q.nonce⟩).length =
        (delimit ct).length + (delimit q.ad).length + q.nonce.length := by
      simp [encForgery_apply, encBits_apply, List.length_append, Nat.add_assoc]
    rw [hfa, length_delimit]
    omega
  enc_len [encMRAEState_apply, mraeResourceBound]

private theorem mraeDecOpt_bounds (ctCap decCap : ℕ → ℕ) (word : List Bool)
    (st : MRAEWordState) (opt : Option (List Bool))
    (hopt : ∀ m, opt = some m → m.length ≤ decCap (undelimit word).length) :
    True ∧ (encSilentOption encBits opt).length ≤ mraeResourceBound ctCap decCap word ∧
      (encMRAEState st).length ≤
        (encMRAEState st).length + mraeResourceBound ctCap decCap word := by
  refine ⟨trivial, ?_, Nat.le_add_right _ _⟩
  cases opt with
  | none => simp [encSilentOption_none]
  | some m =>
    have hm := hopt m rfl
    enc_len [mraeResourceBound]

/-- Shared two-channel MRAE word-handler skeleton dispatching valid encryption queries to `encStep`
and valid decryption queries to `decStep`. -/
private def mraeTwoChannelWordHandler {Op Ctx : Type} (validMsg validNonce : List Bool → Bool)
    (encStep : Ctx → MRAEWordEnc → MRAEWordState →
      FunctionOracleComp Op (List Bool × MRAEWordState))
    (decStep : Ctx → MRAEWordDec → MRAEWordState →
      FunctionOracleComp Op (List Bool × MRAEWordState))
    (ctx : Ctx) (req : Bool × List Bool) (st : MRAEWordState) :
    FunctionOracleComp Op (List Bool × MRAEWordState) :=
  if req.1 then
    match decodeDecQuery req.2 with
    | none => pure ([], st)
    | some q =>
      if st.ok && validNonce q.nonce && decide (q ∉ st.log) then decStep ctx q st
      else pure (encSilentOption encBits none, st)
  else
    match decodeEncQuery req.2 with
    | none => pure ([], st)
    | some q =>
      if st.ok && validMsg q.msg && validNonce q.nonce && decide (q ∉ st.seenQueries) then
        encStep ctx q st
      else pure (encSilentOption encBits none, ⟨false, st.seenQueries, st.log⟩)

private structure MRAETwoChannelCall (Ctx : Type) where
  ctx : Ctx
  ch : Bool
  word : List Bool
  st : MRAEWordState

private enc_structure encMRAETwoChannelCall (Ctx : Type) (encCtx : Ctx ↪ List Bool) :
    MRAETwoChannelCall Ctx where
  ctx : encCtx,
  ch : encBool,
  word : encBits,
  st : encMRAEState

private theorem isOraclePPTOn_mraeTwoChannelWordHandler {Op Ctx : Type} [Finite Op]
    [DecidableEq Op] (encCtx : Ctx ↪ List Bool) (validMsg validNonce : List Bool → Bool)
    (encStep : Ctx → MRAEWordEnc → MRAEWordState →
      FunctionOracleComp Op (List Bool × MRAEWordState))
    (decStep : Ctx → MRAEWordDec → MRAEWordState →
      FunctionOracleComp Op (List Bool × MRAEWordState))
    (hVM : ComputableInPolyTime validMsg encBits encBool)
    (hVN : ComputableInPolyTime validNonce encBits encBool)
    (hEncStep : IsOraclePPTOn (Operation := Op)
      (encProd encCtx (encProd (encEncQuery encBits encBits encBits) encMRAEState))
      (encProd encBits encMRAEState) (fun p => encStep p.1 p.2.1 p.2.2))
    (hDecStep : IsOraclePPTOn (Operation := Op)
      (encProd encCtx (encProd (encForgery encBits encBits encBits) encMRAEState))
      (encProd encBits encMRAEState) (fun p => decStep p.1 p.2.1 p.2.2)) :
    IsOraclePPTOn (Operation := Op) (encHandlerCall encCtx encBool encMRAEState)
      (encProd encBits encMRAEState)
      (fun p => mraeTwoChannelWordHandler validMsg validNonce encStep decStep p.1 p.2.1 p.2.2) := by
  have _ := computableInPolyTime_decodeEncQuery
  have _ := computableInPolyTime_decodeDecQuery
  have hEncArg : ComputableInPolyTime
      (fun c : MRAETwoChannelCall Ctx => (c.ctx, ((decodeEncQuery c.word).getD ⟨[], [], []⟩, c.st)))
      (encMRAETwoChannelCall Ctx encCtx)
      (encProd encCtx (encProd (encEncQuery encBits encBits encBits) encMRAEState)) := by
    realize_ppt
  have _ : IsOraclePPTOn (Operation := Op) (encMRAETwoChannelCall Ctx encCtx)
      (encProd encBits encMRAEState)
      (fun c : MRAETwoChannelCall Ctx =>
        encStep c.ctx ((decodeEncQuery c.word).getD ⟨[], [], []⟩) c.st) :=
    hEncStep.preprocess hEncArg
  have hDecArg : ComputableInPolyTime
      (fun c : MRAETwoChannelCall Ctx => (c.ctx, ((decodeDecQuery c.word).getD ⟨[], [], []⟩, c.st)))
      (encMRAETwoChannelCall Ctx encCtx)
      (encProd encCtx (encProd (encForgery encBits encBits encBits) encMRAEState)) := by
    realize_ppt
  have _ : IsOraclePPTOn (Operation := Op) (encMRAETwoChannelCall Ctx encCtx)
      (encProd encBits encMRAEState)
      (fun c : MRAETwoChannelCall Ctx =>
        decStep c.ctx ((decodeDecQuery c.word).getD ⟨[], [], []⟩) c.st) :=
    hDecStep.preprocess hDecArg
  have hcall : IsOraclePPTOn (Operation := Op) (encMRAETwoChannelCall Ctx encCtx)
      (encProd encBits encMRAEState)
      (fun c : MRAETwoChannelCall Ctx =>
        if c.ch then
          if (decodeDecQuery c.word).isSome then
            let q := (decodeDecQuery c.word).getD ⟨[], [], []⟩
            if c.st.ok && validNonce q.nonce && decide (q ∉ c.st.log) then decStep c.ctx q c.st
            else pure (encSilentOption encBits none, c.st)
          else pure ([], c.st)
        else
          if (decodeEncQuery c.word).isSome then
            let q := (decodeEncQuery c.word).getD ⟨[], [], []⟩
            if c.st.ok && validMsg q.msg && validNonce q.nonce &&
                decide (q ∉ c.st.seenQueries) then
              encStep c.ctx q c.st
            else pure (encSilentOption encBits none, ⟨false, c.st.seenQueries, c.st.log⟩)
          else pure ([], c.st)) := by
    realize_ppt
  have hprep := hcall.preprocess
    (input := encHandlerCall encCtx encBool encMRAEState)
    (prepare := fun p : Ctx × (Bool × List Bool) × MRAEWordState => ⟨p.1, p.2.1.1, p.2.1.2, p.2.2⟩)
    (by realize_ppt [encHandlerCall])
  refine hprep.congr fun p ExtState oracle ext => ?_
  refine congrArg (fun prog => ProbOracleComp.runWith oracle prog ext) ?_
  simp only [mraeTwoChannelWordHandler]
  cases p.2.1.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases decodeEncQuery p.2.1.2 <;> rfl
  · simp only [↓reduceIte]
    cases decodeDecQuery p.2.1.2 <;> rfl

private theorem mraeTwoChannelWordHandler_preserve {Op Ctx : Type}
    (validMsg validNonce : List Bool → Bool)
    (encStep : Ctx → MRAEWordEnc → MRAEWordState →
      FunctionOracleComp Op (List Bool × MRAEWordState))
    (decStep : Ctx → MRAEWordDec → MRAEWordState →
      FunctionOracleComp Op (List Bool × MRAEWordState))
    (ctCap decCap : ℕ → ℕ) (ctx : Ctx) (req : Bool × List Bool) (st : MRAEWordState)
    (result : List Bool × MRAEWordState)
    (hEncPres : ∀ q, delimit q.msg ++ delimit q.ad ++ q.nonce = req.2 →
      result ∈ OracleComp.support (encStep ctx q st) →
      True ∧ result.1.length ≤ mraeResourceBound ctCap decCap req.2 ∧
        (encMRAEState result.2).length ≤
          (encMRAEState st).length + mraeResourceBound ctCap decCap req.2)
    (hDecPres : ∀ q, delimit q.ct ++ delimit q.ad ++ q.nonce = req.2 →
      result ∈ OracleComp.support (decStep ctx q st) →
      True ∧ result.1.length ≤ mraeResourceBound ctCap decCap req.2 ∧
        (encMRAEState result.2).length ≤
          (encMRAEState st).length + mraeResourceBound ctCap decCap req.2)
    (hresult : result ∈ OracleComp.support
      (mraeTwoChannelWordHandler validMsg validNonce encStep decStep ctx req st)) :
    True ∧ result.1.length ≤ mraeResourceBound ctCap decCap req.2 ∧
      (encMRAEState result.2).length ≤
        (encMRAEState st).length + mraeResourceBound ctCap decCap req.2 := by
  rcases req with ⟨ch, word⟩
  unfold mraeTwoChannelWordHandler at hresult
  cases ch
  · simp only [Bool.false_eq_true, ↓reduceIte] at hresult
    cases hd : decodeEncQuery word with
    | none =>
      supp_cases hresult [hd]
      exact ⟨trivial, by simp, Nat.le_add_right _ _⟩
    | some q =>
      simp only [hd] at hresult
      split_ifs at hresult
      · exact hEncPres q
          (by simpa [encEncQuery_apply, encBits_apply] using
            (decodeEncQuery_eq_some_iff word q).mp hd)
          hresult
      · supp_cases hresult
        exact ⟨trivial, by simp [encSilentOption_none],
          by enc_len [encMRAEState_apply, mraeResourceBound]⟩
  · simp only [↓reduceIte] at hresult
    cases hd : decodeDecQuery word with
    | none =>
      supp_cases hresult [hd]
      exact ⟨trivial, by simp, Nat.le_add_right _ _⟩
    | some q =>
      simp only [hd] at hresult
      split_ifs at hresult
      · exact hDecPres q
          (by simpa [encForgery_apply, encBits_apply] using
            (decodeDecQuery_eq_some_iff word q).mp hd)
          hresult
      · supp_cases hresult
        exact ⟨trivial, by simp [encSilentOption_none], Nat.le_add_right _ _⟩

private theorem runWith_mraeTwoChannel_eq {Op ι : Type} {spec : ι → Type} {Ctx : Type}
    (codec : OracleCodec Op ι spec) (replyCap : ι → ℕ)
    (decodeReply : (i : ι) → List Bool → spec i)
    (validMsg validNonce : List Bool → Bool)
    (handler : (q : MRAEWordEnc ⊕ MRAEWordDec) → StateT MRAEWordState (ProbOracleComp spec)
      (Sum.elim (fun _ => Option (List Bool)) (fun _ => Option (List Bool)) q))
    (encStep : Ctx → MRAEWordEnc → MRAEWordState →
      FunctionOracleComp Op (List Bool × MRAEWordState))
    (decStep : Ctx → MRAEWordDec → MRAEWordState →
      FunctionOracleComp Op (List Bool × MRAEWordState))
    (ctx : Ctx) (A : FunctionOracleComp Bool Bool)
    (ExtState : Type) (oracle : Op × List Bool → StateT ExtState PMF (List Bool)) (ext : ExtState)
    (hEncOk : ∀ q st e,
      (st.ok && validMsg q.msg && validNonce q.nonce && decide (q ∉ st.seenQueries)) = true →
      (ProbOracleComp.runWith
          (fun i => ProbOracleComp.runWith oracle (codec.queryWord replyCap decodeReply i))
          (handler (Sum.inl q) st) e).map
          (fun x => (encSilentOption encBits x.1.1, x.1.2, x.2)) =
        (ProbOracleComp.runWith oracle (encStep ctx q st) e).map
          (fun x => (x.1.1, x.1.2, x.2)))
    (hEncFail : ∀ q st,
      (st.ok && validMsg q.msg && validNonce q.nonce && decide (q ∉ st.seenQueries)) ≠ true →
      handler (Sum.inl q) st = pure (none, ⟨false, st.seenQueries, st.log⟩))
    (hDecOk : ∀ q st e,
      (st.ok && validNonce q.nonce && decide (q ∉ st.log)) = true →
      (ProbOracleComp.runWith
          (fun i => ProbOracleComp.runWith oracle (codec.queryWord replyCap decodeReply i))
          (handler (Sum.inr q) st) e).map
          (fun x => (encSilentOption encBits x.1.1, x.1.2, x.2)) =
        (ProbOracleComp.runWith oracle (decStep ctx q st) e).map
          (fun x => (x.1.1, x.1.2, x.2)))
    (hDecFail : ∀ q st,
      (st.ok && validNonce q.nonce && decide (q ∉ st.log)) ≠ true →
      handler (Sum.inr q) st = pure (none, st)) :
    ProbOracleComp.runWith oracle
        (codec.toWord replyCap decodeReply
          (do
            let res ← (OracleComp.interpret
              (OracleComp.sumHandler
                (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) handler)
              (aeadTwoChannelCodec.adapt A)).run ⟨true, [], []⟩
            return (res.2.ok && res.1))) ext =
      ProbOracleComp.runWith oracle
        ((fun res => res.2.ok && res.1) <$>
          ((OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (mraeTwoChannelWordHandler validMsg validNonce encStep decStep ctx))
            A).run ⟨true, [], []⟩)) ext := by
  unfold OracleCodec.toWord OracleCodec.adapt
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_map]
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_simulate]
  rw [PMF.map]
  congr 1
  congr 1
  congr 1
  funext ⟨ch, word⟩ ⟨st, e⟩
  simp only [StateT.run, OracleCodec.functionOracle, aeadTwoChannelCodec, mraeTwoChannelWordHandler]
  cases ch
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hd : decodeEncQuery word with
    | none => simp only [Option.map_none, runWith_norm, pmf_norm]
    | some q =>
      simp only [Option.map_some]
      by_cases hcond : (st.ok && validMsg q.msg && validNonce q.nonce &&
          decide (q ∉ st.seenQueries)) = true
      · simp only [hcond, ↓reduceIte]
        rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
        simp only [PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
        exact hEncOk q st e hcond
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, hEncFail q st hcond]
        simp only [PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
        exact (congrArg (PMF.map _) (ProbOracleComp.runWith_pure _ _ _)).trans <| by
          simp only [runWith_norm, pmf_norm]
          rfl
  · simp only [↓reduceIte]
    cases hd : decodeDecQuery word with
    | none => simp only [Option.map_none, runWith_norm, pmf_norm]
    | some q =>
      simp only [Option.map_some]
      by_cases hcond : (st.ok && validNonce q.nonce && decide (q ∉ st.log)) = true
      · simp only [hcond, ↓reduceIte]
        rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
        simp only [PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
        exact hDecOk q st e hcond
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, hDecFail q st hcond]
        simp only [PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
        exact (congrArg (PMF.map _) (ProbOracleComp.runWith_pure _ _ _)).trans <| by
          simp only [runWith_norm, pmf_norm]
          rfl

end SharedMRAEWordEngine

/-! ### 4. Strict oracle-PPT certificate for `mraeKdfReduction` -/

section MRAEKdfEfficiency

/-- Word-level realization of `mraeKdfReduction` over canonical `aeadTwoChannelCodec` and
`wordKdfCodec` for `List Bool`-carrier ciphers, capping external KDF replies to `keyCap` bits. -/
@[expose]
def mraeKdfReductionWord
    (inner : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validMsg validNonce : List Bool → Bool) (keyCap : ℕ)
    (A : FunctionOracleComp Bool Bool) : FunctionOracleComp Unit Bool :=
  wordKdfCodec.toWord (fun _ => keyCap) (fun _ w => w)
    (mraeKdfReduction inner validMsg validNonce (aeadTwoChannelCodec.adapt A))

private def kdfEncStep {α : Type}
    (inner : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (keyCap : ℕ) (_ : α) (q : MRAEWordEnc) (st : MRAEWordState) :
    FunctionOracleComp Unit (List Bool × MRAEWordState) := do
  let k' ← List.take keyCap <$> ProbOracleComp.query ((), q.nonce)
  let ct := inner.encrypt k' q.msg q.ad q.nonce
  return (true :: ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)

private def kdfDecStep {α : Type}
    (inner : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (keyCap : ℕ) (_ : α) (q : MRAEWordDec) (st : MRAEWordState) :
    FunctionOracleComp Unit (List Bool × MRAEWordState) := do
  let k' ← List.take keyCap <$> ProbOracleComp.query ((), q.nonce)
  return (encSilentOption encBits (inner.decrypt k' q.ct q.ad q.nonce), st)

/-- **Strict oracle-PPT certificate for `mraeKdfReductionWord`** (certifying `mraeKdfReduction` on
`List Bool`-carrier ciphers): preserves `IsOraclePPTOn` whenever `inner.encrypt`, `inner.decrypt`,
`validMsg`, `validNonce`, and output-length caps `ctCap`, `decCap` are polynomial-time computable.
-/
theorem isOraclePPTOn_mraeKdfReductionWord {α : Type} {input : α ↪ List Bool}
    (inner : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validMsg validNonce : List Bool → Bool) (keyCap : ℕ) (ctCap decCap : ℕ → ℕ)
    (hEnc : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (List Bool × List Bool) =>
        inner.encrypt p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encBits encBits) (encProd encBits encBits)) encBits)
    (hDec : ComputableInPolyTime
      (fun p : (List Bool × List Bool) × (List Bool × List Bool) =>
        inner.decrypt p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encBits encBits) (encProd encBits encBits)) (encSilentOption encBits))
    (hVM : ComputableInPolyTime validMsg encBits encBool)
    (hVN : ComputableInPolyTime validNonce encBits encBool)
    (hCtCap : ComputableInPolyTime ctCap encUnary encUnary)
    (hDecCap : ComputableInPolyTime decCap encUnary encUnary)
    (hCtLen : ∀ k m d n, k.length ≤ keyCap → (inner.encrypt k m d n).length ≤ ctCap m.length)
    (hDecLen : ∀ k c d n m, k.length ≤ keyCap → inner.decrypt k c d n = some m →
      m.length ≤ decCap c.length)
    {A : α → FunctionOracleComp Bool Bool} (hA : IsOraclePPTOn input encBool A) :
    IsOraclePPTOn input encBool
      (fun a => mraeKdfReductionWord inner validMsg validNonce keyCap (A a)) := by
  have hEncStep : IsOraclePPTOn (Operation := Unit)
      (encProd input (encProd (encEncQuery encBits encBits encBits) encMRAEState))
      (encProd encBits encMRAEState) (fun p => kdfEncStep inner keyCap p.1 p.2.1 p.2.2) := by
    let EIn := encProd input (encProd (encEncQuery encBits encBits encBits) encMRAEState)
    have hq := IsOraclePPTOn.query_take (Operation := Unit) (input := EIn)
      () (by realize_ppt : ComputableInPolyTime (fun p : α × MRAEWordEnc × MRAEWordState =>
        p.2.1.nonce) EIn encBits) (.const keyCap)
    have _ : ComputableInPolyTime
        (fun p : (α × MRAEWordEnc × MRAEWordState) × List Bool =>
          inner.encrypt p.2 p.1.2.1.msg p.1.2.1.ad p.1.2.1.nonce) (encProd EIn encBits) encBits :=
      hEnc.comp (by realize_ppt : ComputableInPolyTime
        (fun p : (α × MRAEWordEnc × MRAEWordState) × List Bool =>
          ((p.2, p.1.2.1.msg), (p.1.2.1.ad, p.1.2.1.nonce))) (encProd EIn encBits) _)
    exact hq.bind_with
      (by realize_ppt : ComputableInPolyTime _ (encProd EIn encBits) _).isOraclePPTOn
  have hDecStep : IsOraclePPTOn (Operation := Unit)
      (encProd input (encProd (encForgery encBits encBits encBits) encMRAEState))
      (encProd encBits encMRAEState) (fun p => kdfDecStep inner keyCap p.1 p.2.1 p.2.2) := by
    let DIn := encProd input (encProd (encForgery encBits encBits encBits) encMRAEState)
    have hq := IsOraclePPTOn.query_take (Operation := Unit) (input := DIn)
      () (by realize_ppt : ComputableInPolyTime (fun p : α × MRAEWordDec × MRAEWordState =>
        p.2.1.nonce) DIn encBits) (.const keyCap)
    have _ : ComputableInPolyTime
        (fun p : (α × MRAEWordDec × MRAEWordState) × List Bool =>
          encSilentOption encBits (inner.decrypt p.2 p.1.2.1.ct p.1.2.1.ad p.1.2.1.nonce))
        (encProd DIn encBits) encBits :=
      (hDec.comp (by realize_ppt : ComputableInPolyTime
        (fun p : (α × MRAEWordDec × MRAEWordState) × List Bool =>
          ((p.2, p.1.2.1.ct), (p.1.2.1.ad, p.1.2.1.nonce)))
        (encProd DIn encBits) _)).of_enc_eq fun _ => rfl
    exact hq.bind_with
      (by realize_ppt : ComputableInPolyTime _ (encProd DIn encBits) _).isOraclePPTOn
  have hhandler := isOraclePPTOn_mraeTwoChannelWordHandler input validMsg validNonce
    (kdfEncStep inner keyCap) (kdfDecStep inner keyCap) hVM hVN hEncStep hDecStep
  have hrun := hA.run_interpret_preprocess_open (prepare := id)
    (initial := fun _ => (⟨true, [], []⟩ : MRAEWordState))
    (resources := fun _ => mraeResourceBound ctCap decCap)
    (ComputableInPolyTime.id' (encIn := input)) hhandler (.const _)
    (fun _ _ => True) (fun _ => trivial) (by realize_ppt [mraeResourceBound])
    (fun a req st _ result hresult =>
      mraeTwoChannelWordHandler_preserve validMsg validNonce (kdfEncStep inner keyCap)
        (kdfDecStep inner keyCap) ctCap decCap a req st result
        (fun q hword hsup => by
          supp_cases hsup [kdfEncStep] with ⟨_, ⟨raw, _, rfl⟩, rfl⟩
          exact mraeEncStep_bounds ctCap decCap req.2 _ q st hword
            (hCtLen _ _ _ _ (List.length_take_le _ _)))
        (fun q hword hsup => by
          supp_cases hsup [kdfDecStep] with ⟨_, ⟨raw, _, rfl⟩, rfl⟩
          have hctw : q.ct = undelimit req.2 := by
            rw [← hword, List.append_assoc, undelimit_delimit_append]
          exact mraeDecOpt_bounds ctCap decCap req.2 st _ fun m hm =>
            hctw ▸ hDecLen _ _ _ _ m (List.length_take_le _ _) hm)
        hresult)
  refine (hrun.map (by realize_ppt : ComputableInPolyTime
      (fun res : Bool × MRAEWordState => res.2.ok && res.1)
      (encProd encBool encMRAEState) encBool)).congr fun a ExtState oracle ext => ?_
  exact (runWith_mraeTwoChannel_eq wordKdfCodec (fun _ => keyCap) (fun _ w => w)
    validMsg validNonce (mraeKdfHandler inner validMsg validNonce)
    (kdfEncStep inner keyCap) (kdfDecStep inner keyCap) a (A a) ExtState oracle ext
    (fun q st e hcond => by
      simp only [mraeKdfHandler, hcond, ↓reduceIte, OracleCodec.queryWord, wordKdfCodec,
        kdfEncStep, runWith_norm, pmf_norm]
      rfl)
    (fun q st hcond => ite_eq_right hcond)
    (fun q st e hcond => by
      simp only [mraeKdfHandler, hcond, ↓reduceIte, OracleCodec.queryWord, wordKdfCodec,
        kdfDecStep, runWith_norm, pmf_norm]
      rfl)
    (fun q st hcond => ite_eq_right hcond)).symm

end MRAEKdfEfficiency

/-! ### 5. Strict oracle-PPT certificate for `mraeSingleNonceHybrid` -/

section SingleNonceHybridEfficiency

/-- Word-level realization of `mraeSingleNonceHybrid` over canonical `aeadTwoChannelCodec` for
`List Bool`-carrier ciphers. -/
@[expose]
noncomputable def mraeSingleNonceHybridWord {u : ℕ} {K' : Type} [Fintype K'] [Nonempty K']
    (inner : NonceCipher K' (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleCt : List Bool → ProbComp (List Bool))
    (validMsg validNonce : List Bool → Bool) (nonces : Fin u ↪ List Bool) (j : Fin u)
    (ctCap decCap : ℕ → ℕ) (A : FunctionOracleComp Bool Bool) :
    FunctionOracleComp Bool Bool :=
  aeadTwoChannelCodec.toWord
    (Sum.elim (fun q => ctCap q.msg.length + 1) (fun q => decCap q.ct.length + 1))
    (fun q w => match q with | .inl _ => decSilentOptionBits w | .inr _ => decSilentOptionBits w)
    (mraeSingleNonceHybrid inner sampleCt validMsg validNonce nonces j
      (aeadTwoChannelCodec.adapt A))

/-- Sampling a uniform `u`-tuple `Fin u → K'` is PPT under `encFinFun u encK'` whenever a single
uniform key sample from `K'` is PPT. -/
theorem isPPTOn_uniformFinFun {u : ℕ} {K' : Type} [Fintype K'] [Nonempty K']
    (encK' : K' ↪ List Bool) (sampleKey' : ProbComp K')
    (hsample : IsPPTOn encUnit encK' fun _ => sampleKey')
    (hunif : ProbComp.eval sampleKey' = PMF.uniformOfFintype K') :
    IsPPTOn encUnit (encFinFun u encK') (fun _ : Unit => ProbComp.uniform (Fin u → K')) := by
  let defaultK : K' := Classical.arbitrary K'
  have hrep : IsPPTOn encUnit (encList encK') (fun _ : Unit => OracleComp.replicate u sampleKey') :=
    hsample.replicate (.const u)
  have hproj : ComputableInPolyTime
      (fun xs : List K' => fun i : Fin u => xs.getD i.val defaultK)
      (encList encK') (encFinFun u encK') := by
    have hstep : ∀ (n : ℕ) (f : Fin n → List K' → K'),
        (∀ i, ComputableInPolyTime (f i) (encList encK') encK') →
        ComputableInPolyTime (fun xs => List.ofFn (fun i => f i xs))
          (encList encK') (encList encK') := by
      intro n
      induction n with
      | zero => intro f _; simpa using (ComputableInPolyTime.const ([] : List K'))
      | succ n ih =>
        intro f hf
        have _ := hf 0
        have _ := ih (fun i => f i.succ) (fun i => hf i.succ)
        simpa only [List.ofFn_succ] using (by realize_ppt : ComputableInPolyTime
          (fun xs => f 0 xs :: List.ofFn (fun i : Fin n => f i.succ xs))
          (encList encK') (encList encK'))
    exact (hstep u (fun i xs => xs.getD i.val defaultK) (fun i => by realize_ppt)).of_enc_eq
      fun _ => rfl
  refine (hrep.map hproj).congr fun _ => ?_
  rw [ProbComp.eval_uniform, ProbComp.eval_map, ProbComp.eval_replicate_iid, hunif,
    Probability.PMF.iid_uniformOfFintype, PMF.map_comp]
  have hid : ((fun xs : List K' => fun i : Fin u => xs.getD i.val defaultK) ∘ List.ofFn) = id :=
    funext fun f => funext fun i => by simp [List.getD_eq_getElem?_getD, i.isLt]
  rw [hid, PMF.map_id]

private theorem computableInPolyTime_nonceIdx {u : ℕ} (nonces : Fin u ↪ List Bool) :
    ComputableInPolyTime (nonceIdx nonces) encBits (encSilentOption (encFinEnum (Fin u))) := by
  have hstep : ∀ (ls : List (Fin u)),
      ComputableInPolyTime (fun w : List Bool => ls.find? fun i => decide (nonces i = w))
        encBits (encSilentOption (encFinEnum (Fin u))) := by
    intro ls
    induction ls with
    | nil => exact ComputableInPolyTime.const none
    | cons a tl ih =>
      refine (by realize_ppt : ComputableInPolyTime
        (fun w : List Bool => if nonces a == w then some a else
          tl.find? fun i => decide (nonces i = w))
        encBits (encSilentOption (encFinEnum (Fin u)))).of_enc_eq fun w => ?_
      simp only [List.find?_cons]
      by_cases h : nonces a = w <;> simp [h]
  exact hstep (List.finRange u)

private theorem computableInPolyTime_finFunLookup {u : ℕ} {K' : Type}
    (encK' : K' ↪ List Bool) (defaultK : K') :
    ComputableInPolyTime (fun p : (Fin u → K') × Fin u => p.1 p.2)
      (encProd (encFinFun u encK') (encFinEnum (Fin u))) encK' := by
  have _ : ComputableInPolyTime (fun keys : Fin u → K' => List.ofFn keys)
      (encFinFun u encK') (encList encK') :=
    (ComputableInPolyTime.id' (encIn := encFinFun u encK')).of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun i : Fin u => i.val) (encFinEnum (Fin u)) encUnary := by
    realize_ppt
  refine (by realize_ppt : ComputableInPolyTime
    (fun p : (Fin u → K') × Fin u => (List.ofFn p.1).getD p.2.val defaultK)
    (encProd (encFinFun u encK') (encFinEnum (Fin u))) encK').of_enc_eq fun ⟨keys, i⟩ => ?_
  simp [List.getD_eq_getElem?_getD, i.isLt]

private theorem computableInPolyTime_decSilentOptionBits :
    ComputableInPolyTime decSilentOptionBits encBits (encSilentOption encBits) := by
  refine (by realize_ppt : ComputableInPolyTime
    (fun w : List Bool => if w.isEmpty then none else some w.tail)
    encBits (encSilentOption encBits)).of_enc_eq fun w => ?_
  cases w <;> rfl

private def hybridEncStep {u : ℕ} {α K' : Type}
    (inner : NonceCipher K' (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleCt : List Bool → ProbComp (List Bool)) (nonces : Fin u ↪ List Bool) (j : Fin u)
    (ctCap : ℕ → ℕ) (ctx : α × (Fin u → K')) (q : MRAEWordEnc) (st : MRAEWordState) :
    FunctionOracleComp Bool (List Bool × MRAEWordState) :=
  if (nonceIdx nonces q.nonce).isSome then
    let i := (nonceIdx nonces q.nonce).getD j
    if i.val < j.val then do
      let ct ← ProbOracleComp.sample (sampleCt q.msg)
      return (true :: ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
    else if i = j then do
      let raw ← List.take (ctCap q.msg.length + 1) <$>
        ProbOracleComp.query (false, encEncQuery encBits encBits encBits q)
      return (if (decSilentOptionBits raw).isSome then
        let ct := (decSilentOptionBits raw).getD []
        (true :: ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
      else ([], ⟨false, st.seenQueries, st.log⟩))
    else
      let ct := inner.encrypt (ctx.2 i) q.msg q.ad q.nonce
      pure (true :: ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
  else pure ([], ⟨false, st.seenQueries, st.log⟩)

private def hybridDecStep {u : ℕ} {α K' : Type}
    (inner : NonceCipher K' (List Bool) (List Bool) (List Bool) (List Bool))
    (nonces : Fin u ↪ List Bool) (j : Fin u) (decCap : ℕ → ℕ)
    (ctx : α × (Fin u → K')) (q : MRAEWordDec) (st : MRAEWordState) :
    FunctionOracleComp Bool (List Bool × MRAEWordState) :=
  if (nonceIdx nonces q.nonce).isSome then
    let i := (nonceIdx nonces q.nonce).getD j
    if i.val < j.val then pure ([], st)
    else if i = j then do
      let raw ← List.take (decCap q.ct.length + 1) <$>
        ProbOracleComp.query (true, encForgery encBits encBits encBits q)
      return (encSilentOption encBits (decSilentOptionBits raw), st)
    else pure (encSilentOption encBits (inner.decrypt (ctx.2 i) q.ct q.ad q.nonce), st)
  else pure ([], st)

private theorem isOraclePPTOn_hybridEncStep {u : ℕ} {α K' : Type}
    (input : α ↪ List Bool) (encK' : K' ↪ List Bool) (defaultK : K')
    (inner : NonceCipher K' (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleCt : List Bool → ProbComp (List Bool)) (nonces : Fin u ↪ List Bool) (j : Fin u)
    (ctCap : ℕ → ℕ)
    (hEnc : ComputableInPolyTime
      (fun p : (K' × List Bool) × (List Bool × List Bool) =>
        inner.encrypt p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encK' encBits) (encProd encBits encBits)) encBits)
    (hSampleCt : IsPPTOn encBits encBits sampleCt)
    (hCtCap : ComputableInPolyTime ctCap encUnary encUnary) :
    IsOraclePPTOn (Operation := Bool)
      (encProd (encProd input (encFinFun u encK'))
        (encProd (encEncQuery encBits encBits encBits) encMRAEState))
      (encProd encBits encMRAEState)
      (fun p => hybridEncStep inner sampleCt nonces j ctCap p.1 p.2.1 p.2.2) := by
  let EIn := encProd (encProd input (encFinFun u encK'))
    (encProd (encEncQuery encBits encBits encBits) encMRAEState)
  have _ := computableInPolyTime_nonceIdx nonces
  have _ := computableInPolyTime_decSilentOptionBits
  have _ : ComputableInPolyTime (fun i : Fin u => i.val) (encFinEnum (Fin u)) encUnary := by
    realize_ppt
  have _ : IsOraclePPTOn (Operation := Bool) EIn (encProd encBits encMRAEState)
      (fun p => do
        let ct ← ProbOracleComp.sample (sampleCt p.2.1.msg)
        return (true :: ct,
          ⟨true, p.2.1 :: p.2.2.seenQueries, ⟨ct, p.2.1.ad, p.2.1.nonce⟩ :: p.2.2.log⟩)) :=
    ((hSampleCt.preprocess (by realize_ppt)).isOraclePPTOn (Operation := Bool)).bind_with
      (by realize_ppt : ComputableInPolyTime _ (encProd EIn encBits) _).isOraclePPTOn
  have _ : IsOraclePPTOn (Operation := Bool) EIn (encProd encBits encMRAEState)
      (fun p => do
        let raw ← List.take (ctCap p.2.1.msg.length + 1) <$>
          ProbOracleComp.query (false, encEncQuery encBits encBits encBits p.2.1)
        return (if (decSilentOptionBits raw).isSome then
          let ct := (decSilentOptionBits raw).getD []
          (true :: ct,
            ⟨true, p.2.1 :: p.2.2.seenQueries, ⟨ct, p.2.1.ad, p.2.1.nonce⟩ :: p.2.2.log⟩)
        else ([], ⟨false, p.2.2.seenQueries, p.2.2.log⟩))) :=
    (IsOraclePPTOn.query_take (Operation := Bool) (input := EIn) false
      (by realize_ppt) (by realize_ppt)).bind_with
      (by realize_ppt : ComputableInPolyTime _ (encProd EIn encBits) _).isOraclePPTOn
  have _ : ComputableInPolyTime
      (fun p : (α × (Fin u → K')) × MRAEWordEnc × MRAEWordState =>
        p.1.2 ((nonceIdx nonces p.2.1.nonce).getD j)) EIn encK' :=
    (computableInPolyTime_finFunLookup (u := u) encK' defaultK).comp
      (by realize_ppt : ComputableInPolyTime
        (fun p : (α × (Fin u → K')) × MRAEWordEnc × MRAEWordState =>
          (p.1.2, (nonceIdx nonces p.2.1.nonce).getD j)) EIn _)
  have _ : ComputableInPolyTime
      (fun p : (α × (Fin u → K')) × MRAEWordEnc × MRAEWordState =>
        inner.encrypt (p.1.2 ((nonceIdx nonces p.2.1.nonce).getD j)) p.2.1.msg p.2.1.ad
          p.2.1.nonce) EIn encBits :=
    hEnc.comp (by realize_ppt : ComputableInPolyTime
      (fun p : (α × (Fin u → K')) × MRAEWordEnc × MRAEWordState =>
        ((p.1.2 ((nonceIdx nonces p.2.1.nonce).getD j), p.2.1.msg), (p.2.1.ad, p.2.1.nonce)))
      EIn _)
  unfold hybridEncStep
  realize_ppt

private theorem isOraclePPTOn_hybridDecStep {u : ℕ} {α K' : Type}
    (input : α ↪ List Bool) (encK' : K' ↪ List Bool) (defaultK : K')
    (inner : NonceCipher K' (List Bool) (List Bool) (List Bool) (List Bool))
    (nonces : Fin u ↪ List Bool) (j : Fin u) (decCap : ℕ → ℕ)
    (hDec : ComputableInPolyTime
      (fun p : (K' × List Bool) × (List Bool × List Bool) =>
        inner.decrypt p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encK' encBits) (encProd encBits encBits)) (encSilentOption encBits))
    (hDecCap : ComputableInPolyTime decCap encUnary encUnary) :
    IsOraclePPTOn (Operation := Bool)
      (encProd (encProd input (encFinFun u encK'))
        (encProd (encForgery encBits encBits encBits) encMRAEState))
      (encProd encBits encMRAEState)
      (fun p => hybridDecStep inner nonces j decCap p.1 p.2.1 p.2.2) := by
  let DIn := encProd (encProd input (encFinFun u encK'))
    (encProd (encForgery encBits encBits encBits) encMRAEState)
  have _ := computableInPolyTime_nonceIdx nonces
  have _ := computableInPolyTime_decSilentOptionBits
  have _ : ComputableInPolyTime (fun i : Fin u => i.val) (encFinEnum (Fin u)) encUnary := by
    realize_ppt
  have _ : IsOraclePPTOn (Operation := Bool) DIn (encProd encBits encMRAEState)
      (fun p => do
        let raw ← List.take (decCap p.2.1.ct.length + 1) <$>
          ProbOracleComp.query (true, encForgery encBits encBits encBits p.2.1)
        return (encSilentOption encBits (decSilentOptionBits raw), p.2.2)) := by
    have _ : ComputableInPolyTime
        (fun p : ((α × (Fin u → K')) × MRAEWordDec × MRAEWordState) × List Bool =>
          encSilentOption encBits (decSilentOptionBits p.2)) (encProd DIn encBits) encBits :=
      (by realize_ppt : ComputableInPolyTime (fun p : _ × List Bool => decSilentOptionBits p.2)
        (encProd DIn encBits) (encSilentOption encBits)).of_enc_eq fun _ => rfl
    exact (IsOraclePPTOn.query_take (Operation := Bool) (input := DIn) true
      (by realize_ppt) (by realize_ppt)).bind_with
      (by realize_ppt : ComputableInPolyTime _ (encProd DIn encBits) _).isOraclePPTOn
  have _ : ComputableInPolyTime
      (fun p : (α × (Fin u → K')) × MRAEWordDec × MRAEWordState =>
        p.1.2 ((nonceIdx nonces p.2.1.nonce).getD j)) DIn encK' :=
    (computableInPolyTime_finFunLookup (u := u) encK' defaultK).comp
      (by realize_ppt : ComputableInPolyTime
        (fun p : (α × (Fin u → K')) × MRAEWordDec × MRAEWordState =>
          (p.1.2, (nonceIdx nonces p.2.1.nonce).getD j)) DIn _)
  have _ : ComputableInPolyTime
      (fun p : (α × (Fin u → K')) × MRAEWordDec × MRAEWordState =>
        encSilentOption encBits
          (inner.decrypt (p.1.2 ((nonceIdx nonces p.2.1.nonce).getD j)) p.2.1.ct p.2.1.ad
            p.2.1.nonce)) DIn encBits :=
    (hDec.comp (by realize_ppt : ComputableInPolyTime
      (fun p : (α × (Fin u → K')) × MRAEWordDec × MRAEWordState =>
        ((p.1.2 ((nonceIdx nonces p.2.1.nonce).getD j), p.2.1.ct), (p.2.1.ad, p.2.1.nonce)))
      DIn _)).of_enc_eq fun _ => rfl
  unfold hybridDecStep
  realize_ppt

/-- **Strict oracle-PPT certificate for `mraeSingleNonceHybridWord`** (certifying
`mraeSingleNonceHybrid` on `List Bool`-carrier ciphers): preserves `IsOraclePPTOn` whenever keys
can be sampled uniformly in PPT and `inner.encrypt`, `inner.decrypt`, `sampleCt`, `validMsg`,
`validNonce`, and output caps `ctCap`, `decCap` are polynomial-time computable. -/
theorem isOraclePPTOn_mraeSingleNonceHybridWord {u : ℕ} {K' : Type} [Fintype K'] [Nonempty K']
    {α : Type} (encK' : K' ↪ List Bool) (sampleKey' : ProbComp K')
    (hsampleKey : IsPPTOn encUnit encK' fun _ => sampleKey')
    (hunifKey : ProbComp.eval sampleKey' = PMF.uniformOfFintype K')
    {input : α ↪ List Bool}
    (inner : NonceCipher K' (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleCt : List Bool → ProbComp (List Bool))
    (validMsg validNonce : List Bool → Bool) (nonces : Fin u ↪ List Bool) (j : Fin u)
    (ctCap decCap : ℕ → ℕ)
    (hEnc : ComputableInPolyTime
      (fun p : (K' × List Bool) × (List Bool × List Bool) =>
        inner.encrypt p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encK' encBits) (encProd encBits encBits)) encBits)
    (hDec : ComputableInPolyTime
      (fun p : (K' × List Bool) × (List Bool × List Bool) =>
        inner.decrypt p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encK' encBits) (encProd encBits encBits)) (encSilentOption encBits))
    (hSampleCt : IsPPTOn encBits encBits sampleCt)
    (hVM : ComputableInPolyTime validMsg encBits encBool)
    (hVN : ComputableInPolyTime validNonce encBits encBool)
    (hCtCap : ComputableInPolyTime ctCap encUnary encUnary)
    (hDecCap : ComputableInPolyTime decCap encUnary encUnary)
    (hCtLen : ∀ k m d n, (inner.encrypt k m d n).length ≤ ctCap m.length)
    (hSampleCtLen : ∀ m ct, ct ∈ (ProbComp.eval (sampleCt m)).support → ct.length ≤ ctCap m.length)
    (hDecLen : ∀ k c d n m, inner.decrypt k c d n = some m → m.length ≤ decCap c.length)
    {A : α → FunctionOracleComp Bool Bool} (hA : IsOraclePPTOn input encBool A) :
    IsOraclePPTOn input encBool
      (fun a => mraeSingleNonceHybridWord inner sampleCt validMsg validNonce nonces j
        ctCap decCap (A a)) := by
  let defaultK : K' := Classical.arbitrary K'
  let encStep := hybridEncStep (α := α) inner sampleCt nonces j ctCap
  let decStep := hybridDecStep (α := α) inner nonces j decCap
  have hhandler := isOraclePPTOn_mraeTwoChannelWordHandler (encProd input (encFinFun u encK'))
    validMsg validNonce encStep decStep hVM hVN
    (isOraclePPTOn_hybridEncStep input encK' defaultK inner sampleCt nonces j ctCap hEnc
      hSampleCt hCtCap)
    (isOraclePPTOn_hybridDecStep input encK' defaultK inner nonces j decCap hDec hDecCap)
  have hrun := hA.run_interpret_preprocess_open (prepare := Prod.fst)
    (initial := fun _ => (⟨true, [], []⟩ : MRAEWordState))
    (resources := fun _ => mraeResourceBound ctCap decCap)
    (ComputableInPolyTime.fst input (encFinFun u encK')) hhandler (.const _)
    (fun _ _ => True) (fun _ => trivial) (by realize_ppt [mraeResourceBound])
    (fun ⟨a, keys⟩ req st _ result hresult =>
      mraeTwoChannelWordHandler_preserve validMsg validNonce encStep decStep ctCap decCap
        (a, keys) req st result
        (fun q hword hsup => by
          unfold encStep hybridEncStep at hsup
          dsimp only at hsup
          split_ifs at hsup
          · supp_cases hsup with ⟨ct, hctSupp, rfl⟩
            exact mraeEncStep_bounds ctCap decCap req.2 ct q st hword
              (hSampleCtLen q.msg ct (ProbOracleComp.support_sample (sampleCt q.msg) ▸ hctSupp))
          · supp_cases hsup with ⟨_, ⟨raw, _, rfl⟩, rfl⟩
            cases hso : decSilentOptionBits (List.take (ctCap q.msg.length + 1) raw) with
            | none =>
              simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
              exact ⟨trivial, by simp, by enc_len [encMRAEState_apply, mraeResourceBound]⟩
            | some ct =>
              simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
              exact mraeEncStep_bounds ctCap decCap req.2 ct q st hword
                (length_le_of_decSilentOptionBits_take hso)
          · supp_cases hsup
            exact mraeEncStep_bounds ctCap decCap req.2 _ q st hword
              (hCtLen _ q.msg q.ad q.nonce)
          · supp_cases hsup
            exact ⟨trivial, by simp, by enc_len [encMRAEState_apply, mraeResourceBound]⟩)
        (fun q hword hsup => by
          unfold decStep hybridDecStep at hsup
          dsimp only at hsup
          have hctw : q.ct = undelimit req.2 := by
            rw [← hword, List.append_assoc, undelimit_delimit_append]
          split_ifs at hsup
          · supp_cases hsup
            exact ⟨trivial, by simp, Nat.le_add_right _ _⟩
          · supp_cases hsup with ⟨_, ⟨raw, _, rfl⟩, rfl⟩
            exact mraeDecOpt_bounds ctCap decCap req.2 st _ fun m hm =>
              hctw ▸ length_le_of_decSilentOptionBits_take hm
          · supp_cases hsup
            exact mraeDecOpt_bounds ctCap decCap req.2 st _ fun m hm =>
              hctw ▸ hDecLen _ q.ct q.ad q.nonce m hm
          · supp_cases hsup
            exact ⟨trivial, by simp, Nat.le_add_right _ _⟩)
        hresult)
  have hkeys : IsPPTOn input (encFinFun u encK') (fun _ : α => ProbComp.uniform (Fin u → K')) :=
    (isPPTOn_uniformFinFun encK' sampleKey' hsampleKey hunifKey).preprocess (.const ())
  refine ((hkeys.isOraclePPTOn (Operation := Bool)).bind_with
    (second := fun a keys => (fun res => res.2.ok && res.1) <$> (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (mraeTwoChannelWordHandler validMsg validNonce encStep decStep (a, keys)))
      (A a)).run ⟨true, [], []⟩)
    (hrun.map (by realize_ppt))).congr fun a ExtState oracle ext => ?_
  unfold mraeSingleNonceHybridWord mraeSingleNonceHybrid
  rw [OracleCodec.toWord, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
    ProbOracleComp.runWith_sample_bind, ProbOracleComp.runWith_sample_bind]
  refine congrArg (PMF.bind (ProbComp.eval (ProbComp.uniform (Fin u → K'))))
    (funext fun keys => (runWith_mraeTwoChannel_eq aeadTwoChannelCodec
      (Sum.elim (fun q => ctCap q.msg.length + 1) (fun q => decCap q.ct.length + 1))
      (fun q w => match q with | .inl _ => decSilentOptionBits w | .inr _ => decSilentOptionBits w)
      validMsg validNonce (mraeSingleNonceHandler inner sampleCt validMsg validNonce nonces j keys)
      encStep decStep (a, keys) (A a) ExtState oracle ext
      (fun q st e hcond => by
        simp only [mraeSingleNonceHandler, hcond, ↓reduceIte, encStep, hybridEncStep]
        cases nonceIdx nonces q.nonce with
        | none => simp [runWith_norm, pmf_norm]
        | some i =>
          simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
          split_ifs
          · simp [runWith_norm, pmf_norm, Function.comp_def]
          · rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
            simp only [OracleCodec.queryWord, Sum.elim_inl, ProbOracleComp.runWith_map,
              ProbOracleComp.runWith_query, runWith_norm, pmf_norm, Function.comp_def, PMF.map]
            refine congrArg (PMF.bind _) (funext fun ⟨raw, e'⟩ => ?_)
            cases decSilentOptionBits (List.take (ctCap q.msg.length + 1) raw) <;>
              simp [runWith_norm, pmf_norm]
          · simp [runWith_norm, pmf_norm])
      (fun q st hcond => ite_eq_right hcond)
      (fun q st e hcond => by
        simp only [mraeSingleNonceHandler, hcond, ↓reduceIte, decStep, hybridDecStep]
        cases nonceIdx nonces q.nonce with
        | none => simp [runWith_norm, pmf_norm]
        | some i =>
          simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
          split_ifs
          · simp [runWith_norm, pmf_norm]
          · rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
            simp [OracleCodec.queryWord, aeadTwoChannelCodec, Sum.elim_inr, runWith_norm, pmf_norm]
          · simp [runWith_norm, pmf_norm])
      (fun q st hcond => ite_eq_right hcond)).symm)

end SingleNonceHybridEfficiency

end Cslib.Crypto.Protocols.AEAD.Committing
