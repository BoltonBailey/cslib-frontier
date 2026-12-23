/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sigma
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Protocols.AEAD.Committing.AESGCMSIVHybrid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict Oracle-PPT Efficiency Witnesses for RFC 8452 AES-GCM-SIV Reductions

This module supplies explicit word-level realizations and strict `IsOraclePPTOn` efficiency
certificates for all four security reductions introduced in `AESGCMSIV.lean` and
`AESGCMSIVHybrid.lean`:

1. `gcmSivKdf128ToBlockCipherWord` (`isOraclePPTOn_gcmSivKdf128ToBlockCipherWord`): strict
   oracle-PPT realization of the fixed-size 4-query AES-128-GCM-SIV KDF reduction
   `gcmSivKdf128ToBlockCipher` over `fixedBytesOracleCodec 16 16` and `gcmSivKdf128Codec`.
2. `gcmSivKdf256ToBlockCipherWord` (`isOraclePPTOn_gcmSivKdf256ToBlockCipherWord`): strict
   oracle-PPT realization of the fixed-size 6-query AES-256-GCM-SIV KDF reduction
   `gcmSivKdf256ToBlockCipher` over `fixedBytesOracleCodec 16 16` and `gcmSivKdf256Codec`.
3. `mraeKdfReductionWord` (`isOraclePPTOn_mraeKdfReductionWord`): strict oracle-PPT realization of
   the generic stateful per-nonce KDF MRAE reduction `mraeKdfReduction` for `List Bool`-carrier
   cipher families parameterized by `a : α` (including growing `keyCap a`, `inner a`, `validMsg a`,
   and `validNonce a`) over `aeadTwoChannelCodec` and `wordKdfCodec`.
4. `mraeSingleNonceHybridWord` (`isOraclePPTOn_mraeSingleNonceHybridWord`): strict oracle-PPT
   realization of the generic `j a`-th single-nonce MRAE hybrid reduction `mraeSingleNonceHybrid`
   for `List Bool`-carrier cipher families parameterized by `a : α` (including growing schedule
   size `u a`, key type `K' a`, `nonces a`, `j a`, `inner a`, `sampleCt a`, `validMsg a`,
   `validNonce a`, `ctCap a`, and `decCap a`) over `aeadTwoChannelCodec`.

## Scope boundary

`isOraclePPTOn_mraeKdfReductionWord` and `isOraclePPTOn_mraeSingleNonceHybridWord` certify the
generic MRAE reductions on word-level (`List Bool`) message/AD/ciphertext/nonce carriers over
`aeadTwoChannelCodec`. Because `mraeSingleNonceHybrid` eagerly samples `Fin (u a) → K' a` and
scans `List.finRange (u a)` per query, `isPPTOn_uniformFinFun` and
`isOraclePPTOn_mraeSingleNonceHybridWord` apply only to **polynomially sized static nonce
schedules** where `u : α → ℕ` is unary polynomial-time (`ComputableInPolyTime u input encUnary`)
and `nonces` and `j` are polynomial-time computable in `a`; exponential nonce spaces (such as all
`2^96` RFC 8452 nonces when `u` scales super-polynomially in the security parameter) require lazy
on-demand per-nonce key sampling instead. Certifying typed byte-array codecs directly against
`gcmSivSingleKeyCipher` (`FixedBytes 12`, `List Byte`, `GCMSIVCiphertext`) alongside single-nonce
SIV MRAE is tracked under `#18414`.

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.Committing.fixedBytesOracleCodec`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivKdf128Codec`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivKdf256Codec`,
  `Cslib.Crypto.Protocols.AEAD.Committing.wordKdfCodec`,
  `Cslib.Crypto.Protocols.AEAD.Committing.decSilentOptionBits`,
  `Cslib.Crypto.Protocols.AEAD.Committing.encMRAEState`,
  `Cslib.Crypto.Protocols.AEAD.Committing.encFinFun`,
  `Cslib.Crypto.Protocols.AEAD.Committing.encWordCipherInput`,
  `Cslib.Crypto.Protocols.AEAD.Committing.encDepCipherInput`,
  `Cslib.Crypto.Protocols.AEAD.Committing.encFinFunSigma`: canonical word codecs and encodings.
* `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivKdf128ToBlockCipherWord`,
  `Cslib.Crypto.Protocols.AEAD.Committing.gcmSivKdf256ToBlockCipherWord`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeKdfReductionWord`,
  `Cslib.Crypto.Protocols.AEAD.Committing.mraeSingleNonceHybridWord`: certified word-level
  realizations of all four reductions.

## Main results

* `Cslib.Crypto.Protocols.AEAD.Committing.isOraclePPTOn_gcmSivKdf128ToBlockCipherWord`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isOraclePPTOn_gcmSivKdf256ToBlockCipherWord`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isOraclePPTOn_mraeKdfReductionWord`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isPPTOn_uniformFinFun`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isOraclePPTOn_mraeSingleNonceHybridWord`: strict
  `IsOraclePPTOn` and `IsPPTOn` certificates for the four reductions.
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
    rw [hw] at hx htk
    cases Option.some.inj hx
    simp only [List.length_cons] at htk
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

/-- Framed encoding of `(a, (k, x), (ad, nonce))` for polynomial-time evaluation of a
parameterized word-level cipher family `(inner a).encrypt` / `(inner a).decrypt`. Layout: framed
`input a`, framed `(k, x)` (`encProd encBits encBits`), then raw `(ad, nonce)`
(`encProd encBits encBits`). -/
abbrev encWordCipherInput {α : Type} (input : α ↪ List Bool) :
    (α × (List Bool × List Bool) × (List Bool × List Bool)) ↪ List Bool :=
  encProd input (encProd (encProd encBits encBits) (encProd encBits encBits))

/-- Framed encoding of `(⟨a, k⟩, (x, ad, nonce))` for polynomial-time evaluation of a parameterized
cipher family `(inner a).encrypt` / `(inner a).decrypt` with dependent key type `K' a`. Layout:
framed `encSigma input encK' ⟨a, k⟩`, framed `x` (`encBits`), framed `ad` (`encBits`), then raw
`nonce` (`encBits`). -/
abbrev encDepCipherInput {α : Type} (input : α ↪ List Bool) {K' : α → Type}
    (encK' : ∀ a, K' a ↪ List Bool) :
    ((Σ a, K' a) × List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd (encSigma input encK') (encProd encBits (encProd encBits encBits))

/-- Framed encoding of `⟨a, keys⟩ : Σ a, Fin (u a) → K' a` as framed `input a` followed by
`encFinFun (u a) (encK' a) keys = encList (encK' a) (List.ofFn keys)`. -/
abbrev encFinFunSigma {α : Type} (input : α ↪ List Bool) (u : α → ℕ) {K' : α → Type}
    (encK' : ∀ a, K' a ↪ List Bool) : (Σ a, Fin (u a) → K' a) ↪ List Bool :=
  encSigma input fun a => encFinFun (u a) (encK' a)

end Codecs

/-! ### 2. Strict oracle-PPT certificates for `gcmSivKdf128ToBlockCipher` & `256` -/

section KdfEfficiency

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

private def fixed12WordHandler (body : FixedBytes 12 → FunctionOracleComp Unit (List Bool))
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  match decFixedBytes 12 req.2 with
  | none => pure []
  | some nonce => body nonce

private theorem gcmSivKdf128ToBlockCipherWord_eq_simulate (A : FunctionOracleComp Unit Bool) :
    gcmSivKdf128ToBlockCipherWord A =
      ProbOracleComp.simulate (fixed12WordHandler gcmSivKdf128WordBody) A := by
  unfold gcmSivKdf128ToBlockCipherWord OracleCodec.toWord OracleCodec.adapt
    gcmSivKdf128ToBlockCipher
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  congr 1
  funext req
  simp only [OracleCodec.functionOracle, gcmSivKdf128Codec, fixed12WordHandler,
    gcmSivKdf128WordBody, queryJoin16, queryHalfBlock]
  cases decFixedBytes 12 req.2 with
  | none => rfl
  | some nonce =>
    simp [ProbOracleComp.simulate_map, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      bind_assoc, bind_pure_comp, Functor.map_map]

private theorem gcmSivKdf256ToBlockCipherWord_eq_simulate (A : FunctionOracleComp Unit Bool) :
    gcmSivKdf256ToBlockCipherWord A =
      ProbOracleComp.simulate (fixed12WordHandler gcmSivKdf256WordBody) A := by
  unfold gcmSivKdf256ToBlockCipherWord OracleCodec.toWord OracleCodec.adapt
    gcmSivKdf256ToBlockCipher
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  congr 1
  funext req
  simp only [OracleCodec.functionOracle, gcmSivKdf256Codec, fixed12WordHandler,
    gcmSivKdf256WordBody, queryJoin16, queryHalfBlock, joinBytes8Four, joinBytes8]
  cases decFixedBytes 12 req.2 with
  | none => rfl
  | some nonce =>
    simp [ProbOracleComp.simulate_map, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      bind_assoc, bind_pure_comp, Functor.map_map]

private theorem isOraclePPTOn_queryHalfBlock (c : Fin 6) :
    IsOraclePPTOn (Operation := Unit) (encFixedBytes 12) (encFixedBytes 8) (queryHalfBlock c) := by
  have _ : ComputableInPolyTime gcmSivHalfBlock (encFixedBytes 16) (encFixedBytes 8) :=
    ComputableInPolyTime.fixedBytes_take' 8 (by decide) (ComputableInPolyTime.of_eq fun _ => rfl)
  realize_ppt [queryHalfBlock, OracleCodec.queryWord, fixedBytesOracleCodec, gcmSivDeriveBlock]

private theorem isOraclePPTOn_queryJoin16 (c0 c1 : Fin 6) :
    IsOraclePPTOn (Operation := Unit) (encFixedBytes 12) (encFixedBytes 16)
      (queryJoin16 c0 c1) := by
  have _ := isOraclePPTOn_queryHalfBlock c0
  have _ := isOraclePPTOn_queryHalfBlock c1
  realize_ppt [queryJoin16, joinBytes8]

private theorem isOraclePPTOn_gcmSivKdf128WordBody :
    IsOraclePPTOn (Operation := Unit) (encFixedBytes 12) encBits gcmSivKdf128WordBody := by
  have _ := isOraclePPTOn_queryJoin16 0 1
  have _ := isOraclePPTOn_queryJoin16 2 3
  realize_ppt [gcmSivKdf128WordBody]

private theorem isOraclePPTOn_gcmSivKdf256WordBody :
    IsOraclePPTOn (Operation := Unit) (encFixedBytes 12) encBits gcmSivKdf256WordBody := by
  have _ := isOraclePPTOn_queryJoin16 0 1
  have _ := isOraclePPTOn_queryJoin16 2 3
  have _ := isOraclePPTOn_queryJoin16 4 5
  realize_ppt [gcmSivKdf256WordBody]

private theorem isOraclePPTOn_fixed12WordSimulate {α : Type} {input : α ↪ List Bool}
    {body : FixedBytes 12 → FunctionOracleComp Unit (List Bool)}
    {A : α → FunctionOracleComp Unit Bool}
    (hbody : IsOraclePPTOn (Operation := Unit) (encFixedBytes 12) encBits body)
    (hA : IsOraclePPTOn input encBool A) :
    IsOraclePPTOn input encBool
      (fun a => ProbOracleComp.simulate (fixed12WordHandler body) (A a)) :=
  hA.isOraclePPTOn_simulate (operationEncoding := encFinEnum Unit)
    (handler := fun _ => fixed12WordHandler body)
    (ComputableInPolyTime.of_eq fun _ => rfl)
    (by realize_ppt [fixed12WordHandler, encStatelessHandlerCall])

/-- **Strict oracle-PPT certificate for `gcmSivKdf128ToBlockCipherWord`** (certifying
`gcmSivKdf128ToBlockCipher`): preserves `IsOraclePPTOn` for every input encoding. -/
theorem isOraclePPTOn_gcmSivKdf128ToBlockCipherWord {α : Type} {input : α ↪ List Bool}
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn input encBool A) :
    IsOraclePPTOn input encBool (fun a => gcmSivKdf128ToBlockCipherWord (A a)) := by
  simpa only [← gcmSivKdf128ToBlockCipherWord_eq_simulate] using
    isOraclePPTOn_fixed12WordSimulate isOraclePPTOn_gcmSivKdf128WordBody hA

/-- **Strict oracle-PPT certificate for `gcmSivKdf256ToBlockCipherWord`** (certifying
`gcmSivKdf256ToBlockCipher`): preserves `IsOraclePPTOn` for every input encoding. -/
theorem isOraclePPTOn_gcmSivKdf256ToBlockCipherWord {α : Type} {input : α ↪ List Bool}
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn input encBool A) :
    IsOraclePPTOn input encBool (fun a => gcmSivKdf256ToBlockCipherWord (A a)) := by
  simpa only [← gcmSivKdf256ToBlockCipherWord_eq_simulate] using
    isOraclePPTOn_fixed12WordSimulate isOraclePPTOn_gcmSivKdf256WordBody hA

end KdfEfficiency

/-! ### 3. Shared two-channel MRAE word-handler infrastructure -/

section SharedMRAEWordEngine

private abbrev MRAEWordState := MRAEState (List Bool) (List Bool) (List Bool) (List Bool)
private abbrev MRAEWordEnc := EncQuery (List Bool) (List Bool) (List Bool)
private abbrev MRAEWordDec := Forgery (List Bool) (List Bool) (List Bool)

private theorem computableInPolyTime_decodeEncQuery :
    ComputableInPolyTime decodeEncQuery encBits
      (encOption (encEncQuery encBits encBits encBits)) := by
  rw [funext decodeEncQuery_eq_ite]
  realize_ppt

private theorem computableInPolyTime_decodeDecQuery :
    ComputableInPolyTime decodeDecQuery encBits
      (encOption (encForgery encBits encBits encBits)) := by
  rw [funext decodeDecQuery_eq_ite]
  realize_ppt

private theorem mraeEncStep_state_le {B s : ℕ} {word ct : List Bool} {q : MRAEWordEnc}
    {st : MRAEWordState} (hword : delimit q.msg ++ delimit q.ad ++ q.nonce = word)
    (hw : word.length ≤ s) (hct : ct.length ≤ B) :
    (encMRAEState ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩).length ≤
      (encMRAEState st).length + (4 * B + 6 * s + 6) := by
  have hqLen : (encEncQuery encBits encBits encBits q).length = word.length := by
    simpa [encEncQuery_apply, encBits_apply] using congrArg List.length hword
  have hadLen : (delimit q.ad).length + q.nonce.length ≤ word.length := by
    simp [← hword]
  have hfl : (encForgery encBits encBits encBits ⟨ct, q.ad, q.nonce⟩).length ≤
      2 * B + 1 + word.length := by
    have hfa : (encForgery encBits encBits encBits ⟨ct, q.ad, q.nonce⟩).length =
        (delimit ct).length + (delimit q.ad).length + q.nonce.length := by
      simp [encForgery_apply, encBits_apply, Nat.add_assoc]
    rw [hfa, length_delimit]
    omega
  enc_len [encMRAEState_apply]

/-- Shared two-channel MRAE word-handler skeleton dispatching valid encryption queries to `encStep`
and valid decryption queries to `decStep`, with `ctx`-parameterized domain predicates. -/
private def mraeTwoChannelWordHandler {Op Ctx : Type} (validMsg validNonce : Ctx → List Bool → Bool)
    (encStep : Ctx → MRAEWordEnc → MRAEWordState →
      FunctionOracleComp Op (List Bool × MRAEWordState))
    (decStep : Ctx → MRAEWordDec → FunctionOracleComp Op (List Bool))
    (ctx : Ctx) (req : Bool × List Bool) (st : MRAEWordState) :
    FunctionOracleComp Op (List Bool × MRAEWordState) :=
  if req.1 then
    match decodeDecQuery req.2 with
    | none => pure ([], st)
    | some q =>
      if st.ok && validNonce ctx q.nonce && decide (q ∉ st.log) then (·, st) <$> decStep ctx q
      else pure (encSilentOption encBits none, st)
  else
    match decodeEncQuery req.2 with
    | none => pure ([], st)
    | some q =>
      if st.ok && validMsg ctx q.msg && validNonce ctx q.nonce && decide (q ∉ st.seenQueries) then
        encStep ctx q st
      else pure (encSilentOption encBits none, ⟨false, st.seenQueries, st.log⟩)

private theorem isOraclePPTOn_mraeTwoChannelWordHandler {Op Ctx : Type} [Finite Op]
    [DecidableEq Op] (encCtx : Ctx ↪ List Bool) (validMsg validNonce : Ctx → List Bool → Bool)
    (encStep : Ctx → MRAEWordEnc → MRAEWordState →
      FunctionOracleComp Op (List Bool × MRAEWordState))
    (decStep : Ctx → MRAEWordDec → FunctionOracleComp Op (List Bool))
    (hVM : ComputableInPolyTime (fun p : Ctx × List Bool => validMsg p.1 p.2)
      (encProd encCtx encBits) encBool)
    (hVN : ComputableInPolyTime (fun p : Ctx × List Bool => validNonce p.1 p.2)
      (encProd encCtx encBits) encBool)
    (hEncStep : IsOraclePPTOn (Operation := Op)
      (encProd encCtx (encProd (encEncQuery encBits encBits encBits) encMRAEState))
      (encProd encBits encMRAEState) (fun p => encStep p.1 p.2.1 p.2.2))
    (hDecStep : IsOraclePPTOn (Operation := Op)
      (encProd encCtx (encForgery encBits encBits encBits))
      encBits (fun p => decStep p.1 p.2)) :
    IsOraclePPTOn (Operation := Op) (encHandlerCall encCtx encBool encMRAEState)
      (encProd encBits encMRAEState)
      (fun p => mraeTwoChannelWordHandler validMsg validNonce encStep decStep p.1 p.2.1 p.2.2) := by
  have _ := computableInPolyTime_decodeEncQuery
  have _ := computableInPolyTime_decodeDecQuery
  realize_ppt [mraeTwoChannelWordHandler, encHandlerCall]

private theorem mraeTwoChannelWordHandler_preserve {Op Ctx : Type}
    (validMsg validNonce : Ctx → List Bool → Bool)
    (encStep : Ctx → MRAEWordEnc → MRAEWordState →
      FunctionOracleComp Op (List Bool × MRAEWordState))
    (decStep : Ctx → MRAEWordDec → FunctionOracleComp Op (List Bool))
    (growth : Ctx → List Bool → ℕ) (ctx : Ctx) (req : Bool × List Bool) (st : MRAEWordState)
    (result : List Bool × MRAEWordState)
    (hEncPres : ∀ q, delimit q.msg ++ delimit q.ad ++ q.nonce = req.2 →
      result ∈ OracleComp.support (encStep ctx q st) →
      (encMRAEState result.2).length ≤ (encMRAEState st).length + growth ctx req.2)
    (hresult : result ∈ OracleComp.support
      (mraeTwoChannelWordHandler validMsg validNonce encStep decStep ctx req st)) :
    True ∧ (encMRAEState result.2).length ≤ (encMRAEState st).length + growth ctx req.2 := by
  rcases req with ⟨ch, word⟩
  unfold mraeTwoChannelWordHandler at hresult
  cases ch <;> simp only [Bool.false_eq_true, ↓reduceIte] at hresult
  · cases hd : decodeEncQuery word with
    | none =>
      supp_cases hresult [hd]
      exact ⟨trivial, Nat.le_add_right _ _⟩
    | some q =>
      simp only [hd] at hresult
      split_ifs at hresult
      · exact ⟨trivial, hEncPres q (by simpa [encEncQuery_apply, encBits_apply] using
          (decodeEncQuery_eq_some_iff word q).mp hd) hresult⟩
      · supp_cases hresult
        exact ⟨trivial, by enc_len [encMRAEState_apply]⟩
  · cases hd : decodeDecQuery word with
    | none =>
      supp_cases hresult [hd]
      exact ⟨trivial, Nat.le_add_right _ _⟩
    | some q =>
      simp only [hd] at hresult
      split_ifs at hresult
      · supp_cases hresult with ⟨_, _, rfl⟩
        exact ⟨trivial, Nat.le_add_right _ _⟩
      · supp_cases hresult
        exact ⟨trivial, Nat.le_add_right _ _⟩

private def mraeTwoChannelTarget {Op ι : Type} {spec : ι → Type}
    (codec : OracleCodec Op ι spec) (replyCap : ι → ℕ)
    (decodeReply : (i : ι) → List Bool → spec i)
    (handler : (q : MRAEWordEnc ⊕ MRAEWordDec) → StateT MRAEWordState (ProbOracleComp spec)
      (Sum.elim (fun _ => Option (List Bool)) (fun _ => Option (List Bool)) q))
    (A : FunctionOracleComp Bool Bool) : FunctionOracleComp Op Bool :=
  codec.toWord replyCap decodeReply do
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) handler)
      (aeadTwoChannelCodec.adapt A)).run ⟨true, [], []⟩
    return (res.2.ok && res.1)

private theorem runWith_mraeTwoChannel_eq {Op ι : Type} {spec : ι → Type} {Ctx : Type}
    (codec : OracleCodec Op ι spec) (replyCap : ι → ℕ)
    (decodeReply : (i : ι) → List Bool → spec i)
    (validMsg validNonce : Ctx → List Bool → Bool)
    (handler : (q : MRAEWordEnc ⊕ MRAEWordDec) → StateT MRAEWordState (ProbOracleComp spec)
      (Sum.elim (fun _ => Option (List Bool)) (fun _ => Option (List Bool)) q))
    (encStep : Ctx → MRAEWordEnc → MRAEWordState →
      FunctionOracleComp Op (List Bool × MRAEWordState))
    (decStep : Ctx → MRAEWordDec → FunctionOracleComp Op (List Bool))
    (ctx : Ctx) (A : FunctionOracleComp Bool Bool)
    (ExtState : Type) (oracle : Op × List Bool → StateT ExtState PMF (List Bool)) (ext : ExtState)
    (hEncOk : ∀ q st e,
      (st.ok && validMsg ctx q.msg && validNonce ctx q.nonce &&
        decide (q ∉ st.seenQueries)) = true →
      (ProbOracleComp.runWith
          (fun i => ProbOracleComp.runWith oracle (codec.queryWord replyCap decodeReply i))
          (handler (Sum.inl q) st) e).map
          (fun x => (encSilentOption encBits x.1.1, x.1.2, x.2)) =
        (ProbOracleComp.runWith oracle (encStep ctx q st) e).map
          (fun x => (x.1.1, x.1.2, x.2)))
    (hEncFail : ∀ q st,
      (st.ok && validMsg ctx q.msg && validNonce ctx q.nonce &&
        decide (q ∉ st.seenQueries)) ≠ true →
      handler (Sum.inl q) st = pure (none, ⟨false, st.seenQueries, st.log⟩))
    (hDecOk : ∀ q st e,
      (st.ok && validNonce ctx q.nonce && decide (q ∉ st.log)) = true →
      (ProbOracleComp.runWith
          (fun i => ProbOracleComp.runWith oracle (codec.queryWord replyCap decodeReply i))
          (handler (Sum.inr q) st) e).map
          (fun x => (encSilentOption encBits x.1.1, x.1.2, x.2)) =
        (ProbOracleComp.runWith oracle (decStep ctx q) e).map
          (fun x => (x.1, st, x.2)))
    (hDecFail : ∀ q st,
      (st.ok && validNonce ctx q.nonce && decide (q ∉ st.log)) ≠ true →
      handler (Sum.inr q) st = pure (none, st)) :
    ProbOracleComp.runWith oracle
        (mraeTwoChannelTarget codec replyCap decodeReply handler A) ext =
      ProbOracleComp.runWith oracle
        ((fun res => res.2.ok && res.1) <$>
          ((OracleComp.interpret
            (OracleComp.sumHandler
              (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
              (mraeTwoChannelWordHandler validMsg validNonce encStep decStep ctx))
            A).run ⟨true, [], []⟩)) ext := by
  unfold mraeTwoChannelTarget OracleCodec.toWord OracleCodec.adapt
  simp only [ProbOracleComp.simulate_bind, ProbOracleComp.simulate_pure,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, ProbOracleComp.runWith_map]
  rw [ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.runWith_run_interpret, ProbOracleComp.runWith_simulate, PMF.map]
  congr 3
  funext ⟨ch, word⟩ ⟨st, e⟩
  simp only [StateT.run, OracleCodec.functionOracle, aeadTwoChannelCodec, mraeTwoChannelWordHandler]
  cases ch <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · cases decodeEncQuery word with
    | none => simp only [Option.map_none, runWith_norm, pmf_norm]
    | some q =>
      simp only [Option.map_some, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
      split_ifs with hcond
      · exact hEncOk q st e hcond
      · refine ((congrArg (PMF.map _)
          ((congrArg (fun p => ProbOracleComp.runWith _ p e) (hEncFail q st hcond)).trans
            (ProbOracleComp.runWith_pure _ _ _))).trans
          (PMF.pure_map _ _)).trans ?_
        rw [ProbOracleComp.runWith_pure, PMF.pure_map]
        rfl
  · cases decodeDecQuery word with
    | none => simp only [Option.map_none, runWith_norm, pmf_norm]
    | some q =>
      simp only [Option.map_some, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq]
      split_ifs with hcond
      · simp only [ProbOracleComp.runWith_map, PMF.map_comp, Function.comp_def, Prod.map_fst,
          Prod.map_snd, id_eq]
        exact hDecOk q st e hcond
      · refine ((congrArg (PMF.map _)
          ((congrArg (fun p => ProbOracleComp.runWith _ p e) (hDecFail q st hcond)).trans
            (ProbOracleComp.runWith_pure _ _ _))).trans
          (PMF.pure_map _ _)).trans ?_
        rw [ProbOracleComp.runWith_pure, PMF.pure_map]
        rfl

private theorem isOraclePPTOn_mraeTwoChannelRun {Op ι α Ctx : Type} {spec : ι → Type}
    [Finite Op] [DecidableEq Op]
    {input : α ↪ List Bool} {encCtx : Ctx ↪ List Bool} {prepare : Ctx → α}
    (codec : OracleCodec Op ι spec) (replyCap : Ctx → ι → ℕ)
    (decodeReply : Ctx → (i : ι) → List Bool → spec i)
    {validMsg validNonce : Ctx → List Bool → Bool} {ctBound : ℕ → ℕ}
    (handler : Ctx → (q : MRAEWordEnc ⊕ MRAEWordDec) → StateT MRAEWordState (ProbOracleComp spec)
      (Sum.elim (fun _ => Option (List Bool)) (fun _ => Option (List Bool)) q))
    {encStep : Ctx → MRAEWordEnc → MRAEWordState →
      FunctionOracleComp Op (List Bool × MRAEWordState)}
    {decStep : Ctx → MRAEWordDec → FunctionOracleComp Op (List Bool)}
    (hprepare : ComputableInPolyTime prepare encCtx input)
    (hVM : ComputableInPolyTime (fun p : Ctx × List Bool => validMsg p.1 p.2)
      (encProd encCtx encBits) encBool)
    (hVN : ComputableInPolyTime (fun p : Ctx × List Bool => validNonce p.1 p.2)
      (encProd encCtx encBits) encBool)
    (hEncStep : IsOraclePPTOn (Operation := Op)
      (encProd encCtx (encProd (encEncQuery encBits encBits encBits) encMRAEState))
      (encProd encBits encMRAEState) (fun p => encStep p.1 p.2.1 p.2.2))
    (hDecStep : IsOraclePPTOn (Operation := Op)
      (encProd encCtx (encForgery encBits encBits encBits))
      encBits (fun p => decStep p.1 p.2))
    (hCtBound : PolynomiallyBounded ctBound)
    (hEncPres : ∀ ctx word st result q, delimit q.msg ++ delimit q.ad ++ q.nonce = word →
      result ∈ OracleComp.support (encStep ctx q st) →
      (encMRAEState result.2).length ≤ (encMRAEState st).length +
        (4 * ctBound (encProd encCtx encBits (ctx, word)).length +
          6 * (encProd encCtx encBits (ctx, word)).length + 6))
    (hEncOk : ∀ {ExtState : Type} (ctx : Ctx)
      (oracle : Op × List Bool → StateT ExtState PMF (List Bool)) q st e,
      (st.ok && validMsg ctx q.msg && validNonce ctx q.nonce &&
        decide (q ∉ st.seenQueries)) = true →
      (ProbOracleComp.runWith
          (fun i => ProbOracleComp.runWith oracle
            (codec.queryWord (replyCap ctx) (decodeReply ctx) i))
          (handler ctx (Sum.inl q) st) e).map
          (fun x => (encSilentOption encBits x.1.1, x.1.2, x.2)) =
        (ProbOracleComp.runWith oracle (encStep ctx q st) e).map (fun x => (x.1.1, x.1.2, x.2)))
    (hEncFail : ∀ ctx q st,
      (st.ok && validMsg ctx q.msg && validNonce ctx q.nonce &&
        decide (q ∉ st.seenQueries)) ≠ true →
      handler ctx (Sum.inl q) st = pure (none, ⟨false, st.seenQueries, st.log⟩))
    (hDecOk : ∀ {ExtState : Type} (ctx : Ctx)
      (oracle : Op × List Bool → StateT ExtState PMF (List Bool)) q st e,
      (st.ok && validNonce ctx q.nonce && decide (q ∉ st.log)) = true →
      (ProbOracleComp.runWith
          (fun i => ProbOracleComp.runWith oracle
            (codec.queryWord (replyCap ctx) (decodeReply ctx) i))
          (handler ctx (Sum.inr q) st) e).map
          (fun x => (encSilentOption encBits x.1.1, x.1.2, x.2)) =
        (ProbOracleComp.runWith oracle (decStep ctx q) e).map (fun x => (x.1, st, x.2)))
    (hDecFail : ∀ ctx q st, (st.ok && validNonce ctx q.nonce && decide (q ∉ st.log)) ≠ true →
      handler ctx (Sum.inr q) st = pure (none, st))
    {A : α → FunctionOracleComp Bool Bool} (hA : IsOraclePPTOn input encBool A) :
    IsOraclePPTOn (Operation := Op) encCtx encBool fun ctx =>
      mraeTwoChannelTarget codec (replyCap ctx) (decodeReply ctx) (handler ctx)
        (A (prepare ctx)) :=
  let growth (ctx : Ctx) (w : List Bool) : ℕ :=
    4 * ctBound (encProd encCtx encBits (ctx, w)).length +
      6 * (encProd encCtx encBits (ctx, w)).length + 6
  ((hA.run_interpret_preprocess_open_of_bounded_growth (prepare := prepare)
    (initial := fun _ => (⟨true, [], []⟩ : MRAEWordState)) (growth := growth) hprepare
    (isOraclePPTOn_mraeTwoChannelWordHandler encCtx validMsg validNonce encStep decStep
      hVM hVN hEncStep hDecStep)
    (.const _) (fun _ _ => True) (fun _ => trivial)
    (PolyBounded.of_polynomiallyBounded (bound := fun s => 4 * ctBound s + 6 * s + 6)
      (fun pair : Ctx × List Bool => (encProd encCtx encBits pair).length) (by fun_prop))
    (fun ctx req st _ result hresult =>
      mraeTwoChannelWordHandler_preserve validMsg validNonce encStep decStep growth
        ctx req st result (hEncPres ctx req.2 st result) hresult)).map
    (by realize_ppt)).congr fun ctx ExtState oracle ext =>
      (runWith_mraeTwoChannel_eq codec (replyCap ctx) (decodeReply ctx) validMsg validNonce
        (handler ctx) encStep decStep ctx (A (prepare ctx)) ExtState oracle ext
        (hEncOk ctx oracle) (hEncFail ctx) (hDecOk ctx oracle) (hDecFail ctx)).symm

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
    (inner : α → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (keyCap : α → ℕ) (a : α) (q : MRAEWordEnc) (st : MRAEWordState) :
    FunctionOracleComp Unit (List Bool × MRAEWordState) := do
  let k' ← List.take (keyCap a) <$> ProbOracleComp.query ((), q.nonce)
  let ct := (inner a).encrypt k' q.msg q.ad q.nonce
  return (true :: ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)

private def kdfDecStep {α : Type}
    (inner : α → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (keyCap : α → ℕ) (a : α) (q : MRAEWordDec) : FunctionOracleComp Unit (List Bool) := do
  let k' ← List.take (keyCap a) <$> ProbOracleComp.query ((), q.nonce)
  return encSilentOption encBits ((inner a).decrypt k' q.ct q.ad q.nonce)

/-- **Strict oracle-PPT certificate for `mraeKdfReductionWord`** (certifying `mraeKdfReduction` on
parameterized `List Bool`-carrier cipher families): preserves `IsOraclePPTOn` across `a : α`
whenever `inner a`, `validMsg a`, `validNonce a`, and unary key-length cap `keyCap a` are
polynomial-time computable in `a`. -/
theorem isOraclePPTOn_mraeKdfReductionWord {α : Type} {input : α ↪ List Bool}
    (inner : α → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validMsg validNonce : α → List Bool → Bool) (keyCap : α → ℕ)
    (hEnc : ComputableInPolyTime
      (fun p : α × (List Bool × List Bool) × (List Bool × List Bool) =>
        (inner p.1).encrypt p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encWordCipherInput input) encBits)
    (hDec : ComputableInPolyTime
      (fun p : α × (List Bool × List Bool) × (List Bool × List Bool) =>
        (inner p.1).decrypt p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encWordCipherInput input) (encSilentOption encBits))
    (hVM : ComputableInPolyTime (fun p : α × List Bool => validMsg p.1 p.2)
      (encProd input encBits) encBool)
    (hVN : ComputableInPolyTime (fun p : α × List Bool => validNonce p.1 p.2)
      (encProd input encBits) encBool)
    (hKeyCap : ComputableInPolyTime keyCap input encUnary)
    {A : α → FunctionOracleComp Bool Bool} (hA : IsOraclePPTOn input encBool A) :
    IsOraclePPTOn input encBool
      (fun a => mraeKdfReductionWord (inner a) (validMsg a) (validNonce a) (keyCap a) (A a)) := by
  dsimp only [encWordCipherInput] at hEnc hDec
  obtain ⟨cE, dE, hE⟩ := hEnc.polyBounded_length.exists_le
  obtain ⟨cK, dK, hK⟩ := hKeyCap.polyBounded_length.exists_le
  refine isOraclePPTOn_mraeTwoChannelRun (prepare := id) wordKdfCodec
    (fun a _ => keyCap a) (fun _ _ w => w)
    (fun a => mraeKdfHandler (inner a) (validMsg a) (validNonce a))
    (encStep := kdfEncStep inner keyCap) (decStep := kdfDecStep inner keyCap)
    (ctBound := fun s => cE * (4 * (cK * (s + 1) ^ dK) + s + 6) ^ dE)
    (ComputableInPolyTime.of_eq fun _ => rfl) hVM hVN
    (by realize_ppt [kdfEncStep]) (by realize_ppt [kdfDecStep]) (by fun_prop)
    (fun a word st result q hword hsup => by
      supp_cases hsup [kdfEncStep] with ⟨_, ⟨raw, _, rfl⟩, rfl⟩
      let s := (encProd input encBits (a, word)).length
      have hk : (raw.take (keyCap a)).length ≤ cK * (s + 1) ^ dK :=
        (List.length_take_le _ _).trans <| (List.length_replicate ▸ hK a).trans <|
          Nat.mul_le_mul_left cK (Nat.pow_le_pow_left (by enc_len [s]) dK)
      have harg : (encProd input (encProd (encProd encBits encBits) (encProd encBits encBits))
          (a, (raw.take (keyCap a), q.msg), (q.ad, q.nonce))).length + 1 ≤
          4 * (cK * (s + 1) ^ dK) + s + 6 := by
        have hlin : (encProd input (encProd (encProd encBits encBits) (encProd encBits encBits))
            (a, (raw.take (keyCap a), q.msg), (q.ad, q.nonce))).length + 1 ≤
            4 * (raw.take (keyCap a)).length + s + 6 := by
          enc_len [s, ← hword]
        omega
      exact mraeEncStep_state_le hword (by enc_len [s])
        ((hE (a, (raw.take (keyCap a), q.msg), (q.ad, q.nonce))).trans
          (Nat.mul_le_mul_left cE (Nat.pow_le_pow_left harg dE))))
    (fun a _ q st e hcond => by
      simp only [mraeKdfHandler]
      rw [ite_eq_left hcond]
      simp [OracleCodec.queryWord, wordKdfCodec, kdfEncStep, runWith_norm, pmf_norm, PMF.map])
    (fun _ _ _ hcond => ite_eq_right hcond)
    (fun a _ q st e hcond => by
      simp only [mraeKdfHandler]
      rw [ite_eq_left hcond]
      simp [OracleCodec.queryWord, wordKdfCodec, kdfDecStep, runWith_norm, pmf_norm, PMF.map])
    (fun _ _ _ hcond => ite_eq_right hcond) hA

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

/-- Eagerly sampling a uniform `u a`-tuple `Fin (u a) → K' a` paired with `a` is PPT under
`encFinFunSigma input u encK'` whenever `u : α → ℕ` is unary polynomial-time and sampling a single
uniform encoded key `encK' a <$> sampleKey' a` is PPT in `a`. Note that this eager sampler requires
`u a` to be polynomially bounded in `(input a).length`. -/
theorem isPPTOn_uniformFinFun {α : Type} {input : α ↪ List Bool}
    {u : α → ℕ} {K' : α → Type} [∀ a, Fintype (K' a)] [∀ a, Nonempty (K' a)]
    (encK' : ∀ a, K' a ↪ List Bool) (sampleKey' : ∀ a, ProbComp (K' a))
    (hu : ComputableInPolyTime u input encUnary)
    (hsample : IsPPTOn input encBits fun a => encK' a <$> sampleKey' a)
    (hunif : ∀ a, ProbComp.eval (sampleKey' a) = PMF.uniformOfFintype (K' a)) :
    IsPPTOn input (encFinFunSigma input u encK')
      (fun a => (⟨a, ·⟩ : (Fin (u a) → K' a) → Σ a, Fin (u a) → K' a) <$>
        ProbComp.uniform (Fin (u a) → K' a)) := by
  have hrep : IsPPTOn input (encProd input (encList encBits))
      (fun a => (a, ·) <$> OracleComp.replicate (u a) (encK' a <$> sampleKey' a)) :=
    (hsample.replicate hu).map_with (ComputableInPolyTime.id')
  refine hrep.congr_enc id (fun _ => rfl) fun a => ?_
  dsimp only [id_eq]
  rw [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map_comp,
    ProbComp.eval_map, ProbComp.eval_replicate_iid, ProbComp.eval_map, hunif a,
    Probability.PMF.iid_map, Probability.PMF.iid_uniformOfFintype, PMF.map_comp, PMF.map_comp,
    PMF.map_comp]
  congr 1
  funext keys
  dsimp only [Function.comp_def, encFinFunSigma]
  rw [encSigma_apply, encFinFun_apply, encProd_apply, encList_eq_encList_bits_map, List.map_ofFn]
  rfl

private def nonceIdxVal {α : Type} (u : α → ℕ) (nonces : ∀ a, Fin (u a) ↪ List Bool)
    (a : α) (w : List Bool) : Option ℕ :=
  (nonceIdx (nonces a) w).map Fin.val

private theorem nonceIdxVal_eq_range_find {α : Type} (u : α → ℕ)
    (nonces : ∀ a, Fin (u a) ↪ List Bool) (a : α) (w : List Bool) :
    nonceIdxVal u nonces a w =
      (List.range (u a)).find? fun k =>
        decide ((if h : k < u a then nonces a ⟨k, h⟩ else []) = w) := by
  have hrange : List.range (u a) = (List.finRange (u a)).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ => by simp
  rw [hrange, List.find?_map, nonceIdxVal, nonceIdx]
  congr 2
  funext i
  simp [i.isLt]

@[local fun_prop]
private theorem computableInPolyTime_nonceIdxVal {α : Type} {input : α ↪ List Bool}
    {u : α → ℕ} (nonces : ∀ a, Fin (u a) ↪ List Bool)
    (hu : ComputableInPolyTime u input encUnary)
    (hNonces : ComputableInPolyTime
      (fun p : α × ℕ => if h : p.2 < u p.1 then nonces p.1 ⟨p.2, h⟩ else [])
      (encProd input encUnary) encBits) :
    ComputableInPolyTime (fun p : α × List Bool => nonceIdxVal u nonces p.1 p.2)
      (encProd input encBits) (encOption encUnary) := by
  refine (by realize_ppt : ComputableInPolyTime
    (fun p : α × List Bool =>
      (List.range (u p.1)).find? fun k =>
        decide ((if h : k < u p.1 then nonces p.1 ⟨k, h⟩ else []) = p.2))
    (encProd input encBits) (encOption encUnary)).of_enc_eq fun ⟨a, w⟩ => by
      rw [nonceIdxVal_eq_range_find]

private def lookupDepKey? {α : Type} {u : α → ℕ} {K' : α → Type}
    (ctx : Σ a, Fin (u a) → K' a) (k : ℕ) : Option (Σ a, K' a) :=
  if h : k < u ctx.1 then some ⟨ctx.1, ctx.2 ⟨k, h⟩⟩ else none

@[local fun_prop]
private theorem computableInPolyTime_lookupDepKey? {α : Type} {input : α ↪ List Bool}
    {u : α → ℕ} {K' : α → Type} (encK' : ∀ a, K' a ↪ List Bool) :
    ComputableInPolyTime
      (fun p : (Σ a, Fin (u a) → K' a) × ℕ => lookupDepKey? p.1 p.2)
      (encProd (encFinFunSigma input u encK') encUnary)
      (encOption (encSigma input encK')) := by
  have hunpack := ComputableInPolyTime.sigmaView input (encList encBits)
    (fun a (keys : Fin (u a) → K' a) => (List.ofFn keys).map (encK' a)) fun a keys => by
      rw [encFinFun_apply, encList_eq_encList_bits_map]
  have hplain : ComputableInPolyTime
      (fun p : (α × List (List Bool)) × ℕ =>
        if p.2 < p.1.2.length then some (p.1.1, p.1.2.getD p.2 []) else none)
      (encProd (encProd input (encList encBits)) encUnary)
      (encOption (encProd input encBits)) := by realize_ppt
  refine (hplain.comp ((hunpack.comp (.fst _ _)).prod (.snd _ _))).of_enc_eq
    fun ⟨⟨a, keys⟩, k⟩ => ?_
  simp only [Function.comp_def, lookupDepKey?, List.length_map, List.length_ofFn]
  split_ifs with h
  · simp [encOption_some, encSigma_apply, encProd_apply, List.getD_eq_getElem?_getD, h]
  · simp [encOption_none]

@[local fun_prop]
private theorem computableInPolyTime_decSilentOptionBits :
    ComputableInPolyTime decSilentOptionBits encBits (encSilentOption encBits) := by
  refine (by realize_ppt : ComputableInPolyTime
    (fun w : List Bool => if w.isEmpty then none else some w.tail)
    encBits (encSilentOption encBits)).of_enc_eq fun w => ?_
  cases w <;> rfl

private def hybridEncStep {α : Type} {u : α → ℕ} {K' : α → Type}
    (inner : ∀ a, NonceCipher (K' a) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleCt : α → List Bool → ProbComp (List Bool))
    (nonces : ∀ a, Fin (u a) ↪ List Bool) (j : ∀ a, Fin (u a))
    (ctCap : α → ℕ → ℕ) (ctx : Σ a, Fin (u a) → K' a) (q : MRAEWordEnc) (st : MRAEWordState) :
    FunctionOracleComp Bool (List Bool × MRAEWordState) :=
  match nonceIdxVal u nonces ctx.1 q.nonce with
  | none => pure ([], ⟨false, st.seenQueries, st.log⟩)
  | some k =>
    if k < (j ctx.1).val then do
      let ct ← ProbOracleComp.sample (sampleCt ctx.1 q.msg)
      return (true :: ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
    else if k = (j ctx.1).val then do
      let raw ← List.take (ctCap ctx.1 q.msg.length + 1) <$>
        ProbOracleComp.query (false, encEncQuery encBits encBits encBits q)
      return match decSilentOptionBits raw with
        | some ct => (true :: ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
        | none => ([], ⟨false, st.seenQueries, st.log⟩)
    else
      match lookupDepKey? ctx k with
      | none => pure ([], ⟨false, st.seenQueries, st.log⟩)
      | some ak =>
        let ct := (inner ak.1).encrypt ak.2 q.msg q.ad q.nonce
        pure (true :: ct, ⟨true, q :: st.seenQueries, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)

private def hybridDecStep {α : Type} {u : α → ℕ} {K' : α → Type}
    (inner : ∀ a, NonceCipher (K' a) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonces : ∀ a, Fin (u a) ↪ List Bool) (j : ∀ a, Fin (u a)) (decCap : α → ℕ → ℕ)
    (ctx : Σ a, Fin (u a) → K' a) (q : MRAEWordDec) :
    FunctionOracleComp Bool (List Bool) :=
  match nonceIdxVal u nonces ctx.1 q.nonce with
  | none => pure []
  | some k =>
    if k < (j ctx.1).val then pure []
    else if k = (j ctx.1).val then do
      let raw ← List.take (decCap ctx.1 q.ct.length + 1) <$>
        ProbOracleComp.query (true, encForgery encBits encBits encBits q)
      return encSilentOption encBits (decSilentOptionBits raw)
    else
      match lookupDepKey? ctx k with
      | none => pure []
      | some ak => pure (encSilentOption encBits ((inner ak.1).decrypt ak.2 q.ct q.ad q.nonce))

/-- **Strict oracle-PPT certificate for `mraeSingleNonceHybridWord` on polynomially sized static
nonce schedules** (certifying `mraeSingleNonceHybrid` on parameterized `List Bool`-carrier cipher
families): preserves `IsOraclePPTOn` across `a : α` whenever the nonce-schedule size `u a` is unary
polynomial-time (`ComputableInPolyTime u input encUnary`), `nonces a` and `j a` are
polynomial-time computable in `a`, single-key uniform sampling `encK' a <$> sampleKey' a` is PPT,
and `inner a`, `sampleCt a`, `validMsg a`, `validNonce a`, `ctCap a`, and `decCap a` are
polynomial-time computable in `a`. Because `mraeSingleNonceHybrid` eagerly samples
`Fin (u a) → K' a`, super-polynomial `u` (such as `u n = 2^n`) is not admitted. -/
theorem isOraclePPTOn_mraeSingleNonceHybridWord {α : Type} {input : α ↪ List Bool}
    {u : α → ℕ} {K' : α → Type} [∀ a, Fintype (K' a)] [∀ a, Nonempty (K' a)]
    (encK' : ∀ a, K' a ↪ List Bool) (sampleKey' : ∀ a, ProbComp (K' a))
    (hu : ComputableInPolyTime u input encUnary)
    (hsampleKey : IsPPTOn input encBits fun a => encK' a <$> sampleKey' a)
    (hunifKey : ∀ a, ProbComp.eval (sampleKey' a) = PMF.uniformOfFintype (K' a))
    (inner : ∀ a, NonceCipher (K' a) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleCt : α → List Bool → ProbComp (List Bool))
    (validMsg validNonce : α → List Bool → Bool)
    (nonces : ∀ a, Fin (u a) ↪ List Bool) (j : ∀ a, Fin (u a))
    (ctCap decCap : α → ℕ → ℕ)
    (hNonces : ComputableInPolyTime
      (fun p : α × ℕ => if h : p.2 < u p.1 then nonces p.1 ⟨p.2, h⟩ else [])
      (encProd input encUnary) encBits)
    (hj : ComputableInPolyTime (fun a => (j a).val) input encUnary)
    (hEnc : ComputableInPolyTime
      (fun p : (Σ a, K' a) × List Bool × List Bool × List Bool =>
        (inner p.1.1).encrypt p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encDepCipherInput input encK') encBits)
    (hDec : ComputableInPolyTime
      (fun p : (Σ a, K' a) × List Bool × List Bool × List Bool =>
        (inner p.1.1).decrypt p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encDepCipherInput input encK') (encSilentOption encBits))
    (hSampleCt : IsPPTOn (encProd input encBits) encBits (fun p => sampleCt p.1 p.2))
    (hVM : ComputableInPolyTime (fun p : α × List Bool => validMsg p.1 p.2)
      (encProd input encBits) encBool)
    (hVN : ComputableInPolyTime (fun p : α × List Bool => validNonce p.1 p.2)
      (encProd input encBits) encBool)
    (hCtCap : ComputableInPolyTime (fun p : α × ℕ => ctCap p.1 p.2)
      (encProd input encUnary) encUnary)
    (hDecCap : ComputableInPolyTime (fun p : α × ℕ => decCap p.1 p.2)
      (encProd input encUnary) encUnary)
    {A : α → FunctionOracleComp Bool Bool} (hA : IsOraclePPTOn input encBool A) :
    IsOraclePPTOn input encBool
      (fun a => mraeSingleNonceHybridWord (inner a) (sampleCt a) (validMsg a) (validNonce a)
        (nonces a) (j a) (ctCap a) (decCap a) (A a)) := by
  dsimp only [encDepCipherInput] at hEnc hDec
  obtain ⟨cS, dS, hS⟩ := hSampleCt.length_le
  obtain ⟨cC, dC, hC⟩ := hCtCap.polyBounded_length.exists_le
  obtain ⟨cE, dE, hE⟩ := hEnc.polyBounded_length.exists_le
  have hfst := ComputableInPolyTime.sigmaFst input (fun a => encFinFun (u a) (encK' a))
  have hLiftBits := (hfst.comp (.fst (encFinFunSigma input u encK') encBits)).prod (.snd _ _)
  have hrun := isOraclePPTOn_mraeTwoChannelRun (prepare := Sigma.fst) aeadTwoChannelCodec
    (fun ctx => Sum.elim (fun q => ctCap ctx.1 q.msg.length + 1)
      (fun q => decCap ctx.1 q.ct.length + 1))
    (fun _ q w => match q with | .inl _ => decSilentOptionBits w | .inr _ => decSilentOptionBits w)
    (fun ctx => mraeSingleNonceHandler (inner ctx.1) (sampleCt ctx.1) (validMsg ctx.1)
      (validNonce ctx.1) (nonces ctx.1) (j ctx.1) ctx.2)
    (encStep := hybridEncStep inner sampleCt nonces j ctCap)
    (decStep := hybridDecStep inner nonces j decCap)
    (ctBound := fun s => max cS (max cC cE) * (s + 1) ^ max dS (max dC dE))
    hfst (hVM.comp hLiftBits) (hVN.comp hLiftBits)
    (by realize_ppt [hybridEncStep]) (by realize_ppt [hybridDecStep]) (by fun_prop)
    (fun ⟨a, keys⟩ word st result q hword hsup => by
      let s := (encProd (encFinFunSigma input u encK') encBits (⟨a, keys⟩, word)).length
      have hstep {ct : List Bool} {c d x : ℕ} (hc : c ≤ max cS (max cC cE))
          (hd : d ≤ max dS (max dC dE)) (hx : x ≤ s) (hct : ct.length ≤ c * (x + 1) ^ d) :=
        mraeEncStep_state_le (st := st) (s := s) hword (by enc_len [s])
          (hct.trans (Nat.mul_le_mul hc ((Nat.pow_le_pow_left (by omega) d).trans
            (Nat.pow_le_pow_right (Nat.succ_pos s) hd))))
      cases hidx : nonceIdx (nonces a) q.nonce <;>
        simp only [hybridEncStep, nonceIdxVal, hidx, Option.map_none, Option.map_some] at hsup
      · supp_cases hsup
        enc_len [encMRAEState_apply]
      · rename_i i
        split_ifs at hsup
        · supp_cases hsup with ⟨ct, hct, rfl⟩
          exact hstep (by omega) (by omega) (by enc_len [s, encSigma_apply, ← hword])
            (hS (a, q.msg) ct (ProbOracleComp.support_sample _ ▸ hct))
        · supp_cases hsup with ⟨_, ⟨raw, _, rfl⟩, rfl⟩
          cases hso : decSilentOptionBits (List.take (ctCap a q.msg.length + 1) raw) with
          | none => enc_len [encMRAEState_apply]
          | some ct =>
            exact hstep (by omega) (by omega) (by enc_len [s, encSigma_apply, ← hword])
              ((length_le_of_decSilentOptionBits_take hso).trans
                (List.length_replicate ▸ hC (a, q.msg.length)))
        · simp only [lookupDepKey?, i.isLt, ↓reduceDIte] at hsup
          supp_cases hsup
          have hk : (encK' a (keys i)).length ≤ (encFinFun (u a) (encK' a) keys).length :=
            (List.le_sum_of_mem (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨i, rfl⟩))).trans
              (sum_length_le_length_encList (encK' a) (List.ofFn keys))
          exact hstep (by omega) (by omega) (by enc_len [encSigma_apply, s, ← hword])
            (hE (⟨a, keys i⟩, q.msg, q.ad, q.nonce)))
    (fun ⟨a, keys⟩ _ q st e hcond => by
      simp only [mraeSingleNonceHandler, hybridEncStep, nonceIdxVal, ite_eq_left hcond]
      cases nonceIdx (nonces a) q.nonce with
      | none => simp [runWith_norm, pmf_norm, encSilentOption_none]
      | some i =>
        simp only [Option.map_some, Fin.ext_iff]
        split_ifs
        · simp [runWith_norm, pmf_norm, PMF.map]
        · rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
          simp only [OracleCodec.queryWord, aeadTwoChannelCodec, Sum.elim_inl, runWith_norm,
            pmf_norm, PMF.map]
          exact congrArg (PMF.bind _) (funext fun ⟨raw, _⟩ => by
            cases decSilentOptionBits (List.take (ctCap a q.msg.length + 1) raw) <;>
              simp [runWith_norm, pmf_norm, encSilentOption_none])
        · simp [lookupDepKey?, i.isLt, runWith_norm, pmf_norm])
    (fun _ _ _ hcond => ite_eq_right hcond)
    (fun ⟨a, keys⟩ _ q st e hcond => by
      simp only [mraeSingleNonceHandler, hybridDecStep, nonceIdxVal, ite_eq_left hcond]
      cases nonceIdx (nonces a) q.nonce with
      | none => simp [runWith_norm, pmf_norm, encSilentOption_none]
      | some i =>
        simp only [Option.map_some, Fin.ext_iff]
        split_ifs
        · simp [runWith_norm, pmf_norm, encSilentOption_none]
        · rw [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
          simp [OracleCodec.queryWord, aeadTwoChannelCodec, Sum.elim_inr, runWith_norm, pmf_norm,
            PMF.map]
        · simp [lookupDepKey?, i.isLt, runWith_norm, pmf_norm])
    (fun _ _ _ hcond => ite_eq_right hcond) hA
  exact (((isPPTOn_uniformFinFun encK' sampleKey' hu hsampleKey hunifKey).isOraclePPTOn
      (Operation := Bool)).bind hrun).of_eq fun a => by
    simp [mraeTwoChannelTarget, mraeSingleNonceHybridWord, mraeSingleNonceHybrid,
      OracleCodec.toWord, ProbOracleComp.sample_map, bind_map_left]

end SingleNonceHybridEfficiency

end Cslib.Crypto.Protocols.AEAD.Committing
