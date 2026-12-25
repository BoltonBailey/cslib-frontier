/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.DiscreteLog.CanonicalMembership
public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Crypto.Computational.SchnorrSignature.EncodedROM
public import CslibFrontier.Crypto.Protocols.NybergRueppelSig
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.SchnorrIdentification
public import CslibFrontier.Crypto.Protocols.Signature.RandomOracle
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Computational Nyberg–Rueppel signatures with message recovery in the ROM

This module bridges the algebraic Nyberg–Rueppel discrete-log signature core in
`Cslib.Crypto.Protocols.NybergRueppelSig` to a bit-level computational signature scheme with
message recovery in the random-oracle model over a `PrimeOrderGroupFamily`:

* Public/secret keys reuse `SchnorrProtocol.schnorrSigKeyGen` / `schnorrIdealKeyGen`
  (`(encode (x • g), encScalar x)`).
* For messages `msg : List Bool` of length `msgWidth`, signing samples an ephemeral exponent `k`,
  queries the random oracle on the encoded commitment `encode (k • g)` alone (mirroring the
  functional signature `f : G → ZMod q` of `NybergRueppelSig.sign`), and computes
  `r = (ofBits msg + ofBits roOut) mod q` and `s = (k - r * sk) mod q`.
* `nrROMRecover` validates public-key subgroup membership (`CanonicalElemMembership.isElem`),
  canonical pair framing, and canonical reduced scalar encodings (`< q` in `Nat.bits` form) for
  `(r, s)`, then recovers the commitment `K = s • g + r • pk` (with reduced scalar exponents) and
  queries the random oracle at `K`, returning `some msg` when `mVal := (r - c) mod q < 2 ^ msgWidth`
  and rejecting invalid keys or signatures immediately with `none` (zero oracle queries).
  `nrROMVerify` accepts iff `nrROMRecover` yields `some msg`.
* Note on `r = 0`: `nrSignCoins`, `nrRecoverMsg`, and `nrSigVerifyBits` mirror the raw unguarded
  algebraic maps `Protocols.NybergRueppelSig.sign` / `recover` and omit the IEEE Std 1363-2000
  `r ≠ 0` guard (`Protocols.NybergRueppelSig.sign?` / `recover?`). At `r = 0`, `0 • pk = 0` drops
  `pk` (exercised by `nrZeroPointRecoveryForger` in
  `CslibFrontier.Crypto.Computational.NybergRueppelSig.Concrete`), while single-user ROM EUF-CMA in
  `CslibFrontier.Crypto.Computational.NybergRueppelSig.Security` remains sound when
  `2 ^ msgWidth / 2 ^ width` is negligible.

## Main definitions

* `nrIsValidSigWord`, `nrDecodeSigPair`: pair-framed signature-word validation (using
  `PrimeOrderGroupFamily.isScalarWord`) and strict signature-pair decoding.
* `nrRecoverCommitBits`, `nrSignCoins`, `nrRecoverMsg`, `nrSigVerifyBits`: deterministic bit-level
  Nyberg–Rueppel arithmetic.
* `nrROMSign`, `nrROMRecover`, `nrROMVerify`: native `FunctionOracleComp` algorithms.
* `nrEncodedROMScheme`, `nrNativeROMScheme`, `nrWordROMScheme`, `nrDecodedForger`: ROM signature
  schemes and strict signature-decoding representation adapter.

## Main results

* `computableInPolyTime_nrRecoverCommitBits`, `computableInPolyTime_nrSignCoins`,
  `computableInPolyTime_nrRecoverMsg`, `computableInPolyTime_nrSigVerifyBits`: polynomial-time
  certificates for the deterministic kernels.
* `isOraclePPTOn_nrROMSign`, `isOraclePPTOn_nrROMRecover`, `isOraclePPTOn_nrROMVerify`: uniform
  strict oracle-PPT certificates.
* `runWith_nrROMSign_encoded`, `runWith_nrROMRecover_encoded`, `runWith_nrROMVerify_encoded`:
  exact joint realization laws connecting the native algorithms to `nrEncodedROMScheme` and
  `nrNativeROMScheme`.
* `nrWordROMScheme_correctOn`, `nrWordROMScheme_recover_of_sign`: completeness on `msgWidth`-bit
  messages when `2 ^ msgWidth ≤ F.order d`.
* `closeTo_eufCmaGame_nrNativeROMScheme`, `exists_closeTo_wordEufCmaGame_nrNativeROMScheme`:
  statistical transport and polynomial query budget for native EUF-CMA word forgers.
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Interactive Protocols Protocols.SigmaProtocol
  Protocols.ROMSignature OracleComp
open scoped ENNReal NNReal

/-- Prefix-free encoding of three bit words `(a, b, c)`: `a` and `b` are framed, `c` trails. -/
abbrev encNRBitsTriple : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- Prefix-free encoding of `(m, a, b)` with `m` in unary and bit words `a, b`: `m` (unary) and
`a` are framed, `b` trails. -/
abbrev encNRUnaryBitsPair : ℕ × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

variable (F : PrimeOrderGroupFamily)

/-! ### Canonical signature-word validation -/

/-- Canonical Nyberg–Rueppel signature-word validation: `sig` is canonically framed by
`encProd encBits encBits` and both decoded components `(rWord, sWord)` pass `isScalarWord`. -/
def nrIsValidSigWord (d : F.Desc) (sig : List Bool) : Bool :=
  let rs := (Decoder.bits.pair Decoder.bits).decode sig
  (encProd encBits encBits rs == sig) &&
    F.isScalarWord d rs.1 && F.isScalarWord d rs.2

/-- Canonical signature words are exactly `encProd encBits encBits (encScalar r, encScalar s)`. -/
theorem nrIsValidSigWord_eq_true_iff (d : F.Desc) (sig : List Bool) :
    F.nrIsValidSigWord d sig = true ↔
      ∃ r s : ZMod (F.order d),
        sig = encProd encBits encBits (F.encScalar d r, F.encScalar d s) := by
  simp only [nrIsValidSigWord, Bool.and_eq_true, beq_iff_eq, isScalarWord_eq_true_iff]
  constructor
  · rintro ⟨⟨hsig, ⟨r, hr⟩⟩, ⟨s, hs⟩⟩
    exact ⟨r, s, by rw [← hsig, ← hr, ← hs]⟩
  · rintro ⟨r, s, rfl⟩
    simp only [Decoder.decode_enc]
    exact ⟨⟨trivial, r, rfl⟩, s, rfl⟩

/-- On canonically framed pairs, `nrIsValidSigWord` reduces to `isScalarWord` on both scalars. -/
theorem nrIsValidSigWord_encProd (d : F.Desc) (rWord sWord : List Bool) :
    F.nrIsValidSigWord d (encProd encBits encBits (rWord, sWord)) =
      (F.isScalarWord d rWord && F.isScalarWord d sWord) := by
  simp only [nrIsValidSigWord, Decoder.decode_enc, beq_self_eq_true, Bool.true_and]

variable {F} in
/-- `nrIsValidSigWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nrIsValidSigWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {sig : α → List Bool}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsig : ComputableInPolyTime sig encIn encBits) :
    ComputableInPolyTime (fun a => F.nrIsValidSigWord (d a) (sig a)) encIn encBool := by
  have hdec : ComputableInPolyTime
      (fun a => (Decoder.bits.pair Decoder.bits).decode (sig a)) encIn
      (encProd encBits encBits) := (Decoder.bits.pair Decoder.bits).computableInPolyTime.comp hsig
  have hreenc : ComputableInPolyTime
      (fun a => encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode (sig a)))
      encIn encBits := hdec.of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime
      (fun a => encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode (sig a)) == sig a)
      encIn encBool :=
    (hreenc.decide_eq' hsig).of_enc_eq fun a => congrArg encBool (by rw [beq_eq_decide])
  have _ : ComputableInPolyTime
      (fun a => F.isScalarWord (d a) ((Decoder.bits.pair Decoder.bits).decode (sig a)).1)
      encIn encBool := computableInPolyTime_isScalarWord hd hdec.fst'
  have _ : ComputableInPolyTime
      (fun a => F.isScalarWord (d a) ((Decoder.bits.pair Decoder.bits).decode (sig a)).2)
      encIn encBool := computableInPolyTime_isScalarWord hd hdec.snd'
  realize_ppt [nrIsValidSigWord]

/-- Strict signature-pair decoder: returns `(rWord, sWord)` for canonically framed
`encProd encBits encBits` words and the canonical-invalid sentinel `([false], [false])`
otherwise. -/
def nrDecodeSigPair (sig : List Bool) : List Bool × List Bool :=
  let rs := (Decoder.bits.pair Decoder.bits).decode sig
  if encProd encBits encBits rs == sig then rs else ([false], [false])

/-- `nrDecodeSigPair` inverts `encProd encBits encBits`. -/
theorem nrDecodeSigPair_encProd (rWord sWord : List Bool) :
    nrDecodeSigPair (encProd encBits encBits (rWord, sWord)) = (rWord, sWord) := by
  simp only [nrDecodeSigPair, Decoder.decode_enc, beq_self_eq_true, ↓reduceIte]

/-- Scalar validity on `nrDecodeSigPair sig` coincides exactly with `nrIsValidSigWord d sig`. -/
theorem isScalarWord_nrDecodeSigPair (d : F.Desc) (sig : List Bool) :
    (F.isScalarWord d (nrDecodeSigPair sig).1 && F.isScalarWord d (nrDecodeSigPair sig).2) =
      F.nrIsValidSigWord d sig := by
  dsimp only [nrDecodeSigPair, nrIsValidSigWord]
  split_ifs with h
  · simp only [h, Bool.true_and]
  · simp only [Bool.eq_false_iff.mpr h, Bool.false_and, isScalarWord_false_singleton]

/-- `nrDecodeSigPair` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_nrDecodeSigPair :
    ComputableInPolyTime nrDecodeSigPair encBits (encProd encBits encBits) := by
  have hdec := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have hreenc : ComputableInPolyTime
      (fun sig => encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode sig))
      encBits encBits := hdec.of_enc_eq fun _ => rfl
  have hframe : ComputableInPolyTime
      (fun sig => encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode sig) == sig)
      encBits encBool :=
    (hreenc.decide_eq' (ComputableInPolyTime.id' (encIn := encBits))).of_enc_eq fun a =>
      congrArg encBool (by rw [beq_eq_decide])
  exact (hframe.ite hdec (ComputableInPolyTime.const ([false], [false]))).of_enc_eq fun _ => rfl

/-! ### Bit-level arithmetic kernels and polynomial-time certificates -/

/-- Bit-level commitment recovery kernel for Nyberg–Rueppel signatures: given
`(d, pk, rWord, sWord)`, reduce both scalar exponents modulo `F.order d` and compute the encoded
group element `s • g + r • pk`. Callers handling untrusted public keys must validate canonical
subgroup membership (`CanonicalElemMembership.isElem`) before invoking this kernel, as
`nrROMRecover`, `nrROMVerify`, and `nrEncodedROMScheme` do. -/
def nrRecoverCommitBits (input : F.Desc × List Bool × List Bool × List Bool) : List Bool :=
  let (d, pk, rWord, sWord) := input
  let q := F.order d
  F.add (d, F.smul (d, ofBits sWord % q, F.encode d (F.generator d)),
    F.smul (d, ofBits rWord % q, pk))

/-- **Bit-level Nyberg–Rueppel commitment recovery is computable in polynomial time**. -/
@[fun_prop]
theorem computableInPolyTime_nrRecoverCommitBits :
    ComputableInPolyTime F.nrRecoverCommitBits F.encSchnorrBitsInput encBits := by
  realize_ppt [nrRecoverCommitBits]

/-- On an encoded public key `pk = F.encode d u`, `nrRecoverCommitBits` computes the encoding of
`s • g + r • u`. -/
@[simp] theorem nrRecoverCommitBits_encode (d : F.Desc) (u : F.Carrier d)
    (rWord sWord : List Bool) :
    F.nrRecoverCommitBits (d, F.encode d u, rWord, sWord) =
      F.encode d ((ofBits sWord : ZMod (F.order d)) • F.generator d +
        (ofBits rWord : ZMod (F.order d)) • u) := by
  simp only [nrRecoverCommitBits, F.smul_encode, F.add_encode, ZMod.natCast_mod]

/-- Bit-level Nyberg–Rueppel signing arithmetic (raw unguarded, omitting the `r ≠ 0` retry guard
of `Protocols.NybergRueppelSig.sign?`): given `(d, sk, msg, nonce, roOut)`, compute
`(r.bits, s.bits)` with `r = (ofBits msg + ofBits roOut) mod q` and
`s = (nonce - r * sk) mod q`. -/
def nrSignCoins (input : F.Desc × List Bool × List Bool × List Bool × List Bool) :
    List Bool × List Bool :=
  let (d, sk, msg, nonce, roOut) := input
  let q := F.order d
  let r := (ofBits msg + ofBits roOut) % q
  let s := (q + ofBits nonce % q - (r * (ofBits sk % q)) % q) % q
  (r.bits, s.bits)

/-- On encoded scalars `x, k : ZMod (F.order d)`, `nrSignCoins` produces the encoded
Nyberg–Rueppel signature scalars matching `NybergRueppelSig.sign`. -/
@[simp] theorem nrSignCoins_encScalar (d : F.Desc) (x k : ZMod (F.order d))
    (msg roOut : List Bool) :
    F.nrSignCoins (d, F.encScalar d x, msg, F.encScalar d k, roOut) =
      (F.encScalar d ((ofBits msg : ZMod (F.order d)) + (ofBits roOut : ZMod (F.order d))),
        F.encScalar d (k - ((ofBits msg : ZMod (F.order d)) +
          (ofBits roOut : ZMod (F.order d))) * x)) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simp only [nrSignCoins, encScalar, Function.Embedding.coeFn_mk, encNat_apply, ofBits_bits]
  refine Prod.ext (congrArg Nat.bits ?_) (congrArg Nat.bits ?_)
  · rw [← ZMod.val_natCast, Nat.cast_add]
  · rw [← ZMod.val_natCast, ← ZMod.natCast_mod, Nat.add_comm (F.order d),
      ZMod.natCast_add_sub_mod_eq_sub]
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, ZMod.natCast_zmod_val]

/-- Direct link to `Protocols.NybergRueppelSig.sign` when the oracle map is `ofBits ∘ f`. -/
theorem nrSignCoins_eq_nybergRueppelSig_sign (d : F.Desc) (f : F.Carrier d → List Bool)
    (x k : ZMod (F.order d)) (msg : List Bool) :
    let sig := Protocols.NybergRueppelSig.sign (F.generator d) (fun pt => ofBits (f pt))
      x (ofBits msg) k
    F.nrSignCoins (d, F.encScalar d x, msg, F.encScalar d k, f (k • F.generator d)) =
      (F.encScalar d sig.r, F.encScalar d sig.s) := by
  simp [nrSignCoins_encScalar, Protocols.NybergRueppelSig.sign]

/-- **Bit-level Nyberg–Rueppel signing arithmetic is computable in polynomial time**. -/
@[fun_prop]
theorem computableInPolyTime_nrSignCoins :
    ComputableInPolyTime F.nrSignCoins
      (encProd F.encDesc (encProd encBits encNRBitsTriple))
      (encProd encBits encBits) := by
  realize_ppt [nrSignCoins]

/-- Bit-level message recovery from `(d, msgWidth, rWord, roOut)` (raw unguarded, omitting the
`r ≠ 0` check of `Protocols.NybergRueppelSig.recover?`): reject non-canonical `rWord` failing
`isScalarWord`, otherwise compute `mVal = (r - roOut) mod q` and, if `mVal < 2 ^ msgWidth`,
emit its `msgWidth`-bit word. -/
def nrRecoverMsg (input : F.Desc × ℕ × List Bool × List Bool) : Option (List Bool) :=
  let (d, msgWidth, rWord, roOut) := input
  if F.isScalarWord d rWord then
    let q := F.order d
    let mVal := (q + ofBits rWord % q - ofBits roOut % q) % q
    if mVal < 2 ^ msgWidth then some (Cslib.BitString.lowBits msgWidth mVal) else none
  else
    none

/-- **Bit-level Nyberg–Rueppel message recovery is computable in polynomial time** when `msgWidth`
is given in unary. -/
@[fun_prop]
theorem computableInPolyTime_nrRecoverMsg :
    ComputableInPolyTime F.nrRecoverMsg
      (encProd F.encDesc encNRUnaryBitsPair)
      (encSilentOption encBits) := by
  realize_ppt [nrRecoverMsg]

/-- Check whether `nrRecoverMsg` recovers `msg`. -/
def nrSigVerifyBits (input : F.Desc × ℕ × List Bool × List Bool × List Bool) : Bool :=
  let (d, msgWidth, msg, rWord, roOut) := input
  F.nrRecoverMsg (d, msgWidth, rWord, roOut) == some msg

/-- **Bit-level Nyberg–Rueppel signature verification check is computable in polynomial time**. -/
@[fun_prop]
theorem computableInPolyTime_nrSigVerifyBits :
    ComputableInPolyTime F.nrSigVerifyBits
      (encProd F.encDesc (encProd encUnary encNRBitsTriple))
      encBool := by
  fun_prop [nrSigVerifyBits]

/-- Forward implication of `nrRecoverMsg_eq_some_iff` without any upper bound on `2 ^ msgWidth`. -/
theorem eq_of_nrRecoverMsg_eq_some (d : F.Desc) (msgWidth : ℕ)
    {msg rWord roOut : List Bool}
    (h : F.nrRecoverMsg (d, msgWidth, rWord, roOut) = some msg) :
    msg.length = msgWidth ∧
      (ofBits rWord : ZMod (F.order d)) - (ofBits roOut : ZMod (F.order d)) =
        (ofBits msg : ZMod (F.order d)) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  simp only [nrRecoverMsg] at h
  split_ifs at h with _ hlt
  obtain rfl := Option.some.inj h
  exact ⟨Cslib.BitString.length_lowBits _ _, by
    rw [ofBits_lowBits hlt, Nat.add_comm (F.order d), ZMod.natCast_add_sub_mod_eq_sub,
      ZMod.natCast_mod]⟩

/-- Characterization of `nrRecoverMsg (d, msgWidth, rWord, roOut) = some msg` in terms of
canonical scalar validity and `ZMod (F.order d)`. -/
theorem nrRecoverMsg_eq_some_iff (d : F.Desc) {msgWidth : ℕ} (hmw : 2 ^ msgWidth ≤ F.order d)
    (msg rWord roOut : List Bool) :
    F.nrRecoverMsg (d, msgWidth, rWord, roOut) = some msg ↔
      F.isScalarWord d rWord = true ∧
        msg.length = msgWidth ∧
        (ofBits rWord : ZMod (F.order d)) - (ofBits roOut : ZMod (F.order d)) =
          (ofBits msg : ZMod (F.order d)) := by
  refine ⟨fun h => ?_, ?_⟩
  · have hsc : F.isScalarWord d rWord = true := by
      simp only [nrRecoverMsg] at h
      split_ifs at h with hsc _
      exact hsc
    exact ⟨hsc, F.eq_of_nrRecoverMsg_eq_some d msgWidth h⟩
  · rintro ⟨hsc, rfl, heq⟩
    have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
    have hm : (F.order d + ofBits rWord % F.order d - ofBits roOut % F.order d) % F.order d =
        ofBits msg := by
      rw [← ZMod.val_natCast, ← ZMod.natCast_mod, Nat.add_comm (F.order d),
        ZMod.natCast_add_sub_mod_eq_sub, ZMod.natCast_mod, heq,
        ZMod.val_natCast_of_lt ((ofBits_lt_two_pow msg).trans_le hmw)]
    dsimp only [nrRecoverMsg]
    rw [ite_eq_left hsc, hm, ite_eq_left (ofBits_lt_two_pow msg), ofBits_eq_lsbValue,
      Cslib.BitString.lowBits_lsbValue]

/-- Forward implication of `nrSigVerifyBits = true`. -/
theorem eq_of_nrSigVerifyBits_eq_true (d : F.Desc) (msgWidth : ℕ)
    {msg rWord roOut : List Bool}
    (h : F.nrSigVerifyBits (d, msgWidth, msg, rWord, roOut) = true) :
    msg.length = msgWidth ∧
      (ofBits rWord : ZMod (F.order d)) - (ofBits roOut : ZMod (F.order d)) =
        (ofBits msg : ZMod (F.order d)) :=
  F.eq_of_nrRecoverMsg_eq_some d msgWidth (by simpa [nrSigVerifyBits] using h)

/-! ### Native `FunctionOracleComp` signing, recovery, and verification -/

/-- Native sampled Nyberg–Rueppel signing: if `msg` has length `msgWidth`, sample an exponent `k`,
query the random oracle at `encode (k • g)`, read `width` bits, and emit the framed signature pair
`(r.bits, s.bits)`; otherwise return the dummy framed pair without touching the oracle. -/
noncomputable def nrROMSign (n : ℕ) (d : F.Desc) (width msgWidth : ℕ) (sk msg : List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  if msg.length == msgWidth then do
    let k ← ProbOracleComp.sample (F.sampleExp n d)
    let nonce := (k % F.order d).bits
    let K := F.schnorrCommitBits (d, nonce)
    let c ← List.take width <$> ProbOracleComp.query ((), K)
    return encProd encBits encBits (F.nrSignCoins (d, sk, msg, nonce, c))
  else
    return encProd encBits encBits ([], [])

/-- Native Nyberg–Rueppel message recovery from `(pk, sig)`: validate canonical subgroup
membership of `pk` via `cm.isElem d pk` and canonical framing plus reduced `< F.order d` scalar
encodings of `sig` via `nrIsValidSigWord`, then recover `K = s • g + r • pk`, query the random
oracle at `K`, and decode `r - c` if below `2 ^ msgWidth`. Invalid keys or signatures return `none`
immediately without querying the oracle. -/
def nrROMRecover (cm : CanonicalElemMembership F) (d : F.Desc) (width msgWidth : ℕ)
    (pk sig : List Bool) : FunctionOracleComp Unit (Option (List Bool)) :=
  if cm.isElem d pk && F.nrIsValidSigWord d sig then do
    let rs := (Decoder.bits.pair Decoder.bits).decode sig
    let K := F.nrRecoverCommitBits (d, pk, rs.1, rs.2)
    let c ← List.take width <$> ProbOracleComp.query ((), K)
    return F.nrRecoverMsg (d, msgWidth, rs.1, c)
  else
    return none

/-- Native Nyberg–Rueppel verification: check whether `nrROMRecover` returns `some msg`. -/
def nrROMVerify (cm : CanonicalElemMembership F) (d : F.Desc) (width msgWidth : ℕ)
    (pk msg sig : List Bool) : FunctionOracleComp Unit Bool :=
  (· == some msg) <$> F.nrROMRecover cm d width msgWidth pk sig

/-- Any non-group public key failing `cm.isElem d pk` is rejected immediately by `nrROMRecover`
with zero oracle queries. -/
theorem nrROMRecover_of_isElem_eq_false (cm : CanonicalElemMembership F) (d : F.Desc)
    (width msgWidth : ℕ) {pk : List Bool} (hpk : cm.isElem d pk = false) (sig : List Bool) :
    F.nrROMRecover cm d width msgWidth pk sig = pure none := by
  simp [nrROMRecover, hpk]

/-- Any non-group public key failing `cm.isElem d pk` is rejected immediately by `nrROMVerify`
with zero oracle queries. -/
theorem nrROMVerify_of_isElem_eq_false (cm : CanonicalElemMembership F) (d : F.Desc)
    (width msgWidth : ℕ) {pk : List Bool} (hpk : cm.isElem d pk = false) (msg sig : List Bool) :
    F.nrROMVerify cm d width msgWidth pk msg sig = pure false := by
  simp [nrROMVerify, F.nrROMRecover_of_isElem_eq_false cm d width msgWidth hpk sig]

/-- Any non-canonical signature failing `nrIsValidSigWord d sig` is rejected immediately by
`nrROMRecover` with zero oracle queries. -/
theorem nrROMRecover_of_isValidSigWord_eq_false (cm : CanonicalElemMembership F) (d : F.Desc)
    (width msgWidth : ℕ) (pk : List Bool) {sig : List Bool}
    (hsig : F.nrIsValidSigWord d sig = false) :
    F.nrROMRecover cm d width msgWidth pk sig = pure none := by
  simp [nrROMRecover, hsig]

/-- Any non-canonical signature failing `nrIsValidSigWord d sig` is rejected immediately by
`nrROMVerify` with zero oracle queries. -/
theorem nrROMVerify_of_isValidSigWord_eq_false (cm : CanonicalElemMembership F) (d : F.Desc)
    (width msgWidth : ℕ) (pk msg : List Bool) {sig : List Bool}
    (hsig : F.nrIsValidSigWord d sig = false) :
    F.nrROMVerify cm d width msgWidth pk msg sig = pure false := by
  simp [nrROMVerify, F.nrROMRecover_of_isValidSigWord_eq_false cm d width msgWidth pk hsig]

/-- The actual Nyberg–Rueppel signer is uniformly strict oracle-PPT. -/
theorem isOraclePPTOn_nrROMSign :
    IsOraclePPTOn
      (encProd encUnary (encProd F.encDesc (encProd encUnary encNRUnaryBitsPair))) encBits
      (fun p : ℕ × F.Desc × ℕ × ℕ × List Bool × List Bool =>
        F.nrROMSign p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  ppt [PrimeOrderGroupFamily.nrROMSign]

/-- The native Nyberg–Rueppel message-recovery algorithm is uniformly strict oracle-PPT. -/
theorem isOraclePPTOn_nrROMRecover (cm : CanonicalElemMembership F) :
    IsOraclePPTOn
      (encProd F.encDesc (encProd encUnary encNRUnaryBitsPair))
      (encSilentOption encBits)
      (fun p : F.Desc × ℕ × ℕ × List Bool × List Bool =>
        F.nrROMRecover cm p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have _ := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  ppt [PrimeOrderGroupFamily.nrROMRecover]

/-- The native Nyberg–Rueppel verifier is uniformly strict oracle-PPT. -/
theorem isOraclePPTOn_nrROMVerify (cm : CanonicalElemMembership F) :
    IsOraclePPTOn
      (encProd F.encDesc (encProd encUnary (encProd encUnary encNRBitsTriple))) encBool
      (fun p : F.Desc × ℕ × ℕ × List Bool × List Bool × List Bool =>
        F.nrROMVerify cm p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  have _ := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  ppt [PrimeOrderGroupFamily.nrROMVerify, PrimeOrderGroupFamily.nrROMRecover]

/-! ### ROM signature scheme models and completeness -/

/-- The concrete word interface for Nyberg–Rueppel signatures with explicit key and scalar-nonce
laws. Verification enforces canonical public-key subgroup membership (`cm.isElem d pk`) and
canonical signature framing plus reduced scalars (`nrIsValidSigWord d sig`) before querying
`nrRecoverCommitBits` and running `nrSigVerifyBits`. -/
noncomputable def nrEncodedROMScheme (cm : CanonicalElemMembership F)
    (d : F.Desc) (width msgWidth : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (nonceLaw : PMF (ZMod (F.order d))) :
    Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (BitString width) where
  keyGen := keyLaw
  SignCoins := ZMod (F.order d)
  signCoins _ _ := nonceLaw
  sign sk msg k :=
    if msg.length == msgWidth then
      (fun c => encProd encBits encBits
        (F.nrSignCoins (d, sk, msg, F.encScalar d k, List.ofFn c))) <$>
        query (F.schnorrCommitBits (d, F.encScalar d k))
    else pure (encProd encBits encBits ([], []))
  verify pk msg sig :=
    if cm.isElem d pk && F.nrIsValidSigWord d sig then
      let rs := (Decoder.bits.pair Decoder.bits).decode sig
      (fun c => F.nrSigVerifyBits (d, msgWidth, msg, rs.1, List.ofFn c)) <$>
        query (F.nrRecoverCommitBits (d, pk, rs.1, rs.2))
    else
      pure false

/-- **The native Nyberg–Rueppel signature scheme in the random-oracle model**: keys come from
`schnorrSigKeyGen`, nonces from `sampleExp`, and verification validates public-key subgroup
membership via `cm` and canonical signature words via `nrIsValidSigWord`. -/
noncomputable def nrNativeROMScheme (cm : CanonicalElemMembership F)
    (n : ℕ) (d : F.Desc) (width msgWidth : ℕ) :
    Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (BitString width) :=
  F.nrEncodedROMScheme cm d width msgWidth (ProbComp.eval (F.schnorrSigKeyGen n d))
    ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)

/-- The native signer realizes `nrEncodedROMScheme` (and in particular `nrNativeROMScheme`) with
the actual scalar-nonce law, retaining arbitrary external state under any typed-width hash
handler. -/
theorem runWith_nrROMSign_encoded (cm : CanonicalElemMembership F)
    (d : F.Desc) {width : ℕ} (msgWidth : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (n : ℕ) (sk msg : List Bool)
    {Store : Type} (reply : List Bool → StateT Store PMF (BitString width)) (state : Store) :
    ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
      (F.nrROMSign n d width msgWidth sk msg) state =
      ((F.nrEncodedROMScheme cm d width msgWidth keyLaw
        ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)).signCoins sk msg).bind
          fun k => OracleComp.runWith reply
            ((F.nrEncodedROMScheme cm d width msgWidth keyLaw
              ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)).sign sk msg k)
            state := by
  simp only [nrROMSign, nrEncodedROMScheme]
  split_ifs
  · simp only [runWith_norm, pmf_norm, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
    rw [show (k % F.order d).bits = F.encScalar d k by simp [encScalar, ZMod.val_natCast]]
    exact congrArg (PMF.map · _) <| funext fun ⟨c, st⟩ => by simp [List.take_of_length_le]
  · simp only [runWith_norm, pmf_norm, PMF.bind_const]

/-- The native message-recovery algorithm realizes the guarded encoded recovery query for every
public key and signature word and every starting state under any typed-width hash handler. -/
theorem runWith_nrROMRecover_encoded (cm : CanonicalElemMembership F)
    (d : F.Desc) {width : ℕ} (msgWidth : ℕ)
    (pk sig : List Bool) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString width)) (state : Store) :
    ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
      (F.nrROMRecover cm d width msgWidth pk sig) state =
      if cm.isElem d pk && F.nrIsValidSigWord d sig then
        let rs := (Decoder.bits.pair Decoder.bits).decode sig
        OracleComp.runWith reply
          ((fun c => F.nrRecoverMsg (d, msgWidth, rs.1, List.ofFn c)) <$>
            query (F.nrRecoverCommitBits (d, pk, rs.1, rs.2))) state
      else
        PMF.pure (none, state) := by
  simp only [nrROMRecover]
  split_ifs
  · simp only [runWith_norm, pmf_norm, Function.comp_def]
    exact congrArg (PMF.map · _) <| funext fun ⟨c, st⟩ => by simp [List.take_of_length_le]
  · simp only [runWith_norm]

/-- The native verifier realizes `nrEncodedROMScheme` (and in particular `nrNativeROMScheme`) for
every public key and outer signature word and every starting state under any typed-width hash
handler. -/
theorem runWith_nrROMVerify_encoded (cm : CanonicalElemMembership F)
    (d : F.Desc) {width : ℕ} (msgWidth : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (nonceLaw : PMF (ZMod (F.order d)))
    (pk msg sig : List Bool) {Store : Type}
    (reply : List Bool → StateT Store PMF (BitString width)) (state : Store) :
    ProbOracleComp.runWith
      (fun (q : Unit × List Bool) st => (reply q.2 st).map (Prod.map List.ofFn id))
      (F.nrROMVerify cm d width msgWidth pk msg sig) state =
      OracleComp.runWith reply
        ((F.nrEncodedROMScheme cm d width msgWidth keyLaw nonceLaw).verify pk msg sig) state := by
  simp only [nrROMVerify, nrEncodedROMScheme, nrSigVerifyBits, runWith_norm, pmf_norm,
    F.runWith_nrROMRecover_encoded]
  split_ifs
  · simp only [runWith_norm, pmf_norm]
    rfl
  · simp [runWith_norm, pmf_norm]

/-- Ideal word Nyberg–Rueppel scheme with group-carrier public keys and uniform keys and nonces.
Verification enforces canonical reduced scalar encodings on both signature components. -/
noncomputable def nrWordROMScheme (d : F.Desc) (width msgWidth : ℕ) :
    Scheme (F.Carrier d) (ZMod (F.order d) × F.Carrier d) (List Bool)
      (List Bool × List Bool) (List Bool) (BitString width) where
  keyGen := (schnorrKeyGen (F.generator d)).map fun p => (p.2, p)
  SignCoins := ZMod (F.order d)
  signCoins _ _ := PMF.uniformOfFintype (ZMod (F.order d))
  sign sk msg k :=
    if msg.length == msgWidth then
      (fun c => F.nrSignCoins (d, F.encScalar d sk.1, msg, F.encScalar d k, List.ofFn c)) <$>
        query (F.encode d (k • F.generator d))
    else pure ([], [])
  verify u msg sig :=
    if F.isScalarWord d sig.1 && F.isScalarWord d sig.2 then
      (fun c => F.nrSigVerifyBits (d, msgWidth, msg, sig.1, List.ofFn c)) <$>
        query (F.nrRecoverCommitBits (d, F.encode d u, sig.1, sig.2))
    else
      pure false

/-- Under a shared lazy random oracle, signing an admissible `msgWidth`-bit message and recovering
from the resulting signature yields `some msg` from any starting cache. -/
theorem nrWordROMScheme_recover_of_sign (d : F.Desc) {width msgWidth : ℕ}
    (hmw : 2 ^ msgWidth ≤ F.order d)
    (x k : ZMod (F.order d)) (msg : List Bool) (hmsg : msg.length = msgWidth)
    (cache : List (List Bool × BitString width))
    {rWord sWord : List Bool} {sigCache : List (List Bool × BitString width)}
    (hsigned : ((rWord, sWord), sigCache) ∈ ((interpret (oracle (BitString width))
      ((F.nrWordROMScheme d width msgWidth).sign (x, x • F.generator d) msg k)).run
        cache).support)
    {recOut : Option (List Bool) × List (List Bool × BitString width)}
    (hrec : recOut ∈ ((interpret (oracle (BitString width))
      ((fun c => F.nrRecoverMsg (d, msgWidth, rWord, List.ofFn c)) <$>
        query (F.nrRecoverCommitBits (d, F.encode d (x • F.generator d),
          rWord, sWord)))).run sigCache).support) :
    recOut.1 = some msg := by
  simp only [nrWordROMScheme, beq_iff_eq.mpr hmsg, ↓reduceIte, interp_norm, pmf_norm,
    nrSignCoins_encScalar, PMF.mem_support_map_iff, Prod.mk.injEq] at hsigned
  obtain ⟨⟨c, _⟩, hc, ⟨rfl, rfl⟩, rfl⟩ := hsigned
  dsimp only [oracle, StateT.run] at hc
  have hlu := (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _ _ _ _ _ _ hc).1
  simp only [nrRecoverCommitBits_encode, encScalar, Function.Embedding.coeFn_mk, encNat_apply,
    ofBits_bits, ZMod.natCast_zmod_val, smul_smul, ← add_smul, sub_add_cancel, interp_norm,
    pmf_norm, run_oracle_of_lookup_eq_some hlu, PMF.mem_support_pure_iff] at hrec
  exact hrec ▸ (F.nrRecoverMsg_eq_some_iff d hmw msg _ _).mpr
    ⟨F.isScalarWord_encScalar d _, hmsg, by simp [ofBits_bits]⟩

/-- Honest Nyberg–Rueppel signatures on `msgWidth`-bit messages verify with probability `1` under
the shared lazy random oracle whenever `2 ^ msgWidth ≤ F.order d`. -/
theorem nrWordROMScheme_correctOn (d : F.Desc) {width msgWidth : ℕ}
    (hmw : 2 ^ msgWidth ≤ F.order d) :
    (F.nrWordROMScheme d width msgWidth).CorrectOn (fun msg => msg.length = msgWidth) := by
  rintro ⟨u, ⟨x, u'⟩⟩ hkey msg hmsg k _ cache ⟨⟨rWord, sWord⟩, sigCache⟩ hsigned verified hverified
  obtain ⟨_, -, rfl, rfl, rfl⟩ := by
    simpa only [nrWordROMScheme, schnorrKeyGen, PMF.map_comp, PMF.mem_support_map_iff,
      Prod.mk.injEq] using hkey
  have hcanon : F.isScalarWord d rWord = true ∧ F.isScalarWord d sWord = true := by
    let k' : ZMod (F.order d) := k
    have hs : ((rWord, sWord), sigCache) ∈ ((interpret (oracle (BitString width))
        ((F.nrWordROMScheme d width msgWidth).sign (x, x • F.generator d) msg k')).run
          cache).support := hsigned
    simp only [nrWordROMScheme, beq_iff_eq.mpr hmsg, ↓reduceIte, interp_norm, pmf_norm,
      nrSignCoins_encScalar, PMF.mem_support_map_iff, Prod.mk.injEq] at hs
    obtain ⟨_, _, ⟨rfl, rfl⟩, _⟩ := hs
    exact ⟨F.isScalarWord_encScalar d _, F.isScalarWord_encScalar d _⟩
  obtain ⟨⟨c, cache'⟩, hc, rfl⟩ := by
    simpa only [nrWordROMScheme, hcanon.1, hcanon.2, Bool.and_self, ↓reduceIte, nrSigVerifyBits,
      interp_norm, pmf_norm, PMF.mem_support_map_iff] using hverified
  exact beq_iff_eq.mpr <| F.nrWordROMScheme_recover_of_sign d hmw x k msg hmsg cache hsigned
    (recOut := (_, cache'))
    (by simpa only [interp_norm, pmf_norm, PMF.mem_support_map_iff] using ⟨⟨c, cache'⟩, hc, rfl⟩)

/-! ### Representation adapter and statistical transport -/

/-- Adapt a word forger to `nrWordROMScheme`: encode public keys and signing replies, and
strict-decode the final outer signature via `nrDecodeSigPair` so non-canonical pair framing is
rejected identically in `nrEncodedROMScheme` and `nrWordROMScheme`. -/
def nrDecodedForger (d : F.Desc) {width : ℕ}
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString width)) :
    Forger (F.Carrier d) (List Bool) (List Bool × List Bool) (List Bool) (BitString width) where
  Coins := A.Coins
  coins := A.coins
  forge u coins := Prod.map id nrDecodeSigPair <$>
    interpret (sumHandler
      (fun msg => encProd encBits encBits <$>
        query (spec := ForgerSpec _ _ _ (BitString width)) (Sum.inl msg))
      (fun word => query (spec := ForgerSpec _ _ _ (BitString width)) (Sum.inr word)))
      (A.forge (F.encode d u) coins)

/-- Both call budgets are preserved by `nrDecodedForger`. -/
theorem callBounded_nrDecodedForger (d : F.Desc) {width : ℕ}
    {A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString width)} {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) : (F.nrDecodedForger d A).CallBounded Qs Qro := fun u coins =>
  ⟨(isCostBounded_map_iff _ _ _).mpr
      ((isCostBounded_map_iff _ _ _).mp (F.callBounded_schnorrDecodedForger d hA u coins).1),
    (isCostBounded_map_iff _ _ _).mpr
      ((isCostBounded_map_iff _ _ _).mp (F.callBounded_schnorrDecodedForger d hA u coins).2)⟩

private theorem nrEncodedROMScheme_verify_encode (cm : CanonicalElemMembership F)
    (d : F.Desc) (width msgWidth : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (nonceLaw : PMF (ZMod (F.order d)))
    (u : F.Carrier d) (msg sig : List Bool) :
    (F.nrEncodedROMScheme cm d width msgWidth keyLaw nonceLaw).verify (F.encode d u) msg sig =
      (F.nrWordROMScheme d width msgWidth).verify u msg (nrDecodeSigPair sig) := by
  simp only [nrEncodedROMScheme, nrWordROMScheme, cm.isElem_encode, Bool.true_and,
    F.isScalarWord_nrDecodeSigPair]
  split_ifs with h
  · have hframe : encProd encBits encBits ((Decoder.bits.pair Decoder.bits).decode sig) == sig := by
      simp only [nrIsValidSigWord, Bool.and_eq_true] at h
      exact h.1.1
    simp only [nrDecodeSigPair, hframe, ↓reduceIte]
  · rfl

/-- Exact equality of the ideal EUF-CMA games after changing key and signature representations. -/
theorem eufCmaGame_nrEncodedROMScheme_eq (cm : CanonicalElemMembership F)
    (d : F.Desc) (width msgWidth : ℕ)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString width)) :
    eufCmaGame (F.nrEncodedROMScheme cm d width msgWidth (F.schnorrIdealKeyGen d)
      (PMF.uniformOfFintype (ZMod (F.order d)))) A =
      eufCmaGame (F.nrWordROMScheme d width msgWidth) (F.nrDecodedForger d A) := by
  unfold eufCmaGame
  rw [show (F.nrEncodedROMScheme cm d width msgWidth (F.schnorrIdealKeyGen d)
      (PMF.uniformOfFintype (ZMod (F.order d)))).keyGen =
      ((F.nrWordROMScheme d width msgWidth).keyGen).map fun (pk, sk, _) =>
        (F.encode d pk, F.encScalar d sk) by
    simp only [nrEncodedROMScheme, schnorrIdealKeyGen, nrWordROMScheme, schnorrKeyGen, PMF.map_comp]
    rfl]
  simp only [pmf_norm, ← OracleComp.runWith_eq_run_interpret, nrDecodedForger, runWith_map]
  refine PMF.bind_congr_on_support _ _ _ fun keys _ =>
    PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  have hrun :
      runWith (handler (F.nrWordROMScheme d width msgWidth) keys.2)
          (interpret (sumHandler
            (fun msg => encProd encBits encBits <$>
              query (spec := ForgerSpec _ _ _ (BitString width)) (Sum.inl msg))
            (fun word => query (spec := ForgerSpec _ _ _ (BitString width)) (Sum.inr word)))
            (A.forge (F.encode d keys.1) coins)) ([], []) =
        runWith (handler (F.nrEncodedROMScheme cm d width msgWidth (F.schnorrIdealKeyGen d)
            (PMF.uniformOfFintype (ZMod (F.order d)))) (F.encScalar d keys.2.1))
          (A.forge (F.encode d keys.1) coins) ([], []) := by
    rw [← OracleComp.substitute_eq_interpret, OracleComp.runWith_substitute]
    congr 1
    funext q st
    cases q with
    | inl msg =>
      simp only [sumHandler, handler, nrEncodedROMScheme, nrWordROMScheme, runWith_norm, pmf_norm,
        ← OracleComp.runWith_eq_run_interpret]
      refine PMF.bind_congr_on_support _ _ _ fun k _ => ?_
      split_ifs <;> simp [schnorrCommitBits_encScalar, runWith_norm, pmf_norm, Function.comp_def]
    | inr word => simp [sumHandler, handler]
  rw [hrun]
  refine PMF.bind_congr_on_support _ _ _ fun out _ => ?_
  simp only [Prod.map, id_eq, nrEncodedROMScheme_verify_encode]

/-- Adaptive signing pays one sampler error per signing request, retaining all output and state. -/
theorem closeTo_runWith_nrEncodedROMScheme (cm : CanonicalElemMembership F)
    (d : F.Desc) (n width msgWidth : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (sk : List Bool) {α : Type}
    (program : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString width)) α)
    {Qs : ℕ} (h : IsCostBounded signingCost program Qs)
    (state : List (List Bool × BitString width) × List (List Bool)) :
    CloseTo
      (runWith (handler (F.nrEncodedROMScheme cm d width msgWidth keyLaw
        ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)) sk) program state)
      (runWith (handler (F.nrEncodedROMScheme cm d width msgWidth keyLaw
        (PMF.uniformOfFintype (ZMod (F.order d)))) sk) program state)
      (Qs * (1 / 2 ^ n : ℝ≥0)) := by
  let S := F.nrEncodedROMScheme cm d width msgWidth keyLaw (PMF.uniformOfFintype (ZMod (F.order d)))
  refine h.closeTo_runWith (fun
    | .inl msg, st => by
      simpa only [signingCost, Nat.cast_one, one_mul, handler, nrEncodedROMScheme, S, pmf_norm,
        OracleComp.runWith_eq_run_interpret] using
        (F.closeTo_uniform_sampleExp n d).symm.bind_left fun r =>
          (runWith (oracle (BitString width)) (S.sign sk msg r) st.1).bind fun s =>
            PMF.pure (s.1, (s.2, msg :: st.2))
    | .inr _, _ => by
      simpa only [signingCost, Nat.cast_zero, zero_mul, handler] using CloseTo.refl _)
    state

/-- The actual key and nonce distributions of `nrNativeROMScheme` cost at most `(Qs + 1) / 2^n`
compared to the ideal `nrWordROMScheme` EUF-CMA game. -/
theorem closeTo_eufCmaGame_nrNativeROMScheme (cm : CanonicalElemMembership F)
    (d : F.Desc) (n width msgWidth : ℕ)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString width))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    CloseTo (eufCmaGame (F.nrNativeROMScheme cm n d width msgWidth) A)
      (eufCmaGame (F.nrWordROMScheme d width msgWidth) (F.nrDecodedForger d A))
      ((Qs + 1 : ℕ) * (1 / 2 ^ n : ℝ≥0)) := by
  rw [nrNativeROMScheme, ← F.eufCmaGame_nrEncodedROMScheme_eq cm d width msgWidth A]
  have hhandler (sk : List Bool) :
      handler (F.nrEncodedROMScheme cm d width msgWidth (ProbComp.eval (F.schnorrSigKeyGen n d))
        ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)) sk =
      handler (F.nrEncodedROMScheme cm d width msgWidth (F.schnorrIdealKeyGen d)
        ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)) sk :=
    funext fun q => funext fun _ => by cases q <;> rfl
  rw [show ((Qs + 1 : ℕ) * (1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) = (1 / 2 ^ n : ℝ≥0) + Qs * (1 / 2 ^ n : ℝ≥0) by
    simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]]
  simp only [eufCmaGame, hhandler, pmf_norm,
    List.contains_beq_congr instBEqOfDecidableEq List.instBEq,
    ← OracleComp.runWith_eq_run_interpret]
  exact (F.closeTo_schnorrSigKeyGen n d).symm.bind fun keys _ =>
    CloseTo.bind_right A.coins fun coins _ =>
      (F.closeTo_runWith_nrEncodedROMScheme cm d n width msgWidth (F.schnorrIdealKeyGen d) keys.2
        (A.forge keys.1 coins) (hA keys.1 coins).1 ([], [])).bind_left _

/-- Native EUF-CMA forger transport: extract one saved-coin replay machine, polynomial budget
`savedCoinBudget c e keyC keyD n`, and statistical bound `(budget + 1) / 2 ^ n` to
`nrWordROMScheme`. -/
theorem exists_closeTo_wordEufCmaGame_nrNativeROMScheme (cm : CanonicalElemMembership F)
    (description : ℕ → F.Desc)
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    (width msgWidth : ℕ → ℕ)
    {program : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)}
    (hprogram : IsOraclePPT (encProd encBits encBits) program) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ),
      IsOraclePPTOn encReplayInput (encProd encBits encBits)
        (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word))
          c e keyC keyD) ∧
      ∀ n,
        let A := savedCoinForger machine (encBitString (width n)) c e keyC keyD n
        let budget := savedCoinBudget c e keyC keyD n
        A.CallBounded budget budget ∧
        CloseTo
          (wordEufCmaGame (encBitString (width n))
            (F.nrNativeROMScheme cm n (description n) (width n) (msgWidth n)) (program n))
          (eufCmaGame (F.nrWordROMScheme (description n) (width n) (msgWidth n))
            (F.nrDecodedForger (description n) A))
          ((budget + 1 : ℕ) * (1 / 2 ^ n : ℝ≥0)) := by
  obtain ⟨genC, genD, hgenLength⟩ := F.isPPTOn_schnorrSigKeyGen.length_le
  obtain ⟨keyC, keyD, hinputBound⟩ := polynomiallyBounded_iff_le.mp <|
    show PolynomiallyBounded fun n =>
        genC * (2 * n + 1 + (F.encDesc (description n)).length + 1) ^ genD by fun_prop
  obtain ⟨k, Control, hfinite, machine, c, e, hefficient, hgame⟩ :=
    exists_eufCmaGame_savedCoinForger (gen := fun n => F.schnorrSigKeyGen n (description n))
      (fun n keys hkeys => (length_le_encProd_left encBits encBits keys).trans <|
        (hgenLength (n, description n) keys hkeys).trans <| by
          simpa only [length_encProd, encUnary_apply, List.length_replicate] using hinputBound n)
      hprogram
  exact ⟨k, Control, hfinite, machine, c, e, keyC, keyD, hefficient, fun n =>
    let ⟨hbudget, heq⟩ := hgame n _ _ _ rfl
    ⟨hbudget, heq ▸ F.closeTo_eufCmaGame_nrNativeROMScheme cm (description n) n (width n)
      (msgWidth n) _ hbudget⟩⟩

/-! ### Positive and negative validation boundary witnesses -/

/-- Positive boundary witness: canonical group public keys and canonically framed reduced scalar
signatures satisfy both `cm.isElem` and `nrIsValidSigWord`. -/
private example (cm : CanonicalElemMembership F) (d : F.Desc) (u : F.Carrier d)
    (r s : ZMod (F.order d)) :
    cm.isElem d (F.encode d u) = true ∧
      F.nrIsValidSigWord d (encProd encBits encBits (F.encScalar d r, F.encScalar d s)) = true :=
  ⟨cm.isElem_encode d u, (F.nrIsValidSigWord_eq_true_iff d _).mpr ⟨r, s, rfl⟩⟩

/-- Negative boundary witnesses: non-group public keys, shifted (`+ q`) scalars, trailing-`false`
padded scalars, and malformed pair framing (`[]`) are all rejected with zero oracle queries. -/
private example (cm : CanonicalElemMembership F) (d : F.Desc) (width msgWidth : ℕ)
    (pk badPk msg : List Bool) (hbad : cm.isElem d badPk = false)
    (r s : ZMod (F.order d)) :
    F.nrROMVerify cm d width msgWidth badPk msg
        (encProd encBits encBits (F.encScalar d r, F.encScalar d s)) = pure false ∧
      F.nrROMVerify cm d width msgWidth pk msg
        (encProd encBits encBits ((r.val + F.order d).bits, F.encScalar d s)) = pure false ∧
      F.nrROMVerify cm d width msgWidth pk msg
        (encProd encBits encBits (F.encScalar d r ++ [false], F.encScalar d s)) = pure false ∧
      F.nrROMVerify cm d width msgWidth pk msg [] = pure false := by
  have hshift : F.isScalarWord d (r.val + F.order d).bits = false :=
    F.isScalarWord_of_le_ofBits d (by rw [ofBits_bits]; omega)
  have hpad : F.isScalarWord d (F.encScalar d r ++ [false]) = false :=
    F.isScalarWord_append_false d _
  have hframe : F.nrIsValidSigWord d [] = false := by
    simp [nrIsValidSigWord, encProd_apply, delimit]
  exact ⟨F.nrROMVerify_of_isElem_eq_false cm d width msgWidth hbad msg _,
    F.nrROMVerify_of_isValidSigWord_eq_false cm d width msgWidth pk msg
      (by simp only [nrIsValidSigWord_encProd, hshift, Bool.false_and]),
    F.nrROMVerify_of_isValidSigWord_eq_false cm d width msgWidth pk msg
      (by simp only [nrIsValidSigWord_encProd, hpad, Bool.false_and]),
    F.nrROMVerify_of_isValidSigWord_eq_false cm d width msgWidth pk msg hframe⟩

end Cslib.Crypto.PrimeOrderGroupFamily
