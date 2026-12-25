/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CamenischLysyanskayaSig
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level Camenisch–Lysyanskaya signatures (Scheme A)

Word-level key generation, signing, re-randomization, and pairing-based verification for the
asymmetric `(G₀, G₁, GT)` Camenisch-Lysyanskaya Scheme A signature scheme over a
`BiDecodablePairingGroupFamily` `P`, together with uniform strict-PPT / polynomial-time
certificates, perfect completeness, unconditional word-level message binding, and statistical
re-randomization unlinkability.

Here `P.G₀` is the first source group carrying signatures `(a, b, c)` (with polytime canonical
membership via `P.decode₀`), `P.G₁` is the second source group carrying public keys `(X, Y)` (with
polytime canonical membership via `P.decode₁`), and `P.GT` is the target group. Canonical scalar
messages are little-endian bit strings `msg` such that `encNat (ofBits msg) = msg` and
`ofBits msg < P.G₀.order d`.

## Main definitions

* `Cslib.Crypto.CamenischLysyanskayaSig.toParams`: instantiate algebraic `Params` from a
  `PairingGroupFamily`.
* `Cslib.Crypto.CamenischLysyanskayaSig.WordPublicKey`,
  `Cslib.Crypto.CamenischLysyanskayaSig.encWordPublicKey`,
  `Cslib.Crypto.CamenischLysyanskayaSig.WordSecretKey`,
  `Cslib.Crypto.CamenischLysyanskayaSig.encWordSecretKey`,
  `Cslib.Crypto.CamenischLysyanskayaSig.WordKeyPair`,
  `Cslib.Crypto.CamenischLysyanskayaSig.encWordKeyPair`,
  `Cslib.Crypto.CamenischLysyanskayaSig.WordSig`,
  `Cslib.Crypto.CamenischLysyanskayaSig.encWordSig`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clSigDecoder`: word-level Scheme A key/signature records,
  structure encodings, and total signature decoder.
* `Cslib.Crypto.CamenischLysyanskayaSig.isValidMsg`,
  `Cslib.Crypto.CamenischLysyanskayaSig.decodeMsg`,
  `Cslib.Crypto.CamenischLysyanskayaSig.encodeSig`,
  `Cslib.Crypto.CamenischLysyanskayaSig.decodeSig`,
  `Cslib.Crypto.CamenischLysyanskayaSig.encodePK`: canonical word codecs for messages, signatures,
  and public keys.
* `Cslib.Crypto.CamenischLysyanskayaSig.clKeyGenWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clSignWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clRerandWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clVerifyWord`: word-level Scheme A algorithms.

## Main results

* `Cslib.Crypto.CamenischLysyanskayaSig.isPPTOn_clKeyGenWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.isPPTOn_clSignWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.isPPTOn_clRerandWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.computableInPolyTime_clVerifyWord`: uniform strict-PPT
  and polynomial-time certificates.
* `Cslib.Crypto.CamenischLysyanskayaSig.clVerifyWord_eq_true_iff`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clVerifyWord_iff_verify`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clVerifyWord_clSignWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clVerifyWord_clSignWord_of_clKeyGenWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clVerifyWord_clRerandWord`,
  `Cslib.Crypto.CamenischLysyanskayaSig.clVerifyWord_message_binding`,
  `Cslib.Crypto.CamenischLysyanskayaSig.closeTo_clRerandWord_unlinkable`: soundness, completeness
  over both explicit nonzero keys and the full support of `clKeyGenWord`, re-randomization
  invariance on arbitrary public keys, unconditional word-level message binding, and `2 / 2 ^ n`
  statistical unlinkability on arbitrary public keys.

## Scope

Matches `Cslib.Crypto.CamenischLysyanskayaSig` by admitting all canonical scalars `0 ≤ m < q`
(including `m = 0`) in `isValidMsg`, `decodeMsg`, `clSignWord`, and `clVerifyWord`. `clKeyGenWord`
samples nonzero exponents `x, y` via `sampleNonzeroExp`, matching `clVerifyWord`'s canonical `G₁`
membership (`P.isElem₁`) and non-identity (`≠ P.G₁.encode d 0`) checks on both `pk.pubX` and
`pk.pubY` over a `BiDecodablePairingGroupFamily` so scheme completeness holds across the entire
support of `clKeyGenWord`. Excluding `m = 0` for security over symmetric pairing families
(`G₁ = G₀`, where `sign ⟨x, y⟩ 0 g = ⟨g, y • g, x • g⟩` allows trivial forgery from public key
elements) stays open in `#5293`.
-/

public section

namespace Cslib.Crypto.CamenischLysyanskayaSig

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal Cslib.Probability.PMF

/-! ### Pairing-family instantiation and word records -/

/-- Instantiate algebraic Scheme A parameters from a `PairingGroupFamily` at descriptor `d`. -/
@[expose] def toParams (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Params (P.G₀.order d) (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) where
  g₁ := P.G₀.generator d
  g₂ := P.G₁.generator d
  pair := P.pair d

/-- Word-level Camenisch–Lysyanskaya Scheme A public key `(d, pubX, pubY)`. -/
structure WordPublicKey (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  groupParameters : P.G₀.Desc
  /-- Encoded public key element `X = x • g₁ ∈ G₁`. -/
  pubX : List Bool
  /-- Encoded public key element `Y = y • g₁ ∈ G₁`. -/
  pubY : List Bool

/-- Encoding of `WordPublicKey P` as the framed tuple `(groupParameters, pubX, pubY)`. -/
enc_structure encWordPublicKey (P : PairingGroupFamily) : WordPublicKey P where
  groupParameters : P.G₀.encDesc, pubX : encBits, pubY : encBits

/-- Word-level Camenisch–Lysyanskaya Scheme A secret key `(d, expX, expY)`. -/
structure WordSecretKey (P : PairingGroupFamily) where
  /-- Public pairing-group descriptor. -/
  groupParameters : P.G₀.Desc
  /-- Primary secret exponent residue `x`. -/
  expX : ℕ
  /-- Secondary secret exponent residue `y`. -/
  expY : ℕ

/-- Encoding of `WordSecretKey P` as the framed tuple `(groupParameters, expX, expY)` with binary
exponents. -/
enc_structure encWordSecretKey (P : PairingGroupFamily) : WordSecretKey P where
  groupParameters : P.G₀.encDesc, expX : encNat, expY : encNat

/-- Paired word-level Scheme A public and secret keys generated by `clKeyGenWord`. -/
structure WordKeyPair (P : PairingGroupFamily) where
  /-- Word-level public key. -/
  publicKey : WordPublicKey P
  /-- Word-level secret key. -/
  secretKey : WordSecretKey P

/-- Encoding of `WordKeyPair P` as `(publicKey, secretKey)`. -/
enc_structure encWordKeyPair (P : PairingGroupFamily) : WordKeyPair P where
  publicKey : (encWordPublicKey P), secretKey : (encWordSecretKey P)

/-- Decoded word-level Camenisch–Lysyanskaya Scheme A signature triple `(a, b, c)`. -/
structure WordSig where
  /-- Encoded base element `a`. -/
  a : List Bool
  /-- Encoded element `b = y • a`. -/
  b : List Bool
  /-- Encoded element `c = (x + m * x * y) • a`. -/
  c : List Bool
  deriving DecidableEq

/-- Encoding of `WordSig` as the framed triple `(a, b, c)`. -/
dec_structure encWordSig clSigDecoder : WordSig where
  a : Decoder.bits, b : Decoder.bits, c : Decoder.bits

/-! ### Canonical message, signature, and public-key codecs -/

/-- Boolean test checking whether `msg` is the canonical binary encoding of a natural `< q`. -/
@[expose] def isValidMsg (F : PrimeOrderGroupFamily) (d : F.Desc) (msg : List Bool) : Bool :=
  (encNat (ofBits msg) == msg) && decide (ofBits msg < F.order d)

/-- Partial decoder for canonical scalar messages in `ZMod q`. -/
@[expose] def decodeMsg (F : PrimeOrderGroupFamily) (d : F.Desc) (msg : List Bool) :
    Option (ZMod (F.order d)) :=
  if isValidMsg F d msg then some (ofBits msg : ZMod (F.order d)) else none

/-- `isValidMsg` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isValidMsg (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun p : F.Desc × List Bool => isValidMsg F p.1 p.2)
      (encProd F.encDesc encBits) encBool := by
  polytime [isValidMsg]

/-- Decoding `encNat m` for `m < q` recovers `(m : ZMod q)`. -/
theorem decodeMsg_encNat (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ} (hm : m < F.order d) :
    decodeMsg F d (encNat m) = some (m : ZMod (F.order d)) := by
  simp [decodeMsg, isValidMsg, hm]

/-- Canonical message decoding is injective on accepted words. -/
theorem decodeMsg_injective (F : PrimeOrderGroupFamily) (d : F.Desc)
    {msg₁ msg₂ : List Bool} {m : ZMod (F.order d)}
    (h₁ : decodeMsg F d msg₁ = some m) (h₂ : decodeMsg F d msg₂ = some m) :
    msg₁ = msg₂ := by
  simp only [decodeMsg, isValidMsg, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h₁ h₂
  split_ifs at h₁ with hv₁
  · split_ifs at h₂ with hv₂
    · have hcast : (ofBits msg₁ : ZMod (F.order d)) = (ofBits msg₂ : ZMod (F.order d)) := by
        have := Option.some.inj h₁; have := Option.some.inj h₂; exact this ▸ ‹_›
      have hval := congrArg ZMod.val hcast
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hv₁.2,
        Nat.mod_eq_of_lt hv₂.2] at hval
      rw [← hv₁.1, ← hv₂.1, hval]

/-- Encode a Scheme A signature `(a, b, c)` as a framed word. -/
@[expose] def encodeSig (P : PairingGroupFamily) (d : P.G₀.Desc)
    (σ : Sig (P.G₀.Carrier d)) : List Bool :=
  encWordSig ⟨P.G₀.encode d σ.a, P.G₀.encode d σ.b, P.G₀.encode d σ.c⟩

/-- Canonical partial decoder for Scheme A signatures over a `DecodablePairingGroupFamily`. -/
@[expose] def decodeSig (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (sig : List Bool) : Option (Sig (P.G₀.Carrier d)) :=
  let ws := clSigDecoder.decode sig
  if encWordSig ws == sig then
    match P.decode₀ d ws.a, P.decode₀ d ws.b, P.decode₀ d ws.c with
    | some a, some b, some c => some ⟨a, b, c⟩
    | _, _, _ => none
  else none

/-- Decoding an encoded signature recovers it. -/
theorem decodeSig_encodeSig (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (σ : Sig (P.G₀.Carrier d)) :
    decodeSig P d (encodeSig P.toPairingGroupFamily d σ) = some σ := by
  unfold decodeSig encodeSig
  rw [clSigDecoder.decode_enc]
  simp [P.decode₀_encode]

/-- Canonical signature decoding implies the input word equals `encodeSig`. -/
theorem encodeSig_eq_of_decodeSig_eq_some (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {sig : List Bool} {σ : Sig (P.G₀.Carrier d)} (h : decodeSig P d sig = some σ) :
    sig = encodeSig P.toPairingGroupFamily d σ := by
  unfold decodeSig at h
  rcases hdec : clSigDecoder.decode sig with ⟨aW, bW, cW⟩
  rw [hdec] at h
  dsimp only at h
  split_ifs at h with hframe
  · cases ha : P.decode₀ d aW <;> cases hb : P.decode₀ d bW <;> cases hc : P.decode₀ d cW <;>
      simp only [ha, hb, hc, reduceCtorEq, Option.some.injEq] at h
    subst h
    have heq := beq_iff_eq.mp hframe
    rw [← heq, encodeSig, P.encode_eq_of_decode₀_eq_some ha, P.encode_eq_of_decode₀_eq_some hb,
      P.encode_eq_of_decode₀_eq_some hc]

/-- Encode a Scheme A public key together with its group descriptor `d`. -/
@[expose] def encodePK (P : PairingGroupFamily) (d : P.G₀.Desc)
    (pk : PublicKey (P.G₁.Carrier d)) : WordPublicKey P :=
  ⟨d, P.G₁.encode d pk.X, P.G₁.encode d pk.Y⟩

/-! ### Word-level Scheme A algorithms and efficiency certificates -/

/-- Word-level Scheme A key generation: sample nonzero `x, y` via `sampleNonzeroExp` and return
`⟨⟨d, x • g₁, y • g₁⟩, ⟨d, x, y⟩⟩`. -/
@[expose] noncomputable def clKeyGenWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ProbComp (WordKeyPair P) := do
  let x ← P.G₀.sampleNonzeroExp n d
  let y ← P.G₀.sampleNonzeroExp n d
  let g₁ := P.G₁.encode d (P.G₁.generator d)
  return ⟨⟨d, P.G₁.smul (d, x, g₁), P.G₁.smul (d, y, g₁)⟩, ⟨d, x, y⟩⟩

/-- Word-level Scheme A signing: sample nonzero `r ← sampleNonzeroExp` and compute
`(r • g₀, y • (r • g₀), ((x + m * x * y) % q) • (r • g₀))`. -/
@[expose] noncomputable def clSignWord (P : PairingGroupFamily) (n : ℕ)
    (sk : WordSecretKey P) (msg : List Bool) : ProbComp (List Bool) := do
  let d := sk.groupParameters
  let r ← P.G₀.sampleNonzeroExp n d
  let m := ofBits msg
  let q := P.G₀.order d
  let g₀ := P.G₀.encode d (P.G₀.generator d)
  let aW := P.G₀.smul (d, r, g₀)
  let bW := P.G₀.smul (d, sk.expY % q, aW)
  let e := (sk.expX + m * sk.expX * sk.expY) % q
  let cW := P.G₀.smul (d, e, aW)
  return encWordSig ⟨aW, bW, cW⟩

/-- Word-level Scheme A signature re-randomization: scale each component by nonzero `t`. -/
@[expose] noncomputable def clRerandWord (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (sig : List Bool) : ProbComp (List Bool) := do
  let t ← P.G₀.sampleNonzeroExp n d
  let ws := clSigDecoder.decode sig
  return encWordSig ⟨P.G₀.smul (d, t, ws.a), P.G₀.smul (d, t, ws.b), P.G₀.smul (d, t, ws.c)⟩

/-- Word-level Scheme A pairing verification on `(pk, msg, sig)`, enforcing canonical `G₁`
subgroup membership and non-identity on `pk.pubX` and `pk.pubY` as well as canonical `G₀`
membership and non-identity on `sig.a`. -/
@[expose] def clVerifyWord (P : BiDecodablePairingGroupFamily)
    (pk : WordPublicKey P.toPairingGroupFamily) (msg sig : List Bool) : Bool :=
  let d := pk.groupParameters
  let ws := clSigDecoder.decode sig
  let g₁ := P.G₁.encode d (P.G₁.generator d)
  let zero₁ := P.G₁.encode d 0
  let m := ofBits msg
  isValidMsg P.G₀ d msg &&
    P.isElem₁ (d, pk.pubX) && (pk.pubX != zero₁) &&
    P.isElem₁ (d, pk.pubY) && (pk.pubY != zero₁) &&
    (encWordSig ws == sig) &&
    P.isElem₀ (d, ws.a) && P.isElem₀ (d, ws.b) && P.isElem₀ (d, ws.c) &&
    (ws.a != P.G₀.encode d 0) &&
    (P.pairEncoded (d, ws.a, pk.pubY) == P.pairEncoded (d, ws.b, g₁)) &&
    (P.pairEncoded (d, P.G₀.add (d, ws.a, P.G₀.smul (d, m, ws.b)), pk.pubX) ==
      P.pairEncoded (d, ws.c, g₁))

/-- `clKeyGenWord` is uniformly strict PPT whenever `n` and `d` are computable in polynomial
time. -/
@[program_certificate] theorem isPPTOn_clKeyGenWord (P : PairingGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {d : γ → P.G₀.Desc}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc) :
    IsPPTOn encIn (encWordKeyPair P) (fun a => clKeyGenWord P (n a) (d a)) := by
  realize_ppt [clKeyGenWord]

/-- `clSignWord` is uniformly strict PPT whenever `n`, `sk`, and `msg` are computable in
polynomial time. -/
@[program_certificate] theorem isPPTOn_clSignWord (P : PairingGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {sk : γ → WordSecretKey P} {msg : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hsk : ComputableInPolyTime sk encIn (encWordSecretKey P))
    (hmsg : ComputableInPolyTime msg encIn encBits) :
    IsPPTOn encIn encBits (fun a => clSignWord P (n a) (sk a) (msg a)) := by
  realize_ppt [clSignWord]

/-- `clRerandWord` is uniformly strict PPT whenever `n`, `d`, and `sig` are computable in
polynomial time. -/
@[program_certificate] theorem isPPTOn_clRerandWord (P : PairingGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → P.G₀.Desc} {sig : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hsig : ComputableInPolyTime sig encIn encBits) :
    IsPPTOn encIn encBits (fun a => clRerandWord P (n a) (d a) (sig a)) := by
  have _ := clSigDecoder.computableInPolyTime
  realize_ppt [clRerandWord]

/-- `clVerifyWord` is computable in plain polynomial time whenever `pk`, `msg`, and `sig` are
computable in polynomial time. -/
@[fun_prop, program_certificate] theorem computableInPolyTime_clVerifyWord
    (P : BiDecodablePairingGroupFamily)
    {γ : Type} {encIn : γ ↪ List Bool}
    {pk : γ → WordPublicKey P.toPairingGroupFamily} {msg sig : γ → List Bool}
    (hpk : ComputableInPolyTime pk encIn (encWordPublicKey P.toPairingGroupFamily))
    (hmsg : ComputableInPolyTime msg encIn encBits)
    (hsig : ComputableInPolyTime sig encIn encBits) :
    ComputableInPolyTime (fun a => clVerifyWord P (pk a) (msg a) (sig a)) encIn encBool := by
  have _ := clSigDecoder.computableInPolyTime
  polytime [clVerifyWord]

/-! ### Correctness, soundness, binding, and statistical unlinkability -/

/-- Word-level verification on an arbitrary `WordPublicKey` holds iff `pk` is the canonical
encoding of a nonzero public key `(X, Y)` in `G₁`, `msg` and `sig` decode canonically, and
algebraic `Params.Verify` holds. -/
theorem clVerifyWord_eq_true_iff (P : BiDecodablePairingGroupFamily)
    (pk : WordPublicKey P.toPairingGroupFamily) (msg sig : List Bool) :
    clVerifyWord P pk msg sig = true ↔
      ∃ pk' : PublicKey (P.G₁.Carrier pk.groupParameters), ∃ m σ,
        pk = encodePK P.toPairingGroupFamily pk.groupParameters pk' ∧
        pk'.X ≠ 0 ∧ pk'.Y ≠ 0 ∧
        decodeMsg P.G₀ pk.groupParameters msg = some m ∧
        decodeSig P.toDecodablePairingGroupFamily pk.groupParameters sig = some σ ∧
        (toParams P.toPairingGroupFamily pk.groupParameters).Verify pk' m σ := by
  rcases pk with ⟨d, xW, yW⟩
  rcases hdec : clSigDecoder.decode sig with ⟨aW, bW, cW⟩
  simp only [clVerifyWord, hdec, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvMsg, hxE⟩, hxNz⟩, hyE⟩, hyNz⟩, hframe⟩, haE⟩, hbE⟩, hcE⟩, haNz⟩, hp1⟩, hp2⟩
    dsimp only [BiDecodablePairingGroupFamily.isElem₁, BiDecodablePairingGroupFamily.G₁Dec,
      DecodablePairingGroupFamily.isElem₀, DecodablePairingGroupFamily.toDecodableG₀,
      DecodablePrimeOrderGroupFamily.isElem] at hxE hyE haE hbE hcE
    obtain ⟨X, hx⟩ := Option.isSome_iff_exists.mp hxE
    obtain ⟨Y, hy⟩ := Option.isSome_iff_exists.mp hyE
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp haE
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hbE
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hcE
    have hxW : xW = P.G₁.encode d X := P.encode₁_eq_of_decode₁_eq_some hx
    have hyW : yW = P.G₁.encode d Y := P.encode₁_eq_of_decode₁_eq_some hy
    have haW : aW = P.G₀.encode d a := P.encode_eq_of_decode₀_eq_some ha
    have hbW : bW = P.G₀.encode d b := P.encode_eq_of_decode₀_eq_some hb
    have hcW : cW = P.G₀.encode d c := P.encode_eq_of_decode₀_eq_some hc
    refine ⟨⟨X, Y⟩, (ofBits msg : ZMod (P.G₀.order d)), ⟨a, b, c⟩,
      by simp [encodePK, hxW, hyW],
      fun h0 => hxNz (hxW.trans (congrArg (P.G₁.encode d) h0)),
      fun h0 => hyNz (hyW.trans (congrArg (P.G₁.encode d) h0)),
      by simp [decodeMsg, hvMsg], by simp [decodeSig, hdec, hframe, ha, hb, hc],
      fun h0 => haNz (haW.trans (congrArg (P.G₀.encode d) h0)), ?_, ?_⟩
    · rw [haW, hbW, hyW, P.pairEncoded_encode, P.pairEncoded_encode] at hp1
      exact P.GT.encode_injective d hp1
    · rw [haW, hbW, hcW, hxW, P.G₀.smul_encode, P.G₀.add_encode, P.pairEncoded_encode,
        P.pairEncoded_encode] at hp2
      exact P.GT.encode_injective d hp2
  · rintro ⟨⟨X, Y⟩, m, ⟨a, b, c⟩, hpk, hX, hY, hm, hσ, haNz, hp1, hp2⟩
    cases hpk
    have hvMsg : isValidMsg P.G₀ d msg = true := by
      simp only [decodeMsg] at hm; split_ifs at hm with hv; exact hv
    have hmEq : (ofBits msg : ZMod (P.G₀.order d)) = m := by
      simp only [decodeMsg, hvMsg, ↓reduceIte, Option.some.injEq] at hm; exact hm
    have hsigEq : sig = encodeSig P.toPairingGroupFamily d ⟨a, b, c⟩ :=
      encodeSig_eq_of_decodeSig_eq_some P.toDecodablePairingGroupFamily d hσ
    have htrip : WordSig.mk aW bW cW =
        ⟨P.G₀.encode d a, P.G₀.encode d b, P.G₀.encode d c⟩ := by
      rw [← hdec, hsigEq, encodeSig, clSigDecoder.decode_enc]
    obtain ⟨rfl, rfl, rfl⟩ := WordSig.mk.inj htrip
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hvMsg, P.G₁Dec.isElem_encode d X⟩, fun h0 => hX (P.G₁.encode_injective d h0)⟩,
      P.G₁Dec.isElem_encode d Y⟩, fun h0 => hY (P.G₁.encode_injective d h0)⟩, hsigEq.symm⟩,
      P.toDecodableG₀.isElem_encode d a⟩, P.toDecodableG₀.isElem_encode d b⟩,
      P.toDecodableG₀.isElem_encode d c⟩, fun h0 => haNz (P.G₀.encode_injective d h0)⟩, ?_⟩, ?_⟩
    · rw [P.pairEncoded_encode, P.pairEncoded_encode]; exact congrArg (P.GT.encode d) hp1
    · rw [P.G₀.smul_encode, P.G₀.add_encode, P.pairEncoded_encode, P.pairEncoded_encode, hmEq]
      exact congrArg (P.GT.encode d) hp2

/-- Word-level verification on an encoded public key holds iff both key components are nonzero and
`msg` and `sig` decode canonically and satisfy algebraic `Params.Verify`. -/
theorem clVerifyWord_iff_verify (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pk : PublicKey (P.G₁.Carrier d)) (msg sig : List Bool) :
    clVerifyWord P (encodePK P.toPairingGroupFamily d pk) msg sig = true ↔
      pk.X ≠ 0 ∧ pk.Y ≠ 0 ∧
        ∃ m σ, decodeMsg P.G₀ d msg = some m ∧
          decodeSig P.toDecodablePairingGroupFamily d sig = some σ ∧
          (toParams P.toPairingGroupFamily d).Verify pk m σ := by
  rw [clVerifyWord_eq_true_iff]
  constructor
  · rintro ⟨pk', m, σ, hpk, hX, hY, hm, hσ, hv⟩
    change PublicKey (P.G₁.Carrier d) at pk'
    have hXeq : pk.X = pk'.X := P.G₁.encode_injective d (congrArg WordPublicKey.pubX hpk)
    have hYeq : pk.Y = pk'.Y := P.G₁.encode_injective d (congrArg WordPublicKey.pubY hpk)
    have hpeq : pk' = pk := by
      rcases pk with ⟨X, Y⟩
      rcases pk' with ⟨X', Y'⟩
      exact congrArg₂ PublicKey.mk hXeq.symm hYeq.symm
    subst hpeq
    exact ⟨hX, hY, m, σ, hm, hσ, hv⟩
  · rintro ⟨hX, hY, m, σ, hm, hσ, hv⟩
    exact ⟨pk, m, σ, rfl, hX, hY, hm, hσ, hv⟩

/-- `clSignWord` outputs the exact encoding of algebraic `sign` with base `r • g₀`. -/
theorem eval_clSignWord_eq (P : PairingGroupFamily) (n : ℕ) (sk : WordSecretKey P)
    (msg : List Bool) :
    ProbComp.eval (clSignWord P n sk msg) =
      (ProbComp.eval (P.G₀.sampleNonzeroExp n sk.groupParameters)).map fun (r : ℕ) =>
        encodeSig P sk.groupParameters
          (sign ⟨(sk.expX : ZMod (P.G₀.order sk.groupParameters)),
              (sk.expY : ZMod (P.G₀.order sk.groupParameters))⟩
            (ofBits msg : ZMod (P.G₀.order sk.groupParameters))
            ((r : ZMod (P.G₀.order sk.groupParameters)) •
              P.G₀.generator sk.groupParameters)) := by
  simp only [clSignWord, ProbComp.eval_bind, ProbComp.eval_pure, ← PMF.bind_pure_comp]
  congr 1; funext r
  let d := sk.groupParameters
  have ha : P.G₀.smul (d, r, P.G₀.encode d (P.G₀.generator d)) =
      P.G₀.encode d ((r : ZMod (P.G₀.order d)) • P.G₀.generator d) := P.G₀.smul_encode _ _ _
  have hb : P.G₀.smul (d, sk.expY % P.G₀.order d,
      P.G₀.encode d ((r : ZMod (P.G₀.order d)) • P.G₀.generator d)) =
      P.G₀.encode d ((sk.expY : ZMod (P.G₀.order d)) •
        ((r : ZMod (P.G₀.order d)) • P.G₀.generator d)) := by
    rw [P.G₀.smul_encode, ZMod.natCast_mod]
  have hc : P.G₀.smul (d, (sk.expX + ofBits msg * sk.expX * sk.expY) % P.G₀.order d,
      P.G₀.encode d ((r : ZMod (P.G₀.order d)) • P.G₀.generator d)) =
      P.G₀.encode d (((sk.expX : ZMod (P.G₀.order d)) +
        (ofBits msg : ZMod (P.G₀.order d)) *
        (sk.expX : ZMod (P.G₀.order d)) * (sk.expY : ZMod (P.G₀.order d))) •
          ((r : ZMod (P.G₀.order d)) • P.G₀.generator d)) := by
    rw [P.G₀.smul_encode, ZMod.natCast_mod]; push_cast; rfl
  simp only [Function.comp_apply, ha, hb, hc, encodeSig, sign, d]

/-- Perfect completeness: every signature produced by `clSignWord` under nonzero secret exponents
on a canonical message verifies under the corresponding public key. -/
theorem clVerifyWord_clSignWord (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (sk : WordSecretKey P.toPairingGroupFamily) (msg : List Bool)
    (hx : (sk.expX : ZMod (P.G₀.order sk.groupParameters)) ≠ 0)
    (hy : (sk.expY : ZMod (P.G₀.order sk.groupParameters)) ≠ 0)
    (hmsg : isValidMsg P.G₀ sk.groupParameters msg = true)
    {sig : List Bool}
    (hsig : sig ∈ (ProbComp.eval (clSignWord P.toPairingGroupFamily n sk msg)).support) :
    clVerifyWord P (encodePK P.toPairingGroupFamily sk.groupParameters
      ((toParams P.toPairingGroupFamily sk.groupParameters).publicKey
        ⟨(sk.expX : ZMod (P.G₀.order sk.groupParameters)),
          (sk.expY : ZMod (P.G₀.order sk.groupParameters))⟩)) msg sig = true := by
  have : Fact (P.G₀.order sk.groupParameters).Prime := ⟨P.G₀.prime_order sk.groupParameters⟩
  rw [eval_clSignWord_eq, PMF.mem_support_map_iff] at hsig
  rcases hsig with ⟨r, hr, rfl⟩
  rw [clVerifyWord_iff_verify]
  refine ⟨smul_ne_zero hx (P.G₁.generator_ne_zero sk.groupParameters),
    smul_ne_zero hy (P.G₁.generator_ne_zero sk.groupParameters),
    (ofBits msg : ZMod (P.G₀.order sk.groupParameters)), _, by simp [decodeMsg, hmsg],
    decodeSig_encodeSig P.toDecodablePairingGroupFamily sk.groupParameters _,
    (toParams P.toPairingGroupFamily sk.groupParameters).verify_sign _ _ ?_⟩
  exact smul_ne_zero (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n sk.groupParameters hr)
    (P.G₀.generator_ne_zero sk.groupParameters)

/-- Perfect completeness over `clKeyGenWord`: for every key pair `kp` in the support of
`clKeyGenWord P nKey d`, every signature produced by `clSignWord` on a canonical message verifies
under `kp.publicKey`. -/
theorem clVerifyWord_clSignWord_of_clKeyGenWord (P : BiDecodablePairingGroupFamily)
    (nKey nSign : ℕ) (d : P.G₀.Desc) {kp : WordKeyPair P.toPairingGroupFamily}
    (hkp : kp ∈ (ProbComp.eval (clKeyGenWord P.toPairingGroupFamily nKey d)).support)
    (msg : List Bool) (hmsg : isValidMsg P.G₀ d msg = true) {sig : List Bool}
    (hsig : sig ∈ (ProbComp.eval
      (clSignWord P.toPairingGroupFamily nSign kp.secretKey msg)).support) :
    clVerifyWord P kp.publicKey msg sig = true := by
  supp_cases hkp [clKeyGenWord] with ⟨x, hx, y, hy, rfl⟩
  have hpk : (⟨d, P.G₁.smul (d, x, P.G₁.encode d (P.G₁.generator d)),
        P.G₁.smul (d, y, P.G₁.encode d (P.G₁.generator d))⟩ :
          WordPublicKey P.toPairingGroupFamily) =
      encodePK P.toPairingGroupFamily d ((toParams P.toPairingGroupFamily d).publicKey
        ⟨(x : ZMod (P.G₀.order d)), (y : ZMod (P.G₀.order d))⟩) := by
    simp [encodePK, toParams, Params.publicKey, P.G₁.smul_encode]
  rw [hpk]
  exact clVerifyWord_clSignWord P nSign ⟨d, x, y⟩ msg
    (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp nKey d hx)
    (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp nKey d hy) hmsg hsig

/-- `clRerandWord` on an encoded signature scales all three components by `t ← sampleNonzeroExp`. -/
theorem eval_clRerandWord_encodeSig (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    (σ : Sig (P.G₀.Carrier d)) :
    ProbComp.eval (clRerandWord P n d (encodeSig P d σ)) =
      (ProbComp.eval (P.G₀.sampleNonzeroExp n d)).map fun (t : ℕ) =>
        encodeSig P d (rerand (t : ZMod (P.G₀.order d)) σ) := by
  simp only [clRerandWord, encodeSig, clSigDecoder.decode_enc, ProbComp.eval_bind,
    ProbComp.eval_pure, ← PMF.bind_pure_comp]
  congr 1; funext t
  simp only [Function.comp_apply, P.G₀.smul_encode, rerand]

/-- Perfect re-randomization invariance on any `WordPublicKey`: every re-randomized output of an
accepted signature is still accepted by `clVerifyWord`. -/
theorem clVerifyWord_clRerandWord (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (pk : WordPublicKey P.toPairingGroupFamily) (msg sig : List Bool)
    (hver : clVerifyWord P pk msg sig = true)
    {sig' : List Bool}
    (hsig' : sig' ∈ (ProbComp.eval
      (clRerandWord P.toPairingGroupFamily n pk.groupParameters sig)).support) :
    clVerifyWord P pk msg sig' = true := by
  let d := pk.groupParameters
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨pk', m, σ, hpk, hX, hY, hm, hσ, hv⟩ := (clVerifyWord_eq_true_iff P pk msg sig).mp hver
  have hsigEq := encodeSig_eq_of_decodeSig_eq_some P.toDecodablePairingGroupFamily d hσ
  rw [hsigEq, eval_clRerandWord_encodeSig, PMF.mem_support_map_iff] at hsig'
  rcases hsig' with ⟨t, ht, rfl⟩
  exact (clVerifyWord_eq_true_iff P pk msg _).mpr ⟨pk', m, rerand (t : ZMod (P.G₀.order d)) σ,
    hpk, hX, hY, hm, decodeSig_encodeSig P.toDecodablePairingGroupFamily d _,
    ((toParams P.toPairingGroupFamily d).verify_rerand_iff
      (P.G₀.natCast_ne_zero_of_mem_sampleNonzeroExp n d ht) pk' m σ).mpr hv⟩

/-- Non-degeneracy of `(toParams P d).pair _ g₂` on `P.G₀.Carrier d`. -/
private theorem pair_right_g₂_zero (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u : P.G₀.Carrier d)
    (hu : (toParams P d).pair u (toParams P d).g₂ = 0) : u = 0 :=
  P.pair_right_generator_injective d (by simpa [toParams] using hu)

/-- Canonical `G₁` public-key encoding is injective, and every encoded `G₁` public key is realized
by a secret key `(x, y)`. -/
private theorem eq_and_exists_secretKey_of_encodePK (P : PairingGroupFamily)
    (pk : WordPublicKey P) {pk₁ pk₂ : PublicKey (P.G₁.Carrier pk.groupParameters)}
    (h₁ : pk = encodePK P pk.groupParameters pk₁)
    (h₂ : pk = encodePK P pk.groupParameters pk₂) :
    pk₁ = pk₂ ∧
      ∃ sk : SecretKey (P.G₀.order pk.groupParameters),
        pk₁ = (toParams P pk.groupParameters).publicKey sk := by
  let d := pk.groupParameters
  have hX := P.G₁.encode_injective d (congrArg WordPublicKey.pubX (h₁.symm.trans h₂))
  have hY := P.G₁.encode_injective d (congrArg WordPublicKey.pubY (h₁.symm.trans h₂))
  obtain ⟨x, hx⟩ := P.G₁.toFamily.smul_generator_surjective d pk₁.X
  obtain ⟨y, hy⟩ := P.G₁.toFamily.smul_generator_surjective d pk₁.Y
  rcases pk₁ with ⟨X₁, Y₁⟩
  rcases pk₂ with ⟨X₂, Y₂⟩
  exact ⟨congrArg₂ PublicKey.mk hX hY, ⟨x, y⟩, congrArg₂ PublicKey.mk hx.symm hy.symm⟩

/-- Unconditional message binding for word-level verification on any `WordPublicKey` (including
adversarially chosen public keys): canonical `G₁` membership and non-identity checks on `pubX` and
`pubY` guarantee that no single signature word verifies under two distinct messages. -/
theorem clVerifyWord_message_binding (P : BiDecodablePairingGroupFamily)
    (pk : WordPublicKey P.toPairingGroupFamily) {msg₁ msg₂ sig : List Bool}
    (h₁ : clVerifyWord P pk msg₁ sig = true)
    (h₂ : clVerifyWord P pk msg₂ sig = true) :
    msg₁ = msg₂ := by
  let d := pk.groupParameters
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨pk₁, m₁, σ₁, hpk₁, hX₁, hY₁, hm₁, hσ₁, hv₁⟩ :=
    (clVerifyWord_eq_true_iff P pk msg₁ sig).mp h₁
  obtain ⟨pk₂, m₂, σ₂, hpk₂, _, _, hm₂, hσ₂, hv₂⟩ :=
    (clVerifyWord_eq_true_iff P pk msg₂ sig).mp h₂
  obtain ⟨hpkEq, ⟨x, y⟩, hpkDef⟩ :=
    eq_and_exists_secretKey_of_encodePK P.toPairingGroupFamily pk hpk₁ hpk₂
  have hσEq : σ₁ = σ₂ := Option.some.inj (hσ₁.symm.trans hσ₂)
  subst hpkEq
  subst hσEq
  have hx : x ≠ 0 := fun h0 => hX₁ (by rw [hpkDef, Params.publicKey, h0, zero_smul])
  have hy : y ≠ 0 := fun h0 => hY₁ (by rw [hpkDef, Params.publicKey, h0, zero_smul])
  rw [hpkDef] at hv₁ hv₂
  obtain ⟨_, hsign⟩ := ((toParams P.toPairingGroupFamily d).verify_iff_eq_sign
    (pair_right_g₂_zero P.toPairingGroupFamily d) ⟨x, y⟩ m₁ σ₁).mp hv₁
  rw [hsign] at hv₂
  have hmEq : m₂ = m₁ := (toParams P.toPairingGroupFamily d).eq_of_verify_sign
    (pair_right_g₂_zero P.toPairingGroupFamily d) hx hy hv₂
  exact decodeMsg_injective P.G₀ d hm₁ (hmEq ▸ hm₂)

/-- Statistical unlinkability on any `WordPublicKey`: re-randomizing any two accepted signatures on
`msg` under `pk` yields distributions within statistical distance `2 / 2 ^ n`. -/
theorem closeTo_clRerandWord_unlinkable (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (pk : WordPublicKey P.toPairingGroupFamily) (msg sig₁ sig₂ : List Bool)
    (h₁ : clVerifyWord P pk msg sig₁ = true)
    (h₂ : clVerifyWord P pk msg sig₂ = true) :
    CloseTo (ProbComp.eval (clRerandWord P.toPairingGroupFamily n pk.groupParameters sig₁))
      (ProbComp.eval (clRerandWord P.toPairingGroupFamily n pk.groupParameters sig₂))
      (2 / 2 ^ n : ℝ≥0) := by
  let d := pk.groupParameters
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  obtain ⟨pk₁, m₁, σ₁, hpk₁, _, _, hm₁, hσ₁, hv₁⟩ :=
    (clVerifyWord_eq_true_iff P pk msg sig₁).mp h₁
  obtain ⟨pk₂, m₂, σ₂, hpk₂, _, _, hm₂, hσ₂, hv₂⟩ :=
    (clVerifyWord_eq_true_iff P pk msg sig₂).mp h₂
  obtain ⟨hpkEq, sk, hpkDef⟩ :=
    eq_and_exists_secretKey_of_encodePK P.toPairingGroupFamily pk hpk₁ hpk₂
  subst hpkEq
  rw [hpkDef] at hv₁ hv₂
  have hmEq : m₁ = m₂ := Option.some.inj (hm₁.symm.trans hm₂)
  subst hmEq
  rw [encodeSig_eq_of_decodeSig_eq_some P.toDecodablePairingGroupFamily d hσ₁,
    encodeSig_eq_of_decodeSig_eq_some P.toDecodablePairingGroupFamily d hσ₂,
    eval_clRerandWord_encodeSig, eval_clRerandWord_encodeSig]
  have hstep : ∀ σ : Sig (P.G₀.Carrier d),
      CloseTo ((ProbComp.eval (P.G₀.sampleNonzeroExp n d)).map
        fun (t : ℕ) => encodeSig P.toPairingGroupFamily d (rerand (t : ZMod (P.G₀.order d)) σ))
      (((PMF.uniformOfFintype (ZMod (P.G₀.order d))ˣ).map
        fun t : (ZMod (P.G₀.order d))ˣ => rerand (t : ZMod (P.G₀.order d)) σ).map
          (encodeSig P.toPairingGroupFamily d)) (1 / 2 ^ n : ℝ≥0) := fun σ => by
    have h := (P.G₀.closeTo_sampleNonzeroExp_units n d).map
      (fun t => encodeSig P.toPairingGroupFamily d (rerand t σ))
    simpa only [PMF.map_comp, Function.comp_def] using h
  have hc₁ := hstep σ₁
  have hc₂ := hstep σ₂
  have heq := (toParams P.toPairingGroupFamily d).map_rerand_eq_map_rerand
    (pair_right_g₂_zero P.toPairingGroupFamily d)
    (fun u => (P.G₀.smul_generator_surjective d u).imp fun _ h => h.symm) sk m₁ hv₁ hv₂
  rw [heq] at hc₁
  have htri := hc₁.trans hc₂.symm
  have hsum : ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) =
      ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, ← add_div, one_add_one_eq_two]
  exact hsum ▸ htri

end Cslib.Crypto.CamenischLysyanskayaSig
