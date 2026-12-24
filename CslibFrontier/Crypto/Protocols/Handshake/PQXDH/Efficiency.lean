/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Protocols.Handshake.HandshakeEfficiency
public import CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Probabilistic.PPT.Dependent

/-!
# Uniform Strict-PPT Efficiency Certificates for Signal PQXDH Reductions

Uniform `(1^n, d)`-indexed strict-PPT (`IsPPTOn`, `PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`)
and strict oracle-PPT (`IsOraclePPTOn`, lowered to word oracles via `Cslib.OracleCodec.toWord`
with unary-polynomial reply caps) efficiency certificates for every explicit security reduction
and counterexample attacker in `CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Security` over an
arbitrary `PrimeOrderGroupFamily`, drawing exponents via `PrimeOrderGroupFamily.familySampleExp`
(casting `PrimeOrderGroupFamily.sampleExp n d` modulo `F.order d`, within statistical distance
`1 / 2 ^ n` of exact uniform on `ZMod (F.order d)`).

Each certificate constructs one uniform strict-(oracle-)PPT Turing machine reading the unary
security parameter `1^n` and public group parameters `d` (`encHandshakeParam F`, `encParamInput`,
or `PrimeOrderGroupFamily.encDDHInput`) rather than fixing finite instances outside the machine
clock. The classical DDH reduction directly discharges
`PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.PQXDH.encPQXDHClassicalView`, `encPQXDHPQView`,
  `encPQXDHHybridView`, `encPQXDHKEMChallenge`, `encPQXDHPrekeyBundle`: polynomial-time encodings
  for PQXDH views, KEM challenges, and prekey bundles.
* `Cslib.Crypto.Protocols.Handshake.PQXDH.PQXDHEncCtx`: uniform `(1^n, d)`-indexed encoding and
  primitive-PPT context for a family of `PQXDHScheme` instances over a `PrimeOrderGroupFamily`.

## Main results

* Uniform `(1^n, d)` strict-PPT and strict oracle-PPT certificates for all PQXDH reductions and
  defensive MITM attackers (`isPPTOn_sampleOptScalar`, `isPPT_pqxdhClassicalToDDH`,
  `isOraclePPTOn_pqxdhClassicalToDualPRF`, `isPPTOn_pqxdhPQToKEMCPA`,
  `isOraclePPTOn_pqxdhPQToDualPRF`, `isPPTOn_pqxdhLiftToClassical`, `isPPTOn_pqxdhLiftToPQ`,
  `isOraclePPTOn_pqxdhBundleAuthToEUFCMA`, `isPPTOn_pqxdhUnverifiedMITMPhase1`, and
  `isPPTOn_pqxdhUnverifiedMITMPhase2`).
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.PQXDH

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Handshake Cslib.Probability Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime (encProd_mk encProd_fst encProd_snd
  encSilentOption_none decide_eq_of_enc decide_ne_of_enc)
open PQXDHScheme

/-! ### 1. Structure encodings -/

section Encodings

variable {G PK_PQ SK_PQ CT_PQ K_PQ PK_Sig Sig K : Type} {q : ℕ}

/-- Polynomial-time encoding of `PQXDHClassicalView`. -/
enc_structure encPQXDHClassicalView (encExp : ZMod q ↪ List Bool) (encG : G ↪ List Bool)
    (encPKPQ : PK_PQ ↪ List Bool) (encSKPQ : SK_PQ ↪ List Bool)
    (encCTPQ : CT_PQ ↪ List Bool) (encK : K ↪ List Bool) :
    PQXDHClassicalView G q PK_PQ SK_PQ CT_PQ K where
  ikAPriv : encExp, ikBPriv : encExp, opkBPriv : (encOption encExp),
  pkPQ : encPKPQ, skPQ : encSKPQ, ekAPub : encG, spkBPub : encG, pqct : encCTPQ,
  challengeKey : encK

/-- Polynomial-time encoding of `PQXDHPQView`. -/
enc_structure encPQXDHPQView (encExp : ZMod q ↪ List Bool)
    (encPKPQ : PK_PQ ↪ List Bool) (encCTPQ : CT_PQ ↪ List Bool) (encK : K ↪ List Bool) :
    PQXDHPQView q PK_PQ CT_PQ K where
  ikAPriv : encExp, ekAPriv : encExp, ikBPriv : encExp, spkBPriv : encExp,
  opkBPriv : (encOption encExp), pkPQ : encPKPQ, pqct : encCTPQ, challengeKey : encK

/-- Polynomial-time encoding of `PQXDHHybridView`. -/
enc_structure encPQXDHHybridView (encG : G ↪ List Bool)
    (encPKPQ : PK_PQ ↪ List Bool) (encCTPQ : CT_PQ ↪ List Bool) (encK : K ↪ List Bool) :
    PQXDHHybridView G PK_PQ CT_PQ K where
  ikAPub : encG, ekAPub : encG, ikBPub : encG, spkBPub : encG,
  opkBPub : (encOption encG), pkPQ : encPKPQ, pqct : encCTPQ, challengeKey : encK

/-- Polynomial-time encoding of `KEM.Challenge PK_PQ CT_PQ K_PQ`. -/
enc_structure encPQXDHKEMChallenge (encPKPQ : PK_PQ ↪ List Bool)
    (encCTPQ : CT_PQ ↪ List Bool) (encKPQ : K_PQ ↪ List Bool) :
    KEM.Challenge PK_PQ CT_PQ K_PQ where
  pk : encPKPQ, ct : encCTPQ, key : encKPQ

/-- Polynomial-time encoding of `PQXDHPrekeyBundle`. -/
enc_structure encPQXDHPrekeyBundle (encG : G ↪ List Bool) (encPKPQ : PK_PQ ↪ List Bool)
    (encPKSig : PK_Sig ↪ List Bool) (encSig : Sig ↪ List Bool) :
    PQXDHPrekeyBundle G PK_PQ PK_Sig Sig where
  ikBPub : encG, ikBSigPub : encPKSig, spkBPub : encG, sigSPK : encSig,
  opkBPub : (encOption encG), pqpkB : encPKPQ, sigPQPK : encSig

end Encodings

/-! ### 2. Uniform `(1^n, d)` encoding and primitive-PPT context (`PQXDHEncCtx`) -/

/-- Uniform `(1^n, d)`-indexed encoding and primitive-PPT context for a family of `PQXDHScheme`
instances over a `PrimeOrderGroupFamily`. Exponents are drawn via
`PrimeOrderGroupFamily.familySampleExp`. -/
structure PQXDHEncCtx (F : PrimeOrderGroupFamily)
    {PK_PQ SK_PQ CT_PQ K_PQ PK_Sig SK_Sig Msg_Sig Sig K M AD CT : HandshakeParam F → Type}
    (S : ∀ p : HandshakeParam F,
      PQXDHScheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
        (PK_PQ p) (SK_PQ p) (CT_PQ p) (K_PQ p) (PK_Sig p) (SK_Sig p) (Msg_Sig p) (Sig p)
        (K p) (M p) (AD p) (CT p)) where
  /-- Each scheme uses the family's canonical generator `F.generator p.groupParameters`. -/
  hGen : ∀ p, (S p).g = F.generator p.groupParameters
  /-- Encoding of PQKEM public keys at `p`. -/
  encPKPQ : ∀ p, PK_PQ p ↪ List Bool
  /-- Encoding of PQKEM secret keys at `p`. -/
  encSKPQ : ∀ p, SK_PQ p ↪ List Bool
  /-- Encoding of PQKEM ciphertexts at `p`. -/
  encCTPQ : ∀ p, CT_PQ p ↪ List Bool
  /-- Encoding of PQKEM shared secrets at `p`. -/
  encKPQ : ∀ p, K_PQ p ↪ List Bool
  /-- Encoding of signature verification keys at `p`. -/
  encPKSig : ∀ p, PK_Sig p ↪ List Bool
  /-- Encoding of signed messages at `p`. -/
  encMsgSig : ∀ p, Msg_Sig p ↪ List Bool
  /-- Encoding of signatures at `p`. -/
  encSig : ∀ p, Sig p ↪ List Bool
  /-- Encoding of derived PQXDH shared keys at `p`. -/
  encK : ∀ p, K p ↪ List Bool
  /-- Uniform strict-PPT PQKEM key generation on `(1^n, d)`. -/
  hKEMKeyGen : IsPPTOn (encHandshakeParam F) encBits
    (fun p => encProd (encPKPQ p) (encSKPQ p) <$> (S p).pqKem.keyGen)
  /-- Uniform strict-PPT PQKEM encapsulation on `(1^n, d, pk)`. -/
  hKEMEncaps : IsPPTOn (encParamInput F PK_PQ encPKPQ) encBits
    (fun x => encProd (encCTPQ x.param) (encKPQ x.param) <$> (S x.param).pqKem.encaps x.val)
  /-- Uniform poly-time PQKEM decapsulation on `(1^n, d, (sk, ct))`. -/
  hKEMDecaps : ComputableInPolyTime
    (fun x : ParamInput F (fun p => SK_PQ p × CT_PQ p) =>
      encSilentOption (encKPQ x.param) ((S x.param).pqKem.decaps x.val.1 x.val.2))
    (encParamInput F _ (fun p => encProd (encSKPQ p) (encCTPQ p))) encBits
  /-- Uniform poly-time HKDF key combiner on `(1^n, d, (dh1, dh2, dh3, dh4, ssPQ))`. -/
  hHKDFCombine : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        F.Carrier p.groupParameters × F.Carrier p.groupParameters × F.Carrier p.groupParameters ×
        Option (F.Carrier p.groupParameters) × K_PQ p) =>
      let (dh1, dh2, dh3, dh4, ssPQ) := x.val
      encK x.param ((S x.param).hkdfCombine dh1 dh2 dh3 dh4 ssPQ))
    (encParamInput F _ (fun p =>
      encProd (F.encodeEmbedding p.groupParameters)
        (encProd (F.encodeEmbedding p.groupParameters)
          (encProd (F.encodeEmbedding p.groupParameters)
            (encProd (encSilentOption (F.encodeEmbedding p.groupParameters)) (encKPQ p))))))
    encBits
  /-- Uniform poly-time `encodeSPKMsg` on `(1^n, d, spk)`. -/
  hEncodeSPK : ComputableInPolyTime
    (fun x : ParamInput F (fun p => F.Carrier p.groupParameters) =>
      encMsgSig x.param ((S x.param).encodeSPKMsg x.val))
    (encParamInput F _ (fun p => F.encodeEmbedding p.groupParameters)) encBits
  /-- Uniform poly-time `encodePQPKMsg` on `(1^n, d, pqpk)`. -/
  hEncodePQPK : ComputableInPolyTime
    (fun x : ParamInput F PK_PQ => encMsgSig x.param ((S x.param).encodePQPKMsg x.val))
    (encParamInput F PK_PQ encPKPQ) encBits

/-! ### 3. Uniform `(1^n, d)` strict-PPT and strict oracle-PPT certificates -/

section Certs

variable {F : PrimeOrderGroupFamily}
  {PK_PQ SK_PQ CT_PQ K_PQ PK_Sig SK_Sig Msg_Sig Sig K M AD CT : HandshakeParam F → Type}
  {S : ∀ p : HandshakeParam F,
    PQXDHScheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
      (PK_PQ p) (SK_PQ p) (CT_PQ p) (K_PQ p) (PK_Sig p) (SK_Sig p) (Msg_Sig p) (Sig p)
      (K p) (M p) (AD p) (CT p)}
  (ctx : PQXDHEncCtx F S)

/-- Group-element encoding at `p` for `ctx`. -/
abbrev PQXDHEncCtx.encG (_ : PQXDHEncCtx F S) (p : HandshakeParam F) :=
  F.encodeEmbedding p.groupParameters

/-- Scalar encoding at `p` for `ctx`. -/
abbrev PQXDHEncCtx.encExp (_ : PQXDHEncCtx F S) (p : HandshakeParam F) :=
  F.encScalar p.groupParameters

/-- Classical-view encoding at `p` for `ctx`. -/
abbrev PQXDHEncCtx.encClassicalView (ctx : PQXDHEncCtx F S) (p : HandshakeParam F) :=
  encPQXDHClassicalView (ctx.encExp p) (ctx.encG p) (ctx.encPKPQ p) (ctx.encSKPQ p)
    (ctx.encCTPQ p) (ctx.encK p)

/-- Post-quantum-view encoding at `p` for `ctx`. -/
abbrev PQXDHEncCtx.encPQView (ctx : PQXDHEncCtx F S) (p : HandshakeParam F) :=
  encPQXDHPQView (ctx.encExp p) (ctx.encPKPQ p) (ctx.encCTPQ p) (ctx.encK p)

/-- Hybrid-view encoding at `p` for `ctx`. -/
abbrev PQXDHEncCtx.encHybridView (ctx : PQXDHEncCtx F S) (p : HandshakeParam F) :=
  encPQXDHHybridView (ctx.encG p) (ctx.encPKPQ p) (ctx.encCTPQ p) (ctx.encK p)

/-- KEM challenge encoding at `p` for `ctx`. -/
abbrev PQXDHEncCtx.encKEMChallenge (ctx : PQXDHEncCtx F S) (p : HandshakeParam F) :=
  encPQXDHKEMChallenge (ctx.encPKPQ p) (ctx.encCTPQ p) (ctx.encKPQ p)

/-- Parameter-indexed classical view `(1^n, d, view)` for `ctx`. -/
abbrev PQXDHEncCtx.encClassicalViewIn (ctx : PQXDHEncCtx F S) :=
  encParamInput F
    (fun p => PQXDHClassicalView (F.Carrier p.groupParameters) (F.order p.groupParameters)
      (PK_PQ p) (SK_PQ p) (CT_PQ p) (K p))
    ctx.encClassicalView

/-- Parameter-indexed post-quantum view `(1^n, d, view)` for `ctx`. -/
abbrev PQXDHEncCtx.encPQViewIn (ctx : PQXDHEncCtx F S) :=
  encParamInput F
    (fun p => PQXDHPQView (F.order p.groupParameters) (PK_PQ p) (CT_PQ p) (K p))
    ctx.encPQView

/-- Parameter-indexed hybrid view `(1^n, d, view)` for `ctx`. -/
abbrev PQXDHEncCtx.encHybridViewIn (ctx : PQXDHEncCtx F S) :=
  encParamInput F
    (fun p => PQXDHHybridView (F.Carrier p.groupParameters) (PK_PQ p) (CT_PQ p) (K p))
    ctx.encHybridView

/-- Parameter-indexed KEM challenge `(1^n, d, ch)` for `ctx`. -/
abbrev PQXDHEncCtx.encKEMChallengeIn (ctx : PQXDHEncCtx F S) :=
  encParamInput F
    (fun p => KEM.Challenge (PK_PQ p) (CT_PQ p) (K_PQ p))
    ctx.encKEMChallenge

/-- Parameter-indexed classical Dual-PRF query `(1^n, d, (dh1, dh2, dh4, ssPQ))` for `ctx`:
frames `(1^n, d)`, then `dh1`, `dh2`, `dh4` (`encSilentOption`), followed by unframed `ssPQ`. -/
abbrev PQXDHEncCtx.encClassicalPRFQueryIn (ctx : PQXDHEncCtx F S) :=
  encParamInput F
    (fun p => F.Carrier p.groupParameters × F.Carrier p.groupParameters ×
      Option (F.Carrier p.groupParameters) × K_PQ p)
    (fun p => encProd (ctx.encG p)
      (encProd (ctx.encG p) (encProd (encSilentOption (ctx.encG p)) (ctx.encKPQ p))))

/-- Parameter-indexed post-quantum Dual-PRF query `(1^n, d, (dh1, dh2, dh3, dh4))` for `ctx`:
frames `(1^n, d)`, then `dh1`, `dh2`, `dh3`, followed by unframed `dh4` (`encSilentOption`). -/
abbrev PQXDHEncCtx.encPQPRFQueryIn (ctx : PQXDHEncCtx F S) :=
  encParamInput F
    (fun p => F.Carrier p.groupParameters × F.Carrier p.groupParameters ×
      F.Carrier p.groupParameters × Option (F.Carrier p.groupParameters))
    (fun p => encProd (ctx.encG p)
      (encProd (ctx.encG p) (encProd (ctx.encG p) (encSilentOption (ctx.encG p)))))

/-- Parameter-indexed signature verification key `(1^n, d, pkSig)` for `ctx`. -/
abbrev PQXDHEncCtx.encPKSigIn (ctx : PQXDHEncCtx F S) :=
  encParamInput F PK_Sig ctx.encPKSig

/-- Parameter-indexed signing oracle query `(1^n, d, msg)` for `ctx`. -/
abbrev PQXDHEncCtx.encMsgSigIn (ctx : PQXDHEncCtx F S) :=
  encParamInput F Msg_Sig ctx.encMsgSig

/-- Parameter-indexed bundle-authentication adversary input
`(1^n, d, (pkSig, spk, s1, pqpk, s2))` for `ctx`. -/
abbrev PQXDHEncCtx.encBundleAuthIn (ctx : PQXDHEncCtx F S) :=
  encParamInput F
    (fun p => PK_Sig p × F.Carrier p.groupParameters × Sig p × PK_PQ p × Sig p)
    (fun p => encProd (ctx.encPKSig p)
      (encProd (ctx.encG p) (encProd (ctx.encSig p) (encProd (ctx.encPKPQ p) (ctx.encSig p)))))

/-- Bundle-authentication adversary output `PQXDHPrekeyBundle` encoding at `p` for `ctx`. -/
abbrev PQXDHEncCtx.encBundleAuthOut (ctx : PQXDHEncCtx F S) (p : HandshakeParam F) :=
  encPQXDHPrekeyBundle (ctx.encG p) (ctx.encPKPQ p) (ctx.encPKSig p) (ctx.encSig p)

/-- EUF-CMA forgery output `(msg, sig)` encoding at `p` for `ctx`. -/
abbrev PQXDHEncCtx.encForgeOut (ctx : PQXDHEncCtx F S) (p : HandshakeParam F) :=
  encProd (ctx.encMsgSig p) (ctx.encSig p)

/-- Parameter-indexed scalar input `(1^n, d, spkM)` for `ctx`. -/
abbrev PQXDHEncCtx.encScalarIn (ctx : PQXDHEncCtx F S) :=
  encParamInput F (fun p => ZMod (F.order p.groupParameters)) ctx.encExp

/-- Defensive MITM phase-1 output `(spkM • g, pkM, skM)` encoding at `p` for `ctx`. -/
abbrev PQXDHEncCtx.encMITMPhase1Out (ctx : PQXDHEncCtx F S) (p : HandshakeParam F) :=
  encProd (ctx.encG p) (encProd (ctx.encPKPQ p) (ctx.encSKPQ p))

/-- Parameter-indexed defensive MITM phase-2 input
`(1^n, d, (spkM, skM, ikA, ekA, pqct, ikB, k))` for `ctx`. -/
abbrev PQXDHEncCtx.encMITMPhase2In (ctx : PQXDHEncCtx F S) :=
  encParamInput F
    (fun p => ZMod (F.order p.groupParameters) × SK_PQ p × F.Carrier p.groupParameters ×
      F.Carrier p.groupParameters × CT_PQ p × ZMod (F.order p.groupParameters) × K p)
    (fun p => encProd (ctx.encExp p) (encProd (ctx.encSKPQ p) (encProd (ctx.encG p)
      (encProd (ctx.encG p) (encProd (ctx.encCTPQ p) (encProd (ctx.encExp p) (ctx.encK p)))))))

/-! #### Private dependent-encoding and sampling helpers -/

private theorem pqxdhGen {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F)) :
    ComputableInPolyTime (fun a => ctx.encG (p a) (S (p a)).g) enc encBits :=
  (F.computableInPolyTime_encode_generator
    (encHandshakeParam_groupParameters_polyTime F hp)).of_enc_eq fun a => by
      rw [ctx.hGen]; rfl

private theorem pqxdhSmul {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {k : ∀ a, ZMod (F.order (p a).groupParameters)}
    {x : ∀ a, F.Carrier (p a).groupParameters}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hk : ComputableInPolyTime (fun a => ctx.encExp (p a) (k a)) enc encBits)
    (hx : ComputableInPolyTime (fun a => ctx.encG (p a) (x a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encG (p a) (k a • x a)) enc encBits :=
  PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul
    (encHandshakeParam_groupParameters_polyTime F hp) hk hx

private theorem pqxdhMulGenSmul {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {a b : ∀ i, ZMod (F.order (p i).groupParameters)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (ha : ComputableInPolyTime (fun i => ctx.encExp (p i) (a i)) enc encBits)
    (hb : ComputableInPolyTime (fun i => ctx.encExp (p i) (b i)) enc encBits) :
    ComputableInPolyTime (fun i => ctx.encG (p i) ((a i * b i) • (S (p i)).g)) enc encBits :=
  (pqxdhSmul ctx hp ha (pqxdhSmul ctx hp hb (pqxdhGen ctx hp))).of_enc_eq fun i => by
    rw [smul_smul]

private theorem pqxdhOptionSmul {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {o : ∀ a, Option (ZMod (F.order (p a).groupParameters))}
    {x : ∀ a, F.Carrier (p a).groupParameters}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (ho : ComputableInPolyTime (fun a => encSilentOption (ctx.encExp (p a)) (o a)) enc encBits)
    (hx : ComputableInPolyTime (fun a => ctx.encG (p a) (x a)) enc encBits) :
    ComputableInPolyTime
      (fun a => encSilentOption (ctx.encG (p a)) ((o a).map (· • x a))) enc encBits := by
  have hval : ComputableInPolyTime (fun a => (o a).map ZMod.val) enc (encSilentOption encNat) :=
    ho.of_enc_eq fun a => by cases o a <;> rfl
  have hbody : ComputableInPolyTime
      (fun q : α × ℕ =>
        F.smul ((p q.1).groupParameters, q.2, F.encode (p q.1).groupParameters (x q.1)))
      (encProd enc encNat) encBits :=
    F.computableInPolyTime_smul_comp
      (encHandshakeParam_groupParameters_polyTime F
        (hp.comp (ComputableInPolyTime.fst enc encNat)))
      (ComputableInPolyTime.snd enc encNat)
      (hx.comp (ComputableInPolyTime.fst enc encNat))
  exact (hval.optionMapWithInput (encC := encBits)
    (f := fun a k => F.smul ((p a).groupParameters, k, F.encode (p a).groupParameters (x a)))
    hbody).of_enc_eq fun a => by
    cases h : o a with
    | none => rfl
    | some s =>
      simp only [Option.map_some, Turing.MultiTapeTM.encSilentOption_some, encBits_apply,
        PrimeOrderGroupFamily.encodeEmbedding, Function.Embedding.coeFn_mk]
      rw [F.smul_encode, ZMod.natCast_zmod_val]

private theorem isOraclePPTOn_pqxdhQueryWord {α : Type} {enc : α ↪ List Bool}
    {Op : Type} [DecidableEq Op] [Finite Op] {opEncoding : Op ↪ List Bool}
    {Q Out : HandshakeParam F → Type}
    {encQ : ∀ p, Q p ↪ List Bool} {encOut : ∀ p, Out p ↪ List Bool}
    {p : α → HandshakeParam F} {q : ∀ a, Q (p a)}
    (c : ∀ p, OracleCodec Op (Q p) fun _ => Out p)
    (hEncQ : ComputableInPolyTime (fun x : ParamInput F Q => (c x.param).encodeQuery x.val)
      (encParamInput F Q encQ) (encProd opEncoding encBits))
    (decOut : ∀ p, List Bool → Out p)
    (hDecOut : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => encOut x.1 (decOut x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary)
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hq : ComputableInPolyTime (fun a => encQ (p a) (q a)) enc encBits) :
    IsOraclePPTOn enc encBits (fun a =>
      encOut (p a) <$>
        (c (p a)).queryWord (fun _ => maxReply (p a)) (fun _ => decOut (p a)) (q a)) := by
  have harg := hEncQ.comp (encParamInput_mk_polyTime F Q encQ hp hq)
  have hbase : IsOraclePPTOn enc encBits (fun a =>
      List.take (maxReply (p a)) <$>
        ProbOracleComp.query (spec := fun _ : Op × List Bool => List Bool)
          ((c (p a)).encodeQuery (q a))) :=
    IsOraclePPTOn.query_take_with harg.fst' harg.snd' (hMaxReply.comp hp)
  have hmap := hbase.map_with (f := fun a w => encOut (p a) (decOut (p a) w))
    (hDecOut.comp ((hp.comp (ComputableInPolyTime.fst enc encBits)).prod
      (ComputableInPolyTime.snd enc encBits)))
  simpa only [OracleCodec.queryWord, Functor.map_map] using hmap

/-- **Uniform `(1^n, d)` strict-PPT certificate for `sampleOptScalar`**. -/
theorem isPPTOn_sampleOptScalar (F : PrimeOrderGroupFamily) (useOPK : Bool) :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encSilentOption (F.encScalar p.groupParameters) <$>
        sampleOptScalar (F.familySampleExp p.secParam p.groupParameters) useOPK) := by
  cases useOPK with
  | false =>
    exact (ComputableInPolyTime.const ([] : List Bool)).isPPTOn.congr fun p => by
      simp only [sampleOptScalar, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_map,
        ProbComp.eval_pure, PMF.pure_map, Turing.MultiTapeTM.encSilentOption_none]
  | true =>
    have hs := F.isPPTOn_familySampleExp
      (encHandshakeParam_secParam_polyTime F .id')
      (encHandshakeParam_groupParameters_polyTime F .id')
    have hcons : ComputableInPolyTime (fun w : List Bool => true :: w) encBits encBits :=
      (ComputableInPolyTime.optionSome encBits).of_enc_eq fun _ => rfl
    exact (hs.map hcons).congr fun p => by
      simp only [sampleOptScalar, ↓reduceIte, ProbComp.eval_map, PMF.map_comp]
      rfl

private noncomputable def pqxdhKemDraws
    (S : ∀ p : HandshakeParam F,
      PQXDHScheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
        (PK_PQ p) (SK_PQ p) (CT_PQ p) (K_PQ p) (PK_Sig p) (SK_Sig p) (Msg_Sig p) (Sig p)
        (K p) (M p) (AD p) (CT p))
    (p : HandshakeParam F) : ProbComp (PK_PQ p × SK_PQ p × CT_PQ p × K_PQ p) := do
  let (pkPQ, skPQ) ← (S p).pqKem.keyGen
  let (pqct, ssPQ) ← (S p).pqKem.encaps pkPQ
  return (pkPQ, skPQ, pqct, ssPQ)

private abbrev pqxdhEncKemDraws (ctx : PQXDHEncCtx F S) (p : HandshakeParam F) :=
  encProd (ctx.encPKPQ p) (encProd (ctx.encSKPQ p) (encProd (ctx.encCTPQ p) (ctx.encKPQ p)))

private theorem isPPTOn_pqxdhKemDraws :
    IsPPTOn (encHandshakeParam F) encBits
      (fun p => pqxdhEncKemDraws ctx p <$> pqxdhKemDraws S p) := by
  unfold pqxdhKemDraws
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind ctx.hKEMKeyGen fun s1 hkeys => ?_
  refine IsPPTOn.dbind (ctx.hKEMEncaps.preprocess
    (encParamInput_mk_polyTime F PK_PQ ctx.encPKPQ s1 (encProd_fst hkeys))) fun s2 henc => ?_
  have hk := hkeys.comp s2
  exact (encProd_mk (encProd_fst hk) (encProd_mk (encProd_snd hk) henc)).isPPTOn

private theorem isPPTOn_prepend2Scalars (F : PrimeOrderGroupFamily)
    {V : HandshakeParam F → Type} {encV : ∀ p, V p ↪ List Bool}
    {tail : ∀ p, ProbComp (V p)}
    (htail : IsPPTOn (encHandshakeParam F) encBits (fun p => encV p <$> tail p)) :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encProd (F.encScalar p.groupParameters)
        (encProd (F.encScalar p.groupParameters) (encV p)) <$> do
          let a ← F.familySampleExp p.secParam p.groupParameters
          let b ← F.familySampleExp p.secParam p.groupParameters
          let c ← tail p
          return (a, b, c)) := by
  have hs := F.isPPTOn_familySampleExp
    (encHandshakeParam_secParam_polyTime F .id')
    (encHandshakeParam_groupParameters_polyTime F .id')
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind hs fun s1 ha => ?_
  refine IsPPTOn.dbind (hs.preprocess s1) fun s2 hb => ?_
  refine IsPPTOn.dbind (htail.preprocess (s1.comp s2)) fun s3 hc => ?_
  exact (encProd_mk (ha.comp (s2.comp s3)) (encProd_mk (hb.comp s3) hc)).isPPTOn

private noncomputable def pqxdh3Scalars (F : PrimeOrderGroupFamily) (useOPK : Bool)
    (p : HandshakeParam F) :
    ProbComp (ZMod (F.order p.groupParameters) × ZMod (F.order p.groupParameters) ×
      Option (ZMod (F.order p.groupParameters))) := do
  let a ← F.familySampleExp p.secParam p.groupParameters
  let b ← F.familySampleExp p.secParam p.groupParameters
  let c ← sampleOptScalar (F.familySampleExp p.secParam p.groupParameters) useOPK
  return (a, b, c)

private abbrev pqxdhEnc3Scalars (F : PrimeOrderGroupFamily) (p : HandshakeParam F) :
    (ZMod (F.order p.groupParameters) × ZMod (F.order p.groupParameters) ×
      Option (ZMod (F.order p.groupParameters))) ↪ List Bool :=
  encProd (F.encScalar p.groupParameters)
    (encProd (F.encScalar p.groupParameters) (encSilentOption (F.encScalar p.groupParameters)))

private theorem isPPTOn_pqxdh3Scalars (F : PrimeOrderGroupFamily) (useOPK : Bool) :
    IsPPTOn (encHandshakeParam F) encBits
      (fun p => pqxdhEnc3Scalars F p <$> pqxdh3Scalars F useOPK p) :=
  isPPTOn_prepend2Scalars F (isPPTOn_sampleOptScalar F useOPK)

private noncomputable def pqxdh5Scalars (F : PrimeOrderGroupFamily) (useOPK : Bool)
    (p : HandshakeParam F) :
    ProbComp (ZMod (F.order p.groupParameters) × ZMod (F.order p.groupParameters) ×
      ZMod (F.order p.groupParameters) × ZMod (F.order p.groupParameters) ×
      Option (ZMod (F.order p.groupParameters))) := do
  let a ← F.familySampleExp p.secParam p.groupParameters
  let b ← F.familySampleExp p.secParam p.groupParameters
  let c ← pqxdh3Scalars F useOPK p
  return (a, b, c)

private abbrev pqxdhEnc5Scalars (F : PrimeOrderGroupFamily) (p : HandshakeParam F) :
    (ZMod (F.order p.groupParameters) × ZMod (F.order p.groupParameters) ×
      ZMod (F.order p.groupParameters) × ZMod (F.order p.groupParameters) ×
      Option (ZMod (F.order p.groupParameters))) ↪ List Bool :=
  encProd (F.encScalar p.groupParameters)
    (encProd (F.encScalar p.groupParameters) (pqxdhEnc3Scalars F p))

private theorem isPPTOn_pqxdh5Scalars (F : PrimeOrderGroupFamily) (useOPK : Bool) :
    IsPPTOn (encHandshakeParam F) encBits
      (fun p => pqxdhEnc5Scalars F p <$> pqxdh5Scalars F useOPK p) :=
  isPPTOn_prepend2Scalars F (isPPTOn_pqxdh3Scalars F useOPK)

private theorem computable_pqxdhClassicalView {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {ikA ikB : ∀ a, ZMod (F.order (p a).groupParameters)}
    {opkB : ∀ a, Option (ZMod (F.order (p a).groupParameters))}
    {pkPQ : ∀ a, PK_PQ (p a)} {skPQ : ∀ a, SK_PQ (p a)}
    {ekAPub spkBPub : ∀ a, F.Carrier (p a).groupParameters}
    {pqct : ∀ a, CT_PQ (p a)} {key : ∀ a, K (p a)}
    (hikA : ComputableInPolyTime (fun a => ctx.encExp (p a) (ikA a)) enc encBits)
    (hikB : ComputableInPolyTime (fun a => ctx.encExp (p a) (ikB a)) enc encBits)
    (hopkB : ComputableInPolyTime (fun a => encSilentOption (ctx.encExp (p a)) (opkB a))
      enc encBits)
    (hpk : ComputableInPolyTime (fun a => ctx.encPKPQ (p a) (pkPQ a)) enc encBits)
    (hsk : ComputableInPolyTime (fun a => ctx.encSKPQ (p a) (skPQ a)) enc encBits)
    (hX : ComputableInPolyTime (fun a => ctx.encG (p a) (ekAPub a)) enc encBits)
    (hY : ComputableInPolyTime (fun a => ctx.encG (p a) (spkBPub a)) enc encBits)
    (hct : ComputableInPolyTime (fun a => ctx.encCTPQ (p a) (pqct a)) enc encBits)
    (hkey : ComputableInPolyTime (fun a => ctx.encK (p a) (key a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encClassicalView (p a)
      ⟨ikA a, ikB a, opkB a, pkPQ a, skPQ a, ekAPub a, spkBPub a, pqct a, key a⟩) enc encBits :=
  (encProd_mk hikA (encProd_mk hikB (encProd_mk hopkB (encProd_mk hpk (encProd_mk hsk
    (encProd_mk hX (encProd_mk hY (encProd_mk hct hkey)))))))).of_enc_eq fun _ => rfl

private theorem computable_pqxdh4DHs {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {sc : ∀ a, ZMod (F.order (p a).groupParameters) × ZMod (F.order (p a).groupParameters) ×
      ZMod (F.order (p a).groupParameters) × ZMod (F.order (p a).groupParameters) ×
      Option (ZMod (F.order (p a).groupParameters))}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (h5 : ComputableInPolyTime (fun a => pqxdhEnc5Scalars F (p a) (sc a)) enc encBits) :
    ComputableInPolyTime (fun a =>
      encProd (ctx.encG (p a)) (encProd (ctx.encG (p a)) (encProd (ctx.encG (p a))
        (encSilentOption (ctx.encG (p a)))))
        (((sc a).1 * (sc a).2.2.2.1) • (S (p a)).g, ((sc a).2.1 * (sc a).2.2.1) • (S (p a)).g,
          ((sc a).2.1 * (sc a).2.2.2.1) • (S (p a)).g,
          (sc a).2.2.2.2.map fun o => ((sc a).2.1 * o) • (S (p a)).g)) enc encBits := by
  have hikA := encProd_fst h5
  have hekA := encProd_fst (encProd_snd h5)
  have h3 := encProd_snd (encProd_snd h5)
  have hikB := encProd_fst h3
  have hspkB := encProd_fst (encProd_snd h3)
  have hopkB := encProd_snd (encProd_snd h3)
  have hdh4 : ComputableInPolyTime
      (fun a => encSilentOption (ctx.encG (p a))
        ((sc a).2.2.2.2.map fun o => ((sc a).2.1 * o) • (S (p a)).g)) enc encBits :=
    (pqxdhOptionSmul ctx hp hopkB (pqxdhSmul ctx hp hekA (pqxdhGen ctx hp))).of_enc_eq fun a => by
      cases (sc a).2.2.2.2 with
      | none => rfl
      | some o =>
        simp only [Option.map_some, Turing.MultiTapeTM.encSilentOption_some, encBits_apply]
        rw [smul_smul, mul_comm]
  exact encProd_mk (pqxdhMulGenSmul ctx hp hikA hspkB)
    (encProd_mk (pqxdhMulGenSmul ctx hp hekA hikB)
      (encProd_mk (pqxdhMulGenSmul ctx hp hekA hspkB) hdh4))

/-- **Uniform `(1^n, d)` strict-PPT DDH certificate for `pqxdhClassicalToDDH`**, directly
discharging `PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`. -/
theorem isPPT_pqxdhClassicalToDDH (useOPK : Bool)
    (A : ∀ p, PQXDHClassicalAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (PK_PQ p) (SK_PQ p) (CT_PQ p) (K p))
    (hA : IsPPTOn ctx.encClassicalViewIn encBool (fun x => A x.param x.val)) :
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (fun n d X Y Z =>
      (S ⟨n, d⟩).pqxdhClassicalToDDH (F.familySampleExp n d) useOPK (A ⟨n, d⟩) X Y Z) := by
  change IsPPTOn F.encDDHInput encBool fun x =>
    (S ⟨x.secParam, x.groupParameters⟩).pqxdhClassicalToDDH
      (F.familySampleExp x.secParam x.groupParameters) useOPK (A ⟨x.secParam, x.groupParameters⟩)
      x.leftPublic x.rightPublic x.candidateShared
  have hProg : IsPPTOn F.encDDHInput encBool (fun x => do
      let p : HandshakeParam F := ⟨x.secParam, x.groupParameters⟩
      let (ikA, ikB, opkB) ← pqxdh3Scalars F useOPK p
      let (pkPQ, skPQ, pqct, ssPQ) ← pqxdhKemDraws S p
      let key := (S p).hkdfCombine (ikA • x.rightPublic) (ikB • x.leftPublic)
        x.candidateShared (opkB.map (· • x.leftPublic)) ssPQ
      A p ⟨ikA, ikB, opkB, pkPQ, skPQ, x.leftPublic, x.rightPublic, pqct, key⟩) := by
    have hp0 := encHandshakeParam_mk_polyTime F
      (F.encDDHInput_secParam_polyTime .id') (F.encDDHInput_groupParameters_polyTime .id')
    refine IsPPTOn.dbind ((isPPTOn_pqxdh3Scalars F useOPK).preprocess hp0) fun s1 hsc => ?_
    refine IsPPTOn.dbind ((isPPTOn_pqxdhKemDraws ctx).preprocess (hp0.comp s1)) fun s2 hkem => ?_
    have hddh := s1.comp s2
    have hp := hp0.comp hddh
    have hsc2 := hsc.comp s2
    have hikA := encProd_fst hsc2
    have hikB := encProd_fst (encProd_snd hsc2)
    have hopkB := encProd_snd (encProd_snd hsc2)
    have hX := F.encDDHInput_leftPublic_polyTime hddh
    have hY := F.encDDHInput_rightPublic_polyTime hddh
    have hZ := F.encDDHInput_candidateShared_polyTime hddh
    have hdh1 := pqxdhSmul ctx hp hikA hY
    have hdh2 := pqxdhSmul ctx hp hikB hX
    have hdh4 := pqxdhOptionSmul ctx hp hopkB hX
    have hpk := encProd_fst hkem
    have hsk := encProd_fst (encProd_snd hkem)
    have hct := encProd_fst (encProd_snd (encProd_snd hkem))
    have hss := encProd_snd (encProd_snd (encProd_snd hkem))
    have hkey := ctx.hHKDFCombine.comp (encParamInput_mk_polyTime F _ _ hp
      (encProd_mk hdh1 (encProd_mk hdh2 (encProd_mk hZ (encProd_mk hdh4 hss)))))
    exact hA.preprocess (encParamInput_mk_polyTime F _ _ hp
      (computable_pqxdhClassicalView ctx hikA hikB hopkB hpk hsk hX hY hct hkey))
  refine hProg.congr fun _ => ?_
  simp only [pqxdhClassicalToDDH, pqxdh3Scalars, pqxdhKemDraws, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `pqxdhClassicalToDualPRF`** via
`Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_pqxdhClassicalToDualPRF (useOPK : Bool)
    (A : ∀ p, PQXDHClassicalAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (PK_PQ p) (SK_PQ p) (CT_PQ p) (K p))
    (hA : IsPPTOn ctx.encClassicalViewIn encBool (fun x => A x.param x.val))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op
      (F.Carrier p.groupParameters × F.Carrier p.groupParameters ×
        Option (F.Carrier p.groupParameters) × K_PQ p) fun _ => K p)
    (hEncQ : ComputableInPolyTime (fun x => (c x.param).encodeQuery x.val)
      ctx.encClassicalPRFQueryIn (encProd opEncoding encBits))
    (decK : ∀ p, List Bool → K p)
    (hDecK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encK x.1 (decK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun p =>
      (c p).toWord (fun _ => maxReply p) (fun _ => decK p)
        ((S p).pqxdhClassicalToDualPRF
          (F.familySampleExp p.secParam p.groupParameters) useOPK (A p))) := by
  have hProg : IsOraclePPTOn (encHandshakeParam F) encBool (fun p => do
      let (ekA, spkB, ikA, ikB, opkB) ← ProbOracleComp.sample (pqxdh5Scalars F useOPK p)
      let (pkPQ, skPQ, pqct, ssPQ) ← ProbOracleComp.sample (pqxdhKemDraws S p)
      let X := ekA • (S p).g
      let Y := spkB • (S p).g
      let key ← (c p).queryWord (fun _ => maxReply p) (fun _ => decK p)
        (ikA • Y, ikB • X, opkB.map (· • X), ssPQ)
      ProbOracleComp.sample (A p ⟨ikA, ikB, opkB, pkPQ, skPQ, X, Y, pqct, key⟩)) := by
    refine IsOraclePPTOn.dsample (isPPTOn_pqxdh5Scalars F useOPK) fun s1 h5 => ?_
    refine IsOraclePPTOn.dsample ((isPPTOn_pqxdhKemDraws ctx).preprocess s1) fun s2 hkem => ?_
    have hp2 := s1.comp s2
    have h52 := h5.comp s2
    have hekA := encProd_fst h52
    have hspkB := encProd_fst (encProd_snd h52)
    have h32 := encProd_snd (encProd_snd h52)
    have hikA := encProd_fst h32
    have hikB := encProd_fst (encProd_snd h32)
    have hopkB := encProd_snd (encProd_snd h32)
    have hX := pqxdhSmul ctx hp2 hekA (pqxdhGen ctx hp2)
    have hY := pqxdhSmul ctx hp2 hspkB (pqxdhGen ctx hp2)
    have hqArg := encProd_mk (pqxdhSmul ctx hp2 hikA hY)
      (encProd_mk (pqxdhSmul ctx hp2 hikB hX)
        (encProd_mk (pqxdhOptionSmul ctx hp2 hopkB hX)
          (encProd_snd (encProd_snd (encProd_snd hkem)))))
    refine IsOraclePPTOn.dbind (isOraclePPTOn_pqxdhQueryWord c hEncQ decK hDecK maxReply hMaxReply
      hp2 hqArg) fun s3 hkey => ?_
    have hkem3 := hkem.comp s3
    exact (hA.preprocess (encParamInput_mk_polyTime F _ _ (hp2.comp s3)
      (computable_pqxdhClassicalView ctx (hikA.comp s3) (hikB.comp s3) (hopkB.comp s3)
        (encProd_fst hkem3) (encProd_fst (encProd_snd hkem3)) (hX.comp s3) (hY.comp s3)
        (encProd_fst (encProd_snd (encProd_snd hkem3))) hkey))).isOraclePPTOn
  refine hProg.congr fun p State oracle s => ?_
  simp only [pqxdhClassicalToDualPRF, pqxdh5Scalars, pqxdh3Scalars, pqxdhKemDraws,
    OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query,
    ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind]

/-- **Uniform `(1^n, d)` strict-PPT certificate for `pqxdhPQToKEMCPA`**. -/
theorem isPPTOn_pqxdhPQToKEMCPA (useOPK : Bool)
    (A : ∀ p, PQXDHPQAdversary (F.order p.groupParameters) (PK_PQ p) (CT_PQ p) (K p))
    (hA : IsPPTOn ctx.encPQViewIn encBool (fun x => A x.param x.val)) :
    IsPPTOn ctx.encKEMChallengeIn encBool (fun x =>
      (S x.param).pqxdhPQToKEMCPA
        (F.familySampleExp x.param.secParam x.param.groupParameters) useOPK (A x.param) x.val) := by
  have hProg : IsPPTOn ctx.encKEMChallengeIn encBool (fun x => do
      let (ikA, ekA, ikB, spkB, opkB) ← pqxdh5Scalars F useOPK x.param
      let dh1 := (ikA * spkB) • (S x.param).g
      let dh2 := (ekA * ikB) • (S x.param).g
      let dh3 := (ekA * spkB) • (S x.param).g
      let dh4 := opkB.map fun o => (ekA * o) • (S x.param).g
      let key := (S x.param).hkdfCombine dh1 dh2 dh3 dh4 x.val.key
      A x.param ⟨ikA, ekA, ikB, spkB, opkB, x.val.pk, x.val.ct, key⟩) := by
    have hp0 := encParamInput_param_polyTime F _ ctx.encKEMChallenge .id'
    refine IsPPTOn.dbind ((isPPTOn_pqxdh5Scalars F useOPK).preprocess hp0) fun s1 h5 => ?_
    have hp := hp0.comp s1
    have hch := (encParamInput_val_polyTime F _ ctx.encKEMChallenge s1).of_enc_eq fun _ => rfl
    have h4dh := computable_pqxdh4DHs ctx hp h5
    have hdh1 := encProd_fst h4dh
    have hdh2 := encProd_fst (encProd_snd h4dh)
    have hdh3 := encProd_fst (encProd_snd (encProd_snd h4dh))
    have hdh4 := encProd_snd (encProd_snd (encProd_snd h4dh))
    have hkey := ctx.hHKDFCombine.comp (encParamInput_mk_polyTime F _ _ hp
      (encProd_mk hdh1 (encProd_mk hdh2
        (encProd_mk hdh3 (encProd_mk hdh4 (encProd_snd (encProd_snd hch)))))))
    have hview := (encProd_mk (encProd_fst h5) (encProd_mk (encProd_fst (encProd_snd h5))
      (encProd_mk (encProd_fst (encProd_snd (encProd_snd h5)))
        (encProd_mk (encProd_fst (encProd_snd (encProd_snd (encProd_snd h5))))
          (encProd_mk (encProd_snd (encProd_snd (encProd_snd (encProd_snd h5))))
            (encProd_mk (encProd_fst hch)
              (encProd_mk (encProd_fst (encProd_snd hch)) hkey))))))).of_enc_eq fun _ => rfl
    exact hA.preprocess (encParamInput_mk_polyTime F _ _ hp hview)
  refine hProg.congr fun _ => ?_
  simp only [pqxdhPQToKEMCPA, pqxdh5Scalars, pqxdh3Scalars, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `pqxdhPQToDualPRF`** via
`Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_pqxdhPQToDualPRF (useOPK : Bool)
    (A : ∀ p, PQXDHPQAdversary (F.order p.groupParameters) (PK_PQ p) (CT_PQ p) (K p))
    (hA : IsPPTOn ctx.encPQViewIn encBool (fun x => A x.param x.val))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op
      (F.Carrier p.groupParameters × F.Carrier p.groupParameters ×
        F.Carrier p.groupParameters × Option (F.Carrier p.groupParameters)) fun _ => K p)
    (hEncQ : ComputableInPolyTime (fun x => (c x.param).encodeQuery x.val)
      ctx.encPQPRFQueryIn (encProd opEncoding encBits))
    (decK : ∀ p, List Bool → K p)
    (hDecK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encK x.1 (decK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun p =>
      (c p).toWord (fun _ => maxReply p) (fun _ => decK p)
        ((S p).pqxdhPQToDualPRF
          (F.familySampleExp p.secParam p.groupParameters) useOPK (A p))) := by
  have hProg : IsOraclePPTOn (encHandshakeParam F) encBool (fun p => do
      let (pkPQ, _, pqct, _) ← ProbOracleComp.sample (pqxdhKemDraws S p)
      let (ikA, ekA, ikB, spkB, opkB) ← ProbOracleComp.sample (pqxdh5Scalars F useOPK p)
      let dh1 := (ikA * spkB) • (S p).g
      let dh2 := (ekA * ikB) • (S p).g
      let dh3 := (ekA * spkB) • (S p).g
      let dh4 := opkB.map fun o => (ekA * o) • (S p).g
      let key ← (c p).queryWord (fun _ => maxReply p) (fun _ => decK p) (dh1, dh2, dh3, dh4)
      ProbOracleComp.sample (A p ⟨ikA, ekA, ikB, spkB, opkB, pkPQ, pqct, key⟩)) := by
    refine IsOraclePPTOn.dsample (isPPTOn_pqxdhKemDraws ctx) fun s1 hkem => ?_
    refine IsOraclePPTOn.dsample ((isPPTOn_pqxdh5Scalars F useOPK).preprocess s1) fun s2 h5 => ?_
    have hp2 := s1.comp s2
    refine IsOraclePPTOn.dbind (isOraclePPTOn_pqxdhQueryWord c hEncQ decK hDecK maxReply hMaxReply
      hp2 (computable_pqxdh4DHs ctx hp2 h5)) fun s3 hkey => ?_
    have hkem3 := hkem.comp (s2.comp s3)
    have h53 := h5.comp s3
    have hview := (encProd_mk (encProd_fst h53) (encProd_mk (encProd_fst (encProd_snd h53))
      (encProd_mk (encProd_fst (encProd_snd (encProd_snd h53)))
        (encProd_mk (encProd_fst (encProd_snd (encProd_snd (encProd_snd h53))))
          (encProd_mk (encProd_snd (encProd_snd (encProd_snd (encProd_snd h53))))
            (encProd_mk (encProd_fst hkem3)
              (encProd_mk (encProd_fst (encProd_snd (encProd_snd hkem3))) hkey))))))).of_enc_eq
      fun _ => rfl
    exact (hA.preprocess (encParamInput_mk_polyTime F _ _ (hp2.comp s3) hview)).isOraclePPTOn
  refine hProg.congr fun p State oracle s => ?_
  simp only [pqxdhPQToDualPRF, pqxdh5Scalars, pqxdh3Scalars, pqxdhKemDraws,
    OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query,
    ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind]

/-- **Uniform `(1^n, d)` strict-PPT certificate for `pqxdhLiftToClassical`**. -/
theorem isPPTOn_pqxdhLiftToClassical
    (A : ∀ p, PQXDHHybridAdversary (F.Carrier p.groupParameters) (PK_PQ p) (CT_PQ p) (K p))
    (hA : IsPPTOn ctx.encHybridViewIn encBool (fun x => A x.param x.val)) :
    IsPPTOn ctx.encClassicalViewIn encBool (fun x =>
      (S x.param).pqxdhLiftToClassical (A x.param) x.val) := by
  have hp := encParamInput_param_polyTime F _ ctx.encClassicalView .id'
  have hv := (encParamInput_val_polyTime F _ ctx.encClassicalView .id').of_enc_eq fun _ => rfl
  have r1 := encProd_snd hv
  have r2 := encProd_snd r1
  have r3 := encProd_snd r2
  have r4 := encProd_snd r3
  have r5 := encProd_snd r4
  have r6 := encProd_snd r5
  have r7 := encProd_snd r6
  have hgen := pqxdhGen ctx hp
  have hopkPub := pqxdhOptionSmul ctx hp (encProd_fst r2) hgen
  have hhyb := (encProd_mk (pqxdhSmul ctx hp (encProd_fst hv) hgen)
    (encProd_mk (encProd_fst r5)
      (encProd_mk (pqxdhSmul ctx hp (encProd_fst r1) hgen)
        (encProd_mk (encProd_fst r6) (encProd_mk hopkPub
          (encProd_mk (encProd_fst r3)
            (encProd_mk (encProd_fst r7) (encProd_snd r7)))))))).of_enc_eq fun _ => rfl
  exact hA.preprocess (encParamInput_mk_polyTime F _ _ hp hhyb)

/-- **Uniform `(1^n, d)` strict-PPT certificate for `pqxdhLiftToPQ`**. -/
theorem isPPTOn_pqxdhLiftToPQ
    (A : ∀ p, PQXDHHybridAdversary (F.Carrier p.groupParameters) (PK_PQ p) (CT_PQ p) (K p))
    (hA : IsPPTOn ctx.encHybridViewIn encBool (fun x => A x.param x.val)) :
    IsPPTOn ctx.encPQViewIn encBool (fun x =>
      (S x.param).pqxdhLiftToPQ (A x.param) x.val) := by
  have hp := encParamInput_param_polyTime F _ ctx.encPQView .id'
  have hv := (encParamInput_val_polyTime F _ ctx.encPQView .id').of_enc_eq fun _ => rfl
  have r1 := encProd_snd hv
  have r2 := encProd_snd r1
  have r3 := encProd_snd r2
  have r4 := encProd_snd r3
  have r5 := encProd_snd r4
  have r6 := encProd_snd r5
  have hgen := pqxdhGen ctx hp
  have hopkPub := pqxdhOptionSmul ctx hp (encProd_fst r4) hgen
  have hhyb := (encProd_mk (pqxdhSmul ctx hp (encProd_fst hv) hgen)
    (encProd_mk (pqxdhSmul ctx hp (encProd_fst r1) hgen)
      (encProd_mk (pqxdhSmul ctx hp (encProd_fst r2) hgen)
        (encProd_mk (pqxdhSmul ctx hp (encProd_fst r3) hgen)
          (encProd_mk hopkPub (encProd_mk (encProd_fst r5)
            (encProd_mk (encProd_fst r6) (encProd_snd r6)))))))).of_enc_eq fun _ => rfl
  exact hA.preprocess (encParamInput_mk_polyTime F _ _ hp hhyb)

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `pqxdhBundleAuthToEUFCMA`** via
`Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_pqxdhBundleAuthToEUFCMA
    (A : ∀ p, PQXDHBundleAuthAdversary
      (F.Carrier p.groupParameters) (PK_PQ p) (PK_Sig p) (Sig p))
    (hA : IsPPTOn ctx.encBundleAuthIn encBits (fun x =>
      let (pkSig, spk, s1, pqpk, s2) := x.val
      ctx.encBundleAuthOut x.param <$> A x.param pkSig spk s1 pqpk s2))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op (Msg_Sig p) fun _ => Sig p)
    (hEncQ : ComputableInPolyTime (fun x => (c x.param).encodeQuery x.val)
      ctx.encMsgSigIn (encProd opEncoding encBits))
    (decSig : ∀ p, List Bool → Sig p)
    (hDecSig : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encSig x.1 (decSig x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn ctx.encPKSigIn encBits (fun x =>
      ctx.encForgeOut x.param <$>
        (c x.param).toWord (fun _ => maxReply x.param) (fun _ => decSig x.param)
          ((S x.param).pqxdhBundleAuthToEUFCMA
            (F.familySampleExp x.param.secParam x.param.groupParameters) (A x.param) x.val)) := by
  have hs := F.isPPTOn_familySampleExp
    (encHandshakeParam_secParam_polyTime F .id')
    (encHandshakeParam_groupParameters_polyTime F .id')
  have hProg : IsOraclePPTOn ctx.encPKSigIn encBits (fun x => do
      let spkB ← ProbOracleComp.sample (F.familySampleExp x.param.secParam x.param.groupParameters)
      let spkBPub := spkB • (S x.param).g
      let (pqpkB, _) ← ProbOracleComp.sample (S x.param).pqKem.keyGen
      let sigSPK ← (c x.param).queryWord (fun _ => maxReply x.param) (fun _ => decSig x.param)
        ((S x.param).encodeSPKMsg spkBPub)
      let sigPQPK ← (c x.param).queryWord (fun _ => maxReply x.param) (fun _ => decSig x.param)
        ((S x.param).encodePQPKMsg pqpkB)
      let b' ← ProbOracleComp.sample (A x.param x.val spkBPub sigSPK pqpkB sigPQPK)
      if decide (b'.spkBPub ≠ spkBPub) then
        return ctx.encForgeOut x.param ((S x.param).encodeSPKMsg b'.spkBPub, b'.sigSPK)
      else
        return ctx.encForgeOut x.param ((S x.param).encodePQPKMsg b'.pqpkB, b'.sigPQPK)) := by
    have hp0 := encParamInput_param_polyTime F _ ctx.encPKSig .id'
    refine IsOraclePPTOn.dsample (hs.preprocess hp0) fun s1 hspkB => ?_
    have hp1 := hp0.comp s1
    refine IsOraclePPTOn.dsample (ctx.hKEMKeyGen.preprocess hp1) fun s2 hkem => ?_
    have hp2 := hp1.comp s2
    have hspkPub2 := pqxdhSmul ctx hp2 (hspkB.comp s2) (pqxdhGen ctx hp2)
    have hpqpk2 := encProd_fst hkem
    refine IsOraclePPTOn.dbind (isOraclePPTOn_pqxdhQueryWord c hEncQ decSig hDecSig maxReply
      hMaxReply hp2 (ctx.hEncodeSPK.comp (encParamInput_mk_polyTime F _ _ hp2 hspkPub2)))
      fun s3 hsig1 => ?_
    have hp3 := hp2.comp s3
    refine IsOraclePPTOn.dbind (isOraclePPTOn_pqxdhQueryWord c hEncQ decSig hDecSig maxReply
      hMaxReply hp3 (ctx.hEncodePQPK.comp (encParamInput_mk_polyTime F _ _ hp3 (hpqpk2.comp s3))))
      fun s4 hsig2 => ?_
    have hp4 := hp3.comp s4
    have hpkSig4 := encParamInput_val_polyTime F _ ctx.encPKSig (s1.comp (s2.comp (s3.comp s4)))
    have hspkPub4 := hspkPub2.comp (s3.comp s4)
    refine IsOraclePPTOn.dsample (hA.preprocess (encParamInput_mk_polyTime F _ _ hp4
      (encProd_mk hpkSig4 (encProd_mk hspkPub4
        (encProd_mk (hsig1.comp s4) (encProd_mk (hpqpk2.comp (s3.comp s4)) hsig2))))))
      fun s5 hout => ?_
    have hp5 := hp4.comp s5
    have hr2 := encProd_snd (encProd_snd (hout.of_enc_eq fun _ => rfl))
    have hspk' := encProd_fst hr2
    have hsig1' := encProd_fst (encProd_snd hr2)
    have hr5 := encProd_snd (encProd_snd (encProd_snd hr2))
    refine IsOraclePPTOn.cond (decide_ne_of_enc hspk' (hspkPub4.comp s5))
      (encProd_mk (ctx.hEncodeSPK.comp (encParamInput_mk_polyTime F _ _ hp5 hspk'))
        hsig1').isOraclePPTOn
      (encProd_mk (ctx.hEncodePQPK.comp (encParamInput_mk_polyTime F _ _ hp5 (encProd_fst hr5)))
        (encProd_snd hr5)).isOraclePPTOn
  refine hProg.congr fun x State oracle s =>
    congrArg (fun prog => ProbOracleComp.runWith oracle prog s) ?_
  simp only [pqxdhBundleAuthToEUFCMA, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, map_bind]
  refine congrArg (Bind.bind _) (funext fun spkB => congrArg (Bind.bind _) (funext fun _ =>
    congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun b' => ?_)))))
  simp only [decide_eq_true_eq]
  split_ifs <;> simp only [OracleCodec.toWord_pure, map_pure]

/-- **Uniform `(1^n, d)` strict-PPT certificate for the defensive MITM counterexample phase 1
(`pqxdhUnverifiedMITMPhase1`)**. -/
theorem isPPTOn_pqxdhUnverifiedMITMPhase1 :
    IsPPTOn ctx.encScalarIn encBits (fun x =>
      ctx.encMITMPhase1Out x.param <$> (S x.param).pqxdhUnverifiedMITMPhase1 x.val) := by
  have hp0 := encParamInput_param_polyTime F _ ctx.encExp .id'
  unfold pqxdhUnverifiedMITMPhase1
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind (ctx.hKEMKeyGen.preprocess hp0) fun s1 hkem => ?_
  have hp1 := hp0.comp s1
  have hspkM := encParamInput_val_polyTime F _ ctx.encExp s1
  exact (encProd_mk (pqxdhSmul ctx hp1 hspkM (pqxdhGen ctx hp1)) hkem).isPPTOn

/-- **Uniform `(1^n, d)` strict-PPT certificate for the defensive MITM counterexample phase 2
(`pqxdhUnverifiedMITMPhase2`)**. -/
theorem isPPTOn_pqxdhUnverifiedMITMPhase2 [∀ p, DecidableEq (K p)] :
    IsPPTOn ctx.encMITMPhase2In encBool (fun x =>
      let (spkM, skM, ikA, ekA, pqct, ikB, k) := x.val
      (S x.param).pqxdhUnverifiedMITMPhase2 spkM skM ikA ekA pqct ikB k) := by
  have hp0 := encParamInput_param_polyTime F _ (fun p => encProd (ctx.encExp p)
    (encProd (ctx.encSKPQ p) (encProd (ctx.encG p) (encProd (ctx.encG p)
      (encProd (ctx.encCTPQ p) (encProd (ctx.encExp p) (ctx.encK p))))))) .id'
  have hv0 := encParamInput_val_polyTime F _ (fun p => encProd (ctx.encExp p)
    (encProd (ctx.encSKPQ p) (encProd (ctx.encG p) (encProd (ctx.encG p)
      (encProd (ctx.encCTPQ p) (encProd (ctx.encExp p) (ctx.encK p))))))) .id'
  have hspkM0 := encProd_fst hv0
  have r1 := encProd_snd hv0
  have hskM0 := encProd_fst r1
  have r2 := encProd_snd r1
  have hikA0 := encProd_fst r2
  have r3 := encProd_snd r2
  have hekA0 := encProd_fst r3
  have r4 := encProd_snd r3
  have hpqct0 := encProd_fst r4
  have r5 := encProd_snd r4
  have hikB0 := encProd_fst r5
  have hk0 := encProd_snd r5
  have hdec : IsPPTOn ctx.encMITMPhase2In encBits (fun x =>
      encSilentOption (ctx.encKPQ x.param) <$>
        pure ((S x.param).pqKem.decaps x.val.2.1 x.val.2.2.2.2.1)) :=
    (ctx.hKEMDecaps.comp (encParamInput_mk_polyTime F _ _ hp0
      (encProd_mk hskM0 hpqct0))).isPPTOn.congr fun _ => by
      simp only [ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_map, Function.comp_apply]
  refine (IsPPTOn.dbind_option hdec (ComputableInPolyTime.const false).isPPTOn
    fun s1 hss => ?_).congr fun x => by
      simp only [pqxdhUnverifiedMITMPhase2, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
      cases (S x.param).pqKem.decaps x.val.2.1 x.val.2.2.2.2.1 <;> rfl
  have hp1 := hp0.comp s1
  have hdh1 := pqxdhSmul ctx hp1 (hspkM0.comp s1) (hikA0.comp s1)
  have hdh2 := pqxdhSmul ctx hp1 (hikB0.comp s1) (hekA0.comp s1)
  have hdh3 := pqxdhSmul ctx hp1 (hspkM0.comp s1) (hekA0.comp s1)
  have hskReal := ctx.hHKDFCombine.comp (encParamInput_mk_polyTime F _ _ hp1 (encProd_mk hdh1
    (encProd_mk hdh2 (encProd_mk hdh3 (encProd_mk encSilentOption_none hss)))))
  exact (decide_eq_of_enc (hk0.comp s1) hskReal).isPPTOn

end Certs

end Cslib.Crypto.Protocols.Handshake.PQXDH
