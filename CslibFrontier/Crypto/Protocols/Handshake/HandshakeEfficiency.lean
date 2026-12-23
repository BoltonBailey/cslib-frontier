/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bytes
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
public import CslibFrontier.Crypto.Protocols.Handshake.NoiseXX
public import CslibFrontier.Crypto.Protocols.Handshake.TLS13Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Probabilistic.PPT.Dependent
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict-PPT Efficiency Certificates for TLS 1.3 and Noise XX Reductions

Uniform `(1^n, d)`-indexed strict-PPT (`IsPPTOn`, `PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`)
and strict oracle-PPT (`IsOraclePPTOn`, lowered to word oracles via `Cslib.OracleCodec.toWord`
with unary-polynomial reply caps) efficiency certificates for every explicit security reduction
defined in `CslibFrontier.Crypto.Protocols.Handshake.TLS13Core` and
`CslibFrontier.Crypto.Protocols.Handshake.NoiseXX` over an arbitrary
`PrimeOrderGroupFamily`, drawing exponents via `PrimeOrderGroupFamily.familySampleExp` (casting
`PrimeOrderGroupFamily.sampleExp n d` modulo `F.order d`, within statistical distance `1 / 2 ^ n`
of exact uniform on `ZMod (F.order d)`).

Each certificate constructs one uniform strict-(oracle-)PPT Turing machine reading the unary
security parameter `1^n` and public group parameters `d` (`encHandshakeParam F`, `encParamInput`,
or `PrimeOrderGroupFamily.encDDHInput`) rather than fixing finite instances outside the machine
clock. The three DDH reductions directly discharge `PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.HandshakeParam`,
  `Cslib.Crypto.Protocols.Handshake.encHandshakeParam`,
  `Cslib.Crypto.Protocols.Handshake.ParamInput`,
  `Cslib.Crypto.Protocols.Handshake.encParamInput`: uniform `(1^n, d)` parameter and dependent
  input encodings over a `PrimeOrderGroupFamily`.
* `Cslib.Crypto.Protocols.Handshake.TLS13EncCtx`: uniform `(1^n, d)`-indexed encoding and
  primitive-PPT context for a family of `TLS13Scheme` instances.
* `Cslib.Crypto.Protocols.Handshake.NoiseXXEncCtx`: uniform `(1^n, d)`-indexed encoding and
  primitive-PPT context for a family of `NoiseXXScheme` instances.

## Main results

* Uniform `(1^n, d)` strict-PPT and strict oracle-PPT certificates for all 14 TLS 1.3 reductions
  (`isPPTOn_tls13FSCont`, `isPPTOn_tls13FSIdealCont`, `isPPTOn_tls13BindCont`,
  `isPPT_tls13ToDDH`, `isPPTOn_tls13ToHsExtractKDF`, `isOraclePPTOn_tls13ToHsExpandPRF`,
  `isPPTOn_tls13FSToMsExtractKDF`, `isOraclePPTOn_tls13FSToApExpandPRF`,
  `isOraclePPTOn_tls13ToSigForger`, `isPPTOn_tls13ToCVCRHF`, `isPPTOn_tls13ToBindCRHF`,
  `isPPTOn_tls13BindToFkKDF`, `isPPTOn_tls13BindToMACChoose`, `isPPTOn_tls13BindToMACGuess`).
* Uniform `(1^n, d)` strict-PPT and strict oracle-PPT certificates for all 8 parameterized Noise XX
  reductions (`isPPT_noiseXXFSToDDH`, `isPPTOn_noiseXXFSToEeKDF`,
  `isOraclePPTOn_noiseXXFSToEsPRF`, `isOraclePPTOn_noiseXXFSToSePRF`,
  `isPPTOn_noiseXXFSToSplitKDF`, `isPPT_noiseXXKCIToDDH`, `isOraclePPTOn_noiseXXKCIToDualPRF`,
  `isPPTOn_noiseXXKCIToAEADForge`).
-/

public section

namespace Cslib.Crypto.Protocols.Handshake

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime (encProd_mk encProd_fst encProd_snd
  encSilentOption_none encSilentOption_some decide_eq_of_enc decide_ne_of_enc)

/-! ### 1. Structure/inductive encodings -/

section Encodings

variable {G R Aux K D PK SK Sig St₁ St₂ CTStatic CTEmpty : Type} {q : ℕ}

/-- Polynomial-time encoding of `TLS13Label`. -/
abbrev encTLS13Label : TLS13Label ↪ List Bool :=
  encFinEnum TLS13Label

/-- Polynomial-time encoding of `TLS13ClientHello`. -/
enc_structure encTLS13ClientHello (encG : G ↪ List Bool) (encR : R ↪ List Bool) :
    TLS13ClientHello G R where
  clientRandom : encR, ephemeralShare : encG

/-- Polynomial-time encoding of `TLS13ServerHello`. -/
enc_structure encTLS13ServerHello (encG : G ↪ List Bool) (encR : R ↪ List Bool) :
    TLS13ServerHello G R where
  serverRandom : encR, ephemeralShare : encG

/-- Polynomial-time encoding of `TLS13ServerFlight`. -/
enc_structure encTLS13ServerFlight (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) (encSig : Sig ↪ List Bool) (encK : K ↪ List Bool) :
    TLS13ServerFlight G R Aux Sig K where
  sh : (encTLS13ServerHello encG encR), ee : encAux, cert : encAux,
  certVerify : encSig, finished : encK

/-- Polynomial-time encoding of `TLS13CVTranscript`. -/
enc_structure encTLS13CVTranscript (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) :
    TLS13CVTranscript G R Aux where
  ch : (encTLS13ClientHello encG encR), sh : (encTLS13ServerHello encG encR),
  ee : encAux, cert : encAux

/-- Polynomial-time encoding of `TLS13FinTranscript`. -/
enc_structure encTLS13FinTranscript (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) (encSig : Sig ↪ List Bool) :
    TLS13FinTranscript G R Aux Sig where
  cv : (encTLS13CVTranscript encG encR encAux), certVerify : encSig

/-- Polynomial-time encoding of `TLS13FullTranscript`. -/
enc_structure encTLS13FullTranscript (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) (encSig : Sig ↪ List Bool) (encK : K ↪ List Bool) :
    TLS13FullTranscript G R Aux Sig K where
  fin : (encTLS13FinTranscript encG encR encAux encSig), finished : encK

/-- Polynomial-time encoding of `TLS13Scheme.TLS13MatchedInput`. -/
enc_structure encTLS13MatchedInput (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encAux : Aux ↪ List Bool) (encSig : Sig ↪ List Bool) (encK : K ↪ List Bool)
    (encSK : SK ↪ List Bool) (encSt₂ : St₂ ↪ List Bool) :
    TLS13Scheme.TLS13MatchedInput G R Aux Sig K SK St₂ where
  state : encSt₂, sk : encSK,
  serverTranscript : (encTLS13FullTranscript encG encR encAux encSig encK),
  clientTranscript : (encTLS13FullTranscript encG encR encAux encSig encK),
  sigValid : encBool, finishedKey : encK, derivedHandshake : encK

/-- Polynomial-time encoding of `TLS13Scheme.TLS13BindMACState`. -/
enc_structure encTLS13BindMACState (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encSig : Sig ↪ List Bool) (encSt₁ : St₁ ↪ List Bool) :
    TLS13Scheme.TLS13BindMACState G R Sig St₁ where
  ch : (encTLS13ClientHello encG encR), sh : (encTLS13ServerHello encG encR),
  sig : encSig, st₁ : encSt₁

/-- Polynomial-time encoding of `NoiseXXMsg1`. -/
enc_structure encNoiseXXMsg1 (encG : G ↪ List Bool) :
    NoiseXXMsg1 G where
  ephemeral : encG

/-- Polynomial-time encoding of `NoiseXXMsg2`. -/
enc_structure encNoiseXXMsg2 (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool)
    (encE : CTEmpty ↪ List Bool) :
    NoiseXXMsg2 G CTStatic CTEmpty where
  ephemeral : encG, encStatic : encS, encPayload : encE

/-- Polynomial-time encoding of `NoiseXXMsg3`. -/
enc_structure encNoiseXXMsg3 (encS : CTStatic ↪ List Bool) (encE : CTEmpty ↪ List Bool) :
    NoiseXXMsg3 CTStatic CTEmpty where
  encStatic : encS, encPayload : encE

/-- Polynomial-time encoding of `NoiseXXTranscript`. -/
enc_structure encNoiseXXTranscript (encG : G ↪ List Bool) (encS : CTStatic ↪ List Bool)
    (encE : CTEmpty ↪ List Bool) :
    NoiseXXTranscript G CTStatic CTEmpty where
  msg1 : (encNoiseXXMsg1 encG), msg2 : (encNoiseXXMsg2 encG encS encE),
  msg3 : (encNoiseXXMsg3 encS encE)

/-- Polynomial-time encoding of `NoiseXXScheme.NoiseXXFSView`. -/
enc_structure encNoiseXXFSView (encExp : ZMod q ↪ List Bool) (encG : G ↪ List Bool)
    (encK : K ↪ List Bool) (encD : D ↪ List Bool) (encS : CTStatic ↪ List Bool)
    (encE : CTEmpty ↪ List Bool) :
    NoiseXXScheme.NoiseXXFSView G q K D CTStatic CTEmpty where
  initStaticPriv : encExp, respStaticPriv : encExp,
  transcript : (encNoiseXXTranscript encG encS encE),
  handshakeHash : encD, challengeKeys : (encProd encK encK)

/-- Polynomial-time encoding of a DDH group-element triple `(X, Y, Z)`: right-nested `encProd`
framing `X` via `encG`, then framing `Y` via `encG`, followed by unframed trailing `Z` via
`encG`. -/
abbrev encDDHTriple (encG : G ↪ List Bool) : (G × G × G) ↪ List Bool :=
  encProd encG (encProd encG encG)

/-- Polynomial-time encoding of a 4-argument nonce-bearing `NonceCipher` input `(k, x, ad, n)`:
right-nested `encProd` framing key `k` (`encK`), then payload or ciphertext `x` (`encX`), then
associated data `ad` (`encD`), followed by unframed trailing binary nonce `n` (`encNat`). -/
abbrev encAEADNonceIn {X : Type} (encK : K ↪ List Bool) (encX : X ↪ List Bool)
    (encD : D ↪ List Bool) : (K × X × D × ℕ) ↪ List Bool :=
  encProd encK (encProd encX (encProd encD encNat))

end Encodings

/-! ### 2. Uniform `(1^n, d)` family encodings and exponent sampling -/

/-- Uniform `(1^n, d)` parameter bundle for a handshake protocol family over a
`PrimeOrderGroupFamily`: unary security parameter `secParam` and public group parameters
`groupParameters`. -/
structure HandshakeParam (F : PrimeOrderGroupFamily) : Type where
  /-- Security parameter `n`, encoded in unary (`1^n`). -/
  secParam : ℕ
  /-- Public prime-order group parameters `d`, encoded via `F.encDesc`. -/
  groupParameters : F.Desc

/-- Encoding of `HandshakeParam F` framing unary `1^n` before `F.encDesc d`. -/
enc_structure encHandshakeParam (F : PrimeOrderGroupFamily) : HandshakeParam F where
  secParam : encUnary, groupParameters : F.encDesc

/-- Dependent input pairing uniform `(1^n, d)` parameters with a parameter-indexed value `V p`. -/
structure ParamInput (F : PrimeOrderGroupFamily) (V : HandshakeParam F → Type) : Type where
  /-- Uniform `(1^n, d)` parameter bundle. -/
  param : HandshakeParam F
  /-- Parameter-indexed value. -/
  val : V param

/-- Encoding of `ParamInput F V` framing `(1^n, d)` before the encoded `V p` value. -/
enc_structure encParamInput (F : PrimeOrderGroupFamily) (V : HandshakeParam F → Type)
    (encV : ∀ p, V p ↪ List Bool) : ParamInput F V where
  param : (encHandshakeParam F),
  val : (encV param) using (encV param).injective

/-! #### Private `HandshakeParam` / `ParamInput` combinators -/

section DependentCombinators

private theorem sparam {F : PrimeOrderGroupFamily}
    {V : HandshakeParam F → Type} {encV : ∀ p, V p ↪ List Bool} :
    ComputableInPolyTime (ParamInput.param (F := F) (V := V))
      (encParamInput F V encV) (encHandshakeParam F) :=
  encParamInput_param_polyTime F V encV ComputableInPolyTime.id'

private theorem computable_param_sec {F : PrimeOrderGroupFamily} :
    ComputableInPolyTime (HandshakeParam.secParam (F := F))
      (encHandshakeParam F) encUnary :=
  encHandshakeParam_secParam_polyTime F ComputableInPolyTime.id'

private theorem computable_param_desc {F : PrimeOrderGroupFamily} :
    ComputableInPolyTime (HandshakeParam.groupParameters (F := F))
      (encHandshakeParam F) F.encDesc :=
  encHandshakeParam_groupParameters_polyTime F ComputableInPolyTime.id'

@[local fun_prop]
private theorem computable_paramInput_val {F : PrimeOrderGroupFamily}
    {V : HandshakeParam F → Type} {encV : ∀ p, V p ↪ List Bool} :
    ComputableInPolyTime (fun x : ParamInput F V => encV x.param x.val)
      (encParamInput F V encV) encBits :=
  encParamInput_val_polyTime F V encV ComputableInPolyTime.id'

private theorem IsPPTOn.dbind_param {F : PrimeOrderGroupFamily} {α γ : Type}
    {B : HandshakeParam F → Type} {encA : α ↪ List Bool} {encB : ∀ p, B p ↪ List Bool}
    {encC : γ ↪ List Bool} {p : α → HandshakeParam F}
    {first : ∀ p, ProbComp (B p)} {second : ∀ a, B (p a) → ProbComp γ}
    (hp : ComputableInPolyTime p encA (encHandshakeParam F))
    (hfirst : IsPPTOn (encHandshakeParam F) encBits (fun q => encB q <$> first q))
    (hsecond : ComputableInPolyTime (Sigma.fst (β := fun a => B (p a)))
        (encSigma encA (fun a => encB (p a))) encA →
      ComputableInPolyTime (fun x : Σ a, B (p a) => encB (p x.1) x.2)
        (encSigma encA (fun a => encB (p a))) encBits →
      IsPPTOn (encSigma encA (fun a => encB (p a))) encC (fun x => second x.1 x.2)) :
    IsPPTOn encA encC (fun a => first (p a) >>= second a) :=
  IsPPTOn.dbind (hfirst.preprocess hp) hsecond

private theorem IsOraclePPTOn.dsample_param {F : PrimeOrderGroupFamily} {Op α γ : Type}
    [DecidableEq Op] {B : HandshakeParam F → Type} {encA : α ↪ List Bool}
    {encB : ∀ p, B p ↪ List Bool} {encC : γ ↪ List Bool} {p : α → HandshakeParam F}
    {first : ∀ p, ProbComp (B p)} {second : ∀ a, B (p a) → FunctionOracleComp Op γ}
    (hp : ComputableInPolyTime p encA (encHandshakeParam F))
    (hfirst : IsPPTOn (encHandshakeParam F) encBits (fun q => encB q <$> first q))
    (hsecond : ComputableInPolyTime (Sigma.fst (β := fun a => B (p a)))
        (encSigma encA (fun a => encB (p a))) encA →
      ComputableInPolyTime (fun x : Σ a, B (p a) => encB (p x.1) x.2)
        (encSigma encA (fun a => encB (p a))) encBits →
      IsOraclePPTOn (encSigma encA (fun a => encB (p a))) encC (fun x => second x.1 x.2)) :
    IsOraclePPTOn encA encC (fun a => ProbOracleComp.sample (first (p a)) >>= second a) :=
  IsOraclePPTOn.dsample (hfirst.preprocess hp) hsecond

private theorem ComputableInPolyTime.of_paramInput {F : PrimeOrderGroupFamily}
    {V : HandshakeParam F → Type} {γ : Type}
    {encV : ∀ p, V p ↪ List Bool} {encC : γ ↪ List Bool}
    {f : ParamInput F V → γ}
    (h : ComputableInPolyTime (ParamInput.param (F := F) (V := V))
        (encParamInput F V encV) (encHandshakeParam F) →
      ComputableInPolyTime (fun x : ParamInput F V => encV x.param x.val)
        (encParamInput F V encV) encBits →
      ComputableInPolyTime f (encParamInput F V encV) encC) :
    ComputableInPolyTime f (encParamInput F V encV) encC :=
  h sparam computable_paramInput_val

private theorem ite_eval_pure_eq {α : Type} (p : Prop) (d₁ d₂ : Decidable p) (a b : α) :
    @ite (PMF α) p d₁ (PMF.pure a) (PMF.pure b) =
      ProbComp.eval (@ite (ProbComp α) p d₂ (pure a) (pure b)) := by
  by_cases h : p <;> simp only [h, ↓reduceIte, ProbComp.eval_pure]

private theorem computable_ddhInput_param (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun x : F.DDHInput => HandshakeParam.mk x.secParam x.groupParameters)
      F.encDDHInput (encHandshakeParam F) :=
  encHandshakeParam_mk_polyTime F
    (F.encDDHInput_secParam_polyTime ComputableInPolyTime.id')
    (F.encDDHInput_groupParameters_polyTime ComputableInPolyTime.id')

private theorem isOraclePPTOn_queryWord_family {F : PrimeOrderGroupFamily}
    {Op : Type} [DecidableEq Op] [Finite Op] {opEncoding : Op ↪ List Bool}
    {Q Out : HandshakeParam F → Type}
    {encQ : ∀ p, Q p ↪ List Bool} {encOut : ∀ p, Out p ↪ List Bool}
    (c : ∀ p, OracleCodec Op (Q p) fun _ => Out p)
    (hEncQ : ComputableInPolyTime (fun x : ParamInput F Q => (c x.param).encodeQuery x.val)
      (encParamInput F Q encQ) (encProd opEncoding encBits))
    (decOut : ∀ p, List Bool → Out p)
    (hDecOut : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => encOut x.1 (decOut x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encParamInput F Q encQ) encBits (fun x =>
      encOut x.param <$>
        (c x.param).queryWord (fun _ => maxReply x.param) (fun _ => decOut x.param) x.val) := by
  have hq : IsOraclePPTOn (encParamInput F Q encQ) encBits (fun x =>
      List.take (maxReply x.param) <$>
        ProbOracleComp.query (spec := fun _ : Op × List Bool => List Bool)
          ((c x.param).encodeQuery x.val)) :=
    IsOraclePPTOn.query_take_with hEncQ.fst' hEncQ.snd' (hMaxReply.comp sparam)
  have hmap := hq.map_with (f := fun x w => encOut x.param (decOut x.param w)) (by
    have hpair : ComputableInPolyTime (fun z : ParamInput F Q × List Bool => (z.1.param, z.2))
        (encProd (encParamInput F Q encQ) encBits)
        (encProd (encHandshakeParam F) encBits) := by
      realize_ppt
    exact hDecOut.comp hpair)
  simpa only [OracleCodec.queryWord, Functor.map_map] using hmap

private theorem computable_encParamInput_mk {F : PrimeOrderGroupFamily} {α : Type}
    {V : HandshakeParam F → Type} {enc : α ↪ List Bool} {encV : ∀ p, V p ↪ List Bool}
    {p : α → HandshakeParam F} {v : ∀ a, V (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hv : ComputableInPolyTime (fun a => encV (p a) (v a)) enc encBits) :
    ComputableInPolyTime (fun a => ParamInput.mk (V := V) (p a) (v a)) enc
      (encParamInput F V encV) :=
  encParamInput_mk_polyTime F V encV hp hv

end DependentCombinators

/-! ### 3. Uniform `(1^n, d)`-indexed TLS 1.3 PPT reduction certificates -/

/-- Uniform `(1^n, d)`-indexed encoding and primitive-PPT context for a family of `TLS13Scheme`
instances over a `PrimeOrderGroupFamily`. Exponents are drawn via `familySampleExp`, and byte lists
use `Turing.MultiTapeTM.encByteList`. -/
structure TLS13EncCtx (F : PrimeOrderGroupFamily)
    {R Aux K D PK SK Sig : HandshakeParam F → Type}
    [∀ p, Fintype (R p)] [∀ p, Nonempty (R p)] [∀ p, Fintype (K p)] [∀ p, Nonempty (K p)]
    (S : ∀ p : HandshakeParam F,
      TLS13Scheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
        (R p) (Aux p) (K p) (D p) (PK p) (SK p) (Sig p))
    (St₁ St₂ : HandshakeParam F → Type) where
  /-- Each scheme uses the family's canonical generator `F.generator p.groupParameters`. -/
  hGen : ∀ p, (S p).g = F.generator p.groupParameters
  /-- Encoding of handshake nonces at `p`. -/
  encR : ∀ p, R p ↪ List Bool
  /-- Encoding of `EncryptedExtensions`/`Certificate` payloads at `p`. -/
  encAux : ∀ p, Aux p ↪ List Bool
  /-- Encoding of symmetric keys and MAC tags at `p`. -/
  encK : ∀ p, K p ↪ List Bool
  /-- Encoding of transcript digests at `p`. -/
  encD : ∀ p, D p ↪ List Bool
  /-- Encoding of server verification keys at `p`. -/
  encPK : ∀ p, PK p ↪ List Bool
  /-- Encoding of server signing keys at `p`. -/
  encSK : ∀ p, SK p ↪ List Bool
  /-- Encoding of signatures at `p`. -/
  encSig : ∀ p, Sig p ↪ List Bool
  /-- Encoding of adversary phase-1 state at `p`. -/
  encSt₁ : ∀ p, St₁ p ↪ List Bool
  /-- Encoding of adversary phase-2 state at `p`. -/
  encSt₂ : ∀ p, St₂ p ↪ List Bool
  /-- Uniform strict-PPT nonce sampler on `(1^n, d)`. -/
  hUnifR : IsPPTOn (encHandshakeParam F) encBits
    (fun p => encR p <$> ProbComp.uniform (R p))
  /-- Uniform strict-PPT key sampler on `(1^n, d)`. -/
  hUnifK : IsPPTOn (encHandshakeParam F) encBits
    (fun p => encK p <$> ProbComp.uniform (K p))
  /-- Uniform poly-time `earlySecret` constant on `(1^n, d)`. -/
  hEarlySecret : ComputableInPolyTime (fun p => encK p (S p).earlySecret)
    (encHandshakeParam F) encBits
  /-- Uniform poly-time `emptyHash` constant on `(1^n, d)`. -/
  hEmptyHash : ComputableInPolyTime (fun p => encD p (S p).emptyHash)
    (encHandshakeParam F) encBits
  /-- Uniform poly-time `serverEE` constant on `(1^n, d)`. -/
  hServerEE : ComputableInPolyTime (fun p => encAux p (S p).serverEE)
    (encHandshakeParam F) encBits
  /-- Uniform poly-time `serverCert` constant on `(1^n, d)`. -/
  hServerCert : ComputableInPolyTime (fun p => encAux p (S p).serverCert)
    (encHandshakeParam F) encBits
  /-- Uniform poly-time `extractDH derivedEarly` on `(1^n, d, z)`. -/
  hExtractDH : ComputableInPolyTime
    (fun x : ParamInput F (fun p => F.Carrier p.groupParameters) =>
      encK x.param ((S x.param).extractDH (S x.param).derivedEarly x.val))
    (encParamInput F _ (fun p => F.encodeEmbedding p.groupParameters)) encBits
  /-- Uniform poly-time `extractZero` on `(1^n, d, k)`. -/
  hExtractZero : ComputableInPolyTime
    (fun x : ParamInput F K => encK x.param ((S x.param).extractZero x.val))
    (encParamInput F K encK) encBits
  /-- Uniform poly-time RFC 8446 §4.4.4 `deriveFinishedKey` on `(1^n, d, k)`. -/
  hDeriveFinishedKey : ComputableInPolyTime
    (fun x : ParamInput F K => encK x.param ((S x.param).deriveFinishedKey x.val))
    (encParamInput F K encK) encBits
  /-- Uniform poly-time `expand` on `(1^n, d, (k, lbl, dig))`. -/
  hExpand : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × TLS13Label × D p) =>
      let (k, lbl, dig) := x.val
      encK x.param ((S x.param).expand k lbl dig))
    (encParamInput F _ (fun p => encProd (encK p) (encProd encTLS13Label (encD p)))) encBits
  /-- Uniform poly-time `hsHash` on `(1^n, d, (ch, sh))`. -/
  hHsHash : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        TLS13ClientHello (F.Carrier p.groupParameters) (R p) ×
        TLS13ServerHello (F.Carrier p.groupParameters) (R p)) =>
      let (ch, sh) := x.val
      encD x.param ((S x.param).hsHash ch sh))
    (encParamInput F _ (fun p =>
      encProd (encTLS13ClientHello (F.encodeEmbedding p.groupParameters) (encR p))
        (encTLS13ServerHello (F.encodeEmbedding p.groupParameters) (encR p)))) encBits
  /-- Uniform poly-time `cvSignMsg` on `(1^n, d, tCV)`. -/
  hCVSignMsg : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        TLS13CVTranscript (F.Carrier p.groupParameters) (R p) (Aux p)) =>
      (S x.param).cvSignMsg x.val)
    (encParamInput F _ (fun p =>
      encTLS13CVTranscript (F.encodeEmbedding p.groupParameters) (encR p) (encAux p))) encByteList
  /-- Uniform poly-time `finHash` on `(1^n, d, tFin)`. -/
  hFinHash : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        TLS13FinTranscript (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)) =>
      encD x.param ((S x.param).finHash x.val))
    (encParamInput F _ (fun p =>
      encTLS13FinTranscript (F.encodeEmbedding p.groupParameters) (encR p) (encAux p) (encSig p)))
    encBits
  /-- Uniform poly-time `apHash` on `(1^n, d, tFull)`. -/
  hApHash : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        TLS13FullTranscript (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p)) =>
      encD x.param ((S x.param).apHash x.val))
    (encParamInput F _ (fun p =>
      encTLS13FullTranscript (F.encodeEmbedding p.groupParameters) (encR p) (encAux p)
        (encSig p) (encK p))) encBits
  /-- Uniform poly-time `encodeCVTranscript` on `(1^n, d, tCV)`. -/
  hEncodeCV : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        TLS13CVTranscript (F.Carrier p.groupParameters) (R p) (Aux p)) =>
      (S x.param).wire.encodeCVTranscript x.val)
    (encParamInput F _ (fun p =>
      encTLS13CVTranscript (F.encodeEmbedding p.groupParameters) (encR p) (encAux p))) encByteList
  /-- Uniform poly-time `encodeFinTranscript` on `(1^n, d, tFin)`. -/
  hEncodeFin : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        TLS13FinTranscript (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)) =>
      (S x.param).wire.encodeFinTranscript x.val)
    (encParamInput F _ (fun p =>
      encTLS13FinTranscript (F.encodeEmbedding p.groupParameters) (encR p) (encAux p) (encSig p)))
    encByteList
  /-- Uniform poly-time `Finished` MAC on `(1^n, d, (k, dig))`. -/
  hMac : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × D p) =>
      let (k, dig) := x.val
      encK x.param ((S x.param).mac k dig))
    (encParamInput F _ (fun p => encProd (encK p) (encD p))) encBits
  /-- Uniform strict-PPT signature key generation on `(1^n, d)`. -/
  hSigKeyGen : IsPPTOn (encHandshakeParam F) encBits
    (fun p => encProd (encPK p) (encSK p) <$> (S p).sigKeyGen)
  /-- Uniform strict-PPT signing algorithm on `(1^n, d, (sk, m))`. -/
  hSigSign : IsPPTOn
    (encParamInput F (fun p => SK p × List Byte) (fun p => encProd (encSK p) encByteList)) encBits
    (fun x => let (sk, m) := x.val; encSig x.param <$> (S x.param).sigSign sk m)
  /-- Uniform poly-time signature verification on `(1^n, d, (pk, m, σ))`. -/
  hSigVerify : ComputableInPolyTime
    (fun x : ParamInput F (fun p => PK p × List Byte × Sig p) =>
      let (pk, m, σ) := x.val
      (S x.param).sigVerify pk m σ)
    (encParamInput F _ (fun p => encProd (encPK p) (encProd encByteList (encSig p)))) encBool

section TLS13AuxStructs

variable {G R K PK SK : Type} {q : ℕ}

private structure TLS13StageArgs (G R K PK SK : Type) where
  pk : PK
  sk : SK
  rC : R
  rS : R
  shareC : G
  shareS : G
  fk : K
  dHS : K

private enc_structure encTLS13StageArgs
    (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encK : K ↪ List Bool) (encPK : PK ↪ List Bool) (encSK : SK ↪ List Bool) :
    TLS13StageArgs G R K PK SK where
  pk : encPK, sk : encSK, rC : encR, rS : encR,
  shareC : encG, shareS : encG, fk : encK, dHS : encK

private structure TLS13BaseDraws (q : ℕ) (R PK SK : Type) where
  pk : PK
  sk : SK
  x : ZMod q
  y : ZMod q
  rC : R
  rS : R

private enc_structure encTLS13BaseDraws
    (encExp : ZMod q ↪ List Bool) (encR : R ↪ List Bool)
    (encPK : PK ↪ List Bool) (encSK : SK ↪ List Bool) :
    TLS13BaseDraws q R PK SK where
  pk : encPK, sk : encSK, x : encExp, y : encExp, rC : encR, rS : encR

end TLS13AuxStructs

section TLS13Certs

variable {F : PrimeOrderGroupFamily}
  {R Aux K D PK SK Sig St₁ St₂ : HandshakeParam F → Type}
  [∀ p, Fintype (R p)] [∀ p, Nonempty (R p)] [∀ p, Fintype (K p)] [∀ p, Nonempty (K p)]
  {S : ∀ p : HandshakeParam F,
    TLS13Scheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
      (R p) (Aux p) (K p) (D p) (PK p) (SK p) (Sig p)}
  (ctx : TLS13EncCtx F S St₁ St₂)

/-- Group-element encoding at `p` for `ctx`. -/
abbrev TLS13EncCtx.encG (_ : TLS13EncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  F.encodeEmbedding p.groupParameters
/-- `ClientHello` encoding at `p` for `ctx`. -/
abbrev TLS13EncCtx.encCH (ctx : TLS13EncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  encTLS13ClientHello (ctx.encG p) (ctx.encR p)
/-- `ServerFlight` encoding at `p` for `ctx`. -/
abbrev TLS13EncCtx.encFl (ctx : TLS13EncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  encTLS13ServerFlight (ctx.encG p) (ctx.encR p) (ctx.encAux p) (ctx.encSig p) (ctx.encK p)
/-- `TLS13MatchedInput` encoding at `p` for `ctx`. -/
abbrev TLS13EncCtx.encMI (ctx : TLS13EncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  encTLS13MatchedInput (ctx.encG p) (ctx.encR p) (ctx.encAux p) (ctx.encSig p) (ctx.encK p)
    (ctx.encSK p) (ctx.encSt₂ p)
/-- `TLS13BindMACState` encoding at `p` for `ctx`. -/
abbrev TLS13EncCtx.encMS (ctx : TLS13EncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  encTLS13BindMACState (ctx.encG p) (ctx.encR p) (ctx.encSig p) (ctx.encSt₁ p)
/-- Parameter-indexed MITM phase-1 input `(1^n, d, (pk, ch))`. -/
abbrev TLS13EncCtx.encPhase1In (ctx : TLS13EncCtx F S St₁ St₂) :=
  encParamInput F (fun p => PK p × TLS13ClientHello (F.Carrier p.groupParameters) (R p))
    (fun p => encProd (ctx.encPK p) (ctx.encCH p))
/-- MITM phase-1 output `(ch', st₁)` encoding at `p`. -/
abbrev TLS13EncCtx.encPhase1Out (ctx : TLS13EncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  encProd (ctx.encCH p) (ctx.encSt₁ p)
/-- Parameter-indexed MITM phase-2 input `(1^n, d, (st₁, fl))`. -/
abbrev TLS13EncCtx.encPhase2In (ctx : TLS13EncCtx F S St₁ St₂) :=
  encParamInput F
    (fun p => St₁ p × TLS13ServerFlight (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p))
    (fun p => encProd (ctx.encSt₁ p) (ctx.encFl p))
/-- MITM phase-2 output `(fl', st₂)` encoding at `p`. -/
abbrev TLS13EncCtx.encPhase2Out (ctx : TLS13EncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  encProd (ctx.encFl p) (ctx.encSt₂ p)
/-- Parameter-indexed forward-secrecy phase-3 input `(1^n, d, (st₂, sk, out))`: frames `(1^n, d)`,
then `st₂`, then `sk`, followed by `encOption (encProd (ctx.encK p) (ctx.encK p))`. -/
abbrev TLS13EncCtx.encFSPhase3In (ctx : TLS13EncCtx F S St₁ St₂) :=
  encParamInput F (fun p => St₂ p × SK p × Option (K p × K p))
    (fun p => encProd (ctx.encSt₂ p)
      (encProd (ctx.encSK p) (encOption (encProd (ctx.encK p) (ctx.encK p)))))
/-- Parameter-indexed `TLS13MatchedInput` input `(1^n, d, inp)`. -/
abbrev TLS13EncCtx.encMatchedIn (ctx : TLS13EncCtx F S St₁ St₂) :=
  encParamInput F
    (fun p => TLS13Scheme.TLS13MatchedInput (F.Carrier p.groupParameters) (R p) (Aux p)
      (Sig p) (K p) (SK p) (St₂ p))
    ctx.encMI
/-- Parameter-indexed key input `(1^n, d, k)`. -/
abbrev TLS13EncCtx.encKeyIn (ctx : TLS13EncCtx F S St₁ St₂) := encParamInput F K ctx.encK
/-- Parameter-indexed verification-key input `(1^n, d, pk)`. -/
abbrev TLS13EncCtx.encPKIn (ctx : TLS13EncCtx F S St₁ St₂) := encParamInput F PK ctx.encPK
/-- Parameter-indexed MAC-guess input `(1^n, d, (st, tag))`. -/
abbrev TLS13EncCtx.encMACGuessIn (ctx : TLS13EncCtx F S St₁ St₂) :=
  encParamInput F
    (fun p => TLS13Scheme.TLS13BindMACState (F.Carrier p.groupParameters) (R p) (Sig p) (St₁ p) ×
      K p)
    (fun p => encProd (ctx.encMS p) (ctx.encK p))
/-- Parameter-indexed `expand` PRF oracle query `(1^n, d, (lbl, dig))`. -/
abbrev TLS13EncCtx.encExpandQueryIn (ctx : TLS13EncCtx F S St₁ St₂) :=
  encParamInput F (fun p => TLS13Label × D p) (fun p => encProd encTLS13Label (ctx.encD p))
/-- Parameter-indexed signing oracle query `(1^n, d, msg)`. -/
abbrev TLS13EncCtx.encSigQueryIn (_ : TLS13EncCtx F S St₁ St₂) :=
  encParamInput F (fun _ => List Byte) (fun _ => encByteList)

/-! #### Private TLS 1.3 dependent helpers -/

private abbrev TLS13EncCtx.encExp (_ : TLS13EncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  F.encScalar p.groupParameters

private abbrev TLS13EncCtx.encSH (ctx : TLS13EncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  encTLS13ServerHello (ctx.encG p) (ctx.encR p)

private abbrev encStage (p : HandshakeParam F) :=
  encTLS13StageArgs (ctx.encG p) (ctx.encR p) (ctx.encK p) (ctx.encPK p) (ctx.encSK p)

private abbrev encDraws (p : HandshakeParam F) :=
  encTLS13BaseDraws (ctx.encExp p) (ctx.encR p) (ctx.encPK p) (ctx.encSK p)

private noncomputable def tls13NonceDraws
    (F : PrimeOrderGroupFamily) (R : HandshakeParam F → Type) [∀ p, Fintype (R p)]
    [∀ p, Nonempty (R p)] (p : HandshakeParam F) :
    ProbComp (ZMod (F.order p.groupParameters) × ZMod (F.order p.groupParameters) ×
      R p × R p) := do
  let x ← F.familySampleExp p.secParam p.groupParameters
  let y ← F.familySampleExp p.secParam p.groupParameters
  let rC ← $ᵗ R p
  let rS ← $ᵗ R p
  return (x, y, rC, rS)

private noncomputable def tls13BaseDraws
    (S : ∀ p : HandshakeParam F,
      TLS13Scheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
        (R p) (Aux p) (K p) (D p) (PK p) (SK p) (Sig p))
    (p : HandshakeParam F) :
    ProbComp (TLS13BaseDraws (F.order p.groupParameters) (R p) (PK p) (SK p)) := do
  let (pk, sk) ← (S p).sigKeyGen
  let x ← F.familySampleExp p.secParam p.groupParameters
  let y ← F.familySampleExp p.secParam p.groupParameters
  let rC ← $ᵗ R p
  let rS ← $ᵗ R p
  return ⟨pk, sk, x, y, rC, rS⟩

private theorem computable_tls13GenSmul {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {k : ∀ a, ZMod (F.order (p a).groupParameters)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hk : ComputableInPolyTime (fun a => ctx.encExp (p a) (k a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encG (p a) (k a • (S (p a)).g)) enc encBits :=
  (PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul_generator
    (computable_param_desc.comp hp) hk).of_enc_eq fun a => by
    rw [ctx.hGen]; rfl

private theorem isPPTOn_tls13NonceDraws :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encProd (ctx.encExp p) (encProd (ctx.encExp p) (encProd (ctx.encR p) (ctx.encR p))) <$>
        tls13NonceDraws F R p) := by
  have hs := F.isPPTOn_familySampleExp computable_param_sec computable_param_desc
  unfold tls13NonceDraws
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind_param ComputableInPolyTime.id' hs fun s1 hx => ?_
  refine IsPPTOn.dbind_param s1 hs fun s2 hy => ?_
  refine IsPPTOn.dbind_param (s1.comp s2) ctx.hUnifR fun s3 hrC => ?_
  refine IsPPTOn.dbind_param (s1.comp (s2.comp s3)) ctx.hUnifR fun s4 hrS => ?_
  exact (encProd_mk (hx.comp (s2.comp (s3.comp s4)))
    (encProd_mk (hy.comp (s3.comp s4))
      (encProd_mk (hrC.comp s4) hrS))).isPPTOn

private theorem isPPTOn_tls13BaseDraws :
    IsPPTOn (encHandshakeParam F) encBits (fun p => encDraws ctx p <$> tls13BaseDraws S p) := by
  have hProg : IsPPTOn (encHandshakeParam F) encBits (fun p => do
      let (pk, sk) ← (S p).sigKeyGen
      let (x, y, rC, rS) ← tls13NonceDraws F R p
      return encDraws ctx p ⟨pk, sk, x, y, rC, rS⟩) := by
    refine IsPPTOn.dbind_param ComputableInPolyTime.id' ctx.hSigKeyGen fun s1 hkeys => ?_
    refine IsPPTOn.dbind_param s1 (isPPTOn_tls13NonceDraws ctx) fun s2 hnr => ?_
    have hkeys' := hkeys.comp s2
    exact ((encProd_mk (encProd_fst hkeys')
      (encProd_mk (encProd_snd hkeys') hnr)).of_enc_eq fun _ => rfl).isPPTOn
  refine hProg.congr fun _ => ?_
  simp only [tls13BaseDraws, tls13NonceDraws, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]

private theorem computable_tls13CV {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {ch : ∀ a, TLS13ClientHello (F.Carrier (p a).groupParameters) (R (p a))}
    {sh : ∀ a, TLS13ServerHello (F.Carrier (p a).groupParameters) (R (p a))}
    {ee cert : ∀ a, Aux (p a)}
    (hch : ComputableInPolyTime (fun a => ctx.encCH (p a) (ch a)) enc encBits)
    (hsh : ComputableInPolyTime (fun a => ctx.encSH (p a) (sh a)) enc encBits)
    (hee : ComputableInPolyTime (fun a => ctx.encAux (p a) (ee a)) enc encBits)
    (hcert : ComputableInPolyTime (fun a => ctx.encAux (p a) (cert a)) enc encBits) :
    ComputableInPolyTime (fun a => encTLS13CVTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) ⟨ch a, sh a, ee a, cert a⟩) enc encBits :=
  (encProd_mk hch (encProd_mk hsh
    (encProd_mk hee hcert))).of_enc_eq fun _ => rfl

private theorem computable_tls13Fin {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {cv : ∀ a, TLS13CVTranscript (F.Carrier (p a).groupParameters) (R (p a)) (Aux (p a))}
    {sig : ∀ a, Sig (p a)}
    (hcv : ComputableInPolyTime (fun a => encTLS13CVTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (cv a)) enc encBits)
    (hsig : ComputableInPolyTime (fun a => ctx.encSig (p a) (sig a)) enc encBits) :
    ComputableInPolyTime (fun a => encTLS13FinTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (ctx.encSig (p a)) ⟨cv a, sig a⟩) enc encBits :=
  (encProd_mk hcv hsig).of_enc_eq fun _ => rfl

private theorem computable_tls13Full {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {fin : ∀ a, TLS13FinTranscript (F.Carrier (p a).groupParameters)
      (R (p a)) (Aux (p a)) (Sig (p a))}
    {tag : ∀ a, K (p a)}
    (hfin : ComputableInPolyTime (fun a => encTLS13FinTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (ctx.encSig (p a)) (fin a)) enc encBits)
    (htag : ComputableInPolyTime (fun a => ctx.encK (p a) (tag a)) enc encBits) :
    ComputableInPolyTime (fun a => encTLS13FullTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (ctx.encSig (p a)) (ctx.encK (p a)) ⟨fin a, tag a⟩) enc encBits :=
  (encProd_mk hfin htag).of_enc_eq fun _ => rfl

private theorem computable_tls13CVSignMsg_bits {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {tCV : ∀ a, TLS13CVTranscript (F.Carrier (p a).groupParameters) (R (p a)) (Aux (p a))}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (htCV : ComputableInPolyTime (fun a => encTLS13CVTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (tCV a)) enc encBits) :
    ComputableInPolyTime (fun a => encByteList ((S (p a)).cvSignMsg (tCV a))) enc encBits :=
  (ctx.hCVSignMsg.comp (computable_encParamInput_mk hp htCV)).encoding_comp

private theorem computable_tls13ServerCV {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {ch : ∀ a, TLS13ClientHello (F.Carrier (p a).groupParameters) (R (p a))}
    {sh : ∀ a, TLS13ServerHello (F.Carrier (p a).groupParameters) (R (p a))}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hch : ComputableInPolyTime (fun a => ctx.encCH (p a) (ch a)) enc encBits)
    (hsh : ComputableInPolyTime (fun a => ctx.encSH (p a) (sh a)) enc encBits) :
    ComputableInPolyTime (fun a => encTLS13CVTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) ⟨ch a, sh a, (S (p a)).serverEE, (S (p a)).serverCert⟩) enc encBits :=
  computable_tls13CV ctx hch hsh (ctx.hServerEE.comp hp) (ctx.hServerCert.comp hp)

private theorem computable_tls13ServerFlight {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {sh : ∀ a, TLS13ServerHello (F.Carrier (p a).groupParameters) (R (p a))}
    {sig : ∀ a, Sig (p a)} {fin : ∀ a, K (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hsh : ComputableInPolyTime (fun a => ctx.encSH (p a) (sh a)) enc encBits)
    (hsig : ComputableInPolyTime (fun a => ctx.encSig (p a) (sig a)) enc encBits)
    (hfin : ComputableInPolyTime (fun a => ctx.encK (p a) (fin a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encFl (p a)
      ⟨sh a, (S (p a)).serverEE, (S (p a)).serverCert, sig a, fin a⟩) enc encBits :=
  (encProd_mk hsh (encProd_mk (ctx.hServerEE.comp hp)
    (encProd_mk (ctx.hServerCert.comp hp)
      (encProd_mk hsig hfin)))).of_enc_eq fun _ => rfl

private theorem computable_tls13ServerFinTag {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {ch' : ∀ a, TLS13ClientHello (F.Carrier (p a).groupParameters) (R (p a))}
    {sh : ∀ a, TLS13ServerHello (F.Carrier (p a).groupParameters) (R (p a))}
    {y : ∀ a, ZMod (F.order (p a).groupParameters)}
    {tCV : ∀ a, TLS13CVTranscript (F.Carrier (p a).groupParameters) (R (p a)) (Aux (p a))}
    {sig : ∀ a, Sig (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hch' : ComputableInPolyTime (fun a => ctx.encCH (p a) (ch' a)) enc encBits)
    (hsh : ComputableInPolyTime (fun a => ctx.encSH (p a) (sh a)) enc encBits)
    (hy : ComputableInPolyTime (fun a => ctx.encExp (p a) (y a)) enc encBits)
    (htCV : ComputableInPolyTime (fun a => encTLS13CVTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (tCV a)) enc encBits)
    (hsig : ComputableInPolyTime (fun a => ctx.encSig (p a) (sig a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encK (p a)
      ((S (p a)).mac ((S (p a)).deriveFinishedKey ((S (p a)).expand
        ((S (p a)).extractDH (S (p a)).derivedEarly (y a • (ch' a).ephemeralShare))
        .sHsTraffic ((S (p a)).hsHash (ch' a) (sh a))))
        ((S (p a)).finHash ⟨tCV a, sig a⟩))) enc encBits := by
  have hshC' : ComputableInPolyTime (fun a => ctx.encG (p a) (ch' a).ephemeralShare) enc encBits :=
    encProd_snd (hch'.of_enc_eq fun _ => rfl)
  have hhs := ctx.hExtractDH.comp (computable_encParamInput_mk hp
    (PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul
      (computable_param_desc.comp hp) hy hshC'))
  have hsHTS := ctx.hExpand.comp (computable_encParamInput_mk hp
    (encProd_mk hhs (encProd_mk
      (ComputableInPolyTime.const (encTLS13Label .sHsTraffic))
      (ctx.hHsHash.comp (computable_encParamInput_mk hp (encProd_mk hch' hsh))))))
  have hfk := ctx.hDeriveFinishedKey.comp (computable_encParamInput_mk hp hsHTS)
  have htFin := computable_tls13Fin ctx htCV hsig
  exact ctx.hMac.comp (computable_encParamInput_mk hp
    (encProd_mk hfk (ctx.hFinHash.comp (computable_encParamInput_mk hp htFin))))

private theorem computable_tls13HsKeyPair {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {hs : ∀ a, K (p a)} {rC rS : ∀ a, R (p a)}
    {X Y : ∀ a, F.Carrier (p a).groupParameters}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hhs : ComputableInPolyTime (fun a => ctx.encK (p a) (hs a)) enc encBits)
    (hrC : ComputableInPolyTime (fun a => ctx.encR (p a) (rC a)) enc encBits)
    (hX : ComputableInPolyTime (fun a => ctx.encG (p a) (X a)) enc encBits)
    (hrS : ComputableInPolyTime (fun a => ctx.encR (p a) (rS a)) enc encBits)
    (hY : ComputableInPolyTime (fun a => ctx.encG (p a) (Y a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encK (p a)
      ((S (p a)).deriveFinishedKey ((S (p a)).expand (hs a) .sHsTraffic
        ((S (p a)).hsHash ⟨rC a, X a⟩ ⟨rS a, Y a⟩)))) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encK (p a)
      ((S (p a)).expand (hs a) .derived (S (p a)).emptyHash)) enc encBits := by
  have hch : ComputableInPolyTime (fun a => ctx.encCH (p a) ⟨rC a, X a⟩) enc encBits :=
    (encProd_mk hrC hX).of_enc_eq fun _ => rfl
  have hsh : ComputableInPolyTime (fun a => ctx.encSH (p a) ⟨rS a, Y a⟩) enc encBits :=
    (encProd_mk hrS hY).of_enc_eq fun _ => rfl
  have hth := ctx.hHsHash.comp (computable_encParamInput_mk hp (encProd_mk hch hsh))
  have hsHTS := ctx.hExpand.comp (computable_encParamInput_mk hp
    (encProd_mk hhs (encProd_mk
      (ComputableInPolyTime.const (encTLS13Label .sHsTraffic)) hth)))
  have hfk := ctx.hDeriveFinishedKey.comp (computable_encParamInput_mk hp hsHTS)
  have hdHS := ctx.hExpand.comp (computable_encParamInput_mk hp
    (encProd_mk hhs (encProd_mk
      (ComputableInPolyTime.const (encTLS13Label .derived)) (ctx.hEmptyHash.comp hp))))
  exact ⟨hfk, hdHS⟩

private theorem computable_tls13Matched_fields {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {inp : ∀ a, TLS13Scheme.TLS13MatchedInput (F.Carrier (p a).groupParameters) (R (p a))
      (Aux (p a)) (Sig (p a)) (K (p a)) (SK (p a)) (St₂ (p a))}
    (h : ComputableInPolyTime (fun a => ctx.encMI (p a) (inp a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encSt₂ (p a) (inp a).state) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encSK (p a) (inp a).sk) enc encBits ∧
    ComputableInPolyTime (fun a => encTLS13FullTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (ctx.encSig (p a)) (ctx.encK (p a)) (inp a).serverTranscript) enc encBits ∧
    ComputableInPolyTime (fun a => encTLS13FullTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (ctx.encSig (p a)) (ctx.encK (p a)) (inp a).clientTranscript) enc encBits ∧
    ComputableInPolyTime (fun a => (inp a).sigValid) enc encBool ∧
    ComputableInPolyTime (fun a => ctx.encK (p a) (inp a).finishedKey) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encK (p a) (inp a).derivedHandshake) enc encBits := by
  have h1 := h.of_enc_eq (g := fun a => encProd (ctx.encSt₂ (p a)) (encProd (ctx.encSK (p a))
      (encProd (encTLS13FullTranscript (ctx.encG (p a)) (ctx.encR (p a)) (ctx.encAux (p a))
          (ctx.encSig (p a)) (ctx.encK (p a)))
        (encProd (encTLS13FullTranscript (ctx.encG (p a)) (ctx.encR (p a)) (ctx.encAux (p a))
            (ctx.encSig (p a)) (ctx.encK (p a)))
          (encProd encBool (encProd (ctx.encK (p a)) (ctx.encK (p a)))))))
      ((inp a).state, (inp a).sk, (inp a).serverTranscript, (inp a).clientTranscript,
        (inp a).sigValid, (inp a).finishedKey, (inp a).derivedHandshake)) fun _ => rfl
  have r1 := encProd_snd h1
  have r2 := encProd_snd r1
  have r3 := encProd_snd r2
  have r4 := encProd_snd r3
  have r5 := encProd_snd r4
  exact ⟨encProd_fst h1, encProd_fst r1, encProd_fst r2,
    encProd_fst r3, (encProd_fst r4).of_enc_eq fun _ => rfl,
    encProd_fst r5, encProd_snd r5⟩

private theorem computable_tls13Full_fields {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {t : ∀ a, TLS13FullTranscript (F.Carrier (p a).groupParameters) (R (p a))
      (Aux (p a)) (Sig (p a)) (K (p a))}
    (h : ComputableInPolyTime (fun a => encTLS13FullTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (ctx.encSig (p a)) (ctx.encK (p a)) (t a)) enc encBits) :
    ComputableInPolyTime (fun a => encTLS13FinTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (ctx.encSig (p a)) (t a).fin) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encK (p a) (t a).finished) enc encBits := by
  have h1 := h.of_enc_eq (g := fun a => encProd
      (encTLS13FinTranscript (ctx.encG (p a)) (ctx.encR (p a))
        (ctx.encAux (p a)) (ctx.encSig (p a)))
      (ctx.encK (p a)) ((t a).fin, (t a).finished)) fun _ => rfl
  exact ⟨encProd_fst h1, encProd_snd h1⟩

private theorem computable_tls13Flight_fields {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {fl : ∀ a, TLS13ServerFlight (F.Carrier (p a).groupParameters) (R (p a))
      (Aux (p a)) (Sig (p a)) (K (p a))}
    (h : ComputableInPolyTime (fun a => ctx.encFl (p a) (fl a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encSH (p a) (fl a).sh) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encAux (p a) (fl a).ee) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encAux (p a) (fl a).cert) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encSig (p a) (fl a).certVerify) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encK (p a) (fl a).finished) enc encBits := by
  have h1 := h.of_enc_eq (g := fun a => encProd (ctx.encSH (p a)) (encProd (ctx.encAux (p a))
      (encProd (ctx.encAux (p a)) (encProd (ctx.encSig (p a)) (ctx.encK (p a)))))
      ((fl a).sh, (fl a).ee, (fl a).cert, (fl a).certVerify, (fl a).finished)) fun _ => rfl
  have r1 := encProd_snd h1
  have r2 := encProd_snd r1
  have r3 := encProd_snd r2
  exact ⟨encProd_fst h1, encProd_fst r1, encProd_fst r2,
    encProd_fst r3, encProd_snd r3⟩

private theorem computable_tls13MatchedCheck {α : Type} {enc : α ↪ List Bool}
    [∀ p, DecidableEq (K p)] {p : α → HandshakeParam F}
    {inp : ∀ a, TLS13Scheme.TLS13MatchedInput (F.Carrier (p a).groupParameters) (R (p a))
      (Aux (p a)) (Sig (p a)) (K (p a)) (SK (p a)) (St₂ (p a))}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (h : ComputableInPolyTime (fun a => ctx.encMI (p a) (inp a)) enc encBits) :
    ComputableInPolyTime (fun a => (inp a).sigValid &&
      decide ((inp a).clientTranscript.finished =
        (S (p a)).mac (inp a).finishedKey ((S (p a)).finHash (inp a).clientTranscript.fin)))
      enc encBool := by
  obtain ⟨_, _, _, hct, hsig, hfk, _⟩ := computable_tls13Matched_fields ctx h
  obtain ⟨hfin, htag⟩ := computable_tls13Full_fields ctx hct
  have hfh : ComputableInPolyTime
      (fun a => ctx.encD (p a) ((S (p a)).finHash (inp a).clientTranscript.fin))
      enc encBits := ctx.hFinHash.comp (computable_encParamInput_mk hp hfin)
  have hmac : ComputableInPolyTime (fun a => ctx.encK (p a)
      ((S (p a)).mac (inp a).finishedKey ((S (p a)).finHash (inp a).clientTranscript.fin)))
      enc encBits := ctx.hMac.comp (computable_encParamInput_mk hp (encProd_mk hfk hfh))
  have hdec := decide_eq_of_enc htag hmac
  realize_ppt

private theorem isPPTOn_tls13FSContWithMS [∀ p, DecidableEq (K p)]
    {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {ms : ∀ a, K (p a)}
    {inp : ∀ a, TLS13Scheme.TLS13MatchedInput (F.Carrier (p a).groupParameters) (R (p a))
      (Aux (p a)) (Sig (p a)) (K (p a)) (SK (p a)) (St₂ (p a))}
    (A : ∀ p, TLS13Scheme.TLS13FSAdversary (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (SK p) (St₁ p) (St₂ p))
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool
      (fun x => let (st₂, sk, out) := x.val; (A x.param).phase3 st₂ sk out))
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hms : ComputableInPolyTime (fun a => ctx.encK (p a) (ms a)) enc encBits)
    (hmi : ComputableInPolyTime (fun a => ctx.encMI (p a) (inp a)) enc encBits) :
    IsPPTOn enc encBool (fun a =>
      if (inp a).sigValid && decide ((inp a).clientTranscript.finished =
          (S (p a)).mac (inp a).finishedKey ((S (p a)).finHash (inp a).clientTranscript.fin)) then
        let thAp := (S (p a)).apHash (inp a).clientTranscript
        (A (p a)).phase3 (inp a).state (inp a).sk
          (some ((S (p a)).expand (ms a) .cApTraffic thAp,
            (S (p a)).expand (ms a) .sApTraffic thAp))
      else (A (p a)).phase3 (inp a).state (inp a).sk none) := by
  obtain ⟨hst, hsk, _, hct, _, _, _⟩ := computable_tls13Matched_fields ctx hmi
  have hth := ctx.hApHash.comp (computable_encParamInput_mk hp hct)
  have hkc := ctx.hExpand.comp (computable_encParamInput_mk hp
    (encProd_mk hms (encProd_mk (ComputableInPolyTime.const (encTLS13Label .cApTraffic)) hth)))
  have hks := ctx.hExpand.comp (computable_encParamInput_mk hp
    (encProd_mk hms (encProd_mk (ComputableInPolyTime.const (encTLS13Label .sApTraffic)) hth)))
  exact IsPPTOn.cond (computable_tls13MatchedCheck ctx hp hmi)
    (hP3.preprocess (computable_encParamInput_mk hp
      (encProd_mk hst (encProd_mk hsk (encSilentOption_some (encProd_mk hkc hks))))))
    (hP3.preprocess (computable_encParamInput_mk hp
      (encProd_mk hst (encProd_mk hsk encSilentOption_none))))

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13FSCont`**. -/
theorem isPPTOn_tls13FSCont [∀ p, DecidableEq (K p)]
    (A : ∀ p, TLS13Scheme.TLS13FSAdversary (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (SK p) (St₁ p) (St₂ p))
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool
      (fun x => let (st₂, sk, out) := x.val; (A x.param).phase3 st₂ sk out)) :
    IsPPTOn ctx.encMatchedIn encBool (fun x => (S x.param).tls13FSCont (A x.param) x.val) := by
  have hp := sparam (F := F) (encV := ctx.encMI)
  have hmi := computable_paramInput_val (F := F) (encV := ctx.encMI)
  obtain ⟨_, _, _, _, _, _, hdhs⟩ := computable_tls13Matched_fields ctx hmi
  exact isPPTOn_tls13FSContWithMS ctx A hP3 hp
    (ctx.hExtractZero.comp (computable_encParamInput_mk hp hdhs)) hmi

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13FSIdealCont`**. -/
theorem isPPTOn_tls13FSIdealCont [∀ p, DecidableEq (K p)]
    (A : ∀ p, TLS13Scheme.TLS13FSAdversary (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (SK p) (St₁ p) (St₂ p))
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool
      (fun x => let (st₂, sk, out) := x.val; (A x.param).phase3 st₂ sk out)) :
    IsPPTOn ctx.encMatchedIn encBool (fun x => (S x.param).tls13FSIdealCont (A x.param) x.val) := by
  have hp := sparam (F := F) (encV := ctx.encMI)
  have hmi : ComputableInPolyTime (fun x => ctx.encMI x.param x.val) ctx.encMatchedIn encBits :=
    computable_paramInput_val
  obtain ⟨hst, hsk, _, _, _, _, _⟩ := computable_tls13Matched_fields ctx hmi
  have hcond := computable_tls13MatchedCheck ctx hp hmi
  have hYes : IsPPTOn ctx.encMatchedIn encBool (fun x => do
      let kc ← $ᵗ K x.param
      let ks ← $ᵗ K x.param
      (A x.param).phase3 x.val.state x.val.sk (some (kc, ks))) := by
    refine IsPPTOn.dbind_param hp ctx.hUnifK fun s1 hkc => ?_
    refine IsPPTOn.dbind_param (hp.comp s1) ctx.hUnifK fun s2 hks => ?_
    exact hP3.preprocess (computable_encParamInput_mk (hp.comp (s1.comp s2))
      (encProd_mk (hst.comp (s1.comp s2)) (encProd_mk (hsk.comp (s1.comp s2))
        (encSilentOption_some (encProd_mk (hkc.comp s2) hks)))))
  have hNo := hP3.preprocess (computable_encParamInput_mk hp
    (encProd_mk hst (encProd_mk hsk encSilentOption_none)))
  unfold TLS13Scheme.tls13FSIdealCont
  exact IsPPTOn.cond hcond hYes hNo

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13BindCont`**. -/
theorem isPPTOn_tls13BindCont [∀ p, DecidableEq (K p)] [∀ p, DecidableEq (D p)] :
    IsPPTOn ctx.encMatchedIn encBool (fun x => (S x.param).tls13BindCont x.val) := by
  have hp : ComputableInPolyTime ParamInput.param ctx.encMatchedIn (encHandshakeParam F) := by
    fun_prop
  have hmi : ComputableInPolyTime (fun x => ctx.encMI x.param x.val) ctx.encMatchedIn encBits :=
    computable_paramInput_val
  obtain ⟨_, _, hst, hct, hsig, hfk, _⟩ := computable_tls13Matched_fields ctx hmi
  obtain ⟨hsfin, _⟩ := computable_tls13Full_fields ctx hst
  obtain ⟨hcfin, hctag⟩ := computable_tls13Full_fields ctx hct
  have hcfh := ctx.hFinHash.comp (computable_encParamInput_mk hp hcfin)
  have hsfh := ctx.hFinHash.comp (computable_encParamInput_mk hp hsfin)
  have hmac := ctx.hMac.comp (computable_encParamInput_mk hp (encProd_mk hfk hcfh))
  have hne := decide_ne_of_enc hcfh hsfh
  have heq := decide_eq_of_enc hctag hmac
  unfold TLS13Scheme.tls13BindCont
  realize_ppt

private theorem computable_tls13Stage_fields {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {a : ∀ z, TLS13StageArgs (F.Carrier (p z).groupParameters) (R (p z))
      (K (p z)) (PK (p z)) (SK (p z))}
    (h : ComputableInPolyTime (fun z => encStage ctx (p z) (a z)) enc encBits) :
    ComputableInPolyTime (fun z => ctx.encPK (p z) (a z).pk) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encSK (p z) (a z).sk) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encR (p z) (a z).rC) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encR (p z) (a z).rS) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encG (p z) (a z).shareC) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encG (p z) (a z).shareS) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encK (p z) (a z).fk) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encK (p z) (a z).dHS) enc encBits := by
  have h1 := h.of_enc_eq (g := fun z => encProd (ctx.encPK (p z)) (encProd (ctx.encSK (p z))
      (encProd (ctx.encR (p z)) (encProd (ctx.encR (p z)) (encProd (ctx.encG (p z))
        (encProd (ctx.encG (p z)) (encProd (ctx.encK (p z)) (ctx.encK (p z))))))))
      ((a z).pk, (a z).sk, (a z).rC, (a z).rS, (a z).shareC, (a z).shareS, (a z).fk, (a z).dHS))
      fun _ => rfl
  have r1 := encProd_snd h1
  have r2 := encProd_snd r1
  have r3 := encProd_snd r2
  have r4 := encProd_snd r3
  have r5 := encProd_snd r4
  have r6 := encProd_snd r5
  exact ⟨encProd_fst h1, encProd_fst r1, encProd_fst r2,
    encProd_fst r3, encProd_fst r4, encProd_fst r5,
    encProd_fst r6, encProd_snd r6⟩

private theorem computable_tls13Draws_fields {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {b : ∀ z, TLS13BaseDraws (F.order (p z).groupParameters) (R (p z)) (PK (p z)) (SK (p z))}
    (h : ComputableInPolyTime (fun z => encDraws ctx (p z) (b z)) enc encBits) :
    ComputableInPolyTime (fun z => ctx.encPK (p z) (b z).pk) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encSK (p z) (b z).sk) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encExp (p z) (b z).x) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encExp (p z) (b z).y) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encR (p z) (b z).rC) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encR (p z) (b z).rS) enc encBits := by
  have h1 := h.of_enc_eq (g := fun z => encProd (ctx.encPK (p z)) (encProd (ctx.encSK (p z))
      (encProd (ctx.encExp (p z)) (encProd (ctx.encExp (p z))
        (encProd (ctx.encR (p z)) (ctx.encR (p z))))))
      ((b z).pk, (b z).sk, (b z).x, (b z).y, (b z).rC, (b z).rS)) fun _ => rfl
  have r1 := encProd_snd h1
  have r2 := encProd_snd r1
  have r3 := encProd_snd r2
  have r4 := encProd_snd r3
  exact ⟨encProd_fst h1, encProd_fst r1, encProd_fst r2,
    encProd_fst r3, encProd_fst r4, encProd_snd r4⟩

private theorem computable_tls13Draws_hellos {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {b : ∀ z, TLS13BaseDraws (F.order (p z).groupParameters) (R (p z)) (PK (p z)) (SK (p z))}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (h : ComputableInPolyTime (fun z => encDraws ctx (p z) (b z)) enc encBits) :
    ComputableInPolyTime (fun z => ctx.encCH (p z) ⟨(b z).rC, (b z).x • (S (p z)).g⟩)
      enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encSH (p z) ⟨(b z).rS, (b z).y • (S (p z)).g⟩)
      enc encBits := by
  obtain ⟨_, _, hx, hy, hrC, hrS⟩ := computable_tls13Draws_fields ctx h
  exact ⟨(encProd_mk hrC (computable_tls13GenSmul ctx hp hx)).of_enc_eq
      (g := fun z => ctx.encCH (p z) ⟨(b z).rC, (b z).x • (S (p z)).g⟩) fun _ => rfl,
    (encProd_mk hrS (computable_tls13GenSmul ctx hp hy)).of_enc_eq
      (g := fun z => ctx.encSH (p z) ⟨(b z).rS, (b z).y • (S (p z)).g⟩) fun _ => rfl⟩

private theorem computable_tls13Stage_mk {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {pk : ∀ z, PK (p z)} {sk : ∀ z, SK (p z)} {rC rS : ∀ z, R (p z)}
    {shareC shareS : ∀ z, F.Carrier (p z).groupParameters} {fk dHS : ∀ z, K (p z)}
    (hpk : ComputableInPolyTime (fun z => ctx.encPK (p z) (pk z)) enc encBits)
    (hsk : ComputableInPolyTime (fun z => ctx.encSK (p z) (sk z)) enc encBits)
    (hrC : ComputableInPolyTime (fun z => ctx.encR (p z) (rC z)) enc encBits)
    (hrS : ComputableInPolyTime (fun z => ctx.encR (p z) (rS z)) enc encBits)
    (hC : ComputableInPolyTime (fun z => ctx.encG (p z) (shareC z)) enc encBits)
    (hS : ComputableInPolyTime (fun z => ctx.encG (p z) (shareS z)) enc encBits)
    (hfk : ComputableInPolyTime (fun z => ctx.encK (p z) (fk z)) enc encBits)
    (hdHS : ComputableInPolyTime (fun z => ctx.encK (p z) (dHS z)) enc encBits) :
    ComputableInPolyTime
      (fun z => encStage ctx (p z) ⟨pk z, sk z, rC z, rS z, shareC z, shareS z, fk z, dHS z⟩)
      enc encBits :=
  (encProd_mk hpk (encProd_mk hsk (encProd_mk hrC
    (encProd_mk hrS (encProd_mk hC (encProd_mk hS
      (encProd_mk hfk hdHS))))))).of_enc_eq fun _ => rfl

private abbrev encStageIn :=
  encParamInput F
    (fun p => TLS13StageArgs (F.Carrier p.groupParameters) (R p) (K p) (PK p) (SK p))
    (encStage ctx)

private theorem isPPTOn_tls13RunMatchedInput
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl)) :
    IsPPTOn (encStageIn ctx) encBits (fun x =>
      encOption (ctx.encMI x.param) <$> (S x.param).tls13RunMatchedInput (M x.param)
        x.val.pk x.val.sk x.val.rC x.val.rS x.val.shareC x.val.shareS x.val.fk x.val.dHS) := by
  have hp0 := sparam (F := F) (encV := encStage ctx)
  have ha0 : ComputableInPolyTime (fun x => encStage ctx x.param x.val) (encStageIn ctx) encBits :=
    computable_paramInput_val
  obtain ⟨hpk0, _, hrC0, _, hC0, _, _, _⟩ := computable_tls13Stage_fields ctx ha0
  have hch0 := (encProd_mk hrC0 hC0).of_enc_eq (g := fun x =>
    ctx.encCH x.param ⟨x.val.rC, x.val.shareC⟩) fun _ => rfl
  unfold TLS13Scheme.tls13RunMatchedInput
  simp only [map_bind]
  refine IsPPTOn.dbind (hP1.preprocess
    (computable_encParamInput_mk hp0 (encProd_mk hpk0 hch0))) fun s1 hv1 => ?_
  have hp1 := hp0.comp s1
  obtain ⟨_, hsk1, _, hrS1, _, hS1, hfk1, _⟩ :=
    computable_tls13Stage_fields ctx (ha0.comp s1)
  have hch1 := hch0.comp s1
  have hch'1 := encProd_fst hv1
  have hst₁1 := encProd_snd hv1
  have hsh1 := (encProd_mk hrS1 hS1).of_enc_eq (g := fun z =>
    ctx.encSH z.1.param ⟨z.1.val.rS, z.1.val.shareS⟩) fun _ => rfl
  have hcvS1 := computable_tls13ServerCV ctx hp1 hch1 hsh1
  simp only [apply_ite (Functor.map _), map_pure]
  refine IsPPTOn.ite (decide_ne_of_enc hch'1 hch1)
    (encSilentOption_none (encA := fun z => ctx.encMI z.1.param)).isPPTOn ?_
  simp only [map_bind]
  refine IsPPTOn.dbind (ctx.hSigSign.preprocess (computable_encParamInput_mk hp1
    (encProd_mk hsk1 (computable_tls13CVSignMsg_bits ctx hp1 hcvS1))))
    fun s2 hsig2 => ?_
  have hp2 := hp1.comp s2
  have hcvS2 := hcvS1.comp s2
  have htFinS2 := computable_tls13Fin ctx hcvS2 hsig2
  have hfin2 := ctx.hMac.comp (computable_encParamInput_mk hp2
    (encProd_mk (hfk1.comp s2)
      (ctx.hFinHash.comp (computable_encParamInput_mk hp2 htFinS2))))
  have hflS2 := computable_tls13ServerFlight ctx hp2 (hsh1.comp s2) hsig2 hfin2
  refine IsPPTOn.dbind (hP2.preprocess
    (computable_encParamInput_mk hp2 (encProd_mk (hst₁1.comp s2) hflS2)))
    fun s3 hv3 => ?_
  have hp3 := hp2.comp s3
  obtain ⟨hpk3, hsk3, _, _, _, _, hfk3, hdhs3⟩ :=
    computable_tls13Stage_fields ctx (ha0.comp (s1.comp (s2.comp s3)))
  obtain ⟨hshC, heeC, hcertC, hcvC, hfinC⟩ :=
    computable_tls13Flight_fields ctx (encProd_fst hv3)
  have hcvC3 := computable_tls13CV ctx (hch1.comp (s2.comp s3)) hshC heeC hcertC
  have hsigOk := ctx.hSigVerify.comp (computable_encParamInput_mk hp3
    (encProd_mk hpk3 (encProd_mk
      (computable_tls13CVSignMsg_bits ctx hp3 hcvC3) hcvC)))
  have htFullS := computable_tls13Full ctx (htFinS2.comp s3) (hfin2.comp s3)
  have htFullC := computable_tls13Full ctx (computable_tls13Fin ctx hcvC3 hcvC) hfinC
  have hmiSome := (encProd_mk (encProd_snd hv3)
    (encProd_mk hsk3 (encProd_mk htFullS (encProd_mk htFullC
      (encProd_mk (hsigOk.of_enc_eq fun _ => rfl)
        (encProd_mk hfk3 hdhs3)))))).of_enc_eq (g := fun u => ctx.encMI u.1.1.1.param
    ⟨u.2.2, u.1.1.1.val.sk, ⟨_, _⟩, ⟨⟨_, u.2.1.certVerify⟩, u.2.1.finished⟩,
      (S u.1.1.1.param).sigVerify u.1.1.1.val.pk ((S u.1.1.1.param).cvSignMsg _) u.2.1.certVerify,
      u.1.1.1.val.fk, u.1.1.1.val.dHS⟩) fun _ => rfl
  simp only [apply_ite (Functor.map _), map_pure]
  refine IsPPTOn.ite (decide_ne_of_enc hcvC3 (hcvS2.comp s3))
    (encSilentOption_none (encA := fun u => ctx.encMI u.1.1.1.param)).isPPTOn
    (encSilentOption_some hmiSome).isPPTOn

private theorem isPPTOn_tls13RunMatchedStage_env
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)]
    {Env : HandshakeParam F → Type} (encEnv : ∀ p, Env p ↪ List Bool)
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, Env p → TLS13Scheme.TLS13MatchedInput (F.Carrier p.groupParameters) (R p) (Aux p)
      (Sig p) (K p) (SK p) (St₂ p) → Experiment)
    (hCont : IsPPTOn
      (encParamInput F (fun p => Env p × TLS13Scheme.TLS13MatchedInput
        (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p))
        (fun p => encProd (encEnv p) (ctx.encMI p)))
      encBool (fun x => let (e, inp) := x.val; cont x.param e inp)) :
    IsPPTOn
      (encParamInput F (fun p => Env p × TLS13StageArgs (F.Carrier p.groupParameters) (R p)
        (K p) (PK p) (SK p)) (fun p => encProd (encEnv p) (encStage ctx p)))
      encBool
      (fun x => let (e, a) := x.val; (S x.param).tls13RunMatchedStage (M x.param) (cont x.param e)
        a.pk a.sk a.rC a.rS a.shareC a.shareS a.fk a.dHS) := by
  have hp := sparam (F := F) (encV := fun p => encProd (encEnv p) (encStage ctx p))
  have hval := computable_paramInput_val (F := F)
    (encV := fun p => encProd (encEnv p) (encStage ctx p))
  have hin := (isPPTOn_tls13RunMatchedInput ctx M hP1 hP2).preprocess
    (computable_encParamInput_mk hp (encProd_snd hval))
  exact (IsPPTOn.dbind_option
    (onNone := fun _ => pure false)
    (onSome := fun (x : ParamInput F (fun p => Env p × TLS13StageArgs (F.Carrier p.groupParameters)
      (R p) (K p) (PK p) (SK p))) inp => cont x.param x.val.1 inp)
    hin (ComputableInPolyTime.const false).isPPTOn
    fun s1 hmi =>
      (hCont.preprocess (computable_encParamInput_mk (hp.comp s1)
        (encProd_mk (encProd_fst (hval.comp s1)) hmi))).congr
        fun ⟨⟨_, _, _⟩, _⟩ => rfl).congr fun ⟨_, _, _⟩ => by
    simp only [TLS13Scheme.tls13RunMatchedStage, ProbComp.eval_bind]
    refine congrArg (PMF.bind _) (funext fun o => ?_)
    cases o <;> rfl

private theorem isPPTOn_tls13RunMatchedStage
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, TLS13Scheme.TLS13MatchedInput (F.Carrier p.groupParameters) (R p) (Aux p)
      (Sig p) (K p) (SK p) (St₂ p) → Experiment)
    (hCont : IsPPTOn ctx.encMatchedIn encBool (fun x => cont x.param x.val)) :
    IsPPTOn (encStageIn ctx) encBool (fun x =>
      (S x.param).tls13RunMatchedStage (M x.param) (cont x.param)
        x.val.pk x.val.sk x.val.rC x.val.rS x.val.shareC x.val.shareS x.val.fk x.val.dHS) := by
  have hCont' : IsPPTOn
      (encParamInput F (fun p => Unit × TLS13Scheme.TLS13MatchedInput
        (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p))
        (fun p => encProd encUnit (ctx.encMI p)))
      encBool (fun x => cont x.param x.val.2) :=
    hCont.preprocess (computable_encParamInput_mk
      (sparam (F := F) (encV := fun p => encProd encUnit (ctx.encMI p)))
      (encProd_snd
        (computable_paramInput_val (F := F) (encV := fun p => encProd encUnit (ctx.encMI p)))))
  have hEnv := isPPTOn_tls13RunMatchedStage_env ctx (fun _ => encUnit) M hP1 hP2
    (fun p _ => cont p) hCont'
  exact hEnv.preprocess (computable_encParamInput_mk
    (sparam (F := F) (encV := encStage ctx))
    (encProd_mk (ComputableInPolyTime.const (encUnit ()))
      (computable_paramInput_val (F := F) (encV := encStage ctx))))

/-- **Uniform `(1^n, d)` strict-PPT DDH certificate for `tls13ToDDH`**, directly discharging
`PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`. -/
theorem isPPT_tls13ToDDH
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, TLS13Scheme.TLS13MatchedInput (F.Carrier p.groupParameters) (R p) (Aux p)
      (Sig p) (K p) (SK p) (St₂ p) → Experiment)
    (hCont : IsPPTOn ctx.encMatchedIn encBool (fun x => cont x.param x.val)) :
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT
      (fun n d X Y Z => (S ⟨n, d⟩).tls13ToDDH (M ⟨n, d⟩) (cont ⟨n, d⟩) X Y Z) := by
  change IsPPTOn F.encDDHInput encBool fun x =>
    (S ⟨x.secParam, x.groupParameters⟩).tls13ToDDH (M ⟨x.secParam, x.groupParameters⟩)
      (cont ⟨x.secParam, x.groupParameters⟩) x.leftPublic x.rightPublic x.candidateShared
  have hp0 := computable_ddhInput_param F
  unfold TLS13Scheme.tls13ToDDH
  refine IsPPTOn.dbind_param hp0 ctx.hSigKeyGen fun s1 hkeys => ?_
  refine IsPPTOn.dbind_param (hp0.comp s1) ctx.hUnifR fun s2 hrC => ?_
  refine IsPPTOn.dbind_param (hp0.comp (s1.comp s2)) ctx.hUnifR fun s3 hrS => ?_
  have hddh := s1.comp (s2.comp s3)
  have hp := hp0.comp hddh
  have hkeys' := hkeys.comp (s2.comp s3)
  have hX := F.encDDHInput_leftPublic_polyTime hddh
  have hY := F.encDDHInput_rightPublic_polyTime hddh
  have hZ := F.encDDHInput_candidateShared_polyTime hddh
  have hhs := ctx.hExtractDH.comp (computable_encParamInput_mk hp hZ)
  obtain ⟨hfk, hdHS⟩ := computable_tls13HsKeyPair ctx hp hhs (hrC.comp s3) hX hrS hY
  exact (isPPTOn_tls13RunMatchedStage ctx M hP1 hP2 cont hCont).preprocess
    (computable_encParamInput_mk hp (computable_tls13Stage_mk ctx (encProd_fst hkeys')
      (encProd_snd hkeys') (hrC.comp s3) hrS hX hY hfk hdHS))

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13ToHsExtractKDF`**. -/
theorem isPPTOn_tls13ToHsExtractKDF
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, TLS13Scheme.TLS13MatchedInput (F.Carrier p.groupParameters) (R p) (Aux p)
      (Sig p) (K p) (SK p) (St₂ p) → Experiment)
    (hCont : IsPPTOn ctx.encMatchedIn encBool (fun x => cont x.param x.val)) :
    IsPPTOn ctx.encKeyIn encBool (fun x =>
      (S x.param).tls13ToHsExtractKDF
        (F.familySampleExp x.param.secParam x.param.groupParameters) (M x.param) (cont x.param)
        x.val) := by
  have hProg : IsPPTOn ctx.encKeyIn encBool (fun x => do
      let b ← tls13BaseDraws S x.param
      let X := b.x • (S x.param).g
      let Y := b.y • (S x.param).g
      let thHs := (S x.param).hsHash ⟨b.rC, X⟩ ⟨b.rS, Y⟩
      let sHTS := (S x.param).expand x.val .sHsTraffic thHs
      (S x.param).tls13RunMatchedStage (M x.param) (cont x.param)
        b.pk b.sk b.rC b.rS X Y ((S x.param).deriveFinishedKey sHTS)
        ((S x.param).expand x.val .derived (S x.param).emptyHash)) := by
    refine IsPPTOn.dbind_param sparam (isPPTOn_tls13BaseDraws ctx) fun s1 hdraws => ?_
    have hp := (sparam (F := F) (encV := ctx.encK)).comp s1
    have hhs := (computable_paramInput_val (F := F) (encV := ctx.encK)).comp s1
    obtain ⟨hpk, hsk, hx, hy, hrC, hrS⟩ := computable_tls13Draws_fields ctx hdraws
    have hX := computable_tls13GenSmul ctx hp hx
    have hY := computable_tls13GenSmul ctx hp hy
    obtain ⟨hfk, hdHS⟩ := computable_tls13HsKeyPair ctx hp hhs hrC hX hrS hY
    exact (isPPTOn_tls13RunMatchedStage ctx M hP1 hP2 cont hCont).preprocess
      (computable_encParamInput_mk hp (computable_tls13Stage_mk ctx hpk hsk hrC hrS hX hY hfk hdHS))
  refine hProg.congr fun _ => ?_
  simp only [TLS13Scheme.tls13ToHsExtractKDF, tls13BaseDraws, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `tls13ToHsExpandPRF`** via
`Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_tls13ToHsExpandPRF
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, TLS13Scheme.TLS13MatchedInput (F.Carrier p.groupParameters) (R p) (Aux p)
      (Sig p) (K p) (SK p) (St₂ p) → Experiment)
    (hCont : IsPPTOn ctx.encMatchedIn encBool (fun x => cont x.param x.val))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op (TLS13Label × D p) fun _ => K p)
    (hEncQ : ComputableInPolyTime (fun x => (c x.param).encodeQuery x.val)
      ctx.encExpandQueryIn (encProd opEncoding encBits))
    (decK : ∀ p, List Bool → K p)
    (hDecK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encK x.1 (decK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun p =>
      (c p).toWord (fun _ => maxReply p) (fun _ => decK p)
        ((S p).tls13ToHsExpandPRF
          (F.familySampleExp p.secParam p.groupParameters) (M p) (cont p))) := by
  have hQ := isOraclePPTOn_queryWord_family c hEncQ decK hDecK maxReply hMaxReply
  have hProg : IsOraclePPTOn (encHandshakeParam F) encBool (fun p => do
      let b ← ProbOracleComp.sample (tls13BaseDraws S p)
      let X := b.x • (S p).g
      let Y := b.y • (S p).g
      let thHs := (S p).hsHash ⟨b.rC, X⟩ ⟨b.rS, Y⟩
      let sHTS ← (c p).queryWord (fun _ => maxReply p) (fun _ => decK p) (.sHsTraffic, thHs)
      let dHS ← (c p).queryWord (fun _ => maxReply p) (fun _ => decK p) (.derived, (S p).emptyHash)
      ProbOracleComp.sample ((S p).tls13RunMatchedStage (M p) (cont p)
        b.pk b.sk b.rC b.rS X Y ((S p).deriveFinishedKey sHTS) dHS)) := by
    refine IsOraclePPTOn.dsample_param ComputableInPolyTime.id' (isPPTOn_tls13BaseDraws ctx)
      fun s1 hdraws => ?_
    obtain ⟨hch1, hsh1⟩ := computable_tls13Draws_hellos ctx s1 hdraws
    have hth1 := ctx.hHsHash.comp (computable_encParamInput_mk s1 (encProd_mk hch1 hsh1))
    refine IsOraclePPTOn.dbind (hQ.preprocess (computable_encParamInput_mk s1
      (encProd_mk (ComputableInPolyTime.const (encTLS13Label .sHsTraffic)) hth1)))
      fun s2 hsHTS => ?_
    have hp2 := s1.comp s2
    refine IsOraclePPTOn.dbind (hQ.preprocess (computable_encParamInput_mk hp2
      (encProd_mk (ComputableInPolyTime.const (encTLS13Label .derived))
        (ctx.hEmptyHash.comp hp2))))
      fun s3 hdHS => ?_
    have hp3 := hp2.comp s3
    obtain ⟨hpk, hsk, hx, hy, hrC, hrS⟩ :=
      computable_tls13Draws_fields ctx (hdraws.comp (s2.comp s3))
    have hfk := ctx.hDeriveFinishedKey.comp (computable_encParamInput_mk hp3 (hsHTS.comp s3))
    exact ((isPPTOn_tls13RunMatchedStage ctx M hP1 hP2 cont hCont).preprocess
      (computable_encParamInput_mk hp3 (computable_tls13Stage_mk ctx hpk hsk hrC hrS
        (computable_tls13GenSmul ctx hp3 hx) (computable_tls13GenSmul ctx hp3 hy)
        hfk hdHS))).isOraclePPTOn
  refine hProg.congr fun p State oracle s => ?_
  simp only [TLS13Scheme.tls13ToHsExpandPRF, tls13BaseDraws, OracleCodec.toWord_bind,
    OracleCodec.toWord_sample, OracleCodec.toWord_query, ProbOracleComp.sample_bind,
    ProbOracleComp.sample_pure, bind_assoc, pure_bind]

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13FSToMsExtractKDF`**. -/
theorem isPPTOn_tls13FSToMsExtractKDF
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)] [∀ p, DecidableEq (K p)]
    (A : ∀ p, TLS13Scheme.TLS13FSAdversary (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (SK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (A x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (A x.param).phase2 st₁ fl))
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool
      (fun x => let (st₂, sk, out) := x.val; (A x.param).phase3 st₂ sk out)) :
    IsPPTOn ctx.encKeyIn encBool (fun x =>
      (S x.param).tls13FSToMsExtractKDF
        (F.familySampleExp x.param.secParam x.param.groupParameters) (A x.param) x.val) := by
  let cont : ∀ p, K p → TLS13Scheme.TLS13MatchedInput (F.Carrier p.groupParameters) (R p) (Aux p)
      (Sig p) (K p) (SK p) (St₂ p) → Experiment :=
    fun p ms inp =>
      if inp.sigValid && decide (inp.clientTranscript.finished =
          (S p).mac inp.finishedKey ((S p).finHash inp.clientTranscript.fin)) then
        let thAp := (S p).apHash inp.clientTranscript
        (A p).phase3 inp.state inp.sk
          (some ((S p).expand ms .cApTraffic thAp, (S p).expand ms .sApTraffic thAp))
      else (A p).phase3 inp.state inp.sk none
  have hCont : IsPPTOn
      (encParamInput F (fun p => K p × TLS13Scheme.TLS13MatchedInput
        (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p))
        (fun p => encProd (ctx.encK p) (ctx.encMI p)))
      encBool (fun x => cont x.param x.val.1 x.val.2) :=
    let hval := computable_paramInput_val (F := F)
      (encV := fun p => encProd (ctx.encK p) (ctx.encMI p))
    isPPTOn_tls13FSContWithMS ctx A hP3 sparam (encProd_fst hval) (encProd_snd hval)
  have hStage := isPPTOn_tls13RunMatchedStage_env ctx ctx.encK (fun p => (A p).toTLS13Mitm)
    hP1 hP2 cont hCont
  have hProg : IsPPTOn ctx.encKeyIn encBool (fun x => do
      let b ← tls13BaseDraws S x.param
      let sHTS ← $ᵗ K x.param
      (S x.param).tls13RunMatchedStage (A x.param).toTLS13Mitm (cont x.param x.val)
        b.pk b.sk b.rC b.rS (b.x • (S x.param).g) (b.y • (S x.param).g)
        ((S x.param).deriveFinishedKey sHTS) (S x.param).earlySecret) := by
    refine IsPPTOn.dbind_param sparam (isPPTOn_tls13BaseDraws ctx) fun s1 hdraws => ?_
    refine IsPPTOn.dbind_param ((sparam (F := F) (encV := ctx.encK)).comp s1) ctx.hUnifK
      fun s2 hsHTS => ?_
    have hp := (sparam (F := F) (encV := ctx.encK)).comp (s1.comp s2)
    have hms := (computable_paramInput_val (F := F) (encV := ctx.encK)).comp (s1.comp s2)
    obtain ⟨hpk, hsk, hx, hy, hrC, hrS⟩ := computable_tls13Draws_fields ctx (hdraws.comp s2)
    have hfk := ctx.hDeriveFinishedKey.comp (computable_encParamInput_mk hp hsHTS)
    exact hStage.preprocess (computable_encParamInput_mk hp
      (encProd_mk hms (computable_tls13Stage_mk ctx hpk hsk hrC hrS
        (computable_tls13GenSmul ctx hp hx) (computable_tls13GenSmul ctx hp hy)
        hfk (ctx.hEarlySecret.comp hp))))
  refine hProg.congr fun _ => ?_
  simp only [TLS13Scheme.tls13FSToMsExtractKDF, tls13BaseDraws, cont, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `tls13FSToApExpandPRF`** via
`Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_tls13FSToApExpandPRF
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)] [∀ p, DecidableEq (K p)]
    (A : ∀ p, TLS13Scheme.TLS13FSAdversary (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (SK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (A x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (A x.param).phase2 st₁ fl))
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool
      (fun x => let (st₂, sk, out) := x.val; (A x.param).phase3 st₂ sk out))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op (TLS13Label × D p) fun _ => K p)
    (hEncQ : ComputableInPolyTime (fun x => (c x.param).encodeQuery x.val)
      ctx.encExpandQueryIn (encProd opEncoding encBits))
    (decK : ∀ p, List Bool → K p)
    (hDecK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encK x.1 (decK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun p =>
      (c p).toWord (fun _ => maxReply p) (fun _ => decK p)
        ((S p).tls13FSToApExpandPRF (F.familySampleExp p.secParam p.groupParameters) (A p))) := by
  have hQ := isOraclePPTOn_queryWord_family c hEncQ decK hDecK maxReply hMaxReply
  let qW p := (c p).queryWord (fun _ => maxReply p) (fun _ => decK p)
  let tail p (inp : TLS13Scheme.TLS13MatchedInput (F.Carrier p.groupParameters) _ _ _ _ _ _) :=
    if inp.sigValid && decide (inp.clientTranscript.finished =
        (S p).mac inp.finishedKey ((S p).finHash inp.clientTranscript.fin)) then do
      let kc ← qW p (.cApTraffic, (S p).apHash inp.clientTranscript)
      let ks ← qW p (.sApTraffic, (S p).apHash inp.clientTranscript)
      ProbOracleComp.sample ((A p).phase3 inp.state inp.sk (some (kc, ks)))
    else ProbOracleComp.sample ((A p).phase3 inp.state inp.sk none)
  have hTail : IsOraclePPTOn ctx.encMatchedIn encBool (fun x => tail x.param x.val) := by
    have hp := sparam (F := F) (encV := ctx.encMI)
    obtain ⟨hs, hsk, _, hc, _, _, _⟩ := computable_tls13Matched_fields ctx computable_paramInput_val
    have hth := ctx.hApHash.comp (computable_encParamInput_mk hp hc)
    refine IsOraclePPTOn.cond (computable_tls13MatchedCheck ctx hp computable_paramInput_val) ?_
      (hP3.preprocess (computable_encParamInput_mk hp (encProd_mk hs
        (encProd_mk hsk encSilentOption_none)))).isOraclePPTOn
    refine IsOraclePPTOn.dbind (hQ.preprocess (computable_encParamInput_mk hp
      (encProd_mk (ComputableInPolyTime.const (encTLS13Label .cApTraffic)) hth)))
      fun s1 hkc => ?_
    refine IsOraclePPTOn.dbind (hQ.preprocess (computable_encParamInput_mk (hp.comp s1)
      (encProd_mk (ComputableInPolyTime.const (encTLS13Label .sApTraffic))
        (hth.comp s1)))) fun s2 hks => ?_
    have s12 := s1.comp s2
    exact (hP3.preprocess (computable_encParamInput_mk (hp.comp s12)
      (encProd_mk (hs.comp s12) (encProd_mk (hsk.comp s12)
        (encSilentOption_some (encProd_mk (hkc.comp s2) hks)))))).isOraclePPTOn
  have hProg : IsOraclePPTOn (encHandshakeParam F) encBool (fun p => do
      let b ← ProbOracleComp.sample (tls13BaseDraws S p)
      let sHTS ← ProbOracleComp.sample ($ᵗ K p)
      match ← ProbOracleComp.sample ((S p).tls13RunMatchedInput (A p).toTLS13Mitm b.pk b.sk b.rC
        b.rS (b.x • (S p).g) (b.y • (S p).g) ((S p).deriveFinishedKey sHTS) (S p).earlySecret) with
      | none => return false
      | some inp => tail p inp) := by
    refine IsOraclePPTOn.dsample_param ComputableInPolyTime.id' (isPPTOn_tls13BaseDraws ctx)
      fun s1 hdraws => ?_
    refine IsOraclePPTOn.dsample_param s1 ctx.hUnifK fun s2 hsHTS => ?_
    have hp := s1.comp s2
    obtain ⟨hpk, hsk, hx, hy, hrC, hrS⟩ := computable_tls13Draws_fields ctx (hdraws.comp s2)
    have hRun := (isPPTOn_tls13RunMatchedInput ctx (fun p => (A p).toTLS13Mitm) hP1 hP2).preprocess
      (computable_encParamInput_mk hp (computable_tls13Stage_mk ctx hpk hsk hrC hrS
        (computable_tls13GenSmul ctx hp hx) (computable_tls13GenSmul ctx hp hy)
        (ctx.hDeriveFinishedKey.comp (computable_encParamInput_mk hp hsHTS))
        (ctx.hEarlySecret.comp hp)))
    exact (IsOraclePPTOn.dsample_option (Op := Op)
      (onNone := fun _ => pure false) (onSome := fun x inp => tail x.1.1 inp)
      hRun (ComputableInPolyTime.const false).isOraclePPTOn
      fun s3 hmi => hTail.preprocess (computable_encParamInput_mk (hp.comp s3) hmi)).congr
      fun _ _ _ _ => congrArg (ProbOracleComp.runWith _ · _)
        (congrArg (Bind.bind _) (funext fun o => by cases o <;> rfl))
  refine hProg.congr fun p State oracle s =>
    congrArg (fun prog => ProbOracleComp.runWith oracle prog s) ?_
  simp only [TLS13Scheme.tls13FSToApExpandPRF, tls13BaseDraws, tail, qW, OracleCodec.toWord_bind,
    OracleCodec.toWord_sample, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
    bind_assoc, pure_bind]
  iterate 6 refine congrArg (Bind.bind _) (funext fun _ => ?_)
  refine congrArg (Bind.bind _) (funext fun o => by
    cases o with
    | none => rfl
    | some _ =>
      simp only [apply_ite ((c p).toWord _ _), OracleCodec.toWord_bind, OracleCodec.toWord_query,
        OracleCodec.toWord_sample])

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `tls13ToSigForger`** via
`Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_tls13ToSigForger
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op (List Byte) fun _ => Sig p)
    (hEncQ : ComputableInPolyTime (fun x => (c x.param).encodeQuery x.val)
      ctx.encSigQueryIn (encProd opEncoding encBits))
    (decSig : ∀ p, List Bool → Sig p)
    (hDecSig : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encSig x.1 (decSig x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn ctx.encPKIn encBits (fun x =>
      encProd encByteList (ctx.encSig x.param) <$>
        (c x.param).toWord (fun _ => maxReply x.param) (fun _ => decSig x.param)
          ((S x.param).tls13ToSigForger
            (F.familySampleExp x.param.secParam x.param.groupParameters) (M x.param) x.val)) := by
  have hQ := isOraclePPTOn_queryWord_family c hEncQ decSig hDecSig maxReply hMaxReply
  have hProg : IsOraclePPTOn ctx.encPKIn encBits (fun x => do
      let (xe, ye, rC, rS) ← ProbOracleComp.sample (tls13NonceDraws F R x.param)
      let ch : TLS13ClientHello _ _ := ⟨rC, xe • (S x.param).g⟩
      let (ch', st₁) ← ProbOracleComp.sample ((M x.param).phase1 x.val ch)
      let sh : TLS13ServerHello _ _ := ⟨rS, ye • (S x.param).g⟩
      let tCV_S : TLS13CVTranscript _ _ _ := ⟨ch', sh, (S x.param).serverEE, (S x.param).serverCert⟩
      let sig ← (c x.param).queryWord (fun _ => maxReply x.param) (fun _ => decSig x.param)
        ((S x.param).cvSignMsg tCV_S)
      let hs := (S x.param).extractDH (S x.param).derivedEarly (ye • ch'.ephemeralShare)
      let sHTS := (S x.param).expand hs .sHsTraffic ((S x.param).hsHash ch' sh)
      let fin := (S x.param).mac ((S x.param).deriveFinishedKey sHTS)
        ((S x.param).finHash ⟨tCV_S, sig⟩)
      let (flightC, _) ← ProbOracleComp.sample ((M x.param).phase2 st₁
        ⟨sh, (S x.param).serverEE, (S x.param).serverCert, sig, fin⟩)
      return encProd encByteList (ctx.encSig x.param)
        ((S x.param).cvSignMsg ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩,
          flightC.certVerify)) := by
    refine IsOraclePPTOn.dsample_param sparam (isPPTOn_tls13NonceDraws ctx) fun s1 hv1 => ?_
    have hp1 := (sparam (F := F) (encV := ctx.encPK)).comp s1
    have hx1 := encProd_fst hv1
    have hr1 := encProd_snd hv1
    have hy1 := encProd_fst hr1
    have hch1 := (encProd_mk (encProd_fst (encProd_snd hr1))
      (computable_tls13GenSmul ctx hp1 hx1)).of_enc_eq (g := fun z =>
      ctx.encCH z.1.param ⟨z.2.2.2.1, z.2.1 • (S z.1.param).g⟩) fun _ => rfl
    refine IsOraclePPTOn.dsample (hP1.preprocess (computable_encParamInput_mk hp1
      (encProd_mk ((computable_paramInput_val (F := F) (encV := ctx.encPK)).comp s1)
        hch1))) fun s2 hv2 => ?_
    have hp2 := hp1.comp s2
    have hy2 := hy1.comp s2
    have hch'2 := encProd_fst hv2
    have hst₁2 := encProd_snd hv2
    have hsh2 := (encProd_mk
      ((encProd_snd (encProd_snd hr1)).comp s2)
      (computable_tls13GenSmul ctx hp2 hy2)).of_enc_eq (g := fun w =>
      ctx.encSH w.1.1.param ⟨w.1.2.2.2.2, w.1.2.2.1 • (S w.1.1.param).g⟩) fun _ => rfl
    have hcvS2 := computable_tls13ServerCV ctx hp2 hch'2 hsh2
    refine IsOraclePPTOn.dbind (hQ.preprocess (computable_encParamInput_mk hp2
      (computable_tls13CVSignMsg_bits ctx hp2 hcvS2))) fun s3 hsig3 => ?_
    have hp3 := hp2.comp s3
    have hfin := computable_tls13ServerFinTag ctx hp3 (hch'2.comp s3) (hsh2.comp s3)
      (hy2.comp s3) (hcvS2.comp s3) hsig3
    have hflS := computable_tls13ServerFlight ctx hp3 (hsh2.comp s3) hsig3 hfin
    refine IsOraclePPTOn.dsample (hP2.preprocess (computable_encParamInput_mk hp3
      (encProd_mk (hst₁2.comp s3) hflS))) fun s4 hv4 => ?_
    obtain ⟨hshC, heeC, hcertC, hsigC, _⟩ :=
      computable_tls13Flight_fields ctx (encProd_fst hv4)
    have hcvC := computable_tls13CV ctx (hch1.comp (s2.comp (s3.comp s4))) hshC heeC hcertC
    exact (encProd_mk
      (computable_tls13CVSignMsg_bits ctx (hp3.comp s4) hcvC) hsigC).isOraclePPTOn
  refine hProg.congr fun x State oracle s => ?_
  simp only [TLS13Scheme.tls13ToSigForger, TLS13Scheme.clientInit, tls13NonceDraws,
    OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query,
    OracleCodec.toWord_pure, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, map_bind,
    map_pure, bind_assoc, pure_bind]

private noncomputable def serverRespondPair (p : HandshakeParam F)
    (S : ∀ p : HandshakeParam F,
      TLS13Scheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
        (R p) (Aux p) (K p) (D p) (PK p) (SK p) (Sig p))
    (sk : SK p) (rS : R p) (y : ZMod (F.order p.groupParameters))
    (ch' : TLS13ClientHello (F.Carrier p.groupParameters) (R p)) :
    ProbComp (TLS13ServerFlight (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) ×
      TLS13FullTranscript (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p)) := do
  let sh : TLS13ServerHello _ _ := ⟨rS, y • (S p).g⟩
  let tCV : TLS13CVTranscript _ _ _ := ⟨ch', sh, (S p).serverEE, (S p).serverCert⟩
  let sig ← (S p).sigSign sk ((S p).cvSignMsg tCV)
  let tFin : TLS13FinTranscript _ _ _ _ := ⟨tCV, sig⟩
  let hs := (S p).extractDH (S p).derivedEarly (y • ch'.ephemeralShare)
  let sHTS := (S p).expand hs .sHsTraffic ((S p).hsHash ch' sh)
  let fin := (S p).mac ((S p).deriveFinishedKey sHTS) ((S p).finHash tFin)
  return (⟨sh, (S p).serverEE, (S p).serverCert, sig, fin⟩, ⟨tFin, fin⟩)

private theorem isPPTOn_serverRespondPair :
    IsPPTOn
      (encParamInput F
        (fun p => SK p × R p × ZMod (F.order p.groupParameters) ×
          TLS13ClientHello (F.Carrier p.groupParameters) (R p))
        (fun p => encProd (ctx.encSK p)
          (encProd (ctx.encR p) (encProd (ctx.encExp p) (ctx.encCH p)))))
      encBits
      (fun x =>
        let (sk, rS, y, ch') := x.val
        encProd (ctx.encFl x.param) (encTLS13FullTranscript (ctx.encG x.param) (ctx.encR x.param)
          (ctx.encAux x.param) (ctx.encSig x.param) (ctx.encK x.param)) <$>
          serverRespondPair x.param S sk rS y ch') := by
  have hp0 := sparam (F := F) (encV := fun p =>
    encProd (ctx.encSK p) (encProd (ctx.encR p) (encProd (ctx.encExp p) (ctx.encCH p))))
  have hv0 := computable_paramInput_val (F := F) (encV := fun p =>
    encProd (ctx.encSK p) (encProd (ctx.encR p) (encProd (ctx.encExp p) (ctx.encCH p))))
  have hsk0 := encProd_fst hv0
  have hr0 := encProd_snd hv0
  have hy0 := encProd_fst (encProd_snd hr0)
  have hch'0 := encProd_snd (encProd_snd hr0)
  have hsh0 := (encProd_mk (encProd_fst hr0)
    (computable_tls13GenSmul ctx hp0 hy0)).of_enc_eq (g := fun x =>
    ctx.encSH x.param ⟨x.val.2.1, x.val.2.2.1 • (S x.param).g⟩) fun _ => rfl
  have hcv0 := computable_tls13ServerCV ctx hp0 hch'0 hsh0
  unfold serverRespondPair
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind (ctx.hSigSign.preprocess (computable_encParamInput_mk hp0
    (encProd_mk hsk0 (computable_tls13CVSignMsg_bits ctx hp0 hcv0))))
    fun s1 hsig1 => ?_
  have hp1 := hp0.comp s1
  have hfin := computable_tls13ServerFinTag ctx hp1 (hch'0.comp s1) (hsh0.comp s1)
    (hy0.comp s1) (hcv0.comp s1) hsig1
  have hfl := computable_tls13ServerFlight ctx hp1 (hsh0.comp s1) hsig1 hfin
  have htFull := computable_tls13Full ctx (computable_tls13Fin ctx (hcv0.comp s1) hsig1) hfin
  exact (encProd_mk hfl htFull).isPPTOn

private abbrev encCRHFIn :=
  encParamInput F
    (fun p => TLS13CVTranscript (F.Carrier p.groupParameters) (R p) (Aux p) ×
      TLS13FinTranscript (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) ×
      TLS13FullTranscript (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p))
    (fun p => encProd (encTLS13CVTranscript (ctx.encG p) (ctx.encR p) (ctx.encAux p))
      (encProd (encTLS13FinTranscript (ctx.encG p) (ctx.encR p) (ctx.encAux p) (ctx.encSig p))
        (encTLS13FullTranscript (ctx.encG p) (ctx.encR p) (ctx.encAux p)
          (ctx.encSig p) (ctx.encK p))))

private noncomputable def tls13Phase1Draws
    (S : ∀ p : HandshakeParam F,
      TLS13Scheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
        (R p) (Aux p) (K p) (D p) (PK p) (SK p) (Sig p))
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p)) (p : HandshakeParam F) :
    ProbComp (TLS13BaseDraws (F.order p.groupParameters) (R p) (PK p) (SK p) ×
      TLS13ClientHello (F.Carrier p.groupParameters) (R p) × St₁ p) := do
  let b ← tls13BaseDraws S p
  let (ch', st₁) ← (M p).phase1 b.pk ⟨b.rC, b.x • (S p).g⟩
  return (b, ch', st₁)

private theorem isPPTOn_tls13Phase1Draws
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch)) :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encProd (encDraws ctx p) (ctx.encPhase1Out p) <$> tls13Phase1Draws S M p) := by
  unfold tls13Phase1Draws
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind_param ComputableInPolyTime.id' (isPPTOn_tls13BaseDraws ctx)
    fun s1 hdraws => ?_
  obtain ⟨hpk1, _, _, _, _, _⟩ := computable_tls13Draws_fields ctx hdraws
  obtain ⟨hch1, _⟩ := computable_tls13Draws_hellos ctx s1 hdraws
  refine IsPPTOn.dbind (hP1.preprocess
    (computable_encParamInput_mk s1 (encProd_mk hpk1 hch1))) fun s2 hv2 => ?_
  exact (encProd_mk (hdraws.comp s2) hv2).isPPTOn

private theorem isPPTOn_tls13CRHF_aux
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (out : ∀ p, TLS13CVTranscript (F.Carrier p.groupParameters) (R p) (Aux p) →
      TLS13FinTranscript (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) →
      TLS13FullTranscript (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) →
      List Byte × List Byte)
    (hOut : ComputableInPolyTime
      (fun x => let (tCV_C, tFin_C, tS) := x.val; out x.param tCV_C tFin_C tS)
      (encCRHFIn ctx) (encProd encByteList encByteList)) :
    IsPPTOn (encHandshakeParam F) (encProd encByteList encByteList) (fun p => do
      let (b, ch', st₁) ← tls13Phase1Draws S M p
      let ch : TLS13ClientHello _ _ := ⟨b.rC, b.x • (S p).g⟩
      let (flightS, tS) ← serverRespondPair p S b.sk b.rS b.y ch'
      let (flightC, _) ← (M p).phase2 st₁ flightS
      let tCV_C : TLS13CVTranscript _ _ _ := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
      return out p tCV_C ⟨tCV_C, flightC.certVerify⟩ tS) := by
  refine IsPPTOn.dbind_param ComputableInPolyTime.id' (isPPTOn_tls13Phase1Draws ctx M hP1)
    fun s1 h1 => ?_
  have hdraws1 := encProd_fst h1
  have hv1 := encProd_snd h1
  obtain ⟨_, hsk1, _, hy1, _, hrS1⟩ := computable_tls13Draws_fields ctx hdraws1
  obtain ⟨hch1, _⟩ := computable_tls13Draws_hellos ctx s1 hdraws1
  have hst₁1 := encProd_snd hv1
  refine IsPPTOn.dbind ((isPPTOn_serverRespondPair ctx).preprocess (computable_encParamInput_mk s1
    (encProd_mk hsk1 (encProd_mk hrS1
      (encProd_mk hy1 (encProd_fst hv1)))))) fun s2 hv2 => ?_
  have hp2 := s1.comp s2
  have htS2 := encProd_snd hv2
  refine IsPPTOn.dbind (hP2.preprocess (computable_encParamInput_mk hp2
    (encProd_mk (hst₁1.comp s2) (encProd_fst hv2)))) fun s3 hv3 => ?_
  obtain ⟨hshC, heeC, hcertC, hsigC, _⟩ :=
    computable_tls13Flight_fields ctx (encProd_fst hv3)
  have hcvC := computable_tls13CV ctx (hch1.comp (s2.comp s3)) hshC heeC hcertC
  have hfinC := computable_tls13Fin ctx hcvC hsigC
  exact (hOut.comp (computable_encParamInput_mk (hp2.comp s3)
    (encProd_mk hcvC (encProd_mk hfinC (htS2.comp s3))))).isPPTOn

private theorem computable_tls13Fin_cv {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {t : ∀ a, TLS13FinTranscript (F.Carrier (p a).groupParameters)
      (R (p a)) (Aux (p a)) (Sig (p a))}
    (h : ComputableInPolyTime (fun a => encTLS13FinTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (ctx.encSig (p a)) (t a)) enc encBits) :
    ComputableInPolyTime (fun a => encTLS13CVTranscript (ctx.encG (p a)) (ctx.encR (p a))
      (ctx.encAux (p a)) (t a).cv) enc encBits :=
  encProd_fst (h.of_enc_eq fun _ => rfl)

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13ToCVCRHF`**. -/
theorem isPPTOn_tls13ToCVCRHF
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl)) :
    IsPPTOn (encHandshakeParam F) (encProd encByteList encByteList) (fun p =>
      (S p).tls13ToCVCRHF (F.familySampleExp p.secParam p.groupParameters) (M p)) := by
  have hOut : ComputableInPolyTime
      (fun x => ((S x.param).wire.encodeCVTranscript x.val.1,
        (S x.param).wire.encodeCVTranscript x.val.2.2.fin.cv))
      (encCRHFIn ctx) (encProd encByteList encByteList) := by
    refine ComputableInPolyTime.of_paramInput fun hp hv => ?_
    have hcvS := computable_tls13Fin_cv ctx
      (computable_tls13Full_fields ctx (encProd_snd (encProd_snd hv))).1
    exact (ctx.hEncodeCV.comp (computable_encParamInput_mk hp (encProd_fst hv))).prod
      (ctx.hEncodeCV.comp (computable_encParamInput_mk hp hcvS))
  refine (isPPTOn_tls13CRHF_aux ctx M hP1 hP2
    (fun p tCV_C _ tS => ((S p).wire.encodeCVTranscript tCV_C,
      (S p).wire.encodeCVTranscript tS.fin.cv)) hOut).congr fun _ => ?_
  simp only [TLS13Scheme.tls13ToCVCRHF, TLS13Scheme.serverRespond, TLS13Scheme.clientInit,
    TLS13Scheme.deriveKeySchedule, tls13Phase1Draws, tls13BaseDraws, serverRespondPair,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13ToBindCRHF`**. -/
theorem isPPTOn_tls13ToBindCRHF
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl)) :
    IsPPTOn (encHandshakeParam F) (encProd encByteList encByteList) (fun p =>
      (S p).tls13ToBindCRHF (F.familySampleExp p.secParam p.groupParameters) (M p)) := by
  have hOut : ComputableInPolyTime
      (fun x =>
        if x.val.1 ≠ x.val.2.2.fin.cv then
          ((S x.param).wire.encodeCVTranscript x.val.1,
            (S x.param).wire.encodeCVTranscript x.val.2.2.fin.cv)
        else
          ((S x.param).wire.encodeFinTranscript x.val.2.1,
            (S x.param).wire.encodeFinTranscript x.val.2.2.fin))
      (encCRHFIn ctx) (encProd encByteList encByteList) := by
    refine ComputableInPolyTime.of_paramInput fun hp hv => ?_
    have hcvC := encProd_fst hv
    have hfinC := encProd_fst (encProd_snd hv)
    have hfinS :=
      (computable_tls13Full_fields ctx (encProd_snd (encProd_snd hv))).1
    have hcvS := computable_tls13Fin_cv ctx hfinS
    have hne := decide_ne_of_enc hcvC hcvS
    have hA := (ctx.hEncodeCV.comp (computable_encParamInput_mk hp hcvC)).prod
      (ctx.hEncodeCV.comp (computable_encParamInput_mk hp hcvS))
    have hB := (ctx.hEncodeFin.comp (computable_encParamInput_mk hp hfinC)).prod
      (ctx.hEncodeFin.comp (computable_encParamInput_mk hp hfinS))
    realize_ppt
  refine (isPPTOn_tls13CRHF_aux ctx M hP1 hP2
    (fun p tCV_C tFin_C tS =>
      if tCV_C ≠ tS.fin.cv then
        ((S p).wire.encodeCVTranscript tCV_C, (S p).wire.encodeCVTranscript tS.fin.cv)
      else
        ((S p).wire.encodeFinTranscript tFin_C, (S p).wire.encodeFinTranscript tS.fin)) hOut).congr
    fun _ => ?_
  simp only [TLS13Scheme.tls13ToBindCRHF, TLS13Scheme.serverRespond, TLS13Scheme.clientInit,
    TLS13Scheme.deriveKeySchedule, tls13Phase1Draws, tls13BaseDraws, serverRespondPair,
    ProbComp.eval_bind, ProbComp.eval_pure, apply_ite PMF.pure, PMF.bind_bind, PMF.pure_bind]
  congr!
  exact ite_eval_pure_eq _ _ _ _ _

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13BindToFkKDF`**. -/
theorem isPPTOn_tls13BindToFkKDF
    [∀ d, DecidableEq (F.Carrier d)] [∀ p, DecidableEq (R p)]
    [∀ p, DecidableEq (Aux p)] [∀ p, DecidableEq (K p)] [∀ p, DecidableEq (D p)]
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl)) :
    IsPPTOn ctx.encKeyIn encBool (fun x =>
      (S x.param).tls13BindToFkKDF
        (F.familySampleExp x.param.secParam x.param.groupParameters) (M x.param) x.val) := by
  have hStage := isPPTOn_tls13RunMatchedStage ctx M hP1 hP2 (fun p => (S p).tls13BindCont)
    (isPPTOn_tls13BindCont ctx)
  have hProg : IsPPTOn ctx.encKeyIn encBool (fun x => do
      let b ← tls13BaseDraws S x.param
      (S x.param).tls13RunMatchedStage (M x.param) (S x.param).tls13BindCont
        b.pk b.sk b.rC b.rS (b.x • (S x.param).g) (b.y • (S x.param).g)
        x.val (S x.param).earlySecret) := by
    refine IsPPTOn.dbind_param sparam (isPPTOn_tls13BaseDraws ctx) fun s1 hdraws => ?_
    have hp := (sparam (F := F) (encV := ctx.encK)).comp s1
    obtain ⟨hpk, hsk, hx, hy, hrC, hrS⟩ := computable_tls13Draws_fields ctx hdraws
    exact hStage.preprocess (computable_encParamInput_mk hp (computable_tls13Stage_mk ctx
      hpk hsk hrC hrS (computable_tls13GenSmul ctx hp hx) (computable_tls13GenSmul ctx hp hy)
      ((computable_paramInput_val (F := F) (encV := ctx.encK)).comp s1)
      (ctx.hEarlySecret.comp hp)))
  refine hProg.congr fun _ => ?_
  simp only [TLS13Scheme.tls13BindToFkKDF, tls13BaseDraws, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13BindToMACChoose`**. -/
theorem isPPTOn_tls13BindToMACChoose
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch)) :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encProd (ctx.encD p) (ctx.encMS p) <$>
        (S p).tls13BindToMACChoose (F.familySampleExp p.secParam p.groupParameters) (M p)) := by
  have hProg : IsPPTOn (encHandshakeParam F) encBits (fun p => do
      let (b, _, st₁) ← tls13Phase1Draws S M p
      let ch : TLS13ClientHello _ _ := ⟨b.rC, b.x • (S p).g⟩
      let sh : TLS13ServerHello _ _ := ⟨b.rS, b.y • (S p).g⟩
      let tCV : TLS13CVTranscript _ _ _ := ⟨ch, sh, (S p).serverEE, (S p).serverCert⟩
      let sig ← (S p).sigSign b.sk ((S p).cvSignMsg tCV)
      return encProd (ctx.encD p) (ctx.encMS p)
        ((S p).finHash ⟨tCV, sig⟩, ⟨ch, sh, sig, st₁⟩)) := by
    refine IsPPTOn.dbind_param ComputableInPolyTime.id' (isPPTOn_tls13Phase1Draws ctx M hP1)
      fun s1 h1 => ?_
    have hdraws1 := encProd_fst h1
    obtain ⟨_, hsk1, _, _, _, _⟩ := computable_tls13Draws_fields ctx hdraws1
    obtain ⟨hch1, hsh1⟩ := computable_tls13Draws_hellos ctx s1 hdraws1
    have hst₁1 := encProd_snd (encProd_snd h1)
    have hcv1 := computable_tls13ServerCV ctx s1 hch1 hsh1
    refine IsPPTOn.dbind (ctx.hSigSign.preprocess (computable_encParamInput_mk s1
      (encProd_mk hsk1
        (computable_tls13CVSignMsg_bits ctx s1 hcv1)))) fun s2 hsig2 => ?_
    have hp2 := s1.comp s2
    have htFin := computable_tls13Fin ctx (hcv1.comp s2) hsig2
    have hfh := ctx.hFinHash.comp (computable_encParamInput_mk hp2 htFin)
    have hms := (encProd_mk (hch1.comp s2) (encProd_mk (hsh1.comp s2)
      (encProd_mk hsig2 (hst₁1.comp s2)))).of_enc_eq fun _ => rfl
    exact (encProd_mk hfh hms).isPPTOn
  refine hProg.congr fun _ => ?_
  simp only [TLS13Scheme.tls13BindToMACChoose, tls13Phase1Draws, tls13BaseDraws, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind,
    PMF.pure_map]

/-- **Uniform `(1^n, d)` strict-PPT certificate for `tls13BindToMACGuess`**. -/
theorem isPPTOn_tls13BindToMACGuess
    (M : ∀ p, TLS13Scheme.TLS13Mitm (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)
      (K p) (PK p) (St₁ p) (St₂ p))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl)) :
    IsPPTOn ctx.encMACGuessIn encBits (fun x =>
      let (st, tag) := x.val
      encProd (ctx.encD x.param) (ctx.encK x.param) <$>
        (S x.param).tls13BindToMACGuess (M x.param) st tag) := by
  have hp0 := sparam (F := F) (encV := fun p => encProd (ctx.encMS p) (ctx.encK p))
  have hv0 := computable_paramInput_val (F := F)
    (encV := fun p => encProd (ctx.encMS p) (ctx.encK p))
  have hms0 := encProd_fst hv0
  have hch0 : ComputableInPolyTime (fun x => ctx.encCH x.param x.val.1.ch)
      ctx.encMACGuessIn encBits := encProd_fst (hms0.of_enc_eq fun _ => rfl)
  have hmsRest := encProd_snd (hms0.of_enc_eq fun _ => rfl)
  have hsh0 : ComputableInPolyTime (fun x => ctx.encSH x.param x.val.1.sh)
      ctx.encMACGuessIn encBits := encProd_fst hmsRest
  have hsig0 : ComputableInPolyTime (fun x => ctx.encSig x.param x.val.1.sig)
      ctx.encMACGuessIn encBits := encProd_fst (encProd_snd hmsRest)
  have hst₁0 : ComputableInPolyTime (fun x => ctx.encSt₁ x.param x.val.1.st₁)
      ctx.encMACGuessIn encBits := encProd_snd (encProd_snd hmsRest)
  have hflS0 := computable_tls13ServerFlight ctx hp0 hsh0 hsig0 (encProd_snd hv0)
  unfold TLS13Scheme.tls13BindToMACGuess
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind (hP2.preprocess
    (computable_encParamInput_mk hp0 (encProd_mk hst₁0 hflS0))) fun s1 hv1 => ?_
  obtain ⟨hshC, heeC, hcertC, hsigC, hfinC⟩ :=
    computable_tls13Flight_fields ctx (encProd_fst hv1)
  have hfinT := computable_tls13Fin ctx
    (computable_tls13CV ctx (hch0.comp s1) hshC heeC hcertC) hsigC
  exact (encProd_mk
    (ctx.hFinHash.comp (computable_encParamInput_mk (hp0.comp s1) hfinT)) hfinC).isPPTOn

end TLS13Certs

/-! ### 4. Uniform `(1^n, d)`-indexed `Noise_XX` PPT reduction certificates -/

/-- Uniform `(1^n, d)`-indexed encoding and primitive-PPT context for a family of `NoiseXXScheme`
instances over a `PrimeOrderGroupFamily` using `Cslib.Crypto.NonceCipher`. Exponents are drawn via
`familySampleExp`. -/
structure NoiseXXEncCtx (F : PrimeOrderGroupFamily)
    {K D CTStatic CTEmpty : HandshakeParam F → Type}
    [∀ p, Fintype (K p)] [∀ p, Nonempty (K p)]
    (S : ∀ p : HandshakeParam F,
      NoiseXXScheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
        (K p) (D p) (CTStatic p) (CTEmpty p))
    (St₁ : HandshakeParam F → Type) where
  /-- Each scheme uses the family's canonical generator `F.generator p.groupParameters`. -/
  hGen : ∀ p, (S p).g = F.generator p.groupParameters
  /-- Encoding of symmetric keys at `p`. -/
  encK : ∀ p, K p ↪ List Bool
  /-- Encoding of handshake digests at `p`. -/
  encD : ∀ p, D p ↪ List Bool
  /-- Encoding of encrypted static-key ciphertexts at `p`. -/
  encS : ∀ p, CTStatic p ↪ List Bool
  /-- Encoding of encrypted empty-payload ciphertexts at `p`. -/
  encE : ∀ p, CTEmpty p ↪ List Bool
  /-- Encoding of KCI adversary phase-1 state at `p`. -/
  encSt₁ : ∀ p, St₁ p ↪ List Bool
  /-- Uniform strict-PPT key sampler on `(1^n, d)`. -/
  hUnifK : IsPPTOn (encHandshakeParam F) encBits
    (fun p => encK p <$> ProbComp.uniform (K p))
  /-- Uniform poly-time `initChainingKey` constant on `(1^n, d)`. -/
  hInitChainingKey : ComputableInPolyTime (fun p => encK p (S p).initChainingKey)
    (encHandshakeParam F) encBits
  /-- Uniform poly-time `initHash` constant on `(1^n, d)`. -/
  hInitHash : ComputableInPolyTime (fun p => encD p (S p).initHash)
    (encHandshakeParam F) encBits
  /-- Uniform poly-time `hkdf2` on `(1^n, d, (ck, dh))`. -/
  hHkdf2 : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × F.Carrier p.groupParameters) =>
      let (ck, dh) := x.val
      encProd (encK x.param) (encK x.param) ((S x.param).hkdf2 ck dh))
    (encParamInput F _ (fun p => encProd (encK p) (F.encodeEmbedding p.groupParameters))) encBits
  /-- Uniform poly-time `splitOp` on `(1^n, d, ck)`. -/
  hSplitOp : ComputableInPolyTime
    (fun x : ParamInput F K => encProd (encK x.param) (encK x.param) ((S x.param).splitOp x.val))
    (encParamInput F K encK) encBits
  /-- Uniform poly-time `mixHashOp` on encoded group elements. -/
  hMixHashG : ComputableInPolyTime
    (fun x : ParamInput F (fun p => D p × F.Carrier p.groupParameters) =>
      let (h, g) := x.val
      encD x.param ((S x.param).mixHashOp h ((S x.param).encodeGroup g)))
    (encParamInput F _ (fun p => encProd (encD p) (F.encodeEmbedding p.groupParameters))) encBits
  /-- Uniform poly-time `mixHashOp` on encoded static ciphertexts. -/
  hMixHashS : ComputableInPolyTime
    (fun x : ParamInput F (fun p => D p × CTStatic p) =>
      let (h, c) := x.val
      encD x.param ((S x.param).mixHashOp h ((S x.param).encodeCTStatic c)))
    (encParamInput F _ (fun p => encProd (encD p) (encS p))) encBits
  /-- Uniform poly-time `mixHashOp` on encoded empty-payload ciphertexts. -/
  hMixHashE : ComputableInPolyTime
    (fun x : ParamInput F (fun p => D p × CTEmpty p) =>
      let (h, c) := x.val
      encD x.param ((S x.param).mixHashOp h ((S x.param).encodeCTEmpty c)))
    (encParamInput F _ (fun p => encProd (encD p) (encE p))) encBits
  /-- Uniform poly-time `aeadStatic.encrypt`. -/
  hEncStatic : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × F.Carrier p.groupParameters × D p × ℕ) =>
      let (k, pt, ad, n) := x.val
      encS x.param ((S x.param).aeadStatic.encrypt k pt ad n))
    (encParamInput F _ (fun p =>
      encAEADNonceIn (encK p) (F.encodeEmbedding p.groupParameters) (encD p)))
    encBits
  /-- Uniform poly-time `aeadStatic.decrypt`. -/
  hDecStatic : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × CTStatic p × D p × ℕ) =>
      let (k, ct, ad, n) := x.val
      encOption (F.encodeEmbedding x.param.groupParameters)
        ((S x.param).aeadStatic.decrypt k ct ad n))
    (encParamInput F _ (fun p => encAEADNonceIn (encK p) (encS p) (encD p))) encBits
  /-- Uniform poly-time `aeadEmpty.encrypt` on `()`. -/
  hEncEmpty : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × D p × ℕ) =>
      let (k, ad, n) := x.val
      encE x.param ((S x.param).aeadEmpty.encrypt k () ad n))
    (encParamInput F _ (fun p => encProd (encK p) (encProd (encD p) encNat))) encBits
  /-- Uniform poly-time `aeadEmpty.decrypt.isSome`. -/
  hDecEmpty : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × CTEmpty p × D p × ℕ) =>
      let (k, ct, ad, n) := x.val
      ((S x.param).aeadEmpty.decrypt k ct ad n).isSome)
    (encParamInput F _ (fun p => encAEADNonceIn (encK p) (encE p) (encD p))) encBool

section NoiseXXAuxStructs

variable {K D : Type} {q : ℕ}

private structure NoiseXX4Exps (q : ℕ) where
  sI : ZMod q
  sR : ZMod q
  eI : ZMod q
  eR : ZMod q

private enc_structure encNoiseXX4Exps (encExp : ZMod q ↪ List Bool) : NoiseXX4Exps q where
  sI : encExp, sR : encExp, eI : encExp, eR : encExp

private structure NoiseXX3Exps (q : ℕ) where
  sI : ZMod q
  sR : ZMod q
  eR : ZMod q

private enc_structure encNoiseXX3Exps (encExp : ZMod q ↪ List Bool) : NoiseXX3Exps q where
  sI : encExp, sR : encExp, eR : encExp

private enc_structure encNoiseSymmetricState
    (encK : K ↪ List Bool) (encD : D ↪ List Bool) :
    NoiseSymmetricState K D where
  chainingKey : encK, handshakeHash : encD

end NoiseXXAuxStructs

section NoiseXXCerts

variable {F : PrimeOrderGroupFamily}
  {K D CTStatic CTEmpty St₁ : HandshakeParam F → Type}
  [∀ p, Fintype (K p)] [∀ p, Nonempty (K p)]
  {S : ∀ p : HandshakeParam F,
    NoiseXXScheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
      (K p) (D p) (CTStatic p) (CTEmpty p)}
  (ctx : NoiseXXEncCtx F S St₁)

/-- Group-element encoding at `p` for `ctx`. -/
abbrev NoiseXXEncCtx.encG (_ : NoiseXXEncCtx F S St₁) (p : HandshakeParam F) :=
  F.encodeEmbedding p.groupParameters
/-- Scalar encoding at `p` for `ctx`. -/
abbrev NoiseXXEncCtx.encExp (_ : NoiseXXEncCtx F S St₁) (p : HandshakeParam F) :=
  F.encScalar p.groupParameters
/-- Key-pair encoding at `p` for `ctx`. -/
abbrev NoiseXXEncCtx.encKeyPair (ctx : NoiseXXEncCtx F S St₁) (p : HandshakeParam F) :=
  encProd (ctx.encK p) (ctx.encK p)
/-- Forward-secrecy view encoding at `p` for `ctx`. -/
abbrev NoiseXXEncCtx.encFS (ctx : NoiseXXEncCtx F S St₁) (p : HandshakeParam F) :=
  encNoiseXXFSView (ctx.encExp p) (ctx.encG p) (ctx.encK p) (ctx.encD p) (ctx.encS p) (ctx.encE p)
/-- Message-2 encoding at `p` for `ctx`. -/
abbrev NoiseXXEncCtx.encM2 (ctx : NoiseXXEncCtx F S St₁) (p : HandshakeParam F) :=
  encNoiseXXMsg2 (ctx.encG p) (ctx.encS p) (ctx.encE p)
/-- Message-3 encoding at `p` for `ctx`. -/
abbrev NoiseXXEncCtx.encM3 (ctx : NoiseXXEncCtx F S St₁) (p : HandshakeParam F) :=
  encNoiseXXMsg3 (ctx.encS p) (ctx.encE p)
/-- Parameter-indexed forward-secrecy view `(1^n, d, view)`. -/
abbrev NoiseXXEncCtx.encFSIn (ctx : NoiseXXEncCtx F S St₁) :=
  encParamInput F
    (fun p => NoiseXXScheme.NoiseXXFSView (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (K p) (D p) (CTStatic p) (CTEmpty p))
    ctx.encFS
/-- Parameter-indexed key-pair input `(1^n, d, (k₁, k₂))`. -/
abbrev NoiseXXEncCtx.encKeyPairIn (ctx : NoiseXXEncCtx F S St₁) :=
  encParamInput F (fun p => K p × K p) ctx.encKeyPair
/-- Parameter-indexed KCI phase-1 input `(1^n, d, (S_i, s_r))`. -/
abbrev NoiseXXEncCtx.encKCIPhase1In (ctx : NoiseXXEncCtx F S St₁) :=
  encParamInput F (fun p => F.Carrier p.groupParameters × ZMod (F.order p.groupParameters))
    (fun p => encProd (ctx.encG p) (ctx.encExp p))
/-- KCI phase-1 output `(eA, st₁)` encoding at `p`. -/
abbrev NoiseXXEncCtx.encKCIPhase1Out (ctx : NoiseXXEncCtx F S St₁) (p : HandshakeParam F) :=
  encProd (ctx.encExp p) (ctx.encSt₁ p)
/-- Parameter-indexed KCI phase-2 input `(1^n, d, (st₁, msg₂))`. -/
abbrev NoiseXXEncCtx.encKCIPhase2In (ctx : NoiseXXEncCtx F S St₁) :=
  encParamInput F
    (fun p => St₁ p × NoiseXXMsg2 (F.Carrier p.groupParameters) (CTStatic p) (CTEmpty p))
    (fun p => encProd (ctx.encSt₁ p) (ctx.encM2 p))
/-- Parameter-indexed group-element oracle query `(1^n, d, dh)`. -/
abbrev NoiseXXEncCtx.encGroupQueryIn (ctx : NoiseXXEncCtx F S St₁) :=
  encParamInput F (fun p => F.Carrier p.groupParameters) ctx.encG
/-- Parameter-indexed chaining-key oracle query `(1^n, d, ck)`. -/
abbrev NoiseXXEncCtx.encKeyQueryIn (ctx : NoiseXXEncCtx F S St₁) := encParamInput F K ctx.encK

/-! #### Private `Noise_XX` dependent helpers -/

private abbrev encTr (p : HandshakeParam F) :=
  encNoiseXXTranscript (ctx.encG p) (ctx.encS p) (ctx.encE p)

private noncomputable def noiseXX4Exps (F : PrimeOrderGroupFamily) (p : HandshakeParam F) :
    ProbComp (NoiseXX4Exps (F.order p.groupParameters)) := do
  let sI ← F.familySampleExp p.secParam p.groupParameters
  let sR ← F.familySampleExp p.secParam p.groupParameters
  let eI ← F.familySampleExp p.secParam p.groupParameters
  let eR ← F.familySampleExp p.secParam p.groupParameters
  return ⟨sI, sR, eI, eR⟩

private noncomputable def noiseXX3Exps (F : PrimeOrderGroupFamily) (p : HandshakeParam F) :
    ProbComp (NoiseXX3Exps (F.order p.groupParameters)) := do
  let sI ← F.familySampleExp p.secParam p.groupParameters
  let sR ← F.familySampleExp p.secParam p.groupParameters
  let eR ← F.familySampleExp p.secParam p.groupParameters
  return ⟨sI, sR, eR⟩

private theorem computable_noiseGenSmul {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {k : ∀ a, ZMod (F.order (p a).groupParameters)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hk : ComputableInPolyTime (fun a => ctx.encExp (p a) (k a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encG (p a) (k a • (S (p a)).g)) enc encBits :=
  (PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul_generator
    (computable_param_desc.comp hp) hk).of_enc_eq fun a => by
    rw [ctx.hGen]; rfl

private theorem isPPTOn_noiseXX4Exps (F : PrimeOrderGroupFamily) :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encNoiseXX4Exps (F.encScalar p.groupParameters) <$> noiseXX4Exps F p) := by
  have hs := F.isPPTOn_familySampleExp computable_param_sec computable_param_desc
  unfold noiseXX4Exps
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind_param ComputableInPolyTime.id' hs fun s1 hsI => ?_
  refine IsPPTOn.dbind_param s1 hs fun s2 hsR => ?_
  refine IsPPTOn.dbind_param (s1.comp s2) hs fun s3 heI => ?_
  refine IsPPTOn.dbind_param (s1.comp (s2.comp s3)) hs fun s4 heR => ?_
  exact ((encProd_mk (hsI.comp (s2.comp (s3.comp s4)))
    (encProd_mk (hsR.comp (s3.comp s4))
      (encProd_mk (heI.comp s4) heR))).of_enc_eq fun _ => rfl).isPPTOn

private theorem isPPTOn_noiseXX3Exps (F : PrimeOrderGroupFamily) :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encNoiseXX3Exps (F.encScalar p.groupParameters) <$> noiseXX3Exps F p) := by
  have hs := F.isPPTOn_familySampleExp computable_param_sec computable_param_desc
  unfold noiseXX3Exps
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind_param ComputableInPolyTime.id' hs fun s1 hsI => ?_
  refine IsPPTOn.dbind_param s1 hs fun s2 hsR => ?_
  refine IsPPTOn.dbind_param (s1.comp s2) hs fun s3 heR => ?_
  exact ((encProd_mk (hsI.comp (s2.comp s3))
    (encProd_mk (hsR.comp s3) heR)).of_enc_eq fun _ => rfl).isPPTOn

private theorem isPPTOn_noiseUnifKK :
    IsPPTOn (encHandshakeParam F) encBits
      (fun p => ctx.encKeyPair p <$> ProbComp.uniform (K p × K p)) := by
  have hPair : IsPPTOn (encHandshakeParam F) encBits (fun p => do
      let a ← $ᵗ K p
      let b ← $ᵗ K p
      return ctx.encKeyPair p (a, b)) := by
    refine IsPPTOn.dbind_param ComputableInPolyTime.id' ctx.hUnifK fun s1 ha => ?_
    refine IsPPTOn.dbind_param s1 ctx.hUnifK fun s2 hb => ?_
    exact (encProd_mk (ha.comp s2) hb).isPPTOn
  refine hPair.congr fun p => ?_
  simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform]
  rw [← PMF.uniformOfFintype_prod]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem computable_noise4Exps_fields {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {e : ∀ a, NoiseXX4Exps (F.order (p a).groupParameters)}
    (h : ComputableInPolyTime (fun a => encNoiseXX4Exps (ctx.encExp (p a)) (e a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encExp (p a) (e a).sI) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encExp (p a) (e a).sR) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encExp (p a) (e a).eI) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encExp (p a) (e a).eR) enc encBits := by
  have h1 := encProd_fst (h.of_enc_eq fun _ => rfl)
  have hr1 := encProd_snd (h.of_enc_eq fun _ => rfl)
  exact ⟨h1, encProd_fst hr1, encProd_fst (encProd_snd hr1),
    encProd_snd (encProd_snd hr1)⟩

private theorem computable_noise3Exps_fields {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {e : ∀ a, NoiseXX3Exps (F.order (p a).groupParameters)}
    (h : ComputableInPolyTime (fun a => encNoiseXX3Exps (ctx.encExp (p a)) (e a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encExp (p a) (e a).sI) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encExp (p a) (e a).sR) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encExp (p a) (e a).eR) enc encBits := by
  have h1 := encProd_fst (h.of_enc_eq fun _ => rfl)
  have hr1 := encProd_snd (h.of_enc_eq fun _ => rfl)
  exact ⟨h1, encProd_fst hr1, encProd_snd hr1⟩

private theorem computable_noiseAEADStep {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {kS kE : ∀ a, K (p a)} {s : ∀ a, ZMod (F.order (p a).groupParameters)}
    {hIn : ∀ a, D (p a)} (nonce : ℕ)
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hkS : ComputableInPolyTime (fun a => ctx.encK (p a) (kS a)) enc encBits)
    (hs : ComputableInPolyTime (fun a => ctx.encExp (p a) (s a)) enc encBits)
    (hhIn : ComputableInPolyTime (fun a => ctx.encD (p a) (hIn a)) enc encBits)
    (hkE : ComputableInPolyTime (fun a => ctx.encK (p a) (kE a)) enc encBits) :
    let ctS a := (S (p a)).aeadStatic.encrypt (kS a) (s a • (S (p a)).g) (hIn a) nonce
    let hMid a := (S (p a)).mixHashOp (hIn a) ((S (p a)).encodeCTStatic (ctS a))
    let ctE a := (S (p a)).aeadEmpty.encrypt (kE a) () (hMid a) 0
    let hOut a := (S (p a)).mixHashOp (hMid a) ((S (p a)).encodeCTEmpty (ctE a))
    ComputableInPolyTime (fun a => ctx.encS (p a) (ctS a)) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encE (p a) (ctE a)) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encD (p a) (hOut a)) enc encBits := by
  have hctS := ctx.hEncStatic.comp (computable_encParamInput_mk hp
    (encProd_mk hkS (encProd_mk (computable_noiseGenSmul ctx hp hs)
      (encProd_mk hhIn (ComputableInPolyTime.const (encNat nonce))))))
  have hMid := ctx.hMixHashS.comp (computable_encParamInput_mk hp (encProd_mk hhIn hctS))
  have hctE := ctx.hEncEmpty.comp (computable_encParamInput_mk hp
    (encProd_mk hkE
      (encProd_mk hMid (ComputableInPolyTime.const (encNat 0)))))
  have hOut := ctx.hMixHashE.comp (computable_encParamInput_mk hp (encProd_mk hMid hctE))
  exact ⟨hctS, hctE, hOut⟩

private theorem computable_noiseBuildFromSE {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {sI sR : ∀ a, ZMod (F.order (p a).groupParameters)}
    {eIPub eRPub : ∀ a, F.Carrier (p a).groupParameters}
    {kEE kES ckSE kSE : ∀ a, K (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hsI : ComputableInPolyTime (fun a => ctx.encExp (p a) (sI a)) enc encBits)
    (hsR : ComputableInPolyTime (fun a => ctx.encExp (p a) (sR a)) enc encBits)
    (heI : ComputableInPolyTime (fun a => ctx.encG (p a) (eIPub a)) enc encBits)
    (heR : ComputableInPolyTime (fun a => ctx.encG (p a) (eRPub a)) enc encBits)
    (hkEE : ComputableInPolyTime (fun a => ctx.encK (p a) (kEE a)) enc encBits)
    (hkES : ComputableInPolyTime (fun a => ctx.encK (p a) (kES a)) enc encBits)
    (hckSE : ComputableInPolyTime (fun a => ctx.encK (p a) (ckSE a)) enc encBits)
    (hkSE : ComputableInPolyTime (fun a => ctx.encK (p a) (kSE a)) enc encBits) :
    ComputableInPolyTime (fun a =>
      encProd (encTr ctx (p a)) (encProd (ctx.encD (p a)) (ctx.encKeyPair (p a)))
        ((S (p a)).buildFromSE (sI a) (sR a) (eIPub a) (eRPub a) (kEE a) (kES a) (ckSE a) (kSE a)))
      enc encBits := by
  have h₁ := ctx.hMixHashG.comp (computable_encParamInput_mk hp
    (encProd_mk (ctx.hInitHash.comp hp) heI))
  have h₂ := ctx.hMixHashG.comp (computable_encParamInput_mk hp (encProd_mk h₁ heR))
  obtain ⟨hctSR, hctP₂, h₆⟩ := computable_noiseAEADStep ctx 0 hp hkEE hsR h₂ hkES
  obtain ⟨hctSI, hctP₃, h₉⟩ := computable_noiseAEADStep ctx 1 hp hkES hsI h₆ hkSE
  have hkeys := ctx.hSplitOp.comp (computable_encParamInput_mk hp hckSE)
  have htr := (encProd_mk heI (encProd_mk
    (encProd_mk heR (encProd_mk hctSR hctP₂))
    (encProd_mk hctSI hctP₃))).of_enc_eq fun _ => rfl
  exact (encProd_mk htr (encProd_mk h₉ hkeys)).of_enc_eq fun _ => rfl

private theorem computable_noiseBuildFromES {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {sI sR : ∀ a, ZMod (F.order (p a).groupParameters)}
    {eIPub eRPub : ∀ a, F.Carrier (p a).groupParameters}
    {kEE ckES kES : ∀ a, K (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hsI : ComputableInPolyTime (fun a => ctx.encExp (p a) (sI a)) enc encBits)
    (hsR : ComputableInPolyTime (fun a => ctx.encExp (p a) (sR a)) enc encBits)
    (heI : ComputableInPolyTime (fun a => ctx.encG (p a) (eIPub a)) enc encBits)
    (heR : ComputableInPolyTime (fun a => ctx.encG (p a) (eRPub a)) enc encBits)
    (hkEE : ComputableInPolyTime (fun a => ctx.encK (p a) (kEE a)) enc encBits)
    (hckES : ComputableInPolyTime (fun a => ctx.encK (p a) (ckES a)) enc encBits)
    (hkES : ComputableInPolyTime (fun a => ctx.encK (p a) (kES a)) enc encBits) :
    ComputableInPolyTime (fun a =>
      encProd (encTr ctx (p a)) (encProd (ctx.encD (p a)) (ctx.encKeyPair (p a)))
        ((S (p a)).buildFromES (sI a) (sR a) (eIPub a) (eRPub a) (kEE a) (ckES a) (kES a)))
      enc encBits := by
  have hse := ctx.hHkdf2.comp (computable_encParamInput_mk hp
    (encProd_mk hckES (PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul
      (computable_param_desc.comp hp) hsI heR)))
  exact (computable_noiseBuildFromSE ctx hp hsI hsR heI heR hkEE hkES
    (encProd_fst hse) (encProd_snd hse)).of_enc_eq fun _ => rfl

private theorem computable_noiseBuildFromEE {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {sI sR : ∀ a, ZMod (F.order (p a).groupParameters)}
    {eIPub eRPub : ∀ a, F.Carrier (p a).groupParameters}
    {ckEE kEE : ∀ a, K (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hsI : ComputableInPolyTime (fun a => ctx.encExp (p a) (sI a)) enc encBits)
    (hsR : ComputableInPolyTime (fun a => ctx.encExp (p a) (sR a)) enc encBits)
    (heI : ComputableInPolyTime (fun a => ctx.encG (p a) (eIPub a)) enc encBits)
    (heR : ComputableInPolyTime (fun a => ctx.encG (p a) (eRPub a)) enc encBits)
    (hckEE : ComputableInPolyTime (fun a => ctx.encK (p a) (ckEE a)) enc encBits)
    (hkEE : ComputableInPolyTime (fun a => ctx.encK (p a) (kEE a)) enc encBits) :
    ComputableInPolyTime (fun a =>
      encProd (encTr ctx (p a)) (encProd (ctx.encD (p a)) (ctx.encKeyPair (p a)))
        ((S (p a)).buildFromEE (sI a) (sR a) (eIPub a) (eRPub a) (ckEE a) (kEE a)))
      enc encBits := by
  have hes := ctx.hHkdf2.comp (computable_encParamInput_mk hp
    (encProd_mk hckEE (PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul
      (computable_param_desc.comp hp) hsR heI)))
  exact (computable_noiseBuildFromES ctx hp hsI hsR heI heR hkEE
    (encProd_fst hes) (encProd_snd hes)).of_enc_eq fun _ => rfl

private theorem computable_resp1FromScalar {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {sR eA : ∀ a, ZMod (F.order (p a).groupParameters)}
    {eRPub : ∀ a, F.Carrier (p a).groupParameters}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hsR : ComputableInPolyTime (fun a => ctx.encExp (p a) (sR a)) enc encBits)
    (heA : ComputableInPolyTime (fun a => ctx.encExp (p a) (eA a)) enc encBits)
    (heR : ComputableInPolyTime (fun a => ctx.encG (p a) (eRPub a)) enc encBits) :
    ComputableInPolyTime (fun a =>
      encProd (ctx.encM2 (p a))
        (encProd (encNoiseSymmetricState (ctx.encK (p a)) (ctx.encD (p a))) (ctx.encK (p a)))
        ((S (p a)).resp1FromScalar (sR a) (eA a) (eRPub a))) enc encBits := by
  have heAPub := computable_noiseGenSmul ctx hp heA
  have h₁ := ctx.hMixHashG.comp (computable_encParamInput_mk hp
    (encProd_mk (ctx.hInitHash.comp hp) heAPub))
  have h₂ := ctx.hMixHashG.comp (computable_encParamInput_mk hp (encProd_mk h₁ heR))
  have hee := ctx.hHkdf2.comp (computable_encParamInput_mk hp
    (encProd_mk (ctx.hInitChainingKey.comp hp)
      (PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul
        (computable_param_desc.comp hp) heA heR)))
  have hes := ctx.hHkdf2.comp (computable_encParamInput_mk hp
    (encProd_mk (encProd_fst hee)
      (PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul
        (computable_param_desc.comp hp) hsR heAPub)))
  obtain ⟨hctSR, hctP₂, h₆⟩ :=
    computable_noiseAEADStep ctx 0 hp (encProd_snd hee) hsR h₂ (encProd_snd hes)
  have hm2 := (encProd_mk heR (encProd_mk hctSR hctP₂)).of_enc_eq fun _ => rfl
  have hst := (encProd_mk (encProd_fst hes) h₆).of_enc_eq fun _ => rfl
  exact (encProd_mk hm2
    (encProd_mk hst (encProd_snd hes))).of_enc_eq fun _ => rfl

private theorem computable_noiseStaticDecMatch [∀ d, DecidableEq (F.Carrier d)]
    {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {kES : ∀ a, K (p a)} {ctS : ∀ a, CTStatic (p a)} {h6 : ∀ a, D (p a)}
    {sIPub : ∀ a, F.Carrier (p a).groupParameters}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hkES : ComputableInPolyTime (fun a => ctx.encK (p a) (kES a)) enc encBits)
    (hctS : ComputableInPolyTime (fun a => ctx.encS (p a) (ctS a)) enc encBits)
    (hh6 : ComputableInPolyTime (fun a => ctx.encD (p a) (h6 a)) enc encBits)
    (hsI : ComputableInPolyTime (fun a => ctx.encG (p a) (sIPub a)) enc encBits) :
    ComputableInPolyTime (fun a =>
      decide ((S (p a)).aeadStatic.decrypt (kES a) (ctS a) (h6 a) 1 = some (sIPub a)))
      enc encBool :=
  decide_eq_of_enc
    (ctx.hDecStatic.comp (computable_encParamInput_mk hp
      (encProd_mk hkES (encProd_mk hctS
        (encProd_mk hh6 (ComputableInPolyTime.const (encNat 1)))))))
    (encSilentOption_some hsI)

private theorem computable_noiseFSView {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {sI sR : ∀ a, ZMod (F.order (p a).groupParameters)}
    {tr : ∀ a, NoiseXXTranscript (F.Carrier (p a).groupParameters)
      (CTStatic (p a)) (CTEmpty (p a))}
    {h : ∀ a, D (p a)} {keys : ∀ a, K (p a) × K (p a)}
    (hsI : ComputableInPolyTime (fun a => ctx.encExp (p a) (sI a)) enc encBits)
    (hsR : ComputableInPolyTime (fun a => ctx.encExp (p a) (sR a)) enc encBits)
    (htr : ComputableInPolyTime (fun a => encTr ctx (p a) (tr a)) enc encBits)
    (hh : ComputableInPolyTime (fun a => ctx.encD (p a) (h a)) enc encBits)
    (hkeys : ComputableInPolyTime (fun a => ctx.encKeyPair (p a) (keys a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encFS (p a) ⟨sI a, sR a, tr a, h a, keys a⟩) enc encBits :=
  (encProd_mk hsI (encProd_mk hsR
    (encProd_mk htr (encProd_mk hh hkeys)))).of_enc_eq fun _ => rfl

private theorem isPPTOn_noiseFinishFS {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {sI sR : ∀ a, ZMod (F.order (p a).groupParameters)}
    {built : ∀ a, NoiseXXTranscript (F.Carrier (p a).groupParameters)
      (CTStatic (p a)) (CTEmpty (p a)) × D (p a) × K (p a) × K (p a)}
    (A : ∀ p, NoiseXXScheme.NoiseXXFSAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (K p) (D p) (CTStatic p) (CTEmpty p))
    (hA : IsPPTOn ctx.encFSIn encBool (fun x => A x.param x.val))
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hsI : ComputableInPolyTime (fun a => ctx.encExp (p a) (sI a)) enc encBits)
    (hsR : ComputableInPolyTime (fun a => ctx.encExp (p a) (sR a)) enc encBits)
    (hbuilt : ComputableInPolyTime (fun a =>
      encProd (encTr ctx (p a)) (encProd (ctx.encD (p a)) (ctx.encKeyPair (p a))) (built a))
      enc encBits) (ideal : Bool) :
    IsPPTOn enc encBool (fun a =>
      let (tr, h, keys) := built a
      if ideal then ($ᵗ (K (p a) × K (p a))) >>= fun kRand => A (p a) ⟨sI a, sR a, tr, h, kRand⟩
      else A (p a) ⟨sI a, sR a, tr, h, keys⟩) := by
  have htr := encProd_fst hbuilt
  have hh := encProd_fst (encProd_snd hbuilt)
  have hkeys := encProd_snd (encProd_snd hbuilt)
  cases ideal with
  | false =>
    exact hA.preprocess (computable_encParamInput_mk hp
      (computable_noiseFSView ctx hsI hsR htr hh hkeys))
  | true =>
    refine IsPPTOn.dbind_param hp (isPPTOn_noiseUnifKK ctx) fun s1 hkRand => ?_
    exact hA.preprocess (computable_encParamInput_mk (hp.comp s1)
      (computable_noiseFSView ctx (hsI.comp s1) (hsR.comp s1) (htr.comp s1) (hh.comp s1) hkRand))

/-- **Uniform `(1^n, d)` strict-PPT DDH certificate for `noiseXXFSToDDH`** (both real and ideal
branches), directly discharging `PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`. -/
theorem isPPT_noiseXXFSToDDH
    (A : ∀ p, NoiseXXScheme.NoiseXXFSAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (K p) (D p) (CTStatic p) (CTEmpty p))
    (hA : IsPPTOn ctx.encFSIn encBool (fun x => A x.param x.val)) (ideal : Bool) :
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT (fun n d X Y Z =>
      (S ⟨n, d⟩).noiseXXFSToDDH (F.familySampleExp n d) (A ⟨n, d⟩) ideal X Y Z) := by
  change IsPPTOn F.encDDHInput encBool fun x =>
    (S ⟨x.secParam, x.groupParameters⟩).noiseXXFSToDDH
      (F.familySampleExp x.secParam x.groupParameters) (A ⟨x.secParam, x.groupParameters⟩)
      ideal x.leftPublic x.rightPublic x.candidateShared
  have hp0 := computable_ddhInput_param F
  have hs := F.isPPTOn_familySampleExp computable_param_sec computable_param_desc
  unfold NoiseXXScheme.noiseXXFSToDDH
  refine IsPPTOn.dbind_param hp0 hs fun s1 hsI => ?_
  refine IsPPTOn.dbind_param (hp0.comp s1) hs fun s2 hsR => ?_
  have hddh := s1.comp s2
  have hp := hp0.comp hddh
  have hX := F.encDDHInput_leftPublic_polyTime hddh
  have hY := F.encDDHInput_rightPublic_polyTime hddh
  have hZ := F.encDDHInput_candidateShared_polyTime hddh
  have hee := ctx.hHkdf2.comp (computable_encParamInput_mk hp
    (encProd_mk (ctx.hInitChainingKey.comp hp) hZ))
  exact isPPTOn_noiseFinishFS ctx A hA hp (hsI.comp s2) hsR
    (computable_noiseBuildFromEE ctx hp (hsI.comp s2) hsR hX hY
      (encProd_fst hee) (encProd_snd hee)) ideal

/-- **Uniform `(1^n, d)` strict-PPT certificate for `noiseXXFSToEeKDF`** (both real and ideal
branches). -/
theorem isPPTOn_noiseXXFSToEeKDF
    (A : ∀ p, NoiseXXScheme.NoiseXXFSAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (K p) (D p) (CTStatic p) (CTEmpty p))
    (hA : IsPPTOn ctx.encFSIn encBool (fun x => A x.param x.val)) (ideal : Bool) :
    IsPPTOn ctx.encKeyPairIn encBool (fun x =>
      (S x.param).noiseXXFSToEeKDF
        (F.familySampleExp x.param.secParam x.param.groupParameters) (A x.param) ideal x.val) := by
  have hProg : IsPPTOn ctx.encKeyPairIn encBool (fun x => do
      let e ← noiseXX4Exps F x.param
      let (tr, h, keys) := (S x.param).buildFromEE e.sI e.sR
        (e.eI • (S x.param).g) (e.eR • (S x.param).g) x.val.1 x.val.2
      if ideal then
        ($ᵗ (K x.param × K x.param)) >>= fun kRand => A x.param ⟨e.sI, e.sR, tr, h, kRand⟩
      else A x.param ⟨e.sI, e.sR, tr, h, keys⟩) := by
    refine IsPPTOn.dbind_param sparam (isPPTOn_noiseXX4Exps F) fun s1 hexps => ?_
    have hp := (sparam (F := F) (encV := ctx.encKeyPair)).comp s1
    have hv := (computable_paramInput_val (F := F) (encV := ctx.encKeyPair)).comp s1
    obtain ⟨hsI, hsR, heI, heR⟩ := computable_noise4Exps_fields ctx hexps
    exact isPPTOn_noiseFinishFS ctx A hA hp hsI hsR
      (computable_noiseBuildFromEE ctx hp hsI hsR
        (computable_noiseGenSmul ctx hp heI) (computable_noiseGenSmul ctx hp heR)
        (encProd_fst hv) (encProd_snd hv)) ideal
  refine hProg.congr fun _ => ?_
  simp only [NoiseXXScheme.noiseXXFSToEeKDF, noiseXX4Exps, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `noiseXXFSToEsPRF`** (both real and
ideal branches) via `Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_noiseXXFSToEsPRF
    (A : ∀ p, NoiseXXScheme.NoiseXXFSAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (K p) (D p) (CTStatic p) (CTEmpty p))
    (hA : IsPPTOn ctx.encFSIn encBool (fun x => A x.param x.val)) (ideal : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op (F.Carrier p.groupParameters) fun _ => K p × K p)
    (hEncQ : ComputableInPolyTime (fun x => (c x.param).encodeQuery x.val)
      ctx.encGroupQueryIn (encProd opEncoding encBits))
    (decKK : ∀ p, List Bool → K p × K p)
    (hDecKK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encKeyPair x.1 (decKK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun p =>
      (c p).toWord (fun _ => maxReply p) (fun _ => decKK p)
        ((S p).noiseXXFSToEsPRF (F.familySampleExp p.secParam p.groupParameters) (A p) ideal)) := by
  have hQ := isOraclePPTOn_queryWord_family c hEncQ decKK hDecKK maxReply hMaxReply
  have hProg : IsOraclePPTOn (encHandshakeParam F) encBool (fun p => do
      let e ← ProbOracleComp.sample (noiseXX4Exps F p)
      let kEE ← ProbOracleComp.sample ($ᵗ K p)
      let (ckES, kES) ← (c p).queryWord (fun _ => maxReply p) (fun _ => decKK p)
        (e.sR • (e.eI • (S p).g))
      let (tr, h, keys) := (S p).buildFromES e.sI e.sR (e.eI • (S p).g) (e.eR • (S p).g)
        kEE ckES kES
      ProbOracleComp.sample
        (if ideal then ($ᵗ (K p × K p)) >>= fun kRand => A p ⟨e.sI, e.sR, tr, h, kRand⟩
         else A p ⟨e.sI, e.sR, tr, h, keys⟩)) := by
    refine IsOraclePPTOn.dsample_param ComputableInPolyTime.id' (isPPTOn_noiseXX4Exps F)
      fun s1 hexps => ?_
    refine IsOraclePPTOn.dsample_param s1 ctx.hUnifK fun s2 hkEE => ?_
    have hp1 := s1.comp s2
    obtain ⟨_, hsR1, heI1, _⟩ := computable_noise4Exps_fields ctx (hexps.comp s2)
    refine IsOraclePPTOn.dbind (hQ.preprocess (computable_encParamInput_mk hp1
      (PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul
        (computable_param_desc.comp hp1) hsR1
        (computable_noiseGenSmul ctx hp1 heI1)))) fun s3 hes => ?_
    have hp2 := hp1.comp s3
    obtain ⟨hsI, hsR, heI, heR⟩ := computable_noise4Exps_fields ctx (hexps.comp (s2.comp s3))
    exact (isPPTOn_noiseFinishFS ctx A hA hp2 hsI hsR
      (computable_noiseBuildFromES ctx hp2 hsI hsR
        (computable_noiseGenSmul ctx hp2 heI) (computable_noiseGenSmul ctx hp2 heR)
        (hkEE.comp s3) (encProd_fst hes)
        (encProd_snd hes)) ideal).isOraclePPTOn
  refine hProg.congr fun p State oracle s => ?_
  cases ideal <;>
    simp only [NoiseXXScheme.noiseXXFSToEsPRF, noiseXX4Exps, Bool.false_eq_true, ↓reduceIte,
      OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query,
      ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind]

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `noiseXXFSToSePRF`** (both real and
ideal branches) via `Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_noiseXXFSToSePRF
    (A : ∀ p, NoiseXXScheme.NoiseXXFSAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (K p) (D p) (CTStatic p) (CTEmpty p))
    (hA : IsPPTOn ctx.encFSIn encBool (fun x => A x.param x.val)) (ideal : Bool)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op (F.Carrier p.groupParameters) fun _ => K p × K p)
    (hEncQ : ComputableInPolyTime (fun x => (c x.param).encodeQuery x.val)
      ctx.encGroupQueryIn (encProd opEncoding encBits))
    (decKK : ∀ p, List Bool → K p × K p)
    (hDecKK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encKeyPair x.1 (decKK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun p =>
      (c p).toWord (fun _ => maxReply p) (fun _ => decKK p)
        ((S p).noiseXXFSToSePRF (F.familySampleExp p.secParam p.groupParameters) (A p) ideal)) := by
  have hQ := isOraclePPTOn_queryWord_family c hEncQ decKK hDecKK maxReply hMaxReply
  have hProg : IsOraclePPTOn (encHandshakeParam F) encBool (fun p => do
      let e ← ProbOracleComp.sample (noiseXX4Exps F p)
      let kEE ← ProbOracleComp.sample ($ᵗ K p)
      let kES ← ProbOracleComp.sample ($ᵗ K p)
      let (ckSE, kSE) ← (c p).queryWord (fun _ => maxReply p) (fun _ => decKK p)
        (e.sI • (e.eR • (S p).g))
      let (tr, h, keys) := (S p).buildFromSE e.sI e.sR (e.eI • (S p).g) (e.eR • (S p).g)
        kEE kES ckSE kSE
      ProbOracleComp.sample
        (if ideal then ($ᵗ (K p × K p)) >>= fun kRand => A p ⟨e.sI, e.sR, tr, h, kRand⟩
         else A p ⟨e.sI, e.sR, tr, h, keys⟩)) := by
    refine IsOraclePPTOn.dsample_param ComputableInPolyTime.id' (isPPTOn_noiseXX4Exps F)
      fun s1 hexps => ?_
    refine IsOraclePPTOn.dsample_param s1 ctx.hUnifK fun s2 hkEE => ?_
    refine IsOraclePPTOn.dsample_param (s1.comp s2) ctx.hUnifK fun s3 hkES => ?_
    have hp1 := s1.comp (s2.comp s3)
    obtain ⟨hsI1, _, _, heR1⟩ := computable_noise4Exps_fields ctx (hexps.comp (s2.comp s3))
    refine IsOraclePPTOn.dbind (hQ.preprocess (computable_encParamInput_mk hp1
      (PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul
        (computable_param_desc.comp hp1) hsI1
        (computable_noiseGenSmul ctx hp1 heR1)))) fun s4 hse => ?_
    have hp2 := hp1.comp s4
    obtain ⟨hsI, hsR, heI, heR⟩ :=
      computable_noise4Exps_fields ctx (hexps.comp (s2.comp (s3.comp s4)))
    exact (isPPTOn_noiseFinishFS ctx A hA hp2 hsI hsR
      (computable_noiseBuildFromSE ctx hp2 hsI hsR
        (computable_noiseGenSmul ctx hp2 heI) (computable_noiseGenSmul ctx hp2 heR)
        (hkEE.comp (s3.comp s4)) (hkES.comp s4) (encProd_fst hse)
        (encProd_snd hse)) ideal).isOraclePPTOn
  refine hProg.congr fun p State oracle s => ?_
  cases ideal <;>
    simp only [NoiseXXScheme.noiseXXFSToSePRF, noiseXX4Exps, Bool.false_eq_true, ↓reduceIte,
      OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query,
      ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind]

/-- **Uniform `(1^n, d)` strict-PPT certificate for `noiseXXFSToSplitKDF`**. -/
theorem isPPTOn_noiseXXFSToSplitKDF
    (A : ∀ p, NoiseXXScheme.NoiseXXFSAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (K p) (D p) (CTStatic p) (CTEmpty p))
    (hA : IsPPTOn ctx.encFSIn encBool (fun x => A x.param x.val)) :
    IsPPTOn ctx.encKeyPairIn encBool (fun x =>
      (S x.param).noiseXXFSToSplitKDF
        (F.familySampleExp x.param.secParam x.param.groupParameters) (A x.param) x.val) := by
  have hProg : IsPPTOn ctx.encKeyPairIn encBool (fun x => do
      let e ← noiseXX4Exps F x.param
      let kEE ← $ᵗ K x.param
      let kES ← $ᵗ K x.param
      let kSE ← $ᵗ K x.param
      let (tr, h, _) := (S x.param).buildFromSE e.sI e.sR
        (e.eI • (S x.param).g) (e.eR • (S x.param).g) kEE kES (S x.param).initChainingKey kSE
      A x.param ⟨e.sI, e.sR, tr, h, x.val⟩) := by
    have hp0 := sparam (F := F) (encV := ctx.encKeyPair)
    have hv0 := computable_paramInput_val (F := F) (encV := ctx.encKeyPair)
    refine IsPPTOn.dbind_param hp0 (isPPTOn_noiseXX4Exps F) fun s1 hexps => ?_
    refine IsPPTOn.dbind_param (hp0.comp s1) ctx.hUnifK fun s2 hkEE => ?_
    refine IsPPTOn.dbind_param (hp0.comp (s1.comp s2)) ctx.hUnifK fun s3 hkES => ?_
    refine IsPPTOn.dbind_param (hp0.comp (s1.comp (s2.comp s3))) ctx.hUnifK fun s4 hkSE => ?_
    have hbase := s1.comp (s2.comp (s3.comp s4))
    have hp := hp0.comp hbase
    obtain ⟨hsI, hsR, heI, heR⟩ :=
      computable_noise4Exps_fields ctx (hexps.comp (s2.comp (s3.comp s4)))
    have hbuilt := computable_noiseBuildFromSE ctx hp hsI hsR
      (computable_noiseGenSmul ctx hp heI) (computable_noiseGenSmul ctx hp heR)
      (hkEE.comp (s3.comp s4)) (hkES.comp s4) (ctx.hInitChainingKey.comp hp) hkSE
    have hview := computable_noiseFSView ctx hsI hsR (encProd_fst hbuilt)
      (encProd_fst (encProd_snd hbuilt)) (hv0.comp hbase)
    exact hA.preprocess (computable_encParamInput_mk hp hview)
  refine hProg.congr fun _ => ?_
  simp only [NoiseXXScheme.noiseXXFSToSplitKDF, noiseXX4Exps, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- **Uniform `(1^n, d)` strict-PPT DDH certificate for `noiseXXKCIToDDH`**, directly discharging
`PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`. -/
theorem isPPT_noiseXXKCIToDDH [∀ d, DecidableEq (F.Carrier d)]
    (A : ∀ p, NoiseXXScheme.NoiseXXKCIAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (CTStatic p) (CTEmpty p) (St₁ p))
    (hP1 : IsPPTOn ctx.encKCIPhase1In encBits
      (fun x => let (sI, sR) := x.val; ctx.encKCIPhase1Out x.param <$> (A x.param).phase1 sI sR))
    (hP2 : IsPPTOn ctx.encKCIPhase2In encBits
      (fun x => let (st₁, m₂) := x.val; ctx.encM3 x.param <$> (A x.param).phase2 st₁ m₂)) :
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT
      (fun n d X Y Z => (S ⟨n, d⟩).noiseXXKCIToDDH (F.familySampleExp n d) (A ⟨n, d⟩) X Y Z) := by
  change IsPPTOn F.encDDHInput encBool fun x =>
    (S ⟨x.secParam, x.groupParameters⟩).noiseXXKCIToDDH
      (F.familySampleExp x.secParam x.groupParameters) (A ⟨x.secParam, x.groupParameters⟩)
      x.leftPublic x.rightPublic x.candidateShared
  have hProg : IsPPTOn F.encDDHInput encBool fun x => do
      let p : HandshakeParam F := ⟨x.secParam, x.groupParameters⟩
      let sR ← F.familySampleExp x.secParam x.groupParameters
      let (eA, st₁) ← (A p).phase1 x.leftPublic sR
      let (msg₂, st₆, kES) := (S p).resp1FromScalar sR eA x.rightPublic
      let msg₃ ← (A p).phase2 st₁ msg₂
      let st₇ := (S p).mixHash st₆ ((S p).encodeCTStatic msg₃.encStatic)
      let (_, kSE) := (S p).mixKey st₇ x.candidateShared
      return decide ((S p).aeadStatic.decrypt kES msg₃.encStatic st₆.handshakeHash 1 =
          some x.leftPublic) &&
        ((S p).aeadEmpty.decrypt kSE msg₃.encPayload st₇.handshakeHash 0).isSome := by
    have hp0 := computable_ddhInput_param F
    have hs := F.isPPTOn_familySampleExp computable_param_sec computable_param_desc
    refine IsPPTOn.dbind_param hp0 hs fun s1 hsR1 => ?_
    have hp1 := hp0.comp s1
    refine IsPPTOn.dbind (hP1.preprocess (computable_encParamInput_mk hp1
      (encProd_mk (F.encDDHInput_leftPublic_polyTime s1) hsR1))) fun s2 hv2 => ?_
    have hp2 := hp1.comp s2
    have hresp2 := computable_resp1FromScalar ctx hp2 (hsR1.comp s2)
      (encProd_fst hv2) (F.encDDHInput_rightPublic_polyTime (s1.comp s2))
    refine IsPPTOn.dbind (hP2.preprocess (computable_encParamInput_mk hp2
      (encProd_mk (encProd_snd hv2) (encProd_fst hresp2))))
      fun s3 hm3 => ?_
    have hddh := s1.comp (s2.comp s3)
    have hp3 := hp0.comp hddh
    have hresp3 := hresp2.comp s3
    have hst₆ := encProd_fst (encProd_snd hresp3)
    have hck₆ := encProd_fst (hst₆.of_enc_eq fun _ => rfl)
    have hh₆ := encProd_snd (hst₆.of_enc_eq fun _ => rfl)
    have hctS := encProd_fst (hm3.of_enc_eq fun _ => rfl)
    have hctE := encProd_snd (hm3.of_enc_eq fun _ => rfl)
    have hmatch := computable_noiseStaticDecMatch ctx hp3
      (encProd_snd (encProd_snd hresp3)) hctS hh₆
      (F.encDDHInput_leftPublic_polyTime hddh)
    have hh₇ := ctx.hMixHashS.comp
      (computable_encParamInput_mk hp3 (encProd_mk hh₆ hctS))
    have hkSE := encProd_snd (ctx.hHkdf2.comp (computable_encParamInput_mk hp3
      (encProd_mk hck₆ (F.encDDHInput_candidateShared_polyTime hddh))))
    have hdecE := ctx.hDecEmpty.comp (computable_encParamInput_mk hp3
      (encProd_mk hkSE (encProd_mk hctE
        (encProd_mk hh₇ (ComputableInPolyTime.const (encNat 0))))))
    exact ((ComputableInPolyTime.bool_and' hmatch hdecE).of_enc_eq fun _ => rfl).isPPTOn
  refine hProg.congr fun x => ?_
  simp only [NoiseXXScheme.noiseXXKCIToDDH, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
    congrArg (PMF.bind _) (funext fun msg₃ => ?_)))
  cases (S ⟨x.secParam, x.groupParameters⟩).aeadStatic.decrypt _ msg₃.encStatic _ 1 with
  | none => simp only [reduceCtorEq, decide_false, Bool.false_and]
  | some sIPub =>
    by_cases h : sIPub = x.leftPublic
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, decide_true, Bool.true_and]
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, Option.some.injEq, decide_false,
        Bool.false_and]

private noncomputable def noiseXXKCIPrefix
    (S : ∀ p : HandshakeParam F,
      NoiseXXScheme (F.Carrier p.groupParameters) (F.order p.groupParameters)
        (K p) (D p) (CTStatic p) (CTEmpty p))
    (A : ∀ p, NoiseXXScheme.NoiseXXKCIAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (CTStatic p) (CTEmpty p) (St₁ p))
    (p : HandshakeParam F) :
    ProbComp (ZMod (F.order p.groupParameters) ×
      NoiseSymmetricState (K p) (D p) × K p × NoiseXXMsg3 (CTStatic p) (CTEmpty p)) := do
  let e ← noiseXX3Exps F p
  let (eA, st₁) ← (A p).phase1 (e.sI • (S p).g) e.sR
  let (msg₂, st₆, kES) := (S p).resp1FromScalar e.sR eA (e.eR • (S p).g)
  let msg₃ ← (A p).phase2 st₁ msg₂
  return (e.sI, st₆, kES, msg₃)

private theorem isPPTOn_noiseXXKCIPrefix
    (A : ∀ p, NoiseXXScheme.NoiseXXKCIAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (CTStatic p) (CTEmpty p) (St₁ p))
    (hP1 : IsPPTOn ctx.encKCIPhase1In encBits
      (fun x => let (sI, sR) := x.val; ctx.encKCIPhase1Out x.param <$> (A x.param).phase1 sI sR))
    (hP2 : IsPPTOn ctx.encKCIPhase2In encBits
      (fun x => let (st₁, m₂) := x.val; ctx.encM3 x.param <$> (A x.param).phase2 st₁ m₂)) :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encProd (ctx.encExp p) (encProd (encNoiseSymmetricState (ctx.encK p) (ctx.encD p))
        (encProd (ctx.encK p) (ctx.encM3 p))) <$> noiseXXKCIPrefix S A p) := by
  unfold noiseXXKCIPrefix
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind_param ComputableInPolyTime.id' (isPPTOn_noiseXX3Exps F) fun s1 hexps => ?_
  obtain ⟨hsI1, hsR1, heR1⟩ := computable_noise3Exps_fields ctx hexps
  refine IsPPTOn.dbind (hP1.preprocess (computable_encParamInput_mk s1
    (encProd_mk (computable_noiseGenSmul ctx s1 hsI1) hsR1))) fun s2 hv2 => ?_
  have hp2 := s1.comp s2
  have hresp2 := computable_resp1FromScalar ctx hp2 (hsR1.comp s2)
    (encProd_fst hv2) (computable_noiseGenSmul ctx hp2 (heR1.comp s2))
  refine IsPPTOn.dbind (hP2.preprocess (computable_encParamInput_mk hp2
    (encProd_mk (encProd_snd hv2) (encProd_fst hresp2))))
    fun s3 hm3 => ?_
  have hr3 := encProd_snd (hresp2.comp s3)
  exact (encProd_mk (hsI1.comp (s2.comp s3)) (encProd_mk
    (encProd_fst hr3) (encProd_mk (encProd_snd hr3) hm3))).isPPTOn

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `noiseXXKCIToDualPRF`** via
`Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_noiseXXKCIToDualPRF [∀ d, DecidableEq (F.Carrier d)]
    (A : ∀ p, NoiseXXScheme.NoiseXXKCIAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (CTStatic p) (CTEmpty p) (St₁ p))
    (hP1 : IsPPTOn ctx.encKCIPhase1In encBits
      (fun x => let (sI, sR) := x.val; ctx.encKCIPhase1Out x.param <$> (A x.param).phase1 sI sR))
    (hP2 : IsPPTOn ctx.encKCIPhase2In encBits
      (fun x => let (st₁, m₂) := x.val; ctx.encM3 x.param <$> (A x.param).phase2 st₁ m₂))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op (K p) fun _ => K p × K p)
    (hEncQ : ComputableInPolyTime (fun x => (c x.param).encodeQuery x.val)
      ctx.encKeyQueryIn (encProd opEncoding encBits))
    (decKK : ∀ p, List Bool → K p × K p)
    (hDecKK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encKeyPair x.1 (decKK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun p =>
      (c p).toWord (fun _ => maxReply p) (fun _ => decKK p)
        ((S p).noiseXXKCIToDualPRF (F.familySampleExp p.secParam p.groupParameters) (A p))) := by
  have hQ := isOraclePPTOn_queryWord_family c hEncQ decKK hDecKK maxReply hMaxReply
  have hProg : IsOraclePPTOn (encHandshakeParam F) encBool (fun p => do
      let (sI, st₆, kES, msg₃) ← ProbOracleComp.sample (noiseXXKCIPrefix S A p)
      if decide ((S p).aeadStatic.decrypt kES msg₃.encStatic st₆.handshakeHash 1 =
          some (sI • (S p).g)) then
        let st₇ := (S p).mixHash st₆ ((S p).encodeCTStatic msg₃.encStatic)
        let (_, kSE) ← (c p).queryWord (fun _ => maxReply p) (fun _ => decKK p) st₇.chainingKey
        return ((S p).aeadEmpty.decrypt kSE msg₃.encPayload st₇.handshakeHash 0).isSome
      else return false) := by
    refine IsOraclePPTOn.dsample_param ComputableInPolyTime.id'
      (isPPTOn_noiseXXKCIPrefix ctx A hP1 hP2) fun s1 hpre => ?_
    have hsI := encProd_fst hpre
    have hr1 := encProd_snd hpre
    have hst₆ := encProd_fst hr1
    have hck₆ := encProd_fst (hst₆.of_enc_eq fun _ => rfl)
    have hh₆ := encProd_snd (hst₆.of_enc_eq fun _ => rfl)
    have hkES := encProd_fst (encProd_snd hr1)
    have hm3 := encProd_snd (encProd_snd hr1)
    have hctS := encProd_fst (hm3.of_enc_eq fun _ => rfl)
    have hctE := encProd_snd (hm3.of_enc_eq fun _ => rfl)
    have hcond := computable_noiseStaticDecMatch ctx s1 hkES hctS hh₆
      (computable_noiseGenSmul ctx s1 hsI)
    refine IsOraclePPTOn.cond hcond ?_ (ComputableInPolyTime.const false).isOraclePPTOn
    refine IsOraclePPTOn.dbind (hQ.preprocess (computable_encParamInput_mk s1 hck₆))
      fun s2 hse => ?_
    have hp2 := s1.comp s2
    have hh₇ := ctx.hMixHashS.comp (computable_encParamInput_mk hp2
      (encProd_mk (hh₆.comp s2) (hctS.comp s2)))
    exact (ctx.hDecEmpty.comp (computable_encParamInput_mk hp2
      (encProd_mk (encProd_snd hse)
        (encProd_mk (hctE.comp s2)
          (encProd_mk hh₇ (ComputableInPolyTime.const (encNat 0))))))).isOraclePPTOn
  refine hProg.congr fun p State oracle s =>
    congrArg (fun prog => ProbOracleComp.runWith oracle prog s) ?_
  simp only [NoiseXXScheme.noiseXXKCIToDualPRF, noiseXXKCIPrefix, noiseXX3Exps,
    OracleCodec.toWord_bind, OracleCodec.toWord_sample, ProbOracleComp.sample_bind,
    ProbOracleComp.sample_pure, bind_assoc, pure_bind]
  refine congrArg (Bind.bind _) (funext fun sI => congrArg (Bind.bind _) (funext fun _ =>
    congrArg (Bind.bind _) (funext fun _ => congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun msg₃ => ?_)))))
  cases (S p).aeadStatic.decrypt _ msg₃.encStatic _ 1 with
  | none => rfl
  | some sIPub =>
    by_cases h : sIPub = sI • (S p).g
    · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, OracleCodec.toWord_bind,
        OracleCodec.toWord_query, OracleCodec.toWord_pure, decide_true]
    · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, OracleCodec.toWord_pure,
        Option.some.injEq, decide_false, Bool.false_eq_true]

/-- **Uniform `(1^n, d)` strict-PPT certificate for `noiseXXKCIToAEADForge`**. -/
theorem isPPTOn_noiseXXKCIToAEADForge
    (A : ∀ p, NoiseXXScheme.NoiseXXKCIAdversary (F.Carrier p.groupParameters)
      (F.order p.groupParameters) (CTStatic p) (CTEmpty p) (St₁ p))
    (hP1 : IsPPTOn ctx.encKCIPhase1In encBits
      (fun x => let (sI, sR) := x.val; ctx.encKCIPhase1Out x.param <$> (A x.param).phase1 sI sR))
    (hP2 : IsPPTOn ctx.encKCIPhase2In encBits
      (fun x => let (st₁, m₂) := x.val; ctx.encM3 x.param <$> (A x.param).phase2 st₁ m₂)) :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encProd (ctx.encD p) (ctx.encE p) <$>
        (S p).noiseXXKCIToAEADForge (F.familySampleExp p.secParam p.groupParameters) (A p)) := by
  have hProg : IsPPTOn (encHandshakeParam F) encBits (fun p => do
      let (_, st₆, _, msg₃) ← noiseXXKCIPrefix S A p
      let st₇ := (S p).mixHash st₆ ((S p).encodeCTStatic msg₃.encStatic)
      return encProd (ctx.encD p) (ctx.encE p) (st₇.handshakeHash, msg₃.encPayload)) := by
    refine IsPPTOn.dbind_param ComputableInPolyTime.id'
      (isPPTOn_noiseXXKCIPrefix ctx A hP1 hP2) fun s1 hpre => ?_
    have hr1 := encProd_snd hpre
    have hh₆ := encProd_snd ((encProd_fst hr1).of_enc_eq fun _ => rfl)
    have hm3 := encProd_snd (encProd_snd hr1)
    have hctS := encProd_fst (hm3.of_enc_eq fun _ => rfl)
    have hctE := encProd_snd (hm3.of_enc_eq fun _ => rfl)
    have hh₇ := ctx.hMixHashS.comp
      (computable_encParamInput_mk s1 (encProd_mk hh₆ hctS))
    exact (encProd_mk hh₇ hctE).isPPTOn
  refine hProg.congr fun _ => ?_
  simp only [NoiseXXScheme.noiseXXKCIToAEADForge, noiseXXKCIPrefix, noiseXX3Exps,
    ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind,
    PMF.pure_bind, PMF.pure_map]

end NoiseXXCerts

end Cslib.Crypto.Protocols.Handshake
