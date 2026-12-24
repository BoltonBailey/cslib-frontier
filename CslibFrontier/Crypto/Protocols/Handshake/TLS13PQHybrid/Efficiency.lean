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
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Protocols.Handshake.HandshakeEfficiency
public import CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.HybridKEX
public import CslibFrontier.Crypto.Protocols.Handshake.TLS13PQHybrid.Selfie
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Probabilistic.PPT.Dependent
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Tactic.RealizePPT

/-!
# Uniform Strict-PPT Efficiency Certificates for TLS 1.3 PQ/T Hybrid and Selfie Reductions

Uniform parameterized strict-PPT (`IsPPTOn`, `PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`) and
strict oracle-PPT (`IsOraclePPTOn`, lowered to word oracles via `Cslib.OracleCodec.toWord` with
unary-polynomial reply caps) efficiency certificates for every explicit security reduction defined
in `Selfie.lean` and `HybridKEX.lean`.

Each certificate constructs one uniform strict-(oracle-)PPT Turing machine reading the unary
security parameter `1^n` and public parameters (`encSelfieParam`, `encHandshakeParam F`,
`encParamInput`, or `PrimeOrderGroupFamily.encDDHInput`) rather than fixing finite instances
outside the machine clock. For active 1-RTT PQ/T hybrid reductions over a `PrimeOrderGroupFamily`,
exponents are drawn via `PrimeOrderGroupFamily.familySampleNonzeroExp` (casting
`PrimeOrderGroupFamily.sampleNonzeroExp`, within statistical distance `1 / 2 ^ n` of uniform units
`(ZMod (F.order d))ˣ`), and `isPPT_hybridToDDH` directly discharges
`PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.SelfieParam`, `encSelfieParam`,
  `SelfieParamInput`, `encSelfieParamInput`, `SelfieEncCtx`: uniform `(1^n, param)` encoding and
  primitive-PPT context for a family of `PSKHandshakeScheme` anti-reflection reductions.
* `Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid.TLS13HybridEncCtx`: uniform `(1^n, d)` encoding
  and primitive-PPT context for a family of `TLS13HybridScheme` Dual-PRF hybrid reductions over a
  `PrimeOrderGroupFamily`.

## Main results

* Uniform `(1^n, param)` strict-PPT and strict oracle-PPT certificates for the Selfie reflection
  counterexample and all 4 identity-bound anti-reflection reductions
  (`isPPTOn_selfieReflectionMitm_phase1`, `isPPTOn_selfieReflectionMitm_phase2`,
  `isPPTOn_selfieKeyEqDistinguisher`, `isPPTOn_selfieToCRHF`, `isOraclePPTOn_selfieToFkPRF`,
  `isPPTOn_selfieToMACChoose`, `isPPTOn_selfieToMACGuess`).
* Uniform `(1^n, d)` strict-PPT and strict oracle-PPT certificates for all 16 active 1-RTT PQ/T
  hybrid reductions (`isPPTOn_hybridFSCont`, `isPPTOn_hybridFSIdealCont`,
  `isPPTOn_hybridBindCont`, `isPPTOn_hybridToPQKEM`, `isOraclePPTOn_hybridToDualPRFLeft`,
  `isPPT_hybridToDDH`, `isOraclePPTOn_hybridToDualPRFRight`, `isOraclePPTOn_hybridToHsExpandPRF`,
  `isPPTOn_hybridFSToMsExtractKDF`, `isOraclePPTOn_hybridFSToApExpandPRF`,
  `isOraclePPTOn_hybridToSigForger`, `isPPTOn_hybridToCVCRHF`, `isPPTOn_hybridToBindCRHF`,
  `isPPTOn_hybridBindToFkKDF`, `isPPTOn_hybridBindToMACChoose`, `isPPTOn_hybridBindToMACGuess`).
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Handshake Cslib.Probability Turing.MultiTapeTM
open scoped NNReal
open Turing.MultiTapeTM.ComputableInPolyTime (encProd_mk encProd_fst encProd_snd
  encSilentOption_none encSilentOption_some decide_eq_of_enc decide_ne_of_enc)

/-! ### 1. Structure Encodings -/

section Encodings

variable {Id PQPK PQCT PQSS G R Aux K D PK SK Sig St₁ St₂ : Type}

/-- Polynomial-time encoding of `PSKClientHello`. -/
enc_structure encPSKClientHello (encR : R ↪ List Bool) : PSKClientHello R where
  clientRandom : encR

/-- Polynomial-time encoding of `PSKServerHello`. -/
enc_structure encPSKServerHello (encR : R ↪ List Bool) : PSKServerHello R where
  serverRandom : encR

/-- Polynomial-time encoding of `PSKServerFlight`. -/
enc_structure encPSKServerFlight (encR : R ↪ List Bool) (encK : K ↪ List Bool) :
    PSKServerFlight R K where
  sh : (encPSKServerHello encR), finished : encK

/-- Polynomial-time encoding of `SelfiePhase1Out`. -/
enc_structure encSelfiePhase1Out (encId : Id ↪ List Bool) (encR : R ↪ List Bool)
    (encSt₁ : St₁ ↪ List Bool) : SelfiePhase1Out Id R St₁ where
  declaredClient : encId, ch' : (encPSKClientHello encR), state : encSt₁

/-- Polynomial-time encoding of `PSKHandshakeScheme.SelfieMACState`. -/
enc_structure encSelfieMACState (encD : D ↪ List Bool) (encK : K ↪ List Bool) :
    PSKHandshakeScheme.SelfieMACState D K where
  thC : encD, finished : encK

/-- Polynomial-time encoding of `KEM.Challenge`. -/
enc_structure encKEMChallengeStruct (encPK : PQPK ↪ List Bool) (encCT : PQCT ↪ List Bool)
    (encSS : PQSS ↪ List Bool) : KEM.Challenge PQPK PQCT PQSS where
  pk : encPK, ct : encCT, key : encSS

/-- Polynomial-time encoding of `HybridClientHello`. -/
enc_structure encHybridClientHello (encPQPK : PQPK ↪ List Bool) (encG : G ↪ List Bool)
    (encR : R ↪ List Bool) : HybridClientHello PQPK G R where
  clientRandom : encR, pqPK : encPQPK, tradShare : encG

/-- Polynomial-time encoding of `HybridServerHello`. -/
enc_structure encHybridServerHello (encPQCT : PQCT ↪ List Bool) (encG : G ↪ List Bool)
    (encR : R ↪ List Bool) : HybridServerHello PQCT G R where
  serverRandom : encR, pqCT : encPQCT, tradShare : encG

/-- Polynomial-time encoding of `HybridServerFlight`. -/
enc_structure encHybridServerFlight (encPQCT : PQCT ↪ List Bool) (encG : G ↪ List Bool)
    (encR : R ↪ List Bool) (encAux : Aux ↪ List Bool) (encSig : Sig ↪ List Bool)
    (encK : K ↪ List Bool) : HybridServerFlight PQCT G R Aux Sig K where
  sh : (encHybridServerHello encPQCT encG encR), ee : encAux, cert : encAux,
  certVerify : encSig, finished : encK

/-- Polynomial-time encoding of `HybridCVTranscript`. -/
enc_structure encHybridCVTranscript (encPQPK : PQPK ↪ List Bool) (encPQCT : PQCT ↪ List Bool)
    (encG : G ↪ List Bool) (encR : R ↪ List Bool) (encAux : Aux ↪ List Bool) :
    HybridCVTranscript PQPK PQCT G R Aux where
  ch : (encHybridClientHello encPQPK encG encR),
  sh : (encHybridServerHello encPQCT encG encR),
  ee : encAux, cert : encAux

/-- Polynomial-time encoding of `HybridFinTranscript`. -/
enc_structure encHybridFinTranscript (encPQPK : PQPK ↪ List Bool) (encPQCT : PQCT ↪ List Bool)
    (encG : G ↪ List Bool) (encR : R ↪ List Bool) (encAux : Aux ↪ List Bool)
    (encSig : Sig ↪ List Bool) : HybridFinTranscript PQPK PQCT G R Aux Sig where
  cv : (encHybridCVTranscript encPQPK encPQCT encG encR encAux), certVerify : encSig

/-- Polynomial-time encoding of `HybridFullTranscript`. -/
enc_structure encHybridFullTranscript (encPQPK : PQPK ↪ List Bool) (encPQCT : PQCT ↪ List Bool)
    (encG : G ↪ List Bool) (encR : R ↪ List Bool) (encAux : Aux ↪ List Bool)
    (encSig : Sig ↪ List Bool) (encK : K ↪ List Bool) :
    HybridFullTranscript PQPK PQCT G R Aux Sig K where
  fin : (encHybridFinTranscript encPQPK encPQCT encG encR encAux encSig), finished : encK

/-- Polynomial-time encoding of `TLS13HybridScheme.HybridMatchedInput`. -/
enc_structure encHybridMatchedInput (encPQPK : PQPK ↪ List Bool) (encPQCT : PQCT ↪ List Bool)
    (encG : G ↪ List Bool) (encR : R ↪ List Bool) (encAux : Aux ↪ List Bool)
    (encSig : Sig ↪ List Bool) (encK : K ↪ List Bool) (encSK : SK ↪ List Bool)
    (encSt₂ : St₂ ↪ List Bool) :
    TLS13HybridScheme.HybridMatchedInput PQPK PQCT G R Aux Sig K SK St₂ where
  state : encSt₂, sk : encSK,
  serverTranscript : (encHybridFullTranscript encPQPK encPQCT encG encR encAux encSig encK),
  clientTranscript : (encHybridFullTranscript encPQPK encPQCT encG encR encAux encSig encK),
  sigValid : encBool, finishedKey : encK, derivedHandshake : encK

/-- Polynomial-time encoding of `TLS13HybridScheme.HybridBindMACState`. -/
enc_structure encHybridBindMACState (encPQPK : PQPK ↪ List Bool) (encPQCT : PQCT ↪ List Bool)
    (encG : G ↪ List Bool) (encR : R ↪ List Bool) (encSig : Sig ↪ List Bool)
    (encSt₁ : St₁ ↪ List Bool) :
    TLS13HybridScheme.HybridBindMACState PQPK PQCT G R Sig St₁ where
  ch : (encHybridClientHello encPQPK encG encR),
  sh : (encHybridServerHello encPQCT encG encR),
  sig : encSig, st₁ : encSt₁

end Encodings

/-! ### 2. Uniform `(1^n, param)` Selfie Anti-Reflection PPT Certificates -/

/-- Uniform `(1^n, param)` parameter bundle for a family of `PSKHandshakeScheme` instances:
unary security parameter `secParam` and public parameters `publicParam` (for example keyed CRHF
parameters). -/
structure SelfieParam (Param : Type) : Type where
  /-- Security parameter `n`, encoded in unary (`1^n`). -/
  secParam : ℕ
  /-- Public parameters (e.g., hash-family key), encoded via `encParam`. -/
  publicParam : Param

/-- Encoding of `SelfieParam Param` framing unary `1^n` before `encParam`. -/
enc_structure encSelfieParam (Param : Type) (encParam : Param ↪ List Bool) :
    SelfieParam Param where
  secParam : encUnary, publicParam : encParam

/-- Dependent input pairing `SelfieParam Param` with a parameter-indexed value `V p`. -/
structure SelfieParamInput (Param : Type) (V : SelfieParam Param → Type) : Type where
  /-- Uniform `(1^n, param)` parameter bundle. -/
  param : SelfieParam Param
  /-- Parameter-indexed value. -/
  val : V param

/-- Encoding of `SelfieParamInput Param V` framing `(1^n, param)` before `encV param`. -/
enc_structure encSelfieParamInput (Param : Type) (encParam : Param ↪ List Bool)
    (V : SelfieParam Param → Type) (encV : ∀ p, V p ↪ List Bool) :
    SelfieParamInput Param V where
  param : (encSelfieParam Param encParam),
  val : (encV param) using (encV param).injective

/-- Uniform `(1^n, param)`-indexed encoding and primitive-PPT context for a family of
`PSKHandshakeScheme` instances. -/
structure SelfieEncCtx {Param : Type} (encParam : Param ↪ List Bool)
    {Id R K D : SelfieParam Param → Type}
    [∀ p, Fintype (R p)] [∀ p, Nonempty (R p)] [∀ p, Fintype (K p)] [∀ p, Nonempty (K p)]
    (S : ∀ p : SelfieParam Param, PSKHandshakeScheme (Id p) (R p) (K p) (D p))
    (St₁ : SelfieParam Param → Type) where
  /-- Encoding of endpoint identities at `p`. -/
  encId : ∀ p, Id p ↪ List Bool
  /-- Encoding of handshake nonces at `p`. -/
  encR : ∀ p, R p ↪ List Bool
  /-- Encoding of symmetric keys and MAC tags at `p`. -/
  encK : ∀ p, K p ↪ List Bool
  /-- Encoding of transcript digests at `p`. -/
  encD : ∀ p, D p ↪ List Bool
  /-- Encoding of adversary phase-1 state at `p`. -/
  encSt₁ : ∀ p, St₁ p ↪ List Bool
  /-- Uniform strict-PPT nonce sampler on `(1^n, param)`. -/
  hUnifR : IsPPTOn (encSelfieParam Param encParam) encBits
    (fun p => encR p <$> ProbComp.uniform (R p))
  /-- Uniform strict-PPT key sampler on `(1^n, param)`. -/
  hUnifK : IsPPTOn (encSelfieParam Param encParam) encBits
    (fun p => encK p <$> ProbComp.uniform (K p))
  /-- Uniform poly-time transcript-dependent `Finished`-key derivation `deriveFinKey`. -/
  hDeriveFinKey : ComputableInPolyTime
    (fun x : SelfieParamInput Param (fun p => K p × D p) =>
      let (k, d) := x.val; encK x.param ((S x.param).deriveFinKey k d))
    (encSelfieParamInput Param encParam _ (fun p => encProd (encK p) (encD p))) encBits
  /-- Uniform poly-time `Finished` MAC. -/
  hMac : ComputableInPolyTime
    (fun x : SelfieParamInput Param (fun p => K p × D p) =>
      let (k, d) := x.val; encK x.param ((S x.param).mac k d))
    (encSelfieParamInput Param encParam _ (fun p => encProd (encK p) (encD p))) encBits
  /-- Uniform poly-time transcript hash `S.hash`. -/
  hHash : ComputableInPolyTime
    (fun x : SelfieParamInput Param (fun _ => List Byte) =>
      encD x.param ((S x.param).hash x.val))
    (encSelfieParamInput Param encParam _ (fun _ => encByteList)) encBits
  /-- Uniform poly-time identity-bound transcript byte encoding `encodeTranscript true`. -/
  hEncodeBound : ComputableInPolyTime
    (fun x : SelfieParamInput Param
        (fun p => Id p × Id p × PSKClientHello (R p) × PSKServerHello (R p)) =>
      let (cId, sId, ch, sh) := x.val; (S x.param).encodeTranscript true cId sId ch sh)
    (encSelfieParamInput Param encParam _ (fun p =>
      encProd (encId p) (encProd (encId p)
        (encProd (encPSKClientHello (encR p)) (encPSKServerHello (encR p))))))
    encByteList

section SelfieCerts

variable {Param : Type} {encParam : Param ↪ List Bool}
  {Id R K D St₁ : SelfieParam Param → Type}
  [∀ p, Fintype (R p)] [∀ p, Nonempty (R p)] [∀ p, Fintype (K p)] [∀ p, Nonempty (K p)]
  {S : ∀ p : SelfieParam Param, PSKHandshakeScheme (Id p) (R p) (K p) (D p)}
  (ctx : SelfieEncCtx encParam S St₁)

/-- `PSKClientHello` encoding at `p` for `ctx`. -/
abbrev SelfieEncCtx.encCH (p : SelfieParam Param) := encPSKClientHello (ctx.encR p)
/-- `PSKServerHello` encoding at `p` for `ctx`. -/
abbrev SelfieEncCtx.encSH (p : SelfieParam Param) := encPSKServerHello (ctx.encR p)
/-- `PSKServerFlight` encoding at `p` for `ctx`. -/
abbrev SelfieEncCtx.encFl (p : SelfieParam Param) := encPSKServerFlight (ctx.encR p) (ctx.encK p)
/-- `SelfiePhase1Out` encoding at `p` for `ctx`. -/
abbrev SelfieEncCtx.encP1 (p : SelfieParam Param) :=
  encSelfiePhase1Out (ctx.encId p) (ctx.encR p) (ctx.encSt₁ p)
/-- `SelfieMACState` encoding at `p` for `ctx`. -/
abbrev SelfieEncCtx.encMS (p : SelfieParam Param) := encSelfieMACState (ctx.encD p) (ctx.encK p)
/-- Parameter-indexed `PSKClientHello` input `(1^n, param, ch)`. -/
abbrev SelfieEncCtx.encCHIn :=
  encSelfieParamInput Param encParam (fun p => PSKClientHello (R p)) ctx.encCH
/-- Parameter-indexed reflection phase-2 input `(1^n, param, ((), fl))`. -/
abbrev SelfieEncCtx.encReflPhase2In :=
  encSelfieParamInput Param encParam (fun p => Unit × PSKServerFlight (R p) (K p))
    (fun p => encProd encUnit (ctx.encFl p))
/-- Parameter-indexed key-pair input `(1^n, param, (kS, kC))`. -/
abbrev SelfieEncCtx.encKeyPairIn :=
  encSelfieParamInput Param encParam (fun p => K p × K p)
    (fun p => encProd (ctx.encK p) (ctx.encK p))
/-- Parameter-indexed MITM phase-2 input `(1^n, param, (st₁, fl))`. -/
abbrev SelfieEncCtx.encPhase2In :=
  encSelfieParamInput Param encParam (fun p => St₁ p × PSKServerFlight (R p) (K p))
    (fun p => encProd (ctx.encSt₁ p) (ctx.encFl p))
/-- Parameter-indexed digest query input `(1^n, param, d)`. -/
abbrev SelfieEncCtx.encDigestIn := encSelfieParamInput Param encParam D ctx.encD
/-- Parameter-indexed MAC-guess input `(1^n, param, (st, fin))`. -/
abbrev SelfieEncCtx.encMACGuessIn :=
  encSelfieParamInput Param encParam
    (fun p => PSKHandshakeScheme.SelfieMACState (D p) (K p) × K p)
    (fun p => encProd (ctx.encMS p) (ctx.encK p))

private theorem selfieParamOf {V : SelfieParam Param → Type} {encV : ∀ p, V p ↪ List Bool} :
    ComputableInPolyTime (SelfieParamInput.param (Param := Param) (V := V))
      (encSelfieParamInput Param encParam V encV) (encSelfieParam Param encParam) :=
  encSelfieParamInput_param_polyTime Param encParam V encV ComputableInPolyTime.id'

private theorem selfieValOf {V : SelfieParam Param → Type} {encV : ∀ p, V p ↪ List Bool} :
    ComputableInPolyTime (fun x : SelfieParamInput Param V => encV x.param x.val)
      (encSelfieParamInput Param encParam V encV) encBits :=
  encSelfieParamInput_val_polyTime Param encParam V encV ComputableInPolyTime.id'

private theorem selfieInMk {α : Type} {V : SelfieParam Param → Type} {enc : α ↪ List Bool}
    {encV : ∀ p, V p ↪ List Bool} {p : α → SelfieParam Param} {v : ∀ a, V (p a)}
    (hp : ComputableInPolyTime p enc (encSelfieParam Param encParam))
    (hv : ComputableInPolyTime (fun a => encV (p a) (v a)) enc encBits) :
    ComputableInPolyTime (fun a => SelfieParamInput.mk (V := V) (p a) (v a)) enc
      (encSelfieParamInput Param encParam V encV) :=
  encSelfieParamInput_mk_polyTime Param encParam V encV hp hv

private theorem selfieEncodeBound {α : Type} {enc : α ↪ List Bool}
    {p : α → SelfieParam Param} {cId sId : ∀ a, Id (p a)}
    {ch : ∀ a, PSKClientHello (R (p a))} {sh : ∀ a, PSKServerHello (R (p a))}
    (hp : ComputableInPolyTime p enc (encSelfieParam Param encParam))
    (hcId : ComputableInPolyTime (fun a => ctx.encId (p a) (cId a)) enc encBits)
    (hsId : ComputableInPolyTime (fun a => ctx.encId (p a) (sId a)) enc encBits)
    (hch : ComputableInPolyTime (fun a => ctx.encCH (p a) (ch a)) enc encBits)
    (hsh : ComputableInPolyTime (fun a => ctx.encSH (p a) (sh a)) enc encBits) :
    ComputableInPolyTime
      (fun a => (S (p a)).encodeTranscript true (cId a) (sId a) (ch a) (sh a))
      enc encByteList :=
  ctx.hEncodeBound.comp (selfieInMk hp (encProd_mk hcId (encProd_mk hsId (encProd_mk hch hsh))))

private theorem selfieTranscriptHash {α : Type} {enc : α ↪ List Bool}
    {p : α → SelfieParam Param} {cId sId : ∀ a, Id (p a)}
    {ch : ∀ a, PSKClientHello (R (p a))} {sh : ∀ a, PSKServerHello (R (p a))}
    (hp : ComputableInPolyTime p enc (encSelfieParam Param encParam))
    (hcId : ComputableInPolyTime (fun a => ctx.encId (p a) (cId a)) enc encBits)
    (hsId : ComputableInPolyTime (fun a => ctx.encId (p a) (sId a)) enc encBits)
    (hch : ComputableInPolyTime (fun a => ctx.encCH (p a) (ch a)) enc encBits)
    (hsh : ComputableInPolyTime (fun a => ctx.encSH (p a) (sh a)) enc encBits) :
    ComputableInPolyTime
      (fun a => ctx.encD (p a) ((S (p a)).transcriptHash true (cId a) (sId a) (ch a) (sh a)))
      enc encBits :=
  ctx.hHash.comp (selfieInMk hp (selfieEncodeBound ctx hp hcId hsId hch hsh).encoding_comp)

private theorem selfieP1Fields {α : Type} {enc : α ↪ List Bool} {p : α → SelfieParam Param}
    {o : ∀ a, SelfiePhase1Out (Id (p a)) (R (p a)) (St₁ (p a))}
    (h : ComputableInPolyTime (fun a => ctx.encP1 (p a) (o a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encId (p a) (o a).declaredClient) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encCH (p a) (o a).ch') enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encSt₁ (p a) (o a).state) enc encBits := by
  have h1 := h.of_enc_eq (g := fun a => encProd (ctx.encId (p a))
    (encProd (ctx.encCH (p a)) (ctx.encSt₁ (p a)))
    ((o a).declaredClient, (o a).ch', (o a).state)) fun _ => rfl
  exact ⟨encProd_fst h1, encProd_fst (encProd_snd h1), encProd_snd (encProd_snd h1)⟩

private theorem selfieFlFields {α : Type} {enc : α ↪ List Bool} {p : α → SelfieParam Param}
    {fl : ∀ a, PSKServerFlight (R (p a)) (K (p a))}
    (h : ComputableInPolyTime (fun a => ctx.encFl (p a) (fl a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encSH (p a) (fl a).sh) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encK (p a) (fl a).finished) enc encBits := by
  have h1 := h.of_enc_eq (g := fun a =>
    encProd (ctx.encSH (p a)) (ctx.encK (p a)) ((fl a).sh, (fl a).finished)) fun _ => rfl
  exact ⟨encProd_fst h1, encProd_snd h1⟩

private theorem selfieCHMk {α : Type} {enc : α ↪ List Bool} {p : α → SelfieParam Param}
    {r : ∀ a, R (p a)} (hr : ComputableInPolyTime (fun a => ctx.encR (p a) (r a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encCH (p a) ⟨r a⟩) enc encBits :=
  hr.of_enc_eq fun _ => rfl

private theorem selfieSHMk {α : Type} {enc : α ↪ List Bool} {p : α → SelfieParam Param}
    {r : ∀ a, R (p a)} (hr : ComputableInPolyTime (fun a => ctx.encR (p a) (r a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encSH (p a) ⟨r a⟩) enc encBits :=
  hr.of_enc_eq fun _ => rfl

private theorem selfieFlMk {α : Type} {enc : α ↪ List Bool} {p : α → SelfieParam Param}
    {sh : ∀ a, PSKServerHello (R (p a))} {fin : ∀ a, K (p a)}
    (hsh : ComputableInPolyTime (fun a => ctx.encSH (p a) (sh a)) enc encBits)
    (hfin : ComputableInPolyTime (fun a => ctx.encK (p a) (fin a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encFl (p a) ⟨sh a, fin a⟩) enc encBits :=
  (encProd_mk hsh hfin).of_enc_eq fun _ => rfl

private theorem selfieMSMk {α : Type} {enc : α ↪ List Bool} {p : α → SelfieParam Param}
    {thC : ∀ a, D (p a)} {fin : ∀ a, K (p a)}
    (hth : ComputableInPolyTime (fun a => ctx.encD (p a) (thC a)) enc encBits)
    (hfin : ComputableInPolyTime (fun a => ctx.encK (p a) (fin a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encMS (p a) ⟨thC a, fin a⟩) enc encBits :=
  (encProd_mk hth hfin).of_enc_eq fun _ => rfl

/-- **Uniform `(1^n, param)` strict-PPT certificate for `selfieReflectionMitm` phase 1**. -/
theorem isPPTOn_selfieReflectionMitm_phase1
    (selfId : ∀ p, Id p)
    (hSelfId : ComputableInPolyTime (fun p => ctx.encId p (selfId p))
      (encSelfieParam Param encParam) encBits) :
    IsPPTOn ctx.encCHIn encBits (fun x =>
      encSelfiePhase1Out (ctx.encId x.param) (ctx.encR x.param) encUnit <$>
        (selfieReflectionMitm (R := R x.param) (K := K x.param)
          (selfId x.param)).phase1 x.val) := by
  have h1 := encProd_mk (hSelfId.comp (selfieParamOf (encParam := encParam) (encV := ctx.encCH)))
    (encProd_mk (selfieValOf (encParam := encParam) (encV := ctx.encCH))
      (ComputableInPolyTime.const (encUnit ())))
  exact (h1.of_enc_eq fun _ => rfl).isPPTOn

/-- **Uniform `(1^n, param)` strict-PPT certificate for `selfieReflectionMitm` phase 2**. -/
theorem isPPTOn_selfieReflectionMitm_phase2 (selfId : ∀ p, Id p) :
    IsPPTOn ctx.encReflPhase2In encBits (fun x =>
      let (st, fl) := x.val
      ctx.encFl x.param <$>
        (selfieReflectionMitm (R := R x.param) (K := K x.param)
          (selfId x.param)).phase2 st fl) := by
  exact (encProd_snd (selfieValOf (encParam := encParam)
    (encV := fun p => encProd encUnit (ctx.encFl p)))).isPPTOn

/-- **Uniform `(1^n, param)` strict-PPT certificate for `selfieKeyEqDistinguisher`**. -/
theorem isPPTOn_selfieKeyEqDistinguisher [∀ p, DecidableEq (K p)] :
    IsPPTOn ctx.encKeyPairIn encBool (fun x => selfieKeyEqDistinguisher x.val.1 x.val.2) := by
  have hv := selfieValOf (encParam := encParam) (encV := fun p => encProd (ctx.encK p) (ctx.encK p))
  exact (decide_eq_of_enc (encProd_fst hv) (encProd_snd hv)).isPPTOn

/-- **Uniform `(1^n, param)` strict-PPT certificate for `selfieToCRHF`**. -/
theorem isPPTOn_selfieToCRHF
    (selfId intendedPeer : ∀ p, Id p)
    (hSelfId : ComputableInPolyTime (fun p => ctx.encId p (selfId p))
      (encSelfieParam Param encParam) encBits)
    (hPeer : ComputableInPolyTime (fun p => ctx.encId p (intendedPeer p))
      (encSelfieParam Param encParam) encBits)
    (M : ∀ p, SelfieMitm (Id p) (R p) (K p) (St₁ p))
    (hP1 : IsPPTOn ctx.encCHIn encBits
      (fun x => ctx.encP1 x.param <$> (M x.param).phase1 x.val))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encFl x.param <$> (M x.param).phase2 st₁ fl)) :
    IsPPTOn (encSelfieParam Param encParam) (encProd encByteList encByteList)
      (fun p => (S p).selfieToCRHF (selfId p) (intendedPeer p) (M p)) := by
  unfold PSKHandshakeScheme.selfieToCRHF
  refine IsPPTOn.dbind_param ComputableInPolyTime.id' ctx.hUnifK fun s1 hpsk => ?_
  refine IsPPTOn.dbind_param s1 ctx.hUnifR fun s2 hrC => ?_
  refine IsPPTOn.dbind_param (s1.comp s2) ctx.hUnifR fun s3 hrS => ?_
  have hp3 := (s1.comp s2).comp s3
  have hch3 := selfieCHMk ctx (hrC.comp s3)
  refine IsPPTOn.dbind (hP1.preprocess (selfieInMk hp3 hch3)) fun s4 ho => ?_
  have hp4 := hp3.comp s4
  obtain ⟨hdecl, hch', hst₁⟩ := selfieP1Fields ctx ho
  have hshS := selfieSHMk ctx (hrS.comp s4)
  have hbS := selfieEncodeBound ctx hp4 hdecl (hSelfId.comp hp4) hch' hshS
  have hthS := ctx.hHash.comp (selfieInMk hp4 hbS.encoding_comp)
  have hfkS := ctx.hDeriveFinKey.comp (selfieInMk hp4
    (encProd_mk (hpsk.comp (s2.comp (s3.comp s4))) hthS))
  have htagS := ctx.hMac.comp (selfieInMk hp4 (encProd_mk hfkS hthS))
  have hflS := selfieFlMk ctx hshS htagS
  refine IsPPTOn.dbind (hP2.preprocess (selfieInMk hp4 (encProd_mk hst₁ hflS))) fun s5 hflC => ?_
  have hp5 := hp4.comp s5
  have hbC := selfieEncodeBound ctx hp5 (hSelfId.comp hp5) (hPeer.comp hp5)
    (hch3.comp (s4.comp s5)) (selfieFlFields ctx hflC).1
  exact (hbC.prod (hbS.comp s5)).isPPTOn

private noncomputable def selfieStage1
    (selfId : ∀ p, Id p) (M : ∀ p, SelfieMitm (Id p) (R p) (K p) (St₁ p))
    (p : SelfieParam Param) : ProbComp (R p × R p × St₁ p × D p) := do
  let rC ← $ᵗ R p
  let rS ← $ᵗ R p
  let o ← (M p).phase1 ⟨rC⟩
  return (rC, rS, o.state, (S p).transcriptHash true o.declaredClient (selfId p) o.ch' ⟨rS⟩)

private theorem isPPTOn_selfieStage1
    (selfId : ∀ p, Id p)
    (hSelfId : ComputableInPolyTime (fun p => ctx.encId p (selfId p))
      (encSelfieParam Param encParam) encBits)
    (M : ∀ p, SelfieMitm (Id p) (R p) (K p) (St₁ p))
    (hP1 : IsPPTOn ctx.encCHIn encBits
      (fun x => ctx.encP1 x.param <$> (M x.param).phase1 x.val)) :
    IsPPTOn (encSelfieParam Param encParam) encBits (fun p =>
      encProd (ctx.encR p) (encProd (ctx.encR p) (encProd (ctx.encSt₁ p) (ctx.encD p))) <$>
        selfieStage1 (S := S) selfId M p) := by
  unfold selfieStage1
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind_param ComputableInPolyTime.id' ctx.hUnifR fun s1 hrC => ?_
  refine IsPPTOn.dbind_param s1 ctx.hUnifR fun s2 hrS => ?_
  have hp2 := s1.comp s2
  refine IsPPTOn.dbind (hP1.preprocess (selfieInMk hp2 (selfieCHMk ctx (hrC.comp s2))))
    fun s3 ho => ?_
  have hp3 := hp2.comp s3
  obtain ⟨hdecl, hch', hst₁⟩ := selfieP1Fields ctx ho
  have hthS := selfieTranscriptHash ctx hp3 hdecl (hSelfId.comp hp3) hch'
    (selfieSHMk ctx (hrS.comp s3))
  exact (encProd_mk (hrC.comp (s2.comp s3))
    (encProd_mk (hrS.comp s3) (encProd_mk hst₁ hthS))).isPPTOn

private noncomputable def selfieStage2
    (selfId intendedPeer : ∀ p, Id p) (M : ∀ p, SelfieMitm (Id p) (R p) (K p) (St₁ p))
    (p : SelfieParam Param) (rC rS : R p) (st₁ : St₁ p) (thS : D p) (fkS : K p) :
    ProbComp (D p × K p) := do
  let flC ← (M p).phase2 st₁ ⟨⟨rS⟩, (S p).mac fkS thS⟩
  return ((S p).transcriptHash true (selfId p) (intendedPeer p) ⟨rC⟩ flC.sh, flC.finished)

private theorem isPPTOn_selfieStage2
    (selfId intendedPeer : ∀ p, Id p)
    (hSelfId : ComputableInPolyTime (fun p => ctx.encId p (selfId p))
      (encSelfieParam Param encParam) encBits)
    (hPeer : ComputableInPolyTime (fun p => ctx.encId p (intendedPeer p))
      (encSelfieParam Param encParam) encBits)
    (M : ∀ p, SelfieMitm (Id p) (R p) (K p) (St₁ p))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encFl x.param <$> (M x.param).phase2 st₁ fl)) :
    IsPPTOn
      (encSelfieParamInput Param encParam
        (fun p => (R p × R p × St₁ p × D p) × K p)
        (fun p => encProd (encProd (ctx.encR p)
          (encProd (ctx.encR p) (encProd (ctx.encSt₁ p) (ctx.encD p)))) (ctx.encK p)))
      encBits
      (fun x => encProd (ctx.encD x.param) (ctx.encK x.param) <$>
        selfieStage2 (S := S) selfId intendedPeer M x.param
          x.val.1.1 x.val.1.2.1 x.val.1.2.2.1 x.val.1.2.2.2 x.val.2) := by
  have hp0 := selfieParamOf (encParam := encParam) (encV := fun p =>
    encProd (encProd (ctx.encR p) (encProd (ctx.encR p) (encProd (ctx.encSt₁ p) (ctx.encD p))))
      (ctx.encK p))
  have hv0 := selfieValOf (encParam := encParam) (encV := fun p =>
    encProd (encProd (ctx.encR p) (encProd (ctx.encR p) (encProd (ctx.encSt₁ p) (ctx.encD p))))
      (ctx.encK p))
  have h1 := encProd_fst hv0; have hfk0 := encProd_snd hv0
  have hrC0 := encProd_fst h1; have hrS0 := encProd_fst (encProd_snd h1)
  have hst0 := encProd_fst (encProd_snd (encProd_snd h1))
  have hth0 := encProd_snd (encProd_snd (encProd_snd h1))
  have hflS := selfieFlMk ctx (selfieSHMk ctx hrS0)
    (ctx.hMac.comp (selfieInMk hp0 (encProd_mk hfk0 hth0)))
  unfold selfieStage2
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind (hP2.preprocess (selfieInMk hp0 (encProd_mk hst0 hflS))) fun s1 hflC => ?_
  have hp1 := hp0.comp s1
  obtain ⟨hshC, hfinC⟩ := selfieFlFields ctx hflC
  have hthC := selfieTranscriptHash ctx hp1 (hSelfId.comp hp1) (hPeer.comp hp1)
    (selfieCHMk ctx (hrC0.comp s1)) hshC
  exact (encProd_mk hthC hfinC).isPPTOn

/-- **Uniform `(1^n, param)` strict oracle-PPT certificate for `selfieToFkPRF`** via
`Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_selfieToFkPRF [∀ p, DecidableEq (K p)] [∀ p, DecidableEq (D p)]
    (selfId intendedPeer : ∀ p, Id p)
    (hSelfId : ComputableInPolyTime (fun p => ctx.encId p (selfId p))
      (encSelfieParam Param encParam) encBits)
    (hPeer : ComputableInPolyTime (fun p => ctx.encId p (intendedPeer p))
      (encSelfieParam Param encParam) encBits)
    (M : ∀ p, SelfieMitm (Id p) (R p) (K p) (St₁ p))
    (hP1 : IsPPTOn ctx.encCHIn encBits
      (fun x => ctx.encP1 x.param <$> (M x.param).phase1 x.val))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encFl x.param <$> (M x.param).phase2 st₁ fl))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op (D p) fun _ => K p)
    (hEncQ : ComputableInPolyTime (fun x => (c x.param).encodeQuery x.val)
      ctx.encDigestIn (encProd opEncoding encBits))
    (decK : ∀ p, List Bool → K p)
    (hDecK : ComputableInPolyTime
      (fun x : SelfieParam Param × List Bool => ctx.encK x.1 (decK x.1 x.2))
      (encProd (encSelfieParam Param encParam) encBits) encBits)
    (maxReply : SelfieParam Param → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encSelfieParam Param encParam) encUnary) :
    IsOraclePPTOn (encSelfieParam Param encParam) encBool (fun p =>
      (c p).toWord (fun _ => maxReply p) (fun _ => decK p)
        ((S p).selfieToFkPRF (selfId p) (intendedPeer p) (M p))) := by
  have hQ := IsOraclePPTOn.queryWord_family SelfieParamInput.param SelfieParamInput.val
    selfieParamOf c hEncQ decK hDecK maxReply hMaxReply
  have hS2 := isPPTOn_selfieStage2 ctx selfId intendedPeer hSelfId hPeer M hP2
  have hProg : IsOraclePPTOn (encSelfieParam Param encParam) encBool (fun p => do
      let (rC, rS, st₁, thS) ← ProbOracleComp.sample (selfieStage1 (S := S) selfId M p)
      let fkS ← (c p).queryWord (fun _ => maxReply p) (fun _ => decK p) thS
      let (thC, finC) ← ProbOracleComp.sample
        (selfieStage2 (S := S) selfId intendedPeer M p rC rS st₁ thS fkS)
      let fkC ← (c p).queryWord (fun _ => maxReply p) (fun _ => decK p) thC
      return decide (thC ≠ thS ∧ finC = (S p).mac fkC thC)) := by
    refine IsOraclePPTOn.dsample_param ComputableInPolyTime.id'
      (isPPTOn_selfieStage1 ctx selfId hSelfId M hP1) fun s1 hv1 => ?_
    have hthS1 := encProd_snd (encProd_snd (encProd_snd hv1))
    refine IsOraclePPTOn.dbind (hQ.preprocess (selfieInMk s1 hthS1)) fun s2 hfkS => ?_
    have hp2 := s1.comp s2
    refine IsOraclePPTOn.dsample (hS2.preprocess (selfieInMk hp2 (encProd_mk (hv1.comp s2) hfkS)))
      fun s3 hv3 => ?_
    have hp3 := hp2.comp s3
    refine IsOraclePPTOn.dbind (hQ.preprocess (selfieInMk hp3 (encProd_fst hv3))) fun s4 hfkC => ?_
    have hp4 := hp3.comp s4
    have hthC4 := (encProd_fst hv3).comp s4
    have hne := decide_ne_of_enc hthC4 (hthS1.comp (s2.comp (s3.comp s4)))
    have heq := decide_eq_of_enc ((encProd_snd hv3).comp s4)
      (ctx.hMac.comp (selfieInMk hp4 (encProd_mk hfkC hthC4)))
    exact ((by realize_ppt : ComputableInPolyTime
      (fun z => decide (_ ≠ _) && decide (_ = _)) _ encBool).of_enc_eq fun _ =>
        congrArg encBool (Bool.eq_iff_iff.mpr (by
          simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]))).isOraclePPTOn
  refine hProg.congr fun _ _ _ _ => ?_
  simp only [PSKHandshakeScheme.selfieToFkPRF, selfieStage1, selfieStage2, OracleCodec.toWord_bind,
    OracleCodec.toWord_sample, OracleCodec.toWord_query, OracleCodec.toWord_pure,
    ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind]

/-- **Uniform `(1^n, param)` strict-PPT certificate for `selfieToMACChoose`**. -/
theorem isPPTOn_selfieToMACChoose
    (selfId intendedPeer : ∀ p, Id p)
    (hSelfId : ComputableInPolyTime (fun p => ctx.encId p (selfId p))
      (encSelfieParam Param encParam) encBits)
    (hPeer : ComputableInPolyTime (fun p => ctx.encId p (intendedPeer p))
      (encSelfieParam Param encParam) encBits)
    (M : ∀ p, SelfieMitm (Id p) (R p) (K p) (St₁ p))
    (hP1 : IsPPTOn ctx.encCHIn encBits
      (fun x => ctx.encP1 x.param <$> (M x.param).phase1 x.val))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encFl x.param <$> (M x.param).phase2 st₁ fl)) :
    IsPPTOn (encSelfieParam Param encParam) encBits (fun p =>
      encProd (ctx.encD p) (ctx.encMS p) <$>
        (S p).selfieToMACChoose (selfId p) (intendedPeer p) (M p)) := by
  have hS2 := isPPTOn_selfieStage2 ctx selfId intendedPeer hSelfId hPeer M hP2
  have hProg : IsPPTOn (encSelfieParam Param encParam) encBits (fun p => do
      let (rC, rS, st₁, thS) ← selfieStage1 (S := S) selfId M p
      let fkS ← $ᵗ K p
      let (thC, finC) ← selfieStage2 (S := S) selfId intendedPeer M p rC rS st₁ thS fkS
      return encProd (ctx.encD p) (ctx.encMS p) (thS, ⟨thC, finC⟩)) := by
    refine IsPPTOn.dbind_param ComputableInPolyTime.id'
      (isPPTOn_selfieStage1 ctx selfId hSelfId M hP1) fun s1 hv1 => ?_
    refine IsPPTOn.dbind_param s1 ctx.hUnifK fun s2 hfkS => ?_
    refine IsPPTOn.dbind (hS2.preprocess (selfieInMk (s1.comp s2) (encProd_mk (hv1.comp s2) hfkS)))
      fun s3 hv3 => ?_
    have hthS := (encProd_snd (encProd_snd (encProd_snd hv1))).comp (s2.comp s3)
    exact (encProd_mk hthS (selfieMSMk ctx (encProd_fst hv3) (encProd_snd hv3))).isPPTOn
  refine hProg.congr fun _ => ?_
  simp only [PSKHandshakeScheme.selfieToMACChoose, selfieStage1, selfieStage2, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind,
    PMF.pure_map]

/-- **Uniform `(1^n, param)` strict-PPT certificate for `selfieToMACGuess`**. -/
theorem isPPTOn_selfieToMACGuess :
    IsPPTOn ctx.encMACGuessIn encBits (fun x =>
      let (st, fin) := x.val
      encProd (ctx.encD x.param) (ctx.encK x.param) <$>
        PSKHandshakeScheme.selfieToMACGuess st fin) := by
  have hv := selfieValOf (encParam := encParam)
    (encV := fun p => encProd (ctx.encMS p) (ctx.encK p))
  exact ((encProd_fst hv).of_enc_eq fun _ => rfl).isPPTOn

end SelfieCerts

/-! ### 4. Uniform `(1^n, d)` TLS 1.3 PQ/T Hybrid PPT Reduction Certificates -/

/-- Uniform `(1^n, d)`-indexed encoding and primitive-PPT context for a family of
`TLS13HybridScheme` instances over a `PrimeOrderGroupFamily`. Exponents are drawn via
`PrimeOrderGroupFamily.familySampleNonzeroExp`, and byte lists use
`Turing.MultiTapeTM.encByteList`. -/
structure TLS13HybridEncCtx (F : PrimeOrderGroupFamily)
    {PQPK PQSK PQCT PQSS R Aux K D PK SK Sig : HandshakeParam F → Type}
    [∀ p, Fintype (R p)] [∀ p, Nonempty (R p)] [∀ p, Fintype (K p)] [∀ p, Nonempty (K p)]
    (S : ∀ p : HandshakeParam F,
      TLS13HybridScheme (PQPK p) (PQSK p) (PQCT p) (PQSS p)
        (F.Carrier p.groupParameters) (F.order p.groupParameters)
        (R p) (Aux p) (K p) (D p) (PK p) (SK p) (Sig p))
    (St₁ St₂ : HandshakeParam F → Type) where
  /-- Each scheme uses the family's canonical generator `F.generator p.groupParameters`. -/
  hGen : ∀ p, (S p).g = F.generator p.groupParameters
  /-- Encoding of PQ KEM public keys at `p`. -/
  encPQPK : ∀ p, PQPK p ↪ List Bool
  /-- Encoding of PQ KEM secret keys at `p`. -/
  encPQSK : ∀ p, PQSK p ↪ List Bool
  /-- Encoding of PQ KEM ciphertexts at `p`. -/
  encPQCT : ∀ p, PQCT p ↪ List Bool
  /-- Encoding of PQ KEM shared secrets at `p`. -/
  encPQSS : ∀ p, PQSS p ↪ List Bool
  /-- Encoding of handshake nonces at `p`. -/
  encR : ∀ p, R p ↪ List Bool
  /-- Encoding of `EncryptedExtensions` / `Certificate` payloads at `p`. -/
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
  hUnifR : IsPPTOn (encHandshakeParam F) encBits (fun p => encR p <$> ProbComp.uniform (R p))
  /-- Uniform strict-PPT key sampler on `(1^n, d)`. -/
  hUnifK : IsPPTOn (encHandshakeParam F) encBits (fun p => encK p <$> ProbComp.uniform (K p))
  /-- Uniform strict-PPT PQ KEM key generation on `(1^n, d)`. -/
  hPQKeyGen : IsPPTOn (encHandshakeParam F) encBits
    (fun p => encProd (encPQPK p) (encPQSK p) <$> (S p).pqKEM.keyGen)
  /-- Uniform strict-PPT PQ KEM encapsulation on `(1^n, d, pqPK)`. -/
  hPQEncaps : IsPPTOn (encParamInput F PQPK encPQPK) encBits
    (fun x => encProd (encPQCT x.param) (encPQSS x.param) <$> (S x.param).pqKEM.encaps x.val)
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
  /-- Uniform poly-time hybrid `extractHybrid derivedEarly` on `(1^n, d, (ssPQ, z))`. -/
  hExtractHybrid : ComputableInPolyTime
    (fun x : ParamInput F (fun p => PQSS p × F.Carrier p.groupParameters) =>
      let (ssPQ, z) := x.val
      encK x.param ((S x.param).extractHybrid (S x.param).derivedEarly ssPQ z))
    (encParamInput F _ (fun p => encProd (encPQSS p) (F.encodeEmbedding p.groupParameters)))
    encBits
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
      let (k, lbl, dig) := x.val; encK x.param ((S x.param).expand k lbl dig))
    (encParamInput F _ (fun p => encProd (encK p) (encProd encTLS13Label (encD p)))) encBits
  /-- Uniform poly-time `hsHash` on `(1^n, d, (ch, sh))`. -/
  hHsHash : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        HybridClientHello (PQPK p) (F.Carrier p.groupParameters) (R p) ×
        HybridServerHello (PQCT p) (F.Carrier p.groupParameters) (R p)) =>
      let (ch, sh) := x.val; encD x.param ((S x.param).hsHash ch sh))
    (encParamInput F _ (fun p =>
      encProd (encHybridClientHello (encPQPK p) (F.encodeEmbedding p.groupParameters) (encR p))
        (encHybridServerHello (encPQCT p) (F.encodeEmbedding p.groupParameters) (encR p))))
    encBits
  /-- Uniform poly-time `cvSignMsg` on `(1^n, d, tCV)`. -/
  hCVSignMsg : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        HybridCVTranscript (PQPK p) (PQCT p) (F.Carrier p.groupParameters) (R p) (Aux p)) =>
      (S x.param).cvSignMsg x.val)
    (encParamInput F _ (fun p =>
      encHybridCVTranscript (encPQPK p) (encPQCT p)
        (F.encodeEmbedding p.groupParameters) (encR p) (encAux p)))
    encByteList
  /-- Uniform poly-time `finHash` on `(1^n, d, tFin)`. -/
  hFinHash : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        HybridFinTranscript (PQPK p) (PQCT p)
          (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)) =>
      encD x.param ((S x.param).finHash x.val))
    (encParamInput F _ (fun p =>
      encHybridFinTranscript (encPQPK p) (encPQCT p)
        (F.encodeEmbedding p.groupParameters) (encR p) (encAux p) (encSig p)))
    encBits
  /-- Uniform poly-time `apHash` on `(1^n, d, tFull)`. -/
  hApHash : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        HybridFullTranscript (PQPK p) (PQCT p)
          (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p)) =>
      encD x.param ((S x.param).apHash x.val))
    (encParamInput F _ (fun p =>
      encHybridFullTranscript (encPQPK p) (encPQCT p)
        (F.encodeEmbedding p.groupParameters) (encR p) (encAux p) (encSig p) (encK p)))
    encBits
  /-- Uniform poly-time `encodeCVTranscript` on `(1^n, d, tCV)`. -/
  hEncodeCV : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        HybridCVTranscript (PQPK p) (PQCT p) (F.Carrier p.groupParameters) (R p) (Aux p)) =>
      (S x.param).wire.encodeCVTranscript x.val)
    (encParamInput F _ (fun p =>
      encHybridCVTranscript (encPQPK p) (encPQCT p)
        (F.encodeEmbedding p.groupParameters) (encR p) (encAux p)))
    encByteList
  /-- Uniform poly-time `encodeFinTranscript` on `(1^n, d, tFin)`. -/
  hEncodeFin : ComputableInPolyTime
    (fun x : ParamInput F (fun p =>
        HybridFinTranscript (PQPK p) (PQCT p)
          (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p)) =>
      (S x.param).wire.encodeFinTranscript x.val)
    (encParamInput F _ (fun p =>
      encHybridFinTranscript (encPQPK p) (encPQCT p)
        (F.encodeEmbedding p.groupParameters) (encR p) (encAux p) (encSig p)))
    encByteList
  /-- Uniform poly-time `Finished` MAC on `(1^n, d, (k, dig))`. -/
  hMac : ComputableInPolyTime
    (fun x : ParamInput F (fun p => K p × D p) =>
      let (k, dig) := x.val; encK x.param ((S x.param).mac k dig))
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
      let (pk, m, σ) := x.val; (S x.param).sigVerify pk m σ)
    (encParamInput F _ (fun p => encProd (encPK p) (encProd encByteList (encSig p)))) encBool

section HybridAuxStructs

variable {PQPK PQSK PQCT PQSS G R K PK SK : Type} {q : ℕ}

private structure HybridStageArgs (PQPK PQCT G R K PK SK : Type) where
  pk : PK
  sk : SK
  rC : R
  rS : R
  pqPK : PQPK
  pqCT : PQCT
  shareC : G
  shareS : G
  fk : K
  dHS : K

private enc_structure encHybridStageArgs
    (encPQPK : PQPK ↪ List Bool) (encPQCT : PQCT ↪ List Bool)
    (encG : G ↪ List Bool) (encR : R ↪ List Bool)
    (encK : K ↪ List Bool) (encPK : PK ↪ List Bool) (encSK : SK ↪ List Bool) :
    HybridStageArgs PQPK PQCT G R K PK SK where
  pk : encPK, sk : encSK, rC : encR, rS : encR, pqPK : encPQPK, pqCT : encPQCT,
  shareC : encG, shareS : encG, fk : encK, dHS : encK

private structure HybridFullDraws (PQPK PQSK PQCT PQSS : Type) (q : ℕ) (R PK SK : Type) where
  pk : PK
  sk : SK
  pqPK : PQPK
  pqSK : PQSK
  pqCT : PQCT
  pqSS : PQSS
  x : ZMod q
  y : ZMod q
  rC : R
  rS : R

private enc_structure encHybridFullDraws
    (encPQPK : PQPK ↪ List Bool) (encPQSK : PQSK ↪ List Bool)
    (encPQCT : PQCT ↪ List Bool) (encPQSS : PQSS ↪ List Bool)
    (encExp : ZMod q ↪ List Bool) (encR : R ↪ List Bool)
    (encPK : PK ↪ List Bool) (encSK : SK ↪ List Bool) :
    HybridFullDraws PQPK PQSK PQCT PQSS q R PK SK where
  pk : encPK, sk : encSK, pqPK : encPQPK, pqSK : encPQSK, pqCT : encPQCT, pqSS : encPQSS,
  x : encExp, y : encExp, rC : encR, rS : encR

private structure HybridBaseDraws (PQPK PQSK : Type) (q : ℕ) (R PK SK : Type) where
  pk : PK
  sk : SK
  pqPK : PQPK
  pqSK : PQSK
  x : ZMod q
  y : ZMod q
  rC : R
  rS : R

private enc_structure encHybridBaseDraws
    (encPQPK : PQPK ↪ List Bool) (encPQSK : PQSK ↪ List Bool)
    (encExp : ZMod q ↪ List Bool) (encR : R ↪ List Bool)
    (encPK : PK ↪ List Bool) (encSK : SK ↪ List Bool) :
    HybridBaseDraws PQPK PQSK q R PK SK where
  pk : encPK, sk : encSK, pqPK : encPQPK, pqSK : encPQSK,
  x : encExp, y : encExp, rC : encR, rS : encR

end HybridAuxStructs

section HybridCerts

variable {F : PrimeOrderGroupFamily}
  {PQPK PQSK PQCT PQSS R Aux K D PK SK Sig St₁ St₂ : HandshakeParam F → Type}
  [∀ p, Fintype (R p)] [∀ p, Nonempty (R p)] [∀ p, Fintype (K p)] [∀ p, Nonempty (K p)]
  {S : ∀ p : HandshakeParam F,
    TLS13HybridScheme (PQPK p) (PQSK p) (PQCT p) (PQSS p)
      (F.Carrier p.groupParameters) (F.order p.groupParameters)
      (R p) (Aux p) (K p) (D p) (PK p) (SK p) (Sig p)}
  (ctx : TLS13HybridEncCtx F S St₁ St₂)

/-- Group-element encoding at `p` for `ctx`. -/
abbrev TLS13HybridEncCtx.encG (_ : TLS13HybridEncCtx F S St₁ St₂) (p : HandshakeParam F) :=
  F.encodeEmbedding p.groupParameters
/-- Hybrid `ClientHello` encoding at `p` for `ctx`. -/
abbrev TLS13HybridEncCtx.encCH (p : HandshakeParam F) :=
  encHybridClientHello (ctx.encPQPK p) (ctx.encG p) (ctx.encR p)
/-- Hybrid `ServerHello` encoding at `p` for `ctx`. -/
abbrev TLS13HybridEncCtx.encSH (p : HandshakeParam F) :=
  encHybridServerHello (ctx.encPQCT p) (ctx.encG p) (ctx.encR p)
/-- Hybrid `ServerFlight` encoding at `p` for `ctx`. -/
abbrev TLS13HybridEncCtx.encFl (p : HandshakeParam F) :=
  encHybridServerFlight (ctx.encPQCT p) (ctx.encG p) (ctx.encR p)
    (ctx.encAux p) (ctx.encSig p) (ctx.encK p)
/-- `HybridMatchedInput` encoding at `p` for `ctx`. -/
abbrev TLS13HybridEncCtx.encMI (p : HandshakeParam F) :=
  encHybridMatchedInput (ctx.encPQPK p) (ctx.encPQCT p) (ctx.encG p) (ctx.encR p)
    (ctx.encAux p) (ctx.encSig p) (ctx.encK p) (ctx.encSK p) (ctx.encSt₂ p)
/-- `HybridBindMACState` encoding at `p` for `ctx`. -/
abbrev TLS13HybridEncCtx.encMS (p : HandshakeParam F) :=
  encHybridBindMACState (ctx.encPQPK p) (ctx.encPQCT p) (ctx.encG p) (ctx.encR p)
    (ctx.encSig p) (ctx.encSt₁ p)
/-- `KEM.Challenge` encoding at `p` for `ctx`. -/
abbrev TLS13HybridEncCtx.encPQChal (p : HandshakeParam F) :=
  encKEMChallengeStruct (ctx.encPQPK p) (ctx.encPQCT p) (ctx.encPQSS p)
/-- Parameter-indexed MITM phase-1 input `(1^n, d, (pk, ch))`. -/
abbrev TLS13HybridEncCtx.encPhase1In :=
  encParamInput F
    (fun p => PK p × HybridClientHello (PQPK p) (F.Carrier p.groupParameters) (R p))
    (fun p => encProd (ctx.encPK p) (ctx.encCH p))
/-- MITM phase-1 output `(ch', st₁)` encoding at `p`. -/
abbrev TLS13HybridEncCtx.encPhase1Out (p : HandshakeParam F) :=
  encProd (ctx.encCH p) (ctx.encSt₁ p)
/-- Parameter-indexed MITM phase-2 input `(1^n, d, (st₁, flOpt))`. -/
abbrev TLS13HybridEncCtx.encPhase2In :=
  encParamInput F
    (fun p => St₁ p × Option
      (HybridServerFlight (PQCT p) (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p)))
    (fun p => encProd (ctx.encSt₁ p) (encOption (ctx.encFl p)))
/-- MITM phase-2 output `(fl', st₂)` encoding at `p`. -/
abbrev TLS13HybridEncCtx.encPhase2Out (p : HandshakeParam F) :=
  encProd (ctx.encFl p) (ctx.encSt₂ p)
/-- Parameter-indexed forward-secrecy phase-3 input `(1^n, d, (st₂, sk, out))`. -/
abbrev TLS13HybridEncCtx.encFSPhase3In :=
  encParamInput F (fun p => St₂ p × SK p × Option (K p × K p))
    (fun p => encProd (ctx.encSt₂ p)
      (encProd (ctx.encSK p) (encOption (encProd (ctx.encK p) (ctx.encK p)))))
/-- Parameter-indexed `HybridMatchedInput` input `(1^n, d, inp)`. -/
abbrev TLS13HybridEncCtx.encMatchedIn :=
  encParamInput F
    (fun p => TLS13HybridScheme.HybridMatchedInput (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p))
    ctx.encMI
/-- Parameter-indexed PQ KEM challenge input `(1^n, d, chal)`. -/
abbrev TLS13HybridEncCtx.encPQChalIn :=
  encParamInput F (fun p => KEM.Challenge (PQPK p) (PQCT p) (PQSS p)) ctx.encPQChal
/-- Parameter-indexed key input `(1^n, d, k)`. -/
abbrev TLS13HybridEncCtx.encKeyIn := encParamInput F K ctx.encK
/-- Parameter-indexed verification-key input `(1^n, d, pk)`. -/
abbrev TLS13HybridEncCtx.encPKIn := encParamInput F PK ctx.encPK
/-- Parameter-indexed MAC-guess input `(1^n, d, (st, tag))`. -/
abbrev TLS13HybridEncCtx.encMACGuessIn :=
  encParamInput F
    (fun p => TLS13HybridScheme.HybridBindMACState (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Sig p) (St₁ p) × K p)
    (fun p => encProd (ctx.encMS p) (ctx.encK p))
/-- Parameter-indexed group-element oracle query `(1^n, d, z)` for `hybridToDualPRFLeft`. -/
abbrev TLS13HybridEncCtx.encGroupQueryIn :=
  encParamInput F (fun p => F.Carrier p.groupParameters) ctx.encG
/-- Parameter-indexed PQ shared-secret oracle query `(1^n, d, ssPQ)` for `hybridToDualPRFRight`. -/
abbrev TLS13HybridEncCtx.encPQSSQueryIn := encParamInput F PQSS ctx.encPQSS
/-- Parameter-indexed `expand` PRF oracle query `(1^n, d, (lbl, dig))`. -/
abbrev TLS13HybridEncCtx.encExpandQueryIn :=
  encParamInput F (fun p => TLS13Label × D p) (fun p => encProd encTLS13Label (ctx.encD p))
/-- Parameter-indexed signing oracle query `(1^n, d, msg)`. -/
abbrev TLS13HybridEncCtx.encSigQueryIn (_ : TLS13HybridEncCtx F S St₁ St₂) :=
  encParamInput F (fun _ => List Byte) (fun _ => encByteList)

/-! #### Private hybrid dependent helpers -/

private abbrev hExp (p : HandshakeParam F) :
    ZMod (F.order p.groupParameters) ↪ List Bool :=
  F.encScalar p.groupParameters

private abbrev hCV (p : HandshakeParam F) :
    HybridCVTranscript (PQPK p) (PQCT p) (F.Carrier p.groupParameters) (R p) (Aux p) ↪ List Bool :=
  encHybridCVTranscript (ctx.encPQPK p) (ctx.encPQCT p) (ctx.encG p) (ctx.encR p) (ctx.encAux p)

private abbrev hFin (p : HandshakeParam F) :
    HybridFinTranscript (PQPK p) (PQCT p) (F.Carrier p.groupParameters)
      (R p) (Aux p) (Sig p) ↪ List Bool :=
  encHybridFinTranscript (ctx.encPQPK p) (ctx.encPQCT p)
    (ctx.encG p) (ctx.encR p) (ctx.encAux p) (ctx.encSig p)

private abbrev hFull (p : HandshakeParam F) :
    HybridFullTranscript (PQPK p) (PQCT p) (F.Carrier p.groupParameters)
      (R p) (Aux p) (Sig p) (K p) ↪ List Bool :=
  encHybridFullTranscript (ctx.encPQPK p) (ctx.encPQCT p)
    (ctx.encG p) (ctx.encR p) (ctx.encAux p) (ctx.encSig p) (ctx.encK p)

private abbrev encHStage (p : HandshakeParam F) :
    HybridStageArgs (PQPK p) (PQCT p) (F.Carrier p.groupParameters)
      (R p) (K p) (PK p) (SK p) ↪ List Bool :=
  encHybridStageArgs (ctx.encPQPK p) (ctx.encPQCT p) (ctx.encG p) (ctx.encR p)
    (ctx.encK p) (ctx.encPK p) (ctx.encSK p)

private abbrev encHStageIn :=
  encParamInput F
    (fun p => HybridStageArgs (PQPK p) (PQCT p) (F.Carrier p.groupParameters)
      (R p) (K p) (PK p) (SK p))
    (encHStage ctx)

private abbrev encHFullDraws (p : HandshakeParam F) :=
  encHybridFullDraws (ctx.encPQPK p) (ctx.encPQSK p) (ctx.encPQCT p) (ctx.encPQSS p)
    (hExp p) (ctx.encR p) (ctx.encPK p) (ctx.encSK p)

private abbrev encHBaseDraws (p : HandshakeParam F) :=
  encHybridBaseDraws (ctx.encPQPK p) (ctx.encPQSK p)
    (hExp p) (ctx.encR p) (ctx.encPK p) (ctx.encSK p)

private theorem hpGenSmul {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {k : ∀ a, ZMod (F.order (p a).groupParameters)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hk : ComputableInPolyTime (fun a => hExp (p a) (k a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encG (p a) (k a • (S (p a)).g)) enc encBits :=
  (PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul_generator
    ((encHandshakeParam_groupParameters_polyTime F .id').comp hp) hk).of_enc_eq fun a => by
      rw [ctx.hGen]; rfl

private theorem hpProdSmul {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F} {x y : ∀ a, ZMod (F.order (p a).groupParameters)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hx : ComputableInPolyTime (fun a => hExp (p a) (x a)) enc encBits)
    (hy : ComputableInPolyTime (fun a => hExp (p a) (y a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encG (p a) ((x a * y a) • (S (p a)).g)) enc encBits :=
  (PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul
    ((encHandshakeParam_groupParameters_polyTime F .id').comp hp) hx (hpGenSmul ctx hp
      hy)).of_enc_eq fun a => by rw [smul_smul]; rfl

private theorem hServerDHBad [∀ d, DecidableEq (F.Carrier d)]
    {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {y : ∀ a, ZMod (F.order (p a).groupParameters)}
    {ch' : ∀ a, HybridClientHello (PQPK (p a)) (F.Carrier (p a).groupParameters) (R (p a))}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hy : ComputableInPolyTime (fun a => hExp (p a) (y a)) enc encBits)
    (hch' : ComputableInPolyTime (fun a => ctx.encCH (p a) (ch' a)) enc encBits) :
    ComputableInPolyTime (fun a =>
      decide ((ch' a).tradShare = 0 ∨ y a • (S (p a)).g = 0 ∨ y a • (ch' a).tradShare = 0))
      enc encBool := by
  have hzero : ComputableInPolyTime
      (fun a => ctx.encG (p a) (0 : F.Carrier (p a).groupParameters)) enc encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_zero
      ((encHandshakeParam_groupParameters_polyTime F .id').comp hp)
  have htr : ComputableInPolyTime (fun a => ctx.encG (p a) (ch' a).tradShare) enc encBits :=
    encProd_snd (encProd_snd (hch'.of_enc_eq fun _ => rfl))
  have hshTrad := hpGenSmul ctx hp hy
  have hdh := PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul
    ((encHandshakeParam_groupParameters_polyTime F .id').comp hp) hy htr
  have h1 := decide_eq_of_enc htr hzero
  have h2 := decide_eq_of_enc hshTrad hzero
  have h3 := decide_eq_of_enc hdh hzero
  exact ((by realize_ppt : ComputableInPolyTime
    (fun a => decide ((ch' a).tradShare = 0) ||
      (decide (y a • (S (p a)).g = 0) || decide (y a • (ch' a).tradShare = 0)))
    enc encBool).of_enc_eq fun _ =>
    congrArg encBool (Bool.eq_iff_iff.mpr (by
      simp only [Bool.or_eq_true, decide_eq_true_eq])))

private theorem hCHMk {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {rC : ∀ a, R (p a)} {pqPK : ∀ a, PQPK (p a)} {X : ∀ a, F.Carrier (p a).groupParameters}
    (hrC : ComputableInPolyTime (fun a => ctx.encR (p a) (rC a)) enc encBits)
    (hpqPK : ComputableInPolyTime (fun a => ctx.encPQPK (p a) (pqPK a)) enc encBits)
    (hX : ComputableInPolyTime (fun a => ctx.encG (p a) (X a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encCH (p a) ⟨rC a, pqPK a, X a⟩) enc encBits :=
  (encProd_mk hrC (encProd_mk hpqPK hX)).of_enc_eq fun _ => rfl

private theorem hCHPQPK {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {ch : ∀ a, HybridClientHello (PQPK (p a)) (F.Carrier (p a).groupParameters) (R (p a))}
    (hch : ComputableInPolyTime (fun a => ctx.encCH (p a) (ch a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encPQPK (p a) (ch a).pqPK) enc encBits :=
  encProd_fst (encProd_snd (hch.of_enc_eq (g := fun a =>
    encProd (ctx.encR (p a)) (encProd (ctx.encPQPK (p a)) (ctx.encG (p a)))
      ((ch a).clientRandom, (ch a).pqPK, (ch a).tradShare)) fun _ => rfl))

private theorem hSHMk {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {rS : ∀ a, R (p a)} {pqCT : ∀ a, PQCT (p a)} {Y : ∀ a, F.Carrier (p a).groupParameters}
    (hrS : ComputableInPolyTime (fun a => ctx.encR (p a) (rS a)) enc encBits)
    (hpqCT : ComputableInPolyTime (fun a => ctx.encPQCT (p a) (pqCT a)) enc encBits)
    (hY : ComputableInPolyTime (fun a => ctx.encG (p a) (Y a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encSH (p a) ⟨rS a, pqCT a, Y a⟩) enc encBits :=
  (encProd_mk hrS (encProd_mk hpqCT hY)).of_enc_eq fun _ => rfl

private theorem hCVMk {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {ch : ∀ a, HybridClientHello (PQPK (p a)) (F.Carrier (p a).groupParameters) (R (p a))}
    {sh : ∀ a, HybridServerHello (PQCT (p a)) (F.Carrier (p a).groupParameters) (R (p a))}
    {ee cert : ∀ a, Aux (p a)}
    (hch : ComputableInPolyTime (fun a => ctx.encCH (p a) (ch a)) enc encBits)
    (hsh : ComputableInPolyTime (fun a => ctx.encSH (p a) (sh a)) enc encBits)
    (hee : ComputableInPolyTime (fun a => ctx.encAux (p a) (ee a)) enc encBits)
    (hcert : ComputableInPolyTime (fun a => ctx.encAux (p a) (cert a)) enc encBits) :
    ComputableInPolyTime (fun a => hCV ctx (p a) ⟨ch a, sh a, ee a, cert a⟩) enc encBits :=
  (encProd_mk hch (encProd_mk hsh (encProd_mk hee hcert))).of_enc_eq fun _ => rfl

private theorem hFinMk {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {cv : ∀ a, HybridCVTranscript (PQPK (p a)) (PQCT (p a))
      (F.Carrier (p a).groupParameters) (R (p a)) (Aux (p a))}
    {sig : ∀ a, Sig (p a)}
    (hcv : ComputableInPolyTime (fun a => hCV ctx (p a) (cv a)) enc encBits)
    (hsig : ComputableInPolyTime (fun a => ctx.encSig (p a) (sig a)) enc encBits) :
    ComputableInPolyTime (fun a => hFin ctx (p a) ⟨cv a, sig a⟩) enc encBits :=
  (encProd_mk hcv hsig).of_enc_eq fun _ => rfl

private theorem hFinCV {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {t : ∀ a, HybridFinTranscript (PQPK (p a)) (PQCT (p a))
      (F.Carrier (p a).groupParameters) (R (p a)) (Aux (p a)) (Sig (p a))}
    (ht : ComputableInPolyTime (fun a => hFin ctx (p a) (t a)) enc encBits) :
    ComputableInPolyTime (fun a => hCV ctx (p a) (t a).cv) enc encBits :=
  encProd_fst (ht.of_enc_eq (g := fun a =>
    encProd (hCV ctx (p a)) (ctx.encSig (p a)) ((t a).cv, (t a).certVerify)) fun _ => rfl)

private theorem hFullMk {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {t : ∀ a, HybridFinTranscript (PQPK (p a)) (PQCT (p a))
      (F.Carrier (p a).groupParameters) (R (p a)) (Aux (p a)) (Sig (p a))}
    {fin : ∀ a, K (p a)}
    (ht : ComputableInPolyTime (fun a => hFin ctx (p a) (t a)) enc encBits)
    (hfin : ComputableInPolyTime (fun a => ctx.encK (p a) (fin a)) enc encBits) :
    ComputableInPolyTime (fun a => hFull ctx (p a) ⟨t a, fin a⟩) enc encBits :=
  (encProd_mk ht hfin).of_enc_eq fun _ => rfl

private theorem hFlMk {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {sh : ∀ a, HybridServerHello (PQCT (p a)) (F.Carrier (p a).groupParameters) (R (p a))}
    {ee cert : ∀ a, Aux (p a)} {sig : ∀ a, Sig (p a)} {fin : ∀ a, K (p a)}
    (hsh : ComputableInPolyTime (fun a => ctx.encSH (p a) (sh a)) enc encBits)
    (hee : ComputableInPolyTime (fun a => ctx.encAux (p a) (ee a)) enc encBits)
    (hcert : ComputableInPolyTime (fun a => ctx.encAux (p a) (cert a)) enc encBits)
    (hsig : ComputableInPolyTime (fun a => ctx.encSig (p a) (sig a)) enc encBits)
    (hfin : ComputableInPolyTime (fun a => ctx.encK (p a) (fin a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encFl (p a) ⟨sh a, ee a, cert a, sig a, fin a⟩)
      enc encBits :=
  (encProd_mk hsh (encProd_mk hee (encProd_mk hcert (encProd_mk hsig hfin)))).of_enc_eq
    fun _ => rfl

private theorem hMSMk {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {ch : ∀ a, HybridClientHello (PQPK (p a)) (F.Carrier (p a).groupParameters) (R (p a))}
    {sh : ∀ a, HybridServerHello (PQCT (p a)) (F.Carrier (p a).groupParameters) (R (p a))}
    {sig : ∀ a, Sig (p a)} {st₁ : ∀ a, St₁ (p a)}
    (hch : ComputableInPolyTime (fun a => ctx.encCH (p a) (ch a)) enc encBits)
    (hsh : ComputableInPolyTime (fun a => ctx.encSH (p a) (sh a)) enc encBits)
    (hsig : ComputableInPolyTime (fun a => ctx.encSig (p a) (sig a)) enc encBits)
    (hst₁ : ComputableInPolyTime (fun a => ctx.encSt₁ (p a) (st₁ a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encMS (p a) ⟨ch a, sh a, sig a, st₁ a⟩) enc encBits :=
  (encProd_mk hch (encProd_mk hsh (encProd_mk hsig hst₁))).of_enc_eq fun _ => rfl

private noncomputable def hybridNonceDraws (p : HandshakeParam F) :
    ProbComp (ZMod (F.order p.groupParameters) × ZMod (F.order p.groupParameters) ×
      R p × R p) := do
  let x ← F.familySampleNonzeroExp p.secParam p.groupParameters
  let y ← F.familySampleNonzeroExp p.secParam p.groupParameters
  let rC ← $ᵗ R p
  let rS ← $ᵗ R p
  return (x, y, rC, rS)

private theorem isPPTOn_hybridNonceDraws :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encProd (hExp p) (encProd (hExp p) (encProd (ctx.encR p) (ctx.encR p))) <$>
        hybridNonceDraws (F := F) (R := R) p) := by
  have hs := F.isPPTOn_familySampleNonzeroExp
    (encHandshakeParam_secParam_polyTime F ComputableInPolyTime.id')
    (encHandshakeParam_groupParameters_polyTime F ComputableInPolyTime.id')
  refine ((hs.prod_indep (hs.prod_indep (ctx.hUnifR.prod_indep ctx.hUnifR))).map
    ComputableInPolyTime.id'.encoding_comp).congr fun _ => ?_
  simp only [hybridNonceDraws, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_map, Function.comp_def, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]
  rfl

private noncomputable def hybridBaseDraws (p : HandshakeParam F) :
    ProbComp (HybridBaseDraws (PQPK p) (PQSK p) (F.order p.groupParameters)
      (R p) (PK p) (SK p)) := do
  let (pk, sk) ← (S p).sigKeyGen
  let pqKeys ← (S p).pqKEM.keyGen
  let x ← F.familySampleNonzeroExp p.secParam p.groupParameters
  let y ← F.familySampleNonzeroExp p.secParam p.groupParameters
  let rC ← $ᵗ R p
  let rS ← $ᵗ R p
  return ⟨pk, sk, pqKeys.1, pqKeys.2, x, y, rC, rS⟩

private noncomputable def hybridFullDraws (p : HandshakeParam F) :
    ProbComp (HybridFullDraws (PQPK p) (PQSK p) (PQCT p) (PQSS p)
      (F.order p.groupParameters) (R p) (PK p) (SK p)) := do
  let (pk, sk) ← (S p).sigKeyGen
  let pqKeys ← (S p).pqKEM.keyGen
  let enc ← (S p).pqKEM.encaps pqKeys.1
  let x ← F.familySampleNonzeroExp p.secParam p.groupParameters
  let y ← F.familySampleNonzeroExp p.secParam p.groupParameters
  let rC ← $ᵗ R p
  let rS ← $ᵗ R p
  return ⟨pk, sk, pqKeys.1, pqKeys.2, enc.1, enc.2, x, y, rC, rS⟩

private theorem isPPTOn_hybridBaseDraws :
    IsPPTOn (encHandshakeParam F) encBits
      (fun p => encHBaseDraws ctx p <$> hybridBaseDraws (S := S) p) := by
  have hProg : IsPPTOn (encHandshakeParam F) encBits (fun p => do
      let (pk, sk) ← (S p).sigKeyGen
      let pqKeys ← (S p).pqKEM.keyGen
      let (x, y, rC, rS) ← hybridNonceDraws (F := F) (R := R) p
      return encHBaseDraws ctx p ⟨pk, sk, pqKeys.1, pqKeys.2, x, y, rC, rS⟩) :=
    IsPPTOn.dbind_param ComputableInPolyTime.id' ctx.hSigKeyGen fun s1 hkeys =>
    IsPPTOn.dbind_param s1 ctx.hPQKeyGen fun s2 hpq =>
    IsPPTOn.dbind_param (s1.comp s2) (isPPTOn_hybridNonceDraws ctx) fun s3 hnr =>
      ((encProd_mk (encProd_fst (hkeys.comp (s2.comp s3))) (encProd_mk
        (encProd_snd (hkeys.comp (s2.comp s3))) (encProd_mk (encProd_fst (hpq.comp s3))
        (encProd_mk (encProd_snd (hpq.comp s3)) hnr)))).of_enc_eq fun _ => rfl).isPPTOn
  refine hProg.congr fun _ => ?_
  simp only [hybridBaseDraws, hybridNonceDraws, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]

private theorem isPPTOn_hybridFullDraws :
    IsPPTOn (encHandshakeParam F) encBits
      (fun p => encHFullDraws ctx p <$> hybridFullDraws (S := S) p) := by
  have hProg : IsPPTOn (encHandshakeParam F) encBits (fun p => do
      let (pk, sk) ← (S p).sigKeyGen
      let pqKeys ← (S p).pqKEM.keyGen
      let enc ← (S p).pqKEM.encaps pqKeys.1
      let (x, y, rC, rS) ← hybridNonceDraws (F := F) (R := R) p
      return encHFullDraws ctx p ⟨pk, sk, pqKeys.1, pqKeys.2, enc.1, enc.2, x, y, rC, rS⟩) := by
    refine IsPPTOn.dbind_param ComputableInPolyTime.id' ctx.hSigKeyGen fun s1 hkeys => ?_
    refine IsPPTOn.dbind_param s1 ctx.hPQKeyGen fun s2 hpq => ?_
    refine IsPPTOn.dbind (ctx.hPQEncaps.preprocess (encParamInput_mk_polyTime F _ _ (s1.comp s2)
      (encProd_fst hpq)))
      fun s3 henc => ?_
    refine IsPPTOn.dbind_param ((s1.comp s2).comp s3)
      (isPPTOn_hybridNonceDraws ctx) fun s4 hnr => ?_
    have hk' := hkeys.comp (s2.comp (s3.comp s4))
    have hpq' := hpq.comp (s3.comp s4)
    have henc' := henc.comp s4
    exact ((encProd_mk (encProd_fst hk') (encProd_mk (encProd_snd hk')
      (encProd_mk (encProd_fst hpq') (encProd_mk (encProd_snd hpq')
        (encProd_mk (encProd_fst henc') (encProd_mk (encProd_snd henc') hnr)))))).of_enc_eq
      fun _ => rfl).isPPTOn
  refine hProg.congr fun _ => ?_
  simp only [hybridFullDraws, hybridNonceDraws, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind, PMF.pure_map]

private theorem hMatchFields {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {inp : ∀ a, TLS13HybridScheme.HybridMatchedInput (PQPK (p a)) (PQCT (p a))
      (F.Carrier (p a).groupParameters) (R (p a)) (Aux (p a)) (Sig (p a))
      (K (p a)) (SK (p a)) (St₂ (p a))}
    (h : ComputableInPolyTime (fun a => ctx.encMI (p a) (inp a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encSt₂ (p a) (inp a).state) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encSK (p a) (inp a).sk) enc encBits ∧
    ComputableInPolyTime (fun a => hFull ctx (p a) (inp a).serverTranscript) enc encBits ∧
    ComputableInPolyTime (fun a => hFull ctx (p a) (inp a).clientTranscript) enc encBits ∧
    ComputableInPolyTime (fun a => (inp a).sigValid) enc encBool ∧
    ComputableInPolyTime (fun a => ctx.encK (p a) (inp a).finishedKey) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encK (p a) (inp a).derivedHandshake) enc encBits := by
  have h1 := h.of_enc_eq (g := fun a => encProd (ctx.encSt₂ (p a)) (encProd (ctx.encSK (p a))
    (encProd (hFull ctx (p a)) (encProd (hFull ctx (p a))
      (encProd encBool (encProd (ctx.encK (p a)) (ctx.encK (p a)))))))
    ((inp a).state, (inp a).sk, (inp a).serverTranscript, (inp a).clientTranscript,
      (inp a).sigValid, (inp a).finishedKey, (inp a).derivedHandshake)) fun _ => rfl
  have r1 := encProd_snd h1; have r2 := encProd_snd r1; have r3 := encProd_snd r2
  have r4 := encProd_snd r3; have r5 := encProd_snd r4
  exact ⟨encProd_fst h1, encProd_fst r1, encProd_fst r2, encProd_fst r3,
    (encProd_fst r4).of_enc_eq fun _ => rfl, encProd_fst r5, encProd_snd r5⟩

private theorem hFullFields {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {t : ∀ a, HybridFullTranscript (PQPK (p a)) (PQCT (p a))
      (F.Carrier (p a).groupParameters) (R (p a)) (Aux (p a)) (Sig (p a)) (K (p a))}
    (h : ComputableInPolyTime (fun a => hFull ctx (p a) (t a)) enc encBits) :
    ComputableInPolyTime (fun a => hFin ctx (p a) (t a).fin) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encK (p a) (t a).finished) enc encBits := by
  have h1 := h.of_enc_eq (g := fun a =>
    encProd (hFin ctx (p a)) (ctx.encK (p a)) ((t a).fin, (t a).finished)) fun _ => rfl
  exact ⟨encProd_fst h1, encProd_snd h1⟩

private theorem hFlFields {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {fl : ∀ a, HybridServerFlight (PQCT (p a))
      (F.Carrier (p a).groupParameters) (R (p a)) (Aux (p a)) (Sig (p a)) (K (p a))}
    (h : ComputableInPolyTime (fun a => ctx.encFl (p a) (fl a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encSH (p a) (fl a).sh) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encAux (p a) (fl a).ee) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encAux (p a) (fl a).cert) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encSig (p a) (fl a).certVerify) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encK (p a) (fl a).finished) enc encBits := by
  have h1 := h.of_enc_eq (g := fun a => encProd (ctx.encSH (p a)) (encProd (ctx.encAux (p a))
    (encProd (ctx.encAux (p a)) (encProd (ctx.encSig (p a)) (ctx.encK (p a)))))
    ((fl a).sh, (fl a).ee, (fl a).cert, (fl a).certVerify, (fl a).finished)) fun _ => rfl
  have r1 := encProd_snd h1; have r2 := encProd_snd r1; have r3 := encProd_snd r2
  exact ⟨encProd_fst h1, encProd_fst r1, encProd_fst r2, encProd_fst r3, encProd_snd r3⟩

private theorem hStageFields {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {a : ∀ z, HybridStageArgs (PQPK (p z)) (PQCT (p z))
      (F.Carrier (p z).groupParameters) (R (p z)) (K (p z)) (PK (p z)) (SK (p z))}
    (h : ComputableInPolyTime (fun z => encHStage ctx (p z) (a z)) enc encBits) :
    ComputableInPolyTime (fun z => ctx.encPK (p z) (a z).pk) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encSK (p z) (a z).sk) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encR (p z) (a z).rC) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encR (p z) (a z).rS) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encPQPK (p z) (a z).pqPK) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encPQCT (p z) (a z).pqCT) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encG (p z) (a z).shareC) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encG (p z) (a z).shareS) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encK (p z) (a z).fk) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encK (p z) (a z).dHS) enc encBits := by
  have h1 := h.of_enc_eq (g := fun z => encProd (ctx.encPK (p z)) (encProd (ctx.encSK (p z))
    (encProd (ctx.encR (p z)) (encProd (ctx.encR (p z)) (encProd (ctx.encPQPK (p z))
      (encProd (ctx.encPQCT (p z)) (encProd (ctx.encG (p z)) (encProd (ctx.encG (p z))
        (encProd (ctx.encK (p z)) (ctx.encK (p z))))))))))
    ((a z).pk, (a z).sk, (a z).rC, (a z).rS, (a z).pqPK, (a z).pqCT,
      (a z).shareC, (a z).shareS, (a z).fk, (a z).dHS)) fun _ => rfl
  have r1 := encProd_snd h1; have r2 := encProd_snd r1; have r3 := encProd_snd r2
  have r4 := encProd_snd r3; have r5 := encProd_snd r4; have r6 := encProd_snd r5
  have r7 := encProd_snd r6; have r8 := encProd_snd r7
  exact ⟨encProd_fst h1, encProd_fst r1, encProd_fst r2, encProd_fst r3, encProd_fst r4,
    encProd_fst r5, encProd_fst r6, encProd_fst r7, encProd_fst r8, encProd_snd r8⟩

private theorem hStageMk {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {pk : ∀ z, PK (p z)} {sk : ∀ z, SK (p z)} {rC rS : ∀ z, R (p z)}
    {pqPK : ∀ z, PQPK (p z)} {pqCT : ∀ z, PQCT (p z)}
    {X Y : ∀ z, F.Carrier (p z).groupParameters} {fk dHS : ∀ z, K (p z)}
    (hpk : ComputableInPolyTime (fun z => ctx.encPK (p z) (pk z)) enc encBits)
    (hsk : ComputableInPolyTime (fun z => ctx.encSK (p z) (sk z)) enc encBits)
    (hrC : ComputableInPolyTime (fun z => ctx.encR (p z) (rC z)) enc encBits)
    (hrS : ComputableInPolyTime (fun z => ctx.encR (p z) (rS z)) enc encBits)
    (hpqPK : ComputableInPolyTime (fun z => ctx.encPQPK (p z) (pqPK z)) enc encBits)
    (hpqCT : ComputableInPolyTime (fun z => ctx.encPQCT (p z) (pqCT z)) enc encBits)
    (hX : ComputableInPolyTime (fun z => ctx.encG (p z) (X z)) enc encBits)
    (hY : ComputableInPolyTime (fun z => ctx.encG (p z) (Y z)) enc encBits)
    (hfk : ComputableInPolyTime (fun z => ctx.encK (p z) (fk z)) enc encBits)
    (hdHS : ComputableInPolyTime (fun z => ctx.encK (p z) (dHS z)) enc encBits) :
    ComputableInPolyTime (fun z => encHStage ctx (p z)
      ⟨pk z, sk z, rC z, rS z, pqPK z, pqCT z, X z, Y z, fk z, dHS z⟩) enc encBits :=
  (encProd_mk hpk (encProd_mk hsk (encProd_mk hrC (encProd_mk hrS (encProd_mk hpqPK
    (encProd_mk hpqCT (encProd_mk hX (encProd_mk hY (encProd_mk hfk hdHS))))))))).of_enc_eq
    fun _ => rfl

private theorem hFullDrawFields {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {b : ∀ z, HybridFullDraws (PQPK (p z)) (PQSK (p z)) (PQCT (p z)) (PQSS (p z))
      (F.order (p z).groupParameters) (R (p z)) (PK (p z)) (SK (p z))}
    (h : ComputableInPolyTime (fun z => encHFullDraws ctx (p z) (b z)) enc encBits) :
    ComputableInPolyTime (fun z => ctx.encPK (p z) (b z).pk) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encSK (p z) (b z).sk) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encPQPK (p z) (b z).pqPK) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encPQCT (p z) (b z).pqCT) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encPQSS (p z) (b z).pqSS) enc encBits ∧
    ComputableInPolyTime (fun z => hExp (p z) (b z).x) enc encBits ∧
    ComputableInPolyTime (fun z => hExp (p z) (b z).y) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encR (p z) (b z).rC) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encR (p z) (b z).rS) enc encBits := by
  have h1 := h.of_enc_eq (g := fun z => encProd (ctx.encPK (p z)) (encProd (ctx.encSK (p z))
    (encProd (ctx.encPQPK (p z)) (encProd (ctx.encPQSK (p z)) (encProd (ctx.encPQCT (p z))
      (encProd (ctx.encPQSS (p z)) (encProd (hExp (p z)) (encProd (hExp (p z))
        (encProd (ctx.encR (p z)) (ctx.encR (p z))))))))))
    ((b z).pk, (b z).sk, (b z).pqPK, (b z).pqSK, (b z).pqCT, (b z).pqSS,
      (b z).x, (b z).y, (b z).rC, (b z).rS)) fun _ => rfl
  have r1 := encProd_snd h1; have r2 := encProd_snd r1; have r3 := encProd_snd r2
  have r4 := encProd_snd r3; have r5 := encProd_snd r4; have r6 := encProd_snd r5
  have r7 := encProd_snd r6; have r8 := encProd_snd r7
  exact ⟨encProd_fst h1, encProd_fst r1, encProd_fst r2, encProd_fst r4, encProd_fst r5,
    encProd_fst r6, encProd_fst r7, encProd_fst r8, encProd_snd r8⟩

private theorem hBaseDrawFields {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {b : ∀ z, HybridBaseDraws (PQPK (p z)) (PQSK (p z))
      (F.order (p z).groupParameters) (R (p z)) (PK (p z)) (SK (p z))}
    (h : ComputableInPolyTime (fun z => encHBaseDraws ctx (p z) (b z)) enc encBits) :
    ComputableInPolyTime (fun z => ctx.encPK (p z) (b z).pk) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encSK (p z) (b z).sk) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encPQPK (p z) (b z).pqPK) enc encBits ∧
    ComputableInPolyTime (fun z => hExp (p z) (b z).x) enc encBits ∧
    ComputableInPolyTime (fun z => hExp (p z) (b z).y) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encR (p z) (b z).rC) enc encBits ∧
    ComputableInPolyTime (fun z => ctx.encR (p z) (b z).rS) enc encBits := by
  have h1 := h.of_enc_eq (g := fun z => encProd (ctx.encPK (p z)) (encProd (ctx.encSK (p z))
    (encProd (ctx.encPQPK (p z)) (encProd (ctx.encPQSK (p z))
      (encProd (hExp (p z)) (encProd (hExp (p z)) (encProd (ctx.encR (p z)) (ctx.encR (p z))))))))
    ((b z).pk, (b z).sk, (b z).pqPK, (b z).pqSK, (b z).x, (b z).y, (b z).rC, (b z).rS))
    fun _ => rfl
  have r1 := encProd_snd h1; have r2 := encProd_snd r1; have r3 := encProd_snd r2
  have r4 := encProd_snd r3; have r5 := encProd_snd r4; have r6 := encProd_snd r5
  exact ⟨encProd_fst h1, encProd_fst r1, encProd_fst r2, encProd_fst r4, encProd_fst r5,
    encProd_fst r6, encProd_snd r6⟩

private theorem hHsKeyPair {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {hs : ∀ a, K (p a)} {rC rS : ∀ a, R (p a)}
    {pqPK : ∀ a, PQPK (p a)} {pqCT : ∀ a, PQCT (p a)}
    {X Y : ∀ a, F.Carrier (p a).groupParameters}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hhs : ComputableInPolyTime (fun a => ctx.encK (p a) (hs a)) enc encBits)
    (hrC : ComputableInPolyTime (fun a => ctx.encR (p a) (rC a)) enc encBits)
    (hpqPK : ComputableInPolyTime (fun a => ctx.encPQPK (p a) (pqPK a)) enc encBits)
    (hX : ComputableInPolyTime (fun a => ctx.encG (p a) (X a)) enc encBits)
    (hrS : ComputableInPolyTime (fun a => ctx.encR (p a) (rS a)) enc encBits)
    (hpqCT : ComputableInPolyTime (fun a => ctx.encPQCT (p a) (pqCT a)) enc encBits)
    (hY : ComputableInPolyTime (fun a => ctx.encG (p a) (Y a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encK (p a)
      ((S (p a)).deriveFinishedKey ((S (p a)).expand (hs a) .sHsTraffic
        ((S (p a)).hsHash ⟨rC a, pqPK a, X a⟩ ⟨rS a, pqCT a, Y a⟩)))) enc encBits ∧
    ComputableInPolyTime (fun a => ctx.encK (p a)
      ((S (p a)).expand (hs a) .derived (S (p a)).emptyHash)) enc encBits := by
  have hth := ctx.hHsHash.comp (encParamInput_mk_polyTime F _ _ hp
    (encProd_mk (hCHMk ctx hrC hpqPK hX) (hSHMk ctx hrS hpqCT hY)))
  exact ⟨ctx.hDeriveFinishedKey.comp (encParamInput_mk_polyTime F _ _ hp (ctx.hExpand.comp
    (encParamInput_mk_polyTime F _ _ hp (encProd_mk hhs
      (encProd_mk (ComputableInPolyTime.const (encTLS13Label .sHsTraffic)) hth))))),
    ctx.hExpand.comp (encParamInput_mk_polyTime F _ _ hp (encProd_mk hhs
      (encProd_mk (ComputableInPolyTime.const (encTLS13Label .derived))
        (ctx.hEmptyHash.comp hp))))⟩

private theorem hServerFinTag {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {ch' : ∀ a, HybridClientHello (PQPK (p a)) (F.Carrier (p a).groupParameters) (R (p a))}
    {sh : ∀ a, HybridServerHello (PQCT (p a)) (F.Carrier (p a).groupParameters) (R (p a))}
    {ssPQ : ∀ a, PQSS (p a)} {y : ∀ a, ZMod (F.order (p a).groupParameters)}
    {tCV : ∀ a, HybridCVTranscript (PQPK (p a)) (PQCT (p a))
      (F.Carrier (p a).groupParameters) (R (p a)) (Aux (p a))}
    {sig : ∀ a, Sig (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hch' : ComputableInPolyTime (fun a => ctx.encCH (p a) (ch' a)) enc encBits)
    (hsh : ComputableInPolyTime (fun a => ctx.encSH (p a) (sh a)) enc encBits)
    (hssPQ : ComputableInPolyTime (fun a => ctx.encPQSS (p a) (ssPQ a)) enc encBits)
    (hy : ComputableInPolyTime (fun a => hExp (p a) (y a)) enc encBits)
    (htCV : ComputableInPolyTime (fun a => hCV ctx (p a) (tCV a)) enc encBits)
    (hsig : ComputableInPolyTime (fun a => ctx.encSig (p a) (sig a)) enc encBits) :
    ComputableInPolyTime (fun a => ctx.encK (p a)
      ((S (p a)).mac ((S (p a)).deriveFinishedKey ((S (p a)).expand
        ((S (p a)).extractHybrid (S (p a)).derivedEarly (ssPQ a) (y a • (ch' a).tradShare))
        .sHsTraffic ((S (p a)).hsHash (ch' a) (sh a))))
        ((S (p a)).finHash ⟨tCV a, sig a⟩))) enc encBits := by
  have htr : ComputableInPolyTime (fun a => ctx.encG (p a) (ch' a).tradShare) enc encBits :=
    encProd_snd (encProd_snd (hch'.of_enc_eq fun _ => rfl))
  have hdh := PrimeOrderGroupFamily.computableInPolyTime_encodeEmbedding_smul
    ((encHandshakeParam_groupParameters_polyTime F .id').comp hp) hy htr
  have hhs := ctx.hExtractHybrid.comp (encParamInput_mk_polyTime F _ _ hp (encProd_mk hssPQ hdh))
  have hsHTS := ctx.hExpand.comp (encParamInput_mk_polyTime F _ _ hp (encProd_mk hhs (encProd_mk
    (ComputableInPolyTime.const (encTLS13Label .sHsTraffic))
    (ctx.hHsHash.comp (encParamInput_mk_polyTime F _ _ hp (encProd_mk hch' hsh))))))
  have hfk := ctx.hDeriveFinishedKey.comp (encParamInput_mk_polyTime F _ _ hp hsHTS)
  have htFin : ComputableInPolyTime (fun a => hFin ctx (p a) ⟨tCV a, sig a⟩) enc encBits :=
    (encProd_mk htCV hsig).of_enc_eq fun _ => rfl
  exact ctx.hMac.comp (encParamInput_mk_polyTime F _ _ hp (encProd_mk hfk (ctx.hFinHash.comp
    (encParamInput_mk_polyTime F _ _ hp htFin))))

private theorem hMatchedCheck [∀ p, DecidableEq (K p)] {α : Type} {enc : α ↪ List Bool}
    {p : α → HandshakeParam F}
    {inp : ∀ a, TLS13HybridScheme.HybridMatchedInput (PQPK (p a)) (PQCT (p a))
      (F.Carrier (p a).groupParameters) (R (p a)) (Aux (p a)) (Sig (p a))
      (K (p a)) (SK (p a)) (St₂ (p a))}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (h : ComputableInPolyTime (fun a => ctx.encMI (p a) (inp a)) enc encBits) :
    ComputableInPolyTime (fun a => (inp a).sigValid &&
      decide ((inp a).clientTranscript.finished =
        (S (p a)).mac (inp a).finishedKey ((S (p a)).finHash (inp a).clientTranscript.fin)))
      enc encBool := by
  obtain ⟨_, _, _, hct, hsig, hfk, _⟩ := hMatchFields ctx h
  obtain ⟨hfin, htag⟩ := hFullFields ctx hct
  have hmac := ctx.hMac.comp (encParamInput_mk_polyTime F _ _ hp (encProd_mk hfk (ctx.hFinHash.comp
    (encParamInput_mk_polyTime F _ _ hp hfin))))
  have hdec := decide_eq_of_enc htag hmac
  realize_ppt

private theorem isPPTOn_hybridFSContWithMS [∀ p, DecidableEq (K p)]
    {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F} {ms : ∀ a, K (p a)}
    {inp : ∀ a, TLS13HybridScheme.HybridMatchedInput (PQPK (p a)) (PQCT (p a))
      (F.Carrier (p a).groupParameters) (R (p a)) (Aux (p a)) (Sig (p a))
      (K (p a)) (SK (p a)) (St₂ (p a))}
    (A : ∀ p, TLS13HybridScheme.HybridFSAdversary (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (SK p) (St₁ p) (St₂ p))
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
  obtain ⟨hst, hsk, _, hct, _, _, _⟩ := hMatchFields ctx hmi
  have hth := ctx.hApHash.comp (encParamInput_mk_polyTime F _ _ hp hct)
  have hkc := ctx.hExpand.comp (encParamInput_mk_polyTime F _ _ hp (encProd_mk hms
    (encProd_mk (ComputableInPolyTime.const (encTLS13Label .cApTraffic)) hth)))
  have hks := ctx.hExpand.comp (encParamInput_mk_polyTime F _ _ hp (encProd_mk hms
    (encProd_mk (ComputableInPolyTime.const (encTLS13Label .sApTraffic)) hth)))
  exact IsPPTOn.cond (hMatchedCheck ctx hp hmi)
    (hP3.preprocess (encParamInput_mk_polyTime F _ _ hp (encProd_mk hst (encProd_mk hsk
      (encSilentOption_some (encProd_mk hkc hks))))))
    (hP3.preprocess (encParamInput_mk_polyTime F _ _ hp (encProd_mk hst (encProd_mk hsk
      encSilentOption_none))))

/-- **Uniform `(1^n, d)` strict-PPT certificate for `hybridFSCont`**. -/
theorem isPPTOn_hybridFSCont [∀ p, DecidableEq (K p)]
    (A : ∀ p, TLS13HybridScheme.HybridFSAdversary (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (SK p) (St₁ p) (St₂ p))
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool
      (fun x => let (st₂, sk, out) := x.val; (A x.param).phase3 st₂ sk out)) :
    IsPPTOn ctx.encMatchedIn encBool (fun x => (S x.param).hybridFSCont (A x.param) x.val) := by
  have hp := (encParamInput_param_polyTime F _ (ctx.encMI) .id')
  have hmi := (encParamInput_val_polyTime F _ (ctx.encMI) .id')
  obtain ⟨_, _, _, _, _, _, hdhs⟩ := hMatchFields ctx hmi
  exact isPPTOn_hybridFSContWithMS ctx A hP3 hp (ctx.hExtractZero.comp (encParamInput_mk_polyTime F
    _ _ hp hdhs)) hmi

/-- **Uniform `(1^n, d)` strict-PPT certificate for `hybridFSIdealCont`**. -/
theorem isPPTOn_hybridFSIdealCont [∀ p, DecidableEq (K p)]
    (A : ∀ p, TLS13HybridScheme.HybridFSAdversary (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (SK p) (St₁ p) (St₂ p))
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool
      (fun x => let (st₂, sk, out) := x.val; (A x.param).phase3 st₂ sk out)) :
    IsPPTOn ctx.encMatchedIn encBool
      (fun x => (S x.param).hybridFSIdealCont (A x.param) x.val) := by
  have hp := (encParamInput_param_polyTime F _ (ctx.encMI) .id')
  have hmi := (encParamInput_val_polyTime F _ (ctx.encMI) .id')
  obtain ⟨hst, hsk, _, _, _, _, _⟩ := hMatchFields ctx hmi
  have hYes : IsPPTOn ctx.encMatchedIn encBool (fun x => do
      let kc ← $ᵗ K x.param
      let ks ← $ᵗ K x.param
      (A x.param).phase3 x.val.state x.val.sk (some (kc, ks))) := by
    refine IsPPTOn.dbind_param hp ctx.hUnifK fun s1 hkc => ?_
    refine IsPPTOn.dbind_param (hp.comp s1) ctx.hUnifK fun s2 hks => ?_
    have s12 := s1.comp s2
    exact hP3.preprocess (encParamInput_mk_polyTime F _ _ (hp.comp s12) (encProd_mk (hst.comp s12)
      (encProd_mk (hsk.comp s12) (encSilentOption_some (encProd_mk (hkc.comp s2) hks)))))
  unfold TLS13HybridScheme.hybridFSIdealCont
  exact IsPPTOn.cond (hMatchedCheck ctx hp hmi) hYes
    (hP3.preprocess (encParamInput_mk_polyTime F _ _ hp (encProd_mk hst (encProd_mk hsk
      encSilentOption_none))))

/-- **Uniform `(1^n, d)` strict-PPT certificate for `hybridBindCont`**. -/
theorem isPPTOn_hybridBindCont [∀ p, DecidableEq (K p)] [∀ p, DecidableEq (D p)] :
    IsPPTOn ctx.encMatchedIn encBool (fun x => (S x.param).hybridBindCont x.val) := by
  have hp := (encParamInput_param_polyTime F _ (ctx.encMI) .id')
  obtain ⟨_, _, hst, hct, hsig, hfk, _⟩ := hMatchFields ctx (encParamInput_val_polyTime F _
    (ctx.encMI) .id')
  have hcfh := ctx.hFinHash.comp (encParamInput_mk_polyTime F _ _ hp (hFullFields ctx hct).1)
  have hsfh := ctx.hFinHash.comp (encParamInput_mk_polyTime F _ _ hp (hFullFields ctx hst).1)
  have hmac := ctx.hMac.comp (encParamInput_mk_polyTime F _ _ hp (encProd_mk hfk hcfh))
  have hne := decide_ne_of_enc hcfh hsfh
  have heq := decide_eq_of_enc (hFullFields ctx hct).2 hmac
  unfold TLS13HybridScheme.hybridBindCont
  realize_ppt

private theorem isPPTOn_hybridMatchedOption
    [∀ p, DecidableEq (PQPK p)] [∀ p, DecidableEq (PQCT p)] [∀ d, DecidableEq (F.Carrier d)]
    [∀ p, DecidableEq (R p)] [∀ p, DecidableEq (Aux p)]
    {α : Type} {enc : α ↪ List Bool} {p : α → HandshakeParam F}
    {pk : ∀ a, PK (p a)} {sk : ∀ a, SK (p a)} {fk dHS : ∀ a, K (p a)}
    {ch : ∀ a, HybridClientHello (PQPK (p a)) (F.Carrier (p a).groupParameters) (R (p a))}
    {tCV_S : ∀ a, HybridCVTranscript (PQPK (p a)) (PQCT (p a))
      (F.Carrier (p a).groupParameters) (R (p a)) (Aux (p a))}
    {tFull_S : ∀ a, HybridFullTranscript (PQPK (p a)) (PQCT (p a))
      (F.Carrier (p a).groupParameters) (R (p a)) (Aux (p a)) (Sig (p a)) (K (p a))}
    {flC : ∀ a, HybridServerFlight (PQCT (p a))
      (F.Carrier (p a).groupParameters) (R (p a)) (Aux (p a)) (Sig (p a)) (K (p a))}
    {st₂ : ∀ a, St₂ (p a)}
    (hp : ComputableInPolyTime p enc (encHandshakeParam F))
    (hpk : ComputableInPolyTime (fun a => ctx.encPK (p a) (pk a)) enc encBits)
    (hsk : ComputableInPolyTime (fun a => ctx.encSK (p a) (sk a)) enc encBits)
    (hfk : ComputableInPolyTime (fun a => ctx.encK (p a) (fk a)) enc encBits)
    (hdhs : ComputableInPolyTime (fun a => ctx.encK (p a) (dHS a)) enc encBits)
    (hch : ComputableInPolyTime (fun a => ctx.encCH (p a) (ch a)) enc encBits)
    (hcvS : ComputableInPolyTime (fun a => hCV ctx (p a) (tCV_S a)) enc encBits)
    (htFullS : ComputableInPolyTime (fun a => hFull ctx (p a) (tFull_S a)) enc encBits)
    (hflC : ComputableInPolyTime (fun a => ctx.encFl (p a) (flC a)) enc encBits)
    (hst₂ : ComputableInPolyTime (fun a => ctx.encSt₂ (p a) (st₂ a)) enc encBits) :
    IsPPTOn enc encBits (fun a =>
      let tCV_C : HybridCVTranscript _ _ _ _ _ :=
        ⟨ch a, (flC a).sh, (flC a).ee, (flC a).cert⟩
      if tCV_C ≠ tCV_S a then
        pure (encOption (ctx.encMI (p a)) none)
      else
        pure (encOption (ctx.encMI (p a)) (some ⟨st₂ a, sk a, tFull_S a,
          ⟨⟨tCV_C, (flC a).certVerify⟩, (flC a).finished⟩,
          (S (p a)).sigVerify (pk a) ((S (p a)).cvSignMsg tCV_C) (flC a).certVerify,
          fk a, dHS a⟩))) := by
  obtain ⟨hshC, heeC, hcertC, hcvC, hfinC⟩ := hFlFields ctx hflC
  have hcvC3 : ComputableInPolyTime (fun a => hCV ctx (p a)
      ⟨ch a, (flC a).sh, (flC a).ee, (flC a).cert⟩) enc encBits :=
    (encProd_mk hch (encProd_mk hshC (encProd_mk heeC hcertC))).of_enc_eq fun _ => rfl
  have hsigOk := ctx.hSigVerify.comp (encParamInput_mk_polyTime F _ _ hp (encProd_mk hpk
    (encProd_mk (ctx.hCVSignMsg.comp (encParamInput_mk_polyTime F _ _ hp hcvC3)).encoding_comp
      hcvC)))
  have htFinC : ComputableInPolyTime (fun a => hFin ctx (p a)
      ⟨⟨ch a, (flC a).sh, (flC a).ee, (flC a).cert⟩, (flC a).certVerify⟩) enc encBits :=
    (encProd_mk hcvC3 hcvC).of_enc_eq fun _ => rfl
  have htFullC : ComputableInPolyTime (fun a => hFull ctx (p a)
      ⟨⟨⟨ch a, (flC a).sh, (flC a).ee, (flC a).cert⟩, (flC a).certVerify⟩, (flC a).finished⟩)
      enc encBits :=
    (encProd_mk htFinC hfinC).of_enc_eq fun _ => rfl
  have hmiSome : ComputableInPolyTime (fun a => ctx.encMI (p a)
      ⟨st₂ a, sk a, tFull_S a, ⟨⟨⟨ch a, (flC a).sh, (flC a).ee, (flC a).cert⟩,
        (flC a).certVerify⟩, (flC a).finished⟩,
        (S (p a)).sigVerify (pk a) ((S (p a)).cvSignMsg _) (flC a).certVerify, fk a, dHS a⟩)
      enc encBits :=
    (encProd_mk hst₂ (encProd_mk hsk (encProd_mk htFullS (encProd_mk htFullC
      (encProd_mk (hsigOk.of_enc_eq fun _ => rfl) (encProd_mk hfk hdhs)))))).of_enc_eq
      fun _ => rfl
  exact IsPPTOn.ite (decide_ne_of_enc hcvC3 hcvS)
    (encSilentOption_none (encA := fun a => ctx.encMI (p a))).isPPTOn
    (encSilentOption_some hmiSome).isPPTOn

private theorem isPPTOn_hybridRunMatchedInput
    [∀ p, DecidableEq (PQPK p)] [∀ p, DecidableEq (PQCT p)] [∀ d, DecidableEq (F.Carrier d)]
    [∀ p, DecidableEq (R p)] [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13HybridScheme.HybridMitm (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl)) :
    IsPPTOn (encHStageIn ctx) encBits (fun x =>
      encOption (ctx.encMI x.param) <$> (S x.param).hybridRunMatchedInput (M x.param)
        x.val.pk x.val.sk x.val.rC x.val.rS x.val.pqPK x.val.pqCT
        x.val.shareC x.val.shareS x.val.fk x.val.dHS) := by
  have hp0 := (encParamInput_param_polyTime F _ (encHStage ctx) .id')
  have ha0 := (encParamInput_val_polyTime F _ (encHStage ctx) .id')
  obtain ⟨hpk0, _, hrC0, _, hpqPK0, _, hC0, _, _, _⟩ := hStageFields ctx ha0
  have hch0 := hCHMk ctx hrC0 hpqPK0 hC0
  unfold TLS13HybridScheme.hybridRunMatchedInput
  simp only [map_bind]
  refine IsPPTOn.dbind (hP1.preprocess (encParamInput_mk_polyTime F _ _ hp0 (encProd_mk hpk0
    hch0))) fun s1 hv1 => ?_
  have hp1 := hp0.comp s1
  obtain ⟨_, hsk1, _, hrS1, _, hpqCT1, _, hS1, hfk1, _⟩ := hStageFields ctx (ha0.comp s1)
  have hch1 := hch0.comp s1
  have hsh1 := hSHMk ctx hrS1 hpqCT1 hS1
  have hcvS1 := hCVMk ctx hch1 hsh1 (ctx.hServerEE.comp hp1) (ctx.hServerCert.comp hp1)
  simp only [apply_ite (Functor.map _), map_pure]
  refine IsPPTOn.ite (decide_ne_of_enc (encProd_fst hv1) hch1)
    (encSilentOption_none (encA := fun z => ctx.encMI z.1.param)).isPPTOn ?_
  simp only [map_bind]
  refine IsPPTOn.dbind (ctx.hSigSign.preprocess (encParamInput_mk_polyTime F _ _ hp1 (encProd_mk
    hsk1
    (ctx.hCVSignMsg.comp (encParamInput_mk_polyTime F _ _ hp1 hcvS1)).encoding_comp))) fun s2 hsig2
      => ?_
  have hp2 := hp1.comp s2
  have htFinS2 := hFinMk ctx (hcvS1.comp s2) hsig2
  have hfin2 := ctx.hMac.comp (encParamInput_mk_polyTime F _ _ hp2 (encProd_mk (hfk1.comp s2)
    (ctx.hFinHash.comp (encParamInput_mk_polyTime F _ _ hp2 htFinS2))))
  have hflS2 := hFlMk ctx (hsh1.comp s2) (ctx.hServerEE.comp hp2)
    (ctx.hServerCert.comp hp2) hsig2 hfin2
  refine IsPPTOn.dbind (hP2.preprocess (encParamInput_mk_polyTime F _ _ hp2
    (encProd_mk ((encProd_snd hv1).comp s2) (encSilentOption_some hflS2)))) fun s3 hv3 => ?_
  obtain ⟨hpk3, hsk3, _, _, _, _, _, _, hfk3, hdhs3⟩ :=
    hStageFields ctx (ha0.comp (s1.comp (s2.comp s3)))
  have htFullS3 := hFullMk ctx (htFinS2.comp s3) (hfin2.comp s3)
  simp only [apply_ite (Functor.map _), map_pure]
  exact isPPTOn_hybridMatchedOption ctx (hp2.comp s3) hpk3 hsk3 hfk3 hdhs3
    (hch1.comp (s2.comp s3)) (hcvS1.comp (s2.comp s3)) htFullS3 (encProd_fst hv3) (encProd_snd hv3)

private theorem isPPTOn_hybridRunMatchedStage_env
    [∀ p, DecidableEq (PQPK p)] [∀ p, DecidableEq (PQCT p)] [∀ d, DecidableEq (F.Carrier d)]
    [∀ p, DecidableEq (R p)] [∀ p, DecidableEq (Aux p)]
    {Env : HandshakeParam F → Type} (encEnv : ∀ p, Env p ↪ List Bool)
    (M : ∀ p, TLS13HybridScheme.HybridMitm (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, Env p → TLS13HybridScheme.HybridMatchedInput (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p) → Experiment)
    (hCont : IsPPTOn
      (encParamInput F (fun p => Env p × TLS13HybridScheme.HybridMatchedInput (PQPK p) (PQCT p)
        (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p))
        (fun p => encProd (encEnv p) (ctx.encMI p)))
      encBool (fun x => let (e, inp) := x.val; cont x.param e inp)) :
    IsPPTOn
      (encParamInput F (fun p => Env p × HybridStageArgs (PQPK p) (PQCT p)
        (F.Carrier p.groupParameters) (R p) (K p) (PK p) (SK p))
        (fun p => encProd (encEnv p) (encHStage ctx p)))
      encBool (fun x => let (e, a) := x.val
        (S x.param).hybridRunMatchedStage (M x.param) (cont x.param e)
          a.pk a.sk a.rC a.rS a.pqPK a.pqCT a.shareC a.shareS a.fk a.dHS) := by
  let A := ParamInput F (fun p => Env p × HybridStageArgs (PQPK p) (PQCT p)
    (F.Carrier p.groupParameters) (R p) (K p) (PK p) (SK p))
  have hp := (encParamInput_param_polyTime F _ (fun p => encProd (encEnv p) (encHStage ctx p)) .id')
  have hv := (encParamInput_val_polyTime F _ (fun p => encProd (encEnv p) (encHStage ctx p)) .id')
  have hin : IsPPTOn
      (encParamInput F (fun p => Env p × HybridStageArgs (PQPK p) (PQCT p)
        (F.Carrier p.groupParameters) (R p) (K p) (PK p) (SK p))
        (fun p => encProd (encEnv p) (encHStage ctx p)))
      encBits (fun x => encOption (ctx.encMI x.param) <$>
        (S x.param).hybridRunMatchedInput (M x.param)
          x.val.2.pk x.val.2.sk x.val.2.rC x.val.2.rS x.val.2.pqPK x.val.2.pqCT
          x.val.2.shareC x.val.2.shareS x.val.2.fk x.val.2.dHS) :=
    (isPPTOn_hybridRunMatchedInput ctx M hP1 hP2).preprocess (encParamInput_mk_polyTime F _ _ hp
      (encProd_snd hv))
  refine (IsPPTOn.dbind_option (α := A) (γ := Bool)
    (onNone := fun _ => pure false)
    (onSome := fun (x : A) inp => cont x.param x.val.1 inp)
    hin (ComputableInPolyTime.const false).isPPTOn fun s1 hmi => ?_).congr fun ⟨_, _, _⟩ => by
      simp only [TLS13HybridScheme.hybridRunMatchedStage, ProbComp.eval_bind]
      exact congrArg (PMF.bind _) (funext fun o => by cases o <;> rfl)
  have he : ComputableInPolyTime
      (fun z : Σ x : A, TLS13HybridScheme.HybridMatchedInput (PQPK x.param) (PQCT x.param)
          (F.Carrier x.param.groupParameters) (R x.param) (Aux x.param) (Sig x.param)
          (K x.param) (SK x.param) (St₂ x.param) => encEnv z.1.param z.1.val.1) _ encBits :=
    encProd_fst ((hv.comp s1).of_enc_eq fun _ => rfl)
  exact hCont.preprocess (encParamInput_mk_polyTime F _ _
    ((hp.comp s1).of_enc_eq fun _ => rfl) (encProd_mk he hmi))

private theorem isPPTOn_hybridRunMatchedStage
    [∀ p, DecidableEq (PQPK p)] [∀ p, DecidableEq (PQCT p)] [∀ d, DecidableEq (F.Carrier d)]
    [∀ p, DecidableEq (R p)] [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13HybridScheme.HybridMitm (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, TLS13HybridScheme.HybridMatchedInput (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p) → Experiment)
    (hCont : IsPPTOn ctx.encMatchedIn encBool (fun x => cont x.param x.val)) :
    IsPPTOn (encHStageIn ctx) encBool (fun x =>
      (S x.param).hybridRunMatchedStage (M x.param) (cont x.param)
        x.val.pk x.val.sk x.val.rC x.val.rS x.val.pqPK x.val.pqCT
        x.val.shareC x.val.shareS x.val.fk x.val.dHS) := by
  have hCont' : IsPPTOn
      (encParamInput F (fun p => Unit × TLS13HybridScheme.HybridMatchedInput (PQPK p) (PQCT p)
        (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p))
        (fun p => encProd encUnit (ctx.encMI p)))
      encBool (fun x => cont x.param x.val.2) :=
    hCont.preprocess (encParamInput_mk_polyTime F _ _ (encParamInput_param_polyTime F _ (fun p =>
      encProd encUnit (ctx.encMI p)) .id')
      (encProd_snd (encParamInput_val_polyTime F _ (fun p => encProd encUnit (ctx.encMI p)) .id')))
  exact (isPPTOn_hybridRunMatchedStage_env ctx (fun _ => encUnit) M hP1 hP2
    (fun p _ => cont p) hCont').preprocess
    (encParamInput_mk_polyTime F _ _ (encParamInput_param_polyTime F _ (encHStage ctx) .id')
      (encProd_mk (ComputableInPolyTime.const (encUnit ()))
        (encParamInput_val_polyTime F _ (encHStage ctx) .id')))

/-- **Uniform `(1^n, d)` strict-PPT certificate for `hybridToPQKEM`**. -/
theorem isPPTOn_hybridToPQKEM
    [∀ p, DecidableEq (PQPK p)] [∀ p, DecidableEq (PQCT p)] [∀ d, DecidableEq (F.Carrier d)]
    [∀ p, DecidableEq (R p)] [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13HybridScheme.HybridMitm (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, TLS13HybridScheme.HybridMatchedInput (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p) → Experiment)
    (hCont : IsPPTOn ctx.encMatchedIn encBool (fun x => cont x.param x.val)) :
    IsPPTOn ctx.encPQChalIn encBool (fun x =>
      (S x.param).hybridToPQKEM (F.familySampleNonzeroExp x.param.secParam x.param.groupParameters)
        (M x.param) (cont x.param) x.val) := by
  have hProg : IsPPTOn ctx.encPQChalIn encBool (fun x => do
      let (pk, sk) ← (S x.param).sigKeyGen
      let (xe, ye, rC, rS) ← hybridNonceDraws (F := F) (R := R) x.param
      let X := xe • (S x.param).g
      let Y := ye • (S x.param).g
      let hs := (S x.param).extractHybrid (S x.param).derivedEarly
        x.val.key ((xe * ye) • (S x.param).g)
      let sHTS := (S x.param).expand hs .sHsTraffic
        ((S x.param).hsHash ⟨rC, x.val.pk, X⟩ ⟨rS, x.val.ct, Y⟩)
      (S x.param).hybridRunMatchedStage (M x.param) (cont x.param) pk sk rC rS
        x.val.pk x.val.ct X Y ((S x.param).deriveFinishedKey sHTS)
        ((S x.param).expand hs .derived (S x.param).emptyHash)) := by
    refine IsPPTOn.dbind_param (encParamInput_param_polyTime F _ (ctx.encPQChal) .id')
      ctx.hSigKeyGen fun s1 hkeys => ?_
    refine IsPPTOn.dbind_param ((encParamInput_param_polyTime F _ (ctx.encPQChal) .id').comp s1)
      (isPPTOn_hybridNonceDraws ctx) fun s2 hnr => ?_
    have s12 := s1.comp s2
    have hp := (encParamInput_param_polyTime F _ (ctx.encPQChal) .id').comp s12
    have hch := ((encParamInput_val_polyTime F _ (ctx.encPQChal) .id').comp s12).of_enc_eq (g :=
      fun z =>
      encProd (ctx.encPQPK _) (encProd (ctx.encPQCT _) (ctx.encPQSS _))
        (z.1.1.val.pk, z.1.1.val.ct, z.1.1.val.key)) fun _ => rfl
    have hpkC := encProd_fst hch
    have hctC := encProd_fst (encProd_snd hch)
    have hssC := encProd_snd (encProd_snd hch)
    have hx := encProd_fst hnr
    have hy := encProd_fst (encProd_snd hnr)
    have hrC := encProd_fst (encProd_snd (encProd_snd hnr))
    have hrS := encProd_snd (encProd_snd (encProd_snd hnr))
    have hX := hpGenSmul ctx hp hx
    have hY := hpGenSmul ctx hp hy
    have hhs := ctx.hExtractHybrid.comp (encParamInput_mk_polyTime F _ _ hp (encProd_mk hssC
      (hpProdSmul ctx hp hx hy)))
    obtain ⟨hfk, hdHS⟩ := hHsKeyPair ctx hp hhs hrC hpkC hX hrS hctC hY
    exact (isPPTOn_hybridRunMatchedStage ctx M hP1 hP2 cont hCont).preprocess
      (encParamInput_mk_polyTime F _ _ hp
      (hStageMk ctx (encProd_fst (hkeys.comp s2)) (encProd_snd (hkeys.comp s2))
        hrC hrS hpkC hctC hX hY hfk hdHS))
  refine hProg.congr fun _ => ?_
  simp only [TLS13HybridScheme.hybridToPQKEM, hybridNonceDraws, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

private theorem isOraclePPTOn_hybridDualPRF_aux
    [∀ p, DecidableEq (PQPK p)] [∀ p, DecidableEq (PQCT p)] [∀ d, DecidableEq (F.Carrier d)]
    [∀ p, DecidableEq (R p)] [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13HybridScheme.HybridMitm (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, TLS13HybridScheme.HybridMatchedInput (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p) → Experiment)
    (hCont : IsPPTOn ctx.encMatchedIn encBool (fun x => cont x.param x.val))
    {Q : HandshakeParam F → Type} (encQ : ∀ p, Q p ↪ List Bool)
    (qVal : ∀ p, HybridFullDraws (PQPK p) (PQSK p) (PQCT p) (PQSS p)
      (F.order p.groupParameters) (R p) (PK p) (SK p) → Q p)
    (hQVal : ComputableInPolyTime (fun x : ParamInput F (fun p =>
        HybridFullDraws (PQPK p) (PQSK p) (PQCT p) (PQSS p)
          (F.order p.groupParameters) (R p) (PK p) (SK p)) => encQ x.param (qVal x.param x.val))
      (encParamInput F _ (encHFullDraws ctx)) encBits)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op (Q p) fun _ => K p)
    (hEncQ : ComputableInPolyTime (fun x : ParamInput F Q => (c x.param).encodeQuery x.val)
      (encParamInput F Q encQ) (encProd opEncoding encBits))
    (decK : ∀ p, List Bool → K p)
    (hDecK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encK x.1 (decK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun p => do
      let b ← ProbOracleComp.sample (hybridFullDraws (S := S) p)
      let X := b.x • (S p).g
      let Y := b.y • (S p).g
      let hs ← (c p).queryWord (fun _ => maxReply p) (fun _ => decK p) (qVal p b)
      let sHTS := (S p).expand hs .sHsTraffic ((S p).hsHash ⟨b.rC, b.pqPK, X⟩ ⟨b.rS, b.pqCT, Y⟩)
      ProbOracleComp.sample ((S p).hybridRunMatchedStage (M p) (cont p) b.pk b.sk b.rC b.rS
        b.pqPK b.pqCT X Y ((S p).deriveFinishedKey sHTS)
        ((S p).expand hs .derived (S p).emptyHash))) := by
  have hQ := IsOraclePPTOn.queryWord_family ParamInput.param ParamInput.val
    (encParamInput_param_polyTime F _ _ .id') c hEncQ decK hDecK maxReply hMaxReply
  refine IsOraclePPTOn.dsample_param ComputableInPolyTime.id'
    (isPPTOn_hybridFullDraws ctx) fun s1 hdraws => ?_
  refine IsOraclePPTOn.dbind (hQ.preprocess (encParamInput_mk_polyTime F _ _ s1 (hQVal.comp
    (encParamInput_mk_polyTime F _ _ s1 hdraws))))
    fun s2 hhs => ?_
  have hp := s1.comp s2
  obtain ⟨hpk, hsk, hpqPK, hpqCT, _, hx, hy, hrC, hrS⟩ := hFullDrawFields ctx (hdraws.comp s2)
  have hX := hpGenSmul ctx hp hx; have hY := hpGenSmul ctx hp hy
  obtain ⟨hfk, hdHS⟩ := hHsKeyPair ctx hp hhs hrC hpqPK hX hrS hpqCT hY
  exact ((isPPTOn_hybridRunMatchedStage ctx M hP1 hP2 cont hCont).preprocess
    (encParamInput_mk_polyTime F _ _ hp (hStageMk ctx hpk hsk hrC hrS hpqPK hpqCT hX hY hfk
      hdHS))).isOraclePPTOn

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `hybridToDualPRFLeft`** via
`Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_hybridToDualPRFLeft
    [∀ p, DecidableEq (PQPK p)] [∀ p, DecidableEq (PQCT p)] [∀ d, DecidableEq (F.Carrier d)]
    [∀ p, DecidableEq (R p)] [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13HybridScheme.HybridMitm (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, TLS13HybridScheme.HybridMatchedInput (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p) → Experiment)
    (hCont : IsPPTOn ctx.encMatchedIn encBool (fun x => cont x.param x.val))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op (F.Carrier p.groupParameters) fun _ => K p)
    (hEncQ : ComputableInPolyTime (fun x => (c x.param).encodeQuery x.val)
      ctx.encGroupQueryIn (encProd opEncoding encBits))
    (decK : ∀ p, List Bool → K p)
    (hDecK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encK x.1 (decK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun p =>
      (c p).toWord (fun _ => maxReply p) (fun _ => decK p)
        ((S p).hybridToDualPRFLeft
          (F.familySampleNonzeroExp p.secParam p.groupParameters) (M p) (cont p))) := by
  have hQVal : ComputableInPolyTime (fun x : ParamInput F (fun p =>
      HybridFullDraws (PQPK p) (PQSK p) (PQCT p) (PQSS p)
        (F.order p.groupParameters) (R p) (PK p) (SK p)) =>
      ctx.encG x.param ((x.val.x * x.val.y) • (S x.param).g))
      (encParamInput F _ (encHFullDraws ctx)) encBits := by
    obtain ⟨_, _, _, _, _, hx, hy, _, _⟩ :=
      hFullDrawFields ctx (encParamInput_val_polyTime F _ (encHFullDraws ctx) .id')
    exact hpProdSmul ctx (encParamInput_param_polyTime F _ (encHFullDraws ctx) .id') hx hy
  refine (isOraclePPTOn_hybridDualPRF_aux ctx M hP1 hP2 cont hCont ctx.encG
    (fun p b => (b.x * b.y) • (S p).g) hQVal opEncoding c hEncQ decK hDecK
    maxReply hMaxReply).congr fun _ _ _ _ => ?_
  simp only [TLS13HybridScheme.hybridToDualPRFLeft, hybridFullDraws, OracleCodec.toWord_bind,
    OracleCodec.toWord_sample, OracleCodec.toWord_query, ProbOracleComp.sample_bind,
    ProbOracleComp.sample_pure, bind_assoc, pure_bind]

/-- **Uniform `(1^n, d)` strict-PPT DDH certificate for `hybridToDDH`**, directly discharging
`PrimeOrderGroupFamily.DDHDistinguisher.IsPPT`. -/
theorem isPPT_hybridToDDH
    [∀ p, DecidableEq (PQPK p)] [∀ p, DecidableEq (PQCT p)] [∀ d, DecidableEq (F.Carrier d)]
    [∀ p, DecidableEq (R p)] [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13HybridScheme.HybridMitm (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, TLS13HybridScheme.HybridMatchedInput (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p) → Experiment)
    (hCont : IsPPTOn ctx.encMatchedIn encBool (fun x => cont x.param x.val)) :
    PrimeOrderGroupFamily.DDHDistinguisher.IsPPT
      (fun n d X Y Z => (S ⟨n, d⟩).hybridToDDH (M ⟨n, d⟩) (cont ⟨n, d⟩) X Y Z) := by
  change IsPPTOn F.encDDHInput encBool fun x =>
    (S ⟨x.secParam, x.groupParameters⟩).hybridToDDH (M ⟨x.secParam, x.groupParameters⟩)
      (cont ⟨x.secParam, x.groupParameters⟩) x.leftPublic x.rightPublic x.candidateShared
  have hp0 : ComputableInPolyTime
      (fun x : F.DDHInput => HandshakeParam.mk x.secParam x.groupParameters)
      F.encDDHInput (encHandshakeParam F) :=
    encHandshakeParam_mk_polyTime F
      (F.encDDHInput_secParam_polyTime ComputableInPolyTime.id')
      (F.encDDHInput_groupParameters_polyTime ComputableInPolyTime.id')
  unfold TLS13HybridScheme.hybridToDDH
  refine IsPPTOn.dbind_param hp0 ctx.hSigKeyGen fun s1 hkeys => ?_
  refine IsPPTOn.dbind_param (hp0.comp s1) ctx.hPQKeyGen fun s2 hpq => ?_
  refine IsPPTOn.dbind_param (hp0.comp (s1.comp s2)) ctx.hUnifR fun s3 hrC => ?_
  refine IsPPTOn.dbind_param (hp0.comp (s1.comp (s2.comp s3))) ctx.hUnifR fun s4 hrS => ?_
  have hp4 := hp0.comp (s1.comp (s2.comp (s3.comp s4)))
  refine IsPPTOn.dbind (ctx.hPQEncaps.preprocess
    (encParamInput_mk_polyTime F _ _ hp4 (encProd_fst (hpq.comp (s3.comp s4))))) fun s5 henc => ?_
  have hddh := s1.comp (s2.comp (s3.comp (s4.comp s5)))
  have hp := hp0.comp hddh
  have hkeys' := hkeys.comp (s2.comp (s3.comp (s4.comp s5)))
  have hpqPK := encProd_fst (hpq.comp (s3.comp (s4.comp s5)))
  have hX := F.encDDHInput_leftPublic_polyTime hddh
  have hY := F.encDDHInput_rightPublic_polyTime hddh
  have hZ := F.encDDHInput_candidateShared_polyTime hddh
  have hhs := ctx.hExtractHybrid.comp (encParamInput_mk_polyTime F _ _ hp (encProd_mk (encProd_snd
    henc) hZ))
  obtain ⟨hfk, hdHS⟩ := hHsKeyPair ctx hp hhs (hrC.comp (s4.comp s5)) hpqPK hX
    (hrS.comp s5) (encProd_fst henc) hY
  exact (isPPTOn_hybridRunMatchedStage ctx M hP1 hP2 cont hCont).preprocess
    (encParamInput_mk_polyTime F _ _ hp (hStageMk ctx (encProd_fst hkeys') (encProd_snd hkeys')
      (hrC.comp (s4.comp s5)) (hrS.comp s5) hpqPK (encProd_fst henc) hX hY hfk hdHS))

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `hybridToDualPRFRight`** via
`Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_hybridToDualPRFRight
    [∀ p, DecidableEq (PQPK p)] [∀ p, DecidableEq (PQCT p)] [∀ d, DecidableEq (F.Carrier d)]
    [∀ p, DecidableEq (R p)] [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13HybridScheme.HybridMitm (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, TLS13HybridScheme.HybridMatchedInput (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p) → Experiment)
    (hCont : IsPPTOn ctx.encMatchedIn encBool (fun x => cont x.param x.val))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : ∀ p, OracleCodec Op (PQSS p) fun _ => K p)
    (hEncQ : ComputableInPolyTime (fun x => (c x.param).encodeQuery x.val)
      ctx.encPQSSQueryIn (encProd opEncoding encBits))
    (decK : ∀ p, List Bool → K p)
    (hDecK : ComputableInPolyTime
      (fun x : HandshakeParam F × List Bool => ctx.encK x.1 (decK x.1 x.2))
      (encProd (encHandshakeParam F) encBits) encBits)
    (maxReply : HandshakeParam F → ℕ)
    (hMaxReply : ComputableInPolyTime maxReply (encHandshakeParam F) encUnary) :
    IsOraclePPTOn (encHandshakeParam F) encBool (fun p =>
      (c p).toWord (fun _ => maxReply p) (fun _ => decK p)
        ((S p).hybridToDualPRFRight
          (F.familySampleNonzeroExp p.secParam p.groupParameters) (M p) (cont p))) := by
  have hQVal : ComputableInPolyTime (fun x : ParamInput F (fun p =>
      HybridFullDraws (PQPK p) (PQSK p) (PQCT p) (PQSS p)
        (F.order p.groupParameters) (R p) (PK p) (SK p)) => ctx.encPQSS x.param x.val.pqSS)
      (encParamInput F _ (encHFullDraws ctx)) encBits :=
    (hFullDrawFields ctx (encParamInput_val_polyTime F _ (encHFullDraws ctx) .id')).2.2.2.2.1
  refine (isOraclePPTOn_hybridDualPRF_aux ctx M hP1 hP2 cont hCont ctx.encPQSS
    (fun _ b => b.pqSS) hQVal opEncoding c hEncQ decK hDecK
    maxReply hMaxReply).congr fun _ _ _ _ => ?_
  simp only [TLS13HybridScheme.hybridToDualPRFRight, hybridFullDraws, OracleCodec.toWord_bind,
    OracleCodec.toWord_sample, OracleCodec.toWord_query, ProbOracleComp.sample_bind,
    ProbOracleComp.sample_pure, bind_assoc, pure_bind]

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `hybridToHsExpandPRF`** via
`Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_hybridToHsExpandPRF
    [∀ p, DecidableEq (PQPK p)] [∀ p, DecidableEq (PQCT p)] [∀ d, DecidableEq (F.Carrier d)]
    [∀ p, DecidableEq (R p)] [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13HybridScheme.HybridMitm (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (cont : ∀ p, TLS13HybridScheme.HybridMatchedInput (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p) → Experiment)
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
        ((S p).hybridToHsExpandPRF
          (F.familySampleNonzeroExp p.secParam p.groupParameters) (M p) (cont p))) := by
  have hQ := IsOraclePPTOn.queryWord_family ParamInput.param ParamInput.val
    (encParamInput_param_polyTime F _ _ .id') c hEncQ decK hDecK maxReply hMaxReply
  have hProg : IsOraclePPTOn (encHandshakeParam F) encBool (fun p => do
      let b ← ProbOracleComp.sample (hybridFullDraws (S := S) p)
      let X := b.x • (S p).g
      let Y := b.y • (S p).g
      let thHs := (S p).hsHash ⟨b.rC, b.pqPK, X⟩ ⟨b.rS, b.pqCT, Y⟩
      let sHTS ← (c p).queryWord (fun _ => maxReply p) (fun _ => decK p) (.sHsTraffic, thHs)
      let dHS ← (c p).queryWord (fun _ => maxReply p) (fun _ => decK p) (.derived, (S p).emptyHash)
      ProbOracleComp.sample ((S p).hybridRunMatchedStage (M p) (cont p) b.pk b.sk b.rC b.rS
        b.pqPK b.pqCT X Y ((S p).deriveFinishedKey sHTS) dHS)) := by
    refine IsOraclePPTOn.dsample_param ComputableInPolyTime.id'
      (isPPTOn_hybridFullDraws ctx) fun s1 hdraws => ?_
    obtain ⟨_, _, hpqPK1, hpqCT1, _, hx1, hy1, hrC1, hrS1⟩ := hFullDrawFields ctx hdraws
    have hch1 := hCHMk ctx hrC1 hpqPK1 (hpGenSmul ctx s1 hx1)
    have hsh1 := hSHMk ctx hrS1 hpqCT1 (hpGenSmul ctx s1 hy1)
    have hth1 := ctx.hHsHash.comp (encParamInput_mk_polyTime F _ _ s1 (encProd_mk hch1 hsh1))
    refine IsOraclePPTOn.dbind (hQ.preprocess (encParamInput_mk_polyTime F _ _ s1
      (encProd_mk (ComputableInPolyTime.const (encTLS13Label .sHsTraffic)) hth1)))
      fun s2 hsHTS => ?_
    have hp2 := s1.comp s2
    refine IsOraclePPTOn.dbind (hQ.preprocess (encParamInput_mk_polyTime F _ _ hp2
      (encProd_mk (ComputableInPolyTime.const (encTLS13Label .derived))
        (ctx.hEmptyHash.comp hp2)))) fun s3 hdHS => ?_
    have hp3 := hp2.comp s3
    obtain ⟨hpk, hsk, hpqPK, hpqCT, _, hx, hy, hrC, hrS⟩ :=
      hFullDrawFields ctx (hdraws.comp (s2.comp s3))
    have hfk := ctx.hDeriveFinishedKey.comp (encParamInput_mk_polyTime F _ _ hp3 (hsHTS.comp s3))
    exact ((isPPTOn_hybridRunMatchedStage ctx M hP1 hP2 cont hCont).preprocess
      (encParamInput_mk_polyTime F _ _ hp3 (hStageMk ctx hpk hsk hrC hrS hpqPK hpqCT
        (hpGenSmul ctx hp3 hx) (hpGenSmul ctx hp3 hy) hfk hdHS))).isOraclePPTOn
  refine hProg.congr fun _ _ _ _ => ?_
  simp only [TLS13HybridScheme.hybridToHsExpandPRF, hybridFullDraws, OracleCodec.toWord_bind,
    OracleCodec.toWord_sample, OracleCodec.toWord_query, ProbOracleComp.sample_bind,
    ProbOracleComp.sample_pure, bind_assoc, pure_bind]

private noncomputable def hybridFSContMS [∀ p, DecidableEq (K p)]
    (A : ∀ p, TLS13HybridScheme.HybridFSAdversary (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (SK p) (St₁ p) (St₂ p))
    (p : HandshakeParam F) (ms : K p)
    (inp : TLS13HybridScheme.HybridMatchedInput (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p)) : Experiment :=
  if inp.sigValid && decide (inp.clientTranscript.finished =
      (S p).mac inp.finishedKey ((S p).finHash inp.clientTranscript.fin)) then
    let thAp := (S p).apHash inp.clientTranscript
    (A p).phase3 inp.state inp.sk
      (some ((S p).expand ms .cApTraffic thAp, (S p).expand ms .sApTraffic thAp))
  else (A p).phase3 inp.state inp.sk none

/-- **Uniform `(1^n, d)` strict-PPT certificate for `hybridFSToMsExtractKDF`**. -/
theorem isPPTOn_hybridFSToMsExtractKDF
    [∀ p, DecidableEq (PQPK p)] [∀ p, DecidableEq (PQCT p)] [∀ d, DecidableEq (F.Carrier d)]
    [∀ p, DecidableEq (R p)] [∀ p, DecidableEq (Aux p)] [∀ p, DecidableEq (K p)]
    (A : ∀ p, TLS13HybridScheme.HybridFSAdversary (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (SK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (A x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (A x.param).phase2 st₁ fl))
    (hP3 : IsPPTOn ctx.encFSPhase3In encBool
      (fun x => let (st₂, sk, out) := x.val; (A x.param).phase3 st₂ sk out)) :
    IsPPTOn ctx.encKeyIn encBool (fun x =>
      (S x.param).hybridFSToMsExtractKDF
        (F.familySampleNonzeroExp x.param.secParam x.param.groupParameters) (A x.param) x.val) := by
  have hCont : IsPPTOn
      (encParamInput F (fun p => K p × TLS13HybridScheme.HybridMatchedInput (PQPK p) (PQCT p)
        (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p))
        (fun p => encProd (ctx.encK p) (ctx.encMI p)))
      encBool (fun x => hybridFSContMS (S := S) A x.param x.val.1 x.val.2) :=
    let hv := (encParamInput_val_polyTime F _ (fun p => encProd (ctx.encK p) (ctx.encMI p)) .id')
    isPPTOn_hybridFSContWithMS ctx A hP3 (encParamInput_param_polyTime F _ _ .id') (encProd_fst hv)
      (encProd_snd hv)
  have hStage := isPPTOn_hybridRunMatchedStage_env ctx ctx.encK (fun p => (A p).toHybridMitm)
    hP1 hP2 (hybridFSContMS (S := S) A) hCont
  have hProg : IsPPTOn ctx.encKeyIn encBool (fun x => do
      let b ← hybridFullDraws (S := S) x.param
      let sHTS ← $ᵗ K x.param
      (S x.param).hybridRunMatchedStage (A x.param).toHybridMitm
        (hybridFSContMS (S := S) A x.param x.val)
        b.pk b.sk b.rC b.rS b.pqPK b.pqCT (b.x • (S x.param).g) (b.y • (S x.param).g)
        ((S x.param).deriveFinishedKey sHTS) (S x.param).earlySecret) := by
    refine IsPPTOn.dbind_param (encParamInput_param_polyTime F _ (ctx.encK) .id')
      (isPPTOn_hybridFullDraws ctx) fun s1 hdraws => ?_
    refine IsPPTOn.dbind_param ((encParamInput_param_polyTime F _ (ctx.encK) .id').comp s1)
      ctx.hUnifK
      fun s2 hsHTS => ?_
    have s12 := s1.comp s2
    have hp := (encParamInput_param_polyTime F _ (ctx.encK) .id').comp s12
    obtain ⟨hpk, hsk, hpqPK, hpqCT, _, hx, hy, hrC, hrS⟩ := hFullDrawFields ctx (hdraws.comp s2)
    have hfk := ctx.hDeriveFinishedKey.comp (encParamInput_mk_polyTime F _ _ hp hsHTS)
    exact hStage.preprocess (encParamInput_mk_polyTime F _ _ hp (encProd_mk
      ((encParamInput_val_polyTime F _ (ctx.encK) .id').comp s12)
      (hStageMk ctx hpk hsk hrC hrS hpqPK hpqCT
        (hpGenSmul ctx hp hx) (hpGenSmul ctx hp hy) hfk (ctx.hEarlySecret.comp hp))))
  refine hProg.congr fun _ => ?_
  simp only [TLS13HybridScheme.hybridFSToMsExtractKDF, hybridFullDraws, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rfl

private noncomputable def hybridFSToApTail [∀ p, DecidableEq (K p)]
    (A : ∀ p, TLS13HybridScheme.HybridFSAdversary (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (SK p) (St₁ p) (St₂ p))
    {Op : Type} (c : ∀ p, OracleCodec Op (TLS13Label × D p) fun _ => K p)
    (decK : ∀ p, List Bool → K p) (maxReply : HandshakeParam F → ℕ)
    (p : HandshakeParam F)
    (inp : TLS13HybridScheme.HybridMatchedInput (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (SK p) (St₂ p)) :
    ProbOracleComp (fun _ : Op × List Bool => List Bool) Bool :=
  if inp.sigValid && decide (inp.clientTranscript.finished =
      (S p).mac inp.finishedKey ((S p).finHash inp.clientTranscript.fin)) then do
    let kc ← (c p).queryWord (fun _ => maxReply p) (fun _ => decK p)
      (.cApTraffic, (S p).apHash inp.clientTranscript)
    let ks ← (c p).queryWord (fun _ => maxReply p) (fun _ => decK p)
      (.sApTraffic, (S p).apHash inp.clientTranscript)
    ProbOracleComp.sample ((A p).phase3 inp.state inp.sk (some (kc, ks)))
  else ProbOracleComp.sample ((A p).phase3 inp.state inp.sk none)

private theorem isOraclePPTOn_hybridFSToApTail [∀ p, DecidableEq (K p)]
    (A : ∀ p, TLS13HybridScheme.HybridFSAdversary (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (SK p) (St₁ p) (St₂ p))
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
    IsOraclePPTOn ctx.encMatchedIn encBool
      (fun x => hybridFSToApTail (S := S) A c decK maxReply x.param x.val) := by
  have hQ := IsOraclePPTOn.queryWord_family ParamInput.param ParamInput.val
    (encParamInput_param_polyTime F _ _ .id') c hEncQ decK hDecK maxReply hMaxReply
  have hp := encParamInput_param_polyTime F _ ctx.encMI .id'
  obtain ⟨hs, hsk, _, hc, _, _, _⟩ := hMatchFields ctx (encParamInput_val_polyTime F _ _ .id')
  have hth := ctx.hApHash.comp (encParamInput_mk_polyTime F _ _ hp hc)
  unfold hybridFSToApTail
  refine IsOraclePPTOn.cond (hMatchedCheck ctx hp (encParamInput_val_polyTime F _ _ .id'))
    ?_ (hP3.preprocess (encParamInput_mk_polyTime F _ _ hp
      (encProd_mk hs (encProd_mk hsk encSilentOption_none)))).isOraclePPTOn
  refine IsOraclePPTOn.dbind (hQ.preprocess (encParamInput_mk_polyTime F _ _ hp
    (encProd_mk (.const (encTLS13Label .cApTraffic)) hth))) fun s1 hkc =>
    IsOraclePPTOn.dbind (hQ.preprocess (encParamInput_mk_polyTime F _ _ (hp.comp s1)
      (encProd_mk (.const (encTLS13Label .sApTraffic)) (hth.comp s1)))) fun s2 hks =>
      (hP3.preprocess (encParamInput_mk_polyTime F _ _ (hp.comp (s1.comp s2))
        (encProd_mk (hs.comp (s1.comp s2)) (encProd_mk (hsk.comp (s1.comp s2))
          (encSilentOption_some (encProd_mk (hkc.comp s2) hks)))))).isOraclePPTOn

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `hybridFSToApExpandPRF`** via
`Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_hybridFSToApExpandPRF
    [∀ p, DecidableEq (PQPK p)] [∀ p, DecidableEq (PQCT p)] [∀ d, DecidableEq (F.Carrier d)]
    [∀ p, DecidableEq (R p)] [∀ p, DecidableEq (Aux p)] [∀ p, DecidableEq (K p)]
    (A : ∀ p, TLS13HybridScheme.HybridFSAdversary (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (SK p) (St₁ p) (St₂ p))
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
        ((S p).hybridFSToApExpandPRF
          (F.familySampleNonzeroExp p.secParam p.groupParameters) (A p))) := by
  have hTail := isOraclePPTOn_hybridFSToApTail ctx A hP3 opEncoding c hEncQ decK hDecK
    maxReply hMaxReply
  have hProg : IsOraclePPTOn (encHandshakeParam F) encBool (fun p => do
      let b ← ProbOracleComp.sample (hybridFullDraws (S := S) p)
      let sHTS ← ProbOracleComp.sample ($ᵗ K p)
      match ← ProbOracleComp.sample ((S p).hybridRunMatchedInput (A p).toHybridMitm b.pk b.sk
        b.rC b.rS b.pqPK b.pqCT (b.x • (S p).g) (b.y • (S p).g)
        ((S p).deriveFinishedKey sHTS) (S p).earlySecret) with
      | none => return false
      | some inp => hybridFSToApTail (S := S) A c decK maxReply p inp) := by
    refine IsOraclePPTOn.dsample_param ComputableInPolyTime.id'
      (isPPTOn_hybridFullDraws ctx) fun s1 hdraws => ?_
    refine IsOraclePPTOn.dsample_param s1 ctx.hUnifK fun s2 hsHTS => ?_
    have hp := s1.comp s2
    obtain ⟨hpk, hsk, hpqPK, hpqCT, _, hx, hy, hrC, hrS⟩ := hFullDrawFields ctx (hdraws.comp s2)
    have hRun :=
      (isPPTOn_hybridRunMatchedInput ctx (fun p => (A p).toHybridMitm) hP1 hP2).preprocess
        (encParamInput_mk_polyTime F _ _ hp (hStageMk ctx hpk hsk hrC hrS hpqPK hpqCT
          (hpGenSmul ctx hp hx) (hpGenSmul ctx hp hy)
          (ctx.hDeriveFinishedKey.comp (encParamInput_mk_polyTime F _ _ hp hsHTS))
          (ctx.hEarlySecret.comp hp)))
    exact (IsOraclePPTOn.dsample_option (Op := Op)
      (onNone := fun _ => pure false)
      (onSome := fun x inp => hybridFSToApTail (S := S) A c decK maxReply x.1.1 inp)
      hRun (ComputableInPolyTime.const false).isOraclePPTOn
      fun s3 hmi => hTail.preprocess (encParamInput_mk_polyTime F _ _ (hp.comp s3) hmi)).congr
      fun _ _ _ _ => congrArg (ProbOracleComp.runWith _ · _)
        (congrArg (Bind.bind _) (funext fun o => by cases o <;> rfl))
  refine hProg.congr fun p _ oracle s =>
    congrArg (fun prog => ProbOracleComp.runWith oracle prog s) ?_
  simp only [TLS13HybridScheme.hybridFSToApExpandPRF, hybridFullDraws, hybridFSToApTail,
    OracleCodec.toWord_bind, OracleCodec.toWord_sample, ProbOracleComp.sample_bind,
    ProbOracleComp.sample_pure, bind_assoc, pure_bind]
  iterate 8 refine congrArg (Bind.bind _) (funext fun _ => ?_)
  refine congrArg (Bind.bind _) (funext fun o => by
    cases o with
    | none => rfl
    | some _ =>
      simp only [apply_ite ((c p).toWord _ _), OracleCodec.toWord_bind, OracleCodec.toWord_query,
        OracleCodec.toWord_sample])

/-- **Uniform `(1^n, d)` strict oracle-PPT certificate for `hybridToSigForger`** via
`Cslib.OracleCodec.toWord` with a unary-polynomial reply cap. -/
theorem isOraclePPTOn_hybridToSigForger [∀ d, DecidableEq (F.Carrier d)]
    (M : ∀ p, TLS13HybridScheme.HybridMitm (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (St₁ p) (St₂ p))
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
          ((S x.param).hybridToSigForger
            (F.familySampleNonzeroExp x.param.secParam x.param.groupParameters)
            (M x.param) x.val)) := by
  have hQ := IsOraclePPTOn.queryWord_family ParamInput.param ParamInput.val
    (encParamInput_param_polyTime F _ _ .id') c hEncQ decSig hDecSig maxReply hMaxReply
  have hs := F.isPPTOn_familySampleNonzeroExp
    (encHandshakeParam_secParam_polyTime F ComputableInPolyTime.id')
    (encHandshakeParam_groupParameters_polyTime F ComputableInPolyTime.id')
  have hp0 := encParamInput_param_polyTime F _ ctx.encPK .id'
  unfold TLS13HybridScheme.hybridToSigForger TLS13HybridScheme.clientInit
  simp only [OracleCodec.toWord_bind, OracleCodec.toWord_sample, map_bind]
  refine IsOraclePPTOn.dsample_param hp0 ctx.hPQKeyGen fun s1 hpq =>
    IsOraclePPTOn.dsample_param (hp0.comp s1) hs fun s2 hx =>
    IsOraclePPTOn.dsample_param (hp0.comp (s1.comp s2)) hs fun s3 hy =>
    IsOraclePPTOn.dsample_param (hp0.comp (s1.comp (s2.comp s3))) ctx.hUnifR fun s4 hrC =>
    IsOraclePPTOn.dsample_param (hp0.comp (s1.comp (s2.comp (s3.comp s4)))) ctx.hUnifR
      fun s5 hrS => ?_
  have s15 := s1.comp (s2.comp (s3.comp (s4.comp s5)))
  have hp5 := hp0.comp s15
  have hch5 := hCHMk ctx (hrC.comp s5) ((encProd_fst hpq).comp (s2.comp (s3.comp (s4.comp s5))))
    (hpGenSmul ctx hp5 (hx.comp (s3.comp (s4.comp s5))))
  refine IsOraclePPTOn.dsample (hP1.preprocess (encParamInput_mk_polyTime F _ _ hp5 (encProd_mk
    ((encParamInput_val_polyTime F _ ctx.encPK .id').comp s15) hch5))) fun s6 hv6 => ?_
  have hp6 := hp5.comp s6
  have hch'6 := encProd_fst hv6
  have hy6 := hy.comp (s4.comp (s5.comp s6))
  simp only [apply_ite ((c _).toWord _ _), apply_ite (Functor.map _), pure_bind,
    OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query,
    OracleCodec.toWord_pure, map_bind, map_pure]
  refine IsOraclePPTOn.ite (hServerDHBad ctx hp6 hy6 hch'6) ?_ ?_
  · refine IsOraclePPTOn.dsample (hP2.preprocess (encParamInput_mk_polyTime F _ _ hp6
      (encProd_mk (encProd_snd hv6) encSilentOption_none))) fun s7 hv7 => ?_
    obtain ⟨hshC, heeC, hcertC, hsigC, _⟩ := hFlFields ctx (encProd_fst hv7)
    have hcvC := hCVMk ctx (hch5.comp (s6.comp s7)) hshC heeC hcertC
    exact (encProd_mk (ctx.hCVSignMsg.comp
      (encParamInput_mk_polyTime F _ _ (hp6.comp s7) hcvC)).encoding_comp hsigC).isOraclePPTOn
  · refine IsOraclePPTOn.dsample (ctx.hPQEncaps.preprocess
      (encParamInput_mk_polyTime F _ _ hp6 (hCHPQPK ctx hch'6))) fun s7 henc => ?_
    have hp7 := hp6.comp s7
    have hsh7 := hSHMk ctx (hrS.comp (s6.comp s7)) (encProd_fst henc)
      (hpGenSmul ctx hp7 (hy6.comp s7))
    have hcvS7 := hCVMk ctx (hch'6.comp s7) hsh7 (ctx.hServerEE.comp hp7) (ctx.hServerCert.comp hp7)
    refine IsOraclePPTOn.dbind (hQ.preprocess (encParamInput_mk_polyTime F (fun _ => List Byte)
      (fun _ => encByteList) hp7 (ctx.hCVSignMsg.comp
        (encParamInput_mk_polyTime F _ _ hp7 hcvS7)).encoding_comp)) fun s8 hsig => ?_
    have hp8 := hp7.comp s8
    have hfin := hServerFinTag ctx hp8 (hch'6.comp (s7.comp s8)) (hsh7.comp s8)
      ((encProd_snd henc).comp s8) (hy6.comp (s7.comp s8)) (hcvS7.comp s8) hsig
    have hflS := hFlMk ctx (hsh7.comp s8) (ctx.hServerEE.comp hp8)
      (ctx.hServerCert.comp hp8) hsig hfin
    refine IsOraclePPTOn.dsample (hP2.preprocess (encParamInput_mk_polyTime F _ _ hp8
      (encProd_mk ((encProd_snd hv6).comp (s7.comp s8)) (encSilentOption_some hflS))))
      fun s9 hv9 => ?_
    obtain ⟨hshC, heeC, hcertC, hsigC, _⟩ := hFlFields ctx (encProd_fst hv9)
    have hcvC := hCVMk ctx (hch5.comp (s6.comp (s7.comp (s8.comp s9)))) hshC heeC hcertC
    exact (encProd_mk (ctx.hCVSignMsg.comp
      (encParamInput_mk_polyTime F _ _ (hp8.comp s9) hcvC)).encoding_comp hsigC).isOraclePPTOn

private noncomputable def hybridServerRespondPair [∀ d, DecidableEq (F.Carrier d)]
    (p : HandshakeParam F) (sk : SK p) (rS : R p) (y : ZMod (F.order p.groupParameters))
    (ch' : HybridClientHello (PQPK p) (F.Carrier p.groupParameters) (R p)) :
    ProbComp (Option (HybridServerFlight (PQCT p) (F.Carrier p.groupParameters)
        (R p) (Aux p) (Sig p) (K p) ×
      HybridFullTranscript (PQPK p) (PQCT p) (F.Carrier p.groupParameters)
        (R p) (Aux p) (Sig p) (K p))) :=
  if ch'.tradShare = 0 ∨ y • (S p).g = 0 ∨ y • ch'.tradShare = 0 then
    pure none
  else do
    let enc ← (S p).pqKEM.encaps ch'.pqPK
    let sh : HybridServerHello _ _ _ := ⟨rS, enc.1, y • (S p).g⟩
    let tCV : HybridCVTranscript _ _ _ _ _ := ⟨ch', sh, (S p).serverEE, (S p).serverCert⟩
    let sig ← (S p).sigSign sk ((S p).cvSignMsg tCV)
    let tFin : HybridFinTranscript _ _ _ _ _ _ := ⟨tCV, sig⟩
    let hs := (S p).extractHybrid (S p).derivedEarly enc.2 (y • ch'.tradShare)
    let fin := (S p).mac ((S p).deriveFinishedKey
      ((S p).expand hs .sHsTraffic ((S p).hsHash ch' sh))) ((S p).finHash tFin)
    return some (⟨sh, (S p).serverEE, (S p).serverCert, sig, fin⟩, ⟨tFin, fin⟩)

private theorem isPPTOn_hybridServerRespondPair [∀ d, DecidableEq (F.Carrier d)] :
    IsPPTOn
      (encParamInput F
        (fun p => SK p × R p × ZMod (F.order p.groupParameters) ×
          HybridClientHello (PQPK p) (F.Carrier p.groupParameters) (R p))
        (fun p => encProd (ctx.encSK p)
          (encProd (ctx.encR p) (encProd (hExp p) (ctx.encCH p)))))
      encBits
      (fun x => let (sk, rS, y, ch') := x.val
        encOption (encProd (ctx.encFl x.param) (hFull ctx x.param)) <$>
          hybridServerRespondPair (S := S) x.param sk rS y ch') := by
  have hp0 := encParamInput_param_polyTime F _ (fun p =>
    encProd (ctx.encSK p) (encProd (ctx.encR p) (encProd (hExp p) (ctx.encCH p)))) .id'
  have hv0 := encParamInput_val_polyTime F _ (fun p =>
    encProd (ctx.encSK p) (encProd (ctx.encR p) (encProd (hExp p) (ctx.encCH p)))) .id'
  have hr0 := encProd_snd hv0
  have hy0 := encProd_fst (encProd_snd hr0)
  have hch'0 := encProd_snd (encProd_snd hr0)
  unfold hybridServerRespondPair
  simp only [apply_ite (Functor.map _), map_bind, map_pure]
  refine IsPPTOn.ite (hServerDHBad ctx hp0 hy0 hch'0)
    (encSilentOption_none
      (encA := fun x => encProd (ctx.encFl x.param) (hFull ctx x.param))).isPPTOn ?_
  refine IsPPTOn.dbind (ctx.hPQEncaps.preprocess (encParamInput_mk_polyTime F _ _ hp0 (hCHPQPK ctx
    hch'0))) fun s1 henc => ?_
  have hp1 := hp0.comp s1
  have hsh1 := hSHMk ctx ((encProd_fst hr0).comp s1) (encProd_fst henc)
    (hpGenSmul ctx hp1 (hy0.comp s1))
  have hcv1 := hCVMk ctx (hch'0.comp s1) hsh1 (ctx.hServerEE.comp hp1) (ctx.hServerCert.comp hp1)
  refine IsPPTOn.dbind (ctx.hSigSign.preprocess (encParamInput_mk_polyTime F _ _ hp1 (encProd_mk
    ((encProd_fst hv0).comp s1)
    (ctx.hCVSignMsg.comp (encParamInput_mk_polyTime F _ _ hp1 hcv1)).encoding_comp)))
    fun s2 hsig => ?_
  have hp2 := hp1.comp s2
  have hfin := hServerFinTag ctx hp2 (hch'0.comp (s1.comp s2)) (hsh1.comp s2)
    ((encProd_snd henc).comp s2) (hy0.comp (s1.comp s2)) (hcv1.comp s2) hsig
  exact (encSilentOption_some (encProd_mk (hFlMk ctx (hsh1.comp s2) (ctx.hServerEE.comp hp2)
    (ctx.hServerCert.comp hp2) hsig hfin)
    (hFullMk ctx (hFinMk ctx (hcv1.comp s2) hsig) hfin))).isPPTOn

private abbrev encHCRHFIn :=
  encParamInput F
    (fun p => HybridCVTranscript (PQPK p) (PQCT p) (F.Carrier p.groupParameters) (R p) (Aux p) ×
      HybridFinTranscript (PQPK p) (PQCT p) (F.Carrier p.groupParameters)
        (R p) (Aux p) (Sig p) ×
      HybridFullTranscript (PQPK p) (PQCT p) (F.Carrier p.groupParameters)
        (R p) (Aux p) (Sig p) (K p))
    (fun p => encProd (hCV ctx p) (encProd (hFin ctx p) (hFull ctx p)))

private theorem isPPTOn_hybridCRHF_aux [∀ d, DecidableEq (F.Carrier d)]
    (M : ∀ p, TLS13HybridScheme.HybridMitm (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl))
    (out : ∀ p, HybridCVTranscript (PQPK p) (PQCT p) (F.Carrier p.groupParameters) (R p) (Aux p) →
      HybridFinTranscript (PQPK p) (PQCT p) (F.Carrier p.groupParameters)
        (R p) (Aux p) (Sig p) →
      HybridFullTranscript (PQPK p) (PQCT p) (F.Carrier p.groupParameters)
        (R p) (Aux p) (Sig p) (K p) →
      List Byte × List Byte)
    (hOut : ComputableInPolyTime
      (fun x => let (tCV_C, tFin_C, tS) := x.val; out x.param tCV_C tFin_C tS)
      (encHCRHFIn ctx) (encProd encByteList encByteList)) :
    IsPPTOn (encHandshakeParam F) (encProd encByteList encByteList) (fun p => do
      let b ← hybridBaseDraws (S := S) p
      let ch : HybridClientHello _ _ _ := ⟨b.rC, b.pqPK, b.x • (S p).g⟩
      let (ch', st₁) ← (M p).phase1 b.pk ch
      match ← hybridServerRespondPair (S := S) p b.sk b.rS b.y ch' with
      | none =>
        let _ ← (M p).phase2 st₁ none
        return ([], [])
      | some (flightS, tS) =>
        let (flightC, _) ← (M p).phase2 st₁ (some flightS)
        let tCV_C : HybridCVTranscript _ _ _ _ _ := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
        return out p tCV_C ⟨tCV_C, flightC.certVerify⟩ tS) := by
  refine IsPPTOn.dbind_param ComputableInPolyTime.id' (isPPTOn_hybridBaseDraws ctx) fun s1 hb => ?_
  obtain ⟨hpk1, hsk1, hpqPK1, hx1, hy1, hrC1, hrS1⟩ := hBaseDrawFields ctx hb
  have hch1 := hCHMk ctx hrC1 hpqPK1 (hpGenSmul ctx s1 hx1)
  refine IsPPTOn.dbind (hP1.preprocess (encParamInput_mk_polyTime F _ _ s1 (encProd_mk hpk1 hch1)))
    fun s2 hv2 => ?_
  have hp2 := s1.comp s2
  have hSrv := (isPPTOn_hybridServerRespondPair ctx).preprocess (encParamInput_mk_polyTime F _ _ hp2
    (encProd_mk (hsk1.comp s2) (encProd_mk (hrS1.comp s2)
      (encProd_mk (hy1.comp s2) (encProd_fst hv2)))))
  refine (IsPPTOn.dbind_option
    (onNone := fun z => do
      let _ ← (M z.1.1).phase2 z.2.2 none
      return ([], []))
    (onSome := fun z srv => do
      let (flightC, _) ← (M z.1.1).phase2 z.2.2 (some srv.1)
      let ch : HybridClientHello _ _ _ := ⟨z.1.2.rC, z.1.2.pqPK, z.1.2.x • (S z.1.1).g⟩
      let tCV_C : HybridCVTranscript _ _ _ _ _ := ⟨ch, flightC.sh, flightC.ee, flightC.cert⟩
      return out z.1.1 tCV_C ⟨tCV_C, flightC.certVerify⟩ srv.2)
    hSrv ?_ ?_).congr fun z => by
      simp only [ProbComp.eval_bind]
      exact congrArg (PMF.bind _) (funext fun o => by cases o <;> rfl)
  · exact IsPPTOn.dbind (hP2.preprocess (encParamInput_mk_polyTime F _ _ hp2
      (encProd_mk (encProd_snd hv2) encSilentOption_none))) fun _ _ =>
      (ComputableInPolyTime.const ([], [])).isPPTOn
  · intro s3 hv3
    refine IsPPTOn.dbind (hP2.preprocess (encParamInput_mk_polyTime F _ _ (hp2.comp s3)
      (encProd_mk ((encProd_snd hv2).comp s3) (encSilentOption_some (encProd_fst hv3)))))
      fun s4 hv4 => ?_
    obtain ⟨hshC, heeC, hcertC, hsigC, _⟩ := hFlFields ctx (encProd_fst hv4)
    have hcvC := hCVMk ctx (hch1.comp (s2.comp (s3.comp s4))) hshC heeC hcertC
    exact (hOut.comp (encParamInput_mk_polyTime F _ _ ((hp2.comp s3).comp s4)
      (encProd_mk hcvC (encProd_mk (hFinMk ctx hcvC hsigC) ((encProd_snd hv3).comp s4))))).isPPTOn

private theorem hCRHFFields :
    ComputableInPolyTime ParamInput.param (encHCRHFIn ctx) (encHandshakeParam F) ∧
    ComputableInPolyTime (fun x => hCV ctx x.param x.val.1) (encHCRHFIn ctx) encBits ∧
    ComputableInPolyTime (fun x => hFin ctx x.param x.val.2.1) (encHCRHFIn ctx) encBits ∧
    ComputableInPolyTime (fun x => hCV ctx x.param x.val.2.2.fin.cv) (encHCRHFIn ctx) encBits ∧
    ComputableInPolyTime (fun x => hFin ctx x.param x.val.2.2.fin) (encHCRHFIn ctx) encBits := by
  have hp := encParamInput_param_polyTime F _
    (fun p => encProd (hCV ctx p) (encProd (hFin ctx p) (hFull ctx p))) .id'
  have hv := encParamInput_val_polyTime F _
    (fun p => encProd (hCV ctx p) (encProd (hFin ctx p) (hFull ctx p))) .id'
  have hfinS := (hFullFields ctx (encProd_snd (encProd_snd hv))).1
  exact ⟨hp, encProd_fst hv, encProd_fst (encProd_snd hv), hFinCV ctx hfinS, hfinS⟩

/-- **Uniform `(1^n, d)` strict-PPT certificate for `hybridToCVCRHF`**. -/
theorem isPPTOn_hybridToCVCRHF [∀ d, DecidableEq (F.Carrier d)]
    (M : ∀ p, TLS13HybridScheme.HybridMitm (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl)) :
    IsPPTOn (encHandshakeParam F) (encProd encByteList encByteList) (fun p =>
      (S p).hybridToCVCRHF (F.familySampleNonzeroExp p.secParam p.groupParameters) (M p)) := by
  have hOut : ComputableInPolyTime
      (fun x => ((S x.param).wire.encodeCVTranscript x.val.1,
        (S x.param).wire.encodeCVTranscript x.val.2.2.fin.cv))
      (encHCRHFIn ctx) (encProd encByteList encByteList) := by
    obtain ⟨hp, hcvC, _, hcvS, _⟩ := hCRHFFields ctx
    exact (ctx.hEncodeCV.comp (encParamInput_mk_polyTime F _ _ hp hcvC)).prod (ctx.hEncodeCV.comp
      (encParamInput_mk_polyTime F _ _ hp hcvS))
  refine (isPPTOn_hybridCRHF_aux ctx M hP1 hP2
    (fun p tCV_C _ tS => ((S p).wire.encodeCVTranscript tCV_C,
      (S p).wire.encodeCVTranscript tS.fin.cv)) hOut).congr fun _ => ?_
  simp only [TLS13HybridScheme.hybridToCVCRHF, TLS13HybridScheme.serverRespond,
    TLS13HybridScheme.clientInit, TLS13HybridScheme.deriveKeySchedule, hybridBaseDraws,
    hybridServerRespondPair, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  iterate 7 refine congrArg (PMF.bind _) (funext fun _ => ?_)
  split_ifs <;> simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- **Uniform `(1^n, d)` strict-PPT certificate for `hybridToBindCRHF`**. -/
theorem isPPTOn_hybridToBindCRHF
    [∀ p, DecidableEq (PQPK p)] [∀ p, DecidableEq (PQCT p)] [∀ d, DecidableEq (F.Carrier d)]
    [∀ p, DecidableEq (R p)] [∀ p, DecidableEq (Aux p)]
    (M : ∀ p, TLS13HybridScheme.HybridMitm (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl)) :
    IsPPTOn (encHandshakeParam F) (encProd encByteList encByteList) (fun p =>
      (S p).hybridToBindCRHF (F.familySampleNonzeroExp p.secParam p.groupParameters) (M p)) := by
  have hOut : ComputableInPolyTime
      (fun x => if x.val.1 ≠ x.val.2.2.fin.cv then
          ((S x.param).wire.encodeCVTranscript x.val.1,
            (S x.param).wire.encodeCVTranscript x.val.2.2.fin.cv)
        else
          ((S x.param).wire.encodeFinTranscript x.val.2.1,
            (S x.param).wire.encodeFinTranscript x.val.2.2.fin))
      (encHCRHFIn ctx) (encProd encByteList encByteList) := by
    obtain ⟨hp, hcvC, hfinC, hcvS, hfinS⟩ := hCRHFFields ctx
    have hne := decide_ne_of_enc hcvC hcvS
    have hA := (ctx.hEncodeCV.comp (encParamInput_mk_polyTime F _ _ hp hcvC)).prod
      (ctx.hEncodeCV.comp (encParamInput_mk_polyTime F _ _ hp hcvS))
    have hB := (ctx.hEncodeFin.comp (encParamInput_mk_polyTime F _ _ hp hfinC)).prod
      (ctx.hEncodeFin.comp (encParamInput_mk_polyTime F _ _ hp hfinS))
    realize_ppt
  refine (isPPTOn_hybridCRHF_aux ctx M hP1 hP2
    (fun p tCV_C tFin_C tS => if tCV_C ≠ tS.fin.cv then
        ((S p).wire.encodeCVTranscript tCV_C, (S p).wire.encodeCVTranscript tS.fin.cv)
      else
        ((S p).wire.encodeFinTranscript tFin_C, (S p).wire.encodeFinTranscript tS.fin))
    hOut).congr fun _ => ?_
  simp only [TLS13HybridScheme.hybridToBindCRHF, TLS13HybridScheme.serverRespond,
    TLS13HybridScheme.clientInit, TLS13HybridScheme.deriveKeySchedule, hybridBaseDraws,
    hybridServerRespondPair, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  iterate 7 refine congrArg (PMF.bind _) (funext fun _ => ?_)
  split_ifs
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, apply_ite PMF.pure, PMF.bind_bind,
      PMF.pure_bind]
    iterate 3 refine congrArg (PMF.bind _) (funext fun _ => ?_)
    have hite : ∀ (p : Prop) (d₁ d₂ : Decidable p) (a b : List Byte × List Byte),
        @ite (PMF _) p d₁ (PMF.pure a) (PMF.pure b) =
          ProbComp.eval (@ite (ProbComp _) p d₂ (pure a) (pure b)) := fun p _ _ _ _ => by
      by_cases hp : p <;> simp only [hp, ↓reduceIte, ProbComp.eval_pure]
    exact hite _ _ _ _ _

/-- **Uniform `(1^n, d)` strict-PPT certificate for `hybridBindToFkKDF`**. -/
theorem isPPTOn_hybridBindToFkKDF
    [∀ p, DecidableEq (PQPK p)] [∀ p, DecidableEq (PQCT p)] [∀ d, DecidableEq (F.Carrier d)]
    [∀ p, DecidableEq (R p)] [∀ p, DecidableEq (Aux p)] [∀ p, DecidableEq (K p)]
    [∀ p, DecidableEq (D p)]
    (M : ∀ p, TLS13HybridScheme.HybridMitm (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl)) :
    IsPPTOn ctx.encKeyIn encBool (fun x =>
      (S x.param).hybridBindToFkKDF
        (F.familySampleNonzeroExp x.param.secParam x.param.groupParameters) (M x.param) x.val) := by
  have hStage := isPPTOn_hybridRunMatchedStage ctx M hP1 hP2
    (fun p => (S p).hybridBindCont) (isPPTOn_hybridBindCont ctx)
  have hProg : IsPPTOn ctx.encKeyIn encBool (fun x => do
      let b ← hybridFullDraws (S := S) x.param
      (S x.param).hybridRunMatchedStage (M x.param) (S x.param).hybridBindCont
        b.pk b.sk b.rC b.rS b.pqPK b.pqCT (b.x • (S x.param).g) (b.y • (S x.param).g)
        x.val (S x.param).earlySecret) := by
    refine IsPPTOn.dbind_param (encParamInput_param_polyTime F _ (ctx.encK) .id')
      (isPPTOn_hybridFullDraws ctx) fun s1 hdraws => ?_
    have hp := (encParamInput_param_polyTime F _ (ctx.encK) .id').comp s1
    obtain ⟨hpk, hsk, hpqPK, hpqCT, _, hx, hy, hrC, hrS⟩ := hFullDrawFields ctx hdraws
    exact hStage.preprocess (encParamInput_mk_polyTime F _ _ hp (hStageMk ctx hpk hsk hrC hrS hpqPK
      hpqCT
      (hpGenSmul ctx hp hx) (hpGenSmul ctx hp hy)
      ((encParamInput_val_polyTime F _ (ctx.encK) .id').comp s1) (ctx.hEarlySecret.comp hp)))
  refine hProg.congr fun _ => ?_
  simp only [TLS13HybridScheme.hybridBindToFkKDF, hybridFullDraws, ProbComp.eval_bind,
    ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]

/-- **Uniform `(1^n, d)` strict-PPT certificate for `hybridBindToMACChoose`**. -/
theorem isPPTOn_hybridBindToMACChoose
    (M : ∀ p, TLS13HybridScheme.HybridMitm (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (St₁ p) (St₂ p))
    (hP1 : IsPPTOn ctx.encPhase1In encBits
      (fun x => let (pk, ch) := x.val; ctx.encPhase1Out x.param <$> (M x.param).phase1 pk ch)) :
    IsPPTOn (encHandshakeParam F) encBits (fun p =>
      encProd (ctx.encD p) (ctx.encMS p) <$>
        (S p).hybridBindToMACChoose
          (F.familySampleNonzeroExp p.secParam p.groupParameters) (M p)) := by
  have hProg : IsPPTOn (encHandshakeParam F) encBits (fun p => do
      let b ← hybridFullDraws (S := S) p
      let ch : HybridClientHello _ _ _ := ⟨b.rC, b.pqPK, b.x • (S p).g⟩
      let (_, st₁) ← (M p).phase1 b.pk ch
      let sh : HybridServerHello _ _ _ := ⟨b.rS, b.pqCT, b.y • (S p).g⟩
      let tCV_S : HybridCVTranscript _ _ _ _ _ := ⟨ch, sh, (S p).serverEE, (S p).serverCert⟩
      let sig ← (S p).sigSign b.sk ((S p).cvSignMsg tCV_S)
      return encProd (ctx.encD p) (ctx.encMS p)
        ((S p).finHash ⟨tCV_S, sig⟩, ⟨ch, sh, sig, st₁⟩)) := by
    refine IsPPTOn.dbind_param ComputableInPolyTime.id'
      (isPPTOn_hybridFullDraws ctx) fun s1 hdraws => ?_
    obtain ⟨hpk1, hsk1, hpqPK1, hpqCT1, _, hx1, hy1, hrC1, hrS1⟩ := hFullDrawFields ctx hdraws
    have hch1 := hCHMk ctx hrC1 hpqPK1 (hpGenSmul ctx s1 hx1)
    have hsh1 := hSHMk ctx hrS1 hpqCT1 (hpGenSmul ctx s1 hy1)
    refine IsPPTOn.dbind (hP1.preprocess (encParamInput_mk_polyTime F _ _ s1 (encProd_mk hpk1
      hch1))) fun s2 hv2 => ?_
    have hp2 := s1.comp s2
    have hcv2 := hCVMk ctx (hch1.comp s2) (hsh1.comp s2)
      (ctx.hServerEE.comp hp2) (ctx.hServerCert.comp hp2)
    refine IsPPTOn.dbind (ctx.hSigSign.preprocess (encParamInput_mk_polyTime F _ _ hp2 (encProd_mk
      (hsk1.comp s2)
      (ctx.hCVSignMsg.comp (encParamInput_mk_polyTime F _ _ hp2 hcv2)).encoding_comp))) fun s3 hsig
        => ?_
    have hp3 := hp2.comp s3
    have hfh := ctx.hFinHash.comp (encParamInput_mk_polyTime F _ _ hp3 (hFinMk ctx (hcv2.comp s3)
      hsig))
    have hms := hMSMk ctx (hch1.comp (s2.comp s3)) (hsh1.comp (s2.comp s3))
      hsig ((encProd_snd hv2).comp s3)
    exact (encProd_mk hfh hms).isPPTOn
  refine hProg.congr fun _ => ?_
  simp only [TLS13HybridScheme.hybridBindToMACChoose, hybridFullDraws, ProbComp.eval_map,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.bind_bind, PMF.pure_bind,
    PMF.pure_map]

/-- **Uniform `(1^n, d)` strict-PPT certificate for `hybridBindToMACGuess`**. -/
theorem isPPTOn_hybridBindToMACGuess
    (M : ∀ p, TLS13HybridScheme.HybridMitm (PQPK p) (PQCT p)
      (F.Carrier p.groupParameters) (R p) (Aux p) (Sig p) (K p) (PK p) (St₁ p) (St₂ p))
    (hP2 : IsPPTOn ctx.encPhase2In encBits
      (fun x => let (st₁, fl) := x.val; ctx.encPhase2Out x.param <$> (M x.param).phase2 st₁ fl)) :
    IsPPTOn ctx.encMACGuessIn encBits (fun x =>
      let (st, fin) := x.val
      encProd (ctx.encD x.param) (ctx.encK x.param) <$>
        (S x.param).hybridBindToMACGuess (M x.param) st fin) := by
  have hp0 := (encParamInput_param_polyTime F _ (fun p => encProd (ctx.encMS p) (ctx.encK p)) .id')
  have hv0 := (encParamInput_val_polyTime F _ (fun p => encProd (ctx.encMS p) (ctx.encK p)) .id')
  have hms0 := (encProd_fst hv0).of_enc_eq (g := fun x => encProd (ctx.encCH x.param)
    (encProd (ctx.encSH x.param) (encProd (ctx.encSig x.param) (ctx.encSt₁ x.param)))
    (x.val.1.ch, x.val.1.sh, x.val.1.sig, x.val.1.st₁)) fun _ => rfl
  have hch0 := encProd_fst hms0
  have hrest := encProd_snd hms0
  have hsh0 := encProd_fst hrest
  have hsig0 := encProd_fst (encProd_snd hrest)
  have hst₁0 := encProd_snd (encProd_snd hrest)
  have hflS0 := hFlMk ctx hsh0 (ctx.hServerEE.comp hp0)
    (ctx.hServerCert.comp hp0) hsig0 (encProd_snd hv0)
  unfold TLS13HybridScheme.hybridBindToMACGuess
  simp only [map_bind, map_pure]
  refine IsPPTOn.dbind (hP2.preprocess (encParamInput_mk_polyTime F _ _ hp0 (encProd_mk hst₁0
    (encSilentOption_some hflS0)))) fun s1 hv1 => ?_
  obtain ⟨hshC, heeC, hcertC, hsigC, hfinC⟩ := hFlFields ctx (encProd_fst hv1)
  have hfinT := hFinMk ctx (hCVMk ctx (hch0.comp s1) hshC heeC hcertC) hsigC
  exact (encProd_mk (ctx.hFinHash.comp (encParamInput_mk_polyTime F _ _ (hp0.comp s1) hfinT))
    hfinC).isPPTOn

end HybridCerts

end Cslib.Crypto.Protocols.Handshake.TLS13PQHybrid
