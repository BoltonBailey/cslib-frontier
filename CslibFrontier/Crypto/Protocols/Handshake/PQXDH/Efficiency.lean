/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle.Codec
public import CslibFrontier.Crypto.Protocols.Handshake.HandshakeEfficiency
public import CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Security
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Efficiency Certificates for Signal PQXDH Reductions

Fixed-parameter strict-PPT (`IsPPTOn`) and strict oracle-PPT (`IsOraclePPTOn`, lowered to word
oracles via `Cslib.OracleCodec.toWord`) efficiency certificates for every explicit security
reduction and counterexample attacker in `CslibFrontier.Crypto.Protocols.Handshake.PQXDH.Security`,
together with a concrete odd-prime non-vacuity witness (`G = ZMod 7`, `q = 7`) using
`ProbComp.sampleModNat`, `isPPTOn_sampleModNat`, and `closeTo_uniform_sampleModNat`.

## Main definitions

* `Cslib.Crypto.Protocols.Handshake.PQXDH.PQXDHEncCtx`: fixed-parameter encoding, `sampleExp`,
  and primitive-PPT context for a `PQXDHScheme`.
* `Cslib.Crypto.Protocols.Handshake.PQXDH.encPQXDHClassicalView`, `encPQXDHPQView`,
  `encPQXDHHybridView`, `encPQXDHKEMChallenge`: polynomial-time encodings for PQXDH views and
  KEM challenges.

## Main results

* Strict-PPT and strict oracle-PPT certificates for all PQXDH reductions and MITM attackers
  (`isPPTOn_sampleOptScalar`, `isPPTOn_pqxdhClassicalToDDH`,
  `isOraclePPTOn_pqxdhClassicalToDualPRF`, `isPPTOn_pqxdhPQToKEMCPA`,
  `isOraclePPTOn_pqxdhPQToDualPRF`, `isPPTOn_pqxdhLiftToClassical`, `isPPTOn_pqxdhLiftToPQ`,
  `isOraclePPTOn_pqxdhBundleAuthToEUFCMA`, `isPPTOn_pqxdhUnverifiedMITMPhase1`, and
  `isPPTOn_pqxdhUnverifiedMITMPhase2`).
-/

public section

namespace Cslib.Crypto.Protocols.Handshake.PQXDH

open Cslib Cslib.Crypto Cslib.Crypto.Protocols.Handshake Cslib.Probability Turing.MultiTapeTM
open PQXDHScheme

/-! ### 1. Structure encodings -/

section Encodings

variable {G PK_PQ SK_PQ CT_PQ K_PQ K : Type} {q : ℕ}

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

end Encodings

/-! ### 2. Fixed-parameter encoding and primitive-PPT context (`PQXDHEncCtx`) -/

/-- Fixed-parameter encoding, exponent-sampler, and primitive-PPT context for a `PQXDHScheme`. -/
structure PQXDHEncCtx {G PK_PQ SK_PQ CT_PQ K_PQ PK_Sig SK_Sig Msg_Sig Sig K M AD CT : Type}
    {q : ℕ} [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
    (S : PQXDHScheme G q PK_PQ SK_PQ CT_PQ K_PQ PK_Sig SK_Sig Msg_Sig Sig K M AD CT)
    (sampleExp : ProbComp (ZMod q)) where
  /-- Encoding of group elements. -/
  encG : G ↪ List Bool
  /-- Encoding of scalars in `ZMod q`. -/
  encExp : ZMod q ↪ List Bool
  /-- Encoding of PQKEM public keys. -/
  encPKPQ : PK_PQ ↪ List Bool
  /-- Encoding of PQKEM secret keys. -/
  encSKPQ : SK_PQ ↪ List Bool
  /-- Encoding of PQKEM ciphertexts. -/
  encCTPQ : CT_PQ ↪ List Bool
  /-- Encoding of PQKEM shared secrets. -/
  encKPQ : K_PQ ↪ List Bool
  /-- Encoding of signature verification keys. -/
  encPKSig : PK_Sig ↪ List Bool
  /-- Encoding of signed messages. -/
  encMsgSig : Msg_Sig ↪ List Bool
  /-- Encoding of signatures. -/
  encSig : Sig ↪ List Bool
  /-- Encoding of derived PQXDH shared keys. -/
  encK : K ↪ List Bool
  /-- Strict-PPT fair-coin-realizable scalar sampler `sampleExp`. -/
  hSampleExp : IsPPTOn encUnit encExp (fun _ => sampleExp)
  /-- Poly-time arbitrary scalar multiplication `(y, X) ↦ y • X`. -/
  hSmul2 : ComputableInPolyTime (fun p : ZMod q × G => p.1 • p.2) (encProd encExp encG) encG
  /-- Poly-time scalar multiplication in `ZMod q`. -/
  hMulExp : ComputableInPolyTime (fun p : ZMod q × ZMod q => p.1 * p.2)
    (encProd encExp encExp) encExp
  /-- Strict-PPT PQKEM key generation. -/
  hKEMKeyGen : IsPPTOn encUnit (encProd encPKPQ encSKPQ) (fun _ => S.pqKem.keyGen)
  /-- Strict-PPT PQKEM encapsulation. -/
  hKEMEncaps : IsPPTOn encPKPQ (encProd encCTPQ encKPQ) S.pqKem.encaps
  /-- Poly-time PQKEM decapsulation. -/
  hKEMDecaps : ComputableInPolyTime (fun p : SK_PQ × CT_PQ => S.pqKem.decaps p.1 p.2)
    (encProd encSKPQ encCTPQ) (encOption encKPQ)
  /-- Poly-time HKDF key combiner `(dh1, dh2, dh3, dh4, ssPQ) ↦ SK`. -/
  hHKDFCombine : ComputableInPolyTime
    (fun (dh1, dh2, dh3, dh4, ssPQ) => S.hkdfCombine dh1 dh2 dh3 dh4 ssPQ)
    (encProd encG (encProd encG (encProd encG (encProd (encOption encG) encKPQ)))) encK
  /-- Poly-time `encodeSPKMsg`. -/
  hEncodeSPK : ComputableInPolyTime S.encodeSPKMsg encG encMsgSig
  /-- Poly-time `encodePQPKMsg`. -/
  hEncodePQPK : ComputableInPolyTime S.encodePQPKMsg encPKPQ encMsgSig

/-! ### 3. Strict-PPT and strict oracle-PPT certificates for every PQXDH reduction -/

section Certs

variable {G PK_PQ SK_PQ CT_PQ K_PQ PK_Sig SK_Sig Msg_Sig Sig K M AD CT : Type} {q : ℕ}
  [NeZero q] [AddCommGroup G] [Module (ZMod q) G]
  {S : PQXDHScheme G q PK_PQ SK_PQ CT_PQ K_PQ PK_Sig SK_Sig Msg_Sig Sig K M AD CT}
  {sampleExp : ProbComp (ZMod q)}
  (ctx : PQXDHEncCtx S sampleExp)

/-- Classical-view encoding shorthand for `ctx`. -/
abbrev PQXDHEncCtx.encClassicalView :=
  encPQXDHClassicalView ctx.encExp ctx.encG ctx.encPKPQ ctx.encSKPQ ctx.encCTPQ ctx.encK

/-- Post-quantum-view encoding shorthand for `ctx`. -/
abbrev PQXDHEncCtx.encPQView :=
  encPQXDHPQView ctx.encExp ctx.encPKPQ ctx.encCTPQ ctx.encK

/-- Hybrid-view encoding shorthand for `ctx`. -/
abbrev PQXDHEncCtx.encHybridView :=
  encPQXDHHybridView ctx.encG ctx.encPKPQ ctx.encCTPQ ctx.encK

/-- KEM challenge encoding shorthand for `ctx`. -/
abbrev PQXDHEncCtx.encKEMChallenge :=
  encPQXDHKEMChallenge ctx.encPKPQ ctx.encCTPQ ctx.encKPQ

/-- Classical Dual-PRF query encoding `(dh1, dh2, dh4, ssPQ)` for `ctx`: right-nested `encProd`
framing `dh1`, `dh2`, `dh4` (`encOption ctx.encG`), followed by unframed `ssPQ`. -/
abbrev PQXDHEncCtx.encClassicalPRFQuery :=
  encProd ctx.encG (encProd ctx.encG (encProd (encOption ctx.encG) ctx.encKPQ))

/-- Post-quantum Dual-PRF query encoding `(dh1, dh2, dh3, dh4)` for `ctx`: right-nested `encProd`
framing `dh1`, `dh2`, `dh3`, followed by unframed `dh4` (`encOption ctx.encG`). -/
abbrev PQXDHEncCtx.encPQPRFQuery :=
  encProd ctx.encG (encProd ctx.encG (encProd ctx.encG (encOption ctx.encG)))

private theorem computable_pqxdhSmulBase :
    ComputableInPolyTime (fun x : ZMod q => x • S.g) ctx.encExp ctx.encG := by
  have := ctx.hSmul2
  realize_ppt

/-- **Strict-PPT certificate for `sampleOptScalar`**. -/
theorem isPPTOn_sampleOptScalar (useOPK : Bool) :
    IsPPTOn encUnit (encOption ctx.encExp) (fun _ => sampleOptScalar sampleExp useOPK) := by
  have := ctx.hSampleExp
  cases useOPK <;>
    · unfold sampleOptScalar
      simp only [Bool.false_eq_true, ↓reduceIte]
      realize_ppt

private theorem computable_optionMapSmulX :
    ComputableInPolyTime (fun p : Option (ZMod q) × G => p.1.map (· • p.2))
      (encProd (encOption ctx.encExp) ctx.encG) (encOption ctx.encG) := by
  have := ctx.hSmul2
  have heq : (fun p : Option (ZMod q) × G => p.1.map (· • p.2)) =
      fun p => match p.1 with | none => none | some o => some (o • p.2) := by
    funext ⟨o, X⟩
    cases o <;> rfl
  rw [heq]
  realize_ppt

private theorem computable_optionMapSmulBase :
    ComputableInPolyTime (fun o : Option (ZMod q) => o.map (· • S.g))
      (encOption ctx.encExp) (encOption ctx.encG) := by
  have := computable_pqxdhSmulBase ctx
  have heq : (fun o : Option (ZMod q) => o.map (· • S.g)) =
      fun o => match o with | none => none | some x => some (x • S.g) := by
    funext o
    cases o <;> rfl
  rw [heq]
  realize_ppt

private theorem computable_optionMapMulSmulBase :
    ComputableInPolyTime (fun p : ZMod q × Option (ZMod q) => p.2.map fun o => (p.1 * o) • S.g)
      (encProd ctx.encExp (encOption ctx.encExp)) (encOption ctx.encG) := by
  have := ctx.hMulExp
  have := computable_pqxdhSmulBase ctx
  have heq : (fun p : ZMod q × Option (ZMod q) => p.2.map fun o => (p.1 * o) • S.g) =
      fun p => match p.2 with | none => none | some o => some ((p.1 * o) • S.g) := by
    funext ⟨e, o⟩
    cases o <;> rfl
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `pqxdhClassicalToDDH`**. -/
theorem isPPTOn_pqxdhClassicalToDDH (useOPK : Bool)
    (A : PQXDHClassicalAdversary G q PK_PQ SK_PQ CT_PQ K)
    (hA : IsPPTOn ctx.encClassicalView encBool A) :
    IsPPTOn (encDDHTriple ctx.encG) encBool
      (fun (X, Y, Z) => S.pqxdhClassicalToDDH sampleExp useOPK A X Y Z) := by
  have := ctx.hSampleExp
  have := isPPTOn_sampleOptScalar ctx useOPK
  have := ctx.hKEMKeyGen
  have := ctx.hKEMEncaps
  have := ctx.hSmul2
  have := computable_optionMapSmulX ctx
  have := ctx.hHKDFCombine
  unfold pqxdhClassicalToDDH
  realize_ppt

/-- **Strict oracle-PPT certificate for `pqxdhClassicalToDualPRF`** via
`Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_pqxdhClassicalToDualPRF (useOPK : Bool)
    (A : PQXDHClassicalAdversary G q PK_PQ SK_PQ CT_PQ K)
    (hA : IsPPTOn ctx.encClassicalView encBool A)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (G × G × Option G × K_PQ) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encClassicalPRFQuery
      (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.pqxdhClassicalToDualPRF sampleExp useOPK A)) := by
  have := ctx.hSampleExp
  have := isPPTOn_sampleOptScalar ctx useOPK
  have := ctx.hKEMKeyGen
  have := ctx.hKEMEncaps
  have := computable_pqxdhSmulBase ctx
  have := ctx.hSmul2
  have := computable_optionMapSmulX ctx
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.pqxdhClassicalToDualPRF sampleExp useOPK A)) = (fun _ => do
      let ekA ← ProbOracleComp.sample sampleExp
      let spkB ← ProbOracleComp.sample sampleExp
      let ikA ← ProbOracleComp.sample sampleExp
      let ikB ← ProbOracleComp.sample sampleExp
      let opkB ← ProbOracleComp.sample (sampleOptScalar sampleExp useOPK)
      let (pkPQ, skPQ) ← ProbOracleComp.sample S.pqKem.keyGen
      let (pqct, ssPQ) ← ProbOracleComp.sample (S.pqKem.encaps pkPQ)
      let X := ekA • S.g
      let Y := spkB • S.g
      let key ← c.queryWord (fun _ => maxReply) (fun _ => decK)
        (ikA • Y, ikB • X, opkB.map (· • X), ssPQ)
      ProbOracleComp.sample (A ⟨ikA, ikB, opkB, pkPQ, skPQ, X, Y, pqct, key⟩)) := by
    funext _
    simp only [pqxdhClassicalToDualPRF, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
      OracleCodec.toWord_query]
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `pqxdhPQToKEMCPA`**. -/
theorem isPPTOn_pqxdhPQToKEMCPA (useOPK : Bool)
    (A : PQXDHPQAdversary q PK_PQ CT_PQ K)
    (hA : IsPPTOn ctx.encPQView encBool A) :
    IsPPTOn ctx.encKEMChallenge encBool (S.pqxdhPQToKEMCPA sampleExp useOPK A) := by
  have := ctx.hSampleExp
  have := isPPTOn_sampleOptScalar ctx useOPK
  have := ctx.hMulExp
  have := computable_pqxdhSmulBase ctx
  have := computable_optionMapMulSmulBase ctx
  have := ctx.hHKDFCombine
  unfold pqxdhPQToKEMCPA
  realize_ppt

/-- **Strict oracle-PPT certificate for `pqxdhPQToDualPRF`** via `Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_pqxdhPQToDualPRF (useOPK : Bool)
    (A : PQXDHPQAdversary q PK_PQ CT_PQ K)
    (hA : IsPPTOn ctx.encPQView encBool A)
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op (G × G × G × Option G) fun _ => K)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encPQPRFQuery
      (encProd opEncoding encBits))
    (decK : List Bool → K) (hDecK : ComputableInPolyTime decK encBits ctx.encK) (maxReply : ℕ) :
    IsOraclePPTOn encUnit encBool (fun _ =>
      c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.pqxdhPQToDualPRF sampleExp useOPK A)) := by
  have := ctx.hKEMKeyGen
  have := ctx.hKEMEncaps
  have := ctx.hSampleExp
  have := isPPTOn_sampleOptScalar ctx useOPK
  have := ctx.hMulExp
  have := computable_pqxdhSmulBase ctx
  have := computable_optionMapMulSmulBase ctx
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecK maxReply
  have heq : (fun _ : Unit => c.toWord (fun _ => maxReply) (fun _ => decK)
        (S.pqxdhPQToDualPRF sampleExp useOPK A)) = (fun _ => do
      let (pkPQ, _) ← ProbOracleComp.sample S.pqKem.keyGen
      let (pqct, _) ← ProbOracleComp.sample (S.pqKem.encaps pkPQ)
      let ikA ← ProbOracleComp.sample sampleExp
      let ekA ← ProbOracleComp.sample sampleExp
      let ikB ← ProbOracleComp.sample sampleExp
      let spkB ← ProbOracleComp.sample sampleExp
      let opkB ← ProbOracleComp.sample (sampleOptScalar sampleExp useOPK)
      let dh1 := (ikA * spkB) • S.g
      let dh2 := (ekA * ikB) • S.g
      let dh3 := (ekA * spkB) • S.g
      let dh4 := opkB.map fun o => (ekA * o) • S.g
      let key ← c.queryWord (fun _ => maxReply) (fun _ => decK) (dh1, dh2, dh3, dh4)
      ProbOracleComp.sample (A ⟨ikA, ekA, ikB, spkB, opkB, pkPQ, pqct, key⟩)) := by
    funext _
    simp only [pqxdhPQToDualPRF, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
      OracleCodec.toWord_query]
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for `pqxdhLiftToClassical`**. -/
theorem isPPTOn_pqxdhLiftToClassical
    (A : PQXDHHybridAdversary G PK_PQ CT_PQ K)
    (hA : IsPPTOn ctx.encHybridView encBool A) :
    IsPPTOn ctx.encClassicalView encBool (S.pqxdhLiftToClassical A) := by
  have := computable_pqxdhSmulBase ctx
  have := computable_optionMapSmulBase ctx
  unfold pqxdhLiftToClassical
  realize_ppt

/-- **Strict-PPT certificate for `pqxdhLiftToPQ`**. -/
theorem isPPTOn_pqxdhLiftToPQ
    (A : PQXDHHybridAdversary G PK_PQ CT_PQ K)
    (hA : IsPPTOn ctx.encHybridView encBool A) :
    IsPPTOn ctx.encPQView encBool (S.pqxdhLiftToPQ A) := by
  have := computable_pqxdhSmulBase ctx
  have := computable_optionMapSmulBase ctx
  unfold pqxdhLiftToPQ
  realize_ppt

/-- **Strict oracle-PPT certificate for `pqxdhBundleAuthToEUFCMA`** via
`Cslib.OracleCodec.toWord`. -/
theorem isOraclePPTOn_pqxdhBundleAuthToEUFCMA [DecidableEq G]
    (A : PQXDHBundleAuthAdversary G PK_PQ PK_Sig Sig)
    (hA : IsPPTOn
      (encProd ctx.encPKSig (encProd ctx.encG (encProd ctx.encSig
        (encProd ctx.encPKPQ ctx.encSig))))
      (encProd ctx.encG (encProd ctx.encSig (encProd ctx.encPKPQ ctx.encSig)))
      (fun (pkSig, spk, s1, pqpk, s2) => A pkSig spk s1 pqpk s2))
    {Op : Type} [DecidableEq Op] [Finite Op] (opEncoding : Op ↪ List Bool)
    (c : OracleCodec Op Msg_Sig fun _ => Sig)
    (hEncQ : ComputableInPolyTime c.encodeQuery ctx.encMsgSig (encProd opEncoding encBits))
    (decSig : List Bool → Sig)
    (hDecSig : ComputableInPolyTime decSig encBits ctx.encSig) (maxReply : ℕ) :
    IsOraclePPTOn ctx.encPKSig (encProd ctx.encMsgSig ctx.encSig) (fun pkSig =>
      c.toWord (fun _ => maxReply) (fun _ => decSig)
        (S.pqxdhBundleAuthToEUFCMA sampleExp A pkSig)) := by
  have := ctx.hSampleExp
  have := computable_pqxdhSmulBase ctx
  have := ctx.hKEMKeyGen
  have := ctx.hEncodeSPK
  have := ctx.hEncodePQPK
  have := IsOraclePPTOn.queryWord_const c hEncQ hDecSig maxReply
  have heq : (fun pkSig : PK_Sig => c.toWord (fun _ => maxReply) (fun _ => decSig)
        (S.pqxdhBundleAuthToEUFCMA sampleExp A pkSig)) = (fun pkSig => do
      let spkB ← ProbOracleComp.sample sampleExp
      let spkBPub := spkB • S.g
      let (pqpkB, _) ← ProbOracleComp.sample S.pqKem.keyGen
      let sigSPK ← c.queryWord (fun _ => maxReply) (fun _ => decSig) (S.encodeSPKMsg spkBPub)
      let sigPQPK ← c.queryWord (fun _ => maxReply) (fun _ => decSig) (S.encodePQPKMsg pqpkB)
      let (spk', sigSPK', pqpk', sigPQPK') ←
        ProbOracleComp.sample (A pkSig spkBPub sigSPK pqpkB sigPQPK)
      if spk' ≠ spkBPub then
        return (S.encodeSPKMsg spk', sigSPK')
      else
        return (S.encodePQPKMsg pqpk', sigPQPK')) := by
    funext pkSig
    simp only [pqxdhBundleAuthToEUFCMA, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
      OracleCodec.toWord_query]
    refine congrArg (Bind.bind _) (funext fun _ =>
      congrArg (Bind.bind _) (funext fun _ =>
        congrArg (Bind.bind _) (funext fun _ =>
          congrArg (Bind.bind _) (funext fun _ =>
            congrArg (Bind.bind _) (funext fun _ => ?_)))))
    split_ifs <;> rfl
  rw [heq]
  realize_ppt

/-- **Strict-PPT certificate for the defensive MITM counterexample phase 1
(`pqxdhUnverifiedMITMPhase1`)**. -/
theorem isPPTOn_pqxdhUnverifiedMITMPhase1 (spkM : ZMod q) :
    IsPPTOn encUnit (encProd ctx.encG (encProd ctx.encPKPQ ctx.encSKPQ))
      (fun _ => S.pqxdhUnverifiedMITMPhase1 spkM) := by
  have := ctx.hKEMKeyGen
  unfold pqxdhUnverifiedMITMPhase1
  realize_ppt

/-- **Strict-PPT certificate for the defensive MITM counterexample phase 2
(`pqxdhUnverifiedMITMPhase2`)**. -/
theorem isPPTOn_pqxdhUnverifiedMITMPhase2 [DecidableEq K] (spkM : ZMod q) :
    IsPPTOn (encProd ctx.encSKPQ (encProd ctx.encG (encProd ctx.encG
        (encProd ctx.encCTPQ (encProd ctx.encExp ctx.encK))))) encBool
      (fun (skM, ikA, ekA, pqct, ikB, k) =>
        S.pqxdhUnverifiedMITMPhase2 spkM skM ikA ekA pqct ikB k) := by
  have := ctx.hKEMDecaps
  have := ctx.hSmul2
  have := ctx.hHKDFCombine
  unfold pqxdhUnverifiedMITMPhase2
  realize_ppt

end Certs

/-! ### 4. Concrete odd-prime non-vacuity witness (`G = ZMod 7`, `q = 7`) -/

open scoped ENNReal NNReal

private abbrev encZMod7PQ : ZMod 7 ↪ List Bool :=
  ⟨fun a => encNat a.val, encNat.injective.comp (ZMod.val_injective 7)⟩

private noncomputable def pqxdhZMod7SampleExp (w : ℕ) : ProbComp (ZMod 7) :=
  (Nat.cast : ℕ → ZMod 7) <$> ProbComp.sampleModNat w 7

private theorem computable_natCast_zmod7PQ :
    ComputableInPolyTime (Nat.cast : ℕ → ZMod 7) encNat encZMod7PQ :=
  (show ComputableInPolyTime (fun x : ℕ => x % 7) encNat encNat by realize_ppt).of_enc_eq
    fun x => congrArg encNat (ZMod.val_natCast 7 x)

private theorem isPPTOn_pqxdhZMod7SampleExp (w : ℕ) :
    IsPPTOn encUnit encZMod7PQ (fun _ => pqxdhZMod7SampleExp w) :=
  (isPPTOn_sampleModNat (input := encUnit) (width := fun _ => w) (modulus := fun _ => 7)
    (.const w) (.const 7)).map computable_natCast_zmod7PQ

private theorem closeTo_pqxdhZMod7SampleExp (w : ℕ) :
    CloseTo (PMF.uniformOfFintype (ZMod 7)) (ProbComp.eval (pqxdhZMod7SampleExp w))
      (((7 : ℝ≥0) / 2 ^ w : ℝ≥0) : ℝ≥0∞) := by
  simpa only [pqxdhZMod7SampleExp, ProbComp.eval_map,
    ENNReal.coe_div (pow_ne_zero w two_ne_zero), ENNReal.coe_ofNat, ENNReal.coe_pow,
    Nat.cast_ofNat] using closeTo_uniform_sampleModNat w 7

/-- Concrete odd-prime `PQXDHScheme` over `G = ZMod 7`, `q = 7`, with a correct Boolean KEM,
a correct domain-separated signature scheme, and an AD-authenticating AEAD, witnessing joint
satisfiability of every hypothesis in `PQXDH.Security` and `PQXDHEncCtx`. -/
private noncomputable def pqxdhZMod7Scheme :
    PQXDHScheme (ZMod 7) 7 Bool Bool Bool Bool Unit Unit (Bool × ZMod 7) Bool Bool Bool
      (ZMod 7 × ZMod 7) (Bool × (ZMod 7 × ZMod 7)) where
  g := 1
  pqKem :=
    { keyGen := pure (false, false)
      encaps := fun pk => do
        let k ← $ᵗ Bool
        return (xor k pk, k)
      decaps := fun sk ct => some (xor ct sk) }
  sig :=
    { keyGen := pure ((), ())
      sign := fun _ m => pure m.1
      verify := fun _ m σ => decide (σ = m.1) }
  aead :=
    { encrypt := fun k m ad _ => (xor k m, ad)
      decrypt := fun k ct ad _ =>
        if ct.2 = ad then some (xor k ct.1) else none }
  encodeAD a b := (a, b)
  encodeSPKMsg x := (false, x)
  encodePQPKMsg p := (true, if p then 1 else 0)
  hkdfCombine dh1 dh2 dh3 dh4 ssPQ :=
    xor (decide (dh1 = 1)) (xor (decide (dh2 = 1))
      (xor (decide (dh3 = 1)) (xor (decide (dh4 = some 1)) ssPQ)))

private theorem pqxdhZMod7_kem_correct : pqxdhZMod7Scheme.pqKem.Correct := by
  intro ⟨pk, sk⟩ hK ⟨ct, k⟩ hE
  simp only [pqxdhZMod7Scheme, ProbComp.eval_pure,
    PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hK
  obtain ⟨rfl, rfl⟩ := hK
  simp only [pqxdhZMod7Scheme, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.support_bind, PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff,
    Prod.mk.injEq] at hE
  obtain ⟨b, -, rfl, rfl⟩ := hE
  simp [pqxdhZMod7Scheme]

private theorem pqxdhZMod7_sig_correct : pqxdhZMod7Scheme.sig.Correct := by
  intro ⟨pk, sk⟩ _ m σ hS
  simp only [pqxdhZMod7Scheme, ProbComp.eval_pure, PMF.support_pure,
    Set.mem_singleton_iff] at hS
  subst hS
  simp [pqxdhZMod7Scheme]

private theorem pqxdhZMod7_aead_correct : pqxdhZMod7Scheme.aead.Correct := by
  intro k m ad n
  simp [pqxdhZMod7Scheme]

private theorem pqxdhZMod7_aead_adCheck :
    ∀ k m ad₁ ad₂ n, ad₁ ≠ ad₂ →
      pqxdhZMod7Scheme.aead.decrypt k (pqxdhZMod7Scheme.aead.encrypt k m ad₁ n) ad₂ n = none := by
  intro k m ⟨a1, b1⟩ ⟨a2, b2⟩ n hne
  simp [pqxdhZMod7Scheme, hne]

private def pqxdhZMod7Ctx (w : ℕ) :
    PQXDHEncCtx pqxdhZMod7Scheme (pqxdhZMod7SampleExp w) where
  encG := encZMod7PQ
  encExp := encZMod7PQ
  encPKPQ := encBool
  encSKPQ := encBool
  encCTPQ := encBool
  encKPQ := encBool
  encPKSig := encUnit
  encMsgSig := encProd encBool encZMod7PQ
  encSig := encBool
  encK := encBool
  hSampleExp := isPPTOn_pqxdhZMod7SampleExp w
  hSmul2 := ComputableInPolyTime.of_finite _
  hMulExp := ComputableInPolyTime.of_finite _
  hKEMKeyGen := by realize_ppt [pqxdhZMod7Scheme]
  hKEMEncaps := by
    have := isPPTOn_uniform_bool encBool
    unfold pqxdhZMod7Scheme
    realize_ppt
  hKEMDecaps := ComputableInPolyTime.of_finite _
  hHKDFCombine := ComputableInPolyTime.of_finite _
  hEncodeSPK := ComputableInPolyTime.of_finite _
  hEncodePQPK := ComputableInPolyTime.of_finite _

private def boolMsgCodec : OracleCodec Unit (Bool × ZMod 7) fun _ => Bool where
  encodeQuery m := ((), m.1 :: List.replicate m.2.val true)
  decodeQuery req :=
    match req.2 with
    | b :: rest =>
      if hlt : rest.length < 7 then
        if rest = List.replicate rest.length true then some (b, ⟨rest.length, hlt⟩) else none
      else none
    | [] => none
  decodeQuery_eq_some_iff := by
    rintro ⟨⟨⟩, w⟩ ⟨b, x⟩
    constructor
    · intro h
      cases w with
      | nil => simp at h
      | cons c rest =>
        dsimp only at h
        split_ifs at h with hlt hrep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact Prod.ext rfl (congrArg (c :: ·) hrep.symm)
    · rintro ⟨_, rfl⟩
      simp only [List.length_replicate, x.val_lt, ↓reduceDIte, ↓reduceIte]
      rfl
  encodeReply _ := ⟨fun b => [b], fun a b h => by cases a <;> cases b <;> simp_all⟩

private def decBoolPQ (w : List Bool) : Bool := w.getD 0 false

/-- Concrete odd-prime non-vacuity witness instantiating `PQXDHEncCtx`, `OracleCodec.toWord`,
strict-PPT reduction certificates, best-of-both-worlds hybrid security (`pqxdh_hybrid_keyInd_adv_le`
for both 3-DH and 4-DH), EUF-CMA active prekey-bundle authentication
(`pqxdh_active_bundleAuth_adv_le`), and both missing-check defensive counterexamples
(`pqxdh_omitted_sigCheck_mitm_counterexample` and `pqxdh_omitted_ad_misbinding_counterexample`) on
`G = ZMod 7`, `q = 7`. -/
private example (w : ℕ) :
    IsPPTOn (encDDHTriple (pqxdhZMod7Ctx w).encG) encBool
      (fun (X, Y, Z) => pqxdhZMod7Scheme.pqxdhClassicalToDDH (pqxdhZMod7SampleExp w) true
        (pqxdhZMod7Scheme.pqxdhLiftToClassical (fun _ => pure false)) X Y Z) ∧
    IsPPTOn (pqxdhZMod7Ctx w).encKEMChallenge encBool
      (pqxdhZMod7Scheme.pqxdhPQToKEMCPA (pqxdhZMod7SampleExp w) true
        (pqxdhZMod7Scheme.pqxdhLiftToPQ (fun _ => pure false))) ∧
    IsOraclePPTOn (pqxdhZMod7Ctx w).encPKSig
      (encProd (pqxdhZMod7Ctx w).encMsgSig (pqxdhZMod7Ctx w).encSig)
      (fun pk => boolMsgCodec.toWord (fun _ => 1) (fun _ => decBoolPQ)
        (pqxdhZMod7Scheme.pqxdhBundleAuthToEUFCMA (pqxdhZMod7SampleExp w)
          (fun _ spk s1 pqpk s2 => pure (spk, s1, pqpk, s2)) pk)) ∧
    IsPPTOn encUnit (encProd (pqxdhZMod7Ctx w).encG
      (encProd (pqxdhZMod7Ctx w).encPKPQ (pqxdhZMod7Ctx w).encSKPQ))
      (fun _ => pqxdhZMod7Scheme.pqxdhUnverifiedMITMPhase1 1) ∧
    (∃ bound : ℝ≥0,
      Experiment.advantage
        (pqxdhZMod7Scheme.pqxdhHybridKeyIndExperiment false (fun _ => pure false) false)
        (pqxdhZMod7Scheme.pqxdhHybridKeyIndExperiment false (fun _ => pure false) true) ≤ bound) ∧
    (∃ bound : ℝ≥0,
      Experiment.advantage
        (pqxdhZMod7Scheme.pqxdhHybridKeyIndExperiment true (fun _ => pure false) false)
        (pqxdhZMod7Scheme.pqxdhHybridKeyIndExperiment true (fun _ => pure false) true) ≤ bound) ∧
    (∃ bound : ℝ≥0,
      Experiment.succProbability
        (pqxdhZMod7Scheme.pqxdhBundleAuthExperiment
          (fun _ spk s1 pqpk s2 => pure (spk, s1, pqpk, s2))) ≤ bound) ∧
    Experiment.advantage
      (pqxdhZMod7Scheme.pqxdhUnverifiedKeyIndExperiment
        (pqxdhZMod7Scheme.pqxdhUnverifiedMITMAdversary 1) false)
      (pqxdhZMod7Scheme.pqxdhUnverifiedKeyIndExperiment
        (pqxdhZMod7Scheme.pqxdhUnverifiedMITMAdversary 1) true) =
      1 - (Fintype.card Bool : ℝ≥0)⁻¹ ∧
    (let bundle : PQXDHPrekeyBundle (ZMod 7) Bool Unit Bool :=
       ⟨(4 : ZMod 7) • 1, (), (0 : ZMod 7) • 1, false, none, false, true⟩
     let SConst : PQXDHScheme (ZMod 7) 7 Bool Bool Bool Bool Unit Unit (Bool × ZMod 7) Bool Bool
         Bool (ZMod 7 × ZMod 7) (Bool × (ZMod 7 × ZMod 7)) :=
       { pqxdhZMod7Scheme with encodeAD := fun _ _ => ((0 : ZMod 7), (0 : ZMod 7)) }
     (∀ out ∈ (ProbComp.eval (SConst.pqxdhInitiator 1 3 bundle true)).support,
       ∃ msg sk, out = some (msg, sk, (0, 0)) ∧
         SConst.pqxdhResponder 4 0 none false { msg with ikAPub := (2 : ZMod 7) • 1 } =
           some ⟨sk, (0, 0), true⟩) ∧
     (∀ out ∈ (ProbComp.eval (pqxdhZMod7Scheme.pqxdhInitiator 1 3 bundle true)).support,
       ∃ msg sk ad, out = some (msg, sk, ad) ∧
         pqxdhZMod7Scheme.pqxdhResponder 4 0 none false { msg with ikAPub := (2 : ZMod 7) • 1 } =
           none)) := by
  have hbi : Function.Bijective fun c : ZMod 7 => c • (1 : ZMod 7) :=
    ⟨fun _ _ h => by simpa using h, fun y => ⟨y, by simp⟩⟩
  have hTrivH : IsPPTOn (pqxdhZMod7Ctx w).encHybridView encBool
      (fun _ => pure false) := by realize_ppt
  have hDomSep : ∀ x y, pqxdhZMod7Scheme.encodeSPKMsg x ≠ pqxdhZMod7Scheme.encodePQPKMsg y :=
    fun _ _ h => Bool.noConfusion (Prod.mk.inj h).1
  have hSPKInj : Function.Injective pqxdhZMod7Scheme.encodeSPKMsg :=
    fun _ _ h => (Prod.mk.inj h).2
  have hPQInj : Function.Injective pqxdhZMod7Scheme.encodePQPKMsg := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact absurd (Prod.mk.inj h).2 (by decide)
    · exact absurd (Prod.mk.inj h).2 (by decide)
    · rfl
  refine ⟨
    isPPTOn_pqxdhClassicalToDDH (pqxdhZMod7Ctx w) true _
      (isPPTOn_pqxdhLiftToClassical (pqxdhZMod7Ctx w) _ hTrivH),
    isPPTOn_pqxdhPQToKEMCPA (pqxdhZMod7Ctx w) true _
      (isPPTOn_pqxdhLiftToPQ (pqxdhZMod7Ctx w) _ hTrivH),
    isOraclePPTOn_pqxdhBundleAuthToEUFCMA (pqxdhZMod7Ctx w)
      (fun _ spk s1 pqpk s2 => pure (spk, s1, pqpk, s2)) (by realize_ppt)
      encUnit boolMsgCodec (ComputableInPolyTime.of_finite _)
      decBoolPQ (by realize_ppt [decBoolPQ]) 1,
    isPPTOn_pqxdhUnverifiedMITMPhase1 (pqxdhZMod7Ctx w) 1,
    ⟨_, pqxdhZMod7Scheme.pqxdh_hybrid_keyInd_adv_le hbi
      (pqxdhZMod7SampleExp w) (closeTo_pqxdhZMod7SampleExp w) false _⟩,
    ⟨_, pqxdhZMod7Scheme.pqxdh_hybrid_keyInd_adv_le hbi
      (pqxdhZMod7SampleExp w) (closeTo_pqxdhZMod7SampleExp w) true _⟩,
    ⟨_, pqxdhZMod7Scheme.pqxdh_active_bundleAuth_adv_le hDomSep hSPKInj hPQInj
      (pqxdhZMod7SampleExp w) (closeTo_pqxdhZMod7SampleExp w) _⟩,
    pqxdhZMod7Scheme.pqxdh_omitted_sigCheck_mitm_counterexample pqxdhZMod7_kem_correct 1,
    pqxdhZMod7Scheme.pqxdh_omitted_ad_misbinding_counterexample
      pqxdhZMod7_kem_correct pqxdhZMod7_sig_correct pqxdhZMod7_aead_correct
      pqxdhZMod7_aead_adCheck (fun _ _ _ h => (Prod.mk.inj h).1)
      1 2 3 4 0 none true (0, 0) (by decide) (by decide)
      (pkPQ := false) (skPQ := false) (by simp [pqxdhZMod7Scheme])
      (pkSig := ()) (skSig := ()) (by simp [pqxdhZMod7Scheme])
      (by simp [pqxdhZMod7Scheme]) (by simp [pqxdhZMod7Scheme])⟩

end Cslib.Crypto.Protocols.Handshake.PQXDH
