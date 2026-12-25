/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
public import CslibFrontier.Crypto.Protocols.SSP.PPT
public import CslibFrontier.Crypto.Protocols.UC.HetMultiSession
public import CslibFrontier.Crypto.Protocols.UC.MultiSession
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT closure and computational composition for heterogeneous multi-session UC

Library infrastructure toward #5293 and #6043 (no cited result): equips the fixed-arity
heterogeneous multi-session UC constructions of
`CslibFrontier.Crypto.Protocols.UC.HetMultiSession` with total word-port presentations, directly
certifies the single-hop reduction `hetSessionHopEnv` via `SSP.isPPT_hybridDistinguisherDep` and
the `UC → SSP.Package` bridges in `CslibFrontier.Crypto.Protocols.SSP.PPT`, and derives an
asymptotic computational heterogeneous multi-session composition theorem
(`negligible_advantage_composeHetFamily_of_isPPT`).

All word-port and interface definitions (`hetMultiPartyInterface`, `WordPort.hetMultiNet`) work
uniformly for every arity `m : ℕ`, including `m = 0`. No implication is claimed between these
strict-PPT word-model predicates and the call-budget predicates (`PolyBounded`) of
`UC.HetMultiSession`, nor to Canetti's ITM model ([Canetti2020], Section 6.3).

## Main definitions

* `Cslib.Crypto.Protocols.UC.hetMultiPartyInterface`: finite-channel (`Fin m`) word interface for
  `hetMultiPartySpec`.
* `Cslib.Crypto.Protocols.UC.WordPort.hetMultiNet`: total word port for `HetMultiNetQ` and tagged
  sigma replies `NetR ⊕ ((j : Fin m) × SubR j)`, defined for all `m : ℕ`.
* `Cslib.Crypto.Protocols.UC.HetMultiHybridProtocol.IsPPT`: strict-PPT predicate for a
  heterogeneous multi-session hybrid protocol.
* `Cslib.Crypto.Protocols.UC.PPTCertificate.hetMultiHybridWrap`,
  `Cslib.Crypto.Protocols.UC.multiHybridWrapCert`: lift a `PPTCertificate` through
  `pkgMultiHybridWrap` / `multiHybridWrap` onto `WordPort.hetMultiNet` or compatible homogeneous
  network ports.
* `Cslib.Crypto.Protocols.UC.fin2PiCodec`,
  `Cslib.Crypto.Protocols.UC.parFinDepCert`, `Cslib.Crypto.Protocols.UC.parFin2Cert`:
  two-session specialization of `finPiCodec` and `SSP.parFinDep` `PPTCertificate` combinators.

## Main results

* `Cslib.Crypto.Protocols.UC.isCostBounded_liftHetMultiParty`,
  `Cslib.Crypto.Protocols.UC.isCostBounded_liftMultiParty`,
  `Cslib.Crypto.Protocols.UC.isCostBounded_pkgMultiHybridWrap_handle`,
  `Cslib.Crypto.Protocols.UC.isCostBounded_multiHybridWrap_handle`: transport `requestCost`
  bounds through `liftHetMultiParty`, `liftMultiParty`, `pkgMultiHybridWrap`, and
  `multiHybridWrap`.
* `Cslib.Crypto.Protocols.UC.Environment.IsPPT.hetSessionHopEnv`: direct strict-PPT witness for
  `hetSessionHopEnv` (requiring strict-PPT and reply-bound certificates only for simulated sessions
  `j ≠ j₀`).
* `Cslib.Crypto.Protocols.UC.negligible_advantage_composeHetFamily_of_isPPT`: computational
  heterogeneous multi-session UC composition for fixed arity `m`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Word interfaces and total word ports for heterogeneous multi-session UC -/

private theorem computable_fin_channel_word {m : ℕ} {f : Fin m → List Bool → List Bool}
    (hf : ∀ j, ComputableInPolyTime (f j) encBits encBits) :
    ComputableInPolyTime (fun p : Fin m × List Bool => f p.1 p.2)
      (encProd (encFinite (Fin m)) encBits) encBits :=
  ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Fin m)) (tag := Prod.fst)
    (branch := fun j p => f j p.2) (by realize_ppt) fun j => by
      have := hf j; realize_ppt

/-- Library construction (no cited definition): finite-channel (`Fin m`) word interface for
`hetMultiPartySpec m n SubIn SubOut`, storing the session index in the finite channel tag. -/
@[expose] noncomputable def hetMultiPartyInterface {m n : ℕ} {SubIn SubOut : Fin m → Type}
    (subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))) :
    WordInterface (hetMultiPartySpec m n SubIn SubOut) where
  Channel := Fin m
  channel c := c.session
  request c := (subParty c.session).query (c.party, c.input)
  decodeQuery j w :=
    let p := (subParty j).queryDecoder.decode w
    ⟨j, p.1, p.2⟩
  decodeQuery_request c := by
    cases c with | mk s p x =>
    dsimp only
    rw [(subParty s).queryDecoder.decode_enc]
  reply c := (subParty c.session).reply
  decodeReply c := (subParty c.session).replyDecoder.decode
  decodeReply_reply c r := (subParty c.session).replyDecoder.decode_enc r
  replyNormalize j w := (subParty j).reply ((subParty j).replyDecoder.decode w)
  reply_decodeReply _ _ := rfl
  computable_replyNormalize := by
    exact computable_fin_channel_word fun j =>
      (subParty j).replyDecoder.computableInPolyTime.encoding_comp
  requestNormalize j w := (subParty j).query ((subParty j).queryDecoder.decode w)
  request_decodeQuery _ _ := ⟨rfl, rfl⟩
  computable_requestNormalize := by
    exact computable_fin_channel_word fun j =>
      (subParty j).queryDecoder.computableInPolyTime.encoding_comp

private theorem sumSigmaEnc_injective {m : ℕ} {A : Type} {B : Fin m → Type}
    (eA : A ↪ List Bool) (eB : (j : Fin m) → B j ↪ List Bool) :
    Function.Injective (fun
      | Sum.inl a => false :: eA a
      | Sum.inr (⟨j, b⟩ : Sigma B) =>
          true :: encProd (encFinite (Fin m)) encBits (j, eB j b)) := by
  intro a b h
  rcases a with a₁ | ⟨j₁, b₁⟩ <;> rcases b with a₂ | ⟨j₂, b₂⟩ <;>
    simp only [List.cons.injEq, reduceCtorEq, false_and, true_and] at h
  · exact congrArg Sum.inl (eA.injective h)
  · rcases Prod.mk.inj ((encProd (encFinite (Fin m)) encBits).injective h) with ⟨rfl, hb⟩
    exact congrArg (fun x => Sum.inr (⟨j₁, x⟩ : (j : Fin m) × B j)) ((eB j₁).injective hb)

private theorem sumSigmaDec_decode_enc {m : ℕ} {A : Type} {B : Fin m → Type}
    {eA : A ↪ List Bool} (dA : Decoder eA)
    {eB : (j : Fin m) → B j ↪ List Bool} (dB : (j : Fin m) → Decoder (eB j))
    (r : A ⊕ ((j : Fin m) × B j)) :
    (let w := match r with
      | .inl a => false :: eA a
      | .inr ⟨j, b⟩ => true :: encProd (encFinite (Fin m)) encBits (j, eB j b)
     if w.headD false then
       if hm : 0 < m then
         let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
         let j := (Decoder.finite (Fin m)).decode (undelimit w.tail)
         Sum.inr (⟨j, (dB j).decode (dropDelimited w.tail)⟩ : (i : Fin m) × B i)
       else .inl (dA.decode [])
     else .inl (dA.decode w.tail)) = r := by
  rcases r with a | ⟨j, b⟩
  · simp only [List.headD_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, dA.decode_enc]
  · have hm : 0 < m := Nat.zero_lt_of_lt j.isLt
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    simp only [List.headD_cons, ↓reduceIte, dite_eq_left hm, List.tail_cons, encProd_apply,
      encBits_apply, dropDelimited_delimit_append]
    rw [undelimit_delimit_append, (Decoder.finite (Fin m)).decode_enc]
    simp only [(dB j).decode_enc]

private theorem sumSigmaDec_computable {m : ℕ} {A : Type} {B : Fin m → Type}
    {eA : A ↪ List Bool} (dA : Decoder eA)
    {eB : (j : Fin m) → B j ↪ List Bool} (dB : (j : Fin m) → Decoder (eB j)) :
    ComputableInPolyTime
      (fun w : List Bool =>
        if w.headD false then
          if hm : 0 < m then
            let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
            let j := (Decoder.finite (Fin m)).decode (undelimit w.tail)
            Sum.inr (⟨j, (dB j).decode (dropDelimited w.tail)⟩ : (i : Fin m) × B i)
          else .inl (dA.decode [])
        else .inl (dA.decode w.tail))
      encBits
      ⟨fun
        | .inl a => false :: eA a
        | .inr ⟨j, b⟩ => true :: encProd (encFinite (Fin m)) encBits (j, eB j b),
        sumSigmaEnc_injective eA eB⟩ := by
  have hA := dA.computableInPolyTime.encoding_comp
  have hfalse : ComputableInPolyTime
      (fun w : List Bool => false :: eA (dA.decode w.tail)) encBits encBits := by realize_ppt
  have htrue : ComputableInPolyTime
      (fun w : List Bool =>
        if hm : 0 < m then
          let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
          let j := (Decoder.finite (Fin m)).decode (undelimit w.tail)
          true :: encProd (encFinite (Fin m)) encBits
            (j, eB j ((dB j).decode (dropDelimited w.tail)))
        else false :: eA (dA.decode [])) encBits encBits := by
    by_cases hm : 0 < m
    · let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      have hfin := (Decoder.finite (Fin m)).computableInPolyTime
      refine (ComputableInPolyTime.finite_cases (tagEncoding := encFinite (Fin m))
        (tag := fun w : List Bool => (Decoder.finite (Fin m)).decode (undelimit w.tail))
        (branch := fun j w =>
          true :: encProd (encFinite (Fin m)) encBits
            (j, eB j ((dB j).decode (dropDelimited w.tail))))
        (by realize_ppt) fun j => ?_).of_enc_eq fun w => by
          simp only [dite_eq_left hm]; rfl
      have hsub := (dB j).computableInPolyTime.encoding_comp
      realize_ppt
    · simp only [dite_eq_right hm]
      exact ComputableInPolyTime.const (encIn := encBits) (encOut := encBits)
        (false :: eA (dA.decode []))
  have hcomb : ComputableInPolyTime
      (fun w : List Bool =>
        if w.headD false then
          if hm : 0 < m then
            let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
            let j := (Decoder.finite (Fin m)).decode (undelimit w.tail)
            true :: encProd (encFinite (Fin m)) encBits
              (j, eB j ((dB j).decode (dropDelimited w.tail)))
          else false :: eA (dA.decode [])
        else false :: eA (dA.decode w.tail)) encBits encBits := by realize_ppt
  refine hcomb.of_enc_eq fun w => ?_
  cases hw : w.headD false
  · simp only [Bool.false_eq_true, ↓reduceIte]; rfl
  · by_cases hm : 0 < m
    · simp only [↓reduceIte, dite_eq_left hm]; rfl
    · simp only [↓reduceIte, dite_eq_right hm]; rfl

/-- Library construction (no cited definition): canonical total `WordPort` for heterogeneous
multi-session network traffic `HetMultiNetQ m NetQ SubQ` / `NetR ⊕ ((j : Fin m) × SubR j)`, valid
for every arity `m : ℕ` including `m = 0`. -/
@[expose] noncomputable def WordPort.hetMultiNet {m : ℕ} {NetQ NetR : Type}
    {SubQ SubR : Fin m → Type}
    (net : WordPort NetQ NetR) (subNet : (j : Fin m) → WordPort (SubQ j) (SubR j)) :
    WordPort (HetMultiNetQ m NetQ SubQ) (NetR ⊕ ((j : Fin m) × SubR j)) :=
  let sumSigmaEnc {A : Type} {B : Fin m → Type}
      (eA : A ↪ List Bool) (eB : (j : Fin m) → B j ↪ List Bool) :
      A ⊕ ((j : Fin m) × B j) ↪ List Bool :=
    ⟨fun
      | .inl a => false :: eA a
      | .inr ⟨j, b⟩ => true :: encProd (encFinite (Fin m)) encBits (j, eB j b),
      by exact sumSigmaEnc_injective eA eB⟩
  let sumSigmaDec {A : Type} {B : Fin m → Type}
      {eA : A ↪ List Bool} (dA : Decoder eA)
      {eB : (j : Fin m) → B j ↪ List Bool} (dB : (j : Fin m) → Decoder (eB j)) :
      Decoder (sumSigmaEnc eA eB) :=
    { decode w :=
        if w.headD false then
          if hm : 0 < m then
            let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
            let j := (Decoder.finite (Fin m)).decode (undelimit w.tail)
            .inr ⟨j, (dB j).decode (dropDelimited w.tail)⟩
          else .inl (dA.decode [])
        else .inl (dA.decode w.tail)
      decode_enc := by exact sumSigmaDec_decode_enc dA dB
      computable := by exact (sumSigmaDec_computable dA dB).exists_degree }
  let qEquiv : HetMultiNetQ m NetQ SubQ ≃ NetQ ⊕ ((j : Fin m) × SubQ j) :=
    { toFun
        | .outer q => .inl q
        | .sub j q => .inr ⟨j, q⟩
      invFun
        | .inl q => .outer q
        | .inr ⟨j, q⟩ => .sub j q
      left_inv q := by cases q <;> rfl
      right_inv q := by rcases q with _ | ⟨_, _⟩ <;> rfl }
  WordPort.ofEquiv qEquiv
    (sumSigmaDec net.queryDecoder fun j => (subNet j).queryDecoder)
    (Equiv.refl _)
    (sumSigmaDec net.replyDecoder fun j => (subNet j).replyDecoder)

/-! ### Predicate for heterogeneous multi-session hybrid protocols -/

/-- Library construction (no cited definition): a heterogeneous multi-session hybrid protocol is
strict PPT in this library's word model when it admits a `PPTCertificate` from
`hetMultiPartyInterface subParty` to `WordInterface.protocol party net`. -/
@[expose] def HetMultiHybridProtocol.IsPPT {m n : ℕ} {In Out NetQ NetR : Type}
    {SubIn SubOut : Fin m → Type}
    (ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut)
    (party : WordPort (Fin n × In) (Option Out)) (net : WordPort NetQ NetR)
    (subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))) : Prop :=
  Machine.IsPPTFamily ρ (hetMultiPartyInterface subParty) (WordInterface.protocol party net)

/-! ### Strict-PPT and reply-bound closure for `pkgMultiHybridWrap` and `absorbHetMultiHybrid` -/

section Wrap

private noncomputable def liftHetMultiPartyPortMap {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type}
    (subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (subNet : (j : Fin m) → WordPort (NQ j) (NR j)) :
    WordInterface.PortMap (hetMultiPartyInterface subParty)
      (SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j)) where
  queryMap c := ⟨c.session, .inl (c.party, c.input)⟩
  replyBack _ r := r
  channelMap j := ⟨j, .inl ()⟩
  wordMap _ w := w
  replyMap _ w := w
  channelMap_channel _ := rfl
  wordMap_request _ := rfl
  decodeReply_replyMap _ _ := rfl
  wordMap_poly := by realize_ppt
  replyMap_poly := by realize_ppt

private theorem adapt_liftHetMultiPartyPortMap {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type}
    {α : Type}
    (subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (subNet : (j : Fin m) → WordPort (NQ j) (NR j))
    (prog : ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) α) :
    (liftHetMultiPartyPortMap subParty subNet).adapt prog = liftHetMultiParty prog := by
  rw [WordInterface.PortMap.adapt, ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  exact congrArg (OracleComp.interpret · prog)
    (funext fun | .inl _ => rfl | .inr _ => id_map _)

private theorem support_lowerWith_liftHetMultiParty {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type}
    {α : Type}
    (subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (subNet : (j : Fin m) → WordPort (NQ j) (NR j))
    (limit : ℕ) (prog : ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) α) :
    OracleComp.support
        (ProbOracleComp.lowerWith
          (SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j)) limit
          (liftHetMultiParty prog)) =
      OracleComp.support (ProbOracleComp.lowerWith (hetMultiPartyInterface subParty) limit prog) :=
  adapt_liftHetMultiPartyPortMap subParty subNet prog ▸
    (liftHetMultiPartyPortMap subParty subNet).support_lowerWith_adapt (fun _ _ => rfl) limit prog

private theorem certifiedStep_pkgWrap_subBranch
    {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut NQ NR : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
    (subNet : (j : Fin m) → WordPort (NQ j) (NR j))
    (chOut : Type) [Finite chOut]
    (cert : PPTCertificate ρ (hetMultiPartyInterface subParty) (WordInterface.protocol party net))
    (subReplyWord : (j : Fin m) → List Bool → List Bool)
    (hsubReplyWord : ∀ j, ComputableInPolyTime (subReplyWord j) encBits encBits) (j : Fin m) :
    let iIn := SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j)
    IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam n) (encFinite chOut) encBits) (encProd encBits encBits)
      (fun x : PPTParam n × (chOut × List Bool) × List Bool =>
        let q := (subNet j).queryDecoder.decode (dropDelimited x.2.1.2.tail)
        (fun r => (subReplyWord j ((subNet j).reply r),
          (cert.codec x.1.secParam x.1.corrupted).enc
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))) <$>
          ProbOracleComp.lowerWith iIn x.1.replyBound
            (ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut NQ NR) ⟨j, .inr q⟩)) := by
  intro iIn
  have hsubQ := (subNet j).queryDecoder.computableInPolyTime.encoding_comp
  have hnorm := cert.normalize
  have hsubR := hsubReplyWord j
  have hq : IsOraclePPTOn (Operation := iIn.Channel)
      (encHandlerCall (encPPTParam n) (encFinite chOut) encBits) encBits
      fun x =>
        let q := (subNet j).queryDecoder.decode (dropDelimited x.2.1.2.tail)
        iIn.reply ⟨j, .inr q⟩ <$> ProbOracleComp.lowerWith iIn x.1.replyBound
          (ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut NQ NR) ⟨j, .inr q⟩) :=
    iIn.isOraclePPTOn_lowerWith_query
      (ComputableInPolyTime.const (encIn := encHandlerCall (encPPTParam n)
        (encFinite chOut) encBits) (encOut := encFinite iIn.Channel) ⟨j, .inr ()⟩)
      (by
        change ComputableInPolyTime
          (fun x : PPTParam n × (chOut × List Bool) × List Bool =>
            (subNet j).query ((subNet j).queryDecoder.decode (dropDelimited x.2.1.2.tail))) _ _
        unfold encHandlerCall; realize_ppt)
      (by unfold encHandlerCall; realize_ppt)
  have hst : ComputableInPolyTime
      (fun z : (PPTParam n × (chOut × List Bool) × List Bool) × List Bool =>
        (cert.codec z.1.1.secParam z.1.1.corrupted).enc
          ((cert.codec z.1.1.secParam z.1.1.corrupted).decode z.1.2.2))
      (encProd (encHandlerCall (encPPTParam n) (encFinite chOut) encBits) encBits) encBits :=
    hnorm.comp (g := fun z : (PPTParam n × (chOut × List Bool) × List Bool) × List Bool =>
      (z.1.1, z.1.2.2)) (by unfold encHandlerCall; realize_ppt)
  exact (hq.map_with (f := fun x repW =>
      (subReplyWord j repW,
        (cert.codec x.1.secParam x.1.corrupted).enc
          ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2)))
    (by unfold encHandlerCall; realize_ppt)).congr fun _ _ _ _ => by
      simp only [Functor.map_map]; rfl

private theorem certifiedStep_pkgWrap_subNet
    {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut NQ NR : Fin m → Type} {OuterR : Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
    (subNet : (j : Fin m) → WordPort (NQ j) (NR j))
    (outerNet : WordPort (HetMultiNetQ m NetQ NQ) (NetR ⊕ OuterR))
    (cert : PPTCertificate ρ (hetMultiPartyInterface subParty) (WordInterface.protocol party net))
    (subEnc : Fin m ↪ List Bool) (subTag : List Bool → Fin m)
    (hsubTag : ComputableInPolyTime subTag encBits subEnc)
    (subReplyWord : (j : Fin m) → List Bool → List Bool)
    (hsubReplyWord : ∀ j, ComputableInPolyTime (subReplyWord j) encBits encBits)
    (g : PPTParam n → List Bool → ℕ) :
    let iIn := SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j)
    let iOut := WordInterface.protocol party outerNet
    CertifiedStep cert iIn (chOut := iOut.Channel) g
      (fun p _ w state =>
        let j := subTag (undelimit w.tail)
        let q := (subNet j).queryDecoder.decode (dropDelimited w.tail)
        (fun r => (subReplyWord j ((subNet j).reply r),
          (cert.codec p.secParam p.corrupted).enc
            ((cert.codec p.secParam p.corrupted).decode state))) <$>
          ProbOracleComp.lowerWith iIn p.replyBound
            (ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut NQ NR) ⟨j, .inr q⟩)) := by
  intro iIn iOut
  refine ⟨?_, fun p _ w s res hres => ?_⟩
  · refine IsOraclePPTOn.finite_cases (Operation := iIn.Channel)
      (tagEncoding := subEnc)
      (tag := fun x : PPTParam n × (iOut.Channel × List Bool) × List Bool =>
        subTag (undelimit x.2.1.2.tail))
      (branch := fun j x =>
        let q := (subNet j).queryDecoder.decode (dropDelimited x.2.1.2.tail)
        (fun r => (subReplyWord j ((subNet j).reply r),
          (cert.codec x.1.secParam x.1.corrupted).enc
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))) <$>
          ProbOracleComp.lowerWith iIn x.1.replyBound
            (ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut NQ NR) ⟨j, .inr q⟩))
      (by unfold encHandlerCall; realize_ppt) fun j =>
      certifiedStep_pkgWrap_subBranch subNet iOut.Channel cert subReplyWord hsubReplyWord j
  · obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    rw [(cert.codec p.secParam p.corrupted).decode_enc]
    exact Nat.le_add_right _ _

private theorem pkgWrap_outer_lower_eq
    {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut NQ NR : Fin m → Type} {OuterR : Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
    (subNet : (j : Fin m) → WordPort (NQ j) (NR j))
    (inj : (j : Fin m) → NR j → OuterR)
    (outerNet : WordPort (HetMultiNetQ m NetQ NQ) (NetR ⊕ OuterR))
    (hreply_inl : ∀ r : NetR, outerNet.reply (.inl r) = false :: net.reply r)
    (cert : PPTCertificate ρ (hetMultiPartyInterface subParty) (WordInterface.protocol party net))
    (p : PPTParam n) (q : NetQ) (st : List Bool) :
    let iIn := SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j)
    let iOut := WordInterface.protocol party outerNet
    ((fun result => (iOut.reply (.inr (.outer q)) result.1,
        (cert.codec p.secParam p.corrupted).enc result.2)) <$>
      ProbOracleComp.lowerWith iIn p.replyBound
        (((pkgMultiHybridWrap inj (ρ p.secParam p.corrupted)).handle (.inr (.outer q))).run
          ((cert.codec p.secParam p.corrupted).decode st))) =
    ((fun out : List Bool × List Bool => (false :: out.1, out.2)) <$>
      (fun result => (net.reply result.1, (cert.codec p.secParam p.corrupted).enc result.2)) <$>
        ProbOracleComp.lowerWith iIn p.replyBound
          ((liftHetMultiPartyPortMap subParty subNet).adapt
            (((ρ p.secParam p.corrupted).handle (.inr q)).run
              ((cert.codec p.secParam p.corrupted).decode st)))) := by
  intro iIn iOut
  change (fun result : (NetR ⊕ OuterR) × _ =>
      (outerNet.reply result.1, (cert.codec p.secParam p.corrupted).enc result.2)) <$>
    ProbOracleComp.lowerWith iIn p.replyBound
      (liftHetMultiParty ((Sum.inl <$> (ρ p.secParam p.corrupted).handle (.inr q)).run _)) = _
  rw [StateT.run_map, liftHetMultiParty_map, ProbOracleComp.lowerWith,
    ProbOracleComp.simulate_map, adapt_liftHetMultiPartyPortMap, Functor.map_map, Functor.map_map]
  exact congrArg (· <$> _) (funext fun r => Prod.ext (hreply_inl r.1) rfl)

private theorem certifiedStep_pkgWrap_net
    {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut NQ NR : Fin m → Type} {OuterR : Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
    (subNet : (j : Fin m) → WordPort (NQ j) (NR j))
    (inj : (j : Fin m) → NR j → OuterR)
    (outerNet : WordPort (HetMultiNetQ m NetQ NQ) (NetR ⊕ OuterR))
    (cert : PPTCertificate ρ (hetMultiPartyInterface subParty) (WordInterface.protocol party net))
    (subEnc : 0 < m → Fin m ↪ List Bool) (subTag : (hm : 0 < m) → List Bool → Fin m)
    (hsubTag : ∀ hm, ComputableInPolyTime (subTag hm) encBits (subEnc hm))
    (subReplyWord : (j : Fin m) → List Bool → List Bool)
    (hsubReplyWord : ∀ j, ComputableInPolyTime (subReplyWord j) encBits encBits)
    (fallbackWord : List Bool → List Bool)
    (hfallback : ComputableInPolyTime fallbackWord encBits encBits)
    (g : PPTParam n → List Bool → ℕ)
    (hg_tail : ∀ p w, cert.growth p w.tail ≤ g p w)
    (hg_fb : ∀ p w, cert.growth p (fallbackWord w) ≤ g p w)
    (hreply_inl : ∀ r : NetR, outerNet.reply (.inl r) = false :: net.reply r)
    (hreply_inr : ∀ j (r : NR j), outerNet.reply (.inr (inj j r)) =
      subReplyWord j ((subNet j).reply r))
    (hdec : ∀ w : List Bool, outerNet.queryDecoder.decode w =
      if w.headD false then
        if hm : 0 < m then
          .sub (subTag hm (undelimit w.tail))
            ((subNet (subTag hm (undelimit w.tail))).queryDecoder.decode (dropDelimited w.tail))
        else .outer (net.queryDecoder.decode (fallbackWord w))
      else .outer (net.queryDecoder.decode w.tail)) :
    let iIn := SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j)
    let iOut := WordInterface.protocol party outerNet
    CertifiedStep cert iIn (chOut := iOut.Channel) g
      (fun p _ w state =>
        wordHandle (fun κ C => pkgMultiHybridWrap inj (ρ κ C))
          iIn iOut cert.codec p (.inr (), w) state) := by
  intro iIn iOut
  let Mwrap := fun κ C => pkgMultiHybridWrap (NQ := NQ) inj (ρ κ C)
  let pm := liftHetMultiPartyPortMap subParty subNet
  have houter (reqMap : List Bool → List Bool) (hreq : ComputableInPolyTime reqMap encBits encBits)
      (hg : ∀ p w, cert.growth p (reqMap w) ≤ g p w) :=
    (CertifiedStep.adapt (chOut := iOut.Channel) (g := g) cert pm id
      ComputableInPolyTime.id' (fun _ => rfl) (fun _ => rfl)
      (fun p _ w => List.length_take_le p.replyBound w) (.inr ()) reqMap hreq hg).tagReply false
  have hfalse := houter List.tail ComputableInPolyTime.bitsTail hg_tail
  have hstep {fTrue} (hT : CertifiedStep cert iIn (chOut := iOut.Channel) g fTrue)
      (hEq : ∀ p ch w state, w.headD false = true →
        wordHandle Mwrap iIn iOut cert.codec p (.inr (), w) state = fTrue p ch w state) :
      CertifiedStep cert iIn (chOut := iOut.Channel) g
        (fun p _ w state => wordHandle Mwrap iIn iOut cert.codec p (.inr (), w) state) := by
    refine (CertifiedStep.condHead hT hfalse).congr fun p ch w state => ?_
    cases hw : w.headD false
    · rw [ite_eq_right Bool.false_ne_true]
      have hdw : iOut.decodeQuery (.inr ()) w = .inr (.outer (net.queryDecoder.decode w.tail)) := by
        change Sum.inr (outerNet.queryDecoder.decode w) = _
        rw [hdec w, hw, ite_eq_right Bool.false_ne_true]
      dsimp only [wordHandle]
      rw [hdw]
      exact pkgWrap_outer_lower_eq subNet inj outerNet hreply_inl cert _ _ _
    · rw [ite_eq_left rfl]; exact hEq p ch w state hw
  by_cases hm : 0 < m
  · refine hstep (certifiedStep_pkgWrap_subNet subNet outerNet cert (subEnc hm) (subTag hm)
      (hsubTag hm) subReplyWord hsubReplyWord g) fun p _ w state hw => ?_
    have hdw : iOut.decodeQuery (.inr ()) w =
        .inr (.sub (subTag hm (undelimit w.tail))
          ((subNet (subTag hm (undelimit w.tail))).queryDecoder.decode
            (dropDelimited w.tail))) := by
      change Sum.inr (outerNet.queryDecoder.decode w) = _
      rw [hdec w, hw, ite_eq_left rfl, dite_eq_left hm]
    dsimp only [wordHandle]
    rw [hdw]
    dsimp only [Mwrap, pkgMultiHybridWrap, StateT.run, StateT.lift]
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, bind_pure_comp,
      Functor.map_map]
    exact congrArg (· <$> _) (funext fun r => Prod.ext (hreply_inr _ r) rfl)
  · refine hstep (houter fallbackWord hfallback hg_fb) fun p _ w state hw => ?_
    have hdw : iOut.decodeQuery (.inr ()) w =
        .inr (.outer (net.queryDecoder.decode (fallbackWord w))) := by
      change Sum.inr (outerNet.queryDecoder.decode w) = _
      rw [hdec w, hw, ite_eq_left rfl, dite_eq_right hm]
    dsimp only [wordHandle]
    rw [hdw]
    exact pkgWrap_outer_lower_eq subNet inj outerNet hreply_inl cert _ _ _

private noncomputable def pkgMultiHybridWrapCert
    {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut NQ NR : Fin m → Type} {OuterR : Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
    (subNet : (j : Fin m) → WordPort (NQ j) (NR j))
    (inj : (j : Fin m) → NR j → OuterR)
    (outerNet : WordPort (HetMultiNetQ m NetQ NQ) (NetR ⊕ OuterR))
    (cert : PPTCertificate ρ (hetMultiPartyInterface subParty) (WordInterface.protocol party net))
    (subEnc : 0 < m → Fin m ↪ List Bool) (subTag : (hm : 0 < m) → List Bool → Fin m)
    (hsubTag : ∀ hm, ComputableInPolyTime (subTag hm) encBits (subEnc hm))
    (subReplyWord : (j : Fin m) → List Bool → List Bool)
    (hsubReplyWord : ∀ j, ComputableInPolyTime (subReplyWord j) encBits encBits)
    (fallbackWord : List Bool → List Bool)
    (hfallback : ComputableInPolyTime fallbackWord encBits encBits)
    (g : PPTParam n → List Bool → ℕ)
    (hg_poly : PolyBounded
      (fun pair : PPTParam n × List Bool => (encProd (encPPTParam n) encBits pair).length)
      (fun pair => g pair.1 pair.2))
    (hg_self : ∀ p w, cert.growth p w ≤ g p w) (hg_tail : ∀ p w, cert.growth p w.tail ≤ g p w)
    (hg_fb : ∀ p w, cert.growth p (fallbackWord w) ≤ g p w)
    (hreply_inl : ∀ r : NetR, outerNet.reply (.inl r) = false :: net.reply r)
    (hreply_inr : ∀ j (r : NR j), outerNet.reply (.inr (inj j r)) =
      subReplyWord j ((subNet j).reply r))
    (hdec : ∀ w : List Bool, outerNet.queryDecoder.decode w =
      if w.headD false then
        if hm : 0 < m then
          .sub (subTag hm (undelimit w.tail))
            ((subNet (subTag hm (undelimit w.tail))).queryDecoder.decode (dropDelimited w.tail))
        else .outer (net.queryDecoder.decode (fallbackWord w))
      else .outer (net.queryDecoder.decode w.tail)) :
    PPTCertificate (fun κ C => pkgMultiHybridWrap inj (ρ κ C))
      (SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j))
      (WordInterface.protocol party outerNet) :=
  let iIn := SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j)
  let iOut := WordInterface.protocol party outerNet
  let pm := liftHetMultiPartyPortMap subParty subNet
  have hstep : CertifiedStep cert iIn (chOut := iOut.Channel) g
      (fun p ch w state =>
        wordHandle (fun κ C => pkgMultiHybridWrap inj (ρ κ C)) iIn iOut cert.codec p (ch, w)
          state) := by
    refine CertifiedStep.byChannel fun ch => ?_
    rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · have hparty := CertifiedStep.adapt (chOut := iOut.Channel) (g := g) cert pm id
        ComputableInPolyTime.id' (fun _ => rfl) (fun _ => rfl)
        (fun p _ w => List.length_take_le p.replyBound w) (.inl ()) id ComputableInPolyTime.id'
        hg_self
      exact hparty.congr fun _ _ _ _ => by
        dsimp only [wordHandle, pm, pkgMultiHybridWrap, StateT.run]
        rw [adapt_liftHetMultiPartyPortMap]
        rfl
    · exact certifiedStep_pkgWrap_net subNet inj outerNet cert subEnc subTag hsubTag subReplyWord
        hsubReplyWord fallbackWord hfallback g hg_tail hg_fb hreply_inl hreply_inr hdec
  { codec := cert.codec
    init := cert.init
    normalize := cert.normalize
    growth := g
    growth_poly := hg_poly
    handle := hstep.ppt
    preserve := fun p req s res hres => hstep.preserve p req.1 req.2 s res hres }

/-- Lift a `PPTCertificate` for a heterogeneous multi-session hybrid protocol `ρ` through
`pkgMultiHybridWrap`, keeping its state codec and exposing the additive growth bound
`cert.growth p w + cert.growth p w.tail + cert.growth p []` via
`PPTCertificate.hetMultiHybridWrap_growth` for downstream steady-growth composition. -/
noncomputable def PPTCertificate.hetMultiHybridWrap
    {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut NQ NR : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
    (cert : PPTCertificate ρ (hetMultiPartyInterface subParty) (WordInterface.protocol party net))
    (subNet : (j : Fin m) → WordPort (NQ j) (NR j)) :
    PPTCertificate
      (fun κ C => pkgMultiHybridWrap (fun j r => (⟨j, r⟩ : (i : Fin m) × NR i)) (ρ κ C))
      (SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j))
      (WordInterface.protocol party (WordPort.hetMultiNet net subNet)) :=
  let g (p : PPTParam n) (w : List Bool) : ℕ :=
    cert.growth p w + cert.growth p w.tail + cert.growth p []
  have hgp : PolyBounded
      (fun pair : PPTParam n × List Bool => (encProd (encPPTParam n) encBits pair).length)
      (fun pair => g pair.1 pair.2) := by
    have hnil : ComputableInPolyTime
        (fun pair : PPTParam n × List Bool => (pair.1, ([] : List Bool)))
        (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by realize_ppt
    have hgNil := cert.growth_poly.comp hnil.polyBounded_length
    growth_poly [cert.growth_poly, hgNil, List.length_tail]
  pkgMultiHybridWrapCert subNet (fun j r => (⟨j, r⟩ : (i : Fin m) × NR i))
    (WordPort.hetMultiNet net subNet) cert (fun _ => encFinite (Fin m))
    (fun hm w => let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; (Decoder.finite (Fin m)).decode w)
    (fun hm => let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; (Decoder.finite (Fin m)).computableInPolyTime)
    (fun j w => true :: encProd (encFinite (Fin m)) encBits (j, w)) (fun _ => by realize_ppt)
    (fun _ => []) (ComputableInPolyTime.const []) g hgp
    (fun _ _ => by dsimp only [g]; omega) (fun _ _ => by dsimp only [g]; omega)
    (fun _ _ => by dsimp only [g]; omega) (fun _ => rfl) (fun _ _ => rfl) fun w => by
      dsimp only [WordPort.hetMultiNet, WordPort.ofEquiv, WordPort.ofDecoder, Decoder.mapEquiv,
        Decoder.map, Equiv.coe_fn_symm_mk]
      cases w.headD false
      · rfl
      · by_cases hm : 0 < m
        · simp only [dite_eq_left hm]; rfl
        · simp only [dite_eq_right hm]; rfl

/-- Explicit additive growth equation for `PPTCertificate.hetMultiHybridWrap`. -/
@[simp]
theorem PPTCertificate.hetMultiHybridWrap_growth
    {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut NQ NR : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
    (cert : PPTCertificate ρ (hetMultiPartyInterface subParty) (WordInterface.protocol party net))
    (subNet : (j : Fin m) → WordPort (NQ j) (NR j)) (p : PPTParam n) (w : List Bool) :
    (cert.hetMultiHybridWrap subNet).growth p w =
      cert.growth p w + cert.growth p w.tail + cert.growth p [] := by
  dsimp only [PPTCertificate.hetMultiHybridWrap, pkgMultiHybridWrapCert]

/-- Lift a `PPTCertificate` for a homogeneous `MultiHybridProtocol` through `multiHybridWrap`
onto an untagged composed network `WordPort` `outerNet` decoding `.sub` branches via unary
`WordPort.finDecoder m` when `0 < m` and `.outer` on `w.tail` otherwise. -/
noncomputable def multiHybridWrapCert
    {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
    (subNet : WordPort NQ NR) (outerNet : WordPort (MultiNetQ m NetQ NQ) (NetR ⊕ NR))
    (cert : PPTCertificate ρ (hetMultiPartyInterface fun _ : Fin m => subParty)
      (WordInterface.protocol party net))
    (hreply_inl : ∀ r : NetR, outerNet.reply (.inl r) = false :: net.reply r)
    (hreply_inr : ∀ r : NR, outerNet.reply (.inr r) = true :: subNet.reply r)
    (hdec : ∀ w : List Bool, outerNet.queryDecoder.decode w =
      if w.headD false then
        if hm : 0 < m then
          let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
          .sub ((WordPort.finDecoder m).decode (undelimit w.tail))
            (subNet.queryDecoder.decode (dropDelimited w.tail))
        else .outer (net.queryDecoder.decode w.tail)
      else .outer (net.queryDecoder.decode w.tail)) :
    PPTCertificate (fun κ C => multiHybridWrap (NQ := NQ) (NR := NR) (ρ κ C))
      (SSP.depSessionInterface fun _ : Fin m => WordInterface.exec subParty subNet)
      (WordInterface.protocol party outerNet) :=
  let g (p : PPTParam n) (w : List Bool) : ℕ := cert.growth p w + cert.growth p w.tail
  pkgMultiHybridWrapCert (fun _ => subNet) (fun _ r => r) outerNet cert
    (fun _ => encFinEnum (Fin m))
    (fun hm w => let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩; (WordPort.finDecoder m).decode w)
    (fun hm => let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩; (WordPort.finDecoder m).computableInPolyTime)
    (fun _ w => true :: w) (fun _ => by realize_ppt) List.tail ComputableInPolyTime.bitsTail g
    (by growth_poly [cert.growth_poly, List.length_tail])
    (fun _ _ => Nat.le_add_right _ _) (fun _ _ => Nat.le_add_left _ _)
    (fun _ _ => Nat.le_add_left _ _) hreply_inl (fun _ => hreply_inr) hdec

/-- Explicit additive growth equation for `multiHybridWrapCert`. -/
@[simp]
theorem multiHybridWrapCert_growth
    {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    {ρ : MultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : WordPort (Fin n × SubIn) (Option SubOut)}
    (subNet : WordPort NQ NR) (outerNet : WordPort (MultiNetQ m NetQ NQ) (NetR ⊕ NR))
    (cert : PPTCertificate ρ (hetMultiPartyInterface fun _ : Fin m => subParty)
      (WordInterface.protocol party net))
    (hreply_inl : ∀ r : NetR, outerNet.reply (.inl r) = false :: net.reply r)
    (hreply_inr : ∀ r : NR, outerNet.reply (.inr r) = true :: subNet.reply r)
    (hdec : ∀ w : List Bool, outerNet.queryDecoder.decode w =
      if w.headD false then
        if hm : 0 < m then
          let _ : NeZero m := ⟨Nat.ne_of_gt hm⟩
          .sub ((WordPort.finDecoder m).decode (undelimit w.tail))
            (subNet.queryDecoder.decode (dropDelimited w.tail))
        else .outer (net.queryDecoder.decode w.tail)
      else .outer (net.queryDecoder.decode w.tail))
    (p : PPTParam n) (w : List Bool) :
    (multiHybridWrapCert subNet outerNet cert hreply_inl hreply_inr hdec).growth p w =
      cert.growth p w + cert.growth p w.tail := by
  dsimp only [multiHybridWrapCert, pkgMultiHybridWrapCert]

private theorem hetMultiHybridWrap_isPPT
    {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut NQ NR : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
    (subNet : (j : Fin m) → WordPort (NQ j) (NR j))
    (hρ : ρ.IsPPT party net subParty) :
    Machine.IsPPTFamily
      (fun κ C => pkgMultiHybridWrap (fun j r => (⟨j, r⟩ : (i : Fin m) × NR i)) (ρ κ C))
      (SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j))
      (WordInterface.protocol party (WordPort.hetMultiNet net subNet)) :=
  let ⟨cert⟩ := hρ
  ⟨cert.hetMultiHybridWrap subNet⟩

private theorem hetMultiHybridWrap_isReplyBounded
    {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut NQ NR : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
    (subNet : (j : Fin m) → WordPort (NQ j) (NR j))
    (hρR : Machine.IsReplyBounded ρ (hetMultiPartyInterface subParty)
      (WordInterface.protocol party net)) :
    Machine.IsReplyBounded
      (fun κ C => pkgMultiHybridWrap (fun j r => (⟨j, r⟩ : (i : Fin m) × NR i)) (ρ κ C))
      (SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j))
      (WordInterface.protocol party (WordPort.hetMultiNet net subNet)) := by
  let iIn := SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j)
  obtain ⟨bM, hbM, hleM⟩ := hρR
  obtain ⟨bIn, hbIn, hleIn⟩ := iIn.exists_polyBounded_reply_take (n := n)
  refine ⟨fun p => bM p + bIn p + 2 * Nat.card (Fin m) + 4,
    by growth_poly [hbM, hbIn], fun p q s ⟨rx, sx⟩ hx => ?_⟩
  rcases q with ⟨i, x⟩ | qNet
  · dsimp only [pkgMultiHybridWrap, StateT.run] at hx
    rw [support_lowerWith_liftHetMultiParty] at hx
    have h1 := hleM p (.inl (i, x)) s (rx, sx) hx
    change (party.reply rx).length ≤ bM p at h1
    change (party.reply rx).length ≤ bM p + bIn p + 2 * Nat.card (Fin m) + 4
    omega
  · cases qNet with
    | outer q =>
      change (rx, sx) ∈ OracleComp.support (ProbOracleComp.lowerWith iIn p.replyBound
        (liftHetMultiParty ((Sum.inl <$> (ρ p.secParam p.corrupted).handle (.inr q)).run s))) at hx
      erw [StateT.run_map, liftHetMultiParty_map, ProbOracleComp.lowerWith,
        ProbOracleComp.simulate_map] at hx
      obtain ⟨y, hy, hEq⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
      change y ∈ OracleComp.support (ProbOracleComp.lowerWith iIn p.replyBound _) at hy
      rw [support_lowerWith_liftHetMultiParty] at hy
      have h1 := hleM p (.inr q) s y hy
      change (net.reply y.1).length ≤ bM p at h1
      change (false :: net.reply y.1).length ≤ _
      simp only [List.length_cons]
      omega
    | sub j q =>
      change (rx, sx) ∈ OracleComp.support (ProbOracleComp.lowerWith iIn p.replyBound
        (Prod.map (fun r => Sum.inr (⟨j, r⟩ : (i : Fin m) × NR i)) id <$>
          (ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut NQ NR) ⟨j, .inr q⟩ >>=
            fun r => pure (r, s)))) at hx
      rw [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map] at hx
      obtain ⟨y, hy, hEq⟩ := OracleComp.mem_supportWith_map_iff.mp hx
      obtain ⟨rfl, _⟩ := Prod.mk.inj hEq
      obtain ⟨w, hw⟩ := exists_word_of_mem_support_lowerWith_query_bind_pure iIn p.replyBound
        ⟨j, .inr q⟩ s hy
      have h1 := hleIn p ⟨j, .inr q⟩ w
      have hfin := length_encFinite_lt j
      change (true :: encProd (encFinite (Fin m)) encBits (j, (subNet j).reply y.1)).length ≤ _
      rw [hw]
      simp only [List.length_cons, length_encProd, encBits_apply]
      dsimp only [iIn, SSP.depSessionInterface, WordInterface.exec, WordInterface.sum,
        WordInterface.net] at h1 ⊢
      omega

end Wrap

/-! ### Request-cost transport and finite-family `SSP.parFinDep` certificates -/

/-- Lifting a `hetMultiPartySpec` computation through `liftHetMultiParty` preserves
interface-`requestCost` bounds into `SSP.depSessionInterface`. -/
theorem isCostBounded_liftHetMultiParty {m n : ℕ} {SubIn SubOut NQ NR : Fin m → Type}
    {α : Type}
    (subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (subNet : (j : Fin m) → WordPort (NQ j) (NR j))
    {prog : ProbOracleComp (hetMultiPartySpec m n SubIn SubOut) α} {B : ℕ}
    (hp : OracleComp.IsCostBounded (hetMultiPartyInterface subParty).requestCost prog B) :
    OracleComp.IsCostBounded
      (SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j)).requestCost
      (liftHetMultiParty (NQ := NQ) (NR := NR) prog) B := by
  induction hp with
  | pure a k => exact .pure a k
  | liftBind q cont k _ ih =>
    cases q with
    | inl m => exact OracleComp.IsCostBounded.liftBind (Sum.inl m) _ k ih
    | inr c =>
      exact OracleComp.IsCostBounded.liftBind
        (cost := (SSP.depSessionInterface fun j =>
          WordInterface.exec (subParty j) (subNet j)).requestCost)
        (Sum.inr ⟨c.session, Sum.inl (c.party, c.input)⟩) _ k ih

/-- Homogeneous specialization of `isCostBounded_liftHetMultiParty` for `liftMultiParty`. -/
theorem isCostBounded_liftMultiParty {m n : ℕ} {SubIn SubOut NQ NR : Type} {α : Type}
    (subParty : WordPort (Fin n × SubIn) (Option SubOut)) (subNet : WordPort NQ NR)
    {prog : ProbOracleComp (multiPartySpec m n SubIn SubOut) α} {B : ℕ}
    (hp : OracleComp.IsCostBounded
      (hetMultiPartyInterface fun _ : Fin m => subParty).requestCost prog B) :
    OracleComp.IsCostBounded
      (SSP.depSessionInterface fun _ : Fin m => WordInterface.exec subParty subNet).requestCost
      (liftMultiParty (NQ := NQ) (NR := NR) prog) B :=
  isCostBounded_liftHetMultiParty (fun _ => subParty) (fun _ => subNet) hp

/-- Transport interface-`requestCost` bounds on a heterogeneous multi-session hybrid machine `M`
through `pkgMultiHybridWrap inj` onto `SSP.depSessionInterface fun j => WordInterface.exec
(subParty j) (subNet j)` and `WordInterface.protocol party outerNet`. -/
theorem isCostBounded_pkgMultiHybridWrap_handle
    {m n : ℕ} {In Out NetQ NetR OuterR : Type} {SubIn SubOut NQ NR : Fin m → Type}
    (party : WordPort (Fin n × In) (Option Out))
    (subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j)))
    (subNet : (j : Fin m) → WordPort (NQ j) (NR j))
    (inj : (j : Fin m) → NR j → OuterR)
    (outerNet : WordPort (HetMultiNetQ m NetQ NQ) (NetR ⊕ OuterR))
    (M : Machine (hetMultiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (budget : ℕ)
    (req : (WordInterface.protocol party outerNet).Channel × List Bool)
    (s : M.State)
    (hinl : req.1 = .inl () → OracleComp.IsCostBounded
      (hetMultiPartyInterface subParty).requestCost
      ((M.handle (.inl (party.queryDecoder.decode req.2))).run s) budget)
    (houter : ∀ nq, req.1 = .inr () → outerNet.queryDecoder.decode req.2 = .outer nq →
      OracleComp.IsCostBounded (hetMultiPartyInterface subParty).requestCost
        ((M.handle (.inr nq)).run s) budget)
    (hsub : ∀ j sq, req.1 = .inr () → outerNet.queryDecoder.decode req.2 = .sub j sq →
      ((subNet j).query sq).length + 1 ≤ budget) :
    OracleComp.IsCostBounded
      (SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j)).requestCost
      (((pkgMultiHybridWrap inj M).handle
        ((WordInterface.protocol party outerNet).decodeQuery req.1 req.2)).run s)
      budget := by
  rcases req with ⟨⟨⟩ | ⟨⟩, w⟩
  · exact isCostBounded_liftHetMultiParty subParty subNet (hinl rfl)
  · change OracleComp.IsCostBounded _
      (((pkgMultiHybridWrap inj M).handle (.inr (outerNet.queryDecoder.decode w))).run s) budget
    cases hq : outerNet.queryDecoder.decode w with
    | outer nq =>
      change OracleComp.IsCostBounded _
        (liftHetMultiParty ((Sum.inl <$> M.handle (.inr nq)).run s)) _
      rw [StateT.run_map, liftHetMultiParty_map]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isCostBounded_liftHetMultiParty subParty subNet (houter nq rfl hq))
    | sub j sq =>
      change OracleComp.IsCostBounded _ ((StateT.lift ((fun r => Sum.inr (inj j r)) <$>
        ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut NQ NR) ⟨j, .inr sq⟩)).run s) _
      simp only [StateT.run_lift, bind_pure_comp, Functor.map_map]
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.IsCostBounded.query
          (cost := (SSP.depSessionInterface fun j =>
            WordInterface.exec (subParty j) (subNet j)).requestCost)
          (Sum.inr ⟨j, .inr sq⟩)).mono (hsub j sq rfl hq))

/-- Homogeneous specialization of `isCostBounded_pkgMultiHybridWrap_handle` for
`multiHybridWrap`. -/
theorem isCostBounded_multiHybridWrap_handle
    {m n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type}
    (party : WordPort (Fin n × In) (Option Out))
    (subParty : WordPort (Fin n × SubIn) (Option SubOut))
    (subNet : WordPort NQ NR)
    (outerNet : WordPort (MultiNetQ m NetQ NQ) (NetR ⊕ NR))
    (M : Machine (multiPartySpec m n SubIn SubOut) (protocolSpec n In Out NetQ NetR))
    (budget : ℕ)
    (req : (WordInterface.protocol party outerNet).Channel × List Bool)
    (s : M.State)
    (hinl : req.1 = .inl () → OracleComp.IsCostBounded
      (hetMultiPartyInterface fun _ : Fin m => subParty).requestCost
      ((M.handle (.inl (party.queryDecoder.decode req.2))).run s) budget)
    (houter : ∀ nq, req.1 = .inr () → outerNet.queryDecoder.decode req.2 = .outer nq →
      OracleComp.IsCostBounded
        (hetMultiPartyInterface fun _ : Fin m => subParty).requestCost
        ((M.handle (.inr nq)).run s) budget)
    (hsub : ∀ e sq, req.1 = .inr () → outerNet.queryDecoder.decode req.2 = .sub e sq →
      (subNet.query sq).length + 1 ≤ budget) :
    OracleComp.IsCostBounded
      (SSP.depSessionInterface fun _ : Fin m => WordInterface.exec subParty subNet).requestCost
      (((multiHybridWrap (NR := NR) M).handle
        ((WordInterface.protocol party outerNet).decodeQuery req.1 req.2)).run s)
      budget :=
  isCostBounded_pkgMultiHybridWrap_handle party (fun _ => subParty) (fun _ => subNet) (fun _ r => r)
    outerNet M budget req s hinl houter hsub

section FinPiCert

/-- Two-session specialization of `finPiCodec`. -/
abbrev fin2PiCodec {S : Fin 2 → Type} (c0 : WordCodec (S 0)) (c1 : WordCodec (S 1)) :
    WordCodec ((j : Fin 2) → S j) :=
  finPiCodec fun j : Fin 2 => match j with | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1

private theorem parFinDepCert_handle_branch {m n : ℕ} {ι : Fin m → Type}
    {E : (j : Fin m) → ι j → Type}
    {M : (j : Fin m) → ℕ → Finset (Fin n) → Machine OracleSpec.empty (E j)}
    {iE : (j : Fin m) → WordInterface (E j)}
    (d : ∀ j : Fin m, PPTCertificate (M j) WordInterface.empty (iE j))
    (j : Fin m) (cj : (iE j).Channel) :
    let iOut := SSP.depSessionInterface iE
    let eC := WordCodec.callEnc (ch := iOut.Channel) n
    IsOraclePPTOn (Operation := Empty) eC (encProd encBits encBits) fun call =>
      (fun res => (res.1,
        finPiUpdateWord (fun k => (d k).codec call.param.secParam call.param.corrupted)
          j call.stateWord res.2)) <$>
        wordHandle (M j) WordInterface.empty (iE j) (d j).codec call.param
          (cj, call.request.payload) ((Decoder.finFn m Decoder.bits).decode call.stateWord j) := by
  intro iOut eC
  have := (Decoder.finFn m Decoder.bits).computableInPolyTime
  have := WordCodec.call_param_pt (n := n) (ch := iOut.Channel)
  have := WordCodec.call_pay_pt (n := n) (ch := iOut.Channel)
  have := WordCodec.call_sw_pt (n := n) (ch := iOut.Channel)
  have harg : ComputableInPolyTime
      (fun call : WordCodec.Call n iOut.Channel =>
        (call.param, (cj, call.request.payload),
          (Decoder.finFn m Decoder.bits).decode call.stateWord j))
      eC (encHandlerCall (encPPTParam n) (encFinite (iE j).Channel) encBits) := by
    realize_ppt
  have hrun := (d j).handle.preprocess harg
  have hupd := computable_finPiUpdateWord
    (fun k (p : PPTParam n) => (d k).codec p.secParam p.corrupted) (fun k => (d k).normalize) j
  have hret : ComputableInPolyTime
      (fun z : WordCodec.Call n iOut.Channel × (List Bool × List Bool) =>
        (z.2.1, finPiUpdateWord (fun k => (d k).codec z.1.param.secParam z.1.param.corrupted)
          j z.1.stateWord z.2.2))
      (encProd eC (encProd encBits encBits)) (encProd encBits encBits) := by
    have := hupd
    realize_ppt
  exact hrun.map_with hret

private theorem parFinDepCert_handle {m n : ℕ} {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    {M : (j : Fin m) → ℕ → Finset (Fin n) → Machine OracleSpec.empty (E j)}
    {iE : (j : Fin m) → WordInterface (E j)}
    (d : ∀ j : Fin m, PPTCertificate (M j) WordInterface.empty (iE j)) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam n) (encFinite (SSP.depSessionInterface iE).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (fun κ C => SSP.parFinDep fun j => M j κ C)
        WordInterface.empty (SSP.depSessionInterface iE)
        (fun κ C => finPiCodec fun j => (d j).codec κ C) x.1 x.2.1 x.2.2) := by
  let iOut := SSP.depSessionInterface iE
  have hcall := IsOraclePPTOn.finite_cases (tagEncoding := encFinite iOut.Channel)
    (tag := fun call : WordCodec.Call n iOut.Channel => call.request.channel)
    (branch := fun ⟨j, cj⟩ call =>
      (fun res => (res.1,
        finPiUpdateWord (fun k => (d k).codec call.param.secParam call.param.corrupted)
          j call.stateWord res.2)) <$>
        wordHandle (M j) WordInterface.empty (iE j) (d j).codec call.param
          (cj, call.request.payload) ((Decoder.finFn m Decoder.bits).decode call.stateWord j))
    WordCodec.call_ch_pt fun ⟨j, cj⟩ => parFinDepCert_handle_branch d j cj
  refine (hcall.preprocess (WordCodec.callEnc_of_handler n)).congr
    fun ⟨p, ⟨⟨j, cj⟩, w⟩, sw⟩ _ h st => congrArg (fun prog => ProbOracleComp.runWith h prog st) ?_
  dsimp only [wordHandle, SSP.parFinDep, SSP.depSessionInterface, StateT.run,
    ProbOracleComp.lowerWith]
  refine (Functor.map_map _ _ _).trans ?_
  simp only [ProbOracleComp.simulate_map, Functor.map_map]
  refine congrArg (· <$> ProbOracleComp.simulate _ _) (funext fun a => Prod.ext rfl ?_)
  exact finPiUpdateWord_eq (fun k => (d k).codec p.secParam p.corrupted) j sw a.2

private theorem parFinDepCert_preserve {m n : ℕ} {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    {M : (j : Fin m) → ℕ → Finset (Fin n) → Machine OracleSpec.empty (E j)}
    {iE : (j : Fin m) → WordInterface (E j)}
    (d : ∀ j : Fin m, PPTCertificate (M j) WordInterface.empty (iE j))
    (p : PPTParam n) (req : (SSP.depSessionInterface iE).Channel × List Bool)
    (s : (j : Fin m) → (M j p.secParam p.corrupted).State) (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support (wordHandle (fun κ C => SSP.parFinDep fun j => M j κ C)
      WordInterface.empty (SSP.depSessionInterface iE)
      (fun κ C => finPiCodec fun j => (d j).codec κ C) p req
      ((finPiCodec fun j => (d j).codec p.secParam p.corrupted).enc s))) :
    res.2.length ≤
      ((finPiCodec fun j => (d j).codec p.secParam p.corrupted).enc s).length +
        2 * ∑ j : Fin m, (d j).growth p req.2 := by
  rcases req with ⟨⟨j, cj⟩, w⟩
  let c := fun k => (d k).codec p.secParam p.corrupted
  let s' := (finPiCodec c).decode ((finPiCodec c).enc s)
  have hcs : ((finPiCodec c).enc s').length = ((finPiCodec c).enc s).length :=
    congrArg (fun t => ((finPiCodec c).enc t).length) ((finPiCodec c).decode_enc s)
  dsimp only [wordHandle, SSP.parFinDep, SSP.depSessionInterface, StateT.run,
    ProbOracleComp.lowerWith] at hres
  rw [ProbOracleComp.simulate_map, Functor.map_map] at hres
  obtain ⟨⟨rj, sj'⟩, hmem, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
  have hj : ((iE j).reply _ rj, (c j).enc sj') ∈
      OracleComp.support (wordHandle (M j) WordInterface.empty (iE j) (d j).codec p (cj, w)
        ((c j).enc (s' j))) := by
    dsimp only [wordHandle, StateT.run, ProbOracleComp.lowerWith]
    rw [(c j).decode_enc]
    exact OracleComp.mem_supportWith_map_iff.mpr ⟨(rj, sj'), hmem, rfl⟩
  have hp := (d j).preserve p (cj, w) (s' j) _ hj
  dsimp only at hp
  have hu := length_finPiCodec_update_le c s' j sj' hp
  rw [hcs] at hu
  have hsum : (d j).growth p w ≤ ∑ k : Fin m, (d k).growth p w :=
    Finset.single_le_sum (f := fun k : Fin m => (d k).growth p w)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  change ((finPiCodec c).enc (Function.update s' j sj')).length ≤
    ((finPiCodec c).enc s).length + 2 * ∑ k : Fin m, (d k).growth p w
  omega

/-- Strict-PPT certificate combinator for `SSP.parFinDep` over an arbitrary `Fin m` family of
independent `OracleSpec.empty` machines, generalized over party count `n : ℕ`. -/
noncomputable def parFinDepCert {m n : ℕ} {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    {M : (j : Fin m) → ℕ → Finset (Fin n) → Machine OracleSpec.empty (E j)}
    {iE : (j : Fin m) → WordInterface (E j)}
    (d : ∀ j : Fin m, PPTCertificate (M j) WordInterface.empty (iE j)) :
    PPTCertificate (fun κ C => SSP.parFinDep fun j => M j κ C)
      WordInterface.empty (SSP.depSessionInterface iE) where
  codec κ C := finPiCodec fun j => (d j).codec κ C
  init := isPPTOn_finPiCodec_init
    (fun j (p : PPTParam n) => (M j p.secParam p.corrupted).init)
    (fun j (p : PPTParam n) => (d j).codec p.secParam p.corrupted)
    fun j => (d j).init
  handle := parFinDepCert_handle d
  normalize := computable_finPiCodec_normalize
    (fun j (p : PPTParam n) => (d j).codec p.secParam p.corrupted)
    fun j => (d j).normalize
  growth p w := 2 * ∑ j : Fin m, (d j).growth p w
  growth_poly := (PolyBounded.const 2).mul
    (PolyBounded.sum Finset.univ fun j _ => (d j).growth_poly)
  preserve := parFinDepCert_preserve d

/-- Codec equation for `parFinDepCert`. -/
@[simp]
theorem parFinDepCert_codec {m n : ℕ} {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    {M : (j : Fin m) → ℕ → Finset (Fin n) → Machine OracleSpec.empty (E j)}
    {iE : (j : Fin m) → WordInterface (E j)}
    (d : ∀ j : Fin m, PPTCertificate (M j) WordInterface.empty (iE j))
    (κ : ℕ) (C : Finset (Fin n)) :
    (parFinDepCert d).codec κ C = finPiCodec fun j => (d j).codec κ C := by
  dsimp only [parFinDepCert]

/-- Additive state-growth equation for `parFinDepCert`. -/
@[simp]
theorem parFinDepCert_growth {m n : ℕ} {ι : Fin m → Type} {E : (j : Fin m) → ι j → Type}
    {M : (j : Fin m) → ℕ → Finset (Fin n) → Machine OracleSpec.empty (E j)}
    {iE : (j : Fin m) → WordInterface (E j)}
    (d : ∀ j : Fin m, PPTCertificate (M j) WordInterface.empty (iE j))
    (p : PPTParam n) (w : List Bool) :
    (parFinDepCert d).growth p w = 2 * ∑ j : Fin m, (d j).growth p w := by
  dsimp only [parFinDepCert]

/-- Two-session specialization of `parFinDepCert`, generalized over party count `n : ℕ`. -/
noncomputable def parFin2Cert {n : ℕ} {ι : Fin 2 → Type} {E : (j : Fin 2) → ι j → Type}
    {M : (j : Fin 2) → ℕ → Finset (Fin n) → Machine OracleSpec.empty (E j)}
    {iE : (j : Fin 2) → WordInterface (E j)}
    (d0 : PPTCertificate (M 0) WordInterface.empty (iE 0))
    (d1 : PPTCertificate (M 1) WordInterface.empty (iE 1)) :
    PPTCertificate (fun κ C => SSP.parFinDep fun j => M j κ C)
      WordInterface.empty (SSP.depSessionInterface iE) :=
  parFinDepCert fun j : Fin 2 => match j with | ⟨0, _⟩ => d0 | ⟨1, _⟩ => d1

/-- Codec equation for `parFin2Cert`. -/
@[simp]
theorem parFin2Cert_codec {n : ℕ} {ι : Fin 2 → Type} {E : (j : Fin 2) → ι j → Type}
    {M : (j : Fin 2) → ℕ → Finset (Fin n) → Machine OracleSpec.empty (E j)}
    {iE : (j : Fin 2) → WordInterface (E j)}
    (d0 : PPTCertificate (M 0) WordInterface.empty (iE 0))
    (d1 : PPTCertificate (M 1) WordInterface.empty (iE 1))
    (κ : ℕ) (C : Finset (Fin n)) :
    (parFin2Cert d0 d1).codec κ C = fin2PiCodec (d0.codec κ C) (d1.codec κ C) := by
  dsimp only [parFin2Cert, fin2PiCodec, parFinDepCert]
  exact congrArg finPiCodec (funext fun j => by fin_cases j <;> rfl)

/-- Additive state-growth equation for `parFin2Cert`. -/
@[simp]
theorem parFin2Cert_growth {n : ℕ} {ι : Fin 2 → Type} {E : (j : Fin 2) → ι j → Type}
    {M : (j : Fin 2) → ℕ → Finset (Fin n) → Machine OracleSpec.empty (E j)}
    {iE : (j : Fin 2) → WordInterface (E j)}
    (d0 : PPTCertificate (M 0) WordInterface.empty (iE 0))
    (d1 : PPTCertificate (M 1) WordInterface.empty (iE 1))
    (p : PPTParam n) (w : List Bool) :
    (parFin2Cert d0 d1).growth p w = 2 * (d0.growth p w + d1.growth p w) := by
  simp only [parFin2Cert, parFinDepCert_growth, Fin.sum_univ_two]

end FinPiCert

/-! ### Absorbed environment, `hetSessionHopEnv`, and computational composition -/

private theorem absorbHetMultiHybrid_isPPT
    {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut NQ NR : Fin m → Type}
    (C : Finset (Fin n))
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR i))))}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
    {nq : (j : Fin m) → WordPort (NQ j) (NR j)}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z.IsPPT party (WordPort.sum party
      (WordPort.hetMultiNet net fun j => WordPort.sum (subParty j) (nq j))))
    (hρ : ρ.IsPPT party net subParty)
    (hρR : Machine.IsReplyBounded ρ (hetMultiPartyInterface subParty)
      (WordInterface.protocol party net)) :
    SSP.Distinguisher.IsPPT (absorbHetMultiHybrid C ρ Z)
      (SSP.depSessionInterface fun j => WordInterface.exec (subParty j)
        (WordPort.sum (subParty j) (nq j))) :=
  Machine.isOraclePPTOn_lowerWith_link hZ
    ((hetMultiHybridWrap_isPPT (fun j => WordPort.sum (subParty j) (nq j)) hρ).routeCorrupt hparty)
    (hetMultiHybridWrap_isReplyBounded (fun j => WordPort.sum (subParty j) (nq j))
      hρR).routeCorrupt C

/-- Direct strict-PPT efficiency witness for `hetSessionHopEnv`: when `Z` and `ρ` are strict PPT
(with `ρ` reply-bounded), real sessions `π j` (`j₀ < j`) are strict PPT and reply-bounded, and
ideal simulated sessions `execMachine (φ j) (S j) · C` (`j < j₀`) are strict PPT and reply-bounded,
the single-hop reduction `hetSessionHopEnv C ρ π φ S Z j₀` is `Environment.IsPPT`. -/
theorem Environment.IsPPT.hetSessionHopEnv
    {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (C : Finset (Fin n))
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i))))}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
    {nq₁ : (j : Fin m) → WordPort (NQ₁ j) (NR₁ j)}
    (j₀ : Fin m)
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ∀ j, j₀ < j →
      ComputableInPolyTime (fun w => ((subParty j).queryDecoder.decode w).1)
        encBits (encFinite (Fin n)))
    (hZ : Z.IsPPT party (WordPort.sum party
      (WordPort.hetMultiNet net fun j => WordPort.sum (subParty j) (nq₁ j))))
    (hρ : ρ.IsPPT party net subParty)
    (hρR : Machine.IsReplyBounded ρ (hetMultiPartyInterface subParty)
      (WordInterface.protocol party net))
    (hπ : ∀ j, j₀ < j → (π j).IsPPT (subParty j) (nq₁ j))
    (hπR : ∀ j, j₀ < j → Machine.IsReplyBounded (π j) WordInterface.empty
      (WordInterface.protocol (subParty j) (nq₁ j)))
    (hφS : ∀ j, j < j₀ → SSP.Package.IsPPT (fun κ => execMachine (φ j) (S j) κ C)
      WordInterface.empty (WordInterface.exec (subParty j) (WordPort.sum (subParty j) (nq₁ j))))
    (hφSR : ∀ j, j < j₀ → SSP.Package.IsReplyBounded (fun κ => execMachine (φ j) (S j) κ C)
      WordInterface.empty (WordInterface.exec (subParty j) (WordPort.sum (subParty j) (nq₁ j)))) :
    (UC.hetSessionHopEnv C ρ π φ S Z j₀).IsPPT (subParty j₀)
      (WordPort.sum (subParty j₀) (nq₁ j₀)) :=
  (SSP.isPPT_hybridDistinguisherDep
    (iE := fun j => WordInterface.exec (subParty j) (WordPort.sum (subParty j) (nq₁ j)))
    (real := fun j κ => corruptRouter C (π j κ C))
    (ideal := fun j κ => execMachine (φ j) (S j) κ C)
    j₀
    (fun j hj => ((hπ j hj).corruptRouter (hsubParty j hj)).toPackage C)
    (fun j hj => (hπR j hj).routeCorrupt.toPackage C)
    hφS hφSR
    (absorbHetMultiHybrid_isPPT C hparty hZ hρ hρR)).congr fun e _ _ _ => by
      rw [hetSessionHopEnv_apply]

/-- **Computational heterogeneous multi-session UC composition (fixed arity `m`).** If every
real session `π j` and every simulated ideal session `execMachine (φ j) (S j) · C` is strict PPT
and reply-bounded, and each `π j` is computationally indistinguishable from `(φ j, S j)` against
every strict-PPT single-session environment, then `composeHetFamily ρ π` with the dummy adversary
is computationally indistinguishable from `composeHetFamily ρ φ` with `hetMultiHybridSim S` against
every strict-PPT environment `Z`. -/
theorem negligible_advantage_composeHetFamily_of_isPPT
    {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut NQ₁ NR₁ NQ₂ NR₂ : Fin m → Type}
    (C : Finset (Fin n))
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {π : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₁ j) (NR₁ j)}
    {φ : (j : Fin m) → Protocol n (SubIn j) (SubOut j) (NQ₂ j) (NR₂ j)}
    {S : (j : Fin m) →
      Adversary n (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))
        (RoutedNetQ n (SubIn j) (NQ₂ j)) (RoutedNetR (SubOut j) (NR₂ j))}
    {Z : Environment n In Out
      (RoutedNetQ n In (HetMultiNetQ m NetQ fun i => RoutedNetQ n (SubIn i) (NQ₁ i)))
      (RoutedNetR Out (NetR ⊕ ((i : Fin m) × RoutedNetR (SubOut i) (NR₁ i))))}
    {z : ℕ → List Bool}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
    {nq₁ : (j : Fin m) → WordPort (NQ₁ j) (NR₁ j)}
    (hparty : ComputableInPolyTime (fun w => (party.queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hsubParty : ∀ j, ComputableInPolyTime (fun w => ((subParty j).queryDecoder.decode w).1)
      encBits (encFinite (Fin n)))
    (hZ : Z.IsPPT party (WordPort.sum party
      (WordPort.hetMultiNet net fun j => WordPort.sum (subParty j) (nq₁ j))))
    (hρ : ρ.IsPPT party net subParty)
    (hρR : Machine.IsReplyBounded ρ (hetMultiPartyInterface subParty)
      (WordInterface.protocol party net))
    (hπ : ∀ j, (π j).IsPPT (subParty j) (nq₁ j))
    (hπR : ∀ j, Machine.IsReplyBounded (π j) WordInterface.empty
      (WordInterface.protocol (subParty j) (nq₁ j)))
    (hφS : ∀ j, SSP.Package.IsPPT (fun κ => execMachine (φ j) (S j) κ C)
      WordInterface.empty (WordInterface.exec (subParty j) (WordPort.sum (subParty j) (nq₁ j))))
    (hφSR : ∀ j, SSP.Package.IsReplyBounded (fun κ => execMachine (φ j) (S j) κ C)
      WordInterface.empty (WordInterface.exec (subParty j) (WordPort.sum (subParty j) (nq₁ j))))
    (hsingle : ∀ (j : Fin m)
      (D : Environment n (SubIn j) (SubOut j)
        (RoutedNetQ n (SubIn j) (NQ₁ j)) (RoutedNetR (SubOut j) (NR₁ j))),
      D.IsPPT (subParty j) (WordPort.sum (subParty j) (nq₁ j)) →
      Negligible (fun κ => advantage (π j) (φ j) (dummyAdversary n _ _) (S j) C D κ (z κ))) :
    Negligible (fun κ =>
      advantage (composeHetFamily ρ π) (composeHetFamily ρ φ)
        (dummyAdversary n _ _) (hetMultiHybridSim S) C Z κ (z κ)) := by
  have hsum : Negligible (fun κ => ∑ j : Fin m,
      advantage (π j) (φ j) (dummyAdversary n _ _) (S j) C
        (hetSessionHopEnv C ρ π φ S Z j) κ (z κ)) := by
    rw [← Finset.sum_fn]
    exact Negligible.sum Finset.univ fun j _ =>
      hsingle j (hetSessionHopEnv C ρ π φ S Z j)
        (hZ.hetSessionHopEnv C j hparty (fun k _ => hsubParty k) hρ hρR
          (fun k _ => hπ k) (fun k _ => hπR k) (fun k _ => hφS k) (fun k _ => hφSR k))
  exact negligible_of_le hsum fun κ =>
    advantage_composeHetFamily_le_sum ρ π φ S C Z κ (z κ)

end Cslib.Crypto.Protocols.UC
