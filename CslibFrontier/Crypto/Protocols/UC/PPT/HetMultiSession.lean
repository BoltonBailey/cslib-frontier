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
public import CslibFrontier.Crypto.Protocols.UC.PortCodec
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

## Main results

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

private theorem certifiedStep_hetMultiHybridWrap_subNet
    {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut NQ NR : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
    (subNet : (j : Fin m) → WordPort (NQ j) (NR j))
    (cert : PPTCertificate ρ (hetMultiPartyInterface subParty) (WordInterface.protocol party net))
    (hm : 0 < m) :
    let iIn := SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j)
    let outerNet := WordPort.hetMultiNet net subNet
    let iOut := WordInterface.protocol party outerNet
    let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    CertifiedStep cert iIn (chOut := iOut.Channel)
      (fun p w => cert.growth p w + cert.growth p w.tail + cert.growth p [])
      (fun p _ w state =>
        let j := (Decoder.finite (Fin m)).decode (undelimit w.tail)
        let q := (subNet j).queryDecoder.decode (dropDelimited w.tail)
        (fun r => (true :: encProd (encFinite (Fin m)) encBits (j, (subNet j).reply r),
          (cert.codec p.secParam p.corrupted).enc
            ((cert.codec p.secParam p.corrupted).decode state))) <$>
          ProbOracleComp.lowerWith iIn p.replyBound
            (ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut NQ NR) ⟨j, .inr q⟩)) := by
  intro iIn outerNet iOut _
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hfin := (Decoder.finite (Fin m)).computableInPolyTime
  have hnorm := cert.normalize
  refine ⟨?_, fun p _ w s res hres => ?_⟩
  · refine IsOraclePPTOn.finite_cases (Operation := iIn.Channel)
      (tagEncoding := encFinite (Fin m))
      (tag := fun x : PPTParam n × (iOut.Channel × List Bool) × List Bool =>
        (Decoder.finite (Fin m)).decode (undelimit x.2.1.2.tail))
      (branch := fun j x =>
        let q := (subNet j).queryDecoder.decode (dropDelimited x.2.1.2.tail)
        (fun r => (true :: encProd (encFinite (Fin m)) encBits (j, (subNet j).reply r),
          (cert.codec x.1.secParam x.1.corrupted).enc
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2))) <$>
          ProbOracleComp.lowerWith iIn x.1.replyBound
            (ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut NQ NR) ⟨j, .inr q⟩))
      (by unfold encHandlerCall; realize_ppt) fun j => ?_
    have hsubQ := (subNet j).queryDecoder.computableInPolyTime.encoding_comp
    have hq : IsOraclePPTOn (Operation := iIn.Channel)
        (encHandlerCall (encPPTParam n) (encFinite iOut.Channel) encBits) encBits
        fun x =>
          let q := (subNet j).queryDecoder.decode (dropDelimited x.2.1.2.tail)
          iIn.reply ⟨j, .inr q⟩ <$> ProbOracleComp.lowerWith iIn x.1.replyBound
            (ProbOracleComp.query (spec := hetSessionSpec n SubIn SubOut NQ NR) ⟨j, .inr q⟩) :=
      iIn.isOraclePPTOn_lowerWith_query
        (ComputableInPolyTime.const (encIn := encHandlerCall (encPPTParam n)
          (encFinite iOut.Channel) encBits) (encOut := encFinite iIn.Channel) ⟨j, .inr ()⟩)
        (by
          change ComputableInPolyTime
            (fun x : PPTParam n × (iOut.Channel × List Bool) × List Bool =>
              (subNet j).query ((subNet j).queryDecoder.decode (dropDelimited x.2.1.2.tail))) _ _
          unfold encHandlerCall; realize_ppt)
        (by unfold encHandlerCall; realize_ppt)
    have hst : ComputableInPolyTime
        (fun z : (PPTParam n × (iOut.Channel × List Bool) × List Bool) × List Bool =>
          (cert.codec z.1.1.secParam z.1.1.corrupted).enc
            ((cert.codec z.1.1.secParam z.1.1.corrupted).decode z.1.2.2))
        (encProd (encHandlerCall (encPPTParam n) (encFinite iOut.Channel) encBits) encBits)
        encBits :=
      hnorm.comp (g := fun z : (PPTParam n × (iOut.Channel × List Bool) × List Bool) × List Bool =>
        (z.1.1, z.1.2.2)) (by unfold encHandlerCall; realize_ppt)
    exact (hq.map_with (f := fun x repW =>
        (true :: encProd (encFinite (Fin m)) encBits (j, repW),
          (cert.codec x.1.secParam x.1.corrupted).enc
            ((cert.codec x.1.secParam x.1.corrupted).decode x.2.2)))
      (by unfold encHandlerCall; realize_ppt)).congr fun _ _ _ _ => by
        simp only [Functor.map_map]; rfl
  · obtain ⟨_, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    rw [(cert.codec p.secParam p.corrupted).decode_enc]
    exact Nat.le_add_right _ _

private theorem certifiedStep_hetMultiHybridWrap_net
    {m n : ℕ} {In Out NetQ NetR : Type} {SubIn SubOut NQ NR : Fin m → Type}
    {ρ : HetMultiHybridProtocol m n In Out NetQ NetR SubIn SubOut}
    {party : WordPort (Fin n × In) (Option Out)} {net : WordPort NetQ NetR}
    {subParty : (j : Fin m) → WordPort (Fin n × SubIn j) (Option (SubOut j))}
    (subNet : (j : Fin m) → WordPort (NQ j) (NR j))
    (cert : PPTCertificate ρ (hetMultiPartyInterface subParty) (WordInterface.protocol party net)) :
    let iIn := SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j)
    let outerNet := WordPort.hetMultiNet net subNet
    let iOut := WordInterface.protocol party outerNet
    CertifiedStep cert iIn (chOut := iOut.Channel)
      (fun p w => cert.growth p w + cert.growth p w.tail + cert.growth p [])
      (fun p _ w state =>
        wordHandle
          (fun κ C => pkgMultiHybridWrap (fun j r => (⟨j, r⟩ : (i : Fin m) × NR i)) (ρ κ C))
          iIn iOut cert.codec p (.inr (), w) state) := by
  intro iIn outerNet iOut
  let Mwrap := fun κ C =>
    pkgMultiHybridWrap (NQ := NQ) (fun j r => (⟨j, r⟩ : (i : Fin m) × NR i)) (ρ κ C)
  let pm := liftHetMultiPartyPortMap subParty subNet
  let g (p : PPTParam n) (w : List Bool) : ℕ :=
    cert.growth p w + cert.growth p w.tail + cert.growth p []
  have houter (reqMap : List Bool → List Bool) (hreq : ComputableInPolyTime reqMap encBits encBits)
      (hg : ∀ p w, cert.growth p (reqMap w) ≤ g p w) :=
    (CertifiedStep.adapt (chOut := iOut.Channel) (g := g) cert pm id
      ComputableInPolyTime.id' (fun _ => rfl) (fun _ => rfl)
      (fun p _ w => List.length_take_le p.replyBound w) (.inr ()) reqMap hreq hg).tagReply false
  have hfalse := houter List.tail ComputableInPolyTime.bitsTail fun _ _ =>
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hq (w : List Bool) : iOut.decodeQuery (.inr ()) w =
      .inr (if w.headD false then
        if hm : 0 < m then
          let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
          let j := (Decoder.finite (Fin m)).decode (undelimit w.tail)
          HetMultiNetQ.sub j ((subNet j).queryDecoder.decode (dropDelimited w.tail))
        else HetMultiNetQ.outer (net.queryDecoder.decode [])
      else HetMultiNetQ.outer (net.queryDecoder.decode w.tail)) := by
    dsimp only [iOut, outerNet, WordInterface.protocol, WordInterface.sum, WordInterface.net,
      WordPort.hetMultiNet, WordPort.ofEquiv, WordPort.ofDecoder, Decoder.mapEquiv, Decoder.map,
      Equiv.coe_fn_symm_mk]
    cases w.headD false
    · rfl
    · by_cases hm : 0 < m
      · simp only [dite_eq_left hm]; rfl
      · simp only [dite_eq_right hm]; rfl
  have houterEq (p : PPTParam n) (q : NetQ) (st : List Bool) :
      ((fun result => (iOut.reply (.inr (.outer q)) result.1,
          (cert.codec p.secParam p.corrupted).enc result.2)) <$>
        ProbOracleComp.lowerWith iIn p.replyBound
          (((Mwrap p.secParam p.corrupted).handle (.inr (.outer q))).run
              ((cert.codec p.secParam p.corrupted).decode st))) =
      ((fun out : List Bool × List Bool => (false :: out.1, out.2)) <$>
        (fun result => (net.reply result.1, (cert.codec p.secParam p.corrupted).enc result.2)) <$>
          ProbOracleComp.lowerWith iIn p.replyBound
            (pm.adapt (((ρ p.secParam p.corrupted).handle (.inr q)).run
              ((cert.codec p.secParam p.corrupted).decode st)))) := by
    change (fun result : (NetR ⊕ ((i : Fin m) × NR i)) × _ =>
        (outerNet.reply result.1, (cert.codec p.secParam p.corrupted).enc result.2)) <$>
      ProbOracleComp.lowerWith iIn p.replyBound
        (liftHetMultiParty ((Sum.inl <$> (ρ p.secParam p.corrupted).handle (.inr q)).run _)) = _
    rw [StateT.run_map, liftHetMultiParty_map, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_map, adapt_liftHetMultiPartyPortMap, Functor.map_map, Functor.map_map]
    rfl
  have hstep : ∀ {fTrue}, CertifiedStep cert iIn (chOut := iOut.Channel) g fTrue →
      (∀ p ch w state, w.headD false = true →
        wordHandle Mwrap iIn iOut cert.codec p (.inr (), w) state = fTrue p ch w state) →
      CertifiedStep cert iIn (chOut := iOut.Channel) g
        (fun p _ w state => wordHandle Mwrap iIn iOut cert.codec p (.inr (), w) state) := by
    intro fTrue hT hEq
    refine (CertifiedStep.condHead hT hfalse).congr fun p ch w state => ?_
    cases hw : w.headD false
    · rw [ite_eq_right Bool.false_ne_true]
      dsimp only [wordHandle]
      rw [hq, hw, ite_eq_right Bool.false_ne_true]
      exact houterEq _ _ _
    · rw [ite_eq_left rfl]
      exact hEq p ch w state hw
  by_cases hm : 0 < m
  · refine hstep (certifiedStep_hetMultiHybridWrap_subNet subNet cert hm) fun p _ w state hw => ?_
    dsimp only [wordHandle]
    rw [hq, hw, ite_eq_left rfl, dite_eq_left hm]
    dsimp only [Mwrap, pkgMultiHybridWrap, hybridWrapWith, StateT.run, StateT.lift]
    simp only [ProbOracleComp.lowerWith, ProbOracleComp.simulate_map, bind_pure_comp,
      Functor.map_map]
    rfl
  · refine hstep (houter (fun _ => []) (ComputableInPolyTime.const []) fun _ _ =>
        Nat.le_add_left _ _) fun p _ w state hw => ?_
    dsimp only [wordHandle]
    rw [hq, hw, ite_eq_left rfl, dite_eq_right hm]
    exact houterEq _ _ _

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
      (WordInterface.protocol party (WordPort.hetMultiNet net subNet)) := by
  obtain ⟨cert⟩ := hρ
  let iIn := SSP.depSessionInterface fun j => WordInterface.exec (subParty j) (subNet j)
  let iOut := WordInterface.protocol party (WordPort.hetMultiNet net subNet)
  let pm := liftHetMultiPartyPortMap subParty subNet
  let g (p : PPTParam n) (w : List Bool) : ℕ :=
    cert.growth p w + cert.growth p w.tail + cert.growth p []
  have hstep : CertifiedStep cert iIn (chOut := iOut.Channel) g
      (fun p ch w state =>
        wordHandle
          (fun κ C => pkgMultiHybridWrap (fun j r => (⟨j, r⟩ : (i : Fin m) × NR i)) (ρ κ C))
          iIn iOut cert.codec p (ch, w) state) := by
    refine CertifiedStep.byChannel fun ch => ?_
    rcases ch with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
    · have hparty := CertifiedStep.adapt (chOut := iOut.Channel) (g := g) cert pm id
        ComputableInPolyTime.id' (fun _ => rfl) (fun _ => rfl)
        (fun p _ w => List.length_take_le p.replyBound w) (.inl ()) id ComputableInPolyTime.id'
        (fun _ _ => by dsimp only [g, id_eq]; omega)
      exact hparty.congr fun _ _ _ _ => by
        dsimp only [wordHandle, pm, pkgMultiHybridWrap, StateT.run]
        rw [adapt_liftHetMultiPartyPortMap]
        rfl
    · exact certifiedStep_hetMultiHybridWrap_net subNet cert
  have hgp : Turing.MultiTapeTM.PolyBounded
      (fun pair : PPTParam n × List Bool => (encProd (encPPTParam n) encBits pair).length)
      (fun pair => g pair.1 pair.2) := by
    have hnil : ComputableInPolyTime
        (fun pair : PPTParam n × List Bool => (pair.1, ([] : List Bool)))
        (encProd (encPPTParam n) encBits) (encProd (encPPTParam n) encBits) := by realize_ppt
    have hgNil := cert.growth_poly.comp hnil.polyBounded_length
    growth_poly [cert.growth_poly, hgNil, List.length_tail]
  exact ⟨{
    codec := cert.codec
    init := cert.init
    normalize := cert.normalize
    growth := g
    growth_poly := hgp
    handle := hstep.ppt
    preserve := fun p req s res hres => hstep.preserve p req.1 req.2 s res hres }⟩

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
