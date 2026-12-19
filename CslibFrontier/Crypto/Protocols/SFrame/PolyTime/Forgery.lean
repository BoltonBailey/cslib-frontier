/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SFrame.PolyTime.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict Oracle-PPT Certificates for RFC 9605 SFrame Truncated-Tag Forgery Reductions

This module supplies fixed-parameter strict probabilistic polynomial-time (`IsOraclePPTOn`)
efficiency witnesses for every explicit multi-user truncated-tag forgery reduction used in the
main bound of `CslibFrontier.Crypto.Protocols.SFrame.TruncatedTagForgery`:

* `muTruncTagToExtract`,
* `muTruncTagToExpand`, and
* `muTruncTagToMAC`.

## Main results

* `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_muTruncTagToExtract`,
  `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_muTruncTagToExpand`,
  `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_muTruncTagToMAC`: strict oracle-PPT witnesses for
  the multi-user truncated-tag forgery reductions.
-/

public section

namespace Cslib.Crypto.Protocols.SFrame

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ## 1. Strict Oracle-PPT Witnesses for Truncated-Tag Forgery Reductions -/

section TruncatedTagPolyTime

variable {u fullBits τ : ℕ}
variable {BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey Salt CTR Nonce AAD PT CT
  AuthIn : Type}

private theorem computableInPolyTime_etmEncOutputs
    {encEncKey : EncKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn) :
    ComputableInPolyTime
      (fun p : ((Fin u → EncKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT =>
        let nonce := S.deriveNonce (p.1.2 p.2.user) p.2.ctr
        let ct := S.enc (p.1.1 p.2.user) nonce p.2.pt
        (ct, S.authInput nonce p.2.aad ct))
      (encProd (encProd (encFinFn u encEncKey) (encFinFn u encSalt))
        (encMuEncQuery u encCTR encAAD encPT))
      (encProd encCT encAuthIn) := by
  let Dom := ((Fin u → EncKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT
  let encDom := encProd (encProd (encFinFn u encEncKey) (encFinFn u encSalt))
    (encMuEncQuery u encCTR encAAD encPT)
  have hUser : ComputableInPolyTime (fun p : Dom => p.2.user) encDom (encFinEnum (Fin u)) := by
    realize_ppt [encDom]
  have hCtr : ComputableInPolyTime (fun p : Dom => p.2.ctr) encDom encCTR := by realize_ppt [encDom]
  have hAad : ComputableInPolyTime (fun p : Dom => p.2.aad) encDom encAAD := by realize_ppt [encDom]
  have hPt : ComputableInPolyTime (fun p : Dom => p.2.pt) encDom encPT := by realize_ppt [encDom]
  have hK := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encEncKey)
    (values := fun p : Dom => p.1.1) (by realize_ppt [encDom]) hUser
  have hS := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : Dom => p.1.2) (by realize_ppt [encDom]) hUser
  have hNonce := hDeriveNonce.comp (hS.prod hCtr)
  have hCt := hEnc.comp (hK.prod (hNonce.prod hPt))
  have hAI := hAuthIn.comp (hNonce.prod (hAad.prod hCt))
  exact hCt.prod hAI

private theorem computableInPolyTime_etmVerAuthIn
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encCT : CT ↪ List Bool} {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn) :
    ComputableInPolyTime
      (fun p : (Fin u → Salt) × MuVerQuery u CTR AAD CT τ =>
        S.authInput (S.deriveNonce (p.1 p.2.user) p.2.ctr) p.2.aad p.2.ct)
      (encProd (encFinFn u encSalt) (encMuVerQuery u encCTR encAAD encCT τ))
      encAuthIn := by
  let Dom := (Fin u → Salt) × MuVerQuery u CTR AAD CT τ
  let encDom := encProd (encFinFn u encSalt) (encMuVerQuery u encCTR encAAD encCT τ)
  have hUser : ComputableInPolyTime (fun p : Dom => p.2.user) encDom (encFinEnum (Fin u)) := by
    realize_ppt [encDom]
  have hCtr : ComputableInPolyTime (fun p : Dom => p.2.ctr) encDom encCTR := by realize_ppt [encDom]
  have hAadCt : ComputableInPolyTime (fun p : Dom => (p.2.aad, p.2.ct)) encDom
      (encProd encAAD encCT) := by realize_ppt [encDom]
  have hS := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : Dom => p.1) (by realize_ppt [encDom]) hUser
  exact hAuthIn.comp ((hDeriveNonce.comp (hS.prod hCtr)).prod hAadCt)

private theorem isPPTOn_muTruncTagOracleWith_inl [DecidableEq CTR] [DecidableEq AAD]
    [DecidableEq CT]
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits)) :
    IsPPTOn
      (encProd
        (encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt)))
        (encProd (encMuEncQuery u encCTR encAAD encPT)
          (encMuTruncTagState u encCTR encAAD encCT τ)))
      (encProd (encProd encCT (encBitVec τ)) (encMuTruncTagState u encCTR encAAD encCT τ))
      fun p =>
        muTruncTagOracleWith S p.1.1 p.1.2.2
          (fun i x => (S.fullMac (p.1.2.1 i) x).truncate τ) (Sum.inl p.2.1) p.2.2 := by
  let Dom := ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
    (MuEncQuery u CTR AAD PT × MuTruncTagState u CTR AAD CT τ)
  let encDom := encProd
    (encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt)))
    (encProd (encMuEncQuery u encCTR encAAD encPT) (encMuTruncTagState u encCTR encAAD encCT τ))
  have hOut := (computableInPolyTime_etmEncOutputs S hDeriveNonce hEnc hAuthIn).comp
    (by realize_ppt [encDom] : ComputableInPolyTime (fun p : Dom => ((p.1.1, p.1.2.2), p.2.1))
      encDom (encProd (encProd (encFinFn u encEncKey) (encFinFn u encSalt))
        (encMuEncQuery u encCTR encAAD encPT)))
  have hCt : ComputableInPolyTime
      (fun p : Dom => S.enc (p.1.1 p.2.1.user) (S.deriveNonce (p.1.2.2 p.2.1.user) p.2.1.ctr)
        p.2.1.pt) encDom encCT := hOut.fst'
  have hAI : ComputableInPolyTime
      (fun p : Dom => S.authInput (S.deriveNonce (p.1.2.2 p.2.1.user) p.2.1.ctr) p.2.1.aad
        (S.enc (p.1.1 p.2.1.user) (S.deriveNonce (p.1.2.2 p.2.1.user) p.2.1.ctr) p.2.1.pt))
      encDom encAuthIn := hOut.snd'
  have hUser : ComputableInPolyTime (fun p : Dom => p.2.1.user) encDom (encFinEnum (Fin u)) := by
    realize_ppt [encDom]
  have hAKey := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encAuthKey)
    (values := fun p : Dom => p.1.2.1) (by realize_ppt [encDom]) hUser
  have hTag := ComputableInPolyTime.bitVec_setWidth' τ (hFullMac.comp (hAKey.prod hAI))
  dsimp only [muTruncTagOracleWith]
  realize_ppt

private theorem isPPTOn_muTruncTagOracleWith_inr [DecidableEq CTR] [DecidableEq AAD]
    [DecidableEq CT]
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encCT : CT ↪ List Bool} {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encProd encNonce (encProd encAAD encCT)) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits)) :
    IsPPTOn
      (encProd
        (encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt)))
        (encProd (encMuVerQuery u encCTR encAAD encCT τ)
          (encMuTruncTagState u encCTR encAAD encCT τ)))
      (encProd encBool (encMuTruncTagState u encCTR encAAD encCT τ))
      fun p =>
        muTruncTagOracleWith S p.1.1 p.1.2.2
          (fun i x => (S.fullMac (p.1.2.1 i) x).truncate τ) (Sum.inr p.2.1) p.2.2 := by
  let Dom := ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
    (MuVerQuery u CTR AAD CT τ × MuTruncTagState u CTR AAD CT τ)
  let encDom := encProd (encProd (encFinFn u encEncKey)
    (encProd (encFinFn u encAuthKey) (encFinFn u encSalt)))
    (encProd (encMuVerQuery u encCTR encAAD encCT τ) (encMuTruncTagState u encCTR encAAD encCT τ))
  have hAI := (computableInPolyTime_etmVerAuthIn S hDeriveNonce hAuthIn).comp
    (by realize_ppt [encDom] : ComputableInPolyTime (fun p : Dom => (p.1.2.2, p.2.1))
      encDom (encProd (encFinFn u encSalt) (encMuVerQuery u encCTR encAAD encCT τ)))
  have hAKey := ComputableInPolyTime.finFn_apply' (encIn := encDom) (enc := encAuthKey)
    (values := fun p : Dom => p.1.2.1) (by realize_ppt [encDom]) (by realize_ppt [encDom] :
      ComputableInPolyTime (fun p : Dom => p.2.1.user) encDom (encFinEnum (Fin u)))
  have hTag := ComputableInPolyTime.bitVec_setWidth' τ (hFullMac.comp (hAKey.prod hAI))
  dsimp only [muTruncTagOracleWith]
  realize_ppt

private theorem isPPTOn_muTruncTagRunWith [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    (cEnc : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => CT × BitVec τ)
    (defaultEnc : MuEncQuery u CTR AAD PT)
    (cVer : OracleCodec Unit (MuVerQuery u CTR AAD CT τ) fun _ => Bool)
    (defaultVer : MuVerQuery u CTR AAD CT τ)
    (hDecEnc : ComputableInPolyTime cEnc.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncREnc : ComputableInPolyTime (fun p => cEnc.encodeReply p.1 p.2)
      (encMuEncReply u τ encCTR encAAD encPT encCT) encBits)
    (hDecVer : ComputableInPolyTime cVer.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuVerQuery u encCTR encAAD encCT τ)))
    (hEncRVer : ComputableInPolyTime (fun p => cVer.encodeReply p.1 p.2)
      (encProd (encMuVerQuery u encCTR encAAD encCT τ) encBool) encBits)
    (AWord : FunctionOracleComp (Unit ⊕ Unit) Unit)
    (hA : IsOraclePPTOn encUnit encUnit fun _ => AWord) :
    IsPPTOn
      (encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt)))
      encBool
      fun keys =>
        muTruncTagRunWith S keys.1 keys.2.2 (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ)
          ((sumElimCodec cEnc cVer).adapt AWord) := by
  let encKeys :=
    encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt))
  let encEq := encMuEncQuery u encCTR encAAD encPT
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let Dom := ((Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT
  have hComputeCt := (computableInPolyTime_etmEncOutputs S hDeriveNonce hEnc hAuthIn).fst'.comp
    (by realize_ppt [encKeys, encEq] : ComputableInPolyTime
      (fun p : Dom => ((p.1.1, p.1.2.2), p.2)) (encProd encKeys encEq) _)
  dsimp only [Function.comp_def] at hComputeCt
  let g₁ (keys : (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt))
      (eq : MuEncQuery u CTR AAD PT) : ℕ :=
    4 * (encVq ⟨eq.user, eq.ctr, eq.aad,
      S.enc (keys.1 eq.user) (S.deriveNonce (keys.2.2 eq.user) eq.ctr) eq.pt, 0#τ⟩).length + 4
  have hG₁ : PolyBounded (fun p : Dom => (encProd encKeys encEq p).length) fun p => g₁ p.1 p.2 := by
    have hLen := (by realize_ppt [encEq, encVq] : ComputableInPolyTime
      (fun p : Dom => (⟨p.2.user, p.2.ctr, p.2.aad,
        S.enc (p.1.1 p.2.user) (S.deriveNonce (p.1.2.2 p.2.user) p.2.ctr) p.2.pt, 0#τ⟩ :
        MuVerQuery u CTR AAD CT τ)) (encProd encKeys encEq) encVq).polyBounded_length
    dsimp only [g₁]
    growth_poly
  have hRun := isPPTOn_run_sumElimCodec_of_bounded_growth cEnc defaultEnc cVer defaultVer
    hDecEnc hEncREnc hDecVer hEncRVer
    (typed₁ := fun keys eq => muTruncTagOracleWith S keys.1 keys.2.2
      (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ) (Sum.inl eq))
    (typed₂ := fun keys vq => muTruncTagOracleWith S keys.1 keys.2.2
      (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ) (Sum.inr vq))
    (growth₂ := fun _ _ => 0)
    hA (.const ()) (isPPTOn_muTruncTagOracleWith_inl S hDeriveNonce hEnc hAuthIn hFullMac)
    (isPPTOn_muTruncTagOracleWith_inr (encEncKey := encEncKey) S hDeriveNonce hAuthIn hFullMac)
    (.const (⟨[], false⟩ : MuTruncTagState u CTR AAD CT τ)) hG₁ (PolyBounded.const 0)
    (fun keys eq st res hres => by
      dsimp only [muTruncTagOracleWith, muTruncTagSpec, Sum.elim_inl] at hres
      rw [ProbComp.eval_pure] at hres
      supp_cases hres
      dsimp only [g₁]
      have hT1 := length_encBitVec τ (BitVec.truncate τ (S.fullMac (keys.2.1 eq.user)
        (S.authInput (S.deriveNonce (keys.2.2 eq.user) eq.ctr) eq.aad
          (S.enc (keys.1 eq.user) (S.deriveNonce (keys.2.2 eq.user) eq.ctr) eq.pt))))
      have hT0 := length_encBitVec τ 0#τ
      enc_len [encSt, encMuTruncTagState_apply, encVq, encMuVerQuery_apply])
    (fun keys vq st res hres => by
      dsimp only [muTruncTagOracleWith, muTruncTagSpec, Sum.elim_inr] at hres
      rw [ProbComp.eval_pure] at hres
      supp_cases hres
      enc_len [encSt, encMuTruncTagState_apply])
  refine (hRun.map (f := fun p => p.2.won) (by realize_ppt)).congr fun keys => ?_
  simp only [muTruncTagRunWith, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    ProbOracleComp.runState, OracleCodec.interpret_adapt]
  rw [show sumElimStateHandler
      (fun eq => muTruncTagOracleWith S keys.1 keys.2.2
        (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ) (Sum.inl eq))
      (fun vq => muTruncTagOracleWith S keys.1 keys.2.2
        (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ) (Sum.inr vq)) =
      muTruncTagOracleWith S keys.1 keys.2.2
        (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ) from funext fun q => by cases q <;> rfl]
  exact (PMF.bind_pure_comp (fun a : Unit × MuTruncTagState u CTR AAD CT τ => a.2.won) _).symm

private theorem computableInPolyTime_deriveEtMKeysFromPRKs
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encEncKey : EncKey ↪ List Bool}
    {encAuthKey : AuthKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hSplitKey : ComputableInPolyTime S.splitKey encKeyOut (encProd encEncKey encAuthKey))
    (hToSalt : ComputableInPolyTime S.toSalt encKeyOut encSalt) :
    ComputableInPolyTime (deriveEtMKeysFromPRKs S) (encFinFn u encPRK)
      (encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt))) := by
  have hKey (i : Fin u) : ComputableInPolyTime
      (fun prks : Fin u → PRK => S.splitKey (S.expand (prks i) (S.keyLabel i)))
      (encFinFn u encPRK) (encProd encEncKey encAuthKey) := by
    have hP := ComputableInPolyTime.finFn_apply encPRK i
    realize_ppt
  have hEncK : ComputableInPolyTime
      (fun prks : Fin u → PRK => fun i : Fin u =>
        (S.splitKey (S.expand (prks i) (S.keyLabel i))).1)
      (encFinFn u encPRK) (encFinFn u encEncKey) :=
    ComputableInPolyTime.finFn fun i => (hKey i).fst'
  have hAuthK : ComputableInPolyTime
      (fun prks : Fin u → PRK => fun i : Fin u =>
        (S.splitKey (S.expand (prks i) (S.keyLabel i))).2)
      (encFinFn u encPRK) (encFinFn u encAuthKey) :=
    ComputableInPolyTime.finFn fun i => (hKey i).snd'
  have hSaltK : ComputableInPolyTime
      (fun prks : Fin u → PRK => fun i : Fin u => S.toSalt (S.expand (prks i) (S.saltLabel i)))
      (encFinFn u encPRK) (encFinFn u encSalt) :=
    ComputableInPolyTime.finFn fun i => by
      have hP := ComputableInPolyTime.finFn_apply encPRK i
      realize_ppt
  exact hEncK.prod (hAuthK.prod hSaltK)

/-- **Fixed-parameter strict oracle-PPT certificate for `muTruncTagToExtract`**: adapting an
`IsOraclePPTOn` multi-user truncated-tag adversary through `muTruncTagToExtract` yields an
`IsOraclePPTOn` `Extract` PRF adversary under any polynomial-time word codec. -/
theorem isOraclePPTOn_muTruncTagToExtract [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    {encBaseKey : BaseKey ↪ List Bool} {encExtLbl : ExtractLabel ↪ List Bool}
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encEncKey : EncKey ↪ List Bool}
    {encAuthKey : AuthKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hExtract : ComputableInPolyTime (fun p : BaseKey × ExtractLabel => S.extract p.1 p.2)
      (encProd encBaseKey encExtLbl) encPRK)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hSplitKey : ComputableInPolyTime S.splitKey encKeyOut (encProd encEncKey encAuthKey))
    (hToSalt : ComputableInPolyTime S.toSalt encKeyOut encSalt)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {sampleBaseKey : ProbComp BaseKey} {samplePRK : ProbComp PRK}
    (hSampleBase : IsPPTOn encUnit encBaseKey fun _ => sampleBaseKey)
    (hSamplePRK : IsPPTOn encUnit encPRK fun _ => samplePRK)
    (j : Fin u)
    (cEnc : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => CT × BitVec τ)
    (defaultEnc : MuEncQuery u CTR AAD PT)
    (cVer : OracleCodec Unit (MuVerQuery u CTR AAD CT τ) fun _ => Bool)
    (defaultVer : MuVerQuery u CTR AAD CT τ)
    (hDecEnc : ComputableInPolyTime cEnc.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncREnc : ComputableInPolyTime (fun p => cEnc.encodeReply p.1 p.2)
      (encMuEncReply u τ encCTR encAAD encPT encCT) encBits)
    (hDecVer : ComputableInPolyTime cVer.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuVerQuery u encCTR encAAD encCT τ)))
    (hEncRVer : ComputableInPolyTime (fun p => cVer.encodeReply p.1 p.2)
      (encProd (encMuVerQuery u encCTR encAAD encCT τ) encBool) encBits)
    (cOut : OracleCodec Unit ExtractLabel fun _ => PRK)
    (replyCap : ExtractLabel → ℕ) (decodeReply : ExtractLabel → List Bool → PRK)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encExtLbl (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encExtLbl encUnary)
    (hDecOut : ComputableInPolyTime (fun p : ExtractLabel × List Bool => decodeReply p.1 p.2)
      (encProd encExtLbl encBits) encPRK)
    (AWord : FunctionOracleComp (Unit ⊕ Unit) Unit)
    (hA : IsOraclePPTOn encUnit encUnit fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (muTruncTagToExtract S sampleBaseKey samplePRK j
          ((sumElimCodec cEnc cVer).adapt AWord)) := by
  have hRun := isPPTOn_muTruncTagRunWith S hDeriveNonce hEnc hAuthIn hFullMac
    cEnc defaultEnc cVer defaultVer hDecEnc hEncREnc hDecVer hEncRVer AWord hA
  let encDom := encProd (encProd (encFinFn u encBaseKey) (encFinFn u encPRK)) encPRK
  have hPRK : ComputableInPolyTime
      (fun p : ((Fin u → BaseKey) × (Fin u → PRK)) × PRK => fun i : Fin u =>
        if i.val < j.val then p.1.2 i else if i = j then p.2
        else S.extract (p.1.1 i) S.extractLabel)
      encDom (encFinFn u encPRK) :=
    computableInPolyTime_finFn_hybrid j
      (fun i _ => (ComputableInPolyTime.finFn_apply encPRK i).comp (by realize_ppt [encDom]))
      (by realize_ppt [encDom])
      (fun i _ _ => by
        have hB : ComputableInPolyTime
            (fun p : ((Fin u → BaseKey) × (Fin u → PRK)) × PRK => p.1.1 i) encDom encBaseKey :=
          (ComputableInPolyTime.finFn_apply encBaseKey i).comp (by realize_ppt [encDom])
        realize_ppt [encDom])
  let mkKeys (p : ((Fin u → BaseKey) × (Fin u → PRK)) × PRK) :
      (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt) :=
    deriveEtMKeysFromPRKs S fun i =>
      if i.val < j.val then p.1.2 i else if i = j then p.2 else S.extract (p.1.1 i) S.extractLabel
  have hPrep : ComputableInPolyTime mkKeys encDom
      (encProd (encFinFn u encEncKey) (encProd (encFinFn u encAuthKey) (encFinFn u encSalt))) :=
    (computableInPolyTime_deriveEtMKeysFromPRKs S hExpand hSplitKey hToSalt).comp hPRK
  have hPair := (hSampleBase.replicateFin u).prod_indep (hSamplePRK.replicateFin u)
  have hQ := (IsOraclePPTOn.queryWord cOut hEncOut hCapOut hDecOut).preprocess
    (input := encProd (encFinFn u encBaseKey) (encFinFn u encPRK)) (.const S.extractLabel)
  have hTail := (hRun.preprocess hPrep).isOraclePPTOn (Operation := Unit)
  refine (hPair.isOraclePPTOn.bind (hQ.bind_with
    (second := fun pair prkJ =>
      let keys := mkKeys (pair, prkJ)
      ProbOracleComp.sample (muTruncTagRunWith S keys.1 keys.2.2
        (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ)
        ((sumElimCodec cEnc cVer).adapt AWord))) hTail)).of_eq fun _ => ?_
  simp only [muTruncTagToExtract, mkKeys, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc,
    pure_bind]

/-- **Fixed-parameter strict oracle-PPT certificate for `muTruncTagToExpand`**: adapting an
`IsOraclePPTOn` multi-user truncated-tag adversary through `muTruncTagToExpand` yields an
`IsOraclePPTOn` `Expand` PRF adversary under any polynomial-time word codec. -/
theorem isOraclePPTOn_muTruncTagToExpand [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encEncKey : EncKey ↪ List Bool}
    {encAuthKey : AuthKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hSplitKey : ComputableInPolyTime S.splitKey encKeyOut (encProd encEncKey encAuthKey))
    (hToSalt : ComputableInPolyTime S.toSalt encKeyOut encSalt)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {samplePRK : ProbComp PRK} {sampleEncKey : ProbComp EncKey}
    {sampleAuthKey : ProbComp AuthKey} {sampleSalt : ProbComp Salt}
    (hSamplePRK : IsPPTOn encUnit encPRK fun _ => samplePRK)
    (hSampleEnc : IsPPTOn encUnit encEncKey fun _ => sampleEncKey)
    (hSampleAuth : IsPPTOn encUnit encAuthKey fun _ => sampleAuthKey)
    (hSampleSalt : IsPPTOn encUnit encSalt fun _ => sampleSalt)
    (j : Fin u)
    (cEnc : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => CT × BitVec τ)
    (defaultEnc : MuEncQuery u CTR AAD PT)
    (cVer : OracleCodec Unit (MuVerQuery u CTR AAD CT τ) fun _ => Bool)
    (defaultVer : MuVerQuery u CTR AAD CT τ)
    (hDecEnc : ComputableInPolyTime cEnc.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncREnc : ComputableInPolyTime (fun p => cEnc.encodeReply p.1 p.2)
      (encMuEncReply u τ encCTR encAAD encPT encCT) encBits)
    (hDecVer : ComputableInPolyTime cVer.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuVerQuery u encCTR encAAD encCT τ)))
    (hEncRVer : ComputableInPolyTime (fun p => cVer.encodeReply p.1 p.2)
      (encProd (encMuVerQuery u encCTR encAAD encCT τ) encBool) encBits)
    (cOut : OracleCodec Unit ExpandLabel fun _ => KeyOut)
    (replyCap : ExpandLabel → ℕ) (decodeReply : ExpandLabel → List Bool → KeyOut)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encExpLbl (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encExpLbl encUnary)
    (hDecOut : ComputableInPolyTime (fun p : ExpandLabel × List Bool => decodeReply p.1 p.2)
      (encProd encExpLbl encBits) encKeyOut)
    (AWord : FunctionOracleComp (Unit ⊕ Unit) Unit)
    (hA : IsOraclePPTOn encUnit encUnit fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (muTruncTagToExpand S samplePRK sampleEncKey sampleAuthKey sampleSalt j
          ((sumElimCodec cEnc cVer).adapt AWord)) := by
  let Dom := (((Fin u → PRK) × (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt)) ×
    KeyOut) × KeyOut
  let encTuple := encProd (encFinFn u encPRK) (encProd (encFinFn u encEncKey)
    (encProd (encFinFn u encAuthKey) (encFinFn u encSalt)))
  let encDom := encProd (encProd encTuple encKeyOut) encKeyOut
  have hRun := isPPTOn_muTruncTagRunWith S hDeriveNonce hEnc hAuthIn hFullMac
    cEnc defaultEnc cVer defaultVer hDecEnc hEncREnc hDecVer hEncRVer AWord hA
  have hP (i : Fin u) : ComputableInPolyTime (fun p : Dom => p.1.1.1 i) encDom encPRK :=
    (ComputableInPolyTime.finFn_apply encPRK i).comp (by realize_ppt [encDom, encTuple])
  let mkKeys (p : Dom) : (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt) :=
    ((fun i => if i.val < j.val then p.1.1.2.1 i else if i = j then (S.splitKey p.1.2).1
        else (S.splitKey (S.expand (p.1.1.1 i) (S.keyLabel i))).1),
     (fun i => if i.val < j.val then p.1.1.2.2.1 i else if i = j then (S.splitKey p.1.2).2
        else (S.splitKey (S.expand (p.1.1.1 i) (S.keyLabel i))).2),
     (fun i => if i.val < j.val then p.1.1.2.2.2 i else if i = j then S.toSalt p.2
        else S.toSalt (S.expand (p.1.1.1 i) (S.saltLabel i))))
  have hE : ComputableInPolyTime (fun p => (mkKeys p).1) encDom (encFinFn u encEncKey) :=
    computableInPolyTime_finFn_hybrid j
      (fun i _ => (ComputableInPolyTime.finFn_apply encEncKey i).comp
        (by realize_ppt [encDom, encTuple]))
      (by realize_ppt [encDom]) (fun i _ _ => by have := hP i; realize_ppt [encDom])
  have hAu : ComputableInPolyTime (fun p => (mkKeys p).2.1) encDom (encFinFn u encAuthKey) :=
    computableInPolyTime_finFn_hybrid j
      (fun i _ => (ComputableInPolyTime.finFn_apply encAuthKey i).comp
        (by realize_ppt [encDom, encTuple]))
      (by realize_ppt [encDom]) (fun i _ _ => by have := hP i; realize_ppt [encDom])
  have hSa : ComputableInPolyTime (fun p => (mkKeys p).2.2) encDom (encFinFn u encSalt) :=
    computableInPolyTime_finFn_hybrid j
      (fun i _ => (ComputableInPolyTime.finFn_apply encSalt i).comp
        (by realize_ppt [encDom, encTuple]))
      (by realize_ppt [encDom]) (fun i _ _ => by have := hP i; realize_ppt [encDom])
  have hSampleTuple := (hSamplePRK.replicateFin u).prod_indep
    ((hSampleEnc.replicateFin u).prod_indep
      ((hSampleAuth.replicateFin u).prod_indep (hSampleSalt.replicateFin u)))
  have hQ := IsOraclePPTOn.queryWord cOut hEncOut hCapOut hDecOut
  have hRunO := (hRun.preprocess (hE.prod (hAu.prod hSa))).isOraclePPTOn (Operation := Unit)
  have hStep2 := (hQ.preprocess (input := encProd encTuple encKeyOut)
    (.const (S.saltLabel j))).bind_with (second := fun p sOut =>
      let keys := mkKeys (p, sOut)
      ProbOracleComp.sample (muTruncTagRunWith S keys.1 keys.2.2
        (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ)
        ((sumElimCodec cEnc cVer).adapt AWord))) hRunO
  have hStep1 := (hQ.preprocess (input := encTuple) (.const (S.keyLabel j))).bind_with
    (second := fun t kOut => do
      let sOut ← cOut.queryWord replyCap decodeReply (S.saltLabel j)
      let keys := mkKeys ((t, kOut), sOut)
      ProbOracleComp.sample (muTruncTagRunWith S keys.1 keys.2.2
        (fun i x => (S.fullMac (keys.2.1 i) x).truncate τ)
        ((sumElimCodec cEnc cVer).adapt AWord))) hStep2
  refine (hSampleTuple.isOraclePPTOn.bind hStep1).of_eq fun _ => by
    simp only [muTruncTagToExpand, mkKeys, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
      OracleCodec.toWord_query, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc,
      pure_bind]

private theorem isOraclePPTOn_muTruncTagMACHandler [DecidableEq AuthIn]
    {encAuthKey : AuthKey ↪ List Bool} {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {sampleFullTag : ProbComp (BitVec fullBits)}
    (hSampleTag : IsPPTOn encUnit (encBitVec fullBits) fun _ => sampleFullTag)
    (j : Fin u)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encAuthIn (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encAuthIn encUnary)
    (hDecOut : ComputableInPolyTime (fun p : AuthIn × List Bool => decodeReply p.1 p.2)
      (encProd encAuthIn encBits) (encBitVec fullBits)) :
    IsOraclePPTOn
      (encProd (encFinFn u encAuthKey)
        (encProd (encProd (encFinEnum (Fin u)) encAuthIn)
          (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits)))))
      (encProd (encBitVec fullBits)
        (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))))
      fun p => cOut.toWord replyCap decodeReply
        (muTruncTagMACHandler S sampleFullTag j p.1 p.2.1 p.2.2) := by
  let encK := encProd (encFinEnum (Fin u)) encAuthIn
  let encCache := encList (encProd encK (encBitVec fullBits))
  let encIn := encProd (encFinFn u encAuthKey) (encProd encK encCache)
  have hTestLt : ComputableInPolyTime
      (fun p : (Fin u → AuthKey) × (Fin u × AuthIn) × MuTagCache u fullBits AuthIn =>
        decide (p.2.1.1.val < j.val)) encIn encBool :=
    ComputableInPolyTime.unary_lt' (ComputableInPolyTime.finVal (by realize_ppt [encIn, encK]))
      (.const j.val)
  have hBranchLt : IsOraclePPTOn encIn (encProd (encBitVec fullBits) encCache)
      fun p => memoize (fun _ => ProbOracleComp.sample (spec := fun _ : Unit × List Bool =>
        List Bool) sampleFullTag) p.2.1 p.2.2 :=
    IsOraclePPTOn.memoize (Operation := Unit) (keyEncoding := encK)
      (valueEncoding := encBitVec fullBits)
      ((hSampleTag.preprocess (.const ())).isOraclePPTOn (Operation := Unit))
      (by realize_ppt [encIn, encK]) (by realize_ppt [encIn, encCache])
  have hBranchEq : IsOraclePPTOn encIn (encProd (encBitVec fullBits) encCache)
      fun p => (fun r => (r, p.2.2)) <$> cOut.queryWord replyCap decodeReply p.2.1.2 :=
    ((IsOraclePPTOn.queryWord cOut hEncOut hCapOut hDecOut).preprocess
      (by realize_ppt [encIn, encK])).map_with (by realize_ppt [encIn, encCache])
  have hBranchGt : IsOraclePPTOn (Operation := Unit) encIn (encProd (encBitVec fullBits) encCache)
      fun p => pure (S.fullMac (p.1 p.2.1.1) p.2.1.2, p.2.2) := by
    let Dom := (Fin u → AuthKey) × (Fin u × AuthIn) × MuTagCache u fullBits AuthIn
    have hIdx : ComputableInPolyTime (fun p : Dom => p.2.1.1) encIn (encFinEnum (Fin u)) := by
      realize_ppt [encIn, encK]
    have hIn : ComputableInPolyTime (fun p : Dom => p.2.1.2) encIn encAuthIn := by
      realize_ppt [encIn, encK]
    have hCacheP : ComputableInPolyTime (fun p : Dom => p.2.2) encIn encCache := by
      realize_ppt [encIn, encCache]
    have hAK := ComputableInPolyTime.finFn_apply' (encIn := encIn)
      (indexEncoding := encFinEnum (Fin u)) (enc := encAuthKey)
      (values := fun p : Dom => p.1) (by realize_ppt [encIn]) hIdx
    exact ((hFullMac.comp (hAK.prod hIn)).prod hCacheP).isOraclePPTOn (Operation := Unit)
  have hTestEq : ComputableInPolyTime
      (fun p : (Fin u → AuthKey) × (Fin u × AuthIn) × MuTagCache u fullBits AuthIn =>
        decide (p.2.1.1 = j)) encIn encBool := by realize_ppt [encIn, encK]
  refine (IsOraclePPTOn.cond hTestLt hBranchLt
    (IsOraclePPTOn.cond hTestEq hBranchEq hBranchGt)).of_eq
    fun ⟨authKeys, ⟨i, x⟩, cache⟩ => ?_
  dsimp only [muTruncTagMACHandler]
  by_cases hlt : i.val < j.val
  · simp only [hlt, decide_true, ↓reduceIte, OracleCodec.toWord_sample]
    unfold memoize
    cases cache.lookup (i, x) with
    | none => simp only [bind_pure_comp, ProbOracleComp.sample_map]
    | some _ => rfl
  · by_cases heq : i = j
    · subst heq
      simp only [Nat.lt_irrefl, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
        OracleCodec.toWord_map, OracleCodec.toWord_query]
    · simp only [hlt, heq, decide_false, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]

private theorem cache_growth_muTruncTagMACHandler [DecidableEq AuthIn]
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (sampleFullTag : ProbComp (BitVec fullBits)) (j : Fin u) (authKeys : Fin u → AuthKey)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (i : Fin u) (x : AuthIn) (cache : MuTagCache u fullBits AuthIn)
    {res : BitVec fullBits × MuTagCache u fullBits AuthIn}
    (hres : res ∈ OracleComp.support (cOut.toWord replyCap decodeReply
      (muTruncTagMACHandler S sampleFullTag j authKeys (i, x) cache))) :
    (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits)) res.2).length ≤
      (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))
          cache).length +
        8 * (encFinEnum (Fin u) i).length + 4 * (encAuthIn x).length + 2 * fullBits + 7 := by
  dsimp only [muTruncTagMACHandler] at hres
  by_cases hlt : i.val < j.val
  · simp only [hlt, ↓reduceIte, OracleCodec.toWord_sample] at hres
    have hmem := (ProbOracleComp.support_sample _).subset hres
    unfold memoize at hmem
    cases hlook : cache.lookup (i, x) with
    | some v =>
      simp only [hlook] at hmem
      supp_cases hmem
      dsimp only
      omega
    | none =>
      simp only [hlook] at hmem
      supp_cases hmem with ⟨v, _, rfl⟩
      have hlen := length_encBitVec fullBits v
      enc_len
  · by_cases heq : i = j
    · subst heq
      simp only [Nat.lt_irrefl, ↓reduceIte, OracleCodec.toWord_map,
        OracleCodec.toWord_query] at hres
      supp_cases hres
      dsimp only
      omega
    · simp only [hlt, heq, ↓reduceIte, OracleCodec.toWord_pure] at hres
      supp_cases hres
      dsimp only
      omega

private def fusedMACEncHandler [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (sampleFullTag : ProbComp (BitVec fullBits)) (j : Fin u)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (keys : (Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey))
    (eq : MuEncQuery u CTR AAD PT) :
    StateT (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)
      (FunctionOracleComp Unit) (CT × BitVec τ) := fun ⟨st, cache⟩ => do
  let nonce := S.deriveNonce (keys.2.1 eq.user) eq.ctr
  let ct := S.enc (keys.1 eq.user) nonce eq.pt
  let (fullTag, cache') ← cOut.toWord replyCap decodeReply
    (muTruncTagMACHandler S sampleFullTag j keys.2.2 (eq.user, S.authInput nonce eq.aad ct) cache)
  let tag := fullTag.truncate τ
  return ((ct, tag), (⟨⟨eq.user, eq.ctr, eq.aad, ct, tag⟩ :: st.log, st.won⟩, cache'))

private def fusedMACVerHandler [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (sampleFullTag : ProbComp (BitVec fullBits)) (j : Fin u)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (keys : (Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey))
    (vq : MuVerQuery u CTR AAD CT τ) :
    StateT (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn)
      (FunctionOracleComp Unit) Bool := fun ⟨st, cache⟩ => do
  let nonce := S.deriveNonce (keys.2.1 vq.user) vq.ctr
  let (fullTag, cache') ← cOut.toWord replyCap decodeReply
    (muTruncTagMACHandler S sampleFullTag j keys.2.2 (vq.user, S.authInput nonce vq.aad vq.ct)
      cache)
  let valid := decide (fullTag.truncate τ = vq.tag)
  let fresh := decide (vq ∉ st.log)
  return (valid, (⟨st.log, st.won || (valid && fresh)⟩, cache'))

private theorem isOraclePPTOn_fusedMACLookup [DecidableEq AuthIn]
    {encAuthKey : AuthKey ↪ List Bool} {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {sampleFullTag : ProbComp (BitVec fullBits)}
    (hSampleTag : IsPPTOn encUnit (encBitVec fullBits) fun _ => sampleFullTag)
    (j : Fin u)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encAuthIn (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encAuthIn encUnary)
    (hDecOut : ComputableInPolyTime (fun p : AuthIn × List Bool => decodeReply p.1 p.2)
      (encProd encAuthIn encBits) (encBitVec fullBits)) :
    IsOraclePPTOn
      (encProd (encFinFn u encAuthKey)
        (encProd (encProd (encFinEnum (Fin u)) encAuthIn)
          (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits)))))
      (encProd (encBitVec τ)
        (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))))
      fun p => (fun r => (r.1.truncate τ, r.2)) <$> cOut.toWord replyCap decodeReply
        (muTruncTagMACHandler S sampleFullTag j p.1 p.2.1 p.2.2) := by
  let encCache := encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))
  have hMAC := isOraclePPTOn_muTruncTagMACHandler S hFullMac hSampleTag j cOut replyCap decodeReply
    hEncOut hCapOut hDecOut
  have hTrunc : ComputableInPolyTime (fun r : BitVec fullBits × MuTagCache u fullBits AuthIn =>
      r.1.truncate τ) (encProd (encBitVec fullBits) encCache) (encBitVec τ) :=
    ComputableInPolyTime.bitVec_setWidth' τ (by realize_ppt)
  exact hMAC.map (by realize_ppt)

private abbrev encEtMKeys (u : ℕ) (encEncKey : EncKey ↪ List Bool) (encSalt : Salt ↪ List Bool)
    (encAuthKey : AuthKey ↪ List Bool) :=
  encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey))

private abbrev encMuTagCache (u fullBits : ℕ) (encAuthIn : AuthIn ↪ List Bool) :=
  encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))

private theorem isOraclePPTOn_fusedMACEncHandler [DecidableEq AuthIn]
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {sampleFullTag : ProbComp (BitVec fullBits)}
    (hSampleTag : IsPPTOn encUnit (encBitVec fullBits) fun _ => sampleFullTag)
    (j : Fin u)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encAuthIn (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encAuthIn encUnary)
    (hDecOut : ComputableInPolyTime (fun p : AuthIn × List Bool => decodeReply p.1 p.2)
      (encProd encAuthIn encBits) (encBitVec fullBits)) :
    IsOraclePPTOn
      (encProd
        (encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey)))
        (encProd (encMuEncQuery u encCTR encAAD encPT)
          (encProd (encMuTruncTagState u encCTR encAAD encCT τ)
            (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))))))
      (encProd (encProd encCT (encBitVec τ))
        (encProd (encMuTruncTagState u encCTR encAAD encCT τ)
          (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits)))))
      fun p => fusedMACEncHandler S sampleFullTag j cOut replyCap decodeReply p.1 p.2.1 p.2.2 := by
  let encDom := encProd (encEtMKeys u encEncKey encSalt encAuthKey)
    (encProd (encMuEncQuery u encCTR encAAD encPT)
      (encProd (encMuTruncTagState u encCTR encAAD encCT τ) (encMuTagCache u fullBits encAuthIn)))
  have hOut := (computableInPolyTime_etmEncOutputs S hDeriveNonce hEnc hAuthIn).comp
    (by realize_ppt [encDom] : ComputableInPolyTime (fun p => ((p.1.1, p.1.2.1), p.2.1)) encDom _)
  have hAI := hOut.snd'
  dsimp only [Function.comp_def] at hAI
  have hCall := (isOraclePPTOn_fusedMACLookup S hFullMac hSampleTag j cOut replyCap decodeReply
    hEncOut hCapOut hDecOut).preprocess (input := encDom) (prepare := fun p =>
      (p.1.2.2, (p.2.1.user, S.authInput (S.deriveNonce (p.1.2.1 p.2.1.user) p.2.1.ctr) p.2.1.aad
        (S.enc (p.1.1 p.2.1.user) (S.deriveNonce (p.1.2.1 p.2.1.user) p.2.1.ctr) p.2.1.pt)),
        p.2.2.2)) (by realize_ppt [encDom])
  have hCt' := hOut.fst'.comp
    (ComputableInPolyTime.fst encDom (encProd (encBitVec τ) (encMuTagCache u fullBits encAuthIn)))
  dsimp only [Function.comp_def] at hCt'
  refine (hCall.map_with (f := fun p res =>
    let ct := S.enc (p.1.1 p.2.1.user) (S.deriveNonce (p.1.2.1 p.2.1.user) p.2.1.ctr) p.2.1.pt
    ((ct, res.1), (⟨⟨p.2.1.user, p.2.1.ctr, p.2.1.aad, ct, res.1⟩ :: p.2.2.1.log, p.2.2.1.won⟩,
      res.2))) (by realize_ppt [encDom])).of_eq fun ⟨k, eq, st, c⟩ => by
    simp only [fusedMACEncHandler, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

private theorem isOraclePPTOn_fusedMACVerHandler [DecidableEq CTR] [DecidableEq AAD]
    [DecidableEq CT] [DecidableEq AuthIn]
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encCT : CT ↪ List Bool} {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encProd encNonce (encProd encAAD encCT)) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {sampleFullTag : ProbComp (BitVec fullBits)}
    (hSampleTag : IsPPTOn encUnit (encBitVec fullBits) fun _ => sampleFullTag)
    (j : Fin u)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encAuthIn (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encAuthIn encUnary)
    (hDecOut : ComputableInPolyTime (fun p : AuthIn × List Bool => decodeReply p.1 p.2)
      (encProd encAuthIn encBits) (encBitVec fullBits)) :
    IsOraclePPTOn
      (encProd
        (encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey)))
        (encProd (encMuVerQuery u encCTR encAAD encCT τ)
          (encProd (encMuTruncTagState u encCTR encAAD encCT τ)
            (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits))))))
      (encProd encBool
        (encProd (encMuTruncTagState u encCTR encAAD encCT τ)
          (encList (encProd (encProd (encFinEnum (Fin u)) encAuthIn) (encBitVec fullBits)))))
      fun p => fusedMACVerHandler S sampleFullTag j cOut replyCap decodeReply p.1 p.2.1 p.2.2 := by
  let encDom := encProd (encEtMKeys u encEncKey encSalt encAuthKey) (encProd
    (encMuVerQuery u encCTR encAAD encCT τ) (encProd
      (encMuTruncTagState u encCTR encAAD encCT τ) (encMuTagCache u fullBits encAuthIn)))
  have hAI := (computableInPolyTime_etmVerAuthIn S hDeriveNonce hAuthIn).comp
    (by realize_ppt [encDom] : ComputableInPolyTime (fun p => (p.1.2.1, p.2.1)) encDom _)
  dsimp only [Function.comp_def] at hAI
  have hCall := (isOraclePPTOn_fusedMACLookup S hFullMac hSampleTag j cOut replyCap decodeReply
    hEncOut hCapOut hDecOut).preprocess (input := encDom) (prepare := fun p => (p.1.2.2,
      (p.2.1.user, S.authInput (S.deriveNonce (p.1.2.1 p.2.1.user) p.2.1.ctr) p.2.1.aad p.2.1.ct),
      p.2.2.2)) (by realize_ppt [encDom])
  refine (hCall.map_with (f := fun p (res : BitVec τ × _) => (decide (res.1 = p.2.1.tag),
      (⟨p.2.2.1.log, p.2.2.1.won || (decide (res.1 = p.2.1.tag) && decide (p.2.1 ∉ p.2.2.1.log))⟩,
        res.2))) (by realize_ppt [encDom])).of_eq fun ⟨k, vq, st, c⟩ => by
    simp only [fusedMACVerHandler, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]

private theorem fusedMAC_eq_toWord_muTruncTagToMAC_body [DecidableEq CTR] [DecidableEq AAD]
    [DecidableEq CT] [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (sampleFullTag : ProbComp (BitVec fullBits)) (j : Fin u)
    (cEnc : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => CT × BitVec τ)
    (cVer : OracleCodec Unit (MuVerQuery u CTR AAD CT τ) fun _ => Bool)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (encKeys : Fin u → EncKey) (salts : Fin u → Salt) (authKeys : Fin u → AuthKey)
    (AWord : FunctionOracleComp (Unit ⊕ Unit) Unit) :
    (fun p : Unit × (MuTruncTagState u CTR AAD CT τ × MuTagCache u fullBits AuthIn) =>
        p.2.1.won) <$>
      (ProbOracleComp.simulateState
        ((sumElimCodec cEnc cVer).functionOracle (sumElimStateHandler
          (fusedMACEncHandler S sampleFullTag j cOut replyCap decodeReply
            (encKeys, salts, authKeys))
          (fusedMACVerHandler S sampleFullTag j cOut replyCap decodeReply
            (encKeys, salts, authKeys))))
        AWord).run (⟨[], false⟩, []) =
      cOut.toWord replyCap decodeReply
        (Prod.fst <$>
          (ProbOracleComp.simulateState (muTruncTagMACHandler S sampleFullTag j authKeys)
            (muTruncTagToMultiMAC S encKeys salts
              ((sumElimCodec cEnc cVer).adapt AWord))).run []) := by
  have hpost := congrArg ((fun p => p.2.1.won) <$> ·)
    (ProbOracleComp.map_simulateState_simulateState
      (muTruncTagMultiMACHandler S encKeys salts)
      (muTruncTagMACHandler S sampleFullTag j authKeys)
      ((sumElimCodec cEnc cVer).adapt AWord) ⟨[], false⟩ [])
  conv_lhs at hpost =>
    rw [Functor.map_map, map_eq_bind_pure_comp]
    dsimp only [Function.comp_def]
  conv_rhs =>
    arg 4
    rw [muTruncTagToMultiMAC, ProbOracleComp.simulateState_bind, StateT.run_bind]
    simp only [ProbOracleComp.simulateState_pure, StateT.run_pure, map_eq_bind_pure_comp,
      bind_assoc, pure_bind, Function.comp_def]
    rw [hpost]
  rw [OracleCodec.toWord_map, OracleCodec.toWord, ProbOracleComp.simulate_simulateState]
  dsimp only [ProbOracleComp.simulateState]
  rw [OracleCodec.interpret_adapt]
  congr 4
  funext req st
  refine congrFun (congrFun (congrArg (sumElimCodec cEnc cVer).functionOracle ?_) req) st
  funext q st'
  cases q <;>
    simp only [sumElimStateHandler, fusedMACEncHandler, fusedMACVerHandler,
      ProbOracleComp.fuseStateHandler, muTruncTagMultiMACHandler, ProbOracleComp.simulateState_bind,
      ProbOracleComp.simulateState_query, ProbOracleComp.simulateState_pure, StateT.run_bind,
      StateT.run_pure, OracleCodec.toWord, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_def] <;> rfl

private def fusedMACEncGrowth
    (encCTR : CTR ↪ List Bool) (encAAD : AAD ↪ List Bool) (encCT : CT ↪ List Bool)
    (encAuthIn : AuthIn ↪ List Bool)
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (keys : (Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey))
    (eq : MuEncQuery u CTR AAD PT) : ℕ :=
  let ct := S.enc (keys.1 eq.user) (S.deriveNonce (keys.2.1 eq.user) eq.ctr) eq.pt
  let ai := S.authInput (S.deriveNonce (keys.2.1 eq.user) eq.ctr) eq.aad ct
  8 * (encMuVerQuery u encCTR encAAD encCT τ ⟨eq.user, eq.ctr, eq.aad, ct, 0#τ⟩).length +
    4 * (encProd (encFinEnum (Fin u)) encAuthIn (eq.user, ai)).length +
    2 * fullBits + 11

private def fusedMACVerGrowth
    (encAuthIn : AuthIn ↪ List Bool)
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (keys : (Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey))
    (vq : MuVerQuery u CTR AAD CT τ) : ℕ :=
  4 * (encProd (encFinEnum (Fin u)) encAuthIn
    (vq.user, S.authInput (S.deriveNonce (keys.2.1 vq.user) vq.ctr) vq.aad vq.ct)).length +
    2 * fullBits + 3

private theorem polyBounded_fusedMACEnc_growth
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn) :
    PolyBounded
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
          MuEncQuery u CTR AAD PT =>
        (encProd
          (encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey)))
          (encMuEncQuery u encCTR encAAD encPT) p).length)
      fun p => fusedMACEncGrowth encCTR encAAD encCT encAuthIn S p.1 p.2 := by
  let encDom := encProd (encEtMKeys u encEncKey encSalt encAuthKey)
    (encMuEncQuery u encCTR encAAD encPT)
  have hOut := (computableInPolyTime_etmEncOutputs S hDeriveNonce hEnc hAuthIn).comp
    (by realize_ppt [encDom] : ComputableInPolyTime (fun p => ((p.1.1, p.1.2.1), p.2)) encDom _)
  have ⟨hCt, hAI⟩ := (⟨hOut.fst', hOut.snd'⟩ : _ ∧ _)
  dsimp only [Function.comp_def] at hCt hAI
  have hLen1 := (by realize_ppt [encDom] : ComputableInPolyTime (fun p => (⟨p.2.user, p.2.ctr,
    p.2.aad, S.enc (p.1.1 p.2.user) (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.pt, 0#τ⟩ :
    MuVerQuery u CTR AAD CT τ)) encDom _).polyBounded_length
  have hLen2 := (by realize_ppt [encDom] : ComputableInPolyTime (fun p => (p.2.user, S.authInput
    (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.aad (S.enc (p.1.1 p.2.user)
      (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.pt))) encDom _).polyBounded_length
  dsimp only [fusedMACEncGrowth]
  growth_poly

private theorem polyBounded_fusedMACVer_growth
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encCT : CT ↪ List Bool} {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encProd encNonce (encProd encAAD encCT)) encAuthIn) :
    PolyBounded
      (fun p : ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) ×
          MuVerQuery u CTR AAD CT τ =>
        (encProd
          (encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey)))
          (encMuVerQuery u encCTR encAAD encCT τ) p).length)
      fun p => fusedMACVerGrowth encAuthIn S p.1 p.2 := by
  let Dom := ((Fin u → EncKey) × (Fin u → Salt) × (Fin u → AuthKey)) × MuVerQuery u CTR AAD CT τ
  let encDom := encProd
    (encProd (encFinFn u encEncKey) (encProd (encFinFn u encSalt) (encFinFn u encAuthKey)))
    (encMuVerQuery u encCTR encAAD encCT τ)
  have hAI := (computableInPolyTime_etmVerAuthIn S hDeriveNonce hAuthIn).comp
    (by realize_ppt [encDom] : ComputableInPolyTime (fun p : Dom => (p.1.2.1, p.2))
      encDom (encProd (encFinFn u encSalt) (encMuVerQuery u encCTR encAAD encCT τ)))
  have hLen := (by realize_ppt [encDom] : ComputableInPolyTime (fun p : Dom =>
    (p.2.user, S.authInput (S.deriveNonce (p.1.2.1 p.2.user) p.2.ctr) p.2.aad p.2.ct))
    encDom (encProd (encFinEnum (Fin u)) encAuthIn)).polyBounded_length
  dsimp only [fusedMACVerGrowth]
  growth_poly

/-- **Fixed-parameter strict oracle-PPT certificate for `muTruncTagToMAC`**: adapting an
`IsOraclePPTOn` multi-user truncated-tag adversary through `muTruncTagToMAC` yields an
`IsOraclePPTOn` single-key `fullMac` PRF adversary under any polynomial-time word codec. -/
theorem isOraclePPTOn_muTruncTagToMAC [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [DecidableEq AuthIn]
    {encEncKey : EncKey ↪ List Bool} {encAuthKey : AuthKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    {encAuthIn : AuthIn ↪ List Bool}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEnc : ComputableInPolyTime (fun p : EncKey × Nonce × PT => S.enc p.1 p.2.1 p.2.2)
      (encEtMEncInput encEncKey encNonce encPT) encCT)
    (hAuthIn : ComputableInPolyTime (fun p : Nonce × AAD × CT => S.authInput p.1 p.2.1 p.2.2)
      (encEtMAuthInput encNonce encAAD encCT) encAuthIn)
    (hFullMac : ComputableInPolyTime (fun p : AuthKey × AuthIn => S.fullMac p.1 p.2)
      (encProd encAuthKey encAuthIn) (encBitVec fullBits))
    {sampleEncKey : ProbComp EncKey} {sampleAuthKey : ProbComp AuthKey}
    {sampleSalt : ProbComp Salt} {sampleFullTag : ProbComp (BitVec fullBits)}
    (hSampleEnc : IsPPTOn encUnit encEncKey fun _ => sampleEncKey)
    (hSampleAuth : IsPPTOn encUnit encAuthKey fun _ => sampleAuthKey)
    (hSampleSalt : IsPPTOn encUnit encSalt fun _ => sampleSalt)
    (hSampleTag : IsPPTOn encUnit (encBitVec fullBits) fun _ => sampleFullTag)
    (j : Fin u)
    (cEnc : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => CT × BitVec τ)
    (defaultEnc : MuEncQuery u CTR AAD PT)
    (cVer : OracleCodec Unit (MuVerQuery u CTR AAD CT τ) fun _ => Bool)
    (defaultVer : MuVerQuery u CTR AAD CT τ)
    (hDecEnc : ComputableInPolyTime cEnc.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncREnc : ComputableInPolyTime (fun p => cEnc.encodeReply p.1 p.2)
      (encMuEncReply u τ encCTR encAAD encPT encCT) encBits)
    (hDecVer : ComputableInPolyTime cVer.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuVerQuery u encCTR encAAD encCT τ)))
    (hEncRVer : ComputableInPolyTime (fun p => cVer.encodeReply p.1 p.2)
      (encProd (encMuVerQuery u encCTR encAAD encCT τ) encBool) encBits)
    (cOut : OracleCodec Unit AuthIn fun _ => BitVec fullBits)
    (replyCap : AuthIn → ℕ) (decodeReply : AuthIn → List Bool → BitVec fullBits)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encAuthIn (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encAuthIn encUnary)
    (hDecOut : ComputableInPolyTime (fun p : AuthIn × List Bool => decodeReply p.1 p.2)
      (encProd encAuthIn encBits) (encBitVec fullBits))
    (AWord : FunctionOracleComp (Unit ⊕ Unit) Unit)
    (hA : IsOraclePPTOn encUnit encUnit fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (muTruncTagToMAC S sampleEncKey sampleAuthKey sampleSalt sampleFullTag j
          ((sumElimCodec cEnc cVer).adapt AWord)) := by
  let encVq := encMuVerQuery u encCTR encAAD encCT τ
  let encSt := encMuTruncTagState u encCTR encAAD encCT τ
  let encCache := encMuTagCache u fullBits encAuthIn
  let encJoint := encProd encSt encCache
  have hRun := isOraclePPTOn_run_sumElimCodec_open_of_bounded_growth cEnc defaultEnc cVer defaultVer
    hDecEnc hEncREnc hDecVer hEncRVer
    (growth₁ := fusedMACEncGrowth encCTR encAAD encCT encAuthIn S)
    (growth₂ := fusedMACVerGrowth encAuthIn S)
    hA (.const ())
    (isOraclePPTOn_fusedMACEncHandler S hDeriveNonce hEnc hAuthIn hFullMac hSampleTag j
      cOut replyCap decodeReply hEncOut hCapOut hDecOut)
    (isOraclePPTOn_fusedMACVerHandler (encEncKey := encEncKey) S hDeriveNonce hAuthIn
      hFullMac hSampleTag j cOut replyCap decodeReply hEncOut hCapOut hDecOut)
    (.const (⟨[], false⟩, []))
    (polyBounded_fusedMACEnc_growth (encAuthKey := encAuthKey) S hDeriveNonce hEnc hAuthIn)
    (polyBounded_fusedMACVer_growth (encEncKey := encEncKey) (encAuthKey := encAuthKey) S
      hDeriveNonce hAuthIn)
    (fun keys eq ⟨st, cache⟩ res hres => by
      dsimp only [fusedMACEncHandler] at hres
      supp_cases hres with ⟨⟨fullTag, cache'⟩, hmem, rfl⟩
      have hc := cache_growth_muTruncTagMACHandler (encAuthIn := encAuthIn) S sampleFullTag j
        keys.2.2 cOut replyCap decodeReply eq.user _ cache hmem
      dsimp only [fusedMACEncGrowth] at hc ⊢
      have hT1 := length_encBitVec τ (fullTag.truncate τ)
      have hT0 := length_encBitVec τ 0#τ
      enc_len [encJoint, encSt, encMuTruncTagState_apply, encVq, encMuVerQuery_apply, encCache])
    (fun keys vq ⟨st, cache⟩ res hres => by
      dsimp only [fusedMACVerHandler] at hres
      supp_cases hres with ⟨⟨fullTag, cache'⟩, hmem, rfl⟩
      have hc := cache_growth_muTruncTagMACHandler (encAuthIn := encAuthIn) S sampleFullTag j
        keys.2.2 cOut replyCap decodeReply vq.user _ cache hmem
      dsimp only [fusedMACVerGrowth] at hc ⊢
      enc_len [encJoint, encSt, encMuTruncTagState_apply, encCache])
  have hSample := (hSampleEnc.replicateFin u).prod_indep
    ((hSampleSalt.replicateFin u).prod_indep (hSampleAuth.replicateFin u))
  refine (hSample.isOraclePPTOn.bind
    (hRun.map (f := fun p => p.2.1.won) (by realize_ppt))).of_eq fun _ => by
    simp only [muTruncTagToMAC, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
      ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc, pure_bind,
      fusedMAC_eq_toWord_muTruncTagToMAC_body]

end TruncatedTagPolyTime

end Cslib.Crypto.Protocols.SFrame
