/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.CPA
public import CslibFrontier.Crypto.Protocols.SFrame.ForwardSecrecy
public import CslibFrontier.Crypto.Protocols.SFrame.PolyTime.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.DPi
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.PairCapture
import CslibFrontier.Computability.Probabilistic.Vector
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Strict Oracle-PPT Certificates for RFC 9605 SFrame Confidentiality and Forward-Secrecy Reductions

This module supplies fixed-parameter strict probabilistic polynomial-time (`IsOraclePPTOn`)
efficiency witnesses for every explicit confidentiality and epoch-ratchet forward-secrecy reduction
constructed in:

* `CslibFrontier.Crypto.Protocols.SFrame.Confidentiality` (`indDollarToAE`,
  `sframeMuCpaToExtract`, `sframeMuCpaToExpand`, `sframeMuCpaToBaseAead`), and
* `CslibFrontier.Crypto.Protocols.SFrame.ForwardSecrecy` (`sframeRatchetToExtract`,
  `sframeRatchetToExpand`, `sframeRatchetToBaseAead`).

## Main results

* `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_indDollarToAE`,
  `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_sframeMuCpaToExtract`,
  `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_sframeMuCpaToExpand`,
  `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_sframeMuCpaToBaseAead`: strict oracle-PPT witnesses
  for the multi-user `mu-IND$-CPA` confidentiality reductions.
* `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_sframeRatchetToExtract`,
  `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_sframeRatchetToExpand`,
  `Cslib.Crypto.Protocols.SFrame.isOraclePPTOn_sframeRatchetToBaseAead`: strict oracle-PPT
  witnesses for the epoch-ratchet forward-secrecy reductions.
-/

public section

namespace Cslib.Crypto.Protocols.SFrame

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ## 1. Private Iteration and Single-Channel Codec Helpers -/

section ConfidentialityHelpers

private theorem computableInPolyTime_iterate {α : Type} {enc : α ↪ List Bool} {f : α → α}
    (hf : ComputableInPolyTime f enc enc) :
    ∀ n : ℕ, ComputableInPolyTime f^[n] enc enc
  | 0 => ComputableInPolyTime.id'
  | n + 1 => by
    have h := (computableInPolyTime_iterate hf n).comp hf
    simpa only [Function.iterate_succ] using h

private theorem simulate_stateless_functionOracle {Op Q₁ Q₂ Q₃ R₁ : Type}
    {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type}
    (c : OracleCodec Op Q₁ fun _ => R₁)
    (sim : (q : Q₂) → ProbOracleComp spec₃ (spec₂ q))
    (h : Q₁ → ProbOracleComp spec₂ R₁) (req : Op × List Bool) :
    ProbOracleComp.simulate sim (c.functionOracle (m := ProbOracleComp spec₂) h req) =
      c.functionOracle (m := ProbOracleComp spec₃) (fun q => ProbOracleComp.simulate sim (h q))
        req := by
  unfold OracleCodec.functionOracle
  cases c.decodeQuery req with
  | none => rfl
  | some q => exact ProbOracleComp.simulate_map sim (c.encodeReply q) (h q)

private theorem isOraclePPTOn_run_codec_open_of_bounded_growth
    {External Q R α β Caller State : Type} [DecidableEq External]
    {source : α ↪ List Bool} {encCaller : Caller ↪ List Bool} {output : β ↪ List Bool}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool} {encState : State ↪ List Bool}
    (c : OracleCodec Unit Q fun _ => R) (defaultQuery : Q)
    (hDec : ComputableInPolyTime c.decodeQuery
      (encProd (encFinEnum Unit) encBits) (encSilentOption encQ))
    (hEncR : ComputableInPolyTime (fun p : Q × R => c.encodeReply p.1 p.2)
      (encProd encQ encR) encBits)
    {program : α → FunctionOracleComp Unit β}
    {typed : Caller → Q → StateT State (FunctionOracleComp External) R}
    {prepare : Caller → α} {initial : Caller → State} {growth : Caller → Q → ℕ}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare encCaller source)
    (htyped : IsOraclePPTOn (encProd encCaller (encProd encQ encState)) (encProd encR encState)
      fun p => typed p.1 p.2.1 p.2.2)
    (hinitial : ComputableInPolyTime initial encCaller encState)
    (hgrowth : PolyBounded (fun p : Caller × Q => (encProd encCaller encQ p).length)
      fun p => growth p.1 p.2)
    (hpreserve : ∀ a q state, ∀ result ∈ OracleComp.support (typed a q state),
      (encState result.2).length ≤ (encState state).length + growth a q) :
    IsOraclePPTOn encCaller (encProd output encState) (fun a =>
      (ProbOracleComp.simulateState (c.functionOracle (typed a))
        (program (prepare a))).run (initial a)) := by
  have hHandler := IsOraclePPTOn.functionOracle_state c defaultQuery hDec hEncR htyped
  obtain ⟨b, hb, hble⟩ := polyBounded_wordGrowth_of_decode (encCaller := encCaller) hDec hgrowth ()
  refine hprogram.run_interpret_preprocess_open_of_bounded_growth
    (operationEncoding := encFinEnum Unit)
    (growth := fun a w => match c.decodeQuery ((), w) with | some q => growth a q | none => 0)
    hprepare hHandler hinitial (fun _ _ => True) (fun _ => trivial)
    ⟨b, hb, fun ⟨a, w⟩ => hble (a, w)⟩
    fun a ⟨⟨⟩, w⟩ state _ result hresult => ?_
  unfold OracleCodec.functionOracle at hresult
  cases hd : c.decodeQuery ((), w) with
  | none =>
    simp only [hd] at hresult
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresult
    exact ⟨trivial, Nat.le_add_right _ _⟩
  | some q =>
    simp only [hd] at hresult
    rw [show (c.encodeReply q <$> typed a q) state =
        ((c.encodeReply q <$> typed a q)).run state from rfl,
      StateT.run_map] at hresult
    obtain ⟨raw, hraw, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
    exact ⟨trivial, hpreserve a q state raw hraw⟩

private theorem isPPTOn_run_codec_of_bounded_growth
    {Q R α β Caller State : Type}
    {source : α ↪ List Bool} {encCaller : Caller ↪ List Bool} {output : β ↪ List Bool}
    {encQ : Q ↪ List Bool} {encR : R ↪ List Bool} {encState : State ↪ List Bool}
    (c : OracleCodec Unit Q fun _ => R) (defaultQuery : Q)
    (hDec : ComputableInPolyTime c.decodeQuery
      (encProd (encFinEnum Unit) encBits) (encSilentOption encQ))
    (hEncR : ComputableInPolyTime (fun p : Q × R => c.encodeReply p.1 p.2)
      (encProd encQ encR) encBits)
    {program : α → FunctionOracleComp Unit β}
    {typed : Caller → Q → StateT State ProbComp R}
    {prepare : Caller → α} {initial : Caller → State} {growth : Caller → Q → ℕ}
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare encCaller source)
    (htyped : IsPPTOn (encProd encCaller (encProd encQ encState)) (encProd encR encState)
      fun p => typed p.1 p.2.1 p.2.2)
    (hinitial : ComputableInPolyTime initial encCaller encState)
    (hgrowth : PolyBounded (fun p : Caller × Q => (encProd encCaller encQ p).length)
      fun p => growth p.1 p.2)
    (hpreserve : ∀ a q state, ∀ result ∈ (ProbComp.eval (typed a q state)).support,
      (encState result.2).length ≤ (encState state).length + growth a q) :
    IsPPTOn encCaller (encProd output encState) (fun a =>
      ((program (prepare a)).runState (c.functionOracle (typed a))).run (initial a)) := by
  let lifted (a : Caller) (q : Q) : StateT State (FunctionOracleComp Empty) R :=
    fun st => ProbOracleComp.sample (typed a q st)
  have hOpen := isOraclePPTOn_run_codec_open_of_bounded_growth (External := Empty)
    c defaultQuery hDec hEncR hprogram hprepare (typed := lifted)
    htyped.isOraclePPTOn hinitial hgrowth fun a q state result hresult =>
      hpreserve a q state result ((ProbOracleComp.support_sample _).subset hresult)
  refine (hOpen.congr fun a _ _ _ => ?_).isPPTOn
  dsimp only [ProbOracleComp.simulateState, ProbOracleComp.runState]
  rw [ProbOracleComp.sample_run_interpret]
  congr 4
  funext ⟨⟨⟩, w⟩ st
  unfold OracleCodec.functionOracle
  cases c.decodeQuery ((), w) with
  | none => rfl
  | some q =>
    change (c.encodeReply q <$> lifted a q).run st =
      ProbOracleComp.sample ((c.encodeReply q <$> typed a q).run st)
    simp only [lifted, StateT.run_map, ProbOracleComp.sample_map]
    rfl

end ConfidentialityHelpers

/-! ## 2. Strict Oracle-PPT Witnesses for Multi-User Confidentiality Reductions -/

section ConfidentialityPolyTime

variable {u : ℕ}
variable {BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce AAD PT CT : Type}

/-- **Fixed-parameter strict oracle-PPT certificate for `indDollarToAE`**: embedding an
encryption-only `IND$-CPA` adversary as a two-channel `NonceCipher.AE` adversary preserves
`IsOraclePPTOn` under `sumElimCodec`. -/
theorem isOraclePPTOn_indDollarToAE
    {encPT : PT ↪ List Bool} {encAAD : AAD ↪ List Bool} {encCT : CT ↪ List Bool}
    {encNonce : Nonce ↪ List Bool}
    (cEnc : OracleCodec Unit (NonceCipher.EncQuery PT AAD Nonce) fun _ => Option CT)
    (cDec : OracleCodec Unit (NonceCipher.DecQuery CT AAD Nonce) fun _ => Option PT)
    (hDecEnc : ComputableInPolyTime cEnc.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (NonceCipher.encEncQuery encPT encAAD encNonce)))
    (hEncQEnc : ComputableInPolyTime cEnc.encodeQuery
      (NonceCipher.encEncQuery encPT encAAD encNonce)
      (encProd (encFinEnum Unit) encBits))
    (hEncREnc : ComputableInPolyTime (fun p => cEnc.encodeReply p.1 p.2)
      (encProd (NonceCipher.encEncQuery encPT encAAD encNonce) (encSilentOption encCT)) encBits)
    (replyCapEnc : NonceCipher.EncQuery PT AAD Nonce → ℕ)
    (decodeReplyEnc : NonceCipher.EncQuery PT AAD Nonce → List Bool → Option CT)
    (hCapEnc : ComputableInPolyTime replyCapEnc
      (NonceCipher.encEncQuery encPT encAAD encNonce) encUnary)
    (hDecREnc : ComputableInPolyTime
      (fun p : NonceCipher.EncQuery PT AAD Nonce × List Bool => decodeReplyEnc p.1 p.2)
      (encProd (NonceCipher.encEncQuery encPT encAAD encNonce) encBits) (encSilentOption encCT))
    (replyCapDec : NonceCipher.DecQuery CT AAD Nonce → ℕ)
    (decodeReplyDec : NonceCipher.DecQuery CT AAD Nonce → List Bool → Option PT)
    (AWord : FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      (sumElimCodec cEnc cDec).toWord (Sum.elim replyCapEnc replyCapDec)
        (sumElimDecodeReply decodeReplyEnc decodeReplyDec)
        (indDollarToAE (cEnc.adapt AWord)) := by
  let encQ := NonceCipher.encEncQuery encPT encAAD encNonce
  let cSum := sumElimCodec cEnc cDec
  let capSum := Sum.elim replyCapEnc replyCapDec
  let decSum := sumElimDecodeReply decodeReplyEnc decodeReplyDec
  have hQEnc : IsOraclePPTOn encQ (encSilentOption encCT)
      fun q => cSum.queryWord capSum decSum (Sum.inl q) := by
    have hEncSum : ComputableInPolyTime (fun q => cSum.encodeQuery (Sum.inl q))
        encQ (encProd (encFinEnum (Unit ⊕ Unit)) encBits) := by
      have h1 : ComputableInPolyTime (fun _ : NonceCipher.EncQuery PT AAD Nonce =>
          (Sum.inl () : Unit ⊕ Unit)) encQ (encFinEnum (Unit ⊕ Unit)) :=
        ComputableInPolyTime.const (Sum.inl ())
      exact (h1.prod hEncQEnc.snd').of_enc_eq fun q => by
        simp only [cSum, sumElimCodec]
    exact (IsOraclePPTOn.query_take_with hEncSum.fst' hEncSum.snd' hCapEnc).map_with hDecREnc
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall encUnit (encFinEnum Unit)) encBits
      fun pair => cEnc.functionOracle (m := FunctionOracleComp (Unit ⊕ Unit))
        (fun q => cSum.queryWord capSum decSum (Sum.inl q)) pair.2 := by
    have hDec : ComputableInPolyTime (fun p : Unit × (Unit × List Bool) => cEnc.decodeQuery p.2)
        (encStatelessHandlerCall encUnit (encFinEnum Unit)) (encSilentOption encQ) :=
      hDecEnc.comp (ComputableInPolyTime.snd _ _)
    have hNone : IsOraclePPTOn (Operation := Unit ⊕ Unit)
        (encStatelessHandlerCall encUnit (encFinEnum Unit)) encBits fun _ => pure [] := by
      realize_ppt
    have hSome : IsOraclePPTOn
        (encProd (encStatelessHandlerCall encUnit (encFinEnum Unit)) encQ) encBits
        fun r => cEnc.encodeReply r.2 <$> cSum.queryWord capSum decSum (Sum.inl r.2) :=
      (hQEnc.preprocess (ComputableInPolyTime.snd _ _)).map_with
        (hEncREnc.comp (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _)))
    refine (IsOraclePPTOn.optionElim hDec
      (onSome := fun _ q => cEnc.encodeReply q <$> cSum.queryWord capSum decSum (Sum.inl q))
      hNone hSome).of_eq fun ⟨_, req⟩ => ?_
    unfold OracleCodec.functionOracle
    cases cEnc.decodeQuery req <;> rfl
  refine (hA.isOraclePPTOn_simulate (operationEncoding := encFinEnum Unit)
    (handler := fun _ req => cEnc.functionOracle (m := FunctionOracleComp (Unit ⊕ Unit))
      (fun q => cSum.queryWord capSum decSum (Sum.inl q)) req)
    (.const ()) hHandler).congr fun _ _ _ _ => ?_
  refine congrArg (fun p => ProbOracleComp.runWith _ p _) ?_
  simp only [indDollarToAE, indDollarToAEHandler, OracleCodec.toWord, OracleCodec.adapt,
    ProbOracleComp.simulate_simulate, simulate_stateless_functionOracle,
    ProbOracleComp.simulate_query, cSum, capSum, decSum]
  congr 1
  funext req
  unfold OracleCodec.functionOracle
  cases cEnc.decodeQuery req with
  | none => rfl
  | some q =>
    exact ((ProbOracleComp.simulate_map (cSum.queryWord capSum decSum)
      (cEnc.encodeReply q) (ProbOracleComp.query (Sum.inl q))).trans
      (congrArg (cEnc.encodeReply q <$> ·)
        (ProbOracleComp.simulate_query (cSum.queryWord capSum decSum) (Sum.inl q)))).symm

private theorem computableInPolyTime_sframeAeadEncrypt
    {encAEADKey : AEADKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT) :
    ComputableInPolyTime
      (fun p : ((Fin u → AEADKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT =>
        S.baseAead.encrypt (p.1.1 p.2.user) p.2.pt p.2.aad
          (S.deriveNonce (p.1.2 p.2.user) p.2.ctr))
      (encProd (encProd (encFinFn u encAEADKey) (encFinFn u encSalt))
        (encMuEncQuery u encCTR encAAD encPT)) encCT := by
  let Dom := ((Fin u → AEADKey) × (Fin u → Salt)) × MuEncQuery u CTR AAD PT
  let encDom := encProd (encProd (encFinFn u encAEADKey) (encFinFn u encSalt))
    (encMuEncQuery u encCTR encAAD encPT)
  have hUser : ComputableInPolyTime (fun p : Dom => p.2.user) encDom (encFinEnum (Fin u)) := by
    realize_ppt [encDom]
  have hCtr : ComputableInPolyTime (fun p : Dom => p.2.ctr) encDom encCTR := by realize_ppt [encDom]
  have hK := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encAEADKey)
    (values := fun p : Dom => p.1.1) (by realize_ppt [encDom]) hUser
  have hS := ComputableInPolyTime.finFn_apply' (encIn := encDom)
    (indexEncoding := encFinEnum (Fin u)) (enc := encSalt)
    (values := fun p : Dom => p.1.2) (by realize_ppt [encDom]) hUser
  have hNonce := hDeriveNonce.comp (hS.prod hCtr)
  realize_ppt

private theorem polyBounded_muCpaState_growth {Caller : Type} {encCaller : Caller ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} :
    PolyBounded
      (fun p : Caller × MuEncQuery u CTR AAD PT =>
        (encProd encCaller (encMuEncQuery u encCTR encAAD encPT) p).length)
      fun p => 2 * (encProd (encFinEnum (Fin u)) encCTR (p.2.user, p.2.ctr)).length + 1 := by
  have hPair : ComputableInPolyTime
      (fun p : Caller × MuEncQuery u CTR AAD PT => (p.2.user, p.2.ctr))
      (encProd encCaller (encMuEncQuery u encCTR encAAD encPT))
      (encProd (encFinEnum (Fin u)) encCTR) := by realize_ppt
  have hLen := hPair.polyBounded_length
  growth_poly

private theorem isPPTOn_sframeMuRealRunWith [DecidableEq CTR]
    {Caller : Type} {encCaller : Caller ↪ List Bool}
    {encAEADKey : AEADKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT)
    (hValidMsg : ComputableInPolyTime S.validMsg encPT encBool)
    (cIn : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => Option CT)
    (defaultQ : MuEncQuery u CTR AAD PT)
    (hDecIn : ComputableInPolyTime cIn.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncRIn : ComputableInPolyTime (fun p => cIn.encodeReply p.1 p.2)
      (encMuCpaReply u encCTR encAAD encPT encCT) encBits)
    (AWord : Caller → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encCaller encBool AWord) :
    IsPPTOn
      (encProd encCaller (encProd (encFinFn u encAEADKey) (encFinFn u encSalt))) encBool
      fun p => sframeMuRealRunWith S p.2.1 p.2.2 (cIn.adapt (AWord p.1)) := by
  let encAll := encProd encCaller (encProd (encFinFn u encAEADKey) (encFinFn u encSalt))
  let encQ := encMuEncQuery u encCTR encAAD encPT
  let encSt := encMuCpaState u encCTR
  let encDom := encProd encAll (encProd encQ encSt)
  have hTyped : IsPPTOn encDom (encProd (encSilentOption encCT) encSt)
      fun x => sframeMuRealOracle S x.1.2.1 x.1.2.2 x.2.1 x.2.2 := by
    have hEnc := (computableInPolyTime_sframeAeadEncrypt S hDeriveNonce hEncrypt).comp
      (by realize_ppt [encDom, encAll] : ComputableInPolyTime
        (fun x : (Caller × (Fin u → AEADKey) × (Fin u → Salt)) ×
          (MuEncQuery u CTR AAD PT × MuCpaState u CTR) => (x.1.2, x.2.1))
        encDom (encProd (encProd (encFinFn u encAEADKey) (encFinFn u encSalt)) encQ))
    dsimp only [sframeMuRealOracle]
    realize_ppt [encDom, encQ, encSt]
  have hRun := isPPTOn_run_codec_of_bounded_growth cIn defaultQ hDecIn hEncRIn
    (typed := fun p q => sframeMuRealOracle S p.2.1 p.2.2 q)
    (growth := fun _ q => 2 * (encProd (encFinEnum (Fin u)) encCTR (q.user, q.ctr)).length + 1)
    hA (ComputableInPolyTime.fst encCaller _) hTyped (.const ⟨true, []⟩)
    (polyBounded_muCpaState_growth (encCaller := encAll))
    fun p q st res hres => by
      dsimp only [sframeMuRealOracle] at hres
      split_ifs at hres <;> supp_cases hres <;> enc_len [encSt, encMuCpaState_apply]
  refine (hRun.map (f := fun p => p.2.ok && p.1) (by realize_ppt [encSt])).congr fun p => ?_
  simp only [sframeMuRealRunWith, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_map,
    ProbOracleComp.runState, OracleCodec.interpret_adapt]
  rfl

/-- **Fixed-parameter strict oracle-PPT certificate for `sframeMuCpaToExtract`**: adapting an
`IsOraclePPTOn` `mu-IND$-CPA` adversary through `sframeMuCpaToExtract` yields an `IsOraclePPTOn`
`Extract` PRF adversary under any polynomial-time word codec. -/
theorem isOraclePPTOn_sframeMuCpaToExtract [DecidableEq CTR]
    {encBaseKey : BaseKey ↪ List Bool} {encExtLbl : ExtractLabel ↪ List Bool}
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encAEADKey : AEADKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hExtract : ComputableInPolyTime (fun p : BaseKey × ExtractLabel => S.extract p.1 p.2)
      (encProd encBaseKey encExtLbl) encPRK)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hToAeadKey : ComputableInPolyTime S.toAeadKey encKeyOut encAEADKey)
    (hToSalt : ComputableInPolyTime S.toSalt encKeyOut encSalt)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT)
    (hValidMsg : ComputableInPolyTime S.validMsg encPT encBool)
    {sampleBaseKey : ProbComp BaseKey} {samplePRK : ProbComp PRK}
    (hSampleBase : IsPPTOn encUnit encBaseKey fun _ => sampleBaseKey)
    (hSamplePRK : IsPPTOn encUnit encPRK fun _ => samplePRK)
    (j : Fin u)
    (cIn : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => Option CT)
    (defaultQ : MuEncQuery u CTR AAD PT)
    (hDecIn : ComputableInPolyTime cIn.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncRIn : ComputableInPolyTime (fun p => cIn.encodeReply p.1 p.2)
      (encMuCpaReply u encCTR encAAD encPT encCT) encBits)
    (cOut : OracleCodec Unit ExtractLabel fun _ => PRK)
    (replyCap : ExtractLabel → ℕ) (decodeReply : ExtractLabel → List Bool → PRK)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encExtLbl (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encExtLbl encUnary)
    (hDecOut : ComputableInPolyTime (fun p : ExtractLabel × List Bool => decodeReply p.1 p.2)
      (encProd encExtLbl encBits) encPRK)
    (AWord : FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (sframeMuCpaToExtract S sampleBaseKey samplePRK j (cIn.adapt AWord)) := by
  let encDom := encProd (encProd (encFinFn u encBaseKey) (encFinFn u encPRK)) encPRK
  have hRun := isPPTOn_sframeMuRealRunWith (Caller := Unit) S hDeriveNonce hEncrypt hValidMsg
    cIn defaultQ hDecIn hEncRIn (fun _ => AWord) hA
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
  have hK : ComputableInPolyTime
      (fun prks : Fin u → PRK => fun i => S.toAeadKey (S.expand (prks i) (S.keyLabel i)))
      (encFinFn u encPRK) (encFinFn u encAEADKey) :=
    ComputableInPolyTime.finFn fun i => by
      have hP := ComputableInPolyTime.finFn_apply encPRK i
      realize_ppt
  have hSa : ComputableInPolyTime
      (fun prks : Fin u → PRK => fun i => S.toSalt (S.expand (prks i) (S.saltLabel i)))
      (encFinFn u encPRK) (encFinFn u encSalt) :=
    ComputableInPolyTime.finFn fun i => by
      have hP := ComputableInPolyTime.finFn_apply encPRK i
      realize_ppt
  let mkKeys (p : ((Fin u → BaseKey) × (Fin u → PRK)) × PRK) :
      Unit × (Fin u → AEADKey) × (Fin u → Salt) :=
    let effPRKs : Fin u → PRK := fun i =>
      if i.val < j.val then p.1.2 i else if i = j then p.2 else S.extract (p.1.1 i) S.extractLabel
    ((), (fun i => S.toAeadKey (S.expand (effPRKs i) (S.keyLabel i))),
         (fun i => S.toSalt (S.expand (effPRKs i) (S.saltLabel i))))
  have hPrep : ComputableInPolyTime mkKeys encDom
      (encProd encUnit (encProd (encFinFn u encAEADKey) (encFinFn u encSalt))) :=
    (ComputableInPolyTime.const (encIn := encDom) ()).prod ((hK.prod hSa).comp hPRK)
  have hPair := (hSampleBase.replicateFin u).prod_indep (hSamplePRK.replicateFin u)
  have hQ := (IsOraclePPTOn.queryWord cOut hEncOut hCapOut hDecOut).preprocess
    (input := encProd (encFinFn u encBaseKey) (encFinFn u encPRK)) (.const S.extractLabel)
  have hRunO := (hRun.preprocess hPrep).isOraclePPTOn (Operation := Unit)
  refine (hPair.isOraclePPTOn.bind (hQ.bind_with
    (second := fun pair prkJ =>
      let keys := mkKeys (pair, prkJ)
      ProbOracleComp.sample (sframeMuRealRunWith S keys.2.1 keys.2.2 (cIn.adapt AWord)))
    hRunO)).of_eq fun _ => ?_
  simp only [sframeMuCpaToExtract, mkKeys, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_query, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc,
    pure_bind]

/-- **Fixed-parameter strict oracle-PPT certificate for `sframeMuCpaToExpand`**: adapting an
`IsOraclePPTOn` `mu-IND$-CPA` adversary through `sframeMuCpaToExpand` yields an `IsOraclePPTOn`
`Expand` PRF adversary under any polynomial-time word codec. -/
theorem isOraclePPTOn_sframeMuCpaToExpand [DecidableEq CTR]
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encAEADKey : AEADKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hToAeadKey : ComputableInPolyTime S.toAeadKey encKeyOut encAEADKey)
    (hToSalt : ComputableInPolyTime S.toSalt encKeyOut encSalt)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT)
    (hValidMsg : ComputableInPolyTime S.validMsg encPT encBool)
    {samplePRK : ProbComp PRK} {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hSamplePRK : IsPPTOn encUnit encPRK fun _ => samplePRK)
    (hSampleKey : IsPPTOn encUnit encAEADKey fun _ => sampleAeadKey)
    (hSampleSalt : IsPPTOn encUnit encSalt fun _ => sampleSalt)
    (j : Fin u)
    (cIn : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => Option CT)
    (defaultQ : MuEncQuery u CTR AAD PT)
    (hDecIn : ComputableInPolyTime cIn.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncRIn : ComputableInPolyTime (fun p => cIn.encodeReply p.1 p.2)
      (encMuCpaReply u encCTR encAAD encPT encCT) encBits)
    (cOut : OracleCodec Unit ExpandLabel fun _ => KeyOut)
    (replyCap : ExpandLabel → ℕ) (decodeReply : ExpandLabel → List Bool → KeyOut)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encExpLbl (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encExpLbl encUnary)
    (hDecOut : ComputableInPolyTime (fun p : ExpandLabel × List Bool => decodeReply p.1 p.2)
      (encProd encExpLbl encBits) encKeyOut)
    (AWord : FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (sframeMuCpaToExpand S samplePRK sampleAeadKey sampleSalt j (cIn.adapt AWord)) := by
  let Dom := (((Fin u → PRK) × (Fin u → AEADKey) × (Fin u → Salt)) × KeyOut) × KeyOut
  let encTuple := encProd (encFinFn u encPRK) (encProd (encFinFn u encAEADKey) (encFinFn u encSalt))
  let encDom := encProd (encProd encTuple encKeyOut) encKeyOut
  have hRun := isPPTOn_sframeMuRealRunWith (Caller := Unit) S hDeriveNonce hEncrypt hValidMsg
    cIn defaultQ hDecIn hEncRIn (fun _ => AWord) hA
  have hP (i : Fin u) : ComputableInPolyTime (fun p : Dom => p.1.1.1 i) encDom encPRK :=
    (ComputableInPolyTime.finFn_apply encPRK i).comp (by realize_ppt [encDom, encTuple])
  let mkKeys (p : Dom) : Unit × (Fin u → AEADKey) × (Fin u → Salt) :=
    ((),
     (fun i => if i.val < j.val then p.1.1.2.1 i else if i = j then S.toAeadKey p.1.2
        else S.toAeadKey (S.expand (p.1.1.1 i) (S.keyLabel i))),
     (fun i => if i.val < j.val then p.1.1.2.2 i else if i = j then S.toSalt p.2
        else S.toSalt (S.expand (p.1.1.1 i) (S.saltLabel i))))
  have hK : ComputableInPolyTime (fun p => (mkKeys p).2.1) encDom (encFinFn u encAEADKey) :=
    computableInPolyTime_finFn_hybrid j
      (fun i _ => (ComputableInPolyTime.finFn_apply encAEADKey i).comp
        (by realize_ppt [encDom, encTuple]))
      (by realize_ppt [encDom]) (fun i _ _ => by have := hP i; realize_ppt [encDom])
  have hSa : ComputableInPolyTime (fun p => (mkKeys p).2.2) encDom (encFinFn u encSalt) :=
    computableInPolyTime_finFn_hybrid j
      (fun i _ => (ComputableInPolyTime.finFn_apply encSalt i).comp
        (by realize_ppt [encDom, encTuple]))
      (by realize_ppt [encDom]) (fun i _ _ => by have := hP i; realize_ppt [encDom])
  have hSampleTuple := (hSamplePRK.replicateFin u).prod_indep
    ((hSampleKey.replicateFin u).prod_indep (hSampleSalt.replicateFin u))
  have hQ := IsOraclePPTOn.queryWord cOut hEncOut hCapOut hDecOut
  have hRunO := (hRun.preprocess ((ComputableInPolyTime.const ()).prod (hK.prod hSa))).isOraclePPTOn
    (Operation := Unit)
  have hStep2 := (hQ.preprocess (input := encProd encTuple encKeyOut)
    (.const (S.saltLabel j))).bind_with (second := fun p sOut =>
      let keys := mkKeys (p, sOut)
      ProbOracleComp.sample (sframeMuRealRunWith S keys.2.1 keys.2.2 (cIn.adapt AWord))) hRunO
  have hStep1 := (hQ.preprocess (input := encTuple) (.const (S.keyLabel j))).bind_with
    (second := fun t kOut => do
      let sOut ← cOut.queryWord replyCap decodeReply (S.saltLabel j)
      let keys := mkKeys ((t, kOut), sOut)
      ProbOracleComp.sample (sframeMuRealRunWith S keys.2.1 keys.2.2 (cIn.adapt AWord))) hStep2
  refine (hSampleTuple.isOraclePPTOn.bind hStep1).of_eq fun _ => by
    simp only [sframeMuCpaToExpand, mkKeys, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
      OracleCodec.toWord_query, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc,
      pure_bind]

private theorem isOraclePPTOn_sframeMuCpaBaseHandler [DecidableEq CTR]
    {Caller : Type} {encCaller : Caller ↪ List Bool}
    {encAEADKey : AEADKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT)
    (hValidMsg : ComputableInPolyTime S.validMsg encPT encBool)
    {sampleCt : PT → ProbComp CT} (hSampleCt : IsPPTOn encPT encCT sampleCt) (j : Fin u)
    (cOut : OracleCodec Unit (NonceCipher.EncQuery PT AAD Nonce) fun _ => Option CT)
    (replyCap : NonceCipher.EncQuery PT AAD Nonce → ℕ)
    (decodeReply : NonceCipher.EncQuery PT AAD Nonce → List Bool → Option CT)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery
      (NonceCipher.encEncQuery encPT encAAD encNonce) (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap
      (NonceCipher.encEncQuery encPT encAAD encNonce) encUnary)
    (hDecOut : ComputableInPolyTime
      (fun p : NonceCipher.EncQuery PT AAD Nonce × List Bool => decodeReply p.1 p.2)
      (encProd (NonceCipher.encEncQuery encPT encAAD encNonce) encBits) (encSilentOption encCT)) :
    IsOraclePPTOn
      (encProd (encProd encCaller (encProd (encFinFn u encAEADKey) (encFinFn u encSalt)))
        (encProd (encMuEncQuery u encCTR encAAD encPT) (encMuCpaState u encCTR)))
      (encProd (encSilentOption encCT) (encMuCpaState u encCTR))
      fun x => cOut.toWord replyCap decodeReply
        (sframeMuCpaBaseHandler S x.1.2.1 x.1.2.2 sampleCt j x.2.1 x.2.2) := by
  let Dom := (Caller × (Fin u → AEADKey) × (Fin u → Salt)) ×
    (MuEncQuery u CTR AAD PT × MuCpaState u CTR)
  let encAll := encProd encCaller (encProd (encFinFn u encAEADKey) (encFinFn u encSalt))
  let encQ := encMuEncQuery u encCTR encAAD encPT
  let encSt := encMuCpaState u encCTR
  let encDom := encProd encAll (encProd encQ encSt)
  have hBrLt : IsOraclePPTOn encDom (encProd (encSilentOption encCT) encSt)
      fun x => (fun ct => (some ct, ⟨true, (x.2.1.user, x.2.1.ctr) :: x.2.2.seen⟩)) <$>
        ProbOracleComp.sample (sampleCt x.2.1.pt) :=
    ((hSampleCt.preprocess (by realize_ppt [encDom, encQ])).isOraclePPTOn
      (Operation := Unit)).map_with (by realize_ppt [encDom, encQ, encSt])
  have hEncQArg : ComputableInPolyTime
      (fun x : Dom => (⟨x.2.1.pt, x.2.1.aad, S.deriveNonce (x.1.2.2 j) x.2.1.ctr⟩ :
        NonceCipher.EncQuery PT AAD Nonce))
      encDom (NonceCipher.encEncQuery encPT encAAD encNonce) :=
    NonceCipher.encEncQuery_mk_polyTime encPT encAAD encNonce
      (by realize_ppt [encDom, encQ]) (by realize_ppt [encDom, encQ])
      (hDeriveNonce.comp
        (((ComputableInPolyTime.finFn_apply encSalt j).comp (by realize_ppt [encDom, encAll])).prod
          (by realize_ppt [encDom, encQ])))
  have hBrEq : IsOraclePPTOn encDom (encProd (encSilentOption encCT) encSt)
      fun x => (fun ctOpt => (ctOpt, ⟨true, (x.2.1.user, x.2.1.ctr) :: x.2.2.seen⟩)) <$>
        cOut.queryWord replyCap decodeReply
          ⟨x.2.1.pt, x.2.1.aad, S.deriveNonce (x.1.2.2 j) x.2.1.ctr⟩ :=
    ((IsOraclePPTOn.queryWord cOut hEncOut hCapOut hDecOut).preprocess hEncQArg).map_with
      (by realize_ppt [encDom, encQ, encSt])
  have hEnc := (computableInPolyTime_sframeAeadEncrypt S hDeriveNonce hEncrypt).comp
    (by realize_ppt [encDom, encAll] : ComputableInPolyTime (fun x : Dom => (x.1.2, x.2.1))
      encDom (encProd (encProd (encFinFn u encAEADKey) (encFinFn u encSalt)) encQ))
  refine (IsOraclePPTOn.cond
    (condition := fun x : Dom =>
      x.2.2.ok && S.validMsg x.2.1.pt && decide ((x.2.1.user, x.2.1.ctr) ∉ x.2.2.seen))
    (by realize_ppt [encDom, encQ, encSt])
    (IsOraclePPTOn.cond
      (ComputableInPolyTime.unary_lt'
        (ComputableInPolyTime.finVal (g := fun x : Dom => x.2.1.user)
          (by realize_ppt [encDom, encQ])) (.const j.val)) hBrLt
      (IsOraclePPTOn.cond (condition := fun x : Dom => decide (x.2.1.user = j))
        (by realize_ppt [encDom, encQ]) hBrEq
        (no := fun x : Dom => pure (some (S.baseAead.encrypt (x.1.2.1 x.2.1.user) x.2.1.pt
          x.2.1.aad (S.deriveNonce (x.1.2.2 x.2.1.user) x.2.1.ctr)),
          ⟨true, (x.2.1.user, x.2.1.ctr) :: x.2.2.seen⟩))
        (by realize_ppt [encDom, encQ, encSt])))
    (no := fun x : Dom => pure (none, ⟨false, x.2.2.seen⟩))
    (by realize_ppt [encDom, encSt])).of_eq fun ⟨p, q, st⟩ => ?_
  dsimp only [sframeMuCpaBaseHandler]
  by_cases hok : st.ok && S.validMsg q.pt && decide ((q.user, q.ctr) ∉ st.seen)
  · simp only [hok, ↓reduceIte]
    by_cases hlt : q.user.val < j.val
    · simp only [hlt, decide_true, ↓reduceIte, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
        OracleCodec.toWord_pure, map_eq_bind_pure_comp, Function.comp_def]
    · by_cases heq : q.user = j
      · subst heq
        simp only [Nat.lt_irrefl, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
          OracleCodec.toWord_bind, OracleCodec.toWord_query, OracleCodec.toWord_pure,
          map_eq_bind_pure_comp, Function.comp_def]
      · simp only [hlt, heq, decide_false, Bool.false_eq_true, ↓reduceIte,
          OracleCodec.toWord_pure]
  · simp only [hok, Bool.false_eq_true, ↓reduceIte, OracleCodec.toWord_pure]

private theorem isOraclePPTOn_sframeMuCpaToBaseAead_param [DecidableEq CTR]
    {Caller : Type} {encCaller : Caller ↪ List Bool}
    {encAEADKey : AEADKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT)
    (hValidMsg : ComputableInPolyTime S.validMsg encPT encBool)
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt} {sampleCt : PT → ProbComp CT}
    (hSampleKey : IsPPTOn encUnit encAEADKey fun _ => sampleAeadKey)
    (hSampleSalt : IsPPTOn encUnit encSalt fun _ => sampleSalt)
    (hSampleCt : IsPPTOn encPT encCT sampleCt)
    (j : Fin u)
    (cIn : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => Option CT)
    (defaultQ : MuEncQuery u CTR AAD PT)
    (hDecIn : ComputableInPolyTime cIn.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncRIn : ComputableInPolyTime (fun p => cIn.encodeReply p.1 p.2)
      (encMuCpaReply u encCTR encAAD encPT encCT) encBits)
    (cOut : OracleCodec Unit (NonceCipher.EncQuery PT AAD Nonce) fun _ => Option CT)
    (replyCap : NonceCipher.EncQuery PT AAD Nonce → ℕ)
    (decodeReply : NonceCipher.EncQuery PT AAD Nonce → List Bool → Option CT)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery
      (NonceCipher.encEncQuery encPT encAAD encNonce) (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap
      (NonceCipher.encEncQuery encPT encAAD encNonce) encUnary)
    (hDecOut : ComputableInPolyTime
      (fun p : NonceCipher.EncQuery PT AAD Nonce × List Bool => decodeReply p.1 p.2)
      (encProd (NonceCipher.encEncQuery encPT encAAD encNonce) encBits) (encSilentOption encCT))
    (AWord : Caller → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encCaller encBool AWord) :
    IsOraclePPTOn encCaller encBool fun a =>
      cOut.toWord replyCap decodeReply
        (sframeMuCpaToBaseAead S sampleAeadKey sampleSalt sampleCt j (cIn.adapt (AWord a))) := by
  let encAll := encProd encCaller (encProd (encFinFn u encAEADKey) (encFinFn u encSalt))
  let encSt := encMuCpaState u encCTR
  have hTyped := isOraclePPTOn_sframeMuCpaBaseHandler (Caller := Caller) (encCaller := encCaller)
    S hDeriveNonce hEncrypt hValidMsg hSampleCt j cOut replyCap decodeReply hEncOut hCapOut hDecOut
  have hRun := isOraclePPTOn_run_codec_open_of_bounded_growth cIn defaultQ hDecIn hEncRIn
    (typed := fun p q st => cOut.toWord replyCap decodeReply
      (sframeMuCpaBaseHandler S p.2.1 p.2.2 sampleCt j q st))
    (growth := fun _ q => 2 * (encProd (encFinEnum (Fin u)) encCTR (q.user, q.ctr)).length + 1)
    hA (ComputableInPolyTime.fst encCaller _) hTyped (.const (⟨true, []⟩ : MuCpaState u CTR))
    (polyBounded_muCpaState_growth (encCaller := encAll))
    fun p q st res hres => by
      dsimp only [sframeMuCpaBaseHandler] at hres
      split_ifs at hres <;>
        simp only [OracleCodec.toWord_bind, OracleCodec.toWord_sample, OracleCodec.toWord_query,
          OracleCodec.toWord_pure] at hres <;>
        supp_cases hres <;>
        enc_len [encSt, encMuCpaState_apply]
  have hSetup :=
    (((hSampleKey.replicateFin u).prod_indep (hSampleSalt.replicateFin u)).preprocess
      (input := encCaller) (.const ())).map_with (f := fun a p => (a, p))
      (ComputableInPolyTime.id' (encIn := encAll))
  have hBody := hRun.map (output := encBool) (f := fun p => p.2.ok && p.1) (by realize_ppt)
  refine (hSetup.isOraclePPTOn.bind hBody).of_eq fun a => ?_
  simp only [sframeMuCpaToBaseAead, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
    OracleCodec.toWord_pure, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
    bind_assoc, pure_bind, map_eq_bind_pure_comp, Function.comp_def]
  refine congrArg (ProbOracleComp.sample _ >>= ·) (funext fun aeadKeys => ?_)
  refine congrArg (ProbOracleComp.sample _ >>= ·) (funext fun salts => ?_)
  rw [OracleCodec.toWord, ProbOracleComp.simulate_simulateState]
  dsimp only [ProbOracleComp.simulateState]
  rw [OracleCodec.interpret_adapt]
  rfl

/-- **Fixed-parameter strict oracle-PPT certificate for `sframeMuCpaToBaseAead`**: adapting an
`IsOraclePPTOn` `mu-IND$-CPA` adversary through `sframeMuCpaToBaseAead` yields an `IsOraclePPTOn`
single-user base-AEAD `IND$-CPA` adversary under any polynomial-time word codec. -/
theorem isOraclePPTOn_sframeMuCpaToBaseAead [DecidableEq CTR]
    {encAEADKey : AEADKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameAeadScheme u BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT)
    (hValidMsg : ComputableInPolyTime S.validMsg encPT encBool)
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt} {sampleCt : PT → ProbComp CT}
    (hSampleKey : IsPPTOn encUnit encAEADKey fun _ => sampleAeadKey)
    (hSampleSalt : IsPPTOn encUnit encSalt fun _ => sampleSalt)
    (hSampleCt : IsPPTOn encPT encCT sampleCt)
    (j : Fin u)
    (cIn : OracleCodec Unit (MuEncQuery u CTR AAD PT) fun _ => Option CT)
    (defaultQ : MuEncQuery u CTR AAD PT)
    (hDecIn : ComputableInPolyTime cIn.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery u encCTR encAAD encPT)))
    (hEncRIn : ComputableInPolyTime (fun p => cIn.encodeReply p.1 p.2)
      (encMuCpaReply u encCTR encAAD encPT encCT) encBits)
    (cOut : OracleCodec Unit (NonceCipher.EncQuery PT AAD Nonce) fun _ => Option CT)
    (replyCap : NonceCipher.EncQuery PT AAD Nonce → ℕ)
    (decodeReply : NonceCipher.EncQuery PT AAD Nonce → List Bool → Option CT)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery
      (NonceCipher.encEncQuery encPT encAAD encNonce) (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap
      (NonceCipher.encEncQuery encPT encAAD encNonce) encUnary)
    (hDecOut : ComputableInPolyTime
      (fun p : NonceCipher.EncQuery PT AAD Nonce × List Bool => decodeReply p.1 p.2)
      (encProd (NonceCipher.encEncQuery encPT encAAD encNonce) encBits) (encSilentOption encCT))
    (AWord : FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encUnit encBool fun _ => AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (sframeMuCpaToBaseAead S sampleAeadKey sampleSalt sampleCt j (cIn.adapt AWord)) :=
  isOraclePPTOn_sframeMuCpaToBaseAead_param (Caller := Unit) S hDeriveNonce hEncrypt hValidMsg
    hSampleKey hSampleSalt hSampleCt j cIn defaultQ hDecIn hEncRIn cOut replyCap decodeReply
    hEncOut hCapOut hDecOut (fun _ => AWord) hA

end ConfidentialityPolyTime

/-! ## 3. Strict Oracle-PPT Witnesses for Epoch-Ratchet Forward-Secrecy Reductions -/

section ForwardSecrecyPolyTime

variable {E : ℕ}
variable {BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce AAD PT CT : Type}

private theorem computableInPolyTime_ratchetStep
    {encBaseKey : BaseKey ↪ List Bool} {encExtLbl : ExtractLabel ↪ List Bool}
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool}
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hExtract : ComputableInPolyTime (fun p : BaseKey × ExtractLabel => S.aead.extract p.1 p.2)
      (encProd encBaseKey encExtLbl) encPRK)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.aead.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hToNext : ComputableInPolyTime S.toNextBaseKey encKeyOut encBaseKey) :
    ComputableInPolyTime (ratchetStep S) encBaseKey encBaseKey := by
  change ComputableInPolyTime (fun bk => S.toNextBaseKey (S.aead.expand
    (S.aead.extract bk S.aead.extractLabel) S.ratchetLabel)) encBaseKey encBaseKey
  realize_ppt

private theorem computableInPolyTime_epochAeadKey
    {encBaseKey : BaseKey ↪ List Bool} {encExtLbl : ExtractLabel ↪ List Bool}
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encAEADKey : AEADKey ↪ List Bool}
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hExtract : ComputableInPolyTime (fun p : BaseKey × ExtractLabel => S.aead.extract p.1 p.2)
      (encProd encBaseKey encExtLbl) encPRK)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.aead.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hToAeadKey : ComputableInPolyTime S.aead.toAeadKey encKeyOut encAEADKey)
    (i : Fin E) :
    ComputableInPolyTime (epochAeadKey S i) encBaseKey encAEADKey := by
  change ComputableInPolyTime (fun bk => S.aead.toAeadKey (S.aead.expand
    (S.aead.extract bk S.aead.extractLabel) (S.aead.keyLabel i))) encBaseKey encAEADKey
  realize_ppt

private theorem computableInPolyTime_epochSalt
    {encBaseKey : BaseKey ↪ List Bool} {encExtLbl : ExtractLabel ↪ List Bool}
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encSalt : Salt ↪ List Bool}
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hExtract : ComputableInPolyTime (fun p : BaseKey × ExtractLabel => S.aead.extract p.1 p.2)
      (encProd encBaseKey encExtLbl) encPRK)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.aead.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hToSalt : ComputableInPolyTime S.aead.toSalt encKeyOut encSalt)
    (i : Fin E) :
    ComputableInPolyTime (epochSalt S i) encBaseKey encSalt := by
  change ComputableInPolyTime (fun bk => S.aead.toSalt (S.aead.expand
    (S.aead.extract bk S.aead.extractLabel) (S.aead.saltLabel i))) encBaseKey encSalt
  realize_ppt

private theorem computableInPolyTime_ratchetHybridState {Dom : Type} {encDom : Dom ↪ List Bool}
    {encBaseKey : BaseKey ↪ List Bool} {encExtLbl : ExtractLabel ↪ List Bool}
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encAEADKey : AEADKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool}
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hExtract : ComputableInPolyTime (fun p : BaseKey × ExtractLabel => S.aead.extract p.1 p.2)
      (encProd encBaseKey encExtLbl) encPRK)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.aead.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hToAeadKey : ComputableInPolyTime S.aead.toAeadKey encKeyOut encAEADKey)
    (hToSalt : ComputableInPolyTime S.aead.toSalt encKeyOut encSalt)
    (hToNext : ComputableInPolyTime S.toNextBaseKey encKeyOut encBaseKey)
    (j : Fin E)
    {prevK : Dom → Fin E → AEADKey} {prevSa : Dom → Fin E → Salt}
    {curK : Dom → AEADKey} {curSa : Dom → Salt} {nextB : Dom → BaseKey}
    (hPrevK : ComputableInPolyTime prevK encDom (encFinFn E encAEADKey))
    (hPrevSa : ComputableInPolyTime prevSa encDom (encFinFn E encSalt))
    (hCurK : ComputableInPolyTime curK encDom encAEADKey)
    (hCurSa : ComputableInPolyTime curSa encDom encSalt)
    (hNext : ComputableInPolyTime nextB encDom encBaseKey) :
    ComputableInPolyTime
      (fun p : Dom =>
        (ratchetFrom S (j.val + 1) (nextB p) E,
         (fun i : Fin E => if i.val < j.val then prevK p i else if i = j then curK p
            else epochAeadKey S i (ratchetFrom S (j.val + 1) (nextB p) i.val)),
         (fun i : Fin E => if i.val < j.val then prevSa p i else if i = j then curSa p
            else epochSalt S i (ratchetFrom S (j.val + 1) (nextB p) i.val))))
      encDom (encProd encBaseKey (encProd (encFinFn E encAEADKey) (encFinFn E encSalt))) := by
  have hStep := computableInPolyTime_ratchetStep S hExtract hExpand hToNext
  have hFinBase := (computableInPolyTime_iterate hStep (E - (j.val + 1))).comp hNext
  have hK := computableInPolyTime_finFn_hybrid j
    (fun i _ => (ComputableInPolyTime.finFn_apply encAEADKey i).comp hPrevK) hCurK
    (fun i _ _ => (computableInPolyTime_epochAeadKey S hExtract hExpand hToAeadKey i).comp
      ((computableInPolyTime_iterate hStep (i.val - (j.val + 1))).comp hNext))
  have hSa := computableInPolyTime_finFn_hybrid j
    (fun i _ => (ComputableInPolyTime.finFn_apply encSalt i).comp hPrevSa) hCurSa
    (fun i _ _ => (computableInPolyTime_epochSalt S hExtract hExpand hToSalt i).comp
      ((computableInPolyTime_iterate hStep (i.val - (j.val + 1))).comp hNext))
  dsimp only [ratchetFrom, Function.comp_def] at hFinBase hK hSa ⊢
  realize_ppt

/-- **Fixed-parameter strict oracle-PPT certificate for `sframeRatchetToExtract`**: adapting an
`IsOraclePPTOn` forward-secrecy adversary (receiving the compromised post-ratchet base key) through
`sframeRatchetToExtract` yields an `IsOraclePPTOn` `Extract` PRF adversary. -/
theorem isOraclePPTOn_sframeRatchetToExtract [DecidableEq CTR]
    {encBaseKey : BaseKey ↪ List Bool} {encExtLbl : ExtractLabel ↪ List Bool}
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encAEADKey : AEADKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hExtract : ComputableInPolyTime (fun p : BaseKey × ExtractLabel => S.aead.extract p.1 p.2)
      (encProd encBaseKey encExtLbl) encPRK)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.aead.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hToAeadKey : ComputableInPolyTime S.aead.toAeadKey encKeyOut encAEADKey)
    (hToSalt : ComputableInPolyTime S.aead.toSalt encKeyOut encSalt)
    (hToNext : ComputableInPolyTime S.toNextBaseKey encKeyOut encBaseKey)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.aead.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.aead.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT)
    (hValidMsg : ComputableInPolyTime S.aead.validMsg encPT encBool)
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hSampleKey : IsPPTOn encUnit encAEADKey fun _ => sampleAeadKey)
    (hSampleSalt : IsPPTOn encUnit encSalt fun _ => sampleSalt)
    (j : Fin E)
    (cIn : OracleCodec Unit (MuEncQuery E CTR AAD PT) fun _ => Option CT)
    (defaultQ : MuEncQuery E CTR AAD PT)
    (hDecIn : ComputableInPolyTime cIn.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery E encCTR encAAD encPT)))
    (hEncRIn : ComputableInPolyTime (fun p => cIn.encodeReply p.1 p.2)
      (encMuCpaReply E encCTR encAAD encPT encCT) encBits)
    (cOut : OracleCodec Unit ExtractLabel fun _ => PRK)
    (replyCap : ExtractLabel → ℕ) (decodeReply : ExtractLabel → List Bool → PRK)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encExtLbl (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encExtLbl encUnary)
    (hDecOut : ComputableInPolyTime (fun p : ExtractLabel × List Bool => decodeReply p.1 p.2)
      (encProd encExtLbl encBits) encPRK)
    (AWord : BaseKey → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encBaseKey encBool AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (sframeRatchetToExtract S sampleAeadKey sampleSalt j (fun bk => cIn.adapt (AWord bk))) := by
  have hRun := isPPTOn_sframeMuRealRunWith (Caller := BaseKey) S.aead hDeriveNonce hEncrypt
    hValidMsg cIn defaultQ hDecIn hEncRIn AWord hA
  let encDom := encProd (encProd (encFinFn E encAEADKey) (encFinFn E encSalt)) encPRK
  have hPrep := computableInPolyTime_ratchetHybridState (encDom := encDom) S hExtract hExpand
    hToAeadKey hToSalt hToNext j
    (prevK := fun p => p.1.1) (prevSa := fun p => p.1.2)
    (curK := fun p => S.aead.toAeadKey (S.aead.expand p.2 (S.aead.keyLabel j)))
    (curSa := fun p => S.aead.toSalt (S.aead.expand p.2 (S.aead.saltLabel j)))
    (nextB := fun p => S.toNextBaseKey (S.aead.expand p.2 S.ratchetLabel))
    (by realize_ppt [encDom]) (by realize_ppt [encDom]) (by realize_ppt [encDom])
    (by realize_ppt [encDom]) (by realize_ppt [encDom])
  have hPair := (hSampleKey.replicateFin E).prod_indep (hSampleSalt.replicateFin E)
  have hQ := (IsOraclePPTOn.queryWord cOut hEncOut hCapOut hDecOut).preprocess
    (input := encProd (encFinFn E encAEADKey) (encFinFn E encSalt)) (.const S.aead.extractLabel)
  have hRunO := (hRun.preprocess hPrep).isOraclePPTOn (Operation := Unit)
  refine (hPair.isOraclePPTOn.bind (hQ.bind_with (second := fun pair prkJ =>
    let nextBase := S.toNextBaseKey (S.aead.expand prkJ S.ratchetLabel)
    ProbOracleComp.sample (sframeMuRealRunWith S.aead
      (fun i => if i.val < j.val then pair.1 i
        else if i = j then S.aead.toAeadKey (S.aead.expand prkJ (S.aead.keyLabel j))
        else epochAeadKey S i (ratchetFrom S (j.val + 1) nextBase i.val))
      (fun i => if i.val < j.val then pair.2 i
        else if i = j then S.aead.toSalt (S.aead.expand prkJ (S.aead.saltLabel j))
        else epochSalt S i (ratchetFrom S (j.val + 1) nextBase i.val))
      (cIn.adapt (AWord (ratchetFrom S (j.val + 1) nextBase E))))) hRunO)).of_eq fun _ => by
    simp only [sframeRatchetToExtract, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
      OracleCodec.toWord_query, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc,
      pure_bind]

/-- **Fixed-parameter strict oracle-PPT certificate for `sframeRatchetToExpand`**: adapting an
`IsOraclePPTOn` forward-secrecy adversary through `sframeRatchetToExpand` yields an `IsOraclePPTOn`
`Expand` PRF adversary making `3` queries (`keyLabel j`, `saltLabel j`, `ratchetLabel`). -/
theorem isOraclePPTOn_sframeRatchetToExpand [DecidableEq CTR]
    {encBaseKey : BaseKey ↪ List Bool} {encExtLbl : ExtractLabel ↪ List Bool}
    {encPRK : PRK ↪ List Bool} {encExpLbl : ExpandLabel ↪ List Bool}
    {encKeyOut : KeyOut ↪ List Bool} {encAEADKey : AEADKey ↪ List Bool}
    {encSalt : Salt ↪ List Bool} {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hExtract : ComputableInPolyTime (fun p : BaseKey × ExtractLabel => S.aead.extract p.1 p.2)
      (encProd encBaseKey encExtLbl) encPRK)
    (hExpand : ComputableInPolyTime (fun p : PRK × ExpandLabel => S.aead.expand p.1 p.2)
      (encProd encPRK encExpLbl) encKeyOut)
    (hToAeadKey : ComputableInPolyTime S.aead.toAeadKey encKeyOut encAEADKey)
    (hToSalt : ComputableInPolyTime S.aead.toSalt encKeyOut encSalt)
    (hToNext : ComputableInPolyTime S.toNextBaseKey encKeyOut encBaseKey)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.aead.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.aead.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT)
    (hValidMsg : ComputableInPolyTime S.aead.validMsg encPT encBool)
    {sampleAeadKey : ProbComp AEADKey} {sampleSalt : ProbComp Salt}
    (hSampleKey : IsPPTOn encUnit encAEADKey fun _ => sampleAeadKey)
    (hSampleSalt : IsPPTOn encUnit encSalt fun _ => sampleSalt)
    (j : Fin E)
    (cIn : OracleCodec Unit (MuEncQuery E CTR AAD PT) fun _ => Option CT)
    (defaultQ : MuEncQuery E CTR AAD PT)
    (hDecIn : ComputableInPolyTime cIn.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery E encCTR encAAD encPT)))
    (hEncRIn : ComputableInPolyTime (fun p => cIn.encodeReply p.1 p.2)
      (encMuCpaReply E encCTR encAAD encPT encCT) encBits)
    (cOut : OracleCodec Unit ExpandLabel fun _ => KeyOut)
    (replyCap : ExpandLabel → ℕ) (decodeReply : ExpandLabel → List Bool → KeyOut)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery encExpLbl (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap encExpLbl encUnary)
    (hDecOut : ComputableInPolyTime (fun p : ExpandLabel × List Bool => decodeReply p.1 p.2)
      (encProd encExpLbl encBits) encKeyOut)
    (AWord : BaseKey → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encBaseKey encBool AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (sframeRatchetToExpand S sampleAeadKey sampleSalt j (fun bk => cIn.adapt (AWord bk))) := by
  have hRun := isPPTOn_sframeMuRealRunWith (Caller := BaseKey) S.aead hDeriveNonce hEncrypt
    hValidMsg cIn defaultQ hDecIn hEncRIn AWord hA
  let encPair := encProd (encFinFn E encAEADKey) (encFinFn E encSalt)
  let encDom := encProd (encProd (encProd encPair encKeyOut) encKeyOut) encKeyOut
  have hPrep := computableInPolyTime_ratchetHybridState (encDom := encDom) S hExtract hExpand
    hToAeadKey hToSalt hToNext j
    (prevK := fun p => p.1.1.1.1) (prevSa := fun p => p.1.1.1.2)
    (curK := fun p => S.aead.toAeadKey p.1.1.2) (curSa := fun p => S.aead.toSalt p.1.2)
    (nextB := fun p => S.toNextBaseKey p.2)
    (by realize_ppt [encDom, encPair]) (by realize_ppt [encDom, encPair])
    (by realize_ppt [encDom]) (by realize_ppt [encDom]) (by realize_ppt [encDom])
  have hSamplePair := (hSampleKey.replicateFin E).prod_indep (hSampleSalt.replicateFin E)
  have hQ := IsOraclePPTOn.queryWord cOut hEncOut hCapOut hDecOut
  let mkState (p : ((((Fin E → AEADKey) × (Fin E → Salt)) × KeyOut) × KeyOut) × KeyOut) :
      BaseKey × (Fin E → AEADKey) × (Fin E → Salt) :=
    let nextBase := S.toNextBaseKey p.2
    (ratchetFrom S (j.val + 1) nextBase E,
     (fun i => if i.val < j.val then p.1.1.1.1 i else if i = j then S.aead.toAeadKey p.1.1.2
        else epochAeadKey S i (ratchetFrom S (j.val + 1) nextBase i.val)),
     (fun i => if i.val < j.val then p.1.1.1.2 i else if i = j then S.aead.toSalt p.1.2
        else epochSalt S i (ratchetFrom S (j.val + 1) nextBase i.val)))
  have hRunO := (hRun.preprocess hPrep).isOraclePPTOn (Operation := Unit)
  have hS3 := (hQ.preprocess (input := encProd (encProd encPair encKeyOut) encKeyOut)
    (.const S.ratchetLabel)).bind_with (second := fun p rOut =>
      let st := mkState (p, rOut)
      ProbOracleComp.sample (sframeMuRealRunWith S.aead st.2.1 st.2.2 (cIn.adapt (AWord st.1))))
    hRunO
  have hS2 := (hQ.preprocess (input := encProd encPair encKeyOut)
    (.const (S.aead.saltLabel j))).bind_with (second := fun p sOut => do
      let rOut ← cOut.queryWord replyCap decodeReply S.ratchetLabel
      let st := mkState ((p, sOut), rOut)
      ProbOracleComp.sample (sframeMuRealRunWith S.aead st.2.1 st.2.2 (cIn.adapt (AWord st.1))))
    hS3
  have hS1 := (hQ.preprocess (input := encPair) (.const (S.aead.keyLabel j))).bind_with
    (second := fun pair kOut => do
      let sOut ← cOut.queryWord replyCap decodeReply (S.aead.saltLabel j)
      let rOut ← cOut.queryWord replyCap decodeReply S.ratchetLabel
      let st := mkState (((pair, kOut), sOut), rOut)
      ProbOracleComp.sample (sframeMuRealRunWith S.aead st.2.1 st.2.2 (cIn.adapt (AWord st.1))))
    hS2
  refine (hSamplePair.isOraclePPTOn.bind hS1).of_eq fun _ => by
    simp only [sframeRatchetToExpand, mkState, OracleCodec.toWord_bind, OracleCodec.toWord_sample,
      OracleCodec.toWord_query, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, bind_assoc,
      pure_bind]

/-- **Fixed-parameter strict oracle-PPT certificate for `sframeRatchetToBaseAead`**: adapting an
`IsOraclePPTOn` forward-secrecy adversary through `sframeRatchetToBaseAead` yields an
`IsOraclePPTOn` single-user base-AEAD `IND$-CPA` adversary. -/
theorem isOraclePPTOn_sframeRatchetToBaseAead [DecidableEq CTR]
    {encBaseKey : BaseKey ↪ List Bool}
    {encAEADKey : AEADKey ↪ List Bool} {encSalt : Salt ↪ List Bool}
    {encCTR : CTR ↪ List Bool} {encNonce : Nonce ↪ List Bool}
    {encAAD : AAD ↪ List Bool} {encPT : PT ↪ List Bool} {encCT : CT ↪ List Bool}
    (S : SFrameRatchetScheme E BaseKey ExtractLabel PRK ExpandLabel KeyOut AEADKey Salt CTR Nonce
      AAD PT CT)
    (hDeriveNonce : ComputableInPolyTime (fun p : Salt × CTR => S.aead.deriveNonce p.1 p.2)
      (encProd encSalt encCTR) encNonce)
    (hEncrypt : ComputableInPolyTime
      (fun p : AEADKey × PT × AAD × Nonce => S.aead.baseAead.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encAeadEncInput encAEADKey encPT encAAD encNonce) encCT)
    (hValidMsg : ComputableInPolyTime S.aead.validMsg encPT encBool)
    {sampleBaseKey : ProbComp BaseKey} {sampleAeadKey : ProbComp AEADKey}
    {sampleSalt : ProbComp Salt} {sampleCt : PT → ProbComp CT}
    (hSampleBase : IsPPTOn encUnit encBaseKey fun _ => sampleBaseKey)
    (hSampleKey : IsPPTOn encUnit encAEADKey fun _ => sampleAeadKey)
    (hSampleSalt : IsPPTOn encUnit encSalt fun _ => sampleSalt)
    (hSampleCt : IsPPTOn encPT encCT sampleCt)
    (j : Fin E)
    (cIn : OracleCodec Unit (MuEncQuery E CTR AAD PT) fun _ => Option CT)
    (defaultQ : MuEncQuery E CTR AAD PT)
    (hDecIn : ComputableInPolyTime cIn.decodeQuery
      (encProd (encFinEnum Unit) encBits)
      (encSilentOption (encMuEncQuery E encCTR encAAD encPT)))
    (hEncRIn : ComputableInPolyTime (fun p => cIn.encodeReply p.1 p.2)
      (encMuCpaReply E encCTR encAAD encPT encCT) encBits)
    (cOut : OracleCodec Unit (NonceCipher.EncQuery PT AAD Nonce) fun _ => Option CT)
    (replyCap : NonceCipher.EncQuery PT AAD Nonce → ℕ)
    (decodeReply : NonceCipher.EncQuery PT AAD Nonce → List Bool → Option CT)
    (hEncOut : ComputableInPolyTime cOut.encodeQuery
      (NonceCipher.encEncQuery encPT encAAD encNonce) (encProd (encFinEnum Unit) encBits))
    (hCapOut : ComputableInPolyTime replyCap
      (NonceCipher.encEncQuery encPT encAAD encNonce) encUnary)
    (hDecOut : ComputableInPolyTime
      (fun p : NonceCipher.EncQuery PT AAD Nonce × List Bool => decodeReply p.1 p.2)
      (encProd (NonceCipher.encEncQuery encPT encAAD encNonce) encBits) (encSilentOption encCT))
    (AWord : BaseKey → FunctionOracleComp Unit Bool)
    (hA : IsOraclePPTOn encBaseKey encBool AWord) :
    IsOraclePPTOn encUnit encBool fun _ =>
      cOut.toWord replyCap decodeReply
        (sframeRatchetToBaseAead S sampleBaseKey sampleAeadKey sampleSalt sampleCt j
          (fun bk => cIn.adapt (AWord bk))) := by
  have hBase := isOraclePPTOn_sframeMuCpaToBaseAead_param (Caller := BaseKey) S.aead
    hDeriveNonce hEncrypt hValidMsg hSampleKey hSampleSalt hSampleCt j cIn defaultQ hDecIn hEncRIn
    cOut replyCap decodeReply hEncOut hCapOut hDecOut AWord hA
  refine (hSampleBase.isOraclePPTOn.bind hBase).of_eq fun _ => ?_
  simp only [sframeRatchetToBaseAead, OracleCodec.toWord_bind, OracleCodec.toWord_sample]

end ForwardSecrecyPolyTime

end Cslib.Crypto.Protocols.SFrame
