/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Ports
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level steps of the simulator of the dual-mode DDH 1-out-of-2 OT

This module presents the state of the dummy-adversary simulator `pvwOTSim F d` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/Protocol.lean` as binary
words, and certifies its two steps — initialization and one activation — as uniform strict-PPT word
programs in the model of `CslibFrontier/Crypto/Protocols/UC/PPT.lean` (#8377, #5293). The full
certificate of the simulator is assembled in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer/Certificates.lean`.

## Model boundary

Everything here is stated in this library's static-corruption, pull-based, uniform strict-PPT word
model; no equivalence with ITM UC [Canetti2020] is claimed. The only hypothesis is that the family
of group descriptions `d : ℕ → F.Desc` hard-wired into the simulator is computable in polynomial
time from the unary security parameter.

## Main definitions

* `Cslib.Crypto.Protocols.UC.encPVWSimPK`, `Cslib.Crypto.Protocols.UC.pvwSimPKDecoder`,
  `Cslib.Crypto.Protocols.UC.encPVWSimState`, `Cslib.Crypto.Protocols.UC.pvwSimStateDecoder`,
  `Cslib.Crypto.Protocols.UC.pvwSimWordCodec`: binary encodings, total decoders, and `WordCodec`
  of `PVWSimPK` and `PVWSimState` (exponents in binary).

## Main results

* `Cslib.Crypto.Protocols.UC.pvwOTSim_init_isPPTOn`: initialization, followed by the encoding of
  the initial state, is uniform strict PPT.
* `Cslib.Crypto.Protocols.UC.pvwOTSim_handle_isOraclePPTOn`: one word-level activation over
  `fotBoolIdealNetPort` and `pvwOTRealNetPort` is uniform strict oracle PPT.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (locator not verified).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: context for the UC framework.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Binary state codec of the simulator -/

/-- Binary encoding and total polynomial-time decoder for a `PVWSimPK` in declaration field order
`(pk, trap)` via `encProd encPVWRecvMsg encNat`: `encPVWRecvMsg pk` framed, followed by the
trapdoor exponent `trap` unframed in binary (`encNat`). -/
dec_structure encPVWSimPK pvwSimPKDecoder : PVWSimPK where
  pk : pvwRecvMsgDecoder, trap : Decoder.nat

/-- Binary encoding and total polynomial-time decoder for a `PVWSimState` in declaration field
order: `crs` by `encCRSTriple`, exponents `alpha` and `y` in binary (`encNat`), `simPK` by
`encSilentOption encPVWSimPK`, `simCT` by `encSilentOption encPVWSendMsg`, and `recDone` by
`encBool`. -/
dec_structure encPVWSimState pvwSimStateDecoder : PVWSimState where
  crs : crsTripleDecoder, alpha : Decoder.nat, y : Decoder.nat,
  simPK : (Decoder.option pvwSimPKDecoder), simCT : (Decoder.option pvwSendMsgDecoder),
  recDone : Decoder.bool

/-- `WordCodec` for `PVWSimState` backed by `encPVWSimState` and `pvwSimStateDecoder`. -/
abbrev pvwSimWordCodec : WordCodec PVWSimState :=
  WordCodec.ofDecoder pvwSimStateDecoder

/-! ### Lowered typed programs of the simulator -/

noncomputable section

private abbrev OTIdealQ : Type := RoutedNetQ 2 (OTInput Bool) OTBackdoor
private abbrev OTIdealR : Type := RoutedNetR (OTOutput Bool) OTBackdoorReply
private abbrev OTRealQ : Type := RoutedNetQ 2 (OTInput Bool) PVWFullNetQ
private abbrev OTRealR : Type := RoutedNetR (OTOutput Bool) PVWFullNetR

private abbrev otIdealI : WordInterface (netSpec OTIdealQ OTIdealR) :=
  WordInterface.net fotBoolIdealNetPort

/-- Reply encoding of `pvwOTRealNetPort` as a nested sum encoding. -/
private abbrev otRealReplyEnc : OTRealR ↪ List Bool :=
  encSum fotBoolPartyPort.reply
    (encSum pvwOTRawNetPort.reply (encSum (encSilentOption encCRSTriple) encCRSTriple))

local instance : Finite (OTOutput Bool) := finite_otOutputBool
local instance : Finite OTBackdoorReply := finite_otBackdoorReply

/-! ### Polynomial-time and PPT helpers for the pieces of an activation -/

attribute [local fun_prop] ComputableInPolyTime.binary_mod'

@[local fun_prop] private theorem computableInPolyTime_sanitizePVWSimState {α : Type}
    {enc : α ↪ List Bool} {B q : α → ℕ} {st : α → PVWSimState}
    (hB : ComputableInPolyTime B enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hst : ComputableInPolyTime st enc encPVWSimState) :
    ComputableInPolyTime (fun a => sanitizePVWSimState (B a) (q a) (st a)) enc encPVWSimState := by
  unfold sanitizePVWSimState
  fun_prop

@[local program_certificate] private theorem isPPTOn_pvwSampleEncPairSampled
    (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {κ : α → ℕ} {desc : α → F.Desc} {crs : α → CRSTriple}
    {pk : α → PVWRecvMsg} {msgs : α → OTMessages Bool}
    (hκ : ComputableInPolyTime κ enc encUnary)
    (hd : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hpk : ComputableInPolyTime pk enc encPVWRecvMsg)
    (hmsgs : ComputableInPolyTime msgs enc encOTBoolMsgs) :
    IsPPTOn enc encPVWSendMsg (fun a => pvwSampleEncPairSampled F (desc a) (κ a) (crs a) (pk a)
      (msgs a)) := by
  unfold pvwSampleEncPairSampled
  refine IsPPTOn.bind_with (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop))
    (IsPPTOn.bind_with (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop))
      (IsPPTOn.bind_with (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop))
        (IsPPTOn.bind_with (F.isPPTOn_sampleExp (by fun_prop) (by fun_prop))
          (ComputableInPolyTime.isPPTOn ?_))))
  fun_prop

@[local fun_prop] private theorem computableInPolyTime_chooseQuery {α : Type} {enc : α ↪ List Bool}
    {b : α → Bool} (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun a => (Sum.inl (1, .choose (b a)) : OTIdealQ)) enc
      fotBoolIdealNetPort.query :=
  (ComputableInPolyTime.of_finite
    fun b : Bool => (Sum.inl (1, .choose b) : OTIdealQ)).comp hb

@[local fun_prop] private theorem computableInPolyTime_sendQuery {α : Type} {enc : α ↪ List Bool}
    {m₀ m₁ : α → Bool} (h₀ : ComputableInPolyTime m₀ enc encBool)
    (h₁ : ComputableInPolyTime m₁ enc encBool) :
    ComputableInPolyTime (fun a => (Sum.inl (0, .send ⟨m₀ a, m₁ a⟩) : OTIdealQ)) enc
      fotBoolIdealNetPort.query :=
  (ComputableInPolyTime.of_finite
    fun p : Bool × Bool => (Sum.inl (0, .send ⟨p.1, p.2⟩) : OTIdealQ)).comp (h₀.prod h₁)

@[local fun_prop] private theorem isOraclePPTOn_lowerWith_otNetCall {α : Type}
    {ea : α ↪ List Bool} {lim : α → ℕ} {q : α → OTIdealQ}
    (hq : ComputableInPolyTime q ea fotBoolIdealNetPort.query)
    (hlim : ComputableInPolyTime lim ea encUnary) :
    IsOraclePPTOn (Operation := Unit) ea fotBoolIdealNetPort.reply fun a =>
      ProbOracleComp.lowerWith otIdealI (lim a) (queryNet (q a)) :=
  fotBoolIdealNetPort.isOraclePPTOn_netCall hq hlim

/-! ### Shapes of a query and of a state -/

/-- Constructor tag of a query on `pvwOTRealNetPort`. -/
private inductive OTQShape : Type
  | party | readPK | deliverPK | readCT | deliverCT | abort | crsParty (i : Fin 2) | crsBack
  deriving DecidableEq, Fintype

private def otQShape : OTRealQ → OTQShape :=
  pvwOTNetQElim .party .readPK .readCT .abort (fun _ => .deliverPK) (fun _ => .deliverCT)
    .crsParty .crsBack

/-- Reconstruct a query of shape `kq` from payloads `pk` and `ct`. -/
private def mkOTQ : OTQShape → PVWRecvMsg → PVWSendMsg → OTRealQ
  | .party, _, _ => .inl (0, .query)
  | .readPK, _, _ => .inr (.inl .readPK)
  | .deliverPK, pk, _ => .inr (.inl (.deliverPK pk))
  | .readCT, _, _ => .inr (.inl .readCT)
  | .deliverCT, _, ct => .inr (.inl (.deliverCT ct))
  | .abort, _, _ => .inr (.inl .abort)
  | .crsParty i, _, _ => .inr (.inr (.inl (i, ())))
  | .crsBack, _, _ => .inr (.inr (.inr ()))

private def simPKOf (st : PVWSimState) : PVWSimPK :=
  st.simPK.getD { pk := { a := [], b := [] }, trap := 0 }

private def sanPKOf (B q : ℕ) (st : PVWSimState) : PVWSimPK :=
  { pk := pvwClampRecvMsg B (simPKOf st).pk, trap := (simPKOf st).trap % q }

private def simCTOf (st : PVWSimState) : PVWSendMsg :=
  st.simCT.getD { ct₀ := ⟨[], []⟩, ct₁ := ⟨[], []⟩ }

private def sanCTOf (B : ℕ) (st : PVWSimState) : PVWSendMsg :=
  pvwClampSendMsg B (simCTOf st)

private def fixPK : Bool → PVWSimState → Option PVWSimPK
  | true, st => some (simPKOf st)
  | false, _ => none

private def fixCT : Bool → PVWSimState → Option PVWSendMsg
  | true, st => some (simCTOf st)
  | false, _ => none

/-- State `st` with its two optional fields forced into shapes `hasPK` and `hasCT`. -/
private def fixSt (hasPK hasCT : Bool) (st : PVWSimState) : PVWSimState :=
  { st with simPK := fixPK hasPK st, simCT := fixCT hasCT st }

private theorem simPK_sanitize_fixSt_true (B q : ℕ) (bCT : Bool) (st : PVWSimState) :
    (sanitizePVWSimState B q (fixSt true bCT st)).simPK = some (sanPKOf B q st) := rfl

private theorem simPK_sanitize_fixSt_false (B q : ℕ) (bCT : Bool) (st : PVWSimState) :
    (sanitizePVWSimState B q (fixSt false bCT st)).simPK = none := rfl

private theorem simCT_sanitize_fixSt_true (B q : ℕ) (bPK : Bool) (st : PVWSimState) :
    (sanitizePVWSimState B q (fixSt bPK true st)).simCT = some (sanCTOf B st) := rfl

private theorem simCT_sanitize_fixSt_false (B q : ℕ) (bPK : Bool) (st : PVWSimState) :
    (sanitizePVWSimState B q (fixSt bPK false st)).simCT = none := rfl

@[local fun_prop] private theorem computableInPolyTime_sanPKOf {α : Type}
    {enc : α ↪ List Bool} {B q : α → ℕ} {st : α → PVWSimState}
    (hB : ComputableInPolyTime B enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hst : ComputableInPolyTime st enc encPVWSimState) :
    ComputableInPolyTime (fun a => sanPKOf (B a) (q a) (st a)) enc encPVWSimPK := by
  unfold sanPKOf simPKOf; fun_prop

@[local fun_prop] private theorem computableInPolyTime_sanCTOf {α : Type}
    {enc : α ↪ List Bool} {B : α → ℕ} {st : α → PVWSimState}
    (hB : ComputableInPolyTime B enc encUnary)
    (hst : ComputableInPolyTime st enc encPVWSimState) :
    ComputableInPolyTime (fun a => sanCTOf (B a) (st a)) enc encPVWSendMsg := by
  unfold sanCTOf simCTOf; fun_prop

@[local fun_prop] private theorem computableInPolyTime_fixSt {α : Type} {enc : α ↪ List Bool}
    {st : α → PVWSimState} (bPK bCT : Bool)
    (hst : ComputableInPolyTime st enc encPVWSimState) :
    ComputableInPolyTime (fun a => fixSt bPK bCT (st a)) enc encPVWSimState := by
  cases bPK <;> cases bCT <;> simp only [fixSt, fixPK, fixCT, simPKOf, simCTOf] <;> fun_prop

/-! ### The activation as a family of straight-line programs -/

/-- Everything one activation reads, as a record. -/
private structure SimFrame (F : DecodablePrimeOrderGroupFamily) : Type where
  secParam : ℕ
  lim : ℕ
  desc : F.Desc
  corrupted : Finset (Fin 2)
  shape : OTQShape
  pk : PVWRecvMsg
  ct : PVWSendMsg
  st : PVWSimState

private enc_structure encSimFrame (F : DecodablePrimeOrderGroupFamily) : SimFrame F where
  secParam : encUnary, lim : encUnary, desc : F.encDesc,
  corrupted : (encFinite (Finset (Fin 2))), shape : (encFinite OTQShape), pk : encPVWRecvMsg,
  ct : encPVWSendMsg, st : encPVWSimState

/-- One activation of `pvwOTSimAt` on a frame, with query and state forced into shapes. -/
private def simBranch (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (kq : OTQShape) (bPK bCT : Bool) (fr : SimFrame F) :
    ProbOracleComp (netSpec OTIdealQ OTIdealR) (OTRealR × PVWSimState) :=
  ((pvwOTSimAt F fr.desc fr.secParam C).handle
    (mkOTQ kq fr.pk fr.ct)).run (fixSt bPK bCT fr.st)

private abbrev LowBranch (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (kq : OTQShape) (bPK bCT : Bool) : Prop :=
  IsOraclePPTOn (Operation := Unit) (encSimFrame F) (encProd otRealReplyEnc encPVWSimState)
    (fun fr => ProbOracleComp.lowerWith otIdealI fr.lim (simBranch F C kq bPK bCT fr))

section LowBranches

open ProbOracleComp (lowerWith_bind lowerWith_sample lowerWith_pure lowerWith_ite)

private theorem lowBranch_deliverPK_cr (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C) (bPK : Bool) :
    LowBranch F C .deliverPK bPK false := by
  simp only [LowBranch, simBranch, pvwOTSimAt, StateT.run, mkOTQ,
    simCT_sanitize_fixSt_false, h0, h1, ↓reduceIte]
  refine fotBoolIdealNetPort.lowerWith_cond (by fun_prop) ?_
    (fotBoolIdealNetPort.lowerWith_pure (by fun_prop))
  refine fotBoolIdealNetPort.lowerWith_queryBind (by fun_prop) (by fun_prop) fun r => ?_
  rcases r with _ | (⟨_ | _, _⟩ | _)
  case inr.status.true =>
    refine fotBoolIdealNetPort.lowerWith_queryThen (by fun_prop) (by fun_prop) ?_
    refine fotBoolIdealNetPort.lowerWith_queryThen (by fun_prop) (by fun_prop) ?_
    refine fotBoolIdealNetPort.lowerWith_queryBind (by fun_prop) (by fun_prop) fun r2 => ?_
    rcases r2 with (_ | ((_ | _) | _)) | _ <;>
      simp only [lowerWith_bind, lowerWith_sample, lowerWith_pure] <;> realize_ppt
  all_goals exact fotBoolIdealNetPort.lowerWith_pure (by fun_prop)

private theorem lowBranch_deliverPK_bh (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∉ C) (bPK : Bool) :
    LowBranch F C .deliverPK bPK false := by
  cases bPK <;> simp only [LowBranch, simBranch, pvwOTSimAt, StateT.run, mkOTQ,
    simPK_sanitize_fixSt_true, simPK_sanitize_fixSt_false,
    simCT_sanitize_fixSt_false, pure_bind, h0, h1, ↓reduceIte] <;>
    refine fotBoolIdealNetPort.lowerWith_queryBind (by fun_prop) (by fun_prop) fun r => ?_ <;>
    rcases r with _ | (_ | ⟨_ | _, _ | _⟩) <;>
    simp only [lowerWith_bind, lowerWith_sample, lowerWith_pure, lowerWith_ite] <;> realize_ppt

private theorem lowBranch_deliverPK (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (bPK bCT : Bool) : LowBranch F C .deliverPK bPK bCT := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · simp only [LowBranch, simBranch, pvwOTSimAt, StateT.run, mkOTQ, h0, ↓reduceIte]
    exact fotBoolIdealNetPort.lowerWith_pure (by fun_prop)
  · cases bCT with
    | true =>
      simp only [LowBranch, simBranch, pvwOTSimAt, StateT.run, mkOTQ,
        simCT_sanitize_fixSt_true, h0, ↓reduceIte]
      exact fotBoolIdealNetPort.lowerWith_pure (by fun_prop)
    | false =>
      by_cases h1 : (1 : Fin 2) ∈ C
      · exact lowBranch_deliverPK_cr F C h0 h1 bPK
      · exact lowBranch_deliverPK_bh F C h0 h1 bPK

private theorem lowBranch_deliverCT (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (bPK bCT : Bool) : LowBranch F C .deliverCT bPK bCT := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · cases bPK <;> simp only [LowBranch, simBranch, pvwOTSimAt, StateT.run, mkOTQ,
        simPK_sanitize_fixSt_true, simPK_sanitize_fixSt_false, pure_bind, h0, ↓reduceIte] <;>
      refine fotBoolIdealNetPort.lowerWith_cond (by fun_prop)
        (fotBoolIdealNetPort.lowerWith_pure (by fun_prop)) ?_ <;>
      refine fotBoolIdealNetPort.lowerWith_queryBind (by fun_prop) (by fun_prop) fun r => ?_ <;>
      rcases r with _ | (_ | ⟨_ | _, _ | _⟩) <;>
      simp only [lowerWith_bind, lowerWith_sample, lowerWith_pure, lowerWith_ite] <;> realize_ppt
  · simp only [LowBranch, simBranch, pvwOTSimAt, StateT.run, mkOTQ, h0, ↓reduceIte,
      lowerWith_bind, lowerWith_pure, lowerWith_ite]
    realize_ppt

private theorem lowBranch (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (kq : OTQShape) (bPK bCT : Bool) : LowBranch F C kq bPK bCT := by
  cases kq
  case deliverPK => exact lowBranch_deliverPK F C bPK bCT
  case deliverCT => exact lowBranch_deliverCT F C bPK bCT
  case readPK =>
    cases bPK
    · simp only [LowBranch, simBranch, pvwOTSimAt, StateT.run, mkOTQ, simPK_sanitize_fixSt_false]
      refine fotBoolIdealNetPort.lowerWith_ite (by fun_prop)
        (fotBoolIdealNetPort.lowerWith_pure (by fun_prop)) ?_
      refine fotBoolIdealNetPort.lowerWith_queryBind (by fun_prop) (by fun_prop) fun r => ?_
      rcases r with _ | (_ | ⟨_ | _, _ | _⟩) <;>
        simp only [lowerWith_bind, lowerWith_sample, lowerWith_pure, lowerWith_ite] <;> realize_ppt
    · simp only [LowBranch, simBranch, pvwOTSimAt, StateT.run, mkOTQ,
        simPK_sanitize_fixSt_true, lowerWith_ite, lowerWith_pure]
      realize_ppt
  all_goals
    simp only [LowBranch, simBranch, pvwOTSimAt, StateT.run, mkOTQ,
      lowerWith_bind, lowerWith_pure, lowerWith_ite]
    realize_ppt

end LowBranches

/-! ### Dispatch on the shapes of the request and of the state -/

@[local fun_prop] private theorem computableInPolyTime_otQShape {α : Type} {enc : α ↪ List Bool}
    {q : α → OTRealQ} (hq : ComputableInPolyTime q enc pvwOTRealNetPort.query) :
    ComputableInPolyTime (fun a => otQShape (q a)) enc (encFinite OTQShape) :=
  (computableInPolyTime_pvwOTNetQElim (encOut := encFinite OTQShape)
    OTQShape.party OTQShape.readPK OTQShape.readCT OTQShape.abort
    OTQShape.crsParty OTQShape.crsBack (.const OTQShape.deliverPK)
    (.const OTQShape.deliverCT)).comp hq

private structure SimTag : Type where
  corrupted : Finset (Fin 2)
  qShape : OTQShape
  hasPK : Bool
  hasCT : Bool

private instance : Finite SimTag :=
  Finite.of_equiv (Finset (Fin 2) × OTQShape × Bool × Bool)
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
      invFun := fun t => (t.corrupted, t.qShape, t.hasPK, t.hasCT)
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }

private enc_structure encSimTag : SimTag where
  corrupted : (encFinite (Finset (Fin 2))), qShape : (encFinite OTQShape),
  hasPK : encBool, hasCT : encBool

private def simTag (F : DecodablePrimeOrderGroupFamily) (fr : SimFrame F) : SimTag :=
  { corrupted := fr.corrupted
    qShape := fr.shape
    hasPK := fr.st.simPK.isSome
    hasCT := fr.st.simCT.isSome }

private theorem isOraclePPTOn_simBranch_simTag (F : DecodablePrimeOrderGroupFamily) :
    IsOraclePPTOn (encSimFrame F) (encProd otRealReplyEnc encPVWSimState)
      (fun fr => ProbOracleComp.lowerWith otIdealI fr.lim
        (simBranch F (simTag F fr).corrupted (simTag F fr).qShape (simTag F fr).hasPK
          (simTag F fr).hasCT fr)) :=
  IsOraclePPTOn.finite_cases (tagEncoding := encSimTag) (tag := simTag F)
    (branch := fun t fr => ProbOracleComp.lowerWith otIdealI fr.lim
      (simBranch F t.corrupted t.qShape t.hasPK t.hasCT fr))
    (by unfold simTag; fun_prop)
    fun t => lowBranch F t.corrupted t.qShape t.hasPK t.hasCT

private def simFrame (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc) (p : PPTParam 2)
    (q : OTRealQ) (st : PVWSimState) : SimFrame F :=
  { secParam := p.secParam, lim := p.replyBound, desc := d p.secParam, corrupted := p.corrupted,
    shape := otQShape q, pk := pvwOTNetQPK q, ct := pvwOTNetQCT q, st := st }

private theorem sanitizePVWSimState_fixSt (B q : ℕ) (st : PVWSimState) :
    sanitizePVWSimState B q (fixSt st.simPK.isSome st.simCT.isSome st) =
      sanitizePVWSimState B q st := by
  rcases st with ⟨_, _, _, _ | _, _ | _, _⟩ <;> rfl

private theorem simBranch_simFrame (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (p : PPTParam 2) (q : OTRealQ) (st : PVWSimState) :
    simBranch F (simTag F (simFrame F d p q st)).corrupted
        (simTag F (simFrame F d p q st)).qShape (simTag F (simFrame F d p q st)).hasPK
        (simTag F (simFrame F d p q st)).hasCT (simFrame F d p q st) =
      ((pvwOTSim F d p.secParam p.corrupted).handle q).run st := by
  have hq (C : Finset (Fin 2)) :
      (pvwOTSimAt F (d p.secParam) p.secParam C).handle
          (mkOTQ (otQShape q) (pvwOTNetQPK q) (pvwOTNetQCT q)) =
        (pvwOTSimAt F (d p.secParam) p.secParam C).handle q := by
    rcases q with _ | (_ | _ | _ | _ | _) | ⟨_, ⟨⟩⟩ | ⟨⟩ <;> rfl
  simp only [simBranch, simTag, simFrame, pvwOTSim, hq]
  simp only [pvwOTSimAt, StateT.run, sanitizePVWSimState_fixSt]

/-- One word-level activation of `pvwOTSim F d` over `fotBoolIdealNetPort` and `pvwOTRealNetPort`,
with its state presented by `pvwSimWordCodec`, is uniform strict oracle PPT in the activation
parameter, request word, and state word, when the group descriptions `d κ` are computable in
polynomial time from the unary security parameter (#8377, #5293; static-corruption, pull-based word
model, not ITM UC [Canetti2020]). -/
theorem pvwOTSim_handle_isOraclePPTOn (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.net pvwOTRealNetPort).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (pvwOTSim F d) (WordInterface.net fotBoolIdealNetPort)
        (WordInterface.net pvwOTRealNetPort) (fun _ _ => pvwSimWordCodec) x.1 x.2.1 x.2.2) := by
  have hframe : ComputableInPolyTime
      (fun x : PPTParam 2 × (Unit × List Bool) × List Bool =>
        simFrame F d x.1 (pvwOTRealNetPort.queryDecoder.decode x.2.1.2)
          (pvwSimStateDecoder.decode x.2.2))
      (encHandlerCall (encPPTParam 2) (encFinite Unit) encBits) (encSimFrame F) := by
    unfold simFrame encHandlerCall
    fun_prop
  have hpost : ComputableInPolyTime
      (fun y : OTRealR × PVWSimState => (otRealReplyEnc y.1, encPVWSimState y.2))
      (encProd otRealReplyEnc encPVWSimState) (encProd encBits encBits) :=
    (ComputableInPolyTime.fst otRealReplyEnc encPVWSimState).encoding_comp.prod
      (ComputableInPolyTime.snd otRealReplyEnc encPVWSimState).encoding_comp
  refine (((isOraclePPTOn_simBranch_simTag F).map hpost).preprocess hframe).congr
    fun x _ _ _ => ?_
  simp only [simBranch_simFrame, wordHandle]
  rfl

/-- Initializing `pvwOTSim F d` and encoding the initial state with `pvwSimWordCodec` is uniform
strict PPT in the activation parameter, when the group descriptions `d κ` are computable in
polynomial time from the unary security parameter (#8377, #5293; static-corruption, pull-based word
model, not ITM UC [Canetti2020]). -/
theorem pvwOTSim_init_isPPTOn (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encPPTParam 2) encBits
      (fun p => pvwSimWordCodec.enc <$> (pvwOTSim F d p.secParam p.corrupted).init) := by
  have hinit : IsPPTOn (encPPTParam 2) encPVWSimState
      (fun p => (pvwOTSim F d p.secParam p.corrupted).init) := by
    simp only [pvwOTSim, pvwOTSimAt]
    refine IsPPTOn.cond ?_ ?_ ?_
    · exact (ComputableInPolyTime.of_finite fun C : Finset (Fin 2) =>
        decide ((0 : Fin 2) ∉ C) && decide ((1 : Fin 2) ∈ C)).comp (by fun_prop)
    · refine IsPPTOn.bind_with (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_)
        (IsPPTOn.bind_with (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_)
          (IsPPTOn.bind_with (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_)
            (ComputableInPolyTime.isPPTOn ?_))) <;> fun_prop
    · refine IsPPTOn.bind_with (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_)
        (IsPPTOn.bind_with (PrimeOrderGroupFamily.isPPTOn_sampleExp _ ?_ ?_)
          (ComputableInPolyTime.isPPTOn ?_)) <;> fun_prop
  exact hinit.map (ComputableInPolyTime.of_eq fun _ => rfl)

end

end Cslib.Crypto.Protocols.UC
