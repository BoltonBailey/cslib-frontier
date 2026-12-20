/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Computational
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Ports
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Negligible.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Certificates
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Computational UC emulation for the dual-mode DDH 1-out-of-2 OT in the CRS-hybrid model

This module certifies the fair-coin DDH distinguisher `pvwDDHDistinguisherSampled` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCObliviousTransfer.lean` as uniform strict PPT
and proves the profile-based emulation statement `Computational.EmulatesOn` for `pvwOTProtocol`
against `fot Bool` (#8377, #5293; original to this library). For every strict-PPT adversary, the
simulator `pvwOTSim` composed with it is strict PPT (`Certificates.lean`), and the real and ideal
executions are computationally close for every corruption set: the concrete advantage bound
`advantage_pvwOT_dummy_sampled_le` is negligible by DDH (applied both to the certified distinguisher
`pvwDDHDistinguisherSampled` and via `PrimeOrderGroupFamily.DDH.negligible_inv_order`).

## Model boundary

Every result here holds in this library's static-corruption, pull-based, uniform strict-PPT word
model (`CslibFrontier/Crypto/Protocols/UC/Computational.lean` and
`CslibFrontier/Crypto/Protocols/UC/PPT.lean`). No claim of equivalence with ITM UC [Canetti2020] is
made. Specifically:
* `pvwOTProtocol` implements a shifted-key variant of [PeikertVaikuntanathanWaters2008]
  (Sections 3–5; locator not verified) in the two-party, single-session `fcrs`-hybrid model with
  approximate exponent sampling (`PrimeOrderGroupFamily.sampleExp`).
* Setup is deterministic (`fun n => PMF.pure (d n)`): the emulation theorems assume only that
  `d κ` is computable in polynomial time from unary `κ` and that `PrimeOrderGroupFamily.DDH` holds
  for `fun n => PMF.pure (d n)`.
* `pvwOTProtocol` validates receiver keys from a corrupt receiver (`1 ∈ C`) via `F.isElem`, uses
  total decryption (`pvwDecrypt`) and explicit abort (`OTOutput.aborted`), and no `Protocol.IsPPT`
  certificate is proved for `pvwOTProtocol` (`pvwOTSource` imposes no real-protocol runtime check;
  strict-PPT certificates are proved for `pvwOTSim`, `compSim`, and `pvwDDHDistinguisherSampled`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.pvwOTSource`, `Cslib.Crypto.Protocols.UC.pvwOTTarget`: real and ideal
  `Computational.Profile`s.

## Main results

* `Cslib.Crypto.Protocols.UC.isPPT_pvwDDHDistinguisherSampled`: `pvwDDHDistinguisherSampled` on
  any strict-PPT environment over `fotBoolPartyPort` and `pvwOTRealNetPort` and any strict-PPT
  auxiliary-input sampler is uniform strict PPT.
* `Cslib.Crypto.Protocols.UC.pvwOTSource_eligible_dummy`,
  `Cslib.Crypto.Protocols.UC.pvwOTSource_tests_dummy`: the dummy adversary and every strict-PPT
  environment are admitted by `pvwOTSource`.
* `Cslib.Crypto.Protocols.UC.pvwOT_emulatesOn_admissible_of_ddh`: `pvwOTProtocol` realizes
  `fot Bool` in the sense of `Computational.EmulatesOn`, for all four corruption sets, under DDH.
* `Cslib.Crypto.Protocols.UC.pvwOTWitness_of_ddh`,
  `Cslib.Crypto.Protocols.UC.pvwOTDummyWitness_of_ddh`: the designated witnesses.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (locator not verified).
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 (DDH) and Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Shared wire helpers for the two branches of `pvwDDHDistinguisherSampled` -/

private abbrev pvwExecWire : WordInterface PVWExecSpec :=
  WordInterface.exec fotBoolPartyPort pvwOTRealNetPort

private abbrev PVWExecQ : Type :=
  (Fin 2 × OTInput Bool) ⊕ RoutedNetQ 2 (OTInput Bool) PVWFullNetQ

private def otNetKind : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ → Fin 8 :=
  pvwOTNetQElim 0 1 3 5 (fun _ => 2) (fun _ => 4) (fun _ => 6) 7

private def otNetParty : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ → Fin 2 :=
  pvwOTNetQElim 0 0 0 0 (fun _ => 0) (fun _ => 0) id 0

@[local fun_prop] private theorem computable_otNetKind {α : Type} {enc : α ↪ List Bool}
    {nq : α → RoutedNetQ 2 (OTInput Bool) PVWFullNetQ}
    (hnq : ComputableInPolyTime nq enc pvwOTRealNetPort.query) :
    ComputableInPolyTime (fun a => otNetKind (nq a)) enc (encFinite (Fin 8)) :=
  (computableInPolyTime_pvwOTNetQElim (0 : Fin 8) 1 3 5 (fun _ => 6) 7 (.const 2) (.const 4)).comp
    hnq

@[local fun_prop] private theorem computable_otNetParty {α : Type} {enc : α ↪ List Bool}
    {nq : α → RoutedNetQ 2 (OTInput Bool) PVWFullNetQ}
    (hnq : ComputableInPolyTime nq enc pvwOTRealNetPort.query) :
    ComputableInPolyTime (fun a => otNetParty (nq a)) enc (encFinite (Fin 2)) :=
  (computableInPolyTime_pvwOTNetQElim (0 : Fin 2) 0 0 0 id 0 (.const 0) (.const 0)).comp hnq

/-- Four exponents drawn independently from `F.sampleExp` and reduced modulo `F.order desc`. -/
private structure ExpQuad : Type where
  s₀ : ℕ
  t₀ : ℕ
  s₁ : ℕ
  t₁ : ℕ

private enc_structure encExpQuad : ExpQuad where
  s₀ : encNat, t₀ : encNat, s₁ : encNat, t₁ : encNat

/-- Sample four independent `F.sampleExp` exponents reduced modulo `F.order desc`. -/
private noncomputable def sampleExpQuad (F : PrimeOrderGroupFamily) (κ : ℕ) (desc : F.Desc) :
    ProbComp ExpQuad := do
  let s₀ ← F.sampleExp κ desc; let t₀ ← F.sampleExp κ desc
  let s₁ ← F.sampleExp κ desc; let t₁ ← F.sampleExp κ desc
  let q := F.order desc
  return ⟨s₀ % q, t₀ % q, s₁ % q, t₁ % q⟩

attribute [local instance] finite_otInputBool

private theorem isPPTOn_sampleExpQuad (F : PrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {κ : α → ℕ} {desc : α → F.Desc} (hκ : ComputableInPolyTime κ enc encUnary)
    (hd : ComputableInPolyTime desc enc F.encDesc) :
    IsPPTOn enc encExpQuad (fun a => sampleExpQuad F (κ a) (desc a)) := by
  unfold sampleExpQuad
  repeat' refine (F.isPPTOn_sampleExp (by realize_ppt) (by realize_ppt)).bind_with ?_
  realize_ppt

private theorem runWith_flatStep_lowerQuery (F : PrimeOrderGroupFamily) (κ : ℕ) (desc : F.Desc)
    (Blim : ℕ) {Flat : Type} (M : Machine OracleSpec.empty PVWExecSpec) (ofState : M.State → Flat)
    (flatStep : PVWExecQ → Flat → ExpQuad → List Bool × Flat)
    (q : PVWExecQ) (s : M.State)
    (hs : (Machine.closeEval ((M.handle q).run s)).map
        (fun y => (pvwExecWire.reply q y.1, ofState y.2)) =
      (sampleExpQuad F κ desc).eval.map (fun e => flatStep q (ofState s) e))
    (hfit : ∀ e : ExpQuad, (flatStep q (ofState s) e).1.length ≤ Blim) :
    ProbOracleComp.runWith
        (fun cw g => ProbComp.eval
          ((fun e => flatStep (pvwExecWire.decodeQuery cw.1 cw.2) g e) <$> sampleExpQuad F κ desc))
        (pvwExecWire.lowerQuery Blim q) (ofState s) =
      (Machine.closeEval ((M.handle q).run s)).map (Prod.map id ofState) := by
  rw [WordInterface.lowerQuery, ProbOracleComp.runWith_map, ProbOracleComp.runWith_map,
    ProbOracleComp.runWith_query, ProbComp.eval_map, pvwExecWire.decodeQuery_request,
    ← hs, PMF.map_comp, PMF.map_comp]
  refine Probability.PMF.map_congr_on_support _ _ _ fun y hy => ?_
  have hmem : (pvwExecWire.reply q y.1, ofState y.2) ∈
      ((sampleExpQuad F κ desc).eval.map fun e => flatStep q (ofState s) e).support :=
    hs ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨y, hy, rfl⟩
  supp_cases hmem with ⟨e, -, he⟩
  simp only [Function.comp_def, Prod.map_apply, id_eq,
    List.take_of_length_le (he ▸ hfit e), pvwExecWire.decodeReply_reply]
  rfl

/-- Reply-length bound for both distinguisher oracles at a DDH input `x`. -/
private noncomputable def pvwDDHReplyBound (F : PrimeOrderGroupFamily) (x : F.DDHInput) : ℕ :=
  9 * F.elemLenBound x.groupParameters + 12

private noncomputable def flatOracle (F : PrimeOrderGroupFamily) {Arg Flat : Type}
    (xOf : Arg → F.DDHInput) (step : Arg → PVWExecQ → Flat → ExpQuad → List Bool × Flat)
    (a : Arg) (req : pvwExecWire.Channel × List Bool) : StateT Flat ProbComp (List Bool) :=
  fun g => (fun e => step a (pvwExecWire.decodeQuery req.1 req.2) g e) <$>
    sampleExpQuad F (xOf a).secParam (xOf a).groupParameters

private theorem isPPTOn_flatMachine_run (F : PrimeOrderGroupFamily) {Arg Flat : Type}
    (encArg : Arg ↪ List Bool) (encFlat : Flat ↪ List Bool)
    (xOf : Arg → F.DDHInput) (auxOf : Arg → List Bool)
    (M : Arg → Machine OracleSpec.empty PVWExecSpec)
    (toFlat : ∀ a, (M a).State → Flat) (s0 : ∀ a, (M a).State)
    (hinit : ∀ a, (M a).init = pure (s0 a)) (initFlat : Flat)
    (hs0 : ∀ a, toFlat a (s0 a) = initFlat)
    (step : Arg → PVWExecQ → Flat → ExpQuad → List Bool × Flat)
    (resBound : F.DDHInput → ℕ)
    (hresBound : ComputableInPolyTime resBound F.encDDHInput encUnary)
    {Z : PVWEnvironment} (hZ : Z.IsPPT fotBoolPartyPort pvwOTRealNetPort)
    (hx : ComputableInPolyTime xOf encArg F.encDDHInput)
    (haux : ComputableInPolyTime auxOf encArg encBits)
    (hstep_ppt : ComputableInPolyTime
      (fun z : (Arg × (pvwExecWire.Channel × List Bool) × Flat) × ExpQuad =>
        step z.1.1 (pvwExecWire.decodeQuery z.1.2.1.1 z.1.2.1.2) z.1.2.2 z.2)
      (encProd (encHandlerCall encArg (encFinite pvwExecWire.Channel) encFlat) encExpQuad)
      (encProd encBits encFlat))
    (hmap : ∀ a q s,
      (Machine.closeEval (((M a).handle q).run s)).map
          (fun y => (pvwExecWire.reply q y.1, toFlat a y.2)) =
        (sampleExpQuad F (xOf a).secParam (xOf a).groupParameters).eval.map
          (fun e => step a q (toFlat a s) e))
    (hlen : ∀ a q g e,
      (step a q g e).1.length ≤ pvwDDHReplyBound F (xOf a) ∧
        (encFlat (step a q g e).2).length ≤ (encFlat g).length + resBound (xOf a))
    (hply : ∀ x, pvwDDHReplyBound F x ≤ resBound x) :
    IsPPTOn encArg encBool (fun a => (M a).run (Z (xOf a).secParam (auxOf a))) := by
  let eH := encHandlerCall encArg (encFinite pvwExecWire.Channel) encFlat
  have _ := F.encDDHInput_secParam_polyTime hx
  have _ := F.computableInPolyTime_elemLenBound (F.encDDHInput_groupParameters_polyTime hx)
  have hxH : ComputableInPolyTime
      (fun p : Arg × (pvwExecWire.Channel × List Bool) × Flat => xOf p.1) eH F.encDDHInput :=
    hx.comp (ComputableInPolyTime.fst _ _)
  have hrun := hZ.isPPTOn_runState (oracle := flatOracle F xOf step)
    (prepare := fun a => ⟨(xOf a).secParam, pvwDDHReplyBound F (xOf a), auxOf a⟩)
    (initial := fun _ => initFlat) (resources := fun a _ => resBound (xOf a))
    (by realize_ppt [pvwDDHReplyBound])
    ((isPPTOn_sampleExpQuad F (F.encDDHInput_secParam_polyTime hxH)
      (F.encDDHInput_groupParameters_polyTime hxH)).map_with hstep_ppt)
    (.const _) (fun _ _ => True) (fun _ => trivial)
    (hresBound.comp (hx.comp (.fst encArg encBits)))
    (fun a req g _ y hy => by
      supp_cases hy [flatOracle] with ⟨e, -, rfl⟩
      have hbd := hlen a (pvwExecWire.decodeQuery req.1 req.2) g e
      exact ⟨trivial, hbd.1.trans (hply (xOf a)), hbd.2⟩)
  exact (hrun.map (.fst encBool encFlat)).congr fun a => by
    rw [← hs0 a]
    exact pvwExecWire.eval_map_fst_runState_eq_eval_run (pvwDDHReplyBound F (xOf a))
      (flatOracle F xOf step a) (M a) (toFlat a) (s0 a) (hinit a)
      (fun q s => runWith_flatStep_lowerQuery F (xOf a).secParam (xOf a).groupParameters
        (pvwDDHReplyBound F (xOf a)) (M a) (toFlat a) (step a) q s (hmap a q s)
        fun e => (hlen a q (toFlat a s) e).1)
      (Z (xOf a).secParam (auxOf a))

private theorem computable_flatExecStep {Arg Flat : Type}
    {encArg : Arg ↪ List Bool} {encFlat : Flat ↪ List Bool}
    (flatStep : Arg → PVWExecQ → Flat → ExpQuad → List Bool × Flat)
    (hp : ∀ {α : Type} {enc : α ↪ List Bool} {a : α → Arg}
        {iq : α → Fin 2 × OTInput Bool} {g : α → Flat} {e : α → ExpQuad},
        ComputableInPolyTime a enc encArg →
        ComputableInPolyTime iq enc fotBoolPartyPort.query →
        ComputableInPolyTime g enc encFlat →
        ComputableInPolyTime e enc encExpQuad →
        ComputableInPolyTime (fun z => flatStep (a z) (.inl (iq z)) (g z) (e z))
          enc (encProd encBits encFlat))
    (hn : ∀ {α : Type} {enc : α ↪ List Bool} {a : α → Arg}
        {nq : α → RoutedNetQ 2 (OTInput Bool) PVWFullNetQ} {g : α → Flat} {e : α → ExpQuad},
        ComputableInPolyTime a enc encArg →
        ComputableInPolyTime nq enc pvwOTRealNetPort.query →
        ComputableInPolyTime g enc encFlat →
        ComputableInPolyTime e enc encExpQuad →
        ComputableInPolyTime (fun z => flatStep (a z) (.inr (nq z)) (g z) (e z))
          enc (encProd encBits encFlat)) :
    let eH := encHandlerCall encArg (encFinite pvwExecWire.Channel) encFlat
    ComputableInPolyTime
      (fun z : (Arg × (pvwExecWire.Channel × List Bool) × Flat) × ExpQuad =>
        flatStep z.1.1 (pvwExecWire.decodeQuery z.1.2.1.1 z.1.2.1.2) z.1.2.2 z.2)
      (encProd eH encExpQuad) (encProd encBits encFlat) := by
  intro eH
  refine ComputableInPolyTime.finite_cases
    (tag := fun z : (Arg × (pvwExecWire.Channel × List Bool) × Flat) × ExpQuad => z.1.2.1.1)
    (branch := fun c z =>
      flatStep z.1.1 (pvwExecWire.decodeQuery c z.1.2.1.2) z.1.2.2 z.2)
    (by realize_ppt [eH, encHandlerCall]) fun c => ?_
  rcases c with ⟨⟨⟩⟩ | ⟨⟨⟩⟩
  · exact hp (by realize_ppt [eH, encHandlerCall])
      (fotBoolPartyPort.queryDecoder.computableInPolyTime.comp
        (by realize_ppt [eH, encHandlerCall]))
      (by realize_ppt [eH, encHandlerCall]) (.snd eH encExpQuad)
  · exact hn (by realize_ppt [eH, encHandlerCall])
      (pvwOTRealNetPort.queryDecoder.computableInPolyTime.comp
        (by realize_ppt [eH, encHandlerCall]))
      (by realize_ppt [eH, encHandlerCall]) (.snd eH encExpQuad)

/-! ### Branch 1 (`1 ∈ C`): flat state and oracle for `pvwFixedCRSMachineSampled` -/

/-- Flat state for `pvwFixedCRSMachineSampled` when `1 ∈ C` (honest receiver `1` is inactive). -/
private structure CRFlat : Type where
  hasMsgs : Bool
  m₀ : Bool
  m₁ : Bool
  hasCT : Bool
  ct : PVWSendMsg

private enc_structure encCRFlat : CRFlat where
  hasMsgs : encBool, m₀ : encBool, m₁ : encBool, hasCT : encBool, ct : encPVWSendMsg

private theorem length_encCRFlat (g : CRFlat) :
    (encCRFlat g).length = (encPVWSendMsg g.ct).length + 12 := by
  simp only [encCRFlat_apply, encCRFlatFields, length_encProd, encBool_apply,
    List.length_singleton]
  omega

private def CRFlat.ofState (B : ℕ) (st : PVWState) : CRFlat :=
  { hasMsgs := st.senderMsgs.isSome
    m₀ := match st.senderMsgs with | some m => m.m₀ | none => false
    m₁ := match st.senderMsgs with | some m => m.m₁ | none => false
    hasCT := st.senderCT.isSome
    ct := (st.senderCT.map (pvwClampSendMsg B)).getD ⟨⟨[], []⟩, ⟨[], []⟩⟩ }

private def crSendNow (C : Finset (Fin 2)) (iq : Fin 2 × OTInput Bool) (hasMsgs : Bool) : Bool :=
  decide (iq.1 ∉ C ∧ iq.1 = 0) && !hasMsgs &&
    (match iq.2 with | .send _ => true | _ => false)

private def crSendMsgs : OTInput Bool → OTMessages Bool
  | .send m => m
  | _ => ⟨false, false⟩

private def crPartyStep (C : Finset (Fin 2)) (iq : Fin 2 × OTInput Bool) (g : CRFlat) :
    List Bool × CRFlat :=
  (fotBoolPartyPort.reply none,
    { hasMsgs := g.hasMsgs || crSendNow C iq g.hasMsgs
      m₀ := if crSendNow C iq g.hasMsgs then (crSendMsgs iq.2).m₀ else g.m₀
      m₁ := if crSendNow C iq g.hasMsgs then (crSendMsgs iq.2).m₁ else g.m₁
      hasCT := g.hasCT
      ct := g.ct })

private noncomputable def crNetReplyOf (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (C : Finset (Fin 2)) (g : CRFlat) (i : Fin 2) :
    Fin 8 → RoutedNetR (OTOutput Bool) PVWFullNetR
  | 0 => .inl none
  | 1 => .inr (.inl (.pk none))
  | 2 => .inr (.inl .ack)
  | 3 => .inr (.inl (.ct (if (0 : Fin 2) ∈ C then none
      else if g.hasCT then some (pvwClampSendMsg (F.elemLenBound desc) g.ct) else none)))
  | 4 => .inr (.inl .ack)
  | 5 => .inr (.inl .ack)
  | 6 => .inr (.inr (.inl
      (if i ∈ C then some (clampCRS (F.elemLenBound desc) crs) else none)))
  | 7 => .inr (.inr (.inr (clampCRS (F.elemLenBound desc) crs)))

private def crDeliverPKNow (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (C : Finset (Fin 2)) (k : Fin 8) (g : CRFlat) (pk : PVWRecvMsg) : Bool :=
  decide (k = 2) && decide ((0 : Fin 2) ∉ C) && g.hasMsgs && !g.hasCT &&
    F.isElem (desc, pk.a) && F.isElem (desc, pk.b)

private noncomputable def crNetStep (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (nq : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
    (g : CRFlat) (e : ExpQuad) : List Bool × CRFlat :=
  let B := F.toPrimeOrderGroupFamily.elemLenBound desc
  let fire := crDeliverPKNow F desc C (otNetKind nq) g (pvwOTNetQPK nq)
  (pvwOTRealNetPort.reply
      (crNetReplyOf F.toPrimeOrderGroupFamily desc crs C g (otNetParty nq) (otNetKind nq)),
    { hasMsgs := g.hasMsgs
      m₀ := g.m₀
      m₁ := g.m₁
      hasCT := g.hasCT || fire
      ct := if fire then
          pvwClampSendMsg B (pvwEncryptPair F.toPrimeOrderGroupFamily desc (clampCRS B crs)
            (pvwOTNetQPK nq) e.s₀ e.t₀ e.s₁ e.t₁ ⟨g.m₀, g.m₁⟩)
        else g.ct })

private noncomputable def crFlatStep (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) :
    PVWExecQ → CRFlat → ExpQuad → List Bool × CRFlat
  | .inl iq, g, _ => crPartyStep C iq g
  | .inr nq, g, e => crNetStep F desc crs C nq g e

private theorem clampCRS_encode (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (H U V : F.Carrier desc) :
    clampCRS (F.elemLenBound desc)
      { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V } =
      { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V } := by
  simp only [clampCRS, clampWord_of_le (F.length_encode_le_elemLenBound desc _)]

private theorem map_const_sampleExpQuad {α : Type} (F : PrimeOrderGroupFamily) (κ : ℕ)
    (desc : F.Desc) (x : α) :
    (sampleExpQuad F κ desc).eval.map (fun _ => x) = PMF.pure x :=
  PMF.map_const _ _

section CRStepMap

attribute [local simp] pvwFixedCRSMachineSampled pvwStep sanitizePVWState crFlatStep crPartyStep
  crSendNow crSendMsgs crNetStep crNetReplyOf crDeliverPKNow otNetKind pvwOTNetQPK otNetParty
  pvwOTNetQElim Sum.elim_inl Sum.elim_inr CRFlat.ofState pvwExecWire WordInterface.exec
  WordInterface.sum WordInterface.net StateT.run Machine.closeEval_sample Machine.closeEval_pure
  ProbComp.eval_map ProbComp.eval_pure PMF.pure_map PMF.map_comp map_const_sampleExpQuad
  Function.comp_def pvwClampSendMsg_idem

private theorem map_pvwFixedStep_cr_deliverPK (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    {crs : CRSTriple} (hcrs : ∃ H U V : F.Carrier desc,
      crs = { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V })
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C) (h1 : (1 : Fin 2) ∈ C)
    (κ : ℕ) (pk : PVWRecvMsg) (st : PVWState) :
    (Machine.closeEval (((pvwFixedCRSMachineSampled F desc crs κ C).handle
        (.inr (.inr (.inl (.deliverPK pk))))).run st)).map
        (fun y => (pvwExecWire.reply (.inr (.inr (.inl (.deliverPK pk)))) y.1,
          CRFlat.ofState (F.toPrimeOrderGroupFamily.elemLenBound desc) y.2)) =
      (sampleExpQuad F.toPrimeOrderGroupFamily κ desc).eval.map fun e =>
        crFlatStep F desc crs C (.inr (.inr (.inl (.deliverPK pk))))
          (CRFlat.ofState (F.toPrimeOrderGroupFamily.elemLenBound desc) st) e := by
  obtain ⟨H, U, V, rfl⟩ := hcrs
  obtain ⟨sm, sct⟩ := st
  rcases sm with _ | ⟨m₀, m₁⟩ <;> cases sct
  case some.none =>
    by_cases ha : F.isElem (desc, pk.a) = true <;> by_cases hb : F.isElem (desc, pk.b) = true
    · obtain ⟨A, _, hA⟩ := F.exists_decode_eq_some_of_isElem ha
      obtain ⟨B_el, _, hB_el⟩ := F.exists_decode_eq_some_of_isElem hb
      have hpkEq : pk = { a := F.encode desc A, b := F.encode desc B_el } := by rw [hA, hB_el]
      uc_norm [pvwFixedCRSMachineSampled, sanitizePVWState, pvwStep, pvwSampleEncPairSampled,
        h1, h0, ↓reduceIte, pvwExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net,
        CRFlat.ofState, StateT.run, hpkEq, DecodablePrimeOrderGroupFamily.isElem_encode,
        Bool.and_self, clampCRS_encode, pvwClampRecvMsg_encode, Option.map_none, Option.map_some,
        Option.map_map, crFlatStep, crNetStep, crNetReplyOf, otNetKind, pvwOTNetQElim,
        Sum.elim_inl, Sum.elim_inr, crDeliverPKNow, pvwOTNetQPK, Option.isSome_some,
        Option.isSome_none, Option.getD_none, decide_true, not_false_eq_true, Bool.not_false,
        Bool.or_true, sampleExpQuad, Nat.mod_mod_of_dvd _ (dvd_refl _)]
      peel_binds s₀ t₀ s₁ t₁
      rw [pvwEncryptPair_mod F.toPrimeOrderGroupFamily desc H U V A B_el]
      simp only [ZMod.val_natCast, Option.getD_some, pvwClampSendMsg_idem]
    all_goals simp [h0, h1, ha, hb]
  all_goals simp [h0]

private theorem map_pvwFixedStep_cr (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    {crs : CRSTriple} (hcrs : ∃ H U V : F.Carrier desc,
      crs = { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V })
    {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ C) (κ : ℕ) (q : PVWExecQ) (st : PVWState) :
    (Machine.closeEval (((pvwFixedCRSMachineSampled F desc crs κ C).handle q).run st)).map
        (fun y => (pvwExecWire.reply q y.1,
          CRFlat.ofState (F.toPrimeOrderGroupFamily.elemLenBound desc) y.2)) =
      (sampleExpQuad F.toPrimeOrderGroupFamily κ desc).eval.map fun e =>
        crFlatStep F desc crs C q
          (CRFlat.ofState (F.toPrimeOrderGroupFamily.elemLenBound desc) st) e := by
  rcases q with ⟨i, x⟩ | (iq | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩)
  · fin_cases i
    · by_cases h0 : (0 : Fin 2) ∈ C
      · simp [h0]
      · rcases x with m | _ | _ <;> cases hsm : st.senderMsgs <;> simp [h0, hsm]
    · simp [h1]
  · simp
  · simp [h1]
  · by_cases h0 : (0 : Fin 2) ∈ C
    · simp [h0]
    · exact map_pvwFixedStep_cr_deliverPK F desc hcrs h0 h1 κ pk st
  · by_cases h0 : (0 : Fin 2) ∈ C <;> cases hct : st.senderCT <;> simp [h0, hct]
  · simp [h1]
  · simp [h1]
  · by_cases hi : i ∈ C <;> simp [hi]
  · simp

end CRStepMap

private theorem computable_otNetReply_raw {α : Type} {enc : α ↪ List Bool} {r : α → PVWNetR}
    (hr : ComputableInPolyTime r enc pvwOTRawNetPort.reply) :
    ComputableInPolyTime (fun a => pvwOTRealNetPort.reply (.inr (.inl (r a)))) enc encBits :=
  ((ComputableInPolyTime.sumInr fotBoolPartyPort.reply
      (encSum pvwOTRawNetPort.reply (encSum (encSilentOption encCRSTriple) encCRSTriple))).comp
    ((ComputableInPolyTime.sumInl pvwOTRawNetPort.reply
      (encSum (encSilentOption encCRSTriple) encCRSTriple)).comp hr)).encoding_comp

private theorem computable_otNetReply_crs {α : Type} {enc : α ↪ List Bool}
    {r : α → Option CRSTriple ⊕ CRSTriple}
    (hr : ComputableInPolyTime r enc (encSum (encSilentOption encCRSTriple) encCRSTriple)) :
    ComputableInPolyTime (fun a => pvwOTRealNetPort.reply (.inr (.inr (r a)))) enc encBits :=
  ((ComputableInPolyTime.sumInr fotBoolPartyPort.reply
      (encSum pvwOTRawNetPort.reply (encSum (encSilentOption encCRSTriple) encCRSTriple))).comp
    ((ComputableInPolyTime.sumInr pvwOTRawNetPort.reply
      (encSum (encSilentOption encCRSTriple) encCRSTriple)).comp hr)).encoding_comp

private theorem computable_crNetReply (F : PrimeOrderGroupFamily) (C : Finset (Fin 2))
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {crs : α → CRSTriple}
    {g : α → CRFlat} {i : α → Fin 2} {k : α → Fin 8}
    (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hg : ComputableInPolyTime g enc encCRFlat)
    (hi : ComputableInPolyTime i enc (encFinite (Fin 2)))
    (hk : ComputableInPolyTime k enc (encFinite (Fin 8))) :
    ComputableInPolyTime (fun a => pvwOTRealNetPort.reply
      (crNetReplyOf F (desc a) (crs a) C (g a) (i a) (k a))) enc encBits := by
  refine ComputableInPolyTime.finite_cases
    (branch := fun c a => pvwOTRealNetPort.reply
      (crNetReplyOf F (desc a) (crs a) C (g a) (i a) c)) hk fun c => ?_
  fin_cases c <;> dsimp only [crNetReplyOf] <;> first
    | exact .const _
    | exact computable_otNetReply_crs (by realize_ppt)
    | exact computable_otNetReply_raw
        (by by_cases h0 : (0 : Fin 2) ∈ C <;> simp only [h0, ↓reduceIte] <;> realize_ppt)

private theorem computable_crPartyStep (C : Finset (Fin 2)) {α : Type} {enc : α ↪ List Bool}
    {iq : α → Fin 2 × OTInput Bool} {g : α → CRFlat}
    (hiq : ComputableInPolyTime iq enc fotBoolPartyPort.query)
    (hg : ComputableInPolyTime g enc encCRFlat) :
    ComputableInPolyTime (fun a => crPartyStep C (iq a) (g a)) enc (encProd encBits encCRFlat) := by
  realize_ppt [crPartyStep]

private theorem computable_crNetStep (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    {α : Type} {enc : α ↪ List Bool} {desc : α → F.Desc} {crs : α → CRSTriple}
    {nq : α → RoutedNetQ 2 (OTInput Bool) PVWFullNetQ} {g : α → CRFlat}
    {e : α → ExpQuad}
    (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hnq : ComputableInPolyTime nq enc pvwOTRealNetPort.query)
    (hg : ComputableInPolyTime g enc encCRFlat)
    (he : ComputableInPolyTime e enc encExpQuad) :
    ComputableInPolyTime (fun a => crNetStep F (desc a) (crs a) C (nq a) (g a) (e a))
      enc (encProd encBits encCRFlat) := by
  have _ := computable_crNetReply F.toPrimeOrderGroupFamily C hdesc hcrs hg
    (i := fun a => otNetParty (nq a)) (k := fun a => otNetKind (nq a))
    (by realize_ppt) (by realize_ppt)
  realize_ppt [crNetStep, crDeliverPKNow]

private theorem length_crFlatStep_le (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (C : Finset (Fin 2)) (q : PVWExecQ) (g : CRFlat) (e : ExpQuad) :
    (crFlatStep F desc crs C q g e).1.length ≤
        9 * F.toPrimeOrderGroupFamily.elemLenBound desc + 12 ∧
      (encCRFlat (crFlatStep F desc crs C q g e).2).length ≤
        (encCRFlat g).length + (9 * F.toPrimeOrderGroupFamily.elemLenBound desc + 16) := by
  let B := F.toPrimeOrderGroupFamily.elemLenBound desc
  rcases q with iq | nq
  · refine ⟨(length_fotBoolPartyPort_reply_le _).trans (by omega), ?_⟩
    simp only [crFlatStep, crPartyStep, length_encCRFlat]
    omega
  · have hfits : PVWOTReplyFits B
        (crNetReplyOf F.toPrimeOrderGroupFamily desc crs C g (otNetParty nq) (otNetKind nq)) := by
      generalize otNetKind nq = k
      fin_cases k <;> first
        | trivial
        | exact length_clampCRS_le B crs
        | (simp only [crNetReplyOf]
           split_ifs <;> first
             | trivial
             | exact length_pvwClampSendMsg_le B g.ct
             | exact length_clampCRS_le B crs)
    refine ⟨length_pvwOTRealNetPort_reply_le hfits, ?_⟩
    simp only [crFlatStep, crNetStep, length_encCRFlat]
    split_ifs
    · obtain ⟨h1, h2, h3, h4⟩ := length_pvwClampSendMsg_le B
        (pvwEncryptPair F.toPrimeOrderGroupFamily desc (clampCRS B crs) (pvwOTNetQPK nq)
          e.s₀ e.t₀ e.s₁ e.t₁ ⟨g.m₀, g.m₁⟩)
      dsimp only [B] at h1 h2 h3 h4
      rw [length_encPVWSendMsg]
      omega
    · omega

private theorem computable_crFlatStep (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2)) :
    let eH := encHandlerCall (encProd F.toPrimeOrderGroupFamily.encDDHInput encBits)
      (encFinite pvwExecWire.Channel) encCRFlat
    ComputableInPolyTime
      (fun z : ((F.toPrimeOrderGroupFamily.DDHInput × List Bool) ×
          (pvwExecWire.Channel × List Bool) × CRFlat) × ExpQuad =>
        crFlatStep F z.1.1.1.groupParameters (ddhCRS F.toPrimeOrderGroupFamily z.1.1.1) C
          (pvwExecWire.decodeQuery z.1.2.1.1 z.1.2.1.2) z.1.2.2 z.2)
      (encProd eH encExpQuad) (encProd encBits encCRFlat) :=
  let Fp := F.toPrimeOrderGroupFamily
  computable_flatExecStep
    (encArg := encProd Fp.encDDHInput encBits) (encFlat := encCRFlat)
    (fun a q g e => crFlatStep F a.1.groupParameters (ddhCRS Fp a.1) C q g e)
    (fun _ hiq hg _ => computable_crPartyStep C hiq hg)
    (fun {α enc a _ _ _} ha hnq hg he => by
      have hx : ComputableInPolyTime (fun z => (a z).1) enc Fp.encDDHInput := by realize_ppt
      exact computable_crNetStep F C (Fp.encDDHInput_groupParameters_polyTime hx)
        (by realize_ppt) hnq hg he)

private theorem isPPT_pvwDDHDistinguisherSampled_cr (F : DecodablePrimeOrderGroupFamily)
    {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ C) {Z : PVWEnvironment}
    {draw : Computational.Sampler} (hZ : Z.IsPPT fotBoolPartyPort pvwOTRealNetPort)
    (hdraw : IsPPTOn encUnary encBits draw) :
    (pvwDDHDistinguisherSampled F C Z draw).IsPPT := by
  let Fp := F.toPrimeOrderGroupFamily
  have _ := Fp.computableInPolyTime_elemLenBound (Fp.encDDHInput_groupParameters_polyTime .id')
  have hclosed := isPPTOn_flatMachine_run Fp (encProd Fp.encDDHInput encBits) encCRFlat
    Prod.fst Prod.snd
    (fun a => pvwFixedCRSMachineSampled F a.1.groupParameters (ddhCRS Fp a.1) a.1.secParam C)
    (fun a => CRFlat.ofState (Fp.elemLenBound a.1.groupParameters))
    (fun _ => {}) (fun _ => rfl) ⟨false, false, false, false, ⟨⟨[], []⟩, ⟨[], []⟩⟩⟩
    (fun _ => rfl)
    (fun a q g e => crFlatStep F a.1.groupParameters (ddhCRS Fp a.1) C q g e)
    (fun x => 9 * Fp.elemLenBound x.groupParameters + 16) (by realize_ppt) hZ
    (.fst Fp.encDDHInput encBits) (.snd Fp.encDDHInput encBits) (computable_crFlatStep F C)
    (fun a q s => map_pvwFixedStep_cr F a.1.groupParameters
      ⟨a.1.leftPublic, a.1.rightPublic, a.1.candidateShared, rfl⟩ h1 a.1.secParam q s)
    (fun a q g e => length_crFlatStep_le F a.1.groupParameters (ddhCRS Fp a.1) C q g e)
    (fun x => by
      dsimp only [pvwDDHReplyBound]
      omega)
  refine (IsPPTOn.bind_with
      (second := fun (x : Fp.DDHInput) (z : List Bool) =>
        (pvwFixedCRSMachineSampled F x.groupParameters (ddhCRS Fp x) x.secParam C).run
          (Z x.secParam z))
      (hdraw.preprocess (Fp.encDDHInput_secParam_polyTime .id')) hclosed).congr
    fun x => by simp only [pvwDDHDistinguisherSampled, h1, ↓reduceIte, ddhCRS, Fp]

/-! ### Branch 2 (`1 ∉ C`): flat state and oracle for `pvwBothHonestMachineSampled` -/

/-- Flat state for `pvwBothHonestMachineSampled` (`1 ∉ C`). -/
private structure BHFlat : Type where
  hasMsgs : Bool
  m₀ : Bool
  m₁ : Bool
  hasBit : Bool
  bit : Bool
  hasOut : Bool
  outDelivered : Bool
  outBit : Bool
  hasCT : Bool
  ct : PVWSendMsg

private enc_structure encBHFlat : BHFlat where
  hasMsgs : encBool, m₀ : encBool, m₁ : encBool, hasBit : encBool, bit : encBool,
  hasOut : encBool, outDelivered : encBool, outBit : encBool, hasCT : encBool, ct : encPVWSendMsg

private theorem length_encBHFlat (g : BHFlat) :
    (encBHFlat g).length = (encPVWSendMsg g.ct).length + 27 := by
  simp only [encBHFlat_apply, encBHFlatFields, length_encProd, encBool_apply,
    List.length_singleton]
  omega

private def BHFlat.ofState (st : PVWBothHonestState) : BHFlat :=
  { hasMsgs := st.senderMsgs.isSome
    m₀ := match st.senderMsgs with | some m => m.m₀ | none => false
    m₁ := match st.senderMsgs with | some m => m.m₁ | none => false
    hasBit := st.recvBit.isSome
    bit := st.recvBit.getD false
    hasOut := st.recvOut.isSome
    outDelivered := match st.recvOut with | some (.delivered _) => true | _ => false
    outBit := match st.recvOut with | some (.delivered v) => v | _ => false
    hasCT := st.senderCT.isSome
    ct := st.senderCT.getD ⟨⟨[], []⟩, ⟨[], []⟩⟩ }

private def bhSendNow (iq : Fin 2 × OTInput Bool) (hasMsgs : Bool) : Bool :=
  decide (iq.1 = 0) && !hasMsgs && (match iq.2 with | .send _ => true | _ => false)

private def bhChooseNow (iq : Fin 2 × OTInput Bool) (hasBit : Bool) : Bool :=
  decide (iq.1 ≠ 0) && !hasBit && (match iq.2 with | .choose _ => true | _ => false)

private def bhChooseBit : OTInput Bool → Bool
  | .choose b => b
  | _ => false

private def bhPartyReplyWord (iq : Fin 2 × OTInput Bool) (hasOut outDel outBit : Bool) :
    List Bool :=
  fotBoolPartyPort.reply
    (if iq.1 = 0 then none
     else match iq.2 with
       | .query => if hasOut then some (if outDel then .delivered outBit else .aborted) else none
       | _ => none)

private def bhPartyStep (iq : Fin 2 × OTInput Bool) (g : BHFlat) : List Bool × BHFlat :=
  (bhPartyReplyWord iq g.hasOut g.outDelivered g.outBit,
    { hasMsgs := g.hasMsgs || bhSendNow iq g.hasMsgs
      m₀ := if bhSendNow iq g.hasMsgs then (crSendMsgs iq.2).m₀ else g.m₀
      m₁ := if bhSendNow iq g.hasMsgs then (crSendMsgs iq.2).m₁ else g.m₁
      hasBit := g.hasBit || bhChooseNow iq g.hasBit
      bit := if bhChooseNow iq g.hasBit then bhChooseBit iq.2 else g.bit
      hasOut := g.hasOut
      outDelivered := g.outDelivered
      outBit := g.outBit
      hasCT := g.hasCT
      ct := g.ct })

private noncomputable def bhNetReplyOf (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (pk₀ : PVWRecvMsg) (g : BHFlat) : Fin 8 → RoutedNetR (OTOutput Bool) PVWFullNetR
  | 0 => .inl none
  | 1 => .inr (.inl (.pk (if g.hasBit then some (pvwClampRecvMsg (F.elemLenBound desc) pk₀)
      else none)))
  | 2 => .inr (.inl .ack)
  | 3 => .inr (.inl (.ct (if g.hasCT then some (pvwClampSendMsg (F.elemLenBound desc) g.ct)
      else none)))
  | 4 => .inr (.inl .ack)
  | 5 => .inr (.inl .ack)
  | 6 => .inr (.inr (.inl none))
  | 7 => .inr (.inr (.inr (clampCRS (F.elemLenBound desc) crs)))

private noncomputable def bhDeliverPKNow (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (pk₀ : PVWRecvMsg) (k : Fin 8) (g : BHFlat) (pk : PVWRecvMsg) : Bool :=
  decide (k = 2) && g.hasMsgs && !g.hasCT && g.hasBit &&
    (pk == pvwClampRecvMsg (F.elemLenBound desc) pk₀)

private def bhDeliverCTNow (k : Fin 8) (g : BHFlat) (ct : PVWSendMsg) : Bool :=
  decide (k = 4) && !g.hasOut && g.hasMsgs && g.hasBit && g.hasCT && (g.ct == ct)

private def bhAbortNow (k : Fin 8) (g : BHFlat) : Bool :=
  decide (k = 5) && !g.hasOut

private noncomputable def bhNetStep (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (pk₀ : PVWRecvMsg) (nq : RoutedNetQ 2 (OTInput Bool) PVWFullNetQ) (g : BHFlat)
    (e : ExpQuad) : List Bool × BHFlat :=
  let B := F.elemLenBound desc
  let k := otNetKind nq
  let dpk := bhDeliverPKNow F desc pk₀ k g (pvwOTNetQPK nq)
  let dct := bhDeliverCTNow k g (pvwOTNetQCT nq)
  let ab := bhAbortNow k g
  (pvwOTRealNetPort.reply (bhNetReplyOf F desc crs pk₀ g k),
    { hasMsgs := g.hasMsgs
      m₀ := g.m₀
      m₁ := g.m₁
      hasBit := g.hasBit
      bit := g.bit
      hasOut := g.hasOut || dct || ab
      outDelivered := if dct then true else if ab then false else g.outDelivered
      outBit := if dct then (if g.bit then g.m₁ else g.m₀) else g.outBit
      hasCT := g.hasCT || dpk
      ct := if dpk then
          pvwClampSendMsg B
            (pvwEncryptPair F desc (clampCRS B crs) (pvwClampRecvMsg B pk₀)
              e.s₀ e.t₀ e.s₁ e.t₁ ⟨g.m₀, g.m₁⟩)
        else g.ct })

private noncomputable def bhFlatStep (F : PrimeOrderGroupFamily) (desc : F.Desc) (crs : CRSTriple)
    (pk₀ : PVWRecvMsg) : PVWExecQ → BHFlat → ExpQuad → List Bool × BHFlat
  | .inl iq, g, _ => bhPartyStep iq g
  | .inr nq, g, e => bhNetStep F desc crs pk₀ nq g e

section BHStepMap

attribute [local simp] pvwBothHonestMachineSampled bhFlatStep bhPartyStep bhPartyReplyWord
  bhSendNow bhChooseNow bhChooseBit crSendMsgs bhNetStep bhNetReplyOf bhDeliverPKNow
  bhDeliverCTNow bhAbortNow otNetKind pvwOTNetQPK pvwOTNetQCT otNetParty pvwOTNetQElim Sum.elim_inl
  Sum.elim_inr BHFlat.ofState pvwExecWire WordInterface.exec WordInterface.sum WordInterface.net
  StateT.run Machine.closeEval_pure ProbComp.eval_pure PMF.pure_map PMF.map_comp
  map_const_sampleExpQuad Function.comp_def beq_eq_decide OTMessages.select

private theorem map_pvwBothHonestStep_deliverPK (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {crs : CRSTriple} (hcrs : ∃ H U V : F.Carrier desc,
      crs = { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V })
    (κ : ℕ) {pk₀ : PVWRecvMsg}
    (hpk₀ : ∃ A B : F.Carrier desc, pk₀ = { a := F.encode desc A, b := F.encode desc B })
    (pk : PVWRecvMsg) (st : PVWBothHonestState) :
    (Machine.closeEval (((pvwBothHonestMachineSampled F desc crs κ pk₀ false).handle
        (.inr (.inr (.inl (.deliverPK pk))))).run st)).map
        (fun y => (pvwExecWire.reply (.inr (.inr (.inl (.deliverPK pk)))) y.1,
          BHFlat.ofState y.2)) =
      (sampleExpQuad F κ desc).eval.map fun e =>
        bhFlatStep F desc crs pk₀ (.inr (.inr (.inl (.deliverPK pk)))) (.ofState st) e := by
  obtain ⟨H, U, V, rfl⟩ := hcrs
  obtain ⟨A, B_el, rfl⟩ := hpk₀
  rcases st with ⟨_ | ⟨m₀, m₁⟩, _ | c₀, _ | b, ro⟩
  case some.none.some =>
    by_cases hpk : pk = { a := F.encode desc A, b := F.encode desc B_el }
    · uc_norm [pvwBothHonestMachineSampled, pvwSampleEncPairSampled, pvwClampRecvMsg_encode,
        pvwExecWire, WordInterface.exec, WordInterface.sum, WordInterface.net, BHFlat.ofState,
        StateT.run, Option.isSome_some, Option.isSome_none, Option.getD_some, Option.getD_none,
        hpk, BEq.rfl, Bool.and_self, Bool.and_true, Bool.false_and, Bool.or_false, Bool.or_true,
        Bool.not_false, Bool.false_eq_true, ↓reduceIte, ↓dreduceIte, clampCRS_encode,
        bhFlatStep, bhNetStep, bhNetReplyOf, otNetKind, pvwOTNetQElim, Sum.elim_inl, Sum.elim_inr,
        bhDeliverCTNow, bhAbortNow, bhDeliverPKNow, pvwOTNetQCT, pvwOTNetQPK, Fin.reduceEq,
        decide_false, decide_true, sampleExpQuad]
      peel_binds s₀ t₀ s₁ t₁
      rw [pvwEncryptPair_mod F desc H U V A B_el]
      simp only [ZMod.val_natCast]
    · simp [pvwClampRecvMsg_encode, hpk]
  all_goals simp

private theorem map_pvwBothHonestStep (F : PrimeOrderGroupFamily) (desc : F.Desc)
    {crs : CRSTriple} (hcrs : ∃ H U V : F.Carrier desc,
      crs = { h := F.encode desc H, u := F.encode desc U, v := F.encode desc V })
    (κ : ℕ) {pk₀ : PVWRecvMsg}
    (hpk₀ : ∃ A B : F.Carrier desc, pk₀ = { a := F.encode desc A, b := F.encode desc B })
    (q : PVWExecQ) (st : PVWBothHonestState) :
    (Machine.closeEval (((pvwBothHonestMachineSampled F desc crs κ pk₀ false).handle q).run
        st)).map (fun y => (pvwExecWire.reply q y.1, BHFlat.ofState y.2)) =
      (sampleExpQuad F κ desc).eval.map fun e =>
        bhFlatStep F desc crs pk₀ q (.ofState st) e := by
  rcases q with ⟨i, x⟩ | nq
  · obtain ⟨sm, sct, rb, ro⟩ := st
    by_cases hi : i = 0
    · subst hi
      rcases x with m | b | _ <;> rcases sm with _ | m₀ <;> simp
    · rcases x with m | b | _
      · simp [hi]
      · rcases rb with _ | b₀ <;> simp [hi]
      · rcases ro with _ | (_ | v) <;> simp [hi]
  · rcases nq with iq | (⟨⟩ | pk | ⟨⟩ | ct | ⟨⟩) | ⟨i, ⟨⟩⟩ | ⟨⟩
    · simp
    · rcases st with ⟨sm, sct, rb, ro⟩
      rcases rb with _ | b <;> simp
    · exact map_pvwBothHonestStep_deliverPK F desc hcrs κ hpk₀ pk st
    · rcases st with ⟨sm, sct, rb, ro⟩
      rcases sct with _ | c₀ <;> simp
    · rcases st with ⟨_ | ⟨m₀, m₁⟩, _ | c₀, _ | b, _ | o⟩
      case some.some.some.none =>
        by_cases hct : c₀ = ct <;> simp [hct]
      all_goals simp
    · rcases st with ⟨sm, sct, rb, ro⟩
      rcases ro with _ | o <;> simp
    · simp
    · simp

end BHStepMap

private theorem computable_bhPartyStep {α : Type} {enc : α ↪ List Bool}
    {iq : α → Fin 2 × OTInput Bool} {g : α → BHFlat}
    (hiq : ComputableInPolyTime iq enc fotBoolPartyPort.query)
    (hg : ComputableInPolyTime g enc encBHFlat) :
    ComputableInPolyTime (fun a => bhPartyStep (iq a) (g a)) enc (encProd encBits encBHFlat) := by
  realize_ppt [bhPartyStep]

private theorem computable_bhNetReply (F : PrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {desc : α → F.Desc} {crs : α → CRSTriple} {pk₀ : α → PVWRecvMsg} {g : α → BHFlat}
    {k : α → Fin 8}
    (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hpk₀ : ComputableInPolyTime pk₀ enc encPVWRecvMsg)
    (hg : ComputableInPolyTime g enc encBHFlat)
    (hk : ComputableInPolyTime k enc (encFinite (Fin 8))) :
    ComputableInPolyTime (fun a => pvwOTRealNetPort.reply
      (bhNetReplyOf F (desc a) (crs a) (pk₀ a) (g a) (k a))) enc encBits := by
  refine ComputableInPolyTime.finite_cases
    (branch := fun c a => pvwOTRealNetPort.reply
      (bhNetReplyOf F (desc a) (crs a) (pk₀ a) (g a) c)) hk fun c => ?_
  fin_cases c <;> dsimp only [bhNetReplyOf] <;> first
    | exact .const _
    | exact computable_otNetReply_raw (by realize_ppt)
    | exact computable_otNetReply_crs (by realize_ppt)

private theorem computable_bhNetStep (F : PrimeOrderGroupFamily) {α : Type} {enc : α ↪ List Bool}
    {desc : α → F.Desc} {crs : α → CRSTriple} {pk₀ : α → PVWRecvMsg}
    {nq : α → RoutedNetQ 2 (OTInput Bool) PVWFullNetQ} {g : α → BHFlat}
    {e : α → ExpQuad}
    (hdesc : ComputableInPolyTime desc enc F.encDesc)
    (hcrs : ComputableInPolyTime crs enc encCRSTriple)
    (hpk₀ : ComputableInPolyTime pk₀ enc encPVWRecvMsg)
    (hnq : ComputableInPolyTime nq enc pvwOTRealNetPort.query)
    (hg : ComputableInPolyTime g enc encBHFlat)
    (he : ComputableInPolyTime e enc encExpQuad) :
    ComputableInPolyTime (fun a => bhNetStep F (desc a) (crs a) (pk₀ a) (nq a) (g a) (e a))
      enc (encProd encBits encBHFlat) := by
  have _ := computable_bhNetReply F hdesc hcrs hpk₀ hg
    (k := fun a => otNetKind (nq a)) (by realize_ppt)
  realize_ppt [bhNetStep, bhDeliverPKNow, bhDeliverCTNow, bhAbortNow]

private theorem length_bhFlatStep_le (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (crs : CRSTriple) (pk₀ : PVWRecvMsg) (q : PVWExecQ) (g : BHFlat) (e : ExpQuad) :
    (bhFlatStep F desc crs pk₀ q g e).1.length ≤ 9 * F.elemLenBound desc + 12 ∧
      (encBHFlat (bhFlatStep F desc crs pk₀ q g e).2).length ≤
        (encBHFlat g).length + (9 * F.elemLenBound desc + 31) := by
  let B := F.elemLenBound desc
  rcases q with iq | nq
  · refine ⟨(length_fotBoolPartyPort_reply_le _).trans (by omega), ?_⟩
    simp only [bhFlatStep, bhPartyStep, length_encBHFlat]
    omega
  · have hfits : PVWOTReplyFits B (bhNetReplyOf F desc crs pk₀ g (otNetKind nq)) := by
      generalize otNetKind nq = k
      fin_cases k <;> first
        | trivial
        | exact length_clampCRS_le B crs
        | (simp only [bhNetReplyOf]
           split_ifs <;> first
             | trivial
             | exact length_pvwClampRecvMsg_le B pk₀
             | exact length_pvwClampSendMsg_le B g.ct)
    refine ⟨length_pvwOTRealNetPort_reply_le hfits, ?_⟩
    simp only [bhFlatStep, bhNetStep, length_encBHFlat]
    split_ifs
    · obtain ⟨h1, h2, h3, h4⟩ := length_pvwClampSendMsg_le B
        (pvwEncryptPair F desc (clampCRS B crs) (pvwClampRecvMsg B pk₀)
          e.s₀ e.t₀ e.s₁ e.t₁ ⟨g.m₀, g.m₁⟩)
      dsimp only [B] at h1 h2 h3 h4
      rw [length_encPVWSendMsg]
      omega
    · omega

private def ddhBHCRS (F : PrimeOrderGroupFamily) (x : F.DDHInput) (y : ℕ) : CRSTriple :=
  let wg := F.encode x.groupParameters (F.generator x.groupParameters)
  let wh := F.encode x.groupParameters x.leftPublic
  { h := wh
    u := F.smul (x.groupParameters, y, wg)
    v := F.smul (x.groupParameters, y, wh) }

private def ddhBHPK (F : PrimeOrderGroupFamily) (x : F.DDHInput) : PVWRecvMsg :=
  { a := F.encode x.groupParameters x.rightPublic
    b := F.encode x.groupParameters x.candidateShared }

private theorem computable_bhFlatStep (F : PrimeOrderGroupFamily) :
    let eH := encHandlerCall (encProd (encProd F.encDDHInput encNat) encBits)
      (encFinite pvwExecWire.Channel) encBHFlat
    ComputableInPolyTime
      (fun z : (((F.DDHInput × ℕ) × List Bool) × (pvwExecWire.Channel × List Bool) × BHFlat) ×
          ExpQuad =>
        bhFlatStep F z.1.1.1.1.groupParameters (ddhBHCRS F z.1.1.1.1 z.1.1.1.2)
          (ddhBHPK F z.1.1.1.1) (pvwExecWire.decodeQuery z.1.2.1.1 z.1.2.1.2) z.1.2.2 z.2)
      (encProd eH encExpQuad) (encProd encBits encBHFlat) :=
  computable_flatExecStep
    (encArg := encProd (encProd F.encDDHInput encNat) encBits) (encFlat := encBHFlat)
    (fun a q g e => bhFlatStep F a.1.1.groupParameters (ddhBHCRS F a.1.1 a.1.2)
      (ddhBHPK F a.1.1) q g e)
    (fun _ hiq hg _ => computable_bhPartyStep hiq hg)
    (fun {α enc a _ _ _} ha hnq hg he => by
      have hx : ComputableInPolyTime (fun z => (a z).1.1) enc F.encDDHInput := by realize_ppt
      have hy : ComputableInPolyTime (fun z => (a z).1.2) enc encNat := by realize_ppt
      have hdesc := F.encDDHInput_groupParameters_polyTime hx
      have hwg := PrimeOrderGroupFamily.computableInPolyTime_encode_generator hdesc
      have hwh := F.encDDHInput_leftPublic_polyTime hx
      exact computable_bhNetStep F hdesc
        (encCRSTriple_mk_polyTime hwh (F.computableInPolyTime_smul.comp (hdesc.prod (hy.prod hwg)))
          (F.computableInPolyTime_smul.comp (hdesc.prod (hy.prod hwh))))
        (encPVWRecvMsg_mk_polyTime (F.encDDHInput_rightPublic_polyTime hx)
          (F.encDDHInput_candidateShared_polyTime hx))
        hnq hg he)

private theorem isPPT_pvwDDHDistinguisherSampled_bh (F : DecodablePrimeOrderGroupFamily)
    {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∉ C) {Z : PVWEnvironment}
    {draw : Computational.Sampler} (hZ : Z.IsPPT fotBoolPartyPort pvwOTRealNetPort)
    (hdraw : IsPPTOn encUnary encBits draw) :
    (pvwDDHDistinguisherSampled F C Z draw).IsPPT := by
  let Fp := F.toPrimeOrderGroupFamily
  have _ := Fp.computableInPolyTime_elemLenBound (Fp.encDDHInput_groupParameters_polyTime .id')
  have hclosed := isPPTOn_flatMachine_run Fp (encProd (encProd Fp.encDDHInput encNat) encBits)
    encBHFlat (fun a => a.1.1) Prod.snd
    (fun a => pvwBothHonestMachineSampled Fp a.1.1.groupParameters (ddhBHCRS Fp a.1.1 a.1.2)
      a.1.1.secParam (ddhBHPK Fp a.1.1) false)
    (fun _ => BHFlat.ofState) (fun _ => {}) (fun _ => rfl) (BHFlat.ofState {}) (fun _ => rfl)
    (fun a q g e => bhFlatStep Fp a.1.1.groupParameters (ddhBHCRS Fp a.1.1 a.1.2)
      (ddhBHPK Fp a.1.1) q g e)
    (fun x => 9 * Fp.elemLenBound x.groupParameters + 31) (by realize_ppt) hZ (by realize_ppt)
    (.snd (encProd Fp.encDDHInput encNat) encBits) (computable_bhFlatStep Fp)
    (fun a q s => map_pvwBothHonestStep Fp a.1.1.groupParameters
      ⟨a.1.1.leftPublic, (a.1.2 : ZMod (Fp.order a.1.1.groupParameters)) •
          Fp.generator a.1.1.groupParameters,
        (a.1.2 : ZMod (Fp.order a.1.1.groupParameters)) • a.1.1.leftPublic,
        by simp [ddhBHCRS, Fp.smul_encode]⟩
      a.1.1.secParam ⟨a.1.1.rightPublic, a.1.1.candidateShared, rfl⟩ q s)
    (fun a q g e => length_bhFlatStep_le Fp a.1.1.groupParameters (ddhBHCRS Fp a.1.1 a.1.2)
      (ddhBHPK Fp a.1.1) q g e)
    (fun x => by
      dsimp only [pvwDDHReplyBound]
      omega)
  refine (IsPPTOn.bind_with
      (second := fun (x : Fp.DDHInput) (y : ℕ) => do
        let z ← draw x.secParam
        (pvwBothHonestMachineSampled Fp x.groupParameters (ddhBHCRS Fp x y)
          x.secParam (ddhBHPK Fp x) false).run (Z x.secParam z))
      (Fp.isPPTOn_sampleExp (Fp.encDDHInput_secParam_polyTime .id')
        (Fp.encDDHInput_groupParameters_polyTime .id'))
      ((hdraw.preprocess (Fp.encDDHInput_secParam_polyTime
        (.fst Fp.encDDHInput encNat))).bind_with hclosed)).congr
    fun x => by simp only [pvwDDHDistinguisherSampled, h1, ↓reduceIte, ddhBHCRS, ddhBHPK, Fp]

/-- The DDH distinguisher `pvwDDHDistinguisherSampled F C Z draw` is uniform strict PPT
(#8377, #5293) for every strict-PPT environment `Z` over `fotBoolPartyPort` and `pvwOTRealNetPort`
and every strict-PPT sampler `draw` of the auxiliary word. -/
theorem isPPT_pvwDDHDistinguisherSampled (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    {Z : PVWEnvironment} {draw : Computational.Sampler}
    (hZ : Z.IsPPT fotBoolPartyPort pvwOTRealNetPort) (hdraw : IsPPTOn encUnary encBits draw) :
    (pvwDDHDistinguisherSampled F C Z draw).IsPPT := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · exact isPPT_pvwDDHDistinguisherSampled_cr F h1 hZ hdraw
  · exact isPPT_pvwDDHDistinguisherSampled_bh F h1 hZ hdraw

/-! ### Source and target profiles -/

/-- Real-world computational UC profile for `pvwOTProtocol F d` with control port `control`
(#8377, #5293). It uses `pvwOTRealNetPort`, admits every strict-PPT adversary, and admits the
testers that satisfy `Computational.AdversaryCap` (the reply cap that lets the adversary be
absorbed into `pvwDDHDistinguisherSampled`). -/
@[expose] def pvwOTSource {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR) :
    Computational.Profile 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR AdvQ AdvR :=
  (Computational.Profile.all pvwOTRealNetPort).withAdversaryCap fotBoolPartyPort control

/-- Ideal-world computational UC profile for `(fot Bool).toProtocol` over arbitrary control port
types (#8377, #5293). It uses `fotBoolIdealNetPort` and imposes no condition other than strict
PPT. -/
@[expose] def pvwOTTarget (AdvQ AdvR : Type) :
    Computational.Profile 2 (OTInput Bool) (OTOutput Bool) OTBackdoor OTBackdoorReply
      AdvQ AdvR :=
  Computational.Profile.all fotBoolIdealNetPort

/-- The dummy adversary is eligible under `pvwOTSource`. -/
theorem pvwOTSource_eligible_dummy :
    (pvwOTSource pvwOTRealNetPort).Eligible pvwOTRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
        (RoutedNetR (OTOutput Bool) PVWFullNetR)) :=
  ⟨Adversary.isPPT_dummyAdversary 2 pvwOTRealNetPort, trivial⟩

private theorem pvwOTSource_adversaryCap_dummy (C : Finset (Fin 2)) (Z : PVWEnvironment) :
    Computational.AdversaryCap fotBoolPartyPort pvwOTRealNetPort pvwOTRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
        (RoutedNetR (OTOutput Bool) PVWFullNetR)) C Z := by
  apply Computational.ReplyCap.of_global
  simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
    Machine.isReplyBounded_id (n := 2) (WordInterface.exec fotBoolPartyPort pvwOTRealNetPort)

/-- Every strict-PPT environment is admitted by `pvwOTSource` when paired with the dummy adversary,
for every corruption set. -/
theorem pvwOTSource_tests_dummy (C : Finset (Fin 2)) {Z : PVWEnvironment}
    (hZ : Z.IsPPT fotBoolPartyPort pvwOTRealNetPort) :
    (pvwOTSource pvwOTRealNetPort).Tests fotBoolPartyPort pvwOTRealNetPort
      (dummyAdversary 2 (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
        (RoutedNetR (OTOutput Bool) PVWFullNetR)) C Z :=
  ⟨hZ, trivial, pvwOTSource_adversaryCap_dummy C Z⟩

/-! ### Closeness for every corruption set and the designated witnesses -/

private theorem pvwOT_close_dummy (F : DecodablePrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n))) (C : Finset (Fin 2))
    (Z : PVWEnvironment)
    (hD : ∀ draw : Computational.Sampler, IsPPTOn encUnary encBits draw →
      (pvwDDHDistinguisherSampled F C Z draw).IsPPT) :
    Computational.Close (exec (pvwOTProtocol F d) (dummyAdversary 2 _ _) C Z)
      (exec (fot Bool).toProtocol (pvwOTSim F d) C Z) := by
  intro draw hdraw
  have hle := advantage_pvwOT_dummy_sampled_le F d C Z draw
  by_cases h0 : (0 : Fin 2) ∈ C
  · by_cases h1 : (1 : Fin 2) ∈ C
    · simp only [h0, h1, ↓reduceIte] at hle
      exact negligible_of_le negligible_zero hle
    · simp only [h0, h1, ↓reduceIte] at hle
      exact negligible_of_le (negligible_const_div_two_pow 6) hle
  · simp only [h0, ↓reduceIte] at hle
    exact negligible_of_le
      (((hddh _ (hD draw hdraw)).add hddh.negligible_inv_order).add
        (negligible_const_div_two_pow 25)) hle

/-- **Designated computational UC witness for the dummy adversary** (original to this library,
#8377, #5293): pairs the dummy adversary directly with the simulator `pvwOTSim F d` (no
forwarding wrapper around the simulator), whose strict-PPT certificate is `pvwOTSim_isPPT`.
With `pvwOTSource_tests_dummy` it covers every strict-PPT environment over `fotBoolPartyPort` and
`pvwOTRealNetPort` and every corruption set. The notion, the model and the role of each hypothesis
are those of `pvwOT_emulatesOn_admissible_of_ddh`. -/
theorem pvwOTDummyWitness_of_ddh (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n))) :
    Computational.Witness fotBoolPartyPort pvwOTRealNetPort
      (pvwOTSource pvwOTRealNetPort)
      (pvwOTTarget (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
        (RoutedNetR (OTOutput Bool) PVWFullNetR))
      (pvwOTProtocol F d) (fot Bool).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 (OTInput Bool) PVWFullNetQ)
        (RoutedNetR (OTOutput Bool) PVWFullNetR)) (pvwOTSim F d) :=
  ⟨⟨pvwOTSim_isPPT F hd, trivial⟩, fun _ _ hZ => ⟨hZ.1, trivial⟩, fun C _ hZ =>
    pvwOT_close_dummy F d hddh C _ fun _ hdraw =>
      isPPT_pvwDDHDistinguisherSampled F C hZ.1 hdraw⟩

/-- **Designated computational UC witness for an arbitrary eligible adversary** (original to this
library, #8377, #5293): pairs a `pvwOTSource`-eligible adversary `A` (any strict-PPT adversary
over `pvwOTRealNetPort` and the control port `control`) with the simulator
`compSim (pvwOTSim F d) A`, whose strict-PPT certificate is `isPPT_compSim_pvwOTSim`. The notion,
the model and the role of each hypothesis are those of `pvwOT_emulatesOn_admissible_of_ddh`. -/
theorem pvwOTWitness_of_ddh (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n)))
    (A : ExecAdversary 2 (OTInput Bool) (OTOutput Bool) PVWFullNetQ PVWFullNetR AdvQ AdvR)
    (hA : (pvwOTSource control).Eligible control A) :
    Computational.Witness fotBoolPartyPort control (pvwOTSource control)
      (pvwOTTarget AdvQ AdvR) (pvwOTProtocol F d) (fot Bool).toProtocol A
      (compSim (pvwOTSim F d) A) :=
  (pvwOTDummyWitness_of_ddh F hd hddh).of_dummy
    ⟨isPPT_compSim_pvwOTSim F hd control hA.1, trivial⟩
    (fun C _ hZ => pvwOTSource_tests_dummy C (hZ.1.absorbAdversary_of_reachable hA.1 C hZ.2.2))
    (fun _ _ hZ _ => ⟨hZ.1, trivial⟩)

/-- **Computational UC emulation of `fot Bool` by the PVW08 dual-mode DDH 1-out-of-2 OT protocol,
for every control port `control`** (original to this library, #8377, #5293). Under DDH,
`pvwOTProtocol F d` realizes `(fot Bool).toProtocol` in the sense of `Computational.EmulatesOn`
from `pvwOTSource control` to `pvwOTTarget AdvQ AdvR`.

*Notion.* For every strict-PPT adversary `A` over `pvwOTRealNetPort`, the simulator is
`compSim (pvwOTSim F d) A`; it is strict PPT over `fotBoolIdealNetPort`, and for each of the four
corruption sets `C ⊆ Fin 2` and every admitted tester `Z` the executions
`exec (pvwOTProtocol F d) A C Z` and `exec (fot Bool).toProtocol (compSim (pvwOTSim F d) A) C Z`
are `Computational.Close`: negligible distinguishing advantage for every strict-PPT sampler of the
auxiliary input. The admitted testers are the strict-PPT environments over `fotBoolPartyPort` and
`control` that satisfy the reply cap `Computational.AdversaryCap` for `A` and `C`
(`pvwOTSource_tests_dummy`: every strict-PPT environment, when `A` is the dummy adversary).

*Model.* Static corruption, two parties, one session, in the `fcrs`-hybrid model with an
authenticated channel between sender `0` and receiver `1`, shifted-key dual-mode DDH encryption,
`F.isElem` validation on corrupt receiver keys, total decryption (`pvwDecrypt`), explicit abort
(`OTOutput.aborted`), and approximate exponent sampling (`PrimeOrderGroupFamily.sampleExp`), in
this library's pull-based uniform strict-PPT word model. No equivalence with ITM UC [Canetti2020]
is claimed, and no `Protocol.IsPPT` certificate is proved for `pvwOTProtocol`.

*Hypotheses.* `hd`: the setup `d` is computable in polynomial time from the unary security
parameter, because the simulator hard-wires it. `hddh`: DDH for the deterministic setup
`fun n => PMF.pure (d n)`; it bounds the honest-sender branch (`0 ∉ C`, via the explicit DDH
distinguisher `pvwDDHDistinguisherSampled F C (absorbAdversary C A Z) draw`, certified strict PPT
by `isPPT_pvwDDHDistinguisherSampled`, together with `(F.order (d κ))⁻¹` negligible by
`PrimeOrderGroupFamily.DDH.negligible_inv_order`). When the sender is corrupt (`0 ∈ C`),
`advantage_pvwOT_dummy_sampled_le` gives statistical closeness `0` (`C = {0, 1}`) or `6 / 2 ^ κ`
(`C = {0}`) without DDH. No hypothesis concerns the simulator or the distinguisher. -/
theorem pvwOT_emulatesOn_admissible_of_ddh (F : DecodablePrimeOrderGroupFamily) {d : ℕ → F.Desc}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    {AdvQ AdvR : Type} (control : WordPort AdvQ AdvR)
    (hddh : F.toPrimeOrderGroupFamily.DDH (fun n => PMF.pure (d n))) :
    Computational.EmulatesOn fotBoolPartyPort control (pvwOTSource control)
      (pvwOTTarget AdvQ AdvR) (pvwOTProtocol F d) (fot Bool).toProtocol :=
  fun A hA => ⟨compSim (pvwOTSim F d) A, pvwOTWitness_of_ddh F hd control hddh A hA⟩

end Cslib.Crypto.Protocols.UC
