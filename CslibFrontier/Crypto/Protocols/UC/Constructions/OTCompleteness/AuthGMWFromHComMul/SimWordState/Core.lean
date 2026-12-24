/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Sim
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordState.NetPPT
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupUpdate

/-!
# Word-State Straight-Line Simulator `authGMW2SimWord`

Defines the association-list word-state counterpart `authGMW2SimWord cap` of the straight-line
simulator `authGMW2Sim cap` (`AuthGMWFromHComMul.Sim`, #1212). The private state
`AGMWSimWordState` stores the shadow per-party control state as an `AGMW2HybridWordState` and the
shadow `fHComMul` state as an `HComMulWordState`, both carrying total `Decoder` codecs, so that
`AuthGMWFromHComMul.SimWordState` can certify uniform strict PPT without `Decoder.finite`
truncation.

Every handler branch mirrors `agmwSimNet` with `Bool`-valued guards, reading the shadow
commitment banks through `HComMulWordState.stepInput` and updating them through
`agmwSetBankOpenedWord`, `agmwSimCommitWord`, `agmwSimProveAndWord`, and the deterministic
backdoor step `agmwSimStepBackdoorWord`. The interpretation `AGMWSimWordState.toAGMWSimState` maps
word states to `AGMWSimState`; this file proves that every shadow-state helper commutes with it.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AGMWSimWordState`, `encAGMWSimWordState`, `agmwSimWordStateDecoder`:
  word state and total codec.
* `Cslib.Crypto.Protocols.UC.agmwSimNetWord`, `authGMW2SimWord`: word-state network handler and
  simulator.

## Main results

* `Cslib.Crypto.Protocols.UC.toHComMulState_agmwSetBankOpenedWord`,
  `toHComMulState_agmwSimCommitWord`, `toHComMulState_agmwSimProveAndWord`: the shadow
  `HComMulWordState` helpers commute with `HComMulWordState.toHComMulState`.

## Scope and guarantees

All definitions live in this library's two-party, static-corruption, pull-based UC model. No
equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

/-! ### Word state and codec -/

/-- Private word state of `authGMW2SimWord cap`. -/
structure AGMWSimWordState : Type where
  /-- Shadow per-party control word state. -/
  parties : AGMW2HybridWordState := {}
  /-- Shadow `fHComMul` word state. -/
  hm : HComMulWordState
  deriving DecidableEq, Repr

/-- Framed binary encoding and total decoder for `AGMWSimWordState`. -/
dec_structure encAGMWSimWordState agmwSimWordStateDecoder : AGMWSimWordState where
  parties : agmw2HybridWordStateDecoder, hm : hcomMulWordStateDecoder

/-- Initial word state for wire capacity `c` and static corruption set `C`. -/
@[expose] def AGMWSimWordState.init (c : ℕ) (C : Finset (Fin 2)) : AGMWSimWordState :=
  { hm := HComMulWordState.init (6 * c + 1) C }

/-- Interpret `AGMWSimWordState` as the simulator state `AGMWSimState`. -/
@[expose] def AGMWSimWordState.toAGMWSimState (s : AGMWSimWordState) : AGMWSimState :=
  { party := s.parties.toAGMW2HybridState, hm := s.hm.toHComMulState }

/-! ### Shadow `HComMulWordState` helpers -/

/-- Word-state counterpart of `agmwSetBankOpened`. -/
@[expose] def agmwSetBankOpenedWord (hm : HComMulWordState) (i : Fin 2) (ids : List ℕ)
    (val : Bool) : HComMulWordState :=
  let bk := hm.hcomAnd.hcom.bank i
  { hm with
    hcomAnd := { hm.hcomAnd with
      hcom := hm.hcomAnd.hcom.setBank i { bk with opened := (ids, val) :: bk.opened } } }

/-- Word-state counterpart of `agmwSimCommit`. -/
@[expose] def agmwSimCommitWord (i : Fin 2) (id : ℕ) (hm : HComMulWordState) : HComMulWordState :=
  (hm.stepInput i (.commit id false)).2

/-- Whether an AND-proof slot is `.idle`. -/
@[expose] def agmwAndSlotIdle : AndSlotState → Bool
  | .idle => true
  | _ => false

/-- Word-state counterpart of `agmwSimProveAnd`. -/
@[expose] def agmwSimProveAndWord (i : Fin 2) (idA idB idD : ℕ) (hm : HComMulWordState) :
    HComMulWordState :=
  let h := hm.hcomAnd
  if i = 0 then
    if agmwAndSlotIdle ((h.andSlots0.lookup idD).getD .idle) then
      { hm with hcomAnd := { h with andSlots0 := (idD, .pending idA idB) :: h.andSlots0 } }
    else hm
  else if agmwAndSlotIdle ((h.andSlots1.lookup idD).getD .idle) then
    { hm with hcomAnd := { h with andSlots1 := (idD, .pending idA idB) :: h.andSlots1 } }
  else hm

/-- Deterministic word-state `computeMul` step, storing dummy shares `(false, false)` when both
parties are honest. -/
@[expose] def agmwSimComputeMulWord (s : HComMulWordState) (mId : ℕ) (cs : Bool) :
    HComMulWordState :=
  if (decide (mId < s.cap) && (s.flags.shares.lookup mId).isNone &&
      !(s.flags.abort0.contains mId && s.flags.abort1.contains mId)) = true then
    match s.req0.lookup mId, s.req1.lookup mId with
    | some sp0, some sp1 =>
      if sp0 = sp1 then
        match s.hcomAnd.hcom.bank0.bits.lookup sp0.idA,
            s.hcomAnd.hcom.bank1.bits.lookup sp0.idB with
        | some a, some b =>
          s.addShares mId (if s.corrupt0 then (cs, cs ^^ (a && b))
            else if s.corrupt1 then (cs ^^ (a && b), cs) else (false, false))
        | _, _ => s
      else s
    | _, _ => s
  else s

/-- Word-state counterpart of `agmwSimStepBackdoor`. -/
@[expose] def agmwSimStepBackdoorWord (q : HComMulBackdoor) (s : HComMulWordState) :
    HComMulBackR × HComMulWordState :=
  match q with
  | .computeMul mId cs => (.ack, agmwSimComputeMulWord s mId cs)
  | q => s.stepBackdoorWith false q

/-- Word-state counterpart of `agmwCorruptVote`. -/
@[expose] def agmwCorruptVoteWord (hm : HComMulWordState) (j : Fin 2) (w : ℕ) :
    AuthGMWWireOp 2 → AuthGMWInput 2
  | .input owner =>
    .commitInput w owner (if j = owner then
      ((hm.hcomAnd.hcom.bank j).bits.lookup (agmwSlotShare w)).getD false else false)
  | .gate g => .gate w g

/-- Word-state counterpart of `agmwCheckPeerPure`. -/
@[expose] def agmwCheckPeerWord (i : Fin 2) (hm : HComMulWordState) (w : ℕ)
    (op : AuthGMWWireOp 2) : Bool :=
  match agmwAsAnd op with
  | some (w₁, w₂) =>
    decide ((hm.stepInput i (.queryAnd (agmwSlotShare w₁) (agmwSlotShare w₂)
        (agmwSlotLocAnd w))).1 =
      some (.andVerified (1 - i) (agmwSlotShare w₁) (agmwSlotShare w₂) (agmwSlotLocAnd w))) &&
      decide ((hm.stepInput i (.queryOpen (agmwLinAnd w))).1 =
        some (.openedLin (agmwLinAnd w) false))
  | none =>
    match agmwGateOpen (1 - i) w op with
    | some (ids, exp) => decide ((hm.stepInput i (.queryOpen ids)).1 = some (.openedLin ids exp))
    | none =>
      decide ((hm.stepInput i (.queryCommit (agmwSlotShare w))).1 =
        some (.committed (agmwSlotShare w)))

/-- Word-state counterpart of `agmwCanFinalizePure`. -/
@[expose] def agmwCanFinalizeWord (c : ℕ) (i : Fin 2) (p : AGMWPartyWordState)
    (hm : HComMulWordState) (w : ℕ) (op : AuthGMWWireOp 2) : Bool :=
  if agmwFinalizeGuardWord c p w op then agmwCheckPeerWord i hm w op else false

/-! ### Network handler branches -/

/-- Word-state `initZero` update. -/
@[expose] def agmwSimInitZeroWord (C : Finset (Fin 2)) (i : Fin 2) (sS : AGMWSimWordState) :
    AGMWSimWordState :=
  let p := sS.parties.partyList i
  if (!decide (i ∈ C) && !p.zeroCommitted) = true then
    { parties := sS.parties.setParty i { p with zeroCommitted := true }
      hm := agmwSimCommitWord i agmwSlotZero sS.hm }
  else sS

/-- Word-state counterpart of `agmwSimStartWireBody`. -/
@[expose] def agmwSimStartWireBodyWord (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2)
    (sS : AGMWSimWordState) : AGMWSimWordState :=
  let p := sS.parties.partyList i
  let ws := (agmwAsAnd op).getD (0, 0)
  let g := (agmwGateOpen i w op).getD ([], false)
  if (agmwAsAnd op).isSome then
    let hm1 := agmwSimCommitWord i (agmwSlotLocAnd w) sS.hm
    let hm2 := agmwSimProveAndWord i (agmwSlotShare ws.1) (agmwSlotShare ws.2) (agmwSlotLocAnd w)
      hm1
    let hm3 := (hm2.stepInput i (.reqMul (agmwMulAB w) (agmwSpecAB w ws.1 ws.2))).2
    let hm4 := (hm3.stepInput i (.reqMul (agmwMulBA w) (agmwSpecBA w ws.1 ws.2))).2
    { parties := sS.parties.setParty i
        { p with wireCmd := (w, op) :: p.wireCmd, started := w :: p.started }
      hm := hm4 }
  else
    let hm1 := agmwSimCommitWord i (agmwSlotShare w) sS.hm
    { parties := sS.parties.setParty i
        { p with
          wireCmd := (w, op) :: p.wireCmd
          started := w :: p.started
          shareCommitted := w :: p.shareCommitted }
      hm := if (agmwGateOpen i w op).isSome then agmwSetBankOpenedWord hm1 i g.1 g.2 else hm1 }

/-- Word-state `startWire` handler. -/
@[expose] def agmwSimStartWireWord (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (w : ℕ)
    (op : AuthGMWWireOp 2) (sS : AGMWSimWordState) :
    ProbOracleComp AGMWIdealNetSpec AGMWSimWordState :=
  if (!decide (i ∈ C) && agmwStartWireGuardWord c (sS.parties.partyList i) w op) = true then do
    let br ← qAGMWIdealBack (.queryWire w op)
    pure (if agmwWireVote i br then agmwSimStartWireBodyWord i w op sS else sS)
  else pure sS

/-- Word-state `finishAndShare` update. -/
@[expose] def agmwSimFinishAndShareWord (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (w : ℕ)
    (sS : AGMWSimWordState) : AGMWSimWordState :=
  let p := sS.parties.partyList i
  if (!decide (i ∈ C) && agmwFinishAndGuardWord c p w &&
      (agmwAsAnd ((p.wireCmd.lookup w).getD (.input 0))).isSome &&
      (agmwExtractMulShare (sS.hm.stepInput i (.queryMul (agmwMulAB w))).1).isSome &&
      (agmwExtractMulShare (sS.hm.stepInput i (.queryMul (agmwMulBA w))).1).isSome) = true then
    { parties := sS.parties.setParty i { p with shareCommitted := w :: p.shareCommitted }
      hm := agmwSetBankOpenedWord (agmwSimCommitWord i (agmwSlotShare w) sS.hm) i (agmwLinAnd w)
        false }
  else sS

/-- Word-state counterpart of `agmwSubmitCorruptVote`. -/
@[expose] def agmwSubmitCorruptVoteWord (C : Finset (Fin 2)) (hm : HComMulWordState) (w : ℕ)
    (op : AuthGMWWireOp 2) : ProbOracleComp AGMWIdealNetSpec Unit :=
  if (0 : Fin 2) ∈ C then do
    let _ ← qAGMWIdealParty 0 (agmwCorruptVoteWord hm 0 w op)
    pure ()
  else if (1 : Fin 2) ∈ C then do
    let _ ← qAGMWIdealParty 1 (agmwCorruptVoteWord hm 1 w op)
    pure ()
  else pure ()

/-- Word-state `finalizeWire` guard: not both corrupt, and every honest party can finalize. -/
@[expose] def agmwSimFinalizeOkWord (c : ℕ) (C : Finset (Fin 2)) (w : ℕ) (op : AuthGMWWireOp 2)
    (sS : AGMWSimWordState) : Bool :=
  !(decide ((0 : Fin 2) ∈ C) && decide ((1 : Fin 2) ∈ C)) &&
    (decide ((0 : Fin 2) ∈ C) || agmwCanFinalizeWord c 0 sS.parties.party0 sS.hm w op) &&
    (decide ((1 : Fin 2) ∈ C) || agmwCanFinalizeWord c 1 sS.parties.party1 sS.hm w op)

/-- Word-state `finalizeWire` handler. -/
@[expose] def agmwSimFinalizeWireWord (c : ℕ) (C : Finset (Fin 2)) (w : ℕ)
    (op : AuthGMWWireOp 2) (sS : AGMWSimWordState) :
    ProbOracleComp AGMWIdealNetSpec AGMWSimWordState :=
  if agmwSimFinalizeOkWord c C w op sS = true then do
    agmwSubmitCorruptVoteWord C sS.hm w op
    let _ ← qAGMWIdealBack (.deliverWire w op)
    pure { sS with parties := agmwSetReadyWord C w sS.parties }
  else pure sS

/-- Word-state `startOpen` handler. -/
@[expose] def agmwSimStartOpenWord (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (w : ℕ) (r : Fin 2)
    (sS : AGMWSimWordState) : ProbOracleComp AGMWIdealNetSpec AGMWSimWordState :=
  let p := sS.parties.partyList i
  if (!decide (i ∈ C) && agmwStartOpenGuardWord c p w r) = true then do
    let br ← qAGMWIdealBack (.queryOpen w r)
    pure (if agmwOpenVote i br then
      { parties := sS.parties.setParty i { p with openStarted := (w, r) :: p.openStarted }
        hm := (sS.hm.stepInput i (.reqMul (agmwMulPad w r) (agmwSpecPad w r))).2 }
      else sS)
  else pure sS

/-- Word-state counterpart of `agmwSimSendOpenState`. -/
@[expose] def agmwSimSendOpenStateWord (w : ℕ) (r : Fin 2) (d : Bool) (sS : AGMWSimWordState) :
    AGMWSimWordState :=
  let s : Fin 2 := 1 - r
  let p := sS.parties.partyList s
  { parties := sS.parties.setParty s { p with openSent := (w, r) :: p.openSent }
    hm := agmwSetBankOpenedWord sS.hm s (agmwLinOpen w r) d }

/-- Opened bit carried by a `queryOpen` reply (`false` otherwise). -/
@[expose] def agmwOpenedBitOf : Option AuthGMWOutput → Bool
  | some (.opened b) => b
  | _ => false

/-- Masked opening bit `(v ^^ s_r) ^^ pad` programmed by `sendOpen w r` for a corrupt receiver. -/
@[expose] def agmwSimMaskedOpenWord (hm : HComMulWordState) (w : ℕ) (r : Fin 2) (v : Bool) :
    Bool :=
  (v ^^ ((hm.hcomAnd.hcom.bank r).bits.lookup (agmwSlotShare w)).getD false) ^^
    ((hm.flags.shares.lookup (agmwMulPad w r)).map (agmwPickShare r)).getD false

/-- Word-state `sendOpen` handler. -/
@[expose] def agmwSimSendOpenWord (c : ℕ) (C : Finset (Fin 2)) (w : ℕ) (r : Fin 2)
    (sS : AGMWSimWordState) : ProbOracleComp AGMWIdealNetSpec AGMWSimWordState :=
  let s : Fin 2 := 1 - r
  if (!decide (s ∈ C) && agmwSendOpenGuardWord c (sS.parties.partyList s) w r &&
      (agmwExtractMulShare (sS.hm.stepInput s (.queryMul (agmwMulPad w r))).1).isSome) = true then
    if r ∈ C then do
      let _ ← qAGMWIdealParty r (.openTo w r)
      let _ ← qAGMWIdealBack (.deliverOpen w r)
      let out ← qAGMWIdealParty r (.queryOpen w)
      pure (agmwSimSendOpenStateWord w r (agmwSimMaskedOpenWord sS.hm w r (agmwOpenedBitOf out))
        sS)
    else do
      let d ← ProbOracleComp.sample unifBool
      pure (agmwSimSendOpenStateWord w r d sS)
  else pure sS

/-- Word-state `finalizeOpen` handler. -/
@[expose] def agmwSimFinalizeOpenWord (c : ℕ) (C : Finset (Fin 2)) (w : ℕ) (r : Fin 2)
    (sS : AGMWSimWordState) : ProbOracleComp AGMWIdealNetSpec AGMWSimWordState :=
  let p := sS.parties.partyList r
  if (!decide (r ∈ C) && agmwFinalizeOpenGuardWord c p w r &&
      (agmwExtractMulShare (sS.hm.stepInput r (.queryMul (agmwMulPad w r))).1).isSome &&
      (agmwExtractOpened (sS.hm.stepInput r (.queryOpen (agmwLinOpen w r))).1).isSome) = true
  then
    (if (1 - r) ∈ C then qAGMWIdealParty (1 - r) (.openTo w r) >>= fun _ => pure ()
      else pure ()) >>= fun _ =>
    qAGMWIdealBack (.deliverOpen w r) >>= fun _ =>
      pure { sS with parties := sS.parties.setParty r { p with opened := (w, false) :: p.opened } }
  else pure sS

/-- Word-state `abort` handler (no-op when `C = ∅` or `C = {0, 1}`). -/
@[expose] def agmwSimAbortWord (C : Finset (Fin 2)) (sS : AGMWSimWordState) :
    ProbOracleComp AGMWIdealNetSpec AGMWSimWordState :=
  if (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C then
    if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C then pure sS
    else do
      let _ ← qAGMWIdealBack .abort
      pure { sS with parties := agmwSetAbortWord C sS.parties }
  else pure sS

/-- Word-state counterpart of `agmwSimNet`. -/
@[expose] def agmwSimNetWord (c : ℕ) (C : Finset (Fin 2)) (q : AGMWNetQ)
    (sS : AGMWSimWordState) : ProbOracleComp AGMWIdealNetSpec AGMWSimWordState :=
  match q with
  | .initZero i => pure (agmwSimInitZeroWord C i sS)
  | .startWire i w op => agmwSimStartWireWord c C i w op sS
  | .finishAndShare i w => pure (agmwSimFinishAndShareWord c C i w sS)
  | .finalizeWire w op => agmwSimFinalizeWireWord c C w op sS
  | .startOpen i w r => agmwSimStartOpenWord c C i w r sS
  | .sendOpen w r => agmwSimSendOpenWord c C w r sS
  | .finalizeOpen w r => agmwSimFinalizeOpenWord c C w r sS
  | .abort => agmwSimAbortWord C sS

/-- Word-state straight-line UC simulator for `authGMW2Protocol cap` against `fAuthGMW 2 cap`,
mirroring `authGMW2Sim cap`. -/
@[expose] def authGMW2SimWord (cap : ℕ → ℕ) :
    ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWBackQ 2) (AuthGMWBackR 2)
      AGMWRealQ AGMWRealR := fun κ C => {
  State := AGMWSimWordState
  init := pure (AGMWSimWordState.init (cap κ) C)
  handle
    | .inl _ => fun sS => pure (.inl none, sS)
    | .inr (.inl q) => fun sS =>
      (fun sS' => (.inr (.inl .ack), sS')) <$> agmwSimNetWord (cap κ) C q sS
    | .inr (.inr subQ) => fun sS =>
      let res := routedPure C HComMulWordState.stepInput agmwSimStepBackdoorWord subQ sS.hm
      pure (.inr (.inr res.1), { sS with hm := res.2 }) }

/-! ### Shadow helpers commute with `toHComMulState` -/

private theorem hcomAndState_eq {X Y : HComAndState} (h1 : X.hcom = Y.hcom)
    (h2 : X.andSlots = Y.andSlots) : X = Y := by
  cases X
  cases Y
  simp_all

/-- `agmwSetBankOpenedWord` interprets to `agmwSetBankOpened`. -/
theorem toHComMulState_agmwSetBankOpenedWord (hm : HComMulWordState) (i : Fin 2)
    (ids : List ℕ) (val : Bool) :
    (agmwSetBankOpenedWord hm i ids val).toHComMulState =
      agmwSetBankOpened hm.toHComMulState i ids val := by
  dsimp only [agmwSetBankOpenedWord, agmwSetBankOpened, HComMulWordState.toHComMulState, agmwBank]
  congr 1
  rw [HComAndWordState.toHComAndState_setHCom]
  refine hcomAndState_eq ?_ rfl
  rw [HComAndWordState.toHComAndState_hcom]
  refine congrArg HCom2State.mk (funext fun j => ?_)
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
    simp [HCom2WordState.toHCom2State, HCom2WordState.setBank, HCom2WordState.bank,
      HComWordState.toHComState, Cslib.ForMathlib.List.lookup_cons_eq_functionUpdate]

/-- `agmwSimCommitWord` interprets to `agmwSimCommit`. -/
theorem toHComMulState_agmwSimCommitWord (i : Fin 2) (id : ℕ) (hm : HComMulWordState) :
    (agmwSimCommitWord i id hm).toHComMulState = agmwSimCommit i id hm.toHComMulState :=
  congrArg Prod.snd (HComMulWordState.stepInput_toHComMulState i (.commit id false) hm)

/-- `agmwSimProveAndWord` interprets to `agmwSimProveAnd`. -/
theorem toHComMulState_agmwSimProveAndWord (i : Fin 2) (idA idB idD : ℕ)
    (hm : HComMulWordState) :
    (agmwSimProveAndWord i idA idB idD hm).toHComMulState =
      agmwSimProveAnd i idA idB idD hm.toHComMulState := by
  have hidle : ∀ st : AndSlotState, agmwAndSlotIdle st = decide (st = .idle) := fun st => by
    cases st <;> simp [agmwAndSlotIdle]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  all_goals
    dsimp only [agmwSimProveAndWord, agmwSimProveAnd]
    simp only [HComMulWordState.toHComMulState, HComAndWordState.toHComAndState_andSlots, hidle,
      decide_eq_true_eq, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    split_ifs
    · dsimp only [HComAndState.setAnd]
      congr 1
      refine hcomAndState_eq (by simp only [HComAndWordState.toHComAndState_hcom]) ?_
      funext k d
      rw [HComAndWordState.toHComAndState_andSlots]
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        by_cases hd : d = idD <;>
        simp [Function.update, HComAndWordState.toHComAndState_andSlots, List.lookup_cons_eq_ite,
          hd]
    · rfl

end Cslib.Crypto.Protocols.UC

end
