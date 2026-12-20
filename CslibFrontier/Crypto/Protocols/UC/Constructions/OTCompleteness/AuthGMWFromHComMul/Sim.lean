/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Protocol
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine

/-!
# Straight-Line Simulator, Step Laws, and Both-Corrupt Security for `authGMW2Protocol`

This module defines the constant-budget (`≤ 3` calls per activation) straight-line UC simulator
`authGMW2Sim cap` for `authGMW2Protocol cap` against `fAuthGMW 2 cap` in this library's
call-bounded, static-corruption, pull-based UC port model (adapting [Canetti2020], Section 4;
oracle and coin calls are bounded while local computation is unbounded), and establishes exact
zero-error simulation when both parties are corrupted (`eval_exec_authGMW2_bothCorrupt`). The
remaining corruption regimes (`C = ∅`, `{0}`, `{1}`), full `Realizes`, and honest-run completeness
are not proved in the library yet and are tracked by #1212.

The simulator maintains a shadow per-party control state `party : Fin 2 → AGMWPartyState` and a
shadow `HComMulState` `hm` matching every public field of the real `fHComMul` state (and the full
committed-bit bank of every corrupted party):

* **Honest commitments and gate checks:** honest parties' commitments are recorded as dummy `false`
  bits (preserving `Option.isSome`), honest `proveAnd` transitions update `andSlots` from `.idle`
  to `.pending`, and honest gate-consistency openings are recorded directly at their public constant
  values.
* **Subroutine queries:** routed directly against `hm` via `HComMulState.stepInput` and the
  deterministic `agmwSimStepBackdoor` (which stores dummy `(false, false)` on `computeMul` when
  `C = ∅`, and agrees identically with `HComMulState.stepBackdoor` whenever `C ≠ ∅`).
* **Wire finalization:** when a single party `j ∈ C` is corrupt and the honest party's
  `agmwCanFinalizePure` check passes, the simulator extracts `j`'s committed input bit (for
  `.input j`) from `hm`, submits `j`'s vote on `fAuthGMW`, and calls `deliverWire`.
* **Private opening (`sendOpen w r`):** when `r ∈ C`, the simulator votes `openTo w r` for `r`,
  calls `deliverOpen w r`, reads the opened bit `v` via `queryOpen w`, and programs the opening of
  `agmwLinOpen w r` to `(v ^^ s_r) ^^ pad`. When `r ∉ C` (so `C = ∅`), it samples a fresh uniform
  bit via `unifBool`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AGMWSimState`, `AGMWIdealNetSpec`, `agmwSimStepBackdoor`,
  `agmwSetBankOpened`, `agmwSimCommit`, `agmwSimProveAnd`, `agmwCorruptVote`,
  `agmwSimStartWireBody`, `agmwSimNet`, `authGMW2Sim`: straight-line simulator and its helpers.
* `Cslib.Crypto.Protocols.UC.AGMWRealState`, `AGMWIdealState`, `AGMWMulPubEq`: shared real/ideal
  state abbreviations and the public-equivalence predicate for `HComMulState` (bank-wise
  `HComState.PubEq`).

## Main results

* `Cslib.Crypto.Protocols.UC.authGMW2Sim_isBounded`,
  `Cslib.Crypto.Protocols.UC.authGMW2Sim_polyBounded`: constant call budget `3`.
* `Cslib.Crypto.Protocols.UC.eval_exec_authGMW2_bothCorrupt`: exact zero-error simulation when
  `0 ∈ C ∧ 1 ∈ C` (via `Machine.eval_run_eq_of_kernel` from `KernelIntertwine.lean`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Simulator state and pure `HComMulState` helpers -/

/-- Private state of `authGMW2Sim cap`. -/
@[ext]
structure AGMWSimState : Type where
  /-- Shadow per-party control state (honest secret bits are left at default `false`). -/
  party : Fin 2 → AGMWPartyState := fun _ => {}
  /-- Shadow `fHComMul` state (exact on corrupt banks and all public metadata/openings). -/
  hm : HComMulState

/-- Initial simulator state for wire capacity `c` and static corruption set `C`. -/
def AGMWSimState.init (c : ℕ) (C : Finset (Fin 2)) : AGMWSimState :=
  { hm := HComMulState.init (6 * c + 1) C }

/-- Real-world state of `corruptRouter C (authGMW2Protocol cap κ C)`. -/
abbrev AGMWRealState : Type := (Fin 2 → AGMWPartyState) × HComMulState

/-- Ideal-world state of `execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C`. -/
abbrev AGMWIdealState : Type := AGMWSimState × AuthGMWState 2

/-- Ideal-functionality network oracle spec exposed to `authGMW2Sim`. -/
abbrev AGMWIdealNetSpec :=
  netSpec (RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
    (RoutedNetR AuthGMWOutput (AuthGMWBackR 2))

/-- Record an opened XOR value `val` for index list `ids` in bank `i` of `hm`. -/
def agmwSetBankOpened (hm : HComMulState) (i : Fin 2) (ids : List ℕ) (val : Bool) :
    HComMulState :=
  let bk := agmwBank hm i
  let bk' : HComState := { bk with opened := Function.update bk.opened ids (some val) }
  { hm with
    hcomAnd := { hm.hcomAnd with hcom := { bank := Function.update hm.hcomAnd.hcom.bank i bk' } } }

/-- Record a dummy `false` commitment at slot `id` in bank `i` via `HComMulState.stepInput`. -/
def agmwSimCommit (i : Fin 2) (id : ℕ) (hm : HComMulState) : HComMulState :=
  (hm.stepInput i (.commit id false)).2

/-- Transition an `.idle` AND-proof slot `(i, idD)` to `.pending idA idB` without inspecting
dummy honest bits. -/
def agmwSimProveAnd (i : Fin 2) (idA idB idD : ℕ) (hm : HComMulState) : HComMulState :=
  if hm.hcomAnd.andSlots i idD = .idle then
    { hm with hcomAnd := hm.hcomAnd.setAnd i idD (.pending idA idB) }
  else hm

/-- Deterministic counterpart of `HComMulState.stepBackdoor`, replacing the `unifBool` sample on
both-honest `computeMul` with dummy shares `(false, false)`. -/
def agmwSimStepBackdoor (q : HComMulBackdoor) (s : HComMulState) :
    HComMulBackR × HComMulState :=
  match q with
  | .hcomAnd bq =>
    let res := s.hcomAnd.stepBackdoor bq
    (.hcomAnd res.1, { s with hcomAnd := res.2 })
  | .queryMul mId =>
    if mId < s.cap then
      let slot := s.mulSlots mId
      (.mulStatus slot.req slot.shares.isSome slot.delivered slot.aborted, s)
    else
      (.mulStatus (fun _ => none) false (fun _ => false) (fun _ => false), s)
  | .computeMul mId corruptShare =>
    if mId < s.cap then
      let slot := s.mulSlots mId
      if slot.shares.isNone then
        match slot.req 0, slot.req 1 with
        | some sp0, some sp1 =>
          if sp0 = sp1 then
            match (agmwBank s 0).bits sp0.idA, (agmwBank s 1).bits sp0.idB with
            | some a, some b =>
              let uv := if s.corrupt = ∅ then (false, false)
                else s.corruptMulShares a b corruptShare
              (.ack, s.setMul mId { slot with shares := some uv })
            | _, _ => (.ack, s)
          else (.ack, s)
        | _, _ => (.ack, s)
      else (.ack, s)
    else (.ack, s)
  | .commitMulOut mId i =>
    if mId < s.cap then
      let slot := s.mulSlots mId
      match slot.req 0, slot.shares with
      | some sp, some (u, v) =>
        let idOut := if i = 0 then sp.idU else sp.idV
        let share := if i = 0 then u else v
        if (agmwBank s i).bits idOut = none then
          let slot' := { slot with outCommitted := Function.update slot.outCommitted i true }
          (.ack, (s.setMul mId slot').setBankBit i idOut share)
        else (.ack, s)
      | _, _ => (.ack, s)
    else (.ack, s)
  | .deliverMul mId i =>
    if mId < s.cap then
      let slot := s.mulSlots mId
      if !slot.aborted i && !slot.delivered i then
        match slot.req 0, slot.shares with
        | some sp, some (u, v) =>
          if ((0 : Fin 2) ∈ s.corrupt ∨ slot.outCommitted 0 = true) ∧
              ((1 : Fin 2) ∈ s.corrupt ∨ slot.outCommitted 1 = true) ∧
              (agmwBank s 0).bits sp.idU = some u ∧
              (agmwBank s 1).bits sp.idV = some v then
            let slot' := { slot with delivered := Function.update slot.delivered i true }
            (.ack, s.setMul mId slot')
          else (.ack, s)
        | _, _ => (.ack, s)
      else (.ack, s)
    else (.ack, s)
  | .abortMul mId i =>
    if mId < s.cap then
      let slot := s.mulSlots mId
      if !slot.delivered i then
        let slot' := { slot with aborted := Function.update slot.aborted i true }
        (.ack, s.setMul mId slot')
      else (.ack, s)
    else (.ack, s)

/-- Ideal-functionality vote submitted on behalf of corrupted party `j` at `finalizeWire w op`,
extracting `j`'s committed input bit from `hm` when `op = .input j`. -/
def agmwCorruptVote (hm : HComMulState) (j : Fin 2) (w : ℕ) :
    AuthGMWWireOp 2 → AuthGMWInput 2
  | .input owner =>
    .commitInput w owner
      (if j = owner then ((agmwBank hm j).bits (agmwSlotShare w)).getD false else false)
  | .gate g => .gate w g

/-- Pure simulator update for `startWire i w op` once `fAuthGMW` confirms party `i`'s vote. -/
def agmwSimStartWireBody (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2) (sS : AGMWSimState) :
    AGMWSimState :=
  let p := sS.party i
  match agmwAsAnd op with
  | some (w₁, w₂) =>
    let hm1 := agmwSimCommit i (agmwSlotLocAnd w) sS.hm
    let hm2 := agmwSimProveAnd i (agmwSlotShare w₁) (agmwSlotShare w₂) (agmwSlotLocAnd w) hm1
    let hm3 := (hm2.stepInput i (.reqMul (agmwMulAB w) (agmwSpecAB w w₁ w₂))).2
    let hm4 := (hm3.stepInput i (.reqMul (agmwMulBA w) (agmwSpecBA w w₁ w₂))).2
    let p' := { p with
      wireCmd := Function.update p.wireCmd w (some op)
      started := Function.update p.started w true }
    { party := Function.update sS.party i p', hm := hm4 }
  | none =>
    let hm1 := agmwSimCommit i (agmwSlotShare w) sS.hm
    let hm2 := match agmwGateOpen i w op with
      | some (ids, exp) => agmwSetBankOpened hm1 i ids exp
      | none => hm1
    let p' := { p with
      wireCmd := Function.update p.wireCmd w (some op)
      started := Function.update p.started w true
      shareCommitted := Function.update p.shareCommitted w true }
    { party := Function.update sS.party i p', hm := hm2 }

/-- Pure simulator update for `sendOpen w r` once the masked opening bit `d` is chosen. -/
def agmwSimSendOpenState (w : ℕ) (r : Fin 2) (d : Bool) (sS : AGMWSimState) : AGMWSimState :=
  let s : Fin 2 := 1 - r
  let p := sS.party s
  { party := Function.update sS.party s { p with openSent := agmwUpd2 p.openSent w r true }
    hm := agmwSetBankOpened sS.hm s (agmwLinOpen w r) d }

/-- Read the `votes i` flag from an `AuthGMWBackR.wireStatus` reply. -/
def agmwWireVote (i : Fin 2) : AuthGMWBackR 2 → Bool
  | .wireStatus votes _ _ => votes i
  | _ => false

/-- Read the `votes i` flag from an `AuthGMWBackR.openStatus` reply. -/
def agmwOpenVote (i : Fin 2) : AuthGMWBackR 2 → Bool
  | .openStatus votes _ _ => votes i
  | _ => false

/-! ### Simulator oracle helpers and `authGMW2Sim` -/

/-- Send a corrupted-party input `(i, x)` to `fAuthGMW 2`. -/
def qAGMWIdealParty (i : Fin 2) (x : AuthGMWInput 2) :
    ProbOracleComp AGMWIdealNetSpec (Option AuthGMWOutput) := do
  let r ← queryNet (NetQ := RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
    (NetR := RoutedNetR AuthGMWOutput (AuthGMWBackR 2)) (.inl (i, x))
  match r with
  | .inl out => pure out
  | .inr _ => pure none

/-- Send a backdoor query `bq` to `fAuthGMW 2`. -/
def qAGMWIdealBack (bq : AuthGMWBackQ 2) :
    ProbOracleComp AGMWIdealNetSpec (AuthGMWBackR 2) := do
  let r ← queryNet (NetQ := RoutedNetQ 2 (AuthGMWInput 2) (AuthGMWBackQ 2))
    (NetR := RoutedNetR AuthGMWOutput (AuthGMWBackR 2)) (.inr bq)
  match r with
  | .inr br => pure br
  | .inl _ => pure .ack

/-- Submit the corrupted party's extracted vote at `finalizeWire` (when at most one party is
corrupt). -/
def agmwSubmitCorruptVote (C : Finset (Fin 2)) (hm : HComMulState) (w : ℕ)
    (op : AuthGMWWireOp 2) : ProbOracleComp AGMWIdealNetSpec Unit :=
  if (0 : Fin 2) ∈ C then do
    let _ ← qAGMWIdealParty 0 (agmwCorruptVote hm 0 w op)
    pure ()
  else if (1 : Fin 2) ∈ C then do
    let _ ← qAGMWIdealParty 1 (agmwCorruptVote hm 1 w op)
    pure ()
  else pure ()

/-- Simulator handler for outer-network scheduling queries `q : AGMWNetQ`. -/
def agmwSimNet (c : ℕ) (C : Finset (Fin 2)) (q : AGMWNetQ) (sS : AGMWSimState) :
    ProbOracleComp AGMWIdealNetSpec AGMWSimState :=
  match q with
  | .initZero i =>
    if i ∈ C then pure sS
    else
      let p := sS.party i
      if !p.zeroCommitted then
        pure { party := Function.update sS.party i { p with zeroCommitted := true }
               hm := agmwSimCommit i agmwSlotZero sS.hm }
      else pure sS
  | .startWire i w op =>
    if i ∈ C then pure sS
    else if agmwStartWireGuard c (sS.party i) w op then do
      let br ← qAGMWIdealBack (.queryWire w op)
      if agmwWireVote i br then pure (agmwSimStartWireBody i w op sS) else pure sS
    else pure sS
  | .finishAndShare i w =>
    if i ∈ C then pure sS
    else
      let p := sS.party i
      if agmwFinishAndGuard c p w then
        match p.wireCmd w with
        | some (.gate (.and _ _)) =>
          match agmwExtractMulShare (sS.hm.stepInput i (.queryMul (agmwMulAB w))).1,
              agmwExtractMulShare (sS.hm.stepInput i (.queryMul (agmwMulBA w))).1 with
          | some _, some _ =>
            let hm1 := agmwSimCommit i (agmwSlotShare w) sS.hm
            let hm2 := agmwSetBankOpened hm1 i (agmwLinAnd w) false
            let p' := { p with shareCommitted := Function.update p.shareCommitted w true }
            pure { party := Function.update sS.party i p', hm := hm2 }
          | _, _ => pure sS
        | _ => pure sS
      else pure sS
  | .finalizeWire w op =>
    if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C then pure sS
    else
      let ok0 := if (0 : Fin 2) ∈ C then true
        else agmwCanFinalizePure c 0 (sS.party 0) sS.hm w op
      let ok1 := if (1 : Fin 2) ∈ C then true
        else agmwCanFinalizePure c 1 (sS.party 1) sS.hm w op
      if ok0 && ok1 then do
        agmwSubmitCorruptVote C sS.hm w op
        let _ ← qAGMWIdealBack (.deliverWire w op)
        pure { sS with party := agmwSetReady C w sS.party }
      else pure sS
  | .startOpen i w r =>
    if i ∈ C then pure sS
    else
      let p := sS.party i
      if agmwStartOpenGuard c p w r then do
        let br ← qAGMWIdealBack (.queryOpen w r)
        if agmwOpenVote i br then
          pure { party := Function.update sS.party i
                   { p with openStarted := agmwUpd2 p.openStarted w r true }
                 hm := (sS.hm.stepInput i (.reqMul (agmwMulPad w r) (agmwSpecPad w r))).2 }
        else pure sS
      else pure sS
  | .sendOpen w r =>
    let s : Fin 2 := 1 - r
    if s ∈ C then pure sS
    else
      let p := sS.party s
      if agmwSendOpenGuard c p w r then
        match agmwExtractMulShare (sS.hm.stepInput s (.queryMul (agmwMulPad w r))).1 with
        | some _ =>
          if r ∈ C then do
            let _ ← qAGMWIdealParty r (.openTo w r)
            let _ ← qAGMWIdealBack (.deliverOpen w r)
            let out ← qAGMWIdealParty r (.queryOpen w)
            let v := match out with | some (.opened b) => b | _ => false
            let sr := ((agmwBank sS.hm r).bits (agmwSlotShare w)).getD false
            let pad := match (sS.hm.mulSlots (agmwMulPad w r)).shares with
              | some uv => agmwPickShare r uv
              | none => false
            pure (agmwSimSendOpenState w r ((v ^^ sr) ^^ pad) sS)
          else do
            let d ← ProbOracleComp.sample unifBool
            pure (agmwSimSendOpenState w r d sS)
        | none => pure sS
      else pure sS
  | .finalizeOpen w r =>
    if r ∈ C then pure sS
    else
      let p := sS.party r
      if agmwFinalizeOpenGuard c p w r then
        match agmwExtractMulShare (sS.hm.stepInput r (.queryMul (agmwMulPad w r))).1,
            agmwExtractOpened (sS.hm.stepInput r (.queryOpen (agmwLinOpen w r))).1 with
        | some _, some _ => do
          if (1 - r) ∈ C then
            let _ ← qAGMWIdealParty (1 - r) (.openTo w r)
            pure ()
          else pure ()
          let _ ← qAGMWIdealBack (.deliverOpen w r)
          let p' := { p with opened := Function.update p.opened w (some false) }
          pure { sS with party := Function.update sS.party r p' }
        | _, _ => pure sS
      else pure sS
  | .abort =>
    if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∈ C then pure sS
    else do
      let _ ← qAGMWIdealBack .abort
      pure { sS with party := agmwSetAbort C sS.party }

/-- Straight-line UC simulator for `authGMW2Protocol cap` against `fAuthGMW 2 cap`. -/
def authGMW2Sim (cap : ℕ → ℕ) :
    ExecAdversary 2 (AuthGMWInput 2) AuthGMWOutput (AuthGMWBackQ 2) (AuthGMWBackR 2)
      AGMWRealQ AGMWRealR := fun κ C => {
  State := AGMWSimState
  init := pure (AGMWSimState.init (cap κ) C)
  handle
    | .inl _ => fun sS => pure (.inl none, sS)
    | .inr (.inl q) => fun sS =>
      (fun sS' => (.inr (.inl .ack), sS')) <$> agmwSimNet (cap κ) C q sS
    | .inr (.inr subQ) => fun sS =>
      let res := routedPure C HComMulState.stepInput agmwSimStepBackdoor subQ sS.hm
      pure (.inr (.inr res.1), { sS with hm := res.2 }) }

/-! ### Constant call-budget bound (`≤ 3`) -/

private theorem qb_qAGMWIdealParty (i : Fin 2) (x : AuthGMWInput 2) :
    OracleComp.IsQueryBounded (qAGMWIdealParty i x) 1 :=
  ((OracleComp.IsCostBounded.query (spec := probOracleSpec AGMWIdealNetSpec) (cost := fun _ => 1)
    (Sum.inr (.inl (i, x)))).bind (m := 0) fun r => by cases r <;> exact .pure _ 0).mono (by omega)

private theorem qb_qAGMWIdealBack (bq : AuthGMWBackQ 2) :
    OracleComp.IsQueryBounded (qAGMWIdealBack bq) 1 :=
  ((OracleComp.IsCostBounded.query (spec := probOracleSpec AGMWIdealNetSpec) (cost := fun _ => 1)
    (Sum.inr (.inr bq))).bind (m := 0) fun r => by cases r <;> exact .pure _ 0).mono (by omega)

private theorem qb_agmwSimNet (c : ℕ) (C : Finset (Fin 2)) (q : AGMWNetQ) (sS : AGMWSimState) :
    OracleComp.IsQueryBounded (agmwSimNet c C q sS) 3 := by
  cases q with
  | initZero _ => dsimp only [agmwSimNet]; split_ifs <;> exact .pure _ 3
  | startWire _ _ _ | startOpen _ _ _ =>
    dsimp only [agmwSimNet]; split_ifs
    · exact .pure _ 3
    · exact ((qb_qAGMWIdealBack _).bind (m := 0) fun _ => by
        split_ifs <;> exact .pure _ 0).mono (by omega)
    · exact .pure _ 3
  | finishAndShare i w =>
    dsimp only [agmwSimNet]; split_ifs
    · exact .pure _ 3
    · rcases (sS.party i).wireCmd w with _ | (_ | (_ | _ | _ | ⟨_, _⟩))
      all_goals try exact .pure _ 3
      cases agmwExtractMulShare (sS.hm.stepInput i (.queryMul (agmwMulAB w))).1 <;>
        cases agmwExtractMulShare (sS.hm.stepInput i (.queryMul (agmwMulBA w))).1 <;>
        exact .pure _ 3
    · exact .pure _ 3
  | finalizeWire w op =>
    dsimp only [agmwSimNet]
    have hsub : OracleComp.IsQueryBounded (agmwSubmitCorruptVote C sS.hm w op) 1 := by
      dsimp only [agmwSubmitCorruptVote]
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [h0, ↓reduceIte]
        exact ((qb_qAGMWIdealParty 0 _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
      · by_cases h1 : (1 : Fin 2) ∈ C
        · simp only [h0, h1, ↓reduceIte]
          exact ((qb_qAGMWIdealParty 1 _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)
        · simp only [h0, h1, ↓reduceIte]; exact .pure _ 1
    split
    · exact .pure _ 3
    · by_cases hok : ((if (0 : Fin 2) ∈ C then true
            else agmwCanFinalizePure c 0 (sS.party 0) sS.hm w op) &&
          (if (1 : Fin 2) ∈ C then true
            else agmwCanFinalizePure c 1 (sS.party 1) sS.hm w op)) = true
      · simp only [ite_eq_left hok]
        exact (hsub.bind (m := 1) fun _ =>
          ((qb_qAGMWIdealBack _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)).mono (by omega)
      · simp only [ite_eq_right hok]; exact .pure _ 3
  | sendOpen w r =>
    dsimp only [agmwSimNet]
    split
    · exact .pure _ 3
    · split
      · cases agmwExtractMulShare (sS.hm.stepInput (1 - r) (.queryMul (agmwMulPad w r))).1 with
        | none => exact .pure _ 3
        | some _ =>
          dsimp only; split
          · exact ((qb_qAGMWIdealParty r _).bind (m := 2) fun _ =>
              (qb_qAGMWIdealBack _).bind (m := 1) fun _ =>
                ((qb_qAGMWIdealParty r _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)).mono
              (by omega)
          · exact ((Machine.isQueryBounded_sample unifBool_isQueryBounded).bind (m := 0)
              fun _ => .pure _ 0).mono (by omega)
      · exact .pure _ 3
  | finalizeOpen w r =>
    dsimp only [agmwSimNet]
    split
    · exact .pure _ 3
    · split
      · cases agmwExtractMulShare (sS.hm.stepInput r (.queryMul (agmwMulPad w r))).1 <;>
          cases agmwExtractOpened (sS.hm.stepInput r (.queryOpen (agmwLinOpen w r))).1
        all_goals try exact .pure _ 3
        dsimp only
        by_cases hs : (1 - r) ∈ C <;> simp only [hs, ↓reduceIte]
        · exact ((qb_qAGMWIdealParty _ _).bind (m := 2) fun _ =>
            (OracleComp.IsCostBounded.pure () 0).bind (m := 2) fun _ =>
              ((qb_qAGMWIdealBack _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)).mono
            (by omega)
        · exact ((OracleComp.IsCostBounded.pure () 0).bind (m := 1) fun _ =>
            ((qb_qAGMWIdealBack _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)).mono
            (by omega)
      · exact .pure _ 3
  | abort =>
    dsimp only [agmwSimNet]; split_ifs
    · exact .pure _ 3
    · exact ((qb_qAGMWIdealBack _).bind (m := 0) fun _ => .pure _ 0).mono (by omega)

/-- `authGMW2Sim cap κ C` makes at most `3` oracle or coin calls per activation. -/
theorem authGMW2Sim_isBounded (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    (authGMW2Sim cap κ C).IsBounded 3 := by
  refine ⟨.pure _ 3, fun q sS => ?_⟩
  rcases q with _ | q | _
  · exact .pure _ 3
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (qb_agmwSimNet (cap κ) C q sS)
  · exact .pure _ 3

/-- `authGMW2Sim cap` has constant polynomial call budget `3`. -/
theorem authGMW2Sim_polyBounded (cap : ℕ → ℕ) : (authGMW2Sim cap).PolyBounded 3 := fun κ C => by
  have hev : (3 : Polynomial ℕ).eval κ = 3 := by simp
  rw [hev]
  exact authGMW2Sim_isBounded cap κ C

/-! ### Ideal-world step laws and simulation bridges -/

/-- Pure `fHComMul` backdoor equality when at least one party is corrupt. -/
private theorem agmw_stepBackdoor_eq_sim_of_ne_empty (q : HComMulBackdoor) (s : HComMulState)
    (hC : s.corrupt ≠ ∅) : s.stepBackdoor q = pure (agmwSimStepBackdoor q s) := by
  cases q with
  | hcomAnd _ => rfl
  | queryMul _ | abortMul _ _ =>
    dsimp only [HComMulState.stepBackdoor, agmwSimStepBackdoor]; split_ifs <;> rfl
  | commitMulOut mId _ =>
    dsimp only [HComMulState.stepBackdoor, agmwSimStepBackdoor, agmwBank]
    by_cases hlt : mId < s.cap <;> simp only [hlt, ↓reduceIte]
    cases (s.mulSlots mId).req 0 <;> rcases (s.mulSlots mId).shares with _ | ⟨u, v⟩
    · rfl
    · rfl
    · rfl
    · exact (apply_ite (pure : _ → ProbComp _) _ _ _).symm
  | deliverMul mId i =>
    dsimp only [HComMulState.stepBackdoor, agmwSimStepBackdoor, agmwBank]
    by_cases hlt : mId < s.cap <;> simp only [hlt, ↓reduceIte]
    by_cases had : (!(s.mulSlots mId).aborted i && !(s.mulSlots mId).delivered i) = true
    · simp only [ite_eq_left had]
      cases (s.mulSlots mId).req 0 <;> rcases (s.mulSlots mId).shares with _ | ⟨u, v⟩
      · rfl
      · rfl
      · rfl
      · exact (apply_ite (pure : _ → ProbComp _) _ _ _).symm
    · simp only [ite_eq_right had]
  | computeMul mId _ =>
    dsimp only [HComMulState.stepBackdoor, agmwSimStepBackdoor, agmwBank]
    simp only [hC, ↓reduceIte]
    by_cases hlt : mId < s.cap
    · simp only [ite_eq_left hlt]
      by_cases hsh : (s.mulSlots mId).shares.isNone = true
      · simp only [ite_eq_left hsh]
        cases (s.mulSlots mId).req 0 with
        | none => rfl
        | some sp0 =>
          cases (s.mulSlots mId).req 1 with
          | none => rfl
          | some sp1 =>
            dsimp only
            by_cases hsp : sp0 = sp1
            · simp only [ite_eq_left hsp]
              cases (s.hcomAnd.hcom.bank 0).bits sp0.idA <;>
                cases (s.hcomAnd.hcom.bank 1).bits sp0.idB <;> rfl
            · simp only [ite_eq_right hsp]
      · simp only [ite_eq_right hsh]
    · simp only [ite_eq_right hlt]

/-- Closed evaluation of the ideal execution machine on a party-port input. -/
theorem closeEval_authGMW2Ideal_party (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : AuthGMWInput 2) (sS : AGMWSimState) (sF : AuthGMWState 2) :
    Machine.closeEval (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle
        (.inl (i, x))).run (sS, sF)) =
      if i ∈ C then PMF.pure (none, (sS, sF))
      else PMF.pure ((sF.onInput i x).1, (sS, (sF.onInput i x).2)) := by
  refine (closeEval_execMachine_ideal_inl (fAuthGMW 2 cap) (authGMW2Sim cap) κ C i x
    (sS, sF)).trans ?_
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte]; rfl
  · simp only [hi, ↓reduceIte]
    change (PMF.pure (sF.onInput i x)).map (fun p => (p.1, (sS, p.2))) = _
    exact PMF.pure_map _ _

/-- Closed evaluation of the ideal execution machine on an adversary-routed party input. -/
theorem closeEval_authGMW2Ideal_routedParty (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : AuthGMWInput 2) (sS : AGMWSimState) (sF : AuthGMWState 2) :
    Machine.closeEval (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle
        (.inr (.inl (i, x)))).run (sS, sF)) =
      PMF.pure (.inl none, (sS, sF)) := by
  refine (closeEval_execMachine_ideal_inr (fAuthGMW 2 cap) (authGMW2Sim cap) κ C
    (.inl (i, x)) sS sF).trans ?_
  refine (congrArg (PMF.map _)
    (ProbOracleComp.runWith_pure (idealNetOracle (fAuthGMW 2 cap) C)
      ((.inl none : AGMWRealR), sS) sF)).trans (PMF.pure_map _ _)

/-- Closed evaluation of the ideal execution machine on a direct `fHComMul` subroutine query. -/
theorem closeEval_authGMW2Ideal_subNet (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 HComMulInput HComMulBackdoor)
    (sS : AGMWSimState) (sF : AuthGMWState 2) :
    Machine.closeEval (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle
        (.inr (.inr (.inr subQ)))).run (sS, sF)) =
      let res := routedPure C HComMulState.stepInput agmwSimStepBackdoor subQ sS.hm
      PMF.pure (.inr (.inr res.1), ({ sS with hm := res.2 }, sF)) := by
  refine (closeEval_execMachine_ideal_inr (fAuthGMW 2 cap) (authGMW2Sim cap) κ C
    (.inr (.inr subQ)) sS sF).trans ?_
  let res := routedPure C HComMulState.stepInput agmwSimStepBackdoor subQ sS.hm
  refine (congrArg (PMF.map _)
    (ProbOracleComp.runWith_pure (idealNetOracle (fAuthGMW 2 cap) C)
      ((.inr (.inr res.1) : AGMWRealR), { sS with hm := res.2 }) sF)).trans (PMF.pure_map _ _)

/-- Evaluate a simulator `AGMWIdealNetSpec` program against `fAuthGMW 2` for a given `sF`. -/
noncomputable def agmwSimRun (cap : ℕ → ℕ) (C : Finset (Fin 2)) {α : Type}
    (prog : ProbOracleComp AGMWIdealNetSpec α) (sF : AuthGMWState 2) :
    PMF (α × AuthGMWState 2) :=
  ProbOracleComp.runWith (idealNetOracle (fAuthGMW 2 cap) C) prog sF

theorem agmwSimRun_pure (cap : ℕ → ℕ) (C : Finset (Fin 2)) {α : Type} (a : α)
    (sF : AuthGMWState 2) : agmwSimRun cap C (pure a) sF = PMF.pure (a, sF) :=
  ProbOracleComp.runWith_pure _ a sF

theorem agmwSimRun_bind (cap : ℕ → ℕ) (C : Finset (Fin 2)) {α β : Type}
    (p : ProbOracleComp AGMWIdealNetSpec α) (k : α → ProbOracleComp AGMWIdealNetSpec β)
    (sF : AuthGMWState 2) :
    agmwSimRun cap C (p >>= k) sF =
      (agmwSimRun cap C p sF).bind fun y => agmwSimRun cap C (k y.1) y.2 :=
  ProbOracleComp.runWith_bind _ p k sF

theorem agmwSimRun_sample (cap : ℕ → ℕ) (C : Finset (Fin 2)) {α : Type}
    (p : ProbComp α) (sF : AuthGMWState 2) :
    agmwSimRun cap C (ProbOracleComp.sample p) sF = p.eval.map fun a => (a, sF) :=
  ProbOracleComp.runWith_sample _ p sF

theorem agmwSimRun_party_mem (cap : ℕ → ℕ) {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C)
    (x : AuthGMWInput 2) (sF : AuthGMWState 2) :
    agmwSimRun cap C (qAGMWIdealParty i x) sF = PMF.pure (sF.onInput i x) := by
  dsimp only [agmwSimRun, qAGMWIdealParty, queryNet]
  refine (ProbOracleComp.runWith_bind (idealNetOracle (fAuthGMW 2 cap) C) _ _ sF).trans ?_
  have hq : ProbOracleComp.runWith (idealNetOracle (fAuthGMW 2 cap) C)
      (ProbOracleComp.query (.inl (i, x))) sF =
      PMF.pure (Sum.inl (sF.onInput i x).1, (sF.onInput i x).2) := by
    refine (ProbOracleComp.runWith_query _ _ sF).trans ?_
    refine (idealNetOracle_inl (fAuthGMW 2 cap) C i x sF).trans ?_
    simp only [hi, ↓reduceIte]
    exact PMF.pure_map _ _
  refine (congrFun (congrArg PMF.bind hq) _).trans ?_
  refine (PMF.pure_bind _ _).trans ?_
  exact ProbOracleComp.runWith_pure _ _ _

theorem agmwSimRun_back (cap : ℕ → ℕ) (C : Finset (Fin 2))
    (bq : AuthGMWBackQ 2) (sF : AuthGMWState 2) :
    agmwSimRun cap C (qAGMWIdealBack bq) sF = PMF.pure (sF.onBackdoor bq) := by
  dsimp only [agmwSimRun, qAGMWIdealBack, queryNet]
  refine (ProbOracleComp.runWith_bind (idealNetOracle (fAuthGMW 2 cap) C) _ _ sF).trans ?_
  have hq : ProbOracleComp.runWith (idealNetOracle (fAuthGMW 2 cap) C)
      (ProbOracleComp.query (.inr bq)) sF =
      PMF.pure (Sum.inr (sF.onBackdoor bq).1, (sF.onBackdoor bq).2) := by
    refine (ProbOracleComp.runWith_query _ _ sF).trans ?_
    refine (idealNetOracle_inr (fAuthGMW 2 cap) C bq sF).trans ?_
    exact PMF.pure_map _ _
  refine (congrFun (congrArg PMF.bind hq) _).trans ?_
  refine (PMF.pure_bind _ _).trans ?_
  exact ProbOracleComp.runWith_pure _ _ _

/-- Closed evaluation of the ideal execution machine on an outer-network query `q : AGMWNetQ`. -/
theorem closeEval_authGMW2Ideal_net (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : AGMWNetQ) (sS : AGMWSimState) (sF : AuthGMWState 2) :
    Machine.closeEval (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle
        (.inr (.inr (.inl q)))).run (sS, sF)) =
      (agmwSimRun cap C (agmwSimNet (cap κ) C q sS) sF).map
        fun y => (.inr (.inl .ack), y) := by
  refine (closeEval_execMachine_ideal_inr (fAuthGMW 2 cap) (authGMW2Sim cap) κ C
    (.inr (.inl q)) sS sF).trans ?_
  refine (congrArg (PMF.map _)
    (ProbOracleComp.runWith_map (idealNetOracle (fAuthGMW 2 cap) C)
      (fun sS' => ((.inr (.inl .ack) : AGMWRealR), sS'))
      (agmwSimNet (cap κ) C q sS) sF)).trans ?_
  exact PMF.map_comp _ _ _

/-- Closed evaluation of the real execution machine on a routed `fHComMul` party input. -/
theorem closeEval_authGMW2Real_subNet_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComMulInput) (st : Fin 2 → AGMWPartyState) (hm : HComMulState) :
    Machine.closeEval (((corruptRouter C (authGMW2Protocol cap κ C)).handle
        (.inr (.inr (.inr (.inl (i, x)))))).run (st, hm)) =
      if i ∈ C then
        PMF.pure (.inr (.inr (.inl (hm.stepInput i x).1)), (st, (hm.stepInput i x).2))
      else PMF.pure (.inr (.inr (.inl none)), (st, hm)) := by
  refine (closeEval_authGMW2Real_subNet cap κ C (.inl (i, x)) st hm).trans ?_
  have hIn : ((fHComMul (authGMW2MulCap cap)).onInput i x).run hm =
      pure (hm.stepInput i x) := rfl
  have hr : ((fHComMul (authGMW2MulCap cap)).routedStep C (.inl (i, x))).run hm =
      if i ∈ C then pure (.inl (hm.stepInput i x).1, (hm.stepInput i x).2)
      else pure (.inl none, hm) := by
    by_cases hi : i ∈ C
    · simp only [IdealFunctionality.routedStep, routeNet, hi, ↓reduceIte]
      exact (StateT.run_map Sum.inl ((fHComMul (authGMW2MulCap cap)).onInput i x) hm).trans
        ((congrArg (Functor.map _) hIn).trans (map_pure _ _))
    · simp only [IdealFunctionality.routedStep, routeNet, hi, ↓reduceIte]; rfl
  refine (congrArg (fun p : ProbComp _ => p.eval.map _) hr).trans ?_
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] <;>
    exact (congrArg (PMF.map _) (ProbComp.eval_pure _)).trans (PMF.pure_map _ _)

/-- Closed evaluation of the real execution machine on a direct `fHComMul` backdoor query. -/
theorem closeEval_authGMW2Real_subNet_inr (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (bq : HComMulBackdoor) (st : Fin 2 → AGMWPartyState) (hm : HComMulState) :
    Machine.closeEval (((corruptRouter C (authGMW2Protocol cap κ C)).handle
        (.inr (.inr (.inr (.inr bq))))).run (st, hm)) =
      (hm.stepBackdoor bq).eval.map fun p => (.inr (.inr (.inr p.1)), (st, p.2)) := by
  refine (closeEval_authGMW2Real_subNet cap κ C (.inr bq) st hm).trans ?_
  have hr : (((fHComMul (authGMW2MulCap cap)).routedStep C (.inr bq)).run hm).eval =
      (hm.stepBackdoor bq).eval.map fun p => (Sum.inr p.1, p.2) := by
    simp only [IdealFunctionality.routedStep, routeNet]
    exact (congrArg ProbComp.eval
      (StateT.run_map Sum.inr ((fHComMul (authGMW2MulCap cap)).onBackdoor bq) hm)).trans
      (ProbComp.eval_map _ _)
  exact (congrArg (PMF.map _) hr).trans (PMF.map_comp _ _ _)

/-- When `hm.corrupt ≠ ∅`, a direct `fHComMul` subroutine query evaluates deterministically via
`routedPure` and `agmwSimStepBackdoor`. -/
theorem closeEval_authGMW2Real_subNet_of_ne_empty (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 HComMulInput HComMulBackdoor)
    (st : Fin 2 → AGMWPartyState) (hm : HComMulState) (hC : hm.corrupt ≠ ∅) :
    Machine.closeEval (((corruptRouter C (authGMW2Protocol cap κ C)).handle
        (.inr (.inr (.inr subQ)))).run (st, hm)) =
      let res := routedPure C HComMulState.stepInput agmwSimStepBackdoor subQ hm
      PMF.pure (.inr (.inr res.1), (st, res.2)) := by
  rcases subQ with ⟨i, x⟩ | bq
  · refine (closeEval_authGMW2Real_subNet_inl cap κ C i x st hm).trans ?_
    by_cases hi : i ∈ C <;> simp only [routedPure_inl, hi, ↓reduceIte] <;> rfl
  · refine (closeEval_authGMW2Real_subNet_inr cap κ C bq st hm).trans ?_
    dsimp only [routedPure]
    rw [agmw_stepBackdoor_eq_sim_of_ne_empty bq hm hC, ProbComp.eval_pure, PMF.pure_map]
    rfl

/-! ### Shared `HComMulState` public-equivalence lemmas -/

/-- Two `HComMulState`s agree on all public metadata, commitment occupancy, openings, AND-proof
slots, and multiplication-slot metadata. -/
structure AGMWMulPubEq (s₁ s₂ : HComMulState) : Prop where
  /-- Equal static corruption sets. -/
  corrupt_eq : s₁.corrupt = s₂.corrupt
  /-- Public equivalence of both directional banks. -/
  bank_eq : ∀ i, HComState.PubEq (agmwBank s₁ i) (agmwBank s₂ i)
  /-- Equal AND-proof slot tables. -/
  and_eq : s₁.hcomAnd.andSlots = s₂.hcomAnd.andSlots
  /-- Equal multiplication requests. -/
  mul_req : ∀ mId, (s₁.mulSlots mId).req = (s₂.mulSlots mId).req
  /-- Equal multiplication computed flags. -/
  mul_isSome : ∀ mId, (s₁.mulSlots mId).shares.isSome = (s₂.mulSlots mId).shares.isSome
  /-- Equal `outCommitted` flags. -/
  mul_out : ∀ mId, (s₁.mulSlots mId).outCommitted = (s₂.mulSlots mId).outCommitted
  /-- Equal `delivered` flags. -/
  mul_deliv : ∀ mId, (s₁.mulSlots mId).delivered = (s₂.mulSlots mId).delivered
  /-- Equal `aborted` flags. -/
  mul_abort : ∀ mId, (s₁.mulSlots mId).aborted = (s₂.mulSlots mId).aborted

/-- Two `AGMWMulPubEq`-equivalent states have equal slot capacities. -/
theorem AGMWMulPubEq.cap_eq {s₁ s₂ : HComMulState} (h : AGMWMulPubEq s₁ s₂) :
    s₁.cap = s₂.cap := (h.bank_eq 0).cap_eq

/-- Querying multiplication output preserves share presence across `AGMWMulPubEq`-equivalent
states. -/
theorem AGMWMulPubEq.extractMulShare_isSome {s₁ s₂ : HComMulState} (h : AGMWMulPubEq s₁ s₂)
    (i : Fin 2) (mId : ℕ) :
    (agmwExtractMulShare (s₁.stepInput i (.queryMul mId)).1).isSome =
      (agmwExtractMulShare (s₂.stepInput i (.queryMul mId)).1).isSome := by
  dsimp only [HComMulState.stepInput]
  rw [h.cap_eq, h.mul_deliv mId, h.mul_abort mId]
  have hs := h.mul_isSome mId
  by_cases hlt : mId < s₂.cap <;> simp only [hlt, ↓reduceIte]
  by_cases hd : (s₂.mulSlots mId).delivered i = true <;> simp only [hd, ↓reduceIte]
  · rcases h1 : (s₁.mulSlots mId).shares with _ | ⟨_, _⟩ <;>
      rcases h2 : (s₂.mulSlots mId).shares with _ | ⟨_, _⟩ <;>
      simp_all [agmwExtractMulShare]
  · by_cases ha : (s₂.mulSlots mId).aborted i = true <;> simp [ha]

/-- Adding a `proveAnd` entry leaves every party's commitment bank unchanged. -/
theorem agmw_bank_simProveAnd (hm : HComMulState) (i k : Fin 2) (a b d : ℕ) :
    agmwBank (agmwSimProveAnd i a b d hm) k = agmwBank hm k := by
  dsimp only [agmwSimProveAnd]
  split <;> rfl

/-- Adding a `proveAnd` entry leaves all multiplication slots unchanged. -/
theorem agmw_mul_simProveAnd (hm : HComMulState) (i : Fin 2) (a b d : ℕ) :
    (agmwSimProveAnd i a b d hm).mulSlots = hm.mulSlots := by
  dsimp only [agmwSimProveAnd]
  split <;> rfl

/-- Committing to an unused in-bounds bank slot updates `hm` via `HComMulState.setBankBit`. -/
theorem agmw_stepInput_commit_eq {hm : HComMulState} {i : Fin 2} {id : ℕ} {b : Bool}
    (hlt : id < (agmwBank hm i).cap) (hnone : (agmwBank hm i).bits id = none) :
    (hm.stepInput i (.commit id b)).2 = hm.setBankBit i id b := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepSender, HComMulState.setBankBit]
  simp only [agmwBank] at hlt hnone
  simp [hlt, hnone]

/-- Linearly opening committed bank slots updates `hm` via `agmwSetBankOpened`. -/
theorem agmw_stepInput_openLin_eq {hm : HComMulState} {i : Fin 2} {ids : List ℕ}
    (hall : (agmwBank hm i).allCommitted ids = true) :
    (hm.stepInput i (.openLin ids)).2 =
      agmwSetBankOpened hm i ids (xorBits (agmwBank hm i).bits ids) := by
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepSender, agmwSetBankOpened]
  simp only [agmwBank] at hall ⊢
  simp [hall]

/-- Requesting a fresh in-bounds multiplication slot updates `hm` via `HComMulState.setMul`. -/
theorem agmw_stepInput_reqMul_eq {hm : HComMulState} {i : Fin 2} {mId : ℕ} {sp : MulSpec}
    (hmId : mId < hm.cap) (hsp : sp.inBounds hm.cap = true)
    (hnone : (hm.mulSlots mId).req i = none) :
    (hm.stepInput i (.reqMul mId sp)).2 =
      hm.setMul mId
        { hm.mulSlots mId with req := Function.update (hm.mulSlots mId).req i (some sp) } := by
  dsimp only [HComMulState.stepInput]
  simp [hmId, hsp, hnone]

/-- Querying a commitment produces identical outputs across `AGMWMulPubEq`-equivalent states. -/
theorem AGMWMulPubEq.queryCommit_eq {s₁ s₂ : HComMulState} (h : AGMWMulPubEq s₁ s₂)
    (i : Fin 2) (id : ℕ) :
    (s₁.stepInput i (.queryCommit id)).1 = (s₂.stepInput i (.queryCommit id)).1 := by
  have hb := h.bank_eq (1 - i)
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepReceiver]
  simp only [agmwBank] at hb
  rw [h.cap_eq, hb.comDeliv_eq, hb.aborted_eq]
  split_ifs <;> rfl

/-- Querying an opening produces identical outputs across `AGMWMulPubEq`-equivalent states. -/
theorem AGMWMulPubEq.queryOpen_eq {s₁ s₂ : HComMulState} (h : AGMWMulPubEq s₁ s₂)
    (i : Fin 2) (ids : List ℕ) :
    (s₁.stepInput i (.queryOpen ids)).1 = (s₂.stepInput i (.queryOpen ids)).1 := by
  have hb := h.bank_eq (1 - i)
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepReceiver]
  simp only [agmwBank] at hb
  rw [h.cap_eq, hb.openDeliv_eq, hb.opened_eq, hb.aborted_eq]
  split_ifs <;> rfl

/-- Querying an AND gate produces identical outputs across `AGMWMulPubEq`-equivalent states. -/
theorem AGMWMulPubEq.queryAnd_eq {s₁ s₂ : HComMulState} (h : AGMWMulPubEq s₁ s₂)
    (i : Fin 2) (idA idB idD : ℕ) :
    (s₁.stepInput i (.queryAnd idA idB idD)).1 = (s₂.stepInput i (.queryAnd idA idB idD)).1 := by
  have hb := h.bank_eq (1 - i)
  dsimp only [HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput]
  simp only [agmwBank] at hb
  rw [h.cap_eq, h.and_eq, hb.aborted_eq]
  cases s₂.hcomAnd.andSlots (1 - i) idD <;> dsimp only <;> split_ifs <;> rfl

/-- `HComAndState.stepBackdoor` returns identical outputs and preserves `AGMWMulPubEq`. -/
theorem AGMWMulPubEq.hcomAnd_stepBackdoor {s₁ s₂ : HComMulState} (hp : AGMWMulPubEq s₁ s₂)
    (bq : HComAndBackdoor) :
    (s₁.hcomAnd.stepBackdoor bq).1 = (s₂.hcomAnd.stepBackdoor bq).1 ∧
      AGMWMulPubEq { s₁ with hcomAnd := (s₁.hcomAnd.stepBackdoor bq).2 }
        { s₂ with hcomAnd := (s₂.hcomAnd.stepBackdoor bq).2 } := by
  cases bq with
  | hcom q =>
    obtain ⟨hr, hbk⟩ := (hp.bank_eq q.sender).stepBackdoor q.cmd
    dsimp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor]
    refine ⟨congrArg (Option.map HComOutput.toAnd) hr, { hp with bank_eq := fun k => ?_ }⟩
    rcases eq_or_ne k q.sender with rfl | hk
    · simpa [agmwBank] using hbk
    · simpa [agmwBank, hk] using hp.bank_eq k
  | queryAnd s d | deliverAnd s d =>
    have hab : (s₁.hcomAnd.hcom.bank s).aborted = (s₂.hcomAnd.hcom.bank s).aborted :=
      (hp.bank_eq s).aborted_eq
    dsimp only [HComAndState.stepBackdoor]
    rw [hp.and_eq, hab]
    split_ifs
    all_goals cases s₂.hcomAnd.andSlots s d <;> first
      | exact ⟨rfl, hp⟩
      | exact ⟨rfl, { hp with and_eq := by simp [HComAndState.setAnd, hp.and_eq] }⟩
  | abortAnd s d =>
    dsimp only [HComAndState.stepBackdoor]
    rw [hp.and_eq]
    cases s₂.hcomAnd.andSlots s d <;>
      exact ⟨rfl, { hp with and_eq := by simp [HComAndState.setAnd, hp.and_eq] }⟩

/-- An `HComAnd` backdoor step preserves agreement of party `j`'s commitment bank. -/
theorem agmwBank_hcomAnd_stepBackdoor {s₁ s₂ : HComMulState} {j : Fin 2}
    (hcb : agmwBank s₁ j = agmwBank s₂ j) (bq : HComAndBackdoor) :
    agmwBank { s₁ with hcomAnd := (s₁.hcomAnd.stepBackdoor bq).2 } j =
      agmwBank { s₂ with hcomAnd := (s₂.hcomAnd.stepBackdoor bq).2 } j := by
  have hcb' : s₁.hcomAnd.hcom.bank j = s₂.hcomAnd.hcom.bank j := hcb
  cases bq with
  | hcom q =>
    dsimp only [agmwBank, HComAndState.stepBackdoor, HCom2State.stepBackdoor]
    rcases eq_or_ne j q.sender with rfl | hk
    · simp [hcb']
    · simp [hk, hcb']
  | queryAnd s d | abortAnd s d =>
    dsimp only [agmwBank, HComAndState.stepBackdoor]
    cases s₁.hcomAnd.andSlots s d <;> cases s₂.hcomAnd.andSlots s d <;> exact hcb'
  | deliverAnd s d =>
    dsimp only [agmwBank, HComAndState.stepBackdoor]
    split_ifs <;> cases s₁.hcomAnd.andSlots s d <;> cases s₂.hcomAnd.andSlots s d <;> exact hcb'

/-- On `AGMWMulPubEq`-equivalent states, `computeMul` is either a joint no-op or populates
`slot.shares` in both states via `HComMulState.corruptMulShares` at existentially quantified
witness bits `a₁ b₁ a₂ b₂` (or `(false, false)` when `corrupt = ∅`). -/
theorem AGMWMulPubEq.computeMul_cases {s₁ s₂ : HComMulState} (hp : AGMWMulPubEq s₁ s₂)
    (mId : ℕ) (cs : Bool) :
    (agmwSimStepBackdoor (.computeMul mId cs) s₁ = (.ack, s₁) ∧
      agmwSimStepBackdoor (.computeMul mId cs) s₂ = (.ack, s₂)) ∨
    ∃ a₁ b₁ a₂ b₂,
      agmwSimStepBackdoor (.computeMul mId cs) s₁ = (.ack, s₁.setMul mId
        { s₁.mulSlots mId with
          shares := some
            (if s₁.corrupt = ∅ then (false, false) else s₁.corruptMulShares a₁ b₁ cs) }) ∧
      agmwSimStepBackdoor (.computeMul mId cs) s₂ = (.ack, s₂.setMul mId
        { s₂.mulSlots mId with
          shares := some
            (if s₂.corrupt = ∅ then (false, false) else s₂.corruptMulShares a₂ b₂ cs) }) := by
  have hnone_eq : (s₁.mulSlots mId).shares.isNone = (s₂.mulSlots mId).shares.isNone := by
    rw [← Option.not_isSome, hp.mul_isSome mId, Option.not_isSome]
  dsimp only [agmwSimStepBackdoor]
  rw [hp.cap_eq, hnone_eq, hp.mul_req mId]
  by_cases hlt : mId < s₂.cap <;> by_cases hsh : (s₂.mulSlots mId).shares.isNone = true <;>
    simp only [hlt, hsh, ↓reduceIte, Bool.false_eq_true]
  · cases (s₂.mulSlots mId).req 0 <;> cases (s₂.mulSlots mId).req 1 <;> dsimp only
    case some.some sp0 sp1 =>
      by_cases hsp : sp0 = sp1
      · subst hsp
        simp only [↓reduceIte]
        have h0 := (hp.bank_eq 0).bits_rel sp0.idA
        have h1 := (hp.bank_eq 1).bits_rel sp0.idB
        cases ha1 : (agmwBank s₁ 0).bits sp0.idA <;> cases ha2 : (agmwBank s₂ 0).bits sp0.idA
        · exact Or.inl ⟨by simp, by simp⟩
        · simp [ha1, ha2] at h0
        · simp [ha1, ha2] at h0
        · cases hb1 : (agmwBank s₁ 1).bits sp0.idB <;> cases hb2 : (agmwBank s₂ 1).bits sp0.idB
          · exact Or.inl ⟨by simp, by simp⟩
          · simp [hb1, hb2] at h1
          · simp [hb1, hb2] at h1
          · exact Or.inr ⟨_, _, _, _, rfl, rfl⟩
      · exact Or.inl ⟨by simp [hsp], by simp [hsp]⟩
    all_goals exact Or.inl ⟨rfl, rfl⟩
  all_goals exact Or.inl ⟨trivial, trivial⟩

/-- On `AGMWMulPubEq`-equivalent states, `commitMulOut` is either a joint no-op or commits
each state's share of `slot.shares` to the same output bank slot. -/
theorem AGMWMulPubEq.commitMulOut_cases {s₁ s₂ : HComMulState} (hp : AGMWMulPubEq s₁ s₂)
    (mId : ℕ) (i : Fin 2) :
    (agmwSimStepBackdoor (.commitMulOut mId i) s₁ = (.ack, s₁) ∧
      agmwSimStepBackdoor (.commitMulOut mId i) s₂ = (.ack, s₂)) ∨
    ∃ (sp : MulSpec) (u₁ v₁ u₂ v₂ : Bool),
      (s₁.mulSlots mId).shares = some (u₁, v₁) ∧ (s₂.mulSlots mId).shares = some (u₂, v₂) ∧
      agmwSimStepBackdoor (.commitMulOut mId i) s₁ = (.ack, (s₁.setMul mId
        { s₁.mulSlots mId with
          outCommitted := Function.update (s₁.mulSlots mId).outCommitted i true }).setBankBit
        i (if i = 0 then sp.idU else sp.idV) (if i = 0 then u₁ else v₁)) ∧
      agmwSimStepBackdoor (.commitMulOut mId i) s₂ = (.ack, (s₂.setMul mId
        { s₂.mulSlots mId with
          outCommitted := Function.update (s₂.mulSlots mId).outCommitted i true }).setBankBit
        i (if i = 0 then sp.idU else sp.idV) (if i = 0 then u₂ else v₂)) := by
  dsimp only [agmwSimStepBackdoor]
  rw [hp.cap_eq, hp.mul_req mId]
  by_cases hlt : mId < s₂.cap <;> simp only [hlt, ↓reduceIte]
  · cases (s₂.mulSlots mId).req 0 with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some sp =>
      have hms := hp.mul_isSome mId
      have hbk := (hp.bank_eq i).bits_rel (if i = 0 then sp.idU else sp.idV)
      rcases hs1 : (s₁.mulSlots mId).shares with _ | ⟨u₁, v₁⟩ <;>
        rcases hs2 : (s₂.mulSlots mId).shares with _ | ⟨u₂, v₂⟩ <;>
        simp only [hs1, hs2, Option.isSome_none, Option.isSome_some] at hms ⊢
      · exact Or.inl ⟨trivial, trivial⟩
      · cases hms
      · cases hms
      · cases hb1 : (agmwBank s₁ i).bits (if i = 0 then sp.idU else sp.idV) <;>
          cases hb2 : (agmwBank s₂ i).bits (if i = 0 then sp.idU else sp.idV)
        · exact Or.inr ⟨sp, u₁, v₁, u₂, v₂, rfl, rfl, rfl, rfl⟩
        · simp [hb1, hb2] at hbk
        · simp [hb1, hb2] at hbk
        · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨trivial, trivial⟩

/-- On `AGMWMulPubEq`-equivalent states, `deliverMul` is either a joint no-op or evaluates
the delivery condition on aligned `MulSpec` inputs and share pairs `(u₁, v₁)` / `(u₂, v₂)`. -/
theorem AGMWMulPubEq.deliverMul_cases {s₁ s₂ : HComMulState} (hp : AGMWMulPubEq s₁ s₂)
    (mId : ℕ) (i : Fin 2) :
    (agmwSimStepBackdoor (.deliverMul mId i) s₁ = (.ack, s₁) ∧
      agmwSimStepBackdoor (.deliverMul mId i) s₂ = (.ack, s₂)) ∨
    ∃ (sp : MulSpec) (u₁ v₁ u₂ v₂ : Bool),
      (s₁.mulSlots mId).req 0 = some sp ∧
      (s₁.mulSlots mId).shares = some (u₁, v₁) ∧ (s₂.mulSlots mId).shares = some (u₂, v₂) ∧
      agmwSimStepBackdoor (.deliverMul mId i) s₁ =
        (if ((0 : Fin 2) ∈ s₁.corrupt ∨ (s₁.mulSlots mId).outCommitted 0 = true) ∧
            ((1 : Fin 2) ∈ s₁.corrupt ∨ (s₁.mulSlots mId).outCommitted 1 = true) ∧
            (agmwBank s₁ 0).bits sp.idU = some u₁ ∧ (agmwBank s₁ 1).bits sp.idV = some v₁ then
          (.ack, s₁.setMul mId { s₁.mulSlots mId with
            delivered := Function.update (s₁.mulSlots mId).delivered i true })
        else (.ack, s₁)) ∧
      agmwSimStepBackdoor (.deliverMul mId i) s₂ =
        (if ((0 : Fin 2) ∈ s₂.corrupt ∨ (s₂.mulSlots mId).outCommitted 0 = true) ∧
            ((1 : Fin 2) ∈ s₂.corrupt ∨ (s₂.mulSlots mId).outCommitted 1 = true) ∧
            (agmwBank s₂ 0).bits sp.idU = some u₂ ∧ (agmwBank s₂ 1).bits sp.idV = some v₂ then
          (.ack, s₂.setMul mId { s₂.mulSlots mId with
            delivered := Function.update (s₂.mulSlots mId).delivered i true })
        else (.ack, s₂)) := by
  dsimp only [agmwSimStepBackdoor]
  rw [hp.cap_eq, hp.mul_abort mId, hp.mul_deliv mId, hp.mul_req mId]
  by_cases hlt : mId < s₂.cap <;>
    by_cases had : (!(s₂.mulSlots mId).aborted i && !(s₂.mulSlots mId).delivered i) = true <;>
    simp only [hlt, had, ↓reduceIte, Bool.false_eq_true]
  · cases hr2 : (s₂.mulSlots mId).req 0 with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some sp =>
      have hms := hp.mul_isSome mId
      rcases hs1 : (s₁.mulSlots mId).shares with _ | ⟨u₁, v₁⟩ <;>
        rcases hs2 : (s₂.mulSlots mId).shares with _ | ⟨u₂, v₂⟩ <;>
        simp only [hs1, hs2, Option.isSome_none, Option.isSome_some] at hms ⊢
      · exact Or.inl ⟨trivial, trivial⟩
      · cases hms
      · cases hms
      · exact Or.inr ⟨sp, u₁, v₁, u₂, v₂, rfl, rfl, rfl, rfl, rfl⟩
  all_goals exact Or.inl ⟨trivial, trivial⟩

/-! ### Both-corrupt exact simulation (`0 ∈ C ∧ 1 ∈ C`) -/

private theorem agmw_mem_of_both {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (h1 : (1 : Fin 2) ∈ C) (i : Fin 2) : i ∈ C := by
  fin_cases i <;> assumption

private theorem agmw_stepInput_corrupt (i : Fin 2) (x : HComMulInput) (hm : HComMulState) :
    (hm.stepInput i x).2.corrupt = hm.corrupt := by
  cases x with
  | commit _ _ | openLin _ | proveAnd _ _ => rfl
  | queryCommit id => rw [agmw_stepInput_queryCommit_snd]
  | queryOpen ids => rw [agmw_stepInput_queryOpen_snd]
  | queryAnd a b d => rw [agmw_stepInput_queryAnd_snd]
  | queryMul mId => rw [agmw_stepInput_queryMul_snd]
  | reqMul _ _ => dsimp only [HComMulState.stepInput]; split <;> rfl

private theorem agmw_simStepBackdoor_corrupt (q : HComMulBackdoor) (hm : HComMulState) :
    (agmwSimStepBackdoor q hm).2.corrupt = hm.corrupt := by
  cases q with
  | hcomAnd _ => rfl
  | queryMul _ | abortMul _ _ =>
    dsimp only [agmwSimStepBackdoor]; split_ifs <;> rfl
  | commitMulOut mId _ | deliverMul mId _ =>
    dsimp only [agmwSimStepBackdoor]
    repeat' (first | rfl | split)
  | computeMul mId _ =>
    dsimp only [agmwSimStepBackdoor]
    repeat' (first | rfl | split)

private theorem agmw_pure_support_sim {α : Type} {a b : α} {s' s : AGMWSimState}
    {t' t : AuthGMWState 2}
    (h : (a, (s', t')) ∈ (PMF.pure (b, (s, t)) : PMF (α × AGMWIdealState)).support) : s' = s :=
  (Prod.mk.inj (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp h)).2).1

private theorem agmw_bothCorrupt_keep (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (hall : ∀ i : Fin 2, i ∈ C) (hS : ∀ q sS, agmwSimNet (cap κ) C q sS = pure sS)
    (q : (Fin 2 × AuthGMWInput 2) ⊕ AGMWRealQ)
    (sS : AGMWSimState) (sF : AuthGMWState 2) (hcor : sS.hm.corrupt = C)
    (resp : execSpec 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR q)
    (sS' : AGMWSimState) (sF' : AuthGMWState 2)
    (hy : (resp, (sS', sF')) ∈ (Machine.closeEval
      (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle q).run
        (sS, sF))).support) : sS'.hm.corrupt = C := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q | subQ
  · rw [closeEval_authGMW2Ideal_party] at hy
    simp only [hall i, ↓reduceIte] at hy
    exact (agmw_pure_support_sim hy).symm ▸ hcor
  · rw [closeEval_authGMW2Ideal_routedParty] at hy
    exact (agmw_pure_support_sim hy).symm ▸ hcor
  · rw [closeEval_authGMW2Ideal_net, hS, agmwSimRun_pure, PMF.pure_map] at hy
    exact (agmw_pure_support_sim hy).symm ▸ hcor
  · rw [closeEval_authGMW2Ideal_subNet] at hy
    rw [agmw_pure_support_sim hy]
    rcases subQ with ⟨i, x⟩ | bq
    · simpa only [routedPure_inl, hall i, ↓reduceIte, agmw_stepInput_corrupt] using hcor
    · simpa only [routedPure_inr, agmw_simStepBackdoor_corrupt] using hcor

/-- Exact zero-error simulation of `authGMW2Protocol cap` when both parties are corrupted
(`0 ∈ C ∧ 1 ∈ C`). -/
theorem eval_exec_authGMW2_bothCorrupt (cap : ℕ → ℕ) (κ : ℕ) {C : Finset (Fin 2)}
    (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C)
    (Z : Environment 2 (AuthGMWInput 2) AuthGMWOutput AGMWRealQ AGMWRealR) (z : List Bool) :
    (exec (authGMW2Protocol cap) (dummyAdversary 2 _ _) C Z κ z).eval =
      (exec (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) C Z κ z).eval := by
  have hall := agmw_mem_of_both h0 h1
  have hne : C ≠ ∅ := Finset.ne_empty_of_mem h0
  have hS : ∀ q sS, agmwSimNet (cap κ) C q sS = pure sS := fun q sS => by
    cases q <;> simp [agmwSimNet, hall]
  let st₀ : Fin 2 → AGMWPartyState := fun _ => {}
  have hwrap {α : Type} {a : α} {s : AGMWSimState} {t : AuthGMWState 2} :
      PMF.pure (a, st₀, s.hm) = (PMF.pure (a, (s, t))).bind
        fun y : α × AGMWIdealState => PMF.pure (y.1, st₀, y.2.1.hm) := by rw [PMF.pure_bind]
  rw [exec_dummyAdversary, exec]
  refine Machine.eval_run_eq_of_kernel (corruptRouter C (authGMW2Protocol cap κ C))
    (execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C)
    (fun sI : AGMWIdealState => sI.1.hm.corrupt = C)
    (fun sI : AGMWIdealState => PMF.pure (st₀, sI.1.hm)) ?_ ?_ ?_ ?_ (Z κ z)
  · intro q ⟨(sS : AGMWSimState), (sF : AuthGMWState 2)⟩ hcor
    change (PMF.pure (st₀, sS.hm)).bind (fun s₁ : AGMWRealState =>
      Machine.closeEval (((corruptRouter C (authGMW2Protocol cap κ C)).handle q).run s₁)) =
      (Machine.closeEval (((execMachine (fAuthGMW 2 cap).toProtocol (authGMW2Sim cap) κ C).handle
        q).run (sS, sF))).bind fun y : _ × AGMWIdealState =>
          (PMF.pure (st₀, y.2.1.hm)).map fun s₁ : AGMWRealState =>
            (y.1, s₁)
    rw [PMF.pure_bind]
    rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q | subQ
    · refine (closeEval_authGMW2Real_party cap κ C i x st₀ sS.hm).trans ?_
      rw [closeEval_authGMW2Ideal_party]
      simp only [hall i, ↓reduceIte, PMF.pure_map]
      exact hwrap
    · refine (closeEval_authGMW2Real_routedParty cap κ C i x st₀ sS.hm).trans ?_
      rw [closeEval_authGMW2Ideal_routedParty]
      simp only [PMF.pure_map]
      exact hwrap
    · have hR : agmwRealNetStep (cap κ) C q st₀ sS.hm = (st₀, sS.hm) := by
        cases q <;> simp [agmwRealNetStep, agmwSetReady, agmwSetAbort, hall, funext_iff, st₀]
      refine (closeEval_authGMW2Real_net cap κ C q st₀ sS.hm).trans ?_
      rw [hR, closeEval_authGMW2Ideal_net, hS, agmwSimRun_pure]
      simp only [PMF.pure_map]
      exact hwrap
    · refine (closeEval_authGMW2Real_subNet_of_ne_empty cap κ C subQ st₀ sS.hm
        (hcor ▸ hne)).trans ?_
      rw [closeEval_authGMW2Ideal_subNet]
      simp only [PMF.pure_map]
      exact hwrap (s := { sS with hm := _ })
  · rintro q ⟨(sS : AGMWSimState), (sF : AuthGMWState 2)⟩ hcor
      ⟨resp, (sS' : AGMWSimState), (sF' : AuthGMWState 2)⟩ hy
    exact agmw_bothCorrupt_keep cap κ hall hS q sS sF hcor resp sS' sF' hy
  · simp only [execMachine, authGMW2Protocol, compose, hybridWrap, authGMW2Hybrid, fHComMul,
      IdealFunctionality.toProtocol, authGMW2MulCap, authGMW2Sim, fAuthGMW, corruptRouter,
      liftAdversary, Machine.liftRight, Machine.comp, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind]
    rfl
  · rintro ⟨(sS : AGMWSimState), (sF : AuthGMWState 2)⟩ hs
    simp only [execMachine, Machine.comp, liftAdversary, Machine.liftRight, authGMW2Sim, fAuthGMW,
      IdealFunctionality.toProtocol, corruptRouter, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind] at hs
    exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp (hs : (sS, sF) ∈
      (PMF.pure (AGMWSimState.init (cap κ) C, { cap := cap κ }) :
        PMF AGMWIdealState).support))).1.symm ▸ rfl

end Cslib.Crypto.Protocols.UC
