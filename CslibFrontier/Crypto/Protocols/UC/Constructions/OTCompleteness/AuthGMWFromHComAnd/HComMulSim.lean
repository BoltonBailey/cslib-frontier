/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulReal

/-!
# Lazy Straight-Line Simulator for `hComMulProtocol`

This module defines the universal constant-budget (`≤ 4`) lazy straight-line simulator
`hComMulSim cap` realizing `fHComMul cap` from `hComMulProtocol cap`:

* **User vs. auxiliary separation:** For honest banks `sender ∉ C`, user slots (`< cap κ`) and
  pure user openings (`ids.all (· < cap κ)`) route directly to `fHComMul`, while auxiliary slots
  (`≥ cap κ`) and protocol openings (`linY1`, `linA1`, `linY2`, `linA2`, `linB2`, `linD`, `linE`,
  `linCheckU`, `linCheckV`) live in the simulator's local `HComAndState`.
* **Lazy sampling:** Honest party `0`'s linear-check values `(y_t, A_t)`, OT outputs (when
  `1 ∈ C`), and Beaver mask `d` are sampled lazily when revealed; honest party `1`'s choice bits
  (when `0 ∈ C`) are sampled at the `check0Com` barrier and Beaver mask `e` is sampled at `openE`.
  This yields direct single-hop kernel proofs for all four static corruption sets.

## Main definitions

* `Cslib.Crypto.Protocols.UC.HComMulSimState`, `hComMulSimSub0`, `hComMulSimSub1`,
  `hComMulSimNetP0`, `hComMulSimNetP1`, `hComMulSim`: straight-line simulator for `fHComMul cap`.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString

/-! ### Pure `HComAndState` and lazy-check helpers for `hComMulSim` -/

/-- Set a committed bit directly in bank `sender` without disturbing delivery flags. -/
def HComAndState.setBit (h : HComAndState) (sender : Fin 2) (id : ℕ) (b : Bool) : HComAndState :=
  let bk := h.hcom.bank sender
  let bk' := { bk with bits := Function.update bk.bits id (some b) }
  { h with hcom := { bank := Function.update h.hcom.bank sender bk' } }

/-- Overwrite `k` committed bits in bank `sender` along `slotFn 0, …, slotFn (k - 1)`. -/
def setBitsList (h : HComAndState) (sender : Fin 2) (slotFn : ℕ → ℕ) (bs : List Bool) :
    ℕ → HComAndState
  | 0 => h
  | k + 1 => (setBitsList h sender slotFn bs k).setBit sender (slotFn k) (bs.getD k false)

/-- Directly record an opened XOR value `val` for linear combination `ids` in bank `sender`. -/
def HComAndState.setOpened (h : HComAndState) (sender : Fin 2) (ids : List ℕ) (val : Bool) :
    HComAndState :=
  let bk := h.hcom.bank sender
  let bk' := { bk with opened := Function.update bk.opened ids (some val) }
  { h with hcom := { bank := Function.update h.hcom.bank sender bk' } }

/-- Record `k` linear-check pairs `(linY t e_t ↦ ys[t], linA t e_t ↦ as[t])` in bank `0`. -/
def setOpenedPairLoop (linY linA : ℕ → Bool → List ℕ) (es ys as : List Bool) :
    ℕ → HComAndState → HComAndState
  | 0, h => h
  | k + 1, h =>
    let h1 := setOpenedPairLoop linY linA es ys as k h
    let e := es.getD k false
    (h1.setOpened 0 (linY k e) (ys.getD k false)).setOpened 0 (linA k e) (as.getD k false)

/-- Record `k` Sub-check 2 openings `linB2 t e_t y_t ↦ as[t]` in bank `1`. -/
def setOpenedB2Loop (c κ mId j : ℕ) (es ys as : List Bool) : ℕ → HComAndState → HComAndState
  | 0, h => h
  | k + 1, h =>
    let h1 := setOpenedB2Loop c κ mId j es ys as k h
    h1.setOpened 1 (linB2 c κ mId j k (es.getD k false) (ys.getD k false)) (as.getD k false)

/-- Outcome of polling `k` honest `(linY, linA)` pairs (used when `0 ∉ C ∧ 1 ∉ C`). -/
inductive HonestCheckRes : Type
  | waiting
  | passed (ys as : List Bool)
  | failed
  deriving DecidableEq, Repr

/-- Poll `k` delivered `(linY, linA)` pairs from bank `0` without checking against `v`. -/
def checkRecvHonestPure (linY linA : ℕ → Bool → List ℕ) (es : List Bool) :
    ℕ → HComAndState → HonestCheckRes
  | 0, _ => .passed [] []
  | k + 1, h =>
    match checkRecvHonestPure linY linA es k h with
    | .waiting => .waiting
    | .failed => .failed
    | .passed ys as =>
      let e := es.getD k false
      match (h.stepInput 1 (.queryOpen (linY k e))).1,
          (h.stepInput 1 (.queryOpen (linA k e))).1 with
      | some (.openedLin _ y), some (.openedLin _ a) => .passed (ys ++ [y]) (as ++ [a])
      | some .aborted, _ | _, some .aborted => .failed
      | _, _ => .waiting

/-- Simulator-side Sub-check 2 verification reading `(ys, as)` directly instead of `(R, r, u)`. -/
def verifyB2SimPure (c κ mId j : ℕ) (es ys as : List Bool) : ℕ → HComAndState → CheckLoopRes
  | 0, _ => .passed []
  | k + 1, h =>
    match verifyB2SimPure c κ mId j es ys as k h with
    | .waiting => .waiting
    | .failed => .failed
    | .passed _ =>
      let e := es.getD k false
      let y := ys.getD k false
      let a := as.getD k false
      match (h.stepInput 0 (.queryOpen (linB2 c κ mId j k e y))).1 with
      | some (.openedLin _ b) => if b == a then .passed [] else .failed
      | some .aborted => .failed
      | _ => .waiting

/-- Populate party `1`'s `K` choice bits and OT outputs in `(p1, hcom)` at the `check0Com` barrier
(used when `0 ∈ C ∧ 1 ∉ C`). -/
def populateP1Choices (c κ mId : ℕ) (sp : MulSpec) (cs : List Bool)
    (ot : MulOTSID → FixedLenOTState) :
    ℕ → MulP1State × HComAndState → MulP1State × HComAndState
  | 0, st => st
  | j + 1, st =>
    let (p1, hcom) := populateP1Choices c κ mId sp cs ot j st
    let ch := cs.getD j false
    let vs := match (ot ⟨sp, mId, j⟩).ot.senderMsgs with
      | some msgs => if ch then msgs.m₁ else msgs.m₀
      | none => List.replicate (mulOTLen κ) false
    let ch' := Function.update p1.choice mId (Function.update (p1.choice mId) j (some ch))
    let rv' := Function.update p1.recvV mId (Function.update (p1.recvV mId) j (some vs))
    let hcom1 := hcom.setBit 1 (slotChoiceC c κ mId j) ch
    let hcom2 := setBitsList hcom1 1 (slotRecvV c κ mId j) vs (mulOTLen κ)
    ({ p1 with choice := ch', recvV := rv' }, hcom2)

/-! ### Simulator state and oracle helpers -/

/-- Private state of `hComMulSim cap`. -/
structure HComMulSimState : Type where
  /-- Simulated local hybrid state for both parties. -/
  hyb : HComMulHybridState := {}
  /-- Simulated internal `fHComAnd` commitment-and-AND state. -/
  hcom : HComAndState
  /-- Simulated per-session fixed-length string-OT states. -/
  ot : MulOTSID → FixedLenOTState
  /-- Cached `(es₁, ys₁, as₁)` opened by honest `0` in `respondChal1 mId j`. -/
  chal1Data : ℕ → ℕ → Option (List Bool × List Bool × List Bool) := fun _ _ => none
  /-- Cached `(es₂, ys₂, as₂)` opened by honest `0` in `sendChal2 mId j`. -/
  chal2Data : ℕ → ℕ → Option (List Bool × List Bool × List Bool) := fun _ _ => none

/-- Initial simulator state for capacity `c` and security parameter `κ`. -/
def HComMulSimState.init (c κ : ℕ) : HComMulSimState :=
  { hyb := {}
    hcom := HComAndState.init (c + c * mulSlotStride κ)
    ot := fun _ => { msgLen := mulOTLen κ } }

/-- Ideal-functionality network oracle spec exposed to `hComMulSim`. -/
abbrev HComMulIdealNetSpec :=
  netSpec (RoutedNetQ 2 HComMulInput HComMulBackdoor) (RoutedNetR HComMulOutput HComMulBackR)

/-- Send a corrupt party input `(i, x)` to `fHComMul` via the simulator's network oracle. -/
def qIdealParty (i : Fin 2) (x : HComMulInput) :
    ProbOracleComp HComMulIdealNetSpec (Option HComMulOutput) := do
  match ← queryNet (NetR := RoutedNetR HComMulOutput HComMulBackR) (.inl (i, x)) with
  | .inl o => return o
  | .inr _ => return none

/-- Send a backdoor query `bq` to `fHComMul` via the simulator's network oracle. -/
def qIdealBack (bq : HComMulBackdoor) :
    ProbOracleComp HComMulIdealNetSpec HComMulBackR := do
  match ← queryNet (NetR := RoutedNetR HComMulOutput HComMulBackR) (.inr bq) with
  | .inr r => return r
  | .inl _ => return .ack

/-- Send an embedded `HComAndBackdoor` query to `fHComMul`. -/
def qIdealHComBack (bq : HComAndBackdoor) :
    ProbOracleComp HComMulIdealNetSpec (Option HComAndOutput) := do
  match ← qIdealBack (.hcomAnd bq) with
  | .hcomAnd o => return o
  | _ => return none

/-! ### Simulator handlers -/

/-- Simulator handler for subroutine `0` (`fHComAnd (mulExtCap cap)`) traffic. -/
def hComMulSimSub0 (c : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 HComAndInput HComAndBackdoor) (s : HComMulSimState) :
    ProbOracleComp HComMulIdealNetSpec
      (RoutedNetR HComAndOutput (Option HComAndOutput) × HComMulSimState) :=
  match subQ with
  | .inl (i, x) =>
    if i ∉ C then pure (.inl none, s)
    else
      let peer := 1 - i
      match x with
      | .commit id b => do
        let hcom' := (s.hcom.stepInput i (.commit id b)).2
        if id < c then
          let _ ← qIdealParty i (.commit id b); return (.inl none, { s with hcom := hcom' })
        else return (.inl none, { s with hcom := hcom' })
      | .openLin ids => do
        let hcom' := (s.hcom.stepInput i (.openLin ids)).2
        if ids.all (· < c) then
          let _ ← qIdealParty i (.openLin ids); return (.inl none, { s with hcom := hcom' })
        else return (.inl none, { s with hcom := hcom' })
      | .proveAnd idA idB idD => do
        let hcom' := (s.hcom.stepInput i (.proveAnd idA idB idD)).2
        if idA < c && idB < c && idD < c && s.hcom.andSlots i idD == .idle then
          let _ ← qIdealParty i (.proveAnd idA idB idD)
          return (.inl none, { s with hcom := hcom' })
        else return (.inl none, { s with hcom := hcom' })
      | .queryCommit id =>
        if peer ∉ C && id < c then do
          let o ← qIdealParty i (.queryCommit id)
          return (.inl (o.bind HComMulOutput.toAnd?), s)
        else pure (.inl (s.hcom.stepInput i (.queryCommit id)).1, s)
      | .queryOpen ids =>
        if peer ∉ C && ids.all (· < c) then do
          let o ← qIdealParty i (.queryOpen ids)
          return (.inl (o.bind HComMulOutput.toAnd?), s)
        else pure (.inl (s.hcom.stepInput i (.queryOpen ids)).1, s)
      | .queryAnd idA idB idD =>
        if peer ∉ C && idD < c then
          if idA < c && idB < c then do
            let o ← qIdealParty i (.queryAnd idA idB idD)
            return (.inl (o.bind HComMulOutput.toAnd?), s)
          else do
            let o ← qIdealHComBack (.queryAnd peer idD)
            if o == some .aborted || (s.hcom.hcom.bank peer).aborted then
              return (.inl (some .aborted), s)
            else return (.inl none, s)
        else pure (.inl (s.hcom.stepInput i (.queryAnd idA idB idD)).1, s)
  | .inr bq =>
    match bq with
    | .hcom ⟨sender, .queryCommit id⟩ =>
      if sender ∉ C && id < c then do
        let o ← qIdealHComBack bq; return (.inr o, s)
      else pure (.inr (s.hcom.stepBackdoor bq).1, s)
    | .hcom ⟨sender, .queryOpen ids⟩ =>
      if sender ∉ C && ids.all (· < c) then do
        let o ← qIdealHComBack bq; return (.inr o, s)
      else pure (.inr (s.hcom.stepBackdoor bq).1, s)
    | .hcom ⟨_, .deliverCommit id⟩ =>
      let hcom' := (s.hcom.stepBackdoor bq).2
      if id < c then do
        let _ ← qIdealBack (.hcomAnd bq); return (.inr none, { s with hcom := hcom' })
      else pure (.inr none, { s with hcom := hcom' })
    | .hcom ⟨_, .deliverOpen ids⟩ =>
      let hcom' := (s.hcom.stepBackdoor bq).2
      if ids.all (· < c) then do
        let _ ← qIdealBack (.hcomAnd bq); return (.inr none, { s with hcom := hcom' })
      else pure (.inr none, { s with hcom := hcom' })
    | .hcom ⟨_, .abort⟩ => do
      let hcom' := (s.hcom.stepBackdoor bq).2
      let _ ← qIdealBack (.hcomAnd bq)
      return (.inr none, { s with hcom := hcom' })
    | .queryAnd sender idD =>
      if sender ∉ C && idD < c then do
        let o ← qIdealHComBack bq; return (.inr o, s)
      else pure (.inr (s.hcom.stepBackdoor bq).1, s)
    | .deliverAnd _ idD =>
      let hcom' := (s.hcom.stepBackdoor bq).2
      if idD < c then do
        let _ ← qIdealBack (.hcomAnd bq); return (.inr none, { s with hcom := hcom' })
      else pure (.inr none, { s with hcom := hcom' })
    | .abortAnd sender idD =>
      let hcom' := (s.hcom.stepBackdoor bq).2
      let isVer := match s.hcom.andSlots sender idD with | .verified _ _ => true | _ => false
      if idD < c && !(decide (sender ∈ C) && isVer) then do
        let _ ← qIdealBack (.hcomAnd bq); return (.inr none, { s with hcom := hcom' })
      else pure (.inr none, { s with hcom := hcom' })

/-- Simulator handler for subroutine `1` (`(fotFixedLen mulOTLen).multiSession MulOTSID`), lazily
sampling corrupt receiver `1`'s OT output on `.deliver` when `0 ∉ C ∧ 1 ∈ C`. -/
def hComMulSimSub1 (c κ : ℕ) (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 (SubSessionInput MulOTSID (OTInput (List Bool)))
      (SubSessionBackdoor MulOTSID OTBackdoor))
    (s : HComMulSimState) :
    ProbOracleComp HComMulIdealNetSpec
      (RoutedNetR (OTOutput (List Bool)) OTBackdoorReply × HComMulSimState) :=
  match subQ with
  | .inr ⟨⟨sp, mId, j⟩, .deliver⟩ =>
    let st := s.ot ⟨sp, mId, j⟩
    if (0 : Fin 2) ∉ C && (1 : Fin 2) ∈ C && mId < c && j < mulCheckReps κ &&
        s.hyb.p0.req mId == some sp && st.ot.senderMsgs.isSome && !st.ot.delivered &&
        !st.ot.aborted then
      match st.ot.receiverChoice with
      | some c' => do
        let K := mulCheckReps κ
        let v0 ← ProbOracleComp.sample unifBool
        let v1 ← match s.chal1Data mId j with
          | some (es1, ys1, as1) =>
            pure (List.ofFn fun t : Fin K =>
              ((as1.getD t.val false ^^ (es1.getD t.val false && v0)) ^^
                (ys1.getD t.val false && c')))
          | none => ProbOracleComp.sample (uniformBits K)
        let v2 ← match s.chal2Data mId j with
          | some (es2, ys2, as2) =>
            pure (List.ofFn fun t : Fin K =>
              ((as2.getD t.val false ^^ (es2.getD t.val false && v0)) ^^
                (ys2.getD t.val false && c')))
          | none => ProbOracleComp.sample (uniformBits K)
        let vs := v0 :: (v1 ++ v2)
        let st' : FixedLenOTState :=
          { st with ot := { st.ot with senderMsgs := some ⟨vs, vs⟩, delivered := true } }
        return (.inr .ack, { s with ot := Function.update s.ot ⟨sp, mId, j⟩ st' })
      | none => pure (.inr .ack, s)
    else
      let r := multiOTStepBack ⟨⟨sp, mId, j⟩, .deliver⟩ s.ot
      pure (.inr r.1, { s with ot := r.2 })
  | .inl (i, x) =>
    if i ∈ C then let r := multiOTStepIn i x s.ot; pure (.inl r.1, { s with ot := r.2 })
    else pure (.inl none, s)
  | .inr bq =>
    let r := multiOTStepBack bq s.ot
    pure (.inr r.1, { s with ot := r.2 })

/-- Recompute `A_t` from already-delivered corrupt receiver OT output `(c', v')`, or sample
uniformly if OT `⟨sp, mId, j⟩` has not yet been delivered. -/
def sampleOrDeriveA (K vShift : ℕ) (C : Finset (Fin 2)) (otSt : FixedLenOTState)
    (es ys : List Bool) : ProbOracleComp HComMulIdealNetSpec (List Bool) :=
  if (1 : Fin 2) ∈ C && otSt.ot.delivered then
    match otSt.ot.receiverChoice, otSt.ot.receiverOutput with
    | some c', some (.delivered vs) =>
      pure (List.ofFn fun t : Fin K =>
        ((vs.getD (vShift + t.val + 1) false ^^ (es.getD t.val false && vs.getD 0 false)) ^^
          (ys.getD t.val false && c')))
    | _, _ => ProbOracleComp.sample (uniformBits K)
  else ProbOracleComp.sample (uniformBits K)

/-- Lazy simulator handler for outer party-`0` network actions. -/
def hComMulSimNetP0 (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ) (s : HComMulSimState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState) :=
  let K := mulCheckReps κ
  let L := mulOTLen κ
  if (0 : Fin 2) ∈ C then
    match q with
    | .sendChal2 _ _ => pure (.challenge none, s)
    | _ => pure (.ack, s)
  else match q with
    | .initR mId =>
      if mId < c && (s.hyb.p0.rBit mId).isNone && !s.hyb.p0.aborted mId then do
        match ← qIdealBack (.queryMul mId) with
        | .mulStatus req _ _ _ =>
          match req 0 with
          | some sp =>
            let hcom' := (s.hcom.stepInput 0 (.commit (slotR c κ mId) false)).2
            let p0' := { s.hyb.p0 with
              req := Function.update s.hyb.p0.req mId (some sp)
              rBit := Function.update s.hyb.p0.rBit mId (some false) }
            return (.ack, { s with hyb := { s.hyb with p0 := p0' }, hcom := hcom' })
          | none => return (.ack, s)
        | _ => return (.ack, s)
      else pure (.ack, s)
    | .startOT0 mId j =>
      if mId < c && j < K && (s.hyb.p0.otData mId j).isNone && !s.hyb.p0.aborted mId then
        match s.hyb.p0.req mId, s.hyb.p0.rBit mId with
        | some sp, some _ =>
          let zsR := List.replicate (2 * K) false
          let zsU := List.replicate L false
          let hcom1 := commitListPure 0 (slotMaskR c κ mId j) zsR (2 * K) s.hcom
          let hcom2 := commitListPure 0 (slotMaskU c κ mId j) zsU L hcom1
          let ot' := (multiOTStepIn 0 ⟨⟨sp, mId, j⟩, .send ⟨zsU, zsU⟩⟩ s.ot).2
          let od' := Function.update s.hyb.p0.otData mId
            (Function.update (s.hyb.p0.otData mId) j (some (zsR, zsU)))
          let p0' := { s.hyb.p0 with otData := od' }
          pure (.ack, { s with hyb := { s.hyb with p0 := p0' }, hcom := hcom2, ot := ot' })
        | _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .respondChal1 mId j es =>
      if mId < c && j < K && (s.hyb.p0.otData mId j).isSome && !s.hyb.p0.chal1Done mId j &&
          es.length = K && !s.hyb.p0.aborted mId then
        match s.hyb.p0.req mId with
        | some sp => do
          let ys ← ProbOracleComp.sample (uniformBits K)
          let as ← sampleOrDeriveA K 0 C (s.ot ⟨sp, mId, j⟩) es ys
          let hcom' := setOpenedPairLoop (linY1 c κ mId j) (linA1 c κ mId j) es ys as K s.hcom
          let c1' := Function.update s.hyb.p0.chal1Done mId
            (Function.update (s.hyb.p0.chal1Done mId) j true)
          let cd1' := Function.update s.chal1Data mId
            (Function.update (s.chal1Data mId) j (some (es, ys, as)))
          return (.ack, { s with
            hyb := { s.hyb with p0 := { s.hyb.p0 with chal1Done := c1' } }
            hcom := hcom', chal1Data := cd1' })
        | none => pure (.ack, s)
      else pure (.ack, s)
    | .sendChal2 mId j =>
      if mId < c && j < K && !s.hyb.p0.aborted mId then
        match s.hyb.p0.chal2 mId j with
        | some es => pure (.challenge (some es), s)
        | none =>
          if (s.hyb.p0.otData mId j).isSome then
            match s.hyb.p0.req mId with
            | some sp =>
              let oc := (s.hcom.stepInput 0 (.queryCommit (slotChoiceC c κ mId j))).1
              let ov := pollCommitsPure 0 (slotRecvV c κ mId j) L s.hcom
              if oc == some (.committed (slotChoiceC c κ mId j)) && ov then do
                let es ← ProbOracleComp.sample (uniformBits K)
                let ys ← ProbOracleComp.sample (uniformBits K)
                let as ← sampleOrDeriveA K K C (s.ot ⟨sp, mId, j⟩) es ys
                let hcom' := setOpenedPairLoop (linY2 c κ mId j) (linA2 c κ mId j) es ys as K s.hcom
                let c2' := Function.update s.hyb.p0.chal2 mId
                  (Function.update (s.hyb.p0.chal2 mId) j (some es))
                let cd2' := Function.update s.chal2Data mId
                  (Function.update (s.chal2Data mId) j (some (es, ys, as)))
                return (.challenge (some es), { s with
                  hyb := { s.hyb with p0 := { s.hyb.p0 with chal2 := c2' } }
                  hcom := hcom', chal2Data := cd2' })
              else pure (.challenge none, s)
            | none => pure (.challenge none, s)
          else pure (.challenge none, s)
      else pure (.challenge none, s)
    | .verifyChal2 mId j =>
      if mId < c && j < K && (s.hyb.p0.sessOk mId j).isNone && !s.hyb.p0.aborted mId then
        match s.chal2Data mId j with
        | some (es, ys, as) =>
          match verifyB2SimPure c κ mId j es ys as K s.hcom with
          | .waiting => pure (.ack, s)
          | .passed _ =>
            let ok' := Function.update s.hyb.p0.sessOk mId
              (Function.update (s.hyb.p0.sessOk mId) j (some true))
            pure (.ack, { s with hyb := { s.hyb with p0 := { s.hyb.p0 with sessOk := ok' } } })
          | .failed => do
            let _ ← qIdealBack (.abortMul mId 0)
            let ok' := Function.update s.hyb.p0.sessOk mId
              (Function.update (s.hyb.p0.sessOk mId) j (some false))
            let p0' := { s.hyb.p0 with
              sessOk := ok'
              aborted := Function.update s.hyb.p0.aborted mId true }
            return (.ack, { s with hyb := { s.hyb with p0 := p0' } })
        | none => pure (.ack, s)
      else pure (.ack, s)
    | .openD mId =>
      if mId < c && (s.hyb.p0.beaverD mId).isNone && !s.hyb.p0.aborted mId &&
          allNat (fun j => s.hyb.p0.sessOk mId j == some true) K then
        match s.hyb.p0.req mId, s.hyb.p0.rBit mId with
        | some sp, some _ => do
          let oc ← qIdealHComBack (.hcom ⟨0, .queryCommit sp.idA⟩)
          if oc == some (.committed sp.idA) then
            let d ← ProbOracleComp.sample unifBool
            let hcom' := s.hcom.setOpened 0 (linD c κ mId sp.idA) d
            let bd' := Function.update s.hyb.p0.beaverD mId (some d)
            let p0' := { s.hyb.p0 with beaverD := bd' }
            return (.ack, { s with hyb := { s.hyb with p0 := p0' }, hcom := hcom' })
          else return (.ack, s)
        | _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .commitU mId =>
      if mId < c && (s.hyb.p0.beaverU mId).isNone && !s.hyb.p0.aborted mId then
        match s.hyb.p0.req mId, s.hyb.p0.rBit mId, s.hyb.p0.beaverD mId with
        | some sp, some _, some d => do
          let ocu ← qIdealHComBack (.hcom ⟨0, .queryCommit sp.idU⟩)
          if ocu != some (.committed sp.idU) then
            match (s.hcom.stepInput 0 (.queryOpen (linE c κ mId sp.idB))).1 with
            | some (.openedLin _ e) =>
              let hcom' := s.hcom.setOpened 0 (linCheckU c κ mId sp.idU e) (d && e)
              if (1 : Fin 2) ∈ C then
                let V1 := xorRange (fun j =>
                  ((s.hcom.hcom.bank 1).bits (slotRecvV c κ mId j 0)).getD false) K
                let C1 := xorRange (fun j =>
                  ((s.hcom.hcom.bank 1).bits (slotChoiceC c κ mId j)).getD false) K
                let _ ← qIdealParty 1 (.reqMul mId sp)
                let _ ← qIdealBack (.computeMul mId (V1 ^^ (d && C1)))
                let _ ← qIdealBack (.commitMulOut mId 0)
                let bu' := Function.update s.hyb.p0.beaverU mId (some false)
                let p0' := { s.hyb.p0 with beaverU := bu' }
                return (.ack, { s with hyb := { s.hyb with p0 := p0' }, hcom := hcom' })
              else
                let _ ← qIdealBack (.computeMul mId false)
                let _ ← qIdealBack (.commitMulOut mId 0)
                let bu' := Function.update s.hyb.p0.beaverU mId (some false)
                let p0' := { s.hyb.p0 with beaverU := bu' }
                return (.ack, { s with hyb := { s.hyb with p0 := p0' }, hcom := hcom' })
            | some .aborted =>
              let _ ← qIdealBack (.abortMul mId 0)
              let p0' := { s.hyb.p0 with aborted := Function.update s.hyb.p0.aborted mId true }
              return (.ack, { s with hyb := { s.hyb with p0 := p0' } })
            | _ => return (.ack, s)
          else return (.ack, s)
        | _, _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .finish0 mId =>
      if mId < c && (s.hyb.p0.outShare mId).isNone && !s.hyb.p0.aborted mId then
        match s.hyb.p0.req mId, s.hyb.p0.beaverD mId, s.hyb.p0.beaverU mId with
        | some sp, some d, some uSim =>
          match (s.hcom.stepInput 0 (.queryOpen (linCheckV c κ mId sp.idV d))).1 with
          | some (.openedLin _ false) => do
            let _ ← qIdealBack (.deliverMul mId 0)
            let os' := Function.update s.hyb.p0.outShare mId (some uSim)
            let p0' := { s.hyb.p0 with outShare := os' }
            return (.ack, { s with hyb := { s.hyb with p0 := p0' } })
          | some (.openedLin _ true) | some .aborted => do
            let _ ← qIdealBack (.abortMul mId 0)
            let p0' := { s.hyb.p0 with aborted := Function.update s.hyb.p0.aborted mId true }
            return (.ack, { s with hyb := { s.hyb with p0 := p0' } })
          | _ => pure (.ack, s)
        | _, _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .abortParty mId _ =>
      if mId < c && (s.hyb.p0.outShare mId).isNone then do
        match ← qIdealBack (.queryMul mId) with
        | .mulStatus req _ _ _ =>
          if (req 0).isSome then
            let _ ← qIdealBack (.abortMul mId 0)
            let p0' := { s.hyb.p0 with aborted := Function.update s.hyb.p0.aborted mId true }
            return (.ack, { s with hyb := { s.hyb with p0 := p0' } })
          else return (.ack, s)
        | _ => return (.ack, s)
      else pure (.ack, s)
    | _ => pure (.ack, s)

/-- Lazy simulator handler for outer party-`1` network actions. -/
def hComMulSimNetP1 (c κ : ℕ) (C : Finset (Fin 2)) (q : MulNetQ) (s : HComMulSimState) :
    ProbOracleComp HComMulIdealNetSpec (MulNetR × HComMulSimState) :=
  let K := mulCheckReps κ
  let L := mulOTLen κ
  if (1 : Fin 2) ∈ C then
    match q with
    | .sendChal1 _ _ => pure (.challenge none, s)
    | _ => pure (.ack, s)
  else match q with
    | .startOT1 mId j =>
      if mId < c && j < K && (s.hyb.p1.choice mId j).isNone && !s.hyb.p1.aborted mId then do
        match ← qIdealBack (.queryMul mId) with
        | .mulStatus req _ _ _ =>
          match req 1 with
          | some sp =>
            let ot' := (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .choose false⟩ s.ot).2
            let ch' := Function.update s.hyb.p1.choice mId
              (Function.update (s.hyb.p1.choice mId) j (some false))
            let p1' := { s.hyb.p1 with
              req := Function.update s.hyb.p1.req mId (some sp)
              choice := ch' }
            return (.ack, { s with hyb := { s.hyb with p1 := p1' }, ot := ot' })
          | none => return (.ack, s)
        | _ => return (.ack, s)
      else pure (.ack, s)
    | .commitOT1 mId j =>
      if mId < c && j < K && (s.hyb.p1.recvV mId j).isNone && !s.hyb.p1.aborted mId then
        match s.hyb.p1.req mId, s.hyb.p1.choice mId j with
        | some sp, some _ =>
          match (multiOTStepIn 1 ⟨⟨sp, mId, j⟩, .query⟩ s.ot).1 with
          | some (.delivered vs) =>
            if vs.length = L then
              let zs := List.replicate L false
              let hcom1 := (s.hcom.stepInput 1 (.commit (slotChoiceC c κ mId j) false)).2
              let hcom2 := commitListPure 1 (slotRecvV c κ mId j) zs L hcom1
              let rv' := Function.update s.hyb.p1.recvV mId
                (Function.update (s.hyb.p1.recvV mId) j (some zs))
              let p1' := { s.hyb.p1 with recvV := rv' }
              pure (.ack, { s with hyb := { s.hyb with p1 := p1' }, hcom := hcom2 })
            else pure (.ack, s)
          | some .aborted => do
            let _ ← qIdealBack (.abortMul mId 1)
            let p1' := { s.hyb.p1 with aborted := Function.update s.hyb.p1.aborted mId true }
            return (.ack, { s with hyb := { s.hyb with p1 := p1' } })
          | none => pure (.ack, s)
        | _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .check0Com mId j =>
      if mId < c && j < K && (s.hyb.p1.recvV mId j).isSome && !s.hyb.p1.ready0 mId j &&
          !s.hyb.p1.aborted mId then
        let oR := (s.hcom.stepInput 1 (.queryCommit (slotR c κ mId))).1
        let okR := pollCommitsPure 1 (slotMaskR c κ mId j) (2 * K) s.hcom
        let okU := pollCommitsPure 1 (slotMaskU c κ mId j) L s.hcom
        if oR == some (.committed (slotR c κ mId)) && okR && okU then
          let rd' := Function.update s.hyb.p1.ready0 mId
            (Function.update (s.hyb.p1.ready0 mId) j true)
          let p1a := { s.hyb.p1 with ready0 := rd' }
          if (0 : Fin 2) ∈ C && allNat (fun j' => rd' mId j') K then
            match s.hyb.p1.req mId with
            | some sp => do
              let cs ← ProbOracleComp.sample (uniformBits K)
              let (p1b, hcomb) := populateP1Choices c κ mId sp cs s.ot K (p1a, s.hcom)
              return (.ack, { s with hyb := { s.hyb with p1 := p1b }, hcom := hcomb })
            | none => pure (.ack, { s with hyb := { s.hyb with p1 := p1a } })
          else pure (.ack, { s with hyb := { s.hyb with p1 := p1a } })
        else pure (.ack, s)
      else pure (.ack, s)
    | .sendChal1 mId j =>
      if mId < c && j < K && !s.hyb.p1.aborted mId then
        match s.hyb.p1.chal1 mId j with
        | some es => pure (.challenge (some es), s)
        | none =>
          if allNat (fun j' => s.hyb.p1.ready0 mId j') K then do
            let es ← ProbOracleComp.sample (uniformBits K)
            let c1' := Function.update s.hyb.p1.chal1 mId
              (Function.update (s.hyb.p1.chal1 mId) j (some es))
            return (.challenge (some es), { s with
              hyb := { s.hyb with p1 := { s.hyb.p1 with chal1 := c1' } } })
          else pure (.challenge none, s)
      else pure (.challenge none, s)
    | .verifyChal1 mId j =>
      if mId < c && j < K && (s.hyb.p1.check1Ok mId j).isNone && !s.hyb.p1.aborted mId then
        match s.hyb.p1.choice mId j, s.hyb.p1.recvV mId j, s.hyb.p1.chal1 mId j with
        | some ch, some vs, some es =>
          if (0 : Fin 2) ∈ C then
            match checkRecvPure (linY1 c κ mId j) (linA1 c κ mId j) 0 es vs ch K s.hcom with
            | .waiting => pure (.ack, s)
            | .passed _ =>
              let ok' := Function.update s.hyb.p1.check1Ok mId
                (Function.update (s.hyb.p1.check1Ok mId) j (some true))
              pure (.ack, { s with hyb := { s.hyb with p1 := { s.hyb.p1 with check1Ok := ok' } } })
            | .failed => do
              let _ ← qIdealBack (.abortMul mId 1)
              let ok' := Function.update s.hyb.p1.check1Ok mId
                (Function.update (s.hyb.p1.check1Ok mId) j (some false))
              let p1' := { s.hyb.p1 with
                check1Ok := ok'
                aborted := Function.update s.hyb.p1.aborted mId true }
              return (.ack, { s with hyb := { s.hyb with p1 := p1' } })
          else
            match checkRecvHonestPure (linY1 c κ mId j) (linA1 c κ mId j) es K s.hcom with
            | .waiting => pure (.ack, s)
            | .passed _ _ =>
              let ok' := Function.update s.hyb.p1.check1Ok mId
                (Function.update (s.hyb.p1.check1Ok mId) j (some true))
              pure (.ack, { s with hyb := { s.hyb with p1 := { s.hyb.p1 with check1Ok := ok' } } })
            | .failed => do
              let _ ← qIdealBack (.abortMul mId 1)
              let ok' := Function.update s.hyb.p1.check1Ok mId
                (Function.update (s.hyb.p1.check1Ok mId) j (some false))
              let p1' := { s.hyb.p1 with
                check1Ok := ok'
                aborted := Function.update s.hyb.p1.aborted mId true }
              return (.ack, { s with hyb := { s.hyb with p1 := p1' } })
        | _, _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .respondChal2 mId j es =>
      if mId < c && j < K && s.hyb.p1.check1Ok mId j == some true &&
          (s.hyb.p1.check2Ok mId j).isNone && es.length = K && !s.hyb.p1.aborted mId then
        match s.hyb.p1.choice mId j, s.hyb.p1.recvV mId j with
        | some ch, some vs =>
          if (0 : Fin 2) ∈ C then
            match checkRecvPure (linY2 c κ mId j) (linA2 c κ mId j) K es vs ch K s.hcom with
            | .waiting => pure (.ack, s)
            | .passed ys =>
              let hcom' := openB2Pure c κ mId j es ys K s.hcom
              let ok' := Function.update s.hyb.p1.check2Ok mId
                (Function.update (s.hyb.p1.check2Ok mId) j (some true))
              let p1' := { s.hyb.p1 with check2Ok := ok' }
              pure (.ack, { s with hyb := { s.hyb with p1 := p1' }, hcom := hcom' })
            | .failed => do
              let _ ← qIdealBack (.abortMul mId 1)
              let ok' := Function.update s.hyb.p1.check2Ok mId
                (Function.update (s.hyb.p1.check2Ok mId) j (some false))
              let p1' := { s.hyb.p1 with
                check2Ok := ok'
                aborted := Function.update s.hyb.p1.aborted mId true }
              return (.ack, { s with hyb := { s.hyb with p1 := p1' } })
          else
            match checkRecvHonestPure (linY2 c κ mId j) (linA2 c κ mId j) es K s.hcom with
            | .waiting => pure (.ack, s)
            | .passed ys as =>
              let hcom' := setOpenedB2Loop c κ mId j es ys as K s.hcom
              let ok' := Function.update s.hyb.p1.check2Ok mId
                (Function.update (s.hyb.p1.check2Ok mId) j (some true))
              let p1' := { s.hyb.p1 with check2Ok := ok' }
              pure (.ack, { s with hyb := { s.hyb with p1 := p1' }, hcom := hcom' })
            | .failed => do
              let _ ← qIdealBack (.abortMul mId 1)
              let ok' := Function.update s.hyb.p1.check2Ok mId
                (Function.update (s.hyb.p1.check2Ok mId) j (some false))
              let p1' := { s.hyb.p1 with
                check2Ok := ok'
                aborted := Function.update s.hyb.p1.aborted mId true }
              return (.ack, { s with hyb := { s.hyb with p1 := p1' } })
        | _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .openE mId =>
      if mId < c && (s.hyb.p1.beaverE mId).isNone && !s.hyb.p1.aborted mId &&
          allNat (fun j => s.hyb.p1.check2Ok mId j == some true) K then
        match s.hyb.p1.req mId with
        | some sp => do
          let oc ← qIdealHComBack (.hcom ⟨1, .queryCommit sp.idB⟩)
          if oc == some (.committed sp.idB) then
            let e ← ProbOracleComp.sample unifBool
            let hcom' := s.hcom.setOpened 1 (linE c κ mId sp.idB) e
            let be' := Function.update s.hyb.p1.beaverE mId (some e)
            let p1' := { s.hyb.p1 with beaverE := be' }
            return (.ack, { s with hyb := { s.hyb with p1 := p1' }, hcom := hcom' })
          else return (.ack, s)
        | none => pure (.ack, s)
      else pure (.ack, s)
    | .commitV mId =>
      if mId < c && (s.hyb.p1.beaverV mId).isNone && !s.hyb.p1.aborted mId then
        match s.hyb.p1.req mId, s.hyb.p1.beaverE mId with
        | some sp, some e => do
          let ocv ← qIdealHComBack (.hcom ⟨1, .queryCommit sp.idV⟩)
          if ocv != some (.committed sp.idV) then
            match (s.hcom.stepInput 1 (.queryOpen (linD c κ mId sp.idA))).1 with
            | some (.openedLin _ d) =>
              let hcom' := s.hcom.setOpened 1 (linCheckV c κ mId sp.idV d) false
              if (0 : Fin 2) ∈ C then
                let R0 := ((s.hcom.hcom.bank 0).bits (slotR c κ mId)).getD false
                let U0 := xorRange (fun j =>
                  ((s.hcom.hcom.bank 0).bits (slotMaskU c κ mId j 0)).getD false) K
                let _ ← qIdealParty 0 (.reqMul mId sp)
                let _ ← qIdealBack (.computeMul mId (((U0 ^^ (e && R0)) ^^ (d && e))))
                let _ ← qIdealBack (.commitMulOut mId 1)
                let bv' := Function.update s.hyb.p1.beaverV mId (some false)
                let p1' := { s.hyb.p1 with beaverV := bv' }
                return (.ack, { s with hyb := { s.hyb with p1 := p1' }, hcom := hcom' })
              else
                let _ ← qIdealBack (.computeMul mId false)
                let _ ← qIdealBack (.commitMulOut mId 1)
                let bv' := Function.update s.hyb.p1.beaverV mId (some false)
                let p1' := { s.hyb.p1 with beaverV := bv' }
                return (.ack, { s with hyb := { s.hyb with p1 := p1' }, hcom := hcom' })
            | some .aborted =>
              let _ ← qIdealBack (.abortMul mId 1)
              let p1' := { s.hyb.p1 with aborted := Function.update s.hyb.p1.aborted mId true }
              return (.ack, { s with hyb := { s.hyb with p1 := p1' } })
            | _ => return (.ack, s)
          else return (.ack, s)
        | _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .finish1 mId =>
      if mId < c && (s.hyb.p1.outShare mId).isNone && !s.hyb.p1.aborted mId then
        match s.hyb.p1.req mId, s.hyb.p1.beaverE mId, s.hyb.p1.beaverV mId with
        | some sp, some e, some vSim =>
          match (s.hcom.stepInput 1 (.queryOpen (linD c κ mId sp.idA))).1,
              (s.hcom.stepInput 1 (.queryOpen (linCheckU c κ mId sp.idU e))).1 with
          | some (.openedLin _ d), some (.openedLin _ w) =>
            if w == (d && e) then do
              let _ ← qIdealBack (.deliverMul mId 1)
              let p1' := { s.hyb.p1 with
                outShare := Function.update s.hyb.p1.outShare mId (some vSim) }
              return (.ack, { s with hyb := { s.hyb with p1 := p1' } })
            else do
              let _ ← qIdealBack (.abortMul mId 1)
              let p1' := { s.hyb.p1 with aborted := Function.update s.hyb.p1.aborted mId true }
              return (.ack, { s with hyb := { s.hyb with p1 := p1' } })
          | some .aborted, _ | _, some .aborted => do
            let _ ← qIdealBack (.abortMul mId 1)
            let p1' := { s.hyb.p1 with aborted := Function.update s.hyb.p1.aborted mId true }
            return (.ack, { s with hyb := { s.hyb with p1 := p1' } })
          | _, _ => pure (.ack, s)
        | _, _, _ => pure (.ack, s)
      else pure (.ack, s)
    | .abortParty mId _ =>
      if mId < c && (s.hyb.p1.outShare mId).isNone then do
        match ← qIdealBack (.queryMul mId) with
        | .mulStatus req _ _ _ =>
          if (req 1).isSome then
            let _ ← qIdealBack (.abortMul mId 1)
            let p1' := { s.hyb.p1 with aborted := Function.update s.hyb.p1.aborted mId true }
            return (.ack, { s with hyb := { s.hyb with p1 := p1' } })
          else return (.ack, s)
        | _ => return (.ack, s)
      else pure (.ack, s)
    | _ => pure (.ack, s)

/-- Universal lazy straight-line simulator for `hComMulProtocol cap` realizing `fHComMul cap`. -/
def hComMulSim (cap : ℕ → ℕ) :
    Adversary 2
      (RoutedNetQ 2 HComMulInput HComMulCompNetQ)
      (RoutedNetR HComMulOutput HComMulCompNetR)
      (RoutedNetQ 2 HComMulInput HComMulBackdoor)
      (RoutedNetR HComMulOutput HComMulBackR) :=
  fun κ C =>
    { State := HComMulSimState
      init := pure (HComMulSimState.init (cap κ) κ)
      handle
        | .inl _, s => pure (.inl none, s)
        | .inr (.outer q), s =>
          match q with
          | .initR _ | .startOT0 _ _ | .respondChal1 _ _ _ | .sendChal2 _ _ | .verifyChal2 _ _
          | .openD _ | .commitU _ | .finish0 _ | .abortParty _ 0 =>
            (fun p => (.inr (.inl p.1), p.2)) <$> hComMulSimNetP0 (cap κ) κ C q s
          | .startOT1 _ _ | .commitOT1 _ _ | .check0Com _ _ | .sendChal1 _ _ | .verifyChal1 _ _
          | .respondChal2 _ _ _ | .openE _ | .commitV _ | .finish1 _ | .abortParty _ 1 =>
            (fun p => (.inr (.inl p.1), p.2)) <$> hComMulSimNetP1 (cap κ) κ C q s
        | .inr (.sub 0 subQ), s =>
          (fun p => (.inr (.inr ⟨0, p.1⟩), p.2)) <$> hComMulSimSub0 (cap κ) C subQ s
        | .inr (.sub 1 subQ), s =>
          (fun p => (.inr (.inr ⟨1, p.1⟩), p.2)) <$> hComMulSimSub1 (cap κ) κ C subQ s }

end Cslib.Crypto.Protocols.UC
