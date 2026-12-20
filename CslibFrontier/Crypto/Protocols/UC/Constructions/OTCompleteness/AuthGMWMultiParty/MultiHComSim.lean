/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ComposeStep
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocol

/-!
# Straight-Line UC Simulator for `multiHComProtocol`

This module defines the straight-line dummy-adversary simulator `multiHComSim n cap` targeting
`fMultiHCom n cap` from `multiHComProtocol n cap`, together with closed single-step evaluation laws
for party-port, routed-party, and direct pairwise-subroutine activations against
`execMachine (fMultiHCom n cap).toProtocol (multiHComSim n cap)`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComSimState`: simulator state tracking the public transcript,
  honest-sender lifecycle flags, receiver delivery flags, abort flags, and simulated pairwise
  `fHCom2` banks.
* `Cslib.Crypto.Protocols.UC.pairSubBit`: pairwise bank helper for extracting corrupt committed
  bits.
* `Cslib.Crypto.Protocols.UC.setOpenedAllPeers`: pairwise bank opening helper used by the
  simulator.
* `Cslib.Crypto.Protocols.UC.multiHComSim`, `MultiHComIdealState`, `multiHComIdealNetStep`:
  straight-line dummy-adversary UC simulator, combined ideal execution state, and closed
  outer-network transition.

## Main results

* `Cslib.Crypto.Protocols.UC.closeEval_multiHComIdeal_party`,
  `closeEval_multiHComIdeal_routedParty`, `closeEval_multiHComIdeal_net`,
  `closeEval_multiHComIdeal_subNet`: closed single-step evaluation laws in the ideal execution.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3: dummy-adversary
  simulation adapted to this library's call-bounded static-corruption port model.
-/

public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Simulator state and pairwise bank helpers -/

/-- State of the straight-line simulator `multiHComSim n cap`. -/
@[ext]
structure MultiHComSimState (n : ℕ) : Type where
  /-- Public broadcast consistency-check transcript. -/
  pub : MultiHComPubState n := {}
  /-- Whether honest `sender` has committed `dataSlot id` to all peers. -/
  dataCommitted : Fin n × ℕ → Bool := fun _ => false
  /-- Whether honest `ck.sender` has committed `maskSlot` for `ck` to all peers. -/
  maskCommitted : CheckKey n → Bool := fun _ => false
  /-- Whether honest `sender` has opened `ids.map dataSlot` to all peers. -/
  openSent : Fin n × List ℕ → Bool := fun _ => false
  /-- Whether honest receiver `r` has had `(sender, id)` delivered. -/
  comDelivered : Fin n × Fin n × ℕ → Bool := fun _ => false
  /-- Whether honest receiver `r` has had `(sender, ids)` opening delivered. -/
  openDelivered : Fin n × Fin n × List ℕ → Bool := fun _ => false
  /-- Whether `sender`'s bank has been aborted. -/
  aborted : Fin n → Bool := fun _ => false
  /-- Simulated pairwise `fHCom2` banks (exact for corrupt senders, dummy bits for honest). -/
  hm : MultiHComSubState n

/-- Read `sender`'s committed bit at `slot` in the pairwise session shared with `r ≠ sender`. -/
@[expose] def pairSubBit {n : ℕ} (hm : MultiHComSubState n) (sender r : Fin n) (hne : sender ≠ r)
    (slot : ℕ) : Option Bool :=
  ((hm (findPair sender r hne)).bank (pairRoleOf sender r)).bits slot

/-- Record opened output bit `v` on `ids` across all pairwise `fHCom2` sessions of `sender`. -/
@[expose] def setOpenedAllPeers {n : ℕ} (sender : Fin n) (ids : List ℕ) (v : Bool)
    (hm : MultiHComSubState n) : MultiHComSubState n :=
  fun e =>
    match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender with
    | some role =>
      let bk := (hm e).bank role
      { bank := Function.update (hm e).bank role
          { bk with opened := Function.update bk.opened ids (some v) } }
    | none => hm e

/-! ### Straight-line simulator and closed single-step evaluation laws -/

/-- Straight-line dummy-adversary simulator for `multiHComProtocol n cap` against
`fMultiHCom n cap`. -/
@[expose] def multiHComSim (n : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n))
      (MultiHComRealQ n) (MultiHComRealR n) := fun κ C =>
  let handleOuter (q : MultiHComNetQ n) (s : MultiHComSimState n) :
      ProbOracleComp (netSpec (RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n))
        (RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n))))
        (MultiHComNetR × MultiHComSimState n) :=
    let c := cap κ
    match q with
    | .commitData sender id =>
      if sender ∉ C && id < c && !s.dataCommitted (sender, id) then do
        let res ← queryNet (NetR := RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n)))
          (.inr (.queryCommit sender id))
        if res = .inr (some (.committed sender id)) then
          pure (.ack, { s with
            dataCommitted := Function.update s.dataCommitted (sender, id) true
            hm := applySenderAllPeers sender (.commit (multiHComDataSlot n κ id) false) s.hm })
        else pure (.ack, s)
      else pure (.ack, s)
    | .commitMask ck =>
      if ck.sender ∉ C && ck.valid κ c && s.dataCommitted (ck.sender, ck.id) &&
          !s.maskCommitted ck then
        pure (.ack, { s with
          maskCommitted := Function.update s.maskCommitted ck true
          hm := applySenderAllPeers ck.sender
            (.commit (multiHComMaskSlot κ ck.id ck.challenger ck.round) false) s.hm })
      else pure (.ack, s)
    | .ackMask vk =>
      let ck := vk.check
      if hne : vk.verifier ≠ ck.sender then
        if ck.valid κ c && !s.pub.pubAckMask vk then
          if vk.verifier ∈ C then pure (.ack, { s with pub := s.pub.setAckMask vk })
          else
            let ds := multiHComDataSlot n κ ck.id
            let ms := multiHComMaskSlot κ ck.id ck.challenger ck.round
            if pairSubQueryReply s.hm vk.verifier ck.sender hne (.queryCommit ds) =
                some (.committed ds) &&
              pairSubQueryReply s.hm vk.verifier ck.sender hne (.queryCommit ms) =
                some (.committed ms) then
              pure (.ack, { s with pub := s.pub.setAckMask vk })
            else pure (.ack, s)
        else pure (.ack, s)
      else pure (.ack, s)
    | .sampleChallenge ck cCorrupt =>
      if ck.valid κ c && (s.pub.challenge ck).isNone && allAckMask s.pub ck then
        if ck.challenger ∈ C then
          pure (.pubBit (some cCorrupt), { s with pub := s.pub.setChallenge ck cCorrupt })
        else do
          let ch ← ProbOracleComp.sample unifBool
          pure (.pubBit (some ch), { s with pub := s.pub.setChallenge ck ch })
      else pure (.pubBit (s.pub.challenge ck), s)
    | .respondCheck ck zCorrupt =>
      if ck.valid κ c && (s.pub.response ck).isNone then
        match s.pub.challenge ck with
        | some ch =>
          if ck.sender ∈ C then
            pure (.pubBit (some zCorrupt), { s with pub := s.pub.setResponse ck zCorrupt })
          else if s.dataCommitted (ck.sender, ck.id) && s.maskCommitted ck then do
            let z ← ProbOracleComp.sample unifBool
            pure (.pubBit (some z), { s with
              pub := s.pub.setResponse ck z
              hm := setOpenedAllPeers ck.sender
                (multiHComCheckIds κ ck.id ck.challenger ck.round ch) z s.hm })
          else pure (.pubBit none, s)
        | none => pure (.pubBit none, s)
      else pure (.pubBit (s.pub.response ck), s)
    | .verifyCheck vk =>
      let ck := vk.check
      if hne : vk.verifier ≠ ck.sender then
        if ck.valid κ c && !s.pub.pubVer vk then
          match s.pub.challenge ck, s.pub.response ck with
          | some ch, some z =>
            if vk.verifier ∈ C then pure (.ack, { s with pub := s.pub.setVer vk })
            else
              let ids := multiHComCheckIds κ ck.id ck.challenger ck.round ch
              if pairSubQueryReply s.hm vk.verifier ck.sender hne (.queryOpen ids) =
                  some (.openedLin ids z) then
                pure (.ack, { s with pub := s.pub.setVer vk })
              else pure (.ack, s)
          | _, _ => pure (.ack, s)
        else pure (.ack, s)
      else pure (.ack, s)
    | .deliverCommit r sender id =>
      if hne : r ≠ sender then
        if r ∉ C && id < c && !s.aborted sender && !s.comDelivered (r, sender, id) &&
            canDeliverCommit κ s.pub sender id then
          if sender ∈ C then do
            let b := (pairSubBit s.hm sender r hne.symm (multiHComDataSlot n κ id)).getD false
            let _ ← queryNet (NetR := RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n)))
              (.inl (sender, .commit id b))
            let _ ← queryNet (NetR := RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n)))
              (.inr (.deliverCommit sender id r))
            pure (.ack, { s with
              comDelivered := Function.update s.comDelivered (r, sender, id) true })
          else do
            let _ ← queryNet (NetR := RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n)))
              (.inr (.deliverCommit sender id r))
            pure (.ack, { s with
              comDelivered := Function.update s.comDelivered (r, sender, id) true })
        else pure (.ack, s)
      else pure (.ack, s)
    | .execOpen sender ids =>
      if sender ∉ C && !s.openSent (sender, ids) &&
          ids.all (fun id => s.dataCommitted (sender, id)) then do
        let res ← queryNet (NetR := RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n)))
          (.inr (.queryOpen sender ids))
        match res with
        | .inr (some (.openedLin sender' ids' v)) =>
          if sender' = sender && ids' = ids then
            pure (.ack, { s with
              openSent := Function.update s.openSent (sender, ids) true
              hm := setOpenedAllPeers sender (ids.map (multiHComDataSlot n κ)) v s.hm })
          else pure (.ack, s)
        | _ => pure (.ack, s)
      else pure (.ack, s)
    | .deliverOpen r sender ids =>
      if hne : r ≠ sender then
        if r ∉ C && !s.aborted sender && !s.openDelivered (r, sender, ids) &&
            ids.all (fun id => s.comDelivered (r, sender, id)) then
          let mapped := ids.map (multiHComDataSlot n κ)
          match extractPairOpened mapped
              (pairSubQueryReply s.hm r sender hne (.queryOpen mapped)) with
          | some _ =>
            if sender ∈ C then do
              let _ ← queryNet
                (NetR := RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n)))
                (.inl (sender, .openLin ids))
              let _ ← queryNet
                (NetR := RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n)))
                (.inr (.deliverOpen sender ids r))
              pure (.ack, { s with
                openDelivered := Function.update s.openDelivered (r, sender, ids) true })
            else do
              let _ ← queryNet
                (NetR := RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n)))
                (.inr (.deliverOpen sender ids r))
              pure (.ack, { s with
                openDelivered := Function.update s.openDelivered (r, sender, ids) true })
          | none => pure (.ack, s)
        else pure (.ack, s)
      else pure (.ack, s)
    | .abort sender => do
      let _ ← queryNet (NetR := RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n)))
        (.inr (.abort sender))
      pure (.ack, { s with aborted := Function.update s.aborted sender true })
  { State := MultiHComSimState n
    init := pure { hm := fun _ => HCom2State.init (multiHComPairCap n cap κ) }
    handle
      | .inl (_, _) => fun s => pure (.inl none, s)
      | .inr (.sub e subQ) => fun s =>
        let res := stepPairSubRouted C e subQ (s.hm e)
        pure (.inr (.inr res.1), { s with hm := Function.update s.hm e res.2 })
      | .inr (.outer q) => fun s => do
        let res ← handleOuter q s
        pure (.inr (.inl res.1), res.2) }

/-- Ideal-world combined state of `execMachine (fMultiHCom n cap).toProtocol (multiHComSim n cap)`.
-/
abbrev MultiHComIdealState (n : ℕ) : Type :=
  MultiHComSimState n × MultiHComState n

/-- Closed single-step evaluation of `(fMultiHCom, multiHComSim)` on a party-port input. -/
theorem closeEval_multiHComIdeal_party {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : MultiHComInput n) (s : MultiHComSimState n) (sF : MultiHComState n) :
    Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol (multiHComSim n cap) κ C).handle
        (.inl (i, x))).run (s, sF)) =
      if i ∈ C then PMF.pure (none, (s, sF))
      else
        let res := sF.stepInput i x
        PMF.pure (res.1, (s, res.2)) := by
  by_cases hi : i ∈ C
  · refine (closeEval_execMachine_ideal_inl_of_mem (fMultiHCom n cap) (multiHComSim n cap) κ hi x
      (s, sF)).trans ?_
    simp only [hi, ↓reduceIte]
    rfl
  · refine (closeEval_execMachine_ideal_inl_of_notMem (fMultiHCom n cap) (multiHComSim n cap) κ
      hi x (s, sF)).trans ?_
    simp only [hi, ↓reduceIte]
    dsimp only [fMultiHCom, StateT.run]
    rw [ProbComp.eval_pure, PMF.pure_map]
    rfl

/-- Closed single-step evaluation of `(fMultiHCom, multiHComSim)` on a routed party input. -/
theorem closeEval_multiHComIdeal_routedParty {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : MultiHComInput n) (s : MultiHComSimState n) (sF : MultiHComState n) :
    Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol (multiHComSim n cap) κ C).handle
        (.inr (.inl (i, x)))).run (s, sF)) =
      PMF.pure (.inl none, (s, sF)) := by
  refine (closeEval_execMachine_ideal_inr (fMultiHCom n cap) (multiHComSim n cap) κ C
    (.inl (i, x)) s sF).trans ?_
  dsimp only [multiHComSim]
  exact (congrArg (PMF.map _) (ProbOracleComp.runWith_pure
    (idealNetOracle (fMultiHCom n cap) C) _ sF)).trans (PMF.pure_map _ _)

/-- Closed single-step evaluation of `(fMultiHCom, multiHComSim)` on a direct pairwise query. -/
theorem closeEval_multiHComIdeal_subNet {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (subQ : RoutedNetQ n HComInput HCom2Backdoor)
    (s : MultiHComSimState n) (sF : MultiHComState n) :
    Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol (multiHComSim n cap) κ C).handle
        (.inr (.inr (.sub e subQ)))).run (s, sF)) =
      let res := stepPairSubRouted C e subQ (s.hm e)
      PMF.pure (.inr (.inr res.1), ({ s with hm := Function.update s.hm e res.2 }, sF)) := by
  refine (closeEval_execMachine_ideal_inr (fMultiHCom n cap) (multiHComSim n cap) κ C
    (.inr (.sub e subQ)) s sF).trans ?_
  dsimp only [multiHComSim]
  exact (congrArg (PMF.map _) (ProbOracleComp.runWith_pure
    (idealNetOracle (fMultiHCom n cap) C) _ sF)).trans (PMF.pure_map _ _)

/-- Closed outer-network transition `multiHComIdealNetStep κ c C q s sF` of
`(fMultiHCom n cap, multiHComSim n cap)`. -/
@[expose] noncomputable def multiHComIdealNetStep {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (q : MultiHComNetQ n) (s : MultiHComSimState n) (sF : MultiHComState n) :
    PMF (MultiHComNetR × MultiHComIdealState n) :=
  match q with
  | .commitData sender id =>
    if sender ∉ C && id < c && !s.dataCommitted (sender, id) then
      if (sF.stepBackdoor (.queryCommit sender id)).1 = some (.committed sender id) then
        PMF.pure (.ack, ({ s with
          dataCommitted := Function.update s.dataCommitted (sender, id) true
          hm := applySenderAllPeers sender (.commit (multiHComDataSlot n κ id) false) s.hm }, sF))
      else PMF.pure (.ack, (s, sF))
    else PMF.pure (.ack, (s, sF))
  | .commitMask ck =>
    if ck.sender ∉ C && ck.valid κ c && s.dataCommitted (ck.sender, ck.id) &&
        !s.maskCommitted ck then
      PMF.pure (.ack, ({ s with
        maskCommitted := Function.update s.maskCommitted ck true
        hm := applySenderAllPeers ck.sender
          (.commit (multiHComMaskSlot κ ck.id ck.challenger ck.round) false) s.hm }, sF))
    else PMF.pure (.ack, (s, sF))
  | .ackMask vk =>
    let ck := vk.check
    if hne : vk.verifier ≠ ck.sender then
      if ck.valid κ c && !s.pub.pubAckMask vk then
        if vk.verifier ∈ C then PMF.pure (.ack, ({ s with pub := s.pub.setAckMask vk }, sF))
        else
          let ds := multiHComDataSlot n κ ck.id
          let ms := multiHComMaskSlot κ ck.id ck.challenger ck.round
          if pairSubQueryReply s.hm vk.verifier ck.sender hne (.queryCommit ds) =
              some (.committed ds) &&
            pairSubQueryReply s.hm vk.verifier ck.sender hne (.queryCommit ms) =
              some (.committed ms) then
            PMF.pure (.ack, ({ s with pub := s.pub.setAckMask vk }, sF))
          else PMF.pure (.ack, (s, sF))
      else PMF.pure (.ack, (s, sF))
    else PMF.pure (.ack, (s, sF))
  | .sampleChallenge ck cCorrupt =>
    if ck.valid κ c && (s.pub.challenge ck).isNone && allAckMask s.pub ck then
      if ck.challenger ∈ C then
        PMF.pure (.pubBit (some cCorrupt), ({ s with pub := s.pub.setChallenge ck cCorrupt }, sF))
      else
        unifBool.eval.map fun ch =>
          (.pubBit (some ch), ({ s with pub := s.pub.setChallenge ck ch }, sF))
    else PMF.pure (.pubBit (s.pub.challenge ck), (s, sF))
  | .respondCheck ck zCorrupt =>
    if ck.valid κ c && (s.pub.response ck).isNone then
      match s.pub.challenge ck with
      | some ch =>
        if ck.sender ∈ C then
          PMF.pure (.pubBit (some zCorrupt), ({ s with pub := s.pub.setResponse ck zCorrupt }, sF))
        else if s.dataCommitted (ck.sender, ck.id) && s.maskCommitted ck then
          unifBool.eval.map fun z =>
            (.pubBit (some z), ({ s with
              pub := s.pub.setResponse ck z
              hm := setOpenedAllPeers ck.sender
                (multiHComCheckIds κ ck.id ck.challenger ck.round ch) z s.hm }, sF))
        else PMF.pure (.pubBit none, (s, sF))
      | none => PMF.pure (.pubBit none, (s, sF))
    else PMF.pure (.pubBit (s.pub.response ck), (s, sF))
  | .verifyCheck vk =>
    let ck := vk.check
    if hne : vk.verifier ≠ ck.sender then
      if ck.valid κ c && !s.pub.pubVer vk then
        match s.pub.challenge ck, s.pub.response ck with
        | some ch, some z =>
          if vk.verifier ∈ C then PMF.pure (.ack, ({ s with pub := s.pub.setVer vk }, sF))
          else
            let ids := multiHComCheckIds κ ck.id ck.challenger ck.round ch
            if pairSubQueryReply s.hm vk.verifier ck.sender hne (.queryOpen ids) =
                some (.openedLin ids z) then
              PMF.pure (.ack, ({ s with pub := s.pub.setVer vk }, sF))
            else PMF.pure (.ack, (s, sF))
        | _, _ => PMF.pure (.ack, (s, sF))
      else PMF.pure (.ack, (s, sF))
    else PMF.pure (.ack, (s, sF))
  | .deliverCommit r sender id =>
    if hne : r ≠ sender then
      if r ∉ C && id < c && !s.aborted sender && !s.comDelivered (r, sender, id) &&
          canDeliverCommit κ s.pub sender id then
        let s' := { s with comDelivered := Function.update s.comDelivered (r, sender, id) true }
        if sender ∈ C then
          let b := (pairSubBit s.hm sender r hne.symm (multiHComDataSlot n κ id)).getD false
          let sF1 := (sF.stepInput sender (.commit id b)).2
          let sF2 := (sF1.stepBackdoor (.deliverCommit sender id r)).2
          PMF.pure (.ack, (s', sF2))
        else
          PMF.pure (.ack, (s', (sF.stepBackdoor (.deliverCommit sender id r)).2))
      else PMF.pure (.ack, (s, sF))
    else PMF.pure (.ack, (s, sF))
  | .execOpen sender ids =>
    if sender ∉ C && !s.openSent (sender, ids) &&
        ids.all (fun id => s.dataCommitted (sender, id)) then
      match (sF.stepBackdoor (.queryOpen sender ids)).1 with
      | some (.openedLin sender' ids' v) =>
        if sender' = sender && ids' = ids then
          PMF.pure (.ack, ({ s with
            openSent := Function.update s.openSent (sender, ids) true
            hm := setOpenedAllPeers sender (ids.map (multiHComDataSlot n κ)) v s.hm }, sF))
        else PMF.pure (.ack, (s, sF))
      | _ => PMF.pure (.ack, (s, sF))
    else PMF.pure (.ack, (s, sF))
  | .deliverOpen r sender ids =>
    if hne : r ≠ sender then
      if r ∉ C && !s.aborted sender && !s.openDelivered (r, sender, ids) &&
          ids.all (fun id => s.comDelivered (r, sender, id)) then
        let mapped := ids.map (multiHComDataSlot n κ)
        match extractPairOpened mapped
            (pairSubQueryReply s.hm r sender hne (.queryOpen mapped)) with
        | some _ =>
          let s' :=
            { s with openDelivered := Function.update s.openDelivered (r, sender, ids) true }
          if sender ∈ C then
            let sF1 := (sF.stepInput sender (.openLin ids)).2
            let sF2 := (sF1.stepBackdoor (.deliverOpen sender ids r)).2
            PMF.pure (.ack, (s', sF2))
          else
            PMF.pure (.ack, (s', (sF.stepBackdoor (.deliverOpen sender ids r)).2))
        | none => PMF.pure (.ack, (s, sF))
      else PMF.pure (.ack, (s, sF))
    else PMF.pure (.ack, (s, sF))
  | .abort sender =>
    PMF.pure (.ack, ({ s with aborted := Function.update s.aborted sender true },
      (sF.stepBackdoor (.abort sender)).2))

private theorem runWith_idealNet_inl {n : ℕ} {α : Type} (cap : ℕ → ℕ)
    (C : Finset (Fin n)) {i : Fin n} (hi : i ∈ C) (x : MultiHComInput n)
    (sF : MultiHComState n)
    (k : RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n)) →
      ProbOracleComp (netSpec (RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n))
        (RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n)))) α) :
    ProbOracleComp.runWith (idealNetOracle (fMultiHCom n cap) C) (queryNet (.inl (i, x)) >>= k) sF =
      let res := sF.stepInput i x
      ProbOracleComp.runWith (idealNetOracle (fMultiHCom n cap) C) (k (.inl res.1)) res.2 := by
  erw [ProbOracleComp.runWith_bind, queryNet, ProbOracleComp.runWith_query,
    idealNetOracle_inl (fMultiHCom n cap) C i x sF]
  simp only [hi, ↓reduceIte]
  dsimp only [fMultiHCom, StateT.run]
  rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]

private theorem runWith_idealNet_inr {n : ℕ} {α : Type} (cap : ℕ → ℕ)
    (C : Finset (Fin n)) (bq : MultiHComBackdoor n) (sF : MultiHComState n)
    (k : RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n)) →
      ProbOracleComp (netSpec (RoutedNetQ n (MultiHComInput n) (MultiHComBackdoor n))
        (RoutedNetR (MultiHComOutput n) (Option (MultiHComOutput n)))) α) :
    ProbOracleComp.runWith (idealNetOracle (fMultiHCom n cap) C) (queryNet (.inr bq) >>= k) sF =
      let res := sF.stepBackdoor bq
      ProbOracleComp.runWith (idealNetOracle (fMultiHCom n cap) C) (k (.inr res.1)) res.2 := by
  erw [ProbOracleComp.runWith_bind, queryNet, ProbOracleComp.runWith_query,
    idealNetOracle_inr (fMultiHCom n cap) C bq sF]
  dsimp only [fMultiHCom, StateT.run]
  rw [ProbComp.eval_pure, PMF.pure_map, PMF.pure_bind]

private theorem runWith_idealNet_pure_pair {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (r : MultiHComNetR) (s' : MultiHComSimState n) (sF' : MultiHComState n) :
    (ProbOracleComp.runWith (idealNetOracle (fMultiHCom n cap) C)
        (pure (r, s') >>= fun res => pure ((.inr (.inl res.1) : MultiHComRealR n), res.2))
        sF').map (fun x => (x.1.1, x.1.2, x.2)) =
      (PMF.pure (r, (s', sF'))).map fun p => (.inr (.inl p.1), p.2) := by
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind,
    ProbOracleComp.runWith_pure, PMF.pure_map, PMF.pure_map]
  rfl

private theorem runWith_idealNet_pure_bind_pair {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (r : MultiHComNetR) (s' : MultiHComSimState n) (sF' : MultiHComState n) :
    ((ProbOracleComp.runWith (idealNetOracle (fMultiHCom n cap) C) (pure (r, s')) sF').bind
        fun x => ProbOracleComp.runWith (idealNetOracle (fMultiHCom n cap) C)
          (pure ((.inr (.inl x.1.1) : MultiHComRealR n), x.1.2)) x.2).map
        (fun x => (x.1.1, x.1.2, x.2)) =
      (PMF.pure (r, (s', sF'))).map fun p => (.inr (.inl p.1), p.2) := by
  erw [ProbOracleComp.runWith_pure, PMF.pure_bind, ProbOracleComp.runWith_pure,
    PMF.pure_map, PMF.pure_map]
  rfl

private theorem runWith_idealNet_sample_pair {n : ℕ} (cap : ℕ → ℕ) (C : Finset (Fin n))
    (sF : MultiHComState n) (f : Bool → MultiHComNetR × MultiHComSimState n) :
    (ProbOracleComp.runWith (idealNetOracle (fMultiHCom n cap) C)
        ((ProbOracleComp.sample unifBool >>= fun b => pure (f b)) >>=
          fun res => pure ((.inr (.inl res.1) : MultiHComRealR n), res.2)) sF).map
        (fun x => (x.1.1, x.1.2, x.2)) =
      (unifBool.eval.map fun b => ((f b).1, (f b).2, sF)).map
        fun p => (.inr (.inl p.1), p.2) := by
  erw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    PMF.bind_map, PMF.map_bind, PMF.bind_map, PMF.map_comp, ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind unifBool.eval) (funext fun b => ?_)
  dsimp only [Function.comp_apply]
  erw [ProbOracleComp.runWith_pure, PMF.pure_map]
  rfl

/-- Closed single-step evaluation of `(fMultiHCom, multiHComSim)` on an outer network query. -/
theorem closeEval_multiHComIdeal_net {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : MultiHComNetQ n) (s : MultiHComSimState n) (sF : MultiHComState n) :
    Machine.closeEval (((execMachine (fMultiHCom n cap).toProtocol (multiHComSim n cap) κ C).handle
        (.inr (.inr (.outer q)))).run (s, sF)) =
      (multiHComIdealNetStep κ (cap κ) C q s sF).map fun p => (.inr (.inl p.1), p.2) := by
  refine (closeEval_execMachine_ideal_inr (fMultiHCom n cap) (multiHComSim n cap) κ C
    (.inr (.outer q)) s sF).trans ?_
  have hp := runWith_idealNet_pure_pair cap C
  cases q <;> dsimp only [multiHComSim, StateT.run, multiHComIdealNetStep]
  · rename_i sender id
    by_cases hc :
        (decide (sender ∉ C) && decide (id < cap κ) && !s.dataCommitted (sender, id)) = true
    · simp only [hc, ↓reduceIte]
      erw [ProbOracleComp.runWith_bind, runWith_idealNet_inr]
      dsimp only [MultiHComState.stepBackdoor]
      simp only [Sum.inr.injEq]
      split_ifs <;> exact runWith_idealNet_pure_bind_pair _ _ _ _ _
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact hp _ _ _
  · split_ifs <;> exact hp _ _ _
  · split_ifs <;> exact hp _ _ _
  · split_ifs <;> first | exact hp _ _ _ | exact runWith_idealNet_sample_pair cap C sF _
  · cases s.pub.challenge _ <;> dsimp only <;>
      split_ifs <;> first | exact hp _ _ _ | exact runWith_idealNet_sample_pair cap C sF _
  · cases s.pub.challenge _ <;> cases s.pub.response _ <;> dsimp only <;>
      split_ifs <;> exact hp _ _ _
  · split_ifs with hne hcond hs <;> try exact hp _ _ _
    · erw [ProbOracleComp.runWith_bind, runWith_idealNet_inl _ _ hs, runWith_idealNet_inr]
      exact runWith_idealNet_pure_bind_pair _ _ _ _ _
    · erw [ProbOracleComp.runWith_bind, runWith_idealNet_inr]
      exact runWith_idealNet_pure_bind_pair _ _ _ _ _
  · split_ifs with hc <;> try exact hp _ _ _
    erw [ProbOracleComp.runWith_bind, runWith_idealNet_inr]
    dsimp only [MultiHComState.stepBackdoor]
    cases (sF.bank _).opened _
    · cases (sF.bank _).aborted <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        exact runWith_idealNet_pure_bind_pair _ _ _ _ _
    · simp only [decide_true, Bool.and_self, ↓reduceIte]
      exact runWith_idealNet_pure_bind_pair _ _ _ _ _
  · rename_i r sender ids
    by_cases hne : r ≠ sender
    · simp only [dite_eq_left hne]
      by_cases hcond : (decide (r ∉ C) && !s.aborted sender && !s.openDelivered (r, sender, ids) &&
          ids.all fun id => s.comDelivered (r, sender, id)) = true
      · simp only [hcond, ↓reduceIte]
        cases extractPairOpened (ids.map (multiHComDataSlot n κ))
            (pairSubQueryReply s.hm r sender hne (.queryOpen (ids.map (multiHComDataSlot n κ))))
        · exact hp _ _ _
        · by_cases hs : sender ∈ C <;> simp only [hs, ↓reduceIte]
          · erw [ProbOracleComp.runWith_bind, runWith_idealNet_inl _ _ hs, runWith_idealNet_inr]
            exact runWith_idealNet_pure_bind_pair _ _ _ _ _
          · erw [ProbOracleComp.runWith_bind, runWith_idealNet_inr]
            exact runWith_idealNet_pure_bind_pair _ _ _ _ _
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        exact hp _ _ _
    · simp only [dite_eq_right hne]
      exact hp _ _ _
  · erw [ProbOracleComp.runWith_bind, runWith_idealNet_inr]
    exact runWith_idealNet_pure_bind_pair _ _ _ _ _

end Cslib.Crypto.Protocols.UC
