/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComProtocol
public import CslibFrontier.Crypto.Protocols.UC.Functionality.HomomorphicCommitment.WordState2
import CslibFrontier.Crypto.Protocols.UC.ExecutionConcrete
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.LookupUpdate

/-!
# Association-List Word State and UC Equivalence for `multiHComWordProtocol`

Defines the association-list per-party word state `MultiHComPartyWordState`, public broadcast
transcript word state `MultiHComPubWordState`, combined hybrid word state
`MultiHComHybridWordState`, pairwise `fHCom2Word` subroutine family `multiHComPairSubsWord`,
word-state multi-session hybrid protocol `multiHComHybridWord n cap`, and composed protocol
`multiHComWordProtocol n cap := composeFamily (multiHComHybridWord n cap) (multiHComPairSubsWord n
cap)` (#1212), together with exact UC execution equivalence against `multiHComHybrid n cap` and
`multiHComProtocol n cap` for every `n : ℕ` (including `n = 0` and `n = 1`). Strict-PPT
certificates are proved in `AuthGMWMultiParty.MultiHComProtocolWord`.

Because `MultiHComPartyState` and `MultiHComPubState` store total functions over `ℕ`, `List ℕ`,
`CheckKey n`, and `VerKey n`, they cannot directly carry a total `WordCodec`. The word states here
replace each map with a prepend-only association list (head entry wins on `List.lookup`) and each
monotone flag table with a prepend-only log (`List.contains`). Because `multiHComNetHandle` always
sets `maskCommitted mk := true` and `maskBit mk := r` together in `commitMask`, both fields are
represented by a single association list `mask : List ((ℕ × Fin n × ℕ) × Bool)` whose `.isSome`
and `.getD false` recover `maskCommitted` and `maskBit` on every word state.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComPartyWordState`, `MultiHComPubWordState`,
  `MultiHComHybridWordState`: association-list counterparts of `MultiHComPartyState`,
  `MultiHComPubState`, and `MultiHComHybridState`.
* `Cslib.Crypto.Protocols.UC.multiHComPairSubsWord`: pairwise `fHCom2Word` subroutine family
  mirroring `multiHComPairSubs`.
* `Cslib.Crypto.Protocols.UC.multiHComHybridWord`: word-state multi-session hybrid protocol
  mirroring `multiHComHybrid`.
* `Cslib.Crypto.Protocols.UC.multiHComWordProtocol`: composed `fHCom2Word`-hybrid word-state
  protocol mirroring `multiHComProtocol`.

## Main results

* `Cslib.Crypto.Protocols.UC.MultiHComPartyWordState.stepInput_toPartyState`: exact simulation of
  `MultiHComPartyState.onInput`.
* `Cslib.Crypto.Protocols.UC.eval_exec_multiHComPairSubsWord_eq`: exact UC execution equivalence
  between `multiHComPairSubsWord n cap e` and `multiHComPairSubs n cap e`.
* `Cslib.Crypto.Protocols.UC.eval_exec_composeFamily_multiHComHybridWord_eq`: exact UC execution
  equivalence when replacing `multiHComHybrid n cap` by `multiHComHybridWord n cap` over any
  subroutine family `σ`.
* `Cslib.Crypto.Protocols.UC.eval_exec_multiHComWordProtocol_eq`: exact UC execution equivalence
  between `multiHComWordProtocol n cap` and `multiHComProtocol n cap`.

## Scope and guarantees

All definitions and equivalences hold in this library's static-corruption, pull-based UC port model
(`Execution.lean`, `MultiSession.lean`) for every `n : ℕ`, capacity schedule `cap`, adversary `A`,
static corruption set `C`, environment `Z`, security parameter `κ`, and auxiliary word `z`, with no
query bounds. They retain `MultiHComProtocol.lean`'s two synchronous hybrid abstractions: implicit
non-equivocating authenticated broadcast (`MultiHComHybridWordState.pub`) and unconditional
synchronous abort (`MultiHComHybridWordState.setAbortAll`). No equivalence with interactive Turing
machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4 and Theorem 22.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.ForMathlib.List Cslib.Probability

/-! ### Association-list word states -/

/-- Association-list local word state of one party in `multiHComHybridWord n cap`, mirroring
`MultiHComPartyState n`. -/
structure MultiHComPartyWordState (n : ℕ) : Type where
  /-- Committed local bits `(id, b)` (head entry wins on `List.lookup`). -/
  localBit : List (ℕ × Bool) := []
  /-- Linear combinations requested for opening via `openLin`. -/
  openReq : List (List ℕ) := []
  /-- Slots whose `localBit` has been committed into all pairwise banks. -/
  dataCommitted : List ℕ := []
  /-- Committed private random mask bits `((id, challenger, round), r)` (head entry wins). -/
  mask : List ((ℕ × Fin n × ℕ) × Bool) := []
  /-- Linear combinations already opened in all pairwise banks. -/
  openSent : List (List ℕ) := []
  /-- Accepted `(sender, id)` commitment deliveries (as receiver). -/
  comDelivered : List (Fin n × ℕ) := []
  /-- Accepted linear openings `((sender, ids), val)` (head entry wins). -/
  opened : List ((Fin n × List ℕ) × Bool) := []
  /-- Senders whose sticky abort flag has been observed by this party. -/
  aborted : List (Fin n) := []
  deriving DecidableEq, Repr

/-- Association-list public control and consistency-check broadcast transcript of
`multiHComHybridWord n cap`, mirroring `MultiHComPubState n`. -/
structure MultiHComPubWordState (n : ℕ) : Type where
  /-- Verifier acknowledgements of both data and mask slot commitments. -/
  pubAckMask : List (VerKey n) := []
  /-- Broadcast challenge bits `(ck, c)` (head entry wins on `List.lookup`). -/
  challenge : List (CheckKey n × Bool) := []
  /-- Broadcast opening response bits `(ck, z)` (head entry wins on `List.lookup`). -/
  response : List (CheckKey n × Bool) := []
  /-- Verifier confirmations of consistency-check openings. -/
  pubVer : List (VerKey n) := []
  deriving DecidableEq, Repr

/-- Combined association-list state of `multiHComHybridWord n cap`, mirroring
`MultiHComHybridState n`. -/
structure MultiHComHybridWordState (n : ℕ) : Type where
  /-- Per-party local word states. -/
  party : Fin n → MultiHComPartyWordState n := fun _ => {}
  /-- Shared public broadcast/control transcript word state. -/
  pub : MultiHComPubWordState n := {}
  deriving DecidableEq

/-- Interpret a `MultiHComPartyWordState n` as a `MultiHComPartyState n`. -/
@[expose] def MultiHComPartyWordState.toPartyState {n : ℕ} (p : MultiHComPartyWordState n) :
    MultiHComPartyState n where
  localBit id := p.localBit.lookup id
  openReq ids := p.openReq.contains ids
  dataCommitted id := p.dataCommitted.contains id
  maskCommitted mk := (p.mask.lookup mk).isSome
  maskBit mk := (p.mask.lookup mk).getD false
  openSent ids := p.openSent.contains ids
  comDelivered k := p.comDelivered.contains k
  opened k := p.opened.lookup k
  aborted s := p.aborted.contains s

/-- Interpret a `MultiHComPubWordState n` as a `MultiHComPubState n`. -/
@[expose] def MultiHComPubWordState.toPubState {n : ℕ} (pub : MultiHComPubWordState n) :
    MultiHComPubState n where
  pubAckMask vk := pub.pubAckMask.contains vk
  challenge ck := pub.challenge.lookup ck
  response ck := pub.response.lookup ck
  pubVer vk := pub.pubVer.contains vk

/-- Interpret a `MultiHComHybridWordState n` as a `MultiHComHybridState n`. -/
@[expose] def MultiHComHybridWordState.toHybridState {n : ℕ} (st : MultiHComHybridWordState n) :
    MultiHComHybridState n where
  party i := (st.party i).toPartyState
  pub := st.pub.toPubState

/-- Update party `i`'s local word state in `MultiHComHybridWordState n`. -/
@[expose] def MultiHComHybridWordState.updParty {n : ℕ} (st : MultiHComHybridWordState n)
    (i : Fin n) (p : MultiHComPartyWordState n) : MultiHComHybridWordState n :=
  { st with party := Function.update st.party i p }

/-- Record `sender` as aborted on every honest party `i ∉ C`. -/
@[expose] def MultiHComHybridWordState.setAbortAll {n : ℕ} (C : Finset (Fin n)) (sender : Fin n)
    (st : MultiHComHybridWordState n) : MultiHComHybridWordState n :=
  { st with
    party := fun i =>
      if i ∈ C then st.party i
      else { st.party i with aborted := sender :: (st.party i).aborted } }

/-- Word-state counterpart of `allAckMask`. -/
@[expose] def MultiHComPubWordState.allAckMask {n : ℕ} (pub : MultiHComPubWordState n)
    (ck : CheckKey n) : Bool :=
  (List.finRange n).all fun j => if j = ck.sender then true else pub.pubAckMask.contains ⟨j, ck⟩

/-- Word-state counterpart of `canDeliverCommit`. -/
@[expose] def MultiHComPubWordState.canDeliverCommit {n : ℕ} (κ : ℕ)
    (pub : MultiHComPubWordState n) (sender : Fin n) (id : ℕ) : Bool :=
  (List.finRange n).all fun j =>
    if j = sender then true
    else (List.finRange n).all fun k =>
      if k = sender then true
      else (List.range (κ + 1)).all fun t =>
        let vk : VerKey n := ⟨j, ⟨sender, id, k, t⟩⟩
        pub.pubAckMask.contains vk && pub.pubVer.contains vk

/-- Pure local party-port transition of `multiHComHybridWord n cap` for honest party `i`, mirroring
`MultiHComPartyState.onInput`. -/
@[expose] def MultiHComPartyWordState.stepInput {n : ℕ} (c : ℕ) (i : Fin n)
    (x : MultiHComInput n) (p : MultiHComPartyWordState n) :
    Option (MultiHComOutput n) × MultiHComPartyWordState n :=
  match x with
  | .commit id b =>
    if id < c && (p.localBit.lookup id).isNone then
      (none, { p with localBit := (id, b) :: p.localBit })
    else (none, p)
  | .openLin ids =>
    if ids.all (fun id => (p.localBit.lookup id).isSome) then
      (none, { p with openReq := ids :: p.openReq })
    else (none, p)
  | .queryCommit sender id =>
    if i ≠ sender then
      (if p.comDelivered.contains (sender, id) then some (.committed sender id)
        else if p.aborted.contains sender then some .aborted else none, p)
    else (none, p)
  | .queryOpen sender ids =>
    if i ≠ sender then
      (match p.opened.lookup (sender, ids) with
        | some v => some (.openedLin sender ids v)
        | none => if p.aborted.contains sender then some .aborted else none, p)
    else (none, p)

/-! ### Word-state outer network handlers -/

namespace MultiHComProtocolWord

/-- Word-state `commitData` handler. -/
@[expose] def netCommitData {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (sender : Fin n) (id : ℕ)
    (st : MultiHComHybridWordState n) :
    ProbOracleComp (MultiHComSubSpec n) (MultiHComNetR × MultiHComHybridWordState n) :=
  let p := st.party sender
  if sender ∉ C && id < c && !p.dataCommitted.contains id then
    match p.localBit.lookup id with
    | some b => do
      qAllPeers sender (.commit (multiHComDataSlot n κ id) b)
      pure (.ack, st.updParty sender { p with dataCommitted := id :: p.dataCommitted })
    | none => pure (.ack, st)
  else pure (.ack, st)

/-- Word-state `commitMask` handler. -/
@[expose] def netCommitMask {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (ck : CheckKey n)
    (st : MultiHComHybridWordState n) :
    ProbOracleComp (MultiHComSubSpec n) (MultiHComNetR × MultiHComHybridWordState n) :=
  let p := st.party ck.sender
  let mk := (ck.id, ck.challenger, ck.round)
  if ck.sender ∉ C && ck.valid κ c && p.dataCommitted.contains ck.id &&
      !(p.mask.lookup mk).isSome then do
    let r ← ProbOracleComp.sample unifBool
    qAllPeers ck.sender (.commit (multiHComMaskSlot κ ck.id ck.challenger ck.round) r)
    pure (.ack, st.updParty ck.sender { p with mask := (mk, r) :: p.mask })
  else pure (.ack, st)

/-- Word-state `ackMask` handler. -/
@[expose] def netAckMask {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (vk : VerKey n)
    (st : MultiHComHybridWordState n) :
    ProbOracleComp (MultiHComSubSpec n) (MultiHComNetR × MultiHComHybridWordState n) :=
  let ck := vk.check
  if hne : vk.verifier ≠ ck.sender then
    if ck.valid κ c && !st.pub.pubAckMask.contains vk then
      if vk.verifier ∈ C then
        pure (.ack, { st with pub := { st.pub with pubAckMask := vk :: st.pub.pubAckMask } })
      else do
        let ds := multiHComDataSlot n κ ck.id
        let ms := multiHComMaskSlot κ ck.id ck.challenger ck.round
        let r1 ← qPairSub vk.verifier ck.sender hne (.queryCommit ds)
        let r2 ← qPairSub vk.verifier ck.sender hne (.queryCommit ms)
        if r1 = some (.committed ds) && r2 = some (.committed ms) then
          pure (.ack, { st with pub := { st.pub with pubAckMask := vk :: st.pub.pubAckMask } })
        else pure (.ack, st)
    else pure (.ack, st)
  else pure (.ack, st)

/-- Word-state `sampleChallenge` handler. -/
@[expose] def netSampleChallenge {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (ck : CheckKey n)
    (cCorrupt : Bool) (st : MultiHComHybridWordState n) :
    ProbOracleComp (MultiHComSubSpec n) (MultiHComNetR × MultiHComHybridWordState n) :=
  if ck.valid κ c && (st.pub.challenge.lookup ck).isNone && st.pub.allAckMask ck then
    if ck.challenger ∈ C then
      pure (.pubBit (some cCorrupt),
        { st with pub := { st.pub with challenge := (ck, cCorrupt) :: st.pub.challenge } })
    else do
      let ch ← ProbOracleComp.sample unifBool
      pure (.pubBit (some ch),
        { st with pub := { st.pub with challenge := (ck, ch) :: st.pub.challenge } })
  else pure (.pubBit (st.pub.challenge.lookup ck), st)

/-- Word-state `respondCheck` handler. -/
@[expose] def netRespondCheck {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (ck : CheckKey n)
    (zCorrupt : Bool) (st : MultiHComHybridWordState n) :
    ProbOracleComp (MultiHComSubSpec n) (MultiHComNetR × MultiHComHybridWordState n) :=
  if ck.valid κ c && (st.pub.response.lookup ck).isNone then
    match st.pub.challenge.lookup ck with
    | some ch =>
      if ck.sender ∈ C then
        pure (.pubBit (some zCorrupt),
          { st with pub := { st.pub with response := (ck, zCorrupt) :: st.pub.response } })
      else
        let p := st.party ck.sender
        let mk := (ck.id, ck.challenger, ck.round)
        if p.dataCommitted.contains ck.id && (p.mask.lookup mk).isSome then do
          qAllPeers ck.sender (.openLin (multiHComCheckIds κ ck.id ck.challenger ck.round ch))
          let z := (p.mask.lookup mk).getD false ^^ (ch && (p.localBit.lookup ck.id).getD false)
          pure (.pubBit (some z),
            { st with pub := { st.pub with response := (ck, z) :: st.pub.response } })
        else pure (.pubBit none, st)
    | none => pure (.pubBit none, st)
  else pure (.pubBit (st.pub.response.lookup ck), st)

/-- Word-state `verifyCheck` handler. -/
@[expose] def netVerifyCheck {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (vk : VerKey n)
    (st : MultiHComHybridWordState n) :
    ProbOracleComp (MultiHComSubSpec n) (MultiHComNetR × MultiHComHybridWordState n) :=
  let ck := vk.check
  if hne : vk.verifier ≠ ck.sender then
    if ck.valid κ c && !st.pub.pubVer.contains vk then
      match st.pub.challenge.lookup ck, st.pub.response.lookup ck with
      | some ch, some z =>
        if vk.verifier ∈ C then
          pure (.ack, { st with pub := { st.pub with pubVer := vk :: st.pub.pubVer } })
        else do
          let ids := multiHComCheckIds κ ck.id ck.challenger ck.round ch
          let r ← qPairSub vk.verifier ck.sender hne (.queryOpen ids)
          if r = some (.openedLin ids z) then
            pure (.ack, { st with pub := { st.pub with pubVer := vk :: st.pub.pubVer } })
          else pure (.ack, st)
      | _, _ => pure (.ack, st)
    else pure (.ack, st)
  else pure (.ack, st)

/-- Word-state `deliverCommit` handler. -/
@[expose] def netDeliverCommit {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (r sender : Fin n) (id : ℕ)
    (st : MultiHComHybridWordState n) :
    ProbOracleComp (MultiHComSubSpec n) (MultiHComNetR × MultiHComHybridWordState n) :=
  let p := st.party r
  if r ∉ C && r ≠ sender && id < c && !p.aborted.contains sender &&
      !p.comDelivered.contains (sender, id) && st.pub.canDeliverCommit κ sender id then
    pure (.ack, st.updParty r { p with comDelivered := (sender, id) :: p.comDelivered })
  else pure (.ack, st)

/-- Word-state `execOpen` handler. -/
@[expose] def netExecOpen {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (sender : Fin n) (ids : List ℕ)
    (st : MultiHComHybridWordState n) :
    ProbOracleComp (MultiHComSubSpec n) (MultiHComNetR × MultiHComHybridWordState n) :=
  let p := st.party sender
  if sender ∉ C && p.openReq.contains ids && !p.openSent.contains ids &&
      ids.all p.dataCommitted.contains then do
    qAllPeers sender (.openLin (ids.map (multiHComDataSlot n κ)))
    pure (.ack, st.updParty sender { p with openSent := ids :: p.openSent })
  else pure (.ack, st)

/-- Word-state `deliverOpen` handler. -/
@[expose] def netDeliverOpen {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (r sender : Fin n) (ids : List ℕ)
    (st : MultiHComHybridWordState n) :
    ProbOracleComp (MultiHComSubSpec n) (MultiHComNetR × MultiHComHybridWordState n) :=
  if hne : r ≠ sender then
    let p := st.party r
    if r ∉ C && !p.aborted.contains sender && (p.opened.lookup (sender, ids)).isNone &&
        ids.all (fun id => p.comDelivered.contains (sender, id)) then do
      let mapped := ids.map (multiHComDataSlot n κ)
      let res ← qPairSub r sender hne (.queryOpen mapped)
      match extractPairOpened mapped res with
      | some v =>
        pure (.ack, st.updParty r { p with opened := ((sender, ids), v) :: p.opened })
      | none => pure (.ack, st)
    else pure (.ack, st)
  else pure (.ack, st)

/-- Word-state outer-network handler mirroring `multiHComNetHandle`. -/
@[expose] def netHandleWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : MultiHComNetQ n)
    (st : MultiHComHybridWordState n) :
    ProbOracleComp (MultiHComSubSpec n) (MultiHComNetR × MultiHComHybridWordState n) :=
  match q with
  | .commitData sender id => netCommitData κ c C sender id st
  | .commitMask ck => netCommitMask κ c C ck st
  | .ackMask vk => netAckMask κ c C vk st
  | .sampleChallenge ck cCorrupt => netSampleChallenge κ c C ck cCorrupt st
  | .respondCheck ck zCorrupt => netRespondCheck κ c C ck zCorrupt st
  | .verifyCheck vk => netVerifyCheck κ c C vk st
  | .deliverCommit r sender id => netDeliverCommit κ c C r sender id st
  | .execOpen sender ids => netExecOpen κ C sender ids st
  | .deliverOpen r sender ids => netDeliverOpen κ C r sender ids st
  | .abort sender => pure (.ack, st.setAbortAll C sender)

end MultiHComProtocolWord

/-! ### Word-state subroutine family, hybrid protocol, and composed protocol -/

/-- Pairwise `fHCom2Word` subroutine family embedded onto each unordered pair `(pair0 e, pair1 e)`,
mirroring `multiHComPairSubs n cap`. -/
@[expose] def multiHComPairSubsWord (n : ℕ) (cap : ℕ → ℕ) :
    Fin (pairCount n) → Protocol n HComInput HComOutput HCom2Backdoor (Option HComOutput) :=
  fun e =>
    (fHCom2Word (multiHComPairCap n cap)).toProtocol.embedPair
      (pair0 e) (pair1 e) (pair0_ne_pair1 e)

/-- Association-list word-state counterpart of `multiHComHybrid n cap`. Retains the implicit
non-equivocating authenticated broadcast transcript (`MultiHComHybridWordState.pub`) and
unconditional synchronous abort (`MultiHComHybridWordState.setAbortAll`). -/
@[expose] def multiHComHybridWord (n : ℕ) (cap : ℕ → ℕ) :
    MultiHybridProtocol (pairCount n) n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComNetQ n) MultiHComNetR HComInput HComOutput := fun κ C => {
  State := MultiHComHybridWordState n
  init := pure {}
  handle
    | .inl (i, x) => fun st =>
      if i ∈ C then pure (none, st)
      else
        let res := (st.party i).stepInput (cap κ) i x
        pure (res.1, st.updParty i res.2)
    | .inr q => MultiHComProtocolWord.netHandleWord κ (cap κ) C q }

/-- Composed `n`-party word-state protocol running `multiHComHybridWord n cap` over `pairCount n`
pairwise `fHCom2Word` sessions embedded via `Protocol.embedPair`, mirroring
`multiHComProtocol n cap`. -/
@[expose] def multiHComWordProtocol (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (MultiHComInput n) (MultiHComOutput n) (MultiHComCompNetQ n) MultiHComCompNetR :=
  composeFamily (multiHComHybridWord n cap) (multiHComPairSubsWord n cap)

/-! ### Exact simulation of `multiHComHybrid` and `multiHComProtocol` -/

private theorem toHybridState_updParty {n : ℕ} (st : MultiHComHybridWordState n) (i : Fin n)
    (p : MultiHComPartyWordState n) :
    (st.updParty i p).toHybridState = st.toHybridState.updParty i p.toPartyState := by
  refine MultiHComHybridState.ext (funext fun j => ?_) rfl
  by_cases hj : j = i <;>
    simp [MultiHComHybridWordState.toHybridState, MultiHComHybridWordState.updParty,
      MultiHComHybridState.updParty, Function.update_apply, hj]

private theorem toHybridState_setAbortAll {n : ℕ} (C : Finset (Fin n)) (sender : Fin n)
    (st : MultiHComHybridWordState n) :
    (st.setAbortAll C sender).toHybridState =
      { st.toHybridState with party := setAbortAll C sender st.toHybridState.party } := by
  refine MultiHComHybridState.ext (funext fun i => ?_) rfl
  dsimp only [MultiHComHybridWordState.toHybridState, MultiHComHybridWordState.setAbortAll,
    setAbortAll]
  split_ifs
  · rfl
  · exact MultiHComPartyState.ext rfl rfl rfl rfl rfl rfl rfl rfl
      (contains_cons_eq_functionUpdate sender (st.party i).aborted)

private theorem toPartyState_cons_mask {n : ℕ} (p : MultiHComPartyWordState n)
    (mk : ℕ × Fin n × ℕ) (r : Bool) :
    ({ p with mask := (mk, r) :: p.mask } : MultiHComPartyWordState n).toPartyState =
      { p.toPartyState with
        maskCommitted := Function.update p.toPartyState.maskCommitted mk true
        maskBit := Function.update p.toPartyState.maskBit mk r } := by
  refine MultiHComPartyState.ext rfl rfl rfl (funext fun x => ?_) (funext fun x => ?_)
    rfl rfl rfl rfl <;>
    by_cases hx : x = mk <;>
    simp [MultiHComPartyWordState.toPartyState, List.lookup_cons_eq_ite, hx]

private theorem toHybridState_cons_ackMask {n : ℕ} (st : MultiHComHybridWordState n)
    (vk : VerKey n) :
    ({ st with pub := { st.pub with pubAckMask := vk :: st.pub.pubAckMask } } :
        MultiHComHybridWordState n).toHybridState =
      { st.toHybridState with pub := st.toHybridState.pub.setAckMask vk } :=
  MultiHComHybridState.ext rfl
    (MultiHComPubState.ext (contains_cons_eq_functionUpdate vk st.pub.pubAckMask) rfl rfl rfl)

private theorem toHybridState_cons_challenge {n : ℕ} (st : MultiHComHybridWordState n)
    (ck : CheckKey n) (ch : Bool) :
    ({ st with pub := { st.pub with challenge := (ck, ch) :: st.pub.challenge } } :
        MultiHComHybridWordState n).toHybridState =
      { st.toHybridState with pub := st.toHybridState.pub.setChallenge ck ch } :=
  MultiHComHybridState.ext rfl
    (MultiHComPubState.ext rfl (lookup_cons_eq_functionUpdate ck ch st.pub.challenge) rfl rfl)

private theorem toHybridState_cons_response {n : ℕ} (st : MultiHComHybridWordState n)
    (ck : CheckKey n) (z : Bool) :
    ({ st with pub := { st.pub with response := (ck, z) :: st.pub.response } } :
        MultiHComHybridWordState n).toHybridState =
      { st.toHybridState with pub := st.toHybridState.pub.setResponse ck z } :=
  MultiHComHybridState.ext rfl
    (MultiHComPubState.ext rfl rfl (lookup_cons_eq_functionUpdate ck z st.pub.response) rfl)

private theorem toHybridState_cons_ver {n : ℕ} (st : MultiHComHybridWordState n)
    (vk : VerKey n) :
    ({ st with pub := { st.pub with pubVer := vk :: st.pub.pubVer } } :
        MultiHComHybridWordState n).toHybridState =
      { st.toHybridState with pub := st.toHybridState.pub.setVer vk } :=
  MultiHComHybridState.ext rfl
    (MultiHComPubState.ext rfl rfl rfl (contains_cons_eq_functionUpdate vk st.pub.pubVer))

private theorem map_ite_eq {m : Type → Type} [Functor m] {α β : Type} (f : α → β)
    {c : Prop} {d₁ d₂ : Decidable c} {t e : m α} {t' e' : m β}
    (ht : f <$> t = t') (he : f <$> e = e') :
    f <$> @ite _ c d₁ t e = @ite _ c d₂ t' e' := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left h, ht]
  · rw [ite_eq_right h, ite_eq_right h, he]

private theorem pure_ack_upd_congr {n : ℕ} (s : MultiHComHybridState n) (i : Fin n)
    {p₁ p₂ : MultiHComPartyState n} (h : p₁ = p₂) :
    (pure (MultiHComNetR.ack, s.updParty i p₁) : ProbOracleComp (MultiHComSubSpec n) _) =
      pure (MultiHComNetR.ack, s.updParty i p₂) := by
  rw [h]

/-- `MultiHComPartyWordState.stepInput` commutes with `toPartyState`. -/
theorem MultiHComPartyWordState.stepInput_toPartyState {n : ℕ} (c : ℕ) (i : Fin n)
    (x : MultiHComInput n) (p : MultiHComPartyWordState n) :
    Prod.map id MultiHComPartyWordState.toPartyState (p.stepInput c i x) =
      p.toPartyState.onInput c i x := by
  cases x with
  | commit id b =>
    dsimp only [MultiHComPartyWordState.stepInput, MultiHComPartyState.onInput]
    change Prod.map _ _ (if id < c && (p.localBit.lookup id).isNone then _ else _) =
      if id < c && (p.localBit.lookup id).isNone then _ else _
    split_ifs
    · exact Prod.ext rfl (MultiHComPartyState.ext
        (lookup_cons_eq_functionUpdate id b p.localBit) rfl rfl rfl rfl rfl rfl rfl rfl)
    · rfl
  | openLin ids =>
    dsimp only [MultiHComPartyWordState.stepInput, MultiHComPartyState.onInput]
    change Prod.map _ _ (if ids.all (fun id => (p.localBit.lookup id).isSome) then _ else _) =
      if ids.all (fun id => (p.localBit.lookup id).isSome) then _ else _
    split_ifs
    · exact Prod.ext rfl (MultiHComPartyState.ext rfl
        (contains_cons_eq_functionUpdate ids p.openReq) rfl rfl rfl rfl rfl rfl rfl)
    · rfl
  | queryCommit sender _ | queryOpen sender _ =>
    dsimp only [MultiHComPartyWordState.stepInput, MultiHComPartyState.onInput,
      MultiHComPartyWordState.toPartyState]
    split_ifs <;> rfl

private theorem map_netCommitData {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (sender : Fin n) (id : ℕ)
    (st : MultiHComHybridWordState n) :
    Prod.map _root_.id MultiHComHybridWordState.toHybridState <$>
        MultiHComProtocolWord.netCommitData κ c C sender id st =
      multiHComNetHandle κ c C (.commitData sender id) st.toHybridState := by
  dsimp only [MultiHComProtocolWord.netCommitData, multiHComNetHandle]
  refine map_ite_eq _ ?_ (map_pure _ _)
  change _ <$> (match (st.party sender).localBit.lookup id with | some b => _ | none => _) =
    match (st.party sender).localBit.lookup id with | some b => _ | none => _
  cases (st.party sender).localBit.lookup id with
  | none => exact map_pure _ _
  | some b =>
    simp only [map_bind, map_pure, Prod.map_apply, id_eq, toHybridState_updParty]
    exact congrArg (_ >>= ·) (funext fun _ => pure_ack_upd_congr _ _
      (MultiHComPartyState.ext rfl rfl
        (contains_cons_eq_functionUpdate id (st.party sender).dataCommitted)
        rfl rfl rfl rfl rfl rfl))

private theorem map_netCommitMask {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (ck : CheckKey n)
    (st : MultiHComHybridWordState n) :
    Prod.map _root_.id MultiHComHybridWordState.toHybridState <$>
        MultiHComProtocolWord.netCommitMask κ c C ck st =
      multiHComNetHandle κ c C (.commitMask ck) st.toHybridState := by
  dsimp only [MultiHComProtocolWord.netCommitMask, multiHComNetHandle]
  refine map_ite_eq _ ?_ (map_pure _ _)
  simp only [map_bind, map_pure, Prod.map_apply, id_eq, toHybridState_updParty,
    toPartyState_cons_mask]
  rfl

private theorem map_netAckMask {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (vk : VerKey n)
    (st : MultiHComHybridWordState n) :
    Prod.map _root_.id MultiHComHybridWordState.toHybridState <$>
        MultiHComProtocolWord.netAckMask κ c C vk st =
      multiHComNetHandle κ c C (.ackMask vk) st.toHybridState := by
  dsimp only [MultiHComProtocolWord.netAckMask, multiHComNetHandle]
  by_cases hne : vk.verifier ≠ vk.check.sender
  · simp only [dite_eq_left hne]
    refine map_ite_eq _ (map_ite_eq _ ?_ ?_) (map_pure _ _)
    · simp only [map_pure, Prod.map_apply, id_eq, toHybridState_cons_ackMask]
    · simp only [map_bind]
      refine congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun _ =>
        map_ite_eq _ ?_ (map_pure _ _)))
      simp only [map_pure, Prod.map_apply, id_eq, toHybridState_cons_ackMask]
  · simp only [dite_eq_right hne, map_pure, Prod.map_apply, id_eq]

private theorem map_netSampleChallenge {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (ck : CheckKey n)
    (cCorrupt : Bool) (st : MultiHComHybridWordState n) :
    Prod.map _root_.id MultiHComHybridWordState.toHybridState <$>
        MultiHComProtocolWord.netSampleChallenge κ c C ck cCorrupt st =
      multiHComNetHandle κ c C (.sampleChallenge ck cCorrupt) st.toHybridState := by
  dsimp only [MultiHComProtocolWord.netSampleChallenge, multiHComNetHandle]
  refine map_ite_eq _ (map_ite_eq _ ?_ ?_) (map_pure _ _)
  · simp only [map_pure, Prod.map_apply, id_eq, toHybridState_cons_challenge]
  · simp only [map_bind, map_pure, Prod.map_apply, id_eq, toHybridState_cons_challenge]

private theorem map_netRespondCheck {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (ck : CheckKey n)
    (zCorrupt : Bool) (st : MultiHComHybridWordState n) :
    Prod.map _root_.id MultiHComHybridWordState.toHybridState <$>
        MultiHComProtocolWord.netRespondCheck κ c C ck zCorrupt st =
      multiHComNetHandle κ c C (.respondCheck ck zCorrupt) st.toHybridState := by
  dsimp only [MultiHComProtocolWord.netRespondCheck, multiHComNetHandle]
  refine map_ite_eq _ ?_ (map_pure _ _)
  change _ <$> (match st.pub.challenge.lookup ck with | some ch => _ | none => _) =
    match st.pub.challenge.lookup ck with | some ch => _ | none => _
  cases st.pub.challenge.lookup ck with
  | none => exact map_pure _ _
  | some _ =>
    refine map_ite_eq _ ?_ (map_ite_eq _ ?_ (map_pure _ _))
    · simp only [map_pure, Prod.map_apply, id_eq, toHybridState_cons_response]
    · simp only [map_bind, map_pure, Prod.map_apply, id_eq, toHybridState_cons_response]
      rfl

private theorem map_netVerifyCheck {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (vk : VerKey n)
    (st : MultiHComHybridWordState n) :
    Prod.map _root_.id MultiHComHybridWordState.toHybridState <$>
        MultiHComProtocolWord.netVerifyCheck κ c C vk st =
      multiHComNetHandle κ c C (.verifyCheck vk) st.toHybridState := by
  dsimp only [MultiHComProtocolWord.netVerifyCheck, multiHComNetHandle]
  by_cases hne : vk.verifier ≠ vk.check.sender
  · simp only [dite_eq_left hne]
    refine map_ite_eq _ ?_ (map_pure _ _)
    change _ <$> (match st.pub.challenge.lookup vk.check, st.pub.response.lookup vk.check with
        | some ch, some z => _ | _, _ => _) =
      match st.pub.challenge.lookup vk.check, st.pub.response.lookup vk.check with
        | some ch, some z => _ | _, _ => _
    cases st.pub.challenge.lookup vk.check <;> cases st.pub.response.lookup vk.check <;> dsimp only
    any_goals exact map_pure _ _
    refine map_ite_eq _ (by simp only [map_pure, Prod.map_apply, id_eq, toHybridState_cons_ver]) ?_
    simp only [map_bind]
    refine congrArg (_ >>= ·) (funext fun _ => map_ite_eq _ ?_ (map_pure _ _))
    simp only [map_pure, Prod.map_apply, id_eq, toHybridState_cons_ver]
  · simp only [dite_eq_right hne, map_pure, Prod.map_apply, id_eq]

private theorem map_netDeliverCommit {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (r sender : Fin n)
    (id : ℕ) (st : MultiHComHybridWordState n) :
    Prod.map _root_.id MultiHComHybridWordState.toHybridState <$>
        MultiHComProtocolWord.netDeliverCommit κ c C r sender id st =
      multiHComNetHandle κ c C (.deliverCommit r sender id) st.toHybridState := by
  dsimp only [MultiHComProtocolWord.netDeliverCommit, multiHComNetHandle]
  refine map_ite_eq _ ?_ (map_pure _ _)
  simp only [map_pure, Prod.map_apply, id_eq, toHybridState_updParty]
  exact pure_ack_upd_congr _ _ (MultiHComPartyState.ext rfl rfl rfl rfl rfl rfl
    (contains_cons_eq_functionUpdate (sender, id) (st.party r).comDelivered) rfl rfl)

private theorem map_netExecOpen {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (sender : Fin n)
    (ids : List ℕ) (st : MultiHComHybridWordState n) :
    Prod.map _root_.id MultiHComHybridWordState.toHybridState <$>
        MultiHComProtocolWord.netExecOpen κ C sender ids st =
      multiHComNetHandle κ c C (.execOpen sender ids) st.toHybridState := by
  dsimp only [MultiHComProtocolWord.netExecOpen, multiHComNetHandle]
  refine map_ite_eq _ ?_ (map_pure _ _)
  simp only [map_bind, map_pure, Prod.map_apply, id_eq, toHybridState_updParty]
  exact congrArg (_ >>= ·) (funext fun _ => pure_ack_upd_congr _ _
    (MultiHComPartyState.ext rfl rfl rfl rfl rfl
      (contains_cons_eq_functionUpdate ids (st.party sender).openSent) rfl rfl rfl))

private theorem map_netDeliverOpen {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (r sender : Fin n)
    (ids : List ℕ) (st : MultiHComHybridWordState n) :
    Prod.map _root_.id MultiHComHybridWordState.toHybridState <$>
        MultiHComProtocolWord.netDeliverOpen κ C r sender ids st =
      multiHComNetHandle κ c C (.deliverOpen r sender ids) st.toHybridState := by
  dsimp only [MultiHComProtocolWord.netDeliverOpen, multiHComNetHandle]
  by_cases hne : r ≠ sender
  · simp only [dite_eq_left hne]
    refine map_ite_eq _ ?_ (map_pure _ _)
    simp only [map_bind]
    refine congrArg (_ >>= ·) (funext fun res => ?_)
    cases extractPairOpened (ids.map (multiHComDataSlot n κ)) res with
    | none => exact map_pure _ _
    | some v =>
      simp only [map_pure, Prod.map_apply, id_eq, toHybridState_updParty]
      exact pure_ack_upd_congr _ _ (MultiHComPartyState.ext rfl rfl rfl rfl rfl rfl rfl
        (lookup_cons_eq_functionUpdate (sender, ids) v (st.party r).opened) rfl)
  · simp only [dite_eq_right hne, map_pure, Prod.map_apply, id_eq]

private theorem map_netHandleWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : MultiHComNetQ n)
    (st : MultiHComHybridWordState n) :
    Prod.map _root_.id MultiHComHybridWordState.toHybridState <$>
        MultiHComProtocolWord.netHandleWord κ c C q st =
      multiHComNetHandle κ c C q st.toHybridState := by
  cases q with
  | commitData sender id => exact map_netCommitData κ c C sender id st
  | commitMask ck => exact map_netCommitMask κ c C ck st
  | ackMask vk => exact map_netAckMask κ c C vk st
  | sampleChallenge ck b => exact map_netSampleChallenge κ c C ck b st
  | respondCheck ck b => exact map_netRespondCheck κ c C ck b st
  | verifyCheck vk => exact map_netVerifyCheck κ c C vk st
  | deliverCommit r sender id => exact map_netDeliverCommit κ c C r sender id st
  | execOpen sender ids => exact map_netExecOpen κ c C sender ids st
  | deliverOpen r sender ids => exact map_netDeliverOpen κ c C r sender ids st
  | abort sender =>
    simp only [MultiHComProtocolWord.netHandleWord, multiHComNetHandle, map_pure, Prod.map_apply,
      id_eq, toHybridState_setAbortAll]

private theorem multiHybridWrap_handle_map {n : ℕ} (cap : ℕ → ℕ) {NQ NR : Type}
    (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × MultiHComInput n) ⊕ MultiNetQ (pairCount n) (MultiHComNetQ n) NQ)
    (s : MultiHComHybridWordState n) :
    ((multiHybridWrap (NQ := NQ) (NR := NR) (multiHComHybrid n cap κ C)).handle q).run
        s.toHybridState =
      Prod.map _root_.id MultiHComHybridWordState.toHybridState <$>
        ((multiHybridWrap (NQ := NQ) (NR := NR)
          (multiHComHybridWord n cap κ C)).handle q).run s := by
  rcases q with ⟨i, x⟩ | (nq | ⟨e, sq⟩)
  · have h1 := multiHybridWrap_handle_inl (NQ := NQ) (NR := NR)
      (multiHComHybrid n cap κ C) (i, x) s.toHybridState
    have h2 := multiHybridWrap_handle_inl (NQ := NQ) (NR := NR)
      (multiHComHybridWord n cap κ C) (i, x) s
    refine h1.trans (Eq.trans ?_ (congrArg
      (Prod.map _root_.id MultiHComHybridWordState.toHybridState <$> ·) h2.symm))
    dsimp only [multiHComHybrid, multiHComHybridWord, StateT.run]
    split_ifs
    · simp only [liftMultiParty_pure, map_pure, Prod.map_apply, id_eq]
      rfl
    · have hst := (s.party i).stepInput_toPartyState (cap κ) i x
      simp only [liftMultiParty_pure, map_pure, Prod.map_apply, id_eq, toHybridState_updParty]
      exact congrArg pure (Prod.ext (congrArg Prod.fst hst).symm
        (congrArg (s.toHybridState.updParty i) (congrArg Prod.snd hst).symm))
  · have h1 := multiHybridWrap_handle_inr_outer (NQ := NQ) (NR := NR)
      (multiHComHybrid n cap κ C) nq s.toHybridState
    have h2 := multiHybridWrap_handle_inr_outer (NQ := NQ) (NR := NR)
      (multiHComHybridWord n cap κ C) nq s
    refine h1.trans (Eq.trans ?_ (congrArg
      (Prod.map _root_.id MultiHComHybridWordState.toHybridState <$> ·) h2.symm))
    dsimp only [multiHComHybrid, multiHComHybridWord, StateT.run]
    rw [← map_netHandleWord κ (cap κ) C nq s, liftMultiParty, liftHetMultiParty_map,
      ← LawfulFunctor.comp_map, ← LawfulFunctor.comp_map]
    rfl
  · have h1 := multiHybridWrap_handle_inr_sub (NR := NR)
      (multiHComHybrid n cap κ C) e sq s.toHybridState
    have h2 := multiHybridWrap_handle_inr_sub (NR := NR)
      (multiHComHybridWord n cap κ C) e sq s
    refine h1.trans (Eq.trans ?_ (congrArg
      (Prod.map _root_.id MultiHComHybridWordState.toHybridState <$> ·) h2.symm))
    dsimp only [multiHComHybrid, multiHComHybridWord]
    exact LawfulFunctor.comp_map
      (fun a : NR => ((Sum.inr a : MultiHComNetR ⊕ NR), s))
      (Prod.map _root_.id MultiHComHybridWordState.toHybridState)
      (ProbOracleComp.query
        (spec := hetSessionSpec n (fun _ => HComInput) (fun _ => HComOutput)
          (fun _ => NQ) (fun _ => NR)) ⟨e, Sum.inr sq⟩)

/-- Exact UC execution equivalence when replacing `multiHComHybrid n cap` by
`multiHComHybridWord n cap` over any pairwise subroutine family `σ`, for every `n : ℕ` (including
`n = 0` and `n = 1`). -/
theorem eval_exec_composeFamily_multiHComHybridWord_eq (n : ℕ) (cap : ℕ → ℕ)
    {NQ NR AdvQ AdvR : Type}
    (σ : Fin (pairCount n) → Protocol n HComInput HComOutput NQ NR)
    (A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiNetQ (pairCount n) (MultiHComNetQ n) (RoutedNetQ n HComInput NQ))
      (MultiHComNetR ⊕ RoutedNetR HComOutput NR) AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (composeFamily (multiHComHybridWord n cap) σ) A C Z κ z).eval =
      (exec (composeFamily (multiHComHybrid n cap) σ) A C Z κ z).eval := by
  refine eval_exec_eq_of_protocol_represent
    (composeFamily (multiHComHybridWord n cap) σ)
    (composeFamily (multiHComHybrid n cap) σ) A C Z κ z
    (fun s => (s.1.toHybridState, s.2)) ?_ fun q s => ?_
  · simp only [composeFamily, pkgComposeHetFamily, Machine.comp, pkgMultiHybridWrap,
      multiHComHybridWord, multiHComHybrid, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_bind, PMF.pure_bind, PMF.pure_map]
    rfl
  · rcases s with ⟨sA, sP⟩
    let W₁ := multiHybridWrap (NQ := RoutedNetQ n HComInput NQ)
      (NR := RoutedNetR HComOutput NR) (multiHComHybridWord n cap κ C)
    let W₂ := multiHybridWrap (NQ := RoutedNetQ n HComInput NQ)
      (NR := RoutedNetR HComOutput NR) (multiHComHybrid n cap κ C)
    let R := sessionRouter C fun e => σ e κ C
    let rep : W₁.State × R.State → W₂.State × R.State :=
      fun s => (MultiHComHybridWordState.toHybridState s.1, s.2)
    have h1 := Machine.closeEval_comp_handle W₁ R q sA sP
    have h2 := Machine.closeEval_comp_handle W₂ R q
      (MultiHComHybridWordState.toHybridState sA) sP
    have hmap := multiHybridWrap_handle_map (NQ := RoutedNetQ n HComInput NQ)
      (NR := RoutedNetR HComOutput NR) cap κ C q sA
    have hrun := (congrArg (fun p => Machine.closeEval (R.runFrom p sP)) hmap).trans
      ((congrArg Machine.closeEval (Machine.runFrom_map R _ _ sP)).trans
        (Machine.closeEval_map _ _))
    refine (congrArg (PMF.map (Prod.map _root_.id rep)) h1).trans ((PMF.map_comp _ _ _).trans ?_)
    refine Eq.trans ?_ h2.symm
    refine Eq.trans ?_ (congrArg (PMF.map (Equiv.prodAssoc _ W₂.State R.State)) hrun.symm)
    refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
    exact congrArg (PMF.map · _) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)

private theorem closeEval_pairSubWord_step {n : ℕ} (cap : ℕ → ℕ) (e : Fin (pairCount n))
    (κ : ℕ) (C : Finset (Fin n)) (q : (Fin n × HComInput) ⊕ HCom2Backdoor) (s : HCom2WordState) :
    (Machine.closeEval (((multiHComPairSubsWord n cap e κ C).handle q).run s)).map
        (Prod.map _root_.id HCom2WordState.toHCom2State) =
      Machine.closeEval (((multiHComPairSubs n cap e κ C).handle q).run s.toHCom2State) := by
  rcases q with ⟨i, x⟩ | bq
  · dsimp only [multiHComPairSubsWord, multiHComPairSubs, Protocol.embedPair,
      IdealFunctionality.toProtocol, fHCom2Word, fHCom2, StateT.run]
    cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
    | none =>
      change (Machine.closeEval (pure (none, s))).map _ =
        Machine.closeEval (pure (none, s.toHCom2State))
      simp only [Machine.closeEval_pure, PMF.pure_map, Prod.map_apply, id_eq]
    | some role =>
      simp only [Machine.closeEval_sample, ProbComp.eval_pure, PMF.pure_map]
      exact congrArg PMF.pure (s.stepInput_toHCom2State role x)
  · simp only [multiHComPairSubsWord, multiHComPairSubs, Protocol.embedPair,
      IdealFunctionality.toProtocol, fHCom2Word, fHCom2, StateT.run, Machine.closeEval_sample,
      ProbComp.eval_pure, PMF.pure_map]
    exact congrArg PMF.pure (s.stepBackdoor_toHCom2State bq)

/-- Exact UC execution equivalence between `multiHComPairSubsWord n cap e` and
`multiHComPairSubs n cap e` for every pairwise session `e : Fin (pairCount n)`. -/
theorem eval_exec_multiHComPairSubsWord_eq (n : ℕ) (cap : ℕ → ℕ) (e : Fin (pairCount n))
    {AdvQ AdvR : Type}
    (A : ExecAdversary n HComInput HComOutput HCom2Backdoor (Option HComOutput) AdvQ AdvR)
    (C : Finset (Fin n)) (Z : Environment n HComInput HComOutput AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (multiHComPairSubsWord n cap e) A C Z κ z).eval =
      (exec (multiHComPairSubs n cap e) A C Z κ z).eval := by
  refine eval_exec_eq_of_protocol_represent (multiHComPairSubsWord n cap e)
    (multiHComPairSubs n cap e) A C Z κ z HCom2WordState.toHCom2State ?_
    (closeEval_pairSubWord_step cap e κ C)
  simp only [multiHComPairSubsWord, multiHComPairSubs, Protocol.embedPair,
    IdealFunctionality.toProtocol, fHCom2Word, fHCom2, ProbComp.eval_pure, PMF.pure_map,
    HCom2WordState.toHCom2State_init]

private theorem closeEval_corruptRouter_pairSubWord_step {n : ℕ} (cap : ℕ → ℕ)
    (e : Fin (pairCount n)) (κ : ℕ) (C : Finset (Fin n))
    (q : (Fin n × HComInput) ⊕ RoutedNetQ n HComInput HCom2Backdoor) (s : HCom2WordState) :
    (Machine.closeEval (((corruptRouter C (multiHComPairSubsWord n cap e κ C)).handle q).run
        s)).map (Prod.map _root_.id HCom2WordState.toHCom2State) =
      Machine.closeEval (((corruptRouter C (multiHComPairSubs n cap e κ C)).handle q).run
        s.toHCom2State) := by
  let P₁ := multiHComPairSubsWord n cap e κ C
  let P₂ := multiHComPairSubs n cap e κ C
  let rep := Prod.map (_root_.id : RoutedNetR HComOutput (Option HComOutput) → _)
    HCom2WordState.toHCom2State
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · by_cases hi : i ∈ C
    · simp only [corruptRouter_handle_inl_of_mem C _ hi]
      uc_norm
    · simp only [corruptRouter_handle_inl_of_notMem C _ hi]
      exact closeEval_pairSubWord_step cap e κ C (.inl (i, x)) s
  · by_cases hi : i ∈ C
    · have h1 := closeEval_corruptRouter_inr_inl_mem C P₁ hi x s
      have h2 := closeEval_corruptRouter_inr_inl_mem C P₂ hi x s.toHCom2State
      have hs := closeEval_pairSubWord_step cap e κ C (.inl (i, x)) s
      refine (congrArg (PMF.map rep) h1).trans ((PMF.map_comp _ _ _).trans ?_)
      refine Eq.trans ?_ h2.symm
      refine Eq.trans ?_ (congrArg (PMF.map _) hs)
      refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
      rfl
    · have h1 := closeEval_corruptRouter_inr_inl_notMem C P₁ hi x s
      have h2 := closeEval_corruptRouter_inr_inl_notMem C P₂ hi x s.toHCom2State
      exact (congrArg (PMF.map rep) h1).trans ((PMF.pure_map rep _).trans h2.symm)
  · have h1 := closeEval_corruptRouter_inr_inr C P₁ bq s
    have h2 := closeEval_corruptRouter_inr_inr C P₂ bq s.toHCom2State
    have hs := closeEval_pairSubWord_step cap e κ C (.inr bq) s
    refine (congrArg (PMF.map rep) h1).trans ((PMF.map_comp _ _ _).trans ?_)
    refine Eq.trans ?_ h2.symm
    refine Eq.trans ?_ (congrArg (PMF.map _) hs)
    refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
    rfl

/-- Exact UC execution equivalence between `multiHComWordProtocol n cap` and
`multiHComProtocol n cap` for every `n : ℕ` (including `n = 0` and `n = 1`), adversary `A`, static
corruption set `C`, environment `Z`, security parameter `κ`, and auxiliary word `z`. -/
theorem eval_exec_multiHComWordProtocol_eq (n : ℕ) (cap : ℕ → ℕ) {AdvQ AdvR : Type}
    (A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR AdvQ AdvR)
    (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n) AdvQ AdvR)
    (κ : ℕ) (z : List Bool) :
    (exec (multiHComWordProtocol n cap) A C Z κ z).eval =
      (exec (multiHComProtocol n cap) A C Z κ z).eval := by
  refine (eval_exec_composeFamily_multiHComHybridWord_eq n cap
    (multiHComPairSubsWord n cap) A C Z κ z).trans ?_
  dsimp only [multiHComProtocol]
  rw [exec_eq_exec_dummy (composeFamily (multiHComHybrid n cap) (multiHComPairSubsWord n cap)),
    exec_eq_exec_dummy (composeFamily (multiHComHybrid n cap) (multiHComPairSubs n cap)),
    exec_composeFamily_dummy, exec_composeFamily_dummy]
  let rep : (Fin (pairCount n) → HCom2WordState) → (Fin (pairCount n) → HCom2State) :=
    fun hm e => (hm e).toHCom2State
  refine SSP.eval_run_eq_of_represent
    (sessionRouter C fun e => multiHComPairSubsWord n cap e κ C)
    (sessionRouter C fun e => multiHComPairSubs n cap e κ C) rep ?_ (fun ⟨e, q⟩ hm => ?_) _
  · have hW : (sessionRouter C fun e => multiHComPairSubsWord n cap e κ C).init.eval =
        PMF.pure (fun _ => HCom2WordState.init (multiHComPairCap n cap κ)) :=
      ProbComp.eval_pi_pure _
    have hR : (sessionRouter C fun e => multiHComPairSubs n cap e κ C).init.eval =
        PMF.pure (fun _ => HCom2State.init (multiHComPairCap n cap κ)) :=
      ProbComp.eval_pi_pure _
    refine (congrArg (PMF.map rep) hW).trans ((PMF.pure_map rep _).trans (Eq.trans ?_ hR.symm))
    exact congrArg PMF.pure (funext fun _ => HCom2WordState.toHCom2State_init _)
  · let M₁ := fun j => corruptRouter C (multiHComPairSubsWord n cap j κ C)
    let M₂ := fun j => corruptRouter C (multiHComPairSubs n cap j κ C)
    have h1 := (congrArg Machine.closeEval (SSP.parFinDep_handle M₁ e q hm)).trans
      (Machine.closeEval_map _ _)
    have h2 := (congrArg Machine.closeEval (SSP.parFinDep_handle M₂ e q (rep hm))).trans
      (Machine.closeEval_map _ _)
    have hs := closeEval_corruptRouter_pairSubWord_step cap e κ C q (hm e)
    refine (congrArg (PMF.map (fun x => (x.1, rep x.2))) h1).trans ((PMF.map_comp _ _ _).trans ?_)
    refine Eq.trans ?_ h2.symm
    refine Eq.trans ?_ (congrArg (PMF.map _) hs)
    refine Eq.trans ?_ (PMF.map_comp _ _ _).symm
    refine congrArg (PMF.map · _) (funext fun ⟨r, s'⟩ => Prod.ext rfl (funext fun e' => ?_))
    by_cases he : e' = e
    · subst e'
      exact (congrArg HCom2WordState.toHCom2State (Function.update_self e s' hm)).trans
        (Function.update_self e s'.toHCom2State (rep hm)).symm
    · exact (congrArg HCom2WordState.toHCom2State (Function.update_of_ne he s' hm)).trans
        (Function.update_of_ne he s'.toHCom2State (rep hm)).symm

end Cslib.Crypto.Protocols.UC

end
