/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHCom
public import CslibFrontier.Crypto.Protocols.UC.Functionality.CoinTossing
public import CslibFrontier.Crypto.Protocols.UC.MultiSession
public import CslibFrontier.Crypto.Protocols.UC.PairEmbed
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith

/-!
# Pairwise `fHCom2`-Hybrid Protocol Targeting `fMultiHCom`

This module defines the `n`-party multi-session hybrid protocol `multiHComHybrid n cap` and its
composition `multiHComProtocol n cap := composeFamily (multiHComHybrid n cap) (multiHComPairSubs n
cap)` over `pairCount n` pairwise two-party `fHCom2` instances (`(fHCom2 (multiHComPairCap n
cap)).toProtocol.embedPair`), targeting `fMultiHCom n cap` in this library's call-bounded,
static-corruption, pull-based UC port model (`CslibFrontier/Crypto/Protocols/UC/Execution.lean`,
adapting [Canetti2020], Section 4, and using the `MultiSession.lean` fixed-arity `composeFamily` /
`composeFamily_polyBounded` framework inspired by [Canetti2020], Theorem 22; oracle call and coin
counts only, with unbounded local computation). This module provides protocol definitions, constant
call budgets, and closed single-step evaluation laws only; the simulator, invariant proofs,
cross-verifier consistency bound, honest-run completeness, and UC realization theorems are not
proved here and remain tracked under `#1212`.

## Cross-verifier consistency protocol (`κ + 1` rounds per challenger)

1. **Data & mask commitment (`commitData`, `commitMask`, `ackMask`):** honest `s` commits its bit
   `b` at `multiHComDataSlot n κ id` and `κ + 1` fresh random masks `r ← unifBool` per challenger
   `k ≠ s` at `multiHComMaskSlot κ id k t` in every pairwise bank `H_{s, j}` (`j ≠ s`). Each honest
   verifier `j ≠ s` publishes `pubAckMask ⟨j, ck⟩ := true` once `H_{s, j}` delivers both
   `.committed (dataSlot id)` and `.committed (maskSlot id k t)`.
2. **Unbiased challenge & masked opening (`sampleChallenge`, `respondCheck`, `verifyCheck`):** once
   every `j ≠ s` has published `pubAckMask ⟨j, ck⟩`, challenger `k` latches a broadcast challenge
   `c` (`unifBool` when `k ∉ C`, `cCorrupt` when `k ∈ C`). Sender `s` opens `multiHComCheckIds` to
   a single broadcast bit `z` (`r ^^ (c && b)` when `s ∉ C`, `zCorrupt` when `s ∈ C`), and each
   honest `j ≠ s` publishes `pubVer ⟨j, ck⟩ := true` iff `H_{s, j}` delivers `.openedLin ids z`.
3. **Delivery & linear openings (`deliverCommit`, `execOpen`, `deliverOpen`, `abort`):** honest
   receiver `r ≠ s` accepts `(s, id)` once `pubAckMask` and `pubVer` hold for all `j, k ≠ s` and
   `t < κ + 1`, and accepts `openLin s ids` only after every `id ∈ ids` has been delivered to `r`.

## Inter-party isolation and model scope

Each party's private witness state (`localBit`, `maskBit`, `openReq`, `comDelivered`, `opened`) is
stored per party in `Fin n → MultiHComPartyState n`; pairwise commitment banks `H_{i, j}` run in
isolated `fHCom2` sessions via `sessionRouter` (`SSP.parFinDep`). Two synchronous multi-party
abstractions sit at the hybrid interface as deliberate model boundaries of this `fHCom2`-hybrid
protocol (not decomposed into explicit `fbc` or point-to-point channels here; replacing this
broadcast abstraction with explicit `fbc` composition would be tracked under `#1212`):

* **Implicit non-equivocating authenticated broadcast (`MultiHComHybridState.pub`):**
  `MultiHComPubState` embeds a shared, write-once, globally consistent public control transcript
  (`pubAckMask`, `challenge`, `response`, `pubVer`) inside the monolithic hybrid state rather than
  composing `fbc` (`CslibFrontier/Crypto/Protocols/UC/Functionality/Broadcast.lean`). Corrupt
  parties writing via `ackMask`, `sampleChallenge`, `respondCheck`, and `verifyCheck` latch a
  single globally visible value, ruling out equivocation (essential for `n ≥ 3` cross-verifier
  consistency and strictly stronger than pairwise `fHCom2` plus point-to-point channels).
* **Unconditional synchronous abort (`MultiHComNetQ.abort` / `setAbortAll`):** `abort sender` flips
  `aborted sender := true` for every honest party `i ∉ C` simultaneously and unconditionally (even
  when `C = ∅`, matching `fMultiHCom` and `fHCom`'s synchronous-abort convention; already-delivered
  outputs persist). Pairwise `fHCom2` aborts or failed consistency checks instead suppress
  `canDeliverCommit` / delivery without setting `aborted`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MultiHComPartyState`, `MultiHComPubState`, `MultiHComHybridState`,
  `MultiHComNetQ`, `MultiHComNetR`, `MultiHComCompNetQ`, `MultiHComCompNetR`, `MultiHComRealQ`,
  `MultiHComRealR`: per-party local state, public control transcript, and network port types.
* `Cslib.Crypto.Protocols.UC.multiHComPairSubs`, `multiHComHybrid`, `multiHComProtocol`: pairwise
  `fHCom2` subroutine family, multi-session hybrid protocol, and composed `n`-party protocol.
* `Cslib.Crypto.Protocols.UC.applySenderAllPeers`, `pairSubQueryReply`, `multiHComRealNetStep`,
  `stepPairSubRouted`: pure single-step semantics against pairwise `fHCom2` banks
  (`multiHComRealNetStep` is `noncomputable` `PMF`-valued semantics; `stepPairSubRouted` wraps
  `routedPure`).

## Main results

* `Cslib.Crypto.Protocols.UC.multiHComPairSubs_polyBounded`,
  `multiHComHybrid_polyBounded`, `multiHComProtocol_polyBounded`: constant polynomial call budgets
  `0`, `C (n + 2)`, and `C (n + 3)`.
* `Cslib.Crypto.Protocols.UC.closeEval_multiHComReal_party`,
  `closeEval_multiHComReal_routedParty`, `closeEval_multiHComReal_net`,
  `closeEval_multiHComReal_subNet`: closed single-step evaluation laws for `multiHComProtocol`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4 and Theorem 22 (via the
  fixed-arity `MultiSession.lean` framework).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### Per-party state, public transcript, and network interface -/

/-- Local private state of one party in `multiHComHybrid n cap`. -/
@[ext]
structure MultiHComPartyState (n : ℕ) : Type where
  /-- Write-once committed bits submitted by this party at slots `id < cap`. -/
  localBit : ℕ → Option Bool := fun _ => none
  /-- Linear combinations requested for opening by this party via `openLin`. -/
  openReq : List ℕ → Bool := fun _ => false
  /-- Whether this party has committed `localBit id` into all pairwise banks. -/
  dataCommitted : ℕ → Bool := fun _ => false
  /-- Whether this party has committed its mask bit for `(id, challenger, round)` to all peers. -/
  maskCommitted : ℕ × Fin n × ℕ → Bool := fun _ => false
  /-- Private random mask bit sampled for `(id, challenger, round)`. -/
  maskBit : ℕ × Fin n × ℕ → Bool := fun _ => false
  /-- Whether this party has opened `ids.map dataSlot` in all pairwise banks. -/
  openSent : List ℕ → Bool := fun _ => false
  /-- Whether this party (as receiver) has accepted `(sender, id)`. -/
  comDelivered : Fin n × ℕ → Bool := fun _ => false
  /-- Reconstructed linear-opening value accepted by this party from `(sender, ids)`. -/
  opened : Fin n × List ℕ → Option Bool := fun _ => none
  /-- Sticky per-sender abort flag observed by this party. -/
  aborted : Fin n → Bool := fun _ => false

/-- Public control and consistency-check broadcast transcript of `multiHComHybrid n cap`. -/
@[ext]
structure MultiHComPubState (n : ℕ) : Type where
  /-- Verifier confirmed both `.committed (dataSlot id)` and `.committed (maskSlot id k t)`. -/
  pubAckMask : VerKey n → Bool := fun _ => false
  /-- Write-once broadcast challenge `c` for consistency-check round `ck`. -/
  challenge : CheckKey n → Option Bool := fun _ => none
  /-- Write-once broadcast opening response `z` for consistency-check round `ck`. -/
  response : CheckKey n → Option Bool := fun _ => none
  /-- Verifier confirmed `H_{s, j}` delivered `.openedLin (checkIds ...) z`. -/
  pubVer : VerKey n → Bool := fun _ => false

/-- Record `pubAckMask vk := true` in `pub`. -/
def MultiHComPubState.setAckMask {n : ℕ} (pub : MultiHComPubState n) (vk : VerKey n) :
    MultiHComPubState n :=
  { pub with pubAckMask := Function.update pub.pubAckMask vk true }

/-- Latch `challenge ck := some ch` in `pub`. -/
def MultiHComPubState.setChallenge {n : ℕ} (pub : MultiHComPubState n) (ck : CheckKey n)
    (ch : Bool) : MultiHComPubState n :=
  { pub with challenge := Function.update pub.challenge ck (some ch) }

/-- Latch `response ck := some z` in `pub`. -/
def MultiHComPubState.setResponse {n : ℕ} (pub : MultiHComPubState n) (ck : CheckKey n)
    (z : Bool) : MultiHComPubState n :=
  { pub with response := Function.update pub.response ck (some z) }

/-- Record `pubVer vk := true` in `pub`. -/
def MultiHComPubState.setVer {n : ℕ} (pub : MultiHComPubState n) (vk : VerKey n) :
    MultiHComPubState n :=
  { pub with pubVer := Function.update pub.pubVer vk true }

/-- Combined state of `multiHComHybrid n cap`. -/
@[ext]
structure MultiHComHybridState (n : ℕ) : Type where
  /-- Per-party local states. -/
  party : Fin n → MultiHComPartyState n := fun _ => {}
  /-- Shared public broadcast/control transcript. -/
  pub : MultiHComPubState n := {}

/-- Update party `i`'s local state in `MultiHComHybridState`. -/
def MultiHComHybridState.updParty {n : ℕ} (st : MultiHComHybridState n) (i : Fin n)
    (p : MultiHComPartyState n) : MultiHComHybridState n :=
  { st with party := Function.update st.party i p }

/-- Pure local party-port transition of `multiHComHybrid n cap` for honest party `i`. -/
def MultiHComPartyState.onInput {n : ℕ} (c : ℕ) (i : Fin n) (x : MultiHComInput n)
    (p : MultiHComPartyState n) : Option (MultiHComOutput n) × MultiHComPartyState n :=
  match x with
  | .commit id b =>
    if id < c && (p.localBit id).isNone then
      (none, { p with localBit := Function.update p.localBit id (some b) })
    else (none, p)
  | .openLin ids =>
    if ids.all (fun id => (p.localBit id).isSome) then
      (none, { p with openReq := Function.update p.openReq ids true })
    else (none, p)
  | .queryCommit sender id =>
    if i ≠ sender then
      (if p.comDelivered (sender, id) then some (.committed sender id)
        else if p.aborted sender then some .aborted else none, p)
    else (none, p)
  | .queryOpen sender ids =>
    if i ≠ sender then
      (match p.opened (sender, ids) with
        | some v => some (.openedLin sender ids v)
        | none => if p.aborted sender then some .aborted else none, p)
    else (none, p)

/-- Outer network scheduling queries of `multiHComHybrid n cap`. -/
inductive MultiHComNetQ (n : ℕ) : Type
  | commitData (sender : Fin n) (id : ℕ)
  | commitMask (ck : CheckKey n)
  | ackMask (vk : VerKey n)
  | sampleChallenge (ck : CheckKey n) (corruptBit : Bool)
  | respondCheck (ck : CheckKey n) (corruptBit : Bool)
  | verifyCheck (vk : VerKey n)
  | deliverCommit (receiver sender : Fin n) (id : ℕ)
  | execOpen (sender : Fin n) (ids : List ℕ)
  | deliverOpen (receiver sender : Fin n) (ids : List ℕ)
  | abort (sender : Fin n)
  deriving DecidableEq, Repr

/-- Outer network replies of `multiHComHybrid n cap`: acknowledgement or public broadcast bit. -/
inductive MultiHComNetR : Type
  | ack
  | pubBit (b : Option Bool)
  deriving DecidableEq, Repr

/-- Subroutine party-port oracle spec of `multiHComHybrid n cap`. -/
abbrev MultiHComSubSpec (n : ℕ) :=
  multiPartySpec (pairCount n) n HComInput HComOutput

/-- Composed network-query type of `multiHComProtocol n cap`. -/
abbrev MultiHComCompNetQ (n : ℕ) : Type :=
  MultiNetQ (pairCount n) (MultiHComNetQ n) (RoutedNetQ n HComInput HCom2Backdoor)

/-- Composed network-reply type of `multiHComProtocol n cap`. -/
abbrev MultiHComCompNetR : Type :=
  MultiHComNetR ⊕ RoutedNetR HComOutput (Option HComOutput)

/-- Routed adversary-query type of `multiHComProtocol n cap` under `dummyAdversary`. -/
abbrev MultiHComRealQ (n : ℕ) : Type :=
  RoutedNetQ n (MultiHComInput n) (MultiHComCompNetQ n)

/-- Routed adversary-reply type of `multiHComProtocol n cap` under `dummyAdversary`. -/
abbrev MultiHComRealR (n : ℕ) : Type :=
  RoutedNetR (MultiHComOutput n) MultiHComCompNetR

/-! ### Public readiness predicates and helper combinators -/

/-- Whether a `CheckKey` is in bounds for `(κ, c)` with distinct `challenger ≠ sender`. -/
def CheckKey.valid {n : ℕ} (κ c : ℕ) (ck : CheckKey n) : Bool :=
  decide (ck.id < c) && decide (ck.challenger ≠ ck.sender) && decide (ck.round < κ + 1)

/-- Whether every peer `j ≠ ck.sender` has published `pubAckMask ⟨j, ck⟩ = true`. -/
def allAckMask {n : ℕ} (pub : MultiHComPubState n) (ck : CheckKey n) : Bool :=
  (List.finRange n).all fun j => if j = ck.sender then true else pub.pubAckMask ⟨j, ck⟩

/-- Whether every peer `j ≠ sender` has acknowledged and verified every `(k ≠ sender, t < κ + 1)`
consistency-check round for `(sender, id)`. -/
def canDeliverCommit {n : ℕ} (κ : ℕ) (pub : MultiHComPubState n) (sender : Fin n) (id : ℕ) :
    Bool :=
  (List.finRange n).all fun j =>
    if j = sender then true
    else (List.finRange n).all fun k =>
      if k = sender then true
      else (List.range (κ + 1)).all fun t =>
        let vk : VerKey n := ⟨j, ⟨sender, id, k, t⟩⟩
        pub.pubAckMask vk && pub.pubVer vk

/-- Set `aborted sender := true` on every honest party `i ∉ C`. -/
def setAbortAll {n : ℕ} (C : Finset (Fin n)) (sender : Fin n)
    (pt : Fin n → MultiHComPartyState n) : Fin n → MultiHComPartyState n :=
  fun i => if i ∈ C then pt i
    else { pt i with aborted := Function.update (pt i).aborted sender true }

/-- Extract the opened bit from a pairwise `fHCom2` `queryOpen` reply matching `ids`. -/
def extractPairOpened (ids : List ℕ) : Option HComOutput → Option Bool
  | some (.openedLin ids' b) => if ids' = ids then some b else none
  | _ => none

/-- Characterization of `allAckMask pub ck = true` across all peer verifiers `j ≠ ck.sender`. -/
theorem allAckMask_eq_true_iff {n : ℕ} (pub : MultiHComPubState n) (ck : CheckKey n) :
    allAckMask pub ck = true ↔ ∀ j : Fin n, j ≠ ck.sender → pub.pubAckMask ⟨j, ck⟩ = true := by
  simp only [allAckMask, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h j hne
    simpa [hne] using h j
  · intro h j
    by_cases hjs : j = ck.sender
    · simp [hjs]
    · simp [hjs, h j hjs]

/-- Characterization of `canDeliverCommit κ pub sender id = true` across all peer pairs and
check rounds `t < κ + 1`. -/
theorem canDeliverCommit_eq_true_iff {n : ℕ} (κ : ℕ) (pub : MultiHComPubState n) (sender : Fin n)
    (id : ℕ) :
    canDeliverCommit κ pub sender id = true ↔
      ∀ j : Fin n, j ≠ sender → ∀ k : Fin n, k ≠ sender → ∀ t < κ + 1,
        pub.pubAckMask ⟨j, ⟨sender, id, k, t⟩⟩ = true ∧
          pub.pubVer ⟨j, ⟨sender, id, k, t⟩⟩ = true := by
  simp only [canDeliverCommit, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h j hjs k hks t ht
    have hj := h j
    simp only [hjs, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at hj
    have hk := hj k
    simp only [hks, ↓reduceIte, List.all_eq_true, List.mem_range] at hk
    exact Bool.and_eq_true_iff.mp (hk t ht)
  · intro h j
    by_cases hjs : j = sender
    · simp [hjs]
    · simp only [hjs, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies]
      intro k
      by_cases hks : k = sender
      · simp [hks]
      · simp only [hks, ↓reduceIte, List.all_eq_true, List.mem_range]
        intro t ht
        exact Bool.and_eq_true_iff.mpr (h j hjs k hks t ht)

/-! ### Pairwise `fHCom2` subroutine family, hybrid protocol, and composed protocol -/

/-- Pairwise `fHCom2` subroutine family embedded onto each unordered pair `(pair0 e, pair1 e)`. -/
def multiHComPairSubs (n : ℕ) (cap : ℕ → ℕ) :
    Fin (pairCount n) → Protocol n HComInput HComOutput HCom2Backdoor (Option HComOutput) :=
  fun e =>
    (fHCom2 (multiHComPairCap n cap)).toProtocol.embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)

/-- Each pairwise `fHCom2` session has call budget `0`. -/
theorem multiHComPairSubs_polyBounded (n : ℕ) (cap : ℕ → ℕ) (e : Fin (pairCount n)) :
    (multiHComPairSubs n cap e).PolyBounded 0 :=
  (fHCom2_polyBounded (multiHComPairCap n cap)).embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)

/-- Issue input `x` as party `i` on the pairwise `fHCom2` session shared with `j ≠ i`. -/
def qPairSub {n : ℕ} (i j : Fin n) (hne : i ≠ j) (x : HComInput) :
    ProbOracleComp (MultiHComSubSpec n) (Option HComOutput) :=
  ProbOracleComp.query (spec := MultiHComSubSpec n) ⟨findPair i j hne, i, x⟩

/-- Issue input `x` as `sender` on every pairwise session `H_{sender, j}` (`j ≠ sender`). -/
def qAllPeers {n : ℕ} (sender : Fin n) (x : HComInput) :
    ProbOracleComp (MultiHComSubSpec n) Unit :=
  (List.finRange n).foldlM
    (fun _ j =>
      if h : j ≠ sender then do
        let _ ← qPairSub sender j h.symm x
        pure ()
      else pure ()) ()

/-- Outer-network handler of `multiHComHybrid n cap`. -/
def multiHComNetHandle {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : MultiHComNetQ n)
    (st : MultiHComHybridState n) :
    ProbOracleComp (MultiHComSubSpec n) (MultiHComNetR × MultiHComHybridState n) :=
  match q with
  | .commitData sender id =>
    let p := st.party sender
    if sender ∉ C && id < c && !p.dataCommitted id then
      match p.localBit id with
      | some b => do
        qAllPeers sender (.commit (multiHComDataSlot n κ id) b)
        pure (.ack, st.updParty sender
          { p with dataCommitted := Function.update p.dataCommitted id true })
      | none => pure (.ack, st)
    else pure (.ack, st)
  | .commitMask ck =>
    let p := st.party ck.sender
    let mk := (ck.id, ck.challenger, ck.round)
    if ck.sender ∉ C && ck.valid κ c && p.dataCommitted ck.id && !p.maskCommitted mk then do
      let r ← ProbOracleComp.sample unifBool
      qAllPeers ck.sender (.commit (multiHComMaskSlot κ ck.id ck.challenger ck.round) r)
      pure (.ack, st.updParty ck.sender
        { p with maskCommitted := Function.update p.maskCommitted mk true
                 maskBit := Function.update p.maskBit mk r })
    else pure (.ack, st)
  | .ackMask vk =>
    let ck := vk.check
    if hne : vk.verifier ≠ ck.sender then
      if ck.valid κ c && !st.pub.pubAckMask vk then
        if vk.verifier ∈ C then pure (.ack, { st with pub := st.pub.setAckMask vk })
        else do
          let ds := multiHComDataSlot n κ ck.id
          let ms := multiHComMaskSlot κ ck.id ck.challenger ck.round
          let r1 ← qPairSub vk.verifier ck.sender hne (.queryCommit ds)
          let r2 ← qPairSub vk.verifier ck.sender hne (.queryCommit ms)
          if r1 = some (.committed ds) && r2 = some (.committed ms) then
            pure (.ack, { st with pub := st.pub.setAckMask vk })
          else pure (.ack, st)
      else pure (.ack, st)
    else pure (.ack, st)
  | .sampleChallenge ck cCorrupt =>
    if ck.valid κ c && (st.pub.challenge ck).isNone && allAckMask st.pub ck then
      if ck.challenger ∈ C then
        pure (.pubBit (some cCorrupt), { st with pub := st.pub.setChallenge ck cCorrupt })
      else do
        let ch ← ProbOracleComp.sample unifBool
        pure (.pubBit (some ch), { st with pub := st.pub.setChallenge ck ch })
    else pure (.pubBit (st.pub.challenge ck), st)
  | .respondCheck ck zCorrupt =>
    if ck.valid κ c && (st.pub.response ck).isNone then
      match st.pub.challenge ck with
      | some ch =>
        if ck.sender ∈ C then
          pure (.pubBit (some zCorrupt), { st with pub := st.pub.setResponse ck zCorrupt })
        else
          let p := st.party ck.sender
          let mk := (ck.id, ck.challenger, ck.round)
          if p.dataCommitted ck.id && p.maskCommitted mk then do
            qAllPeers ck.sender (.openLin (multiHComCheckIds κ ck.id ck.challenger ck.round ch))
            let z := p.maskBit mk ^^ (ch && (p.localBit ck.id).getD false)
            pure (.pubBit (some z), { st with pub := st.pub.setResponse ck z })
          else pure (.pubBit none, st)
      | none => pure (.pubBit none, st)
    else pure (.pubBit (st.pub.response ck), st)
  | .verifyCheck vk =>
    let ck := vk.check
    if hne : vk.verifier ≠ ck.sender then
      if ck.valid κ c && !st.pub.pubVer vk then
        match st.pub.challenge ck, st.pub.response ck with
        | some ch, some z =>
          if vk.verifier ∈ C then pure (.ack, { st with pub := st.pub.setVer vk })
          else do
            let ids := multiHComCheckIds κ ck.id ck.challenger ck.round ch
            let r ← qPairSub vk.verifier ck.sender hne (.queryOpen ids)
            if r = some (.openedLin ids z) then
              pure (.ack, { st with pub := st.pub.setVer vk })
            else pure (.ack, st)
        | _, _ => pure (.ack, st)
      else pure (.ack, st)
    else pure (.ack, st)
  | .deliverCommit r sender id =>
    let p := st.party r
    if r ∉ C && r ≠ sender && id < c && !p.aborted sender && !p.comDelivered (sender, id) &&
        canDeliverCommit κ st.pub sender id then
      pure (.ack, st.updParty r
        { p with comDelivered := Function.update p.comDelivered (sender, id) true })
    else pure (.ack, st)
  | .execOpen sender ids =>
    let p := st.party sender
    if sender ∉ C && p.openReq ids && !p.openSent ids && ids.all p.dataCommitted then do
      qAllPeers sender (.openLin (ids.map (multiHComDataSlot n κ)))
      pure (.ack, st.updParty sender { p with openSent := Function.update p.openSent ids true })
    else pure (.ack, st)
  | .deliverOpen r sender ids =>
    if hne : r ≠ sender then
      let p := st.party r
      if r ∉ C && !p.aborted sender && (p.opened (sender, ids)).isNone &&
          ids.all (fun id => p.comDelivered (sender, id)) then do
        let mapped := ids.map (multiHComDataSlot n κ)
        let res ← qPairSub r sender hne (.queryOpen mapped)
        match extractPairOpened mapped res with
        | some v =>
          pure (.ack, st.updParty r
            { p with opened := Function.update p.opened (sender, ids) (some v) })
        | none => pure (.ack, st)
      else pure (.ack, st)
    else pure (.ack, st)
  | .abort sender =>
    pure (.ack, { st with party := setAbortAll C sender st.party })

/-- Multi-session hybrid protocol targeting `fMultiHCom n cap` from `pairCount n` pairwise `fHCom2`
subroutine sessions, using `MultiHComHybridState.pub` as an implicit non-equivocating authenticated
broadcast transcript and `setAbortAll` for unconditional synchronous abort. -/
def multiHComHybrid (n : ℕ) (cap : ℕ → ℕ) :
    MultiHybridProtocol (pairCount n) n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComNetQ n) MultiHComNetR HComInput HComOutput := fun κ C => {
  State := MultiHComHybridState n
  init := pure {}
  handle
    | .inl (i, x) => fun st =>
      if i ∈ C then pure (none, st)
      else
        let res := (st.party i).onInput (cap κ) i x
        pure (res.1, st.updParty i res.2)
    | .inr q => multiHComNetHandle κ (cap κ) C q }

/-- Composed `n`-party protocol running `multiHComHybrid n cap` over `pairCount n` pairwise
`fHCom2` sessions embedded via `Protocol.embedPair` (targeting `fMultiHCom n cap` under the
`MultiHComHybridState.pub` non-equivocating broadcast boundary). -/
def multiHComProtocol (n : ℕ) (cap : ℕ → ℕ) :
    Protocol n (MultiHComInput n) (MultiHComOutput n) (MultiHComCompNetQ n) MultiHComCompNetR :=
  composeFamily (multiHComHybrid n cap) (multiHComPairSubs n cap)

/-! ### Constant call-budget bounds -/

private theorem qb_qPairSub {n : ℕ} (i j : Fin n) (hne : i ≠ j) (x : HComInput) :
    OracleComp.IsQueryBounded (qPairSub i j hne x) 1 :=
  OracleComp.IsCostBounded.query (spec := probOracleSpec (MultiHComSubSpec n)) (cost := fun _ => 1)
    (Sum.inr ⟨findPair i j hne, i, x⟩)

private theorem qb_qAllPeers {n : ℕ} (sender : Fin n) (x : HComInput) :
    OracleComp.IsQueryBounded (qAllPeers sender x) n := by
  have hf : ∀ (_ : Unit) (j : Fin n), OracleComp.IsQueryBounded
      (if h : j ≠ sender then do let _ ← qPairSub sender j h.symm x; pure () else pure ()) 1 :=
    fun _ j => by
      split_ifs with h
      · exact (qb_qPairSub sender j h.symm x).bind_pure
      · exact .pure _ 1
  simpa only [qAllPeers, Nat.mul_one, List.length_finRange] using
    OracleComp.IsCostBounded.foldlM hf () (List.finRange n)

private theorem qb_allPeers_pure {n : ℕ} {α : Type} (sender : Fin n) (x : HComInput) (a : α) :
    OracleComp.IsQueryBounded (do qAllPeers sender x; pure a) (n + 2) :=
  (qb_qAllPeers sender x).bind_pure.mono (by omega)

private theorem qb_multiHComNetHandle {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (q : MultiHComNetQ n) (st : MultiHComHybridState n) :
    OracleComp.IsQueryBounded (multiHComNetHandle κ c C q st) (n + 2) := by
  cases q with
  | abort _ => exact .pure _ (n + 2)
  | deliverCommit _ _ _ =>
    dsimp only [multiHComNetHandle]
    split_ifs <;> exact .pure _ (n + 2)
  | commitData sender id =>
    dsimp only [multiHComNetHandle]
    split_ifs <;> try exact .pure _ (n + 2)
    cases (st.party sender).localBit id with
    | none => exact .pure _ (n + 2)
    | some _ => exact qb_allPeers_pure sender _ _
  | commitMask ck =>
    dsimp only [multiHComNetHandle]
    split_ifs <;> try exact .pure _ (n + 2)
    exact ((Machine.isQueryBounded_sample unifBool_isQueryBounded).bind (m := n) fun _ =>
      (qb_qAllPeers ck.sender _).bind_pure).mono (by omega)
  | ackMask vk =>
    dsimp only [multiHComNetHandle]
    split_ifs with hne <;> try exact .pure _ (n + 2)
    exact ((qb_qPairSub vk.verifier vk.check.sender hne _).bind (m := 1) fun _ =>
      ((qb_qPairSub vk.verifier vk.check.sender hne _).bind (m := 0) fun _ => by
        split_ifs <;> exact .pure _ 0).mono (by omega)).mono (by omega)
  | sampleChallenge _ _ =>
    dsimp only [multiHComNetHandle]
    split_ifs <;> try exact .pure _ (n + 2)
    exact (Machine.isQueryBounded_sample unifBool_isQueryBounded).bind_pure.mono (by omega)
  | respondCheck ck _ =>
    dsimp only [multiHComNetHandle]
    cases st.pub.challenge ck with
    | none => split_ifs <;> exact .pure _ (n + 2)
    | some _ =>
      dsimp only
      split_ifs <;> first | exact qb_allPeers_pure ck.sender _ _ | exact .pure _ (n + 2)
  | verifyCheck vk =>
    dsimp only [multiHComNetHandle]
    cases st.pub.challenge vk.check <;> cases st.pub.response vk.check
    all_goals dsimp only
    all_goals try (split_ifs <;> exact .pure _ (n + 2))
    split_ifs with hne <;> try exact .pure _ (n + 2)
    exact ((qb_qPairSub vk.verifier vk.check.sender hne _).bind (m := 0) fun _ => by
      split_ifs <;> exact .pure _ 0).mono (by omega)
  | execOpen sender _ =>
    dsimp only [multiHComNetHandle]
    split_ifs <;> first | exact qb_allPeers_pure sender _ _ | exact .pure _ (n + 2)
  | deliverOpen r sender _ =>
    dsimp only [multiHComNetHandle]
    split_ifs with hne <;> try exact .pure _ (n + 2)
    exact ((qb_qPairSub r sender hne _).bind (m := 0) fun res => by
      cases extractPairOpened _ res <;> exact .pure _ 0).mono (by omega)

/-- `multiHComHybrid n cap` makes at most `n + 2` calls per activation. -/
theorem multiHComHybrid_polyBounded (n : ℕ) (cap : ℕ → ℕ) :
    (multiHComHybrid n cap).PolyBounded (Polynomial.C (n + 2)) := fun κ C => by
  rw [Polynomial.eval_C]
  refine ⟨.pure _ (n + 2), fun q st => ?_⟩
  rcases q with ⟨i, x⟩ | q
  · dsimp only [multiHComHybrid, StateT.run]
    split_ifs <;> exact .pure _ (n + 2)
  · exact qb_multiHComNetHandle κ (cap κ) C q st

/-- `multiHComProtocol n cap` has constant polynomial call budget `Polynomial.C (n + 3)`. -/
theorem multiHComProtocol_polyBounded (n : ℕ) (cap : ℕ → ℕ) :
    (multiHComProtocol n cap).PolyBounded (Polynomial.C (n + 3)) := by
  have h := composeFamily_polyBounded (multiHComHybrid_polyBounded n cap)
    (multiHComPairSubs_polyBounded n cap)
  have hp :
      (Polynomial.C (n + 2) + 1) * (Polynomial.C (pairCount n) * 0 + 1) +
        Polynomial.C (pairCount n) * 0 = Polynomial.C (n + 3) := by
    rw [mul_zero, zero_add, mul_one, add_zero, show n + 3 = (n + 2) + 1 by omega]
    simp
  rwa [hp] at h

/-! ### Pure single-step semantics and closed evaluation laws -/

/-- State type of the pairwise `fHCom2` session router (`Fin (pairCount n) → HCom2State`). -/
abbrev MultiHComSubState (n : ℕ) : Type :=
  Fin (pairCount n) → HCom2State

/-- Real-world state of `corruptRouter C (multiHComProtocol n cap κ C)`. -/
abbrev MultiHComRealState (n : ℕ) : Type :=
  MultiHComHybridState n × MultiHComSubState n

/-- Apply sender `sender`'s input `x` to every pairwise session containing `sender`. -/
def applySenderAllPeers {n : ℕ} (sender : Fin n) (x : HComInput) (hm : MultiHComSubState n) :
    MultiHComSubState n :=
  fun e =>
    match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender with
    | some role => ((hm e).stepInput role x).2
    | none => hm e

/-- Read party `i`'s reply to receiver query `x` on the pairwise session shared with `j ≠ i`. -/
def pairSubQueryReply {n : ℕ} (hm : MultiHComSubState n) (i j : Fin n) (hne : i ≠ j)
    (x : HComInput) : Option HComOutput :=
  ((hm (findPair i j hne)).stepInput (pairRoleOf i j) x).1

private theorem closeEval_runFrom_qPairSub {n : ℕ} {α : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) {i j : Fin n} (hne : i ≠ j) (hi : i ∉ C) (x : HComInput)
    (hm : MultiHComSubState n)
    (cont : Option HComOutput → ProbOracleComp (MultiHComSubSpec n) α) :
    Machine.closeEval ((sessionRouter C fun e' => multiHComPairSubs n cap e' κ C).runFrom
        (liftMultiParty (qPairSub i j hne x >>= cont)) hm) =
      Machine.closeEval ((sessionRouter C fun e' => multiHComPairSubs n cap e' κ C).runFrom
        (liftMultiParty (cont ((hm (findPair i j hne)).stepInput (pairRoleOf i j) x).1))
        (Function.update hm (findPair i j hne)
          ((hm (findPair i j hne)).stepInput (pairRoleOf i j) x).2)) := by
  refine closeEval_runFrom_sessionRouter_liftMultiParty_query_pure C
    (fun e' => multiHComPairSubs n cap e' κ C) ⟨findPair i j hne, i, x⟩ hm _ _ cont ?_
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  dsimp only [corruptRouter]
  simp only [multiHComPairSubs, Protocol.embedPair, IdealFunctionality.toProtocol, fHCom2,
    pairIndex_findPair_self hne, StateT.run]
  uc_norm

private theorem closeEval_runFrom_qPairSub_readOnly {n : ℕ} {α : Type}
    (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n)) {i j : Fin n} (hne : i ≠ j) (hi : i ∉ C)
    (x : HComInput) (hm : MultiHComSubState n)
    (hpres : ((hm (findPair i j hne)).stepInput (pairRoleOf i j) x).2 = hm (findPair i j hne))
    (cont : Option HComOutput → ProbOracleComp (MultiHComSubSpec n) α) :
    Machine.closeEval ((sessionRouter C fun e' => multiHComPairSubs n cap e' κ C).runFrom
        (liftMultiParty (qPairSub i j hne x >>= cont)) hm) =
      Machine.closeEval ((sessionRouter C fun e' => multiHComPairSubs n cap e' κ C).runFrom
        (liftMultiParty (cont (pairSubQueryReply hm i j hne x))) hm) := by
  have h := closeEval_runFrom_qPairSub cap κ C hne hi x hm cont
  have hupd : Function.update hm (findPair i j hne)
      ((hm (findPair i j hne)).stepInput (pairRoleOf i j) x).2 = hm := by
    rw [hpres, Function.update_eq_self]
  exact h.trans (congrArg (fun hm' =>
    Machine.closeEval ((sessionRouter C fun e' => multiHComPairSubs n cap e' κ C).runFrom
      (liftMultiParty (cont (pairSubQueryReply hm i j hne x))) hm')) hupd)

private theorem foldlM_qAllPeers_eval {n : ℕ} {α : Type} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    {sender : Fin n} (hs : sender ∉ C) (x : HComInput) (xs : List (Fin n)) (hnodup : xs.Nodup)
    (hm : MultiHComSubState n)
    (cont : Unit → ProbOracleComp (MultiHComSubSpec n) α) :
    Machine.closeEval ((sessionRouter C fun e' => multiHComPairSubs n cap e' κ C).runFrom
        (liftMultiParty (xs.foldlM (fun _ j =>
          if h : j ≠ sender then do let _ ← qPairSub sender j h.symm x; pure () else pure ()) ()
          >>= cont)) hm) =
      Machine.closeEval ((sessionRouter C fun e' => multiHComPairSubs n cap e' κ C).runFrom
        (liftMultiParty (cont ()))
        (fun e =>
          match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender with
          | some role =>
            if pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) (1 - role) ∈ xs then
              ((hm e).stepInput role x).2
            else hm e
          | none => hm e)) := by
  induction xs generalizing hm with
  | nil =>
    simp only [List.foldlM_nil, pure_bind, List.not_mem_nil, ↓reduceIte]
    congr 2
    funext e
    cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender <;> rfl
  | cons j rest ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.foldlM_cons, bind_assoc]
    by_cases hjs : j = sender
    · subst hjs
      simp only [ne_eq, not_true_eq_false, ↓reduceDIte, pure_bind]
      rw [ih hnodup.2 hm]
      congr 2
      funext e
      cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) j with
      | none => rfl
      | some role =>
        have hne : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) (1 - role) ≠ j := fun heq => by
          rw [← pairEmb_of_pairIndex_eq_some hpi] at heq
          fin_cases role <;> exact absurd heq (by simp [pair0_ne_pair1 e, (pair0_ne_pair1 e).symm])
        simp only [List.mem_cons, hne, false_or]
    · rw [dite_eq_left hjs, bind_assoc]
      refine (closeEval_runFrom_qPairSub cap κ C (Ne.symm hjs) hs x hm _).trans ?_
      simp only [pure_bind]
      refine (ih hnodup.2 _).trans ?_
      congr 2
      funext e
      cases hpi : pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender with
      | none =>
        have hne_e : e ≠ findPair sender j (Ne.symm hjs) := fun heq => by
          subst heq
          rw [pairIndex_findPair_self (Ne.symm hjs)] at hpi
          cases hpi
        exact Function.update_of_ne hne_e _ hm
      | some role =>
        by_cases he : e = findPair sender j (Ne.symm hjs)
        · subst he
          rw [pairIndex_findPair_self (Ne.symm hjs)] at hpi
          obtain rfl := Option.some.inj hpi.symm
          simp only [pairEmb_findPair_other (Ne.symm hjs), List.mem_cons, true_or, ↓reduceIte,
            hnodup.1]
          exact Function.update_self _ _ hm
        · have hne' : pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) (1 - role) ≠ j := fun heq =>
            let ⟨_, hf, _⟩ := findPair_of_pairEmb e role
            he (by simpa only [pairEmb_of_pairIndex_eq_some hpi, heq] using hf :
              findPair sender j (Ne.symm hjs) = e).symm
          simp only [List.mem_cons, hne', false_or]
          exact congrArg
            (fun v => if pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) (1 - role) ∈ rest
              then (v.stepInput role x).2 else v)
            (Function.update_of_ne he _ hm)

private theorem closeEval_runFrom_qAllPeers {n : ℕ} {α : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) {sender : Fin n} (hs : sender ∉ C) (x : HComInput)
    (hm : MultiHComSubState n) (cont : Unit → ProbOracleComp (MultiHComSubSpec n) α) :
    Machine.closeEval ((sessionRouter C fun e' => multiHComPairSubs n cap e' κ C).runFrom
        (liftMultiParty (qAllPeers sender x >>= cont)) hm) =
      Machine.closeEval ((sessionRouter C fun e' => multiHComPairSubs n cap e' κ C).runFrom
        (liftMultiParty (cont ())) (applySenderAllPeers sender x hm)) := by
  rw [qAllPeers, foldlM_qAllPeers_eval cap κ C hs x (List.finRange n) (List.nodup_finRange n) hm]
  congr 2
  funext e
  dsimp only [applySenderAllPeers]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender <;>
    simp only [List.mem_finRange, ↓reduceIte] <;> rfl

/-- Pure single-step probabilistic semantics of `MultiHComNetQ` on `(st, hm)`. -/
noncomputable def multiHComRealNetStep {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (q : MultiHComNetQ n)
    (st : MultiHComHybridState n) (hm : MultiHComSubState n) :
    PMF (MultiHComNetR × MultiHComRealState n) :=
  match q with
  | .commitData sender id =>
    let p := st.party sender
    if sender ∉ C && id < c && !p.dataCommitted id then
      match p.localBit id with
      | some b =>
        PMF.pure (.ack, (st.updParty sender
          { p with dataCommitted := Function.update p.dataCommitted id true },
          applySenderAllPeers sender (.commit (multiHComDataSlot n κ id) b) hm))
      | none => PMF.pure (.ack, (st, hm))
    else PMF.pure (.ack, (st, hm))
  | .commitMask ck =>
    let p := st.party ck.sender
    let mk := (ck.id, ck.challenger, ck.round)
    if ck.sender ∉ C && ck.valid κ c && p.dataCommitted ck.id && !p.maskCommitted mk then
      unifBool.eval.map fun r =>
        (.ack, (st.updParty ck.sender
          { p with maskCommitted := Function.update p.maskCommitted mk true
                   maskBit := Function.update p.maskBit mk r },
          applySenderAllPeers ck.sender
            (.commit (multiHComMaskSlot κ ck.id ck.challenger ck.round) r) hm))
    else PMF.pure (.ack, (st, hm))
  | .ackMask vk =>
    let ck := vk.check
    if hne : vk.verifier ≠ ck.sender then
      if ck.valid κ c && !st.pub.pubAckMask vk then
        if vk.verifier ∈ C then PMF.pure (.ack, ({ st with pub := st.pub.setAckMask vk }, hm))
        else
          let ds := multiHComDataSlot n κ ck.id
          let ms := multiHComMaskSlot κ ck.id ck.challenger ck.round
          if pairSubQueryReply hm vk.verifier ck.sender hne (.queryCommit ds) =
              some (.committed ds) &&
            pairSubQueryReply hm vk.verifier ck.sender hne (.queryCommit ms) =
              some (.committed ms) then
            PMF.pure (.ack, ({ st with pub := st.pub.setAckMask vk }, hm))
          else PMF.pure (.ack, (st, hm))
      else PMF.pure (.ack, (st, hm))
    else PMF.pure (.ack, (st, hm))
  | .sampleChallenge ck cCorrupt =>
    if ck.valid κ c && (st.pub.challenge ck).isNone && allAckMask st.pub ck then
      if ck.challenger ∈ C then
        PMF.pure (.pubBit (some cCorrupt), ({ st with pub := st.pub.setChallenge ck cCorrupt }, hm))
      else
        unifBool.eval.map fun ch =>
          (.pubBit (some ch), ({ st with pub := st.pub.setChallenge ck ch }, hm))
    else PMF.pure (.pubBit (st.pub.challenge ck), (st, hm))
  | .respondCheck ck zCorrupt =>
    if ck.valid κ c && (st.pub.response ck).isNone then
      match st.pub.challenge ck with
      | some ch =>
        if ck.sender ∈ C then
          PMF.pure (.pubBit (some zCorrupt),
            ({ st with pub := st.pub.setResponse ck zCorrupt }, hm))
        else
          let p := st.party ck.sender
          let mk := (ck.id, ck.challenger, ck.round)
          if p.dataCommitted ck.id && p.maskCommitted mk then
            let z := p.maskBit mk ^^ (ch && (p.localBit ck.id).getD false)
            PMF.pure (.pubBit (some z), ({ st with pub := st.pub.setResponse ck z },
              applySenderAllPeers ck.sender
                (.openLin (multiHComCheckIds κ ck.id ck.challenger ck.round ch)) hm))
          else PMF.pure (.pubBit none, (st, hm))
      | none => PMF.pure (.pubBit none, (st, hm))
    else PMF.pure (.pubBit (st.pub.response ck), (st, hm))
  | .verifyCheck vk =>
    let ck := vk.check
    if hne : vk.verifier ≠ ck.sender then
      if ck.valid κ c && !st.pub.pubVer vk then
        match st.pub.challenge ck, st.pub.response ck with
        | some ch, some z =>
          if vk.verifier ∈ C then PMF.pure (.ack, ({ st with pub := st.pub.setVer vk }, hm))
          else
            let ids := multiHComCheckIds κ ck.id ck.challenger ck.round ch
            if pairSubQueryReply hm vk.verifier ck.sender hne (.queryOpen ids) =
                some (.openedLin ids z) then
              PMF.pure (.ack, ({ st with pub := st.pub.setVer vk }, hm))
            else PMF.pure (.ack, (st, hm))
        | _, _ => PMF.pure (.ack, (st, hm))
      else PMF.pure (.ack, (st, hm))
    else PMF.pure (.ack, (st, hm))
  | .deliverCommit r sender id =>
    let p := st.party r
    if r ∉ C && r ≠ sender && id < c && !p.aborted sender && !p.comDelivered (sender, id) &&
        canDeliverCommit κ st.pub sender id then
      PMF.pure (.ack, (st.updParty r
        { p with comDelivered := Function.update p.comDelivered (sender, id) true }, hm))
    else PMF.pure (.ack, (st, hm))
  | .execOpen sender ids =>
    let p := st.party sender
    if sender ∉ C && p.openReq ids && !p.openSent ids && ids.all p.dataCommitted then
      PMF.pure (.ack,
        (st.updParty sender { p with openSent := Function.update p.openSent ids true },
          applySenderAllPeers sender (.openLin (ids.map (multiHComDataSlot n κ))) hm))
    else PMF.pure (.ack, (st, hm))
  | .deliverOpen r sender ids =>
    if hne : r ≠ sender then
      let p := st.party r
      if r ∉ C && !p.aborted sender && (p.opened (sender, ids)).isNone &&
          ids.all (fun id => p.comDelivered (sender, id)) then
        let mapped := ids.map (multiHComDataSlot n κ)
        match extractPairOpened mapped (pairSubQueryReply hm r sender hne (.queryOpen mapped)) with
        | some v =>
          PMF.pure (.ack, (st.updParty r
            { p with opened := Function.update p.opened (sender, ids) (some v) }, hm))
        | none => PMF.pure (.ack, (st, hm))
      else PMF.pure (.ack, (st, hm))
    else PMF.pure (.ack, (st, hm))
  | .abort sender =>
    PMF.pure (.ack, ({ st with party := setAbortAll C sender st.party }, hm))

/-- Pure routed step of one embedded pairwise `fHCom2` session `e`, defined via `routedPure`. -/
def stepPairSubRouted {n : ℕ} (C : Finset (Fin n)) (e : Fin (pairCount n))
    (subQ : RoutedNetQ n HComInput HCom2Backdoor) (s : HCom2State) :
    RoutedNetR HComOutput (Option HComOutput) × HCom2State :=
  routedPure C
    (fun i x st =>
      match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
      | some role => st.stepInput role x
      | none => (none, st))
    (fun bq st => st.stepBackdoor bq) subQ s

private theorem closeEval_runFrom_liftMultiParty_pure {n : ℕ} {α : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (a : α) (hm : MultiHComSubState n) :
    Machine.closeEval ((sessionRouter C fun e' => multiHComPairSubs n cap e' κ C).runFrom
        (liftMultiParty (pure a)) hm) =
      PMF.pure (a, hm) := by
  rw [liftMultiParty_pure]
  uc_norm

private theorem closeEval_netRun_sample_bind {n : ℕ} {α β : Type} (cap : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin n)) (p : ProbComp α) (k : α → ProbOracleComp (MultiHComSubSpec n) β)
    (hm : MultiHComSubState n) :
    Machine.closeEval ((sessionRouter C fun e' => multiHComPairSubs n cap e' κ C).runFrom
        (liftMultiParty (ProbOracleComp.sample p >>= k)) hm) =
      p.eval.bind fun x =>
        Machine.closeEval ((sessionRouter C fun e' => multiHComPairSubs n cap e' κ C).runFrom
          (liftMultiParty (k x)) hm) :=
  closeEval_runFrom_liftMultiParty_sample_bind
    (sessionRouter C fun e' => multiHComPairSubs n cap e' κ C) p k hm

private theorem closeEval_netRun_pure {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (r : MultiHComNetR) (st : MultiHComHybridState n) (hm : MultiHComSubState n) :
    Machine.closeEval ((sessionRouter C fun e' => multiHComPairSubs n cap e' κ C).runFrom
        (liftMultiParty (pure (r, st))) hm) =
      (PMF.pure (r, (st, hm))).map fun p => ((p.1, p.2.1), p.2.2) := by
  rw [closeEval_runFrom_liftMultiParty_pure, PMF.pure_map]

private theorem closeEval_multiHComProtocol_inl {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : MultiHComInput n) (st : MultiHComHybridState n) (hm : MultiHComSubState n) :
    Machine.closeEval (((multiHComProtocol n cap κ C).handle (.inl (i, x))).run (st, hm)) =
      if i ∈ C then PMF.pure (none, (st, hm))
      else
        let res := (st.party i).onInput (cap κ) i x
        PMF.pure (res.1, (st.updParty i res.2, hm)) := by
  refine (Machine.closeEval_comp_handle (multiHybridWrap (multiHComHybrid n cap κ C))
    (sessionRouter C fun e' => multiHComPairSubs n cap e' κ C) (Sum.inl (i, x)) st hm).trans ?_
  refine (congrArg (PMF.map _) (congrArg Machine.closeEval (congrArg
    (fun p => (sessionRouter C fun e' => multiHComPairSubs n cap e' κ C).runFrom p hm)
    (multiHybridWrap_handle_inl (multiHComHybrid n cap κ C) (i, x) st)))).trans ?_
  dsimp only [multiHComHybrid, StateT.run]
  by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte]
  · exact (congrArg (PMF.map _) (closeEval_runFrom_liftMultiParty_pure cap κ C _ hm)).trans
      (PMF.pure_map _ _)
  · exact (congrArg (PMF.map _) (closeEval_runFrom_liftMultiParty_pure cap κ C _ hm)).trans
      (PMF.pure_map _ _)

/-- Closed single-step evaluation of `multiHComProtocol` on a party-port input. -/
theorem closeEval_multiHComReal_party {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : MultiHComInput n) (st : MultiHComHybridState n) (hm : MultiHComSubState n) :
    Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
        (.inl (i, x))).run (st, hm)) =
      if i ∈ C then PMF.pure (none, (st, hm))
      else
        let res := (st.party i).onInput (cap κ) i x
        PMF.pure (res.1, (st.updParty i res.2, hm)) := by
  by_cases hi : i ∈ C
  · simp only [hi, ↓reduceIte, corruptRouter]
    exact Machine.closeEval_pure (none, (st, hm))
  · simp only [corruptRouter, hi, ↓reduceIte]
    exact (closeEval_multiHComProtocol_inl cap κ C i x st hm).trans (ite_eq_right hi)

/-- Closed single-step evaluation of `multiHComProtocol` on an adversary-routed party input. -/
theorem closeEval_multiHComReal_routedParty {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (i : Fin n) (x : MultiHComInput n) (st : MultiHComHybridState n) (hm : MultiHComSubState n) :
    Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
        (.inr (.inl (i, x)))).run (st, hm)) =
      PMF.pure (.inl none, (st, hm)) := by
  by_cases hi : i ∈ C
  · refine (closeEval_corruptRouter_inr_inl_mem C (multiHComProtocol n cap κ C) hi x
      (st, hm)).trans ?_
    exact (congrArg (PMF.map _) ((closeEval_multiHComProtocol_inl cap κ C i x st hm).trans
      (ite_eq_left hi))).trans (PMF.pure_map _ _)
  · exact closeEval_corruptRouter_inr_inl_notMem C (multiHComProtocol n cap κ C) hi _ _

private theorem closeEval_netRun_eq {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : MultiHComNetQ n) (st : MultiHComHybridState n) (hm : MultiHComSubState n) :
    Machine.closeEval ((sessionRouter C fun e' => multiHComPairSubs n cap e' κ C).runFrom
        (liftMultiParty (multiHComNetHandle κ (cap κ) C q st)) hm) =
      (multiHComRealNetStep κ (cap κ) C q st hm).map fun p => ((p.1, p.2.1), p.2.2) := by
  have hp := closeEval_netRun_pure cap κ C
  cases q <;> dsimp only [multiHComNetHandle, multiHComRealNetStep]
  · split_ifs with h <;> try exact hp _ _ _
    cases (st.party _).localBit _
    · exact hp _ _ _
    · rw [closeEval_runFrom_qAllPeers cap κ C (by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact h.1.1)]
      exact hp _ _ _
  · split_ifs with h <;> try exact hp _ _ _
    rw [closeEval_netRun_sample_bind, PMF.map_comp]
    refine congrArg (unifBool.eval.bind ·) (funext fun _ => ?_)
    rw [closeEval_runFrom_qAllPeers cap κ C (by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1)]
    exact closeEval_runFrom_liftMultiParty_pure cap κ C _ _
  · rename_i vk
    by_cases hne : vk.verifier ≠ vk.check.sender
    · rw [dite_eq_left hne, dite_eq_left hne]
      by_cases hv : (vk.check.valid κ (cap κ) && !st.pub.pubAckMask vk) = true <;>
        simp only [hv, Bool.false_eq_true, ↓reduceIte] <;> try exact hp _ _ _
      by_cases hj : vk.verifier ∈ C <;> simp only [hj, ↓reduceIte] <;> try exact hp _ _ _
      rw [closeEval_runFrom_qPairSub_readOnly cap κ C hne hj _ hm rfl,
        closeEval_runFrom_qPairSub_readOnly cap κ C hne hj _ hm rfl]
      split_ifs <;> exact hp _ _ _
    · rw [dite_eq_right hne, dite_eq_right hne]
      exact hp _ _ _
  · split_ifs <;> try exact hp _ _ _
    rw [closeEval_netRun_sample_bind, PMF.map_comp]
    exact congrArg (unifBool.eval.bind ·) (funext fun _ =>
      closeEval_runFrom_liftMultiParty_pure cap κ C _ hm)
  · cases st.pub.challenge _ <;> dsimp only
    · split_ifs <;> exact hp _ _ _
    · split_ifs with _ hs <;> try exact hp _ _ _
      rw [closeEval_runFrom_qAllPeers cap κ C hs]
      exact hp _ _ _
  · rename_i vk
    cases st.pub.challenge vk.check <;> cases st.pub.response vk.check <;>
      dsimp only <;> try (split_ifs <;> exact hp _ _ _)
    by_cases hne : vk.verifier ≠ vk.check.sender
    · rw [dite_eq_left hne, dite_eq_left hne]
      by_cases hv : (vk.check.valid κ (cap κ) && !st.pub.pubVer vk) = true <;>
        simp only [hv, Bool.false_eq_true, ↓reduceIte] <;> try exact hp _ _ _
      by_cases hj : vk.verifier ∈ C <;> simp only [hj, ↓reduceIte] <;> try exact hp _ _ _
      rw [closeEval_runFrom_qPairSub_readOnly cap κ C hne hj _ hm rfl]
      split_ifs <;> exact hp _ _ _
    · rw [dite_eq_right hne, dite_eq_right hne]
      exact hp _ _ _
  · split_ifs <;> exact hp _ _ _
  · split_ifs with h <;> try exact hp _ _ _
    rw [closeEval_runFrom_qAllPeers cap κ C (by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1)]
    exact hp _ _ _
  · split_ifs with hne h <;> try exact hp _ _ _
    rw [closeEval_runFrom_qPairSub_readOnly cap κ C hne (by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.1.1.1) _ hm rfl]
    cases extractPairOpened _ _ <;> exact hp _ _ _
  · exact hp _ _ _

/-- Closed single-step evaluation of `multiHComProtocol` on an outer scheduling query. -/
theorem closeEval_multiHComReal_net {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (q : MultiHComNetQ n) (st : MultiHComHybridState n) (hm : MultiHComSubState n) :
    Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
        (.inr (.inr (.outer q)))).run (st, hm)) =
      (multiHComRealNetStep κ (cap κ) C q st hm).map fun p => (.inr (.inl p.1), p.2) := by
  have h1 :
      Machine.closeEval (((multiHComProtocol n cap κ C).handle (.inr (.outer q))).run (st, hm)) =
        (multiHComRealNetStep κ (cap κ) C q st hm).map fun p => (Sum.inl p.1, p.2) := by
    let sr := sessionRouter C fun e' => multiHComPairSubs n cap e' κ C
    refine (Machine.closeEval_comp_handle (multiHybridWrap (multiHComHybrid n cap κ C))
      sr (.inr (.outer q)) st hm).trans ?_
    refine (congrArg (PMF.map _) (congrArg Machine.closeEval (congrArg (fun p => sr.runFrom p hm)
      (multiHybridWrap_handle_inr_outer (multiHComHybrid n cap κ C) q st)))).trans ?_
    refine (congrArg (PMF.map _) ((congrArg Machine.closeEval (Machine.runFrom_map sr
      (fun p => (Sum.inl p.1, p.2))
      (liftMultiParty (((multiHComHybrid n cap κ C).handle (.inr q)).run st)) hm)).trans
      ((Machine.closeEval_map _ _).trans (congrArg (PMF.map _) (by
        dsimp only [multiHComHybrid, StateT.run]
        exact closeEval_netRun_eq cap κ C q st hm))))).trans ?_
    exact (PMF.map_comp _ _ _).trans (PMF.map_comp _ _ _)
  exact (closeEval_corruptRouter_inr_inr C (multiHComProtocol n cap κ C) (.outer q)
    (st, hm)).trans ((congrArg (PMF.map _) h1).trans (PMF.map_comp _ _ _))

/-- Closed single-step evaluation of `multiHComProtocol` on a direct pairwise `fHCom2` query. -/
theorem closeEval_multiHComReal_subNet {n : ℕ} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (subQ : RoutedNetQ n HComInput HCom2Backdoor)
    (st : MultiHComHybridState n) (hm : MultiHComSubState n) :
    Machine.closeEval (((corruptRouter C (multiHComProtocol n cap κ C)).handle
        (.inr (.inr (.sub e subQ)))).run (st, hm)) =
      let res := stepPairSubRouted C e subQ (hm e)
      PMF.pure (.inr (.inr res.1), (st, Function.update hm e res.2)) := by
  have hsub :
      Machine.closeEval (((corruptRouter C (multiHComPairSubs n cap e κ C)).handle
        (.inr subQ)).run (hm e)) = PMF.pure (stepPairSubRouted C e subQ (hm e)) := by
    have hpe : multiHComPairSubs n cap e =
        ((fHCom2 (multiHComPairCap n cap)).embedPair (pair0 e) (pair1 e)
          (pair0_ne_pair1 e)).toProtocol :=
      (IdealFunctionality.toProtocol_embedPair (pair0 e) (pair1 e) (pair0_ne_pair1 e)
        (fHCom2 (multiHComPairCap n cap))).symm
    have hswap (P : Protocol n HComInput HComOutput HCom2Backdoor (Option HComOutput))
        (hP : P = ((fHCom2 (multiHComPairCap n cap)).embedPair (pair0 e) (pair1 e)
          (pair0_ne_pair1 e)).toProtocol) :
        ∀ (s : (P κ C).State) (hS : (P κ C).State = HCom2State),
          Machine.closeEval (((corruptRouter C (P κ C)).handle (.inr subQ)).run s) =
            PMF.pure (let r := stepPairSubRouted C e subQ (cast hS s);
              (r.1, cast hS.symm r.2)) := by
      subst hP
      intro s hS
      have h0 := ((fHCom2 (multiHComPairCap n cap)).embedPair (pair0 e) (pair1 e)
        (pair0_ne_pair1 e)).corruptRouter_handle_inr_run_pure κ C
          (onIn := fun i x st =>
            match pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i with
            | some role => st.stepInput role x
            | none => (none, st))
          (onBack := fun bq st => st.stepBackdoor bq)
          (fun i x s => by
            dsimp only [IdealFunctionality.embedPair, fHCom2]
            cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i <;> rfl)
          (fun _ _ => rfl) subQ s
      refine (congrArg Machine.closeEval h0).trans ((Machine.closeEval_pure _).trans ?_)
      congr 1
    exact hswap _ hpe (hm e) rfl
  have h1 :
      Machine.closeEval (((multiHComProtocol n cap κ C).handle
          (.inr (.sub e subQ))).run (st, hm)) =
        let res := stepPairSubRouted C e subQ (hm e)
        PMF.pure (.inr res.1, (st, Function.update hm e res.2)) := by
    let sr := sessionRouter C fun e' => multiHComPairSubs n cap e' κ C
    refine (Machine.closeEval_comp_handle (multiHybridWrap (multiHComHybrid n cap κ C))
      sr (.inr (.sub e subQ)) st hm).trans ?_
    refine (congrArg (PMF.map _) (congrArg Machine.closeEval (congrArg (fun p => sr.runFrom p hm)
      (multiHybridWrap_handle_inr_sub (multiHComHybrid n cap κ C) e subQ st)))).trans ?_
    refine (congrArg (PMF.map _) ((congrArg Machine.closeEval (Machine.runFrom_map sr
      (fun a => (Sum.inr a, st))
      (ProbOracleComp.query (spec := hetSessionSpec (m := pairCount n) n (fun _ => HComInput)
        (fun _ => HComOutput) (fun _ => RoutedNetQ n HComInput HCom2Backdoor)
        (fun _ => RoutedNetR HComOutput (Option HComOutput))) ⟨e, Sum.inr subQ⟩) hm)).trans
      ((Machine.closeEval_map _ _).trans (congrArg (PMF.map _)
        ((congrArg Machine.closeEval
          (Machine.runFrom_query sr (Sigma.mk e (Sum.inr subQ)) hm)).trans
        ((congrArg Machine.closeEval (SSP.parFinDep_handle
          (fun e' => corruptRouter C (multiHComPairSubs n cap e' κ C))
          e (Sum.inr subQ) hm)).trans
        ((Machine.closeEval_map _ _).trans
          ((congrArg (PMF.map _) hsub).trans (PMF.pure_map _ _))))))))).trans ?_
    exact (congrArg (PMF.map _) (PMF.pure_map _ _)).trans (PMF.pure_map _ _)
  exact (closeEval_corruptRouter_inr_inr C (multiHComProtocol n cap κ C)
    (.sub e subQ) (st, hm)).trans ((congrArg (PMF.map _) h1).trans (PMF.pure_map _ _))

end Cslib.Crypto.Protocols.UC

end
