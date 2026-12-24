/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Finset.UniqueElem
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Function.Basic

/-!
# PBFT Model, Certificates, `NEW-VIEW` Selection, and Transition System

Operational definitions for the **ideal-authentication, checkpoint-free intermediate step** toward
Practical Byzantine Fault Tolerance (`PBFT`, [CastroLiskov1999], §§4.2, 4.4, 4.5, pp. 3–7; extended
journal version [CastroLiskov2002]), as part of `#7506` (`#3261`).

Safety proofs live in `CslibFrontier.Computability.Distributed.ByzantineQuorum.PBFT.Safety`, and
synchronized 3-phase liveness together with the `Fin 3` (`|P| = 3 * f`) split-brain counterexample
live in `CslibFrontier.Computability.Distributed.ByzantineQuorum.PBFT.Liveness`.

## Main definitions

* `Cslib.Distributed.ByzantineQuorum.pbftQuorumSize`: Byzantine quorum threshold `|P| - f`
  floored at `f + 1` (`max (|P| - f) (f + 1)`).
* `Cslib.Distributed.ByzantineQuorum.IsPBFTQuorum`: subtraction-free PBFT quorum predicate
  (`2 * f < |P| ∧ |P| ≤ f + |Q|`).
* `Cslib.Distributed.ByzantineQuorum.SlotEntry`: `(view, slot, val)` record for accepted proposals
  and local commits.
* `Cslib.Distributed.ByzantineQuorum.PreparedCert`,
  `Cslib.Distributed.ByzantineQuorum.PreparedCert.voters`,
  `Cslib.Distributed.ByzantineQuorum.PreparedCert.ValidIn`: PBFT prepared certificate (`PrePrepare`
  from `primary view` plus matching backup `Prepare`s forming a valid PBFT quorum via
  `IsPBFTQuorum`).
* `Cslib.Distributed.ByzantineQuorum.ViewChangeMsg`,
  `Cslib.Distributed.ByzantineQuorum.SlotProposal`,
  `Cslib.Distributed.ByzantineQuorum.PBFTMsg`,
  `Cslib.Distributed.ByzantineQuorum.PBFTMsg.signer`: PBFT protocol messages (`prePrepare`,
  `prepare`, `commit`, `viewChange`, `newView`) and their authenticated signers.
* `Cslib.Distributed.ByzantineQuorum.computeSlotVal`,
  `Cslib.Distributed.ByzantineQuorum.computeOset`,
  `Cslib.Distributed.ByzantineQuorum.ViewChangeMsg.ValidIn`,
  `Cslib.Distributed.ByzantineQuorum.NewViewValidIn`: deterministic `NEW-VIEW` `Oset` selection
  (highest-view prepared value per slot up to `max-s`, or `none`/`null` if unprepared) and validity
  predicates.
* `Cslib.Distributed.ByzantineQuorum.ReplicaState`,
  `Cslib.Distributed.ByzantineQuorum.PBFTState`,
  `Cslib.Distributed.ByzantineQuorum.PBFTAction`,
  `Cslib.Distributed.ByzantineQuorum.initPBFTState`,
  `Cslib.Distributed.ByzantineQuorum.pbftStep`,
  `Cslib.Distributed.ByzantineQuorum.PBFTReachable`: ghost-free replica state, asynchronous
  transition function, and reachable global configurations.
* `Cslib.Distributed.ByzantineQuorum.CommittedLocal`: honest-replica local commit predicate at
  `(view, slot, val)`.
* `Cslib.Distributed.ByzantineQuorum.executeSlotLog`: sequential deterministic state-machine
  execution over committed slot entries `0, ..., k - 1`.

## References

* [M. Castro, B. Liskov, *Practical Byzantine Fault Tolerance*][CastroLiskov1999]
* [M. Castro, B. Liskov, *Practical Byzantine Fault Tolerance and Proactive
  Recovery*][CastroLiskov2002]
-/

public section

namespace Cslib.Distributed.ByzantineQuorum

open Finset
open Cslib.ForMathlib.Finset (uniqueElem?)

/-! ### Quorum size, certificates, and authenticated PBFT messages -/

/-- Byzantine quorum certificate size `max (|P| - f) (f + 1)` (equals `|P| - f` whenever
`2 * f < |P|`, equals `2 * f + 1` when `|P| = 3 * f + 1`, and stays at least `f + 1 ≥ 1` so it
never truncates to `0` when `|P| ≤ f`). -/
@[expose] def pbftQuorumSize (P : Type*) [Fintype P] (f : ℕ) : ℕ :=
  max (Fintype.card P - f) (f + 1)

/-- A replica set `Q` forms a valid PBFT quorum for fault parameter `f`: `2 * f < |P|` (ruling out
`Nat.sub` truncation and disjoint honest quorums so `0`-Byzantine split-brain is impossible) and
`|P| ≤ f + Q.card` (the subtraction-free form of `|P| - f ≤ Q.card`). -/
@[expose] def IsPBFTQuorum {P : Type*} [Fintype P] (f : ℕ) (Q : Finset P) : Prop :=
  2 * f < Fintype.card P ∧ Fintype.card P ≤ f + Q.card

/-- PBFT quorum membership is decidable. -/
instance instDecidableIsPBFTQuorum {P : Type*} [Fintype P] (f : ℕ) (Q : Finset P) :
    Decidable (IsPBFTQuorum f Q) :=
  inferInstanceAs (Decidable (2 * f < Fintype.card P ∧ Fintype.card P ≤ f + Q.card))

/-- Every valid PBFT quorum is nonempty (`f + 1 ≤ Q.card`). -/
theorem IsPBFTQuorum.nonempty {P : Type*} [Fintype P] {f : ℕ} {Q : Finset P}
    (h : IsPBFTQuorum f Q) : Q.Nonempty :=
  Finset.card_pos.mp (by have := h.1; have := h.2; omega)

/-- Under `2 * f < |P|`, `IsPBFTQuorum f Q` is equivalent to `pbftQuorumSize P f ≤ Q.card`. -/
theorem isPBFTQuorum_iff_pbftQuorumSize_le {P : Type*} [Fintype P] {f : ℕ}
    (hf : 2 * f < Fintype.card P) {Q : Finset P} :
    IsPBFTQuorum f Q ↔ pbftQuorumSize P f ≤ Q.card := by
  simp only [IsPBFTQuorum, pbftQuorumSize, hf, true_and]
  omega

/-- A `(view, slot, val)` protocol entry stored in a replica's accepted or committed log, where
`val : Option V` represents either a client request `some r` or PBFT's `null` no-op `none`. -/
@[ext]
structure SlotEntry (V : Type*) where
  /-- View number in which `val` was proposed or committed. -/
  view : ℕ
  /-- Sequence number (slot) in the replicated log. -/
  slot : ℕ
  /-- Client request (`some r`) or `null` no-op (`none`). -/
  val : Option V
  deriving @[expose] DecidableEq

/-- A PBFT prepared certificate (`P_m` in [CastroLiskov1999], §§4.2, 4.4, pp. 4, 6) witnessing that
`primary view` pre-prepared `(view, slot, val)` and the backup replicas in `prepares` sent matching
`Prepare` messages. -/
@[ext]
structure PreparedCert (P V : Type*) where
  /-- View in which `(slot, val)` prepared. -/
  view : ℕ
  /-- Sequence slot prepared in `view`. -/
  slot : ℕ
  /-- Prepared slot value (`some r` or `none` for `null`). -/
  val : Option V
  /-- Backup replicas (`≠ primary view`) contributing matching `Prepare` messages. -/
  prepares : Finset P
  deriving @[expose] DecidableEq

/-- Full replica quorum `{primary c.view} ∪ c.prepares` vouching for prepared certificate `c`. -/
@[expose] def PreparedCert.voters {P V : Type*} [DecidableEq P]
    (primary : ℕ → P) (c : PreparedCert P V) : Finset P :=
  insert (primary c.view) c.prepares

/-- A `VIEW-CHANGE` payload sent by `sender` for target `view` carrying prepared certificates `pset`
from views `< view` ([CastroLiskov1999], §4.4, p. 6). -/
@[ext]
structure ViewChangeMsg (P V : Type*) where
  /-- New view number `v' > 0` requested by `sender`. -/
  view : ℕ
  /-- Replica signing the `VIEW-CHANGE` message. -/
  sender : P
  /-- Set of prepared certificates from earlier views reported by `sender`. -/
  pset : Finset (PreparedCert P V)
  deriving @[expose] DecidableEq

/-- A slot assignment `(slot, val)` computed in the `O` component of a `NEW-VIEW` message
([CastroLiskov1999], §4.4, p. 6). -/
@[ext]
structure SlotProposal (V : Type*) where
  /-- Sequence slot re-proposed upon entering the new view. -/
  slot : ℕ
  /-- Value from the highest prepared view in `Vset`, or `none` (`null` no-op) if unprepared. -/
  val : Option V
  deriving @[expose] DecidableEq

/-- Authenticated wire messages of normal-case and view-change PBFT ([CastroLiskov1999], §§4.2,
4.4, pp. 4–6). -/
inductive PBFTMsg (P V : Type*) where
  /-- `PRE-PREPARE(view, slot, val)` signed by `primary view`. -/
  | prePrepare (view slot : ℕ) (val : Option V)
  /-- `PREPARE(view, slot, val, sender)` signed by backup `sender`. -/
  | prepare (view slot : ℕ) (val : Option V) (sender : P)
  /-- `COMMIT(view, slot, val, sender)` signed by replica `sender`. -/
  | commit (view slot : ℕ) (val : Option V) (sender : P)
  /-- `VIEW-CHANGE` message signed by `vc.sender`. -/
  | viewChange (vc : ViewChangeMsg P V)
  /-- `NEW-VIEW(view, vset, oset)` signed by `primary view`. -/
  | newView (view : ℕ) (vset : Finset (ViewChangeMsg P V)) (oset : Finset (SlotProposal V))
  deriving @[expose] DecidableEq

/-- Authenticated signer required for a `PBFTMsg` under primary schedule `primary`. -/
@[expose] def PBFTMsg.signer {P V : Type*} (primary : ℕ → P) : PBFTMsg P V → P
  | .prePrepare v _ _ => primary v
  | .prepare _ _ _ i => i
  | .commit _ _ _ i => i
  | .viewChange vc => vc.sender
  | .newView v _ _ => primary v

/-! ### Certificate validation and deterministic `NEW-VIEW` `Oset` computation -/

/-- `c` is a valid prepared certificate over network log `net` when `primary c.view` sent the
matching `prePrepare`, `primary c.view ∉ c.prepares`, every `q ∈ c.prepares` sent a matching
`prepare`, and `{primary c.view} ∪ c.prepares` satisfies `IsPBFTQuorum f`. -/
@[expose] def PreparedCert.ValidIn {P V : Type*} [Fintype P] [DecidableEq P]
    (primary : ℕ → P) (f : ℕ) (net : Finset (PBFTMsg P V)) (c : PreparedCert P V) : Prop :=
  PBFTMsg.prePrepare c.view c.slot c.val ∈ net ∧
    primary c.view ∉ c.prepares ∧
    (∀ q ∈ c.prepares, PBFTMsg.prepare c.view c.slot c.val q ∈ net) ∧
    IsPBFTQuorum f (c.voters primary)

instance instDecidablePreparedCertValidIn {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] (primary : ℕ → P) (f : ℕ) (net : Finset (PBFTMsg P V))
    (c : PreparedCert P V) : Decidable (c.ValidIn primary f net) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- Prepared-certificate validity is monotone under network growth. -/
theorem PreparedCert.ValidIn.mono {P V : Type*} [Fintype P] [DecidableEq P]
    {primary : ℕ → P} {f : ℕ} {net₁ net₂ : Finset (PBFTMsg P V)}
    (hsub : net₁ ⊆ net₂) {c : PreparedCert P V} (hc : c.ValidIn primary f net₁) :
    c.ValidIn primary f net₂ :=
  ⟨hsub hc.1, hc.2.1, fun q hq => hsub (hc.2.2.1 q hq), hc.2.2.2⟩

/-- `vc` is a valid `VIEW-CHANGE` message on `net` when `0 < vc.view`,
`PBFTMsg.viewChange vc ∈ net`, and every certificate in `vc.pset` is valid on `net` with view `<
vc.view`. -/
@[expose] def ViewChangeMsg.ValidIn {P V : Type*} [Fintype P] [DecidableEq P]
    (primary : ℕ → P) (f : ℕ) (net : Finset (PBFTMsg P V)) (vc : ViewChangeMsg P V) : Prop :=
  0 < vc.view ∧
    PBFTMsg.viewChange vc ∈ net ∧
    ∀ c ∈ vc.pset, c.view < vc.view ∧ c.ValidIn primary f net

instance instDecidableViewChangeValidIn {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] (primary : ℕ → P) (f : ℕ) (net : Finset (PBFTMsg P V))
    (vc : ViewChangeMsg P V) : Decidable (vc.ValidIn primary f net) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Select the re-proposed slot value for slot `s` from the union `certs` of prepared certificates
in `Vset` ([CastroLiskov1999], §4.4, p. 6): returns `some none` (`null` no-op) if `certs` contains
no certificate for slot `s`, `some o` if all maximum-view certificates for slot `s` agree on `o`,
and `none` only if `certs` contains conflicting certificates at the same maximum view. -/
@[expose] def computeSlotVal {P V : Type*} [DecidableEq P] [DecidableEq V]
    (certs : Finset (PreparedCert P V)) (s : ℕ) : Option (Option V) :=
  let sc := certs.filter fun c => c.slot = s
  if sc = ∅ then
    some none
  else
    let topCerts := sc.filter fun c => ∀ c' ∈ sc, c'.view ≤ c.view
    uniqueElem? (topCerts.image PreparedCert.val)

/-- Compute the `O` set of `SlotProposal`s for `NEW-VIEW` from `vset` ([CastroLiskov1999], §4.4,
p. 6, with `min-s = 0`): empty if `vset` reports no prepared certificates, and otherwise covering
every slot `0 ≤ s ≤ max-s` via `computeSlotVal`. -/
@[expose] def computeOset {P V : Type*} [DecidableEq P] [DecidableEq V]
    (vset : Finset (ViewChangeMsg P V)) : Option (Finset (SlotProposal V)) :=
  let certs := vset.biUnion ViewChangeMsg.pset
  if hne : certs.Nonempty then
    let maxS := (certs.image PreparedCert.slot).max' (hne.image PreparedCert.slot)
    let slots := Finset.range (maxS + 1)
    if ∀ s ∈ slots, (computeSlotVal certs s).isSome then
      some (slots.biUnion fun s =>
        match computeSlotVal certs s with
        | some o => {⟨s, o⟩}
        | none => ∅)
    else
      none
  else
    some ∅

/-- Validity of `NEW-VIEW(v', vset, oset)` over `net` ([CastroLiskov1999], §4.4, p. 6): `0 < v'`,
`newView` and all corresponding `prePrepare` messages in `oset` are on `net`, every `vc ∈ vset` is a
valid `VIEW-CHANGE` for `v'`, the senders in `vset` form a valid PBFT quorum (`IsPBFTQuorum f`),
and `computeOset vset = some oset`. -/
@[expose] def NewViewValidIn {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (primary : ℕ → P) (f : ℕ) (net : Finset (PBFTMsg P V)) (v' : ℕ)
    (vset : Finset (ViewChangeMsg P V)) (oset : Finset (SlotProposal V)) : Prop :=
  0 < v' ∧
    PBFTMsg.newView v' vset oset ∈ net ∧
    (∀ prop ∈ oset, PBFTMsg.prePrepare v' prop.slot prop.val ∈ net) ∧
    (∀ vc ∈ vset, vc.view = v' ∧ vc.ValidIn primary f net) ∧
    IsPBFTQuorum f (vset.image ViewChangeMsg.sender) ∧
    computeOset vset = some oset

instance instDecidableNewViewValidIn {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (primary : ℕ → P) (f : ℕ) (net : Finset (PBFTMsg P V)) (v' : ℕ)
    (vset : Finset (ViewChangeMsg P V)) (oset : Finset (SlotProposal V)) :
    Decidable (NewViewValidIn primary f net v' vset oset) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-! ### Ghost-free replica state and asynchronous PBFT transitions -/

/-- Local operational state of a PBFT replica ([CastroLiskov1999], §§4.2, 4.4). -/
@[ext]
structure ReplicaState (P V : Type*) where
  /-- Current active view (`0` initially). -/
  view : ℕ
  /-- `true` while the replica has halted normal-case processing awaiting `NEW-VIEW`. -/
  inViewChange : Bool
  /-- Highest view for which this replica has initiated `VIEW-CHANGE` or entered `NEW-VIEW`. -/
  targetView : ℕ
  /-- Accepted `(view, slot, val)` pre-prepares. -/
  accepted : Finset (SlotEntry V)
  /-- Valid `PreparedCert`s assembled by this replica across views. -/
  preparedCerts : Finset (PreparedCert P V)
  /-- Locally committed `(view, slot, val)` entries (`committed-local` in §4.2, p. 5). -/
  committed : Finset (SlotEntry V)
  deriving @[expose] DecidableEq

/-- Effective view watermark `targetView` (during a view change) or `view` (during normal case). -/
@[expose] def ReplicaState.effectiveView {P V : Type*} (r : ReplicaState P V) : ℕ :=
  if r.inViewChange then r.targetView else r.view

/-- Global asynchronous PBFT configuration: transmitted signed network messages and per-replica
states. -/
@[ext]
structure PBFTState (P V : Type*) where
  /-- Set of signed messages transmitted on the network (modeling arbitrary delay, reordering,
  replay, and selective link omission). -/
  network : Finset (PBFTMsg P V)
  /-- Local state of each replica; only entries for `i ∉ F` represent honest replicas. -/
  replicas : P → ReplicaState P V

/-- Initial PBFT global configuration in view `0` with empty logs and network. -/
@[expose] def initPBFTState (P V : Type*) : PBFTState P V where
  network := ∅
  replicas _ :=
    { view := 0
      inViewChange := false
      targetView := 0
      accepted := ∅
      preparedCerts := ∅
      committed := ∅ }

/-- Honest replica `i` has locally committed `(v, s, val)` in state `st`. -/
@[expose] def CommittedLocal {P V : Type*}
    (st : PBFTState P V) (i : P) (v s : ℕ) (val : Option V) : Prop :=
  ⟨v, s, val⟩ ∈ (st.replicas i).committed

instance instDecidableCommittedLocal {P V : Type*} [DecidableEq V]
    (st : PBFTState P V) (i : P) (v s : ℕ) (val : Option V) :
    Decidable (CommittedLocal st i v s val) :=
  inferInstanceAs (Decidable (_ ∈ _))

/-- Atomic asynchronous step labels of the PBFT protocol. -/
inductive PBFTAction (P V : Type*) where
  /-- Primary `primary v` proposes `val` at fresh slot `s` in active view `v`. -/
  | propose (v s : ℕ) (val : Option V)
  /-- Backup `i ≠ primary v` accepts `prePrepare(v, s, val)` and emits `prepare(v, s, val, i)`. -/
  | acceptPrePrepare (i : P) (v s : ℕ) (val : Option V)
  /-- Replica `i` logs valid `PreparedCert` `c` in view `c.view` and emits `commit`. -/
  | completePrepare (i : P) (c : PreparedCert P V)
  /-- Replica `i` observes a valid PBFT quorum of matching `commit`s for prepared `c` and commits.
  -/
  | completeCommit (i : P) (c : PreparedCert P V) (committers : Finset P)
  /-- Replica `i` times out and initiates `VIEW-CHANGE` for `v' > effectiveView`. -/
  | startViewChange (i : P) (v' : ℕ)
  /-- Primary `primary v'` forms and broadcasts `NEW-VIEW(v', vset, oset)` and its `prePrepare`s. -/
  | formNewView (v' : ℕ) (vset : Finset (ViewChangeMsg P V))
  /-- Backup `i ≠ primary v'` validates `NEW-VIEW(v', vset, oset)`, enters `v'`, and emits
  `prepare`s for `oset`. -/
  | enterNewView (i : P) (v' : ℕ) (vset : Finset (ViewChangeMsg P V))
      (oset : Finset (SlotProposal V))
  /-- Faulty replica `m.signer primary ∈ F` injects signed message `m` onto the network. -/
  | byzSend (m : PBFTMsg P V)
  deriving @[expose] DecidableEq

/-- Computable single-step transition function of asynchronous PBFT under primary schedule
`primary`, fault parameter `f`, and static Byzantine set `F` (invalid actions stutter). -/
@[expose] def pbftStep {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (primary : ℕ → P) (f : ℕ) (F : Finset P) (st : PBFTState P V)
    (act : PBFTAction P V) : PBFTState P V :=
  match act with
  | .propose v s val =>
    let p := primary v
    let r := st.replicas p
    if p ∉ F ∧ r.view = v ∧ r.inViewChange = false ∧
        (r.accepted.filter fun e => e.view = v ∧ e.slot = s) = ∅ then
      { network := insert (PBFTMsg.prePrepare v s val) st.network
        replicas := Function.update st.replicas p
          { r with accepted := insert ⟨v, s, val⟩ r.accepted } }
    else st
  | .acceptPrePrepare i v s val =>
    let r := st.replicas i
    if i ∉ F ∧ i ≠ primary v ∧ r.view = v ∧ r.inViewChange = false ∧
        PBFTMsg.prePrepare v s val ∈ st.network ∧
        (r.accepted.filter fun e => e.view = v ∧ e.slot = s) = ∅ then
      { network := insert (PBFTMsg.prepare v s val i) st.network
        replicas := Function.update st.replicas i
          { r with accepted := insert ⟨v, s, val⟩ r.accepted } }
    else st
  | .completePrepare i c =>
    let r := st.replicas i
    if i ∉ F ∧ r.view = c.view ∧ r.inViewChange = false ∧
        ⟨c.view, c.slot, c.val⟩ ∈ r.accepted ∧ c.ValidIn primary f st.network then
      { network := insert (PBFTMsg.commit c.view c.slot c.val i) st.network
        replicas := Function.update st.replicas i
          { r with preparedCerts := insert c r.preparedCerts } }
    else st
  | .completeCommit i c committers =>
    let r := st.replicas i
    if i ∉ F ∧ r.view = c.view ∧ r.inViewChange = false ∧
        c ∈ r.preparedCerts ∧ IsPBFTQuorum f committers ∧
        (∀ q ∈ committers, PBFTMsg.commit c.view c.slot c.val q ∈ st.network) then
      { st with
        replicas := Function.update st.replicas i
          { r with committed := insert ⟨c.view, c.slot, c.val⟩ r.committed } }
    else st
  | .startViewChange i v' =>
    let r := st.replicas i
    if i ∉ F ∧ r.effectiveView < v' then
      let vc : ViewChangeMsg P V := ⟨v', i, r.preparedCerts⟩
      { network := insert (PBFTMsg.viewChange vc) st.network
        replicas := Function.update st.replicas i
          { r with inViewChange := true, targetView := v' } }
    else st
  | .formNewView v' vset =>
    let p := primary v'
    let r := st.replicas p
    match computeOset vset with
    | some oset =>
      if p ∉ F ∧ 0 < v' ∧ r.view < v' ∧ r.effectiveView ≤ v' ∧
          (∀ vc ∈ vset, vc.view = v' ∧ vc.ValidIn primary f st.network) ∧
          IsPBFTQuorum f (vset.image ViewChangeMsg.sender) then
        let preMsgs := oset.image fun prop => PBFTMsg.prePrepare v' prop.slot prop.val
        let newEntries := oset.image fun prop => (⟨v', prop.slot, prop.val⟩ : SlotEntry V)
        { network := insert (PBFTMsg.newView v' vset oset) (st.network ∪ preMsgs)
          replicas := Function.update st.replicas p
            { r with
              view := v'
              inViewChange := false
              targetView := v'
              accepted := r.accepted ∪ newEntries } }
      else st
    | none => st
  | .enterNewView i v' vset oset =>
    let r := st.replicas i
    if i ∉ F ∧ i ≠ primary v' ∧ r.view < v' ∧ r.effectiveView ≤ v' ∧
        NewViewValidIn primary f st.network v' vset oset then
      let prepMsgs := oset.image fun prop => PBFTMsg.prepare v' prop.slot prop.val i
      let newEntries := oset.image fun prop => (⟨v', prop.slot, prop.val⟩ : SlotEntry V)
      { network := st.network ∪ prepMsgs
        replicas := Function.update st.replicas i
          { r with
            view := v'
            inViewChange := false
            targetView := v'
            accepted := r.accepted ∪ newEntries } }
    else st
  | .byzSend m =>
    if m.signer primary ∈ F then
      { st with network := insert m st.network }
    else st

/-- Inductive reachability of global PBFT states from `initPBFTState P V`. -/
inductive PBFTReachable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (primary : ℕ → P) (f : ℕ) (F : Finset P) : PBFTState P V → Prop where
  /-- The initial empty-network configuration in view `0` is reachable. -/
  | init : PBFTReachable primary f F (initPBFTState P V)
  /-- Stepping a reachable configuration along any `PBFTAction` yields a reachable configuration. -/
  | step {st : PBFTState P V} (act : PBFTAction P V) :
      PBFTReachable primary f F st →
      PBFTReachable primary f F (pbftStep primary f F st act)

/-- Fold a finite list of `PBFTAction`s from `st` preserves `PBFTReachable`. -/
theorem PBFTReachable.foldl_steps {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {primary : ℕ → P} {f : ℕ} {F : Finset P} {st : PBFTState P V}
    (hst : PBFTReachable primary f F st) (acts : List (PBFTAction P V)) :
    PBFTReachable primary f F (acts.foldl (pbftStep primary f F) st) := by
  induction acts generalizing st with
  | nil => exact hst
  | cons a as ih => exact ih (PBFTReachable.step a hst)

/-- Sequential execution of deterministic state-machine commands `smStep : S → V → S` across slots
`0, ..., k - 1` (`none` = PBFT `null` no-op leaving the service state unchanged). -/
@[expose] def executeSlotLog {S V : Type*} (smInit : S) (smStep : S → V → S)
    (slotCmd : ℕ → Option V) : ℕ → S
  | 0 => smInit
  | k + 1 =>
    let prev := executeSlotLog smInit smStep slotCmd k
    match slotCmd k with
    | some cmd => smStep prev cmd
    | none => prev

end Cslib.Distributed.ByzantineQuorum
