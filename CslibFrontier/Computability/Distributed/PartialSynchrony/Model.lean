/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Tactic.FinsetCard

/-!
# Partial Synchrony Basic Round Model and Quorum-Locking Primitives

Core definitions and shared quorum-counting primitives for deterministic fault-tolerant consensus
in the basic round model of partial synchrony introduced by
[Dwork, Lynch and Stockmeyer, §3.1][DworkLynchStockmeyer1988].

The unauthenticated Byzantine 6-subround protocol and its safety proof live in
`ByzantineProtocol.lean` and `ByzantineSafety.lean`; the 3-subround crash/omission protocol and
safety proof live in `OmissionSafety.lean`; single-honest-view termination lives in
`Termination.lean`; and post-`GST` bounded termination and lower bounds live in `Liveness.lean`.

## Main definitions

* `Cslib.Distributed.PartialSynchrony.PartialSyncProtocol`: deterministic basic-round-model
  consensus protocol.
* `Cslib.Distributed.PartialSynchrony.IsGST`: post-stabilization reliable delivery among correct
  processes.
* `Cslib.Distributed.PartialSynchrony.PartialSyncProtocol.SolvesByzantinePartialSync`,
  `Cslib.Distributed.PartialSynchrony.PartialSyncProtocol.SolvesOmissionPartialSync`: consensus
  specifications under Byzantine and crash/omission faults.
* `Cslib.Distributed.PartialSynchrony.ownInputProtocol`: zero-communication protocol for `|P| ≤ 1`.
* `Cslib.Distributed.PartialSynchrony.ViewLock`, `ProperReport`, `Proposal`: named domain records
  for view locks, input-properness reports, and coordinator proposals.
* `Cslib.Distributed.PartialSynchrony.countVal`, `findQuorumVal`, `pickMaxLock`: computable
  list-based quorum extraction and highest-view lock selection.

## Main results

* `Cslib.Distributed.PartialSynchrony.PartialSyncProtocol.omissionState_eq_byzantineState`,
  `Cslib.Distributed.PartialSynchrony.PartialSyncProtocol.SolvesByzantinePartialSync.toOmission`:
  omission runs embed into Byzantine runs.
* `Cslib.Distributed.PartialSynchrony.solvesByzantinePartialSync_ownInput`: zero-communication
  consensus on at most one process.
* `Cslib.Distributed.PartialSynchrony.quorum_inter_notMem`: two quorums whose cardinalities sum to
  more than `|P| + |F|` share a correct process (`∉ F`).
* `Cslib.Distributed.PartialSynchrony.prevoteQuorum_unique`: within-view `(n - t)` echo/prevote
  quorum uniqueness under `3 * t < Fintype.card P`.
* `Cslib.Distributed.PartialSynchrony.exists_first_some`: first-decision round extraction for
  write-once option sequences.

## References

* [C. Dwork, N. Lynch, L. Stockmeyer, *Consensus in the presence of partial
  synchrony*][DworkLynchStockmeyer1988]
-/

public section

namespace Cslib.Distributed.PartialSynchrony

open Finset

/-! ### Partial-synchrony basic round model -/

/-- A deterministic consensus protocol in the basic round model of partial synchrony
[Dwork, Lynch and Stockmeyer, §3.1][DworkLynchStockmeyer1988].

Process `i` starts in `init i (x i)`. In round `r + 1`, each correct process `j` attempts to send
`send r j s i` to `i`; `i` receives `Option Msg` per sender (`none` when omitted by the network or
sender) and transitions via `update r i s recv`. `output i s` is `some v` once `i` has decided `v`
and `none` while undecided. -/
structure PartialSyncProtocol (P V State Msg : Type*) where
  /-- Initial local state of process `i` on input value `v`. -/
  init : P → V → State
  /-- Message sent by process `i` in state `s` to recipient `j` during round `r + 1`. -/
  send : ℕ → P → State → P → Msg
  /-- Next local state of `i` after round `r + 1` given received `P → Option Msg`. -/
  update : ℕ → P → State → (P → Option Msg) → State
  /-- Decision value read from local state (`none` while undecided). -/
  output : P → State → Option V

/-- Global Stabilization Time condition
[Dwork, Lynch and Stockmeyer, §3.1, p. 295][DworkLynchStockmeyer1988]: from round `gst` onward,
every message sent by a correct process `j ∉ F` to a correct process `i ∉ F` is delivered
(`deliver r j i = true`). Prior to `gst`, `deliver` is unconstrained. -/
@[expose] def IsGST {P : Type*} (deliver : ℕ → P → P → Bool) (F : Finset P) (gst : ℕ) : Prop :=
  ∀ r, gst ≤ r → ∀ j ∉ F, ∀ i ∉ F, deliver r j i = true

namespace PartialSyncProtocol

variable {P V S M : Type*} [DecidableEq P] (π : PartialSyncProtocol P V S M)

/-- State of process `i` after `r` rounds under unauthenticated Byzantine faults `F` with network
delivery schedule `deliver`, faulty-sender table `adv`, and initial inputs `x`. -/
@[expose] def byzantineState (F : Finset P) (deliver : ℕ → P → P → Bool)
    (adv : ℕ → P → P → Option M) (x : P → V) : ℕ → P → S
  | 0, i => π.init i (x i)
  | r + 1, i => π.update r i (byzantineState F deliver adv x r i)
      (fun j => if j ∈ F then adv r j i
        else if deliver r j i then some (π.send r j (byzantineState F deliver adv x r j) i)
        else none)

/-- Optional decision of process `i` after `r` rounds in a Byzantine partial-synchrony run. -/
@[expose] def byzantineDecision (F : Finset P) (deliver : ℕ → P → P → Bool)
    (adv : ℕ → P → P → Option M) (x : P → V) (r : ℕ) (i : P) : Option V :=
  π.output i (π.byzantineState F deliver adv x r i)

/-- State of process `i` after `r` rounds under crash/omission schedule `deliver` and inputs `x`
[Dwork, Lynch and Stockmeyer, §§2.2, 3.1][DworkLynchStockmeyer1988]. Every process executes the
protocol transition function; omitted links deliver `none`. -/
@[expose] def omissionState (deliver : ℕ → P → P → Bool) (x : P → V) : ℕ → P → S
  | 0, i => π.init i (x i)
  | r + 1, i => π.update r i (omissionState deliver x r i)
      (fun j => if deliver r j i then some (π.send r j (omissionState deliver x r j) i) else none)

/-- Optional decision of process `i` after `r` rounds in an omission/crash partial-synchrony run. -/
@[expose] def omissionDecision (deliver : ℕ → P → P → Bool) (x : P → V) (r : ℕ) (i : P) :
    Option V :=
  π.output i (π.omissionState deliver x r i)

/-- Replays the messages of an omission run `deliver` for `F` inside a Byzantine run. -/
@[expose] def omissionAdv (deliver : ℕ → P → P → Bool) (x : P → V) : ℕ → P → P → Option M :=
  fun r j i => if deliver r j i then some (π.send r j (π.omissionState deliver x r j) i) else none

/-- Every omission/crash run coincides with the Byzantine run against `omissionAdv`. -/
theorem omissionState_eq_byzantineState (F : Finset P) (deliver : ℕ → P → P → Bool) (x : P → V) :
    ∀ r i, π.omissionState deliver x r i =
      π.byzantineState F deliver (π.omissionAdv deliver x) x r i
  | 0, _ => rfl
  | r + 1, i => by
    simp only [omissionState, byzantineState, omissionAdv]
    congr 1
    · exact omissionState_eq_byzantineState F deliver x r i
    · funext j
      by_cases hj : j ∈ F <;> by_cases hdel : deliver r j i <;>
        simp [hj, hdel, omissionState_eq_byzantineState F deliver x r j]

/-- `π` solves consensus against at most `t` unauthenticated Byzantine faults under partial
synchrony [Dwork, Lynch and Stockmeyer, §§1.2, 2.4][DworkLynchStockmeyer1988]: safety
(*irrevocability*, *agreement*, and *validity* when all correct inputs equal `v`) holds
unconditionally across all schedules `deliver`, and every correct process eventually decides once
`IsGST deliver F gst` holds. -/
structure SolvesByzantinePartialSync (t : ℕ) : Prop where
  /-- Decisions of correct processes are write-once. -/
  irrevocable : ∀ F : Finset P, F.card ≤ t → ∀ deliver adv x r₁ r₂, r₁ ≤ r₂ →
    ∀ i ∉ F, ∀ v, π.byzantineDecision F deliver adv x r₁ i = some v →
      π.byzantineDecision F deliver adv x r₂ i = some v
  /-- Unconditional agreement: no two correct processes ever decide distinct values, even without
  `GST`. -/
  agreement : ∀ F : Finset P, F.card ≤ t → ∀ deliver adv x r₁ r₂,
    ∀ i ∉ F, ∀ j ∉ F, ∀ v₁ v₂,
      π.byzantineDecision F deliver adv x r₁ i = some v₁ →
      π.byzantineDecision F deliver adv x r₂ j = some v₂ → v₁ = v₂
  /-- Unconditional strong validity: if all correct processes start with `v`, no correct process
  ever decides any value other than `v`. -/
  validity : ∀ F : Finset P, F.card ≤ t → ∀ deliver adv x v,
    (∀ i ∉ F, x i = v) → ∀ r, ∀ i ∉ F, ∀ w,
      π.byzantineDecision F deliver adv x r i = some w → w = v
  /-- Post-GST termination: if `IsGST deliver F gst` holds, every correct process decides. -/
  termination : ∀ F : Finset P, F.card ≤ t → ∀ deliver gst adv x,
    IsGST deliver F gst → ∀ i ∉ F, ∃ r, (π.byzantineDecision F deliver adv x r i).isSome = true

/-- `π` solves consensus against at most `t` crash/omission faults under partial synchrony
[Dwork, Lynch and Stockmeyer, §§2.4, 3.2.1][DworkLynchStockmeyer1988]. Strong unanimity assumes
`∀ i, x i = v` because an omission-faulty process that omits no messages behaves identically to a
correct process. -/
structure SolvesOmissionPartialSync (t : ℕ) : Prop where
  /-- Decisions are write-once. -/
  irrevocable : ∀ deliver x r₁ r₂, r₁ ≤ r₂ → ∀ i v,
    π.omissionDecision deliver x r₁ i = some v → π.omissionDecision deliver x r₂ i = some v
  /-- Uniform agreement for all processes, including senders that omit messages. The omission
  semantics depend only on the delivery schedule, so the same decisions arise for `F = ∅`. -/
  agreement : ∀ deliver x r₁ r₂ i j v₁ v₂,
      π.omissionDecision deliver x r₁ i = some v₁ →
      π.omissionDecision deliver x r₂ j = some v₂ → v₁ = v₂
  /-- Unconditional strong unanimity: if all initial values equal `v`, only `v` can be decided. -/
  validity : ∀ deliver x v, (∀ i, x i = v) → ∀ r i w,
    π.omissionDecision deliver x r i = some w → w = v
  /-- Post-GST termination: once `IsGST deliver F gst` holds, every correct process decides. -/
  termination : ∀ F : Finset P, F.card ≤ t → ∀ deliver gst x,
    IsGST deliver F gst → ∀ i ∉ F, ∃ r, (π.omissionDecision deliver x r i).isSome = true

/-- Any protocol solving unauthenticated Byzantine partial-synchrony consensus against `t` faults
also solves omission/crash partial-synchrony consensus against `t` faults. -/
theorem SolvesByzantinePartialSync.toOmission {π : PartialSyncProtocol P V S M} {t : ℕ}
    (h : π.SolvesByzantinePartialSync t) : π.SolvesOmissionPartialSync t where
  irrevocable deliver x r₁ r₂ hr i v hdec := by
    simp only [omissionDecision, π.omissionState_eq_byzantineState ∅] at hdec ⊢
    exact h.irrevocable ∅ (Nat.zero_le t) deliver _ x r₁ r₂ hr i (Finset.notMem_empty i) v hdec
  agreement deliver x r₁ r₂ i j v₁ v₂ h₁ h₂ := by
    simp only [omissionDecision, π.omissionState_eq_byzantineState ∅] at h₁ h₂
    exact h.agreement ∅ (Nat.zero_le t) deliver _ x r₁ r₂ i (Finset.notMem_empty i)
      j (Finset.notMem_empty j) v₁ v₂ h₁ h₂
  validity deliver x v hv r i w hdec := by
    simp only [omissionDecision, π.omissionState_eq_byzantineState ∅] at hdec
    exact h.validity ∅ (Nat.zero_le t) deliver _ x v (fun j _ => hv j) r i
      (Finset.notMem_empty i) w hdec
  termination F hF deliver gst x hgst i hi := by
    obtain ⟨r, hr⟩ := h.termination F hF deliver gst (π.omissionAdv deliver x) x hgst i hi
    exact ⟨r, by simpa only [omissionDecision, byzantineDecision,
      ← π.omissionState_eq_byzantineState F deliver x r i] using hr⟩

end PartialSyncProtocol

/-- Zero-communication protocol in which every process immediately decides its own initial input. -/
@[expose] def ownInputProtocol.{u, v} (P : Type u) (V : Type v) :
    PartialSyncProtocol P V V PUnit.{v + 1} where
  init _ v := v
  send _ _ _ _ := PUnit.unit
  update _ _ s _ := s
  output _ s := some s

private theorem ownInputProtocol_byzantineState.{u, v} {P : Type u} {V : Type v} [DecidableEq P]
    (F : Finset P) (deliver : ℕ → P → P → Bool) (adv : ℕ → P → P → Option PUnit.{v + 1})
    (x : P → V) :
    ∀ r i, (ownInputProtocol P V).byzantineState F deliver adv x r i = x i
  | 0, _ => rfl
  | r + 1, i => ownInputProtocol_byzantineState F deliver adv x r i

/-- On at most one process, `ownInputProtocol` solves Byzantine partial-synchrony consensus for
every fault bound `t`. -/
theorem solvesByzantinePartialSync_ownInput {P V : Type*} [DecidableEq P] [Subsingleton P]
    (t : ℕ) : (ownInputProtocol P V).SolvesByzantinePartialSync t where
  irrevocable F _ deliver adv x r₁ r₂ _ i _ v h₁ := by
    simpa only [PartialSyncProtocol.byzantineDecision, ownInputProtocol_byzantineState] using h₁
  agreement F _ deliver adv x r₁ r₂ i _ j _ v₁ v₂ h₁ h₂ := by
    rw [PartialSyncProtocol.byzantineDecision, ownInputProtocol_byzantineState] at h₁ h₂
    exact Option.some.inj ((Subsingleton.elim i j ▸ h₁).symm.trans h₂)
  validity F _ deliver adv x v hv r i hi w hw := by
    rw [PartialSyncProtocol.byzantineDecision, ownInputProtocol_byzantineState, hv i hi] at hw
    exact (Option.some.inj hw).symm
  termination _ _ _ _ _ _ _ _ _ := ⟨0, rfl⟩

/-! ### Quorum intersection, list-based quorum counting, and write-once sequences -/

/-- Two finite sets of processes `S₁, S₂` whose cardinalities sum to strictly more than
`Fintype.card P + F.card` intersect in at least one process outside `F`. -/
theorem quorum_inter_notMem {P : Type*} [Fintype P] [DecidableEq P]
    {F S₁ S₂ : Finset P} (h : Fintype.card P + F.card < S₁.card + S₂.card) :
    ∃ p ∈ S₁ ∩ S₂, p ∉ F := by
  finset_card

/-- Counting elements of `procs.dedup` satisfying `p` agrees with `(Finset.univ.filter p).card`
whenever `procs` enumerates every `P`. -/
theorem length_filter_dedup_eq_card {P : Type*} [Fintype P] [DecidableEq P]
    {procs : List P} (hprocs : ∀ x : P, x ∈ procs) (p : P → Bool) :
    (procs.dedup.filter p).length = (Finset.univ.filter fun x => p x = true).card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_dedup procs).filter p)]
  exact congrArg Finset.card (Finset.ext fun x => by simp only [List.mem_toFinset,
    List.mem_filter, List.mem_dedup, hprocs x, true_and, Finset.mem_filter, Finset.mem_univ])

/-- When `procs` enumerates `P`, `procs.dedup.length = Fintype.card P`. -/
theorem dedup_length_eq_card {P : Type*} [Fintype P] [DecidableEq P]
    {procs : List P} (hprocs : ∀ p : P, p ∈ procs) :
    procs.dedup.length = Fintype.card P := by
  simpa using length_filter_dedup_eq_card hprocs (fun _ => true)

/-- Multiplicity of `some v` across `procs.dedup` in `f : P → Option V`. -/
@[expose] def countVal {P V : Type*} [DecidableEq P] [DecidableEq V]
    (procs : List P) (f : P → Option V) (v : V) : ℕ :=
  (procs.dedup.filter fun j => decide (f j = some v)).length

/-- Returns a value `v` carried by at least `q` distinct senders in `procs.dedup`, if any. -/
@[expose] def findQuorumVal {P V : Type*} [DecidableEq P] [DecidableEq V]
    (procs : List P) (q : ℕ) (f : P → Option V) : Option V :=
  procs.dedup.findSome? fun j =>
    match f j with
    | some v => if q ≤ countVal procs f v then some v else none
    | none => none

/-- `countVal` equals the `Finset.univ` filter cardinality when `procs` enumerates `P`. -/
theorem countVal_eq_card {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {procs : List P} (hprocs : ∀ x : P, x ∈ procs) (f : P → Option V) (v : V) :
    countVal procs f v = (Finset.univ.filter fun j => f j = some v).card := by
  simp only [countVal, length_filter_dedup_eq_card hprocs, decide_eq_true_eq]

private theorem findQuorumVal_sound {P V : Type*} [DecidableEq P] [DecidableEq V]
    {procs : List P} {q : ℕ} {f : P → Option V} {v : V}
    (h : findQuorumVal procs q f = some v) : q ≤ countVal procs f v := by
  obtain ⟨_, j, _, _, hj, _⟩ := List.findSome?_eq_some_iff.1 h
  rcases hfj : f j with _ | w <;> simp only [hfj, reduceCtorEq] at hj
  split_ifs at hj with hq
  exact Option.some.inj hj ▸ hq

/-- When `Fintype.card P < 2 * q`, at most one value can have `q` senders, so `findQuorumVal`
returns `some v` if and only if at least `q` senders carry `some v`. -/
theorem findQuorumVal_eq_some_iff {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {procs : List P} (hprocs : ∀ x : P, x ∈ procs) {q : ℕ} (hq : Fintype.card P < 2 * q)
    (f : P → Option V) (v : V) :
    findQuorumVal procs q f = some v ↔
      q ≤ (Finset.univ.filter fun j => f j = some v).card := by
  have huniq (v₁ v₂ : V)
      (h₁ : q ≤ (Finset.univ.filter fun j => f j = some v₁).card)
      (h₂ : q ≤ (Finset.univ.filter fun j => f j = some v₂).card) : v₁ = v₂ := by
    by_contra hne
    have : some v₁ ≠ some v₂ := fun h => hne (Option.some.inj h)
    finset_card
  refine ⟨fun h => countVal_eq_card hprocs f v ▸ findQuorumVal_sound h, fun hv => ?_⟩
  obtain ⟨j₀, hj₀⟩ : (Finset.univ.filter fun j => f j = some v).Nonempty := by finset_card
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀
  have hnone : findQuorumVal procs q f ≠ none := fun hn => by
    have hj := (List.findSome?_eq_none_iff.1 hn) j₀ (List.mem_dedup.2 (hprocs j₀))
    have hcv : q ≤ countVal procs f v := by rwa [countVal_eq_card hprocs]
    simp only [hj₀, hcv, ↓reduceIte, reduceCtorEq] at hj
  obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 hnone
  rw [hw, huniq w v (countVal_eq_card hprocs f w ▸ findQuorumVal_sound hw) hv]

/-- Within-view `(n - t)` echo/prevote quorum uniqueness: when `3 * t < Fintype.card P` and
`F.card ≤ t`, if every correct process `h ∉ F` sends at most one echo value `honestEcho h` in
view `v`, at most one value `val` can gather `n - t` echoes across any two recipients' views
`m₁, m₂` (even if faulty senders equivocate across recipients). -/
theorem prevoteQuorum_unique {P V : Type*} [Fintype P] [DecidableEq V]
    {F : Finset P} {t : ℕ} (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    {honestEcho m₁ m₂ : P → Option V}
    (h₁_honest : ∀ h ∉ F, ∀ w, m₁ h = some w → honestEcho h = some w)
    (h₂_honest : ∀ h ∉ F, ∀ w, m₂ h = some w → honestEcho h = some w)
    {v₁ v₂ : V}
    (hq₁ : Fintype.card P - t ≤ (Finset.univ.filter fun j => m₁ j = some v₁).card)
    (hq₂ : Fintype.card P - t ≤ (Finset.univ.filter fun j => m₂ j = some v₂).card) :
    v₁ = v₂ := by
  classical
  obtain ⟨h, hh, hhF⟩ : ∃ h ∈ (Finset.univ.filter fun j => m₁ j = some v₁) ∩
      (Finset.univ.filter fun j => m₂ j = some v₂), h ∉ F := by finset_card
  simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and] at hh
  exact Option.some.inj ((h₁_honest h hhF v₁ hh.1).symm.trans (h₂_honest h hhF v₂ hh.2))

/-- For any write-once option sequence `f : ℕ → Option V` starting at `none`, if `f r = some v`
then there is a first step `m < r` transitioning from `f m = none` to `f (m + 1) = some v`. -/
theorem exists_first_some {V : Type*} {f : ℕ → Option V}
    (h0 : f 0 = none) (hirrev : ∀ m w, f m = some w → f (m + 1) = some w) :
    ∀ {r : ℕ} {v : V}, f r = some v → ∃ m < r, f m = none ∧ f (m + 1) = some v
  | 0, _, h => absurd (h0.symm.trans h) (by simp)
  | r + 1, v, h => by
    cases hprev : f r with
    | none => exact ⟨r, Nat.lt_succ_self r, hprev, h⟩
    | some w =>
      obtain rfl := Option.some.inj ((hirrev r w hprev).symm.trans h)
      exact (exists_first_some h0 hirrev hprev).imp fun _ hm => ⟨Nat.lt_succ_of_lt hm.1, hm.2⟩

/-! ### Shared domain structures for view-based quorum locking -/

/-- A view-stamped lock or Stage-2 vote `(view, val)`. -/
structure ViewLock (V : Type*) where
  /-- View index in which the vote or lock was formed. -/
  view : ℕ
  /-- Value voted or locked in `view`. -/
  val : V
  deriving @[expose] DecidableEq

/-- Summary of initial-value properness computed in Subround 0 of a view. -/
structure ProperReport (V : Type*) where
  /-- Set to `true` when at least `2t + 1` initial values were received with at least `t + 1`
  entries distinct from every received value, certifying all of `V` proper. -/
  allProper : Bool
  /-- Initial values received from at least `t + 1` distinct senders. -/
  freqVals : List V
  deriving @[expose] DecidableEq

/-- A coordinator proposal in view `v`, carrying a proposed value and an optional justifying lock
view `certView` (`none` for a fresh unlocked proposal, `some u` for a certified lock at `u < v`). -/
structure Proposal (V : Type*) where
  /-- Proposed consensus value. -/
  val : V
  /-- Justifying certificate view (`none` when unlocked). -/
  certView : Option ℕ
  deriving @[expose] DecidableEq

/-- Selects an entry of maximum `view` from a list of `ViewLock`s, if nonempty. -/
@[expose] def pickMaxLock {V : Type*} : List (ViewLock V) → Option (ViewLock V)
  | [] => none
  | lk :: lks =>
    match pickMaxLock lks with
    | none => some lk
    | some best => if best.view ≤ lk.view then some lk else some best

/-- `pickMaxLock lks = none` if and only if `lks` is empty. -/
theorem pickMaxLock_eq_none_iff {V : Type*} {lks : List (ViewLock V)} :
    pickMaxLock lks = none ↔ lks = [] := by
  cases lks with
  | nil => simp only [pickMaxLock]
  | cons lk lks =>
    simp only [pickMaxLock, reduceCtorEq, iff_false]
    split <;> (try split_ifs) <;> simp

/-- Every lock returned by `pickMaxLock lks` belongs to `lks`. -/
theorem pickMaxLock_mem {V : Type*} {lks : List (ViewLock V)} {best : ViewLock V}
    (h : pickMaxLock lks = some best) : best ∈ lks := by
  induction lks generalizing best with
  | nil => cases h
  | cons lk lks ih =>
    simp only [pickMaxLock] at h
    split at h
    · exact Option.some.inj h ▸ List.mem_cons_self
    · next _ hrec =>
      split_ifs at h <;> cases h
      exacts [List.mem_cons_self, List.mem_cons_of_mem lk (ih hrec)]

/-- Every lock in `lks` has view at most that of the lock returned by `pickMaxLock lks`. -/
theorem pickMaxLock_le {V : Type*} {lks : List (ViewLock V)} {best : ViewLock V}
    (h : pickMaxLock lks = some best) : ∀ lk ∈ lks, lk.view ≤ best.view := by
  induction lks generalizing best with
  | nil => simp only [pickMaxLock, reduceCtorEq] at h
  | cons hd tl ih =>
    simp only [pickMaxLock] at h
    simp only [List.mem_cons, forall_eq_or_imp]
    split at h
    · next hrec =>
      cases h
      simp [pickMaxLock_eq_none_iff.1 hrec]
    · next _ hrec =>
      have htl := ih hrec
      split_ifs at h with hle <;> cases h
      · exact ⟨le_rfl, fun lk hlk => (htl lk hlk).trans hle⟩
      · exact ⟨by omega, htl⟩

end Cslib.Distributed.PartialSynchrony
