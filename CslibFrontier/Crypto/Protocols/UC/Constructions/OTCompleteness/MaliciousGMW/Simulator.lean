/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Layout
public import CslibFrontier.Crypto.Protocols.UC.SFE
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Finite-State Simulator, `BoundedAuthState`, and Ideal-Machine Step Laws for Malicious GMW

Defines the bounded wire-operation types (`FinGateOp`, `FinWireOp`), finite simulator state
(`BoundedAuthState`), straight-line UC simulator (`maliciousGMWAuthSim`), capacity invariant
(`AuthGMWState.InBounds`), flushed SFE state (`gmwFlushedState`), and deterministic ideal-machine
step equations (`gmwIdealMachine_init`, `runFrom_gmwPollSFEStatus`, `runFrom_gmwSimFlushCorrupt`,
`gmwIdealMachine_handle_*`).

## Main definitions

* `Cslib.Crypto.Protocols.UC.FinGateOp`, `Cslib.Crypto.Protocols.UC.FinWireOp`,
  `Cslib.Crypto.Protocols.UC.BoundedAuthState`: finite-capacity wire operations and state.
* `Cslib.Crypto.Protocols.UC.GMWAuthRealQ`, `Cslib.Crypto.Protocols.UC.GMWAuthRealR`,
  `Cslib.Crypto.Protocols.UC.GMWAuthIdealQ`, `Cslib.Crypto.Protocols.UC.GMWAuthIdealR`: routed
  network query and reply types.
* `Cslib.Crypto.Protocols.UC.gmwSimSyncHonest`, `Cslib.Crypto.Protocols.UC.gmwPollSFEStatus`,
  `Cslib.Crypto.Protocols.UC.gmwSimFlushCorrupt`,
  `Cslib.Crypto.Protocols.UC.gmwSimCorruptOpenReply`,
  `Cslib.Crypto.Protocols.UC.maliciousGMWAuthSim`, `Cslib.Crypto.Protocols.UC.gmwIdealMachine`,
  `Cslib.Crypto.Protocols.UC.gmwFlushedState`: simulator, ideal machine, and flushed SFE state.

## Main results

* `Cslib.Crypto.Protocols.UC.maliciousGMWAuthSim_polyBounded`: constant `n + 2` call budget.
* `Cslib.Crypto.Protocols.UC.finWireOp_inBounds`, `Cslib.Crypto.Protocols.UC.finWireOp_roundtrip`,
  `Cslib.Crypto.Protocols.UC.BoundedAuthState.toAuthState_inBounds`,
  `Cslib.Crypto.Protocols.UC.BoundedAuthState.toAuthState_ofAuthState`: bounded round-trips.
* `Cslib.Crypto.Protocols.UC.gmwIdealMachine_init`,
  `Cslib.Crypto.Protocols.UC.runFrom_gmwPollSFEStatus`,
  `Cslib.Crypto.Protocols.UC.runFrom_gmwSimFlushCorrupt`,
  `Cslib.Crypto.Protocols.UC.gmwIdealMachine_handle_inl_mem`,
  `Cslib.Crypto.Protocols.UC.gmwIdealMachine_handle_inl_notMem`,
  `Cslib.Crypto.Protocols.UC.gmwIdealMachine_handle_inr`,
  `Cslib.Crypto.Protocols.UC.gmwIdealMachine_handle_abort`: ideal-machine transition laws.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Circuits Cslib.Probability Polynomial
open scoped MaliciousGMW

/-! ### Bounded wire operations, state, and simulator `maliciousGMWAuthSim` -/

/-- Bounded gate operation with wire indices in `Fin M`. -/
inductive FinGateOp (M : ℕ) : Type
  | const (b : Bool)
  | not (w₁ : Fin M)
  | xor (w₁ w₂ : Fin M)
  | and (w₁ w₂ : Fin M)
  deriving DecidableEq, Repr

/-- Bounded wire operation with wire indices in `Fin M`. -/
inductive FinWireOp (n M : ℕ) : Type
  | input (owner : Fin n)
  | gate (op : FinGateOp M)
  deriving DecidableEq, Repr

/-- Embed a bounded gate operation into `AuthGMWGateOp`. -/
@[expose] def FinGateOp.toGateOp {M : ℕ} : FinGateOp M → AuthGMWGateOp
  | .const b => .const b
  | .not w₁ => .not w₁.val
  | .xor w₁ w₂ => .xor w₁.val w₂.val
  | .and w₁ w₂ => .and w₁.val w₂.val

/-- Narrow an `AuthGMWGateOp` to `FinGateOp M` when all wire references lie below `M`. -/
@[expose] def FinGateOp.ofGateOp? (M : ℕ) : AuthGMWGateOp → Option (FinGateOp M)
  | .const b => some (.const b)
  | .not w₁ => if h : w₁ < M then some (.not ⟨w₁, h⟩) else none
  | .xor w₁ w₂ => if h : w₁ < M ∧ w₂ < M then some (.xor ⟨w₁, h.1⟩ ⟨w₂, h.2⟩) else none
  | .and w₁ w₂ => if h : w₁ < M ∧ w₂ < M then some (.and ⟨w₁, h.1⟩ ⟨w₂, h.2⟩) else none

/-- Embed a bounded wire operation into `AuthGMWWireOp n`. -/
@[expose] def FinWireOp.toWireOp {n M : ℕ} : FinWireOp n M → AuthGMWWireOp n
  | .input owner => .input owner
  | .gate op => .gate op.toGateOp

/-- Narrow an `AuthGMWWireOp n` to `FinWireOp n M` when all wire references lie below `M`. -/
@[expose] def FinWireOp.ofWireOp? {n : ℕ} (M : ℕ) : AuthGMWWireOp n → Option (FinWireOp n M)
  | .input owner => some (.input owner)
  | .gate op => (FinGateOp.ofGateOp? M op).map .gate

/-- Finite representation of `AuthGMWState n` with wire capacity `M`. -/
structure BoundedAuthState (n M : ℕ) : Type where
  /-- Defined logical wire values for `w : Fin M`. -/
  wires : Fin M → Option Bool := fun _ => none
  /-- Write-once input bits for `w : Fin M`. -/
  inputVal : Fin M → Fin n → Option Bool := fun _ _ => none
  /-- Write-once wire-defining votes for `w : Fin M`. -/
  wireCmd : Fin M → Fin n → Option (FinWireOp n M) := fun _ _ => none
  /-- Monotone opening votes for `w : Fin M`. -/
  openVote : Fin M → Fin n → Fin n → Bool := fun _ _ _ => false
  /-- Monotone opened flags for `w : Fin M`. -/
  opened : Fin M → Fin n → Bool := fun _ _ => false
  /-- Global abort flag. -/
  aborted : Bool := false

/-- Embed a `BoundedAuthState n M` into `AuthGMWState n` with capacity `M`. -/
@[expose] def BoundedAuthState.toAuthState {n M : ℕ} (b : BoundedAuthState n M) :
    AuthGMWState n where
  cap := M
  wires w := if h : w < M then b.wires ⟨w, h⟩ else none
  inputVal w j := if h : w < M then b.inputVal ⟨w, h⟩ j else none
  wireCmd w j := if h : w < M then (b.wireCmd ⟨w, h⟩ j).map FinWireOp.toWireOp else none
  openVote w r j := if h : w < M then b.openVote ⟨w, h⟩ r j else false
  opened w r := if h : w < M then b.opened ⟨w, h⟩ r else false
  aborted := b.aborted

/-- Project an `AuthGMWState n` to `BoundedAuthState n M` by restricting wires to `Fin M`. -/
@[expose] def BoundedAuthState.ofAuthState {n : ℕ} (M : ℕ) (s : AuthGMWState n) :
    BoundedAuthState n M where
  wires w := s.wires w.val
  inputVal w j := s.inputVal w.val j
  wireCmd w j := (s.wireCmd w.val j).bind (FinWireOp.ofWireOp? M)
  openVote w r j := s.openVote w.val r j
  opened w r := s.opened w.val r
  aborted := s.aborted

/-- Network queries exposed to the dummy adversary of `maliciousGMWAuthProtocol`. -/
abbrev GMWAuthRealQ (n wIn : ℕ) : Type :=
  RoutedNetQ n (SFEInput (BitString wIn)) (Unit ⊕ RoutedNetQ n (AuthGMWInput n) (AuthGMWBackQ n))

/-- Network replies exposed to the dummy adversary of `maliciousGMWAuthProtocol`. -/
abbrev GMWAuthRealR (n wOut : ℕ) : Type :=
  RoutedNetR (SFEOutput (BitString wOut)) (Unit ⊕ RoutedNetR AuthGMWOutput (AuthGMWBackR n))

/-- Network queries made by `maliciousGMWAuthSim` to `fsfe`. -/
abbrev GMWAuthIdealQ (n wIn : ℕ) : Type :=
  RoutedNetQ n (SFEInput (BitString wIn)) (SFEBackdoor n)

/-- Network replies received by `maliciousGMWAuthSim` from `fsfe`. -/
abbrev GMWAuthIdealR (n wOut : ℕ) : Type :=
  RoutedNetR (SFEOutput (BitString wOut)) (SFEBackdoorReply n)

/-- Synchronize honest parties' canonical votes and dummy `false` input commitments into `a`
according to `fsfe`'s `submitted` bitvector. -/
@[expose] def gmwSimSyncHonest {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut))
    (Cset : Finset (Fin n)) (submitted : Fin n → Bool) (a : AuthGMWState n) : AuthGMWState n where
  cap := a.cap
  wires := a.wires
  inputVal w j :=
    if j ∉ Cset ∧ submitted j = true then
      if h : w < n * wIn then
        if (finProdFinEquiv.symm ⟨w, h⟩).1 = j then some false else none
      else none
    else a.inputVal w j
  wireCmd w j :=
    if j ∉ Cset ∧ submitted j = true then gmwSpecOp n wIn wOut C w else a.wireCmd w j
  openVote w r j :=
    if j ∉ Cset ∧ submitted j = true then decide (w ∈ gmwPartyOpenWires n wIn wOut C r)
    else a.openVote w r j
  opened := a.opened
  aborted := a.aborted

/-- Poll `fsfe`'s backdoor status flags. -/
@[expose] def gmwPollSFEStatus {n wIn wOut : ℕ} :
    ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut)) (SFEStatus n) := do
  let r ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut) (.inr .query)
  match r with
  | .inr (.status st) => pure st
  | _ => pure ⟨fun _ => false, fun _ => false, false⟩

/-- Submit each corrupted party's extracted `BitString wIn` input to `fsfe`. -/
@[expose] def gmwSimFlushCorruptAux {n wIn wOut : ℕ} (Cset : Finset (Fin n))
    (a : AuthGMWState n) :
    List (Fin n) → ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut)) Unit
  | [] => pure ()
  | c :: cs => do
    if c ∈ Cset then
      let x : BitString wIn := fun k => (a.inputVal (gmwInputWire n wIn c k) c).getD false
      let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
        (.inl (c, .input x))
      gmwSimFlushCorruptAux Cset a cs
    else
      gmwSimFlushCorruptAux Cset a cs

/-- Submit all corrupted parties' committed inputs from `a` to `fsfe`. -/
@[expose] def gmwSimFlushCorrupt {n wIn wOut : ℕ} (Cset : Finset (Fin n)) (a : AuthGMWState n) :
    ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut)) Unit :=
  gmwSimFlushCorruptAux Cset a (List.finRange n)

/-- Compute the simulated `queryOpen w` reply for a corrupted party `i ∈ Cset` when
`Cset ≠ Finset.univ`: `gmwZeroBarrier` yields `false`, masked output wires read party `i`'s
ideal output from `fsfe`, and unopened wires return `aborted` or `none`. -/
@[expose] def gmwSimCorruptOpenReply {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (a : AuthGMWState n) (i : Fin n)
    (w : ℕ) : ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut))
      (Option AuthGMWOutput) :=
  if w < a.cap ∧ a.opened w i then
    if w = gmwZeroBarrier n wIn then
      pure (some (.opened false))
    else if h : gmwOutBase n wIn C ≤ w ∧ w < gmwCapVal n wIn wOut C then do
      let r ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
        (.inl (i, .query))
      let j := (finProdFinEquiv.symm (⟨w - gmwOutBase n wIn C, by
        rw [gmwCapVal_eq] at h
        omega⟩ : Fin (n * wOut))).2
      match r with
      | .inl (some (.output y)) => pure (some (.opened (y j)))
      | _ => pure ((a.wires w).map .opened)
    else
      pure ((a.wires w).map .opened)
  else if a.aborted then
    pure (some .aborted)
  else
    pure none

/-- Straight-line finite-state UC simulator for `maliciousGMWAuthProtocol` against
`fsfe (MPC.circuitFunctionality n wIn wOut C)`. Its internal state is a `BoundedAuthState` of fixed
capacity `gmwCapVal n wIn wOut C` (independent of `κ`). -/
@[expose] def maliciousGMWAuthSim (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    Adversary n (GMWAuthRealQ n wIn) (GMWAuthRealR n wOut)
      (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut) := fun _ Cset => {
  State := BoundedAuthState n (gmwCapVal n wIn wOut C)
  init := pure {}
  handle q b :=
    let M := gmwCapVal n wIn wOut C
    if Cset = Finset.univ then
      match q with
      | .inl _ => pure (.inl none, b)
      | .inr (.inl ()) => pure (.inr (.inl ()), b)
      | .inr (.inr (.inl (i, x))) =>
        let (rep, a') := b.toAuthState.onInput i x
        pure (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a')
      | .inr (.inr (.inr bq)) =>
        let (rep, a') := b.toAuthState.onBackdoor bq
        pure (.inr (.inr (.inr rep)), BoundedAuthState.ofAuthState M a')
    else
      match q with
      | .inl _ => pure (.inl none, b)
      | .inr (.inl ()) => pure (.inr (.inl ()), b)
      | .inr (.inr (.inl (i, x))) =>
        if i ∈ Cset then do
          let st ← gmwPollSFEStatus
          let a₁ := gmwSimSyncHonest C Cset st.submitted b.toAuthState
          match x with
          | .queryOpen w => do
            let rep ← gmwSimCorruptOpenReply C a₁ i w
            return (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₁)
          | _ =>
            let (rep, a₂) := a₁.onInput i x
            return (.inr (.inr (.inl rep)), BoundedAuthState.ofAuthState M a₂)
        else
          pure (.inr (.inr (.inl none)), b)
      | .inr (.inr (.inr bq)) => do
        let st ← gmwPollSFEStatus
        let a₁ := gmwSimSyncHonest C Cset st.submitted b.toAuthState
        match bq with
        | .abort => do
          let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
            (.inr .abort)
          return (.inr (.inr (.inr .ack)),
            BoundedAuthState.ofAuthState M { a₁ with aborted := true })
        | .deliverOpen w r =>
          let (_, a₂) := a₁.onBackdoor (.deliverOpen w r)
          let sync : ProbOracleComp (netSpec (GMWAuthIdealQ n wIn) (GMWAuthIdealR n wOut)) Unit :=
            if a₂.opened w r && !a₁.opened w r then do
              gmwSimFlushCorrupt Cset a₁
              if r ∈ Cset ∨ (gmwPartyOpenWires n wIn wOut C r).all (a₂.opened · r) then do
                let _ ← queryNet (NetQ := GMWAuthIdealQ n wIn) (NetR := GMWAuthIdealR n wOut)
                  (.inr (.deliver r))
                pure ()
              else pure ()
            else pure ()
          do
            sync
            return (.inr (.inr (.inr .ack)), BoundedAuthState.ofAuthState M a₂)
        | _ =>
          let (rep, a₂) := a₁.onBackdoor bq
          return (.inr (.inr (.inr rep)), BoundedAuthState.ofAuthState M a₂)
}

private theorem isQueryBounded_gmwPollSFEStatus {n wIn wOut : ℕ} :
    OracleComp.IsQueryBounded (gmwPollSFEStatus (n := n) (wIn := wIn) (wOut := wOut)) 1 :=
  ((OracleComp.IsCostBounded.query _).bind fun r => by
    rcases r with _ | (_ | _) <;> exact .pure _ 0).mono (by omega)

private theorem isQueryBounded_gmwSimFlushCorruptAux {n wIn wOut : ℕ}
    (Cset : Finset (Fin n)) (a : AuthGMWState n) (L : List (Fin n)) :
    OracleComp.IsQueryBounded (gmwSimFlushCorruptAux (wIn := wIn) (wOut := wOut) Cset a L)
      L.length := by
  induction L with
  | nil => exact .pure _ 0
  | cons _ _ ih =>
    dsimp only [gmwSimFlushCorruptAux]
    split_ifs
    · exact ((OracleComp.IsCostBounded.query _).bind fun _ => ih).mono (by simp [Nat.add_comm])
    · exact ih.mono (Nat.le_succ _)

private theorem isQueryBounded_gmwSimCorruptOpenReply {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (a : AuthGMWState n) (i : Fin n)
    (w : ℕ) :
    OracleComp.IsQueryBounded (gmwSimCorruptOpenReply (wIn := wIn) (wOut := wOut) C a i w) 1 := by
  dsimp only [gmwSimCorruptOpenReply]
  split_ifs <;> try exact .pure _ 1
  exact ((OracleComp.IsCostBounded.query _).bind fun r => by
    rcases r with (_ | (_ | _)) | _ <;> exact .pure _ 0).mono (by omega)

/-- `maliciousGMWAuthSim` makes at most `n + 2` ideal queries per activation. -/
theorem maliciousGMWAuthSim_polyBounded (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) :
    (maliciousGMWAuthSim n wIn wOut C).PolyBounded (Polynomial.C (n + 2)) := fun _ Cset => by
  rw [Polynomial.eval_C]
  refine ⟨.pure _ _, fun q b => ?_⟩
  dsimp only [maliciousGMWAuthSim, StateT.run]
  split_ifs
  · rcases q with _ | ⟨⟨⟩ | ⟨⟨_, _⟩ | _⟩⟩ <;> exact .pure _ _
  · rcases q with _ | ⟨⟨⟩ | ⟨⟨i, x⟩ | bq⟩⟩ <;> try exact .pure _ _
    · dsimp only
      split_ifs
      · refine (isQueryBounded_gmwPollSFEStatus.bind fun _ => ?_).mono (by omega : 1 + 1 ≤ n + 2)
        cases x with
        | queryOpen w =>
          exact ((isQueryBounded_gmwSimCorruptOpenReply C _ i w).bind fun _ => .pure _ 0).mono
            (by omega)
        | _ => exact .pure _ 1
      · exact .pure _ _
    · dsimp only
      refine (isQueryBounded_gmwPollSFEStatus.bind fun st => ?_).mono
        (by omega : 1 + (n + 1) ≤ n + 2)
      cases bq with
      | abort => exact ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega)
      | deliverOpen _ _ =>
        refine (OracleComp.IsCostBounded.bind ?_ fun _ => .pure _ 0).mono
          (by omega : (n + 1) + 0 ≤ n + 1)
        have hfl : OracleComp.IsQueryBounded (gmwSimFlushCorrupt (wIn := wIn) (wOut := wOut)
            Cset (gmwSimSyncHonest C Cset st.submitted b.toAuthState)) n := by
          simpa [gmwSimFlushCorrupt] using isQueryBounded_gmwSimFlushCorruptAux
            (wIn := wIn) (wOut := wOut) Cset _ (List.finRange n)
        split_ifs
        · exact hfl.bind fun _ =>
            ((OracleComp.IsCostBounded.query _).bind fun _ => .pure _ 0).mono (by omega : 1 + 0 ≤ 1)
        · exact hfl.bind fun _ => .pure _ 1
        · exact .pure _ (n + 1)
      | _ => exact .pure _ (n + 1)

/-! ### `InBounds` and `BoundedAuthState` roundtrip -/

/-- State invariant ensuring all active wire entries of `s : AuthGMWState n` lie strictly below `M`.
-/
structure AuthGMWState.InBounds {n : ℕ} (M : ℕ) (s : AuthGMWState n) : Prop where
  /-- State capacity equals `M`. -/
  cap_eq : s.cap = M
  /-- Wires at index `≥ M` are undefined. -/
  wires_ge : ∀ w, M ≤ w → s.wires w = none
  /-- Input bits at index `≥ M` are undefined. -/
  inputVal_ge : ∀ w j, M ≤ w → s.inputVal w j = none
  /-- Wire commands at index `≥ M` are undefined. -/
  wireCmd_ge : ∀ w j, M ≤ w → s.wireCmd w j = none
  /-- Every stored wire command references only wire IDs `< M`. -/
  wireCmd_op : ∀ w j op, s.wireCmd w j = some op → op.inBounds M = true
  /-- Open votes at index `≥ M` are `false`. -/
  openVote_ge : ∀ w r j, M ≤ w → s.openVote w r j = false
  /-- Opened flags at index `≥ M` are `false`. -/
  opened_ge : ∀ w r, M ≤ w → s.opened w r = false

/-- Every `FinWireOp n M` embeds into an `InBounds M` `AuthGMWWireOp n`. -/
theorem finWireOp_inBounds {n M : ℕ} (op : FinWireOp n M) :
    op.toWireOp.inBounds M = true := by
  cases op with
  | input _ => rfl
  | gate g =>
    cases g <;> simp [FinWireOp.toWireOp, FinGateOp.toGateOp,
      AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds]

/-- `FinWireOp.ofWireOp? M` inverts `FinWireOp.toWireOp` on `InBounds M` wire operations. -/
theorem finWireOp_roundtrip {n M : ℕ} {op : AuthGMWWireOp n} (h : op.inBounds M = true) :
    (FinWireOp.ofWireOp? M op).map FinWireOp.toWireOp = some op := by
  cases op with
  | input _ => rfl
  | gate g =>
    cases g <;>
      simp_all [AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds, FinWireOp.ofWireOp?,
        FinGateOp.ofGateOp?, FinWireOp.toWireOp, FinGateOp.toGateOp]

/-- Every `BoundedAuthState n M` embeds as an `InBounds M` `AuthGMWState n`. -/
theorem BoundedAuthState.toAuthState_inBounds {n M : ℕ} (b : BoundedAuthState n M) :
    b.toAuthState.InBounds M where
  cap_eq := rfl
  wires_ge w hw := by simp [BoundedAuthState.toAuthState, Nat.not_lt.mpr hw]
  inputVal_ge w j hw := by simp [BoundedAuthState.toAuthState, Nat.not_lt.mpr hw]
  wireCmd_ge w j hw := by simp [BoundedAuthState.toAuthState, Nat.not_lt.mpr hw]
  wireCmd_op w j op hop := by
    simp only [BoundedAuthState.toAuthState] at hop
    split_ifs at hop with hw
    obtain ⟨fop, _, rfl⟩ := Option.map_eq_some_iff.mp hop
    exact finWireOp_inBounds fop
  openVote_ge w r j hw := by simp [BoundedAuthState.toAuthState, Nat.not_lt.mpr hw]
  opened_ge w r hw := by simp [BoundedAuthState.toAuthState, Nat.not_lt.mpr hw]

private theorem ite_lt_eq_self {α : Type} {M : ℕ} {f : ℕ → α} {d : α}
    (h : ∀ w, M ≤ w → f w = d) (w : ℕ) : (if w < M then f w else d) = f w := by
  by_cases hw : w < M
  · exact ite_eq_left hw
  · exact (ite_eq_right hw).trans (h w (Nat.le_of_not_lt hw)).symm

/-- `BoundedAuthState.toAuthState ∘ BoundedAuthState.ofAuthState` is the identity on `InBounds`
states. -/
theorem BoundedAuthState.toAuthState_ofAuthState {n M : ℕ} {s : AuthGMWState n}
    (hs : s.InBounds M) :
    (BoundedAuthState.ofAuthState M s).toAuthState = s := by
  obtain ⟨hcap, hwg, hig, hcg, hco, hovg, hog⟩ := hs
  cases s with | mk cap wires inputVal wireCmd openVote opened aborted =>
    dsimp only at hcap hwg hig hcg hco hovg hog
    subst hcap
    simp only [BoundedAuthState.toAuthState, BoundedAuthState.ofAuthState]
    congr 1
    · exact funext (ite_lt_eq_self hwg)
    · exact funext fun w => funext fun j => ite_lt_eq_self (fun w hw => hig w j hw) w
    · funext w j
      split_ifs with h
      · cases hc : wireCmd w j with
        | none => rfl
        | some op => simpa [Option.bind_some] using finWireOp_roundtrip (hco w j op hc)
      · exact (hcg w j (Nat.le_of_not_lt h)).symm
    · exact funext fun w => funext fun r => funext fun j =>
        ite_lt_eq_self (fun w hw => hovg w r j hw) w
    · exact funext fun w => funext fun r => ite_lt_eq_self (fun w hw => hog w r hw) w

/-- `AuthGMWState.onInput` preserves `InBounds M`. -/
theorem AuthGMWState.InBounds.onInput {n M : ℕ} {s : AuthGMWState n} (hs : s.InBounds M)
    (i : Fin n) (x : AuthGMWInput n) : (s.onInput i x).2.InBounds M := by
  have hne : ∀ {w w' : ℕ}, w < s.cap → M ≤ w' → w' ≠ w := fun h1 h2 => by
    have := hs.cap_eq
    omega
  cases x <;> dsimp only [AuthGMWState.onInput]
  · split_ifs with h1 _
    · exact { hs with
        inputVal_ge := fun w' j hw' => by simp [hne h1.1 hw', hs.inputVal_ge w' j hw']
        wireCmd_ge := fun w' j hw' => by simp [hne h1.1 hw', hs.wireCmd_ge w' j hw']
        wireCmd_op := fun w' j op hop => by
          dsimp only at hop
          split_ifs at hop
          · exact Option.some.inj hop ▸ rfl
          · exact hs.wireCmd_op w' j op hop }
    · exact { hs with
        wireCmd_ge := fun w' j hw' => by simp [hne h1.1 hw', hs.wireCmd_ge w' j hw']
        wireCmd_op := fun w' j op hop => by
          dsimp only at hop
          split_ifs at hop
          · exact Option.some.inj hop ▸ rfl
          · exact hs.wireCmd_op w' j op hop }
    · exact hs
  · split_ifs with h1
    · exact { hs with
        wireCmd_ge := fun w' j hw' => by simp [hne h1.1 hw', hs.wireCmd_ge w' j hw']
        wireCmd_op := fun w' j op' hop' => by
          dsimp only at hop'
          split_ifs at hop'
          · exact Option.some.inj hop' ▸ hs.cap_eq ▸ h1.2.1
          · exact hs.wireCmd_op w' j op' hop' }
    · exact hs
  · split_ifs with h1
    · exact { hs with
        openVote_ge := fun w' r' j hw' => by simp [hne h1 hw', hs.openVote_ge w' r' j hw'] }
    · exact hs
  · split_ifs <;> exact hs
  · split_ifs <;> exact hs

/-- `AuthGMWState.onBackdoor` preserves `InBounds M`. -/
theorem AuthGMWState.InBounds.onBackdoor {n M : ℕ} {s : AuthGMWState n} (hs : s.InBounds M)
    (bq : AuthGMWBackQ n) : (s.onBackdoor bq).2.InBounds M := by
  have hne : ∀ {w w' : ℕ}, w < s.cap → M ≤ w' → w' ≠ w := fun h1 h2 => by
    have := hs.cap_eq
    omega
  cases bq <;> dsimp only [AuthGMWState.onBackdoor] <;> try split_ifs with h <;> try exact hs
  · cases s.evalWireOp _ _ with
    | none => exact hs
    | some _ =>
      exact { hs with wires_ge := fun w' hw' => by simp [hne h.1 hw', hs.wires_ge w' hw'] }
  · exact { hs with opened_ge := fun w' r' hw' => by simp [hne h.1 hw', hs.opened_ge w' r' hw'] }
  · exact { hs with }

/-- `gmwSimSyncHonest` preserves `InBounds (gmwCapVal n wIn wOut C)`. -/
theorem gmwSimSyncHonest_inBounds {n wIn wOut : ℕ}
    {C : Circuit Boolean.signature (n * wIn) (n * wOut)} {Cset : Finset (Fin n)}
    {sub : Fin n → Bool} {a : AuthGMWState n} (ha : a.InBounds (gmwCapVal n wIn wOut C)) :
    (gmwSimSyncHonest C Cset sub a).InBounds (gmwCapVal n wIn wOut C) where
  cap_eq := ha.cap_eq
  wires_ge := ha.wires_ge
  inputVal_ge w j hw := by
    dsimp only [gmwSimSyncHonest]
    split_ifs with _ h2
    · exact absurd (gmwWireSpec_inBounds (C := C) (mem_gmwWireSpec_input_iff.mpr ⟨h2, rfl⟩)).1
        (Nat.not_lt.mpr hw)
    · rfl
    · rfl
    · exact ha.inputVal_ge w j hw
  wireCmd_ge w j hw := by
    dsimp only [gmwSimSyncHonest]
    split_ifs
    · cases hop : gmwSpecOp n wIn wOut C w <;> first | rfl | grind
    · exact ha.wireCmd_ge w j hw
  wireCmd_op w j op hop := by
    dsimp only [gmwSimSyncHonest] at hop
    split_ifs at hop
    · grind
    · exact ha.wireCmd_op w j op hop
  openVote_ge w r j hw := by
    dsimp only [gmwSimSyncHonest]
    split_ifs
    · exact decide_eq_false fun _ => by grind
    · exact ha.openVote_ge w r j hw
  opened_ge := ha.opened_ge

/-! ### Ideal-machine transition laws and flushed SFE state -/

/-- Routed ideal-world interactive machine executing `fsfe` with `maliciousGMWAuthSim`. -/
abbrev gmwIdealMachine (n wIn wOut : ℕ)
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n)) :=
  execMachine (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
    (maliciousGMWAuthSim n wIn wOut C) κ Cset

/-- Initial state of `gmwIdealMachine`. -/
theorem gmwIdealMachine_init {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n)) :
    (gmwIdealMachine n wIn wOut C κ Cset).init = pure ({}, {}) := by
  dsimp only [gmwIdealMachine, execMachine, Machine.link, Machine.comp, corruptRouter,
    liftAdversary, Machine.liftRight, IdealFunctionality.toProtocol, fsfe, maliciousGMWAuthSim]
  simp only [pure_bind]

/-- Polling `gmwPollSFEStatus` against `fsfe` returns `sfe.status` without mutating state. -/
theorem runFrom_gmwPollSFEStatus {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (sfe : SFEState n (BitString wIn)) :
    (corruptRouter Cset ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
      (liftNet (gmwPollSFEStatus (n := n) (wIn := wIn) (wOut := wOut))) sfe =
      pure (sfe.status, sfe) := by
  dsimp only [gmwPollSFEStatus, liftNet]
  uc_norm

private theorem runFrom_gmwSimFlushCorruptAux {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (a : AuthGMWState n) (L : List (Fin n)) (sfe : SFEState n (BitString wIn)) :
    (corruptRouter Cset ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
      (liftNet (gmwSimFlushCorruptAux (wIn := wIn) (wOut := wOut) Cset a L)) sfe =
      pure ((), { sfe with
        inputs := fun i =>
          if (sfe.inputs i).isSome then sfe.inputs i
          else if i ∈ Cset ∧ i ∈ L then
            some (fun k => (a.inputVal (gmwInputWire n wIn i k) i).getD false)
          else none }) := by
  induction L generalizing sfe with
  | nil =>
    cases sfe with | mk ins del ab =>
      dsimp only [gmwSimFlushCorruptAux, liftNet]
      uc_norm
      congr 3
      funext i
      by_cases hi : ins i = none
      · simp [hi]
      · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hi
        simp [hv]
  | cons c cs ih =>
    dsimp only [gmwSimFlushCorruptAux]
    split_ifs with hc
    · dsimp only [liftNet, queryNet] at ih ⊢
      uc_norm [corruptRouter_fsfe_handle_inl_run _ _ hc, ih]
      cases sfe with | mk ins del ab =>
        dsimp only [SFEState.input]
        split_ifs with hcn <;>
          (congr 3
           funext i
           by_cases hic : i = c
           · subst hic
             by_cases hi : ins i = none
             · simp [hi, hc] at hcn ⊢
             · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hi
               simp [hv] at hcn ⊢
           · simp [hic])
    · rw [ih]
      cases sfe with | mk ins del ab =>
        congr 3
        funext i
        by_cases hic : i = c <;> simp [hic, hc]

/-- Ideal SFE state produced by flushing all corrupted parties' committed inputs from `a`. -/
@[expose] def gmwFlushedState {n wIn : ℕ} (Cset : Finset (Fin n)) (a : AuthGMWState n)
    (sfe : SFEState n (BitString wIn)) : SFEState n (BitString wIn) :=
  { sfe with
    inputs := fun i =>
      if (sfe.inputs i).isSome then sfe.inputs i
      else if i ∈ Cset ∧ i ∈ List.finRange n then
        some (fun k => (a.inputVal (gmwInputWire n wIn i k) i).getD false)
      else none }

/-- Running `gmwSimFlushCorrupt` against `fsfe` transitions `sfe` to `gmwFlushedState`. -/
theorem runFrom_gmwSimFlushCorrupt {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (a : AuthGMWState n) (sfe : SFEState n (BitString wIn)) :
    (corruptRouter Cset ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
      (liftNet (gmwSimFlushCorrupt (wIn := wIn) (wOut := wOut) Cset a)) sfe =
      pure ((), gmwFlushedState Cset a sfe) :=
  runFrom_gmwSimFlushCorruptAux C κ Cset a (List.finRange n) sfe

/-- `gmwFlushedState` leaves every honest party's ideal input slot unchanged. -/
theorem gmwFlushedState_inputs_honest {n wIn : ℕ} (Cset : Finset (Fin n)) (a : AuthGMWState n)
    (sfe : SFEState n (BitString wIn)) {h : Fin n} (hh : h ∉ Cset) :
    (gmwFlushedState Cset a sfe).inputs h = sfe.inputs h := by
  dsimp only [gmwFlushedState]
  cases sfe.inputs h <;> simp [hh]

/-- `gmwFlushedState` preserves an already-submitted corrupted party's ideal input and otherwise
fills it from `a`'s committed input wire values. -/
theorem gmwFlushedState_inputs_corrupt {n wIn : ℕ} (Cset : Finset (Fin n)) (a : AuthGMWState n)
    (sfe : SFEState n (BitString wIn)) {c : Fin n} (hc : c ∈ Cset) :
    (gmwFlushedState Cset a sfe).inputs c =
      (sfe.inputs c).or (some (fun k => (a.inputVal (gmwInputWire n wIn c k) c).getD false)) := by
  dsimp only [gmwFlushedState]
  cases sfe.inputs c <;> simp [hc]

/-- If every honest party has submitted, `gmwFlushedState` has all parties submitted. -/
theorem gmwFlushedState_allSubmitted {n wIn : ℕ} (Cset : Finset (Fin n)) (a : AuthGMWState n)
    (sfe : SFEState n (BitString wIn))
    (hhon : ∀ h ∉ Cset, (sfe.inputs h).isSome = true) :
    (gmwFlushedState Cset a sfe).allSubmitted = true := by
  simp only [SFEState.allSubmitted, decide_eq_true_eq]
  intro i
  by_cases hi : i ∈ Cset
  · rw [gmwFlushedState_inputs_corrupt Cset a sfe hi]
    cases sfe.inputs i <;> rfl
  · rw [gmwFlushedState_inputs_honest Cset a sfe hi]
    exact hhon i hi

/-- Party-port query to a corrupted party on `gmwIdealMachine` is a no-op returning `none`. -/
theorem gmwIdealMachine_handle_inl_mem {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∈ Cset) (x : SFEInput (BitString wIn))
    (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) (sfe : SFEState n (BitString wIn)) :
    ((gmwIdealMachine n wIn wOut C κ Cset).handle (.inl (i, x))).run (b, sfe) =
      pure (none, (b, sfe)) := by
  dsimp only [gmwIdealMachine]
  rw [execMachine_handle_inl_of_mem _ _ _ _ hi]
  rfl

/-- Party-port query to an honest party on `gmwIdealMachine` steps `SFEState.input`. -/
theorem gmwIdealMachine_handle_inl_notMem {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    {i : Fin n} (hi : i ∉ Cset) (x : SFEInput (BitString wIn))
    (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) (sfe : SFEState n (BitString wIn)) :
    ((gmwIdealMachine n wIn wOut C κ Cset).handle (.inl (i, x))).run (b, sfe) =
      pure ((SFEState.input (MPC.circuitFunctionality n wIn wOut C) i x sfe).1,
        (b, (SFEState.input (MPC.circuitFunctionality n wIn wOut C) i x sfe).2)) := by
  refine (execMachine_handle_inl_of_notMem
    (fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol
    (maliciousGMWAuthSim n wIn wOut C) κ Cset hi x (b, sfe)).trans ?_
  dsimp only [IdealFunctionality.toProtocol, fsfe, StateT.run]
  uc_norm

/-- Adversary-port step on `gmwIdealMachine` runs `maliciousGMWAuthSim` against `fsfe`. -/
theorem gmwIdealMachine_handle_inr {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) (Cset : Finset (Fin n))
    (q : GMWAuthRealQ n wIn)
    (b : BoundedAuthState n (gmwCapVal n wIn wOut C)) (sfe : SFEState n (BitString wIn)) :
    ((gmwIdealMachine n wIn wOut C κ Cset).handle (.inr q)).run (b, sfe) =
      (fun (((r, sA), sP) :
          (GMWAuthRealR n wOut × BoundedAuthState n (gmwCapVal n wIn wOut C)) ×
            SFEState n (BitString wIn)) =>
        (r, (sA, sP))) <$>
        (corruptRouter Cset
          ((fsfe (MPC.circuitFunctionality n wIn wOut C)).toProtocol κ Cset)).runFrom
          (liftNet (((maliciousGMWAuthSim n wIn wOut C κ Cset).handle q).run b)) sfe := rfl

/-- Backdoor abort step on `gmwIdealMachine` when `Cset ≠ Finset.univ`: polls `fsfe`'s status,
aborts `fsfe`, and updates the simulator's bounded auth state with `aborted := true`. -/
theorem gmwIdealMachine_handle_abort {n wIn wOut : ℕ}
    (C : Circuit Boolean.signature (n * wIn) (n * wOut)) (κ : ℕ) {Cset : Finset (Fin n)}
    (hne : Cset ≠ Finset.univ) (b : BoundedAuthState n (gmwCapVal n wIn wOut C))
    (sfe : SFEState n (BitString wIn)) :
    ((gmwIdealMachine n wIn wOut C κ Cset).handle (.inr (.inr (.inr (.inr .abort))))).run (b, sfe) =
      pure (.inr (.inr (.inr .ack)),
        (BoundedAuthState.ofAuthState (gmwCapVal n wIn wOut C)
          { gmwSimSyncHonest C Cset sfe.status.submitted b.toAuthState with aborted := true },
         { sfe with aborted := true })) := by
  rw [gmwIdealMachine_handle_inr]
  dsimp only [maliciousGMWAuthSim, StateT.run, liftNet, queryNet]
  rw [ite_eq_right hne]
  uc_norm [runFrom_gmwPollSFEStatus, corruptRouter_fsfe_handle_inr_run]

end Cslib.Crypto.Protocols.UC

end
