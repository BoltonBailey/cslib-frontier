/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.SetAgreement.AtomicSnapshot.Machine
public import CslibFrontier.Computability.Distributed.ConcurrentObjects.Progress.Basic
import CslibFrontier.Computability.Distributed.SetAgreement.AtomicSnapshot.StepFacts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wait-free `O(n²)` step and shared-register operation complexity

Defines `remainingSteps`, `remainingRegOps`, `remainingRegReads`, `remainingRegWrites`,
`isRegAccessStep`, `isRegReadStep`, `isRegWriteStep`, `SnapshotEvent.isStepOf`,
`countMatchingSteps`, and `snapshotProgressSystem`, proving reachable `O(n²)` per-process wait-free
completion bounds for both solo runs (`exists_solo_completion`) and arbitrarily interleaved
concurrent executions (`interleaved_step_bounds`, `interleaved_step_count_le_quad_of_reachable`,
`snapshotProgressSystem_isWaitFree`, [AfekAttiyaDolevGafniMerrittShavit1993], Lemma 3.4, p. 10).

## Main definitions

* `Cslib.Distributed.SetAgreement.remainingSteps`,
  `Cslib.Distributed.SetAgreement.remainingRegOps`,
  `Cslib.Distributed.SetAgreement.remainingRegReads`,
  `Cslib.Distributed.SetAgreement.remainingRegWrites`,
  `Cslib.Distributed.SetAgreement.isRegAccessStep`,
  `Cslib.Distributed.SetAgreement.isRegReadStep`,
  `Cslib.Distributed.SetAgreement.isRegWriteStep`,
  `Cslib.Distributed.SetAgreement.SnapshotEvent.isStepOf`,
  `Cslib.Distributed.SetAgreement.countMatchingSteps`: per-process termination potentials (`O(n²)`)
  and trace-level step/read/write counters.
* `Cslib.Distributed.SetAgreement.snapshotProgressSystem`: `ConcurrentObjects.ProgressSystem`
  packaging of `snapshotLTS`.

## Main results

* `Cslib.Distributed.SetAgreement.rem_length_le_of_reachable`,
  `Cslib.Distributed.SetAgreement.remainingSteps_le_quad`,
  `Cslib.Distributed.SetAgreement.remainingSteps_le_quad_of_reachable`: reachability invariant and
  `2n² + 4n + 3` upper bound.
* `Cslib.Distributed.SetAgreement.remainingSteps_invokeScan`,
  `Cslib.Distributed.SetAgreement.remainingSteps_invokeUpdate`,
  `Cslib.Distributed.SetAgreement.remainingRegOps_invokeScan`,
  `Cslib.Distributed.SetAgreement.remainingRegOps_invokeUpdate`,
  `Cslib.Distributed.SetAgreement.remainingRegReads_writes_invokeScan`,
  `Cslib.Distributed.SetAgreement.remainingRegReads_writes_invokeUpdate`: initial step, read, and
  write counts upon invocation.
* `Cslib.Distributed.SetAgreement.proc_eq_of_other_event`,
  `Cslib.Distributed.SetAgreement.remainingSteps_eq_of_other`,
  `Cslib.Distributed.SetAgreement.remainingSteps_lt_of_step`,
  `Cslib.Distributed.SetAgreement.step_enabled_of_not_idle`,
  `Cslib.Distributed.SetAgreement.exists_solo_completion`: non-interference and solo termination.
* `Cslib.Distributed.SetAgreement.interleaved_step_bounds`,
  `Cslib.Distributed.SetAgreement.interleaved_step_count_le_quad_of_reachable`,
  `Cslib.Distributed.SetAgreement.snapshotProgressSystem_isWaitFree`: interleaved `O(n²)` step,
  read, and write bounds and `ProgressSystem.IsWaitFree` wait-freedom.
-/

public section

namespace Cslib.Distributed.SetAgreement

open Finset

/-! ### Wait-free `O(n²)` step complexity (`Lemma 3.4`) -/

/-- Remaining protocol steps (including local loop-boundary evaluations) for process `i` to finish
its current operation (`0` when `idle`). -/
@[expose]
def remainingSteps {P Data : Type*} (ord : ScanOrder P) :
    ProcSnapshotState P Data → ℕ
  | .idle => 0
  | .readyToWrite _ _ _ => 1
  | .scanning st =>
    let n := ord.elems.length
    let remIters := n - #st.moved
    let iterRem :=
      match st.phase with
      | .collectA => st.rem.length + n + 2
      | .collectB => st.rem.length + 1
    let writeStep := match st.mode with | .external => 0 | .embedded _ => 1
    remIters * (2 * n + 2) + iterRem + writeStep

/-- Remaining shared-register operations (`Read` or `Write`, excluding purely local transitions)
for process `i` to finish its current operation (`0` when `idle`). -/
@[expose]
def remainingRegOps {P Data : Type*} (ord : ScanOrder P) :
    ProcSnapshotState P Data → ℕ
  | .idle => 0
  | .readyToWrite _ _ _ => 1
  | .scanning st =>
    let n := ord.elems.length
    let remIters := n - #st.moved
    let iterReads :=
      match st.phase with
      | .collectA => st.rem.length + n
      | .collectB => st.rem.length
    let writeOp := match st.mode with | .external => 0 | .embedded _ => 1
    remIters * (2 * n) + iterReads + writeOp

/-- Remaining shared-register `Read` operations for process `i` to finish its current operation. -/
@[expose]
def remainingRegReads {P Data : Type*} (ord : ScanOrder P) :
    ProcSnapshotState P Data → ℕ
  | .idle | .readyToWrite _ _ _ => 0
  | .scanning st =>
    let n := ord.elems.length
    let remIters := n - #st.moved
    let iterReads :=
      match st.phase with
      | .collectA => st.rem.length + n
      | .collectB => st.rem.length
    remIters * (2 * n) + iterReads

/-- Remaining shared-register `Write` operations (`0` for scans/idle, `1` for pending updates). -/
@[expose]
def remainingRegWrites {P Data : Type*} : ProcSnapshotState P Data → ℕ
  | .idle => 0
  | .readyToWrite _ _ _ => 1
  | .scanning st => match st.mode with | .external => 0 | .embedded _ => 1

/-- Whether transition `stepSnapshot ord dInit s (.step i)` performs a shared-register `Read`. -/
@[expose]
def isRegReadStep {P Data : Type*} (s : SnapshotState P Data) (i : P) : Bool :=
  match s.proc i with
  | .scanning st => match st.rem with | _ :: _ => true | [] => false
  | _ => false

/-- Whether transition `stepSnapshot ord dInit s (.step i)` performs a shared-register `Write`. -/
@[expose]
def isRegWriteStep {P Data : Type*} (s : SnapshotState P Data) (i : P) : Bool :=
  match s.proc i with
  | .readyToWrite _ _ _ => true
  | _ => false

/-- Whether transition `stepSnapshot ord dInit s (.step i)` performs a shared-register `Read` or
`Write` (`true`) versus a local loop evaluation (`false`). -/
@[expose]
def isRegAccessStep {P Data : Type*} (s : SnapshotState P Data) (i : P) : Bool :=
  match s.proc i with
  | .idle => false
  | .readyToWrite _ _ _ => true
  | .scanning st =>
    match st.rem with
    | _ :: _ => true
    | [] => false

private theorem remainingRegOps_eq_add {P Data : Type*} (ord : ScanOrder P)
    (ps : ProcSnapshotState P Data) :
    remainingRegOps ord ps = remainingRegReads ord ps + remainingRegWrites ps := by
  cases ps with
  | idle | readyToWrite _ _ _ => rfl
  | scanning st => cases st.phase <;> cases st.mode <;> rfl

private theorem isRegAccessStep_ite_eq_add {P Data : Type*} (s : SnapshotState P Data) (i : P) :
    (if isRegAccessStep s i then 1 else 0) =
      (if isRegReadStep s i then 1 else 0) + (if isRegWriteStep s i then 1 else 0) := by
  cases hpi : s.proc i with
  | idle | readyToWrite _ _ _ => simp [isRegAccessStep, isRegReadStep, isRegWriteStep, hpi]
  | scanning st =>
    cases hrem : st.rem <;> simp [isRegAccessStep, isRegReadStep, isRegWriteStep, hpi, hrem]

/-- Computable test for whether an event is an atomic `.step i` transition of process `i` (requiring
only `[DecidableEq P]`, not `[DecidableEq Data]`). -/
@[expose]
def SnapshotEvent.isStepOf {P Data : Type*} [DecidableEq P] (i : P) :
    SnapshotEvent P Data → Bool
  | .step j => decide (j = i)
  | .invokeScan _ | .invokeUpdate _ _ => false

/-- Count enabled transitions along `(s, evs)` satisfying `pred curState ev = true` (stopping at the
first disabled `none` transition). -/
@[expose]
def countMatchingSteps {P Data : Type*} [Fintype P] [DecidableEq P] (ord : ScanOrder P)
    (dInit : Data) (pred : SnapshotState P Data → SnapshotEvent P Data → Bool) :
    SnapshotState P Data → List (SnapshotEvent P Data) → ℕ
  | _, [] => 0
  | s, ev :: rest =>
    match stepSnapshot ord dInit s ev with
    | none => 0
    | some s' => (if pred s ev then 1 else 0) + countMatchingSteps ord dInit pred s' rest

/-- Unbounded sequence-numbered single-writer step for #7504 (after
[Afek et al., Lemma 3.4, p. 10][AfekAttiyaDolevGafniMerrittShavit1993]): in every state with
`st.rem.length ≤ n`, `remainingSteps` is at most `(2n + 2)(n + 1) + 1 = 2n² + 4n + 3` where
`n = Fintype.card P`. -/
theorem remainingSteps_le_quad {P Data : Type*} [Fintype P] (ord : ScanOrder P)
    (ps : ProcSnapshotState P Data)
    (hrem : ∀ st, ps = .scanning st → st.rem.length ≤ ord.elems.length) :
    remainingSteps ord ps ≤
      (2 * Fintype.card P + 2) * (Fintype.card P + 1) + 1 := by
  have hn := ord.length_eq_card
  cases ps with
  | idle | readyToWrite _ _ _ => simp only [remainingSteps]; omega
  | scanning st =>
    have hr := hrem st rfl
    simp only [remainingSteps]
    have hmul : (ord.elems.length - #st.moved) * (2 * ord.elems.length + 2) ≤
        ord.elems.length * (2 * ord.elems.length + 2) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    cases st.phase <;> cases st.mode <;> dsimp only <;> nlinarith

/-- Reachability invariant for `ActiveScan.rem`: in every `SnapshotReachable` configuration, every
scanning process has at most `ord.elems.length` registers left to read in its current collect. -/
theorem rem_length_le_of_reachable {P Data : Type*} [Fintype P] [DecidableEq P]
    (ord : ScanOrder P) (dInit : Data) {s : SnapshotState P Data}
    (hreach : SnapshotReachable ord dInit s) :
    ∀ i st, s.proc i = .scanning st → st.rem.length ≤ ord.elems.length := by
  have hstep : (snapshotLTS ord dInit).TrInv
      (fun u => ∀ i st, u.proc i = .scanning st → st.rem.length ≤ ord.elems.length) := by
    intro u ev v htr hinv i st hst
    rcases eq_or_ne i ev.actor with rfl | hne
    · rcases ev with j | ⟨j, val⟩ | j
      · obtain ⟨-, rfl⟩ := stepSnapshot_invokeScan_eq htr
        exact (by simpa [SnapshotEvent.actor] using hst) ▸ le_rfl
      · obtain ⟨-, rfl⟩ := stepSnapshot_invokeUpdate_eq htr
        exact (by simpa [SnapshotEvent.actor] using hst) ▸ le_rfl
      · change stepSnapshot ord dInit u (.step j) = some v at htr
        simp only [SnapshotEvent.actor] at hst
        unfold stepSnapshot at htr
        cases hpj : u.proc j with
        | idle => simp [hpj] at htr
        | readyToWrite _ _ _ =>
          obtain rfl := Option.some.inj (by simpa only [hpj] using htr)
          simp at hst
        | scanning st₀ =>
          have hlen₀ := hinv j st₀ hpj
          have hfin (snap : P → Data) (hv : finishScan u j st₀.mode st₀.opId snap = v) : False := by
            subst hv
            cases hmode : st₀.mode <;>
              simp only [finishScan, hmode, Function.update_self, reduceCtorEq] at hst
          simp only [hpj] at htr
          cases hrem : st₀.rem with
          | cons k rest =>
            cases hph : st₀.phase <;>
              · obtain rfl := Option.some.inj (by simpa only [hph, hrem] using htr)
                simp only [Function.update_self, ProcSnapshotState.scanning.injEq] at hst
                rw [← hst]
                simp only [hrem, List.length_cons] at hlen₀
                exact le_of_lt hlen₀
          | nil =>
            cases hph : st₀.phase with
            | collectA =>
              obtain rfl := Option.some.inj (by simpa only [hph, hrem] using htr)
              simp only [Function.update_self, ProcSnapshotState.scanning.injEq] at hst
              exact hst ▸ le_rfl
            | collectB =>
              simp only [hph, hrem] at htr
              split_ifs at htr with hclean
              · exact (hfin _ (Option.some.inj htr)).elim
              · cases hfind : (ord.elems.find? fun k =>
                    decide ((st₀.collectAVal k).seq ≠ (st₀.collectBVal k).seq ∧
                      k ∈ st₀.moved)) with
                | some k =>
                  exact (hfin _ (Option.some.inj (by simpa only [hfind] using htr))).elim
                | none =>
                  obtain rfl := Option.some.inj (by simpa only [hfind] using htr)
                  simp only [Function.update_self, ProcSnapshotState.scanning.injEq] at hst
                  exact hst ▸ le_rfl
    · obtain ⟨⟨_, hproc⟩, -⟩ := stepSnapshot_effect htr
      rw [hproc, Function.update_of_ne hne] at hst
      exact hinv i st hst
  obtain ⟨tr, hmtr⟩ := hreach
  exact Cslib.LTS.mtrInv_of_trInv hstep _ tr s hmtr (fun _ _ h => nomatch h)

/-- Reachable quadratic upper bound (after
[Afek et al., Lemma 3.4, p. 10][AfekAttiyaDolevGafniMerrittShavit1993]): in every
`SnapshotReachable` configuration, `remainingSteps ord (s.proc i)` is at most
`(2n + 2)(n + 1) + 1 = 2n² + 4n + 3`. -/
theorem remainingSteps_le_quad_of_reachable {P Data : Type*} [Fintype P] [DecidableEq P]
    (ord : ScanOrder P) (dInit : Data) {s : SnapshotState P Data}
    (hreach : SnapshotReachable ord dInit s) (i : P) :
    remainingSteps ord (s.proc i) ≤
      (2 * Fintype.card P + 2) * (Fintype.card P + 1) + 1 :=
  remainingSteps_le_quad ord (s.proc i) (rem_length_le_of_reachable ord dInit hreach i)

/-- Immediately after `invokeScan i`, `remainingSteps` equals `(2n + 2)(n + 1)`. -/
theorem remainingSteps_invokeScan {P Data : Type*} [Fintype P] [DecidableEq P] (ord : ScanOrder P)
    (dInit : Data) {s s' : SnapshotState P Data} {i : P}
    (h : stepSnapshot ord dInit s (.invokeScan i) = some s') :
    remainingSteps ord (s'.proc i) = (2 * Fintype.card P + 2) * (Fintype.card P + 1) := by
  obtain ⟨-, rfl⟩ := stepSnapshot_invokeScan_eq h
  simp only [Function.update_self, remainingSteps, card_empty, Nat.sub_zero, ord.length_eq_card]
  ring

/-- Immediately after `invokeUpdate i val`, `remainingSteps` equals `(2n + 2)(n + 1) + 1`. -/
theorem remainingSteps_invokeUpdate {P Data : Type*} [Fintype P] [DecidableEq P]
    (ord : ScanOrder P) (dInit : Data) {s s' : SnapshotState P Data} {i : P} {val : Data}
    (h : stepSnapshot ord dInit s (.invokeUpdate i val) = some s') :
    remainingSteps ord (s'.proc i) = (2 * Fintype.card P + 2) * (Fintype.card P + 1) + 1 := by
  obtain ⟨-, rfl⟩ := stepSnapshot_invokeUpdate_eq h
  simp only [Function.update_self, remainingSteps, card_empty, Nat.sub_zero, ord.length_eq_card]
  ring

/-- Immediately after `invokeScan i`, `remainingRegReads` equals `2 * n * (n + 1)` and
`remainingRegWrites` equals `0`. -/
theorem remainingRegReads_writes_invokeScan {P Data : Type*} [Fintype P] [DecidableEq P]
    (ord : ScanOrder P) (dInit : Data) {s s' : SnapshotState P Data} {i : P}
    (h : stepSnapshot ord dInit s (.invokeScan i) = some s') :
    remainingRegReads ord (s'.proc i) = 2 * Fintype.card P * (Fintype.card P + 1) ∧
      remainingRegWrites (s'.proc i) = 0 := by
  obtain ⟨-, rfl⟩ := stepSnapshot_invokeScan_eq h
  refine ⟨?_, by simp [remainingRegWrites]⟩
  simp only [Function.update_self, remainingRegReads, card_empty, Nat.sub_zero, ord.length_eq_card]
  ring

/-- Immediately after `invokeUpdate i val`, `remainingRegReads` equals `2 * n * (n + 1)` and
`remainingRegWrites` equals `1`. -/
theorem remainingRegReads_writes_invokeUpdate {P Data : Type*} [Fintype P] [DecidableEq P]
    (ord : ScanOrder P) (dInit : Data) {s s' : SnapshotState P Data} {i : P} {val : Data}
    (h : stepSnapshot ord dInit s (.invokeUpdate i val) = some s') :
    remainingRegReads ord (s'.proc i) = 2 * Fintype.card P * (Fintype.card P + 1) ∧
      remainingRegWrites (s'.proc i) = 1 := by
  obtain ⟨-, rfl⟩ := stepSnapshot_invokeUpdate_eq h
  refine ⟨?_, by simp [remainingRegWrites]⟩
  simp only [Function.update_self, remainingRegReads, card_empty, Nat.sub_zero, ord.length_eq_card]
  ring

/-- Unbounded sequence-numbered single-writer step for #7504 (after
[Afek et al., Lemma 3.4, p. 10][AfekAttiyaDolevGafniMerrittShavit1993]): immediately after
`invokeScan i`, `remainingRegOps` equals `2 * n * (n + 1)` (`O(n²)` shared-register reads, bounded
across subsequent interleaved steps by `interleaved_step_bounds`). -/
theorem remainingRegOps_invokeScan {P Data : Type*} [Fintype P] [DecidableEq P] (ord : ScanOrder P)
    (dInit : Data) {s s' : SnapshotState P Data} {i : P}
    (h : stepSnapshot ord dInit s (.invokeScan i) = some s') :
    remainingRegOps ord (s'.proc i) = 2 * Fintype.card P * (Fintype.card P + 1) := by
  obtain ⟨hr, hw⟩ := remainingRegReads_writes_invokeScan ord dInit h
  rw [remainingRegOps_eq_add, hr, hw, Nat.add_zero]

/-- Unbounded sequence-numbered single-writer step for #7504 (after
[Afek et al., Lemma 3.4, p. 10][AfekAttiyaDolevGafniMerrittShavit1993]): immediately after
`invokeUpdate i val`, `remainingRegOps` equals `2 * n * (n + 1) + 1` (`O(n²)` shared-register reads
plus `1` write, bounded across subsequent interleaved steps by `interleaved_step_bounds`). -/
theorem remainingRegOps_invokeUpdate {P Data : Type*} [Fintype P] [DecidableEq P]
    (ord : ScanOrder P) (dInit : Data) {s s' : SnapshotState P Data} {i : P} {val : Data}
    (h : stepSnapshot ord dInit s (.invokeUpdate i val) = some s') :
    remainingRegOps ord (s'.proc i) = 2 * Fintype.card P * (Fintype.card P + 1) + 1 := by
  obtain ⟨hr, hw⟩ := remainingRegReads_writes_invokeUpdate ord dInit h
  rw [remainingRegOps_eq_add, hr, hw]

/-- Any event performed by another process `j ≠ i` leaves `i`'s local state and `remainingSteps`
completely unchanged. -/
theorem proc_eq_of_other_event {P Data : Type*} [Fintype P] [DecidableEq P] (ord : ScanOrder P)
    (dInit : Data) {s s' : SnapshotState P Data} {ev : SnapshotEvent P Data} {i : P}
    (hne : ev ≠ .invokeScan i ∧ (∀ v, ev ≠ .invokeUpdate i v) ∧ ev ≠ .step i)
    (h : stepSnapshot ord dInit s ev = some s') :
    s'.proc i = s.proc i := by
  obtain ⟨⟨ps, hproc⟩, -⟩ := stepSnapshot_effect h
  rw [hproc, Function.update_of_ne]
  rcases ev with j | ⟨j, v⟩ | j <;> rintro rfl
  exacts [hne.1 rfl, hne.2.1 v rfl, hne.2.2 rfl]

theorem remainingSteps_eq_of_other {P Data : Type*} [Fintype P] [DecidableEq P] (ord : ScanOrder P)
    (dInit : Data) {s s' : SnapshotState P Data} {ev : SnapshotEvent P Data} {i : P}
    (hne : ev ≠ .invokeScan i ∧ (∀ v, ev ≠ .invokeUpdate i v) ∧ ev ≠ .step i)
    (h : stepSnapshot ord dInit s ev = some s') :
    remainingSteps ord (s'.proc i) = remainingSteps ord (s.proc i) :=
  congrArg (remainingSteps ord) (proc_eq_of_other_event ord dInit hne h)

/-- An unsuccessful double collect with no second-move process adds at least one new process to
`st.moved`, strictly increasing `#st.moved`. -/
private theorem card_moved_lt_of_restart {P Data : Type*} [Fintype P] [DecidableEq P]
    (ord : ScanOrder P) (st : ActiveScan P Data)
    (hdirty : ¬ ∀ k : P, (st.collectAVal k).seq = (st.collectBVal k).seq)
    (hfind : (ord.elems.find? fun k =>
        decide ((st.collectAVal k).seq ≠ (st.collectBVal k).seq ∧ k ∈ st.moved)) = none) :
    #st.moved <
      #(st.moved ∪ univ.filter fun k => (st.collectAVal k).seq ≠ (st.collectBVal k).seq) := by
  push Not at hdirty
  obtain ⟨k₀, hk₀_ne⟩ := hdirty
  have hk₀_not_moved : k₀ ∉ st.moved := fun hm =>
    List.find?_eq_none.mp hfind k₀ (ord.complete k₀) (decide_eq_true ⟨hk₀_ne, hm⟩)
  have hsub : insert k₀ st.moved ⊆
      st.moved ∪ univ.filter fun k => (st.collectAVal k).seq ≠ (st.collectBVal k).seq :=
    insert_subset (mem_union_right _ (mem_filter.mpr ⟨mem_univ k₀, hk₀_ne⟩)) subset_union_left
  have hins : #st.moved < #(insert k₀ st.moved) := by
    rw [card_insert_of_notMem hk₀_not_moved]
    omega
  exact hins.trans_le (card_le_card hsub)

private theorem step_potentials_bound {P Data : Type*} [Fintype P] [DecidableEq P]
    (ord : ScanOrder P) (dInit : Data) {s s' : SnapshotState P Data} {i : P}
    (h : stepSnapshot ord dInit s (.step i) = some s') :
    remainingSteps ord (s'.proc i) < remainingSteps ord (s.proc i) ∧
      remainingRegReads ord (s'.proc i) + (if isRegReadStep s i then 1 else 0) ≤
        remainingRegReads ord (s.proc i) ∧
      remainingRegWrites (s'.proc i) + (if isRegWriteStep s i then 1 else 0) ≤
        remainingRegWrites (s.proc i) := by
  unfold stepSnapshot at h
  cases hpi : s.proc i with
  | idle => simp [hpi] at h
  | readyToWrite opId val snap =>
    obtain rfl := Option.some.inj (by simpa only [hpi] using h)
    simp [isRegReadStep, isRegWriteStep, hpi, remainingSteps, remainingRegReads,
      remainingRegWrites]
  | scanning st =>
    simp only [hpi] at h
    cases hrem : st.rem with
    | cons j rest =>
      cases hph : st.phase <;>
        · obtain rfl := Option.some.inj (by simpa only [hph, hrem] using h)
          simp only [isRegReadStep, isRegWriteStep, hpi, hrem, ↓reduceIte, Bool.false_eq_true,
            Function.update_self, remainingSteps, remainingRegReads, remainingRegWrites, hph,
            List.length_cons]
          cases st.mode <;> dsimp only <;> refine ⟨by omega, by omega, by omega⟩
    | nil =>
      cases hph : st.phase with
      | collectA =>
        obtain rfl := Option.some.inj (by simpa only [hph, hrem] using h)
        simp only [isRegReadStep, isRegWriteStep, hpi, hrem, Bool.false_eq_true, ↓reduceIte,
          Function.update_self, remainingSteps, remainingRegReads, remainingRegWrites, hph,
          List.length_nil]
        cases st.mode <;> dsimp only <;> refine ⟨by omega, by omega, by omega⟩
      | collectB =>
        have hfin (snap : P → Data) (hs' : finishScan s i st.mode st.opId snap = s') :
            remainingSteps ord (s'.proc i) < remainingSteps ord (.scanning st) ∧
              remainingRegReads ord (s'.proc i) + (if isRegReadStep s i then 1 else 0) ≤
                remainingRegReads ord (.scanning st) ∧
              remainingRegWrites (s'.proc i) + (if isRegWriteStep s i then 1 else 0) ≤
                remainingRegWrites (.scanning st) := by
          subst hs'
          unfold finishScan
          cases hmode : st.mode <;>
            simp only [isRegReadStep, isRegWriteStep, hpi, hrem, hmode, Bool.false_eq_true,
              ↓reduceIte, Function.update_self, remainingSteps, remainingRegReads,
              remainingRegWrites, hph, List.length_nil] <;>
            refine ⟨by omega, by omega, by omega⟩
        simp only [hph, hrem] at h
        split_ifs at h with hclean
        · exact hfin _ (Option.some.inj h)
        · cases hfind : (ord.elems.find? fun k =>
              decide ((st.collectAVal k).seq ≠ (st.collectBVal k).seq ∧ k ∈ st.moved)) with
          | some k => exact hfin _ (Option.some.inj (by simpa only [hfind] using h))
          | none =>
            obtain rfl := Option.some.inj (by simpa only [hfind] using h)
            set changed := univ.filter fun k => (st.collectAVal k).seq ≠ (st.collectBVal k).seq
            have hcard_lt : #st.moved < #(st.moved ∪ changed) :=
              card_moved_lt_of_restart ord st hclean hfind
            have hcard_ub := ord.length_eq_card.symm ▸ card_le_univ (st.moved ∪ changed)
            have hrem_lt : ord.elems.length - #(st.moved ∪ changed) + 1 ≤
                ord.elems.length - #st.moved := by omega
            have hmul₁ := Nat.mul_le_mul_right (2 * ord.elems.length + 2) hrem_lt
            have hmul₂ := Nat.mul_le_mul_right (2 * ord.elems.length) hrem_lt
            simp only [isRegReadStep, isRegWriteStep, hpi, hrem, Bool.false_eq_true, ↓reduceIte,
              Function.update_self, remainingSteps, remainingRegReads, remainingRegWrites, hph,
              List.length_nil, Nat.add_zero]
            cases st.mode <;> dsimp only <;> refine ⟨by nlinarith, by nlinarith, by omega⟩

/-- Unbounded sequence-numbered single-writer step for #7504 (after
[Afek et al., Lemma 3.4, p. 10][AfekAttiyaDolevGafniMerrittShavit1993]): every atomic `.step i` of
an active process `i` strictly decreases `remainingSteps ord (s.proc i)`, and decreases
`remainingRegOps` whenever a shared register is accessed (`isRegAccessStep`). -/
theorem remainingSteps_lt_of_step {P Data : Type*} [Fintype P] [DecidableEq P] (ord : ScanOrder P)
    (dInit : Data) {s s' : SnapshotState P Data} {i : P}
    (h : stepSnapshot ord dInit s (.step i) = some s') :
    remainingSteps ord (s'.proc i) < remainingSteps ord (s.proc i) ∧
      remainingRegOps ord (s'.proc i) + (if isRegAccessStep s i then 1 else 0) ≤
        remainingRegOps ord (s.proc i) := by
  obtain ⟨hs_lt, hr_le, hw_le⟩ := step_potentials_bound ord dInit h
  rw [remainingRegOps_eq_add ord (s'.proc i), remainingRegOps_eq_add ord (s.proc i),
    isRegAccessStep_ite_eq_add s i]
  exact ⟨hs_lt, by omega⟩

/-- Whenever `s.proc i ≠ .idle`, `.step i` is enabled (`stepSnapshot ord dInit s (.step i)` returns
`some s'`). -/
theorem step_enabled_of_not_idle {P Data : Type*} [Fintype P] [DecidableEq P] (ord : ScanOrder P)
    (dInit : Data) (s : SnapshotState P Data) (i : P) (hact : s.proc i ≠ .idle) :
    ∃ s', stepSnapshot ord dInit s (.step i) = some s' := by
  unfold stepSnapshot
  cases hpi : s.proc i with
  | idle => exact absurd hpi hact
  | readyToWrite opId val snap =>
    simp only [hpi]
    exact ⟨_, rfl⟩
  | scanning st =>
    simp only [hpi]
    cases st.phase <;> cases st.rem <;> first | exact ⟨_, rfl⟩ | split_ifs
    · exact ⟨_, rfl⟩
    · cases (ord.elems.find? fun k =>
          decide ((st.collectAVal k).seq ≠ (st.collectBVal k).seq ∧ k ∈ st.moved)) <;>
        exact ⟨_, rfl⟩

/-- Unbounded sequence-numbered single-writer step for #7504 (after
[Afek et al., Lemma 3.4, p. 10][AfekAttiyaDolevGafniMerrittShavit1993]): from any state `s`, running
process `i` alone drives `i` to `.idle` in at most `remainingSteps ord (s.proc i)` transitions. -/
theorem exists_solo_completion {P Data : Type*} [Fintype P] [DecidableEq P] (ord : ScanOrder P)
    (dInit : Data) (s : SnapshotState P Data) (i : P) :
    ∃ (k : ℕ) (s' : SnapshotState P Data),
      k ≤ remainingSteps ord (s.proc i) ∧
      (snapshotLTS ord dInit).MTr s (List.replicate k (.step i)) s' ∧
      s'.proc i = .idle := by
  by_cases hact : s.proc i = .idle
  · exact ⟨0, s, Nat.zero_le _, Cslib.LTS.MTr.refl, hact⟩
  · obtain ⟨s₁, hs₁⟩ := step_enabled_of_not_idle ord dInit s i hact
    have hlt := (remainingSteps_lt_of_step ord dInit hs₁).1
    obtain ⟨k, s', hk_le, hmtr, hidle⟩ := exists_solo_completion ord dInit s₁ i
    exact ⟨k + 1, s', by omega, List.replicate_succ .. ▸ Cslib.LTS.MTr.stepL hs₁ hmtr, hidle⟩
termination_by remainingSteps ord (s.proc i)

/-- Concurrent interleaved `O(n²)` step, shared-register-access, read, and write bounds (after
[Afek et al., Lemma 3.4, p. 10][AfekAttiyaDolevGafniMerrittShavit1993]): across any arbitrarily
interleaved `snapshotLTS` trace `evs` containing no re-invocation by `i`, the counts of `i`'s
`.step i` transitions, total shared-register accesses, shared-register reads, and shared-register
writes are bounded by `remainingSteps`, `remainingRegOps`, `remainingRegReads`, and
`remainingRegWrites` respectively. -/
theorem interleaved_step_bounds {P Data : Type*} [Fintype P] [DecidableEq P]
    (ord : ScanOrder P) (dInit : Data) {s s' : SnapshotState P Data}
    {evs : List (SnapshotEvent P Data)} {i : P}
    (hmtr : (snapshotLTS ord dInit).MTr s evs s')
    (hno_inv : ∀ ev ∈ evs, ev ≠ .invokeScan i ∧ ∀ v, ev ≠ .invokeUpdate i v) :
    remainingSteps ord (s'.proc i) + evs.countP (SnapshotEvent.isStepOf i) ≤
        remainingSteps ord (s.proc i) ∧
      remainingRegOps ord (s'.proc i) +
        countMatchingSteps ord dInit (fun st ev => ev.isStepOf i && isRegAccessStep st i)
          s evs ≤ remainingRegOps ord (s.proc i) ∧
      remainingRegReads ord (s'.proc i) +
        countMatchingSteps ord dInit (fun st ev => ev.isStepOf i && isRegReadStep st i)
          s evs ≤ remainingRegReads ord (s.proc i) ∧
      remainingRegWrites (s'.proc i) +
        countMatchingSteps ord dInit (fun st ev => ev.isStepOf i && isRegWriteStep st i)
          s evs ≤ remainingRegWrites (s.proc i) := by
  induction hmtr with
  | refl => simp [countMatchingSteps]
  | @stepL u ev v rest w htr _ ih =>
    have hno_tl : ∀ e ∈ rest, e ≠ .invokeScan i ∧ ∀ val, e ≠ .invokeUpdate i val :=
      fun e he => hno_inv e (List.mem_cons_of_mem ev he)
    obtain ⟨ih_s, ih_o, ih_r, ih_w⟩ := ih hno_tl
    obtain ⟨hni_scan, hni_upd⟩ := hno_inv ev List.mem_cons_self
    by_cases hev : ev = .step i
    · subst hev
      have htr' : stepSnapshot ord dInit u (.step i) = some v := htr
      obtain ⟨_, ho_le⟩ := remainingSteps_lt_of_step ord dInit htr'
      obtain ⟨hs_lt, hr_le, hw_le⟩ := step_potentials_bound ord dInit htr'
      have hstepT : (SnapshotEvent.step i : SnapshotEvent P Data).isStepOf i = true := by
        simp [SnapshotEvent.isStepOf]
      simp only [List.countP_cons, countMatchingSteps, htr', hstepT, ↓reduceIte, Bool.true_and]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · have htr' : stepSnapshot ord dInit u ev = some v := htr
      have hne : ev ≠ .invokeScan i ∧ (∀ val, ev ≠ .invokeUpdate i val) ∧ ev ≠ .step i :=
        ⟨hni_scan, hni_upd, hev⟩
      have hpeq := proc_eq_of_other_event ord dInit hne htr'
      have hstepF : ev.isStepOf i = false := by
        cases ev with
        | invokeScan _ | invokeUpdate _ _ => rfl
        | step j =>
          have hji : j ≠ i := fun h => hev (h ▸ rfl)
          simp [SnapshotEvent.isStepOf, hji]
      simp only [List.countP_cons, countMatchingSteps, htr', hstepF, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add, hpeq] at ih_s ih_o ih_r ih_w ⊢
      exact ⟨ih_s, ih_o, ih_r, ih_w⟩

/-- Reachable concurrent interleaved step bound: starting from any `SnapshotReachable` state `s`,
across any arbitrarily interleaved trace `evs` with no re-invocation by `i`, process `i` executes at
most `(2n + 2)(n + 1) + 1 = 2n² + 4n + 3` `.step i` transitions. -/
theorem interleaved_step_count_le_quad_of_reachable {P Data : Type*} [Fintype P] [DecidableEq P]
    (ord : ScanOrder P) (dInit : Data) {s s' : SnapshotState P Data}
    {evs : List (SnapshotEvent P Data)} {i : P}
    (hreach : SnapshotReachable ord dInit s)
    (hmtr : (snapshotLTS ord dInit).MTr s evs s')
    (hno_inv : ∀ ev ∈ evs, ev ≠ .invokeScan i ∧ ∀ v, ev ≠ .invokeUpdate i v) :
    evs.countP (SnapshotEvent.isStepOf i) ≤
      (2 * Fintype.card P + 2) * (Fintype.card P + 1) + 1 := by
  have h1 := (interleaved_step_bounds ord dInit hmtr hno_inv).1
  have h2 := remainingSteps_le_quad_of_reachable ord dInit hreach i
  omega

universe u

private theorem snapshotProgress_invoke_only_idle {P Data : Type u} [Fintype P] [DecidableEq P]
    {ord : ScanOrder P} {dInit : Data} {s s' : SnapshotState P Data} {i : P}
    (h : stepSnapshot ord dInit s (.invokeScan i) = some s' ∨
      ∃ val, stepSnapshot ord dInit s (.invokeUpdate i val) = some s') :
    ¬ (s.proc i ≠ .idle) := fun hact => by
  rcases h with hs | ⟨_, hu⟩
  · exact hact (stepSnapshot_invokeScan_eq hs).1
  · exact hact (stepSnapshot_invokeUpdate_eq hu).1

private theorem snapshotProgress_active_after_invoke {P Data : Type u} [Fintype P] [DecidableEq P]
    {ord : ScanOrder P} {dInit : Data} {s s' : SnapshotState P Data} {i : P}
    (h : stepSnapshot ord dInit s (.invokeScan i) = some s' ∨
      ∃ val, stepSnapshot ord dInit s (.invokeUpdate i val) = some s') :
    s'.proc i ≠ .idle := by
  rcases h with hs | ⟨_, hu⟩
  · obtain ⟨-, rfl⟩ := stepSnapshot_invokeScan_eq hs
    simp
  · obtain ⟨-, rfl⟩ := stepSnapshot_invokeUpdate_eq hu
    simp

private theorem snapshotProgress_invoke_frame {P Data : Type u} [Fintype P] [DecidableEq P]
    {ord : ScanOrder P} {dInit : Data} {s s' : SnapshotState P Data} {i j : P}
    (h : stepSnapshot ord dInit s (.invokeScan i) = some s' ∨
      ∃ val, stepSnapshot ord dInit s (.invokeUpdate i val) = some s')
    (hne : j ≠ i) : s'.proc j ≠ .idle ↔ s.proc j ≠ .idle := by
  rcases h with hs | ⟨_, hu⟩
  · rw [proc_eq_of_other_event ord dInit ⟨by simp [hne.symm], by simp, by simp⟩ hs]
  · rw [proc_eq_of_other_event ord dInit ⟨by simp, by simp [hne.symm], by simp⟩ hu]

private theorem snapshotProgress_active_after_step_false {P Data : Type u} [Fintype P]
    [DecidableEq P] {ord : ScanOrder P} {dInit : Data} {s : SnapshotState P Data} {i : P}
    (hact : s.proc i ≠ .idle)
    (hfalse : (match stepSnapshot ord dInit s (.step i) with
      | none => (s, false) | some s' => (s', (s'.proc i).isIdle)).2 = false) :
    (match stepSnapshot ord dInit s (.step i) with
      | none => (s, false) | some s' => (s', (s'.proc i).isIdle)).1.proc i ≠ .idle := by
  obtain ⟨s', hs'⟩ := step_enabled_of_not_idle ord dInit s i hact
  simp only [hs'] at hfalse ⊢
  intro hidle
  rw [hidle] at hfalse
  cases hfalse

private theorem snapshotProgress_idle_after_step_true {P Data : Type u} [Fintype P]
    [DecidableEq P] {ord : ScanOrder P} {dInit : Data} {s : SnapshotState P Data} {i : P}
    (hact : s.proc i ≠ .idle)
    (htrue : (match stepSnapshot ord dInit s (.step i) with
      | none => (s, false) | some s' => (s', (s'.proc i).isIdle)).2 = true) :
    ¬ ((match stepSnapshot ord dInit s (.step i) with
      | none => (s, false) | some s' => (s', (s'.proc i).isIdle)).1.proc i ≠ .idle) := by
  obtain ⟨s', hs'⟩ := step_enabled_of_not_idle ord dInit s i hact
  simp only [hs'] at htrue ⊢
  exact not_not.mpr ((ProcSnapshotState.isIdle_eq_true _).mp htrue)

private theorem snapshotProgress_step_frame {P Data : Type u} [Fintype P] [DecidableEq P]
    {ord : ScanOrder P} {dInit : Data} {s : SnapshotState P Data} {i j : P}
    (hact : s.proc i ≠ .idle) (hne : j ≠ i) :
    (match stepSnapshot ord dInit s (.step i) with
      | none => (s, false) | some s' => (s', (s'.proc i).isIdle)).1.proc j ≠ .idle ↔
      s.proc j ≠ .idle := by
  obtain ⟨s', hs'⟩ := step_enabled_of_not_idle ord dInit s i hact
  simp only [hs']
  rw [proc_eq_of_other_event ord dInit ⟨by simp, by simp, by simp [hne.symm]⟩ hs']

/-- Package the unbounded single-writer atomic snapshot LTS as a
`ConcurrentObjects.ProgressSystem` so standard concurrent wait-freedom
(`ProgressSystem.IsWaitFree`) applies directly. -/
@[expose]
def snapshotProgressSystem {P Data : Type u} [Fintype P] [DecidableEq P]
    (ord : ScanOrder P) (dInit : Data) : ConcurrentObjects.ProgressSystem P where
  State := SnapshotState P Data
  init := SnapshotState.init dInit
  Active s i := s.proc i ≠ .idle
  Invoke s i s' :=
    stepSnapshot ord dInit s (.invokeScan i) = some s' ∨
      ∃ val, stepSnapshot ord dInit s (.invokeUpdate i val) = some s'
  step s i :=
    match stepSnapshot ord dInit s (.step i) with
    | none => (s, false)
    | some s' => (s', (s'.proc i).isIdle)
  invoke_only_idle := by exact snapshotProgress_invoke_only_idle
  active_after_invoke := by exact snapshotProgress_active_after_invoke
  invoke_frame_active := by exact snapshotProgress_invoke_frame
  active_after_step_false := by exact snapshotProgress_active_after_step_false
  idle_after_step_true := by exact snapshotProgress_idle_after_step_true
  step_frame_active := by exact snapshotProgress_step_frame

private theorem snapshotProgressSystem_waitFree_aux {P Data : Type u} [Fintype P] [DecidableEq P]
    (ord : ScanOrder P) (dInit : Data)
    (exec : (snapshotProgressSystem ord dInit).InfiniteExec) (p : P) (t₀ : ℕ)
    (hact : (exec.states t₀).proc p ≠ .idle)
    (hinf : ∀ M ≥ t₀, ∃ n ≥ M, (exec.labels n).isExec = true ∧ (exec.labels n).proc = p) :
    ∃ n ≥ t₀, exec.labels n = .exec p true := by
  classical
  have hex : ∃ d, (exec.labels (t₀ + d)).isExec = true ∧ (exec.labels (t₀ + d)).proc = p := by
    obtain ⟨n, hn, h1, h2⟩ := hinf t₀ le_rfl
    exact ⟨n - t₀, by rwa [Nat.add_sub_cancel' hn], by rwa [Nat.add_sub_cancel' hn]⟩
  let d := Nat.find hex
  have hd_spec := Nat.find_spec hex
  have hkeep : ∀ k ≤ d, (exec.states (t₀ + k)).proc p = (exec.states t₀).proc p := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_eq := ih (Nat.le_of_succ_le hk)
      have hmin := Nat.find_min hex (Nat.lt_of_succ_le hk)
      have htr := exec.valid (t₀ + k)
      rw [← Nat.add_assoc]
      cases hlbl : exec.labels (t₀ + k) with
      | invoke q =>
        rw [hlbl] at htr
        have hqp : q ≠ p := fun h => (snapshotProgressSystem ord dInit).invoke_only_idle
          (h ▸ htr) (show (exec.states (t₀ + k)).proc p ≠ .idle by rwa [hk_eq])
        rcases htr with hs | ⟨_, hu⟩
        · exact (proc_eq_of_other_event ord dInit ⟨by simp [hqp], by simp, by simp⟩ hs).trans hk_eq
        · exact (proc_eq_of_other_event ord dInit ⟨by simp, by simp [hqp], by simp⟩ hu).trans hk_eq
      | exec q done =>
        rw [hlbl] at htr hmin
        obtain ⟨hq_act, hst⟩ := htr
        obtain ⟨s', hs'⟩ := step_enabled_of_not_idle ord dInit _ _ hq_act
        simp only [snapshotProgressSystem, hs', Prod.mk.injEq] at hst
        have hqp : q ≠ p := fun h => hmin ⟨rfl, h⟩
        exact (hst.1 ▸ proc_eq_of_other_event ord dInit
          ⟨by simp, by simp, by simp [hqp]⟩ hs').trans hk_eq
  have htr_d := exec.valid (t₀ + d)
  cases hlbl : exec.labels (t₀ + d) with
  | invoke q => exact Bool.noConfusion (hlbl ▸ hd_spec).1
  | exec q done =>
    rw [hlbl] at hd_spec
    have hqp : q = p := hd_spec.2
    subst q
    cases done with
    | true => exact ⟨t₀ + d, Nat.le_add_right t₀ d, hlbl⟩
    | false =>
      rw [hlbl] at htr_d
      obtain ⟨s', hs'⟩ := step_enabled_of_not_idle ord dInit _ _ htr_d.1
      have hst := htr_d.2
      simp only [snapshotProgressSystem, hs', Prod.mk.injEq] at hst
      have hlt : remainingSteps ord ((exec.states (t₀ + d + 1)).proc p) <
          remainingSteps ord ((exec.states t₀).proc p) := by
        rw [← hst.1, ← hkeep d le_rfl]
        exact (remainingSteps_lt_of_step ord dInit hs').1
      have hact' : (exec.states (t₀ + d + 1)).proc p ≠ .idle := fun hidle => by
        have hsi := hst.2
        rw [hst.1, hidle] at hsi
        cases hsi
      obtain ⟨n, hn, hdone⟩ := snapshotProgressSystem_waitFree_aux ord dInit exec p (t₀ + d + 1)
        hact' (fun M hM => hinf M (by omega))
      exact ⟨n, by omega, hdone⟩
termination_by remainingSteps ord ((exec.states t₀).proc p)

/-- Unconditional concurrent wait-freedom of the unbounded single-writer atomic snapshot algorithm
in `ConcurrentObjects.ProgressSystem.IsWaitFree` (after
[Afek et al., Lemma 3.4, p. 10][AfekAttiyaDolevGafniMerrittShavit1993]). -/
theorem snapshotProgressSystem_isWaitFree {P Data : Type u} [Fintype P] [DecidableEq P]
    (ord : ScanOrder P) (dInit : Data) :
    (snapshotProgressSystem ord dInit).IsWaitFree :=
  fun exec p t₀ hact hinf => snapshotProgressSystem_waitFree_aux ord dInit exec p t₀ hact hinf

end Cslib.Distributed.SetAgreement
