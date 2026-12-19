/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Space.HopcroftPaulValiant.Parameters
public import CslibFrontier.Computability.Pebbling.Descending
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplayCheckedGate
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleSearchCorrect
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.PebblingWords
public import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.SavitchWalk
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import
  CslibFrontier.Computability.Complexity.Classes.Space.HopcroftPaulValiant.Internal.DescendingEval
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.InitialChunkCorrect
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplaySupplierBounds
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.QueryReplaySupplierTotal
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.BlockComputation.ScheduleReadSearchSpace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.BitWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.ListSlice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.CallBounds
import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.QueryMachine.FirstHalt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Foundations.Data.Nat.Log2
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Internal Hopcroft–Paul–Valiant `QueryMachine` evaluator, space certificates, and trace bounds

Four-phase caller state (`HpvWalk`, `HpvMem`, `HpvState`), composed `QueryMachine`
(`hpvEvalMachine`, `hpvEvalEnc`), linear-space certificates, and `hpvAllowance` trace bounds.

## Main definitions

* `Cslib.Complexity.HopcroftPaulValiant.Internal.HpvState`,
  `Cslib.Complexity.HopcroftPaulValiant.Internal.encHpv`: four-phase caller state and encoding.
* `Cslib.Complexity.HopcroftPaulValiant.Internal.hpvStartState`,
  `Cslib.Complexity.HopcroftPaulValiant.Internal.hpvEvalMachine`,
  `Cslib.Complexity.HopcroftPaulValiant.Internal.hpvEvalEnc`,
  `Cslib.Complexity.HopcroftPaulValiant.Internal.hpvConstK`: initial state, composed machine,
  encoding, and workspace allowance constant.

## Main results

* `Cslib.Complexity.HopcroftPaulValiant.Internal.hpvEvalMachine_query_inSpace`,
  `Cslib.Complexity.HopcroftPaulValiant.Internal.hpvEvalMachine_next_inSpace`,
  `Cslib.Complexity.HopcroftPaulValiant.Internal.hpvEvalMachine_halted_inSpace`: linear-space
  certificates for `hpvEvalMachine`.
* `Cslib.Complexity.HopcroftPaulValiant.Internal.hpvEvalMachine_run`: halting, root
  classification, and `hpvAllowance` space proof from a descending-DAG black-pebbling witness.
-/

public section

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Turing.MultiTapePTM.BlockComputation
open Cslib.Pebbling Cslib.Reachability
open scoped Cslib.Complexity ScheduleSearch ScheduleRead QueryReplay.Assignments
  QueryReplay.Supplier RootDecision

namespace Cslib.Complexity.HopcroftPaulValiant.Internal

attribute [local fun_prop] Descending.budget_diffIndex Descending.budget_getD_diffIndex
  Descending.budget_lookup Descending.budget_erase

@[local fun_prop]
private theorem budget_bitsBne {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}
    {u v : α → List Bool} (hu : ComputableInSpaceWithOutput u encIn encBits Bs)
    (hv : ComputableInSpaceWithOutput v encIn encBits Bs) :
    ComputableInSpaceWithOutput (fun x => u x != v x) encIn encBool Bs :=
  (budget_boolNot (budget_decideEq hu hv)).of_enc_eq fun x =>
    congrArg encBool <| Bool.eq_iff_iff.mpr (by simp [bne])

/-! ### Block-dependency DAG children, edge predicate, and checked replay gate -/

private def dagChild (k σ q : ℕ) : ℕ → Fin (k * 3 + 1) → ℕ
  | 0, _ => 0
  | n + 1, a =>
    if n < q then
      Fin.cases n (fun p =>
        let hd := finProdFinEquiv.symm p
        (ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩).elim 0 (· + 1)) a
    else 0

private theorem dagChild_lt (k σ q i : ℕ) (hi : 0 < i) (a : Fin (k * 3 + 1)) :
    dagChild k σ q i a < i := by
  rcases i with _ | n
  · omega
  · simp only [dagChild]
    split_ifs with hn
    · refine Fin.cases (Nat.lt_succ_self n) (fun p => ?_) a
      simp only [Fin.cases_succ]
      set hd := finProdFinEquiv.symm p
      have hspec := ScheduleRead.searchIterate_spec k (hd.1.val + 1) σ n hd.2.val n
      cases hs : ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩ with
      | none => exact Nat.succ_pos n
      | some j =>
        change match ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩ with
          | none => _ | some _ => _ at hspec
        rw [hs] at hspec
        exact Nat.succ_lt_succ hspec.1
    · exact Nat.succ_pos n

private theorem dagChild_eq_blockTree {k q : ℕ} (σ : ℕ) {n : ℕ} (hn : n < q)
    (a : Fin (k * 3 + 1)) :
    dagChild k σ q (n + 1) a =
      MultiTapePTM.BlockComputation.child (MultiTapePTM.scheduleOfNat k q σ) (n + 1) a := by
  simp only [dagChild, MultiTapePTM.BlockComputation.child, ite_eq_left hn, dite_eq_left hn]
  refine Fin.cases rfl (fun p => ?_) a
  simp only [Fin.cases_succ]
  set hd := finProdFinEquiv.symm p
  rw [show ScheduleRead.search k (hd.1.val + 1) ⟨σ, n, hd.2.val⟩ = _ from
    ScheduleRead.search_eq_lastBefore (k := k) (q := q) σ ⟨n, hn⟩ hd.1 hd.2]
  cases MultiTapePTM.lastBefore
      (MultiTapePTM.InWindow (MultiTapePTM.scheduleOfNat k q σ) hd.1
        (MultiTapePTM.portBlock (MultiTapePTM.scheduleOfNat k q σ) ⟨n, hn⟩ hd.1 hd.2))
      ⟨n, hn⟩ <;> rfl

private theorem dagChild_inSpace (k : ℕ) (a : Fin (k * 3 + 1)) :
    ComputableInSpaceWithOutput (fun p : (ℕ × ℕ × ℕ) × ℕ => dagChild k p.1.1 p.1.2.1 p.2 a)
      (encProd (encProd encNat (encProd encNat encNat)) encNat) encNat
      (fun p => (encProd (encProd encNat (encProd encNat encNat)) encNat p).length) := by
  let E := encProd (encProd encNat (encProd encNat encNat)) encNat
  have hwrap {f : (ℕ × ℕ × ℕ) × ℕ → ℕ}
      (hf : ComputableInSpaceWithOutput f E encNat fun x => (E x).length) :
      ComputableInSpaceWithOutput
        (fun x : (ℕ × ℕ × ℕ) × ℕ => if x.2 = 0 then 0 else if x.2 - 1 < x.1.2.1 then f x else 0)
        E encNat fun x => (E x).length := by space
  refine Fin.cases ?_ (fun p => ?_) a
  · refine (hwrap (f := fun x => x.2 - 1) (by space)).of_enc_eq fun ⟨⟨σ, q, _⟩, i⟩ => ?_
    cases i with | zero => rfl | succ n => by_cases hn : n < q <;> simp [dagChild, hn]
  · set hd := finProdFinEquiv.symm p
    refine (hwrap (f := fun x => (ScheduleRead.search k (hd.1.val + 1)
        ⟨x.1.1, x.2 - 1, hd.2.val⟩).elim 0 (· + 1))
      (budget_comp_linear (optionElim (encA := encNat) 0 (by space))
        (budget_comp_linear (ScheduleRead.search_inSpace k (hd.1.val + 1))
          (by space)))).of_enc_eq fun ⟨⟨σ, q, _⟩, i⟩ => ?_
    cases i with | zero => rfl | succ n => by_cases hn : n < q <;> simp [dagChild, hn, hd]

private noncomputable def dagEdge (k : ℕ) : (ℕ × ℕ × ℕ) → List Bool → List Bool → Bool :=
  fun (σ, q, pebbles) u v => wordStep (Descending.ready (dagChild k σ q)) pebbles u v
private noncomputable def dagEvalGate {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) (w : List Bool) (N b σ i : ℕ)
    (inputs : Fin (k * 3 + 1) → List Bool) : List Bool :=
  (QueryReplay.CheckedGate.machine M e).finish
    ((QueryReplay.CheckedGate.machine M e).runFrom w
      (QueryReplay.Supplier.prepareWords e ⟨N, b, σ, i - 1,
        ⟨inputs 0, fun h δ => inputs (Fin.succ (finProdFinEquiv (h, δ)))⟩⟩) b)

/-! ### Four-phase caller state, `enc_structure` encodings, and machine definition -/

/-- Savitch-walk registers `(cur, next, stepsLeft)` carried inside `HpvState`. -/
structure HpvWalk where
  /-- Current Savitch pebbling-walk state. -/
  cur : Walk.State
  /-- Pending next walk state. -/
  next : Walk.State
  /-- Remaining walk steps in phase 2. -/
  stepsLeft : ℕ

/-- Right-nested `encProd` layout for `HpvWalk`. -/
enc_structure encHpvWalk : HpvWalk where
  cur : Walk.encState, next : Walk.encState, stepsLeft : encNat

/-- Pebbling workspace registers `(src, tbl, pad)` carried inside `HpvState`. -/
structure HpvMem where
  /-- Encoded initial block view `src`. -/
  src : List Bool
  /-- Currently pebbled `(vertex, value)` table. -/
  tbl : List (ℕ × List Bool)
  /-- Zero-padding register ensuring `(q + 1)² ≤ |encHpv st|` during phase 2. -/
  pad : List Bool

/-- Right-nested `encProd` layout for `HpvMem`. -/
enc_structure encHpvMem : HpvMem where
  src : encBits, tbl : Descending.encTable, pad : encBits

/-- Caller state `(args, phase, walk, mem)` of `hpvEvaluator`. -/
structure HpvState where
  /-- Schedule-search parameters `(N, b, σ, q)`. -/
  args : ScheduleSearch.StartArgs
  /-- Control phase (`0`..`4`). -/
  phase : ℕ
  /-- Savitch-walk registers `(cur, next, stepsLeft)`. -/
  walk : HpvWalk
  /-- Pebbling workspace registers `(src, tbl, pad)`. -/
  mem : HpvMem

/-- Right-nested `encProd` layout for `HpvState`. -/
enc_structure encHpv : HpvState where
  args : ScheduleSearch.encStartArgs, phase : encNat, walk : encHpvWalk, mem : encHpvMem

open scoped Cslib.Complexity.HopcroftPaulValiant.Internal

/-- Initial caller state for schedule-search arguments `a`. -/
@[expose] noncomputable def hpvStartState (a : ScheduleSearch.StartArgs) : HpvState :=
  ⟨a, 0, ⟨([], []), ([], []), 0⟩, ⟨[], [], []⟩⟩

section Machine

variable {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s)

private def hpvStepPhase0 (st0 : HpvState) : HpvState :=
  let b := st0.args.blockWidth
  if st0.mem.src.length < (k + 1) * b.size + (2 + Encoding.windowBits k b) then
    ⟨st0.args, 0, ⟨([], []), ([], []), 0⟩, ⟨false :: st0.mem.src, [], []⟩⟩
  else
    let fullSrc := InitialChunk.headerWord M e ++ st0.mem.src
    if st0.args.horizon = 0 then
      ⟨st0.args, 4, ⟨([], []), ([], []), 0⟩, ⟨fullSrc, [(0, fullSrc)], []⟩⟩
    else ⟨st0.args, 1, ⟨([], []), ([], []), 1⟩, ⟨fullSrc, [], []⟩⟩

private def hpvStepPhase1 (st0 : HpvState) : HpvState :=
  let q := st0.args.horizon
  if st0.walk.cur.1.length < q + 1 then
    ⟨st0.args, 1, ⟨(false :: st0.walk.cur.1, []),
      (decide (st0.walk.cur.1.length = 0) :: st0.walk.next.1, []),
      2 * st0.walk.stepsLeft + 1⟩, st0.mem⟩
  else if st0.mem.pad.length < (q + 1) ^ 2 then
    ⟨st0.args, 1, st0.walk, ⟨st0.mem.src, st0.mem.tbl, false :: st0.mem.pad⟩⟩
  else
    ⟨st0.args, 2, ⟨(st0.walk.cur.1, [(st0.walk.next.1, q + 1)]), ([], []), st0.walk.stepsLeft⟩,
      st0.mem⟩

private def hpvCanStep (st0 : HpvState) : Bool :=
  let q := st0.args.horizon
  decide (st0.walk.cur.1.length = q + 1) && decide (Walk.topLevel st0.walk.cur ≤ q + 1) &&
    decide ((q + 1) ^ 2 ≤ st0.mem.pad.length)

private def hpvPhase2Finish (k : ℕ) (p : HpvState × Walk.State) : HpvState :=
  let st0 := p.1
  let ws := st0.walk.cur
  let ws' := p.2
  let pebbles := hpvPebbleBudget (k * 3 + 1) (st0.args.horizon + 1)
  let i := Descending.diffIndex ws.1 ws'.1
  if ws.1 != ws'.1 && !ws.1.getD i false && decide (st0.mem.tbl.length < pebbles) &&
      decide (0 < i) then
    ⟨st0.args, 3, ⟨ws, ws', st0.walk.stepsLeft⟩, st0.mem⟩
  else
    let tbl' :=
      if ws.1 = ws'.1 then st0.mem.tbl
      else if ws.1.getD i false then st0.mem.tbl.filter fun r => r.1 != i
      else if st0.mem.tbl.length < pebbles then
        (if i = 0 then (0, st0.mem.src) :: st0.mem.tbl else st0.mem.tbl)
      else st0.mem.tbl
    ⟨st0.args, 2, ⟨ws', ([], []), st0.walk.stepsLeft - 1⟩, ⟨st0.mem.src, tbl', st0.mem.pad⟩⟩

private noncomputable def hpvPhase2Prep (k : ℕ) (st0 : HpvState) : HpvState × Walk.State :=
  let q := st0.args.horizon
  (st0, (Walk.roundStep (dagEdge k)
    (((st0.args.schedule, q, hpvPebbleBudget (k * 3 + 1) (q + 1)), q + 1), st0.walk.cur)).2)
private noncomputable def hpvStepPhase2 (k : ℕ) (st0 : HpvState) : HpvState :=
  if st0.walk.stepsLeft = 0 then ⟨st0.args, 4, ⟨st0.walk.cur, st0.walk.next, 0⟩, st0.mem⟩
  else if hpvCanStep st0 then hpvPhase2Finish k (hpvPhase2Prep k st0)
  else st0
private noncomputable def hpvCallerStep (st0 : HpvState) : HpvState :=
  if st0.phase = 0 then hpvStepPhase0 M e st0
  else if st0.phase = 1 then hpvStepPhase1 st0
  else if st0.phase = 2 then hpvStepPhase2 k st0
  else st0
private noncomputable def hpvCaller : QueryMachine HpvState where
  init := hpvStartState ⟨0, 0, 0, 0⟩
  query _ := 0
  next p := hpvCallerStep M e p.1
  emit _ := []
  halted st0 := decide (st0.phase = 4)
  finish _ := []
private noncomputable def hpvRequest (st0 : HpvState) :
    Option (QueryReplay.CheckedGate.State k Q) :=
  if st0.phase = 3 then
    let σ := st0.args.schedule
    let q := st0.args.horizon
    let tbl := st0.mem.tbl
    let i := Descending.diffIndex st0.walk.cur.1 st0.walk.next.1
    some (QueryReplay.Supplier.prepareWords e ⟨st0.args.inputLength, st0.args.blockWidth, σ,
      i - 1, ⟨(tbl.lookup (dagChild k σ q i 0)).getD [], fun h δ =>
        (tbl.lookup (dagChild k σ q i (Fin.succ (finProdFinEquiv (h, δ))))).getD []⟩⟩)
  else none
private noncomputable def hpvResume (st0 : HpvState)
    (t : QueryReplay.CheckedGate.State k Q) : HpvState :=
  let i := Descending.diffIndex st0.walk.cur.1 st0.walk.next.1
  ⟨st0.args, 2, ⟨st0.walk.next, ([], []), st0.walk.stepsLeft - 1⟩,
    ⟨st0.mem.src, (i, (QueryReplay.CheckedGate.machine M e).finish t) :: st0.mem.tbl, st0.mem.pad⟩⟩

/-- Composed `QueryMachine` (caller + checked replay gate) backing `hpvEvaluator`. -/
noncomputable def hpvEvalMachine :
    QueryMachine (HpvState ⊕ (HpvState × QueryReplay.CheckedGate.State k Q)) :=
  (hpvCaller M e).withCalls (QueryReplay.CheckedGate.machine M e) (hpvRequest (k := k) e)
    (hpvResume M e)

end Machine

/-- Composed state encoding backing `hpvEvaluator`. -/
noncomputable abbrev hpvEvalEnc {k : ℕ} {Q : Type} [Finite Q] :
    (HpvState ⊕ (HpvState × QueryReplay.CheckedGate.State k Q)) ↪ List Bool :=
  QueryMachine.encWithCalls encHpv (QueryReplay.CheckedGate.encState (k := k) (Q := Q))

/-! ### Native linear-space certificates -/

private theorem encHpv_pad_le (x : HpvState) : x.mem.pad.length ≤ (encHpv x).length := by
  simpa only [encBits_apply] using (encHpvMem_pad_length_le x.mem).trans (encHpv_mem_length_le x)

private theorem horizonSucc_unary_inSpace {S : HpvState → ℕ}
    (hIn : (fun x : HpvState => (encHpv x).length) ≼ S)
    (hH : (fun x : HpvState => x.args.horizon + 1) ≼ S) :
    ComputableInSpaceWithOutput (fun x : HpvState => x.args.horizon + 1) encHpv encUnary S :=
  budget_comp (g := fun n : ℕ => n) (of_inO ComputableInOWithOutput.natToUnary)
    (f := fun x : HpvState => x.args.horizon + 1) (by space) hH

private theorem hpvStepPhase1_inSpace :
    ComputableInSpaceWithOutput hpvStepPhase1 encHpv encHpv (fun x => (encHpv x).length) := by
  let S3 : HpvState → ℕ := fun x => (encHpv x).length + (x.args.horizon + 1)
  have hIn : (fun x : HpvState => (encHpv x).length) ≼ S3 := .of_le fun _ => Nat.le_add_right _ _
  have _ := horizonSucc_unary_inSpace hIn (.of_le fun _ => Nat.le_add_left _ _)
  let bT (x : HpvState) : HpvState :=
    ⟨x.args, 1, x.walk, ⟨x.mem.src, x.mem.tbl, false :: x.mem.pad⟩⟩
  let bF (x : HpvState) : HpvState :=
    ⟨x.args, 2, ⟨(x.walk.cur.1, [(x.walk.next.1, x.args.horizon + 1)]), ([], []),
      x.walk.stepsLeft⟩, x.mem⟩
  have _ : ComputableInSpaceWithOutput
      (fun x : HpvState => if x.mem.pad.length < (x.args.horizon + 1) ^ 2 then bT x else bF x)
      encHpv encHpv (fun x => (encHpv x).length) :=
    (((by space : ComputableInSpaceWithOutput
        (fun x : HpvState => decide (x.mem.pad.length < (x.args.horizon + 1) ^ 2))
        encHpv encBool fun x => (encHpv x).length).ite
      (by space : ComputableInSpaceWithOutput bT encHpv encHpv fun x => (encHpv x).length)
      (by space : ComputableInSpaceWithOutput bF encHpv encHpv S3)).weaken
      ⟨3, fun x => by
        dsimp only
        split_ifs with hc
        · omega
        · simp only [decide_eq_true_eq, not_lt] at hc
          have := encHpv_pad_le x
          have := Nat.le_self_pow (by decide : 2 ≠ 0) (x.args.horizon + 1)
          dsimp only [S3]
          omega⟩).of_enc_eq fun x => by simp only [decide_eq_true_eq]
  space [hpvStepPhase1]

private noncomputable def hpvEdgeSpace : (ℕ × ℕ × ℕ) × List Bool × List Bool → ℕ :=
  let encParam := encProd encNat (encProd encNat encNat)
  fun r => (encProd encParam (encProd encBits encBits) (r.1, r.2.1, r.2.2)).length +
    (encProd encParam encNat (r.1, Descending.diffIndex r.2.1 r.2.2)).length + (encParam r.1).length

private noncomputable def hpvRoundSpace (k : ℕ) (x : HpvState) : ℕ :=
  (encHpv x).length +
    (Walk.topLevel x.walk.cur + 1) * (Walk.topLevel x.walk.cur + (x.args.horizon + 1) + 1) +
    Reachability.edgeMax hpvEdgeSpace
      (x.args.schedule, x.args.horizon, hpvPebbleBudget (k * 3 + 1) (x.args.horizon + 1))
      (x.args.horizon + 1)

private theorem hpvPhase2Prep_inSpace (k : ℕ) :
    ComputableInSpaceWithOutput (hpvPhase2Prep k) encHpv (encProd encHpv Walk.encState)
      (hpvRoundSpace k) := by
  let encParam := encProd encNat (encProd encNat encNat)
  obtain ⟨Te, hedge⟩ := (Descending.wordStep_inSpace
    (child := fun p : ℕ × ℕ × ℕ => dagChild k p.1 p.2.1) (s := fun p : ℕ × ℕ × ℕ => p.2.2)
    (dagChild_inSpace k) (snd encNat (encProd encNat encNat)).snd').exists_inO
  have hedge' : ComputableInOWithOutput (fun p => dagEdge k p.1 p.2.1 p.2.2)
      (Reachability.encEdgeArgs encParam) encBool Te hpvEdgeSpace := hedge
  have hIn : (fun x : HpvState => (encHpv x).length) ≼ hpvRoundSpace k :=
    .of_le fun _ => Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hmul (x : HpvState) : x.args.horizon + 2 ≤
      (Walk.topLevel x.walk.cur + 1) * (Walk.topLevel x.walk.cur + (x.args.horizon + 1) + 1) :=
    (by omega : x.args.horizon + 2 ≤ _).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos (Walk.topLevel x.walk.cur)))
  have _ := horizonSucc_unary_inSpace hIn (.of_le fun x => by
    have := hmul x
    dsimp only [hpvRoundSpace]
    omega)
  have _ := (budget_comp (Walk.computableInSpace_roundStep (encP := encParam) (edge := dagEdge k)
      hedge') (f := fun x : HpvState =>
      (((x.args.schedule, x.args.horizon, hpvPebbleBudget (k * 3 + 1) (x.args.horizon + 1)),
        x.args.horizon + 1), x.walk.cur)) (by space) ⟨8, fun x => by
      have := (length_encNat_mono (hpvPebbleBudget_le (k * 3 + 1)
        (x.args.horizon + 1))).trans (length_encNat_le_self _)
      have := length_encNat_add_le x.args.horizon 1
      have := hmul x
      enc_len [hpvRoundSpace, Walk.encRound, encParam, encHpv_apply, encHpvFields,
        ScheduleSearch.encStartArgs_apply, ScheduleSearch.encStartArgsFields, encHpvWalk_apply,
        encHpvWalkFields, encHpvMem_apply, encHpvMemFields]⟩).snd'
  space [hpvPhase2Prep]

private theorem hpvStepPhase2_inSpace (k : ℕ) :
    ComputableInSpaceWithOutput (hpvStepPhase2 k) encHpv encHpv (fun x => (encHpv x).length) := by
  have hcan : ComputableInSpaceWithOutput hpvCanStep encHpv encBool
      (fun x => (encHpv x).length) := by
    have _ : ComputableInSpaceWithOutput Walk.topLevel Walk.encState encNat
        (fun ws => (Walk.encState ws).length) :=
      (budget_unaryToNat (by space : ComputableInSpaceWithOutput
        (fun ws : Walk.State => (ws.2.headD ([], 0)).2)
        Walk.encState encUnary fun ws => (Walk.encState ws).length)).of_enc_eq fun ws => by
          rcases ws with ⟨cur, _ | ⟨⟨t, l⟩, rest⟩⟩ <;> rfl
    have _ := @budget_natLe
    space [hpvCanStep]
  have hfin : ComputableInSpaceWithOutput (hpvPhase2Finish k) (encProd encHpv Walk.encState) encHpv
      (fun p => (encProd encHpv Walk.encState p).length) := by space [hpvPhase2Finish]
  have _ := (hcan.ite (budget_comp_linear hfin (hpvPhase2Prep_inSpace k))
    (budget_id (.of_le fun _ => le_rfl))).weaken (⟨102, fun x => by
      dsimp only
      split_ifs with hx
      · simp only [hpvCanStep, Bool.and_eq_true, decide_eq_true_eq] at hx
        rcases hx with ⟨⟨_, htop_le⟩, hpad_le⟩
        set q := x.args.horizon
        have htop_mul : (Walk.topLevel x.walk.cur + 1) *
            (Walk.topLevel x.walk.cur + (q + 1) + 1) ≤ 6 * (q + 1) ^ 2 := by
          nlinarith only [htop_le]
        have hpad_l : (q + 1) ^ 2 ≤ (encHpv x).length := hpad_le.trans (encHpv_pad_le x)
        have hemax : Reachability.edgeMax hpvEdgeSpace
            (x.args.schedule, q, hpvPebbleBudget (k * 3 + 1) (q + 1)) (q + 1) ≤
            30 * (encHpv x).length + 30 :=
          listMax_le fun u hu => listMax_le fun v hv => by
            have hul : u.length = q + 1 := Cslib.BitString.mem_enumList.mp hu
            have hvl : v.length = q + 1 := Cslib.BitString.mem_enumList.mp hv
            have := (length_encNat_mono (hpvPebbleBudget_le (k * 3 + 1) (q + 1))).trans
              (length_encNat_le_self _)
            have := ((length_encNat_mono (diffIndex_le_length u v)).trans
              (length_encNat_le_self u.length)).trans_eq hul
            have := (Nat.le_self_pow (by decide : 2 ≠ 0) (q + 1)).trans hpad_l
            have := (ScheduleSearch.encStartArgs_schedule_length_le x.args).trans
              (encHpv_args_length_le x)
            have := (ScheduleSearch.encStartArgs_horizon_length_le x.args).trans
              (encHpv_args_length_le x)
            dsimp only [q] at *
            enc_len [hpvEdgeSpace, hul, hvl]
        dsimp only [hpvRoundSpace, q] at htop_mul hpad_l hemax ⊢
        omega
      · omega⟩ : _ ≼ fun x => (encHpv x).length)
  space [hpvStepPhase2]

section SpaceCerts

variable {k s : ℕ} {Q : Type} [Finite Q] (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s)

private theorem hpvRequest_inSpace :
    ComputableInSpaceWithOutput (hpvRequest (k := k) e) encHpv
      (encOption (QueryReplay.CheckedGate.encState (k := k) (Q := Q)))
      (fun x => (encHpv x).length) := by
  have hlookup (a : Fin (k * 3 + 1)) :
      ComputableInSpaceWithOutput (fun x : HpvState => (x.mem.tbl.lookup
        (dagChild k x.args.schedule x.args.horizon
          (Descending.diffIndex x.walk.cur.1 x.walk.next.1) a)).getD [])
        encHpv encBits (fun x => (encHpv x).length) :=
    Descending.budget_lookup (by space) (budget_comp_linear (dagChild_inSpace k a)
      (f := fun x : HpvState => ((x.args.schedule, x.args.horizon, 0),
        Descending.diffIndex x.walk.cur.1 x.walk.next.1)) (by space))
  have _ := hlookup 0
  have _ := pi_linear fun h : Fin k => pi_linear fun δ : Fin 3 =>
    hlookup (Fin.succ (finProdFinEquiv (h, δ)))
  have _ := QueryReplay.Supplier.prepareWords_inSpace (k := k) e
  space [hpvRequest]

/-- Native linear-space certificate for `(hpvEvalMachine M e).query`. -/
theorem hpvEvalMachine_query_inSpace :
    ComputableInSpaceWithOutput (hpvEvalMachine M e).query (hpvEvalEnc (k := k) (Q := Q)) encNat
      (fun x => (hpvEvalEnc (k := k) (Q := Q) x).length) :=
  QueryMachine.withCalls_query_inSpace _ _ _ _ _ _ (budget_const 0)
    (QueryReplay.CheckedGate.machine_query_inSpace M e) (hpvRequest_inSpace (k := k) e)

/-- Native linear-space certificate for `(hpvEvalMachine M e).next`. -/
theorem hpvEvalMachine_next_inSpace :
    ComputableInSpaceWithOutput (hpvEvalMachine M e).next
      (encProd (hpvEvalEnc (k := k) (Q := Q)) (encOption encBool)) (hpvEvalEnc (k := k) (Q := Q))
      (fun p => (encProd (hpvEvalEnc (k := k) (Q := Q)) (encOption encBool) p).length) := by
  have _ : ComputableInSpaceWithOutput (hpvStepPhase0 M e) encHpv encHpv
      (fun x => (encHpv x).length) := by space [hpvStepPhase0, Encoding.windowBits]
  have _ := hpvStepPhase1_inSpace
  have _ := hpvStepPhase2_inSpace k
  have _ : ComputableInSpaceWithOutput (hpvCallerStep M e) encHpv encHpv
      (fun x => (encHpv x).length) := by space [hpvCallerStep]
  have _ := QueryReplay.CheckedGate.machine_finish_inSpace M e
  exact QueryMachine.withCalls_next_inSpace _ _ _ _ _ _ (by space [hpvCaller])
    (QueryReplay.CheckedGate.machine_next_inSpace M e)
    (QueryReplay.CheckedGate.machine_halted_inSpace M e) (hpvRequest_inSpace (k := k) e)
    (by space [hpvResume])

/-- Native linear-space certificate for `(hpvEvalMachine M e).halted`. -/
theorem hpvEvalMachine_halted_inSpace :
    ComputableInSpaceWithOutput (hpvEvalMachine M e).halted (hpvEvalEnc (k := k) (Q := Q)) encBool
      (fun x => (hpvEvalEnc (k := k) (Q := Q) x).length) :=
  QueryMachine.withCalls_halted_inSpace _ _ _ _ _ _ (by space [hpvCaller])

end SpaceCerts

/-! ### Space constants, DAG values, and encoding-length bounds -/

private def hpvBaseSpace (k N b q : ℕ) : ℕ := hpvAllowance k 1 N b q
private def hpvConstW (k s : ℕ) : ℕ := 7 * k + (s + 1).size + 8
private noncomputable def hpvConstGate (k : ℕ) (Q : Type) : ℕ :=
  2048 * (k + 1) * (Nat.card (Option Q) + Nat.card OutputSummary + 1) +
    4 * (28 * (k + 1) + 32) + 64

/-- Constant factor witnessing `(hpvEvaluator M e).Correct M (hpvAllowance k (hpvConstK k s Q))`. -/
noncomputable def hpvConstK (k s : ℕ) (Q : Type) : ℕ :=
  10000 * (hpvConstW k s + hpvConstGate k Q + k + 1)

@[local grind =] private theorem hpvBaseSpace_def (k N b q : ℕ) :
    hpvBaseSpace k N b q =
      (q + 1) ^ 2 + hpvPebbleBudget (k * 3 + 1) (q + 1) * (b + Nat.log2 (q + 1) + 1) +
        b + Nat.log2 N + 1 := by
  rw [hpvBaseSpace, hpvAllowance_eq, one_mul]
@[local grind =] private theorem hpvConstW_def (k s : ℕ) :
    hpvConstW k s = 7 * k + (s + 1).size + 8 := rfl
@[local grind =] private theorem hpvConstK_def (k s : ℕ) (Q : Type) :
    hpvConstK k s Q = 10000 * (hpvConstW k s + hpvConstGate k Q + k + 1) := rfl

private abbrev hpvTailLen (k b : ℕ) : ℕ := (k + 1) * b.size + (2 + Encoding.windowBits k b)
private def hpvFullSrc {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s)
    (b : ℕ) : List Bool :=
  InitialChunk.headerWord M e ++ List.replicate (hpvTailLen k b) false
private noncomputable def hpvDagValue {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) (w : List Bool) (b : ℕ) [NeZero b] (q σ i : ℕ) : List Bool :=
  List.ofFn (Encoding.encode (k := k) (b := b) e
    (MultiTapePTM.BlockComputation.value (MultiTapePTM.ofDeterministic M) w b
      (MultiTapePTM.scheduleOfNat k q σ) i))

section RunHelpers

variable {k s : ℕ} {Q : Type}

private theorem hpvFullSrc_length (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (b : ℕ) [NeZero b] :
    (hpvFullSrc M e b).length = Encoding.width k s b := by
  dsimp only [hpvFullSrc, hpvTailLen]
  rw [← InitialChunk.encoded_initial_eq M e b, List.length_ofFn]
private theorem hpvDagValue_zero (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool)
    (b : ℕ) [NeZero b] (q σ : ℕ) : hpvDagValue M e w b q σ 0 = hpvFullSrc M e b := by
  simp only [hpvDagValue, MultiTapePTM.BlockComputation.value]
  exact InitialChunk.encoded_initial_eq M e b
private theorem hpvDagValue_succ (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool)
    (b : ℕ) [NeZero b] (q σ i : ℕ) (hi0 : 0 < i) (hidag : i < q + 1) :
    hpvDagValue M e w b q σ i =
      dagEvalGate M e w w.length b σ i fun a => hpvDagValue M e w b q σ (dagChild k σ q i a) := by
  rcases Nat.exists_eq_succ_of_ne_zero hi0.ne' with ⟨n, rfl⟩
  rw [Nat.succ_eq_add_one] at hidag ⊢
  have hnq : n < q := by omega
  let v := MultiTapePTM.BlockComputation.value (MultiTapePTM.ofDeterministic M) w b
    (MultiTapePTM.scheduleOfNat k q σ)
  simp only [dagEvalGate, Nat.add_sub_cancel, hpvDagValue]
  rw [QueryReplay.Supplier.finish_prepareWords_encode M e w b σ ⟨n, hnq⟩
    (v (dagChild k σ q (n + 1) 0))
    fun h δ => v (dagChild k σ q (n + 1) (Fin.succ (finProdFinEquiv (h, δ))))]
  congr 2
  have hint := MultiTapePTM.BlockComputation.intervalGate_value
    (MultiTapePTM.ofDeterministic M) w b (MultiTapePTM.scheduleOfNat k q σ) hnq
  simp only [MultiTapePTM.BlockComputation.intervalGate, dite_eq_left hnq] at hint
  simpa only [v, dagChild_eq_blockTree (k := k) (q := q) σ hnq] using hint.symm
private theorem replicate_append_singleton_eq_ofFn (q : ℕ) :
    List.replicate q false ++ [true] = List.ofFn fun i : Fin (q + 1) => decide (i.val = q) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.length_append, List.length_replicate, List.length_singleton] at hi
  rw [List.getElem_ofFn]
  dsimp only
  by_cases hlt : i < q
  · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
    exact (decide_eq_false (by omega)).symm
  · obtain rfl : i = q := by omega
    rw [List.getElem_append_right (by simp), List.getElem_singleton]
    simp
private theorem hpv_width_le (b : ℕ) : Encoding.width k s b ≤ hpvConstW k s * (b + 1) := by
  have := Encoding.width_le k s b
  dsimp only [hpvConstW]
  nlinarith only [this]

private theorem hpv_base_args_le {N b q σ : ℕ} (hσ : σ < 3 ^ ((k + 1) * q)) :
    (encNat N).length + (encNat b).length + (encNat σ).length + (encNat q).length ≤
      (2 * (k + 1) + 4) * hpvBaseSpace k N b q := by
  have hq_sz := ((length_encNat_mono (Nat.le_succ q)).trans (length_encNat_le_self (q + 1))).trans
    (Nat.le_self_pow (by decide : 2 ≠ 0) (q + 1))
  have hσ_sz : (encNat σ).length ≤ 2 * (k + 1) * q := by
    have hlt4 : 3 ^ ((k + 1) * q) ≤ 2 ^ (2 * (k + 1) * q) := by
      have : 2 * ((k + 1) * q) = 2 * (k + 1) * q := by ring
      nat_log
    rw [length_encNat_eq_size, Nat.size_le]
    exact lt_of_lt_of_le hσ hlt4
  have hm_σ := Nat.mul_le_mul_left (2 * (k + 1))
    ((Nat.le_succ q).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) (q + 1)).trans
      (by grind : (q + 1) ^ 2 ≤ hpvBaseSpace k N b q)))
  have hS_q2 : (q + 1) ^ 2 ≤ hpvBaseSpace k N b q := by grind
  have hS_bN : b + Nat.log2 N + 1 ≤ hpvBaseSpace k N b q := by grind
  nlinarith only [length_encNat_le_log2 (j := N) le_rfl, hq_sz, length_encNat_le_self b,
    hσ_sz, hS_q2, hm_σ, hS_bN]

private theorem hpv_state_raw_le {N b q σ phase steps : ℕ}
    {ws1 ws2 : Walk.State} {src pad : List Bool} {tbl : List (ℕ × List Bool)}
    (hbase : (encNat N).length + (encNat b).length + (encNat σ).length + (encNat q).length ≤
      (2 * (k + 1) + 4) * hpvBaseSpace k N b q)
    (hph : (encNat phase).length ≤ 3)
    (hw1 : (Walk.encState ws1).length ≤ 24 * hpvBaseSpace k N b q)
    (hw2 : (Walk.encState ws2).length ≤ 24 * hpvBaseSpace k N b q)
    (hst : (encNat steps).length ≤ 2 * hpvBaseSpace k N b q)
    (hsrc : src.length ≤ Encoding.width k s b)
    (htbl : (Descending.encTable tbl).length ≤ 2 * hpvConstW k s * hpvBaseSpace k N b q + 5)
    (hpad : pad.length ≤ hpvBaseSpace k N b q) :
    (encHpv ⟨⟨N, b, σ, q⟩, phase, ⟨ws1, ws2, steps⟩, ⟨src, tbl, pad⟩⟩).length + 1 ≤
      32 * (3 * hpvConstW k s + 2 * (k + 1) + 65) * hpvBaseSpace k N b q := by
  have hS_pos : 1 ≤ hpvBaseSpace k N b q := by grind
  have hsrc' : src.length ≤ hpvConstW k s * hpvBaseSpace k N b q :=
    (hsrc.trans (hpv_width_le (k := k) (s := s) b)).trans (Nat.mul_le_mul_left _ (by grind))
  have henc : (encHpv ⟨⟨N, b, σ, q⟩, phase, ⟨ws1, ws2, steps⟩, ⟨src, tbl, pad⟩⟩).length ≤
      32 * ((encNat N).length + (encNat b).length + (encNat σ).length + (encNat q).length +
        (encNat phase).length + (Walk.encState ws1).length + (Walk.encState ws2).length +
        (encNat steps).length + src.length + (Descending.encTable tbl).length +
        pad.length + 1) := by
    enc_len [encHpv_apply, encHpvFields, ScheduleSearch.encStartArgs_apply,
      ScheduleSearch.encStartArgsFields, encHpvWalk_apply, encHpvWalkFields, encHpvMem_apply,
      encHpvMemFields]
  nlinarith only [henc, hbase, hph, hw1, hw2, hst, hsrc', htbl, hpad, hS_pos]

private theorem hpv_enc_le_allowance {N b q c len : ℕ}
    (hlen : len ≤ c * hpvBaseSpace k N b q) (hc : c ≤ hpvConstK k s Q) :
    len ≤ hpvAllowance k (hpvConstK k s Q) N b q := by
  rw [hpvAllowance_eq, ← hpvBaseSpace_def]
  exact hlen.trans (Nat.mul_le_mul_right _ hc)
private theorem hpv_raw_le_allowance {N b q len : ℕ}
    (hlen : len ≤ 32 * (3 * hpvConstW k s + 2 * (k + 1) + 65) * hpvBaseSpace k N b q) :
    len ≤ hpvAllowance k (hpvConstK k s Q) N b q :=
  hpv_enc_le_allowance hlen (by grind)

private theorem hpv_callee_enc_le [Finite Q] (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s)
    (w : List Bool) (b : ℕ) [NeZero b] (σ i q : ℕ) (words : QueryReplay.Assignments.Words k)
    (u : ℕ) (hiq : i - 1 ≤ q) (hprev : words.previous.length ≤ Encoding.width k s b) :
    (QueryReplay.CheckedGate.encState ((QueryReplay.CheckedGate.machine M e).runFrom w
      (QueryReplay.Supplier.prepareWords e ⟨w.length, b, σ, i - 1, words⟩) u)).length ≤
      (hpvConstW k s + hpvConstGate k Q) * hpvBaseSpace k w.length b q := by
  have hbnd := QueryReplay.Supplier.length_runFrom_prepareWords_le M e w b σ (i - 1) u words
  dsimp only at hbnd
  let S := hpvBaseSpace k w.length b q
  let C_ctx := 28 * (k + 1) + 32
  let C_card := Nat.card (Option Q) + Nat.card OutputSummary + 1
  let o := ScheduleRead.origin k 0 (σ, i - 1)
  have hctx : (QueryReplay.Gate.encContext (k := k)
      ⟨o.1, o.2, ScheduleRead.fullrow k (σ, i - 1)⟩).length ≤ 8 * Nat.log2 (q + 1) + C_ctx := by
    have h1 : (encNat o.1).length ≤ Nat.log2 (q + 1) + 1 := length_encNat_le_log2
      (((ScheduleRead.iterate_count_le k 0 2 σ (i - 1)).trans hiq).trans (Nat.le_succ q))
    have h2 : (encNat o.2).length ≤ Nat.log2 (q + 1) + 1 := length_encNat_le_log2
      (((ScheduleRead.iterate_count_le k 0 0 σ (i - 1)).trans hiq).trans (Nat.le_succ q))
    have hrow := length_encPi_le (encFinite SignType) (ScheduleRead.fullrow k (σ, i - 1))
      (bound := Nat.card SignType) fun _ => (length_encFinite_lt _).le
    rw [show Nat.card SignType = 3 from Nat.card_eq_fintype_card.trans (by decide),
      Fintype.card_option, Fintype.card_fin] at hrow
    simp only [QueryReplay.Gate.encContext_apply, QueryReplay.Gate.encContextFields, length_encProd]
    dsimp only [C_ctx]
    omega
  have hprev_le : words.previous.length ≤ hpvConstW k s * S :=
    (hprev.trans (hpv_width_le (k := k) (s := s) b)).trans (Nat.mul_le_mul_left _ (by grind))
  have hlog_sq : Nat.log2 (q + 1) ≤ S :=
    ((Nat.log2_le_size (q + 1)).trans ((Nat.size_le_self (q + 1)).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) (q + 1)))).trans (by grind)
  have hS_pos : 1 ≤ S := by grind
  have hbN : b + Nat.log2 w.length + 1 ≤ S := by grind
  have hsum : b + Nat.log2 w.length + Nat.card (Option Q) + Nat.card OutputSummary + 1 ≤
      2 * C_card * S := by
    have : 1 ≤ C_card := Nat.succ_pos _
    dsimp only [C_card] at this ⊢
    nlinarith only [hbN, hS_pos, this]
  have h1024 := Nat.mul_le_mul_left (1024 * (k + 1)) hsum
  dsimp only [hpvConstGate, C_ctx, C_card] at hbnd hctx h1024 ⊢
  nlinarith only [hbnd, hctx, hprev_le, h1024, hS_pos, hlog_sq]

private theorem runFrom_trans_enc {State : Type} (M : QueryMachine State) (enc : State ↪ List Bool)
    (w : List Bool) {s1 s2 s3 : State} {T1 T2 B : ℕ}
    (h1 : M.runFrom w s1 T1 = s2) (hb1 : ∀ t ≤ T1, (enc (M.runFrom w s1 t)).length ≤ B)
    (h2 : M.runFrom w s2 T2 = s3) (hb2 : ∀ t ≤ T2, (enc (M.runFrom w s2 t)).length ≤ B) :
    M.runFrom w s1 (T1 + T2) = s3 ∧ ∀ t ≤ T1 + T2, (enc (M.runFrom w s1 t)).length ≤ B :=
  ⟨by rw [QueryMachine.runFrom_add, h1, h2],
    QueryMachine.runFrom_add_encoding_le enc s1 hb1 fun t ht => h1.symm ▸ hb2 t ht⟩
private theorem runFrom_step_enc {State : Type} (M : QueryMachine State) (enc : State ↪ List Bool)
    (w : List Bool) {s1 s2 : State} {B : ℕ} (hstep : M.step w s1 = s2)
    (hb1 : (enc s1).length ≤ B) (hb2 : (enc s2).length ≤ B) :
    M.runFrom w s1 1 = s2 ∧ ∀ t ≤ 1, (enc (M.runFrom w s1 t)).length ≤ B := by
  refine ⟨hstep, fun t ht => ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with rfl | rfl
  · exact hb1
  · change (enc (M.step w s1)).length ≤ B
    exact hstep.symm ▸ hb2
private theorem hpv_step_lt3 (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) (w : List Bool)
    (a : ScheduleSearch.StartArgs) (phase : ℕ) (wk : HpvWalk) (mem : HpvMem) (hlt : phase < 3) :
    (hpvEvalMachine M e).step w (.inl ⟨a, phase, wk, mem⟩) =
      .inl (hpvCallerStep M e ⟨a, phase, wk, mem⟩) := by
  have hhal : (hpvCaller M e).halted ⟨a, phase, wk, mem⟩ = false := by
    change decide (phase = 4) = false
    simp [show phase ≠ 4 by omega]
  refine (QueryMachine.withCalls_step_normal (hpvCaller M e) _ (hpvRequest e) (hpvResume M e) w
    ⟨a, phase, wk, mem⟩ (by simp [hpvRequest, show phase ≠ 3 by omega])).trans ?_
  rw [QueryMachine.step, hhal]
  rfl
private theorem length_encState_nil : (Walk.encState (([], []) : Walk.State)).length ≤ 3 := by
  simp only [Walk.encState, length_encProd, encBits_apply, encList_nil, List.length_nil]
  decide

private def hpvPhase0End (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s)
    (args : ScheduleSearch.StartArgs) : HpvState :=
  let fullSrc := hpvFullSrc M e args.blockWidth
  if args.horizon = 0 then ⟨args, 4, ⟨([], []), ([], []), 0⟩, ⟨fullSrc, [(0, fullSrc)], []⟩⟩
  else ⟨args, 1, ⟨([], []), ([], []), 1⟩, ⟨fullSrc, [], []⟩⟩

private theorem hpv_phase0_run [Finite Q] (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s)
    (w : List Bool) (b : ℕ) [NeZero b] (q σ : ℕ)
    (hbase : (encNat w.length).length + (encNat b).length + (encNat σ).length +
      (encNat q).length ≤ (2 * (k + 1) + 4) * hpvBaseSpace k w.length b q) :
    let args : ScheduleSearch.StartArgs := ⟨w.length, b, σ, q⟩
    (hpvEvalMachine M e).runFrom w (.inl (hpvStartState args)) (hpvTailLen k b + 1) =
      .inl (hpvPhase0End M e args) ∧
    ∀ t ≤ hpvTailLen k b + 1, (hpvEvalEnc (k := k) (Q := Q) ((hpvEvalMachine M e).runFrom w
      (.inl (hpvStartState args)) t)).length ≤ hpvAllowance k (hpvConstK k s Q) w.length b q := by
  intro args
  let Me := hpvEvalMachine M e
  let st0 : HpvState ⊕ (HpvState × QueryReplay.CheckedGate.State k Q) := .inl (hpvStartState args)
  have hfull_len := hpvFullSrc_length M e b
  have hstep (j : ℕ) (hj : j ≤ hpvTailLen k b) :
      Me.runFrom w st0 j =
        .inl ⟨args, 0, ⟨([], []), ([], []), 0⟩, ⟨List.replicate j false, [], []⟩⟩ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [QueryMachine.runFrom_succ, ih (Nat.le_of_succ_le hj),
        hpv_step_lt3 _ _ _ _ _ _ _ (by decide)]
      simp only [hpvCallerStep, ↓reduceIte, hpvStepPhase0, List.length_replicate,
        List.replicate_succ, args]
      rw [ite_eq_left (by omega : j < hpvTailLen k b)]
  have hend : Me.runFrom w st0 (hpvTailLen k b + 1) = .inl (hpvPhase0End M e args) := by
    rw [QueryMachine.runFrom_succ, hstep _ le_rfl, hpv_step_lt3 _ _ _ _ _ _ _ (by decide)]
    simp only [hpvCallerStep, ↓reduceIte, hpvStepPhase0, List.length_replicate, args, hpvPhase0End]
    rw [ite_eq_right (by omega : ¬ hpvTailLen k b < hpvTailLen k b)]
    rfl
  refine ⟨hend, fun t ht => ?_⟩
  have hS_pos : 1 ≤ hpvBaseSpace k w.length b q := by grind
  let S := hpvBaseSpace k w.length b q
  let encE := hpvEvalEnc (k := k) (Q := Q)
  have hnilT : (Descending.encTable []).length ≤ 2 * hpvConstW k s * S + 5 := by
    simp [Descending.encTable]
  have hok {ph st src tbl} (hph : (encNat ph).length ≤ 3) (hst : (encNat st).length ≤ 1)
      (hsrc : src.length ≤ Encoding.width k s b)
      (htbl : (Descending.encTable tbl).length ≤ 2 * hpvConstW k s * S + 5) :
      (encE (.inl ⟨args, ph, ⟨([], []), ([], []), st⟩, ⟨src, tbl, []⟩⟩)).length ≤
        hpvAllowance k (hpvConstK k s Q) w.length b q :=
    hpv_raw_le_allowance (hpv_state_raw_le hbase hph (length_encState_nil.trans (by omega))
      (length_encState_nil.trans (by omega)) (hst.trans (by omega)) hsrc htbl (Nat.zero_le _))
  rcases lt_or_eq_of_le ht with hlt | rfl
  · rw [hstep t (Nat.lt_succ_iff.mp hlt)]
    have htail : hpvTailLen k b ≤ Encoding.width k s b := hfull_len ▸ by simp [hpvFullSrc]
    exact hok (by decide) (by decide) (by simpa using (Nat.lt_succ_iff.mp hlt).trans htail) hnilT
  · rw [hend]
    dsimp only [hpvPhase0End, args]
    split_ifs
    · refine hok (by decide) (by decide) hfull_len.le ?_
      have hsrc := (hpv_width_le (k := k) (s := s) b).trans
        (Nat.mul_le_mul_left _ (by grind : b + 1 ≤ hpvBaseSpace k w.length b q))
      have h := length_encList_le (encProd encNat encBits) [(0, hpvFullSrc M e b)]
        (b := Encoding.width k s b + 1) fun p hp => by
          obtain rfl := List.mem_singleton.mp hp
          simp [encBits_apply, hfull_len]
      simp only [List.length_singleton, one_mul] at h
      nlinarith only [h, hsrc]
    · exact hok (by decide) (by decide) hfull_len.le hnilT

end RunHelpers

/-! ### Positive-horizon run context (`phase 1`, `phase 2/3` walk, and halt) -/

private structure HpvRunCtx {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s) where
  w : List Bool
  b : ℕ
  q : ℕ
  σ : ℕ
  hb : NeZero b
  hq_pos : 0 < q
  hbase_step : (encNat w.length).length + (encNat b).length + (encNat σ).length +
    (encNat q).length ≤ (2 * (k + 1) + 4) * hpvBaseSpace k w.length b q
  hreach : Reachability.reach
    (wordStep (Descending.ready (dagChild k σ q)) (hpvPebbleBudget (k * 3 + 1) (q + 1)))
    (q + 1) (q + 1) (List.replicate (q + 1) false)
    (Cslib.BitString.indicatorList {⟨q, Nat.lt_succ_self q⟩}) = true

namespace HpvRunCtx

variable {k s : ℕ} {Q : Type} {M : MultiTapeTM k Bool Q} {e : Q ≃ Fin s}

private abbrev args (c : HpvRunCtx M e) : ScheduleSearch.StartArgs := ⟨c.w.length, c.b, c.σ, c.q⟩
private abbrev baseS (c : HpvRunCtx M e) : ℕ := hpvBaseSpace k c.w.length c.b c.q
private noncomputable abbrev allow (c : HpvRunCtx M e) : ℕ :=
  hpvAllowance k (hpvConstK k s Q) c.w.length c.b c.q
private abbrev pebbles (c : HpvRunCtx M e) : ℕ := hpvPebbleBudget (k * 3 + 1) (c.q + 1)
private abbrev initWalk (c : HpvRunCtx M e) := jointWalkInit (c.q + 1) ⟨c.q, Nat.lt_succ_self c.q⟩
private noncomputable abbrev walkStep (c : HpvRunCtx M e) :=
  jointWalkStep (dagChild k c.σ c.q) (dagEvalGate M e c.w c.w.length c.b c.σ)
    (hpvFullSrc M e c.b) c.pebbles (c.q + 1)
private noncomputable abbrev enc [Finite Q] (_c : HpvRunCtx M e) := hpvEvalEnc (k := k) (Q := Q)

private noncomputable def mkWalkState (ctx : HpvRunCtx M e) (j : ℕ) : HpvState :=
  let (ws, tbl) := ctx.walkStep^[j] ctx.initWalk
  ⟨ctx.args, 2, ⟨ws, ([], []), (2 ^ (ctx.q + 2) - 1) - j⟩,
    ⟨hpvFullSrc M e ctx.b, tbl, List.replicate ((ctx.q + 1) ^ 2) false⟩⟩
private def mkP1 (ctx : HpvRunCtx M e) (w1 w2 pad : List Bool) (steps : ℕ) : HpvState :=
  ⟨ctx.args, 1, ⟨(w1, []), (w2, []), steps⟩, ⟨hpvFullSrc M e ctx.b, [], pad⟩⟩
private def phase1aNext : ℕ → List Bool
  | 0 => []
  | j + 1 => List.replicate j false ++ [true]
private theorem phase1aNext_length : ∀ j, (phase1aNext j).length = j
  | 0 => rfl
  | j + 1 => by simp [phase1aNext]
private def needsGate (ctx : HpvRunCtx M e) (ws : Walk.State) (tbl : List (ℕ × List Bool)) : Prop :=
  let ws' := Walk.step (dagEdge k (ctx.σ, ctx.q, ctx.pebbles)) (ctx.q + 1) ws
  let i := Descending.diffIndex ws.1 ws'.1
  ws.1 ≠ ws'.1 ∧ !ws.1.getD i false ∧ tbl.length < ctx.pebbles ∧ 0 < i
private theorem walkStep_succ (ctx : HpvRunCtx M e) (j : ℕ) (ws : Walk.State)
    (tbl : List (ℕ × List Bool)) (hcur : ctx.walkStep^[j] ctx.initWalk = (ws, tbl)) :
    let ws' := Walk.step (dagEdge k (ctx.σ, ctx.q, ctx.pebbles)) (ctx.q + 1) ws
    ctx.walkStep^[j + 1] ctx.initWalk =
      (ws', Descending.tableStep (dagChild k ctx.σ ctx.q)
        (dagEvalGate M e ctx.w ctx.w.length ctx.b ctx.σ) (hpvFullSrc M e ctx.b) ctx.pebbles
        ws.1 ws'.1 tbl) := by
  rw [Function.iterate_succ_apply', hcur]
  rfl

private theorem phase2_step (ctx : HpvRunCtx M e) (j : ℕ)
    (hj : j < 2 ^ (ctx.q + 2) - 1) (ws : Walk.State) (tbl : List (ℕ × List Bool))
    (hcur : ctx.walkStep^[j] ctx.initWalk = (ws, tbl))
    (hcan : hpvCanStep (ctx.mkWalkState j) = true) :
    (hpvEvalMachine M e).step ctx.w (.inl (ctx.mkWalkState j)) =
      .inl (hpvPhase2Finish k (hpvPhase2Prep k
        ⟨ctx.args, 2, ⟨ws, ([], []), 2 ^ (ctx.q + 2) - 1 - j⟩,
          ⟨hpvFullSrc M e ctx.b, tbl, List.replicate ((ctx.q + 1) ^ 2) false⟩⟩)) := by
  dsimp only [mkWalkState] at hcan ⊢
  rw [hcur] at hcan ⊢
  rw [hpv_step_lt3 _ _ _ _ _ _ _ (by decide)]
  simp only [hpvCallerStep, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
    hpvStepPhase2, Nat.sub_ne_zero_of_lt hj, hcan]

private theorem walk_step_direct (ctx : HpvRunCtx M e) (j : ℕ)
    (hj : j < 2 ^ (ctx.q + 2) - 1) (ws : Walk.State) (tbl : List (ℕ × List Bool))
    (hcur : ctx.walkStep^[j] ctx.initWalk = (ws, tbl))
    (hcan : hpvCanStep (ctx.mkWalkState j) = true) (hncall : ¬ctx.needsGate ws tbl) :
    (hpvEvalMachine M e).step ctx.w (.inl (ctx.mkWalkState j)) =
      .inl (ctx.mkWalkState (j + 1)) := by
  let ws' := Walk.step (dagEdge k (ctx.σ, ctx.q, ctx.pebbles)) (ctx.q + 1) ws
  let i := Descending.diffIndex ws.1 ws'.1
  have hcond : (ws.1 != ws'.1 && !ws.1.getD i false && decide (tbl.length < ctx.pebbles) &&
      decide (0 < i)) = false := Bool.eq_false_iff.mpr fun hc => by
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hc
    exact hncall ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩
  rw [ctx.phase2_step j hj ws tbl hcur hcan]
  dsimp only [hpvPhase2Finish, hpvPhase2Prep, Walk.roundStep, mkWalkState]
  have hstep_succ := ctx.walkStep_succ j ws tbl hcur
  dsimp only [pebbles, ws', i] at hcond hstep_succ
  rw [hstep_succ, ite_eq_right (Bool.eq_false_iff.mp hcond),
    show 2 ^ (ctx.q + 2) - 1 - j - 1 = 2 ^ (ctx.q + 2) - 1 - (j + 1) by omega]
  congr 2
  simp only [Descending.tableStep, Descending.entry]
  split_ifs with h1 h2 h3 h4 <;> try rfl
  · rw [h4]
  · exact absurd ⟨h1, congrArg (!·) (Bool.eq_false_iff.mpr h2), h3, Nat.pos_of_ne_zero h4⟩ hncall

private theorem walk_enc_bound (ctx : HpvRunCtx M e) (phase steps : ℕ) (ws1 ws2 : Walk.State)
    (tbl : List (ℕ × List Bool)) (hph : (encNat phase).length ≤ 3)
    (hw1 : (Walk.encState ws1).length ≤ 24 * ctx.baseS)
    (hw2 : (Walk.encState ws2).length ≤ 24 * ctx.baseS)
    (htbl : (Descending.encTable tbl).length ≤ 2 * hpvConstW k s * ctx.baseS + 5)
    (hst : (encNat steps).length ≤ 2 * ctx.baseS) :
    (encHpv ⟨ctx.args, phase, ⟨ws1, ws2, steps⟩,
        ⟨hpvFullSrc M e ctx.b, tbl, List.replicate ((ctx.q + 1) ^ 2) false⟩⟩).length + 1 ≤
      32 * (3 * hpvConstW k s + 2 * (k + 1) + 65) * ctx.baseS := by
  have := ctx.hb
  exact hpv_state_raw_le ctx.hbase_step hph hw1 hw2 hst (hpvFullSrc_length M e ctx.b).le htbl
    (List.length_replicate.trans_le (by grind))

private theorem walk_step_bounds (ctx : HpvRunCtx M e) (j : ℕ) :
    letI := ctx.hb
    let cur := ctx.walkStep^[j] ctx.initWalk
    (Walk.encState cur.1).length ≤ 24 * ctx.baseS ∧
      (Descending.encTable cur.2).length ≤ 2 * hpvConstW k s * ctx.baseS + 5 ∧
      (encNat ((2 ^ (ctx.q + 2) - 1) - j)).length ≤ 2 * ctx.baseS ∧
      Descending.Holds (hpvDagValue M e ctx.w ctx.b ctx.q ctx.σ)
        (Cslib.BitString.supportOfList (ctx.q + 1) cur.1.1) cur.2 ∧
      cur.1.1.length = ctx.q + 1 ∧ Walk.topLevel cur.1 ≤ ctx.q + 1 := by
  have := ctx.hb
  rcases hcur : ctx.walkStep^[j] ctx.initWalk with ⟨⟨word, stack⟩, tbl⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := jointWalk_iterate_bounds (dagChild k ctx.σ ctx.q)
    (dagEvalGate M e ctx.w ctx.w.length ctx.b ctx.σ) (hpvFullSrc M e ctx.b) ctx.pebbles (ctx.q + 1)
    (hpvDagValue M e ctx.w ctx.b ctx.q ctx.σ) (dagChild_lt k ctx.σ ctx.q)
    (hpvDagValue_zero M e ctx.w ctx.b ctx.q ctx.σ)
    (fun i hi0 hidag => hpvDagValue_succ M e ctx.w ctx.b ctx.q ctx.σ i hi0 hidag)
    (Encoding.width k s ctx.b) (fun i _ => by simp [hpvDagValue]) ctx.hreach j hcur
  have hS_q2 : (ctx.q + 1) ^ 2 ≤ ctx.baseS := by grind
  have hdag2 : 2 ≤ ctx.q + 1 := Nat.succ_le_succ ctx.hq_pos
  have h11 : 4 * (ctx.q + 1).size + 2 * Encoding.width k s ctx.b + 3 ≤
      2 * hpvConstW k s * (ctx.b + Nat.log2 (ctx.q + 1) + 1) := by
    rw [← natLog2_add_one_eq_size (by omega : 0 < ctx.q + 1)]
    have hlog1 : 1 ≤ Nat.log2 (ctx.q + 1) := Nat.log2_mono_le hdag2
    have : 8 ≤ hpvConstW k s := by grind
    nlinarith only [hpv_width_le (k := k) (s := s) ctx.b, this, hlog1]
  have hpeb_S : ctx.pebbles * (ctx.b + Nat.log2 (ctx.q + 1) + 1) ≤ ctx.baseS := by grind
  have hst : (encNat ((2 ^ (ctx.q + 2) - 1) - j)).length ≤ ctx.q + 2 :=
    length_encNat_le_of_lt_two_pow
      (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide)))
  dsimp only
  exact ⟨h1.trans (by nlinarith only [hdag2, hS_q2]),
    h2.trans (((Nat.mul_le_mul_left ctx.pebbles h11).trans_eq (by ring)).trans
      ((Nat.mul_le_mul_left (2 * hpvConstW k s) hpeb_S).trans (Nat.le_add_right _ 5))),
    hst.trans (by nlinarith only [hdag2, hS_q2]), h3, h4, h5⟩

private theorem walk_mkLen_raw (ctx : HpvRunCtx M e) (j : ℕ) :
    (encHpv (ctx.mkWalkState j)).length + 1 ≤
      32 * (3 * hpvConstW k s + 2 * (k + 1) + 65) * ctx.baseS := by
  obtain ⟨hsl, htbl_len, hst_len, _, _, _⟩ := ctx.walk_step_bounds j
  rcases hst : ctx.walkStep^[j] ctx.initWalk with ⟨ws, tbl⟩
  rw [hst] at hsl htbl_len
  dsimp only [mkWalkState]
  rw [hst]
  exact ctx.walk_enc_bound 2 _ ws ([], []) tbl (by decide) hsl
    (length_encState_nil.trans (by grind)) htbl_len hst_len

section Run

variable [Finite Q]

private theorem p1_enc (ctx : HpvRunCtx M e) (w1 w2 pad : List Bool) (steps : ℕ)
    (hw1 : w1.length ≤ ctx.q + 1) (hw2 : w2.length ≤ ctx.q + 1)
    (hpad : pad.length ≤ (ctx.q + 1) ^ 2) (hst : (encNat steps).length ≤ ctx.q + 2) :
    (ctx.enc (.inl (ctx.mkP1 w1 w2 pad steps))).length ≤ ctx.allow := by
  have := ctx.hb
  have hS_q2 : (ctx.q + 1) ^ 2 ≤ ctx.baseS := by grind
  have hws (u : List Bool) (hu : u.length ≤ ctx.q + 1) :
      (Walk.encState (u, [])).length ≤ 24 * ctx.baseS := by
    simp only [Walk.encState, length_encProd, encBits_apply, encList_nil, List.length_nil]
    nlinarith only [hu, hS_q2]
  exact hpv_raw_le_allowance (hpv_state_raw_le ctx.hbase_step (by decide) (hws w1 hw1)
    (hws w2 hw2) (hst.trans (by nlinarith only [hS_q2])) (hpvFullSrc_length M e ctx.b).le
    (by simp [Descending.encTable]) (hpad.trans hS_q2))

private theorem phase1_run (ctx : HpvRunCtx M e) :
    (hpvEvalMachine M e).runFrom ctx.w (.inl (ctx.mkP1 [] [] [] 1))
        ((ctx.q + 1) + (ctx.q + 1) ^ 2 + 1) = .inl (ctx.mkWalkState 0) ∧
    ∀ t ≤ (ctx.q + 1) + (ctx.q + 1) ^ 2 + 1,
      (ctx.enc ((hpvEvalMachine M e).runFrom ctx.w (.inl (ctx.mkP1 [] [] [] 1)) t)).length ≤
        ctx.allow := by
  let Me := hpvEvalMachine M e
  let p0 : HpvState ⊕ (HpvState × QueryReplay.CheckedGate.State k Q) := .inl (ctx.mkP1 [] [] [] 1)
  let dst := Cslib.BitString.indicatorList {⟨ctx.q, Nat.lt_succ_self ctx.q⟩}
  have hstep1 (w1 w2 pad : List Bool) (steps : ℕ) :
      Me.step ctx.w (.inl (ctx.mkP1 w1 w2 pad steps)) =
        .inl (hpvStepPhase1 (ctx.mkP1 w1 w2 pad steps)) := hpv_step_lt3 _ _ _ _ _ _ _ (by decide)
  have hp1a (j : ℕ) (hj : j ≤ ctx.q + 1) :
      Me.runFrom ctx.w p0 j =
        .inl (ctx.mkP1 (List.replicate j false) (phase1aNext j) [] (2 ^ (j + 1) - 1)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hnext : decide (j = 0) :: phase1aNext j = phase1aNext (j + 1) := by
        cases j <;> simp [phase1aNext, List.replicate_succ]
      have hpow : 2 * (2 ^ (j + 1) - 1) + 1 = 2 ^ (j + 2) - 1 := by
        have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
        rw [pow_succ' 2 (j + 1)]
        omega
      rw [QueryMachine.runFrom_succ, ih (Nat.le_of_succ_le hj), hstep1]
      simp only [hpvStepPhase1, mkP1, List.length_replicate, args,
        ite_eq_left (by omega : j < ctx.q + 1), ← List.replicate_succ, hnext, hpow]
  have hp1b (j : ℕ) (hj : j ≤ (ctx.q + 1) ^ 2) :
      Me.runFrom ctx.w p0 ((ctx.q + 1) + j) =
        .inl (ctx.mkP1 (List.replicate (ctx.q + 1) false) dst (List.replicate j false)
          (2 ^ (ctx.q + 2) - 1)) := by
    induction j with
    | zero =>
      rw [Nat.add_zero, hp1a (ctx.q + 1) le_rfl, List.replicate_zero, phase1aNext,
        replicate_append_singleton_eq_ofFn, ← indicatorSingleton_eq_ofFn]
    | succ j ih =>
      rw [← Nat.add_assoc, QueryMachine.runFrom_succ, ih (Nat.le_of_succ_le hj), hstep1]
      simp only [hpvStepPhase1, mkP1, List.length_replicate, args, Nat.not_lt.mpr le_rfl,
        show j < (ctx.q + 1) ^ 2 by omega, ↓reduceIte]
      rfl
  have hend : Me.runFrom ctx.w p0 ((ctx.q + 1) + (ctx.q + 1) ^ 2 + 1) =
      .inl (ctx.mkWalkState 0) := by
    rw [QueryMachine.runFrom_succ, hp1b ((ctx.q + 1) ^ 2) le_rfl, hstep1]
    simp only [hpvStepPhase1, mkP1, List.length_replicate, args, Nat.not_lt.mpr le_rfl, ↓reduceIte,
      mkWalkState, Function.iterate_zero_apply, Nat.sub_zero, initWalk, jointWalkInit]
    rfl
  refine ⟨hend, fun t ht => ?_⟩
  have hpow_len (m : ℕ) (hm : m ≤ ctx.q + 1) : (encNat (2 ^ (m + 1) - 1)).length ≤ ctx.q + 2 :=
    length_encNat_le_of_lt_two_pow
      (lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
        (Nat.pow_le_pow_right (by decide) (by omega)))
  rcases lt_or_eq_of_le ht with hlt | rfl
  · by_cases h1 : t ≤ ctx.q + 1
    · rw [hp1a t h1]
      exact ctx.p1_enc _ _ _ _ (by simp [h1]) ((phase1aNext_length t).trans_le h1)
        (by simp) (hpow_len t h1)
    · rw [show t = (ctx.q + 1) + (t - (ctx.q + 1)) by omega, hp1b _ (by omega)]
      exact ctx.p1_enc _ _ _ _ (by simp) (by simp [dst, Cslib.BitString.length_indicatorList])
        (List.length_replicate.trans_le (by omega)) (hpow_len (ctx.q + 1) le_rfl)
  · exact hend ▸ hpv_raw_le_allowance (ctx.walk_mkLen_raw 0)

private theorem walk_step_call (ctx : HpvRunCtx M e) (j : ℕ)
    (hj : j < 2 ^ (ctx.q + 2) - 1) (ws : Walk.State) (tbl : List (ℕ × List Bool))
    (hcur : ctx.walkStep^[j] ctx.initWalk = (ws, tbl))
    (hcan : hpvCanStep (ctx.mkWalkState j) = true) (hcall : ctx.needsGate ws tbl) :
    ∃ d, (hpvEvalMachine M e).runFrom ctx.w (.inl (ctx.mkWalkState j)) d =
        .inl (ctx.mkWalkState (j + 1)) ∧
      ∀ t ≤ d, (ctx.enc ((hpvEvalMachine M e).runFrom ctx.w (.inl (ctx.mkWalkState j)) t)).length ≤
        ctx.allow := by
  have := ctx.hb
  let Me := hpvEvalMachine M e
  let gateM := QueryReplay.CheckedGate.machine M e
  let ws' := Walk.step (dagEdge k (ctx.σ, ctx.q, ctx.pebbles)) (ctx.q + 1) ws
  let i := Descending.diffIndex ws.1 ws'.1
  rcases hcall with ⟨hne, hgetf, hlenlt, hipos⟩
  obtain ⟨hws_enc, htbl_len, hst_len, hholds, hws_len, _⟩ := ctx.walk_step_bounds j
  obtain ⟨hws'_enc, _, _, _, _, _⟩ := ctx.walk_step_bounds (j + 1)
  have hstep_succ := ctx.walkStep_succ j ws tbl hcur
  rw [hcur] at hws_enc htbl_len hholds hws_len
  rw [hstep_succ] at hws'_enc
  have hle_dagN : i ≤ ctx.q + 1 := hws_len ▸ diffIndex_le_length ws.1 ws'.1
  let s_req : HpvState := ⟨ctx.args, 3, ⟨ws, ws', (2 ^ (ctx.q + 2) - 1) - j⟩,
    ⟨hpvFullSrc M e ctx.b, tbl, List.replicate ((ctx.q + 1) ^ 2) false⟩⟩
  have h1step : Me.step ctx.w (.inl (ctx.mkWalkState j)) = .inl s_req := by
    rw [ctx.phase2_step j hj ws tbl hcur hcan]
    dsimp only [hpvPhase2Finish, hpvPhase2Prep, Walk.roundStep, s_req, pebbles, ws']
    exact congrArg Sum.inl (ite_eq_left (by
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
      exact ⟨⟨⟨hne, hgetf⟩, hlenlt⟩, hipos⟩))
  let words : QueryReplay.Assignments.Words k :=
    ⟨(tbl.lookup (dagChild k ctx.σ ctx.q i 0)).getD [], fun h δ =>
      (tbl.lookup (dagChild k ctx.σ ctx.q i (Fin.succ (finProdFinEquiv (h, δ))))).getD []⟩
  let gateStart := QueryReplay.Supplier.prepareWords e ⟨ctx.w.length, ctx.b, ctx.σ, i - 1, words⟩
  obtain ⟨T_call, _, hT_halt, hT_pre, hT_state⟩ := QueryMachine.exists_first_halt_le gateM ctx.w
    gateStart ctx.b (QueryReplay.Supplier.halted_runFrom_prepareWords M e ctx.w _ ctx.b ctx.σ _
      words)
  have hres_eq : hpvResume M e s_req (gateM.runFrom ctx.w gateStart T_call) =
      ctx.mkWalkState (j + 1) := by
    have hgf : ws.1.getD i false = false := by
      cases h : ws.1.getD i false <;> simp_all [i, ws', pebbles]
    simp only [hpvResume, s_req, mkWalkState, hstep_succ, hT_state, Descending.tableStep,
      Descending.entry, hne, hgf, hlenlt, hipos.ne', ↓reduceIte, Bool.false_eq_true, pebbles, ws',
      i, show 2 ^ (ctx.q + 2) - 1 - j - 1 = 2 ^ (ctx.q + 2) - 1 - (j + 1) by omega]
    rfl
  have hsreq_enc := ctx.walk_enc_bound 3 _ ws ws' tbl (by decide) hws_enc hws'_enc htbl_len hst_len
  have hreq : hpvRequest (k := k) e s_req = some gateStart := by
    simp [hpvRequest, s_req, gateStart, words, i]
  have hprev_len : words.previous.length ≤ Encoding.width k s ctx.b := by
    cases hl : tbl.lookup (dagChild k ctx.σ ctx.q i 0) with
    | none => simp [words, hl]
    | some wv =>
      simpa only [words, hl, Option.getD_some,
        show wv = _ from hholds.value_eq (_, wv) (List.mem_of_lookup_eq_some hl), hpvDagValue,
        List.length_ofFn] using le_rfl
  have h1 := runFrom_step_enc Me ctx.enc ctx.w (B := ctx.allow) h1step
    (hpv_raw_le_allowance (ctx.walk_mkLen_raw j)) (hpv_raw_le_allowance hsreq_enc)
  refine ⟨1 + (T_call + 2), runFrom_trans_enc Me ctx.enc ctx.w h1.1 h1.2
    ((QueryMachine.withCalls_runFrom_call _ _ _ _ ctx.w s_req gateStart T_call rfl hreq
      hT_pre hT_halt).trans (congrArg Sum.inl hres_eq)) fun t ht => ?_⟩
  have hcall_enc := QueryMachine.withCalls_runFrom_call_encoding_le (hpvCaller M e) _
    (hpvRequest (k := k) e) (hpvResume M e) ctx.w encHpv _
    (C := (encHpv s_req).length + (encHpv (ctx.mkWalkState (j + 1))).length)
    (D := (hpvConstW k s + hpvConstGate k Q) * ctx.baseS) rfl hreq hT_pre hT_halt (by omega)
    (hres_eq.symm ▸ Nat.le_add_left _ _)
    (fun u _ => hpv_callee_enc_le M e ctx.w ctx.b ctx.σ i ctx.q words u (by omega) hprev_len) t ht
  refine hpv_enc_le_allowance (c := 128 * (3 * hpvConstW k s + 2 * (k + 1) + 65) +
    (hpvConstW k s + hpvConstGate k Q) + 4) (hcall_enc.trans ?_) (by grind)
  nlinarith only [hsreq_enc, ctx.walk_mkLen_raw (j + 1), Nat.zero_le ctx.baseS]

private theorem walk_chain (ctx : HpvRunCtx M e) :
    ∃ U, (hpvEvalMachine M e).runFrom ctx.w (.inl (ctx.mkWalkState 0)) U =
        .inl (ctx.mkWalkState (2 ^ (ctx.q + 2) - 1)) ∧
      ∀ t ≤ U, (ctx.enc ((hpvEvalMachine M e).runFrom ctx.w (.inl (ctx.mkWalkState 0)) t)).length ≤
        ctx.allow := by
  have hmkLen (j : ℕ) : (ctx.enc (.inl (ctx.mkWalkState j))).length ≤ ctx.allow :=
    hpv_raw_le_allowance (ctx.walk_mkLen_raw j)
  refine QueryMachine.exists_runFrom_chain_encoding_le (M := hpvEvalMachine M e) (w := ctx.w)
    ctx.enc (fun j => .inl (ctx.mkWalkState j)) (2 ^ (ctx.q + 2) - 1) (hmkLen 0) fun j hj => ?_
  obtain ⟨_, _, _, _, hws_len, htop_le⟩ := ctx.walk_step_bounds j
  rcases hcur : ctx.walkStep^[j] ctx.initWalk with ⟨ws, tbl⟩
  rw [hcur] at hws_len htop_le
  have hcan : hpvCanStep (ctx.mkWalkState j) = true := by
    dsimp only [mkWalkState]
    rw [hcur]
    simp only [hpvCanStep, Bool.and_eq_true, decide_eq_true_eq, List.length_replicate]
    exact ⟨⟨hws_len, htop_le⟩, le_rfl⟩
  by_cases hcall : ctx.needsGate ws tbl
  · exact ctx.walk_step_call j hj ws tbl hcur hcan hcall
  · exact ⟨1, runFrom_step_enc (hpvEvalMachine M e) ctx.enc ctx.w
      (ctx.walk_step_direct j hj ws tbl hcur hcan hcall) (hmkLen j) (hmkLen (j + 1))⟩

private theorem final_halt_step (ctx : HpvRunCtx M e) :
    letI := ctx.hb
    let endSt := ctx.mkWalkState (2 ^ (ctx.q + 2) - 1)
    let haltedSt : HpvState := ⟨endSt.args, 4, ⟨endSt.walk.cur, endSt.walk.next, 0⟩, endSt.mem⟩
    (hpvEvalMachine M e).step ctx.w (.inl endSt) = .inl haltedSt ∧
      (ctx.enc (.inl haltedSt)).length ≤ ctx.allow ∧
      endSt.mem.tbl.lookup ctx.q = some (hpvDagValue M e ctx.w ctx.b ctx.q ctx.σ ctx.q) := by
  have := ctx.hb
  intro endSt haltedSt
  refine ⟨?_, ?_, lookup_eq_of_joint_walk (dagChild k ctx.σ ctx.q)
    (dagEvalGate M e ctx.w ctx.w.length ctx.b ctx.σ) (hpvFullSrc M e ctx.b) ctx.pebbles (ctx.q + 1)
    (hpvDagValue M e ctx.w ctx.b ctx.q ctx.σ) (dagChild_lt k ctx.σ ctx.q)
    (hpvDagValue_zero M e ctx.w ctx.b ctx.q ctx.σ)
    (fun i hi0 hidag => hpvDagValue_succ M e ctx.w ctx.b ctx.q ctx.σ i hi0 hidag) ctx.hreach⟩
  · dsimp only [endSt, mkWalkState]
    rw [hpv_step_lt3 _ _ _ _ _ _ _ (by decide)]
    simp only [hpvCallerStep, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
      hpvStepPhase2, Nat.sub_self, haltedSt, endSt, mkWalkState]
  · obtain ⟨hsl, htbl_len, _, _, _, _⟩ := ctx.walk_step_bounds (2 ^ (ctx.q + 2) - 1)
    rcases hst : ctx.walkStep^[2 ^ (ctx.q + 2) - 1] ctx.initWalk with ⟨ws, tbl⟩
    rw [hst] at hsl htbl_len
    change (encHpv haltedSt).length + 1 ≤ _
    dsimp only [haltedSt, endSt, mkWalkState]
    rw [hst]
    exact hpv_raw_le_allowance (ctx.walk_enc_bound 4 0 ws ([], []) tbl (by decide) hsl
      (length_encState_nil.trans (by grind)) htbl_len (by simp))

end Run

end HpvRunCtx

private theorem classify_hpvDagValue {k s : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (e : Q ≃ Fin s) (w : List Bool) (b : ℕ) [NeZero b] (q σ : ℕ) :
    RootDecision.classify k e ⟨b, hpvDagValue M e w b q σ q⟩ =
      if actualSchedule (MultiTapePTM.ofDeterministic M) w b (q := q) =
          MultiTapePTM.scheduleOfNat k q σ
        then RootDecision.boundaryDecision M w (q * b) else none := by
  rw [hpvDagValue, RootDecision.classify_ofFn_eq_decision_decode, Encoding.decode_encode]
  exact RootDecision.decision_value_eq_boundary M w b (MultiTapePTM.scheduleOfNat k q σ)

/-- Complete halting, root-classification, and `hpvAllowance` correctness of `hpvEvalMachine` for
any in-range schedule `σ < 3 ^ ((k + 1) * q)`, parameterized by a descending-DAG black-pebbling
bound at `hpvPebbleBudget`. -/
theorem hpvEvalMachine_run {k s : ℕ} {Q : Type} [Finite Q]
    (M : MultiTapeTM k Bool Q) (e : Q ≃ Fin s)
    (hpeb : ∀ {d N : ℕ}, 1 ≤ d → 2 ≤ N → ∀ {child : ℕ → Fin d → ℕ},
      (∀ i, 0 < i → ∀ a, child i a < i) → ∀ v : Fin N,
        BlackPebblable (Descending.graph child) (hpvPebbleBudget d N) v)
    (w : List Bool) (b : ℕ) [NeZero b] (q σ : ℕ) (hσ : σ < 3 ^ ((k + 1) * q)) :
    let start : HpvState ⊕ (HpvState × QueryReplay.CheckedGate.State k Q) :=
      .inl (hpvStartState ⟨w.length, b, σ, q⟩)
    ∃ T, (hpvEvalMachine M e).halted ((hpvEvalMachine M e).runFrom w start T) = true ∧
      Sum.elim (fun st0 => RootDecision.classify k e ⟨b, (st0.mem.tbl.lookup q).getD []⟩)
        (fun _ => none) ((hpvEvalMachine M e).runFrom w start T) =
        (if actualSchedule (MultiTapePTM.ofDeterministic M) w b (q := q) =
            MultiTapePTM.scheduleOfNat k q σ
          then RootDecision.boundaryDecision M w (q * b) else none) ∧
      ∀ t ≤ T, (hpvEvalEnc (k := k) (Q := Q) ((hpvEvalMachine M e).runFrom w start t)).length ≤
        hpvAllowance k (hpvConstK k s Q) w.length b q := by
  intro start
  have hbase_step := hpv_base_args_le (N := w.length) (b := b) hσ
  obtain ⟨hphase0_end, hphase0_len⟩ := hpv_phase0_run M e w b q σ hbase_step
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · refine ⟨hpvTailLen k b + 1, ?_, ?_, hphase0_len⟩
    · rw [hphase0_end]
      simp [hpvPhase0End, hpvEvalMachine, hpvCaller, QueryMachine.withCalls]
    · rw [hphase0_end]
      simp only [hpvPhase0End, ↓reduceIte, Sum.elim_inl, List.lookup, BEq.rfl, Option.getD_some,
        ← hpvDagValue_zero M e w b 0 σ]
      exact classify_hpvDagValue M e w b 0 σ
  · have hreach := (Descending.reach_wordStep_ready_iff_blackPebblable (dagChild k σ q)
      (fun i hi hiN a => (dagChild_lt k σ q i hi a).trans hiN)).mpr
      (hpeb (by omega) (by omega) (dagChild_lt k σ q) ⟨q, Nat.lt_succ_self q⟩)
    let ctx : HpvRunCtx M e := ⟨w, b, q, σ, ‹_›, hq_pos, hbase_step, hreach⟩
    have hp0_ne : (hpvEvalMachine M e).runFrom w start (hpvTailLen k b + 1) =
        .inl (ctx.mkP1 [] [] [] 1) := by
      rw [hphase0_end]
      simp [hpvPhase0End, hq_pos.ne', HpvRunCtx.mkP1, HpvRunCtx.args, ctx]
    obtain ⟨hphase1_end, hphase1_len⟩ := ctx.phase1_run
    obtain ⟨U, hU_run, hU_bound⟩ := ctx.walk_chain
    obtain ⟨hfin_step, hfin_enc, hlookup⟩ := ctx.final_halt_step
    let Me := hpvEvalMachine M e
    have h01 := runFrom_trans_enc Me ctx.enc w hp0_ne hphase0_len hphase1_end hphase1_len
    have h012 := runFrom_trans_enc Me ctx.enc w h01.1 h01.2 hU_run hU_bound
    have hfin := runFrom_step_enc Me ctx.enc w hfin_step (hU_run ▸ hU_bound U le_rfl) hfin_enc
    have htot := runFrom_trans_enc Me ctx.enc w h012.1 h012.2 hfin.1 hfin.2
    refine ⟨_, htot.1 ▸ rfl, ?_, htot.2⟩
    rw [htot.1]
    simp only [Sum.elim_inl,
      show (ctx.mkWalkState (2 ^ (ctx.q + 2) - 1)).mem.tbl.lookup q = _ from hlookup,
      Option.getD_some]
    exact classify_hpvDagValue M e w b q σ

end Cslib.Complexity.HopcroftPaulValiant.Internal
