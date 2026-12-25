/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Reachability.Reingold
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.Amplification
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.BPLAmplification
import CslibFrontier.Computability.Complexity.Classes.LogSpace.USTCON
import CslibFrontier.Computability.Complexity.Problems.STCON.Completeness
import CslibFrontier.Computability.Complexity.Problems.STCON.Search
import CslibFrontier.Computability.Complexity.Problems.STCON.JustesenSourceLoop.Scheduler
import CslibFrontier.Computability.Complexity.Problems.UGAP
import CslibFrontier.Computability.Complexity.Problems.USTCON.RandomWalk
import CslibFrontier.Foundations.Combinatorics.Expander.LowerBound
meta import CslibFrontier.Computability.Complexity.Problems.STCON.SeedScheduler
meta import CslibFrontier.Computability.Complexity.Problems.STCON.SeedScheduler.Machine

/-!
# Directed/undirected connectivity, Reingold walk, and seed-scheduler regression tests

Concrete bit-by-bit encodings and reachability/non-reachability witnesses for `STCON`, `USTCON`,
`UGAP`, and Reingold's transformation, `#guard` execution traces for the binary seed/source
scheduler and its query-machine wrapper, and the `encJustesenSeedSchedulerState` compatibility
guard.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.STCON

open Cslib Cslib.Complexity

/-- The path `0 → 1 → 2`, from `0` to `2`. -/
private def pathInstance : STCONInstance where
  n := 3
  adj a b := decide ((a : ℕ) + 1 = b)
  s := 0
  t := 2

/-- The single arc `1 → 0`, from `0` to `1`. -/
private def backInstance : STCONInstance where
  n := 2
  adj a b := decide ((a : ℕ) = 1 ∧ (b : ℕ) = 0)
  s := 0
  t := 1

-- The encoding of the path: `1^3 0`, `1^0 0`, `1^2 0`, then the matrix row by row.
example : pathInstance.encode =
    [true, true, true, false, false, true, true, false,
      false, true, false, false, false, true, false, false, false] := by
  decide

private theorem pathInstance_mem : pathInstance ∈ STCON :=
  (Relation.ReflTransGen.single (show pathInstance.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ from rfl)).tail
    (show pathInstance.Adj ⟨1, by decide⟩ ⟨2, by decide⟩ from rfl)

private theorem backInstance_notMem : backInstance ∉ STCON := by
  have key : ∀ x, Relation.ReflTransGen backInstance.Adj backInstance.s x → (x : ℕ) = 0 := by
    intro x hx
    induction hx with
    | refl => rfl
    | @tail y z _ hyz ih =>
      have hz := z.isLt
      change decide ((y : ℕ) = 1 ∧ (z : ℕ) = 0) = true at hyz
      simp only [decide_eq_true_eq] at hyz
      omega
  intro h
  exact absurd (key _ h) (by decide)

example : STCON.searchProgram.toNondeterministicQueryMachine.Accepts pathInstance.encode :=
  (STCON.accepts_searchProgram_iff _).mpr pathInstance_mem

example : ¬ STCON.searchProgram.toNondeterministicQueryMachine.Accepts backInstance.encode :=
  fun h => backInstance_notMem ((STCON.accepts_searchProgram_iff _).mp h)

/-- The edge on two vertices, from `0` to `1`. -/
private def edgeInstance : USTCONInstance where
  n := 2
  adj a b := decide (a ≠ b)
  symm a b := by simp [ne_comm]
  loopless a := by simp
  s := 0
  t := 1

/-- The empty graph on two vertices, from `0` to `1`. -/
private def emptyInstance : USTCONInstance where
  n := 2
  adj _ _ := false
  symm _ _ := rfl
  loopless _ := rfl
  s := 0
  t := 1

-- The encoding of the edge: `1^2 0`, `1^0 0`, `1^1 0`, then the matrix row by row.
example :
    edgeInstance.encode = [true, true, false, false, true, false, false, true, true, false] := by
  decide

private theorem edgeInstance_mem : edgeInstance ∈ USTCON :=
  SimpleGraph.Adj.reachable (by decide)

private theorem emptyInstance_notMem : emptyInstance ∉ USTCON := by
  intro h
  obtain ⟨p⟩ := h
  cases p with
  | cons hadj _ =>
    have h := (USTCONInstance.graph_adj emptyInstance).1 hadj
    contradiction

-- One random-walk machine accepts the edge on at least half of its coin strings, and the empty
-- graph on none.
example : ∃ (k : ℕ) (State : Type) (M : Turing.MultiTapePTM k Bool State) (t t' : ℕ),
    2 ^ t ≤ 2 * M.acceptCoins edgeInstance.encode t ∧
      M.acceptCoins emptyInstance.encode t' = 0 := by
  obtain ⟨k, State, -, M, c, hM⟩ := USTCON_mem_RL_via_randomWalk
  obtain ⟨-, t, -, hmem, -⟩ := hM edgeInstance
  obtain ⟨-, t', -, -, hnot⟩ := hM emptyInstance
  exact ⟨k, State, M, t, t', hmem edgeInstance_mem, hnot emptyInstance_notMem⟩

-- The random walk places `USTCON` in `BPL` with every admissible error, here an inverse
-- exponential in the square of the input length and a constant close to one half.
example : USTCON ∈ BPLWithError encUSTCON
    fun I => (1 / 2) ^ ((encUSTCON I).length ^ 2 + 2) := by
  have hBPL := RL_subset_BPL USTCON_mem_RL_via_randomWalk
  rw [BPL_eq_BPLWithError] at hBPL
  refine BPLWithError.amplify (p := fun n => n ^ 2 + 2) (q := fun _ => 6) (by fun_prop)
    (by fun_prop) (fun _ => Nat.succ_pos 5) (BPLWithError_mono (fun _ => ?_) hBPL)
  norm_num

example : USTCON ∈ BPLWithError encUSTCON fun _ => 49 / 100 := by
  rw [BPLWithError_const_eq_BPL (by norm_num) (by norm_num)]
  exact RL_subset_BPL USTCON_mem_RL_via_randomWalk

namespace UGAP

open Turing.MultiTapeTM

private def singletonUSTCON : USTCONInstance where
  n := 1
  adj _ _ := false
  symm _ _ := rfl
  loopless _ := rfl
  s := 0
  t := 0

private def emptyEq : UGAPInstance := ⟨[], 0, 0⟩
private def emptyNe : UGAPInstance := ⟨[], 0, 1⟩
private def reversedEdge : UGAPInstance := ⟨[(1, 0)], 0, 1⟩
private def selfLoopMulti : UGAPInstance := ⟨[(0, 0), (1, 2), (2, 1), (1, 2)], 0, 2⟩
private def selfLoopMultiConnected : UGAPInstance := ⟨[(0, 0), (1, 2), (2, 1), (1, 2)], 1, 2⟩
private def largeLabel : UGAPInstance := ⟨[(0, 1000000), (1000000, 2000000)], 0, 2000000⟩

-- Concrete `module`-mode boundary witnesses: empty edge list (`s = t` and `s ≠ t`), `n = 1`,
-- reversed edge, self-loops/multi-edges, disconnected component, large binary vertex IDs,
-- `encUGAP` layout, and vertex-count compression `toUSTCON.n = 2 * |E| + 2`.
example (I : UGAPInstance) :
    encUGAP I = encProd encEdgeList (encProd encNat encNat) (I.edges, I.s, I.t) ∧
    I.graph = Graph.toSimpleGraph ⟨[], I.edges⟩ ∧
    UGAPInstance.ofUSTCON USTCONInstance.edgeTwo = ⟨[(0, 1)], 0, 1⟩ ∧
    UGAPInstance.ofUSTCON USTCONInstance.emptyTwo = ⟨[], 0, 1⟩ ∧
    UGAPInstance.ofUSTCON singletonUSTCON = emptyEq ∧
    emptyEq.toUSTCON.n = 2 ∧
    largeLabel.toUSTCON.n = 6 :=
  ⟨rfl, rfl, rfl, rfl, rfl, emptyEq.toUSTCON_n, largeLabel.toUSTCON_n⟩

example :
    emptyEq ∈ UGAP ∧ emptyNe ∉ UGAP ∧ reversedEdge ∈ UGAP ∧
    selfLoopMulti ∉ UGAP ∧ selfLoopMultiConnected ∈ UGAP ∧ largeLabel ∈ UGAP ∧
    emptyEq.toUSTCON ∈ USTCON ∧ emptyNe.toUSTCON ∉ USTCON ∧
    largeLabel.toUSTCON ∈ USTCON ∧
    UGAPInstance.ofUSTCON singletonUSTCON ∈ UGAP := by
  have hEmptyEq : emptyEq ∈ UGAP := SimpleGraph.Reachable.rfl
  have hEmptyNe : emptyNe ∉ UGAP := by
    rintro ⟨p⟩
    cases p with
    | cons hadj _ =>
      have h := UGAPInstance.graph_adj.1 hadj
      simp [emptyNe] at h
  have hRev : reversedEdge ∈ UGAP :=
    SimpleGraph.Adj.reachable
      (UGAPInstance.graph_adj.2 ⟨by decide, Or.inr (by simp [reversedEdge])⟩)
  have hDisconn : selfLoopMulti ∉ UGAP := by
    rintro ⟨p⟩
    cases p with
    | cons hadj _ =>
      obtain ⟨hne, hmem⟩ := UGAPInstance.graph_adj.1 hadj
      simp only [selfLoopMulti, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hne hmem
      omega
  have hConn : selfLoopMultiConnected ∈ UGAP :=
    SimpleGraph.Adj.reachable
      (UGAPInstance.graph_adj.2 ⟨by decide, Or.inl (by simp [selfLoopMultiConnected])⟩)
  have hLarge : largeLabel ∈ UGAP :=
    (SimpleGraph.Adj.reachable (u := 0) (v := 1000000)
      (UGAPInstance.graph_adj.2 ⟨by decide, Or.inl (by simp [largeLabel])⟩)).trans
      (SimpleGraph.Adj.reachable (u := 1000000) (v := 2000000)
        (UGAPInstance.graph_adj.2 ⟨by decide, Or.inl (by simp [largeLabel])⟩))
  exact ⟨hEmptyEq, hEmptyNe, hRev, hDisconn, hConn, hLarge,
    emptyEq.toUSTCON_mem_iff.2 hEmptyEq,
    fun h => hEmptyNe (emptyNe.toUSTCON_mem_iff.1 h),
    largeLabel.toUSTCON_mem_iff.2 hLarge,
    (UGAPInstance.ofUSTCON_mem_iff singletonUSTCON).2 SimpleGraph.Reachable.rfl⟩

end UGAP

namespace Reingold

open Cslib.RotationMap Cslib.Reachability.Reingold

-- Positive/negative Reingold walk witnesses on `⊤` and `⊥ : SimpleGraph (Fin 2)`.
example : ∃ k : Fin (walkLength (Nat.clog 2 2)) → Label,
    (((graph (⊤ : SimpleGraph (Fin 2)) (Nat.clog 2 2)).pow (walkLength (Nat.clog 2 2))).neighbor
      (start 0 (Nat.clog 2 2)) k).root.1 = 1 :=
  (reachable_iff_exists_walk ⊤ 0 1).1 (SimpleGraph.Adj.reachable (by decide))

example (k : Fin (walkLength 1) → Label) :
    (((graph (⊥ : SimpleGraph (Fin 2)) 1).pow (walkLength 1)).neighbor (start 0 1) k).root.1 ≠
      1 := by
  intro h
  have := (reachable_iff_exists_walk_of_le_two_pow ⊥ (by norm_num) 0 1).2 ⟨k, h⟩
  rw [SimpleGraph.reachable_bot] at this
  exact absurd this (by decide)

-- Non-vacuous spectral-gap witness for `reingoldStep` on the complete rotation map.
example :
    (1 / 5 : ℝ) ≤ 1 - (reingoldStep base baseEquiv (complete Label)).spectralExpansion := by
  have h := min_le_one_sub_spectralExpansion_reingoldStep base baseEquiv spectralExpansion_base_le
    (complete Label) (γ := 1) zero_le_one (by rw [spectralExpansion_complete, sub_zero])
  exact (by norm_num : (1 / 5 : ℝ) ≤ min (6 / 5 * 1) (1 / 5)).trans h

end Reingold

namespace SeedScheduler

open Cslib.Complexity.STCON Cslib.DoubleCounting
open Turing Turing.DoubleCounting Turing.MultiTapeTM

private def setup : SeedSearchSetup :=
  ⟨⟨⟨0, 1, 2, 0⟩, ⟨⟨2, 1, 4⟩, 2, 4⟩⟩, 0, 2⟩

private theorem sourceValid : setup.sourceID < setup.parameters.search.subdivision.vertexCount :=
  by decide

private theorem rootValid (i : ℕ) (hi : i < setup.parameters.search.subdivision.originalCount) :
    setup.originalSourceID i < setup.parameters.search.subdivision.vertexCount := by
  change i < 2 at hi
  rw [SeedSearchSetup.originalSourceID]
  change (1 + 1) * i < 4
  omega

private def scan (f : SeedSchedulerFrame) : List (Option ControllerVerdict) :=
  if f.answer.isNone then [some (.decided false), some (.decided false)]
  else if f.cursor == 1 && f.request.sourceID == 2 then
    if f.request.seed == 0 then [some (.bad 0)] else [some (.decided true)]
  else []

set_option linter.hashCommand false in
#guard (runSeedSchedulerFor setup sourceValid rootValid scan).map
    (Option.map fun a => (a.seed.val, a.reachable)) == List.replicate 4 (some (1, false))

set_option linter.hashCommand false in
#guard
  let run := do
    let designated ← seedSchedulerCandidate setup 0
    let .inl skip ← seedSchedulerStep designated (some (.decided false)) | none
    if skip.needsScan then none else
    let .inl indexed ← seedSchedulerStep skip none | none
    if !indexed.needsScan || indexed.request.sourceID != 2 then none else
    let .inl next ← seedSchedulerStep indexed (some (.bad 0)) | none
    if next.request.seed != 1 || !next.needsScan then none else
    let .inl skip ← seedSchedulerStep next (some (.decided false)) | none
    let .inl indexed ← seedSchedulerStep skip none | none
    let .inr answer ← seedSchedulerStep indexed (some (.decided true)) | none
    pure answer
  run == some (some false)

set_option linter.hashCommand false in
#guard
  match seedSchedulerCandidate setup 3 with
  | none => false
  | some last =>
    (seedSchedulerStep last none).isNone &&
      (match seedSchedulerStep last (some (.bad 0)) with
       | some (.inr none) => true
       | _ => false)

private def rejecting (_ : SeedSchedulerFrame) :
    OptionT (StateM ℕ) (Option ControllerVerdict) :=
  OptionT.mk fun t => (none, t + 1)

set_option linter.hashCommand false in
#guard
  let result := (runSeedSchedulerFor setup sourceValid rootValid rejecting).run 0
  result.1.isNone && result.2 == 1

-- `encJustesenSeedSchedulerState` agrees bit-for-bit with the former pair encoding.
example (s : JustesenSeedSchedulerState) :
    encJustesenSeedSchedulerState s =
      encProd Cslib.Code.JustesenFamily.encFieldContext
        (SeedSchedulerMachine.encState encJustesenSourceLoopState) (s.field, s.state) := rfl

-- External-`module` transparency checks: the scheduler definitions and projections unfold
-- definitionally through ordinary public imports (no `import all`).
example {k : ℕ} {State : Type} [Fintype State] (ntm : MultiTapeNTM k Bool State) (c : ℕ)
    (setup : SeedSearchSetup) (field : Cslib.Code.JustesenFamily.FieldContext) (w : List Bool)
    (s : JustesenSeedSchedulerState) (b : Option Bool × Bool) :
    justesenSeedSchedulerScan ntm c =
      justesenSourceLoop ntm c ⟨configurationJustesenSubdivisionContext ntm c [] 0, 0, 0⟩ 0 ∧
    justesenSeedSchedulerFor ntm c setup field =
      SeedSchedulerMachine.machine setup (justesenSeedSchedulerScan ntm c)
        (fun request => justesenSourceLoopEntryOfRequest request field) SourceRoundLoop.reply ∧
    (justesenSeedScheduler ntm c).init =
      ⟨configurationFieldContext ntm c [],
        (justesenSeedSchedulerFor ntm c (configurationSeedSearchSetup ntm c [])
          (configurationFieldContext ntm c [])).init⟩ ∧
    (justesenSeedScheduler ntm c).query s =
      (justesenSeedSchedulerFor ntm c (configurationSeedSearchSetup ntm c []) s.field).query
        s.state ∧
    (justesenSeedScheduler ntm c).next (s, b) =
      ⟨s.field,
        (justesenSeedSchedulerFor ntm c (configurationSeedSearchSetup ntm c []) s.field).next
          (s.state, b)⟩ ∧
    (justesenSeedScheduler ntm c).halted s =
      (justesenSeedSchedulerFor ntm c (configurationSeedSearchSetup ntm c []) s.field).halted
        s.state ∧
    (justesenSeedScheduler ntm c).accept s =
      (justesenSeedSchedulerFor ntm c (configurationSeedSearchSetup ntm c []) s.field).accept
        s.state ∧
    (configurationJustesenSeedSchedulerEntry ntm c w).field = configurationFieldContext ntm c w ∧
    (configurationJustesenSeedSchedulerEntry ntm c w).state =
      (justesenSeedSchedulerFor ntm c (configurationSeedSearchSetup ntm c w)
        (configurationFieldContext ntm c w)).init ∧
    configurationJustesenSeedSchedulerClock ntm c w =
      let size := (configurationSeedSearchSetup ntm c w).parameters.search
      size.seedLimit * ((1 + size.subdivision.originalCount) *
        (configurationJustesenSourceLoopClock ntm c w + 1)) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example {k : ℕ} {State : Type} [Fintype State] (ntm : MultiTapeNTM k Bool State) (c : ℕ)
    (s : JustesenSeedSchedulerState) :
    (justesenSeedScheduler ntm c).accept s = true ↔
      ∃ a, SeedSchedulerMachine.reply s.state = some (some a) ∧ a.reachable = true :=
  SeedSchedulerMachine.machine_accept_iff _ _ _ _ s.state

end SeedScheduler

namespace SeedSchedulerMachine

open Cslib.Complexity.STCON Cslib.Complexity.STCON.SeedSchedulerMachine Cslib.DoubleCounting
open Turing

private def setup : SeedSearchSetup :=
  ⟨⟨⟨0, 1, 2, 0⟩, ⟨⟨2, 1, 4⟩, 2, 4⟩⟩, 0, 2⟩

private def scan : NondeterministicQueryMachine (ℕ ⊕ Option Bool) where
  init := .inl 0
  query := Sum.elim id (fun _ => 0)
  next | (_, read, choice) => .inr (if choice then none else read)
  halted := Sum.elim (fun _ => false) (fun _ => true)
  accept := Sum.elim (fun _ => false) Option.isSome

private def verdict : ℕ ⊕ Option Bool → Option ControllerVerdict :=
  Sum.elim (fun _ => none) (Option.map ControllerVerdict.decided)

private def scheduler := machine setup scan (fun r => .inl r.sourceID) verdict

set_option linter.hashCommand false in
#guard
  let final := scheduler.run [false, false, true] (List.replicate 5 false)
  decide (reply final = some (some ⟨0, false⟩)) && !(scheduler.accept final)

set_option linter.hashCommand false in
#guard
  let final := scheduler.run [true, false, false] (List.replicate 5 false)
  scheduler.accept final && decide (reply final = some (some ⟨0, true⟩))

set_option linter.hashCommand false in
#guard
  let final := scheduler.run [false, false, true] [false, false, true]
  scheduler.halted final && (reply final).isNone

set_option linter.hashCommand false in
#guard
  let frame := seedSchedulerFrame setup 0 (some (0, false)) setup.sourceID
  match scheduler.step [] (.inl (.inr (frame, .inr none))) false with
  | .inl (.inr (next, .inl 2)) => next.cursor == 1 && next.answer == some false
  | _ => false

set_option linter.hashCommand false in
#guard
  let search := { setup.parameters.search with seedLimit := 0 }
  let parameters := { setup.parameters with search }
  let emptyScheduler := machine { setup with parameters } scan (fun r => .inl r.sourceID) verdict
  emptyScheduler.halted emptyScheduler.init &&
    decide (reply emptyScheduler.init = some none) && !(emptyScheduler.accept emptyScheduler.init)

end SeedSchedulerMachine

end CslibFrontierTests.STCON
