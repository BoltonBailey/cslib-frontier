/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Allocation
import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Native.ExtractSource
import CslibFrontier.Computability.WordRAM.Realization.Basic
import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Native.Gather
import CslibFrontier.Computability.WordRAM.Realization.Witness
import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Native.Scatter
import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Native.ScatterList
import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Native.Extract
import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Native.Backend
import CslibFrontierTests.FibonacciHeapNativeCore
import Mathlib.Tactic.FinCases

/-!
# Native Fibonacci heap extraction and backend tests

Consolidated tests for native Word-RAM extraction source fixtures, gathering, scattering, scatter-
list, full extract-min, and typed backend execution.
-/

set_option linter.privateModule false

/-! ## Exact extraction-result erasure -/
namespace CslibFrontierTests.FibonacciHeapNativeExtractSource

open Cslib.DataStructure Cslib.DataStructure.PriorityQueue
open Cslib.WordRAM Cslib.WordRAM.Realization FibonacciHeap FibonacciHeap.Native

/-- The exact erasure equation preserves the full memory and history pair, even before any
particular allocated layout or validity hypothesis is supplied. -/
example {n : ℕ} (L : Record.Layout (Cell.ok n)) (handlerWidth w : ℕ) (mem : Memory.State) :
    ((Memory.spec w).runClient mem
      (Cslib.DataStructure.link (E := Memory.spec handlerWidth) (L.methods handlerWidth)
        (extractRaw n))).2 =
      ((Memory.spec w).runClient mem
        (Cslib.DataStructure.link (E := Memory.spec handlerWidth) (L.methods handlerWidth)
          (extractMin n))).2 := by
  rw [runClient_extractRaw]
  rfl

/-- The original allocator admits zero capacity at width three, retaining the maximum input. -/
def emptyZero : Memory.State :=
  (Memory.spec 3).clientState (Memory.State.init [7])
    ((zeroAllocator (n := 0) (K := 7) (w := 3) (by decide) (by decide)).run (pure ()))

example :
    let p := Cslib.DataStructure.link (E := Memory.spec 0) ((layout 0 2).methods 0) (extractRaw 0)
    (Memory.spec 3).ValidHistory emptyZero ((Memory.spec 3).clientHistory emptyZero p) ∧
    (Memory.spec 3).clientResult emptyZero p = none ∧ memoryCost p emptyZero = 1 ∧
    ((Memory.spec 3).clientState emptyZero p).mem 1 = 7 ∧
    ((Memory.spec 3).clientState emptyZero p).frontier = 7 := by decide

/-- One actual valid insertion at the original maximum key. -/
def singleton : Memory.State :=
  (Memory.spec 5).clientState (Memory.State.init [31])
    ((zeroAllocator (n := 1) (K := 31) (w := 5) (by decide) (by decide)).run
      ((indexedMinPQSpec 1 31).call (.insert 0 31)))

example :
    let p := Cslib.DataStructure.link (E := Memory.spec 0) ((layout 1 2).methods 0) (extractRaw 1)
    (Memory.spec 5).ValidHistory singleton ((Memory.spec 5).clientHistory singleton p) ∧
    (Memory.spec 5).clientResult singleton p = some (0, 31) ∧ memoryCost p singleton = 12 ∧
    ((Memory.spec 5).clientState singleton p).mem 1 = 31 ∧
    ((Memory.spec 5).clientState singleton p).frontier = 16 := by decide

end CslibFrontierTests.FibonacciHeapNativeExtractSource

/-! ## Native zero-capacity table scan -/
namespace CslibFrontierTests.FibonacciHeapNativeGather

open Cslib.DataStructure Cslib.DataStructure.PriorityQueue
open Cslib.WordRAM Cslib.WordRAM.Realization FibonacciHeap FibonacciHeap.Native
open Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap
open FibonacciHeapNativeExtractSource

private theorem zero_allocated : (layout 0 2).Inv emptyZero := by
  let a := zeroAllocator (n := 0) (K := 7) (w := 3) (by decide) (by decide)
  have hv : (indexedMinPQSpec 0 7).ValidHistory a.init
      ((indexedMinPQSpec 0 7).clientHistory a.init (pure ())) := trivial
  have hi : (framed (n := 0) (K := 7) (w := 3) (by decide) (by decide) 2).inv emptyZero :=
    (a.run_correct (pure ()) (Memory.zeroAbove_init [7]) (by decide) hv).2.2.1
  exact hi.1

private theorem zero_wellFormed : Memory.WellFormed 3 emptyZero := by
  have hv : (Memory.spec 3).ValidHistory (Memory.State.init [7])
      ((Memory.spec 3).clientHistory (Memory.State.init [7])
        ((zeroAllocator (n := 0) (K := 7) (w := 3) (by decide) (by decide)).run (pure ()))) :=
    by decide
  have h := (Memory.wellFormed_init (by decide) (by decide) :
    Memory.WellFormed 3 (Memory.State.init [7])).run hv
  rw [StateTransitionSpec.run_runClient] at h
  exact h

/-- The original `Gathering` assumptions are inhabited at zero capacity, with one table slot. -/
theorem zero_gathering : Gathering 0 (view 0 ((layout 0 2).abs emptyZero)) [] [] 0 := by
  refine ⟨SlotInv.empty ?_, ?_, Or.inl ⟨rfl, by decide⟩, by decide, by decide⟩
  · intro d hd
    obtain rfl : d = 0 := by omega
    decide
  · intro T hT
    contradiction

example : Fits 3 (2 + (9 * 0 + 5)) ∧ ¬Fits 3 8 := by decide

noncomputable section

private abbrev slots := 0 + realizes_gather.scratchSize + 1
private abbrev regs := 5 + slots
private def frontier : Fin regs := ⟨4, by unfold regs; omega⟩
private def source (i : Fin 4) : Fin regs := ⟨i, by unfold regs; omega⟩
private def scratch (i : Fin slots) : Fin regs := ⟨5 + i, by unfold regs; omega⟩

private def loaded : Data regs where
  regs i := if i = frontier then emptyZero.frontier else if i.val = 1 then 2
    else if i.val = 2 then 1 else 0
  mem := emptyZero.mem

/-- The selected native emitter executes the actual single-query scan at width three, with
full source memory equality and the original maximum input/frontier retained. -/
example : ∃ y, ExecWithin 3 (realizes_gather.code frontier source scratch) loaded y
      (2 * realizes_gather.factor) ∧ y.mem = emptyZero.mem ∧ y.mem 1 = 7 ∧
    y.regs frontier = 7 := by
  have hi : Function.Injective scratch := by
    intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    simpa only [scratch, Nat.add_left_cancel_iff] using this
  have hd : ∀ i j, source i ≠ scratch j := by
    intro i j h
    have := congrArg Fin.val h
    simp only [source, scratch] at this
    have := i.isLt
    omega
  have hf : ∀ j, scratch j ≠ frontier := by
    intro j h
    have := congrArg Fin.val h
    simp only [scratch, frontier] at this
    omega
  have hs : ∀ i, source i ≠ frontier := by
    intro i h
    have := congrArg Fin.val h
    simp only [source, frontier] at this
    have := i.isLt
    omega
  have hb : loaded.Bounded 3 := by
    refine ⟨fun i => ?_, zero_wellFormed.mem_fits⟩
    dsimp only [loaded]
    split_ifs
    · exact zero_wellFormed.frontier_fits
    · decide
    · decide
    · decide
  have hin : loaded.regs ∘ source = (![0, 2, 1, 0] : Fin 4 → ℕ) := by
    funext i
    fin_cases i <;> rfl
  have hp : memoryState frontier loaded = emptyZero := rfl
  have hSafe : gatherSafe 3 ![0, 2, 1, 0] emptyZero :=
    gatherSafe_of_gathering (by decide) zero_allocated zero_gathering
      (by intro T hT; contradiction) (by decide)
  have hspec := (realizes_gather.code_spec frontier source scratch hi hd hf hs).2 3
    (![0, 2, 1, 0] : Fin 4 → ℕ) loaded hb hin
  rw [hp] at hspec
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.add_zero] at hspec
  obtain ⟨y, hy, hm, _, _⟩ := hspec hSafe (by decide)
  have hc : memoryCost (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 0 2).methods 0)
      (gather 1 0)) emptyZero = 1 := by decide
  rw [hc] at hy
  refine ⟨y, ?_, (congrArg Memory.State.mem hm).trans (by rfl),
    (congrFun (congrArg Memory.State.mem hm) 1).trans (by decide),
    (congrArg Memory.State.frontier hm).trans (by decide)⟩
  simpa only [Nat.mul_comm] using hy

end

end CslibFrontierTests.FibonacciHeapNativeGather

/-! ## Native consolidation from a real source table collision -/
namespace CslibFrontierTests.FibonacciHeapNativeScatter

open Cslib.DataStructure Cslib.DataStructure.PriorityQueue
open Cslib.WordRAM Cslib.WordRAM.Realization FibonacciHeap FibonacciHeap.Native
open Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap

/-- Three original insertions; extraction phases can consume these distinct singleton roots. -/
def threeRootClient : (indexedMinPQSpec 3 63).Client Unit := do
  (indexedMinPQSpec 3 63).call (.insert 0 31)
  (indexedMinPQSpec 3 63).call (.insert 1 7)
  (indexedMinPQSpec 3 63).call (.insert 2 63)

/-- Original source allocation and inserts, above an untouched maximum-word input. -/
def threeRoots : Memory.State :=
  (Memory.spec 6).clientState (Memory.State.init [63])
    ((zeroAllocator (n := 3) (K := 63) (w := 6) (by decide) (by decide)).run threeRootClient)

/-- The table's degree-zero slot holds root `1`, as after one source placement. -/
def occupied : Memory.State :=
  (Memory.spec 6).clientState threeRoots (Memory.write (2 + 8 * 3) 2)

private theorem occupied_wellFormed : Memory.WellFormed 6 occupied := by
  have hv : (Memory.spec 6).ValidHistory (Memory.State.init [63])
      ((Memory.spec 6).clientHistory (Memory.State.init [63])
        ((zeroAllocator (n := 3) (K := 63) (w := 6) (by decide) (by decide)).run
          threeRootClient)) :=
    by decide
  have hw := (Memory.wellFormed_init (by decide) (by decide) :
    Memory.WellFormed 6 (Memory.State.init [63])).run hv
  rw [StateTransitionSpec.run_runClient] at hw
  change Memory.WellFormed 6 threeRoots at hw
  have hv' : (Memory.spec 6).ValidHistory threeRoots
      ((Memory.spec 6).clientHistory threeRoots (Memory.write (2 + 8 * 3) 2)) := by decide
  have h := hw.run hv'
  rw [StateTransitionSpec.run_runClient] at h
  exact h

private theorem occupied_allocated : (layout 3 2).Inv occupied := by
  let a := zeroAllocator (n := 3) (K := 63) (w := 6) (by decide) (by decide)
  have hv : (indexedMinPQSpec 3 63).ValidHistory a.init
      ((indexedMinPQSpec 3 63).clientHistory a.init threeRootClient) := by
    change ((none : Option ℕ) = none ∧ (31 : ℕ) ≤ 63) ∧
      ((none : Option ℕ) = none ∧ (7 : ℕ) ≤ 63) ∧
      ((none : Option ℕ) = none ∧ (63 : ℕ) ≤ 63) ∧ True
    decide
  have hi : (framed (n := 3) (K := 63) (w := 6) (by decide) (by decide) 2).inv threeRoots :=
    (a.run_correct _ (Memory.zeroAbove_init [63]) (by decide) hv).2.2.1
  exact hi.1

/-- A concrete instance of the existing forest placement assumptions supplies native safety. -/
theorem occupied_placing : Placing 2 (2 : Fin 3) (view 3 ((layout 3 2).abs occupied))
    (.node 0 []) [.node 1 []] 0 := by
  have h0 : ValidRoot (view 3 ((layout 3 2).abs occupied)) none (.node (0 : Fin 3) []) :=
    ValidRoot.singleton (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 : ValidRoot (view 3 ((layout 3 2).abs occupied)) none (.node (1 : Fin 3) []) :=
    ValidRoot.singleton (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, h0, by decide, by decide⟩
  refine ⟨by decide, ?_, ?_, ?_, by decide, Or.inl rfl⟩
  · intro T hT
    simp only [List.mem_singleton] at hT
    subst T
    exact ⟨h1, by decide⟩
  · intro T hT
    simp only [List.mem_singleton] at hT
    subst T
    decide
  · intro d hd hnone
    have hd' : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd' with rfl | rfl | rfl | rfl
    · exact (hnone (.node 1 []) (by simp) rfl).elim
    · decide
    · decide
    · decide

example : scatterSafe 6 ![3, 2, 0, 0] occupied :=
  scatterSafe_of_placing (by decide) occupied_allocated occupied_placing

private theorem max_safe : scatterSafe 6 ![3, 2, 0, 63] occupied := by
  let next := (Memory.spec 0).clientState occupied
    (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0) (scatterStep (0, 63)))
  change Fits 6 (2 + (9 * 3 + 5)) ∧ (0 : ℕ) < 3 ∧
    (scatterStepSafe 6 ![3, 2, 0, 63] occupied ∧ scatterStepSafe 6 ![3, 2, 1, 63] next ∧ True)
  exact ⟨by decide, by decide, ⟨by unfold scatterStepSafe linkSafe linkAsSafe; decide,
    by unfold scatterStepSafe linkSafe linkAsSafe next; decide, trivial⟩⟩

private theorem source_run (w md : ℕ) : (Memory.spec w).runClient occupied
    (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0) (scatter 4 0 md)) =
    (max md 1, (Memory.spec w).clientState occupied
      (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0) (scatter 4 0 0)),
      (Memory.spec w).clientHistory occupied
        (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0)
          (scatter 4 0 0))) := by
  rfl

private theorem source_valid (md : ℕ) : (Memory.spec 6).ValidHistory occupied
    ((Memory.spec 6).clientHistory occupied
      (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0)
        (scatter 4 0 md))) := by
  rw [StateTransitionSpec.clientHistory, source_run 6 md]
  change (Memory.spec 6).ValidHistory occupied ((Memory.spec 6).clientHistory occupied
    (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0) (scatter 4 0 0)))
  decide

private theorem source_cost (md : ℕ) : memoryCost
    (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0) (scatter 4 0 md))
    occupied = 14 := by
  unfold memoryCost
  rw [StateTransitionSpec.clientHistory, source_run 0 md]
  change memoryCost
    (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0) (scatter 4 0 0))
    occupied = 14
  decide

noncomputable section

private abbrev slots := 1 + realizes_scatter.scratchSize + 1
private abbrev regs := 5 + slots
private def frontier : Fin regs := ⟨4, by unfold regs; omega⟩
private def source (i : Fin 4) : Fin regs := ⟨i, by unfold regs; omega⟩
private def scratch (i : Fin slots) : Fin regs := ⟨5 + i, by unfold regs; omega⟩

private def loaded (md : ℕ) : Data regs where
  regs i := if i = frontier then occupied.frontier else if i.val = 0 then 3
    else if i.val = 1 then 2 else if i.val = 3 then md else 0
  mem := occupied.mem

private theorem native_scatter (md : ℕ) (hmd : Fits 6 md)
    (hSafe : scatterSafe 6 ![3, 2, 0, md] occupied) :
    ∃ y, ExecWithin 6 (realizes_scatter.code frontier source scratch) (loaded md) y
        (15 * realizes_scatter.factor) ∧ y.regs (scratch 0) = max md 1 ∧
      y.mem 26 = 0 ∧ y.mem 27 = 2 ∧ y.mem 5 = 2 ∧ y.mem 18 = 1 ∧
      y.mem 1 = 63 ∧ y.regs frontier = 34 := by
  have hi : Function.Injective scratch := by
    intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    simpa only [scratch, Nat.add_left_cancel_iff] using this
  have hd : ∀ i j, source i ≠ scratch j := by
    intro i j h
    have := congrArg Fin.val h
    simp only [source, scratch] at this
    have := i.isLt
    omega
  have hf : ∀ j, scratch j ≠ frontier := by
    intro j h
    have := congrArg Fin.val h
    simp only [scratch, frontier] at this
    omega
  have hs : ∀ i, source i ≠ frontier := by
    intro i h
    have := congrArg Fin.val h
    simp only [source, frontier] at this
    have := i.isLt
    omega
  have hb : (loaded md).Bounded 6 := by
    refine ⟨fun i => ?_, occupied_wellFormed.mem_fits⟩
    dsimp only [loaded]
    split_ifs
    · exact occupied_wellFormed.frontier_fits
    · decide
    · decide
    · exact hmd
    · decide
  have hin : (loaded md).regs ∘ source = (![3, 2, 0, md] : Fin 4 → ℕ) := by
    funext i
    fin_cases i <;> rfl
  have hp : memoryState frontier (loaded md) = occupied := rfl
  have hspec := (realizes_scatter.code_spec frontier source scratch hi hd hf hs).2 6
    (![3, 2, 0, md] : Fin 4 → ℕ) (loaded md) hb hin
  rw [hp] at hspec
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.add_zero] at hspec
  obtain ⟨y, hy, hm, hout, _⟩ := hspec hSafe (source_valid md)
  have hr := hout 0
  change y.regs (scratch 0) = (Memory.spec 6).clientResult occupied
    (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0) (scatter 4 0 md)) at hr
  have hres : (Memory.spec 6).clientResult occupied
      (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0) (scatter 4 0 md)) =
      max md 1 := by
    rw [StateTransitionSpec.clientResult, source_run]
  rw [source_cost md] at hy
  rw [StateTransitionSpec.clientState, source_run 6 md] at hm
  change memoryState frontier y = (Memory.spec 6).clientState occupied
    (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0) (scatter 4 0 0)) at hm
  refine ⟨y, ?_, hr.trans hres,
    (congrFun (congrArg Memory.State.mem hm) 26).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 27).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 5).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 18).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 1).trans (by decide),
    (congrArg Memory.State.frontier hm).trans (by decide)⟩
  simpa only [Nat.mul_comm] using hy

/-- Collision and subsequent placement, justified by the real original forest assumptions. -/
example : ∃ y, ExecWithin 6 (realizes_scatter.code frontier source scratch) (loaded 0) y
      (15 * realizes_scatter.factor) ∧ y.regs (scratch 0) = 1 ∧ y.mem 27 = 2 := by
  obtain ⟨y, hy, hr, _, hs, _⟩ := native_scatter 0 (by decide)
    (scatterSafe_of_placing (by decide) occupied_allocated occupied_placing)
  exact ⟨y, hy, hr, hs⟩

/-- The same code also retains a maximum fitting accumulator through the collision. -/
example : ∃ y, ExecWithin 6 (realizes_scatter.code frontier source scratch) (loaded 63) y
      (15 * realizes_scatter.factor) ∧ y.regs (scratch 0) = 63 ∧ y.mem 27 = 2 := by
  obtain ⟨y, hy, hr, _, hs, _⟩ := native_scatter 63 (by decide) max_safe
  exact ⟨y, hy, hr, hs⟩

end

end CslibFrontierTests.FibonacciHeapNativeScatter

/-! ## Native root-list consolidation and marked-child preparation -/
namespace CslibFrontierTests.FibonacciHeapNativeScatterList

open Cslib.DataStructure Cslib.DataStructure.PriorityQueue
open Cslib.WordRAM Cslib.WordRAM.Realization FibonacciHeap FibonacciHeap.Native
open Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap
open FibonacciHeapNativeScatter

/-- The same original source roots, optionally made into the marked-child input to preparation. -/
def roots (prep : Bool) : Memory.State :=
  (Memory.spec 6).clientState threeRoots (do
    Memory.write (2 + 3) (if prep then 3 else 0)
    Memory.write (2 + 6 * 3) (if prep then 1 else 0)
    Memory.write (2 + 9 * 3 + 3) (if prep then 1 else 0))

private theorem roots_wellFormed (prep : Bool) : Memory.WellFormed 6 (roots prep) := by
  have hv : (Memory.spec 6).ValidHistory (Memory.State.init [63])
      ((Memory.spec 6).clientHistory (Memory.State.init [63])
        ((zeroAllocator (n := 3) (K := 63) (w := 6) (by decide) (by decide)).run
          threeRootClient)) := by decide
  have hw := (Memory.wellFormed_init (by decide) (by decide) :
    Memory.WellFormed 6 (Memory.State.init [63])).run hv
  rw [StateTransitionSpec.run_runClient] at hw
  change Memory.WellFormed 6 threeRoots at hw
  have hv' : (Memory.spec 6).ValidHistory threeRoots
      ((Memory.spec 6).clientHistory threeRoots (do
        Memory.write (2 + 3) (if prep then 3 else 0)
        Memory.write (2 + 6 * 3) (if prep then 1 else 0)
        Memory.write (2 + 9 * 3 + 3) (if prep then 1 else 0))) := by
    cases prep <;> decide
  have h := hw.run hv'
  rw [StateTransitionSpec.run_runClient] at h
  exact h

private theorem roots_allocated (prep : Bool) : (layout 3 2).Inv (roots prep) := by
  intro i hi
  have hf : (roots prep).frontier = 34 := by cases prep <;> rfl
  rw [hf]
  cases i <;> simp only [layout, Cell.ok] at hi ⊢ <;> omega

private theorem leaf_valid {st : RawState 3} (v : Fin 3)
    (hin : st.inHeap v ≠ 0) (hm : st.mark v ≤ 1) (hc : st.child v = 0) (hd : st.deg v = 0) :
    ValidSubtree st none (.node v []) := by
  refine ⟨hin, hm, hd, Or.inl ⟨rfl, hc⟩, ?_, ?_, ?_, ?_⟩
  · intro _ h; contradiction
  · intro _ h; contradiction
  · intro i hi; simp at hi
  · intro _ h; contradiction

/-- Nonvacuity of the original root-list assumptions for both native extraction phases. -/
theorem roots_scattering (prep : Bool) :
    Scattering 2 (2 : Fin 3) prep (view 3 ((layout 3 2).abs (roots prep)))
      [] [.node 0 [], .node 1 []] 0 := by
  refine ⟨SlotInv.empty ?_, ?_, ?_, ?_, by decide, by decide, ?_, ?_⟩
  · intro d hd
    have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases h with rfl | rfl | rfl | rfl <;> cases prep <;> decide
  · intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact leaf_valid 0 (by cases prep <;> decide) (by cases prep <;> decide)
        (by cases prep <;> decide) (by cases prep <;> decide)
    · exact leaf_valid 1 (by cases prep <;> decide) (by cases prep <;> decide)
        (by cases prep <;> decide) (by cases prep <;> decide)
  · intro hp T hT
    subst prep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl <;> decide
  · change (view 3 ((layout 3 2).abs (roots prep))).right (0 : Fin 3) = 1 ∧ True
    cases prep <;> decide
  · intro y _
    fin_cases y <;> cases prep <;> decide
  · cases prep <;> decide

private theorem roots_safe (prep : Bool) : scatterListSafe prep 6 ![3, 2, 2, 0, 0] (roots prep) :=
  scatterListSafe_of_scattering (by decide) (roots_allocated prep) (roots_scattering prep)
    rfl (by intro y hy; cases hy; rfl)

/-- A mismatched original mark counter is rejected before preparation, rather than hidden in
an added native subtraction assumption. -/
example : ¬prepareSafe 6 ![3, 2, 0]
    { roots true with mem := Function.update (roots true).mem (2 + 9 * 3 + 3) 0 } := by
  unfold prepareSafe
  decide

noncomputable section

private abbrev slots (prep : Bool) := 1 + (realizes_scatterList prep).scratchSize + 1
private abbrev regs (prep : Bool) := 6 + slots prep
private def frontier (prep : Bool) : Fin (regs prep) := ⟨5, by unfold regs; omega⟩
private def source (prep : Bool) (i : Fin 5) : Fin (regs prep) := ⟨i, by unfold regs; omega⟩
private def scratch (prep : Bool) (i : Fin (slots prep)) : Fin (regs prep) :=
  ⟨6 + i, by unfold regs; omega⟩

private def loaded (prep : Bool) : Data (regs prep) where
  regs i := if i = frontier prep then (roots prep).frontier else if i.val = 0 then 3
    else if i.val = 1 then 2 else if i.val = 2 then 2 else 0
  mem := (roots prep).mem

private theorem native_scatterList (prep : Bool) :
    ∃ y, ExecWithin 6
        ((realizes_scatterList prep).code (frontier prep) (source prep) (scratch prep))
        (loaded prep) y ((if prep then 30 else 20) * (realizes_scatterList prep).factor) ∧
      y.regs (scratch prep 0) = 1 ∧ y.mem 27 = 2 ∧ y.mem 5 = 2 ∧ y.mem 20 = 0 ∧
      y.mem 32 = 0 ∧ y.mem 1 = 63 ∧ y.regs (frontier prep) = 34 := by
  have hi : Function.Injective (scratch prep) := by
    intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    simpa only [scratch, Nat.add_left_cancel_iff] using this
  have hd : ∀ i j, source prep i ≠ scratch prep j := by
    intro i j h
    have := congrArg Fin.val h
    simp only [source, scratch] at this
    have := i.isLt
    omega
  have hf : ∀ j, scratch prep j ≠ frontier prep := by
    intro j h
    have := congrArg Fin.val h
    simp only [scratch, frontier] at this
    omega
  have hs : ∀ i, source prep i ≠ frontier prep := by
    intro i h
    have := congrArg Fin.val h
    simp only [source, frontier] at this
    have := i.isLt
    omega
  have hb : (loaded prep).Bounded 6 := by
    refine ⟨fun i => ?_, (roots_wellFormed prep).mem_fits⟩
    dsimp only [loaded]
    split_ifs
    · exact (roots_wellFormed prep).frontier_fits
    · decide
    · decide
    · decide
    · decide
  have hin : (loaded prep).regs ∘ source prep = (![3, 2, 2, 0, 0] : Fin 5 → ℕ) := by
    funext i
    fin_cases i <;> rfl
  have hp : memoryState (frontier prep) (loaded prep) = roots prep := rfl
  have hspec := ((realizes_scatterList prep).code_spec (frontier prep) (source prep) (scratch prep)
    hi hd hf hs).2 6 (![3, 2, 2, 0, 0] : Fin 5 → ℕ) (loaded prep) hb hin
  rw [hp] at hspec
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
    Nat.add_zero] at hspec
  have hv : (Memory.spec 6).ValidHistory (roots prep)
      ((Memory.spec 6).clientHistory (roots prep)
        (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0)
          (scatterList 4 prep 2 0 0))) := by cases prep <;> decide
  obtain ⟨y, hy, hm, hout, _⟩ := hspec (roots_safe prep) hv
  have hr := hout 0
  have hc : memoryCost (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0)
      (scatterList 4 prep 2 0 0)) (roots prep) = if prep then 29 else 19 := by
    cases prep <;> decide
  rw [hc] at hy
  refine ⟨y, ?_, hr.trans (by cases prep <;> decide),
    (congrFun (congrArg Memory.State.mem hm) 27).trans (by cases prep <;> decide),
    (congrFun (congrArg Memory.State.mem hm) 5).trans (by cases prep <;> decide),
    (congrFun (congrArg Memory.State.mem hm) 20).trans (by cases prep <;> decide),
    (congrFun (congrArg Memory.State.mem hm) 32).trans (by cases prep <;> decide),
    (congrFun (congrArg Memory.State.mem hm) 1).trans (by cases prep <;> decide),
    (congrArg Memory.State.frontier hm).trans (by cases prep <;> decide)⟩
  cases prep <;> simpa only [ite_true, Bool.false_eq_true, ite_false, Nat.mul_comm] using hy

/-- The original root phase executes two real iterations and a table collision. -/
example : ∃ y, ExecWithin 6 ((realizes_scatterList false).code
      (frontier false) (source false) (scratch false)) (loaded false) y
      (20 * (realizes_scatterList false).factor) ∧ y.regs (scratch false 0) = 1 := by
  obtain ⟨y, hy, hr, _⟩ := native_scatterList false
  exact ⟨y, hy, hr⟩

/-- The child phase additionally clears a genuine mark and parent and decrements the counter. -/
example : ∃ y, ExecWithin 6 ((realizes_scatterList true).code
      (frontier true) (source true) (scratch true)) (loaded true) y
      (30 * (realizes_scatterList true).factor) ∧ y.regs (scratch true 0) = 1 ∧ y.mem 32 = 0 := by
  obtain ⟨y, hy, hr, _, _, _, hc, _⟩ := native_scatterList true
  exact ⟨y, hy, hr, hc⟩

end

namespace Zero

noncomputable section

open FibonacciHeapNativeExtractSource

private abbrev slots := 1 + (realizes_scatterList true).scratchSize + 1
private abbrev regs := 6 + slots
private def frontier : Fin regs := ⟨5, by unfold regs; omega⟩
private def source (i : Fin 5) : Fin regs := ⟨i, by unfold regs; omega⟩
private def scratch (i : Fin slots) : Fin regs := ⟨6 + i, by unfold regs; omega⟩

private def loaded : Data regs where
  regs i := if i = frontier then emptyZero.frontier else if i.val = 1 then 2
    else if i.val = 3 ∨ i.val = 4 then 7 else 0
  mem := emptyZero.mem

/-- A zero count executes no list step: the unused cursor and maximum may be maximum words,
even at zero capacity. The original small-width layout remains admitted. -/
example : ∃ y, ExecWithin 3 ((realizes_scatterList true).code frontier source scratch) loaded y
      (realizes_scatterList true).factor ∧ y.regs (scratch 0) = 7 ∧
    y.mem = emptyZero.mem ∧ y.regs frontier = 7 := by
  have hi : Function.Injective scratch := by
    intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    simpa only [scratch, Nat.add_left_cancel_iff] using this
  have hd : ∀ i j, source i ≠ scratch j := by
    intro i j h
    have := congrArg Fin.val h
    simp only [source, scratch] at this
    have := i.isLt
    omega
  have hf : ∀ j, scratch j ≠ frontier := by
    intro j h
    have := congrArg Fin.val h
    simp only [scratch, frontier] at this
    omega
  have hs : ∀ i, source i ≠ frontier := by
    intro i h
    have := congrArg Fin.val h
    simp only [source, frontier] at this
    have := i.isLt
    omega
  have hw : Memory.WellFormed 3 emptyZero := by
    have hv : (Memory.spec 3).ValidHistory (Memory.State.init [7])
        ((Memory.spec 3).clientHistory (Memory.State.init [7])
          ((zeroAllocator (n := 0) (K := 7) (w := 3) (by decide) (by decide)).run (pure ()))) :=
      by decide
    have h := (Memory.wellFormed_init (by decide) (by decide) :
      Memory.WellFormed 3 (Memory.State.init [7])).run hv
    rw [StateTransitionSpec.run_runClient] at h
    exact h
  have hb : loaded.Bounded 3 := by
    refine ⟨fun i => ?_, hw.mem_fits⟩
    dsimp only [loaded]
    split_ifs
    · exact hw.frontier_fits
    · decide
    · decide
    · decide
  have hin : loaded.regs ∘ source = (![0, 2, 0, 7, 7] : Fin 5 → ℕ) := by
    funext i
    fin_cases i <;> rfl
  have hp : memoryState frontier loaded = emptyZero := rfl
  have hSafe : scatterListSafe true 3 ![0, 2, 0, 7, 7] emptyZero := ⟨by decide, trivial⟩
  have hspec := ((realizes_scatterList true).code_spec frontier source scratch hi hd hf hs).2 3
    (![0, 2, 0, 7, 7] : Fin 5 → ℕ) loaded hb hin
  rw [hp] at hspec
  obtain ⟨y, hy, hm, hout, _⟩ := hspec hSafe (by decide)
  have hr := hout 0
  change y.regs (scratch 0) = 7 at hr
  change ExecWithin 3 _ _ _ ((realizes_scatterList true).factor * (0 + 1)) at hy
  have hm' : memoryState frontier y = emptyZero := hm
  exact ⟨y, by simpa only [Nat.zero_add, Nat.mul_one] using hy, hr,
    congrArg Memory.State.mem hm', congrArg Memory.State.frontier hm'⟩

end

end Zero

end CslibFrontierTests.FibonacciHeapNativeScatterList

/-! ## The same native Fibonacci extractor on actual source heaps -/
namespace CslibFrontierTests.FibonacciHeapNativeExtract

open Cslib.DataStructure Cslib.DataStructure.PriorityQueue
open Cslib.WordRAM Cslib.WordRAM.Realization FibonacciHeap FibonacciHeap.Native
open FibonacciHeapNativeExtractSource FibonacciHeapNativeCut

private theorem zero_valid : extractValid 3 ![0, 2] emptyZero := by
  let a := zeroAllocator (n := 0) (K := 7) (w := 3) (by decide) (by decide)
  have hv : (indexedMinPQSpec 0 7).ValidHistory a.init
      ((indexedMinPQSpec 0 7).clientHistory a.init (pure ())) := trivial
  have hi : (framed (n := 0) (K := 7) (w := 3) (by decide) (by decide) 2).inv emptyZero :=
    (a.run_correct (pure ()) (Memory.zeroAbove_init [7]) (by decide) hv).2.2.1
  exact ⟨by decide, hi.1, 7, by decide, hi.2⟩

private theorem singleton_valid : extractValid 5 ![1, 2] singleton := by
  let a := zeroAllocator (n := 1) (K := 31) (w := 5) (by decide) (by decide)
  have hv : (indexedMinPQSpec 1 31).ValidHistory a.init
      ((indexedMinPQSpec 1 31).clientHistory a.init
        ((indexedMinPQSpec 1 31).call (.insert 0 31))) := by
    change ((none : Option ℕ) = none ∧ (31 : ℕ) ≤ 31) ∧ True
    decide
  have hi : (framed (n := 1) (K := 31) (w := 5) (by decide) (by decide) 2).inv singleton :=
    (a.run_correct _ (Memory.zeroAbove_init [31]) (by decide) hv).2.2.1
  exact ⟨by decide, hi.1, 31, by decide, hi.2⟩

private theorem zero_wellFormed : Memory.WellFormed 3 emptyZero := by
  have hv : (Memory.spec 3).ValidHistory (Memory.State.init [7])
      ((Memory.spec 3).clientHistory (Memory.State.init [7])
        ((zeroAllocator (n := 0) (K := 7) (w := 3) (by decide) (by decide)).run (pure ()))) :=
    by decide
  have h := (Memory.wellFormed_init (by decide) (by decide) :
    Memory.WellFormed 3 (Memory.State.init [7])).run hv
  rw [StateTransitionSpec.run_runClient] at h
  exact h

private theorem singleton_wellFormed : Memory.WellFormed 5 singleton := by
  have hv : (Memory.spec 5).ValidHistory (Memory.State.init [31])
      ((Memory.spec 5).clientHistory (Memory.State.init [31])
        ((zeroAllocator (n := 1) (K := 31) (w := 5) (by decide) (by decide)).run
          ((indexedMinPQSpec 1 31).call (.insert 0 31)))) := by decide
  have h := (Memory.wellFormed_init (by decide) (by decide) :
    Memory.WellFormed 5 (Memory.State.init [31])).run hv
  rw [StateTransitionSpec.run_runClient] at h
  exact h

/-- The full original heap domain is inhabited at all three boundary/structural clients. -/
theorem valid_cases : extractValid 3 ![0, 2] emptyZero ∧
    extractValid 5 ![1, 2] singleton ∧ extractValid 6 ![3, 2] consolidated :=
  ⟨zero_valid, singleton_valid,
    by exact ⟨by decide, consolidated_inv.1, 63, by decide, consolidated_inv.2⟩⟩

noncomputable section

private abbrev slots := 3 + realizes_extractRaw.scratchSize + 1
private abbrev regs := 3 + slots
private def frontier : Fin regs := ⟨2, by unfold regs; omega⟩
private def source (i : Fin 2) : Fin regs := ⟨i, by unfold regs; omega⟩
private def scratch (i : Fin slots) : Fin regs := ⟨3 + i, by unfold regs; omega⟩
private def out (i : Fin 3) : Fin regs :=
  scratch (Fin.castAdd (realizes_extractRaw.scratchSize + 1) i)

private def loaded (n base : ℕ) (mem : Memory.State) : Data regs where
  regs i := if i = frontier then mem.frontier else if i.val = 0 then n
    else if i.val = 1 then base else 0
  mem := mem.mem

private theorem native_extract {n base w : ℕ} {mem : Memory.State}
    (hw : Memory.WellFormed w mem) (hSafe : extractValid w ![n, base] mem)
    (hv : (Memory.spec w).ValidHistory mem ((Memory.spec w).clientHistory mem
      (Cslib.DataStructure.link (E := Memory.spec 0) ((layout n base).methods 0) (extractRaw n)))) :
    ∃ y, ExecWithin w (realizes_extractRaw.code frontier source scratch) (loaded n base mem) y
        ((memoryCost (Cslib.DataStructure.link (E := Memory.spec 0) ((layout n base).methods 0)
          (extractRaw n)) mem + 1) * realizes_extractRaw.factor) ∧
      memoryState frontier y = (Memory.spec w).clientState mem
        (Cslib.DataStructure.link (E := Memory.spec 0) ((layout n base).methods 0) (extractRaw n)) ∧
      ∀ i : Fin 3, y.regs (scratch (Fin.castAdd (realizes_extractRaw.scratchSize + 1) i)) =
        WordEncoding.encode (α := Option (ℕ × ℕ))
          ((Memory.spec w).clientResult mem
            (Cslib.DataStructure.link (E := Memory.spec 0) ((layout n base).methods 0)
              (extractRaw n))) i := by
  have hi : Function.Injective scratch := by
    intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    simpa only [scratch, Nat.add_left_cancel_iff] using this
  have hd : ∀ i j, source i ≠ scratch j := by
    intro i j h
    have := congrArg Fin.val h
    simp only [source, scratch] at this
    have := i.isLt
    omega
  have hf : ∀ j, scratch j ≠ frontier := by
    intro j h
    have := congrArg Fin.val h
    simp only [scratch, frontier] at this
    omega
  have hs : ∀ i, source i ≠ frontier := by
    intro i h
    have := congrArg Fin.val h
    simp only [source, frontier] at this
    have := i.isLt
    omega
  have hFit : Fits w (base + (9 * n + 5)) := hSafe.1
  have hb : (loaded n base mem).Bounded w := by
    refine ⟨fun i => ?_, hw.mem_fits⟩
    dsimp only [loaded]
    split_ifs
    · exact hw.frontier_fits
    · exact hFit.of_le (by omega)
    · exact hFit.of_le (by omega)
    · exact fits_zero w
  have hin : (loaded n base mem).regs ∘ source = (![n, base] : Fin 2 → ℕ) := by
    funext i
    fin_cases i <;> rfl
  have hp : memoryState frontier (loaded n base mem) = mem := rfl
  have hspec := (realizes_extractRaw.code_spec frontier source scratch hi hd hf hs).2 w
    (![n, base] : Fin 2 → ℕ) (loaded n base mem) hb hin
  rw [hp] at hspec
  obtain ⟨y, hy, hm, hout, _⟩ := hspec hSafe hv
  exact ⟨y, by simpa only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Nat.add_zero, Nat.mul_comm] using hy, hm, hout⟩

/-- Zero capacity at width three returns the canonical absent result with one actual query. -/
example : ∃ y, ExecWithin 3 (realizes_extractRaw.code frontier source scratch)
      (loaded 0 2 emptyZero) y (2 * realizes_extractRaw.factor) ∧
    (∀ i : Fin 3, y.regs (scratch (Fin.castAdd (realizes_extractRaw.scratchSize + 1) i)) = 0) ∧
    y.mem = emptyZero.mem ∧ y.regs frontier = 7 := by
  obtain ⟨y, hy, hm, hout⟩ := native_extract zero_wellFormed zero_valid (by decide)
  have hc : memoryCost (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 0 2).methods 0)
      (extractRaw 0)) emptyZero = 1 := by decide
  rw [hc] at hy
  refine ⟨y, hy, ?_, ?_, ?_⟩
  · intro i
    exact (hout i).trans (by fin_cases i <;> rfl)
  · exact congrArg Memory.State.mem hm
  · exact congrArg Memory.State.frontier hm

/-- The maximum five-bit key is returned unchanged, rather than shifted by a sentinel encoding. -/
example : ∃ y, ExecWithin 5 (realizes_extractRaw.code frontier source scratch)
      (loaded 1 2 singleton) y (13 * realizes_extractRaw.factor) ∧
    y.regs (out 0) = 1 ∧ y.regs (out 1) = 0 ∧ y.regs (out 2) = 31 ∧
    y.mem 1 = 31 ∧ y.regs frontier = 16 := by
  obtain ⟨y, hy, hm, hout⟩ := native_extract singleton_wellFormed singleton_valid (by decide)
  have hc : memoryCost (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 1 2).methods 0)
      (extractRaw 1)) singleton = 12 := by decide
  rw [hc] at hy
  exact ⟨y, hy, (hout 0).trans (by decide), (hout 1).trans (by decide),
    (hout 2).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 1).trans (by decide),
    (congrArg Memory.State.frontier hm).trans (by decide)⟩

/-- A real child is detached, prepared, scattered and gathered by the complete native method. -/
example : ∃ y, ExecWithin 6 (realizes_extractRaw.code frontier source scratch)
      (loaded 3 2 consolidated) y (29 * realizes_extractRaw.factor) ∧
    y.regs (out 0) = 1 ∧ y.regs (out 1) = 1 ∧ y.regs (out 2) = 5 ∧
    y.mem 30 = 3 ∧ y.mem 7 = 0 ∧ y.mem 33 = 1 ∧ y.mem 1 = 63 ∧ y.regs frontier = 34 := by
  have hSafe : extractValid 6 ![3, 2] consolidated :=
    ⟨by decide, consolidated_inv.1, 63, by decide, consolidated_inv.2⟩
  obtain ⟨y, hy, hm, hout⟩ := native_extract consolidated_wellFormed hSafe (by decide)
  have hc : memoryCost (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0)
      (extractRaw 3)) consolidated = 28 := by decide
  rw [hc] at hy
  exact ⟨y, hy, (hout 0).trans (by decide), (hout 1).trans (by decide),
    (hout 2).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 30).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 7).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 33).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 1).trans (by decide),
    (congrArg Memory.State.frontier hm).trans (by decide)⟩

end

end CslibFrontierTests.FibonacciHeapNativeExtract

/-! ## Original typed heap clients of the native Fibonacci method family -/
namespace CslibFrontierTests.FibonacciHeapNativeBackend

open Cslib.DataStructure Cslib.DataStructure.PriorityQueue
open Cslib.WordRAM Cslib.WordRAM.Realization FibonacciHeap FibonacciHeap.Native
open FibonacciHeapNativeCut

noncomputable section

private def impl := FibonacciHeap.Native.implementation
  (n := 3) (K := 63) (base := 2) (w := 6) (by decide) (by decide) (by decide)

private def old := abs 3 ((layout 3 2).abs consolidated)
/-- The shared native bank loaded with the original consolidated source memory. -/
def initial := Backend.data certificates consolidated

private theorem represented : impl.rep old initial :=
  Backend.rep_data (implements (by decide) (by decide) (by decide))
    consolidated_wellFormed consolidated_inv rfl

/-- A genuine old heap supplies a typed transition in the five-tag native implementation. -/
theorem typed_extract : ∃ (a : Option (Fin 3 × ℕ))
    (y : Data (Backend.registers certificates)) (steps : ℕ),
    (backend 3 63 2).exec 6 initial .extractMin a y steps :=
  impl.total .extractMin represented trivial

/-- The family exposes the original nonzero-potential amortized contract at this actual client. -/
example {a : Option (Fin 3 × ℕ)} {y : Data (Backend.registers certificates)} {steps : ℕ}
    (he : (backend 3 63 2).exec 6 initial .extractMin a y steps) :
    steps + Backend.factor certificates *
        potential 3 ((layout 3 2).abs (memoryState (Backend.frontier certificates) y)) ≤
      Backend.factor certificates * (charge 3 old .extractMin + 1) +
        Backend.factor certificates * potential 3 ((layout 3 2).abs consolidated) := by
  obtain ⟨_, _, _, hcost⟩ :=
    (FibonacciHeap.Native.amortized (by decide) (by decide) (by decide)).step
      represented (show IndexedMinPQ.valid 63 old .extractMin from trivial) he
  simpa only [Nat.add_zero, id_eq, initial, Backend.memoryState_data] using hcost

/-- The full source frame keeps the maximum-word input even through nonempty extraction. -/
example {a : Option (Fin 3 × ℕ)} {y : Data (Backend.registers certificates)} {steps : ℕ}
    (he : (backend 3 63 2).exec 6 initial .extractMin a y steps) : y.mem 1 = 63 := by
  have hf := FibonacciHeap.Native.modifies (by decide) (by decide) (by decide)
    represented (show IndexedMinPQ.valid 63 old .extractMin from trivial) he
  have hm : initial.mem = consolidated.mem :=
    congrArg Memory.State.mem (Backend.memoryState_data certificates consolidated)
  exact (hf 1 (by decide)).trans ((congrFun hm 1).trans (by decide))

end

end CslibFrontierTests.FibonacciHeapNativeBackend
