/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Native.Initialize
import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Native.Source
public import CslibFrontier.Computability.WordRAM.Realization.Witness
public import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Allocation
import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Native.Read
import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Native.Update
import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Native.Link
public import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Native.Domain
import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Native.Cascade
import CslibFrontier.DataStructure.PriorityQueue.FibonacciHeap.Native.Decrease
import Mathlib.Tactic.FinCases

/-!
# Native Fibonacci heap core operation tests

Consolidated tests for zero-above-input allocation and native Word-RAM source, read, update, link,
cut, cascade, and decrease-key operations.
-/

/-! ## Zero-above-input allocation and actual Fibonacci-heap clients -/
namespace CslibFrontierTests.FibonacciHeapZeroAllocation

open Cslib.DataStructure Cslib.DataStructure.PriorityQueue
open FibonacciHeap

private def tiny : Memory.State := Memory.State.init [7]
private def input : Memory.State := Memory.State.init [31]

private def emptyAllocator : Memory.Allocator (indexedMinPQSpec 0 7) 3 :=
  zeroAllocator (by decide) (by decide)

private def heapAllocator : Memory.Allocator (indexedMinPQSpec 2 31) 5 :=
  zeroAllocator (by decide) (by decide)

private def emptyClient : (indexedMinPQSpec 0 7).Client (Bool × Option (Fin 0 × ℕ)) := do
  let e ← (indexedMinPQSpec 0 7).call .isEmpty
  let x ← (indexedMinPQSpec 0 7).call .extractMin
  pure (e, x)

/-- Insert a fitting maximum key and observe it through both optional-answer methods. -/
def fullKeyClient :
    (indexedMinPQSpec 2 31).Client (Option ℕ × Bool × Option (Fin 2 × ℕ)) := do
  (indexedMinPQSpec 2 31).call (.insert 0 31)
  let k ← (indexedMinPQSpec 2 31).call (.getKey 0)
  let e ← (indexedMinPQSpec 2 31).call .isEmpty
  let x ← (indexedMinPQSpec 2 31).call .extractMin
  pure (k, e, x)

/-- The allocator's explicit zero-above precondition holds under the actual input convention. -/
example : Memory.ZeroAbove tiny ∧ Memory.ZeroAbove input :=
  ⟨Memory.zeroAbove_init _, Memory.zeroAbove_init _⟩

/-- Empty capacity needs five cells, not a fitting literal nine. -/
example : Cslib.WordRAM.Fits 3 (tiny.frontier + 9 * 0 + 5) ∧
    ¬Cslib.WordRAM.Fits 3 9 := by decide

/-- The empty frame is a genuine instance of the existing allocator certificate. -/
example :
    (emptyAllocator.framed tiny (Memory.zeroAbove_init _) (by decide)).inv
      ((Memory.spec 3).clientState tiny emptyAllocator.alloc) :=
  (emptyAllocator.allocates tiny (Memory.zeroAbove_init _) (by decide)).inv

/-- Allocation and both empty operations are admissible; the full frontier is still a word. -/
example :
    (Memory.spec 3).ValidHistory tiny
      ((Memory.spec 3).clientHistory tiny (emptyAllocator.run emptyClient)) ∧
    (Memory.spec 3).clientResult tiny (emptyAllocator.run emptyClient) = (true, none) ∧
    ((Memory.spec 3).clientState tiny (emptyAllocator.run emptyClient)).frontier = 7 ∧
    ((Memory.spec 3).clientState tiny (emptyAllocator.run emptyClient)).mem 1 = 7 ∧
    ((Memory.spec 3).clientHistory tiny (emptyAllocator.run emptyClient)).length = 3 := by decide

/-- Positive capacity, maximum key and the input's dirty lower cell are all retained. The one
allocation query replaces a linear clearing prefix; every method query is still counted. -/
example :
    (Memory.spec 5).ValidHistory input
      ((Memory.spec 5).clientHistory input (heapAllocator.run fullKeyClient)) ∧
    (Memory.spec 5).clientResult input (heapAllocator.run fullKeyClient) =
      (some 31, false, some (0, 31)) ∧
    ((Memory.spec 5).clientState input (heapAllocator.run fullKeyClient)).frontier = 25 ∧
    ((Memory.spec 5).clientState input (heapAllocator.run fullKeyClient)).mem 1 = 31 ∧
    ((Memory.spec 5).clientHistory input (heapAllocator.run fullKeyClient)).length = 30 := by decide

section Native

open Cslib.WordRAM Cslib.WordRAM.Realization FibonacciHeap.Native.Initialize

noncomputable section

private abbrev slots := 1 + realizes_reserve.scratchSize + 1
private abbrev regs := 2 + slots

private def frontier : Fin regs := ⟨0, by unfold regs; omega⟩
private def source (_ : Fin 1) : Fin regs := ⟨1, by unfold regs; omega⟩
private def scratch (i : Fin slots) : Fin regs := ⟨2 + i, by unfold regs; omega⟩

private def nativeInput : Data regs where
  regs i := if i = frontier then 2 else 0
  mem := tiny.mem

/-- The actual uniform emitter admits `n = 0`, three-bit words and a final frontier of seven.
The literal nine does not fit, and the dirty input cell remains unchanged. -/
example : ∃ y, ExecWithin 3 (realizes_reserve.code frontier source scratch) nativeInput y
      (2 * realizes_reserve.factor) ∧ y.mem 1 = 7 ∧ y.regs frontier = 7 ∧
    y.regs (scratch (Fin.castAdd (realizes_reserve.scratchSize + 1) 0)) = 2 ∧
    (framed (n := 0) (K := 7) (w := 3) (by decide) (by decide) 2).inv
      (memoryState frontier y) := by
  have hi : Function.Injective scratch := by
    intro i j h
    apply Fin.ext
    have := congrArg Fin.val h
    simpa only [scratch, Nat.add_left_cancel_iff] using this
  have hd : ∀ i j, source i ≠ scratch j := by
    intro i j h
    have := congrArg Fin.val h
    simp only [source, scratch] at this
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
    omega
  have hb : nativeInput.Bounded 3 := by
    refine ⟨fun i => ?_, ?_⟩
    · dsimp only [nativeInput]
      split_ifs <;> decide
    · exact (Memory.wellFormed_init (w := 3) (input := [7]) (by decide) (by decide)).mem_fits
  have hin : nativeInput.regs ∘ source = WordEncoding.encode (α := ℕ) 0 := by
    funext i
    fin_cases i
    rfl
  obtain ⟨y, hy, _, hm, hfr, hout, _⟩ :=
    reserve_exec (n := 0) frontier source scratch hi hd hf hs nativeInput hb hin (by decide)
  have he := reserve_empty (n := 0) (K := 7) (w := 3) frontier (by decide) (by decide)
    hm hfr (show Memory.ZeroAbove (memoryState frontier nativeInput) from Memory.zeroAbove_init _)
  refine ⟨y, hy, ?_, hfr, hout, he.1⟩
  rw [hm]
  rfl

end

end Native

end CslibFrontierTests.FibonacciHeapZeroAllocation

/-! ## Concrete memory behavior of the Fibonacci heap's iteration sources -/
namespace CslibFrontierTests.FibonacciHeapNativeSource

open Cslib.DataStructure Cslib.DataStructure.PriorityQueue
open FibonacciHeap FibonacciHeap.Native

private def lower {α : Type} (p : FibonacciHeap.Prog α) : Memory.Prog α :=
  Cslib.DataStructure.link ((layout 2 0).methods 5) p

private def empty : Memory.State :=
  ⟨fun a => if a = 31 then 17 else 0, 23⟩

/-- An occupied consolidation slot with a maximum five-bit key and a dirty outside cell. -/
def occupied : Memory.State :=
  ⟨fun a => if a = 0 then 31 else if a = 16 then 1 else if a = 31 then 17 else 0, 23⟩

private def marked : Memory.State :=
  ⟨fun a => if a = 12 ∨ a = 21 then 1 else if a = 31 then 17 else 0, 23⟩

private def unmarkedChild : Memory.State :=
  ⟨fun a => if a = 2 then 2 else if a = 31 then 17 else 0, 23⟩

/-- Zero slots do not read even the first degree, including an out-of-layout starting degree. -/
example : (Memory.spec 5).clientHistory occupied (lower (gather 0 31)) = [] := by decide

/-- An empty slot costs its one read and advances the degree without touching dirty memory. -/
example :
    (Memory.spec 5).clientResult empty (lower (gatherStep 0)) = 1 ∧
    ((Memory.spec 5).clientHistory empty (lower (gatherStep 0))).length = 1 ∧
    ((Memory.spec 5).clientState empty (lower (gatherStep 0))).mem 31 = 17 := by decide

/-- An occupied slot is cleared and becomes the first root. The maximum key is unshifted. -/
example :
    let s := (Memory.spec 5).clientState occupied (lower (gather 1 0))
    s.mem 16 = 0 ∧ s.mem 19 = 1 ∧ s.mem 20 = 1 ∧ s.mem 0 = 31 ∧ s.mem 31 = 17 ∧
      s.frontier = 23 ∧
      ((Memory.spec 5).clientHistory occupied (lower (gather 1 0))).length = 8 := by decide

/-- With zero inner scatter fuel, an unprepared root-list step only reads its next pointer. -/
example :
    (Memory.spec 5).clientResult occupied (lower (scatterList 0 false 1 0 31)) = 31 ∧
    ((Memory.spec 5).clientHistory occupied (lower (scatterList 0 false 1 0 31))).length = 1 := by
  decide

/-- A zero parent ends the source cascade after one read, without changing a mark. -/
example :
    (Memory.spec 5).clientResult empty (lower (cascadeStep 0)) = none ∧
    ((Memory.spec 5).clientHistory empty (lower (cascadeStep 0))).length = 1 := by decide

/-- Marking an unmarked child stops the original cascade instead of reading its parent again. -/
example :
    let s := (Memory.spec 5).clientState unmarkedChild (lower (cascade 2 0))
    s.mem 2 = 2 ∧ s.mem 12 = 1 ∧ s.mem 21 = 1 ∧ s.mem 31 = 17 ∧
      ((Memory.spec 5).clientHistory unmarkedChild (lower (cascade 2 0))).length = 5 := by decide

/-- An empty consolidation slot stops with the original maximum, without shifting that word. -/
example :
    (Memory.spec 5).clientResult empty (lower (scatterStep (0, 31))) = (none, 31) ∧
    ((Memory.spec 5).clientState empty (lower (scatterStep (0, 31)))).mem 16 = 1 ∧
    ((Memory.spec 5).clientHistory empty (lower (scatterStep (0, 31)))).length = 3 := by decide

/-- Source cutoff truncation is preserved even with an occupied slot; no nontruncation premise
is smuggled into the source equations. Native while realization must prove that premise later. -/
example :
    (Memory.spec 5).clientResult occupied (lower (scatter 0 0 31)) = 31 ∧
    (Memory.spec 5).clientHistory occupied (lower (scatter 0 0 31)) = [] := by decide

/-- Preparation clears the mark and decreases its counter before the unchanged inner scatter. -/
example :
    let s := (Memory.spec 5).clientState marked (lower (scatterList 0 true 1 0 31))
    s.mem 12 = 0 ∧ s.mem 21 = 0 ∧ s.mem 31 = 17 ∧ s.frontier = 23 ∧
      (Memory.spec 5).clientResult marked (lower (scatterList 0 true 1 0 31)) = 31 ∧
      ((Memory.spec 5).clientHistory marked (lower (scatterList 0 true 1 0 31))).length = 6 := by
  decide

/-- A live presence tag at zero cutoff is genuinely truncated. The source while equation does
not discharge the native nontruncation condition. -/
example : ¬Cslib.WordRAM.Realization.whileSafe
    (fun (_ : Unit) (a : Option ℕ) => Cslib.WordRAM.Realization.optionWords a 0 ≠ 0)
    (fun a : Unit × Option ℕ =>
      lower (cascadeStep (Cslib.WordRAM.Realization.optionWords a.2 1)))
    (fun _ _ _ => True) 5 () 0 (some 0) empty := by
  simp only [Cslib.WordRAM.Realization.whileSafe]
  decide

/-- One parent query is enough for this zero-parent case: the tag becomes false before the
cutoff and the actual source memory history is admissible. -/
example : Cslib.WordRAM.Realization.whileSafe
    (fun (_ : Unit) (a : Option ℕ) => Cslib.WordRAM.Realization.optionWords a 0 ≠ 0)
    (fun a : Unit × Option ℕ =>
      lower (cascadeStep (Cslib.WordRAM.Realization.optionWords a.2 1)))
    (fun _ _ _ => True) 5 () 1 (some 0) empty ∧
    (Memory.spec 5).ValidHistory empty
      ((Memory.spec 5).clientHistory empty (lower (cascade 1 0))) := by
  simp only [Cslib.WordRAM.Realization.whileSafe]
  decide

/-- Handle zero is still a live optional root. No finite cutoff of zero certifies its exit. -/
example : ¬Cslib.WordRAM.Realization.whileSafe
    (fun (_ : Unit) (a : Option ℕ × ℕ) => Cslib.WordRAM.Realization.optionWords a.1 0 ≠ 0)
    (fun a : Unit × (Option ℕ × ℕ) =>
      lower (scatterStep (Cslib.WordRAM.Realization.optionWords a.2.1 1, a.2.2)))
    (fun _ _ _ => True) 5 () 0 (some 0, 31) occupied := by
  simp only [Cslib.WordRAM.Realization.whileSafe]
  decide

/-- One empty-slot body clears the pending tag and preserves the maximum-word accumulator.
The original three-query history is admissible and does not touch the dirty outside cell. -/
example : Cslib.WordRAM.Realization.whileSafe
    (fun (_ : Unit) (a : Option ℕ × ℕ) => Cslib.WordRAM.Realization.optionWords a.1 0 ≠ 0)
    (fun a : Unit × (Option ℕ × ℕ) =>
      lower (scatterStep (Cslib.WordRAM.Realization.optionWords a.2.1 1, a.2.2)))
    (fun _ _ _ => True) 5 () 1 (some 0, 31) empty ∧
    (Memory.spec 5).ValidHistory empty
      ((Memory.spec 5).clientHistory empty (lower (scatter 1 0 31))) ∧
    ((Memory.spec 5).clientState empty (lower (scatter 1 0 31))).mem 31 = 17 := by
  simp only [Cslib.WordRAM.Realization.whileSafe]
  decide

end CslibFrontierTests.FibonacciHeapNativeSource

/-! ## Executing a Fibonacci-heap native lookup at the maximum word -/
namespace CslibFrontierTests.FibonacciHeapNativeRead

open Cslib.DataStructure Cslib.DataStructure.PriorityQueue
open Cslib.WordRAM Cslib.WordRAM.Realization FibonacciHeap FibonacciHeap.Native

private def input : Memory.State := Memory.State.init [31]
private def allocator : Memory.Allocator (indexedMinPQSpec 2 31) 5 :=
  zeroAllocator (by decide) (by decide)
private def insertClient : (indexedMinPQSpec 2 31).Client Unit :=
  (indexedMinPQSpec 2 31).call (.insert 0 31)

/-- A genuine maximum-key heap state, after the existing allocation and insertion programs. -/
def planted : Memory.State :=
  (Memory.spec 5).clientState (Memory.State.init [31])
    ((zeroAllocator (n := 2) (K := 31) (w := 5) (by decide) (by decide)).run
      ((indexedMinPQSpec 2 31).call (.insert 0 31)))

/-- The maximum-key fixture is an actual heap invariant instance, not just a memory pattern. -/
example : (framed (n := 2) (K := 31) (w := 5) (by decide) (by decide) 2).inv planted := by
  have hv : (indexedMinPQSpec 2 31).ValidHistory allocator.init
      ((indexedMinPQSpec 2 31).clientHistory allocator.init insertClient) := by
    change ((none : Option ℕ) = none ∧ (31 : ℕ) ≤ 31) ∧ True
    decide
  exact (allocator.run_correct insertClient (Memory.zeroAbove_init [31]) (by decide) hv).2.2.1

private theorem planted_wellFormed : Memory.WellFormed 5 planted := by
  have hv : (Memory.spec 5).ValidHistory input
      ((Memory.spec 5).clientHistory input (allocator.run insertClient)) := by decide
  have hw : Memory.WellFormed 5 input := Memory.wellFormed_init (by decide) (by decide)
  have h := hw.run hv
  rw [StateTransitionSpec.run_runClient] at h
  exact h

noncomputable section

private abbrev slots := 2 + realizes_getKey.scratchSize + 1
private abbrev regs := 4 + slots
private def frontier : Fin regs := ⟨3, by unfold regs; omega⟩
private def source (i : Fin 3) : Fin regs := ⟨i, by unfold regs; omega⟩
private def scratch (i : Fin slots) : Fin regs := ⟨4 + i, by unfold regs; omega⟩

private def loaded : Data regs where
  regs i := if i = frontier then planted.frontier else if i.val < 2 then 2 else 0
  mem := planted.mem

/-- The actual selected native emitter retains a maximum key as an unshifted payload. -/
example : ∃ y, ExecWithin 5 (realizes_getKey.code frontier source scratch) loaded y
      (3 * realizes_getKey.factor) ∧
    y.regs (scratch (Fin.castAdd (realizes_getKey.scratchSize + 1) 0)) = 1 ∧
    y.regs (scratch (Fin.castAdd (realizes_getKey.scratchSize + 1) 1)) = 31 ∧
    y.mem 1 = 31 ∧ y.regs frontier = 25 := by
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
  have hb : loaded.Bounded 5 := by
    refine ⟨fun i => ?_, planted_wellFormed.mem_fits⟩
    dsimp only [loaded]
    split_ifs
    · exact planted_wellFormed.frontier_fits
    · decide
    · decide
  have hin : loaded.regs ∘ source = (![2, 2, 0] : Fin 3 → ℕ) := by
    funext i
    fin_cases i <;> rfl
  have hp : memoryState frontier loaded = planted := rfl
  -- The linked syntax uses Memory.Prog's canonical width; admissibility below uses five bits.
  have hv : (Memory.spec 5).ValidHistory planted
      ((Memory.spec 5).clientHistory planted
        (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 2 2).methods 0)
          (getKey 0))) := by decide
  obtain ⟨y, hy, hm, ho, _⟩ :=
    (realizes_getKey.code_spec frontier source scratch hi hd hf hs).2 5 ![2, 2, 0]
      loaded hb hin (by decide) (by simpa only [hp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] using hv)
  have hc : memoryCost (Cslib.DataStructure.link (E := Memory.spec 0)
      ((layout 2 2).methods 0) (getKey 0))
      planted = 2 := by decide
  have ha : (Memory.spec 5).clientResult planted
      (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 2 2).methods 0)
        (getKey 0)) = some 31 := by decide
  have hm' : memoryState frontier y = planted := hm
  rw [hp] at hy ho
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hy ho
  rw [hc] at hy
  rw [ha] at ho
  refine ⟨y, ?_, ho 0, ho 1, ?_, congrArg Memory.State.frontier hm'⟩
  · simpa only [Nat.add_zero, Nat.mul_comm] using hy
  · exact congrFun (congrArg Memory.State.mem hm') 1

end

end CslibFrontierTests.FibonacciHeapNativeRead

/-! ## Native Fibonacci insertion on allocated states -/
namespace CslibFrontierTests.FibonacciHeapNativeUpdate

open Cslib.DataStructure Cslib.DataStructure.PriorityQueue
open Cslib.WordRAM Cslib.WordRAM.Realization FibonacciHeap FibonacciHeap.Native

private def allocator : Memory.Allocator (indexedMinPQSpec 2 31) 5 :=
  zeroAllocator (by decide) (by decide)

/-- The original allocator reserves the indexed layout above a retained input cell. -/
def emptyHeap : Memory.State :=
  (Memory.spec 5).clientState (Memory.State.init [31])
    ((zeroAllocator (n := 2) (K := 31) (w := 5) (by decide) (by decide)).run (pure ()))

private def seeded (v : Fin 2) : Memory.State :=
  (Memory.spec 5).clientState (Memory.State.init [31])
    (allocator.run ((indexedMinPQSpec 2 31).call (.insert v 31)))

example (v : Fin 2) :
    (framed (n := 2) (K := 31) (w := 5) (by decide) (by decide) 2).inv (seeded v) := by
  have hv : (indexedMinPQSpec 2 31).ValidHistory allocator.init
      ((indexedMinPQSpec 2 31).clientHistory allocator.init
        ((indexedMinPQSpec 2 31).call (.insert v 31))) := by
    change ((none : Option ℕ) = none ∧ (31 : ℕ) ≤ 31) ∧ True
    decide
  exact (allocator.run_correct _ (Memory.zeroAbove_init [31]) (by decide) hv).2.2.1

private theorem empty_wellFormed : Memory.WellFormed 5 emptyHeap := by
  have hv : (Memory.spec 5).ValidHistory (Memory.State.init [31])
      ((Memory.spec 5).clientHistory (Memory.State.init [31]) (allocator.run (pure ()))) := by
    decide
  have h := (Memory.wellFormed_init (by decide) (by decide) :
    Memory.WellFormed 5 (Memory.State.init [31])).run hv
  rw [StateTransitionSpec.run_runClient] at h
  exact h

private theorem seeded_wellFormed (v : Fin 2) : Memory.WellFormed 5 (seeded v) := by
  have hv : (Memory.spec 5).ValidHistory (Memory.State.init [31])
      ((Memory.spec 5).clientHistory (Memory.State.init [31])
        (allocator.run ((indexedMinPQSpec 2 31).call (.insert v 31)))) := by
    fin_cases v <;> decide
  have h := (Memory.wellFormed_init (by decide) (by decide) :
    Memory.WellFormed 5 (Memory.State.init [31])).run hv
  rw [StateTransitionSpec.run_runClient] at h
  exact h

private def insertion (v k : ℕ) : Memory.Prog Unit :=
  Cslib.DataStructure.link (E := Memory.spec 0) ((layout 2 2).methods 0) (insert v k)

noncomputable section

private abbrev slots := 0 + realizes_insert.scratchSize + 1
private abbrev regs := 5 + slots
private def frontier : Fin regs := ⟨4, by unfold regs; omega⟩
private def source (i : Fin 4) : Fin regs := ⟨i, by unfold regs; omega⟩
private def scratch (i : Fin slots) : Fin regs := ⟨5 + i, by unfold regs; omega⟩

private def loaded (s : Memory.State) (v k : ℕ) : Data regs where
  regs i := if i = frontier then s.frontier else if i.val < 2 then 2
    else if i.val = 2 then v else if i.val = 3 then k else 0
  mem := s.mem

private theorem run_insert (s : Memory.State) (v k q : ℕ)
    (hw : Memory.WellFormed 5 s) (hv : v < 2) (hk : Fits 5 k)
    (hh : (Memory.spec 5).ValidHistory s ((Memory.spec 5).clientHistory s (insertion v k)))
    (hc : memoryCost (insertion v k) s = q) :
    ∃ y, ExecWithin 5 (realizes_insert.code frontier source scratch) (loaded s v k) y
        ((q + 1) * realizes_insert.factor) ∧
      memoryState frontier y = (Memory.spec 5).clientState s (insertion v k) := by
  dsimp only [insertion] at hh hc ⊢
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
  have hb : (loaded s v k).Bounded 5 := by
    refine ⟨fun i => ?_, hw.mem_fits⟩
    dsimp only [loaded]
    split_ifs
    · exact hw.frontier_fits
    · decide
    · exact (show Fits 5 2 by decide).of_le hv.le
    · exact hk
    · decide
  have hin : (loaded s v k).regs ∘ source = (![2, 2, v, k] : Fin 4 → ℕ) := by
    funext i
    fin_cases i <;> rfl
  have hp : memoryState frontier (loaded s v k) = s := rfl
  obtain ⟨y, hy, hm, _, _⟩ :=
    (realizes_insert.code_spec frontier source scratch hi hd hf hs).2 5 ![2, 2, v, k]
      (loaded s v k) hb hin (by
        change Fits 5 (2 + (9 * 2 + 5)) ∧ v < 2
        exact ⟨by decide, hv⟩) (by
        simpa only [hp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons] using hh)
  rw [hp] at hy hm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] at hy hm
  rw [hc] at hy
  exact ⟨y, by simpa only [Nat.add_zero, Nat.mul_comm] using hy, hm⟩

/-- First insertion retains the maximum key, writes size/minimum, and preserves dirty input. -/
example : ∃ y, ExecWithin 5 (realizes_insert.code frontier source scratch)
      (loaded emptyHeap 0 31) y (15 * realizes_insert.factor) ∧
    y.mem 2 = 31 ∧ y.mem 21 = 1 ∧ y.mem 24 = 1 ∧ y.mem 1 = 31 ∧ y.regs frontier = 25 := by
  obtain ⟨y, hy, hm⟩ := run_insert emptyHeap 0 31 14 empty_wellFormed
    (by decide) (by decide) (by decide) (by decide)
  refine ⟨y, hy, ?_⟩
  have hstate : ((Memory.spec 5).clientState emptyHeap (insertion 0 31)).mem 2 = 31 := by
    decide
  exact ⟨(congrFun (congrArg Memory.State.mem hm) 2).trans hstate,
    (congrFun (congrArg Memory.State.mem hm) 21).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 24).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 1).trans (by decide),
    (congrArg Memory.State.frontier hm).trans (by decide)⟩

/-- Equal maximum keys retain the smaller old handle as the minimum. -/
example : ∃ y, ExecWithin 5 (realizes_insert.code frontier source scratch)
      (loaded (seeded 0) 1 31) y (19 * realizes_insert.factor) ∧
    y.mem 3 = 31 ∧ y.mem 21 = 1 ∧ y.mem 24 = 2 ∧ y.mem 1 = 31 := by
  obtain ⟨y, hy, hm⟩ := run_insert (seeded 0) 1 31 18 (seeded_wellFormed 0)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨y, hy, (congrFun (congrArg Memory.State.mem hm) 3).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 21).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 24).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 1).trans (by decide)⟩

/-- An equal key with the smaller new handle takes the tie-breaking branch. -/
example : ∃ y, ExecWithin 5 (realizes_insert.code frontier source scratch)
      (loaded (seeded 1) 0 31) y (20 * realizes_insert.factor) ∧
    y.mem 2 = 31 ∧ y.mem 21 = 1 ∧ y.mem 24 = 2 ∧ y.mem 1 = 31 := by
  obtain ⟨y, hy, hm⟩ := run_insert (seeded 1) 0 31 19 (seeded_wellFormed 1)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨y, hy, (congrFun (congrArg Memory.State.mem hm) 2).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 21).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 24).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 1).trans (by decide)⟩

/-- A strictly smaller key becomes the minimum without changing the input cell. -/
example : ∃ y, ExecWithin 5 (realizes_insert.code frontier source scratch)
      (loaded (seeded 0) 1 30) y (20 * realizes_insert.factor) ∧
    y.mem 3 = 30 ∧ y.mem 21 = 2 ∧ y.mem 24 = 2 ∧ y.mem 1 = 31 := by
  obtain ⟨y, hy, hm⟩ := run_insert (seeded 0) 1 30 19 (seeded_wellFormed 0)
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨y, hy, (congrFun (congrArg Memory.State.mem hm) 3).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 21).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 24).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 1).trans (by decide)⟩

end

end CslibFrontierTests.FibonacciHeapNativeUpdate

/-! ## Native linking of actual source roots -/
namespace CslibFrontierTests.FibonacciHeapNativeLink

open Cslib.DataStructure Cslib.DataStructure.PriorityQueue
open Cslib.WordRAM Cslib.WordRAM.Realization FibonacciHeap FibonacciHeap.Native

/-- Two original valid insertions, without consolidation. -/
def twoRootClient : (indexedMinPQSpec 2 31).Client Unit := do
  (indexedMinPQSpec 2 31).call (.insert 0 31)
  (indexedMinPQSpec 2 31).call (.insert 1 7)

/-- Actual allocated source memory with two distinct degree-zero roots. -/
def twoRoots : Memory.State :=
  (Memory.spec 5).clientState (Memory.State.init [31])
    ((zeroAllocator (n := 2) (K := 31) (w := 5) (by decide) (by decide)).run twoRootClient)

private theorem twoRoots_wellFormed : Memory.WellFormed 5 twoRoots := by
  have hv : (Memory.spec 5).ValidHistory (Memory.State.init [31])
      ((Memory.spec 5).clientHistory (Memory.State.init [31])
        ((zeroAllocator (n := 2) (K := 31) (w := 5) (by decide) (by decide)).run twoRootClient)) :=
    by decide
  have h := (Memory.wellFormed_init (by decide) (by decide) :
    Memory.WellFormed 5 (Memory.State.init [31])).run hv
  rw [StateTransitionSpec.run_runClient] at h
  exact h

example : linkSafe 5 ![2, 2, 0, 1] twoRoots := by
  unfold linkSafe linkAsSafe
  decide

example : ¬linkAsSafe 5 ![2, 2, 1, 0]
    { twoRoots with mem := Function.update twoRoots.mem 13 1 } := by
  unfold linkAsSafe
  decide

noncomputable section

private abbrev slots := 1 + realizes_link.scratchSize + 1
private abbrev regs := 5 + slots
private def frontier : Fin regs := ⟨4, by unfold regs; omega⟩
private def source (i : Fin 4) : Fin regs := ⟨i, by unfold regs; omega⟩
private def scratch (i : Fin slots) : Fin regs := ⟨5 + i, by unfold regs; omega⟩

private def loaded : Data regs where
  regs i := if i = frontier then twoRoots.frontier else if i.val = 0 ∨ i.val = 1 then 2
    else if i.val = 3 then 1 else 0
  mem := twoRoots.mem

/-- The actual selected native code returns root `1`, taking eight source queries, with the
whole source memory/frontier retained and the maximum five-bit input untouched. -/
example : ∃ y, ExecWithin 5 (realizes_link.code frontier source scratch) loaded y
      (9 * realizes_link.factor) ∧ y.regs (scratch 0) = 1 ∧ y.mem 4 = 2 ∧
    y.mem 13 = 1 ∧ y.mem 7 = 1 ∧ y.mem 1 = 31 ∧ y.regs frontier = 25 := by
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
  have hb : loaded.Bounded 5 := by
    refine ⟨fun i => ?_, twoRoots_wellFormed.mem_fits⟩
    dsimp only [loaded]
    split_ifs
    · exact twoRoots_wellFormed.frontier_fits
    · decide
    · decide
    · decide
  have hin : loaded.regs ∘ source = (![2, 2, 0, 1] : Fin 4 → ℕ) := by
    funext i
    fin_cases i <;> rfl
  have hp : memoryState frontier loaded = twoRoots := rfl
  obtain ⟨y, hy, hm, hout, _⟩ :=
    (realizes_link.code_spec frontier source scratch hi hd hf hs).2 5 ![2, 2, 0, 1]
      loaded hb hin (by rw [hp]; unfold linkSafe linkAsSafe; decide) (by rw [hp]; decide)
  rw [hp] at hy hm hout
  have hr := hout 0
  change y.regs (scratch 0) = (Memory.spec 5).clientResult twoRoots
    (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 2 2).methods 0)
      (FibonacciHeap.link 0 1)) at hr
  have hc : memoryCost (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 2 2).methods 0)
      (FibonacciHeap.link 0 1)) twoRoots = 8 := by decide
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.add_zero] at hy hm
  rw [hc] at hy
  refine ⟨y, ?_, hr.trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 4).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 13).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 7).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 1).trans (by decide),
    (congrArg Memory.State.frontier hm).trans (by decide)⟩
  simpa only [Nat.mul_comm] using hy

end

end CslibFrontierTests.FibonacciHeapNativeLink

/-! ## Genuine parent/child domains for native Fibonacci updates -/
public section

namespace CslibFrontierTests.FibonacciHeapNativeCut

open Cslib.DataStructure Cslib.DataStructure.PriorityQueue
open Cslib.WordRAM Cslib.WordRAM.Realization FibonacciHeap FibonacciHeap.Native

/-- Original indexed operations that create a parent/child pair by actual consolidation. -/
@[expose] def consolidationClient : (indexedMinPQSpec 3 63).Client Unit := do
  (indexedMinPQSpec 3 63).call (.insert 0 0)
  (indexedMinPQSpec 3 63).call (.insert 1 5)
  (indexedMinPQSpec 3 63).call (.insert 2 7)
  let _ ← (indexedMinPQSpec 3 63).call .extractMin
  pure ()

private def allocator : Memory.Allocator (indexedMinPQSpec 3 63) 6 :=
  zeroAllocator (by decide) (by decide)

/-- Heap memory obtained from the existing source, above an untouched maximum-word input. -/
@[expose] def consolidated : Memory.State :=
  (Memory.spec 6).clientState (Memory.State.init [63])
    ((zeroAllocator (n := 3) (K := 63) (w := 6) (by decide) (by decide)).run
      consolidationClient)

theorem consolidated_inv :
    (framed (n := 3) (K := 63) (w := 6) (by decide) (by decide) 2).inv
    consolidated := by
  have hv : (indexedMinPQSpec 3 63).ValidHistory allocator.init
      ((indexedMinPQSpec 3 63).clientHistory allocator.init consolidationClient) := by
    change ((none : Option ℕ) = none ∧ (0 : ℕ) ≤ 63) ∧
      ((none : Option ℕ) = none ∧ (5 : ℕ) ≤ 63) ∧
      ((none : Option ℕ) = none ∧ (7 : ℕ) ≤ 63) ∧ True ∧ True
    decide
  exact (allocator.run_correct _ (Memory.zeroAbove_init [63]) (by decide) hv).2.2.1

/-- The new native-domain bridge applies to an actual existing heap invariant. -/
example : cutSafe 6 ![3, 2, 2, 1] consolidated := by
  have hi : (layout 3 2).Inv consolidated ∧ Inv 3 63 ((layout 3 2).abs consolidated) :=
    consolidated_inv
  have hc : (abs 3 ((layout 3 2).abs consolidated) (2 : Fin 3)).isSome := by decide
  obtain ⟨m, ts, h⟩ := cascading_of_fibRawInv hi.2 hc
  have hcur : (2 : Fin 3) ∈
      Cslib.DataStructure.PriorityQueue.WordRAM.FibonacciHeap.forestNodes ts := (h.dom 2).mpr hc
  have hpar : (view 3 ((layout 3 2).abs consolidated)).par (2 : Fin 3) =
      (1 : Fin 3).val + 1 := by decide
  exact cutSafe_of_cascading (by decide) hi.1 h hcur hpar

theorem consolidated_wellFormed : Memory.WellFormed 6 consolidated := by
  have hv : (Memory.spec 6).ValidHistory (Memory.State.init [63])
      ((Memory.spec 6).clientHistory (Memory.State.init [63])
        (allocator.run consolidationClient)) := by decide
  have h := (Memory.wellFormed_init (by decide) (by decide) :
    Memory.WellFormed 6 (Memory.State.init [63])).run hv
  rw [StateTransitionSpec.run_runClient] at h
  exact h

/-- Handle `1` is the minimum root with child `2`, and its degree is positive. -/
example : consolidated.mem 30 = 2 ∧ consolidated.mem 18 = 1 ∧
    consolidated.mem 9 = 3 ∧ consolidated.mem 7 = 2 ∧
    consolidated.mem 1 = 63 ∧ consolidated.frontier = 34 := by decide

/-- The source unlink takes the single-child branch and leaves the input and frontier intact. -/
example :
    let p := Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0)
      (unlink 2 1)
    (Memory.spec 6).ValidHistory consolidated ((Memory.spec 6).clientHistory consolidated p) ∧
    ((Memory.spec 6).clientHistory consolidated p).length = 3 ∧
    ((Memory.spec 6).clientState consolidated p).mem 18 = 0 ∧
    ((Memory.spec 6).clientState consolidated p).mem 9 = 0 ∧
    ((Memory.spec 6).clientState consolidated p).mem 1 = 63 ∧
    ((Memory.spec 6).clientState consolidated p).frontier = 34 := by decide

/-- The native unlink domain is inhabited on this genuine source heap. -/
example : Fits 6 (2 + (9 * 3 + 5)) ∧ (2 : ℕ) < 3 ∧ (1 : ℕ) < 3 ∧
    1 ≤ consolidated.mem (2 + 5 * 3 + 1) := by decide

/-- A root-key decrease has the positive minimum pointer required by exact subtraction. -/
example : Fits 6 (2 + (9 * 3 + 5)) ∧ (1 : ℕ) < 3 ∧
    1 ≤ consolidated.mem (2 + 9 * 3 + 1) ∧
    ((Memory.spec 6).clientState consolidated
      (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0)
        (setKey 1 4))).mem 3 = 4 := by decide

/-- Empty allocated memory fails both nonempty-update premises, as intended. -/
example :
    let s := (Memory.spec 6).clientState (Memory.State.init [63])
      (allocator.run (pure ()))
    ¬1 ≤ s.mem (2 + 5 * 3 + 1) ∧ ¬1 ≤ s.mem (2 + 9 * 3 + 1) := by decide

noncomputable section

private abbrev slots := 0 + realizes_cut.scratchSize + 1
private abbrev regs := 5 + slots
private def frontier : Fin regs := ⟨4, by unfold regs; omega⟩
private def source (i : Fin 4) : Fin regs := ⟨i, by unfold regs; omega⟩
private def scratch (i : Fin slots) : Fin regs := ⟨5 + i, by unfold regs; omega⟩

private def loaded : Data regs where
  regs i := if i = frontier then consolidated.frontier else if i.val = 0 then 3
    else if i.val = 1 ∨ i.val = 2 then 2 else if i.val = 3 then 1 else 0
  mem := consolidated.mem

/-- The selected native cut executes the real single-child case, retains all source memory,
and is charged by its sixteen actual memory queries plus the realization overhead. -/
example : ∃ y, ExecWithin 6 (realizes_cut.code frontier source scratch) loaded y
      (17 * realizes_cut.factor) ∧
    y.mem 7 = 0 ∧ y.mem 18 = 0 ∧ y.mem 9 = 0 ∧ y.mem 31 = 2 ∧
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
  have hb : loaded.Bounded 6 := by
    refine ⟨fun i => ?_, consolidated_wellFormed.mem_fits⟩
    dsimp only [loaded]
    split_ifs
    · exact consolidated_wellFormed.frontier_fits
    · decide
    · decide
    · decide
    · decide
  have hin : loaded.regs ∘ source = (![3, 2, 2, 1] : Fin 4 → ℕ) := by
    funext i
    fin_cases i <;> rfl
  have hp : memoryState frontier loaded = consolidated := rfl
  obtain ⟨y, hy, hm, _, _⟩ :=
    (realizes_cut.code_spec frontier source scratch hi hd hf hs).2 6 ![3, 2, 2, 1]
      loaded hb hin (by rw [hp]; unfold cutSafe; decide) (by rw [hp]; decide)
  rw [hp] at hy hm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hy hm
  have hc : memoryCost (Cslib.DataStructure.link (E := Memory.spec 0)
      ((layout 3 2).methods 0) (cut 2 1)) consolidated = 16 := by decide
  rw [hc] at hy
  refine ⟨y, ?_, (congrFun (congrArg Memory.State.mem hm) 7).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 18).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 9).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 31).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 1).trans (by decide),
    (congrArg Memory.State.frontier hm).trans (by decide)⟩
  simpa only [Nat.add_zero, Nat.mul_comm] using hy

end

end CslibFrontierTests.FibonacciHeapNativeCut
end

/-! ## Actual native cascade branches -/
namespace CslibFrontierTests.FibonacciHeapNativeCascade

open Cslib.DataStructure Cslib.DataStructure.PriorityQueue
open Cslib.WordRAM Cslib.WordRAM.Realization FibonacciHeap FibonacciHeap.Native
open FibonacciHeapNativeCut

/-- A marked child and its matching counter, for the native continuation branch. -/
def marked : Memory.State :=
  (Memory.spec 6).clientState consolidated do
    Memory.write (2 + 6 * 3 + 2) 1
    Memory.write (2 + 9 * 3 + 3) 1

private theorem marked_wellFormed : Memory.WellFormed 6 marked := by
  have hv : (Memory.spec 6).ValidHistory consolidated
      ((Memory.spec 6).clientHistory consolidated do
        Memory.write (2 + 6 * 3 + 2) 1
        Memory.write (2 + 9 * 3 + 3) 1) := by decide
  have h := consolidated_wellFormed.run hv
  rw [StateTransitionSpec.run_runClient] at h
  exact h

private theorem root_safe : cascadeSafe 6 ![3, 2, 1] consolidated := by
  change Fits 6 (2 + (9 * 3 + 5)) ∧ (1 : ℕ) < 3 ∧
    (cascadeStepSafe 6 ![3, 2, 1] consolidated ∧ True)
  exact ⟨by decide, by decide, ⟨by unfold cascadeStepSafe cutSafe; decide, trivial⟩⟩

private theorem mark_safe : cascadeSafe 6 ![3, 2, 2] consolidated := by
  change Fits 6 (2 + (9 * 3 + 5)) ∧ (2 : ℕ) < 3 ∧
    (cascadeStepSafe 6 ![3, 2, 2] consolidated ∧ True)
  exact ⟨by decide, by decide, ⟨by unfold cascadeStepSafe cutSafe; decide, trivial⟩⟩

private theorem cut_safe : cascadeSafe 6 ![3, 2, 2] marked := by
  let next := (Memory.spec 0).clientState marked
    (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0) (cascadeStep 2))
  change Fits 6 (2 + (9 * 3 + 5)) ∧ (2 : ℕ) < 3 ∧
    (cascadeStepSafe 6 ![3, 2, 2] marked ∧ cascadeStepSafe 6 ![3, 2, 1] next ∧ True)
  exact ⟨by decide, by decide, ⟨by unfold cascadeStepSafe cutSafe; decide,
    by unfold cascadeStepSafe cutSafe next; decide, trivial⟩⟩

/-- The source domain includes the root stop, the mark stop, and the continuing cut. -/
example : cascadeSafe 6 ![3, 2, 1] consolidated ∧
    cascadeSafe 6 ![3, 2, 2] consolidated ∧ cascadeSafe 6 ![3, 2, 2] marked :=
  ⟨root_safe, mark_safe, cut_safe⟩

/-- A marked child with a zero mark counter violates the cut's exact subtraction domain. -/
example : ¬cascadeStepSafe 6 ![3, 2, 2]
    { marked with mem := Function.update marked.mem (2 + 9 * 3 + 3) 0 } := by
  unfold cascadeStepSafe cutSafe
  decide

noncomputable section

private abbrev slots := 0 + realizes_cascade.scratchSize + 1
private abbrev regs := 4 + slots
private def frontier : Fin regs := ⟨3, by unfold regs; omega⟩
private def source (i : Fin 3) : Fin regs := ⟨i, by unfold regs; omega⟩
private def scratch (i : Fin slots) : Fin regs := ⟨4 + i, by unfold regs; omega⟩

private def loaded (mem : Memory.State) (z : ℕ) : Data regs where
  regs i := if i = frontier then mem.frontier else if i.val = 0 then 3
    else if i.val = 1 then 2 else if i.val = 2 then z else 0
  mem := mem.mem

private theorem native_cascade (mem : Memory.State) (hw : Memory.WellFormed 6 mem)
    (z : ℕ) (hz : z < 3) (hSafe : cascadeSafe 6 ![3, 2, z] mem)
    (hValid : (Memory.spec 6).ValidHistory mem ((Memory.spec 6).clientHistory mem
      (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0) (cascade 4 z)))) :
    ∃ y, ExecWithin 6 (realizes_cascade.code frontier source scratch) (loaded mem z) y
        ((memoryCost (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0)
          (cascade 4 z)) mem + 1) * realizes_cascade.factor) ∧
      memoryState frontier y = (Memory.spec 0).clientState mem
        (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0) (cascade 4 z)) := by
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
  have hb : (loaded mem z).Bounded 6 := by
    refine ⟨fun i => ?_, hw.mem_fits⟩
    dsimp only [loaded]
    split_ifs
    · exact hw.frontier_fits
    · decide
    · decide
    · exact (by decide : Fits 6 3).of_le (by omega)
    · decide
  have hin : (loaded mem z).regs ∘ source = (![3, 2, z] : Fin 3 → ℕ) := by
    funext i
    fin_cases i <;> rfl
  have hp : memoryState frontier (loaded mem z) = mem := rfl
  obtain ⟨y, hy, hm, _, _⟩ :=
    (realizes_cascade.code_spec frontier source scratch hi hd hf hs).2 6 ![3, 2, z]
      (loaded mem z) hb hin (by rwa [hp]) (by rwa [hp])
  rw [hp] at hy hm
  rw [clientState_width 6] at hm
  refine ⟨y, ?_, hm⟩
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Nat.add_zero, Nat.mul_comm] using hy

/-- A root only reads its null parent; it never consumes the ghost cutoff as native fuel. -/
example : ∃ y, ExecWithin 6 (realizes_cascade.code frontier source scratch)
      (loaded consolidated 1) y (2 * realizes_cascade.factor) ∧
    y.mem = consolidated.mem ∧ y.regs frontier = consolidated.frontier := by
  obtain ⟨y, hy, hm⟩ := native_cascade consolidated consolidated_wellFormed 1 (by decide)
    root_safe (by decide)
  have hc : memoryCost (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0)
      (cascade 4 1)) consolidated = 1 := by decide
  rw [hc] at hy
  exact ⟨y, hy, (congrArg Memory.State.mem hm).trans (by rfl),
    (congrArg Memory.State.frontier hm).trans (by decide)⟩

/-- The unmarked child is marked once and stops, with five actual source memory queries. -/
example : ∃ y, ExecWithin 6 (realizes_cascade.code frontier source scratch)
      (loaded consolidated 2) y (6 * realizes_cascade.factor) ∧
    y.mem 22 = 1 ∧ y.mem 32 = 1 ∧ y.mem 7 = 2 ∧ y.mem 18 = 1 ∧
    y.mem 1 = 63 ∧ y.regs frontier = 34 := by
  obtain ⟨y, hy, hm⟩ := native_cascade consolidated consolidated_wellFormed 2 (by decide)
    mark_safe (by decide)
  have hc : memoryCost (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0)
      (cascade 4 2)) consolidated = 5 := by decide
  rw [hc] at hy
  exact ⟨y, hy, (congrFun (congrArg Memory.State.mem hm) 22).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 32).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 7).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 18).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 1).trans (by decide),
    (congrArg Memory.State.frontier hm).trans (by decide)⟩

/-- The marked child is cut, the parent root stops the loop, and both native/source states
agree. The nineteen source queries include the final parent test; ghost fuel is not executed. -/
example : ∃ y, ExecWithin 6 (realizes_cascade.code frontier source scratch)
      (loaded marked 2) y (20 * realizes_cascade.factor) ∧
    y.mem 7 = 0 ∧ y.mem 18 = 0 ∧ y.mem 31 = 2 ∧ y.mem 32 = 0 ∧
    y.mem 1 = 63 ∧ y.regs frontier = 34 := by
  obtain ⟨y, hy, hm⟩ := native_cascade marked marked_wellFormed 2 (by decide)
    cut_safe (by decide)
  have hc : memoryCost (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0)
      (cascade 4 2)) marked = 19 := by decide
  rw [hc] at hy
  exact ⟨y, hy, (congrFun (congrArg Memory.State.mem hm) 7).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 18).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 31).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 32).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 1).trans (by decide),
    (congrArg Memory.State.frontier hm).trans (by decide)⟩

end

end CslibFrontierTests.FibonacciHeapNativeCascade

/-! ## Native decrease-key on the original allocated heap -/
namespace CslibFrontierTests.FibonacciHeapNativeDecrease

open Cslib.DataStructure Cslib.DataStructure.PriorityQueue
open Cslib.WordRAM Cslib.WordRAM.Realization FibonacciHeap FibonacciHeap.Native
open FibonacciHeapNativeCut

/-- The conventional valid domain is inhabited on both a root and the consolidated child. -/
theorem valid_cases : decreaseValid 6 ![3, 2, 1, 4] consolidated ∧
    decreaseValid 6 ![3, 2, 2, 6] consolidated ∧
    decreaseValid 6 ![3, 2, 2, 5] consolidated ∧
    decreaseValid 6 ![3, 2, 2, 4] consolidated := by
  have hi : (layout 3 2).Inv consolidated ∧ Inv 3 63 ((layout 3 2).abs consolidated) :=
    consolidated_inv
  simp only [decreaseValid, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨⟨by decide, hi.1, 1, 63, 5, rfl, by decide, hi.2, by decide, by decide, by decide⟩,
    ⟨by decide, hi.1, 2, 63, 7, rfl, by decide, hi.2, by decide, by decide, by decide⟩,
    ⟨by decide, hi.1, 2, 63, 7, rfl, by decide, hi.2, by decide, by decide, by decide⟩,
    ⟨by decide, hi.1, 2, 63, 7, rfl, by decide, hi.2, by decide, by decide, by decide⟩⟩

/-- An absent handle is not admitted merely because its raw word fits. -/
example : ¬decreaseValid 6 ![3, 2, 0, 0] consolidated := by
  simp only [decreaseValid, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rintro ⟨_, _, v, K, k₀, hv, _, _, hsv, _⟩
  have : v = 0 := Fin.ext hv
  subst v
  have hnone : abs 3 ((layout 3 2).abs consolidated) (0 : Fin 3) = none := by decide
  change abs 3 ((layout 3 2).abs consolidated) (0 : Fin 3) = some k₀ at hsv
  rw [hnone] at hsv
  contradiction

noncomputable section

private abbrev slots := 0 + realizes_decreaseKey.scratchSize + 1
private abbrev regs := 5 + slots
private def frontier : Fin regs := ⟨4, by unfold regs; omega⟩
private def source (i : Fin 4) : Fin regs := ⟨i, by unfold regs; omega⟩
private def scratch (i : Fin slots) : Fin regs := ⟨5 + i, by unfold regs; omega⟩

private def loaded (v k : ℕ) : Data regs where
  regs i := if i = frontier then consolidated.frontier else if i.val = 0 then 3
    else if i.val = 1 then 2 else if i.val = 2 then v else if i.val = 3 then k else 0
  mem := consolidated.mem

private theorem native_decrease (v k : ℕ) (hv : v < 3) (hk : Fits 6 k)
    (hSafe : decreaseValid 6 ![3, 2, v, k] consolidated)
    (hValid : (Memory.spec 6).ValidHistory consolidated
      ((Memory.spec 6).clientHistory consolidated
        (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0)
          (decreaseKey 3 v k)))) :
    ∃ y, ExecWithin 6 (realizes_decreaseKey.code frontier source scratch) (loaded v k) y
        ((memoryCost (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0)
          (decreaseKey 3 v k)) consolidated + 1) * realizes_decreaseKey.factor) ∧
      memoryState frontier y = (Memory.spec 0).clientState consolidated
        (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0)
          (decreaseKey 3 v k)) := by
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
  have hb : (loaded v k).Bounded 6 := by
    refine ⟨fun i => ?_, consolidated_wellFormed.mem_fits⟩
    dsimp only [loaded]
    split_ifs
    · exact consolidated_wellFormed.frontier_fits
    · decide
    · decide
    · exact (by decide : Fits 6 3).of_le (Nat.le_of_lt hv)
    · exact hk
    · decide
  have hin : (loaded v k).regs ∘ source = (![3, 2, v, k] : Fin 4 → ℕ) := by
    funext i
    fin_cases i <;> rfl
  have hp : memoryState frontier (loaded v k) = consolidated := rfl
  obtain ⟨y, hy, hm, _, _⟩ :=
    (realizes_decreaseKey.code_spec frontier source scratch hi hd hf hs).2 6 ![3, 2, v, k]
      (loaded v k) hb hin (by rwa [hp]) (by rwa [hp])
  rw [hp] at hy hm
  rw [clientState_width 6] at hm
  refine ⟨y, ?_, hm⟩
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.add_zero, Nat.mul_comm] using hy

/-- Root decrease keeps the structure and pays four actual source memory queries. -/
example : ∃ y, ExecWithin 6 (realizes_decreaseKey.code frontier source scratch)
      (loaded 1 4) y (5 * realizes_decreaseKey.factor) ∧
    y.mem 3 = 4 ∧ y.mem 30 = 2 ∧ y.mem 7 = 2 ∧ y.mem 31 = 1 ∧
    y.mem 1 = 63 ∧ y.regs frontier = 34 := by
  obtain ⟨y, hy, hm⟩ := native_decrease 1 4 (by decide) (by decide) valid_cases.1 (by decide)
  have hc : memoryCost (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0)
      (decreaseKey 3 1 4)) consolidated = 4 := by decide
  rw [hc] at hy
  exact ⟨y, hy, (congrFun (congrArg Memory.State.mem hm) 3).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 30).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 7).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 31).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 1).trans (by decide),
    (congrArg Memory.State.frontier hm).trans (by decide)⟩

/-- Keeping a larger child key needs five source queries and performs no cut. -/
example : ∃ y, ExecWithin 6 (realizes_decreaseKey.code frontier source scratch)
      (loaded 2 6) y (6 * realizes_decreaseKey.factor) ∧
    y.mem 4 = 6 ∧ y.mem 30 = 2 ∧ y.mem 7 = 2 ∧ y.mem 18 = 1 ∧
    y.mem 1 = 63 ∧ y.regs frontier = 34 := by
  obtain ⟨y, hy, hm⟩ := native_decrease 2 6 (by decide) (by decide) valid_cases.2.1 (by decide)
  have hc : memoryCost (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0)
      (decreaseKey 3 2 6)) consolidated = 5 := by decide
  rw [hc] at hy
  exact ⟨y, hy, (congrFun (congrArg Memory.State.mem hm) 4).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 30).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 7).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 18).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 1).trans (by decide),
    (congrArg Memory.State.frontier hm).trans (by decide)⟩

/-- Equal keys retain the smaller parent handle, with no structural update. -/
example : ∃ y, ExecWithin 6 (realizes_decreaseKey.code frontier source scratch)
      (loaded 2 5) y (6 * realizes_decreaseKey.factor) ∧
    y.mem 4 = 5 ∧ y.mem 30 = 2 ∧ y.mem 7 = 2 ∧ y.mem 18 = 1 := by
  obtain ⟨y, hy, hm⟩ := native_decrease 2 5 (by decide) (by decide) valid_cases.2.2.1 (by decide)
  have hc : memoryCost (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0)
      (decreaseKey 3 2 5)) consolidated = 5 := by decide
  rw [hc] at hy
  exact ⟨y, hy, (congrFun (congrArg Memory.State.mem hm) 4).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 30).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 7).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 18).trans (by decide)⟩

/-- A smaller key cuts the child, stops the cascade at the parent root, and changes the minimum.
All twenty-three source queries and the unchanged input/frontier are retained. -/
example : ∃ y, ExecWithin 6 (realizes_decreaseKey.code frontier source scratch)
      (loaded 2 4) y (24 * realizes_decreaseKey.factor) ∧
    y.mem 4 = 4 ∧ y.mem 30 = 3 ∧ y.mem 7 = 0 ∧ y.mem 18 = 0 ∧ y.mem 31 = 2 ∧
    y.mem 1 = 63 ∧ y.regs frontier = 34 := by
  obtain ⟨y, hy, hm⟩ := native_decrease 2 4 (by decide) (by decide) valid_cases.2.2.2 (by decide)
  have hc : memoryCost (Cslib.DataStructure.link (E := Memory.spec 0) ((layout 3 2).methods 0)
      (decreaseKey 3 2 4)) consolidated = 23 := by decide
  rw [hc] at hy
  exact ⟨y, hy, (congrFun (congrArg Memory.State.mem hm) 4).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 30).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 7).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 18).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 31).trans (by decide),
    (congrFun (congrArg Memory.State.mem hm) 1).trans (by decide),
    (congrArg Memory.State.frontier hm).trans (by decide)⟩

end

end CslibFrontierTests.FibonacciHeapNativeDecrease
