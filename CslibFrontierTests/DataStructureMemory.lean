/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.DataStructure.Memory.Resizable
import CslibFrontier.DataStructure.PriorityQueue.BinaryHeap.Memory
import CslibFrontier.DataStructure.Queue.Memory

/-!
# Memory-oracle programs: fields, pointer chasing, binary heap, and two-stack queue

Consolidated concrete execution and boundary tests over the memory oracle:
* Struct-of-arrays linked list with pointer chasing, dirty block reuse, and rejected out-of-bounds
  reads, oversized writes, and oversized allocations.
* Indexed binary heap over memory with tie-breaking, exact cost, and word-size boundary.
* Two-stack queue over memory with FIFO answers, exact cost, glue bound, and room boundary.
* Word-granular resizable memory specification (`Memory.Resizable`) refinement, canonical
  preservation, disjoint `Block.Realizes` framing, zeroed `.grow`, and demonic `.growDirty`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DataStructureMemory

open Cslib.WordRAM Cslib.DataStructure Cslib.DataStructure.Memory

/-! ### Named fields, pointer chasing and block reuse -/

/-- A linked-list node store as a struct of arrays. -/
private structure Nodes where
  /-- The key of each node. -/
  key : Block
  /-- The successor of each node, as an index; `0` is null. -/
  next : Block

/-- Allocate both fields for `n` nodes. -/
private def Nodes.alloc (n : ℕ) : Prog Nodes := do
  let key ← allocBlock n
  let next ← allocBlock n
  pure ⟨key, next⟩

/-- Follow at most `fuel` successors from node `v`, summing keys. Every address is computed from
an answer: the next node is read from memory. -/
private def Nodes.sumFrom (L : Nodes) : ℕ → ℕ → Prog ℕ
  | 0, _ => pure 0
  | fuel + 1, v => do
    let k ← L.key.get v
    let nxt ← L.next.get v
    if nxt = 0 then pure k else do
      let rest ← L.sumFrom fuel nxt
      pure (k + rest)

/-- Build the list `1 → 2` with keys `5` and `7` (node `0` is reserved as null), then sum it. -/
private def linkedSum : Prog ℕ := do
  let L ← Nodes.alloc 3
  L.key.set 1 5
  L.key.set 2 7
  L.next.set 1 2
  L.sumFrom 3 1

/-- The empty memory with nothing allocated. -/
private def empty : State := ⟨fun _ => 0, 0⟩

example : (spec 8).clientResult empty linkedSum = 12 := by decide

/-- The history: two zeroed allocations, three writes and four reads by pointer chasing. -/
example : (spec 8).clientHistory empty linkedSum =
    [.alloc 3, .alloc 3, .write 1 5, .write 2 7, .write 4 2,
      .read 1, .read 4, .read 2, .read 5] := by decide

/-- The two zeroed allocations of three cells cost four each; seven unit operations follow. -/
example : (spec 8).totalCost charge empty ((spec 8).clientHistory empty linkedSum) = 15 := by
  decide

/-- Every operation is admissible at an 8-bit word size. -/
example : (spec 8).ValidHistory empty ((spec 8).clientHistory empty linkedSum) := by decide

/-- One scratch block, allocated without clearing, is reused across two rounds. -/
private def reuse : Prog (ℕ × ℕ) := do
  let scratch ← allocBlockDirty 1
  scratch.set 0 3
  let first ← scratch.get 0
  scratch.set 0 (first + 4)
  let second ← scratch.get 0
  pure (first, second)

example : (spec 8).clientResult empty reuse = (3, 7) ∧
    ((spec 8).clientState empty reuse).frontier = 1 ∧
    (spec 8).totalCost charge empty ((spec 8).clientHistory empty reuse) = 5 := by decide

/-- A read above the frontier is rejected. -/
example : ¬(spec 8).ValidHistory empty [.read 0] := by decide

/-- A write of a value wider than the word is rejected, even at an allocated address. -/
example : ¬(spec 8).ValidHistory ⟨fun _ => 0, 1⟩ [.write 0 256] := by decide

/-- An allocation whose end does not fit the word is rejected. -/
example : ¬(spec 8).ValidHistory empty [.alloc 256] := by decide

/-- Well-formedness survives the pointer-chasing program. -/
example : WellFormed 8 ((spec 8).clientState empty linkedSum) := by
  have h : WellFormed 8 empty := ⟨by decide, fun _ => fits_zero 8⟩
  rw [← (spec 8).run_runClient]
  exact h.run (by decide)

/-- The input convention: the length at address `0`, the words from address `1`, and the
frontier just past them. -/
example : (spec 8).clientResult (State.init [4, 9]) (do
    let n ← read 0
    let x ← read 2
    pure (n, x)) = (2, 9) := by decide

/-- The list view reads the live prefix of a field. -/
example : (Block.mk 1 3).entries 2 (fun a => a * 10) = [10, 20] := by decide

/-! ### Indexed binary heap over memory -/

section BinaryHeap

open Cslib.DataStructure.PriorityQueue Cslib.DataStructure.PriorityQueue.BinaryHeap.Memory
open Cslib.DataStructure.PriorityQueue.BinaryHeap (space)

/-- The queue on four handles with keys at most `9`. -/
private abbrev HeapSpec : StateTransitionSpec := indexedMinPQSpec 4 9

/-- Insert `2 ↦ 5`, `0 ↦ 3`, `3 ↦ 3`; lower the key of `2` to `1`; extract four times. -/
private def heapClient : HeapSpec.Client (List (Option (Fin 4 × ℕ))) := do
  HeapSpec.call (.insert 2 5)
  HeapSpec.call (.insert 0 3)
  HeapSpec.call (.insert 3 3)
  HeapSpec.call (.decreaseKey 2 1)
  let a ← HeapSpec.call .extractMin
  let b ← HeapSpec.call .extractMin
  let c ← HeapSpec.call .extractMin
  let d ← HeapSpec.call .extractMin
  pure [a, b, c, d]

/-- Allocate a heap on four handles, then run the client on it. -/
private def heapRun : Prog (List (Option (Fin 4 × ℕ))) := do
  let L ← allocLayout 4
  link (methods L 8 9) heapClient

/-- Specification answers, memory run answers, admissibility, and exact memory cost (`69 ≤ 274`),
including tie-breaking handle `0` before handle `3` at key `3`. -/
example :
    HeapSpec.clientResult (IndexedMinPQ.empty 4) heapClient =
      [some (2, 1), some (0, 3), some (3, 3), none] ∧
    (spec 8).clientResult empty heapRun =
      [some (2, 1), some (0, 3), some (3, 3), none] ∧
    (spec 8).ValidHistory empty ((spec 8).clientHistory empty heapRun) ∧
    (spec 8).totalCost charge empty ((spec 8).clientHistory empty heapRun) = 69 ∧
    2 + 8 * opCost 4 = 274 := by
  decide +kernel

/-- The hypotheses of the general binary-heap theorems hold on empty memory. -/
example : (allocated 4 empty.frontier).Valid 8 9 ∧ ZeroAbove empty ∧
    Inv (allocated 4 empty.frontier) ⟨empty.mem, empty.frontier + 1 + space 4⟩ :=
  ⟨valid_allocated (by decide) (by decide), fun _ _ => rfl,
    (inv_allocated (s := empty) fun _ _ => rfl).1⟩

/-- A word size too small for the keys: `9` does not fit three bits. -/
example : ¬Fits 3 9 := by decide

end BinaryHeap

/-! ### Two-stack queue over memory -/

section QueueMemory

open Cslib.DataStructure.Queue Cslib.DataStructure.Queue.Memory

/-- Enqueue `1, 2`, dequeue, enqueue `3`, then dequeue three times. -/
private def queueClient : (Queue.WordRAM.spec 8 3).Client (List (Option ℕ)) := do
  (Queue.WordRAM.spec 8 3).call (.enqueue 1)
  (Queue.WordRAM.spec 8 3).call (.enqueue 2)
  let a ← (Queue.WordRAM.spec 8 3).call .dequeue
  (Queue.WordRAM.spec 8 3).call (.enqueue 3)
  let b ← (Queue.WordRAM.spec 8 3).call .dequeue
  let c ← (Queue.WordRAM.spec 8 3).call .dequeue
  let d ← (Queue.WordRAM.spec 8 3).call .dequeue
  pure [a, b, c, d]

/-- FIFO answers, exact memory cost (`49 ≤ 69`), admissibility, and glued cost (`143`). -/
example :
    (Queue.WordRAM.spec 8 3).clientResult [] queueClient = [some 1, some 2, some 3, none] ∧
    (spec 8).clientResult empty (run 8 3 queueClient) = [some 1, some 2, some 3, none] ∧
    (spec 8).totalCost charge empty ((spec 8).clientHistory empty (run 8 3 queueClient)) = 49 ∧
    (spec 8).ValidHistory empty ((spec 8).clientHistory empty (run 8 3 queueClient)) ∧
    (spec 8).totalCost (fun s o => charge s o + 2) empty
      ((spec 8).clientHistory empty (run 8 3 queueClient)) = 143 := by
  decide

/-- The client is admissible for the bounded queue and fits empty memory at word size `8`. -/
private theorem queueClient_valid :
    (Queue.WordRAM.spec 8 3).ValidHistory []
      ((Queue.WordRAM.spec 8 3).clientHistory [] queueClient) :=
  ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, trivial, ⟨by decide, by decide⟩, trivial,
    trivial, trivial, trivial⟩

private theorem queueRoom : Fits 8 (empty.frontier + 2 * (3 + 1)) := by decide

example :
    (spec 8).clientResult empty (run 8 3 queueClient) =
      (Queue.WordRAM.spec 8 3).clientResult [] queueClient ∧
    (spec 8).totalCost charge empty ((spec 8).clientHistory empty (run 8 3 queueClient)) ≤ 69 ∧
    (spec 8).totalCost (fun s o => charge s o + 2) empty
      ((spec 8).clientHistory empty (run 8 3 queueClient)) ≤ 3 * 69 :=
  ⟨(run_correct queueClient queueRoom queueClient_valid).2,
    run_cost queueClient queueRoom queueClient_valid,
    run_cost_glue queueClient queueRoom queueClient_valid (K := 1) fun s o => by
      have := one_le_charge s o
      omega⟩

/-- A memory with too little room: the second stack would end past the 4-bit word range. -/
example : ¬Fits 4 (empty.frontier + 2 * (7 + 1)) := by decide

end QueueMemory

/-! ### Word-granular resizable memory specification -/

section ResizableMemory

/-- `Memory.Resizable.spec w` refines `Memory.Resizable.demonicSpec w` and preserves `Canonical w`
and disjoint `Block.Realizes` across resizes. -/
example (w : ℕ) (b : Block) {s : Memory.State} {vs : Fin b.length → ℕ}
    (hcan : Memory.Resizable.Canonical w s) (hfit : Fits w (s.frontier + 8))
    (hb : b.Realizes s.mem vs) (hb_fit : b.base + b.length ≤ s.frontier) :
    let ref := Memory.Resizable.specRefinesDemonicSpec w
    ref.inv s ∧ ref.abs s = s ∧
      (∀ o, ref.methods o = .liftBind o fun a => .pure a) ∧
      Memory.Resizable.demonicStep w s (.growDirty 8)
        (Memory.Resizable.step s (.growDirty 8)).1 s.frontier ∧
      Memory.Resizable.Canonical w (Memory.Resizable.step s (.grow 8)).1 ∧
      b.Realizes (Memory.Resizable.step s (.grow 8)).1.mem vs := by
  let ref := Memory.Resizable.specRefinesDemonicSpec w
  let s' := (Memory.Resizable.step s (.growDirty 8)).1
  have hi : ref.inv s := trivial
  have hrun : (Memory.Resizable.spec w).ClientRun s (ref.methods (.growDirty 8))
      s.frontier s' [⟨.growDirty 8, s.frontier, s'⟩] :=
    .liftBind (D := Memory.Resizable.spec w) (s₁ := s') (.growDirty 8) (fun a => .pure a)
      s.frontier hfit rfl (.pure (D := Memory.Resizable.spec w) s' s.frontier)
  refine ⟨hi, rfl, fun _ => rfl, (ref.correct (.growDirty 8) hi hfit hrun).1,
    Memory.Resizable.canonical_step hcan hfit, ?_⟩
  refine Memory.Resizable.Block.realizes_of_unchangedOutside b hb ?_
    (Memory.Resizable.UnchangedOutside.step_grow s 8) (fun _ _ hmem => hmem)
  simp only [Memory.Resizable.step_grow]
  omega

/-- Under `demonicSpec w`, `.grow k` guarantees zeroed words on `[s.frontier, s.frontier + k)`,
whereas `.growDirty k` accepts arbitrary `w`-bit words in `[s.frontier, s.frontier + k)` when
earlier cells are preserved and cells at or above `s.frontier + k` are zero, charging `max k 1`. -/
example {w k : ℕ} {s s_zero s_dirty : Memory.State} {r₀ : ℕ}
    (hs : Memory.ZeroAbove s)
    (hz : Memory.Resizable.demonicStep w s (.grow k) s_zero r₀)
    (hfront : s_dirty.frontier = s.frontier + k)
    (hlt : ∀ a < s.frontier, s_dirty.mem a = s.mem a)
    (hfit : ∀ a, s.frontier ≤ a → a < s.frontier + k → Fits w (s_dirty.mem a))
    (hge : ∀ a, s.frontier + k ≤ a → s_dirty.mem a = 0) :
    (∀ a, s.frontier ≤ a → a < s.frontier + k → s_zero.mem a = 0) ∧
      Memory.Resizable.demonicStep w s (.growDirty k) s_dirty s.frontier ∧
      Memory.Resizable.charge s (.growDirty k) = max k 1 := by
  refine ⟨?_, Memory.Resizable.demonicStep_growDirty_of_mem hs hfront hlt hfit hge, rfl⟩
  rcases hz with ⟨rfl, -⟩
  intro a hlo hhi
  exact clear_of_owns ⟨hlo, hhi⟩

end ResizableMemory

end CslibFrontierTests.DataStructureMemory
