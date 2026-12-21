/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ThreeSum.ChanHe.TraversalInvariant
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Tactic.StrideOmega

/-!
# Exact native emissions, retained memory frames, and envelope admission

This module packages executed modulus and node calls into the worklist's semantic `Emission`
record (parameterized by whether the node is published to the catalogue table or consumed
locally), proves memory/register/child-worklist preservation across an emission
(`Emission.controls`, `Emission.stored`, `Emission.worklist_step`), provides the local
consumer entry point (`emit_local_entry`, `emit_with_publication`), and discharges all local
kernel fits uniformly from the worklist envelope (`emit_admitted`).

## Main definitions

* `Emission`: exact metadata, old-prefix frame, and heavy/packed readback of a live visit.
* `Emission.children`: top-first native child entries for the three compact heavy buffers.

## Main results

* `emission_readback`, `emit_entry`: charged catalogue visit producing an exact emission.
* `Emission.controls`, `Emission.loaded`, `Emission.stored`, `Emission.children_tasks`,
  `Emission.worklist_step`: retained frames and shared live-transition worklist consequences.
* `emit_local_entry`, `emit_with_publication`, `Emission.local_prefix`: charged construction
  and local heavy/packed readback without a table store.
* `emit_admitted`: uniform native emission derived from the arena's single signed envelope.

These native composition, frame, and resource proofs are original.
-/

@[expose] public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

open Cslib.WordRAM

/-! ### Exact emissions from the complete native traversal visit -/

/-- Semantic readback of one completed actual native visit. -/
structure Emission (Q : Finset ℕ) (Λ : ℕ) (e : Entry) (x y : Data 128)
    (published : Bool := true) where
  /-- The actual selected unsigned modulus. -/
  M : ℕ
  /-- Selection agrees with the existing finite node. -/
  exactModulus : M = (e.task.node Q Λ).M
  /-- The native fallback is positive. -/
  positive : 1 ≤ M
  /-- Both selected candidates lie within the supplied bound. -/
  upper : M ≤ x.regs limit ^ 2
  /-- Actual native compact heavy enumerations. -/
  lists : Fin 3 → List ℤ
  /-- Each enumeration is duplicate-free. -/
  nodup : ∀ j, (lists j).Nodup
  /-- The enumerated sets are exactly the existing heavy subsets. -/
  sets : ∀ j, (lists j).toFinset = Cslib.Algorithms.ThreeSum.ChanHe.heavy (e.task.sets j) M
  /-- A heavy enumeration never exceeds its parent column. -/
  length_le : ∀ j, (lists j).length ≤ (e.data j).length
  /-- The delivered unsigned lengths describe these actual lists. -/
  lengths : ∀ j, y.regs (heavyLength j) = (lists j).length
  /-- The delivered unsigned bases are the concrete heavy-array bases. -/
  bases : ∀ j, y.regs (heavyBase j) = (recordLayout x M).heavy j
  /-- Exact signed-encoded heavy-array readback. -/
  heavy : ∀ j, (Block.mk ((recordLayout x M).heavy j) (lists j).length).Realizes y.mem
    (fun i => Signed.encode (lists j)[i.val])
  /-- Exact signed-encoded packed-node readback. -/
  packed : (Block.mk (recordLayout x M).packed (4 * x.regs groups)).Realizes y.mem
    (fun i => Signed.encode ((e.task.node Q Λ).oneArray (x.regs magnitude) i.val))
  /-- The actual delivered register points to the represented packed block. -/
  packedPointer : y.regs Traversal.packed = (recordLayout x M).packed
  /-- Publication increments the count; local consumption preserves it. -/
  count : y.regs outputCount = x.regs outputCount + published.toNat
  /-- The actual advanced allocation frontier. -/
  heap_eq : y.regs heap = (recordLayout x M).endpoint
  /-- The complete node output before its single external pointer-table store. -/
  before : ℕ → ℕ
  /-- The two actual modulus searches and the node call preserve every old prefix cell. -/
  prefixMemory : ∀ p < x.regs heap, before p = x.mem p
  /-- Publication performs the single table store; local delivery leaves this memory intact. -/
  memory : y.mem = if published then
    Function.update before (x.regs outputs + x.regs outputCount) (recordLayout x M).packed
    else before
  /-- The current record, persistent controller parameters and stack dispatcher survive. -/
  registers : ∀ i : Fin 128, 64 ≤ i.val → i ≠ selected → i ≠ heap →
    i ≠ outputCount → i ≠ temporary → (i.val < 88 ∨ 96 ≤ i.val) → y.regs i = x.regs i

/-- Shared semantic readback after either actual delivery block. The publication flag selects
fixed code; it is not runtime advice. The private-table fit is required only for publication. -/
theorem emission_readback {n : ℕ} (published : Bool) (x : Data 128) (e : Entry)
    (hl : e.Loaded x) (hv : e.Valid n (x.regs magnitude)) (M : ℕ) (u b : Data 128)
    (hu : ∀ i, 64 ≤ i.val → i ≠ selected → u.regs i = x.regs i)
    (hus : u.regs selected = M)
    (hprefix : ∀ p < x.regs heap, u.mem p = x.mem p)
    (hout : NodePacking.Output (recordLayout x M) e.read u.mem b.mem)
    (hb : ∀ i, 64 ≤ i.val → b.regs i = u.regs i)
    (hMpos : 1 ≤ M) (hMle : M ≤ x.regs limit ^ 2)
    (hM : M = Cslib.Algorithms.ThreeSum.ChanHe.modulus
      (Nat.primesLE (x.regs limit)) (x.regs digits)
      ((Finset.range (x.regs (arrayLength 0))).image (e.read 0))
      ((Finset.range (x.regs (arrayLength 1))).image (e.read 1))
      ((Finset.range (x.regs (arrayLength 2))).image (e.read 2)))
    (htable : published = true → x.regs outputs + x.regs outputCount < x.regs heap) :
    Nonempty (Emission (Nat.primesLE (x.regs limit)) (x.regs digits) e x
      (if published then deliveryState b else localDeliveryState b) published) := by
  have hbp (i : Fin 128) (hi : 64 ≤ i.val := by decide) (hne : i ≠ selected := by decide) :
      b.regs i = x.regs i := (hb i hi).trans (hu i hi hne)
  have hL : NodePacking.layout ((nodeState b).comap kernel) = recordLayout x M :=
    (nodeState_layout b).trans <|
      (congrArg (recordLayout b) ((hb selected (by decide)).trans hus)).trans <|
        recordLayout_congr x b M fun i hi hne => hbp i hi hne
  have hd : NodePacking.Output (recordLayout x M) e.read
      (if published then Function.update u.mem (b.regs outputs + b.regs outputCount)
        (recordLayout x M).packed else u.mem)
      (if published then deliveryState b else localDeliveryState b).mem := by
    cases published
    · exact hout
    · simpa only [↓reduceIte, hL] using delivery_output b e.read u.mem (hL.symm ▸ hout)
        (by simpa only [hbp outputs, hbp outputCount, hbp heap] using htable rfl)
  have hMexact : M = (e.task.node (Nat.primesLE (x.regs limit)) (x.regs digits)).M := by
    simpa only [hl.2.2, e.image_read, Math.Task.node, Entry.task] using hM
  have hnodeExact : NodePacking.node (recordLayout x M) e.read =
      e.task.node (Nat.primesLE (x.regs limit)) (x.regs digits) := by
    simp only [NodePacking.node, recordLayout, hl.2.2, e.image_read, Math.Task.node, Entry.task,
      hMexact]
  choose zs hnd hsets _ hdata using hd.heavy
  have hsets' j : (zs j).toFinset = Cslib.Algorithms.ThreeSum.ChanHe.heavy (e.task.sets j) M := by
    simpa only [recordLayout, hl.2.2, e.image_read, Entry.task] using hsets j
  have hmem : (deliveryState b).mem =
      Function.update b.mem (x.regs outputs + x.regs outputCount) (recordLayout x M).packed := by
    rw [deliveryState_mem, hbp outputs, hbp outputCount]
    exact congrArg (Function.update b.mem _) ((deliveryState_packed b).trans (congrArg _ hL))
  refine ⟨⟨M, hMexact, hMpos, hMle, zs, hnd, hsets',
    fun j => (List.toFinset_card_of_nodup (hnd j)).symm.trans_le <|
      (Finset.card_le_card
        (hsets' j ▸ Cslib.Algorithms.ThreeSum.ChanHe.heavy_subset (e.task.sets j) M)).trans_eq
        (List.toFinset_card_of_nodup (hv.1 j)),
    fun j => ?_, fun j => ?_, fun j i => hdata j i.val i.isLt,
    fun i => hnodeExact ▸ hd.packed i.val i.isLt, ?_, ?_, ?_, b.mem,
    fun p hp => (hout.frame p (.inl hp)).trans (hprefix p hp), ?_,
    fun i hi hsel hh hc ht hw => ?_⟩⟩ <;> cases published <;>
    first
    | exact (localDeliveryState_preserves b _ ‹_› ‹_› ‹_›).trans (hbp _ ‹_› ‹_›)
    | exact (deliveryState_preserves b _ ‹_› ‹_› ‹_› ‹_›).trans (hbp _ ‹_› ‹_›)
    | simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true, Nat.add_zero,
        deliveryState_heavy_length, localDeliveryState_heavy_length, deliveryState_heavy_base,
        localDeliveryState_heavy_base, deliveryState_packed, localDeliveryState_packed,
        deliveryState_count, localDeliveryState_count, deliveryState_heap, localDeliveryState_heap,
        hmem, localDeliveryState_mem, hL, hout.heavy_card, ← hsets,
        fun j => List.toFinset_card_of_nodup (hnd j), hbp outputCount]

section EmissionFrame

/-! ### Retained memory and pending children after a native emission -/

open Cslib.WordRAM NodePacking
attribute [local wram_arith] Layout.packed Layout.endpoint Layout.hist Layout.scratch

/-- An actual emission preserves each old-prefix cell except its one explicit table store. -/
theorem Emission.prefix_preserved {Q : Finset ℕ} {Λ : ℕ} {e : Entry}
    {x y : Data 128} {published : Bool}
    (h : Emission Q Λ e x y published) (p : ℕ) (hp : p < x.regs heap)
    (hne : p ≠ x.regs outputs + x.regs outputCount) : y.mem p = x.mem p := by
  cases published <;> simp [h.memory, h.prefixMemory p hp, hne]

/-- All persistent caller parameters survive the actual complete visit. -/
theorem Emission.controls {Q : Finset ℕ} {Λ : ℕ} {e : Entry}
    {x y : Data 128} {published : Bool}
    (h : Emission Q Λ e x y published) {a : Arena} (hc : a.Controls x) : a.Controls y :=
  hc.congr fun i hi => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    apply h.registers i <;> grind

/-- The current root record survives the visit until the actual child-preparation instructions. -/
theorem Emission.loaded {Q : Finset ℕ} {Λ : ℕ} {e : Entry}
    {x y : Data 128} {published : Bool}
    (h : Emission Q Λ e x y published) (hl : e.Loaded x) : e.Loaded y := by
  have hs (i : Fin 7) : y.regs (slot i) = x.regs (slot i) := by
    fin_cases i <;> apply h.registers <;> decide
  exact ⟨(hs 0).trans hl.1, fun j => by fin_cases j <;> exact (hs _).trans (hl.2.1 _),
    fun j => by fin_cases j <;> exact (hs _).trans (hl.2.2 _)⟩

/-- Old input columns below the stack or above the output table cannot be overwritten by the
single native pointer store, and both actual kernels preserve the old prefix. -/
theorem Emission.stored {Q : Finset ℕ} {Λ : ℕ} {e d : Entry}
    {x y : Data 128} {published : Bool}
    (h : Emission Q Λ e x y published) {a : Arena} (ha : a.Separated) (hc : a.Controls x)
    (hs : d.Stored x.mem) (hg : d.Around a.stack (a.floor - a.stack))
    (hend : ∀ j, d.source j + (d.data j).length ≤ x.regs heap)
    (htable : x.regs outputs + x.regs outputCount < a.floor) : d.Stored y.mem :=
  hs.congr fun j i hi => h.prefix_preserved _ ((Nat.add_lt_add_left hi _).trans_le (hend j)) <| by
    rcases hg j with hj | hj <;> grind [Arena.Controls, Arena.Separated]

/-- Top-first native child entries with the three actual compact heavy buffers. -/
def Emission.children {Q : Finset ℕ} {Λ : ℕ} {e : Entry}
    {x y : Data 128} {published : Bool}
    (h : Emission Q Λ e x y published) : List Entry :=
  [e.child 0 ((recordLayout x h.M).heavy 0) (h.lists 0),
    e.child 1 ((recordLayout x h.M).heavy 1) (h.lists 1),
    e.child 2 ((recordLayout x h.M).heavy 2) (h.lists 2)]

private theorem Emission.forall_children {Q : Finset ℕ} {Λ : ℕ} {e : Entry}
    {x y : Data 128} {published : Bool} (h : Emission Q Λ e x y published)
    {P : Entry → Prop}
    (hc : ∀ j : Fin 3, P (e.child j ((recordLayout x h.M).heavy j) (h.lists j))) :
    ∀ d ∈ h.children, P d := fun d hd => by
  simp only [Emission.children, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> exact hc _

/-- Actual heavy-buffer readback represents exactly the existing ordered three-child recursion. -/
theorem Emission.children_tasks {Q : Finset ℕ} {Λ : ℕ} {e : Entry}
    {x y : Data 128} {published : Bool}
    (h : Emission Q Λ e x y published) :
    h.children.map Entry.task = e.task.children Q Λ (e.fuel - 1) :=
  e.task_children Q Λ (recordLayout x h.M).heavy h.lists fun j =>
    (h.sets j).trans (h.exactModulus ▸ rfl)

/-- Each of the actual three heavy-child arrays retains the existing admissibility promises. -/
theorem Emission.children_valid {Q : Finset ℕ} {Λ n U : ℕ} {e : Entry}
    {x y : Data 128} {published : Bool}
    (h : Emission Q Λ e x y published) (hv : e.Valid n U) : ∀ d ∈ h.children, d.Valid n U :=
  h.forall_children fun j =>
    hv.child j _ _ (h.nodup j) (h.sets j ▸ Cslib.Algorithms.ThreeSum.ChanHe.heavy_subset _ _)

/-- Each child reuses the two surviving original columns and one actual compact heavy buffer. -/
theorem Emission.children_stored {Q : Finset ℕ} {Λ : ℕ} {e : Entry}
    {x y : Data 128} {published : Bool}
    (h : Emission Q Λ e x y published)
    (hs : e.Stored y.mem) : ∀ d ∈ h.children, d.Stored y.mem :=
  h.forall_children fun j => hs.child j ((recordLayout x h.M).heavy j) (h.lists j) (h.heavy j)

/-- The actual heap pointer advances past the old frontier. -/
theorem Emission.heap_mono {Q : Finset ℕ} {Λ : ℕ} {e : Entry}
    {x y : Data 128} {published : Bool}
    (h : Emission Q Λ e x y published) : x.regs heap ≤ y.regs heap := by
  simp only [h.heap_eq, recordLayout_endpoint]; omega

/-- Every live child column ends before the packed tail, including unchanged parent columns. -/
theorem Emission.children_ends_packed {Q : Finset ℕ} {Λ : ℕ} {e : Entry}
    {x y : Data 128} {published : Bool}
    (h : Emission Q Λ e x y published) (hl : e.Loaded x)
    (hend : ∀ j, e.source j + (e.data j).length ≤ x.regs heap) :
    ∀ d ∈ h.children, ∀ k, d.source k + (d.data k).length ≤ (recordLayout x h.M).packed :=
  h.forall_children fun j k => by
    rcases eq_or_ne k j with rfl | he
    · simpa only [Entry.child, Function.update_self] using
        (Nat.add_le_add_left ((h.length_le k).trans_eq (hl.2.2 k).symm) _).trans
          ((recordLayout x h.M).heavy_end_le_packed k)
    · simpa only [Entry.child, Function.update_of_ne he] using
        (hend k).trans (by dsimp only [recordLayout]; stride_omega)

/-- Every actual child column lies below the advanced native allocation frontier. -/
theorem Emission.children_ends {Q : Finset ℕ} {Λ : ℕ} {e : Entry}
    {x y : Data 128} {published : Bool}
    (h : Emission Q Λ e x y published) (hl : e.Loaded x)
    (hend : ∀ j, e.source j + (e.data j).length ≤ x.regs heap) :
    ∀ d ∈ h.children, ∀ k, d.source k + (d.data k).length ≤ y.regs heap :=
  fun d hd k => (h.children_ends_packed hl hend d hd k).trans <| by
    simp only [h.heap_eq]; stride_omega

/-- Every new heavy child begins above the reserved stack/table gap. -/
theorem Emission.children_around {Q : Finset ℕ} {Λ : ℕ} {e : Entry}
    {x y : Data 128} {published : Bool}
    (h : Emission Q Λ e x y published) {base capacity : ℕ} (hg : e.Around base capacity)
    (hfloor : base + capacity ≤ x.regs heap) :
    ∀ d ∈ h.children, d.Around base capacity :=
  h.forall_children fun j => hg.child _ _ <|
    (hfloor.trans ((recordLayout x h.M).base_le_descriptor j)).trans (Nat.le_succ _)

/-- The exact native words prepared for the three pushes are the new semantic child records. -/
theorem Emission.children_words {Q : Finset ℕ} {Λ : ℕ} {e : Entry}
    {x y : Data 128} {published : Bool}
    (h : Emission Q Λ e x y published) (hl : e.Loaded x) :
    childWords y 0 ++ childWords y 1 ++ childWords y 2 = h.children.flatMap Entry.words := by
  simp only [Emission.children, Entry.child_words (h.loaded hl) _ _ h.bases h.lengths,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

/-- The complete visit retains the actual pending stack, including its native pointer and
length registers; its sole external memory store lies above the stack reservation. -/
theorem Emission.stack {Q : Finset ℕ} {Λ w : ℕ} {e : Entry}
    {x y : Data 128} {published : Bool}
    (h : Emission Q Λ e x y published) {a : Arena} (ha : a.Separated) (hc : a.Controls x)
    (hy : y.Bounded w) (vs : List ℕ)
    (hr : WordStack.Rep w a.stack a.capacity vs (x.comap Traversal.registers))
    (hend : a.stack + a.capacity ≤ x.regs heap) :
    WordStack.Rep w a.stack a.capacity vs (y.comap Traversal.registers) := by
  have hregs (i : Fin 9) : y.regs (Traversal.registers i) = x.regs (Traversal.registers i) := by
    fin_cases i <;> apply h.registers <;> decide
  exact ⟨⟨fun i => hy.1 _, hy.2⟩, (hregs _).trans hr.pointer, (hregs _).trans hr.length_eq,
    hr.capacity_le, fun i => (h.prefix_preserved _
      ((Nat.add_lt_add_left (i.isLt.trans_le hr.capacity_le) _).trans_le hend)
      (by grind [Arena.Controls, Arena.Separated, i.isLt, hr.capacity_le])).trans (hr.contents i)⟩

/-- Append the actual newly emitted packed pointer and array to the retained output sequence. -/
theorem Emission.output {Q : Finset ℕ} {Λ : ℕ} {e : Entry} {x y : Data 128}
    (h : Emission Q Λ e x y) {a : Arena} (hc : a.Controls x)
    (ns : List (ℕ × Cslib.Algorithms.ThreeSum.ChanHe.Node))
    (hs : StoredNodes a.U a.N a.table ns x.mem)
    (hcount : x.regs outputCount = ns.length)
    (hbounds : ∀ i : Fin ns.length,
      a.floor ≤ ns[i.val].1 ∧ ns[i.val].1 + 4 * a.N ≤ x.regs heap)
    (htable : a.table + ns.length < a.floor) (hfloor : a.floor ≤ x.regs heap) :
    StoredNodes a.U a.N a.table
      (ns ++ [((recordLayout x h.M).packed, e.task.node Q Λ)]) y.mem := by
  have hm : y.mem = Function.update h.before (a.table + ns.length) (recordLayout x h.M).packed := by
    simpa only [↓reduceIte, hc.2.2.2.2.2.2.1, hcount] using h.memory
  have hpacked : x.regs heap ≤ (recordLayout x h.M).packed := by
    dsimp only [recordLayout]
    stride_omega
  rw [hm]
  refine (hs.frame ⟨by omega, fun i => (hbounds i).2⟩ h.prefixMemory).append (fun i => ?_)
    (fun i => htable.trans_le (hbounds i).1) (by omega)
  have hp : y.mem ((recordLayout x h.M).packed + i.val) = _ :=
    h.packed ⟨i.val, hc.2.2.2.1.symm ▸ i.isLt⟩
  rw [hm, Function.update_of_ne (by omega)] at hp
  simpa only [Block.read, hc.2.2.1] using hp

/-- For a live entry, the actual heavy children and emitted node are the exact finite step. -/
theorem Emission.math_step {Q : Finset ℕ} {Λ : ℕ} {e : Entry}
    {x y : Data 128} {published : Bool}
    (h : Emission Q Λ e x y published) (es : List Entry) (hf : e.fuel ≠ 0)
    (hn : ∀ j, (e.data j).length ≠ 0) :
    Math.step Q Λ e.task (es.map Entry.task) =
      ((h.children ++ es).map Entry.task, some (e.task.node Q Λ)) := by
  have hempty : ¬e.task.empty := by
    simp only [Math.Task.empty, Entry.task, List.toFinset_eq_empty_iff,
      List.eq_nil_iff_length_eq_zero]
    grind
  cases he : e.fuel with
  | zero => exact absurd he hf
  | succ f =>
    simp only [Math.step, show e.task.fuel = f + 1 from he, hempty, ↓reduceIte, List.map_append,
      h.children_tasks, he, Nat.add_sub_cancel]

/-- Shared worklist consequences of a live emission: potential decrease, stack-depth and
serialized-capacity bounds, pending validity and gap avoidance, preorder output step, and the
single-node heap-budget update. Used by both catalogue traversal and the fused decision visitor. -/
theorem Emission.worklist_step {a : Arena} {e : Entry} {es : List Entry} {p q : Data 128}
    {published : Bool} (em : Emission (Nat.primesLE a.m) a.Λ e p q published)
    (ha : a.Separated) (hc : a.Controls p) (hl : e.Loaded p)
    (hf : e.fuel ≠ 0) (hn : ∀ j, (e.data j).length ≠ 0)
    (hdepth : Math.Bounded a.fuel ((e :: es).map Entry.task))
    (hvalid : ∀ d ∈ e :: es, d.Valid a.n a.U)
    (haround : ∀ d ∈ e :: es, d.Around a.stack (a.floor - a.stack))
    (hfloor : a.floor ≤ p.regs heap)
    (hbudget : p.regs heap + Math.potential ((e :: es).map Entry.task) *
      allocationSize a.n a.m a.N ≤ a.ceiling) :
    Math.potential ((em.children ++ es).map Entry.task) + 1 ≤
        Math.potential ((e :: es).map Entry.task) ∧
      Math.Bounded a.fuel ((em.children ++ es).map Entry.task) ∧
      21 + (es.flatMap Entry.words).length ≤ a.capacity ∧
      (∀ d ∈ em.children ++ es, d.Valid a.n a.U) ∧
      (∀ d ∈ em.children ++ es, d.Around a.stack (a.floor - a.stack)) ∧
      Math.output (Nat.primesLE a.m) a.Λ ((e :: es).map Entry.task) =
        e.task.node (Nat.primesLE a.m) a.Λ ::
          Math.output (Nat.primesLE a.m) a.Λ ((em.children ++ es).map Entry.task) ∧
      ∀ h' ≤ (recordLayout p em.M).endpoint,
        h' + Math.potential ((em.children ++ es).map Entry.task) *
          allocationSize a.n a.m a.N ≤ a.ceiling := by
  have mathStep := em.math_step es hf hn
  have hdec := Math.potential_step (Nat.primesLE a.m) a.Λ e.task (es.map Entry.task)
  have depth := Math.bounded_step (Nat.primesLE a.m) a.Λ e.task (es.map Entry.task) hdepth
  simp only [mathStep, ← List.map_cons] at hdec depth
  refine ⟨hdec, depth, by grind [depth.length_le, ha.2.2.2, Emission.children, length_serialized],
    List.forall_mem_append.2
      ⟨em.children_valid (hvalid e (.head _)), fun d hd => hvalid d (.tail e hd)⟩,
    List.forall_mem_append.2 ⟨em.children_around (haround e (.head _)) (by grind [Arena.Separated]),
      fun d hd => haround d (.tail e hd)⟩,
    by simpa only [mathStep, List.map_cons, Option.toList_some, List.singleton_append] using
      Math.output_step (Nat.primesLE a.m) a.Λ e.task (es.map Entry.task), fun h' hh' => ?_⟩
  have halloc := allocation_le p a.n a.m a.N em.M
    (fun j => (hl.2.2 j).trans_le ((hvalid e (.head _)).length_le j))
    hc.2.2.2.1.le (by simpa only [hc.1] using em.upper)
  stride_omega

end EmissionFrame

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

end

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

open Cslib.WordRAM

/-! ### Actual Chan–He emissions for an in-place consumer -/

/-- One admission interface for the fixed catalogue and local-consumer programs. Only the
catalogue specialization needs a table-address fit. The flag selects fixed code before input. -/
theorem emit_with_publication {w n : ℕ} (published : Bool) (x : Data 128) (e : Entry)
    (hl : e.Loaded x)
    (hv : e.Valid n (x.regs magnitude)) (hs : e.Stored x.mem)
    (hm : 2 ≤ x.regs limit)
    (hmod : GenericRAM.Signed.Fits w ((x.regs limit ^ 2 : ℕ) : ℤ))
    (hbudget : Fits (w + 2) (Modulus.budget ((modulusState x).comap kernel)))
    (hnode : ∀ M, 1 ≤ M → M ≤ x.regs limit ^ 2 →
      GenericRAM.Signed.Fits w ((recordLayout x M).budget : ℤ))
    (hN : 2 * x.regs limit ^ 2 ≤ x.regs groups)
    (hcard : x.regs primeCount = (Nat.primesLE (x.regs limit)).card)
    (hbefore : x.regs bitmap + x.regs limit < x.regs heap)
    (hbitmap : ∀ q ≤ x.regs limit,
      x.mem (x.regs bitmap + q) = if q.Prime then 1 else 0)
    (hvalues : ∀ j i, i < (e.data j).length → GenericRAM.Signed.Fits w (e.read j i))
    (hsrc : ∀ j, e.source j + (e.data j).length ≤ x.regs heap)
    (hone : x.regs one = 1)
    (htable : published = true → x.regs outputs + x.regs outputCount < x.regs heap) :
    ∃ y, ExecWithin (w + 2) (if published then visit else localVisit) x y
      (visitTime n (x.regs limit) (x.regs groups)) ∧
      Nonempty (Emission (Nat.primesLE (x.regs limit)) (x.regs digits) e x y published) := by
  have hcost M hMle := visit_cost_le x n (x.regs limit) (x.regs groups) M
    (fun j => hl.2.2 j ▸ hv.length_le j) le_rfl le_rfl hMle
  cases published
  case' true =>
    obtain ⟨M, u, b, he, hu, hus, hprefix, hout, hb, hMpos, hMle, hM⟩ :=
      visit_exec x e.read hm hmod hbudget hnode hN hcard hbefore hbitmap
        (fun j i hi => hvalues j i (hl.2.2 j ▸ hi)) (fun j i hi => hv.natAbs_le j i (hl.2.2 j ▸ hi))
        (fun j => hl.2.1 j ▸ hl.2.2 j ▸ hsrc j)
        (fun j i hi => hl.2.1 j ▸ hs.input j i (hl.2.2 j ▸ hi))
        (fun j => hl.2.2 j ▸ e.read_injOn j (hv.1 j)) hone (htable rfl)
    have hrun := he.mono (hcost M hMle)
  case' false =>
    obtain ⟨M, u, b, he, hu, hus, hprefix, hout, hb, hMpos, hMle, hM⟩ :=
      construct_exec x e.read hm hmod hbudget hnode hN hcard hbefore hbitmap
        (fun j i hi => hvalues j i (hl.2.2 j ▸ hi)) (fun j i hi => hv.natAbs_le j i (hl.2.2 j ▸ hi))
        (fun j => hl.2.1 j ▸ hl.2.2 j ▸ hsrc j)
        (fun j i hi => hl.2.1 j ▸ hs.input j i (hl.2.2 j ▸ hi))
        (fun j => hl.2.2 j ▸ e.read_injOn j (hv.1 j))
    have hrun := (he.seq (deliverLocal_exec b (by regs_frame) <| by
      rw [← recordLayout_endpoint, hb selected (by decide), hus,
        recordLayout_congr x b M fun i hi hne => by regs_frame]
      exact (Signed.unsigned_fits_of_signed (hnode M hMpos hMle)).of_le
        (recordLayout x M).bounds.1).within).mono (Nat.le_trans (by omega) (hcost M hMle))
  all_goals
    exact ⟨_, hrun, emission_readback _ x e hl hv M u b hu hus hprefix hout hb hMpos hMle hM htable⟩

/-- Execute both complete searches and the complete node construction for an actual loaded
entry. All heavy witnesses come from the executed memory and all control work is charged. -/
theorem emit_entry {w n : ℕ} (x : Data 128) (e : Entry) (hl : e.Loaded x)
    (hv : e.Valid n (x.regs magnitude)) (hs : e.Stored x.mem)
    (hm : 2 ≤ x.regs limit)
    (hmod : GenericRAM.Signed.Fits w ((x.regs limit ^ 2 : ℕ) : ℤ))
    (hbudget : Fits (w + 2) (Modulus.budget ((modulusState x).comap kernel)))
    (hnode : ∀ M, 1 ≤ M → M ≤ x.regs limit ^ 2 →
      GenericRAM.Signed.Fits w ((recordLayout x M).budget : ℤ))
    (hN : 2 * x.regs limit ^ 2 ≤ x.regs groups)
    (hcard : x.regs primeCount = (Nat.primesLE (x.regs limit)).card)
    (hbefore : x.regs bitmap + x.regs limit < x.regs heap)
    (hbitmap : ∀ q ≤ x.regs limit,
      x.mem (x.regs bitmap + q) = if q.Prime then 1 else 0)
    (hvalues : ∀ j i, i < (e.data j).length → GenericRAM.Signed.Fits w (e.read j i))
    (hsrc : ∀ j, e.source j + (e.data j).length ≤ x.regs heap)
    (hone : x.regs one = 1)
    (htable : x.regs outputs + x.regs outputCount < x.regs heap) :
    ∃ y, ExecWithin (w + 2) visit x y
      (visitTime n (x.regs limit) (x.regs groups)) ∧
      Nonempty (Emission (Nat.primesLE (x.regs limit)) (x.regs digits) e x y) :=
  emit_with_publication true x e hl hv hs hm hmod hbudget hnode hN hcard hbefore hbitmap
    hvalues hsrc hone fun _ => htable

/-- Execute the complete kernels and local delivery, with no table or counter premise. -/
theorem emit_local_entry {w n : ℕ} (x : Data 128) (e : Entry) (hl : e.Loaded x)
    (hv : e.Valid n (x.regs magnitude)) (hs : e.Stored x.mem)
    (hm : 2 ≤ x.regs limit)
    (hmod : GenericRAM.Signed.Fits w ((x.regs limit ^ 2 : ℕ) : ℤ))
    (hbudget : Fits (w + 2) (Modulus.budget ((modulusState x).comap kernel)))
    (hnode : ∀ M, 1 ≤ M → M ≤ x.regs limit ^ 2 →
      GenericRAM.Signed.Fits w ((recordLayout x M).budget : ℤ))
    (hN : 2 * x.regs limit ^ 2 ≤ x.regs groups)
    (hcard : x.regs primeCount = (Nat.primesLE (x.regs limit)).card)
    (hbefore : x.regs bitmap + x.regs limit < x.regs heap)
    (hbitmap : ∀ q ≤ x.regs limit,
      x.mem (x.regs bitmap + q) = if q.Prime then 1 else 0)
    (hvalues : ∀ j i, i < (e.data j).length → GenericRAM.Signed.Fits w (e.read j i))
    (hsrc : ∀ j, e.source j + (e.data j).length ≤ x.regs heap)
    (hone : x.regs one = 1) :
    ∃ y, ExecWithin (w + 2) localVisit x y
      (visitTime n (x.regs limit) (x.regs groups)) ∧
      Nonempty (Emission (Nat.primesLE (x.regs limit)) (x.regs digits) e x y false) :=
  emit_with_publication false x e hl hv hs hm hmod hbudget hnode hN hcard hbefore hbitmap
    hvalues hsrc hone nofun

/-- Local delivery preserves every old prefix cell, with no excluded table address. -/
theorem Emission.local_prefix {Q : Finset ℕ} {Λ : ℕ} {e : Entry} {x y : Data 128}
    (h : Emission Q Λ e x y false) (p : ℕ) (hp : p < x.regs heap) : y.mem p = x.mem p := by
  simpa [h.memory] using h.prefixMemory p hp

/-! ### Deriving every native visit fit from the worklist envelope -/

/-- The worklist's one signed envelope derives every local native kernel fit. -/
theorem emit_admitted (published : Bool) {a : Arena} {w : ℕ} (x : Data 128) (e : Entry)
    (ha : a.Separated) (hw : a.Ready w) (hc : a.Controls x)
    (hl : e.Loaded x) (hv : e.Valid a.n a.U) (hs : e.Stored x.mem)
    (hbitmap : a.Bitmap x.mem) (hfloor : a.floor ≤ x.regs heap)
    (hheap : x.regs heap ≤ a.ceiling)
    (hsrc : ∀ j, e.source j + (e.data j).length ≤ x.regs heap)
    (htable : published = true → x.regs outputs + x.regs outputCount < x.regs heap) :
    ∃ y, ExecWithin (w + 2) (if published then visit else localVisit) x y (visitTime a.n a.m a.N) ∧
      Nonempty (Emission (Nat.primesLE a.m) a.Λ e x y published) := by
  rcases hc with ⟨hm, hΛ, hU, hN, hb, hcard, -, -, -, -, hone⟩
  have hsum := envelope_ge_sum a.ceiling a.n a.m a.Λ a.U a.N
  have hlen (j : Fin 3) : x.regs (arrayLength j) ≤ a.n := hl.2.2 j ▸ hv.length_le j
  have hfit {z : ℤ} := GenericRAM.Signed.Fits.of_natAbs_le (z := z) hw.2.2
  simpa only [hm, hN, hΛ] using emit_with_publication published x e hl (hU.symm ▸ hv) hs
    (hm.symm ▸ hw.1) (hfit (by simp only [hm, Int.natAbs_natCast]; omega))
    ((Signed.unsigned_fits_of_signed hw.2.2).of_le
      (modulus_budget_le_envelope x a.ceiling a.n a.m a.Λ a.U a.N hheap
        (fun j => hl.2.1 j ▸ hl.2.2 j ▸ (hsrc j).trans hheap) hlen hm.le hΛ.le
        (hcard.symm ▸ Nat.card_primesLE_le a.m) (by grind [Arena.Separated])))
    (fun M _ hM => hfit (by simpa only [Int.natAbs_natCast] using
      node_budget_le_envelope x a.ceiling a.n a.m a.Λ a.U a.N M hheap hlen (hm ▸ hM) hU.le hN.le))
    (hm.symm ▸ hN.symm ▸ hw.2.1) (hm.symm ▸ hcard) (by grind [Arena.Separated])
    (by simpa only [Arena.Bitmap, hm, hb] using hbitmap)
    (fun j i hi => hfit ((hv.natAbs_le j i hi).trans (by omega))) hsrc hone htable

end Cslib.Algorithms.WordRAM.ThreeSum.ChanHe.Traversal

end
