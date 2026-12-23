/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Sort.Cole.MergeTree
public import CslibFrontier.Computability.PRAM.IndexedRead
public import CslibFrontier.Computability.PRAM.Block
public import Mathlib.Data.Nat.BinaryRec
import CslibFrontier.Foundations.Data.Nat.Div

/-!
# Memory layout and active nodes of a pipelined merge tree

One bank has `2^(H + 1)` cells for `2^H` input words. The active nodes use
disjoint slices of it, including the nodes still copying their finished arrays.
A node's index in the binary heap starts at one. Appending a bit selects a
child, with zero for the left child and one for the right.
`Layout.State` relates the stored keys and ranks to the abstract merge tree.

## Main results

* `Layout.sameBank_inj` recovers both the node and slot from a valid address
  within one bank. `Layout.bankCells_disjoint` separates different banks.
* `Active.next_up` identifies the next keys with the union of the child samples.
  `Active.children_disjoint` gives disjointness for distinct keys.
* `scratchWords` reserves eight banks, or `16 * 2 ^ H` words in total.
-/

public section

namespace Cslib.PRAM.Cole

open Finset (orderedRank)
open Cslib.Algorithms.Cole

variable {H M P : ℕ}

/-- The number of slots in one generation bank, for padded size 2^H. -/
@[expose] def bankSize (H : ℕ) : ℕ := 2 ^ (H + 1)

/-- Two generations of three banks, plus the bucket and cross-rank banks. -/
@[expose] def scratchWords (H : ℕ) : ℕ := 8 * bankSize H

/-- A pair of word arrays with a scratch region for the merge tree. -/
structure Layout (H M : ℕ) where
  /-- Input keys at the leaves, in leaf order. -/
  input : Block (2 ^ H) M
  /-- The full sorted root array. -/
  output : Block (2 ^ H) M
  /-- Beginning of the generation banks and transient columns. -/
  scratch : Block (scratchWords H) M

theorem bankSize_eq (H : ℕ) : bankSize H = 2 ^ H + 2 ^ H := by
  rw [bankSize, Nat.pow_succ, Nat.mul_two]

/-- Scratch consists of two generations of keys and child ranks, plus
two transient columns for the current samples. -/
inductive Bank where
  | keys (odd : Bool)
  | ranks (odd side : Bool)
  | bucket
  | cross
  deriving DecidableEq

/-- Consecutive generations occupy opposite triples of banks. -/
@[expose] def generation (stage : ℕ) : Bool := stage % 2 == 1

theorem generation_next (stage : ℕ) : generation stage ≠ generation (stage + 1) := by
  unfold generation
  intro h
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq] at h
  omega

/-- The physical address order is keys, left ranks, right ranks for each
generation, followed by bucket numbers and cross-ranks. -/
@[expose] def Bank.index : Bank → Fin 8
  | .keys false => 0
  | .ranks false false => 1
  | .ranks false true => 2
  | .keys true => 3
  | .ranks true false => 4
  | .ranks true true => 5
  | .bucket => 6
  | .cross => 7

private theorem Bank.index_injective : Function.Injective Bank.index := by
  let decode : Fin 8 → Bank := fun i =>
    match i.val with
    | 0 => .keys false
    | 1 => .ranks false false
    | 2 => .ranks false true
    | 3 => .keys true
    | 4 => .ranks true false
    | 5 => .ranks true true
    | 6 => .bucket
    | _ => .cross
  have inverse : Function.LeftInverse decode Bank.index := by
    intro b
    cases b with
    | keys odd => cases odd <;> rfl
    | ranks odd side => cases odd <;> cases side <;> rfl
    | bucket | cross => rfl
  exact inverse.injective

/-- Node slices in a bank have width `2 ^ (stage / 3)`. -/
@[expose] def Layout.arrayBase (layout : Layout H M) (bank : Bank) (stage node : ℕ) : ℕ :=
  layout.scratch.base + bank.index.val * bankSize H + node * 2 ^ (stage / 3)

/-- Start of the sorted keys in the current generation. -/
@[expose] def Layout.keyBase (layout : Layout H M) (stage node : ℕ) : ℕ :=
  layout.arrayBase (.keys (generation stage)) stage node

/-- Start of the ranks of those keys in the chosen child sample. -/
@[expose] def Layout.ranksBase (layout : Layout H M) (stage node : ℕ) (right : Bool) : ℕ :=
  layout.arrayBase (.ranks (generation stage) right) stage node

/-- Indexed load of a key in the current generation. -/
@[expose] def Layout.readUP (layout : Layout H M) (stage node : ℕ) (i : Expr) : Expr :=
  .readIndexed (layout.keyBase stage node) i

/-- Height above the leaves of a node in a one-based binary heap. -/
@[expose] def heightOf (H node : ℕ) : ℕ := H - Nat.log2 node

/-- Right alignment skips the incomplete initial stride of the key array. -/
@[expose] def Layout.sampleBase (layout : Layout H M) (stage node : ℕ) : ℕ :=
  let h := heightOf H node
  layout.keyBase stage node + upCount h stage - sampleCount h stage * stride h stage

/-- Load at the corresponding strided position of the key array. -/
@[expose] def Layout.readSample (layout : Layout H M) (stage node : ℕ) (i : Expr) : Expr :=
  .readIndexed (layout.sampleBase stage node)
    (.bin .mul i (.literal (stride (heightOf H node) stage)))

/-- The heap has one level for each depth from zero through `H`. -/
theorem log2_le_height {node H : ℕ} (positive : 0 < node) (bound : node < bankSize H) :
    node.log2 ≤ H :=
  Nat.le_of_lt_succ ((Nat.log2_lt positive.ne').mpr bound)

theorem active_bound {node H stage : ℕ} (positive : 0 < node)
    (active : stage ≤ 3 * heightOf H node + 2) (bound : node < bankSize H) :
    (node + 1) * 2 ^ (stage / 3) ≤ bankSize H := by
  have depth := log2_le_height positive bound
  have heights : node.log2 + stage / 3 ≤ H := by
    simp only [heightOf] at active
    omega
  calc
    _ ≤ (2 ^ (node.log2 + 1)) * 2 ^ (stage / 3) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt Nat.lt_log2_self)
    _ ≤ bankSize H := by
      rw [bankSize, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem Layout.in_bank (layout : Layout H M) {node stage size : ℕ} {bank : Bank}
    (positive : 0 < node) (bound : node < bankSize H)
    (active : stage ≤ 3 * heightOf H node + 2) (small : size ≤ 2 ^ (stage / 3)) :
    layout.arrayBase bank stage node + size ≤
      layout.scratch.base + (bank.index.val + 1) * bankSize H := by
  have h := active_bound positive active bound
  simp only [Layout.arrayBase, Nat.add_mul, Nat.one_mul] at ⊢ h
  omega

theorem Layout.array_fits (layout : Layout H M) {node stage size : ℕ} {bank : Bank}
    (positive : 0 < node) (bound : node < bankSize H)
    (active : stage ≤ 3 * heightOf H node + 2) (small : size ≤ 2 ^ (stage / 3)) :
    layout.arrayBase bank stage node + size ≤ M := by
  apply (layout.in_bank positive bound active small).trans
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ bank.index.isLt) _).trans layout.scratch.bounds

/-- An existing node still needed for merging or sending a completed sample. -/
structure Active (H stage : ℕ) where
  /-- Heap index in the merge tree, with the root at one. -/
  node : ℕ
  positive : 0 < node
  heap : node < bankSize H
  active : stage ≤ 3 * heightOf H node + 2

theorem Active.capacity {stage : ℕ} (loc : Active H stage) :
    upCount (heightOf H loc.node) stage ≤ 2 ^ (stage / 3) :=
  upCount_le_bank _ _

/-- Every active node has room for a complete slice in one bank. -/
theorem Active.slotCapacity {stage : ℕ} (loc : Active H stage) :
    2 ^ (stage / 3) ≤ bankSize H :=
  (Nat.le_mul_of_pos_left _ (Nat.succ_pos loc.node)).trans
    (active_bound loc.positive loc.active loc.heap)

/-- A node's key count, and hence each of its ranks, is at most one bank. -/
theorem Active.upCount_le {stage : ℕ} (loc : Active H stage) :
    upCount (heightOf H loc.node) stage ≤ bankSize H :=
  loc.capacity.trans loc.slotCapacity

theorem Active.sampleCount_le {stage : ℕ} (loc : Active H stage) :
    sampleCount (heightOf H loc.node) stage ≤ bankSize H :=
  (Nat.div_le_self _ _).trans loc.upCount_le

theorem Active.childSample_le {stage : ℕ} (loc : Active H stage) (right : Bool) :
    sampleCount (heightOf H (Nat.bit right loc.node)) stage ≤ bankSize H :=
  (Nat.div_le_self _ _).trans ((upCount_le_bank _ _).trans loc.slotCapacity)

/-- The eight scratch banks already leave space in a word for a rank plus
the six-probe window, including when memory fills the address space. -/
theorem Layout.rankWidth (layout : Layout H M) {w : ℕ} (width : M ≤ 2 ^ w) :
    WordRAM.Fits w (bankSize H + 6) := by
  have scratch : 8 * bankSize H ≤ M := layout.scratch.length_le
  have pos : 0 < bankSize H := Nat.two_pow_pos _
  exact lt_of_lt_of_le (by omega) width

/-- The prefix of a node slice with one entry per current key. -/
@[expose] def Layout.slots (layout : Layout H M) {stage : ℕ} (loc : Active H stage)
    (bank : Bank) :
    Block (upCount (heightOf H loc.node) stage) M :=
  ⟨layout.arrayBase bank stage loc.node,
    layout.array_fits loc.positive loc.heap loc.active loc.capacity⟩

/-- The active prefix of the current key array. -/
@[expose] def Layout.keys (layout : Layout H M) {stage : ℕ} (loc : Active H stage) :
    Block (upCount (heightOf H loc.node) stage) M :=
  layout.slots loc (.keys (generation stage))

/-- The current rank of each key in the selected child sample. -/
@[expose] def Layout.ranks (layout : Layout H M) {stage : ℕ} (loc : Active H stage)
    (right : Bool) : Block (upCount (heightOf H loc.node) stage) M :=
  layout.slots loc (.ranks (generation stage) right)

/-- The abstract subtree on the contiguous leaf interval below a heap node. -/
@[expose] def treeAt (H : ℕ) (key : ℕ → ℕ) (node : ℕ) : MergeTree ℕ (heightOf H node) :=
  MergeTree.ofInterval key ((node - 2 ^ node.log2) * 2 ^ (heightOf H node)) (heightOf H node)

/-- Merge tree represented by the current node. -/
@[expose] def Active.tree {stage : ℕ} (loc : Active H stage) (key : ℕ → ℕ) :
    MergeTree ℕ (heightOf H loc.node) :=
  treeAt H key loc.node

theorem Active.leafBound {stage : ℕ} (loc : Active H stage) :
    (loc.node - 2 ^ loc.node.log2) * 2 ^ (heightOf H loc.node) +
      2 ^ (heightOf H loc.node) ≤ 2 ^ H := by
  have depth := log2_le_height loc.positive loc.heap
  have span : (loc.node - 2 ^ loc.node.log2) + 1 ≤ 2 ^ loc.node.log2 := by
    have upper := Nat.lt_log2_self (n := loc.node)
    have lower := Nat.log2_self_le (Nat.ne_of_gt loc.positive)
    rw [Nat.pow_succ, Nat.mul_two] at upper
    omega
  calc
    _ = ((loc.node - 2 ^ loc.node.log2) + 1) * 2 ^ (heightOf H loc.node) := by
      rw [Nat.add_mul, Nat.one_mul]
    _ ≤ 2 ^ loc.node.log2 * 2 ^ (heightOf H loc.node) := Nat.mul_le_mul_right _ span
    _ = 2 ^ H := by rw [← Nat.pow_add, heightOf]; congr 1; omega

theorem Active.tree_distinct {stage : ℕ} (loc : Active H stage) {key : ℕ → ℕ}
    (unique : Set.InjOn key (Set.Iio (2 ^ H))) :
    (loc.tree key).Distinct :=
  MergeTree.distinct_ofInterval _ _ _
    (unique.mono (fun _ mem => mem.2.trans_le loc.leafBound))

/-- Appending a bit moves one level down the tree. -/
theorem Active.child_heights {stage : ℕ} (loc : Active H stage)
    (merging : stage < 3 * heightOf H loc.node) (right : Bool) :
    heightOf H (Nat.bit right loc.node) + 1 = heightOf H loc.node := by
  unfold heightOf at merging ⊢
  have pos : Nat.bit right loc.node >>> 1 ≠ 0 := by
    rw [Nat.bit_shiftRight_one]
    exact loc.positive.ne'
  rw [Nat.log2_eq_succ_log2_shiftRight pos, Nat.bit_shiftRight_one]
  omega

/-- Both children of a merging node still have active samples. -/
@[expose] def Active.childView {stage : ℕ} (loc : Active H stage)
    (merging : stage < 3 * heightOf H loc.node) (right : Bool) : Active H stage where
  node := Nat.bit right loc.node
  positive := Nat.pos_of_ne_zero fun h => loc.positive.ne' (Nat.bit_eq_zero_iff.mp h).1
  heap := by
    apply Nat.bit_lt_two_pow_succ_iff.mpr
    apply (Nat.log2_lt loc.positive.ne').mp
    unfold heightOf at merging
    omega
  active := by
    have height := loc.child_heights merging right
    omega

/-- The same heap node in the next stage, given its lifetime bound. -/
@[expose] def Active.next {stage : ℕ} (loc : Active H stage)
    (stays : stage + 1 ≤ 3 * heightOf H loc.node + 2) : Active H (stage + 1) :=
  ⟨loc.node, loc.positive, loc.heap, stays⟩

private theorem Active.child_start {stage : ℕ} (loc : Active H stage)
    (merging : stage < 3 * heightOf H loc.node) (right : Bool) :
    let sub := loc.childView merging right
    (sub.node - 2 ^ sub.node.log2) * 2 ^ (heightOf H sub.node) =
      (loc.node - 2 ^ loc.node.log2) * 2 ^ (heightOf H loc.node) +
        right.toNat * 2 ^ (heightOf H sub.node) := by
  have height := loc.child_heights merging right
  dsimp only [childView]
  have level : (Nat.bit right loc.node).log2 = loc.node.log2 + 1 := by
    let sub := loc.childView merging right
    have depth := log2_le_height sub.positive sub.heap
    dsimp only [sub, childView, heightOf] at depth height
    omega
  rw [level, ← height, Nat.pow_succ, Nat.pow_succ]
  have below := Nat.log2_self_le (Nat.ne_of_gt loc.positive)
  have offset : Nat.bit right loc.node - 2 ^ loc.node.log2 * 2 =
      (loc.node - 2 ^ loc.node.log2) * 2 + right.toNat := by
    rw [Nat.bit_val]
    omega
  rw [offset, Nat.add_mul]
  ac_rfl

/-- A sent sample fits in the same slot range as the node's keys. -/
theorem Active.sampleCapacity {stage : ℕ} (loc : Active H stage) :
    sampleCount (heightOf H loc.node) stage ≤ 2 ^ (stage / 3) :=
  (Nat.div_le_self _ _).trans loc.capacity

/-- The prefix of a bank reserved for the samples sent by an active node. -/
@[expose] def Layout.sampleBlock (layout : Layout H M) {stage : ℕ} (loc : Active H stage)
    (bank : Bank) : Block (sampleCount (heightOf H loc.node) stage) M :=
  ⟨layout.arrayBase bank stage loc.node,
    layout.array_fits loc.positive loc.heap loc.active loc.sampleCapacity⟩

theorem Active.next_up {stage : ℕ} (loc : Active H stage)
    (merging : stage < 3 * heightOf H loc.node) (key : ℕ → ℕ) :
    (loc.tree key).up (stage + 1) =
      ((loc.childView merging false).tree key).send stage ∪
        ((loc.childView merging true).tree key).send stage := by
  let h := heightOf H (Nat.bit false loc.node)
  have left := loc.child_heights merging false
  have right := loc.child_heights merging true
  have same : heightOf H (Nat.bit true loc.node) = h := Nat.add_right_cancel (right.trans left.symm)
  let start := (loc.node - 2 ^ loc.node.log2) * 2 ^ (heightOf H loc.node)
  have leftStart := loc.child_start merging false
  have rightStart := loc.child_start merging true
  change (MergeTree.ofInterval key start (heightOf H loc.node)).up (stage + 1) = _
  rw [← left, MergeTree.ofInterval]
  change (MergeTree.ofInterval key start h).send stage ∪
    (MergeTree.ofInterval key (start + 2 ^ h) h).send stage = _
  congr 1
  · simp only [Active.tree, treeAt, leftStart, Bool.toNat_false, Nat.zero_mul, Nat.add_zero]
    rfl
  · simp only [Active.tree, treeAt, rightStart, Bool.toNat_true, Nat.one_mul]
    change _ = (MergeTree.ofInterval key
      (start + 2 ^ (heightOf H (Nat.bit true loc.node)))
      (heightOf H (Nat.bit true loc.node))).send stage
    rw [same]

theorem Active.children_disjoint {stage : ℕ} (loc : Active H stage)
    (merging : stage < 3 * heightOf H loc.node) {key : ℕ → ℕ}
    (unique : Set.InjOn key (Set.Iio (2 ^ H))) :
    Disjoint (((loc.childView merging false).tree key).send stage)
      (((loc.childView merging true).tree key).send stage) := by
  let l := loc.childView merging false
  let r := loc.childView merging true
  let parent := loc.tree key
  let a := (l.tree key).send stage
  let b := (r.tree key).send stage
  apply Finset.card_union_eq_card_add_card.mp
  have merged : (a ∪ b).card = upCount (heightOf H loc.node) (stage + 1) := by
    rw [← loc.next_up merging key]
    exact parent.up_card (loc.tree_distinct unique) _
  have al := (l.tree key).send_card (l.tree_distinct unique) stage
  have br := (r.tree key).send_card (r.tree_distinct unique) stage
  have same : heightOf H r.node = heightOf H l.node :=
    Nat.add_right_cancel ((loc.child_heights merging true).trans
      (loc.child_heights merging false).symm)
  change (a ∪ b).card = a.card + b.card
  rw [merged, al, br, same]
  change upCount (heightOf H loc.node) (stage + 1) =
    sampleCount (heightOf H (Nat.bit false loc.node)) stage +
      sampleCount (heightOf H (Nat.bit false loc.node)) stage
  rw [← loc.child_heights merging false, upCount_succ_height, Nat.two_mul]

/-- The key array lists the subtree’s current keys in increasing order. -/
@[expose] def Layout.StoredKeys (layout : Layout H M) {stage w : ℕ} (loc : Active H stage)
    (memory : Memory M w) (key : ℕ → ℕ) (distinct : Set.InjOn key (Set.Iio (2 ^ H))) : Prop :=
  ∀ j, (memory ((layout.keys loc).cell j)).val =
    ((loc.tree key).up stage).orderEmbOfFin
      ((loc.tree key).up_card (loc.tree_distinct distinct) stage) j

/-- Entry `j` counts the child sample keys strictly below key `j`. -/
@[expose] def Layout.StoredRanks (layout : Layout H M) {stage w : ℕ} (loc : Active H stage)
    (merging : stage < 3 * heightOf H loc.node) (right : Bool)
    (memory : Memory M w) (key : ℕ → ℕ) (distinct : Set.InjOn key (Set.Iio (2 ^ H))) : Prop :=
  ∀ j, (memory ((layout.ranks loc right).cell j)).val =
    orderedRank (((loc.childView merging right).tree key).send stage)
      (((loc.tree key).up stage).orderEmbOfFin
        ((loc.tree key).up_card (loc.tree_distinct distinct) stage) j)

/-- Every active key array and each rank column still used are correct. -/
structure Layout.State (layout : Layout H M) (key : ℕ → ℕ)
    (distinct : Set.InjOn key (Set.Iio (2 ^ H))) (stage : ℕ) {w : ℕ}
    (memory : Memory M w) : Prop where
  keys : ∀ loc : Active H stage, layout.StoredKeys loc memory key distinct
  ranks : ∀ (loc : Active H stage) (merging : stage < 3 * heightOf H loc.node) (right : Bool),
    layout.StoredRanks loc merging right memory key distinct

theorem Layout.sameBank_inj (layout : Layout H M) {bank : Bank} {stage a b i j : ℕ}
    (hi : i < 2 ^ (stage / 3)) (hj : j < 2 ^ (stage / 3))
    (eq : layout.arrayBase bank stage a + i = layout.arrayBase bank stage b + j) :
    a = b ∧ i = j := by
  let chunk := 2 ^ (stage / 3)
  change (layout.scratch.base + bank.index.val * bankSize H) + a * chunk + i =
    (layout.scratch.base + bank.index.val * bankSize H) + b * chunk + j at eq
  rw [Nat.add_assoc (layout.scratch.base + bank.index.val * bankSize H),
    Nat.add_assoc (layout.scratch.base + bank.index.val * bankSize H)] at eq
  exact Nat.mul_add_inj_right hi hj (Nat.add_left_cancel eq)

/-- Equality of two addresses in child slices determines the parent, the
choice of child, and the slot within that child. -/
theorem Layout.childSlot_inj (layout : Layout H M) {bank : Bank} {stage a b i j : ℕ}
    {x y : Bool} (hi : i < 2 ^ (stage / 3)) (hj : j < 2 ^ (stage / 3))
    (eq : layout.arrayBase bank stage (Nat.bit x a) + i =
      layout.arrayBase bank stage (Nat.bit y b) + j) : a = b ∧ x = y ∧ i = j := by
  obtain ⟨node, slot⟩ := layout.sameBank_inj hi hj eq
  exact ⟨by simpa only [Nat.bit_shiftRight_one] using congrArg (· >>> 1) node,
    by simpa only [Nat.testBit_bit_zero] using congrArg (·.testBit 0) node, slot⟩

/-- The entire address range of a bank, including unused node slots. -/
@[expose] def Layout.bankCells (layout : Layout H M) (bank : Bank) : Set (Fin M) :=
  {a | layout.scratch.base + bank.index.val * bankSize H ≤ a.val ∧
    a.val < layout.scratch.base + (bank.index.val + 1) * bankSize H}

theorem Layout.cell_inBank (layout : Layout H M) {stage i : ℕ} {bank : Bank}
    (loc : Active H stage) {address : Fin M}
    (eq : address.val = layout.arrayBase bank stage loc.node + i)
    (inside : i < 2 ^ (stage / 3)) : address ∈ layout.bankCells bank := by
  constructor
  · rw [eq]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · rw [eq]
    exact (Nat.add_lt_add_left inside _).trans_le
      (layout.in_bank loc.positive loc.heap loc.active le_rfl)

theorem Layout.bankCells_disjoint (layout : Layout H M) {i j : Bank} (ne : i ≠ j) :
    Disjoint (layout.bankCells i) (layout.bankCells j) := by
  apply Set.disjoint_left.mpr
  intro a hi hj
  rcases lt_or_gt_of_ne (show i.index.val ≠ j.index.val from
    fun h => ne (Bank.index_injective (Fin.ext h))) with lt | gt
  · exact hi.2.not_ge ((Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _).trans hj.1)
  · exact hj.2.not_ge ((Nat.add_le_add_left (Nat.mul_le_mul_right _ gt) _).trans hi.1)

theorem Layout.bankCells_scratch (layout : Layout H M) {bank : Bank} :
    layout.bankCells bank ⊆ Set.range layout.scratch.cell := by
  intro addr ha
  have lower : layout.scratch.base ≤ addr.val :=
    (Nat.le_add_right _ _).trans ha.1
  have upper : addr.val < layout.scratch.base + scratchWords H :=
    ha.2.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_right _ bank.index.isLt) _)
  exact (layout.scratch.mem_range_cell addr).mpr ⟨lower, upper⟩

end Cslib.PRAM.Cole
