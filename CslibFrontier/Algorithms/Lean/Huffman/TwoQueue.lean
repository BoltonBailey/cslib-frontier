/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Huffman.Optimality

/-!
# Two-Queue Huffman Construction

When input symbols are already sorted in nondecreasing order of nonnegative weight, van Leeuwen
([VanLeeuwen1976]) observed that Huffman's algorithm does not need a general priority queue:
maintaining a list `q₁` of unmerged leaves alongside a single FIFO queue `q₂` of merged internal
nodes keeps `q₂` automatically sorted, because consecutive merged pair sums `w(t₁) + w(t₂)` are
monotone nondecreasing under nonnegative weights.

This module provides the pure mathematical construction and optimality theorems; machine-level
Word-RAM running-time bounds (`O(n)` from pre-sorted weights and `O(n log n)` from unsorted weights)
are proved in `CslibFrontier.Algorithms.WordRAM.Huffman`:

1. **Two-list functional FIFO queue (`FifoQueue γ`)** ([CLRS2009], Exercise 10.1-6): `peek?`
   inspects `front.head?` directly under the canonical invariant `front = [] → back = []`, and
   `enqueue` / `dequeue?` satisfy explicit potential-method list-reversal bounds
   (`enqueue_revCost_bound`, `dequeue?_revCost_bound`). Unlike `Std.Queue` (`Init.Data.Queue`,
   which does not maintain `dList = [] → eList = []`, so inspecting the head without committing a
   dequeue would repeatedly reverse `eList`) and `Cslib.DataStructure.Queue` (an abstract
   `Cslib.DataStructure` two-stack module without `peek?`), `FifoQueue` inspects the head directly
   when `popMin` compares the heads of `q₁` and `q₂` and pops `q₁` while leaving `q₂` unchanged.
2. **Cached-weight trees (`WeightedTree α β`)**: each queue entry caches `wt = tree.weight w`, so
   each merge computes `a.wt + b.wt` without re-traversing subtrees.
3. **Van Leeuwen two-queue construction (`huffmanFromSorted`)**: fuel-free step equation
   `twoQueueLoop_step`, queue-list specification `popMin_spec_toList`, and correctness on sorted
   nonnegative inputs (`huffmanFromSorted_spec`).
4. **End-to-end unsorted Huffman construction (`huffman`)**: sorts `syms` with `List.mergeSort` and
   runs `huffmanFromSorted`, producing a tree certified by `IsHuffmanBuild` (hence optimal over all
   `CodeTree`s and all injective `IsPrefixFree` binary codes, and—when `2 ≤ syms.length`, avoiding
   the 1-symbol `CodeTree.leaf a` degeneracy whose `codewordSet = {[]}` is `IsPrefixFree` in
   Mathlib but not `IsUniquelyDecodable`—producing a uniquely decodable codebook optimal over all
   injective `IsUniquelyDecodable` binary codes).

## Main definitions

* `Cslib.Algorithms.Lean.Huffman.FifoQueue`: two-list functional FIFO queue.
* `Cslib.Algorithms.Lean.Huffman.WeightedTree`: `CodeTree α` paired with its cached weight `β`.
* `Cslib.Algorithms.Lean.Huffman.popMin`, `twoQueueLoop`: single minimum-extraction step and main
  merge loop of van Leeuwen's two-queue construction.
* `Cslib.Algorithms.Lean.Huffman.huffmanFromSorted`: two-queue Huffman construction from sorted
  symbols.
* `Cslib.Algorithms.Lean.Huffman.huffman`: Huffman construction from arbitrary symbols via
  `List.mergeSort`.

## Main results

* `Cslib.Algorithms.Lean.Huffman.FifoQueue.enqueue_revCost_bound`,
  `Cslib.Algorithms.Lean.Huffman.FifoQueue.dequeue?_revCost_bound`: potential-method list-reversal
  bounds for `FifoQueue`.
* `Cslib.Algorithms.Lean.Huffman.popMin_spec_toList`, `twoQueueLoop_step`: representation-free
  step specifications for `popMin` and `twoQueueLoop`.
* `Cslib.Algorithms.Lean.Huffman.huffmanFromSorted_spec`: correctness (`IsHuffmanBuild` and leaf
  permutation) on any nonempty sorted symbol list with nonnegative weights.
* `Cslib.Algorithms.Lean.Huffman.huffman_spec`, `huffman_optimal`,
  `huffman_optimal_isPrefixFree`, `huffman_optimal_isUniquelyDecodable`: end-to-end correctness and
  optimality of `huffman` (with `2 ≤ syms.length` and `IsUniquelyDecodable T.codewordSet` in the
  uniquely decodable headline).

## References

* [VanLeeuwen1976] Jan van Leeuwen, *On the Construction of Huffman Trees*, ICALP 1976, pp. 382–410.
* [Huffman1952] David A. Huffman, *A Method for the Construction of Minimum-Redundancy Codes*, 1952.
* [CLRS2009] Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein,
  *Introduction to Algorithms* (3rd ed.), Exercise 10.1-6 and Section 16.3, 2009.
-/

public section

namespace Cslib.Algorithms.Lean.Huffman

/-! ## Two-list functional FIFO queue -/

/-- Two-list functional FIFO queue representing `front ++ back.reverse`. -/
structure FifoQueue (γ : Type*) where
  /-- Dequeue-ready prefix in FIFO order. -/
  front : List γ
  /-- Recently enqueued suffix in reverse FIFO order. -/
  back : List γ
  deriving DecidableEq, Repr

universe u

namespace FifoQueue

variable {γ : Type*}

/-- Empty FIFO queue. -/
@[expose] def empty : FifoQueue γ := ⟨[], []⟩

/-- Abstract FIFO sequence represented by `q`. -/
@[expose] def toList (q : FifoQueue γ) : List γ := q.front ++ q.back.reverse

/-- Number of elements stored in `q`. -/
@[expose] def size (q : FifoQueue γ) : ℕ := q.front.length + q.back.length

/-- Canonical two-list invariant: `front` is empty only when `back` is also empty. -/
def WF (q : FifoQueue γ) : Prop := q.front = [] → q.back = []

/-- Smart constructor restoring `WF` by reversing `back` when `front` becomes empty. -/
def checkf : List γ → List γ → FifoQueue γ
  | [], b => ⟨b.reverse, []⟩
  | f, b => ⟨f, b⟩

/-- Number of list-reversal steps performed by `checkf f b`. -/
def checkfRevCost : List γ → List γ → ℕ
  | [], b => b.length
  | _ :: _, _ => 0

/-- Enqueue `x` at the back of `q`. -/
def enqueue (q : FifoQueue γ) (x : γ) : FifoQueue γ :=
  checkf q.front (x :: q.back)

/-- Peek at the front element of `q` by inspecting `front.head?`. -/
def peek? (q : FifoQueue γ) : Option γ :=
  q.front.head?

/-- Dequeue the front element of `q` if non-empty. -/
def dequeue? (q : FifoQueue γ) : Option (γ × FifoQueue γ) :=
  match q.front with
  | [] => none
  | x :: f => some (x, checkf f q.back)

@[simp] theorem toList_empty : (empty : FifoQueue γ).toList = [] := rfl

@[simp] theorem size_empty : (empty : FifoQueue γ).size = 0 := rfl

theorem wf_empty : (empty : FifoQueue γ).WF := fun _ => rfl

@[simp] theorem toList_checkf (f b : List γ) : (checkf f b).toList = f ++ b.reverse := by
  cases f <;> simp [checkf, toList]

@[simp] theorem size_checkf (f b : List γ) : (checkf f b).size = f.length + b.length := by
  cases f <;> simp [checkf, size]

theorem wf_checkf (f b : List γ) : (checkf f b).WF := by
  cases f <;> simp [checkf, WF]

@[simp] theorem length_toList (q : FifoQueue γ) : q.toList.length = q.size := by
  simp [toList, size]

@[simp] theorem toList_enqueue (q : FifoQueue γ) (x : γ) :
    (q.enqueue x).toList = q.toList ++ [x] := by
  rw [enqueue, toList_checkf, toList, List.reverse_cons, List.append_assoc]

@[simp] theorem size_enqueue (q : FifoQueue γ) (x : γ) :
    (q.enqueue x).size = q.size + 1 := by
  rw [enqueue, size_checkf, size, List.length_cons, Nat.add_assoc]

theorem wf_enqueue (q : FifoQueue γ) (x : γ) : (q.enqueue x).WF :=
  wf_checkf q.front (x :: q.back)

theorem toList_eq_nil_of_front_eq_nil {q : FifoQueue γ} (hwf : q.WF) (hf : q.front = []) :
    q.toList = [] := by
  simp [toList, hf, hwf hf]

theorem front_cons_spec {q : FifoQueue γ} {x : γ} {f : List γ} (hf : q.front = x :: f) :
    q.toList = x :: (checkf f q.back).toList ∧ (checkf f q.back).WF :=
  ⟨by rw [toList, hf, toList_checkf, List.cons_append], wf_checkf f q.back⟩

theorem peek?_eq_head? {q : FifoQueue γ} (hwf : q.WF) : q.peek? = q.toList.head? := by
  cases hf : q.front <;> simp_all [peek?, toList, WF]

theorem dequeue?_spec {q : FifoQueue γ} (hwf : q.WF) :
    match q.dequeue? with
    | none => q.toList = []
    | some (x, q') => q.toList = x :: q'.toList ∧ q'.WF := by
  cases hf : q.front with
  | nil => simpa [dequeue?, hf] using toList_eq_nil_of_front_eq_nil hwf hf
  | cons _ _ => simpa [dequeue?, hf] using front_cons_spec hf

/-- Potential bound for `enqueue` with potential `Φ(q) = q.back.length`:
reversal steps plus `ΔΦ` is at most `1`. -/
theorem enqueue_revCost_bound (q : FifoQueue γ) (x : γ) :
    checkfRevCost q.front (x :: q.back) + (q.enqueue x).back.length ≤ q.back.length + 1 := by
  rcases q with ⟨_ | _, _⟩ <;> simp [enqueue, checkf, checkfRevCost]

/-- Potential bound for `dequeue?` with potential `Φ(q) = q.back.length`:
reversal steps plus `ΔΦ` is `0`. -/
theorem dequeue?_revCost_bound (f b : List γ) :
    checkfRevCost f b + (checkf f b).back.length ≤ b.length := by
  cases f <;> simp [checkf, checkfRevCost]

end FifoQueue

/-! ## Cached-weight trees and van Leeuwen's two-queue loop -/

/-- A `CodeTree α` paired with its cached total weight `wt : β`. -/
structure WeightedTree (α β : Type*) where
  /-- Underlying code tree. -/
  tree : CodeTree α
  /-- Cached subtree weight (`tree.weight w`). -/
  wt : β
  deriving DecidableEq, Repr

/-- Pop a minimum-weight entry from leaf list `q₁` and internal-node queue `q₂` (preferring `q₁` on
ties, as in [VanLeeuwen1976]). Matching directly on `q₂.front` ensures `FifoQueue.checkf` is
evaluated under strict evaluation only in branches that actually dequeue from `q₂`. -/
def popMin {α β : Type u} [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (q₁ : List (WeightedTree α β)) (q₂ : FifoQueue (WeightedTree α β)) :
    Option (WeightedTree α β × List (WeightedTree α β) × FifoQueue (WeightedTree α β)) :=
  match q₁, q₂.front with
  | [], [] => none
  | [], y :: f => some (y, [], FifoQueue.checkf f q₂.back)
  | x :: q₁', [] => some (x, q₁', q₂)
  | x :: q₁', y :: f =>
    if x.wt ≤ y.wt then
      some (x, q₁', q₂)
    else
      some (y, x :: q₁', FifoQueue.checkf f q₂.back)

/-- Representation-free specification of `popMin` in terms of `q₂.toList` whenever `q₂.WF` holds. -/
theorem popMin_spec_toList {α β : Type u} [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (q₁ : List (WeightedTree α β)) {q₂ : FifoQueue (WeightedTree α β)} (hwf : q₂.WF) :
    match q₁, q₂.toList with
    | [], [] => popMin q₁ q₂ = none
    | [], y :: ys => ∃ q₂', popMin q₁ q₂ = some (y, [], q₂') ∧ q₂'.WF ∧ q₂'.toList = ys
    | x :: xs, [] => popMin q₁ q₂ = some (x, xs, q₂)
    | x :: xs, y :: ys =>
      if x.wt ≤ y.wt then
        popMin q₁ q₂ = some (x, xs, q₂)
      else
        ∃ q₂', popMin q₁ q₂ = some (y, x :: xs, q₂') ∧ q₂'.WF ∧ q₂'.toList = ys := by
  rcases q₂ with ⟨_ | ⟨y, f⟩, b⟩
  · cases q₁ <;> simp [popMin, FifoQueue.toList_eq_nil_of_front_eq_nil hwf rfl]
  · cases q₁ <;> simp only [popMin, FifoQueue.toList, List.cons_append]
    · exact ⟨_, rfl, FifoQueue.wf_checkf f b, FifoQueue.toList_checkf f b⟩
    · split_ifs
      exacts [rfl, ⟨_, rfl, FifoQueue.wf_checkf f b, FifoQueue.toList_checkf f b⟩]

private theorem popMin_size_eq {α β : Type u} [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    {q₁ q₁' : List (WeightedTree α β)} {q₂ q₂' : FifoQueue (WeightedTree α β)}
    {u : WeightedTree α β}
    (h : popMin q₁ q₂ = some (u, q₁', q₂')) :
    q₁'.length + q₂'.size + 1 = q₁.length + q₂.size := by
  unfold popMin at h
  rcases q₁ with _ | ⟨x, xs⟩ <;> rcases q₂ with ⟨_ | ⟨y, f⟩, b⟩ <;>
    grind [FifoQueue.size, FifoQueue.size_checkf]

/-- Fuel-driven merge loop of van Leeuwen's two-queue Huffman algorithm ([VanLeeuwen1976]). -/
private def twoQueueSteps {α β : Type u} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)] :
    ℕ → List (WeightedTree α β) → FifoQueue (WeightedTree α β) → Option (CodeTree α)
  | 0, _, _ => none
  | fuel + 1, q₁, q₂ =>
    match popMin q₁ q₂ with
    | none => none
    | some (a, q₁', q₂') =>
      match popMin q₁' q₂' with
      | none => some a.tree
      | some (b, q₁'', q₂'') =>
        twoQueueSteps fuel q₁'' (q₂''.enqueue ⟨.branch a.tree b.tree, a.wt + b.wt⟩)

/-- Main merge loop of van Leeuwen's two-queue Huffman algorithm ([VanLeeuwen1976]). -/
def twoQueueLoop {α β : Type u} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (q₁ : List (WeightedTree α β)) (q₂ : FifoQueue (WeightedTree α β)) :
    Option (CodeTree α) :=
  twoQueueSteps (q₁.length + q₂.size) q₁ q₂

private theorem twoQueueSteps_succ {α β : Type u} [Add β] [LE β]
    [DecidableRel (· ≤ · : β → β → Prop)] :
    ∀ (fuel : ℕ) (q₁ : List (WeightedTree α β)) (q₂ : FifoQueue (WeightedTree α β)),
      q₁.length + q₂.size ≤ fuel →
      twoQueueSteps (fuel + 1) q₁ q₂ = twoQueueSteps fuel q₁ q₂
  | 0, q₁, q₂, hle => by
    rcases q₁ with _ | _ <;> rcases q₂ with ⟨_ | _, _⟩ <;>
      simp [twoQueueSteps, popMin, FifoQueue.size] at hle ⊢
  | fuel + 1, q₁, q₂, hle => by
    simp only [twoQueueSteps]
    split <;> [rfl; rename_i h₁]
    split <;> [rfl; rename_i h₂]
    exact twoQueueSteps_succ fuel _ _
      (by grind [FifoQueue.size_enqueue, popMin_size_eq h₁, popMin_size_eq h₂])

/-- Fuel-free unfolding equation for `twoQueueLoop`. -/
theorem twoQueueLoop_step {α β : Type u} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (q₁ : List (WeightedTree α β)) (q₂ : FifoQueue (WeightedTree α β)) :
    twoQueueLoop q₁ q₂ =
      match popMin q₁ q₂ with
      | none => none
      | some (a, q₁', q₂') =>
        match popMin q₁' q₂' with
        | none => some a.tree
        | some (b, q₁'', q₂'') =>
          twoQueueLoop q₁'' (q₂''.enqueue ⟨.branch a.tree b.tree, a.wt + b.wt⟩) := by
  rw [twoQueueLoop, ← twoQueueSteps_succ _ _ _ le_rfl, twoQueueSteps]
  split <;> simp_all only
  rename_i h₁
  split <;> simp_all only
  rename_i h₂
  exact (congrArg (twoQueueSteps · _ _)
    (by grind [FifoQueue.size_enqueue, popMin_size_eq h₁, popMin_size_eq h₂])).trans
    (twoQueueSteps_succ _ _ _ le_rfl)

/-- Two-queue Huffman construction from a symbol list `syms` sorted by `w` ([VanLeeuwen1976]). -/
@[expose] def huffmanFromSorted {α β : Type u} [Add β] [LE β]
    [DecidableRel (· ≤ · : β → β → Prop)] (w : α → β) (syms : List α) : Option (CodeTree α) :=
  twoQueueLoop (syms.map fun a => ⟨.leaf a, w a⟩) FifoQueue.empty

/-- Huffman construction from an arbitrary symbol list `syms`, sorting first via `List.mergeSort`
and then running `huffmanFromSorted`. -/
@[expose] def huffman {α β : Type u} [Add β] [LE β] [DecidableRel (· ≤ · : β → β → Prop)]
    (w : α → β) (syms : List α) : Option (CodeTree α) :=
  huffmanFromSorted w (syms.mergeSort fun a b => decide (w a ≤ w b))

/-! ## Correctness of van Leeuwen's two-queue invariant and optimality of `huffman` -/

/-- `IsHuffmanBuild` depends on the starting forest `F` only up to `List.Perm`. -/
theorem IsHuffmanBuild.of_perm {α β : Type*} [Add β] [LE β] {w : α → β}
    {F₁ F₂ : List (CodeTree α)} {T : CodeTree α}
    (hperm : F₁.Perm F₂) (hbuild : IsHuffmanBuild w F₂ T) :
    IsHuffmanBuild w F₁ T := by
  cases hbuild with
  | single => exact hperm.eq_singleton ▸ .single T
  | step hmin hsub => exact .step ⟨hperm.trans hmin.perm, hmin.weight_le⟩ hsub

private structure TwoQueueInv {α β : Type u} [AddCommMonoid β] [LinearOrder β]
    (w : α → β) (q₁ : List (WeightedTree α β)) (q₂ : FifoQueue (WeightedTree α β)) : Prop where
  wf : q₂.WF
  wt_eq : ∀ e ∈ q₁ ++ q₂.toList, e.wt = e.tree.weight w ∧ 0 ≤ e.wt
  sorted₁ : q₁.Pairwise (fun u v => u.wt ≤ v.wt)
  sorted₂ : q₂.toList.Pairwise (fun u v => u.wt ≤ v.wt)
  q2_le : ∀ z ∈ q₂.toList, ∀ x ∈ q₁ ++ q₂.toList, z.wt ≤ x.wt + x.wt

private theorem popMin_correct {α β : Type u} [LinearOrder β]
    {q₁ : List (WeightedTree α β)} {q₂ : FifoQueue (WeightedTree α β)}
    (hwf : q₂.WF)
    (hs₁ : q₁.Pairwise (fun u v => u.wt ≤ v.wt))
    (hs₂ : q₂.toList.Pairwise (fun u v => u.wt ≤ v.wt))
    (hne : q₁ ++ q₂.toList ≠ []) :
    ∃ u q₁' q₂',
      popMin q₁ q₂ = some (u, q₁', q₂') ∧
      q₂'.WF ∧
      q₁'.Pairwise (fun a b => a.wt ≤ b.wt) ∧
      q₂'.toList.Pairwise (fun a b => a.wt ≤ b.wt) ∧
      (∀ z ∈ q₂'.toList, z ∈ q₂.toList) ∧
      (q₁ ++ q₂.toList).Perm (u :: (q₁' ++ q₂'.toList)) ∧
      (∀ z ∈ q₁' ++ q₂'.toList, u.wt ≤ z.wt) := by
  have hspec := popMin_spec_toList q₁ hwf
  rcases h1 : q₁ with _ | ⟨x, xs⟩ <;> rcases h2 : q₂.toList with _ | ⟨y, ys⟩ <;>
    simp only [h1, h2] at hspec
  · simp [h1, h2] at hne
  · obtain ⟨q₂', hpop, hwf', hto'⟩ := hspec
    exact ⟨y, [], q₂', hpop, hwf', .nil, hto' ▸ (h2 ▸ hs₂).of_cons, by grind, by simp [hto'],
      by grind [List.pairwise_cons]⟩
  · exact ⟨x, xs, q₂, hspec, hwf, (h1 ▸ hs₁).of_cons, hs₂, fun _ h => h2 ▸ h, h2 ▸ .refl _,
      by grind [List.pairwise_cons]⟩
  · split_ifs at hspec with hle
    · exact ⟨x, xs, q₂, hspec, hwf, (h1 ▸ hs₁).of_cons, hs₂, fun _ h => h2 ▸ h, h2 ▸ .refl _,
        by grind [List.pairwise_cons, le_trans]⟩
    · obtain ⟨q₂', hpop, hwf', hto'⟩ := hspec
      exact ⟨y, x :: xs, q₂', hpop, hwf', h1 ▸ hs₁, hto' ▸ (h2 ▸ hs₂).of_cons, by grind,
        hto' ▸ List.perm_middle (l₁ := x :: xs),
        by grind [List.pairwise_cons, le_trans, le_of_not_ge]⟩

private theorem twoQueueLoop_correct {α β : Type u}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    {w : α → β} {q₁ : List (WeightedTree α β)} {q₂ : FifoQueue (WeightedTree α β)}
    (hinv : TwoQueueInv w q₁ q₂)
    (hne : q₁ ++ q₂.toList ≠ []) :
    ∃ T, twoQueueLoop q₁ q₂ = some T ∧
      IsHuffmanBuild w ((q₁ ++ q₂.toList).map WeightedTree.tree) T := by
  obtain ⟨a, q₁', q₂', hr₁, hwf₁, hs₁', hs₂', hsub₁, hperm₁, hmin_a⟩ :=
    popMin_correct hinv.wf hinv.sorted₁ hinv.sorted₂ hne
  rw [twoQueueLoop_step, hr₁]
  by_cases hne₂ : q₁' ++ q₂'.toList = []
  · exact ⟨a.tree, by simp [show popMin q₁' q₂' = none by
      simpa [List.append_eq_nil_iff.mp hne₂] using popMin_spec_toList q₁' hwf₁],
      .of_perm (by simpa [hne₂] using hperm₁.map WeightedTree.tree) (.single _)⟩
  obtain ⟨b, q₁'', q₂'', hr₂, _, hs₁'', hs₂'', hsub₂, hperm₂, hmin_b⟩ :=
    popMin_correct hwf₁ hs₁' hs₂' hne₂
  simp only [hr₂]
  have hperm_ab := hperm₁.trans (hperm₂.cons a)
  have hab := hmin_a b (hperm₂.symm.subset List.mem_cons_self)
  obtain ⟨ha_wt, ha_nn⟩ := hinv.wt_eq a (hperm_ab.symm.subset List.mem_cons_self)
  obtain ⟨hb_wt, hb_nn⟩ := hinv.wt_eq b (hperm_ab.symm.subset (by simp))
  let m : WeightedTree α β := ⟨.branch a.tree b.tree, a.wt + b.wt⟩
  have hq2_le_m z (hz : z ∈ q₂''.toList) : z.wt ≤ m.wt :=
    (hinv.q2_le z (hsub₁ z (hsub₂ z hz)) a
      (hperm_ab.symm.subset List.mem_cons_self)).trans (add_le_add le_rfl hab)
  have hsub e (he : e ∈ q₁'' ++ q₂''.toList) := hinv.wt_eq e (hperm_ab.mem_iff.mpr (by simp [he]))
  have hmem {e} (he : e ∈ q₁'' ++ (q₂''.enqueue m).toList) : e ∈ q₁'' ++ q₂''.toList ∨ e = m := by
    simpa [← List.append_assoc] using he
  have hb_le {x} (hx : x ∈ q₁'' ++ (q₂''.enqueue m).toList) :=
    (hmem hx).elim (hmin_b x) (· ▸ le_add_of_nonneg_left ha_nn)
  obtain ⟨T, hT_ret, hT_build⟩ := twoQueueLoop_correct (w := w)
    ⟨FifoQueue.wf_enqueue q₂'' m,
      fun e he => (hmem he).elim (hsub e) fun h =>
        h ▸ ⟨by simp [m, ha_wt, hb_wt], add_nonneg ha_nn hb_nn⟩,
      hs₁'', by simpa [List.pairwise_append] using ⟨hs₂'', hq2_le_m⟩,
      fun z hz x hx => ((by simpa using hz : z ∈ q₂''.toList ∨ z = m).elim (hq2_le_m z)
        (· ▸ le_rfl)).trans (add_le_add (hab.trans (hb_le hx)) (hb_le hx))⟩
    (by simp)
  exact ⟨T, hT_ret, .step ⟨hperm_ab.map _, List.forall_mem_map.mpr fun e he => by
    simpa only [← ha_wt, ← hb_wt, ← (hsub e he).1] using ⟨hab.trans (hmin_b e he), hmin_b e he⟩⟩
    (.of_perm (by simpa [← List.append_assoc] using (List.perm_append_singleton m.tree _).symm)
      hT_build)⟩
termination_by q₁.length + q₂.size
decreasing_by
  have h1 := popMin_size_eq hr₁
  have h2 := popMin_size_eq hr₂
  rw [FifoQueue.size_enqueue]
  omega

/-- **Correctness of Two-Queue Huffman Construction** ([VanLeeuwen1976]): on any nonempty symbol
list `syms` sorted in nondecreasing order of `w` with nonnegative weights,
`huffmanFromSorted w syms` returns `some T` satisfying `IsHuffmanBuild w (syms.map .leaf) T` and
`T.leaves.Perm syms`. -/
theorem huffmanFromSorted_spec {α β : Type u}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    {w : α → β} {syms : List α}
    (hne : syms ≠ [])
    (hsorted : syms.Pairwise (fun a b => w a ≤ w b))
    (hw : ∀ a ∈ syms, 0 ≤ w a) :
    ∃ T, huffmanFromSorted w syms = some T ∧
      IsHuffmanBuild w (syms.map .leaf) T ∧
      T.leaves.Perm syms := by
  obtain ⟨T, hret, hbuild⟩ := twoQueueLoop_correct (w := w)
    (q₁ := syms.map fun a => ⟨.leaf a, w a⟩) (q₂ := FifoQueue.empty)
    ⟨FifoQueue.wf_empty, by simpa using hw, by simpa [List.pairwise_map] using hsorted,
      .nil, fun _ h => nomatch h⟩ (by simpa using hne)
  rw [FifoQueue.toList_empty, List.append_nil, List.map_map] at hbuild
  exact ⟨T, hret, hbuild, hbuild.leaves_perm⟩

/-- **End-to-End Correctness of `huffman`**: on any nonempty symbol list `syms` with nonnegative
weights, `huffman w syms` returns `some T` satisfying `IsHuffmanBuild w (syms.map .leaf) T` and
`T.leaves.Perm syms`. -/
theorem huffman_spec {α β : Type u}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    {w : α → β} {syms : List α}
    (hne : syms ≠ [])
    (hw : ∀ a ∈ syms, 0 ≤ w a) :
    ∃ T, huffman w syms = some T ∧
      IsHuffmanBuild w (syms.map .leaf) T ∧
      T.leaves.Perm syms := by
  have hperm := List.mergeSort_perm syms fun a b => decide (w a ≤ w b)
  obtain ⟨T, hret, hbuild, hT_perm⟩ := huffmanFromSorted_spec (fun h => hne (h ▸ hperm).nil_eq.symm)
    (by simpa [decide_eq_true_eq] using
      List.pairwise_mergeSort (le := fun a b => decide (w a ≤ w b)) (by grind) (by grind) syms)
    (fun a ha => hw a (hperm.subset ha))
  exact ⟨T, hret, .of_perm (hperm.symm.map _) hbuild, hT_perm.trans hperm⟩

private theorem isHuffmanBuild_of_huffman {α β : Type u}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    {w : α → β} {syms : List α} {T : CodeTree α}
    (hne : syms ≠ []) (hw : ∀ a ∈ syms, 0 ≤ w a) (hT : huffman w syms = some T) :
    IsHuffmanBuild w (syms.map .leaf) T := by
  obtain ⟨_, hT₀, hbuild, _⟩ := huffman_spec hne hw
  exact Option.some.inj (hT₀.symm.trans hT) ▸ hbuild

/-- **Optimality of `huffman` over Full Binary Code Trees**: the tree returned by `huffman w syms`
minimizes `weightedPathLength w` among all full binary `CodeTree α`s with leaf multiset `syms`. -/
theorem huffman_optimal {α β : Type u}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    {w : α → β} {syms : List α} {T : CodeTree α}
    (hw : ∀ a ∈ syms, 0 ≤ w a)
    (hT : huffman w syms = some T)
    (T' : CodeTree α) (hT' : T'.leaves.Perm syms) :
    T.weightedPathLength w ≤ T'.weightedPathLength w :=
  (isHuffmanBuild_of_huffman (fun h => T'.leaves_ne_nil (h ▸ hT').eq_nil)
    hw hT).weightedPathLength_le T' hT'

/-- **Optimality of `huffman` over All Prefix-Free Binary Codes**: on distinct symbols `syms` with
nonnegative weights, `huffman w syms` achieves weighted path length at most that of *any* injective
`InformationTheory.IsPrefixFree` binary code. -/
theorem huffman_optimal_isPrefixFree {α β : Type u}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    {syms : List α} (hne : syms ≠ []) (hnodup : syms.Nodup)
    {w : α → β} (hw : ∀ a ∈ syms, 0 ≤ w a)
    {T : CodeTree α} (hT : huffman w syms = some T)
    {code : α → List Bool}
    (hinj : Set.InjOn code {a | a ∈ syms})
    (hpf : InformationTheory.IsPrefixFree (code '' {a | a ∈ syms})) :
    T.weightedPathLength w ≤ (syms.map fun a => (code a).length • w a).sum :=
  (isHuffmanBuild_of_huffman hne hw hT).weightedPathLength_le_of_isPrefixFree
    hne hnodup hw hinj hpf

/-- **Optimality of `huffman` over All Uniquely Decodable Binary Codes**: on at least two distinct
symbols (`2 ≤ syms.length`) with nonnegative weights, `huffman w syms` returns a tree `T` whose
codebook is `InformationTheory.IsUniquelyDecodable` and achieves weighted path length at most that
of *any* injective `InformationTheory.IsUniquelyDecodable` binary code.

On a 1-symbol input, `huffman w [a] = some (.leaf a)` has `codewordSet = {[]}`, which is
`InformationTheory.IsPrefixFree` in Mathlib (covered by `huffman_optimal_isPrefixFree`) but not
`InformationTheory.IsUniquelyDecodable`. -/
theorem huffman_optimal_isUniquelyDecodable {α β : Type u}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    {syms : List α} (h2 : 2 ≤ syms.length) (hnodup : syms.Nodup)
    {w : α → β} (hw : ∀ a ∈ syms, 0 ≤ w a)
    {T : CodeTree α} (hT : huffman w syms = some T)
    {code : α → List Bool}
    (hinj : Set.InjOn code {a | a ∈ syms})
    (hud : InformationTheory.IsUniquelyDecodable (code '' {a | a ∈ syms})) :
    InformationTheory.IsUniquelyDecodable T.codewordSet ∧
      T.weightedPathLength w ≤ (syms.map fun a => (code a).length • w a).sum :=
  (isHuffmanBuild_of_huffman (List.ne_nil_of_length_pos (by omega)) hw
    hT).weightedPathLength_le_of_isUniquelyDecodable h2 hnodup hw hinj hud

end Cslib.Algorithms.Lean.Huffman
