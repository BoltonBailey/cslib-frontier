/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Sort.Cole.Maintain
public import CslibFrontier.Algorithms.PRAM.Sort.Cole.Merge
import CslibFrontier.Computability.PRAM.BlockWrite

/-!
# A CREW merge sort with logarithmic span

The schedule adapts [Cole1988], §2. A three-stage advance per level grows
both samples. Rank searches scan windows of up to six entries in each direction.
The two rank columns are updated at separate barriers.

## Main results

* `Layout.program_spec` sorts `N = 2^H` distinct keys on `14 * N` processors.
  The returned array is a strictly increasing permutation of the snapshot.
* `roundLimit_eq` accounts for all five stages of a round. The bound
  `limit` gives `O(log N + 1)` time, `O(N (log N + 1))` work and `O(N)` local
  words in addition to the shared memory.

Each processor executes at most one listed job per barrier. These lists and their lane
programs are supplied as code, so generating and storing them is outside the
execution bound. The result counts word instructions, with no separate bound
on key comparisons.
-/

public section

namespace Cslib.PRAM.Cole

open Cslib.Algorithms.Cole
open WordRAM (Fits BinOp)

variable {H M P : ℕ}

private def Layout.leaves (layout : Layout H M) : Block (2 ^ H) M :=
  ⟨layout.scratch.base + 2 ^ H, by
    have bound : layout.scratch.base + 8 * bankSize H ≤ M := layout.scratch.bounds
    rw [bankSize_eq] at bound
    omega⟩

private def Layout.round (layout : Layout H M) (stage : ℕ) : Program P :=
  (Program.stage (stageOf (layout.bucketJobs stage))).seq
    ((Program.stage (stageOf (layout.crossJobs stage))).seq
      ((Program.stage (stageOf (layout.mergeJobs stage))).seq
        ((Program.stage (stageOf (layout.maintainJobs stage false))).seq
          (Program.stage (stageOf (layout.maintainJobs stage true))))))

private def Layout.pipeline (layout : Layout H M) (stage : ℕ) : ℕ → Program P
  | 0 => .skip
  | count + 1 => (layout.round stage).seq (layout.pipeline (stage + 1) count)

/-- The full merge schedule has enough lanes to read and return all keys. -/
theorem inputLanes (capacity : 7 * bankSize H ≤ P) : 2 ^ H ≤ P := by
  have size := bankSize_eq H
  omega

/-- The program copies keys to leaves, executes three rounds per level,
then copies the root array to the output block. -/
def Layout.program (layout : Layout H M) : Program P :=
  let start : Program P := .stage (layout.leaves.write fun i => .readAt (layout.input.cell i))
  let stages := start.seq (layout.pipeline 0 (3 * H))
  stages.seq (.stage (layout.output.write fun i => layout.readUP (3 * H) 1 (.literal i.val)))

private theorem Layout.leaves_cell (layout : Layout H M) (i : Fin (2 ^ H)) :
    (layout.leaves.cell i).val = layout.keyBase 0 (2 ^ H + i.val) := by
  simp [Layout.leaves, Layout.keyBase, Layout.arrayBase, Bank.index,
    generation, Block.cell, Nat.add_assoc]

private theorem Layout.state_preserved (layout : Layout H M) {stage w : ℕ}
    {before after : Memory M w} {bank : Bank}
    (frame : Modifies (layout.bankCells bank) before after) {key : ℕ → ℕ}
    {unique : Set.InjOn key (Set.Iio (2 ^ H))} (state : layout.State key unique stage before)
    (keys : Bank.keys (generation stage) ≠ bank)
    (ranks : ∀ side, Bank.ranks (generation stage) side ≠ bank) :
    layout.State key unique stage after where
  keys := layout.keys_preserved frame state.keys (layout.bankCells_disjoint keys)
  ranks loc merge side :=
    layout.ranks_preserved frame side (fun node active => state.ranks node active side)
      (layout.bankCells_disjoint (ranks side)) loc merge

/-- A round places buckets, computes cross-ranks, merges keys and updates the
two rank columns in succession. Each stage includes one barrier. -/
@[expose] def roundLimit (H M : ℕ) : Usage :=
  (bucketLimit H M).thenDo ((crossLimit H M).thenDo ((mergeLimit H M).thenDo
    ((maintainLimit H M).thenDo (maintainLimit H M))))

/-- The five stages together take at most 4338 steps. The bucket stage has the
largest register footprint. -/
theorem roundLimit_eq (H M : ℕ) :
    roundLimit H M = ⟨4338, 5 + 4708 * bankSize H, M + 56 * bankSize H⟩ := by
  simp only [roundLimit, Usage.thenDo, bucketLimit, crossLimit, mergeLimit, maintainLimit,
    Usage.mk.injEq, true_and]
  constructor <;> omega

private theorem Layout.round_spec (layout : Layout H M) {stage w : ℕ}
    (memory : Memory M w) (capacity : 7 * bankSize H ≤ P) (width : M ≤ 2 ^ w)
    {key : ℕ → ℕ} {unique : Set.InjOn key (Set.Iio (2 ^ H))}
    (state : layout.State key unique stage memory) {ceiling : ℕ}
    (bounded : ∀ j < 2 ^ H, key j < ceiling) :
    (layout.round stage : Program P).FramedSpec .crew memory (Set.range layout.scratch.cell)
      (roundLimit H M) (layout.State key unique (stage + 1)) := by
  have other := generation_next stage
  have mergeLanes : 2 * bankSize H ≤ P := by omega
  have sampleLanes : bankSize H ≤ P := by omega
  unfold Layout.round roundLimit
  refine (layout.bucketStage_spec memory capacity width state bounded).withFrame.seqWithin
    layout.bankCells_scratch ?_
  rintro buckets ⟨fb, intervals⟩
  have sb := layout.state_preserved fb state (by simp) (by simp)
  refine (layout.crossStage_spec buckets sampleLanes width sb bounded intervals).withFrame.seqWithin
    layout.bankCells_scratch ?_
  rintro cross ⟨fc, ranks⟩
  have sc := layout.state_preserved fc sb (by simp) (by simp)
  have merge := layout.mergeStage_spec cross mergeLanes width sc ranks
  refine merge.withFrame.seqWithin layout.bankCells_scratch ?_
  rintro merged ⟨fm, keys⟩
  have sm := layout.state_preserved fm sc (by simp [other]) (by simp)
  have cm := layout.cross_preserved fm ranks (layout.bankCells_disjoint (by simp))
  have left := layout.maintainStage_spec merged sampleLanes width false sm keys cm
  refine left.withFrame.seqWithin layout.bankCells_scratch ?_
  rintro ranked ⟨fl, leftRanks⟩
  have sl := layout.state_preserved fl sm (by simp) (by simp [other])
  have kl := layout.keys_preserved fl keys (layout.bankCells_disjoint (by simp))
  have cl := layout.cross_preserved fl cm (layout.bankCells_disjoint (by simp))
  refine (layout.maintainStage_spec ranked sampleLanes width true sl kl cl).withFrame.mono
    layout.bankCells_scratch le_rfl ?_
  rintro out ⟨fr, rightRanks⟩
  have remainLeft := layout.ranks_preserved fr false leftRanks (layout.bankCells_disjoint (by simp))
  refine ⟨layout.keys_preserved fr kl (layout.bankCells_disjoint (by simp)), ?_⟩
  intro loc merge side
  cases side
  · exact remainLeft loc merge
  · exact rightRanks loc merge

private def pipelineLimit (H M count : ℕ) : Usage :=
  ⟨count * (roundLimit H M).time, count * (roundLimit H M).work, (roundLimit H M).liveWords⟩

private theorem Layout.pipeline_spec (layout : Layout H M) {stage count w : ℕ}
    (memory : Memory M w) (capacity : 7 * bankSize H ≤ P) (width : M ≤ 2 ^ w)
    {key : ℕ → ℕ} {unique : Set.InjOn key (Set.Iio (2 ^ H))}
    (state : layout.State key unique stage memory) {ceiling : ℕ}
    (bounded : ∀ j < 2 ^ H, key j < ceiling) :
    (layout.pipeline stage count : Program P).FramedSpec .crew memory
      (Set.range layout.scratch.cell) (pipelineLimit H M count)
      (layout.State key unique (stage + count)) := by
  induction count generalizing stage memory with
  | zero =>
    simp only [pipelineLimit, roundLimit_eq]
    exact ⟨_, Program.run_skip _ _, Modifies.refl _ _,
      ⟨Nat.zero_le _, Nat.zero_le _, Nat.le_add_right _ _⟩, state⟩
  | succ count ih =>
    have step := (layout.round_spec memory capacity width state bounded).seqWithin
      (q := layout.pipeline (stage + 1) count) Set.Subset.rfl (fun {_} next => ih _ next)
    refine step.mono Set.Subset.rfl ?_ ?_
    · simp [Usage.le_iff, pipelineLimit, Nat.add_mul, Nat.add_comm]
    · intro result last
      simpa only [Nat.add_assoc, Nat.add_comm 1 count] using last

private def Layout.sourceKey (layout : Layout H M) {w : ℕ} (memory : Memory M w) (i : ℕ) : ℕ :=
  if h : i < 2 ^ H then (memory (layout.input.cell ⟨i, h⟩)).val else 0

private theorem Layout.sourceKey_unique (layout : Layout H M) {w : ℕ} {memory : Memory M w}
    (unique : Function.Injective (fun i => (memory (layout.input.cell i)).val)) :
    Set.InjOn (layout.sourceKey memory) (Set.Iio (2 ^ H)) := by
  intro a ha b hb eq
  have alo : a < 2 ^ H := ha
  have blo : b < 2 ^ H := hb
  simp only [Layout.sourceKey, dite_eq_left alo, dite_eq_left blo] at eq
  exact congrArg Fin.val (unique eq)

private theorem Layout.init_spec (layout : Layout H M) {w : ℕ} (memory : Memory M w)
    (lanes : 2 ^ H ≤ P) (width : M ≤ 2 ^ w)
    (unique : Function.Injective (fun i => (memory (layout.input.cell i)).val)) :
    Program.FramedSpec .crew
      (Program.stage (layout.leaves.write fun i => .readAt (layout.input.cell i)) : Program P)
      memory (Set.range layout.scratch.cell) ⟨5, 1 + 2 ^ H * 4, M + 2 ^ H * 2⟩
      (layout.State (layout.sourceKey memory) (layout.sourceKey_unique unique) 0) := by
  obtain ⟨out, ran, modified, charged, copied⟩ := layout.leaves.write_spec lanes
    (fun _ => Fin.val_lt_of_le _ width)
    (fun i => Evaluates.readAt memory (layout.input.cell i) (Fin.val_lt_of_le _ width)) .crew
  have empty (h : ℕ) (positive : 0 < h) : upCount h 0 = 0 := by
    simp only [upCount, ite_eq_right (show ¬ 3 * h ≤ 0 by omega),
      ite_eq_right (show ¬ 2 * h < 0 by omega)]
  have inside : Set.range layout.leaves.cell ⊆ Set.range layout.scratch.cell := by
    apply Block.cells_subset_of_bounds (Nat.le_add_right _ _)
    change layout.scratch.base + 2 ^ H + 2 ^ H ≤ layout.scratch.base + 8 * bankSize H
    rw [bankSize_eq]
    omega
  refine ⟨out, ran, modified.mono inside, charged, ⟨?_, ?_⟩⟩
  · intro loc i
    let h := heightOf H loc.node
    by_cases leaf : h = 0
    · have depth : loc.node.log2 = H :=
        le_antisymm (log2_le_height loc.positive loc.heap) (Nat.sub_eq_zero_iff_le.mp leaf)
      have lo : 2 ^ H ≤ loc.node := by
        have edge := Nat.log2_self_le (Nat.ne_of_gt loc.positive)
        rwa [depth] at edge
      let k : Fin (2 ^ H) := ⟨loc.node - 2 ^ H, by
        have size := loc.heap
        rw [bankSize_eq] at size
        omega⟩
      have zero : i.val = 0 := by
        have size : upCount h 0 = 1 := by
          rw [upCount_full (show 3 * h ≤ 0 by omega), leaf, Nat.pow_zero]
        exact Nat.lt_one_iff.mp (i.isLt.trans_eq size)
      have address : (layout.keys loc).cell i = layout.leaves.cell k := by
        apply Fin.ext
        rw [layout.leaves_cell]
        change layout.keyBase 0 loc.node + i.val = _
        rw [zero, Nat.add_zero, show 2 ^ H + k.val = loc.node from Nat.add_sub_of_le lo]
      have cell := copied k
      rw [address, cell]
      have chosen := Finset.orderEmbOfFin_mem ((loc.tree (layout.sourceKey memory)).up 0)
        ((loc.tree (layout.sourceKey memory)).up_card
          (loc.tree_distinct (layout.sourceKey_unique unique)) 0) i
      have exactKeys :
          (loc.tree (layout.sourceKey memory)).up 0 = {layout.sourceKey memory k.val} := by
        change (MergeTree.ofInterval (layout.sourceKey memory)
          ((loc.node - 2 ^ loc.node.log2) * 2 ^ h) h).up 0 = _
        rw [leaf, Nat.pow_zero, Nat.mul_one, MergeTree.ofInterval, MergeTree.up, depth]
      let x := ((loc.tree (layout.sourceKey memory)).up 0).orderEmbOfFin
        ((loc.tree (layout.sourceKey memory)).up_card
          (loc.tree_distinct (layout.sourceKey_unique unique)) 0) i
      have eq : x = layout.sourceKey memory k.val :=
        Finset.mem_singleton.mp (show x ∈ {layout.sourceKey memory k.val} from exactKeys ▸ chosen)
      change (memory (layout.input.cell k)).val = x
      rw [eq]
      simp only [Layout.sourceKey, dite_eq_left k.isLt]
    · exact (Nat.not_lt_zero _ (i.isLt.trans_eq (empty h (by omega)))).elim
  · intro loc merges side i
    exact (Nat.not_lt_zero _ (i.isLt.trans_eq (empty (heightOf H loc.node) (by omega)))).elim

/-- The bound includes the two copies and `3 * H` rounds. -/
@[expose] def limit (H M : ℕ) : Usage :=
  let step := roundLimit H M
  ⟨12 + 3 * H * step.time, 2 + 10 * 2 ^ H + 3 * H * step.work, step.liveWords⟩

/-- For distinct input keys the output is a strictly increasing permutation
of the initial array. The input may overlap either output or scratch because
the program reads it before the first merge. All other cells are preserved. -/
theorem Layout.program_spec (layout : Layout H M) {w : ℕ} (memory : Memory M w)
    (capacity : 7 * bankSize H ≤ P) (width : M ≤ 2 ^ w)
    (distinct : Function.Injective (fun i => (memory (layout.input.cell i)).val)) :
    (layout.program : Program P).FramedSpec .crew memory
      (Set.range layout.output.cell ∪ Set.range layout.scratch.cell) (limit H M)
      (fun m => (∃ p : Equiv.Perm (Fin (2 ^ H)), ∀ i,
        m (layout.output.cell i) = memory (layout.input.cell (p i))) ∧
        StrictMono (fun i => (m (layout.output.cell i)).val)) := by
  let lanes := inputLanes capacity
  let key := layout.sourceKey memory
  have distinctKeys := layout.sourceKey_unique distinct
  have bounded (i : ℕ) (hi : i < 2 ^ H) : key i < 2 ^ w := by
    change (if h : i < 2 ^ H then (memory (layout.input.cell ⟨i, h⟩)).val else 0) < _
    exact dite_eq_left hi ▸ (memory (layout.input.cell ⟨i, hi⟩)).property
  obtain ⟨init, initialized, firstFrame, firstCost, ready⟩ :=
    layout.init_spec memory lanes width distinct
  obtain ⟨last, ran, sortFrame, sortCost, sorted⟩ := layout.pipeline_spec
    init.memory capacity width ready bounded (count := 3 * H)
  let root : Active H (3 * H) := ⟨1, by decide, by
    have := Nat.two_pow_pos H
    rw [bankSize_eq]
    omega, by simp [heightOf]⟩
  let tree := root.tree key
  have depth : heightOf H root.node = H := by simp [root, heightOf]
  have rootComplete : 3 * heightOf H root.node ≤ 3 * H := by rw [depth]
  have length : upCount (heightOf H root.node) (3 * H) = 2 ^ H := by
    rw [upCount_full rootComplete, depth]
  let addr (i : Fin (2 ^ H)) := (layout.keys root).cell (i.cast length.symm)
  have idxFits (i : Fin (2 ^ H)) : Fits w i.val :=
    Fin.val_lt_of_le i (layout.input.length_le.trans width)
  have read (i : Fin (2 ^ H)) :
      Evaluates last.memory (layout.readUP (3 * H) 1 (.literal i.val))
        (last.memory (addr i)).val 4 2 :=
    (Evaluates.literal last.memory (idxFits i)).readIndexed
      (addr := addr i) rfl (Fin.val_lt_of_le _ width)
  obtain ⟨out, copied, outputFrame, outputCost, output⟩ :=
    layout.output.write_spec lanes (fun _ => Fin.val_lt_of_le _ width) read .crew
  have finalState : layout.State key distinctKeys (3 * H) last.memory := by
    simpa only [Nat.zero_add] using sorted
  have rootKeys := finalState.keys root
  have rootDistinct := root.tree_distinct distinctKeys
  have full := tree.up_full rootComplete
  have card : (tree.up (3 * H)).card = 2 ^ H := (tree.up_card rootDistinct _).trans length
  have keyOrder (i : Fin (2 ^ H)) :
      (out.memory (layout.output.cell i)).val = (tree.up (3 * H)).orderEmbOfFin card i :=
    (output i).trans
      ((rootKeys (i.cast length.symm)).trans (Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl))
  have monotone : StrictMono fun i => (out.memory (layout.output.cell i)).val := by
    intro i j lt
    change (out.memory (layout.output.cell i)).val < (out.memory (layout.output.cell j)).val
    rw [keyOrder, keyOrder]
    exact ((tree.up (3 * H)).orderEmbOfFin card).strictMono lt
  have orig (i : Fin (2 ^ H)) : ∃ j : Fin (2 ^ H), out.memory (layout.output.cell i) =
      memory (layout.input.cell j) := by
    have existsKey : (out.memory (layout.output.cell i)).val ∈ tree.up (3 * H) :=
      (keyOrder i).symm ▸ Finset.orderEmbOfFin_mem (tree.up (3 * H)) card i
    have fromRoot : (out.memory (layout.output.cell i)).val ∈ tree.keys := full ▸ existsKey
    obtain ⟨j, _, hi, eq⟩ := (MergeTree.mem_keys_ofInterval _ _ _).mp fromRoot
    have inside : j < 2 ^ H := hi.trans_le root.leafBound
    have keySource : key j = (memory (layout.input.cell ⟨j, inside⟩)).val :=
      dite_eq_left inside
    exact ⟨⟨j, inside⟩, Subtype.ext (eq.symm.trans keySource)⟩
  classical
  choose sourceSlot source using orig
  have injection : Function.Injective sourceSlot := by
    intro i j eq
    exact monotone.injective (congrArg Subtype.val ((source i).trans
      ((congrArg (fun k => memory (layout.input.cell k)) eq).trans (source j).symm)))
  let perm := Equiv.ofBijective sourceSlot ⟨injection, Finite.surjective_of_injective injection⟩
  have frame := ((firstFrame.trans sortFrame).mono Set.subset_union_right).trans
    (outputFrame.mono Set.subset_union_left)
  have charged := Usage.thenDo_mono (Usage.thenDo_mono firstCost sortCost) outputCost
  refine ⟨_, Program.run_seq (Program.run_seq initialized ran) copied, frame,
    charged.trans ?_, ⟨⟨perm, source⟩, monotone⟩⟩
  have bank := bankSize_eq H
  simp only [Usage.le_iff, Usage.thenDo, pipelineLimit, limit, roundLimit_eq]
  omega

end Cslib.PRAM.Cole
