/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Sort.Cole.Buckets
import CslibFrontier.Foundations.Data.Finset.OrderGlue
import CslibFrontier.Tactic.Fits
import CslibFrontier.Algorithms.PRAM.Sort.Cole.Samples

/-!
# Cross-ranks of the two samples

Each sample lane searches the opposite child's interval of at most six
candidates. The resulting rank determines its place in the merged order.

## Main results

`Layout.crossStage_spec` computes the rank of each sent key in the other sample.
For `N = 2 ^ H` input keys, `crossLimit` bounds the span by 641 steps with
`O(N)` work and local words.
-/

public section

namespace Cslib.PRAM.Cole

open Finset (orderedRank orderedRank_mono orderedRank_le_card)
open Cslib.Algorithms.Cole
open ForMathlib.Finset (card_filter_lt_orderEmbOfFin)
open WordRAM (Fits BinOp)

variable {H M P : ℕ}

private def Layout.crossJob (layout : Layout H M) (stage node : ℕ) (right : Bool) (i : ℕ) : Lane :=
  let source := Nat.bit right node
  let opposite := Nat.bit (!right) node
  let bucket := Expr.readIndexed (layout.arrayBase .bucket stage source) (.literal i)
  let low := layout.cut stage node (!right) bucket
  let high := layout.cut stage node (!right) (.bin .add bucket (.literal 1))
  let key := layout.readSample stage source (.literal i)
  .store (.literal (layout.arrayBase .cross stage source + i))
    (rankSearch (layout.readSample stage opposite) low high key 6)

/-- One search in the other child per sent key. -/
def Layout.crossJobs (layout : Layout H M) (stage : ℕ) : List Lane :=
  (sampleTable H stage (mergingNodes H stage)).map fun ⟨node, right, index⟩ =>
    layout.crossJob stage node right index

private theorem Layout.crossJob_eval (layout : Layout H M) {stage w : ℕ}
    (loc : Active H stage) (merging : stage < 3 * heightOf H loc.node) (right : Bool)
    (memory : Memory M w) (width : M ≤ 2 ^ w)
    {pivots : Finset ℕ} {entries : Bool → Finset ℕ} {ceiling : ℕ}
    (length : pivots.card = upCount (heightOf H loc.node) stage)
    (size : ∀ dir, (entries dir).card = sampleCount (heightOf H (Nat.bit dir loc.node)) stage)
    (below : ∀ dir x, x ∈ entries dir → x < ceiling)
    (window : ∀ dir k, intervalCount (entries dir)
      (pivot pivots ceiling k) (pivot pivots ceiling (k + 1)) ≤ 6)
    (keys : ∀ dir j, (memory ((layout.sampleView (loc.childView merging dir)).cell j)).val =
      (entries dir).orderEmbOfFin (size dir) j)
    (ranks : ∀ dir k, (memory ((layout.ranks loc dir).cell k)).val =
      orderedRank (entries dir) (pivots.orderEmbOfFin length k))
    (i : Fin (sampleCount (heightOf H (Nat.bit right loc.node)) stage)) {bucket : ℕ}
    (bucketLower : orderedRank (entries right) (pivot pivots ceiling bucket) ≤ i.val)
    (bucketUpper : i.val < orderedRank (entries right) (pivot pivots ceiling (bucket + 1)))
    (storedBucket :
      (memory ((layout.sampleBlock (loc.childView merging right) .bucket).cell i)).val =
      bucket) :
    ∃ result, (layout.crossJob stage loc.node right i.val).eval memory = some result ∧
      (∃ wr : Write M w, result.value = some wr ∧
        wr.address = (layout.sampleBlock (loc.childView merging right) .cross).cell i ∧
        wr.word.val = orderedRank (entries (!right))
          ((entries right).orderEmbOfFin (size right) i)) ∧
      result.steps ≤ 640 ∧ result.registers ≤ 20 := by
  let source := loc.childView merging right
  let opposite := loc.childView merging (!right)
  let low := pivot pivots ceiling bucket
  let b := layout.sampleBlock source .bucket
  let addr := b.cell i
  let bcode :=
    Expr.readIndexed (layout.arrayBase .bucket stage (Nat.bit right loc.node)) (.literal i.val)
  let view := layout.sampleView opposite
  have headroom := layout.rankWidth width
  have one : Fits w 1 := by fits
  have indexFit := Fin.val_lt_of_le i (b.length_le.trans width)
  have bEval : Evaluates memory bcode bucket 4 2 := by
    rw [← storedBucket]
    exact Evaluates.readIndexed (Evaluates.literal memory indexFit)
      (show addr.val = _ + i.val from rfl) (Fin.val_lt_of_le _ width)
  have bucketFit : Fits w (bucket + 1) := by
    have limit : bucket ≤ pivots.card := by
      by_contra! over
      have lowEnd : low = ceiling := by
        simp only [low, pivot, ite_eq_right (show bucket ≠ 0 by omega),
          dite_eq_right (show ¬bucket - 1 < pivots.card by omega)]
      change orderedRank (entries right) low ≤ i.val at bucketLower
      rw [lowEnd, rank_at_ceiling (below right), size] at bucketLower
      exact i.isLt.not_ge bucketLower
    have pivotsFit := length.le.trans loc.upCount_le
    fits
  have upperExpr := Evaluates.bin (op := .add) bEval (Evaluates.literal memory one) bucketFit
  have oppFits := (size (!right)).le.trans opposite.sampleCount_le
  have loEval := layout.cut_eval loc (!right) bEval width (below (!right)) length
    (size (!right)) (ranks (!right))
  have hiEval := layout.cut_eval loc (!right) upperExpr width (below (!right)) length
    (size (!right)) (ranks (!right))
  let key := (entries right).orderEmbOfFin (size right) i
  have read := (layout.sampleView source).load_eval (Expr.eval_literal memory indexFit)
    i rfl (Fin.val_lt_of_le _ width) (layout.sampleStride_fits source width)
  have srcEval : Evaluates memory (layout.readSample stage source.node (.literal i.val))
      key 6 2 := ⟨_, read, keys right i, le_rfl, le_rfl⟩
  have keyRank : orderedRank (entries right) key = i.val :=
    card_filter_lt_orderEmbOfFin _ (size right) i
  have bracket := key_in_pivot_interval (ceiling := ceiling)
    (Finset.orderEmbOfFin_mem (entries right) (size right) i)
    (keyRank.symm ▸ bucketLower) (keyRank.symm ▸ bucketUpper)
  obtain ⟨lo, loRan, loVal, loT, loS⟩ := loEval
  obtain ⟨hi, hiRan, hiVal, hiT, hiS⟩ := hiEval
  obtain ⟨x, xRan, xVal, xT, xS⟩ := srcEval
  have offsetFits : Fits w (lo.value.val + 6) :=
    headroom.of_le (Nat.add_le_add_right (loVal ▸ (orderedRank_le_card _ _).trans oppFits) _)
  obtain ⟨value, exactRank, found, time, live⟩ :=
    rankSearch_eval view loRan hiRan xRan 6 width (layout.sampleStride_fits opposite width)
      offsetFits.le (size (!right))
      (hiVal.le.trans ((orderedRank_le_card _ _).trans_eq (size (!right)))) (keys (!right))
      (loVal.le.trans (orderedRank_mono _ (bracket.1.trans_eq xVal.symm)))
      ((orderedRank_mono _ (xVal.le.trans bracket.2.le)).trans hiVal.ge)
      (by
        rw [loVal, hiVal]
        exact window (!right) bucket)
  simp only [xVal] at found
  let target := (layout.sampleBlock source .cross).cell i
  have write := Lane.eval_store_of_eval
    (Expr.eval_literal memory (Fin.val_lt_of_le target width)) exactRank target.isLt
  exact ⟨_, write, ⟨_, rfl, rfl, found⟩, by dsimp only; omega, by dsimp only; omega⟩

/-- Keys supplied by the chosen child in the current stage. -/
@[expose] def Active.sentKeys {stage : ℕ} (loc : Active H stage)
    (merges : stage < 3 * heightOf H loc.node) (key : ℕ → ℕ) (side : Bool) : Finset ℕ :=
  ((loc.childView merges side).tree key).send stage

theorem Active.sentKeys_card {stage : ℕ} (loc : Active H stage)
    (merges : stage < 3 * heightOf H loc.node) {key : ℕ → ℕ}
    (unique : Set.InjOn key (Set.Iio (2 ^ H))) (side : Bool) :
    (loc.sentKeys merges key side).card = sampleCount (heightOf H (Nat.bit side loc.node)) stage :=
  ((loc.childView merges side).tree key).send_card
    ((loc.childView merges side).tree_distinct unique) stage

/-- The key at sample index `i` in increasing order. -/
@[expose] def Active.sentKey {stage : ℕ} (loc : Active H stage)
    (merges : stage < 3 * heightOf H loc.node) {key : ℕ → ℕ}
    (unique : Set.InjOn key (Set.Iio (2 ^ H)))
    (side : Bool) (i : Fin (sampleCount (heightOf H (Nat.bit side loc.node)) stage)) : ℕ :=
  (loc.sentKeys merges key side).orderEmbOfFin (loc.sentKeys_card merges unique side) i

/-- Every cross-rank is the strict rank in the opposite sample. -/
@[expose] def Layout.CrossReads (layout : Layout H M) {stage w : ℕ} (memory : Memory M w)
    (key : ℕ → ℕ) (unique : Set.InjOn key (Set.Iio (2 ^ H))) : Prop :=
  ∀ (loc : Active H stage) (merge : stage < 3 * heightOf H loc.node)
    (side : Bool) (i : Fin (sampleCount (heightOf H (Nat.bit side loc.node)) stage)),
    (memory ((layout.sampleBlock (loc.childView merge side) .cross).cell i)).val =
      orderedRank (loc.sentKeys merge key (!side)) (loc.sentKey merge unique side i)

/-- One lane per bank slot suffices, each using at most 640 steps and 20 registers. -/
@[expose] def crossLimit (H M : ℕ) : Usage :=
  ⟨641, 1 + bankSize H * 640, M + bankSize H * 20⟩

theorem Layout.crossStage_spec (layout : Layout H M) {stage w : ℕ}
    (memory : Memory M w) (capacity : bankSize H ≤ P) (width : M ≤ 2 ^ w)
    {key : ℕ → ℕ} {unique : Set.InjOn key (Set.Iio (2 ^ H))}
    (state : layout.State key unique stage memory) {ceiling : ℕ}
    (bound : ∀ j < 2 ^ H, key j < ceiling)
    (buckets : layout.BucketReads memory key ceiling (stage := stage)) :
    (Program.stage (stageOf (layout.crossJobs stage) : Stage P)).FramedSpec .crew memory
      (layout.bankCells .cross) (crossLimit H M)
      (fun m => layout.CrossReads m key unique (stage := stage)) := by
  let jobs := sampleTable H stage (mergingNodes H stage)
  let code : SampleJob → Lane := fun ⟨node, side, i⟩ => layout.crossJob stage node side i
  let source (j : SampleJob) (h : j ∈ jobs) :=
    let a := mem_mergingNodes.mp (sampleTable_mem.mp h).1
    (Active.ofMem a.1).childView a.2 j.side
  let dest (j : SampleJob) (h : j ∈ jobs) :=
    (layout.sampleBlock (source j h) .cross).cell ⟨j.index, (sampleTable_mem.mp h).2⟩
  let value (j : SampleJob) (h : j ∈ jobs) :=
    let a := mem_mergingNodes.mp (sampleTable_mem.mp h).1
    let loc := Active.ofMem a.1
    orderedRank (loc.sentKeys a.2 key (!j.side))
      (loc.sentKey a.2 unique j.side ⟨j.index, (sampleTable_mem.mp h).2⟩)
  refine (storeStage_spec (memory := memory) (t := 640) (r := 20) jobs code
    (sampleTable_length (List.Sublist.refl _)) capacity (sampleTable_nodup (merging_nodup H stage))
    dest value ?_ ?_ ?_).map ?_
  · rintro ⟨node, side, i⟩ mem
    obtain ⟨member, inside⟩ := sampleTable_mem.mp mem
    obtain ⟨active, merge⟩ := mem_mergingNodes.mp member
    let loc := Active.ofMem active
    let slot : Fin (sampleCount (heightOf H (Nat.bit side loc.node)) stage) := ⟨i, inside⟩
    let entries (b : Bool) := ((loc.childView merge b).tree key).send stage
    have sizes (b : Bool) := ((loc.childView merge b).tree key).send_card
      ((loc.childView merge b).tree_distinct unique) stage
    have below (b : Bool) (x : ℕ) (mem : x ∈ entries b) :=
      (loc.childView merge b).keys_below bound x
        (((loc.childView merge b).tree key).send_subset _ mem)
    obtain ⟨bucket, stored, lo, hi⟩ := buckets loc merge side slot
    exact layout.crossJob_eval loc merge side memory width
        ((loc.tree key).up_card (loc.tree_distinct unique) stage) sizes below
        (loc.pivotWindow merge unique bound)
        (fun b => layout.sampleView_reads (loc.childView merge b) memory _
          (state.keys (loc.childView merge b)))
        (state.ranks loc merge) slot lo hi stored
  · rintro ⟨node, side, i⟩ hm ⟨other, dir, j⟩ hn eq
    obtain ⟨rfl, rfl, index⟩ := layout.childSlot_inj (bank := .cross) (stage := stage)
      (a := node) (b := other) (x := side) (y := dir)
      ((sampleTable_mem.mp hm).2.trans_le (source _ hm).sampleCapacity)
      ((sampleTable_mem.mp hn).2.trans_le (source _ hn).sampleCapacity) (congrArg Fin.val eq)
    exact congrArg (SampleJob.mk node side) index
  · intro j h
    exact layout.cell_inBank (source j h) rfl
      ((sampleTable_mem.mp h).2.trans_le (source j h).sampleCapacity)
  · intro after installed loc merging side i
    have isJob : SampleJob.mk loc.node side i.val ∈ jobs :=
      sampleTable_mem.mpr ⟨mem_mergingNodes.mpr ⟨loc.mem_nodes, merging⟩, i.isLt⟩
    exact installed _ isJob

theorem Layout.cross_preserved (layout : Layout H M) {stage w : ℕ}
    {before after : Memory M w} {written : Set (Fin M)} (frame : Modifies written before after)
    {key : ℕ → ℕ} {unique : Set.InjOn key (Set.Iio (2 ^ H))}
    (cross : layout.CrossReads before key unique (stage := stage))
    (safe : Disjoint (layout.bankCells .cross) written) :
    layout.CrossReads after key unique (stage := stage) := by
  intro loc merges side i
  let src := loc.childView merges side
  have inside : (layout.sampleBlock src .cross).cell i ∈ layout.bankCells .cross :=
    layout.cell_inBank src rfl (i.isLt.trans_le src.sampleCapacity)
  rw [frame.eqOn safe.symm inside]
  exact cross loc merges side i

end Cslib.PRAM.Cole
