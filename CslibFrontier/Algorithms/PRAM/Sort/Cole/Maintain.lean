/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Sort.Cole.CrossRanks
import CslibFrontier.Algorithms.PRAM.Sort.Cole.Merge
import CslibFrontier.Foundations.Data.Finset.OrderGlue
import CslibFrontier.Tactic.Fits
import CslibFrontier.Algorithms.PRAM.Sort.Cole.Samples
import CslibFrontier.Algorithms.Lean.Sort.Cole.RankWindow

/-!
# Updating ranks for the next merge step

A continuing node stores ranks in both child samples at the next stage.
A key from the same child uses a stride computation. For a key from the
opposite child, two consecutive cuts bound the local search.

## Main results

`Layout.maintainStage_spec` installs one column of exact ranks and preserves the
rest of memory. For `N = 2 ^ H` keys, `maintainLimit` bounds each column by
1810 steps with `O(N)` work and local words.
-/

public section

namespace Cslib.PRAM.Cole

open Finset (orderedRank orderedRank_mono orderedRank_le_card)
open Cslib.Algorithms.Cole
open ForMathlib.Finset (card_filter_lt_orderEmbOfFin)
open WordRAM (Fits BinOp)

variable {H M P : ℕ}

private def Layout.sampleRankInNext (layout : Layout H M) (stage node : ℕ) (i : Expr) : Expr :=
  let h := heightOf H node
  let current := upCount h stage
  let entry := Expr.bin .add (.literal (current - sampleCount h stage * stride h stage))
    (.bin .mul i (.literal (stride h stage)))
  let position :=
    if 3 * h ≤ stage then entry else
      Expr.bin .add (.readIndexed (layout.ranksBase stage node false) entry)
        (.readIndexed (layout.ranksBase stage node true) entry)
  let size := upCount h (stage + 1)
  .bin .sub (.literal (sampleCount h (stage + 1)))
    (.bin .div (.bin .sub (.literal size) position) (.literal (stride h (stage + 1))))

private def Layout.maintainJob (layout : Layout H M) (stage node : ℕ) (right column : Bool)
    (i : ℕ) : Lane :=
  let source := Nat.bit right node
  let target := Nat.bit column node
  let merged := layout.exactPosition stage node right i
  let result :=
    if right = column then layout.sampleRankInNext stage source (.literal i)
    else
      let cross := Expr.readIndexed (layout.arrayBase .cross stage source) (.literal i)
      let h := heightOf H target
      let cutAt := fun j => pivotCut (sampleCount h stage) (sampleCount h (stage + 1)) j
        (layout.sampleRankInNext stage target)
      let lo := cutAt cross
      let hi := cutAt (.bin .add cross (.literal 1))
      rankSearch (layout.readSample (stage + 1) target) lo hi
        (layout.readSample stage source (.literal i)) 6
  .store (.bin .add (.literal (layout.ranksBase (stage + 1) node column)) merged) result

/-- One lane per sent key for a single next-generation rank column. -/
def Layout.maintainJobs (layout : Layout H M) (stage : ℕ) (column : Bool) : List Lane :=
  (sampleTable H stage (continuingNodes H stage)).map fun ⟨node, right, index⟩ =>
    layout.maintainJob stage node right column index

private theorem Layout.sampleRankInNext_eval (layout : Layout H M) {stage w i t r : ℕ}
    (loc : Active H stage) (stays : stage + 1 ≤ 3 * heightOf H loc.node + 2)
    {memory : Memory M w} {index : Expr} (indexEval : Evaluates memory index i t r)
    (inside : i < sampleCount (heightOf H loc.node) stage) (width : M ≤ 2 ^ w)
    {key : ℕ → ℕ} {unique : Set.InjOn key (Set.Iio (2 ^ H))}
    (state : layout.State key unique stage memory) :
    let tree := loc.tree key
    let memberKey := (tree.send stage).orderEmbOfFin
      (tree.send_card (loc.tree_distinct unique) stage) ⟨i, inside⟩
    Evaluates memory (layout.sampleRankInNext stage loc.node index)
      (orderedRank (tree.send (stage + 1)) memberKey) (2 * t + 24) (r + 8) := by
  dsimp only
  let h := heightOf H loc.node
  let tree := loc.tree key
  let distinct := loc.tree_distinct unique
  let current := upCount h stage
  let d := stride h stage
  let sent := sampleCount h stage
  let next := upCount h (stage + 1)
  let nextStride := stride h (stage + 1)
  let sampled := sampleCount h (stage + 1)
  let entry := current - sent * d + i * d
  have currentSize := tree.up_card distinct stage
  have nextSize := tree.up_card distinct (stage + 1)
  let k := sampleIndex current d (stride_pos h stage) ⟨i, inside⟩
  have entry_eq : k.val = entry := sampleIndex_val _ _ _ _
  have idx : entry < current := entry_eq ▸ k.isLt
  let x := (tree.up stage).orderEmbOfFin currentSize k
  have sampleKey : (tree.send stage).orderEmbOfFin
      (tree.send_card distinct stage) ⟨i, inside⟩ = x :=
    sample_entry currentSize (stride_pos h stage) ⟨i, inside⟩
  rw [sampleKey]
  have room := layout.rankWidth width
  have curFit : Fits w current := room.of_le (loc.upCount_le.trans (Nat.le_add_right _ _))
  have nextFit : Fits w next :=
    room.of_le ((loc.next stays).upCount_le.trans (Nat.le_add_right _ _))
  have strideFits (s : ℕ) : Fits w (stride h s) :=
    room.of_le ((stride_le_four _ _).trans (by omega))
  have posEval := Evaluates.bin (op := .add)
    (Evaluates.literal memory (curFit.of_le (Nat.sub_le _ _)))
    (Evaluates.bin (op := .mul) indexEval (Evaluates.literal memory (strideFits _))
      (curFit.of_le ((Nat.le_add_left _ _).trans idx.le)))
    (curFit.of_le idx.le)
  let entryCode := Expr.bin .add (.literal (current - sent * d)) (.bin .mul index (.literal d))
  let rankCode := if 3 * h ≤ stage then entryCode else
    Expr.bin .add (.readIndexed (layout.ranksBase stage loc.node false) entryCode)
      (.readIndexed (layout.ranksBase stage loc.node true) entryCode)
  have rankFit : orderedRank (tree.up (stage + 1)) x ≤ next :=
    (orderedRank_le_card _ _).trans_eq nextSize
  have rankEval : Evaluates memory rankCode (orderedRank (tree.up (stage + 1)) x)
      (2 * t + 15) (r + 5) := by
    by_cases done : 3 * h ≤ stage
    · have same : tree.up (stage + 1) = tree.up stage :=
        (tree.up_full (by omega)).trans (tree.up_full done).symm
      have rankValue : orderedRank (tree.up (stage + 1)) x = entry := by
        rw [same]
        exact (card_filter_lt_orderEmbOfFin _ currentSize k).trans entry_eq
      rw [rankValue, show rankCode = entryCode from ite_eq_left done]
      exact Evaluates.mono posEval (by omega) (by omega)
    · have merging : stage < 3 * heightOf H loc.node := Nat.lt_of_not_ge done
      let childSamples (b : Bool) := ((loc.childView merging b).tree key).send stage
      have left (b : Bool) :
          Evaluates memory (.readIndexed (layout.ranksBase stage loc.node b) entryCode)
            (orderedRank (childSamples b) x) (t + 7) (r + 3) := by
        have read := Evaluates.readIndexed posEval
          (show ((layout.ranks loc b).cell k).val = _ + entry from congrArg (_ + ·) entry_eq)
          (Fin.val_lt_of_le _ width)
        have includes := state.ranks loc merging b k
        rw [includes] at read
        exact Evaluates.mono read (by omega) (by omega)
      have nextIsMerge := loc.next_up merging key
      have disjoint : Disjoint (childSamples false) (childSamples true) :=
        loc.children_disjoint merging unique
      have sum : orderedRank (tree.up (stage + 1)) x =
          orderedRank (childSamples false) x + orderedRank (childSamples true) x := by
        rw [nextIsMerge, rank_union disjoint]
      rw [show rankCode = _ from ite_eq_right done, sum]
      exact Evaluates.mono (Evaluates.bin (op := .add) (left false) (left true)
        (nextFit.of_le (sum.ge.trans rankFit))) (by omega) (by omega)
  have countFits : Fits w sampled := nextFit.of_le (Nat.div_le_self _ _)
  have tally := Evaluates.bin (op := .sub) (Evaluates.literal memory nextFit)
    rankEval (nextFit.of_le (Nat.sub_le _ _))
  have divide := Evaluates.bin (op := .div) tally
    (Evaluates.literal memory (value := nextStride) (strideFits (stage + 1)))
    (nextFit.of_le ((Nat.div_le_self _ nextStride).trans (Nat.sub_le _ _)))
  have finish := Evaluates.bin (op := .sub)
    (Evaluates.literal memory countFits) divide
    (countFits.of_le (Nat.sub_le _ _))
  change Evaluates memory (layout.sampleRankInNext stage loc.node index)
    (orderedRank (tree.send (stage + 1)) x) (2 * t + 24) (r + 8)
  rw [MergeTree.send, rank_sample, nextSize]
  exact Evaluates.mono finish (by omega) (by omega)

private theorem Layout.advanceCut_eval (layout : Layout H M) {stage w i t r : ℕ}
    (loc : Active H stage) (stays : stage + 1 ≤ 3 * heightOf H loc.node + 2)
    {memory : Memory M w} {index : Expr} (indexEval : Evaluates memory index i t r)
    (width : M ≤ 2 ^ w)
    {key : ℕ → ℕ} {unique : Set.InjOn key (Set.Iio (2 ^ H))}
    (state : layout.State key unique stage memory) {ceiling : ℕ}
    (below : ∀ x ∈ (loc.tree key).keys, x < ceiling) :
    let h := heightOf H loc.node
    let tree := loc.tree key
    Evaluates memory (pivotCut (sampleCount h stage) (sampleCount h (stage + 1)) index
      (layout.sampleRankInNext stage loc.node))
      (orderedRank (tree.send (stage + 1)) (pivot (tree.send stage) ceiling i))
      (4 * t + 35) (2 * r + 13) := by
  dsimp only
  let h := heightOf H loc.node
  let tree := loc.tree key
  let old := tree.send stage
  let new := tree.send (stage + 1)
  have distinct := loc.tree_distinct unique
  have oldSize : old.card = sampleCount h stage := tree.send_card distinct stage
  have newSize : new.card = sampleCount h (stage + 1) := tree.send_card distinct (stage + 1)
  have room : Fits w (bankSize H) := by fits [layout.rankWidth width]
  have oldFits := room.of_le (oldSize.le.trans loc.sampleCount_le)
  have newFits := room.of_le (newSize.le.trans (loc.next stays).sampleCount_le)
  have one : Fits w 1 := by fits [layout.rankWidth width]
  have code : Evaluates memory (pivotCut old.card new.card index
      (layout.sampleRankInNext stage loc.node)) (orderedRank new (pivot old ceiling i))
      (2 * t + (2 * t + 28) + 7) (r + (r + 10) + 3) := by
    refine pivotCut_eval (ts := 2 * t + 28) (rs := r + 10)
      indexEval one (fun x member => below x (tree.send_subset _ member)) oldFits newFits ?_
    intro positive within
    have offset := Evaluates.bin (op := .sub) indexEval (Evaluates.literal memory one)
      (oldFits.of_le ((Nat.sub_le i 1).trans within))
    have position : i - 1 < sampleCount h stage := by
      rw [← oldSize]
      omega
    have evaluated := layout.sampleRankInNext_eval loc stays offset position width state
    have value : pivot old ceiling i =
        old.orderEmbOfFin oldSize ⟨i - 1, position⟩ := by
      rw [pivot_entry old ceiling positive within]
      exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    change Evaluates memory _ (orderedRank new (old.orderEmbOfFin oldSize ⟨i - 1, position⟩)) _ _
      at evaluated
    rw [← value] at evaluated
    exact Evaluates.mono evaluated (by omega) (by omega)
  rw [oldSize, newSize] at code
  exact Evaluates.mono code (by omega) (by omega)

private theorem Layout.maintainedRank_eval (layout : Layout H M) {stage w : ℕ}
    (loc : Active H stage) (merging : stage < 3 * heightOf H loc.node)
    (continues : stage + 1 < 3 * heightOf H loc.node) (right column : Bool)
    {memory : Memory M w} (width : M ≤ 2 ^ w)
    {key : ℕ → ℕ} {unique : Set.InjOn key (Set.Iio (2 ^ H))}
    (state : layout.State key unique stage memory)
    (newKeys : ∀ loc : Active H (stage + 1), layout.StoredKeys loc memory key unique)
    {ceiling : ℕ} (bounded : ∀ j < 2 ^ H, key j < ceiling)
    (i : Fin (sampleCount (heightOf H (Nat.bit right loc.node)) stage))
    (cross : (memory ((layout.sampleBlock (loc.childView merging right) .cross).cell i)).val =
      orderedRank (((loc.childView merging (!right)).tree key).send stage)
        ((((loc.childView merging right).tree key).send stage).orderEmbOfFin
          (((loc.childView merging right).tree key).send_card
            ((loc.childView merging right).tree_distinct unique) stage) i)) :
    let source := loc.childView merging right
    let target := loc.childView merging column
    let x := ((source.tree key).send stage).orderEmbOfFin
      ((source.tree key).send_card (source.tree_distinct unique) stage) i
    let code := if right = column then layout.sampleRankInNext stage source.node (.literal i.val)
      else
        let cross := Expr.readIndexed (layout.arrayBase .cross stage source.node) (.literal i.val)
        let h := heightOf H target.node
        let cutAt := fun j => pivotCut (sampleCount h stage) (sampleCount h (stage + 1)) j
          (layout.sampleRankInNext stage target.node)
        rankSearch (layout.readSample (stage + 1) target.node)
          (cutAt cross) (cutAt (.bin .add cross (.literal 1)))
          (layout.readSample stage source.node (.literal i.val)) 6
    Evaluates memory code (orderedRank ((target.tree key).send (stage + 1)) x) 1800 32 := by
  dsimp only
  let source := loc.childView merging right
  let target := loc.childView merging column
  let x := ((source.tree key).send stage).orderEmbOfFin
    ((source.tree key).send_card (source.tree_distinct unique) stage) i
  let h := heightOf H target.node
  let addr := (layout.sampleBlock source .cross).cell i
  have iFit : Fits w i.val :=
    Fin.val_lt_of_le i ((layout.sampleBlock source .cross).length_le.trans width)
  have headroom := layout.rankWidth width
  have stays : stage + 1 ≤ 3 * h + 2 := by
    have eq : h + 1 = heightOf H loc.node := loc.child_heights merging column
    omega
  by_cases same : right = column
  · subst column
    rw [ite_eq_left rfl]
    exact Evaluates.mono (layout.sampleRankInNext_eval source stays
      (Evaluates.literal memory iFit) i.isLt width state) (by decide) (by decide)
  · rw [ite_eq_right same]
    have other : column = !right := Bool.eq_not_of_ne (Ne.symm same)
    subst column
    let tree := target.tree key
    let old := tree.send stage
    let new := tree.send (stage + 1)
    have below := target.keys_below bounded
    have xBelow : x < ceiling := source.keys_below bounded x ((source.tree key).send_subset _
      (Finset.orderEmbOfFin_mem _ _ _))
    let p := orderedRank old x
    let crossCode := Expr.readIndexed (layout.arrayBase .cross stage source.node) (.literal i.val)
    have crossEval : Evaluates memory crossCode p 4 2 := by
      change (memory addr).val = p at cross
      rw [← cross]
      exact Evaluates.readIndexed (Evaluates.literal memory iFit) rfl (Fin.val_lt_of_le _ width)
    let targetNext := target.next stays
    have oldCap := (tree.send_card (target.tree_distinct unique) stage).le.trans
      target.sampleCount_le
    have newCap := (tree.send_card (target.tree_distinct unique) (stage + 1)).le.trans
      targetNext.sampleCount_le
    have pFit : Fits w (p + 1) := by
      change Fits w (orderedRank old x + 1)
      fits [(orderedRank_le_card old x).trans oldCap]
    have one : Fits w 1 := by fits
    have upper := Evaluates.bin (op := .add) crossEval (Evaluates.literal memory one) pFit
    obtain ⟨lo, lowExec, lowVal, lowTime, lowRegs⟩ :=
      layout.advanceCut_eval target stays crossEval width state below
    obtain ⟨hi, highExec, highVal, highTime, highRegs⟩ :=
      layout.advanceCut_eval target stays upper width state below
    obtain ⟨query, queryExec, queryVal, queryTime, queryRegs⟩ := layout.sample_eval source
      (Evaluates.literal memory iFit) i.isLt width
      ((source.tree key).up_card (source.tree_distinct unique) stage) (state.keys source)
    have val : query.value.val = x := queryVal
    have lowerFits : Fits w (lo.value.val + 6) :=
      headroom.of_le (Nat.add_le_add_right (lowVal ▸ (orderedRank_le_card _ _).trans newCap) _)
    have gap := intervalCount_consecutive_pivots (pivots := old)
      (fun y member => below y (tree.send_subset stage member)) p
    have ordering : pivot old ceiling p ≤ pivot old ceiling (p + 1) :=
      pivot_monotone (fun y member => (below y (tree.send_subset _ member)).le) (Nat.le_succ _)
    have bracket := pivot_bracket old xBelow.le
    let view := layout.sampleView targetNext
    have newLength : new.card = sampleCount (heightOf H targetNext.node) (stage + 1) :=
      tree.send_card (target.tree_distinct unique) (stage + 1)
    have stored := layout.sampleView_reads targetNext memory _ (newKeys targetNext)
    obtain ⟨result, eval, value, time, regs⟩ :=
      rankSearch_eval view lowExec highExec queryExec 6 width
        (layout.sampleStride_fits targetNext width) lowerFits.le newLength
        (by rw [highVal]; exact (orderedRank_le_card _ _).trans_eq newLength) stored
        (by rw [lowVal, val]; exact orderedRank_mono new bracket.1)
        (by rw [highVal, val]; exact orderedRank_mono new bracket.2)
        (by
          rw [lowVal, highVal]
          exact window_size (tree.send_density (target.tree_distinct unique) stage) ordering gap)
    exact ⟨result, eval, value.trans (congrArg (orderedRank new) val), by omega, by omega⟩

private theorem Layout.maintainJob_eval (layout : Layout H M) {stage w : ℕ}
    (loc : Active H stage) (merges : stage < 3 * heightOf H loc.node)
    (continues : stage + 1 < 3 * heightOf H loc.node) (right column : Bool)
    {memory : Memory M w} (width : M ≤ 2 ^ w)
    {key : ℕ → ℕ} {unique : Set.InjOn key (Set.Iio (2 ^ H))}
    (state : layout.State key unique stage memory)
    (newKeys : ∀ loc : Active H (stage + 1), layout.StoredKeys loc memory key unique)
    {ceiling : ℕ} (bounded : ∀ j < 2 ^ H, key j < ceiling)
    (cross : layout.CrossReads memory key unique (stage := stage))
    (i : Fin (sampleCount (heightOf H (Nat.bit right loc.node)) stage)) :
    let target := loc.childView merges column
    let dest := loc.samplePlacement merges unique right i
    ∃ out, (layout.maintainJob stage loc.node right column i.val).eval memory = some out ∧
      (∃ wr : Write M w, out.value = some wr ∧
        wr.address = (layout.ranks dest.node column).cell dest.slot ∧
        wr.word.val = orderedRank ((target.tree key).send (stage + 1))
          (loc.sentKey merges unique right i)) ∧
      out.steps ≤ 1809 ∧ out.registers ≤ 33 := by
  dsimp only
  let dest := loc.samplePlacement merges unique right i
  let address := (layout.ranks dest.node column).cell dest.slot
  have inside : layout.ranksBase (stage + 1) loc.node column + dest.slot.val < M :=
    address.isLt
  have baseFit := lt_of_le_of_lt (Nat.le_add_right _ _) (inside.trans_le width)
  have posEval := layout.exactPosition_eval loc merges right i width cross
  have addrEval := (Evaluates.literal memory baseFit).bin (op := .add) posEval
    (inside.trans_le width)
  have rankEval := layout.maintainedRank_eval loc merges continues right column width
    state newKeys bounded i (cross loc merges right i)
  obtain ⟨out, wrote, ⟨wr, sent, rawAddress, word⟩, cost, live⟩ :=
    Evaluates.store addrEval rankEval inside
  exact ⟨out, wrote, ⟨wr, sent, Fin.ext rawAddress, word⟩, cost, live⟩

/-- One lane per bank slot suffices, each using at most 1809 steps and 33 registers. -/
@[expose] def maintainLimit (H M : ℕ) : Usage :=
  ⟨1810, 1 + bankSize H * 1809, M + bankSize H * 33⟩

theorem Layout.maintainStage_spec (layout : Layout H M) {stage w : ℕ}
    (memory : Memory M w) (capacity : bankSize H ≤ P) (width : M ≤ 2 ^ w)
    (column : Bool) {key : ℕ → ℕ} {unique : Set.InjOn key (Set.Iio (2 ^ H))}
    (state : layout.State key unique stage memory)
    (newKeys : ∀ loc : Active H (stage + 1), layout.StoredKeys loc memory key unique)
    (cross : layout.CrossReads memory key unique (stage := stage)) :
    let bank := Bank.ranks (generation (stage + 1)) column
    (Program.stage (stageOf (layout.maintainJobs stage column) : Stage P)).FramedSpec .crew memory
      (layout.bankCells bank) (maintainLimit H M)
      (fun m => ∀ (loc : Active H (stage + 1)) (merge : stage + 1 < 3 * heightOf H loc.node),
        layout.StoredRanks loc merge column m key unique) := by
  dsimp only
  have bounded (j : ℕ) (hj : j < 2 ^ H) : key j < (Finset.range (2 ^ H)).sup key + 1 :=
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_range.mpr hj))
  let bank := Bank.ranks (generation (stage + 1)) column
  let jobs := sampleTable H stage (continuingNodes H stage)
  let code : SampleJob → Lane := fun ⟨node, side, i⟩ =>
    layout.maintainJob stage node side column i
  have merging (j : SampleJob) (h : j ∈ jobs) :
      j ∈ sampleTable H stage (mergingNodes H stage) :=
    sampleTable_mem.mpr ⟨(List.mem_filter.mp (sampleTable_mem.mp h).1).1, (sampleTable_mem.mp h).2⟩
  let place (j : SampleJob) (h : j ∈ jobs) := sampleTarget unique j (merging j h)
  let value (p : Placement H stage) :=
    orderedRank ((treeAt H key (Nat.bit column p.node.node)).send (stage + 1)) (p.keyAt unique)
  refine (layout.placementStage_spec (memory := memory) (t := 1809) (r := 33) bank jobs code
    (sampleTable_length (List.filter_sublist ..)) capacity
    (sampleTable_nodup (continuing_nodup H stage))
    place value (fun j hj k hk => sampleTarget_unique unique (merging j hj) (merging k hk))
    ?_).map ?_
  · rintro ⟨node, right, i⟩ mem
    obtain ⟨stageMem, inside⟩ := sampleTable_mem.mp mem
    obtain ⟨active, continues⟩ := mem_continuingNodes.mp stageMem
    let loc := Active.ofMem active
    have merges : stage < 3 * heightOf H loc.node := by change stage < 3 * heightOf H node; omega
    let slot : Fin (sampleCount (heightOf H (Nat.bit right node)) stage) := ⟨i, inside⟩
    obtain ⟨out, ran, ⟨wr, sent, address, word⟩, time, live⟩ :=
      layout.maintainJob_eval loc merges continues right column width state newKeys bounded
        cross slot
    refine ⟨out, ran, ⟨wr, sent, address, ?_⟩, time, live⟩
    rw [word, ← loc.samplePlacement_key merges unique right slot]
    rfl
  intro after installed loc merge i
  let prev := loc.previous
  have priorMerges : stage < 3 * heightOf H prev.node := by
    change stage < 3 * heightOf H loc.node
    omega
  obtain ⟨side, slot, same⟩ := loc.samplePlacement_surjective priorMerges unique i
  have mem : (SampleJob.mk loc.node side slot.val) ∈ jobs :=
    sampleTable_mem.mpr ⟨mem_continuingNodes.mpr ⟨prev.mem_nodes, merge⟩, slot.isLt⟩
  have stored := installed _ mem
  change place _ mem = ⟨loc, i⟩ at same
  rw [same] at stored
  exact stored

theorem Layout.ranks_preserved (layout : Layout H M) {stage w : ℕ}
    {before after : Memory M w} {written : Set (Fin M)} (frame : Modifies written before after)
    {key : ℕ → ℕ} {unique : Set.InjOn key (Set.Iio (2 ^ H))} (column : Bool)
    (ranks : ∀ (loc : Active H stage) (merge : stage < 3 * heightOf H loc.node),
      layout.StoredRanks loc merge column before key unique)
    (safe : Disjoint (layout.bankCells (.ranks (generation stage) column)) written) :
    ∀ (loc : Active H stage) (merge : stage < 3 * heightOf H loc.node),
      layout.StoredRanks loc merge column after key unique := by
  intro loc merges i
  have inside : (layout.ranks loc column).cell i ∈
      layout.bankCells (.ranks (generation stage) column) :=
    layout.cell_inBank loc rfl (i.isLt.trans_le loc.capacity)
  rw [frame.eqOn safe.symm inside]
  exact ranks loc merges i

end Cslib.PRAM.Cole
