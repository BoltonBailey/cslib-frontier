/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Sort.Cole.Jobs
public import CslibFrontier.Algorithms.Lean.Sort.Cole.Pivots
import CslibFrontier.Algorithms.PRAM.Sort.Cole.Samples
import CslibFrontier.Tactic.Fits
import CslibFrontier.Algorithms.Lean.Sort.Cole.RankWindow

/-!
# Assigning samples to pivot intervals

Each child considers at most six offsets per pivot interval. Only offsets
inside the interval write. Monotonicity of the cuts makes those writes exclusive.

## Main results

`Layout.bucketStage_spec` gives the unique enclosing interval of every sent
key. For `N = 2 ^ H` keys, `bucketLimit` bounds the span by 61 steps with
`O(N)` work and local words.
-/

public section

namespace Cslib.PRAM.Cole

open Finset (orderedRank orderedRank_mono orderedRank_le_card)
open Cslib.Algorithms.Cole
open WordRAM (Fits BinOp)

variable {H M P : ℕ}

/-- A lane considers a single position between consecutive pivots of one child. -/
private structure BucketJob where
  node : ℕ
  side : Bool
  pivot : ℕ
  offset : ℕ

private def bucketJobOfIndex : ℕ × Bool × ℕ × ℕ → BucketJob
  | (node, side, pivot, offset) => ⟨node, side, pivot, offset⟩

private theorem bucketJobOfIndex_injective : Function.Injective bucketJobOfIndex := by
  rintro ⟨n, r, i, j⟩ ⟨m, l, k, h⟩ eq
  simpa [bucketJobOfIndex] using eq

/-- Each bucket needs at most six lanes and never more than the entire child sample. -/
private def bucketTable (H stage : ℕ) : List BucketJob :=
  (jobsWith (mergingNodes H stage) fun node => jobsWith [false, true] fun side =>
    jobsWith (List.range (upCount (heightOf H node) stage + 1)) fun _ =>
      List.range (min 6 (sampleCount (heightOf H (Nat.bit side node)) stage))).map bucketJobOfIndex

private theorem bucketTable_nodup (H stage : ℕ) : (bucketTable H stage).Nodup :=
  (nodup_jobsWith (merging_nodup H stage) (fun _ =>
    nodup_jobsWith (by decide) (fun _ => nodup_jobsWith List.nodup_range
      (fun _ => List.nodup_range)))).map bucketJobOfIndex_injective

private theorem bucketTable_mem {stage node i j : ℕ} {side : Bool} :
    BucketJob.mk node side i j ∈ bucketTable H stage ↔
      node ∈ mergingNodes H stage ∧ i ≤ upCount (heightOf H node) stage ∧
        j < min 6 (sampleCount (heightOf H (Nat.bit side node)) stage) := by
  change bucketJobOfIndex (node, side, i, j) ∈ _ ↔ _
  rw [bucketTable, List.mem_map_of_injective bucketJobOfIndex_injective, mem_jobsWith]
  cases side <;> simp [mem_jobsWith, Nat.lt_succ_iff]

private theorem bucketTable_length (H stage : ℕ) :
    (bucketTable H stage).length ≤ 7 * bankSize H := by
  rw [bucketTable, List.length_map]
  let size := 2 ^ (stage / 3)
  refine (jobsWith_length_le (k := 2 * (7 * size)) ?_).trans ?_
  · intro node mem
    obtain ⟨active, merge⟩ := mem_mergingNodes.mp mem
    let loc := Active.ofMem active
    apply jobsWith_length_le
    intro side _
    let kid := loc.childView merge side
    let slots := upCount (heightOf H node) stage
    let lanes := min 6 (sampleCount (heightOf H kid.node) stage)
    have offsets : lanes ≤ size := (min_le_right ..).trans kid.sampleCapacity
    have body : slots * lanes ≤ size * 6 := Nat.mul_le_mul loc.capacity (min_le_left ..)
    refine (jobsWith_length_le (k := lanes) fun _ _ => List.length_range.le).trans ?_
    rw [List.length_range, Nat.add_mul, Nat.one_mul]
    change slots * lanes + lanes ≤ 7 * size
    omega
  · rw [show 2 * (7 * size) = 2 * size * 7 by ac_rfl, ← Nat.mul_assoc, Nat.mul_comm 7]
    exact Nat.mul_le_mul_right 7 (merging_length H stage)

private def Layout.bucketJob (layout : Layout H M) (stage node : ℕ) (right : Bool)
    (bucket offset : ℕ) : Lane :=
  let lower := layout.cut stage node right (.literal bucket)
  let upper := layout.cut stage node right (.literal (bucket + 1))
  let pos := Expr.bin .add lower (.literal offset)
  .branch (.less pos upper)
    (.store (.bin .add (.literal (layout.arrayBase .bucket stage (Nat.bit right node))) pos)
      (.literal bucket)) .idle

/-- At most six candidate positions per pivot interval and child of a merging node. -/
def Layout.bucketJobs (layout : Layout H M) (stage : ℕ) : List Lane :=
  (bucketTable H stage).map fun ⟨node, right, pivot, offset⟩ =>
    layout.bucketJob stage node right pivot offset

private theorem Layout.bucketJob_eval (layout : Layout H M) {stage w bucket offset : ℕ}
    (loc : Active H stage) (right : Bool) {memory : Memory M w}
    (width : M ≤ 2 ^ w)
    (bucketFit : Fits w (bucket + 1)) (offsetBound : offset < 6)
    {pivots entries : Finset ℕ} {ceiling : ℕ}
    (allBelow : ∀ x ∈ entries, x < ceiling)
    (length : pivots.card = upCount (heightOf H loc.node) stage)
    (size : entries.card = sampleCount (heightOf H (Nat.bit right loc.node)) stage)
    (entriesFit : layout.arrayBase .bucket stage (Nat.bit right loc.node) + entries.card ≤ M)
    (reads : ∀ k, (memory ((layout.ranks loc right).cell k)).val =
      orderedRank entries (pivots.orderEmbOfFin length k)) :
    let lo := orderedRank entries (pivot pivots ceiling bucket)
    let hi := orderedRank entries (pivot pivots ceiling (bucket + 1))
    let pos := lo + offset
    ∃ result, (layout.bucketJob stage loc.node right bucket offset).eval memory = some result ∧
      result.value.map (fun wr : Write M w => (wr.address.val, wr.word.val)) =
        (if pos < hi then
          some (layout.arrayBase .bucket stage (Nat.bit right loc.node) + pos, bucket)
        else none) ∧
      result.steps ≤ 60 ∧ result.registers ≤ 8 := by
  dsimp only
  let lo := orderedRank entries (pivot pivots ceiling bucket)
  let hi := orderedRank entries (pivot pivots ceiling (bucket + 1))
  let pos := lo + offset
  let base := layout.arrayBase .bucket stage (Nat.bit right loc.node)
  have headroom := layout.rankWidth width
  have sampleFits := size.le.trans (loc.childSample_le right)
  have loSize : lo ≤ entries.card := orderedRank_le_card _ _
  have hiSize : hi ≤ entries.card := orderedRank_le_card _ _
  have loEval := layout.cut_eval loc right
    (Evaluates.literal memory (bucketFit.of_le (Nat.le_succ _))) width
    allBelow length size reads
  have hiEval := layout.cut_eval loc right (Evaluates.literal memory bucketFit) width
    allBelow length size reads
  have offsetFit : Fits w offset := by fits
  have posFit : Fits w pos := by fits
  have posEval := Evaluates.bin (op := .add) loEval (Evaluates.literal memory offsetFit) posFit
  have testEval := Evaluates.less posEval hiEval
  obtain ⟨test, check, bit, steps, registers⟩ := testEval
  by_cases active : pos < hi
  · have whereFits : base + pos < M := by dsimp [base] at *; omega
    have baseFit : Fits w base := by fits
    have destEval := Evaluates.bin (op := .add) (Evaluates.literal memory baseFit) posEval
      (lt_of_lt_of_le whereFits width)
    obtain ⟨out, ran, written, time, space⟩ := Evaluates.store destEval
      (Evaluates.literal memory (bucketFit.of_le (Nat.le_succ _))) whereFits
    have yes : test.value.val ≠ 0 := by
      have value : test.value.val = 1 := by simpa [pos, lo, hi, active] using bit
      rw [value]
      exact Nat.one_ne_zero
    have checked := Lane.eval_branch_of_eval (no := .idle) check
      (by rwa [ite_eq_right yes])
    refine ⟨_, checked, ?_, by dsimp only; omega, by dsimp only; omega⟩
    obtain ⟨wr, sent, address, word⟩ := written
    rw [ite_eq_left active, sent, Option.map_some, address, word]
    rfl
  · have no : test.value.val = 0 := by simpa [pos, lo, hi, active] using bit
    let store := Lane.store (.bin .add (.literal base)
      (.bin .add (layout.cut stage loc.node right (.literal bucket)) (.literal offset)))
        (.literal bucket)
    have checked := Lane.eval_branch_of_eval (yes := store) (no := .idle) check
      (by rw [ite_eq_left no]; exact Lane.eval_idle memory)
    refine ⟨_, checked, ?_, by dsimp only; omega, by dsimp only; omega⟩
    rw [ite_eq_right active]
    rfl

/-- Number of sent child keys strictly below the indexed parent pivot. -/
@[expose] def cutRank (H stage ceiling : ℕ) (key : ℕ → ℕ) (node : ℕ) (side : Bool) (i : ℕ) : ℕ :=
  orderedRank ((treeAt H key (Nat.bit side node)).send stage)
    (pivot ((treeAt H key node).up stage) ceiling i)

private def Layout.bucketEffect (layout : Layout H M) (stage ceiling : ℕ) (key : ℕ → ℕ)
    (job : BucketJob) : Option (ℕ × ℕ) :=
  let ⟨node, side, i, j⟩ := job
  let pos := cutRank H stage ceiling key node side i + j
  if pos < cutRank H stage ceiling key node side (i + 1) then
    some (layout.arrayBase .bucket stage (Nat.bit side node) + pos, i)
  else none

private theorem Active.cutRank_mono {stage ceiling : ℕ} (loc : Active H stage)
    {key : ℕ → ℕ} (bound : ∀ j < 2 ^ H, key j < ceiling) (right : Bool) :
    Monotone (cutRank H stage ceiling key loc.node right) :=
  (orderedRank_mono _).comp (pivot_monotone
    (fun x mem => (loc.keys_below bound x ((loc.tree key).up_subset _ mem)).le))

/-- Each child slot contains the index of its enclosing pivot interval. -/
@[expose] def Layout.BucketReads (layout : Layout H M) {stage w : ℕ} (memory : Memory M w)
    (key : ℕ → ℕ) (ceiling : ℕ) : Prop :=
  ∀ (loc : Active H stage) (merge : stage < 3 * heightOf H loc.node)
    (side : Bool) (i : Fin (sampleCount (heightOf H (Nat.bit side loc.node)) stage)),
    ∃ bucket,
      (memory ((layout.sampleBlock (loc.childView merge side) .bucket).cell i)).val = bucket ∧
      cutRank H stage ceiling key loc.node side bucket ≤ i.val ∧
      i.val < cutRank H stage ceiling key loc.node side (bucket + 1)

/-- At most 7 lanes per bank slot, each using at most 60 steps and 8 registers. -/
@[expose] def bucketLimit (H M : ℕ) : Usage :=
  ⟨61, 1 + 7 * bankSize H * 60, M + 7 * bankSize H * 8⟩

theorem Layout.bucketStage_spec (layout : Layout H M) {stage w : ℕ}
    (memory : Memory M w) (capacity : 7 * bankSize H ≤ P) (width : M ≤ 2 ^ w)
    {key : ℕ → ℕ} {unique : Set.InjOn key (Set.Iio (2 ^ H))}
    (state : layout.State key unique stage memory) {ceiling : ℕ}
    (bound : ∀ j < 2 ^ H, key j < ceiling) :
    (Program.stage (stageOf (layout.bucketJobs stage) : Stage P)).FramedSpec .crew memory
      (layout.bankCells .bucket) (bucketLimit H M)
      (fun m => layout.BucketReads (stage := stage) m key ceiling) := by
  let jobs := bucketTable H stage
  let effect := layout.bucketEffect stage ceiling key
  let code : BucketJob → Lane := fun ⟨node, side, i, j⟩ =>
    layout.bucketJob stage node side i j
  have headroom := layout.rankWidth width
  have length := bucketTable_length H stage
  have jobCode (j : BucketJob) (mem : j ∈ jobs) :
      ∃ result, (code j).eval memory = some result ∧
        result.value.map (fun wr : Write M w => (wr.address.val, wr.word.val)) = effect j ∧
        result.steps ≤ 60 ∧ result.registers ≤ 8 := by
    rcases j with ⟨node, side, pivot, offset⟩
    obtain ⟨membership, pivotBound, offsetBound⟩ := bucketTable_mem.mp mem
    obtain ⟨active, merge⟩ := mem_mergingNodes.mp membership
    let loc := Active.ofMem active
    let kid := loc.childView merge side
    let entries := (kid.tree key).send stage
    have size := (kid.tree key).send_card (kid.tree_distinct unique) stage
    have input := (loc.tree key).up_card (loc.tree_distinct unique) stage
    have room : layout.arrayBase .bucket stage (Nat.bit side node) + entries.card ≤ M := by
      rw [size]
      exact (layout.sampleBlock kid .bucket).bounds
    have pivotFit : Fits w (pivot + 1) := by fits [pivotBound.trans loc.upCount_le]
    exact layout.bucketJob_eval loc side width pivotFit (lt_min_iff.mp offsetBound).1
      (fun x hx => kid.keys_below bound x ((kid.tree key).send_subset _ hx))
      input size room (state.ranks loc merge side)
  have submission {node bucket offset address value : ℕ} {side : Bool}
      (member : BucketJob.mk node side bucket offset ∈ jobs)
      (sent : effect ⟨node, side, bucket, offset⟩ = some (address, value)) :
      let cuts := cutRank H stage ceiling key node side
      let pos := cuts bucket + offset
      pos ∈ Set.Ico (cuts bucket) (cuts (bucket + 1)) ∧
        address = layout.arrayBase .bucket stage (Nat.bit side node) + pos ∧
        pos < 2 ^ (stage / 3) := by
    obtain ⟨active, merge⟩ := mem_mergingNodes.mp (bucketTable_mem.mp member).1
    let kid := (Active.ofMem active).childView merge side
    obtain ⟨inside, eq⟩ := Option.ite_some_none_eq_some.mp sent
    exact ⟨⟨Nat.le_add_right _ _, inside⟩, congrArg Prod.fst eq.symm,
      inside.trans_le (((orderedRank_le_card _ _).trans_eq
        ((kid.tree key).send_card (kid.tree_distinct unique) stage)).trans kid.sampleCapacity)⟩
  have noConflict : ∀ j ∈ jobs, ∀ k ∈ jobs, ∀ a x y,
      effect j = some (a, x) → effect k = some (a, y) → j = k := by
    rintro ⟨node, side, bucket, offset⟩ jmem ⟨other, dir, pivot, off⟩ kmem a x y hj hk
    obtain ⟨jl, jaddr, ji⟩ := submission jmem hj
    obtain ⟨kl, kaddr, ki⟩ := submission kmem hk
    obtain ⟨rfl, rfl, sameIndex⟩ := layout.childSlot_inj ji ki (jaddr.symm.trans kaddr)
    let loc := Active.ofMem (mem_mergingNodes.mp (bucketTable_mem.mp jmem).1).1
    have eqPivot := bucket_eq_of_mem (loc.cutRank_mono bound side) jl (sameIndex.symm ▸ kl)
    subst pivot
    rw [Nat.add_left_cancel sameIndex]
  have frame : ∀ j ∈ jobs, ∀ (a : Fin M) x,
      effect j = some (a.val, x) → a ∈ layout.bankCells .bucket := by
    rintro ⟨node, side, i, j⟩ mem a x h
    obtain ⟨_, address, inside⟩ := submission mem h
    obtain ⟨active, merge⟩ := mem_mergingNodes.mp (bucketTable_mem.mp mem).1
    let loc := (Active.ofMem active).childView merge side
    exact layout.cell_inBank loc address inside
  refine (mappedStage_spec jobs code length capacity
    (bucketTable_nodup H stage) (fun j _ => effect j) jobCode noConflict frame).map ?_
  intro after installed loc merge side i
  let kid := loc.childView merge side
  let pivots := (loc.tree key).up stage
  let entries := (kid.tree key).send stage
  let cuts := cutRank H stage ceiling key loc.node side
  have count := (loc.tree key).up_card (loc.tree_distinct unique) stage
  have first : cuts 0 = 0 := by simp only [cuts, cutRank, pivot_zero, rank_zero]
  have final : cuts (pivots.card + 1) = (entries.card) := by
    change orderedRank entries (pivot pivots ceiling (pivots.card + 1)) = _
    rw [pivot_end, rank_at_ceiling
      (fun x hx => kid.keys_below bound x ((kid.tree key).send_subset _ hx))]
  have iBound : i.val < cuts (pivots.card + 1) :=
    final.symm ▸ (((kid.tree key).send_card (kid.tree_distinct unique) stage).symm ▸ i.isLt)
  obtain ⟨b, ⟨lo, hi⟩, _⟩ := bucket_exists_unique (cuts := cuts)
    (loc.cutRank_mono bound side) first iBound
  let j := i.val - cuts b.val
  have close : cuts (b.val + 1) - cuts b.val ≤ 6 :=
    loc.pivotWindow merge unique bound side b.val
  have jBound : j < 6 := by dsimp only [j]; omega
  have jobMember : (BucketJob.mk loc.node side b.val j) ∈ jobs :=
    bucketTable_mem.mpr ⟨mem_mergingNodes.mpr ⟨loc.mem_nodes, merge⟩,
      (Nat.lt_succ_iff.mp b.isLt).trans_eq count,
      lt_min jBound ((Nat.sub_le _ _).trans_lt i.isLt)⟩
  let address := (layout.sampleBlock kid .bucket).cell i
  have idx : cuts b.val + j = i.val := Nat.add_sub_of_le lo
  have sent : effect (BucketJob.mk loc.node side b.val j) = some (address.val, b.val) := by
    change (if cuts b.val + j < cuts (b.val + 1) then
      some (layout.arrayBase .bucket stage (Nat.bit side loc.node) + (cuts b.val + j), b.val)
      else none) = _
    rw [idx, ite_eq_left hi]
    rfl
  exact ⟨b.val, installed _ jobMember address b.val sent, lo, hi⟩

end Cslib.PRAM.Cole
