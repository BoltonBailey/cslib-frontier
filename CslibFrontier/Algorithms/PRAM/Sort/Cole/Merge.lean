/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Sort.Cole.CrossRanks
import CslibFrontier.Foundations.Data.Finset.OrderGlue
import CslibFrontier.Algorithms.PRAM.Sort.Cole.Samples
import CslibFrontier.Tactic.Fits

/-!
# Merging and copying active keys

A merging node places every sample at its own index plus its cross-rank.
A finished node copies its keys unchanged. Both kinds of job share the same
bank for the next generation.

## Main results

* `Layout.exactPosition_eval` gives the destination index of each sent key.
  `sampleTarget_unique` rules out collisions at these indices.
* `Layout.mergeStage_spec` installs the keys in the next generation.
  For `N = 2 ^ H` inputs, `mergeLimit` bounds the span by 16 steps with
  `O(N)` work and local words.
-/

public section

namespace Cslib.PRAM.Cole

open Finset (orderedRank)
open Cslib.Algorithms.Cole
open ForMathlib.Finset (card_filter_lt_orderEmbOfFin)
open WordRAM (Fits BinOp)

variable {H M P : ℕ}

/-- The sum of a sample index and its rank in the opposite sample. -/
@[expose] def Layout.exactPosition (layout : Layout H M) (stage node : ℕ)
    (right : Bool) (i : ℕ) : Expr :=
  .bin .add (.literal i)
    (.readIndexed (layout.arrayBase .cross stage (Nat.bit right node)) (.literal i))

private def Layout.mergeJob (layout : Layout H M) (stage node : ℕ) (right : Bool) (i : ℕ) : Lane :=
  .store (.bin .add (.literal (layout.keyBase (stage + 1) node))
    (layout.exactPosition stage node right i))
    (layout.readSample stage (Nat.bit right node) (.literal i))

private def copyTable (H stage : ℕ) : List (ℕ × ℕ) :=
  jobsWith (copyingNodes H stage) fun node => List.range (upCount (heightOf H node) stage)

private def Layout.copyJob (layout : Layout H M) (stage : ℕ) (job : ℕ × ℕ) : Lane :=
  .store (.literal (layout.keyBase (stage + 1) job.1 + job.2))
    (layout.readUP stage job.1 (.literal job.2))

private def mergeTable (H stage : ℕ) : List (SampleJob ⊕ (ℕ × ℕ)) :=
  (sampleTable H stage (mergingNodes H stage)).map Sum.inl ++ (copyTable H stage).map Sum.inr

/-- One lane per sent key or copied slot of a completed node. -/
def Layout.mergeJobs (layout : Layout H M) (stage : ℕ) : List Lane :=
  (mergeTable H stage).map fun job => Sum.elim
    (fun ⟨node, right, index⟩ => layout.mergeJob stage node right index) (layout.copyJob stage) job

private theorem copyTable_length (H stage : ℕ) :
    (copyTable H stage).length ≤ bankSize H := by
  have bound := (List.length_filter_le .. :
    (copyingNodes H stage).length ≤ (activeNodes H (stage + 1)).length).trans
      (activeNodes_length H (stage + 1))
  refine Nat.le_trans (jobsWith_length_le (k := 2 ^ ((stage + 1) / 3)) ?_) ?_
  · intro node member
    obtain ⟨active, full⟩ := mem_copyingNodes.mp member
    rw [List.length_range, upCount_full full, ← upCount_full (full.trans (Nat.le_succ _))]
    exact (Active.ofMem active).capacity
  · exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mp bound

private theorem mergeTable_length (H stage : ℕ) : (mergeTable H stage).length ≤ 2 * bankSize H := by
  rw [mergeTable, List.length_append, List.length_map, List.length_map]
  have cross := sampleTable_length (List.Sublist.refl (mergingNodes H stage))
  have copy := copyTable_length H stage
  omega

theorem Active.sentKey_member {stage : ℕ} (loc : Active H stage)
    (merges : stage < 3 * heightOf H loc.node) {key : ℕ → ℕ}
    (unique : Set.InjOn key (Set.Iio (2 ^ H)))
    (side : Bool) (i : Fin (sampleCount (heightOf H (Nat.bit side loc.node)) stage)) :
    loc.sentKey merges unique side i ∈ (loc.tree key).up (stage + 1) := by
  rw [loc.next_up merges key]
  have mem := Finset.orderEmbOfFin_mem (loc.sentKeys merges key side)
    (loc.sentKeys_card merges unique side) i
  cases side
  · exact Finset.mem_union_left _ mem
  · exact Finset.mem_union_right _ mem

private theorem Active.sentKey_injective {stage : ℕ} (loc : Active H stage)
    (merges : stage < 3 * heightOf H loc.node) {key : ℕ → ℕ}
    (unique : Set.InjOn key (Set.Iio (2 ^ H)))
    {a b : Bool} {i : Fin (sampleCount (heightOf H (Nat.bit a loc.node)) stage)}
    {j : Fin (sampleCount (heightOf H (Nat.bit b loc.node)) stage)}
    (eq : loc.sentKey merges unique a i = loc.sentKey merges unique b j) :
    a = b ∧ i.val = j.val := by
  have disjoint := Finset.disjoint_left.mp (loc.children_disjoint merges unique)
  have mi : loc.sentKey merges unique a i ∈ loc.sentKeys merges key a :=
    Finset.orderEmbOfFin_mem _ _ _
  have mj : loc.sentKey merges unique b j ∈ loc.sentKeys merges key b :=
    Finset.orderEmbOfFin_mem _ _ _
  cases a <;> cases b
  · exact ⟨rfl, congrArg Fin.val ((Finset.orderEmbOfFin _ _).injective eq)⟩
  · exact (disjoint mi (eq.symm ▸ mj)).elim
  · exact (disjoint mj (eq ▸ mi)).elim
  · exact ⟨rfl, congrArg Fin.val ((Finset.orderEmbOfFin _ _).injective eq)⟩

/-- An active node and a valid slot of its next key array. -/
structure Placement (H stage : ℕ) where
  /-- The node receiving the key in the next stage. -/
  node : Active H (stage + 1)
  /-- Zero-based rank within the receiving node's next key array. -/
  slot : Fin (upCount (heightOf H node.node) (stage + 1))

/-- A placement describes the same slot in the key bank and in either rank bank. -/
@[expose] def Placement.cell {stage : ℕ} (out : Placement H stage)
    (layout : Layout H M) (bank : Bank) : Fin M :=
  (layout.slots out.node bank).cell out.slot

private theorem Placement.cell_injective {stage : ℕ} (layout : Layout H M) (bank : Bank) :
    Function.Injective (fun p : Placement H stage => p.cell layout bank) := by
  intro p q eq
  obtain ⟨node, slot⟩ := layout.sameBank_inj (bank := bank)
    (p.slot.isLt.trans_le p.node.capacity) (q.slot.isLt.trans_le q.node.capacity)
    (congrArg Fin.val eq)
  rcases p with ⟨⟨a, _, _, _⟩, i⟩
  rcases q with ⟨⟨b, _, _, _⟩, j⟩
  change a = b at node
  subst b
  exact congrArg (Placement.mk _) (Fin.ext slot)

/-- The key at that position in the abstract merge. -/
@[expose] def Placement.keyAt {stage : ℕ} (out : Placement H stage) {key : ℕ → ℕ}
    (unique : Set.InjOn key (Set.Iio (2 ^ H))) : ℕ :=
  ((out.node.tree key).up (stage + 1)).orderEmbOfFin
    ((out.node.tree key).up_card (out.node.tree_distinct unique) _) out.slot

/-- The destination of a sent key is its rank in the merged array. -/
@[expose] def Active.samplePlacement {stage : ℕ} (loc : Active H stage)
    (merges : stage < 3 * heightOf H loc.node) {key : ℕ → ℕ}
    (unique : Set.InjOn key (Set.Iio (2 ^ H)))
    (side : Bool) (i : Fin (sampleCount (heightOf H (Nat.bit side loc.node)) stage)) :
    Placement H stage :=
  let x := loc.sentKey merges unique side i
  let array := (loc.tree key).up (stage + 1)
  let size := (loc.tree key).up_card (loc.tree_distinct unique) (stage + 1)
  have hit : orderedRank array x ∈ Finset.range array.card := by
    rw [← array.image_orderedRank]
    exact Finset.mem_image_of_mem _ (loc.sentKey_member merges unique side i)
  ⟨loc.next (by omega), ⟨orderedRank array x, (Finset.mem_range.mp hit).trans_eq size⟩⟩

theorem Active.samplePlacement_key {stage : ℕ} (loc : Active H stage)
    (merges : stage < 3 * heightOf H loc.node) {key : ℕ → ℕ}
    (unique : Set.InjOn key (Set.Iio (2 ^ H)))
    (side : Bool) (i : Fin (sampleCount (heightOf H (Nat.bit side loc.node)) stage)) :
    (loc.samplePlacement merges unique side i).keyAt unique = loc.sentKey merges unique side i :=
  let entries := (loc.tree key).up (stage + 1)
  let size := (loc.tree key).up_card (loc.tree_distinct unique) (stage + 1)
  let j := (loc.samplePlacement merges unique side i).slot
  entries.orderedRank_strictMonoOn.injOn (Finset.orderEmbOfFin_mem entries size j)
    (loc.sentKey_member merges unique side i) (card_filter_lt_orderEmbOfFin entries size j)

/-- The rank of a sample in the merged array is its own index plus the
stored cross-rank. Keys and both rank columns use this destination. -/
theorem Layout.exactPosition_eval (layout : Layout H M) {stage w : ℕ}
    (loc : Active H stage) (merges : stage < 3 * heightOf H loc.node)
    {key : ℕ → ℕ} {unique : Set.InjOn key (Set.Iio (2 ^ H))}
    (right : Bool) (i : Fin (sampleCount (heightOf H (Nat.bit right loc.node)) stage))
    {memory : Memory M w} (width : M ≤ 2 ^ w)
    (cross : layout.CrossReads memory key unique (stage := stage)) :
    Evaluates memory (layout.exactPosition stage loc.node right i.val)
      (loc.samplePlacement merges unique right i).slot.val 6 3 := by
  let source := loc.childView merges right
  let dest := loc.samplePlacement merges unique right i
  let slot := (layout.sampleBlock source .cross).cell i
  let x := loc.sentKey merges unique right i
  let crossRank := orderedRank (loc.sentKeys merges key (!right)) x
  have rankOwn : orderedRank (loc.sentKeys merges key right) x = i.val :=
    card_filter_lt_orderEmbOfFin _ (loc.sentKeys_card merges unique right) i
  have position : dest.slot.val = i.val + crossRank := by
    change orderedRank ((loc.tree key).up (stage + 1)) x = _
    rw [loc.next_up merges key, rank_union (loc.children_disjoint merges unique)]
    cases right
    · exact congrArg (· + crossRank) rankOwn
    · exact (congrArg (crossRank + ·) rankOwn).trans (Nat.add_comm _ _)
  have posFits : Fits w dest.slot.val :=
    Fin.val_lt_of_le dest.slot ((layout.keys dest.node).length_le.trans width)
  rw [position] at posFits ⊢
  have idx := Evaluates.literal memory (show Fits w i.val by fits)
  have stored : (memory slot).val = crossRank := cross loc merges right i
  have read : Evaluates memory
      (.readIndexed (layout.arrayBase .cross stage source.node) (.literal i.val))
      crossRank 4 2 := by
    rw [← stored]
    exact idx.readIndexed rfl (Fin.val_lt_of_le _ width)
  exact idx.bin (op := .add) read posFits

private theorem Layout.mergeJob_eval (layout : Layout H M) {stage w : ℕ}
    (loc : Active H stage) (merges : stage < 3 * heightOf H loc.node)
    (right : Bool) (i : Fin (sampleCount (heightOf H (Nat.bit right loc.node)) stage))
    {memory : Memory M w} (width : M ≤ 2 ^ w)
    {key : ℕ → ℕ} {unique : Set.InjOn key (Set.Iio (2 ^ H))}
    (state : layout.State key unique stage memory)
    (cross : layout.CrossReads memory key unique (stage := stage)) :
    let dest := loc.samplePlacement merges unique right i
    ∃ result, (layout.mergeJob stage loc.node right i.val).eval memory = some result ∧
      (∃ wr : Write M w, result.value = some wr ∧
        wr.address.val = (dest.cell layout (.keys (generation (stage + 1)))).val ∧
        wr.word.val = loc.sentKey merges unique right i) ∧
      result.steps ≤ 15 ∧ result.registers ≤ 4 := by
  let dest := loc.samplePlacement merges unique right i
  let source := loc.childView merges right
  have inside : layout.keyBase (stage + 1) loc.node + dest.slot.val < M :=
    (dest.cell layout (.keys (generation (stage + 1)))).isLt
  have position := layout.exactPosition_eval loc merges right i width cross
  have baseFit := lt_of_le_of_lt (Nat.le_add_right _ _) (inside.trans_le width)
  have address := (Evaluates.literal memory baseFit).bin (op := .add) position
    (inside.trans_le width)
  have fit : Fits w i.val :=
    Fin.val_lt_of_le i ((layout.sampleBlock source .cross).length_le.trans width)
  have value := layout.sample_eval source (Evaluates.literal memory fit) i.isLt width
    ((source.tree key).up_card (source.tree_distinct unique) stage) (state.keys source)
  exact Evaluates.store address value inside

/-- A node active at the next stage is also active at the current stage. -/
@[expose] def Active.previous {stage : ℕ} (loc : Active H (stage + 1)) : Active H stage :=
  ⟨loc.node, loc.positive, loc.heap, by have := loc.active; omega⟩

theorem Active.samplePlacement_surjective {H stage : ℕ} (loc : Active H (stage + 1))
    (merges : stage < 3 * heightOf H loc.node) {key : ℕ → ℕ}
    (unique : Set.InjOn key (Set.Iio (2 ^ H)))
    (i : Fin (upCount (heightOf H loc.node) (stage + 1))) :
    ∃ side slot, loc.previous.samplePlacement merges unique side slot = ⟨loc, i⟩ := by
  let value := (Placement.mk loc i).keyAt unique
  have member : value ∈ (loc.previous.tree key).up (stage + 1) := Finset.orderEmbOfFin_mem _ _ _
  have fromChild : ∃ side, value ∈ loc.previous.sentKeys merges key side := by
    rw [loc.previous.next_up merges key] at member
    rcases Finset.mem_union.mp member with left | right
    · exact ⟨false, left⟩
    · exact ⟨true, right⟩
  obtain ⟨side, mem⟩ := fromChild
  obtain ⟨slot, eq⟩ := ((loc.previous.sentKeys merges key side).orderIsoOfFin
    (loc.previous.sentKeys_card merges unique side)).surjective ⟨value, mem⟩
  have heq : loc.previous.sentKey merges unique side slot = value := congrArg Subtype.val eq
  refine ⟨side, slot, congrArg (Placement.mk loc) (Fin.ext ?_)⟩
  change orderedRank ((loc.tree key).up (stage + 1))
    (loc.previous.sentKey merges unique side slot) = i.val
  rw [heq]
  exact card_filter_lt_orderEmbOfFin _ ((loc.tree key).up_card (loc.tree_distinct unique) _) i

private theorem Active.full_size {stage : ℕ} (loc : Active H (stage + 1))
    (full : 3 * heightOf H loc.node ≤ stage) :
    upCount (heightOf H loc.node) stage = upCount (heightOf H loc.node) (stage + 1) :=
  (upCount_full full).trans (upCount_full (full.trans (Nat.le_succ _))).symm

private def Active.copyPlacement {stage : ℕ} (loc : Active H (stage + 1))
    (full : 3 * heightOf H loc.node ≤ stage)
    (i : Fin (upCount (heightOf H loc.node) stage)) : Placement H stage :=
  ⟨loc, i.cast (loc.full_size full)⟩

private theorem sortedEntry_congr {a b : Finset ℕ} {n m : ℕ} (same : a = b)
    (left : a.card = n) (right : b.card = m) {i : Fin n} {j : Fin m} (slot : i.val = j.val) :
    a.orderEmbOfFin left i = b.orderEmbOfFin right j := by
  subst b
  exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr slot

private theorem Active.copyPlacement_key {stage : ℕ} (loc : Active H (stage + 1))
    (full : 3 * heightOf H loc.node ≤ stage) {key : ℕ → ℕ}
    (unique : Set.InjOn key (Set.Iio (2 ^ H)))
    (i : Fin (upCount (heightOf H loc.node) stage)) :
    (loc.copyPlacement full i).keyAt unique =
      ((loc.tree key).up stage).orderEmbOfFin
        ((loc.tree key).up_card (loc.tree_distinct unique) stage) i := by
  let tree := loc.tree key
  have same : tree.up (stage + 1) = tree.up stage :=
    (tree.up_full (full.trans (Nat.le_succ _))).trans (tree.up_full full).symm
  exact sortedEntry_congr same _ _ rfl

/-- Installing values indexed by next-stage placements only requires injectivity of the
placement map. The same bank geometry works for keys and both rank columns. -/
theorem Layout.placementStage_spec (layout : Layout H M) {Job : Type*} {stage w t r slots : ℕ}
    {memory : Memory M w} (bank : Bank) (jobs : List Job) (code : Job → Lane)
    (count : jobs.length ≤ slots) (capacity : slots ≤ P) (nodup : jobs.Nodup)
    (place : ∀ j ∈ jobs, Placement H stage) (value : Placement H stage → ℕ)
    (injective : ∀ j (hj : j ∈ jobs) k (hk : k ∈ jobs), place j hj = place k hk → j = k)
    (eval : ∀ j (h : j ∈ jobs), ∃ out, (code j).eval memory = some out ∧
      (∃ wr, out.value = some wr ∧ wr.address = (place j h).cell layout bank ∧
        wr.word.val = value (place j h)) ∧ out.steps ≤ t ∧ out.registers ≤ r) :
    (Program.stage (stageOf (jobs.map code) : Stage P)).FramedSpec .crew memory
      (layout.bankCells bank) ⟨1 + t, 1 + slots * t, M + slots * r⟩
      (fun out => ∀ j (h : j ∈ jobs), (out ((place j h).cell layout bank)).val =
        value (place j h)) := by
  refine storeStage_spec jobs code count capacity nodup
    (fun j h => (place j h).cell layout bank) (fun j h => value (place j h)) eval ?_ ?_
  · exact fun j hj k hk eq => injective j hj k hk (Placement.cell_injective layout bank eq)
  · intro j h
    let p := place j h
    exact layout.cell_inBank p.node rfl (p.slot.isLt.trans_le p.node.capacity)

private theorem mergeTable_mem_inl {stage : ℕ} {job : SampleJob} :
    Sum.inl job ∈ mergeTable H stage ↔ job ∈ sampleTable H stage (mergingNodes H stage) := by
  simp [mergeTable]

private theorem mergeTable_mem_inr {stage : ℕ} {job : ℕ × ℕ} :
    Sum.inr job ∈ mergeTable H stage ↔ job ∈ copyTable H stage := by
  simp [mergeTable]

private theorem mergeTable_nodup (H stage : ℕ) : (mergeTable H stage).Nodup := by
  refine List.nodup_append.mpr ⟨(sampleTable_nodup (merging_nodup H stage)).map Sum.inl_injective,
    (nodup_jobsWith (copying_nodup H stage) (fun _ => List.nodup_range)).map
      Sum.inr_injective, ?_⟩
  intro j left k right eq
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp left
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp right
  cases eq

/-- Target of the copy of a sample in the next generation of keys and ranks. -/
@[expose] def sampleTarget {stage : ℕ} {key : ℕ → ℕ}
    (unique : Set.InjOn key (Set.Iio (2 ^ H))) (job : SampleJob)
    (mem : job ∈ sampleTable H stage (mergingNodes H stage)) : Placement H stage :=
  let h := sampleTable_mem.mp mem
  let loc := mem_mergingNodes.mp h.1
  (Active.ofMem loc.1).samplePlacement loc.2 unique job.side ⟨job.index, h.2⟩

private def mergePlacement {stage : ℕ} {key : ℕ → ℕ}
    (unique : Set.InjOn key (Set.Iio (2 ^ H))) (job : SampleJob ⊕ (ℕ × ℕ))
    (mem : job ∈ mergeTable H stage) : Placement H stage :=
  match job with
  | .inl j => sampleTarget unique j (mergeTable_mem_inl.mp mem)
  | .inr (_node, i) =>
    let h := mem_jobsWith.mp (mergeTable_mem_inr.mp mem)
    let active := mem_copyingNodes.mp h.1
    (Active.ofMem active.1).copyPlacement active.2 ⟨i, List.mem_range.mp h.2⟩

private theorem mergePlacement_unique {stage : ℕ} {key : ℕ → ℕ}
    (unique : Set.InjOn key (Set.Iio (2 ^ H)))
    {a b : SampleJob ⊕ (ℕ × ℕ)} (ha : a ∈ mergeTable H stage)
    (hb : b ∈ mergeTable H stage)
    (same : mergePlacement unique a ha = mergePlacement unique b hb) : a = b := by
  have node := congrArg (fun p => p.node.node) same
  have slot := congrArg (fun p => p.slot.val) same
  rcases a with ⟨na, sa, ia⟩ | ⟨na, ia⟩ <;> rcases b with ⟨nb, sb, ib⟩ | ⟨nb, ib⟩
  · change na = nb at node
    subst nb
    obtain ⟨ma, ai⟩ := sampleTable_mem.mp (mergeTable_mem_inl.mp ha)
    obtain ⟨_, bi⟩ := sampleTable_mem.mp (mergeTable_mem_inl.mp hb)
    obtain ⟨al, am⟩ := mem_mergingNodes.mp ma
    let loc := Active.ofMem al
    let pa := loc.samplePlacement am unique sa ⟨ia, ai⟩
    let pb := loc.samplePlacement am unique sb ⟨ib, bi⟩
    have eq : pa.keyAt unique = pb.keyAt unique :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr slot
    have valueEq := (loc.samplePlacement_key am unique sa ⟨ia, ai⟩).symm.trans
      (eq.trans (loc.samplePlacement_key am unique sb ⟨ib, bi⟩))
    obtain ⟨rfl, eqPos⟩ := loc.sentKey_injective am unique valueEq
    exact congrArg (fun k => Sum.inl (SampleJob.mk na sa k)) eqPos
  · have merge := (mem_mergingNodes.mp (sampleTable_mem.mp (mergeTable_mem_inl.mp ha)).1).2
    have full := (mem_copyingNodes.mp (mem_jobsWith.mp (mergeTable_mem_inr.mp hb)).1).2
    exact (merge.not_ge ((show na = nb from node).symm ▸ full)).elim
  · have full := (mem_copyingNodes.mp (mem_jobsWith.mp (mergeTable_mem_inr.mp ha)).1).2
    have merge := (mem_mergingNodes.mp (sampleTable_mem.mp (mergeTable_mem_inl.mp hb)).1).2
    exact (merge.not_ge ((show na = nb from node) ▸ full)).elim
  · exact congrArg Sum.inr (Prod.ext node slot)

theorem sampleTarget_unique {stage : ℕ} {key : ℕ → ℕ}
    (unique : Set.InjOn key (Set.Iio (2 ^ H))) {a b : SampleJob}
    (ha : a ∈ sampleTable H stage (mergingNodes H stage))
    (hb : b ∈ sampleTable H stage (mergingNodes H stage))
    (same : sampleTarget unique a ha = sampleTarget unique b hb) : a = b :=
  Sum.inl.inj (mergePlacement_unique unique
    (mergeTable_mem_inl.mpr ha) (mergeTable_mem_inl.mpr hb) same)

/-- At most 2 lanes per bank slot, each using at most 15 steps and 4 registers. -/
@[expose] def mergeLimit (H M : ℕ) : Usage :=
  ⟨16, 1 + 2 * bankSize H * 15, M + 2 * bankSize H * 4⟩

theorem Layout.mergeStage_spec (layout : Layout H M) {stage w : ℕ}
    (memory : Memory M w) (capacity : 2 * bankSize H ≤ P) (width : M ≤ 2 ^ w)
    {key : ℕ → ℕ} {unique : Set.InjOn key (Set.Iio (2 ^ H))}
    (state : layout.State key unique stage memory)
    (cross : layout.CrossReads memory key unique (stage := stage)) :
    (Program.stage (stageOf (layout.mergeJobs stage) : Stage P)).FramedSpec .crew memory
      (layout.bankCells (.keys (generation (stage + 1))))
      (mergeLimit H M)
      (fun m => ∀ loc : Active H (stage + 1), layout.StoredKeys loc m key unique) := by
  let jobs := mergeTable H stage
  let code : SampleJob ⊕ (ℕ × ℕ) → Lane := fun j => Sum.elim
    (fun ⟨node, side, i⟩ => layout.mergeJob stage node side i) (layout.copyJob stage) j
  let bank := Bank.keys (generation (stage + 1))
  refine (layout.placementStage_spec (memory := memory) (t := 15) (r := 4) bank jobs code
    (mergeTable_length H stage) capacity (mergeTable_nodup H stage)
    (mergePlacement unique) (fun p => p.keyAt unique)
    (fun _ ha _ hb => mergePlacement_unique unique ha hb) ?_).map ?_
  · rintro (⟨node, side, i⟩ | ⟨node, i⟩) member
    · obtain ⟨mem, inside⟩ := sampleTable_mem.mp (mergeTable_mem_inl.mp member)
      obtain ⟨active, merging⟩ := mem_mergingNodes.mp mem
      let loc := Active.ofMem active
      let index : Fin (sampleCount (heightOf H (Nat.bit side node)) stage) := ⟨i, inside⟩
      obtain ⟨out, executed, ⟨wr, submitted, address, word⟩, charge, live⟩ :=
        layout.mergeJob_eval loc merging side index width state cross
      exact ⟨out, executed, ⟨wr, submitted, Fin.ext address,
        word.trans (loc.samplePlacement_key merging unique side index).symm⟩, charge, live⟩
    · obtain ⟨mem, inside⟩ := mem_jobsWith.mp (mergeTable_mem_inr.mp member)
      obtain ⟨active, full⟩ := mem_copyingNodes.mp mem
      let loc := Active.ofMem active
      let index : Fin (upCount (heightOf H node) stage) := ⟨i, List.mem_range.mp inside⟩
      let outSlot := loc.copyPlacement full index
      let addr := (layout.keys loc.previous).cell index
      have iFits := Fin.val_lt_of_le index ((layout.keys loc.previous).length_le.trans width)
      have read := Expr.eval_readIndexed_at (Expr.eval_literal memory iFits)
        (show addr.val = layout.keyBase stage node + i from rfl) (Fin.val_lt_of_le addr width)
      have store := Lane.eval_store_of_eval
        (Expr.eval_literal memory (Fin.val_lt_of_le (outSlot.cell layout bank) width))
        read (outSlot.cell layout bank).isLt
      refine ⟨_, store, ?_, by change 6 ≤ 15; decide, by change 3 ≤ 4; decide⟩
      exact ⟨_, rfl, rfl, (state.keys loc.previous index).trans
        (loc.copyPlacement_key full unique index).symm⟩
  intro after installed loc i
  by_cases full : 3 * heightOf H loc.node ≤ stage
  · let j := i.cast (loc.full_size full).symm
    have mem : Sum.inr (loc.node, j.val) ∈ jobs :=
      mergeTable_mem_inr.mpr (mem_jobsWith.mpr
        ⟨mem_copyingNodes.mpr ⟨loc.mem_nodes, full⟩, List.mem_range.mpr j.isLt⟩)
    exact installed _ mem
  · let previous := loc.previous
    have merge : stage < 3 * heightOf H previous.node := Nat.lt_of_not_ge full
    obtain ⟨side, slot, same⟩ := loc.samplePlacement_surjective merge unique i
    have mem : Sum.inl (SampleJob.mk loc.node side slot.val) ∈ jobs :=
      mergeTable_mem_inl.mpr (sampleTable_mem.mpr
        ⟨mem_mergingNodes.mpr ⟨previous.mem_nodes, merge⟩, slot.isLt⟩)
    have stored := installed _ mem
    change mergePlacement unique _ mem = ⟨loc, i⟩ at same
    rw [same] at stored
    exact stored

theorem Layout.keys_preserved (layout : Layout H M) {stage w : ℕ}
    {before after : Memory M w} {written : Set (Fin M)} (frame : Modifies written before after)
    {key : ℕ → ℕ} {unique : Set.InjOn key (Set.Iio (2 ^ H))}
    (keys : ∀ loc : Active H stage, layout.StoredKeys loc before key unique)
    (safe : Disjoint (layout.bankCells (.keys (generation stage))) written) :
    ∀ loc : Active H stage, layout.StoredKeys loc after key unique := by
  intro loc i
  have inside : (layout.keys loc).cell i ∈ layout.bankCells (.keys (generation stage)) :=
    layout.cell_inBank loc rfl (i.isLt.trans_le loc.capacity)
  rw [frame.eqOn safe.symm inside]
  exact keys loc i

end Cslib.PRAM.Cole
