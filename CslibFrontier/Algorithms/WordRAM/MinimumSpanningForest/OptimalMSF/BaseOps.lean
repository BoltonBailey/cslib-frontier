/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.GraphOps.IndexedEdges
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.UpdateSimp

/-!
# Word-RAM Edge Subroutines for Optimal MSF

Word-RAM base subroutines toward Section 2.1 (p. 18), Section 5 (pp. 23–24), and Theorem 5.8
(Section 5.1, p. 27) of [PettieRamachandran2002] (#8624):

- Six faithfully word-encoded argument bundles (`AppendSelIdsArgs`, `RetagEdgesArgs`,
  `CopyStride4Args`, `ConcatThreeArgs`, `LiftEdgesArgs`, `LiftHRemArgs`).
- Six `Memory.Prog` subroutines with `Realizes .exact` (`work = 0`) and `Memory.FramedTriple`
  specifications: `appendSelIdsProg`, `retagIndexedProg`, `copyStride4Prog` (via
  `Memory.copy` / `HoldsRecords.copy`), `concatThreeProg` (via `RecordOps.concatRecordsProg`),
  `liftEdgesProg`, and `liftHRemProg`.

## Main definitions

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.AppendSelIdsArgs`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.encAppendSelIdsArgs`: argument bundle and
  encoding for `appendSelIdsProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.RetagEdgesArgs`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.encRetagEdgesArgs`: argument bundle and
  encoding for `retagIndexedProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.CopyStride4Args`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.encCopyStride4Args`: argument bundle and
  encoding for `copyStride4Prog`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.ConcatThreeArgs`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.encConcatThreeArgs`: argument bundle and
  encoding for `concatThreeProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.LiftEdgesArgs`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.encLiftEdgesArgs`: argument bundle and
  encoding for `liftEdgesProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.LiftHRemArgs`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.encLiftHRemArgs`: argument bundle and
  encoding for `liftHRemProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.appendSelIdsProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.appendSelIdsProgSafe`: append selected edge IDs.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.retagIndexedProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.retagIndexedProgSafe`: retag edge IDs `0..m-1`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.copyStride4Prog`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.copyStride4ProgSafe`: stride-4 edge array copy.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.concatThreeProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.concatThreeProgSafe`: 3-way stride-4 concat.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.liftEdgesProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.liftEdgesProgSafe`: lift local edges to global.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.liftHRemProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.liftHRemProgSafe`: gather `H_rem` edges by ID.

## Main results

* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.selBuf_holds_append`: combines prefix and suffix
  memory agreement for an appended selected-ID buffer.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_appendSelIdsProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.appendSelIdsProg_spec`: certificates for
  `appendSelIdsProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_retagIndexedProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.retagIndexedProg_spec`: certificates for
  `retagIndexedProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_copyStride4Prog`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.copyStride4Prog_spec`: certificates for
  `copyStride4Prog`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_concatThreeProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.concatThreeProg_spec`: certificates for
  `concatThreeProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_liftEdgesProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.liftEdgesProg_spec`: certificates for
  `liftEdgesProg`.
* `Cslib.Algorithms.WordRAM.MinimumSpanningForest.realizes_liftHRemProg`,
  `Cslib.Algorithms.WordRAM.MinimumSpanningForest.liftHRemProg_spec`: certificates for
  `liftHRemProg`.

## References

* [Pettie and Ramachandran, *An Optimal Minimum Spanning Tree Algorithm*,
  Journal of the ACM 49(1), 2002][PettieRamachandran2002], Section 2.1 (p. 18),
  Section 5 (pp. 23–24), and Section 5.1 (pp. 25–27)
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory

/-! ## Section 1: Argument Structures and Encodings -/

/-- Input arguments for `appendSelIdsProg`: source edge array, destination ID array, destination
offset, and edge count. -/
structure AppendSelIdsArgs where
  /-- Base address of stride-4 source edges. -/
  srcBase : ℕ
  /-- Base address of destination edge-ID array. -/
  dstBase : ℕ
  /-- Starting element offset in destination array. -/
  dstOff : ℕ
  /-- Number of edge IDs to append. -/
  count : ℕ
  deriving DecidableEq

/-- Faithful 4-word encoding of `AppendSelIdsArgs` as `[srcBase, dstBase, dstOff, count]`. -/
word_enc_structure encAppendSelIdsArgs : AppendSelIdsArgs where
  srcBase : wordWords,
  dstBase : wordWords,
  dstOff : wordWords,
  count : wordWords

instance : WordEncoding AppendSelIdsArgs := ⟨4, encAppendSelIdsArgs⟩

/-- Input arguments for `retagIndexedProg`: source stride-4 edge array base and edge count. -/
structure RetagEdgesArgs where
  /-- Base address of stride-4 source edges. -/
  srcBase : ℕ
  /-- Number of edges to retag. -/
  count : ℕ
  deriving DecidableEq

/-- Faithful 2-word encoding of `RetagEdgesArgs` as `[srcBase, count]`. -/
word_enc_structure encRetagEdgesArgs : RetagEdgesArgs where
  srcBase : wordWords,
  count : wordWords

instance : WordEncoding RetagEdgesArgs := ⟨2, encRetagEdgesArgs⟩

/-- Input arguments for `copyStride4Prog`: source base, destination base, destination edge offset,
and edge count. -/
structure CopyStride4Args where
  /-- Base address of stride-4 source edges. -/
  srcBase : ℕ
  /-- Base address of stride-4 destination array. -/
  dstBase : ℕ
  /-- Starting edge offset in destination array. -/
  dstOff : ℕ
  /-- Number of stride-4 edges to copy. -/
  count : ℕ
  deriving DecidableEq

/-- Faithful 4-word encoding of `CopyStride4Args` as `[srcBase, dstBase, dstOff, count]`. -/
word_enc_structure encCopyStride4Args : CopyStride4Args where
  srcBase : wordWords,
  dstBase : wordWords,
  dstOff : wordWords,
  count : wordWords

instance : WordEncoding CopyStride4Args := ⟨4, encCopyStride4Args⟩

/-- Input arguments for `concatThreeProg`: base addresses and lengths of three stride-4 edge
arrays. -/
structure ConcatThreeArgs where
  /-- Base of first stride-4 array. -/
  base1 : ℕ
  /-- Length of first array. -/
  len1 : ℕ
  /-- Base of second stride-4 array. -/
  base2 : ℕ
  /-- Length of second array. -/
  len2 : ℕ
  /-- Base of third stride-4 array. -/
  base3 : ℕ
  /-- Length of third array. -/
  len3 : ℕ
  deriving DecidableEq

/-- Faithful 6-word encoding of `ConcatThreeArgs` as
`[base1, len1, base2, len2, base3, len3]`. -/
word_enc_structure encConcatThreeArgs : ConcatThreeArgs where
  base1 : wordWords,
  len1 : wordWords,
  base2 : wordWords,
  len2 : wordWords,
  base3 : wordWords,
  len3 : wordWords

instance : WordEncoding ConcatThreeArgs := ⟨6, encConcatThreeArgs⟩

/-- Input arguments for `liftEdgesProg`: local edge base, vertex lift map, global destination
array base, destination edge offset, and edge count. -/
structure LiftEdgesArgs where
  /-- Base address of local stride-4 edges. -/
  srcBase : ℕ
  /-- Base address of vertex lift table. -/
  liftBase : ℕ
  /-- Base address of global destination stride-4 array. -/
  dstBase : ℕ
  /-- Starting edge offset in destination array. -/
  dstOff : ℕ
  /-- Number of edges to lift. -/
  count : ℕ
  deriving DecidableEq

/-- Faithful 5-word encoding of `LiftEdgesArgs` as
`[srcBase, liftBase, dstBase, dstOff, count]`. -/
word_enc_structure encLiftEdgesArgs : LiftEdgesArgs where
  srcBase : wordWords,
  liftBase : wordWords,
  dstBase : wordWords,
  dstOff : wordWords,
  count : wordWords

instance : WordEncoding LiftEdgesArgs := ⟨5, encLiftEdgesArgs⟩

/-- Input arguments for `liftHRemProg`: original edge array base, MSF edge array base, and MSF
edge count. -/
structure LiftHRemArgs where
  /-- Base address of stride-4 original edges `H_rem`. -/
  hRemBase : ℕ
  /-- Base address of stride-4 MSF edges. -/
  msfBase : ℕ
  /-- Number of MSF edges to gather. -/
  count : ℕ
  deriving DecidableEq

/-- Faithful 3-word encoding of `LiftHRemArgs` as `[hRemBase, msfBase, count]`. -/
word_enc_structure encLiftHRemArgs : LiftHRemArgs where
  hRemBase : wordWords,
  msfBase : wordWords,
  count : wordWords

instance : WordEncoding LiftHRemArgs := ⟨3, encLiftHRemArgs⟩

private structure AppendSelEnv where
  srcBase : ℕ
  dstBase : ℕ
  deriving DecidableEq

private word_enc_structure encAppendSelEnv : AppendSelEnv where
  srcBase : wordWords,
  dstBase : wordWords

private instance : WordEncoding AppendSelEnv := ⟨2, encAppendSelEnv⟩

private structure RetagEnv where
  srcBase : ℕ
  outBase : ℕ
  deriving DecidableEq

private word_enc_structure encRetagEnv : RetagEnv where
  srcBase : wordWords,
  outBase : wordWords

private instance : WordEncoding RetagEnv := ⟨2, encRetagEnv⟩

private structure LiftEdgesEnv where
  srcBase : ℕ
  liftBase : ℕ
  dstBase : ℕ
  deriving DecidableEq

private word_enc_structure encLiftEdgesEnv : LiftEdgesEnv where
  srcBase : wordWords,
  liftBase : wordWords,
  dstBase : wordWords

private instance : WordEncoding LiftEdgesEnv := ⟨3, encLiftEdgesEnv⟩

private structure LiftHRemEnv where
  hRemBase : ℕ
  msfBase : ℕ
  outBase : ℕ
  deriving DecidableEq

private word_enc_structure encLiftHRemEnv : LiftHRemEnv where
  hRemBase : wordWords,
  msfBase : wordWords,
  outBase : wordWords

private instance : WordEncoding LiftHRemEnv := ⟨3, encLiftHRemEnv⟩

private structure Stride4Words where
  u : ℕ
  v : ℕ
  wt : ℕ
  eid : ℕ

private word_enc_structure encStride4Words : Stride4Words where
  u : wordWords,
  v : wordWords,
  wt : wordWords,
  eid : wordWords

private instance : WordEncoding Stride4Words := ⟨4, encStride4Words⟩

/-! ## Section 2: Word-RAM Edge Subroutines and Specifications -/

/-- Combining prefix and suffix memory agreement for an appended selected-ID buffer. -/
theorem selBuf_holds_append {m selBase : ℕ} {l₁ l₂ : List (Fin m)} {mem : ℕ → ℕ}
    (h₁ : ∀ j (hj : j < l₁.length), mem (selBase + j) = l₁[j].val)
    (h₂ : ∀ j (hj : j < l₂.length), mem (selBase + l₁.length + j) = l₂[j].val) :
    ∀ j (hj : j < (l₁ ++ l₂).length), mem (selBase + j) = (l₁ ++ l₂)[j].val := fun j hj => by
  grind

/-! ### `appendSelIdsProg`: Append Edge IDs from Stride-4 Array -/

private def appendSelIdBody (d : (AppendSelEnv × ℕ) × ℕ) : Memory.Prog ℕ := do
  let eid ← Memory.read (d.1.1.srcBase + 4 * d.1.2 + 3)
  Memory.write (d.1.1.dstBase + d.2) eid
  pure (d.2 + 1)

private def appendSelIdBodySafe (w : ℕ) (d : (AppendSelEnv × ℕ) × ℕ) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (d.2 + 1) ∧
    d.1.1.srcBase + 4 * d.1.2 + 3 < s.frontier ∧ d.1.1.dstBase + d.2 < s.frontier

private theorem realizes_appendSelIdBody : Realizes .exact
    appendSelIdBody WordEncoding.encode WordEncoding.encode
    appendSelIdBodySafe (fun _ _ => 0) := by
  unfold appendSelIdBody
  realize
  all_goals fits [h.1, h.2.1, h.2.2.1, h.2.2.2, hmem.frontier_fits]

/-- Append `a.count` original edge IDs (`e.id`) from stride-4 source array `a.srcBase` into
`a.dstBase` starting at offset `a.dstOff`, returning `a.dstOff + a.count`. -/
def appendSelIdsProg (a : AppendSelIdsArgs) : Memory.Prog ℕ :=
  forRangeFoldProg appendSelIdBody ⟨a.srcBase, a.dstBase⟩ a.count a.dstOff

/-- Safety domain for `appendSelIdsProg`. -/
@[expose] def appendSelIdsProgSafe (w : ℕ) (a : AppendSelIdsArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ a.srcBase + 4 * a.count ≤ s.frontier ∧
    a.dstBase + a.dstOff + a.count ≤ s.frontier

private theorem appendSelIdsProg_word_spec {w srcBase dstBase dstOff count : ℕ}
    {s : Memory.State} (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hsrc_lt : srcBase + 4 * count ≤ s.frontier)
    (hdst_lt : dstBase + dstOff + count ≤ s.frontier) :
    let e : AppendSelEnv := ⟨srcBase, dstBase⟩
    let S := Set.Ico (dstBase + dstOff) (dstBase + dstOff + count)
    forRangeFoldSafe appendSelIdBody appendSelIdBodySafe w e count dstOff s ∧
    Memory.FramedTriple w s (appendSelIdsProg ⟨srcBase, dstBase, dstOff, count⟩) (2 * count) S
      fun res s' =>
        res = dstOff + count ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        ((srcBase + 4 * count ≤ dstBase + dstOff ∨ dstBase + dstOff + count ≤ srcBase) →
          ∀ j < count, s'.mem (dstBase + dstOff + j) = s.mem (srcBase + 4 * j + 3)) :=
  forRangeFoldProg_framed (S := Set.Ico (dstBase + dstOff) (dstBase + dstOff + count))
    (fun k a t => (a = dstOff + k ∧ t.frontier = s.frontier ∧
      ((srcBase + 4 * count ≤ dstBase + dstOff ∨ dstBase + dstOff + count ≤ srcBase) →
        ∀ j < k, t.mem (dstBase + dstOff + j) = s.mem (srcBase + 4 * j + 3))) ∧
      Memory.WellFormed w t)
    ⟨⟨rfl, rfl, by simp⟩, hwf⟩
    (fun k hk a t ⟨⟨ha, htfr, hpref⟩, hwt⟩ ⟨_, hframe⟩ => by
      subst a
      refine ⟨by dsimp only [appendSelIdBodySafe]; exact ⟨h16, by fits, by omega, by omega⟩,
        Memory.FramedTriple.wellFormed hwt ?_⟩
      unfold appendSelIdBody
      framed_walk
      all_goals try exact hwt.mem_fits _
      exact ⟨Nat.add_assoc _ _ _, htfr, fun hd => Nat.forall_lt_succ_right.2
        ⟨fun j hj => by update_simp using hpref hd j hj,
         by update_simp using hframe (srcBase + 4 * k + 3) (by omega) (by region_omega)⟩⟩)
    fun _ _ ⟨⟨h1, h2, h3⟩, h4⟩ _ => ⟨h1, h2, h4, h3⟩

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `appendSelIdsProg`. -/
theorem realizes_appendSelIdsProg : Realizes .exact
    appendSelIdsProg
    (WordEncoding.encode (α := AppendSelIdsArgs)) (WordEncoding.encode (α := ℕ))
    appendSelIdsProgSafe (fun _ _ => 0) := by
  unfold appendSelIdsProg
  realize [realizes_forRangeFoldProg realizes_appendSelIdBody fun _ _ =>
    one_le_memoryCost_liftBind _ _ _]
  exact (appendSelIdsProg_word_spec h.1 hmem h.2.1 h.2.2).1

/-- Framed specification for `appendSelIdsProg`: copies `srcEs[j].id` into
`dstBase + dstOff + j` for `j < srcEs.length`, modifying only
`Set.Ico (dstBase + dstOff) (dstBase + dstOff + srcEs.length)`, in at most `2 * srcEs.length`
memory operations. -/
theorem appendSelIdsProg_spec {w n srcBase dstBase dstOff : ℕ}
    {srcEs : List (IndexedEdge n)} {s : Memory.State}
    (h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges srcBase srcEs s.mem)
    (hin_lt : srcBase + 4 * srcEs.length ≤ s.frontier)
    (hdst_lt : dstBase + dstOff + srcEs.length ≤ s.frontier)
    (hdisj : srcBase + 4 * srcEs.length ≤ dstBase + dstOff ∨
      dstBase + dstOff + srcEs.length ≤ srcBase) :
    Memory.FramedTriple w s (appendSelIdsProg ⟨srcBase, dstBase, dstOff, srcEs.length⟩)
      (2 * srcEs.length) (Set.Ico (dstBase + dstOff) (dstBase + dstOff + srcEs.length))
      fun res s' =>
        res = dstOff + srcEs.length ∧
        s'.frontier = s.frontier ∧
        Memory.WellFormed w s' ∧
        ∀ j (hj : j < srcEs.length), s'.mem (dstBase + dstOff + j) = srcEs[j].id :=
  (appendSelIdsProg_word_spec h16 hwf hin_lt hdst_lt).2.mono le_rfl
    fun _ _ ⟨hres, hfr, hwf', hvals⟩ =>
      ⟨hres, hfr, hwf', fun j hj => (hvals hdisj j hj).trans (hin j hj).2.2.2⟩

/-! ### Private Stride-4 Read/Write Helpers -/

private def stride4At {n : ℕ} (base idx : ℕ) (e : IndexedEdge n) (mem : ℕ → ℕ) : Prop :=
  mem (base + 4 * idx) = e.u.val ∧ mem (base + 4 * idx + 1) = e.v.val ∧
    mem (base + 4 * idx + 2) = e.weight ∧ mem (base + 4 * idx + 3) = e.id

private def writeStride4 (d : (ℕ × ℕ) × Stride4Words) : Memory.Prog Unit := do
  Memory.write (d.1.1 + 4 * d.1.2) d.2.u
  Memory.write (d.1.1 + 4 * d.1.2 + 1) d.2.v
  Memory.write (d.1.1 + 4 * d.1.2 + 2) d.2.wt
  Memory.write (d.1.1 + 4 * d.1.2 + 3) d.2.eid

private theorem realizes_writeStride4 : Realizes .exact
    writeStride4 WordEncoding.encode WordEncoding.encode
    (fun w _ _ => Fits w 16) (fun _ _ => 0) := by
  unfold writeStride4
  realize with hv
  all_goals
    simp_all only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient_lift_bind',
      StateTransitionSpec.runClient_lift, StateTransitionSpec.validHistory_cons,
      StateTransitionSpec.stepFn, Memory.write, Memory.step_write, Memory.valid]
  all_goals fits

private def readStride4 (d : ℕ × ℕ) : Memory.Prog Stride4Words := do
  let u ← Memory.read (d.1 + 4 * d.2)
  let v ← Memory.read (d.1 + 4 * d.2 + 1)
  let wt ← Memory.read (d.1 + 4 * d.2 + 2)
  let eid ← Memory.read (d.1 + 4 * d.2 + 3)
  pure ⟨u, v, wt, eid⟩

private theorem realizes_readStride4 : Realizes .exact
    readStride4 WordEncoding.encode WordEncoding.encode
    (fun w _ _ => Fits w 16) (fun _ _ => 0) := by
  unfold readStride4
  realize with hv
  all_goals
    simp_all only [StateTransitionSpec.clientHistory, StateTransitionSpec.runClient_lift_bind',
      StateTransitionSpec.validHistory_cons, StateTransitionSpec.stepFn, Memory.read,
      Memory.step_read, Memory.valid]
  all_goals fits

private theorem stride4_loop_framed_spec {w n stepCost outBase : ℕ} {Γ : Type}
    {s : Memory.State} (env : Γ) (body : Γ × ℕ → Memory.Prog Unit)
    (es : List (IndexedEdge n)) (hwf : Memory.WellFormed w s)
    (hout_le : outBase + 4 * es.length ≤ s.frontier)
    (hbody_spec : ∀ k (hk : k < es.length), ∀ t : Memory.State,
      t.frontier = s.frontier → Memory.WellFormed w t →
      (∀ x < s.frontier, x ∉ Set.Ico outBase (outBase + 4 * es.length) → t.mem x = s.mem x) →
      Memory.FramedTriple w t (body (env, k)) stepCost
        (Set.Ico (outBase + 4 * k) (outBase + 4 * k + 4)) fun () t' =>
          t'.frontier = s.frontier ∧ stride4At outBase k es[k] t'.mem) :
    Memory.FramedTriple w s (forRangeProg body env es.length) (stepCost * es.length)
      (Set.Ico outBase (outBase + 4 * es.length)) fun () s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        HoldsIndexedEdges outBase es s'.mem :=
  forRangeProg_framed_triple (S := Set.Ico outBase (outBase + 4 * es.length))
    (fun k t => t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      ∀ i (hi : i < es.length), i < k → stride4At outBase i es[i] t.mem)
    ⟨rfl, hwf, by simp⟩
    (fun k hk t ⟨htfr, hwt, hpref⟩ ⟨_, hframe⟩ =>
      ((hbody_spec k hk t htfr hwt hframe).wellFormed hwt).weaken (by region_omega)
        fun () t' ⟨⟨ht'fr, hstr⟩, hwt'⟩ hm =>
          ⟨ht'fr, hwt', fun i hi hik => by
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hik) with hlt | rfl
            · obtain ⟨h0, h1, h2, h3⟩ := hpref i hi hlt
              refine ⟨?_, ?_, ?_, ?_⟩ <;>
                exact (hm.mem_eq_of_not_mem (by rw [htfr]; omega) (by region_omega)).trans
                  (by assumption)
            · exact hstr⟩)
    fun _ ⟨h1, h2, h3⟩ _ => ⟨h1, h2, fun i hi => h3 i hi hi⟩

private theorem allocDirty_stride4_loop_spec {w n stepCost : ℕ} {Γ : Type} {s : Memory.State}
    (ctx : ℕ → Γ) (body : Γ × ℕ → Memory.Prog Unit) (es : List (IndexedEdge n))
    (hwf : Memory.WellFormed w s) (hfit : Fits w (s.frontier + 4 * es.length))
    (hbody_spec : ∀ k (hk : k < es.length), ∀ t : Memory.State,
      t.frontier = s.frontier + 4 * es.length → Memory.WellFormed w t →
      (∀ x < s.frontier, t.mem x = s.mem x) →
      Memory.FramedTriple w t (body (ctx s.frontier, k)) stepCost
        (Set.Ico (s.frontier + 4 * k) (s.frontier + 4 * k + 4)) fun () t' =>
          t'.frontier = s.frontier + 4 * es.length ∧ stride4At s.frontier k es[k] t'.mem) :
    Memory.FramedTriple w s
      (Memory.allocDirty (4 * es.length) >>= fun ob =>
        forRangeProg body (ctx ob) es.length >>= fun _ => pure ob)
      (stepCost * es.length + 1) ∅ fun outBase s' =>
        outBase = s.frontier ∧ s'.frontier = s.frontier + 4 * es.length ∧
        Memory.WellFormed w s' ∧ HoldsIndexedEdges outBase es s'.mem := by
  have h := stride4_loop_framed_spec (w := w) (s := ⟨s.mem, s.frontier + 4 * es.length⟩)
    (outBase := s.frontier) (ctx s.frontier) body es ⟨hfit, hwf.mem_fits⟩ le_rfl
    fun k hk t htfr hwt hframe =>
      hbody_spec k hk t htfr hwt fun x hx => hframe x (by dsimp only; omega) (by region_omega)
  refine Memory.FramedTriple.frame_empty_of_ge_frontier
    (S := Set.Ico s.frontier (s.frontier + 4 * es.length)) ?_ fun _ ha => ha.1
  framed_walk
  exact ⟨rfl, clientState_width _ _ _ ▸ h.post⟩

/-! ### `retagIndexedProg`: Retag Edge IDs `0..m-1` -/

private def retagBody (d : RetagEnv × ℕ) : Memory.Prog Unit := do
  let ew ← readStride4 (d.1.srcBase, d.2)
  writeStride4 ((d.1.outBase, d.2), ⟨ew.u, ew.v, ew.wt, d.2⟩)

private theorem one_le_memoryCost_read_bind {α β : Type} {a : ℕ}
    {p : ℕ → Memory.Prog α} {q : α → Memory.Prog β} {s : Memory.State} :
    1 ≤ memoryCost ((Memory.read a >>= p) >>= q) s := by
  rw [memoryCost_bind', memoryCost_bind']
  exact (Nat.le_add_right 1 _).trans (Nat.le_add_right _ _)

private theorem realizes_retagLoop : Realizes .exact
    (fun (env, n) => forRangeProg retagBody env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 16) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun w _ _ => Fits w 16)
    (by
      unfold retagBody
      realize [realizes_readStride4, realizes_writeStride4]
      exact h)
    (fun _ _ => one_le_memoryCost_read_bind)
    fun _ _ _ _ _ h16 _ _ _ => h16

/-- Copy `a.count` stride-4 edges from `a.srcBase` into a newly allocated dirty block while
rewriting each edge's identifier to its array index `0 .. a.count - 1`, returning the allocated base
address. -/
def retagIndexedProg (a : RetagEdgesArgs) : Memory.Prog ℕ := do
  let outBase ← Memory.allocDirty (4 * a.count)
  forRangeProg retagBody ⟨a.srcBase, outBase⟩ a.count
  pure outBase

/-- Safety domain for `retagIndexedProg`. -/
@[expose] def retagIndexedProgSafe (w : ℕ) (a : RetagEdgesArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ a.srcBase + 4 * a.count ≤ s.frontier ∧ Fits w (s.frontier + 4 * a.count)

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `retagIndexedProg`. -/
theorem realizes_retagIndexedProg : Realizes .exact
    retagIndexedProg (WordEncoding.encode (α := RetagEdgesArgs)) (WordEncoding.encode (α := ℕ))
    retagIndexedProgSafe (fun _ _ => 0) := by
  unfold retagIndexedProg
  realize [realizes_retagLoop]
  all_goals first | exact h.1 | fits [h.1, h.2.2]

/-- Framed specification for `retagIndexedProg`: allocates `4 * es.length` dirty words at
`s.frontier`, copies `es` with edge IDs retagged `0 .. es.length - 1`, leaving all cells below
`s.frontier` untouched (`Modifies ∅`), in at most `8 * es.length + 1` memory operations. -/
theorem retagIndexedProg_spec {w n srcBase : ℕ} {es : List (IndexedEdge n)}
    {s : Memory.State} (_h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges srcBase es s.mem)
    (hin_lt : srcBase + 4 * es.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + 4 * es.length)) :
    Memory.FramedTriple w s (retagIndexedProg ⟨srcBase, es.length⟩) (8 * es.length + 1) ∅
      fun outBase s' =>
        outBase = s.frontier ∧
        s'.frontier = s.frontier + 4 * es.length ∧
        Memory.WellFormed w s' ∧
        HoldsIndexedEdges outBase (es.mapIdx fun i e => ⟨e.u, e.v, e.weight, i⟩) s'.mem := by
  let es' : List (IndexedEdge n) := es.mapIdx fun i e => ⟨e.u, e.v, e.weight, i⟩
  have hlen : es'.length = es.length := List.length_mapIdx ..
  unfold retagIndexedProg
  rw [← hlen]
  refine allocDirty_stride4_loop_spec (ctx := fun ob => RetagEnv.mk srcBase ob) retagBody es'
    hwf (hlen ▸ hfit) fun k hk t htfr hwt hframe => ?_
  obtain ⟨hu, hv, hw, _⟩ := hin k (hlen ▸ hk)
  unfold retagBody readStride4 writeStride4
  framed_walk
  all_goals try exact hwt.mem_fits _
  refine ⟨htfr, ?_⟩
  simp only [stride4At, es', List.getElem_mapIdx]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> update_simp <;> exact (hframe _ (by omega)).trans (by assumption)

/-! ### `copyStride4Prog` & `concatThreeProg` via `ArrayOps` / `RecordOps` -/

private def edgeToRecord {n : ℕ} (e : IndexedEdge n) : Fin 4 → ℕ
  | 0 => e.u.val
  | 1 => e.v.val
  | 2 => e.weight
  | 3 => e.id

private theorem holdsIndexedEdges_iff_holdsRecords {n : ℕ} (base : ℕ)
    (es : List (IndexedEdge n)) (mem : ℕ → ℕ) :
    HoldsIndexedEdges base es mem ↔ HoldsRecords 4 base (es.map edgeToRecord) mem :=
  ⟨fun h i hi j => by fin_cases j <;> simp [edgeToRecord, h i (by simpa using hi)],
   fun h i hi =>
     have h' := h i (by simpa using hi)
     ⟨by simpa [edgeToRecord] using h' 0, by simpa [edgeToRecord] using h' 1,
      by simpa [edgeToRecord] using h' 2, by simpa [edgeToRecord] using h' 3⟩⟩

/-- Copy `a.count` stride-4 edges from `a.srcBase` to `a.dstBase` starting at edge offset
`a.dstOff` via `Memory.copy`, returning `a.dstOff + a.count`. -/
def copyStride4Prog (a : CopyStride4Args) : Memory.Prog ℕ := do
  Memory.copy a.srcBase (a.dstBase + 4 * a.dstOff) (4 * a.count)
  pure (a.dstOff + a.count)

/-- Safety domain for `copyStride4Prog`. -/
@[expose] def copyStride4ProgSafe (w : ℕ) (a : CopyStride4Args) (s : Memory.State) : Prop :=
  Fits w 16 ∧ a.srcBase + 4 * a.count ≤ s.frontier ∧
    a.dstBase + 4 * (a.dstOff + a.count) ≤ s.frontier

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `copyStride4Prog`. -/
theorem realizes_copyStride4Prog : Realizes .exact
    copyStride4Prog (WordEncoding.encode (α := CopyStride4Args)) (WordEncoding.encode (α := ℕ))
    copyStride4ProgSafe (fun _ _ => 0) := by
  unfold copyStride4Prog
  realize [realizes_copy]
  all_goals
    obtain ⟨h16, hsrc, hdst⟩ := h
    first | fits | omega

/-- Framed specification for `copyStride4Prog`: copies `srcEs` into `dstBase + 4 * dstOff`,
modifying only `Set.Ico (dstBase + 4 * dstOff) (dstBase + 4 * (dstOff + srcEs.length))`, in at
most `8 * srcEs.length` memory operations. -/
theorem copyStride4Prog_spec {w n srcBase dstBase dstOff : ℕ}
    {srcEs : List (IndexedEdge n)} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges srcBase srcEs s.mem)
    (hin_lt : srcBase + 4 * srcEs.length ≤ s.frontier)
    (hdst_lt : dstBase + 4 * (dstOff + srcEs.length) ≤ s.frontier)
    (hdisj : srcBase + 4 * srcEs.length ≤ dstBase + 4 * dstOff ∨
      dstBase + 4 * (dstOff + srcEs.length) ≤ srcBase) :
    Memory.FramedTriple w s (copyStride4Prog ⟨srcBase, dstBase, dstOff, srcEs.length⟩)
      (8 * srcEs.length) (Set.Ico (dstBase + 4 * dstOff) (dstBase + 4 * (dstOff + srcEs.length)))
      fun res s' =>
        res = dstOff + srcEs.length ∧
        s'.frontier = s.frontier ∧
        Memory.WellFormed w s' ∧
        HoldsIndexedEdges (dstBase + 4 * dstOff) srcEs s'.mem := by
  have hc := HoldsRecords.copy (dst := dstBase + 4 * dstOff)
    (by simp only [List.length_map]; omega) (by simpa using hin_lt)
    (by simp only [List.length_map]; omega) hwf
    ((holdsIndexedEdges_iff_holdsRecords srcBase srcEs s.mem).mp hin)
  simp only [List.length_map] at hc
  exact (hc.call (c₂ := 0) (by region_omega) fun _ _ ⟨hfr, hwf', hrows'⟩ _ =>
    .pure ⟨rfl, hfr, hwf', (holdsIndexedEdges_iff_holdsRecords _ _ _).mpr hrows'⟩).mono
    (by omega) fun _ _ => id

/-- Concatenate three stride-4 edge arrays into a newly dirty-allocated `Block` via
`RecordOps.concatRecordsProg`. -/
def concatThreeProg (a : ConcatThreeArgs) : Memory.Prog Block :=
  concatRecordsProg ⟨4, a.base1, a.len1, a.base2, a.len2, a.base3, a.len3⟩

/-- Safety domain for `concatThreeProg`. -/
@[expose] def concatThreeProgSafe (w : ℕ) (a : ConcatThreeArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ Fits w (s.frontier + 4 * (a.len1 + a.len2 + a.len3)) ∧
    a.base1 + 4 * a.len1 ≤ s.frontier ∧ a.base2 + 4 * a.len2 ≤ s.frontier ∧
    a.base3 + 4 * a.len3 ≤ s.frontier

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `concatThreeProg`. -/
theorem realizes_concatThreeProg : Realizes .exact
    concatThreeProg (WordEncoding.encode (α := ConcatThreeArgs)) (WordEncoding.encode (α := Block))
    concatThreeProgSafe (fun _ _ => 0) := by
  unfold concatThreeProg
  realize [realizes_concatRecordsProg]
  all_goals first | exact h.2.2.1 | exact h.2.2.2.1 | exact h.2.2.2.2 | fits [h.1, h.2.1]

/-- Framed specification for `concatThreeProg`: concatenates `L1`, `L2`, and `L3` into a freshly
dirty-allocated stride-4 `Block` at `s.frontier`, leaving all cells below `s.frontier` untouched
(`Modifies ∅`), in at most `8 * (L1.length + L2.length + L3.length) + 1` memory operations. -/
theorem concatThreeProg_spec {w n base1 base2 base3 : ℕ}
    {L1 L2 L3 : List (IndexedEdge n)} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (h1 : HoldsIndexedEdges base1 L1 s.mem) (h1_lt : base1 + 4 * L1.length ≤ s.frontier)
    (h2 : HoldsIndexedEdges base2 L2 s.mem) (h2_lt : base2 + 4 * L2.length ≤ s.frontier)
    (h3 : HoldsIndexedEdges base3 L3 s.mem) (h3_lt : base3 + 4 * L3.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + 4 * (L1.length + L2.length + L3.length))) :
    let tot := L1.length + L2.length + L3.length
    Memory.FramedTriple w s
      (concatThreeProg ⟨base1, L1.length, base2, L2.length, base3, L3.length⟩)
      (8 * tot + 1) ∅ fun blk s' =>
        blk = ⟨s.frontier, 4 * tot⟩ ∧
        blk.Allocated s' ∧
        s'.frontier = s.frontier + 4 * tot ∧
        Memory.WellFormed w s' ∧
        HoldsIndexedEdges blk.base (L1 ++ L2 ++ L3) s'.mem := by
  have hc := concatRecordsProg_spec hwf
    ((holdsIndexedEdges_iff_holdsRecords _ _ _).mp h1) (by simpa using h1_lt)
    ((holdsIndexedEdges_iff_holdsRecords _ _ _).mp h2) (by simpa using h2_lt)
    ((holdsIndexedEdges_iff_holdsRecords _ _ _).mp h3) (by simpa using h3_lt)
    (by simpa using hfit)
  simp only [List.length_map] at hc
  exact hc.mono (by omega) fun blk s' ⟨hblk, hal, hfr, hwf', hrows⟩ =>
    ⟨hblk, hal, hfr, hwf', (holdsIndexedEdges_iff_holdsRecords _ _ _).mpr
      (by simpa only [List.map_append] using hrows)⟩

/-! ### `liftEdgesProg`: Lift Local Stride-4 Edges to Global Vertices -/

private def liftEdgeRead (d : LiftEdgesEnv × ℕ) : Memory.Prog Stride4Words := do
  let u ← Memory.read (d.1.srcBase + 4 * d.2)
  let v ← Memory.read (d.1.srcBase + 4 * d.2 + 1)
  let u' ← Memory.read (d.1.liftBase + u)
  let v' ← Memory.read (d.1.liftBase + v)
  let wt ← Memory.read (d.1.srcBase + 4 * d.2 + 2)
  let eid ← Memory.read (d.1.srcBase + 4 * d.2 + 3)
  pure ⟨u', v', wt, eid⟩

private def liftEdgeBody (d : LiftEdgesEnv × ℕ) : Memory.Prog Unit := do
  let ew ← liftEdgeRead d
  writeStride4 ((d.1.dstBase, d.2), ew)

private theorem realizes_liftEdgeLoop : Realizes .exact
    (fun (env, n) => forRangeProg liftEdgeBody env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 16) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun w _ _ => Fits w 16)
    (by
      unfold liftEdgeBody liftEdgeRead
      realize [realizes_writeStride4] with hv
      all_goals
        simp_all only [StateTransitionSpec.clientHistory, bind_assoc,
          StateTransitionSpec.runClient_lift_bind', StateTransitionSpec.validHistory_cons,
          StateTransitionSpec.stepFn, Memory.read, Memory.step_read, Memory.valid]
      all_goals fits)
    (fun _ _ => one_le_memoryCost_read_bind)
    fun _ _ _ _ _ h16 _ _ _ => h16

/-- Lift `a.count` local stride-4 edges at `a.srcBase` through vertex table `a.liftBase` into
`a.dstBase` starting at offset `a.dstOff`, returning `a.dstOff + a.count`. -/
def liftEdgesProg (a : LiftEdgesArgs) : Memory.Prog ℕ := do
  forRangeProg liftEdgeBody ⟨a.srcBase, a.liftBase, a.dstBase + 4 * a.dstOff⟩ a.count
  pure (a.dstOff + a.count)

/-- Safety domain for `liftEdgesProg`. -/
@[expose] def liftEdgesProgSafe (w : ℕ) (a : LiftEdgesArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ a.srcBase + 4 * a.count ≤ s.frontier ∧
    (a.srcBase + 4 * a.count ≤ a.dstBase + 4 * a.dstOff ∨
      a.dstBase + 4 * (a.dstOff + a.count) ≤ a.srcBase) ∧
    (∀ k < a.count,
      a.liftBase + s.mem (a.srcBase + 4 * k) < s.frontier ∧
      a.liftBase + s.mem (a.srcBase + 4 * k + 1) < s.frontier) ∧
    a.dstBase + 4 * (a.dstOff + a.count) ≤ s.frontier

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `liftEdgesProg`. -/
theorem realizes_liftEdgesProg : Realizes .exact
    liftEdgesProg (WordEncoding.encode (α := LiftEdgesArgs)) (WordEncoding.encode (α := ℕ))
    liftEdgesProgSafe (fun _ _ => 0) := by
  unfold liftEdgesProg
  realize [realizes_liftEdgeLoop]
  all_goals first | exact h.1 | fits [h.1, h.2.2.2.2, hmem.frontier_fits]

/-- Framed specification for `liftEdgesProg`: writes `C` with endpoints lifted through `lift`
into `dstBase + 4 * dstOff`, modifying only
`Set.Ico (dstBase + 4 * dstOff) (dstBase + 4 * (dstOff + C.length))`, in at most `10 * C.length`
memory operations. -/
theorem liftEdgesProg_spec {w nLoc nGlob srcBase liftBase dstBase dstOff : ℕ}
    {C : List (IndexedEdge nLoc)} {lift : Fin nLoc → Fin nGlob} {s : Memory.State}
    (_h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hin : HoldsIndexedEdges srcBase C s.mem)
    (hin_lt : srcBase + 4 * C.length ≤ s.frontier)
    (hlift : ∀ k : Fin nLoc, s.mem (liftBase + k.val) = (lift k).val)
    (hlift_lt : liftBase + nLoc ≤ s.frontier)
    (hdst_lt : dstBase + 4 * (dstOff + C.length) ≤ s.frontier)
    (hdisj_e : srcBase + 4 * C.length ≤ dstBase + 4 * dstOff ∨
      dstBase + 4 * (dstOff + C.length) ≤ srcBase)
    (hdisj_l : liftBase + nLoc ≤ dstBase + 4 * dstOff ∨
      dstBase + 4 * (dstOff + C.length) ≤ liftBase) :
    Memory.FramedTriple w s
      (liftEdgesProg ⟨srcBase, liftBase, dstBase, dstOff, C.length⟩)
      (10 * C.length) (Set.Ico (dstBase + 4 * dstOff) (dstBase + 4 * (dstOff + C.length)))
      fun res s' =>
        res = dstOff + C.length ∧
        s'.frontier = s.frontier ∧
        Memory.WellFormed w s' ∧
        HoldsIndexedEdges (dstBase + 4 * dstOff)
          (C.map fun x => (⟨lift x.u, lift x.v, x.weight, x.id⟩ : IndexedEdge nGlob)) s'.mem := by
  let C' := C.map fun x => (⟨lift x.u, lift x.v, x.weight, x.id⟩ : IndexedEdge nGlob)
  have hlen : C'.length = C.length := List.length_map ..
  have hloop := stride4_loop_framed_spec (stepCost := 10) (outBase := dstBase + 4 * dstOff)
    (env := ⟨srcBase, liftBase, dstBase + 4 * dstOff⟩) liftEdgeBody C' hwf (by omega)
    fun k hk t htfr hwt hframe => by
      obtain ⟨hu, hv, hw, hid⟩ := hin k (hlen ▸ hk)
      have hu_lt := C[k].u.isLt
      have hv_lt := C[k].v.isLt
      have hu' := (hframe _ (by omega) (by region_omega)).trans hu
      have hv' := (hframe _ (by omega) (by region_omega)).trans hv
      unfold liftEdgeBody liftEdgeRead writeStride4
      framed_walk [hu', hv']
      all_goals try exact hwt.mem_fits _
      refine ⟨htfr, ?_⟩
      simp only [stride4At, C', List.getElem_map]
      have := hlift C[k].u
      have := hlift C[k].v
      refine ⟨?_, ?_, ?_, ?_⟩ <;> update_simp <;>
        exact (hframe _ (by omega) (by region_omega)).trans (by assumption)
  rw [hlen] at hloop
  exact hloop.call (c₂ := 0) (by region_omega) fun _ _ ⟨hfr, hwf', hes⟩ _ =>
    .pure ⟨rfl, hfr, hwf', hes⟩

/-! ### `liftHRemProg`: Gather Selected `H_rem` Edges by Original Identifier -/

private def liftHRemRead (d : (ℕ × ℕ) × ℕ) : Memory.Prog Stride4Words := do
  let idx ← Memory.read (d.1.2 + 4 * d.2 + 3)
  readStride4 (d.1.1, idx)

private def liftHRemBody (d : LiftHRemEnv × ℕ) : Memory.Prog Unit := do
  let ew ← liftHRemRead ((d.1.hRemBase, d.1.msfBase), d.2)
  writeStride4 ((d.1.outBase, d.2), ew)

private theorem realizes_liftHRemLoop : Realizes .exact
    (fun (env, n) => forRangeProg liftHRemBody env n)
    WordEncoding.encode WordEncoding.encode (fun w _ _ => Fits w 16) (fun _ _ => 0) :=
  realizes_forRangeProg_stateless (bodySafe := fun w _ _ => Fits w 16)
    (by
      unfold liftHRemBody liftHRemRead
      realize [realizes_readStride4, realizes_writeStride4] with hv
      all_goals
        simp_all only [StateTransitionSpec.clientHistory, bind_assoc,
          StateTransitionSpec.runClient_lift_bind', StateTransitionSpec.validHistory_cons,
          StateTransitionSpec.stepFn, Memory.read, Memory.step_read, Memory.valid]
      fits)
    (fun _ _ => one_le_memoryCost_read_bind)
    fun _ _ _ _ _ h16 _ _ _ => h16

/-- Gather `a.count` edges from `a.hRemBase` indexed by the `.id` fields of stride-4 records at
`a.msfBase`, returning the base address of a newly allocated dirty stride-4 edge array. -/
def liftHRemProg (a : LiftHRemArgs) : Memory.Prog ℕ := do
  let outBase ← Memory.allocDirty (4 * a.count)
  forRangeProg liftHRemBody ⟨a.hRemBase, a.msfBase, outBase⟩ a.count
  pure outBase

/-- Safety domain for `liftHRemProg`. -/
@[expose] def liftHRemProgSafe (w : ℕ) (a : LiftHRemArgs) (s : Memory.State) : Prop :=
  Fits w 16 ∧ a.msfBase + 4 * a.count ≤ s.frontier ∧
    (∀ k < a.count, a.hRemBase + 4 * s.mem (a.msfBase + 4 * k + 3) + 4 ≤ s.frontier) ∧
    Fits w (s.frontier + 4 * a.count)

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `liftHRemProg`. -/
theorem realizes_liftHRemProg : Realizes .exact
    liftHRemProg (WordEncoding.encode (α := LiftHRemArgs)) (WordEncoding.encode (α := ℕ))
    liftHRemProgSafe (fun _ _ => 0) := by
  unfold liftHRemProg
  realize [realizes_liftHRemLoop]
  all_goals first | exact h.1 | fits [h.1, h.2.2.2]

/-- Framed specification for `liftHRemProg`: allocates `4 * H_msf.length` dirty words at
`s.frontier` and gathers `H_rem[e.id]` for each `e ∈ H_msf`, leaving all cells below `s.frontier`
untouched (`Modifies ∅`), in at most `9 * H_msf.length + 1` memory operations. -/
theorem liftHRemProg_spec {w n nA hRemBase msfBase : ℕ}
    {H_rem : List (IndexedEdge n)} {H_msf : List (IndexedEdge nA)} {s : Memory.State}
    (_h16 : Fits w 16) (hwf : Memory.WellFormed w s)
    (hrem : HoldsIndexedEdges hRemBase H_rem s.mem)
    (hrem_lt : hRemBase + 4 * H_rem.length ≤ s.frontier)
    (hmsf : HoldsIndexedEdges msfBase H_msf s.mem)
    (hmsf_lt : msfBase + 4 * H_msf.length ≤ s.frontier)
    (hids : ∀ e ∈ H_msf, e.id < H_rem.length)
    (hfit : Fits w (s.frontier + 4 * H_msf.length)) :
    Memory.FramedTriple w s (liftHRemProg ⟨hRemBase, msfBase, H_msf.length⟩)
      (9 * H_msf.length + 1) ∅ fun outBase s' =>
        outBase = s.frontier ∧
        s'.frontier = s.frontier + 4 * H_msf.length ∧
        Memory.WellFormed w s' ∧
        HoldsIndexedEdges outBase
          (H_msf.pmap (fun e he => H_rem[e.id]'(hids e he)) (fun _ he => he)) s'.mem := by
  let H' := H_msf.pmap (fun e he => H_rem[e.id]'(hids e he)) (fun _ he => he)
  have hlen : H'.length = H_msf.length := List.length_pmap ..
  unfold liftHRemProg
  rw [← hlen]
  refine allocDirty_stride4_loop_spec (ctx := fun ob => LiftHRemEnv.mk hRemBase msfBase ob)
    liftHRemBody H' hwf (hlen ▸ hfit) fun k hk t htfr hwt hframe => ?_
  have hid_eq := (hframe _ (by omega)).trans (hmsf k (hlen ▸ hk)).2.2.2
  have hlt := hids H_msf[k] (List.getElem_mem (hlen ▸ hk))
  obtain ⟨hu, hv, hw, hid⟩ := hrem H_msf[k].id hlt
  unfold liftHRemBody liftHRemRead readStride4 writeStride4
  framed_walk [hid_eq]
  all_goals try exact hwt.mem_fits _
  refine ⟨htfr, ?_⟩
  simp only [stride4At, H', List.getElem_pmap]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> update_simp <;> exact (hframe _ (by omega)).trans (by assumption)

end Cslib.Algorithms.WordRAM.MinimumSpanningForest
